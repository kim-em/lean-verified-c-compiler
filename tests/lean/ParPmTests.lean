/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC
import Main
import Driver
import TrackerTheorems

/-! Slot promotion's parameter switch is unfolded only by the transitional
lemma (M3-d-2, docs/design/OPT.md). Temporary: M3-d-3, which sets the
switch, deletes this module.

`Compile.Opt.parPm` (`false` until M3-d-3) is irreducible, and the
proofs about slot promotion other than the simulation's are to hold
whatever its value; until the chain simulation lands (M3-d-2b), only
`Proof.Opt.Promote.parPm_eq` may unfold it. `generic` checks that by the
kernel, not by source text: it checks the dependencies the elaborated
declarations retain (an unfolding a tactic tried and discarded leaves
none). The constants of the imported environment
whose type, value or inductive data name `parPm`, transitively (a
dependency closure by `getUsedConstantsAsSet`, extended to whole
inductive groups with their constructors and recursors), are renamed and
replayed into the kernel (`Kernel.Environment.replay`). In the replay,
`parPm` is an axiom of type `Bool` (no value to unfold) and `parPm_eq`
an axiom of its statement. A replayed proof that reduces `parPm` by any
means (`unfold`, `rfl`, `decide`, `delta`, `with_unfolding_all`, a
`simp` or `rw` with its equation) no longer checks. The replay API
(`Kernel.Environment.replay`) filters out unsafe and partial constants:
here exactly the two compiler-only `_unsafe_rec` copies of `ExclL` and
`CodesM`, whose kernel definitions are replayed; the test names them,
so a new unreplayed constant fails it.

Through `parPm_eq` every constant may still use the value, so the
generic facts named below are also checked not to depend on `parPm_eq`
at all: the pass's structural facts (`promote_refs`, `promote_refs_sup`,
`promote_pre`, `promote_keepsSsa`, `promote_defines` and the raw
rewrite's), x86-64's checks (`promote_x64Keeps`), and the invariant's
steps and tracking (`inv_step`, `slot_inst_step`, `slot_owned_step`,
`callee_flow`, `trk_total`). The check is not
vacuous: `promote_refs` and `promote_x64Keeps` are among the replayed
constants, and a theorem proved by unfolding `parPm`, added after the
first check, makes the second fail, at that theorem. -/

open Lean

namespace ParPmTests


/-- The constants of `env` that depend on `root`, transitively, closed
under inductive groups: with an inductive type, every type of its group
and their constructors and recursors. -/
def dependents (env : Environment) (root : Name) : NameSet := Id.run do
  let used : Array (Name × NameSet) := env.constants.fold (init := #[]) fun a n ci => a.push (n, ci.getUsedConstantsAsSet)
  let group (n : Name) : List Name := match env.find? n with
    | some (.inductInfo v) => v.all.flatMap fun t => match env.find? t with
      | some (.inductInfo w) => t :: (t ++ `rec) :: w.ctors
      | _ => [t]
    | some (.ctorInfo v) => [v.induct]
    | some (.recInfo v) => v.all
    | _ => []
  let mut deps : NameSet := NameSet.empty.insert root
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in used do
      if !deps.contains n && us.any (deps.contains ·) then
        deps := deps.insert n; changed := true
    for n in deps do
      for m in group n do
        if !deps.contains m && (env.find? m).isSome then
          deps := deps.insert m; changed := true
  return deps.erase root

def pre : Name := `_parPmGeneric

def renN (S : NameSet) (n : Name) : Name := if S.contains n then pre ++ n else n

partial def renE (S : NameSet) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (renN S n) ls)
    | .proj s i b => some (.proj (renN S s) i (renE S b))
    | _ => none

def renC (S : NameSet) : ConstantInfo → ConstantInfo
  | .defnInfo v => .defnInfo { v with name := renN S v.name, type := renE S v.type, value := renE S v.value, all := v.all.map (renN S) }
  | .thmInfo v => .thmInfo { v with name := renN S v.name, type := renE S v.type, value := renE S v.value, all := v.all.map (renN S) }
  | .opaqueInfo v => .opaqueInfo { v with name := renN S v.name, type := renE S v.type, value := renE S v.value, all := v.all.map (renN S) }
  | .axiomInfo v => .axiomInfo { v with name := renN S v.name, type := renE S v.type }
  | .quotInfo v => .quotInfo v
  | .inductInfo v => .inductInfo { v with name := renN S v.name, type := renE S v.type, all := v.all.map (renN S), ctors := v.ctors.map (renN S) }
  | .ctorInfo v => .ctorInfo { v with name := renN S v.name, type := renE S v.type, induct := renN S v.induct }
  | .recInfo v =>
    let rules := v.rules.map fun r => { r with ctor := renN S r.ctor, rhs := renE S r.rhs }
    .recInfo { v with name := renN S v.name, type := renE S v.type, all := v.all.map (renN S), rules }

/-- **Every replayable proof that depends on `root` holds for any value
of `root`, except through the theorems `allowed`.** Each dependent of
`root` (`dependents`) is renamed and replayed into the kernel, with
`root` replaced by an axiom of its type (no value to unfold) and each of
`allowed` by an axiom of its statement; a proof that unfolds `root`
itself (by `unfold`, `rfl`, `decide`, `delta`, `with_unfolding_all`,
...) fails to check. The dependents `exclude` (the control, which no
other constant uses) are left out, and unsafe and partial constants are
not replayed. Returns the number of dependents replayed and the names of
those not replayed. The replay's kernel environment is discarded: the
check adds no declaration. -/
def generic (root : Name) (allowed exclude : List Name) : CoreM (Nat × List Name) := do
  let env ← getEnv
  let D := exclude.foldl (fun s n => s.erase n) (dependents env root)
  let S := D.insert root
  let some rc := env.find? root | throwError "no {root}"
  let mut m : Std.HashMap Name ConstantInfo := {}
  m := m.insert (pre ++ root) (.axiomInfo { name := pre ++ root, levelParams := rc.levelParams, type := renE S rc.type, isUnsafe := false })
  for n in D do
    let some ci := env.find? n | throwError "no {n}"
    let c := if allowed.contains n then
        ConstantInfo.axiomInfo { name := pre ++ n, levelParams := ci.levelParams, type := renE S ci.type, isUnsafe := false }
      else renC S ci
    m := m.insert c.name c
  match ← (Kernel.Environment.replay m env.toKernelEnv).toBaseIO with
  | .ok _ =>
    let skipped := D.toList.filter fun n => match env.find? n with
      | some ci => ci.isUnsafe || ci.isPartial
      | none => false
    return (D.size - skipped.length, skipped)
  | .error e => throwError "not generic in {root}: {e}"

end ParPmTests

/-- A proof by unfolding `parPm`, the control. -/
theorem unfoldsParPm : VerifiedCC.Compile.Opt.parPm = false := by unfold VerifiedCC.Compile.Opt.parPm; rfl

/- The check, then the control: the replay without `unfoldsParPm` passes,
and with it fails, at it. One command, so that the mutation checker's
list of evaluating commands (`EVAL_EXEMPT`, scripts/mutation_check.py)
names one line. -/
open ParPmTests in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let ctl := ``unfoldsParPm
  let D := (dependents env ``VerifiedCC.Compile.Opt.parPm).erase ctl
  for n in [``VerifiedCC.Proof.Opt.promote_refs, ``VerifiedCC.Proof.Opt.promote_x64Keeps] do
    unless D.contains n do throwError "{n} does not depend on parPm: the check would be vacuous for it"
  let E := dependents env ``VerifiedCC.Proof.Opt.Promote.parPm_eq
  for n in [``VerifiedCC.Proof.Opt.promote_refs, ``VerifiedCC.Proof.Opt.promote_x64Keeps,
      ``VerifiedCC.Proof.Opt.Promote.inv_step, ``VerifiedCC.Proof.Opt.Priv.inv_step,
      ``VerifiedCC.Proof.Opt.Promote.slot_inst_step, ``VerifiedCC.Proof.Opt.Promote.slot_owned_step,
      ``VerifiedCC.Proof.Opt.Promote.callee_flow, ``VerifiedCC.Proof.Opt.Promote.trk_total,
      ``VerifiedCC.Proof.Opt.promote_refs_sup, ``VerifiedCC.Proof.Opt.promote_pre,
      ``VerifiedCC.Proof.Opt.promote_keepsSsa, ``VerifiedCC.Proof.Opt.promote_defines,
      ``VerifiedCC.Proof.Opt.funcRefs_rwFuncWith_sub, ``VerifiedCC.Proof.Opt.funcDisc_rwFuncWith,
      ``VerifiedCC.Proof.Opt.calls_rwFuncWith, ``VerifiedCC.Proof.Opt.sel_par_ref] do
    unless (env.find? n).isSome do throwError "no {n}"
    if E.contains n then throwError "{n} depends on the transitional parPm_eq"
  let allowed := [``VerifiedCC.Proof.Opt.Promote.parPm_eq]
  let (k, skipped) ← generic ``VerifiedCC.Compile.Opt.parPm allowed [ctl]
  let expected := [``VerifiedCC.Proof.Opt.Promote.ExclL._unsafe_rec, ``VerifiedCC.Proof.Opt.Promote.CodesM._unsafe_rec]
  unless skipped.length == expected.length && expected.all skipped.contains do
    throwError "the dependents of parPm not replayed are {skipped}, not {expected}"
  logInfo m!"replayed {k} of the {D.size} dependents of parPm; not replayed: {skipped}"
  -- The control.
  unless (dependents env ``VerifiedCC.Compile.Opt.parPm).contains ctl do
    throwError "the control does not depend on parPm"
  let msg ← try
      let _ ← generic ``VerifiedCC.Compile.Opt.parPm allowed []
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  match msg with
  | none => throwError "a proof unfolding parPm was not refused"
  | some m => unless (m.splitOn "replaying declaration '_parPmGeneric.unfoldsParPm'").length > 1 do
      throwError "the replay failed, but not at the control: {m}"
