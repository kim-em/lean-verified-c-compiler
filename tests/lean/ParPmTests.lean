/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC
import Main
import Driver
import TrackerTheorems

/-! Slot promotion's parameter switch is unfolded only by the transitional
lemma (M3-d-2, docs/design/OPT.md).

`Compile.Opt.parPm` (`false` until M3-d-3) is irreducible, and the
proofs about slot promotion are to hold whatever its value: until the
chain simulation lands (M3-d-2b), only `Proof.Opt.Promote.parPm_eq` may
unfold it. `generic` checks that by the kernel, not by source text: every
constant of the imported environment that depends on `parPm` is renamed
and sent to the kernel again (`Kernel.Environment.replay`), with
`parPm` an axiom of type `Bool` (no value to unfold) and `parPm_eq` an
axiom of its statement. A proof that reduces `parPm` by any means
(`unfold`, `rfl`, `decide`, `delta`, `with_unfolding_all`, a `simp` or
`rw` with its equation) no longer checks. The check is not vacuous: the
pass's facts (`promote_refs`, `promote_x64Keeps`) are among the
constants it checks, and a theorem proved by unfolding `parPm`, added
after the first check, makes the second fail. -/

open Lean

namespace ParPmTests


/-- The constants of `env` that depend on `root`, transitively. -/
def dependents (env : Environment) (root : Name) : NameSet := Id.run do
  let used : Array (Name × NameSet) := env.constants.fold (init := #[]) fun a n ci => a.push (n, ci.getUsedConstantsAsSet)
  let mut deps : NameSet := NameSet.empty.insert root
  let mut changed := true
  while changed do
    changed := false
    for (n, us) in used do
      if !deps.contains n && us.any (deps.contains ·) then
        deps := deps.insert n; changed := true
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

/-- **Every proof that depends on `root` holds for any value of `root`,
except through the theorems `allowed`.** Each dependent of `root` is
renamed and sent to the kernel again, with `root` replaced by an axiom
of its type (no value to unfold) and each of `allowed` by an axiom of
its statement; a proof that unfolds `root` itself (by `unfold`, `rfl`,
`decide`, `delta`, `with_unfolding_all`, ...) fails to check. Returns
the number of constants checked. -/
def generic (root : Name) (allowed : List Name) : CoreM Nat := do
  let env ← getEnv
  let D := dependents env root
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
  | .ok _ => return D.size
  | .error e => throwError "not generic in {root}: {e}"

end ParPmTests

open ParPmTests in
run_cmd Elab.Command.liftCoreM do
  let D := dependents (← getEnv) ``VerifiedCC.Compile.Opt.parPm
  for n in [``VerifiedCC.Proof.Opt.promote_refs, ``VerifiedCC.Proof.Opt.promote_x64Keeps] do
    unless D.contains n do throwError "{n} does not depend on parPm: the check would be vacuous for it"
  let _ ← generic ``VerifiedCC.Compile.Opt.parPm [``VerifiedCC.Proof.Opt.Promote.parPm_eq]

/-- A proof by unfolding `parPm`, the control. -/
theorem unfoldsParPm : VerifiedCC.Compile.Opt.parPm = false := by unfold VerifiedCC.Compile.Opt.parPm; rfl

open ParPmTests in
run_cmd Elab.Command.liftCoreM do
  let refused ← try
      let _ ← generic ``VerifiedCC.Compile.Opt.parPm [``VerifiedCC.Proof.Opt.Promote.parPm_eq]
      pure false
    catch _ => pure true
  unless refused do throwError "a proof unfolding parPm was not refused"
