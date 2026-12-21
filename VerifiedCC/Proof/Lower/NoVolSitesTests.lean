/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.InitTests
import VerifiedCC.Bridge.Main
import VerifiedCC.IR.Cfg.DynOkTests
import VerifiedCC.IR.Cfg.LtsTests
import VerifiedCC.IR.Lc.SemTests
import VerifiedCC.IR.Lc.SemTestsEnvMem
import VerifiedCC.Proof.Destruct.Names
import VerifiedCC.Proof.Emit.Gaps
import VerifiedCC.Proof.Emit.GlobalAlign
import VerifiedCC.Proof.Emit.RetW
import VerifiedCC.Proof.Emit.StackClashTests
import VerifiedCC.Proof.Emit.StackFrontierProofTests
import VerifiedCC.Proof.Iface.Mx
import VerifiedCC.Proof.Linearise.Fresh
import VerifiedCC.Proof.Lower.ClosedAtTests
import VerifiedCC.Proof.Lower.ExprStepAtTests
import VerifiedCC.Proof.Lower.Final
import VerifiedCC.Proof.Lower.MatchTests
import VerifiedCC.Proof.Lower.SInvAtTests
import VerifiedCC.Proof.Lower.StmtAtTests
import VerifiedCC.Proof.Lower.SymsUnique
import VerifiedCC.Proof.Lower.VolAccessTests
import VerifiedCC.Proof.Opt.FoldTests
import VerifiedCC.Proof.Opt.ModelOnlyTests
import VerifiedCC.Proof.Opt.PlanTests
import VerifiedCC.Proof.Opt.SimTests
import VerifiedCC.Proof.Opt.Slots
import VerifiedCC.Proof.Opt.X64
import VerifiedCC.Proof.Prune.Sim
import VerifiedCC.Proof.Select.OkTests
import VerifiedCC.Proof.Ssa.Form
import VerifiedCC.Proof.Ssa.Fresh
import VerifiedCC.Proof.WellTyped.Scoped

/-!
# The lowering's proof names its no-volatile-byte invariant only in its own files

The invariant `InvAt.novol` (`IR.NoVolMem`: no block has a volatile
byte) is to be read only in the modules that define, establish, keep and
bridge it (`allowMods`: `IR/Instr/Sem.lean` and `Proof/Lower/NoVol`,
`VolFree`, `Rel`, `InvStep`, `SimEnv`, `SimRet`, `StmtAt`). Every other
site uses the access-level facts `VolAccAt` and `LocalNoVol`
(`VolAccess.lean`), which `Rel.lean` derives from it. So volatile part
(c), c-2a-ii, can replace the invariant, changing the bridge and the
invariant's establishment and preservation in those modules, while the
access sites keep their interfaces.

The check is over the elaborated environment, not the text. Every
constant of a module under `VerifiedCC` outside `allowMods` (this module
excepted, whose controls are checked separately) is walked: its type and
its value (`value?` with `allowOpaque`, so theorems' proofs too), with
no name filtered out, so the compiler's auxiliary constants (`match_N`,
`_proof_N`, `_eq_N`, `_unfold`), instances and the constants a `by`
block elaborates into are walked like any other. It fails if one
DIRECTLY uses a constant of `forbidden`:

* `forbiddenBase`: a `novol` field or projection other than
  `SettingAt.novol` (the programs' objects' fact, not the memory's):
  `InvAt.novol`, `DefOKAt.novol`; `novol_init_of`; and the constants of
  `allowMods` named `NoVolMem…` or `noVolMem_…` (`IR.NoVolMem`,
  `noVolMem_step`, …). Constant names are compared, never source text.
* `wrappers`: a constant of `allowMods` whose statement (type), or, for
  a definition, instance or other non-theorem, whose value, directly
  uses `forbidden` (to a fixed point). That closes the escapes through
  the invariant's own modules: a `@[reducible]` wrapper of `InvAt.novol`
  defined there, `IR.NoVolMem.hit`, and `InvAt.casesOn`/`InvAt.rec`
  (an anonymous-constructor pattern on `InvAt` elaborates into them,
  reaching the field without its name). A theorem's proof is not
  followed for this: only its statement reaches its users. The bridge's
  outputs (`InvAt.volAcc`, `InvAt.scopeNoVol`, `InvAt.initRestNoVol`,
  `InvAt.initNoVol`) state `VolAccAt` and `LocalNoVol` facts, so they
  are not wrappers, and `InvAt` itself (a `Prop` family) is not either.

Use is direct, not transitive: the bridge's outputs legitimately reach
the invariant through their proofs.

The check sees the modules this module imports. So that a new module
cannot escape it by not being imported, `covered` reads the import lines
of every `.lean` file under `VerifiedCC/` and fails unless every module
that imports `VerifiedCC.IR.Instr.Sem` (where `NoVolMem` is defined),
directly or not, is in the environment, but the umbrella `VerifiedCC`
and this module. Modules outside `VerifiedCC/` (`Main/`, `Driver/`,
`tests/`) are not checked.

Controls, through the same functions: a theorem projecting
`InvAt.novol`, an instance whose value projects it, a theorem
destructuring `InvAt` (`obtain`), and the compiler's auxiliary matcher of
a definition's `match` on `InvAt` (`ctrlMatch.match_1`, which uses
`InvAt.casesOn`) are refused, each with its
message; one using `SettingAt.novol`
is accepted; and the walk reaches the real modules: `InvAt.volAcc`
(`Rel`) is refused once `Rel` is taken off the allowlist and skipped
with it, and `step_load_stuck` (`ExprStuck`) is among the constants
checked.
-/

namespace VerifiedCC.Proof.Lower.NoVolSitesTests

open Lean Elab Command
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Proof.Lower

/-- The modules that define, establish, keep and bridge the invariant. -/
def allowMods : List Name :=
  [`VerifiedCC.IR.Instr.Sem, `VerifiedCC.Proof.Lower.NoVol, `VerifiedCC.Proof.Lower.VolFree,
    `VerifiedCC.Proof.Lower.Rel, `VerifiedCC.Proof.Lower.InvStep, `VerifiedCC.Proof.Lower.SimEnv,
    `VerifiedCC.Proof.Lower.SimRet, `VerifiedCC.Proof.Lower.StmtAt]

/-- This module: its controls are checked one by one, not in the sweep. -/
def selfMod : Name := `VerifiedCC.Proof.Lower.NoVolSitesTests

def modOf (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- A constant of this module (its own constants are not imported). -/
def modOrSelf (env : Environment) (n : Name) : Name := (modOf env n).getD selfMod

def lastStr : Name → String
  | .str _ s => s
  | _ => ""

/-- The constants `ci` directly uses: of its type and, if `value`, of its
value (a theorem's proof included). -/
def usesOf (ci : ConstantInfo) (value : Bool) : Array Name :=
  if value then ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  else ci.type.getUsedConstants

/-- The invariant's own constants (`forbiddenBase` in the module doc). -/
def forbiddenBase (env : Environment) (allow : List Name) : NameSet := Id.run do
  let mut F : NameSet := {}
  for (n, _) in env.constants.toList do
    let m := modOrSelf env n
    unless (`VerifiedCC).isPrefixOf m do continue
    let s := lastStr n
    if (s == "novol" && n != ``SettingAt.novol) || n == ``novol_init_of
        || (allow.contains m && (s.startsWith "NoVolMem" || s.startsWith "noVolMem_")) then
      F := F.insert n
  return F

/-- `forbiddenBase` with the wrappers of `allow`'s modules, to a fixed point. -/
def forbidden (env : Environment) (allow : List Name) : NameSet := Id.run do
  let cands := env.constants.toList.filter fun (n, _) => allow.contains (modOrSelf env n)
  let mut F := forbiddenBase env allow
  let mut changed := true
  while changed do
    changed := false
    for (n, ci) in cands do
      if F.contains n then continue
      if (usesOf ci !(ci matches .thmInfo _)).any F.contains then
        F := F.insert n
        changed := true
  return F

/-- The violation of `n`, if it directly uses `F`. -/
def violation (env : Environment) (F : NameSet) (n : Name) : Option String := do
  let ci ← env.find? n
  let bad := (usesOf ci true).filter F.contains
  if bad.isEmpty then none
  else some s!"{n} ({modOrSelf env n}) directly uses {bad.toList}, the no-volatile-byte invariant, outside its modules"

/-- The constants the sweep checks: of `VerifiedCC` modules outside `allow`,
but this one's. -/
def swept (env : Environment) (allow : List Name) : Array Name := Id.run do
  let mut out := #[]
  for (n, _) in env.constants.toList do
    let some m := modOf env n | continue
    if (`VerifiedCC).isPrefixOf m && !allow.contains m && m != selfMod then out := out.push n
  return out

/-- The violations among `ns` (no `allow` module's constant is checked). -/
def violations (env : Environment) (allow : List Name) (ns : Array Name) : Array String :=
  let F := forbidden env allow
  ns.filterMap fun n => if allow.contains (modOrSelf env n) then none else violation env F n

/-- The modules under `VerifiedCC/` that import `VerifiedCC.IR.Instr.Sem`,
directly or not (from the files' `import` lines). -/
def semImporters : IO (List Name) := do
  let files ← System.FilePath.walkDir "VerifiedCC"
  let mut imps : Std.HashMap Name (List Name) := {}
  for f in files do
    unless f.extension == some "lean" do continue
    let mod := (f.withExtension "").components.foldl (fun n c => Name.str n c) .anonymous
    let src ← IO.FS.readFile f
    let is := (src.splitOn "\n").filterMap fun l =>
      if l.startsWith "import " then some ((l.drop 7).trimAscii.takeWhile (!·.isWhitespace)).toName else none
    imps := imps.insert mod is
  let target := `VerifiedCC.IR.Instr.Sem
  let mut yes : NameSet := ({} : NameSet).insert target
  let mut changed := true
  while changed do
    changed := false
    for (m, is) in imps.toList do
      if !yes.contains m && is.any yes.contains then
        yes := yes.insert m
        changed := true
  return yes.toList.filter (imps.contains ·)

/-- Fail unless every module importing `Sem` is in the environment, but
the umbrella and this module. -/
def covered : CoreM Unit := do
  let env ← getEnv
  let have_ := env.header.moduleNames
  let need ← semImporters
  if need.length < 100 then throwError "only {need.length} modules import VerifiedCC.IR.Instr.Sem: the walk of VerifiedCC/ is broken"
  for m in need do
    unless m == `VerifiedCC || m == selfMod || have_.contains m do
      throwError "{m} imports VerifiedCC.IR.Instr.Sem but is not imported by {selfMod}, so not checked: import it here"

/-! ### Controls -/

/-- Projects `InvAt.novol`. -/
theorem ctrlProj {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → NoVolMem m := h.novol

/-- A `match` on `InvAt`, which the compiler elaborates into the
auxiliary matcher `ctrlMatch.match_1`, of this module, which uses
`InvAt.casesOn` (and `ctrlMatch`'s own value names the field's type,
`NoVolMem`, in the matcher's motive). -/
def ctrlMatch {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) : Nat :=
  match h with
  | ⟨_, _, _, _, _, _, _⟩ => 0

/-- A class holding the invariant, for `ctrlInst`. -/
class HasInv (fl : Bool) (ps : List Ast.Program) [Profiles ps] (s : C.State) : Prop where
  inv : InvAt fl ps s

/-- An instance whose value projects it. -/
instance ctrlInst {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} [h : HasInv fl ps s] :
    Nonempty (PLift (InvAt fl ps s ∧ ∀ m, memOf s = some m → NoVolMem m)) := ⟨⟨h.inv, h.inv.novol⟩⟩

/-- Destructures `InvAt`, reaching the field without its name. -/
theorem ctrlCases {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → ∀ b blk, m.blocks b = some blk → blk.volatile = [] := by
  obtain ⟨-, -, -, -, -, -, hn⟩ := h
  exact hn

/-- Uses `SettingAt.novol`, the programs' objects' fact. -/
theorem ctrlSetting {fl : Bool} {ps : List Ast.Program} [Profiles ps] {us : List Lc.Unit} (h : SettingAt fl ps us) :
    ObjsNoVol ps := SettingAt.novol h

def expectOne (env : Environment) (allow : List Name) (n : Name) (frag : String) : CoreM Unit := do
  match violations env allow #[n] with
  | #[msg] => unless (msg.splitOn frag).length > 1 do throwError "{n}: the message '{msg}' does not name {frag}"
  | vs => throwError "{n}: expected one violation, got {vs}"

run_cmd liftCoreM do
  let env ← getEnv
  -- The sweep: no constant outside the allowlist uses the invariant.
  covered
  let ns := swept env allowMods
  unless ns.contains ``step_load_stuck do throwError "the sweep misses step_load_stuck (ExprStuck)"
  let vs := violations env allowMods ns
  unless vs.isEmpty do throwError "{vs.size} uses of the no-volatile-byte invariant outside its modules:\n{"\n".intercalate vs.toList}"
  -- The forbidden set: the invariant's names and wrappers, not the bridge's outputs.
  let F₀ := forbiddenBase env allowMods
  for n in [``InvAt.novol, ``DefOKAt.novol, ``NoVolMem, ``noVolMem_step, ``novol_init_of] do
    unless F₀.contains n do throwError "{n} is not in forbiddenBase"
  let F := forbidden env allowMods
  for n in [``InvAt.novol, ``NoVolMem, ``noVolMem_step, ``novol_init_of, ``NoVolMem.hit, ``InvAt.casesOn,
      ``InvAt.rec] do
    unless F.contains n do throwError "{n} is not forbidden"
  for n in [``SettingAt.novol, ``InvAt, ``InvAt.volAcc, ``InvAt.scopeNoVol, ``InvAt.initRestNoVol,
      ``InvAt.initNoVol, ``VolAccAt, ``LocalNoVol] do
    if F.contains n then throwError "{n} is forbidden"
  -- Controls.
  expectOne env allowMods ``ctrlProj "InvAt.novol"
  expectOne env allowMods `VerifiedCC.Proof.Lower.NoVolSitesTests.ctrlMatch.match_1 "InvAt.casesOn"
  expectOne env allowMods ``ctrlMatch "NoVolMem"
  expectOne env allowMods ``ctrlInst "InvAt.novol"
  expectOne env allowMods ``ctrlCases "InvAt.casesOn"
  unless (violations env allowMods #[``ctrlSetting]).isEmpty do throwError "ctrlSetting is refused"
  -- The walk reaches the real modules.
  expectOne env (allowMods.erase `VerifiedCC.Proof.Lower.Rel) ``InvAt.volAcc "InvAt.novol"
  unless (violations env allowMods #[``InvAt.volAcc]).isEmpty do throwError "InvAt.volAcc (Rel) is checked"

end VerifiedCC.Proof.Lower.NoVolSitesTests
