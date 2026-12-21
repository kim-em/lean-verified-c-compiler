/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Theorems
import Main.Hardening
import VerifiedCC.Proof.Lower.NoVolSitesFixture

/-!
# The main theorems' proofs name the no-volatile-byte invariant only in its own files

The invariant `InvAt.novol` (`IR.NoVolMem`: no block has a volatile
byte) is to be read only in the modules that define, establish, keep and
bridge it (`allowMods`: `IR/Instr/Sem.lean` and `Proof/Lower/NoVol`,
`VolFree`, `Rel`, `InvStep`, `SimEnv`, `SimRet`, `StmtAt`). Every other
site uses the access-level facts `VolAccAt` and `LocalNoVol`
(`VolAccess.lean`), which `Rel.lean` derives from it. So volatile part
(c), c-2a-ii, can replace the invariant, changing the bridge and the
invariant's establishment and preservation in those modules, while the
access sites keep their interfaces.

**Scope.** The modules swept are the import closure (`closure`, from the
modules' recorded imports) of `roots`: `Main.Theorems` and
`Main.Hardening`, the modules of the theorems that discharge the main
statements (`scripts/main-proved.txt`). A module outside that closure
cannot affect a main theorem's proof, so it is out of scope; one inside
it is in scope however it is imported. Of the closure, the compiler's
modules (`VerifiedCC.*`, `Main.*`; the specification imports nothing of
the compiler, `scripts/spec-imports.sh`) outside `allowMods` are swept:
every constant of theirs, its type and its value (`value?` with
`allowOpaque`, so theorems' proofs too), with no name filtered out, so
the compiler's auxiliary constants (`match_N`, `_proof_N`, `_eq_N`,
`_unfold`), instances and the constants a `by` block elaborates into are
walked like any other. Nothing is read but the environment. A constant
fails if it DIRECTLY uses one of `forbidden`:

* `forbiddenBase`: a structure projection (by Lean's projection
  information, not by name) named `novol`, but `SettingAt.novol` (the
  programs' objects' fact, not the memory's): `InvAt.novol`,
  `DefOKAt.novol`; `novol_init_of`; and the constants of `allowMods`
  named `NoVolMem…` or `noVolMem_…` (`IR.NoVolMem`, `noVolMem_step`, …).
* the wrappers: a constant of `allowMods` whose type or value directly
  uses `forbidden`, to a fixed point, of any kind: definition, instance
  or theorem (a `Prop`-valued instance is a theorem), its value or proof
  followed. That closes the escapes through the invariant's own modules:
  a wrapper of `InvAt.novol` with a type that names no forbidden
  constant, `IR.NoVolMem.hit`, and `InvAt.casesOn`/`InvAt.rec` (an
  anonymous-constructor pattern on `InvAt` elaborates into them).
* but `approved`, the bridge's and the invariant's maintenance
  theorems, whose proof is not followed (only their type is): the bridge
  to the access-level facts (`InvAt.volAcc`, `InvAt.scopeNoVol`,
  `InvAt.initRestNoVol`, `InvAt.initNoVol`), the invariant's
  preservation (`InvAt.cstep`, `InvAt.star`) and the lowering's
  correctness from it (`correctAt`). Their types name no forbidden
  constant, which the controls check.

Use is direct, not transitive: an approved theorem reaches the invariant
through its proof.

Controls, through the same functions:
* refused, each with its message: a theorem projecting `InvAt.novol`, an
  instance whose value projects it, a theorem destructuring `InvAt`
  (`obtain`), the auxiliary matcher of a `match` on `InvAt`; and, with
  the wrappers declared as an allowlisted module's (`Policy.extra`), a
  user of a theorem wrapper with a type naming nothing forbidden, a user
  of a second wrapper whose proof uses only the first, and a user of a
  `Prop`-valued instance found by synthesis;
* accepted: a use of `SettingAt.novol`, and of `Unrelated.novol`, a
  theorem named `novol` that is no projection;
* the scope: the closure holds the lowering's deep modules
  (`SimStmtExpr`, `ExprStuck`) and their constants are swept;
  `NoVolSitesFixture.reintroduced`, a projection of `InvAt.novol` in a
  module this one imports but the roots do not, is not swept, and is
  refused once its module is a root;
* the allowlist: `InvAt.volAcc` (`Rel`) is refused once `Rel` is taken
  off it, and the approved theorems are wrappers once not approved.
-/

namespace VerifiedCC.Proof.Lower.NoVolSitesTests

open Lean Elab Command
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Proof.Lower

/-- The modules of the theorems that discharge the main statements. -/
def roots : List Name := [`Main.Theorems, `Main.Hardening]

/-- The modules that define, establish, keep and bridge the invariant. -/
def allowMods : List Name :=
  [`VerifiedCC.IR.Instr.Sem, `VerifiedCC.Proof.Lower.NoVol, `VerifiedCC.Proof.Lower.VolFree,
    `VerifiedCC.Proof.Lower.Rel, `VerifiedCC.Proof.Lower.InvStep, `VerifiedCC.Proof.Lower.SimEnv,
    `VerifiedCC.Proof.Lower.SimRet, `VerifiedCC.Proof.Lower.StmtAt]

/-- The bridge's and the invariant's maintenance theorems: their proofs
are not followed for wrappers. -/
def approved : List Name :=
  [``InvAt.volAcc, ``InvAt.scopeNoVol, ``InvAt.initRestNoVol, ``InvAt.initNoVol, ``InvAt.cstep, ``InvAt.star,
    ``correctAt]

/-- What is allowed: `allowMods`' constants, and, for the controls only,
`extra`, constants judged as an allowlisted module's. -/
structure Policy where
  allowMods : List Name
  approved : List Name
  extra : List Name := []

def policy : Policy := { allowMods, approved }

/-- This module (its own constants have no module index). -/
def selfMod : Name := `VerifiedCC.Proof.Lower.NoVolSitesTests

def modOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD selfMod

def Policy.allows (P : Policy) (env : Environment) (n : Name) : Bool :=
  P.allowMods.contains (modOf env n) || P.extra.contains n

/-- The import closure of `rs`, from the modules' recorded imports. -/
def closure (env : Environment) (rs : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := rs
  while true do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      if let some i := env.getModuleIdx? m then
        for imp in env.header.moduleData[i.toNat]!.imports do todo := imp.module :: todo
  return seen

def lastStr : Name → String
  | .str _ s => s
  | _ => ""

/-- The constants `ci` directly uses: of its type and, if `value`, of its
value (a theorem's proof included). -/
def usesOf (ci : ConstantInfo) (value : Bool) : Array Name :=
  if value then ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  else ci.type.getUsedConstants

/-- The invariant's own constants (`forbiddenBase` in the module doc). -/
def forbiddenBase (env : Environment) (P : Policy) : NameSet := Id.run do
  let mut F : NameSet := {}
  for (n, _) in env.constants.toList do
    let s := lastStr n
    if (s == "novol" && (env.getProjectionFnInfo? n).isSome && n != ``SettingAt.novol) || n == ``novol_init_of
        || (P.allowMods.contains (modOf env n) && (s.startsWith "NoVolMem" || s.startsWith "noVolMem_")) then
      F := F.insert n
  return F

/-- `forbiddenBase` with the wrappers of what `P` allows, to a fixed point. -/
def forbidden (env : Environment) (P : Policy) : NameSet := Id.run do
  let cands := env.constants.toList.filter fun (n, _) => P.allows env n
  let mut F := forbiddenBase env P
  let mut changed := true
  while changed do
    changed := false
    for (n, ci) in cands do
      if F.contains n then continue
      if (usesOf ci !(P.approved.contains n)).any F.contains then
        F := F.insert n
        changed := true
  return F

/-- The violation of `n`, if it directly uses `F`: its forbidden
dependencies, each once. -/
def violation (env : Environment) (F : NameSet) (n : Name) : Option String := do
  let ci ← env.find? n
  let bad := ((usesOf ci true).filter F.contains).toList.eraseDups
  if bad.isEmpty then none
  else some s!"{n} ({modOf env n}) directly uses {bad}"

/-- The constants of the compiler's modules of the closure of `rs` that
`P` does not allow. -/
def swept (env : Environment) (P : Policy) (rs : List Name) : Array Name := Id.run do
  let C := closure env rs
  let mut out := #[]
  for (n, _) in env.constants.toList do
    let m := modOf env n
    if C.contains m && ((`VerifiedCC).isPrefixOf m || (`Main).isPrefixOf m) && !P.allows env n then
      out := out.push n
  return out

/-- The violations among `ns` (no constant `P` allows is checked). -/
def violations (env : Environment) (P : Policy) (ns : Array Name) : Array String :=
  let F := forbidden env P
  ns.filterMap fun n => if P.allows env n then none else violation env F n

/-! ### Controls -/

/-- Projects `InvAt.novol`. -/
theorem ctrlProj {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → NoVolMem m := h.novol

/-- A `match` on `InvAt`, which the compiler elaborates into the
auxiliary matcher `ctrlMatch.match_1`, which uses `InvAt.casesOn` (and
`ctrlMatch`'s own value names the field's type, `NoVolMem`, in the
matcher's motive). -/
def ctrlMatch {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) : Nat :=
  match h with
  | ⟨_, _, _, _, _, _, _⟩ => 0

/-- A class holding the invariant, for the instance controls. -/
class HasInv (fl : Bool) (ps : List Ast.Program) [Profiles ps] (s : C.State) : Prop where
  inv : InvAt fl ps s

/-- An instance (a definition) whose value projects it. -/
instance ctrlInst {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} [h : HasInv fl ps s] :
    Nonempty (PLift (InvAt fl ps s ∧ ∀ m, memOf s = some m → NoVolMem m)) := ⟨⟨h.inv, h.inv.novol⟩⟩

/-- Destructures `InvAt`, reaching the field without its name. -/
theorem ctrlCases {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k := by
  obtain ⟨-, -, -, -, -, -, hn⟩ := h
  exact hn

/-- Uses `SettingAt.novol`, the programs' objects' fact. -/
theorem ctrlSetting {fl : Bool} {ps : List Ast.Program} [Profiles ps] {us : List Lc.Unit} (h : SettingAt fl ps us) :
    ObjsNoVol ps := SettingAt.novol h

/-- A theorem named `novol` that is no projection ... -/
theorem Unrelated.novol : True := trivial

/-- ... and a use of it. -/
theorem ctrlUnrelated : True := Unrelated.novol

/-- A wrapper whose type names nothing forbidden (`NoVolMem` unfolded)
and whose proof projects `InvAt.novol` ... -/
theorem ctrlWrap1 {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k := h.novol

/-- ... a second whose proof uses only the first ... -/
theorem ctrlWrap2 {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k := ctrlWrap1 h

/-- ... and a user of the second. -/
theorem ctrlWrapUser {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) (m : C.Mem)
    (hm : memOf s = some m) : ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k := ctrlWrap2 h m hm

/-- A `Prop`-valued class of the unfolded fact ... -/
class NoVolOf (fl : Bool) (ps : List Ast.Program) [Profiles ps] (s : C.State) : Prop where
  out : ∀ m, memOf s = some m → ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k

/-- ... an instance of it (a theorem) whose proof projects `InvAt.novol` ... -/
instance ctrlPropInst {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} [h : HasInv fl ps s] :
    NoVolOf fl ps s := ⟨h.inv.novol⟩

/-- ... and a user that synthesis gives it. -/
theorem ctrlInstUser {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} [HasInv fl ps s] :
    ∀ m, memOf s = some m → ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k :=
  NoVolOf.out (fl := fl) (ps := ps)

/-- The controls' wrappers, judged as an allowlisted module's. -/
def ctrlPolicy : Policy :=
  { policy with extra := [``ctrlWrap1, ``ctrlWrap2, ``ctrlPropInst, ``HasInv, ``HasInv.inv, ``HasInv.mk, ``NoVolOf,
      ``NoVolOf.out, ``NoVolOf.mk] }

def expectOne (env : Environment) (P : Policy) (n : Name) (frag : String) : CoreM Unit := do
  match violations env P #[n] with
  | #[msg] => unless (msg.splitOn frag).length > 1 do throwError "{n}: the message '{msg}' does not name {frag}"
  | vs => throwError "{n}: expected one violation, got {vs}"

run_cmd liftCoreM do
  let env ← getEnv
  -- The sweep: no constant of the closure outside the allowlist uses the invariant.
  let ns := swept env policy roots
  let vs := violations env policy ns
  unless vs.isEmpty do
    throwError "{vs.size} declarations directly use the no-volatile-byte invariant outside its modules:\n{"\n".intercalate vs.toList}"
  -- The scope: the closure is the main theorems', the lowering's deep modules in it.
  let C := closure env roots
  for m in [`Main.Compose, `VerifiedCC.Proof.Lower.Final, `VerifiedCC.Proof.Lower.SimStmtExpr,
      `VerifiedCC.Proof.Lower.ExprStuck, `VerifiedCC.Proof.Lower.Rel] do
    unless C.contains m do throwError "the closure misses {m}"
  for n in [``expr_dispatch, ``step_load_stuck, `VerifiedCC.Main.compile_refines] do
    unless ns.contains n do throwError "the sweep misses {n}"
  if C.contains `VerifiedCC.Proof.Lower.NoVolSitesFixture then throwError "the closure holds the fixture"
  if ns.contains ``NoVolSitesFixture.reintroduced then throwError "the sweep holds the fixture"
  match violations env policy (swept env policy (roots ++ [`VerifiedCC.Proof.Lower.NoVolSitesFixture])) with
  | #[msg] => unless (msg.splitOn "NoVolSitesFixture.reintroduced").length > 1 && (msg.splitOn "InvAt.novol").length > 1 do
      throwError "the fixture's violation is '{msg}'"
  | vs => throwError "with the fixture a root: expected one violation, got {vs}"
  -- Wrappers through proofs and values, and a proof instance found by synthesis.
  unless env.find? ``ctrlPropInst matches some (.thmInfo _) do throwError "ctrlPropInst is no theorem"
  let Fc := forbidden env ctrlPolicy
  for n in [``ctrlWrap1, ``ctrlWrap2, ``ctrlPropInst] do
    unless Fc.contains n do throwError "{n} is not a wrapper"
  expectOne env ctrlPolicy ``ctrlWrapUser "ctrlWrap2"
  expectOne env ctrlPolicy ``ctrlInstUser "ctrlPropInst"
  -- The forbidden set: the invariant's names and wrappers, not the approved theorems.
  let F₀ := forbiddenBase env policy
  for n in [``InvAt.novol, ``DefOKAt.novol, ``NoVolMem, ``noVolMem_step, ``novol_init_of] do
    unless F₀.contains n do throwError "{n} is not in forbiddenBase"
  for n in [``SettingAt.novol, ``Unrelated.novol] do
    if F₀.contains n then throwError "{n} is in forbiddenBase"
  let F := forbidden env policy
  for n in [``NoVolMem.hit, ``InvAt.casesOn, ``InvAt.rec] do
    unless F.contains n do throwError "{n} is not forbidden"
  for n in [``SettingAt.novol, ``InvAt, ``VolAccAt, ``LocalNoVol] ++ approved do
    if F.contains n then throwError "{n} is forbidden"
  for n in approved do
    unless env.find? n matches some (.thmInfo _) && allowMods.contains (modOf env n) do
      throwError "{n} is no theorem of the allowlisted modules"
  let F' := forbidden env { policy with approved := [] }
  for n in approved do
    unless F'.contains n do throwError "{n} is approved but its proof uses nothing forbidden"
  -- Controls.
  expectOne env policy ``ctrlProj "InvAt.novol"
  expectOne env policy `VerifiedCC.Proof.Lower.NoVolSitesTests.ctrlMatch.match_1 "InvAt.casesOn"
  expectOne env policy ``ctrlMatch "NoVolMem"
  expectOne env policy ``ctrlInst "InvAt.novol"
  -- Each forbidden dependency once (`ctrlInst` names `NoVolMem` in its type and its value).
  match violations env policy #[``ctrlInst] with
  | #[msg] => unless (msg.splitOn "VerifiedCC.IR.NoVolMem").length == 2 do throwError "ctrlInst: '{msg}' repeats a dependency"
  | vs => throwError "ctrlInst: {vs}"
  expectOne env policy ``ctrlCases "InvAt.casesOn"
  for n in [``ctrlSetting, ``ctrlUnrelated] do
    unless (violations env policy #[n]).isEmpty do throwError "{n} is refused"
  -- The allowlist is applied by module.
  expectOne env { policy with allowMods := allowMods.erase `VerifiedCC.Proof.Lower.Rel } ``InvAt.volAcc "InvAt.novol"
  unless (violations env policy #[``InvAt.volAcc]).isEmpty do throwError "InvAt.volAcc (Rel) is checked"

end VerifiedCC.Proof.Lower.NoVolSitesTests
