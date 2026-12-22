/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main
import CompiledLoadedTests
import Driver.CLinkCheck
import VerifiedCC.Target.OpenVolTests
import VerifiedCC.Proof.Lower.VolWholeTests

/-!
# The chain's volatile-range facts are general (volatile part (c), c-2b-i)

`Main.vols_in` and `Main.vols_correspond` (the layout's volatile bytes
lie in the units' objects, and one inside a startup block, at its
symbol's address, is a volatile byte of the block)
used to be proved from the emptiness of the link's volatile ranges
(`Proof.Iface.vols_of`, through the removed `Main.ifaceOf_vols`). They
are now proved from what each volatile entry of the lowered units'
interface is (`Proof.Iface.volsOf_mem`: a lowered global, so of its own
type's size) and the link (`Main.volEntry_of`), whatever the entries.

* **The dependency check**, in the environment of the whole `Main`:
  `volEntry_of`, `vols_in`, `vols_correspond` and `volHit_initBlock`
  reach no `Proof.Iface.vols_of`, following the constants of the
  project's modules (`VerifiedCC.*` and `Main.*`, `opaque` bodies
  included), and `Main.ifaceOf_vols` is gone. Positive controls that the
  walk follows imported modules: `vols_in` reaches `volEntry_of` and
  `Proof.Iface.volsOf_mem`, `vols_correspond` reaches `volHit_initBlock`,
  and the lowering theorem `Proof.Lower.lower_lcOk` reaches the
  lowering's refusal (`Proof.Iface.global_noVol`, which the pipeline's
  totality proof still uses through it until c-2c; the four roots above
  do not). The coverage of the volatile objects (c-2b-ii):
  `volsCoveredAt_of_volScope` reaches no `global_noVol` and reaches the
  shape lemmas (`VolWhole.volatileAt_of_volScope`,
  `hasLeaf_of_compat_volScope`, `typedSize_of_compat_volScope`), and
  `volsCovered` reaches it and the gate's one fact
  (`Proof.Iface.global_volScope`, proved from the refusal until c-2c). Negative
  controls: a theorem built from `vols_of`, directly or only through an
  `opaque` body, is refused, and so is an imported module's `opaque`
  declaration built from it (`VolWholeTests.hidesVolsOf`).
* **A concrete link with a volatile range**: the compiled link of
  `CompiledLoadedTests` (`ccL'`), loaded with an interface that lists
  `f`'s label as volatile with the size the link's symbol table gives
  `f` (46 bytes), has one range, at the label's linked address
  (`Open.volRangesOf` reads the image's `Image.addr`), and the layout
  gives the symbol `f` (`Emit.symName`) that address; the link is
  loaded with that interface (`Open.LinkLoaded`). This checks the
  range and label mapping against the symbol table's extent; it is not
  an instance of `vols_in`, whose units' symbols (`Bridge.symsOf`) give
  a function a one-byte extent. No unit compiles a volatile global yet
  (the lowering refuses one), so the whole of `volEntry_of`'s chain, from
  the pipeline, has no concrete instance with a nonempty range until
  c-2c.
* **An internal symbol's range** (evaluated, `#guard`: emission's checked
  objects do not reduce in the kernel): two emitted units, tagged `a`
  and `b`, each defining an internal `k`, linked; the range of `b.k` is
  at the address the layout gives unit 1's `k`, not unit 0's.
* **The startup blocks** (`volHit_initBlock`) on a well-formed link
  (`wfCheck_sound`): every byte of any startup block of an object defined
  in one unit and declared volatile in another, and of one no unit
  defines, is volatile (`Block.VolBits`), from the admitted shape
  (`volScopeB`) of one declaration (`volsCoveredAt_of_volScope`); and so
  is every byte of the block of an object declared `volatile unsigned
  int x[2]` in one unit and, unused, `volatile enum E x[2]` in another
  (an enumerated type `coversB` refuses). `volScopeB`'s accepted and
  refused shapes are decided, the depth bound at 255 and 256.
-/

namespace VerifiedCC.VolsTests

open Lean Elab Command
open VerifiedCC.Target VerifiedCC.Backend VerifiedCC.Compile.CompiledLoadedTests

/-! ### The dependency check -/

/-- The constants reachable from `todo`: those used by the type and the
value (an `opaque` body included) of every declaration of the project's
modules (`VerifiedCC.*`, `Main.*`) reached. A constant of `stop` is
recorded as reached, but neither its type nor its value is walked. -/
partial def reach (todo : List Name) (seen : NameSet) (stop : List Name := []) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← reach rest seen stop
    let seen := seen.insert n
    -- A constant of `stop` is reached but not walked into.
    if stop.contains n then return ← reach rest seen stop
    let env ← getEnv
    let inProject := match env.getModuleIdxFor? n with
      | some i =>
        let m := env.header.moduleNames[i.toNat]!
        (`VerifiedCC).isPrefixOf m || (`Main).isPrefixOf m
      | none => true
    unless inProject do return ← reach rest seen stop
    let more := match env.find? n with
      | some ci => ci.type.getUsedConstants.toList ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      | none => []
    reach (more ++ rest) seen stop

/-- Why `n` fails the check, if it does: it reaches a constant of
`avoid`, or misses one of `need`, the walk not entering the constants
of `stop` (`n` itself is exempt from `stop`, though, like every
constant, walked only if it is of the project's modules). -/
def fault (n : Name) (avoid : List Name) (need : List Name := []) (stop : List Name := []) :
    CoreM (Option String) := do
  unless (← getEnv).contains n do return some s!"unknown constant {n}"
  let s ← reach [n] {} (stop.filter (· != n))
  for b in avoid do
    if s.contains b then return some s!"{n} depends on {b}"
  for g in need do
    unless s.contains g do
      return some (if stop.isEmpty then s!"{n} does not use {g}"
        else s!"{n} does not reach {g} with the walk stopped at {stop}")
  return none

/-- Fail if `n` reaches a constant of `avoid` or misses one of `need`,
with the walk stopped at `stop` (`fault`). -/
def checkDeps (n : Name) (avoid : List Name) (need : List Name := []) (stop : List Name := []) :
    CommandElabM Unit := liftCoreM do
  if let some e ← fault n avoid need stop then throwError e

/-- Fail unless `checkDeps n avoid [] stop` throws, with the message `why`. -/
def rejects (n : Name) (avoid : List Name) (why : String) (stop : List Name := []) : CommandElabM Unit := do
  let thrown ← try checkDeps n avoid [] stop; pure none catch e => pure (some (← e.toMessageData.toString))
  match thrown with
  | some e => unless e = why do throwError "{n} is refused, but not as expected: {e}"
  | none => throwError "{n} is accepted, but should be refused: {why}"

/-- The emptiness of the lowered units' volatile ranges. -/
def emptiness : List Name := [``Proof.Iface.vols_of]

/-- Names the coverage lemma and the gate's fact, but proves `VolsCovered`
from the lowering's refusal of every volatile global. -/
theorem volsCoveredViaNoVol {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} : Main.VolsCovered units :=
  let _a := @Main.volsCoveredAt_of_volScope
  let _b := @Proof.Iface.global_volScope
  fun _ _ _ _ _ _ _ hgy hv _ => absurd hv (by rw [Proof.Iface.global_noVol hgy]; decide)

/-- Uses the emptiness directly. -/
theorem usesVolsOf : True := by have := @Proof.Iface.vols_of; trivial

/-- Uses the emptiness in an `opaque` body only. -/
opaque hidesVolsOf : Nat := let _h := @Proof.Iface.vols_of; 0

/-- Reaches the emptiness only through `hidesVolsOf`'s body. -/
theorem viaOpaque : hidesVolsOf = hidesVolsOf := rfl

run_cmd do
  checkDeps ``Main.volEntry_of (``Proof.Iface.global_noVol :: emptiness)
  checkDeps ``Main.vols_in (``Proof.Iface.global_noVol :: emptiness) [``Main.volEntry_of, ``Proof.Iface.volsOf_mem]
  checkDeps ``Main.vols_correspond (``Proof.Iface.global_noVol :: emptiness) [``Main.volHit_initBlock]
  checkDeps ``Main.volHit_initBlock (``Proof.Iface.global_noVol :: emptiness)
  -- The coverage of the admitted volatile objects comes from their shape
  -- (`volScopeB`) and the link's compatibility, not the lowering's refusal
  -- of every volatile global: only `global_volScope`, the gate's one fact
  -- (proved from that refusal until c-2c's gate), reaches it.
  checkDeps ``Main.volsCoveredAt_of_volScope (``Proof.Iface.global_noVol :: emptiness)
    [``Proof.Lower.VolWhole.volatileAt_of_volScope, ``Proof.Lower.VolWhole.hasLeaf_of_compat_volScope,
      ``Proof.Lower.VolWhole.typedSize_of_compat_volScope]
  -- `volsCovered` reaches `global_noVol` only through `global_volScope`
  -- (not walked into): the c-2c gate re-proves that lemma alone.
  checkDeps ``Main.volsCovered (``Proof.Iface.global_noVol :: emptiness)
    [``Main.volsCoveredAt_of_volScope, ``Proof.Iface.global_volScope] [``Proof.Iface.global_volScope]
  -- Negative control: a proof that names both but uses the refusal itself.
  rejects ``volsCoveredViaNoVol [``Proof.Iface.global_noVol]
    "VerifiedCC.VolsTests.volsCoveredViaNoVol depends on VerifiedCC.Proof.Iface.global_noVol"
    [``Proof.Iface.global_volScope]
  if (← getEnv).contains `VerifiedCC.Main.ifaceOf_vols then throwError "Main.ifaceOf_vols is still there"
  rejects ``usesVolsOf emptiness
    "VerifiedCC.VolsTests.usesVolsOf depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``viaOpaque emptiness
    "VerifiedCC.VolsTests.viaOpaque depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``Proof.Lower.VolWholeTests.hidesVolsOf emptiness
    "VerifiedCC.Proof.Lower.VolWholeTests.hidesVolsOf depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``Proof.Lower.lower_lcOk [``Proof.Iface.global_noVol]
    "VerifiedCC.Proof.Lower.lower_lcOk depends on VerifiedCC.Proof.Iface.global_noVol"

/-! ### A concrete link with a volatile range -/

/-- The size the link's symbol table records for `f` (`0` if none). -/
def fSize : Nat := ((ccL'.symbols.find? (·.name == "f")).map (·.size)).getD 0

/-- The link's symbol table gives `f` 46 bytes. -/
theorem symSize_f : fSize = 46 := by decide

/-- `ccF`, with `f`'s label volatile, of the size the symbol table gives `f`. -/
def volF : Open.Iface := { ccF with vols := [("f", fSize)] }

/-- The layout of the link loaded with `volF` (no emitted objects are
needed for a symbol of external linkage, `Emit.symName`). -/
def volFL : Bridge.FlatLayout := X64.Emit.layout ccL' [] ccSt volF

/-- One range, at `f`'s linked address, of 46 bytes. -/
theorem volFL_vols : volFL.vols = [(0x401000, 0x401000 + 46)] := by
  show Open.volRangesOf ccL' ccSt volF = _
  simp only [Open.volRangesOf, volF, ccF, List.filterMap_cons, List.filterMap_nil, cc_addr, cc_addrs.1,
    Option.map_some, symSize_f]
  rfl

/-- The symbol `f` is at the range's start. -/
theorem volFL_f : volFL.symAddr ⟨none, "f"⟩ = some 0x401000 := by
  show (ccL'.addr "f").map (·.toBitVec.toNat) = _
  rw [cc_addrs.1]; rfl

/-- **The range and label mapping on the concrete link**: each volatile
byte is in `f`'s extent as the symbol table gives it, at the address the
layout gives the symbol `f`. -/
theorem volFL_in : ∀ x, volFL.volB x = true →
    ∃ s n a, (s, n) ∈ [((⟨none, "f"⟩ : C.Sym), fSize)] ∧ volFL.symAddr s = some a ∧ a ≤ x ∧ x < a + n := by
  intro x h
  simp only [Bridge.FlatLayout.volB, volFL_vols, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq] at h
  exact ⟨_, _, _, List.mem_singleton_self _, volFL_f, h.1, by rw [symSize_f]; exact h.2⟩

/-- The range is nonempty: its first and last bytes are volatile, the
byte past it is not. -/
theorem volFL_bytes : volFL.volB 0x401000 = true ∧ volFL.volB (0x401000 + 45) = true ∧
    volFL.volB (0x401000 + 46) = false := by
  simp [Bridge.FlatLayout.volB, volFL_vols]

/-- The loader assumption holds with `volF` (`f`'s extent is in our
`.text` piece, and `volsFit` holds since the interface declares no objects), so the fixture is
a loaded link with a volatile range. -/
theorem volF_loaded : Open.LinkLoaded ccL' ccSt volF ccState where
  link := cc_link_loaded
  boundary := cc_loaded'.boundary
  objsFit := by decide +kernel
  volsFit := by decide +kernel
  declsFit := by decide +kernel

/-! ### An internal symbol's range, in two units with one name

Two emitted units, tagged `a` and `b`, each define an internal object
`k` (labels `a.k` and `b.k`), linked one after the other. An interface
listing `b.k` as volatile gives one range, at the address the layout
gives unit 1's `k` (`Emit.symName` with unit 1's tag), not unit 0's. -/

def kUnit : X64.Mx.Unit where
  target := "x86_64-linux"
  globals := [
    { name := { name := "k", internal := true }, size := 4, align := 4, readOnly := false,
      init := some #[.int 4 7] }]
  decls := []
  funcs := []

def kOpts (tag : String) : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := tag, profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- `b.k` is volatile, of 4 bytes. -/
def kF : Open.Iface := { extNames := [], objs := [], objAligns := [], vols := [("b.k", 4)] }

#guard match X64.emit (kOpts "a") kUnit X64.place, X64.emit (kOpts "b") kUnit X64.place with
  | .ok o0, .ok o1 =>
    let comp (o : X64.Obj) (b : Nat) := o.component ((List.range o.sections.length).map fun i => b + 0x1000 * i)
    match Link.link [comp o0 0x402000, comp o1 0x404000, ccEnv] VerifiedCC.Target.LinkTests.envRetL .exe with
    | .ok L =>
      let FL := X64.Emit.layout L [o0, o1] ccSt kF
      match FL.symAddr ⟨some 0, "k"⟩, FL.symAddr ⟨some 1, "k"⟩ with
      | some a0, some a1 => a0 != a1 && FL.vols == [(a1, a1 + 4)] && FL.volB a1 && FL.volB (a1 + 3) &&
          !FL.volB (a1 + 4) && !FL.volB a0
      | _, _ => false
    | .error _ => false
  | _, _ => false

/-! ### The startup blocks of volatile objects (`volHit_initBlock`)

A well-formed link (`wfCheck_sound`) of two units: unit 0 defines
`volatile int r;` (tentatively) and declares, without defining it,
`volatile int e`, which it uses (`volatile int *p = &e;`) and no unit
defines; unit 1 declares, without defining it, `volatile int r`. Every byte of any startup block of `r` is volatile,
from unit 1's declaration (`objUnit`: the definition's type is
compatible, so volatile too), and so is every byte of any startup block
of `e` (`objEnv`: the environment's object, of the declaration's size).
The coverage premise (`VolsCoveredAt`) comes from one declaration's
admitted shape (`volsCoveredAt_of_volScope`, `volScopeB` decided). -/

open VerifiedCC.Target.OpenVolTests (gv volIntTy) in
def rS : C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ VerifiedCC.Target.OpenTests.prog #[] with globals := #[gv "r" volIntTy .external .tentative,
        gv "e" volIntTy .external .declaration,
        { gv "p" (.mk (.pointer volIntTy) {} none) .external .definition with
          init := some { typed := .zero, flat := #[.addr "e" 0] } }] },
      { VerifiedCC.Target.OpenTests.prog #[] with globals := #[gv "r" volIntTy .external .declaration] }] }

theorem rS_wf : rS.WF := Driver.CLinkCheck.wfCheck_sound (by decide +kernel)

open VerifiedCC.Target.OpenVolTests (gv volIntTy) in
/-- Every byte of a startup block of `r` (defined in unit 0) is volatile, from unit 1's declaration. -/
theorem r_block {blk : C.Block} (hib : C.InitBlock rS ⟨none, "r"⟩ blk) {i : Nat} (hi : i < blk.size) :
    blk.VolBits i 1 (fun _ => 255) :=
  have hd := Proof.Lower.VolFree.mem_objDecls (u := 1) (P := rS.units[1]) rfl (List.mem_of_getElem? (i := 0) rfl)
  Main.volHit_initBlock rS_wf (by decide +kernel) hib hd
    (Main.volsCoveredAt_of_volScope rS_wf (by decide +kernel) hd (by decide) (by decide)) hi

open VerifiedCC.Target.OpenVolTests (gv volIntTy) in
/-- Every byte of a startup block of `e` (no unit defines it) is volatile. -/
theorem e_block {blk : C.Block} (hib : C.InitBlock rS ⟨none, "e"⟩ blk) {i : Nat} (hi : i < blk.size) :
    blk.VolBits i 1 (fun _ => 255) :=
  have hd := Proof.Lower.VolFree.mem_objDecls (u := 0) (P := rS.units[0]) rfl (List.mem_of_getElem? (i := 1) rfl)
  Main.volHit_initBlock rS_wf (by decide +kernel) hib hd
    (Main.volsCoveredAt_of_volScope rS_wf (by decide +kernel) hd (by decide) (by decide)) hi

/-- The two branches are the ones exercised: `r` has a definition, `e` none. -/
theorem rS_defs : (rS.objDefs ⟨none, "r"⟩).length = 1 ∧ rS.objDefs ⟨none, "e"⟩ = [] := by decide +kernel

/-! ### A compatible declaration of an enumerated type (`volsCoveredAt_of_volScope`)

Unit 0 declares, without defining it, `volatile unsigned int x[2]`,
and uses it: its
definition `p`, a `volatile unsigned int *` (8-byte aligned), has a
flattened initialiser holding `x`'s address, which makes `x` used
(`C.usedSyms`, which reads the flattened initialiser's addresses and
the typed one's names). This is a synthetic fixture for the link's
checks (`wfCheck`), not an elaborated unit: its reference to `x` is in
the flattened initialiser, the typed one is left `.zero`, and the link
check does not ask the two to agree. Unit 1 declares, without
defining it, `volatile enum E x[2]`, which it does not use, for a complete `enum E` whose
compatible integer type is `unsigned int` (C17 6.7.2.2p4). No unit
defines `x`, so its startup block may have unit 1's type
(`InitBlock.objEnv`; `xEnumBlk` is such a block). The slice's type check
of a global (`Slice.checkGlobal`) is not run on that unused declaration,
though `wfCheck` compares it with unit 0's; `Compile.coversB` accepts it
(a complete enumerated type has its compatible type's `objSize`, C17
6.7.2.2p4), and every byte of it is volatile, also from unit 0's
admitted type (`volScopeB`) and the declarations' compatibility. Unit 2 declares, unused and without
defining it, `volatile unsigned int x[]` (compatible, C17 6.7.6.2p6), which has no size, so
no block has its type and the coverage asks nothing of it. -/

/-- `volatile unsigned int`, and an array of two of them. -/
def volUIntTy : LeanCFrontend.Ast.QualType := .mk (.int .uint) { volatile := true } none
def volUIntArr : LeanCFrontend.Ast.QualType := .mk (.array volUIntTy (.fixed 2)) {} none
/-- `volatile unsigned int []`. -/
def volUIntInc : LeanCFrontend.Ast.QualType := .mk (.array volUIntTy .incomplete) {} none
/-- `volatile enum E`, `enum E` entry 0 of unit 1's table, and an array of two. -/
def volEnumArr : LeanCFrontend.Ast.QualType := .mk (.array (.mk (.enum 0) { volatile := true } none) (.fixed 2)) {} none

/-- `enum E { A };`, complete, of compatible type `unsigned int`. -/
def enumE : LeanCFrontend.Ast.EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }

open VerifiedCC.Target.OpenVolTests (gv) in
def eS : C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ VerifiedCC.Target.OpenTests.prog #[] with globals := #[gv "x" volUIntArr .external .declaration,
        { gv "p" (.mk (.pointer volUIntTy) {} none) .external .definition with
          align := 8, init := some { typed := .zero, flat := #[.addr "x" 0] } }] },
      { VerifiedCC.Target.OpenTests.prog #[] with
        enums := #[enumE],
        globals := #[gv "x" volEnumArr .external .declaration] },
      { VerifiedCC.Target.OpenTests.prog #[] with globals := #[gv "x" volUIntInc .external .declaration] }] }

theorem eS_wf : eS.WF := Driver.CLinkCheck.wfCheck_sound (by decide +kernel)

/-- Unit 1's declaration has a size (its unit's enum table gives `E` one)
and `coversB` accepts it, with its own unit's table; with an empty table
it would not (the enumerated element has no `objSize` then). -/
example : (C.typedSize eS.target (eS.comps 1) (eS.enums 1) volEnumArr.ty).isSome = true ∧
    Compile.coversB eS.target (eS.comps 1) (eS.enums 1) Compile.constCoverFuel volEnumArr = true ∧
    Compile.coversB eS.target (eS.comps 1) #[] Compile.constCoverFuel volEnumArr = false := by decide +kernel

/-- Unit 2's declaration of unknown length has no size. -/
example : C.typedSize eS.target (eS.comps 2) (eS.enums 2) volUIntInc.ty = none := by decide

/-- Every byte of a startup block of `x`, whichever declaration's type it has, is volatile. -/
theorem x_block {blk : C.Block} (hib : C.InitBlock eS ⟨none, "x"⟩ blk) {i : Nat} (hi : i < blk.size) :
    blk.VolBits i 1 (fun _ => 255) :=
  have hd := Proof.Lower.VolFree.mem_objDecls (u := 0) (P := eS.units[0]) rfl (List.mem_of_getElem? (i := 0) rfl)
  Main.volHit_initBlock eS_wf (by decide +kernel) hib hd
    (Main.volsCoveredAt_of_volScope eS_wf (by decide +kernel) hd (by decide) (by decide)) hi

/-- A startup block of `x` with unit 1's enumerated type: the
environment's object (`InitBlock.objEnv`), of the declarations' 8 bytes. -/
def xEnumBlk : C.Block :=
  { size := 8, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .env, ty := eS.declTy 1 volEnumArr }

theorem xEnumBlk_init : C.InitBlock eS ⟨none, "x"⟩ xEnumBlk := by
  have h8 : ∀ d ∈ eS.objDecls ⟨none, "x"⟩,
      C.objSize eS.target (eS.comps d.1) (eS.enums d.1) d.2.type.ty = some 8 ∨ C.objSize eS.target (eS.comps d.1) (eS.enums d.1) d.2.type.ty = none := by
    decide +kernel
  refine C.InitBlock.objEnv (u := 0)
    (Proof.Lower.VolFree.mem_objDecls (u := 0) (P := eS.units[0]) rfl (List.mem_of_getElem? (i := 0) rfl))
    (by decide +kernel) (fun d hd n hn => ?_) rfl (by decide +kernel) (by decide +kernel) rfl (by decide)
    ⟨_, Proof.Lower.VolFree.mem_objDecls (u := 1) (P := eS.units[1]) rfl (List.mem_of_getElem? (i := 0) rfl),
      rfl, by decide +kernel⟩
  rcases h8 d hd with h | h <;> rw [h] at hn <;> cases hn
  rfl

/-- Its type is unit 1's enumerated declaration's, and its last byte is volatile. -/
example : xEnumBlk.ty = eS.declTy 1 volEnumArr ∧ xEnumBlk.VolBits 7 1 (fun _ => 255) :=
  ⟨rfl, x_block xEnumBlk_init (by decide)⟩

open VerifiedCC.Target.OpenVolTests (gv) in
/-- Every bit of it is volatile (`Block.VolatileAt`, not only one bit of
each byte as `Block.VolBits` asks): here the last bit of the last byte,
from the coverage of unit 1's declaration. -/
example : xEnumBlk.VolatileAt 7 7 := by
  have hd0 := Proof.Lower.VolFree.mem_objDecls (L := eS) (u := 0) (P := eS.units[0]) rfl (List.mem_of_getElem? (i := 0) rfl)
  have hd1 := Proof.Lower.VolFree.mem_objDecls (L := eS) (u := 1) (P := eS.units[1]) rfl (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨n, hn, -, hva⟩ := Main.volsCoveredAt_of_volScope eS_wf (by decide +kernel) hd0 (by decide) (by decide)
    _ hd1 (by decide +kernel)
  have h8 : n = 8 := by
    have : C.typedSize eS.target (eS.comps 1) (eS.enums 1) volEnumArr.ty = some 8 := by decide +kernel
    exact Option.some.inj (hn.symm.trans this)
  subst h8
  exact ⟨by decide, hva 7 (by decide) 7 (by decide)⟩

/-! ### What `volScopeB` admits

Accepted: a non-enumerated integer (`.int`) and a pointer scalar
(`int * volatile`, `void * volatile`), arrays of fixed length of them
(an array of `int * volatile` included), arrays of arrays, and a plain
`int` (the shape alone: the volatile part is `hasVolatile`'s). Refused: a structure or union type (`.composite`, whatever its
table entry: `volScopeB` reads no table; the motivating case is a union
whose members are all unnamed bit-fields, with bytes with no leaf), an
array of unknown (`volatile int a[]`), variable or unspecified
(`[*]`) length, an enumerated, floating, complex and atomic scalar, and
a spine too long for the fuel, which counts each array and the scalar:
255 arrays around `volatile int` pass at `constCoverFuel` (256), 256 do not. -/

open VerifiedCC.Target.OpenVolTests (volIntTy volArrTy) in
example : Compile.volScopeB Compile.constCoverFuel volIntTy = true ∧
    Compile.volScopeB Compile.constCoverFuel volArrTy = true ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.array volArrTy (.fixed 3)) {} none) = true ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.pointer (.mk (.int .int) {} none)) { volatile := true } none) = true ∧
    Compile.volScopeB Compile.constCoverFuel
      (.mk (.array (.mk (.pointer (.mk (.int .int) {} none)) { volatile := true } none) (.fixed 4)) {} none) = true ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.pointer (.mk .void {} none)) { volatile := true } none) = true ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.int .int) {} none) = true := by
  decide

/-- `n` nested arrays of one element around `volatile int`. -/
def nest : Nat → LeanCFrontend.Ast.QualType
  | 0 => .mk (.int .int) { volatile := true } none
  | n + 1 => .mk (.array (nest n) (.fixed 1)) {} none

open VerifiedCC.Target.OpenVolTests (volIntTy) in
example : Compile.volScopeB Compile.constCoverFuel (.mk (.composite 0) { volatile := true } none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.array volIntTy .incomplete) {} none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.array volIntTy (.variable "n")) {} none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.array volIntTy .unspecified) {} none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.complex .double) { volatile := true } none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.enum 0) { volatile := true } none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.float .double) { volatile := true } none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (.mk (.atomic (.int .int) 4 4) { volatile := true } none) = false ∧
    Compile.volScopeB Compile.constCoverFuel (nest 255) = true ∧
    Compile.volScopeB Compile.constCoverFuel (nest 256) = false := by
  decide +kernel

end VerifiedCC.VolsTests
