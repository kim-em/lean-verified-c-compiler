/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsEnumSize
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Subobject
import VerifiedCCSpec.Correctness
import Driver.CLinkCheck

/-!
# Startup blocks and initialisers of enumerated objects (docs/design/ENUMS.md, E2a)

Test depth deferred from E1b's review to E2a (ENUMS.md §10). Each object
is sized by its unit's enum table (`objSize T cs es`, C17 6.7.2.2p4), so
each test fails if the site passes another table (`#[]`: no size, so no
block, no coverage, no check):

* a unit-owned startup block, `enum E a[3] = { A, B };` (`InitBlock.objUnit`):
  `enum_unit_block` (owner, declared type, size 12, the initialiser's bytes
  and the implicitly zeroed last element, 6.7.9p21), and
  `enum_unit_block_exists`, `enum_unit_no_block_without_table`;
* a thread-local packed `short`-compatible enum's instance
  (`Linked.tlsBlockOf`): `enum_tls_block` (size 2, alignment 2, born at the
  thread's start, the initialiser's bytes), `enum_tls_block_needs_table`;
* init coverage of element 1 of `enum S b[2]`, two bytes each
  (`subobject`, `stepsCover`): `enum_subobject_elem1`, `enum_stepsCover_elem1`
  (bytes 2 and 3, not 1 or 4), `enum_stepsCover_needs_table`;
* the driver's initialiser check (`Driver.CLinkCheck.initOKB`, `Linked.WF.initOK`'s
  decision) on a shortened flattened initialiser: `enum_initOKB_short`;
* the environment's block of a used `enum E a[4];` (the #987 fixture of
  `SemTestsEnumSize.enum_env_block_size`, now referred to by `p = a`):
  `enum_env_used_sym` (in `Linked.syms`), `enum_env_used_block` (a live
  16-byte, 16-aligned block is built), `enum_env_used_need` (the image
  interface asks 16 bytes, aligned to 16, for the same name: `need`,
  `interfaceNames`).
-/

namespace VerifiedCC.C.SemTests.EnumInit

open VerifiedCC.C LeanCFrontend.Ast
open VerifiedCC.C.SemTests.EnumSize (eU eS)

/-- `enum E { A = 1, B = 2 }`, compatible with `unsigned int`. -/
def eE : EnumInfo := { eU with enumerators := #[("A", 1), ("B", 2)] }

/-- Entry 0 `enum E`, entry 1 the packed `enum S`, compatible with `short`. -/
def es : Array EnumInfo := #[eE, eS]

def eTy : QualType := .mk (.enum 0) {} none
def sTy : QualType := .mk (.enum 1) {} none

/-! ### A unit-owned startup block: `enum E a[3] = { A, B };` -/

/-- Its flattened initialiser: `A`, `B`, then the third element's four
zero bytes (6.7.9p21). -/
def aInit : GlobalInit := { typed := .zero, flat := #[.int 4 1, .int 4 2, .zeros 4] }

def gA : GlobalVar :=
  { gv "a" .external .definition with type := .mk (.array eTy (.fixed 3)) {} none, align := 4, init := some aInit }

def unitOf (es : Array EnumInfo) (gs : Array GlobalVar) : LeanCFrontend.Ast.Program where
  target := "x86_64-linux"
  composites := #[]
  enums := es
  strings := #[]
  globals := gs
  functions := #[]

def linkOf (P : LeanCFrontend.Ast.Program) : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [P] }

def LA : Linked := linkOf (unitOf es #[gA])
/-- The same unit with no enum table. -/
def LA0 : Linked := linkOf (unitOf #[] #[gA])

def aBytes : List AByte := ([1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] : List (BitVec 8)).map .int

theorem a_defs : LA.objDefs ⟨none, "a"⟩ = [(0, gA)] := rfl
theorem a_size : objSize LA.target (LA.comps 0) (LA.enums 0) gA.type.ty = some 12 := rfl
theorem a_bytes : initBytes LA 0 gA 12 = some aBytes := rfl

/-- **The startup block of `a`** is the unit's (`InitBlock.objUnit`): a
writable object owned by the unit, of `a`'s declared type in its unit (with
its enum table), twelve bytes (three elements of `unsigned int`'s four),
holding `1` and `2` and, as the last element left out of the initialiser,
four zero bytes, nothing past them. -/
theorem enum_unit_block (blk : Block) (h : InitBlock LA ⟨none, "a"⟩ blk) :
    blk.owner = .unit ∧ blk.kind = .object true ∧ blk.ty = LA.declTy 0 gA.type ∧
      blk.size = 12 ∧ blk.align = 4 ∧ blk.contents 0 = .int 1 ∧ blk.contents 4 = .int 2 ∧
      (∀ i, 8 ≤ i → i < 12 → blk.contents i = .int 0) ∧ blk.contents 12 = .undef := by
  cases h with
  | fnUnit h => cases h
  | fnEnv hne => exact absurd rfl hne
  | objEnv _ hd0 => rw [a_defs] at hd0; cases hd0
  | objUnit hd hn hbs hsz hal hk ho hc hty =>
    rw [a_defs] at hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj hd).1
    rw [a_size] at hn; cases hn
    rw [a_bytes] at hbs; cases hbs
    refine ⟨ho, hk, hty, hsz, hal, by rw [hc]; rfl, by rw [hc]; rfl, fun i h₁ h₂ => ?_, by rw [hc]; rfl⟩
    rw [hc]
    obtain rfl | rfl | rfl | rfl : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    all_goals rfl

/-- ... and it exists. -/
theorem enum_unit_block_exists : ∃ blk, InitBlock LA ⟨none, "a"⟩ blk :=
  ⟨{ size := 12, align := 4, contents := fun i => aBytes.getD i .undef, alive := true, addr := none,
      exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := LA.declTy 0 gA.type },
    .objUnit a_defs a_size a_bytes rfl rfl rfl rfl (fun _ => rfl) rfl⟩

/-- With no enum table `a` has no size, so no startup block. -/
theorem enum_unit_no_block_without_table (blk : Block) : ¬ InitBlock LA0 ⟨none, "a"⟩ blk := by
  intro h
  cases h with
  | fnUnit h => cases h
  | fnEnv hne => exact hne rfl
  | objEnv _ hd0 => cases hd0
  | objUnit hd hn => cases hd; cases hn

/-! ### A thread-local packed `short`-compatible enum: `_Thread_local enum S x = H;` -/

def gX : GlobalVar :=
  { gv "x" .external .definition with type := sTy, align := 2, threadLocal := true, init := some { typed := .zero, flat := #[.int 2 127] } }

def LX : Linked := linkOf (unitOf es #[gX])
def LX0 : Linked := linkOf (unitOf #[] #[gX])

/-- **A thread's instance of `x`** (`Linked.tlsBlockOf`), for a thread
started at time 5: two bytes aligned to 2 (`short`'s), born at 5, holding
`H`, 127, little-endian. -/
theorem enum_tls_block :
    (LX.tlsBlockOf ⟨none, "x"⟩ 5).map (fun b => (b.size, b.align, b.born, b.alive, b.owner, b.contents 0, b.contents 1,
      b.contents 2)) = some (2, 2, 5, true, .unit, .int 127, .int 0, .undef) := rfl

/-- With no enum table, no instance. -/
theorem enum_tls_block_needs_table : LX0.tlsBlockOf ⟨none, "x"⟩ 5 = none := rfl

/-! ### Init coverage: element 1 of `enum S b[2]` -/

def bTy : QualType := .mk (.array sTy (.fixed 2)) {} none

/-- Element 1 is at offset 2, an `enum S`. -/
theorem enum_subobject_elem1 : subobject T #[] es bTy [.element 1] = some (2, sTy) := rfl

/-- **A step at element 1 covers bytes 2 and 3** (6.7.9p17), not byte 1
or byte 4, which is past the object. -/
theorem enum_stepsCover_elem1 (e : LeanCFrontend.Ast.Expr) :
    (List.range 5).map (stepsCover T #[] es bTy [.store #[.element 1] e]) = [false, false, true, true, false] ∧
      (List.range 5).map (stepsCover T #[] es bTy [.zero #[.element 1]]) = [false, false, true, true, false] :=
  ⟨rfl, rfl⟩

/-- With no enum table the element has no size, so the step covers no byte. -/
theorem enum_stepsCover_needs_table (e : LeanCFrontend.Ast.Expr) :
    (List.range 5).map (stepsCover T #[] #[] bTy [.store #[.element 1] e]) = [false, false, false, false, false] :=
  rfl

/-! ### The driver's initialiser check on a shortened initialiser -/

/-- `a`'s initialiser with its zero run shortened by one byte: 11 bytes for a
12-byte object. -/
def gAShort : GlobalVar := { gA with init := some { aInit with flat := #[.int 4 1, .int 4 2, .zeros 3] } }

/-- **The shortened initialiser is refused** (`initOKB`), and the
original one is accepted. With no enum table `a` would have no size and
the check would pass it. -/
theorem enum_initOKB_short :
    Driver.CLinkCheck.initOKB (linkOf (unitOf es #[gAShort])) (0, gAShort) = false ∧
      Driver.CLinkCheck.initOKB LA (0, gA) = true ∧
      Driver.CLinkCheck.initOKB (linkOf (unitOf #[] #[gAShort])) (0, gAShort) = true := by
  decide

/-- The same in `Linked.WF.initOK`'s terms: the shortened bytes have the
wrong length. -/
theorem enum_initBytes_short :
    (initBytes (linkOf (unitOf es #[gAShort])) 0 gAShort 12).map List.length = some 11 := rfl

/-! ### The environment's block of a used `enum E a[4];` -/

/-- `enum E a[4];`, declared, with the placement alignment 16. -/
def gEnv : GlobalVar := EnumSize.gA

/-- `enum E *p = a;`: refers to `a` (its flattened address). -/
def gP : GlobalVar :=
  { gv "p" .external .definition with type := .mk (.pointer eTy) {} none, align := 8, init := some { typed := .zero, flat := #[.addr "a" 0] } }

def PE : LeanCFrontend.Ast.Program := unitOf EnumSize.es #[gEnv, gP]
def LE : Linked := linkOf PE

/-- `a` is used (`usedSyms`), so it is a symbol of the link. -/
theorem enum_env_used_sym : "a" ∈ usedSyms PE ∧ (⟨none, "a"⟩ : Sym) ∈ LE.syms := by decide

theorem env_decls : LE.objDecls ⟨none, "a"⟩ = [(0, gEnv)] := rfl

def envBlk : Block :=
  { size := 16, align := 16, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .env, ty := LE.declTy 0 gEnv.type }

/-- **A live block of 16 bytes, aligned to 16, is built for `a`**
(`InitBlock.objEnv`), of the environment. -/
theorem enum_env_used_block :
    ∃ blk, InitBlock LE ⟨none, "a"⟩ blk ∧ blk.alive = true ∧ blk.size = 16 ∧ blk.align = 16 ∧ blk.owner = .env := by
  refine ⟨envBlk,
    .objEnv (u := 0) (g := gEnv) (by rw [env_decls]; simp) rfl ?_ rfl ?_ rfl rfl (by decide) ?_, rfl, rfl, rfl, rfl⟩
  · intro d hd n hn
    rw [env_decls, List.mem_singleton] at hd; subst hd
    cases hn; rfl
  · intro d hd
    rw [env_decls, List.mem_singleton] at hd; subst hd
    exact Nat.dvd_refl _
  · exact ⟨(0, gEnv), by rw [env_decls]; simp, rfl, rfl⟩

def opts : VerifiedCC.Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- **The image interface asks the same of `a`**: an interface name
whose storage is 16 bytes aligned to 16, writable (`need`, by the same
enum table). -/
theorem enum_env_used_need :
    "a" ∈ VerifiedCC.Main.interfaceNames [(opts, PE)] ∧
      VerifiedCC.Main.need [(opts, PE)] "a" = some (.storage 16 16 true) ∧
      VerifiedCC.Main.need [(opts, unitOf #[] #[gEnv, gP])] "a" = none := by
  decide

end VerifiedCC.C.SemTests.EnumInit
