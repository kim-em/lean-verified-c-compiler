/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

/-!
# Regression tests of the C semantics: the size of an enumerated type

docs/design/ENUMS.md §5 (stage E1b). A complete enumerated type has the
size and alignment of its compatible integer type (C17 6.7.2.2p4), read
from the unit's enum table (`enumKind`); an incomplete one, or an entry
the table lacks, has none:

* `enum_objSize_uint`, `enum_objSize_uchar`, `enum_objSize_short`,
  `enum_objSize_none`: the size and alignment of `enum E` compatible with
  `unsigned int` (4, 4; an array of four: 16, 4), of a packed one
  compatible with `unsigned char` (1, 1) or `short` (2, 2), and neither
  for an incomplete entry, an index past the table, or an empty table;
* `enum_volRanges_compatible`, `enum_volRanges_mismatch`,
  `enum_volRanges_member`: a `volatile enum E` and a `volatile unsigned
  int` have the same volatile bytes (as `Linked.WF.commons` compares
  them), alone and as a member before a `long` (its own four bytes, where
  with no table entry the fallback covers the eight up to the next
  member); a non-volatile `unsigned int` or member has none;
* `enum_env_block_size` (#987, docs/C-SEMANTICS.md `c17-168`
  withdrawn): the environment's block of `a`, declared `enum E a[4];` with no definition (placement
  alignment 16, the AMD64 rule for array variables of 16 bytes or more,
  as the frontend records it; the type `enum E[4]` is aligned to 4) has
  exactly 16 bytes and that alignment
  (`InitBlock.objEnv`), so the bytes 12 to 15 of `a[3]` are inside it
  and offset 16 (`a + 4`) is its end.
-/

namespace VerifiedCC.C.SemTests.EnumSize

open VerifiedCC.C LeanCFrontend.Ast

/-- `enum E { A }`, compatible with `unsigned int`. -/
def eU : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }

/-- A packed `enum P { B }`, compatible with `unsigned char`. -/
def eC : EnumInfo := { eU with tag := some "P", compatible := .uchar, enumerators := #[("B", 0)] }

/-- The incomplete `enum I`. -/
def eI : EnumInfo := { eU with tag := some "I", enumerators := #[], complete := false }

/-- A packed `enum S { L = -129, H = 127 }`, compatible with `short`. -/
def eS : EnumInfo := { eU with tag := some "S", compatible := .short, enumerators := #[("L", -129), ("H", 127)] }

def es : Array EnumInfo := #[eU, eC, eI, eS]

theorem enum_objSize_uint :
    objSize T #[] es (.enum 0) = some 4 ∧ objAlign T #[] es (.enum 0) = some 4 ∧
      objSize T #[] es (.array (.mk (.enum 0) {} none) (.fixed 4)) = some 16 ∧
      objAlign T #[] es (.array (.mk (.enum 0) {} none) (.fixed 4)) = some 4 ∧
      sizeOf T es (.enum 0) = some 4 ∧ alignOf T es (.enum 0) = some 4 := by decide

theorem enum_objSize_uchar : objSize T #[] es (.enum 1) = some 1 ∧ objAlign T #[] es (.enum 1) = some 1 ∧
    sizeOf T es (.enum 1) = some 1 ∧ alignOf T es (.enum 1) = some 1 := by
  decide

theorem enum_objSize_short : objSize T #[] es (.enum 3) = some 2 ∧ objAlign T #[] es (.enum 3) = some 2 ∧
    sizeOf T es (.enum 3) = some 2 ∧ alignOf T es (.enum 3) = some 2 := by
  decide

theorem enum_objSize_none :
    objSize T #[] es (.enum 2) = none ∧ objAlign T #[] es (.enum 2) = none ∧
      objSize T #[] es (.enum 4) = none ∧ objAlign T #[] es (.enum 4) = none ∧
      objSize T #[] #[] (.enum 0) = none ∧ objAlign T #[] #[] (.enum 0) = none := by decide

/-- A control: a scalar's volatile bytes come from its qualifier and the
size it is given, so this holds with any table. -/
theorem enum_volRanges_compatible :
    volRanges T #[] es 4 (.mk (.enum 0) { volatile := true } none) = [(0, 4)] ∧
      volRanges T #[] #[] 4 (.mk (.int .uint) { volatile := true } none) = [(0, 4)] := by decide

/-- `struct { volatile enum E e; long next; }`, and its non-volatile control. -/
def veComp (v : Bool) : Composite :=
  { tag := none, isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "e", type := .mk (.enum 0) { volatile := v } none, offset := 0, align := 4 },
      { name := some "next", type := .mk (.int .long) {} none, offset := 8, align := 8 }] }

/-- `struct { volatile unsigned int e; long next; }`. -/
def vuComp : Composite :=
  { veComp true with members := #[{ name := some "e", type := .mk (.int .uint) { volatile := true } none, offset := 0, align := 4 },
      { name := some "next", type := .mk (.int .long) {} none, offset := 8, align := 8 }] }

/-- A mismatch: a non-volatile `enum E` member and a `volatile unsigned
int` one at the same place have different volatile bytes. -/
theorem enum_volRanges_mismatch :
    volRanges T #[veComp false] es 16 (.mk (.composite 0) {} none) ≠
      volRanges T #[vuComp] es 16 (.mk (.composite 0) {} none) := by decide

/-- `volatile enum E`. -/
def veTy : QualType := .mk (.enum 0) { volatile := true } none

/-- `struct { volatile enum E a[3]; long next; }`. -/
def vaComp : Composite :=
  { tag := none, isUnion := false, size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := .mk (.array veTy (.fixed 3)) {} none, offset := 0, align := 4 },
      { name := some "next", type := .mk (.int .long) {} none, offset := 16, align := 8 }] }

/-- A sized volatile enum member covers its own four bytes, as a `volatile
unsigned int` member does; with no table entry (the fallback for an
unsized member) it covers the bytes up to the next member; a
non-volatile one covers none. An array of three sized volatile enums
before a `long` at offset 16 covers its twelve bytes, where the fallback
for unsized elements covers the sixteen up to the `long`. -/
theorem enum_volRanges_member :
    volRanges T #[veComp true] es 16 (.mk (.composite 0) {} none) = [(0, 4)] ∧
      volRanges T #[vuComp] #[] 16 (.mk (.composite 0) {} none) = [(0, 4)] ∧
      volRanges T #[veComp true] #[] 16 (.mk (.composite 0) {} none) = [(0, 8)] ∧
      volRanges T #[veComp false] es 16 (.mk (.composite 0) {} none) = [] ∧
      volRanges T #[vaComp] es 24 (.mk (.composite 0) {} none) = [(0, 12)] ∧
      volRanges T #[vaComp] #[] 24 (.mk (.composite 0) {} none) = [(0, 16)] := by
  decide

/-- A declaration `enum E a[4];` with no definition: an object of the environment. -/
def gA : GlobalVar :=
  { gv "a" .external .declaration with type := .mk (.array (.mk (.enum 0) {} none) (.fixed 4)) {} none, align := 16 }

def unitA : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := es
  strings := #[]
  globals := #[gA]
  functions := #[]

def LA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitA] }

theorem enum_env_block_size (blk : Block) (h : InitBlock LA ⟨none, "a"⟩ blk) :
    blk.size = 16 ∧ blk.align = 16 ∧ 3 * 4 + 4 ≤ blk.size ∧ ¬ 4 * 4 < blk.size := by
  have hd : LA.objDecls ⟨none, "a"⟩ = [(0, gA)] := rfl
  have hd0 : LA.objDefs ⟨none, "a"⟩ = [] := rfl
  have hf : LA.funDefs ⟨none, "a"⟩ = [] := rfl
  have hfd : LA.funDecls ⟨none, "a"⟩ = [] := rfl
  cases h with
  | fnUnit h => rw [hf] at h; cases h
  | fnEnv hne => exact absurd hfd hne
  | objUnit hdef => rw [hd0] at hdef; cases hdef
  | objEnv hmem _ hsz hal =>
    have : blk.size = 16 := hsz (0, gA) (by rw [hd]; simp) 16 (by decide)
    rw [hd, List.mem_singleton] at hmem
    obtain ⟨-, rfl⟩ := Prod.mk.inj hmem
    exact ⟨this, hal, by omega, by omega⟩

end VerifiedCC.C.SemTests.EnumSize
