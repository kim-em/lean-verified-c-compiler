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

* `enum_objSize_uint`, `enum_objSize_uchar`, `enum_objSize_none`: the
  size and alignment of `enum E` compatible with `unsigned int` (4, 4),
  of one compatible with `unsigned char` (1, 1), and none for an
  incomplete entry or a missing one; an array of four has 16 bytes;
* `enum_volRanges_compatible`, `enum_volRanges_mismatch`: a `volatile
  enum E` and a `volatile unsigned int` have the same volatile bytes (as
  `Linked.WF.commons` compares them), and a non-volatile `unsigned int`
  has none;
* `enum_env_block_size` (#987, docs/C-SEMANTICS.md `c17-168`
  withdrawn): the environment's block of `extern enum E a[4];` has
  exactly 16 bytes (`InitBlock.objEnv`), so `a[3]` is inside it and
  `a + 4` is one past its end.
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

def es : Array EnumInfo := #[eU, eC, eI]

theorem enum_objSize_uint :
    objSize T #[] es (.enum 0) = some 4 ∧ objAlign T #[] es (.enum 0) = some 4 ∧
      objSize T #[] es (.array (.mk (.enum 0) {} none) (.fixed 4)) = some 16 := by decide

theorem enum_objSize_uchar : objSize T #[] es (.enum 1) = some 1 ∧ objAlign T #[] es (.enum 1) = some 1 := by
  decide

theorem enum_objSize_none :
    objSize T #[] es (.enum 2) = none ∧ objAlign T #[] es (.enum 2) = none ∧
      objSize T #[] es (.enum 3) = none ∧ objSize T #[] #[] (.enum 0) = none := by decide

theorem enum_volRanges_compatible :
    volRanges T #[] es 4 (.mk (.enum 0) { volatile := true } none) = [(0, 4)] ∧
      volRanges T #[] #[] 4 (.mk (.int .uint) { volatile := true } none) = [(0, 4)] := by decide

theorem enum_volRanges_mismatch : volRanges T #[] #[] 4 (.mk (.int .uint) {} none) = [] := by decide

/-- `extern enum E a[4];`, of the environment. -/
def gA : GlobalVar :=
  { gv "a" .external .declaration with type := .mk (.array (.mk (.enum 0) {} none) (.fixed 4)) {} none }

def unitA : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := es
  strings := #[]
  globals := #[gA]
  functions := #[]

def LA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitA] }

theorem enum_env_block_size (blk : Block) (h : InitBlock LA ⟨none, "a"⟩ blk) :
    blk.size = 16 ∧ 3 * 4 + 4 ≤ blk.size ∧ ¬ 4 * 4 < blk.size := by
  have hd : LA.objDecls ⟨none, "a"⟩ = [(0, gA)] := rfl
  have hd0 : LA.objDefs ⟨none, "a"⟩ = [] := rfl
  have hf : LA.funDefs ⟨none, "a"⟩ = [] := rfl
  have hfd : LA.funDecls ⟨none, "a"⟩ = [] := rfl
  cases h with
  | fnUnit h => rw [hf] at h; cases h
  | fnEnv hne => exact absurd hfd hne
  | objUnit hdef => rw [hd0] at hdef; cases hdef
  | objEnv _ _ hsz =>
    have : blk.size = 16 := hsz (0, gA) (by rw [hd]; simp) 16 (by decide)
    omega

end VerifiedCC.C.SemTests.EnumSize
