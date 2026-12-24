/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AutoVol
import VerifiedCC.Proof.Lower.ResDest
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.VolChecks

/-!
# Tests: the automatic volatile objects (`AutoVolTy`)

The shapes `AutoVolTy` admits and refuses, and the memory facts of
allocating one.

The deletion of the activations' volatility invariant (the former
`InvAt.locals`, c-2a-iii-2d-2b) rests on two shape facts. For the
initialisation of a non-volatile scalar, every scalar subobject of an
`AutoVolTy` object is volatile (`AutoVolTy.subobject_volatile`, through
`subobject_access`), so the scalar is in no such object. For a zeroing
and a string initialiser of a subobject with no volatile part, every
subobject of one, an array included, has a volatile part
(`AutoVolTy.subobject_hasVolatile`). Either way the object stored to is
not `AutoVolTy`, so it has no volatile bit. Separately, the volatile
initialisation of an `AutoVolTy` object can write every byte, since no
bit is `const` (`Block.writableBytes_of_autoVol`).

The positive examples check both shape facts on concrete types, a
two-dimensional array included. The negative examples pin the
boundaries of the shape: the array lengths (positive and fixed), the
integer kinds the slice refuses, the qualifier gate at both levels, and
the rulings: N2 (scalar volatility), R2 (writability) and the intake
limits (`_Bool`, the extended integers, structures). Each example names
what it protects. The last two sections allocate an `AutoVolTy` block
(`nvBack_alloc_auto`) and keep an activation's result object across a
free and such an allocation (`ResDestOK.back`).
-/

namespace VerifiedCC.Proof.Lower.AutoVolTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Proof.Lower VerifiedCC.Proof.CStep

private def vq : Quals := { volatile := true }
private def cvq : Quals := { const := true, volatile := true }

/-- `volatile int`. -/
private def vInt : QualType := .mk (.int .int) vq none
/-- `volatile int[2]` written as an array of `volatile int`. -/
private def vIntArr : QualType := .mk (.array vInt (.fixed 2)) {} none
/-- `volatile int[1]`. -/
private def vIntArr1 : QualType := .mk (.array vInt (.fixed 1)) {} none
/-- `volatile int a[2][2]`: an array of `vIntArr`. -/
private def vIntArr22 : QualType := .mk (.array vIntArr (.fixed 2)) {} none

/-! ### Positive -/

theorem autoVol_vInt : AutoVolTy vInt := by
  simp [AutoVolTy, vInt, vq, Frontend.Slice.sliceQualsAt, Frontend.Slice.intKindOk]

theorem autoVol_vIntArr : AutoVolTy vIntArr := by
  simp [AutoVolTy, vIntArr, vInt, vq, Frontend.Slice.sliceQualsAt, Frontend.Slice.intKindOk]

/-- Every scalar subobject of `volatile int` is volatile. -/
example : ∀ path off sty, C.subobject Target.x86_64_linux #[] #[] vInt path = some (off, sty) →
    (∀ e len, sty.ty ≠ .array e len) → sty.quals.volatile = true :=
  fun _ _ _ hs hn => autoVol_vInt.subobject_volatile hs hn

/-- Every scalar subobject of the array is volatile. -/
example : ∀ path off sty, C.subobject Target.x86_64_linux #[] #[] vIntArr path = some (off, sty) →
    (∀ e len, sty.ty ≠ .array e len) → sty.quals.volatile = true :=
  fun _ _ _ hs hn => autoVol_vIntArr.subobject_volatile hs hn

/-- Element 1 of the array is the `volatile int` at offset 4, and the
lemma gives that it is volatile. -/
example : C.subobject Target.x86_64_linux #[] #[] vIntArr [.element 1] = some (4, vInt) := by
  decide

example : vInt.quals.volatile = true :=
  autoVol_vIntArr.subobject_volatile (T := Target.x86_64_linux) (cs := #[]) (es := #[]) (path := [.element 1])
    (off := 4) (by decide) (fun _ _ h => nomatch h)

/-- An array of length 1 is admitted: the length check is `0 < n`. -/
theorem autoVol_vIntArr1 : AutoVolTy vIntArr1 := by
  simp [AutoVolTy, vIntArr1, vInt, vq, Frontend.Slice.sliceQualsAt, Frontend.Slice.intKindOk]

/-- `volatile int a[2][2]` is admitted at both array levels. -/
theorem autoVol_vIntArr22 : AutoVolTy vIntArr22 := by
  simp [AutoVolTy, vIntArr22, vIntArr, vInt, vq, Frontend.Slice.sliceQualsAt, Frontend.Slice.intKindOk]

/-- `a[1][1]` is the `volatile int` at byte 12. -/
example : C.subobject Target.x86_64_linux #[] #[] vIntArr22 [.element 1, .element 1] = some (12, vInt) := by
  decide

example : vInt.quals.volatile = true :=
  autoVol_vIntArr22.subobject_volatile (T := Target.x86_64_linux) (cs := #[]) (es := #[])
    (path := [.element 1, .element 1]) (off := 12) (by decide) (fun _ _ h => nomatch h)

/-! ### Negative

Each shape below fails to be `AutoVolTy`. What each one protects is
given with it: scalar volatility (N2, which the plain initialisation's
proof needs), writability (R2, which the volatile initialisation's
needs), or an intake boundary of the third flip (the shapes the slice
refuses whatever the proof's needs). -/

/-- Scalar volatility (N2): a `volatile`-qualified array of plain `int`.
Its elements are not volatile (`volatile` on an array qualifies the
array, not the elements, in `QualType`), so admitting it would give an
automatic object with a non-volatile scalar subobject, and a plain store
to an element would then be one to a block with a volatile bit. -/
example : ¬ AutoVolTy (.mk (.array (.mk (.int .int) {} none) (.fixed 2)) vq none) := by
  simp [AutoVolTy]

/-- Intake boundary: a `volatile struct` (R1 admits no structure or
union). For `volatile struct S s`, the lvalue `s.member` is volatile
(C17 6.5.2.3p3, and p4 through a pointer), but the initialiser's path
reaches the member by `C.subobject`, which gives the member's declared
type, without the structure's `volatile`: admitting it would give an
`.init` at a non-volatile type into an object with volatile bits. -/
example : ¬ AutoVolTy (.mk (.composite 0) vq none) := id

/-- Writability (R2): `const volatile int`. Its scalar is volatile, so
scalar volatility does not need its exclusion; `const` is refused so
that the volatile initialisation of an `AutoVolTy` object can write
every byte (`Block.writableBytes_of_autoVol`). -/
example : ¬ AutoVolTy (.mk (.int .int) cvq none) := by
  simp [AutoVolTy, cvq]

/-- Intake boundary: a volatile `_Bool` (`Slice.volObjTy`). Assigned an
indeterminate `_Bool` read through an address, it may in C17 receive an
unspecified valid value (C17 3.19.2–3.19.3, 6.3.2.1p2, 6.7.9p10), where
the model's read gives `.undef`, which no volatile store carries
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*, 2). -/
example : ¬ AutoVolTy (.mk (.int .bool) vq none) := by
  simp [AutoVolTy]

/-- Intake boundary: a volatile enumerated type (R1 admits only `.int`
kinds). -/
example : ¬ AutoVolTy (.mk (.enum 0) vq none) := id

/-- Intake boundary: a volatile `__int128`, outside the slice's integers
(`Slice.intKindOk`). -/
example : ¬ AutoVolTy (.mk (.int .int128) vq none) := by
  simp [AutoVolTy, Frontend.Slice.intKindOk]

/-- Intake boundary: a volatile `unsigned __int128`. -/
example : ¬ AutoVolTy (.mk (.int .uint128) vq none) := by
  simp [AutoVolTy, Frontend.Slice.intKindOk]

/-- Intake boundary: a volatile integer of a GCC bit-field width
(`IntKind.bits`). -/
example : ¬ AutoVolTy (.mk (.int (.bits true 3)) vq none) := by
  simp [AutoVolTy, Frontend.Slice.intKindOk]

/-! Intake boundary, the array bounds: only a fixed positive length
(R1, `Slice.volObjTy`; C17 6.7.6.2p4 distinguishes it from an
incomplete type and a variable length array). -/

/-- Length 0. -/
example : ¬ AutoVolTy (.mk (.array vInt (.fixed 0)) {} none) := by
  simp [AutoVolTy]

/-- An incomplete array. -/
example : ¬ AutoVolTy (.mk (.array vInt .incomplete) {} none) := id

/-- A variable length array. -/
example : ¬ AutoVolTy (.mk (.array vInt (.variable "n")) {} none) := id

/-! Intake boundary, the qualifier gate (`Slice.sliceQualsAt true`), on
the scalar and on an enclosing array: no alignment and no `may_alias`. -/

/-- A volatile `int` with an alignment. -/
example : ¬ AutoVolTy (.mk (.int .int) { volatile := true, align := 8 } none) := by
  simp [AutoVolTy, Frontend.Slice.sliceQualsAt]

/-- A `may_alias` volatile `int`. -/
example : ¬ AutoVolTy (.mk (.int .int) { volatile := true, mayAlias := true } none) := by
  simp [AutoVolTy, Frontend.Slice.sliceQualsAt]

/-- An array of `volatile int` with an alignment. -/
example : ¬ AutoVolTy (.mk (.array vInt (.fixed 2)) { align := 8 } none) := by
  simp [AutoVolTy, Frontend.Slice.sliceQualsAt]

/-- A `may_alias` array of `volatile int`. -/
example : ¬ AutoVolTy (.mk (.array vInt (.fixed 2)) { mayAlias := true } none) := by
  simp [AutoVolTy, Frontend.Slice.sliceQualsAt]

/-! ### Allocating an automatic volatile object

A plain `int[2]` block (block 0), then a `volatile int[2]` block: the
new block is block 1, of an automatic volatile object (`AutoVolBlk`, the
third case of `NVBack`, by `nvBack_alloc_auto`); an access to its
element 1 hits a volatile bit, and the plain block has none. -/

open VerifiedCC.C.SemTestsVolatile (vintTy) in
/-- `volatile int[2]`, the declared object type of `vI2`. -/
private def vI2O : C.ObjType :=
  { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := SemTests.fxArr vintTy 2 }

/-- The plain block. -/
private def mA1 : C.Mem := (Mem.empty.alloc 8 4 (SemTests.fxInts 2) (.object true) .unit false).1
/-- Then the volatile one. -/
private def mA2 : C.Mem := (mA1.alloc 8 4 (.declared vI2O) (.object true) .unit false).1

private theorem mA1_minv : MInv mA1 :=
  ⟨fun b hb => by
    have : b ≠ 0 := by rintro rfl; simp [mA1, Mem.alloc, Mem.empty] at hb
    simp [mA1, Mem.alloc, Mem.update, Mem.empty, this],
   fun b blk hb _ => by
    by_cases h : b = 0
    · subst h; simp only [mA1, alloc_blocks, Mem.empty, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · simp [mA1, alloc_blocks, Mem.empty, h] at hb,
   ⟨_, SemTests.consistent_one (newBlock Mem.empty 8 4 (SemTests.fxInts 2) (.object true) .unit false) 64
     (by decide) (by decide) (by simp [newBlock, Mem.addrBound]) (by simp [newBlock])⟩⟩

/-- The new block is block 1. -/
example : (mA1.alloc 8 4 (.declared vI2O) (.object true) .unit false).2 = 1 := rfl

private theorem autoVol_vI2O : AutoVolTy vI2O.type := by
  simp [AutoVolTy, vI2O, SemTests.fxArr, SemTestsVolatile.vintTy, Frontend.Slice.sliceQualsAt,
    Frontend.Slice.intKindOk]

/-- Block 1 is classified as a new automatic volatile object. -/
example : mA1.blocks 1 = none ∧ AutoVolBlk (newBlock mA1 8 4 (.declared vI2O) (.object true) .unit false) := by
  have hk := nvBack_alloc_auto (al := 4) mA1_minv (.object true) .unit false autoVol_vI2O (n := 8) (by decide)
  rcases hk 1 _ (alloc_new mA1 8 4 (.object true) .unit) with h | ⟨blk, hb, -⟩ | h
  · exact (h 4 0 (Block.volatileAt_of_volAtB (by decide +kernel))).elim
  · simp [mA1, alloc_blocks, Mem.empty] at hb
  · exact h

/-- An access to element 1 of block 1 hits a volatile bit. -/
example : ¬ IR.NoVolHit mA2 1 4 4 :=
  fun h => h _ (alloc_new mA1 8 4 (.object true) .unit) (Block.volBits_255 4 (by decide) (by decide) (by decide +kernel))

/-- The plain block has none. -/
example : IR.NoVolHit mA2 0 0 8 := by
  refine IR.NoVolHit.of_none fun blk hb => ?_
  simp only [mA2, mA1, alloc_blocks, Mem.empty] at hb
  simp at hb; subst hb
  exact Block.not_volatileAt_of_volFree (by decide +kernel)

/-! ### A result object across a free and a volatile allocation

`ResDestOK.back`: an activation's result object, a plain `int` (block 0),
is freed, and an automatic volatile object is then allocated (block 1).
The result object's record and its no-hit fact are kept, a resolution of
a positive number of bytes through its pointer fails (block 0 is dead),
and the new volatile block is not where it points. -/

private def blkR : C.Block := newBlock Mem.empty 4 4 SemTests.fxInt (.object true) .unit false
private def mR1 : C.Mem := (Mem.empty.alloc 4 4 SemTests.fxInt (.object true) .unit false).1
private def mR2 : C.Mem := mR1.free 0 blkR
private def mR3 : C.Mem := (mR2.alloc 8 4 (.declared vI2O) (.object true) .unit false).1

/-- An activation whose result object is at block 0. -/
private def aR : C.Act := Act.startIn 0 (SemTests.fd "f" .external .external none) SemTests.addBody
  (some (.blk 0 0 .whole))

private abbrev LR : C.Linked := SemTestsVolatile.L

private theorem mR1_b0 : mR1.blocks 0 = some blkR := rfl

private theorem mR1_minv : MInv mR1 :=
  ⟨fun b hb => by
    have : b ≠ 0 := by rintro rfl; simp [mR1, Mem.alloc, Mem.empty] at hb
    simp [mR1, Mem.alloc, Mem.update, Mem.empty, this],
   fun b blk hb _ => by
    by_cases h : b = 0
    · subst h; simp only [mR1, alloc_blocks, Mem.empty, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · simp [mR1, alloc_blocks, Mem.empty, h] at hb,
   ⟨_, SemTests.consistent_one blkR 64 (by decide) (by decide) (by simp [blkR, newBlock, Mem.addrBound])
     (by simp [blkR, newBlock])⟩⟩

private theorem resOK1 : ResDestOK LR mR1 aR := by
  intro p hp n hn b off hpos
  simp only [aR, Act.startIn, Option.some.injEq] at hp; subst hp
  obtain ⟨rfl, rfl⟩ := hpos
  refine ⟨fun _ => by rw [mR1_b0]; rfl, fun blk hb hv => ?_⟩
  rw [mR1_b0] at hb; cases hb
  obtain ⟨j, k, -, -, -, hv⟩ := hv
  exact Block.not_volatileAt_of_volFree (by decide +kernel) j k hv

private theorem grow13 : TyGrow mR1 mR3 ∧ NVBack mR1 mR3 := by
  have hf := TyKeep.free mR1_b0
  have hw₂ := (free_pres mR1_minv mR1_b0 rfl).1
  exact TyGrow.trans_nv hf.growNV ⟨tyGrow_alloc hw₂ 8 4 _ _ _ _,
    nvBack_alloc_auto hw₂ (.object true) .unit false autoVol_vI2O (by decide)⟩

/-- The record and the no-hit fact are kept. -/
example : (mR3.blocks 0).isSome ∧ ∀ blk, mR3.blocks 0 = some blk → ¬ blk.VolBits 0 4 (fun _ => 255) := by
  have := (resOK1.back grow13.1 grow13.2) (.blk 0 0 .whole) rfl 4 (by decide) 0 0 ⟨rfl, rfl⟩
  exact ⟨this.1 (by decide), this.2⟩

/-- A resolution of 4 bytes through the result pointer fails: block 0
is dead. -/
example {al b off : Nat} : ¬ Mem.Resolve mR3 (mR3.norm (.blk 0 0 .whole)) 4 al b off := by
  intro h
  cases h with
  | blk hb hal _ _ _ =>
    simp only [mR3, mR2, alloc_blocks, Mem.free, Mem.update, mR1, Mem.empty] at hb
    simp at hb; subst hb; simp at hal

/-- The new volatile block is block 1, not the result object's. -/
example : ¬ IR.NoVolHit mR3 1 4 4 :=
  fun h => h _ (alloc_new mR2 8 4 (.object true) .unit) (Block.volBits_255 4 (by decide) (by decide) (by decide +kernel))

end VerifiedCC.Proof.Lower.AutoVolTests
