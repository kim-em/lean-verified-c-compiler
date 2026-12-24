/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AutoVol

/-!
# Tests: the automatic volatile objects (`AutoVolTy`)

The shapes `AutoVolTy` admits and refuses. The deletion of the
activations' volatility invariant (the former `InvAt.locals`,
c-2a-iii-2d-2b) rests
on every scalar subobject of an `AutoVolTy` object being volatile
(`AutoVolTy.subobject_volatile`): a plain store to an automatic object
(a zeroing, a string initialiser, the initialisation of a non-volatile
scalar) then never reaches one, so the object it stores to has no
volatile bit. The negative examples pin the shapes whose admission
would break that: each fails to be `AutoVolTy`, and widening
`AutoVolTy` to it breaks its example here.
-/

namespace VerifiedCC.Proof.Lower.AutoVolTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Proof.Lower

private def vq : Quals := { volatile := true }
private def cvq : Quals := { const := true, volatile := true }

/-- `volatile int`. -/
private def vInt : QualType := .mk (.int .int) vq none
/-- `volatile int[2]` written as an array of `volatile int`. -/
private def vIntArr : QualType := .mk (.array vInt (.fixed 2)) {} none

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

/-! ### Negative

Each shape below has a scalar subobject that is not volatile, or is one
R1/R2 refuse; the derivation that a plain store to an automatic object
hits no volatile bit (`LocalTys.noVol`'s callers) depends on its
exclusion. -/

/-- A `volatile`-qualified array of plain `int` (the N2 shape): its
elements are not volatile (`volatile` on an array qualifies the array,
not the elements, in `QualType`), so admitting it would give an
automatic object with a non-volatile scalar subobject, and a plain store
to an element would then be one to a block with a volatile bit. -/
example : ¬ AutoVolTy (.mk (.array (.mk (.int .int) {} none) (.fixed 2)) vq none) := by
  simp [AutoVolTy]

/-- A `volatile struct` with an `int` member: R1 admits no structure or
union (its members' qualifiers are not the object's), so the members'
plain stores would reach volatile bits. -/
example : ¬ AutoVolTy (.mk (.composite 0) vq none) := id

/-- `const volatile int` (R2): `const` is refused, so the volatile
initialisation of an `AutoVolTy` object can write every byte
(`Block.writableBytes_of_autoVol`). -/
example : ¬ AutoVolTy (.mk (.int .int) cvq none) := by
  simp [AutoVolTy, cvq]

/-- A volatile `_Bool`: its value representation (`Chunk.bool`) is not
the integer chunk of the volatile ABI, so R1 refuses it. -/
example : ¬ AutoVolTy (.mk (.int .bool) vq none) := by
  simp [AutoVolTy]

/-- A volatile enumerated type: R1 admits only `.int` kinds. -/
example : ¬ AutoVolTy (.mk (.enum 0) vq none) := id

/-- A volatile `__int128`: outside the slice's integers
(`Slice.intKindOk`). -/
example : ¬ AutoVolTy (.mk (.int .int128) vq none) := by
  simp [AutoVolTy, Frontend.Slice.intKindOk]

end VerifiedCC.Proof.Lower.AutoVolTests
