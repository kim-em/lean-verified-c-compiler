/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.Proof.Lower.SliceV

/-!
# The typing of an atomic operation's object, against the lowering's access

docs/design/ATOMICS.md, PR A5-4: `Typed` at `atom := true` types an
atomic operation's object by `Typed.atomTyOf` (its non-atomic slice type,
an integer or pointer type, lock-free and not volatile); the lowering
accesses it by `Lower.atomAcc`. These are the facts that relate them:

* `atomTyOf_spec`: the slice type is that of the object's non-atomic type
  (`Typed.atomBase`), an integer or pointer type, with a non-volatile
  lock-free access (`C.atomicAccessNV`);
* `atomAcc_sty`: the lowered type of the access is the lowered type of
  that slice type;
* `valOkAt_atom`: so a lowered result at that type is of the lowered type
  of the node's slice type, where the typing makes it `atomTyOf`'s.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- **The slice type of an atomic operation's object** (`atomTyOf`): its
non-atomic type's (`atomBase`), an integer or pointer type, with a
non-volatile lock-free access. -/
theorem atomTyOf_spec {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} (h : Typed.atomTyOf Y obj = some τ) :
    Slice.QualType.slice? Y.P.enums (Typed.atomBase obj.ty) = some τ ∧
      (C.atomicAccessNV Y.T Y.P.enums obj.ty).isSome = true ∧ ((∃ k, τ = .int k) ∨ ∃ p, τ = .ptr p) := by
  have hnv : (C.atomicAccessNV Y.T Y.P.enums obj.ty).isSome = true := by
    cases hc : (C.atomicAccessNV Y.T Y.P.enums obj.ty).isSome
    · simp [Typed.atomTyOf, hc] at h
    · rfl
  cases hsl : Slice.QualType.slice? Y.P.enums (Typed.atomBase obj.ty) with
  | none => simp [Typed.atomTyOf, hsl] at h
  | some τ' =>
    cases τ' <;> simp [Typed.atomTyOf, hsl] at h
    · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, hnv, .inl ⟨_, rfl⟩⟩
    · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, hnv, .inr ⟨_, rfl⟩⟩

/-- The lowered type of the object's non-atomic type, at either flag, is
the lowered type of its slice type. -/
theorem atomTyOf_styOf {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} (h : Typed.atomTyOf Y obj = some τ) (fl : Bool) :
    styOf? Y.P.enums Target.x86_64_linux obj.ty.ty.nonAtomic fl = some (sty τ) := by
  obtain ⟨hsl, -, -⟩ := atomTyOf_spec h
  have h0 : styOf? Y.P.enums Target.x86_64_linux obj.ty.ty.nonAtomic = some (sty τ) := styOf?_slice hsl
  cases fl
  · exact h0
  · have hnf : ∀ k, obj.ty.ty.nonAtomic ≠ .float k := slice_not_float hsl
    rw [styOf?_true hnf]; exact h0

/-- **The lowered type of an atomic access** is the lowered type of the
object's slice type. -/
theorem atomAcc_sty {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} {fl : Bool} {t : Sty} {al : Nat} {lk : LoadKind}
    (h : Typed.atomTyOf Y obj = some τ) (hA : atomAcc Target.x86_64_linux Y.P.enums obj.ty fl = some (t, al, lk)) :
    t = sty τ := by
  have h1 := atomTyOf_styOf h fl
  unfold atomAcc at hA
  split at hA
  · cases hA
  split at hA <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hA
  all_goals (rename_i hs; obtain ⟨rfl, -, -⟩ := hA; rw [h1] at hs; exact (Option.some.inj hs).symm)

/-- **The lowering has the access the typing admits**: for an object of
the typing's target with a slice type (`atomTyOf`), `atomAcc` succeeds,
at the lowered type of that slice type. -/
theorem atomAcc_some {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} (hYT : Y.T = Target.x86_64_linux)
    (h : Typed.atomTyOf Y obj = some τ) (fl : Bool) :
    ∃ al lk, atomAcc Target.x86_64_linux Y.P.enums obj.ty fl = some (sty τ, al, lk) := by
  obtain ⟨-, hnv, hτ⟩ := atomTyOf_spec h
  rw [hYT] at hnv
  have h1 := atomTyOf_styOf h fl
  unfold C.atomicAccessNV at hnv
  split at hnv
  · simp at hnv
  rename_i hv
  obtain ⟨⟨c, al⟩, hacc⟩ := Option.isSome_iff_exists.mp hnv
  have hv' : obj.ty.quals.volatile = false := by simpa using hv
  unfold atomAcc
  simp only [hv', Bool.false_eq_true, ↓reduceIte, hacc, h1]
  rcases hτ with ⟨k, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨al, _, rfl⟩
  · exact ⟨al, _, rfl⟩

/-- An atomic operation's object is of no enumerated type (`atomTyOf`). -/
theorem atomTyOf_notEnum {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} (h : Typed.atomTyOf Y obj = some τ) :
    ∀ e, obj.ty.ty.nonAtomic ≠ .enum e := by
  intro e he
  simp [Typed.atomTyOf, he] at h

/-- **The object of an atomic integer read-modify-write**: of an integer
type of the slice other than `_Bool`, its non-atomic type that integer
type. -/
theorem atomTyOf_int {Y : Typed.Ctx} {obj : Ast.Expr} {τ : Ty} (h : Typed.atomTyOf Y obj = some τ)
    (hi : Typed.qIsIntTy Y.P.enums (Typed.atomBase obj.ty) = true)
    (hb : Typed.qIsBool Y.P.enums (Typed.atomBase obj.ty) = false) :
    ∃ k, τ = .int k ∧ obj.ty.ty.nonAtomic = .int k ∧ k ≠ .bool ∧ Slice.intKindOk k = true := by
  obtain ⟨hsl, -, -⟩ := atomTyOf_spec h
  obtain ⟨t, qs, w, hq, -, ht⟩ := slice_ty hsl
  have hta : obj.ty.ty.nonAtomic = t := congrArg QualType.ty hq
  rcases ctype_slice ht with ⟨k, hk, rfl | ⟨e, rfl, -⟩, rfl⟩ | ⟨q, τ', rfl, rfl⟩
  · refine ⟨k, rfl, hta, fun hkb => ?_, hk⟩
    subst hkb
    simp [Typed.qIsBool, hsl] at hb
  · exact absurd hta (atomTyOf_notEnum h e)
  · simp [Typed.qIsIntTy, hsl] at hi

/-- **The computation type of an atomic integer read-modify-write**: an
integer type of the slice other than `_Bool`, and no enumerated type,
is that integer type. -/
theorem qIsIntTy_int {es : Array EnumInfo} {ct : QualType} (hi : Typed.qIsIntTy es ct = true)
    (hb : Typed.qIsBool es ct = false) (he : ∀ e, ct.ty ≠ .enum e) :
    ∃ k, Slice.QualType.slice? es ct = some (.int k) ∧ ct.ty = .int k ∧ k ≠ .bool ∧ Slice.intKindOk k = true := by
  cases hsl : Slice.QualType.slice? es ct with
  | none => simp [Typed.qIsIntTy, hsl] at hi
  | some τ =>
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hsl
    rcases ctype_slice ht with ⟨k, hk, rfl | ⟨e, rfl, -⟩, rfl⟩ | ⟨q, τ', rfl, rfl⟩
    · refine ⟨k, rfl, rfl, fun hkb => ?_, hk⟩
      subst hkb
      simp [Typed.qIsBool, hsl] at hb
    · exact absurd rfl (he e)
    · simp [Typed.qIsIntTy, hsl] at hi

/-- An integer type of the slice: its size on x86-64, of which its lowered
width is the bits. -/
theorem intKind_size {es : Array EnumInfo} {k : IntKind} (hk : Slice.intKindOk k = true) :
    C.scalarSize Target.x86_64_linux es (.int k) = some (Target.x86_64_linux.intLayout k).size ∧
      (kbits k).n = 8 * (Target.x86_64_linux.intLayout k).size := by
  cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨rfl, rfl⟩

/-- **The computation type is no narrower** (`atomWidthOk`): its lowered
width is at least the object's. -/
theorem atomWidthOk_bits {Y : Typed.Ctx} {obj : Ast.Expr} {ct : QualType} {k kc : IntKind} (hYT : Y.T = Target.x86_64_linux)
    (hok : Typed.atomWidthOk Y obj.ty ct = true) (ho : obj.ty.ty.nonAtomic = .int k) (hc : ct.ty = .int kc)
    (hk : Slice.intKindOk k = true) (hkc : Slice.intKindOk kc = true) : (kbits k).n ≤ (kbits kc).n := by
  obtain ⟨h1, h2⟩ := intKind_size (es := Y.P.enums) hk
  obtain ⟨h3, h4⟩ := intKind_size (es := Y.P.enums) hkc
  unfold Typed.atomWidthOk at hok
  rw [hYT, ho, hc, h1, h3] at hok
  simp only [decide_eq_true_eq] at hok
  omega

/-- **A lowered atomic result has the node's type**: where the typing
gives the node the object's slice type (`atomTyOf`), a result of the
access's lowered type is of the lowered type of the node's slice type at
the flag `vol`. -/
theorem valOkAt_atom {Y : Typed.Ctx} {obj : Ast.Expr} {ty : QualType} {vo fl : Bool} {t : Sty} {al : Nat}
    {lk : LoadKind} (hA : atomAcc Target.x86_64_linux Y.P.enums obj.ty fl = some (t, al, lk))
    (h : Slice.QualType.sliceAt? Y.P.enums vo ty = Typed.atomTyOf Y obj) (x : Expr t) :
    ValOkAt Y.P.enums vo ty (some ⟨t, x⟩) :=
  valOkAt_some fun _ hτ => atomAcc_sty (h ▸ hτ) hA

end VerifiedCC.Proof.Lower
