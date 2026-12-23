/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolSim
import VerifiedCC.Proof.Lower.SliceV
import VerifiedCC.Proof.Lower.ExprOwn

/-!
# The access of a volatile head

Volatile part (c), c-2a-iii-2c: a volatile load or simple assignment
admitted by the progress invariant (`Progress.VolOK`) asks only that the
node's type and the lvalue's have one slice type (`sliceV?`), not that
they are equal. The lowering types a load by the conversion's result type
(`OwnAt.vload`: `styOf?` of the node's `ty`, C17 6.3.2.1p2) and a store
by the left operand's type (`OwnAt.vstore`: `styOf?` of `lv.ty`, C17
6.5.16p3), while C's `VolStep` accesses at the lvalue's type. For the
load they agree: one slice type is one integer kind, so
one type, or two pointer types, which lower alike (`styOf?` of a pointer
does not depend on its pointee). So the lvalue's type lowers to the same
`Sty`, and its access is the lowered chunk (`volOK_access`), given the
lowering's `volOk` premise, which refuses a pointer to a function (whose
C chunk `.fnPtr` is not the lowered `.ptr`'s, `void (*volatile fp)(void)`),
or C's
`_Bool` access chunk `.bool` for a `_Bool`, which the load
(`vload_bool_sim`) and the store (`ChunkR.store_iff`) both use.

Owner: the volatile lane (c-2a-iii-2c).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- **Two types of one slice type (`sliceV?`) lower alike**, at either
flag: they are one integer type, or two pointer types. -/
theorem styOf?_sliceV_eq {es : Array EnumInfo} {T : Target} {fl : Bool} {q q' : QualType} {τ : Ty}
    (h : Slice.QualType.sliceV? es q = some τ) (h' : Slice.QualType.sliceV? es q' = some τ) :
    styOf? es T q.ty fl = styOf? es T q'.ty fl := by
  obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_ty h
  obtain ⟨t', qs', w', rfl, ht'⟩ := sliceV_ty h'
  simp only [QualType.ty]
  have hint : ∀ {t : CType} {k : IntKind}, (t = .int k ∨ ∃ e, t = .enum e ∧ Slice.enumSliceKind? es e = some k) →
      styOf? es T t fl = styOf? es T (.int k) fl := by
    rintro t k (rfl | ⟨e, rfl, he⟩)
    · rfl
    · exact styOf?_enum_int he
  rcases ctype_sliceV ht with ⟨k, -, hk₁, rfl⟩ | ⟨p, σ, rfl, rfl⟩
  · rcases ctype_sliceV ht' with ⟨k', -, hk₂, hk⟩ | ⟨_, _, -, hk⟩
    · cases hk; rw [hint hk₁, hint hk₂]
    · cases hk
  · rcases ctype_sliceV ht' with ⟨_, -, -, hk⟩ | ⟨p', _, rfl, -⟩
    · cases hk
    · cases fl <;> rfl

/-- **The access of a volatile head at the lvalue's type**: the lvalue's
type `q` has the node type's lowered type `t`, and C's access through it
is the lowered chunk at the lvalue type's alignment, or C's `_Bool`
access chunk (for a load or a store). -/
theorem volOK_access {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {fl : Bool} {q ty : QualType} {t : Sty} {al : Nat}
    (hτ : ∃ τ, Slice.QualType.sliceV? es ty = some τ ∧ Slice.QualType.sliceV? es q = some τ)
    (hacc : (C.accessOf T es q).isSome) (hs : styOf? es T ty.ty fl = some t) (hal : C.alignOf T es q.ty = some al)
    (hk : volOk t (readKind T es q) = true) :
    styOf? es T q.ty fl = some t ∧
      ((q.ty ≠ .int .bool ∧ C.accessOf T es q = some (Cfg.chunkOf t, al)) ∨
        (q.ty = .int .bool ∧ t = .int .b8 false ∧ C.accessOf T es q = some (.bool, al))) := by
  obtain ⟨τ, h₁, h₂⟩ := hτ
  have hs' : styOf? _ T q.ty fl = some t := (styOf?_sliceV_eq (fl := fl) h₂ h₁).trans hs
  refine ⟨hs', ?_⟩
  have hf : ∀ f, t ≠ .flt f := by rintro f rfl; simp [volOk] at hk
  have hs₀ := styOf?_scalar_fl hs' hf
  obtain ⟨⟨c, al'⟩, ha⟩ := Option.isSome_iff_exists.mp hacc
  by_cases hb : q.ty = .int .bool
  · obtain ⟨rfl, hal'⟩ := chunk_of_bool hb ha
    rw [hal] at hal'; cases hal'
    rw [hb] at hs₀
    simp only [styOf?] at hs₀
    split at hs₀
    · cases hs₀; exact .inr ⟨hb, rfl, ha⟩
    · cases hs₀
  · have hnf : ¬ IsFnPtr q.ty := by
      intro hfp
      obtain ⟨f, qs, w, hq⟩ := isFnPtr_inv hfp
      have hc : C.chunkOf T es q.ty = some .fnPtr := by rw [hq]; rfl
      have hrk : readKind T es q = .fnPtr := by
        unfold readKind C.accessOf; rw [hc, hal]
      rw [hrk] at hk; cases t <;> simp [volOk] at hk
    obtain ⟨rfl, hal'⟩ := chunk_of_sty hs₀ hnf hb ha
    rw [hal] at hal'; cases hal'
    exact .inl ⟨hb, ha⟩

end VerifiedCC.Proof.Lower
