/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimEnv
import VerifiedCC.Proof.Lower.Total
import VerifiedCC.Proof.Common.CompatSig

/-!
# Calls: the lowered signatures agree

`Lc` calls a function of the units only through its own signature
(`Lc.CallStep.internal` asks `fn.sig = sig`), where C asks the call's
function type to be compatible with the definition's and the arguments
to agree with the parameters (`C.CallStep.internal`: `Linked.CompatTy`,
`ArgsOK`). Compatibility alone does not fix the lowered parameter types
(a type without a prototype is compatible with a prototype without an
ellipsis whose parameter types are unchanged by the default argument
promotions and whose result type is compatible, C17 6.7.6.3p15). When
both types are prototyped (`call_sig`'s explicit premise), compatible
prototyped function types have compatible parameter and result types
(C17 6.7.6.3p15), so the same lowered signature; a call without a
prototype of a static K&R definition instead lowers at the call type,
compatible with the definition's entry type (`Slice.defType`,
`Slice.CallDefOK`: `call_sig_def`) (`call_sig`, `Common.sigOf?_compatIn`, across units
through their enumerated types' tables). It holds at the flag `fl` of
the floats slice (`sigOf?` and the typing at `fl`): compatible floating
types are the same floating type.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-- The slice type of a qualified type is that of its unqualified type. -/
theorem slice_ctype {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? q = some τ) :
    Slice.CType.slice? q.ty = some τ := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  exact ht

/-- `QualType.elem?` of a type that is no array of a fixed length and no
floating type (`Slice.Ty.flt`, #869) is its
`CType.slice?` (with the slice's qualifiers). -/
theorem elem_of_nonarray {t : CType} {qs : Quals} {w : Option String} {σ : Slice.Ty}
    (h : Slice.QualType.elem? (.mk t qs w) = some σ) (ht : ∀ e n, t ≠ .array e (.fixed n))
    (hf : ∀ k, t ≠ .float k) :
    Slice.CType.slice? t = some σ := by
  cases t with
  | array e n =>
    cases n with
    | fixed n => exact absurd rfl (ht e n)
    | _ => simp [Slice.QualType.elem?, Slice.CType.slice?] at h
  | float k => exact absurd rfl (hf k)
  | _ =>
    simp only [Slice.QualType.elem?] at h
    split at h
    · exact h
    · cases h

/-- An element type of the slice that is a floating type is `Slice.Ty.flt`
of it (#869). -/
theorem elem_float {k : FloatKind} {qs : Quals} {w : Option String} {σ : Slice.Ty}
    (h : Slice.QualType.elem? (.mk (.float k) qs w) = some σ) : σ = .flt k := by
  cases k <;> simp only [Slice.QualType.elem?, Slice.CType.slice?] at h
  all_goals (try split at h) <;> simp_all

mutual
/-- Compatible slice types are the same slice type. -/
theorem slice_compat : ∀ (τ : Slice.Ty) {τ' : Slice.Ty} {a b : CType}, Slice.CType.slice? a = some τ →
    Slice.CType.slice? b = some τ' → C.tyCompat a b = true → τ = τ'
  | τ, τ', a, b, ha, hb, hc => by
    rcases ctype_slice ha with ⟨k₁, -, rfl, rfl⟩ | ⟨q, σ, hq, rfl⟩
    · rcases ctype_slice hb with ⟨k₂, -, rfl, rfl⟩ | ⟨q', σ', rfl, rfl⟩
      · simp only [C.tyCompat] at hc
        obtain rfl := IntKind.eq_of_beq' hc; rfl
      · simp [C.tyCompat] at hc
    rw [hq] at ha hc
    rcases ctype_slice hb with ⟨k₂, -, rfl, rfl⟩ | ⟨q', σ', rfl, rfl⟩
    · simp [C.tyCompat] at hc
    · -- A slice type compatible with a pointer to `void` (or a
      -- structure) has the same target, and no other slice type does.
      have noS₂ : ∀ {t qs w σ₂}, Slice.QualType.elem? q' = some σ₂ →
          C.qtCompat (.mk t qs w) q' = true → (∀ k, t ≠ .int k) → (∀ r, t ≠ .pointer r) →
          (∀ e n, t ≠ .array e n) → (∀ k, t ≠ .float k) → False := by
        intro t qs w σ₂ h₂ hc ht hp ha hf
        obtain ⟨t', qs', w'⟩ := q'
        cases t' with
        | array e n => cases t <;> simp_all [C.tyCompat, C.qtCompat]
        | float k => cases t <;> simp_all [C.tyCompat, C.qtCompat]
        | _ =>
          have h₂' := elem_of_nonarray h₂ (by simp) (by simp)
          rcases ctype_slice h₂' with ⟨k, -, h, -⟩ | ⟨r, _, h, -⟩ <;> cases h <;>
            cases t <;> simp_all [C.tyCompat, C.qtCompat]
      have noS₁ : ∀ {t qs w σ₁}, Slice.QualType.elem? q = some σ₁ →
          C.qtCompat q (.mk t qs w) = true → (∀ k, t ≠ .int k) → (∀ r, t ≠ .pointer r) →
          (∀ e n, t ≠ .array e n) → (∀ k, t ≠ .float k) → False := by
        intro t qs w σ₁ h₁ hc ht hp ha hf
        obtain ⟨t', qs', w'⟩ := q
        cases t' with
        | array e n => cases t <;> simp_all [C.tyCompat, C.qtCompat]
        | float k => cases t <;> simp_all [C.tyCompat, C.qtCompat]
        | _ =>
          have h₁' := elem_of_nonarray h₁ (by simp) (by simp)
          rcases ctype_slice h₁' with ⟨k, -, h, -⟩ | ⟨r, _, h, -⟩ <;> cases h <;>
            cases t <;> simp_all [C.tyCompat, C.qtCompat]
      rcases ptr_slice ha with ⟨c, qs, w, rfl, he₁⟩ | ⟨qs, w, rfl, he₁⟩ | ⟨σ₁, h₁, he₁⟩
      · cases he₁
        rcases ptr_slice hb with ⟨c', qs', w', rfl, he₂⟩ | ⟨qs', w', rfl, he₂⟩ | ⟨σ₂, h₂, he₂⟩
        · cases he₂
          simp only [C.tyCompat, C.qtCompat, Bool.and_eq_true, beq_iff_eq] at hc
          rw [hc.2]
        · simp [C.tyCompat, C.qtCompat] at hc
        · simp only [C.tyCompat] at hc
          exact (noS₂ h₂ hc (by simp) (by simp) (by simp) (by simp)).elim
      · cases he₁
        rcases ptr_slice hb with ⟨c', qs', w', rfl, he₂⟩ | ⟨qs', w', rfl, he₂⟩ | ⟨σ₂, h₂, he₂⟩
        · simp [C.tyCompat, C.qtCompat] at hc
        · cases he₂; rfl
        · simp only [C.tyCompat] at hc
          exact (noS₂ h₂ hc (by simp) (by simp) (by simp) (by simp)).elim
      · cases he₁
        rcases ptr_slice hb with ⟨c', qs', w', rfl, he₂⟩ | ⟨qs', w', rfl, he₂⟩ | ⟨σ₂, h₂, he₂⟩
        · simp only [C.tyCompat] at hc
          exact (noS₁ h₁ hc (by simp) (by simp) (by simp) (by simp)).elim
        · simp only [C.tyCompat] at hc
          exact (noS₁ h₁ hc (by simp) (by simp) (by simp) (by simp)).elim
        · cases he₂
          simp only [C.tyCompat] at hc
          rw [elem_compat h₁ h₂ hc]
termination_by _ _ a => sizeOf a
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- Compatible element types of the slice (`Slice.QualType.elem?`) are
the same slice type: arrays of compatible elements of one fixed length
(C17 6.7.6.2p6), or compatible slice types. -/
theorem elem_compat : ∀ {q q' : QualType} {σ σ' : Slice.Ty}, Slice.QualType.elem? q = some σ →
    Slice.QualType.elem? q' = some σ' → C.qtCompat q q' = true → σ = σ'
  | .mk t qs w, .mk t' qs' w', σ, σ', h₁, h₂, hc => by
    by_cases ht : ∃ e n, t = .array e (.fixed n)
    · obtain ⟨e, n, ht⟩ := ht
      rw [ht] at h₁ hc
      simp only [Slice.QualType.elem?] at h₁
      split at h₁
      · obtain ⟨σe, he, rfl⟩ := Option.map_eq_some_iff.1 h₁
        cases t' with
        | array e' n' =>
          cases n' with
          | fixed n' =>
            simp only [Slice.QualType.elem?] at h₂
            split at h₂
            · obtain ⟨σe', he', rfl⟩ := Option.map_eq_some_iff.1 h₂
              simp only [C.qtCompat, C.tyCompat, C.arrayLenCompat, Bool.and_eq_true, beq_iff_eq] at hc
              rw [elem_compat he he' hc.2.1, hc.2.2]
            · cases h₂
          | _ => simp [Slice.QualType.elem?, Slice.CType.slice?] at h₂
        | _ => simp [C.qtCompat, C.tyCompat] at hc
      · cases h₁
    · have ht' : ∀ e n, t ≠ .array e (.fixed n) := fun e n h => ht ⟨e, n, h⟩
      -- A floating element (`Slice.Ty.flt`, #869): compatible only with
      -- the same floating type.
      by_cases hf : ∃ k, t = .float k
      · obtain ⟨k, rfl⟩ := hf
        cases t' with
        | float k' =>
          simp only [C.qtCompat, C.tyCompat, Bool.and_eq_true] at hc
          obtain rfl : k = k' := by cases k <;> cases k' <;> first | rfl | exact absurd hc.2 (by decide)
          rw [elem_float h₁, elem_float h₂]
        | _ => simp [C.qtCompat, C.tyCompat] at hc
      have hf' : ∀ k, t ≠ .float k := fun k h => hf ⟨k, h⟩
      have h₁' := elem_of_nonarray h₁ ht' hf'
      simp only [C.qtCompat, Bool.and_eq_true] at hc
      by_cases ht₂ : ∃ e n, t' = .array e (.fixed n)
      · obtain ⟨e, n, rfl⟩ := ht₂
        have : Slice.CType.slice? t ≠ none := by rw [h₁']; simp
        cases t <;> simp_all [C.tyCompat, Slice.CType.slice?]
      · by_cases hf₂ : ∃ k, t' = .float k
        · obtain ⟨k, rfl⟩ := hf₂
          cases t <;> simp_all [C.tyCompat]
        · exact slice_compat σ h₁' (elem_of_nonarray h₂ (fun e n h => ht₂ ⟨e, n, h⟩) fun k h => hf₂ ⟨k, h⟩) hc.2
termination_by q => sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)
end

/-- `argList`: the arguments have the parameters' slice types. -/
theorem argList_slices {Y : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList Y es qs = true →
      es.map (fun e => Slice.QualType.slice? e.ty) = qs.map Slice.QualType.slice? ∧
        ∀ q ∈ qs, (Slice.QualType.slice? q).isSome
  | [], [], _ => ⟨rfl, by simp⟩
  | e :: es, q :: qs, h => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
    obtain ⟨ih₁, ih₂⟩ := argList_slices h₃
    simp only [Typed.tyOf] at h₁
    refine ⟨by simp only [List.map_cons, ih₁, h₁], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₂
    · exact ih₂ x hx
  | [], _ :: _, h | _ :: _, [], h => by simp [Typed.argList] at h

/-- Lists of slice-typed qualified types, by their unqualified types. -/
theorem map_slice_ctype {l : List QualType} (h : ∀ q ∈ l, (Slice.QualType.slice? q).isSome) :
    l.map (fun q => Slice.CType.slice? q.ty) = l.map Slice.QualType.slice? := by
  apply List.map_congr_left
  intro q hq
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (h q hq)
  rw [hτ, slice_ctype hτ]

theorem void_of_isVoidTy {r : QualType} (h : Slice.isVoidTy r = true) : r.ty = .void := by
  obtain ⟨t, q, w⟩ := r; cases t <;> simp_all [Slice.isVoidTy, QualType.ty]

theorem slice_ne_void {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? q = some τ) : q.ty ≠ .void := by
  intro hv; rw [slice_none_of_void hv] at h; cases h

theorem funCompat_ret {f g : FunType} (h : C.funCompat f g = true) : C.qtCompat f.ret g.ret = true := by
  cases f; cases g; simp only [C.funCompat, Bool.and_eq_true] at h; exact h.1

/-- Compatible result types of the slice (or `void`) lower alike. -/
theorem ret_agree {r r' : QualType} (hc : C.qtCompat r r' = true)
    (hr : (Slice.QualType.slice? r).isSome ∨ Slice.isVoidTy r = true)
    (hr' : (Slice.QualType.slice? r').isSome ∨ Slice.isVoidTy r' = true) :
    (r.ty = .void ∧ r'.ty = .void) ∨
      (r.ty ≠ .void ∧ r'.ty ≠ .void ∧ styOf? Target.x86_64_linux r.ty = styOf? Target.x86_64_linux r'.ty) := by
  obtain ⟨t, q, w⟩ := r
  obtain ⟨t', q', w'⟩ := r'
  simp only [C.qtCompat, Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
  rcases hr with hr | hr <;> rcases hr' with hr' | hr'
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hr
    obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.1 hr'
    have := slice_compat τ (slice_ctype hτ) (slice_ctype hτ') hc
    subst this
    exact .inr ⟨slice_ne_void hτ, slice_ne_void hτ', by rw [styOf?_slice hτ, styOf?_slice hτ']⟩
  · have hv := void_of_isVoidTy hr'
    simp only [QualType.ty] at hv; subst hv
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hr
    have := slice_ctype hτ; simp only [QualType.ty] at this
    rcases ctype_slice this with ⟨_, -, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [C.tyCompat] at hc
  · have hv := void_of_isVoidTy hr
    simp only [QualType.ty] at hv; subst hv
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hr'
    have := slice_ctype hτ; simp only [QualType.ty] at this
    rcases ctype_slice this with ⟨_, -, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [C.tyCompat] at hc
  · exact .inl ⟨void_of_isVoidTy hr, void_of_isVoidTy hr'⟩

/-- **The lowered signatures agree.** A call through the prototyped
function type `fty` (`funTypeOk`) to a definition whose type is
prototyped too, with C's compatibility of the two types: the lowered
definition's signature is the call's. -/
theorem call_sig {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat}
    (hdp : d.type.prototyped = true) (hf : Lower.func Target.x86_64_linux P d body fl = .ok fn)
    (hft : Typed.funTypeOk fty fl = true)
    (hsig : sigOf? Target.x86_64_linux fty fl = some sig) (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty)) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf
  rw [Frontend.Slice.defType_of_prototyped hdp] at hfs
  have hfp : fty.prototyped = true := by
    cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true] at hft <;> exact hft.1.1.2
  obtain ⟨R, -, -, hc⟩ := hc
  simp only [C.tyCompatIn] at hc
  exact VerifiedCC.Proof.Common.sigOf?_compatIn Target.x86_64_linux hc hdp hfp hfs hsig

/-- **The lowered signatures agree**, for a call of a definition whose
type, at which it is entered (`Slice.defType`), is compatible with the
type the call passes its arguments as (`Slice.CallDefOK`'s second case:
a call without a prototype, or of a function without one). -/
theorem call_sig_def {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {cargs : Array Expr} {sig : Sig}
    (hf : Lower.func Target.x86_64_linux P d body fl = .ok fn)
    (hc : C.funCompat (Frontend.Slice.defType d body) (Frontend.Slice.callType fty cargs) = true)
    (hsig : sigOf? Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some sig) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf
  rw [VerifiedCC.Proof.Common.sigOf?_compatAt _ fl hc (by simp) (by simp)] at hfs
  exact Option.some.inj (hfs.symm.trans hsig)

end VerifiedCC.Proof.Lower
