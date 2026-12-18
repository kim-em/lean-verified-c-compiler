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
(a type without a prototype is compatible with one of any parameters),
so the agreement goes through the arguments (`call_sig`): with the typing
facts of `Typed`, the call's parameter types are those of its
arguments (`Typed.argList`), which agree with the definition's received
parameter types (`ArgsOK`), which slice as its declared ones (`Slice.check`, `SF.defIncomingAt`),
whose slice types are those of its function type (`Typed.func`); the
result types are compatible, hence of the same lowered type. It holds at
the flag `fl` of the floats slice (`sigOf?` and the typing at `fl`), from
the compatible types' signatures at `fl` (`Common.sigOf?_compatIn`).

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

/-- Compatible slice types are the same slice type. -/
theorem slice_compat : ∀ (τ : Slice.Ty) {τ' : Slice.Ty} {a b : CType}, Slice.CType.slice? a = some τ →
    Slice.CType.slice? b = some τ' → C.tyCompat a b = true → τ = τ'
  | τ, τ', a, b, ha, hb, hc => by
    rcases ctype_slice ha with ⟨k₁, -, rfl, rfl⟩ | ⟨q, σ, rfl, rfl⟩ <;>
      rcases ctype_slice hb with ⟨k₂, -, rfl, rfl⟩ | ⟨q', σ', rfl, rfl⟩
    · simp only [C.tyCompat] at hc
      obtain rfl := IntKind.eq_of_beq' hc; rfl
    · simp [C.tyCompat] at hc
    · simp [C.tyCompat] at hc
    · -- A slice type compatible with a pointer to `void` (or a
      -- structure) has the same target, and no other slice type does.
      have noS₂ : ∀ {t qs w σ₂}, Slice.QualType.slice? q' = some σ₂ →
          C.qtCompat (.mk t qs w) q' = true → (∀ k, t ≠ .int k) → (∀ r, t ≠ .pointer r) → False := by
        intro t qs w σ₂ h₂ hc ht hp
        obtain ⟨t', qs', w'⟩ := q'
        have h₂' := slice_ctype h₂
        simp only [QualType.ty] at h₂'
        rcases ctype_slice h₂' with ⟨k, -, rfl, -⟩ | ⟨r, _, rfl, -⟩ <;>
          cases t <;> simp_all [C.tyCompat, C.qtCompat]
      have noS₁ : ∀ {t qs w σ₁}, Slice.QualType.slice? q = some σ₁ →
          C.qtCompat q (.mk t qs w) = true → (∀ k, t ≠ .int k) → (∀ r, t ≠ .pointer r) → False := by
        intro t qs w σ₁ h₁ hc ht hp
        obtain ⟨t', qs', w'⟩ := q
        have h₁' := slice_ctype h₁
        simp only [QualType.ty] at h₁'
        rcases ctype_slice h₁' with ⟨k, -, rfl, -⟩ | ⟨r, _, rfl, -⟩ <;>
          cases t <;> simp_all [C.tyCompat, C.qtCompat]
      rcases ptr_slice ha with ⟨c, qs, w, rfl, he₁⟩ | ⟨qs, w, rfl, he₁⟩ | ⟨σ₁, h₁, he₁⟩
      · cases he₁
        rcases ptr_slice hb with ⟨c', qs', w', rfl, he₂⟩ | ⟨qs', w', rfl, he₂⟩ | ⟨σ₂, h₂, he₂⟩
        · cases he₂
          simp only [C.tyCompat, C.qtCompat, Bool.and_eq_true, beq_iff_eq] at hc
          rw [hc.2]
        · simp [C.tyCompat, C.qtCompat] at hc
        · simp only [C.tyCompat] at hc
          exact (noS₂ h₂ hc (by simp) (by simp)).elim
      · cases he₁
        rcases ptr_slice hb with ⟨c', qs', w', rfl, he₂⟩ | ⟨qs', w', rfl, he₂⟩ | ⟨σ₂, h₂, he₂⟩
        · simp [C.tyCompat, C.qtCompat] at hc
        · cases he₂; rfl
        · simp only [C.tyCompat] at hc
          exact (noS₂ h₂ hc (by simp) (by simp)).elim
      · cases he₁
        rcases ptr_slice hb with ⟨c', qs', w', rfl, he₂⟩ | ⟨qs', w', rfl, he₂⟩ | ⟨σ₂, h₂, he₂⟩
        · simp only [C.tyCompat] at hc
          exact (noS₁ h₁ hc (by simp) (by simp)).elim
        · simp only [C.tyCompat] at hc
          exact (noS₁ h₁ hc (by simp) (by simp)).elim
        · cases he₂
          obtain ⟨t, qs, w⟩ := q
          obtain ⟨t', qs', w'⟩ := q'
          have h₁' := slice_ctype h₁
          have h₂' := slice_ctype h₂
          simp only [QualType.ty] at h₁' h₂'
          simp only [C.tyCompat, C.qtCompat, Bool.and_eq_true] at hc
          rw [slice_compat _ h₁' h₂' hc.2]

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

/-- Two function types with the same lowered parameters and result types
of the same lowered type (or both `void`) have the same signature. -/
theorem sigOf?_congr {T : Target} {f g : FunType}
    (hp : f.params.mapM (fun q => styOf? T q.ty) = g.params.mapM (fun q => styOf? T q.ty))
    (hr : (f.ret.ty = .void ∧ g.ret.ty = .void) ∨
      (f.ret.ty ≠ .void ∧ g.ret.ty ≠ .void ∧ styOf? T f.ret.ty = styOf? T g.ret.ty)) :
    sigOf? T f = sigOf? T g := by
  unfold sigOf?
  rw [hp]
  cases g.params.mapM (fun q => styOf? T q.ty) with
  | none => rfl
  | some ps =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rcases hr with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
    · rw [h₁, h₂]
    · split
      · rename_i h; exact absurd h h₁
      · rw [h₃]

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

/-- **The lowered signatures agree.** A call through the function type
`fty` with the typing facts of `Typed` (`argList`, `funTypeOk`) to a
definition with those of `Typed.func`, whose received parameter types
slice as the declared ones (`SF.defIncomingAt`), with C's conditions for the call
(compatible types, `ArgsOK`): the lowered definition's signature is the
call's. -/
theorem call_sig {fl : Bool} {Y : Typed.Ctx} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {cargs : List Ast.Expr} {fty : FunType} {sig : Sig} {exc : Bool} {vs : List C.Val} {L : C.Linked} {u₁ u₂ : Nat}
    (htf : Typed.func Target.x86_64_linux P d body fl = true) (hf : Lower.func Target.x86_64_linux P d body fl = .ok fn)
    (_hpi : ∀ p ∈ body.params.toList, Slice.QualType.slice? p.incoming = Slice.QualType.slice? p.var.type)
    (_hal : Typed.argList Y cargs fty.params fl = true) (hft : Typed.funTypeOk fty fl = true)
    (hsig : sigOf? Target.x86_64_linux fty fl = some sig) (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (_hargs : C.ArgsOK Target.x86_64_linux (L.CompatTy u₂ u₁) exc false (cargs.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs)
    (_hexc : exc = false) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf
  have proto : ∀ {f : FunType}, Typed.funTypeOk f fl = true → f.prototyped = true := fun h => by
    cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true] at h <;> exact h.1.1.2
  have hdp : d.type.prototyped = true := proto (Progress.func_funType htf)
  have hfp : fty.prototyped = true := proto hft
  obtain ⟨R, -, -, hc⟩ := hc
  simp only [C.tyCompatIn] at hc
  exact VerifiedCC.Proof.Common.sigOf?_compatIn Target.x86_64_linux hc hdp hfp hfs hsig

end VerifiedCC.Proof.Lower
