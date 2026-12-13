/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimEnv
import VerifiedCC.Proof.Lower.Total

/-!
# Calls: the lowered signatures agree

`Lc` calls a function of the units only through its own signature
(`Lc.CallStep.internal` asks `fn.sig = sig`), where C asks the call's
function type to be compatible with the definition's and the arguments
to agree with the parameters (`C.CallStep.internal`: `Linked.CompatTy`,
`ArgsOK`). Compatibility alone does not fix the lowered parameter types
(a type without a prototype is compatible with one of any parameters),
so the agreement goes through the arguments (`call_sig`): with the typing
facts of `Typed1`, the call's parameter types are those of its
arguments (`Typed1.argList`), which agree with the definition's received
parameter types (`ArgsOK`), which are its declared ones (`ParamOK`),
whose slice types are those of its function type (`Typed1.func`); the
result types are compatible, hence of the same lowered type.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-- The slice type of a qualified type is that of its unqualified type. -/
theorem slice_ctype {q : QualType} {τ : Slice1.Ty} (h : Slice1.QualType.slice? q = some τ) :
    Slice1.CType.slice? q.ty = some τ := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  exact ht

/-- Compatible slice types are the same slice type. -/
theorem slice_compat : ∀ (τ : Slice1.Ty) {τ' : Slice1.Ty} {a b : CType}, Slice1.CType.slice? a = some τ →
    Slice1.CType.slice? b = some τ' → C.tyCompat a b = true → τ = τ'
  | τ, τ', a, b, ha, hb, hc => by
    rcases ctype_slice ha with ⟨rfl, rfl⟩ | ⟨q, σ, rfl, rfl⟩ <;>
      rcases ctype_slice hb with ⟨rfl, rfl⟩ | ⟨q', σ', rfl, rfl⟩
    · rfl
    · simp [C.tyCompat] at hc
    · simp [C.tyCompat] at hc
    · obtain ⟨t, qs, w⟩ := q
      obtain ⟨t', qs', w'⟩ := q'
      simp only [Slice1.CType.slice?, Option.map_eq_some_iff] at ha hb
      obtain ⟨σ₁, h₁, he₁⟩ := ha
      obtain ⟨σ₂, h₂, he₂⟩ := hb
      cases he₁; cases he₂
      have h₁' := slice_ctype h₁
      have h₂' := slice_ctype h₂
      simp only [QualType.ty] at h₁' h₂'
      simp only [C.tyCompat, C.qtCompat, Bool.and_eq_true] at hc
      rw [slice_compat _ h₁' h₂' hc.2]

/-- Arguments that agree with slice-typed parameters have their slice
types (no exception of C11 6.5.2.2p6 applies to slice types). -/
theorem argsOK_slices {T : Target} {exc : Bool} :
    ∀ {as ps : List CType} {vs : List C.Val}, C.ArgsOK T exc false as ps vs →
      (∀ a ∈ as, (Slice1.CType.slice? a).isSome) → (∀ p ∈ ps, (Slice1.CType.slice? p).isSome) →
      as.map Slice1.CType.slice? = ps.map Slice1.CType.slice?
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .extra h, _, _ => by cases h
  | a :: as, p :: ps, _ :: _, .cons hc hs, ha, hp => by
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (ha a (List.mem_cons_self ..))
    obtain ⟨τ', hτ'⟩ := Option.isSome_iff_exists.1 (hp p (List.mem_cons_self ..))
    have he : τ = τ' := by
      rcases hc with hc | ⟨-, hx | ⟨hx₁, -⟩⟩
      · exact slice_compat τ hτ hτ' hc
      · obtain ⟨k, k', x, hk, hu, -⟩ := hx
        rcases ctype_slice hτ with ⟨rfl, -⟩ | ⟨q, _, rfl, -⟩ <;>
          rcases ctype_slice hτ' with ⟨rfl, -⟩ | ⟨q', _, rfl, -⟩ <;> simp at hk
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [C.corrUnsigned] at hu
      · rcases ctype_slice hτ with ⟨rfl, -⟩ | ⟨q, σ, rfl, -⟩
        · simp [C.charOrVoidPtr] at hx₁
        · obtain ⟨t, qs, w⟩ := q
          simp only [Slice1.CType.slice?, Option.map_eq_some_iff] at hτ
          obtain ⟨σ₁, h₁, -⟩ := hτ
          have := slice_ctype h₁
          simp only [QualType.ty] at this
          cases t with
          | void => simp [Slice1.CType.slice?] at this
          | int k => cases k <;> simp_all [C.charOrVoidPtr, Slice1.CType.slice?]
          | _ => simp [C.charOrVoidPtr] at hx₁
    simp only [List.map_cons, hτ, hτ', he, List.cons.injEq, true_and]
    exact argsOK_slices hs (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hp x (List.mem_cons_of_mem _ hx))

/-- `argList`: the arguments have the parameters' slice types. -/
theorem argList_slices {Y : Typed1.Ctx} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed1.argList Y es qs = true →
      es.map (fun e => Slice1.QualType.slice? e.ty) = qs.map Slice1.QualType.slice? ∧
        ∀ q ∈ qs, (Slice1.QualType.slice? q).isSome
  | [], [], _ => ⟨rfl, by simp⟩
  | e :: es, q :: qs, h => by
    simp only [Typed1.argList, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
    obtain ⟨ih₁, ih₂⟩ := argList_slices h₃
    simp only [Typed1.tyOf] at h₁
    refine ⟨by simp only [List.map_cons, ih₁, h₁], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h₂
    · exact ih₂ x hx
  | [], _ :: _, h | _ :: _, [], h => by simp [Typed1.argList] at h

/-- Lists of slice-typed qualified types, by their unqualified types. -/
theorem map_slice_ctype {l : List QualType} (h : ∀ q ∈ l, (Slice1.QualType.slice? q).isSome) :
    l.map (fun q => Slice1.CType.slice? q.ty) = l.map Slice1.QualType.slice? := by
  apply List.map_congr_left
  intro q hq
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (h q hq)
  rw [hτ, slice_ctype hτ]

theorem void_of_isVoidTy {r : QualType} (h : Slice1.isVoidTy r = true) : r.ty = .void := by
  obtain ⟨t, q, w⟩ := r; cases t <;> simp_all [Slice1.isVoidTy, QualType.ty]

theorem slice_ne_void {q : QualType} {τ : Slice1.Ty} (h : Slice1.QualType.slice? q = some τ) : q.ty ≠ .void := by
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
    (hr : (Slice1.QualType.slice? r).isSome ∨ Slice1.isVoidTy r = true)
    (hr' : (Slice1.QualType.slice? r').isSome ∨ Slice1.isVoidTy r' = true) :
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
    rcases ctype_slice this with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [C.tyCompat] at hc
  · have hv := void_of_isVoidTy hr
    simp only [QualType.ty] at hv; subst hv
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hr'
    have := slice_ctype hτ; simp only [QualType.ty] at this
    rcases ctype_slice this with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [C.tyCompat] at hc
  · exact .inl ⟨void_of_isVoidTy hr, void_of_isVoidTy hr'⟩

/-- **The lowered signatures agree.** A call through the function type
`fty` with the typing facts of `Typed1` (`argList`, `funTypeOk`) to a
definition with those of `Typed1.func`, whose parameters are bound as its
lowering binds them (`ParamOK`), with C's conditions for the call
(compatible types, `ArgsOK`): the lowered definition's signature is the
call's. -/
theorem call_sig {Y : Typed1.Ctx} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {cargs : List Ast.Expr} {fty : FunType} {sig : Sig} {exc : Bool} {vs : List C.Val}
    (htf : Typed1.func Target.x86_64_linux P d body = true) (hf : Lower.func Target.x86_64_linux P d body = .ok fn)
    (hpar : Pw (ParamOK Target.x86_64_linux (funcCtx Target.x86_64_linux P body).E.slotOf fn.slots)
      body.params.toList fn.params)
    (hal : Typed1.argList Y cargs fty.params = true) (hft : Typed1.funTypeOk fty = true)
    (hsig : sigOf? Target.x86_64_linux fty = some sig) (hc : C.tyCompat (.function d.type) (.function fty) = true)
    (hargs : C.ArgsOK Target.x86_64_linux exc false (cargs.map (·.ty.ty)) (body.params.toList.map (·.incoming.ty)) vs) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf
  simp only [Typed1.func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at htf
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hps⟩, hpty⟩, hdft⟩, -⟩, -⟩, -⟩ := htf
  obtain ⟨hsl, hfsl⟩ := argList_slices hal
  -- The incoming types are the declared ones.
  have hinc : ∀ {params : List Param} {lps : List (SlotId × Sty)},
      Pw (ParamOK Target.x86_64_linux (funcCtx Target.x86_64_linux P body).E.slotOf fn.slots) params lps →
      params.map (·.incoming.ty) = params.map (·.var.type.ty) := by
    intro params lps h
    induction h with
    | nil => rfl
    | cons hp _ ih => simp only [List.map_cons, hp.2.1, ih]
  have hinc' := hinc hpar
  have hcs : ∀ e ∈ cargs, (Slice1.CType.slice? e.ty.ty).isSome := by
    intro e he
    have : Slice1.QualType.slice? e.ty ∈ fty.params.map Slice1.QualType.slice? := by
      rw [← hsl]; exact List.mem_map_of_mem he
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 this
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hfsl q hq)
    rw [hτ] at hqe
    rw [slice_ctype hqe.symm]; rfl
  have hps' : ∀ p ∈ body.params.toList, (Slice1.CType.slice? p.incoming.ty).isSome := by
    intro p hp
    have : p.incoming.ty ∈ body.params.toList.map (·.var.type.ty) := by
      rw [← hinc']; exact List.mem_map_of_mem hp
    obtain ⟨p', hp', he⟩ := List.mem_map.1 this
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hps p' hp')
    rw [← he, slice_ctype hτ]; rfl
  have hA := argsOK_slices hargs (by simpa using hcs) (by simpa using hps')
  simp only [List.map_map] at hA
  -- The parameter slice types.
  have hpe : fty.params.map Slice1.QualType.slice? = d.type.params.map Slice1.QualType.slice? := by
    rw [← hsl, ← hpty]
    have h₁ : cargs.map (fun e => Slice1.QualType.slice? e.ty) = cargs.map (fun e => Slice1.CType.slice? e.ty.ty) := by
      have := map_slice_ctype (l := cargs.map (·.ty)) (by
        intro q hq; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
        have : Slice1.QualType.slice? e.ty ∈ fty.params.map Slice1.QualType.slice? := by
          rw [← hsl]; exact List.mem_map_of_mem he
        obtain ⟨q, hq, hqe⟩ := List.mem_map.1 this
        rw [← hqe]; exact hfsl q hq)
      simpa [List.map_map] using this.symm
    have h₂ : body.params.toList.map (fun p => Slice1.QualType.slice? p.var.type) =
        body.params.toList.map (fun p => Slice1.CType.slice? p.var.type.ty) := by
      have := map_slice_ctype (l := body.params.toList.map (·.var.type)) (by
        intro q hq; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact hps p hp)
      simpa [List.map_map] using this.symm
    have h₃ : body.params.toList.map (fun p => Slice1.CType.slice? p.incoming.ty) =
        body.params.toList.map (fun p => Slice1.CType.slice? p.var.type.ty) := by
      have := congrArg (List.map Slice1.CType.slice?) hinc'
      simpa [List.map_map] using this
    rw [h₁, h₂, ← h₃]
    exact hA
  have hdps : ∀ q ∈ d.type.params, (Slice1.QualType.slice? q).isSome := by
    simp only [Typed1.funTypeOk, Bool.and_eq_true, List.all_eq_true] at hdft; exact hdft.1
  have hmp := (params_mapM fty.params d.type.params hfsl hpe).trans
    (params_mapM fty.params fty.params hfsl rfl).symm
  -- The result types.
  have hr : (d.type.ret.ty = .void ∧ fty.ret.ty = .void) ∨
      (d.type.ret.ty ≠ .void ∧ fty.ret.ty ≠ .void ∧
        styOf? Target.x86_64_linux d.type.ret.ty = styOf? Target.x86_64_linux fty.ret.ty) := by
    have hrc : C.qtCompat d.type.ret fty.ret = true := by
      simp only [C.tyCompat] at hc
      exact funCompat_ret hc
    have hd : (Slice1.QualType.slice? d.type.ret).isSome ∨ Slice1.isVoidTy d.type.ret = true := by
      simp only [Typed1.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hdft; exact hdft.2
    have hg : (Slice1.QualType.slice? fty.ret).isSome ∨ Slice1.isVoidTy fty.ret = true := by
      simp only [Typed1.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hft; exact hft.2
    exact ret_agree hrc hd hg
  rw [← sigOf?_congr hmp hr, hfs] at hsig
  exact Option.some.inj hsig

end VerifiedCC.Proof.Lower
