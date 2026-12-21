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
prototype of a definition of the unit without one instead lowers at
the call type, compatible with the definition's entry type
(`Slice.defType`, `Slice.CallDefOK`: `call_sig_def`), and a prototyped
call of another unit's definition without one lowers at the
prototype's types, which C's argument check `ArgsOK` makes the
definition's promoted parameter types (`call_sig_old`) (`call_sig`, `Common.sigOf?_compatIn`, across units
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


/-! ### A prototyped call of another unit's old-style definition

An external definition without a prototype (a K&R one, or `T f() { ... }`)
may be called from another unit through a prototype that unit declares.
The call lowers at the prototype (`fty`); the definition at the types its
parameters are declared with (`Slice.defType`). C checks the call against
the definition: the arguments, converted by the prototype, agree with the
parameters' passed types (`C.ArgsOK`, without the exceptions, as the
call has a prototype; C17 6.5.2.2p9 and 6.7.6.3p15), and the results are compatible
(`Linked.CompatTy`, 6.5.2.2p9). So the two signatures agree
(`call_sig_old`). -/

theorem pw_imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l : List α} {r : List β}, Pw R l r → Pw S l r
  | _, _, .nil => .nil
  | _, _, .cons hab hs => .cons (h _ _ hab) (pw_imp h hs)

theorem pw_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ {b}, b ∈ r → ∃ a, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hab hs, _, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, hab⟩
    · exact pw_mem_right hs hb

/-- `mapM` of a function into `Option` depends only on the function's
values. -/
theorem mapM_congr_map {α β : Type} {g : α → Option β} :
    ∀ {l l' : List α}, l.map g = l'.map g → l.mapM g = l'.mapM g
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.mapM_cons, List.mapM_cons, h.1, mapM_congr_map h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A `mapM` into `Except` that succeeds relates each element to its
image, as each successful call does. -/
theorem mapM_except_pw {α β ε : Type} {g : α → Except ε β} {R : α → β → Prop}
    (hg : ∀ a b, g a = .ok b → R a b) : ∀ {l : List α} {out : List β}, l.mapM g = .ok out → Pw R l out
  | [], out, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact .nil
  | x :: xs, out, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx] at h
      cases hr : xs.mapM g with
      | error e => rw [hr] at h; cases h
      | ok ys =>
        rw [hr] at h
        cases h
        exact .cons (hg x y hx) (mapM_except_pw hg hr)

theorem pw_zipIdx {α β : Type} {R : α × Nat → β → Prop} :
    ∀ {l : List α} {n : Nat} {out : List β}, Pw R (l.zipIdx n) out → Pw (fun a b => ∃ i, R (a, i) b) l out
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, .cons h hs => .cons ⟨_, h⟩ (pw_zipIdx hs)

/-- The lowered parameter types of a definition (`Lower.func`'s
`params`) are its parameters' declared types'. -/
theorem params_zipIdx_sty {T : Target} {fl : Bool} {l : List Param} {out : List (Nat × Sty)}
    (h : l.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? T p.var.type.ty fl)
        pure (i, t)) = .ok out) :
    Pw (fun (p : Param) (st : Nat × Sty) => styOf? T p.var.type.ty fl = some st.2) l out := by
  have h₁ := mapM_except_pw (R := fun (pi : Param × Nat) (st : Nat × Sty) => styOf? T pi.1.var.type.ty fl = some st.2)
    (fun ⟨p, i⟩ st hg => by
      cases ht : styOf? T p.var.type.ty fl with
      | none => simp [ht, liftOpt, bind, Except.bind] at hg
      | some t =>
        simp only [ht, liftOpt, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hg
        subst hg; rfl) h
  exact pw_imp (fun _ _ ⟨_, h⟩ => h) (pw_zipIdx h₁)

/-- `argList`: each argument lowers as its parameter type, which lowers
and is no pointer to a function. -/
theorem argList_sty {Y : Typed.Ctx} {fl : Bool} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList Y es qs fl = true →
      Pw (fun (a : CType) (q : QualType) => styOf? Target.x86_64_linux a fl = styOf? Target.x86_64_linux q.ty fl ∧
        (styOf? Target.x86_64_linux q.ty fl).isSome ∧ isFnPtr q.ty = false) (es.map (·.ty.ty)) qs
  | [], [], _ => .nil
  | e :: es, q :: qs, h => by
    cases fl with
    | false =>
      simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h₂
      have hτe : Slice.QualType.slice? e.ty = some τ := by rw [← hτ, ← h₁]; rfl
      refine .cons ⟨by rw [styOf?_sliceFl hτe, styOf?_sliceFl hτ], by rw [styOf?_sliceFl hτ]; rfl,
        isFnPtr_slice hτ⟩ (argList_sty h₃)
    | true =>
      simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨-, hsv⟩, hq⟩, h₃⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq] at hsv
      obtain ⟨hsl, hfl⟩ := hsv
      refine .cons ?_ (argList_sty h₃)
      rcases hq with hq | hq
      · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
        have hτe : Slice.QualType.slice? e.ty = some τ := by rw [hsl]; exact hτ
        exact ⟨by rw [styOf?_sliceFl hτe, styOf?_sliceFl hτ], by rw [styOf?_sliceFl hτ]; rfl, isFnPtr_slice hτ⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hke : Slice.QualType.flt? e.ty = some k := by
          rw [hk] at hfl
          cases he : Slice.QualType.flt? e.ty with
          | none => rw [he] at hfl; simp at hfl
          | some k' => rw [he] at hfl; cases k <;> cases k' <;> first | rfl | simp at hfl <;> contradiction
        have h1 := flt?_ty hk
        have h2 := flt?_ty hke
        refine ⟨by show styOf? _ e.ty.ty true = _; rw [h1, h2], ?_, by rw [h1]; rfl⟩
        rw [h1]
        cases k
        · rfl
        · rfl
        · exfalso
          obtain ⟨t, qq, w⟩ := q
          simp only [QualType.ty] at h1; subst h1
          simp [Slice.QualType.flt?] at hk
  | [], _ :: _, h | _ :: _, [], h => by cases fl <;> simp [Typed.argList] at h

/-- The parameters agree: an old-style definition's declared parameter
types (`ps`, lowered to `ts`, which its passed types lower to as well),
and a prototype's (`qs`), through arguments (`as`) that agree with the
passed types (`C.ArgsOK`, no exceptions) and lower as the prototype's
parameters. -/
theorem old_params_sty {T : Target} {fl : Bool} {L : C.Linked} {u₁ u₂ : Nat} :
    ∀ {ps : List Param} {ts : List (Nat × Sty)} {as : List CType} {qs : List QualType} {vs : List C.Val},
      Pw (fun (p : Param) (st : Nat × Sty) => styOf? T p.var.type.ty fl = some st.2) ps ts →
      Pw (fun (c : CType) (t : Sty) => styOf? T c fl = some t) (ps.map (·.incoming.ty)) (ts.map (·.2)) →
      C.ArgsOK T (L.CompatTy u₁ u₂) false false as (ps.map (·.incoming.ty)) vs →
      Pw (fun (a : CType) (q : QualType) => styOf? T a fl = styOf? T q.ty fl ∧ (styOf? T q.ty fl).isSome) as qs →
      (ps.map (·.var.type)).map (fun q => styOf? T q.ty fl) = qs.map (fun q => styOf? T q.ty fl)
  | [], [], [], [], [], .nil, .nil, .nil, .nil => rfl
  | p :: ps, st :: ts, a :: as, q :: qs, v :: vs, .cons hv hvs, .cons hi his, .cons hc hargs, .cons ⟨haq, hq⟩ hqs => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, old_params_sty hvs his hargs hqs⟩
    rcases hc with hc | ⟨h, -⟩
    · obtain ⟨R, -, -, hc⟩ := hc
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hq
      have hk := VerifiedCC.Proof.Common.styOfK?_compatIn_left T hc hi
      rw [VerifiedCC.Proof.Common.styOfK?_of_styOf? T _ (haq.trans hs)] at hk
      rw [hv, hs]
      exact congrArg some (Option.some.inj hk).symm
    · cases h
  | [], _, _ :: _, _, _, _, _, h, _ | _ :: _, _, [], _, _, _, _, h, _ => by cases h <;> simp_all
  | [], _ :: _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, h, _, _, _ => by cases h
  | _, _, [], _ :: _, _, _, _, _, h | _, _, _ :: _, [], _, _, _, _, h => by cases h
  | [], [], [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by cases h <;> simp_all

/-- A lowered signature with a result: the result type lowers. -/
theorem sigOf?_ret_some {T : Target} {fl : Bool} {f : FunType} {s : Sig} (h : sigOf? T f fl = some s)
    (hv : f.ret.ty ≠ .void) : ∃ y, styOf? T f.ret.ty fl = some y := by
  cases hy : styOf? T f.ret.ty fl with
  | some y => exact ⟨y, rfl⟩
  | none =>
    exfalso
    unfold sigOf? at h
    generalize f.params.mapM (fun q => styOf? T q.ty fl) = o at h
    cases o with
    | none => cases h
    | some ps =>
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      revert h hv hy
      generalize f.ret.ty = t
      intro hv hy h
      cases t <;> first | exact hv rfl | simp_all

/-- **The lowered signatures agree**, for a prototyped call (`fty`, not
variadic) of an old-style definition, typically another unit's: C's
checks of the call (`hc`: compatible results, 6.5.2.2p9; `hargs`: the
converted arguments agree with the parameters' passed types, 6.5.2.2p9
and 6.7.6.3p15)
and the arguments' typing at the prototype (`hal`). -/
theorem call_sig_old {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} {Y : Typed.Ctx} {cargs : List Ast.Expr} {vs : List C.Val}
    (hf : Lower.func Target.x86_64_linux P d body fl = .ok fn)
    (hdp : d.type.prototyped = false) (hfp : fty.prototyped = true)
    (habi : Pw (fun (c : CType) (t : Sty) => styOf? Target.x86_64_linux c fl = some t)
      (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2)))
    (hpar : ∀ p ∈ body.params.toList, isFnPtr p.var.type.ty = false)
    (hsig : sigOf? Target.x86_64_linux fty fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (hargs : C.ArgsOK Target.x86_64_linux (L.CompatTy u₂ u₁) false false (cargs.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs)
    (hal : Typed.argList Y cargs fty.params fl = true) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -, hps, -⟩ := func_inv hf
  have hpw := params_zipIdx_sty hps
  have hal' := argList_sty hal
  have hmap := old_params_sty hpw habi hargs
    (pw_imp (fun _ _ h => ⟨h.1, h.2.1⟩) hal')
  have hd : Slice.defType d body = .mk d.type.ret (body.params.toList.map (·.var.type)) d.type.variadic true := by
    simp [Slice.defType, hdp]
  rw [hd] at hfs
  -- The marks: no parameter on either side is a pointer to a function.
  have hlen : (body.params.toList.map (·.var.type)).length = fty.params.length := by
    simpa using congrArg List.length hmap
  have hmk : fnMarks (body.params.toList.map (·.var.type)) = fnMarks fty.params := by
    have h1 : fnMarks (body.params.toList.map (·.var.type)) = List.replicate (body.params.toList.map (·.var.type)).length false := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp [fnMarks], fun b hb => ?_⟩
      simp only [fnMarks, List.map_map, List.mem_map, Function.comp] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact hpar p hp
    have h2 : fnMarks fty.params = List.replicate fty.params.length false := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp [fnMarks], fun b hb => ?_⟩
      simp only [fnMarks, List.mem_map] at hb
      obtain ⟨q, hq, rfl⟩ := hb
      obtain ⟨_, h⟩ := pw_mem_right hal' hq; exact h.2.2
    rw [h1, h2, hlen]
  -- The results: compatible (`hc`), so both `void` or both lowered alike.
  obtain ⟨R, -, -, hc⟩ := hc
  have hr : C.tyCompatIn R (L.enumRel u₁ u₂) d.type.ret.ty fty.ret.ty = true := by
    revert hc
    generalize d.type = f
    obtain ⟨⟨tr, qr, wr⟩, ps, v, p⟩ := f
    obtain ⟨⟨tr', qr', wr'⟩, ps', v', p'⟩ := fty
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, FunType.ret, QualType.ty]
    exact fun h => h.1.2
  revert hfs hr
  generalize d.type.ret = r
  generalize d.type.variadic = v
  intro hfs hr
  obtain ⟨r', ps', v', p'⟩ := fty
  simp only [FunType.ret, FunType.params] at hsig hmap hmk hr ⊢
  have e : sigOf? Target.x86_64_linux (.mk r (body.params.toList.map (·.var.type)) v true) fl =
      sigOf? Target.x86_64_linux (.mk r' ps' v' p') fl := by
    unfold sigOf?
    simp only [FunType.params, FunType.ret]
    rw [mapM_congr_map hmap, hmk]
    obtain ⟨tr, qr, wr⟩ := r
    obtain ⟨tr', qr', wr'⟩ := r'
    simp only [QualType.ty] at hr ⊢
    by_cases hv : tr = .void
    · subst hv; rw [VerifiedCC.Proof.Common.tyCompatIn_void_left hr]
    · have hv' : tr' ≠ .void := fun h' => hv (by subst h'; exact VerifiedCC.Proof.Common.tyCompatIn_void_right hr)
      have hfr := VerifiedCC.Proof.Common.isFnPtr_compatIn hr
      -- Both results lower (the two signatures exist).
      obtain ⟨y, hy⟩ := sigOf?_ret_some hfs (by simpa [FunType.ret, QualType.ty] using hv)
      obtain ⟨y', hy'⟩ := sigOf?_ret_some hsig (by simpa [FunType.ret, QualType.ty] using hv')
      simp only [FunType.ret, QualType.ty] at hy hy'
      have hk := VerifiedCC.Proof.Common.styOfK?_compatIn_right Target.x86_64_linux hr hy
      rw [VerifiedCC.Proof.Common.styOfK?_of_styOf? Target.x86_64_linux _ hy'] at hk
      have hyy : styOf? Target.x86_64_linux tr fl = styOf? Target.x86_64_linux tr' fl := by
        rw [hy, hy', Option.some.inj hk]
      cases tr <;> cases tr' <;> first | exact absurd rfl hv | exact absurd rfl hv' | simp only [hyy, hfr]
  rw [e, hsig] at hfs
  exact (Option.some.inj hfs).symm

end VerifiedCC.Proof.Lower
