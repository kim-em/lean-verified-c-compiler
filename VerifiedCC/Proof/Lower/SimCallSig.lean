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

theorem void_of_isVoidTy {r : QualType} (h : Slice.isVoidTy r = true) : r.ty = .void := by
  obtain ⟨t, q, w⟩ := r; cases t <;> simp_all [Slice.isVoidTy, QualType.ty]

/-- `isFnPtr` does not see typedef names (`CType.erase`). -/
theorem isFnPtr_of_erase {a b : CType} (he : a.erase = b.erase) : isFnPtr a = isFnPtr b := by
  rw [← WellTyped.isFnPtr_erase a, he, WellTyped.isFnPtr_erase b]

/-- **The lowered signatures agree.** A call through the prototyped
function type `fty` (`funTypeOk`) of unit `u₂` to a definition of unit
`u₁` whose type is prototyped too, with C's compatibility of the two
types: the lowered definition's signature, at its unit's table, is the
call's, at the caller's (`Common.sigOf?_compatLinked`). -/
theorem sig_proto {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {s : Sig}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} (hP : L.enums u₁ = P.enums)
    (hdp : d.type.prototyped = true) (hfp : fty.prototyped = true)
    (hfs : sigOf? P.enums Target.x86_64_linux (Frontend.Slice.defType d body) fl = some s)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux fty fl = some sig) (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty)) :
    s = sig := by
  rw [Frontend.Slice.defType_of_prototyped hdp, ← hP] at hfs
  obtain ⟨R, -, -, hc⟩ := hc
  simp only [C.tyCompatIn] at hc
  exact VerifiedCC.Proof.Common.sigOf?_compatLinked Target.x86_64_linux hc hdp hfp hfs hsig

theorem call_sig {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} (hP : L.enums u₁ = P.enums)
    (hdp : d.type.prototyped = true) (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    {es : Array EnumInfo} (hft : Typed.funTypeOk es fty fl vo = true)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux fty fl = some sig) (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty)) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf hm
  have hfp : fty.prototyped = true := by
    cases fl <;> cases vo <;> simp only [Typed.funTypeOk, Bool.and_eq_true] at hft <;> exact hft.1.1.2
  exact sig_proto hP hdp hfp hfs hsig hc

theorem sig_def {fl : Bool} {es : Array EnumInfo} {d : FunctionDecl} {body : FunctionBody} {s : Sig}
    {fty : FunType} {cargs : Array Expr} {sig : Sig}
    (hc : C.funCompat (Frontend.Slice.defType d body) (Frontend.Slice.callType fty cargs) = true)
    (hfs : sigOf? es Target.x86_64_linux (Frontend.Slice.defType d body) fl = some s)
    (hsig : sigOf? es Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some sig) :
    s = sig := by
  rw [VerifiedCC.Proof.Common.sigOf?_compatAt _ fl hc (by simp) (by simp)] at hfs
  exact Option.some.inj (hfs.symm.trans hsig)

/-- **The lowered signatures agree**, for a call of a definition of the
calling unit whose type, at which it is entered (`Slice.defType`), is
compatible with the type the call passes its arguments as
(`Slice.CallDefOK`'s second case: a call without a prototype, or of a
function without one), both lowered at the unit's table. -/
theorem call_sig_def {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {cargs : Array Expr} {sig : Sig}
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    (hc : C.funCompat (Frontend.Slice.defType d body) (Frontend.Slice.callType fty cargs) = true)
    (hsig : sigOf? P.enums Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some sig) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf hm
  exact sig_def hc hfs hsig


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

theorem pw_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ {a}, a ∈ l → ∃ b, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hab hs, _, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact pw_mem_left hs ha

theorem pw_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ {b}, b ∈ r → ∃ a, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hab hs, _, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, hab⟩
    · exact pw_mem_right hs hb

/-- `mapM` of a function into `Option` depends only on the function's
values. -/
theorem mapM_congr_map {α β : Type} {g g' : α → Option β} :
    ∀ {l l' : List α}, l.map g = l'.map g' → l.mapM g = l'.mapM g'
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
theorem params_zipIdx_sty {es : Array EnumInfo} {T : Target} {fl : Bool} {l : List Param} {out : List (Nat × Sty)}
    (h : l.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? es T p.var.type.ty fl)
        pure (i, t)) = .ok out) :
    Pw (fun (p : Param) (st : Nat × Sty) => styOf? es T p.var.type.ty fl = some st.2) l out := by
  have h₁ := mapM_except_pw (R := fun (pi : Param × Nat) (st : Nat × Sty) => styOf? es T pi.1.var.type.ty fl = some st.2)
    (fun ⟨p, i⟩ st hg => by
      cases ht : styOf? es T p.var.type.ty fl with
      | none => simp [ht, liftOpt, bind, Except.bind] at hg
      | some t =>
        simp only [ht, liftOpt, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hg
        subst hg; rfl) h
  exact pw_imp (fun _ _ ⟨_, h⟩ => h) (pw_zipIdx h₁)

/-- `argList`: each argument lowers as its parameter type, which lowers,
at the calling unit's table. -/
theorem argList_sty {am : Bool} {Y : Typed.Ctx} {fl vo : Bool} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList Y es qs fl false vo am = true →
      Pw (fun (a : CType) (q : QualType) => styOf? Y.P.enums Target.x86_64_linux a fl = styOf? Y.P.enums Target.x86_64_linux q.ty fl ∧
        (styOf? Y.P.enums Target.x86_64_linux q.ty fl).isSome) (es.map (·.ty.ty)) qs
  | [], [], _ => .nil
  | e :: es, q :: qs, h => by
    cases fl with
    | false =>
      simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h₂
      have hτq : Slice.QualType.sliceAt? Y.P.enums vo q = some τ := hτ
      have hτe : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ := by rw [← tyOf_eq]; exact h₁.trans hτ
      refine .cons ⟨?_, ?_⟩ (argList_sty h₃)
      · show styOf? _ _ e.ty.ty false = _
        rw [styOf?_sliceAtFl hτe, styOf?_sliceAtFl hτq]
      · rw [styOf?_sliceAtFl hτq]; rfl
    | true =>
      simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨-, hsv⟩, hq⟩, h₃⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq] at hsv
      obtain ⟨hsl, hfl⟩ := hsv
      refine .cons ?_ (argList_sty h₃)
      rcases hq with hq | hq
      · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
        have hτq : Slice.QualType.sliceAt? Y.P.enums vo q = some τ := hτ
        have hτe : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ := hsl.trans hτ
        refine ⟨?_, ?_⟩
        · show styOf? _ _ e.ty.ty true = _
          rw [styOf?_sliceAtFl hτe, styOf?_sliceAtFl hτq]
        · rw [styOf?_sliceAtFl hτq]; rfl
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hke : Slice.QualType.flt? e.ty = some k := by
          rw [hk] at hfl
          cases he : Slice.QualType.flt? e.ty with
          | none => rw [he] at hfl; simp at hfl
          | some k' => rw [he] at hfl; cases k <;> cases k' <;> first | rfl | simp at hfl <;> contradiction
        have h1 := flt?_ty hk
        have h2 := flt?_ty hke
        refine ⟨by show styOf? _ _ e.ty.ty true = _; rw [h1, h2], ?_⟩
        rw [h1]
        cases k
        · rfl
        · rfl
        · exfalso
          obtain ⟨t, qq, w⟩ := q
          simp only [QualType.ty] at h1; subst h1
          simp [Slice.QualType.flt?] at hk
  | [], _ :: _, h | _ :: _, [], h => by cases fl <;> cases vo <;> simp [Typed.argList] at h

/-- `argList`: each argument is a pointer to a function as its parameter
type is (fn-ptr F3b-i). -/
theorem argList_fn {am : Bool} {Y : Typed.Ctx} {fl vo : Bool} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList Y es qs fl false vo am = true →
      Pw (fun (a : CType) (q : QualType) => isFnPtr a = isFnPtr q.ty) (es.map (·.ty.ty)) qs
  | [], [], _ => .nil
  | e :: es, q :: qs, h => by
    cases fl with
    | false =>
      simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h₂
      have hτq : Slice.QualType.sliceAt? Y.P.enums vo q = some τ := hτ
      have hτe : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ := by rw [← tyOf_eq]; exact h₁.trans hτ
      exact .cons (by rw [isFnPtr_sliceAt hτe, isFnPtr_sliceAt hτq]) (argList_fn h₃)
    | true =>
      simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨-, hsv⟩, hq⟩, h₃⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq] at hsv
      obtain ⟨hsl, hfl⟩ := hsv
      refine .cons ?_ (argList_fn h₃)
      rcases hq with hq | hq
      · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
        have hτq : Slice.QualType.sliceAt? Y.P.enums vo q = some τ := hτ
        have hτe : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ := hsl.trans hτ
        show isFnPtr e.ty.ty = _
        rw [isFnPtr_sliceAt hτe, isFnPtr_sliceAt hτq]
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hke : Slice.QualType.flt? e.ty = some k := by
          rw [hk] at hfl
          cases he : Slice.QualType.flt? e.ty with
          | none => rw [he] at hfl; simp at hfl
          | some k' => rw [he] at hfl; cases k <;> cases k' <;> first | rfl | simp at hfl <;> contradiction
        show isFnPtr e.ty.ty = _
        rw [flt?_ty hk, flt?_ty hke]
  | [], _ :: _, h | _ :: _, [], h => by cases fl <;> cases vo <;> simp [Typed.argList] at h

/-- The marks agree: an old-style definition's declared parameter types
(`ps`), each a pointer to a function as its passed type is, and a
prototype's (`qs`), through arguments (`as`) that agree with the passed
types (`C.ArgsOK`, no exceptions) and are pointers to functions as the
prototype's parameters are (fn-ptr F3b-i). -/
theorem old_params_fn {T : Target} {L : C.Linked} {u₁ u₂ : Nat} :
    ∀ {ps : List Param} {as : List CType} {qs : List QualType} {vs : List C.Val},
      (∀ p ∈ ps, isFnPtr p.incoming.ty = isFnPtr p.var.type.ty) →
      C.ArgsOK T (L.CompatTy u₁ u₂) false false as (ps.map (·.incoming.ty)) vs →
      Pw (fun (a : CType) (q : QualType) => isFnPtr a = isFnPtr q.ty) as qs →
      fnMarks (ps.map (·.var.type)) = fnMarks qs
  | [], [], [], [], _, .nil, .nil => rfl
  | p :: ps, a :: as, q :: qs, v :: vs, hp, .cons hc hargs, .cons haq hqs => by
    have ih := old_params_fn (fun p' hp' => hp p' (List.mem_cons_of_mem _ hp')) hargs hqs
    simp only [fnMarks, List.map_cons, List.map_map, List.cons.injEq] at ih ⊢
    refine ⟨?_, ih⟩
    rcases hc with hc | ⟨h, -⟩
    · obtain ⟨R, -, -, hc⟩ := hc
      rw [← hp p (List.mem_cons_self ..), ← VerifiedCC.Proof.Common.isFnPtr_compatIn hc, haq]
    · cases h
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => by cases h <;> simp_all
  | _, [], _ :: _, _, _, _, h | _, _ :: _, [], _, _, _, h => by cases h
  | [], [], [], _ :: _, _, h, _ | _ :: _, _ :: _, _ :: _, [], _, h, _ => by cases h <;> simp_all

/-- The parameters agree: an old-style definition's declared parameter
types (`ps`, lowered at its unit `u₁`'s table to `ts`, which its passed
types lower to as well), and a prototype's of unit `u₂` (`qs`), through
arguments (`as`) that agree with the passed types (`C.ArgsOK`, no
exceptions) and lower as the prototype's parameters, at `u₂`'s table
(`Common.styOf?_compatLinked`). -/
theorem old_params_sty {T : Target} {fl : Bool} {L : C.Linked} {u₁ u₂ : Nat} :
    ∀ {ps : List Param} {ts : List (Nat × Sty)} {as : List CType} {qs : List QualType} {vs : List C.Val},
      Pw (fun (p : Param) (st : Nat × Sty) => styOf? (L.enums u₁) T p.var.type.ty fl = some st.2) ps ts →
      Pw (fun (c : CType) (t : Sty) => styOf? (L.enums u₁) T c fl = some t) (ps.map (·.incoming.ty)) (ts.map (·.2)) →
      C.ArgsOK T (L.CompatTy u₂ u₁) false false as (ps.map (·.incoming.ty)) vs →
      Pw (fun (a : CType) (q : QualType) => styOf? (L.enums u₂) T a fl = styOf? (L.enums u₂) T q.ty fl ∧
        (styOf? (L.enums u₂) T q.ty fl).isSome) as qs →
      (ps.map (·.var.type)).map (fun q => styOf? (L.enums u₁) T q.ty fl) = qs.map (fun q => styOf? (L.enums u₂) T q.ty fl)
  | [], [], [], [], [], .nil, .nil, .nil, .nil => rfl
  | p :: ps, st :: ts, a :: as, q :: qs, v :: vs, .cons hv hvs, .cons hi his, .cons hc hargs, .cons ⟨haq, hq⟩ hqs => by
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, old_params_sty hvs his hargs hqs⟩
    rcases hc with hc | ⟨h, -⟩
    · obtain ⟨R, -, -, hc⟩ := hc
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hq
      rw [hv, hs, VerifiedCC.Proof.Common.styOf?_compatLinked T hc (haq.trans hs) hi]
    · cases h
  | [], _, _ :: _, _, _, _, _, h, _ | _ :: _, _, [], _, _, _, _, h, _ => by cases h <;> simp_all
  | [], _ :: _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, h, _, _, _ => by cases h
  | _, _, [], _ :: _, _, _, _, _, h | _, _, _ :: _, [], _, _, _, _, h => by cases h
  | [], [], [], [], _ :: _, _, _, h, _ | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by cases h <;> simp_all

/-- A lowered signature with a result: the result type lowers. -/
theorem sigOf?_ret_some {es : Array EnumInfo} {T : Target} {fl : Bool} {f : FunType} {s : Sig} (h : sigOf? es T f fl = some s)
    (hv : f.ret.ty ≠ .void) : ∃ y, sigStyOf? es T f.ret.ty fl = some y := by
  cases hy : sigStyOf? es T f.ret.ty fl with
  | some y => exact ⟨y, rfl⟩
  | none =>
    exfalso
    unfold sigOf? at h
    generalize f.params.mapM (fun q => sigStyOf? es T q.ty fl) = o at h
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
theorem sig_old {am : Bool} {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {s : Sig} {prs : List (Nat × Sty)}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} {Y : Typed.Ctx} {cargs : List Ast.Expr} {vs : List C.Val}
    (hP : L.enums u₁ = P.enums) (hY : Y.P.enums = L.enums u₂)
    (hfs : sigOf? P.enums Target.x86_64_linux (Frontend.Slice.defType d body) fl = some s)
    (hps : body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.view.enums Target.x86_64_linux p.var.type.ty fl)
        pure (i, t)) = .ok prs)
    (hdp : d.type.prototyped = false) (hfp : fty.prototyped = true)
    (habi : Pw (fun (c : CType) (t : Sty) => styOf? P.enums Target.x86_64_linux c fl = some t)
      (body.params.toList.map (·.incoming.ty)) (prs.map (·.2)))
    (herase : ∀ p ∈ body.params.toList, p.incoming.ty.erase = p.var.type.ty.erase)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux fty fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (hargs : C.ArgsOK Target.x86_64_linux (L.CompatTy u₂ u₁) false false (cargs.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs)
    (hal : Typed.argList Y cargs fty.params fl false vo am = true) :
    s = sig := by
  have hd : Slice.defType d body = .mk d.type.ret (body.params.toList.map (·.var.type)) d.type.variadic true := by
    simp [Slice.defType, hdp]
  rw [hd, ← hP] at hfs
  rw [← hP] at habi
  have hpw := params_zipIdx_sty hps
  change Pw (fun (p : Param) (st : Nat × Sty) => styOf? P.enums Target.x86_64_linux p.var.type.ty fl = some st.2) _ _ at hpw
  rw [← hP] at hpw
  have hal' := argList_sty hal
  rw [hY] at hal'
  have hmap' := old_params_sty hpw habi hargs hal'
  -- The marks: each parameter is a pointer to a function as the
  -- prototype's is (fn-ptr F3b-i).
  have hmk : fnMarks (body.params.toList.map (·.var.type)) = fnMarks fty.params :=
    old_params_fn (fun p hp => isFnPtr_of_erase (herase p hp)) hargs (argList_fn hal)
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
  simp only [FunType.ret, FunType.params] at hsig hmap' hmk hr ⊢
  have e : sigOf? (L.enums u₁) Target.x86_64_linux (.mk r (body.params.toList.map (·.var.type)) v true) fl =
      sigOf? (L.enums u₂) Target.x86_64_linux (.mk r' ps' v' p') fl := by
    unfold sigOf?
    simp only [FunType.params, FunType.ret, sigStyOf?]
    rw [mapM_congr_map hmap', hmk]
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
      simp only [FunType.ret, QualType.ty, sigStyOf?] at hy hy'
      have hk := VerifiedCC.Proof.Common.styOf?_compatLinked Target.x86_64_linux hr hy hy'
      have hyy : styOf? (L.enums u₁) Target.x86_64_linux tr fl = styOf? (L.enums u₂) Target.x86_64_linux tr' fl := by
        rw [hy, hy', hk]
      cases tr <;> cases tr' <;> first | exact absurd rfl hv | exact absurd rfl hv' | simp only [hyy, hfr]
  rw [e, hsig] at hfs
  exact (Option.some.inj hfs).symm

theorem call_sig_old {am : Bool} {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} {Y : Typed.Ctx} {cargs : List Ast.Expr} {vs : List C.Val}
    (hP : L.enums u₁ = P.enums) (hY : Y.P.enums = L.enums u₂)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    (hdp : d.type.prototyped = false) (hfp : fty.prototyped = true)
    (habi : Pw (fun (c : CType) (t : Sty) => styOf? P.enums Target.x86_64_linux c fl = some t)
      (body.params.toList.map (·.incoming.ty)) (fn.params.map (·.2)))
    (herase : ∀ p ∈ body.params.toList, p.incoming.ty.erase = p.var.type.ty.erase)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux fty fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (hargs : C.ArgsOK Target.x86_64_linux (L.CompatTy u₂ u₁) false false (cargs.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs)
    (hal : Typed.argList Y cargs fty.params fl false vo am = true) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -, hps, -⟩ := func_inv hf hm
  exact sig_old hP hY hfs hps hdp hfp habi herase hsig hc hargs hal


/-! ### A call without a prototype through a pointer (fn-ptr F3e)

A call through a pointer to a function type without a prototype is made
at its arguments' own types (`Slice.callType`), each a pointer to an
object type or to `void` (`Slice.unprotoIndirectOk`). C's check of the
arguments against the definition's passed parameter types (`C.ArgsOK`)
makes each of those such a pointer (`Common.argsOK_ptrObj`), and so each
of the types the definition is entered at (`Slice.defType`), which have
the parameters' slice types (`SF.DefSliceAt`). So the definition's
signature is the call's (`Common.sigOfK?_ptrs`). -/

theorem ptrObj_args {args : Array Expr}
    (h : ∀ a ∈ args.toList, ∃ t q w, a.ty.ty = .pointer (.mk t q w) ∧ ∀ f, t ≠ .function f) :
    ∀ a ∈ args.toList, Common.PtrObj a.ty.ty := by
  intro a ha
  obtain ⟨t, q, w, he, hf⟩ := h a ha
  refine ⟨⟨_, he⟩, ?_⟩
  rw [he]
  cases t with
  | function f => exact absurd rfl (hf f)
  | _ => rfl

/-- A pointer to an object type or to `void` keeps that shape up to
typedef names (`CType.erase`). -/
theorem ptrObj_erase {a b : CType} (he : a.erase = b.erase) (hp : Common.PtrObj a) : Common.PtrObj b := by
  obtain ⟨⟨x, rfl⟩, hf⟩ := hp
  cases b <;> simp [CType.erase] at he
  rename_i y
  exact ⟨⟨y, rfl⟩, (isFnPtr_of_erase (a := .pointer x) (b := .pointer y) (by simp [CType.erase, he])).symm.trans hf⟩

/-- A pointer to an object type or to `void` keeps that shape across
types of one slice type at either flag (`sliceAt?`). -/
theorem ptrObj_of_sliceAt {es : Array EnumInfo} {vo : Bool} {q q' : QualType} {τ : Slice.Ty} (hp : Common.PtrObj q.ty)
    (h : Slice.QualType.sliceAt? es vo q = some τ) (h' : Slice.QualType.sliceAt? es vo q' = some τ) :
    Common.PtrObj q'.ty := by
  refine ⟨?_, by rw [isFnPtr_sliceAt h', ← isFnPtr_sliceAt h]; exact hp.2⟩
  obtain ⟨t', qs', w', rfl, ⟨k, -, -, rfl⟩ | ⟨q₂, τ₂, rfl, -⟩⟩ := sliceAt_shape h'
  · obtain ⟨t, qs, w, rfl, ⟨k', -, hk', -⟩ | ⟨q₁, τ₁, -, h1⟩⟩ := sliceAt_shape h
    · obtain ⟨⟨x, hx⟩, -⟩ := hp; rcases hk' with rfl | ⟨_, rfl, -⟩ <;> cases hx
    · cases h1
  · exact ⟨_, rfl⟩

/-- **The lowered signatures agree**, for a call without a prototype
through a pointer (`Slice.unprotoIndirectOk`) of a definition that is not
variadic, from C's checks of the call (`hc`: compatible types, so
compatible results, 6.5.2.2p9; `hargs`: the arguments agree with the
parameters' passed types, or are `C.ArgExc`'s pointers, 6.5.2.2p6). -/
theorem sig_ptr {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {s : Sig}
    {fty : FunType} {cargs : Array Expr} {sig : Sig} {L : C.Linked} {u₁ u₂ u₃ u₄ : Nat} {exc : Bool}
    {vs : List C.Val} {es : Array EnumInfo} (hP : L.enums u₁ = P.enums)
    (hfs : sigOf? P.enums Target.x86_64_linux (Frontend.Slice.defType d body) fl = some s)
    (hpm : body.params.toList.map (fun p => Slice.QualType.sliceAt? es vo p.var.type) =
      (Slice.defType d body).params.map (Slice.QualType.sliceAt? es vo))
    (hpar : ∀ p ∈ body.params.toList, (∃ τ, Slice.QualType.sliceAt? es vo p.var.type = some τ ∧
      p.incoming.ty.erase = p.var.type.ty.erase ∧ p.var.align = τ.size) ∨
      (fl = true ∧ ∃ k, Slice.QualType.flt? p.var.type = some k ∧ Slice.QualType.flt? p.incoming = some k ∧
        p.var.align = Slice.fltAlign k))
    (hpro : fty.prototyped = false) (hok : Slice.unprotoIndirectOk fty cargs = true)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux (Slice.callType fty cargs) fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (hargs : C.ArgsOK Target.x86_64_linux (L.CompatTy u₃ u₄) exc false (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs) :
    s = sig := by
  rw [← hP] at hfs
  obtain ⟨-, hp0, -, hptr⟩ := Slice.unprotoIndirectOk_facts hok
  have hpa := ptrObj_args hptr
  obtain ⟨hl, hpi⟩ := Common.argsOK_ptrObj hargs (by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact hpa x hx)
  -- Each type the definition is entered at is such a pointer: its slice
  -- type is a parameter's, whose passed type is one.
  have hdp : ∀ q ∈ (Slice.defType d body).params, Common.PtrObj q.ty := by
    intro q hq
    have hm : Slice.QualType.sliceAt? es vo q ∈ body.params.toList.map (fun p => Slice.QualType.sliceAt? es vo p.var.type) := by
      rw [hpm]; exact List.mem_map_of_mem hq
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
    have hpp := hpi _ (List.mem_map_of_mem (f := (·.incoming.ty)) hp)
    rcases hpar p hp with ⟨τ, h1, h2, -⟩ | ⟨-, k, -, h2, -⟩
    · exact ptrObj_of_sliceAt (ptrObj_erase h2 hpp) h1 (he.symm.trans h1)
    · rw [flt?_ty h2] at hpp; obtain ⟨⟨x, hx⟩, -⟩ := hpp; cases hx
  have hct : (Slice.callType fty cargs).params = cargs.toList.map (·.ty) :=
    Slice.callType_params_unproto hpro hp0 cargs
  have hlen : (Slice.defType d body).params.length = (Slice.callType fty cargs).params.length := by
    have := congrArg List.length hpm
    simp only [List.length_map] at this hl
    rw [hct, List.length_map, ← this, hl]
  obtain ⟨R, -, -, hc⟩ := hc
  have hr : C.tyCompatIn R (L.enumRel u₁ u₂) (Slice.defType d body).ret.ty (Slice.callType fty cargs).ret.ty = true := by
    rw [Slice.defType_ret, Slice.callType_ret]
    revert hc
    generalize d.type = f
    obtain ⟨⟨tr, qr, wr⟩, ps, v, p⟩ := f
    obtain ⟨⟨tr', qr', wr'⟩, ps', v', p'⟩ := fty
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, Bool.and_eq_true, FunType.ret, QualType.ty]
    exact fun h => h.1.2
  have e := Common.sigOfK?_ptrs Target.x86_64_linux (Common.kindsAt_enumRel_right L u₁ u₂) (Common.relKindsL_enumRel L u₁ u₂)
    (Common.sigComplete_of_sigOf? (Common.kindsAt_enumRel_left L u₁ u₂) hfs).1 hr hlen hdp
    (by rw [hct]; intro q hq; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq; exact hpa a ha) hsig
  rw [Common.sigOfK?_tbl, Common.sigOfK?_of_sigOf? Target.x86_64_linux (Common.kindsAt_enumRel_left L u₁ u₂) hfs] at e
  exact Option.some.inj e

theorem call_sig_ptr {fl vo : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {cargs : Array Expr} {sig : Sig} {L : C.Linked} {u₁ u₂ u₃ u₄ : Nat} {exc : Bool}
    {vs : List C.Val} {es : Array EnumInfo} (hP : L.enums u₁ = P.enums)
    (hf : Lower.func Target.x86_64_linux P.view d body fl = .ok fn) (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false)
    (hpm : body.params.toList.map (fun p => Slice.QualType.sliceAt? es vo p.var.type) =
      (Slice.defType d body).params.map (Slice.QualType.sliceAt? es vo))
    (hpar : ∀ p ∈ body.params.toList, (∃ τ, Slice.QualType.sliceAt? es vo p.var.type = some τ ∧
      p.incoming.ty.erase = p.var.type.ty.erase ∧ p.var.align = τ.size) ∨
      (fl = true ∧ ∃ k, Slice.QualType.flt? p.var.type = some k ∧ Slice.QualType.flt? p.incoming = some k ∧
        p.var.align = Slice.fltAlign k))
    (hpro : fty.prototyped = false) (hok : Slice.unprotoIndirectOk fty cargs = true)
    (hsig : sigOf? (L.enums u₂) Target.x86_64_linux (Slice.callType fty cargs) fl = some sig)
    (hc : L.CompatTy u₁ u₂ (.function d.type) (.function fty))
    (hargs : C.ArgsOK Target.x86_64_linux (L.CompatTy u₃ u₄) exc false (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf hm
  exact sig_ptr hP hfs hpm hpar hpro hok hsig hc hargs

end VerifiedCC.Proof.Lower
