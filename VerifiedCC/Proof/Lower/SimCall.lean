/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallFacts
import VerifiedCC.Proof.Lower.Progress
import VerifiedCC.Proof.Lower.Assemble
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Common.CompatSig
import VerifiedCC.Proof.Lower.CallTarget

/-!
# Step lemmas: calls

The steps of `Lc` at a call instruction, once C has its operands ready
(`CallReady`), in the terms of the overall relation (`Rel.lean`):

* `cstep_at`: a call C can make from the ready expression is at the
  call's node (`CallReady` says it is the only ready one), into a
  definition of the units or to the environment;
* `lc_of_c`: **whenever C can make the call, so can `Lc`**, the same
  way (the converse of the step lemmas): the callee block is the same,
  the definition's lowering `Lc` runs (`funcIn_of_funDefInAt`) has the
  call's signature (`call_sig` for a prototyped definition,
  `call_sig_def` through `Slice.CallDefOK` for a static K&R one), the arguments are not indeterminate
  (C passes them, `Passable`), and the parameters are bound alike
  (`bindParams_c`); an external call has the same ABI values
  (`toAbiList_c`) and sharing. `Lc` checks no precondition of a library
  clause, which C checks at the calling unit's edition (the contracts
  see `Mem.sharedView`, without the `extDefs` only C's memory records). So
  `Lc`'s undefined call is C's (`C.Step.callUB`);
* `call_reach`, the calls of `stmtAt_reach`: an
  internal call of `Lc` is C's, into the definition whose lowering it
  runs; the activations, the callee's body and the suspended caller match
  (`actR_entry`, `FrameRAt.internal`). An external call of `Lc` is C's,
  with the same event, when C's precondition holds on the memory after
  the sharing this call chose; the pending call is related
  (`FrameRAt.pending`, `retTyR_of_sig`). When it fails there, C goes
  silently `wrong` at that placement (`C.Step.callPreUB`; with no call
  step at all, `C.Step.callUB`), the bad prefix that every continuation
  of `Lc` refines. An undefined call of
  `Lc` is C's (`lc_of_c`).

Each holds at the flag `fl` of the lowering (`SettingAt fl`, `MSAt`,
`InvAt fl`, `CallReadyAt fl`, `ReachAt fl`): at `true` a call passes and
returns floating values (`AbiTyRAt`, `RetTyRAt` at `true`), the
received types of the callee's parameters slice as the declared ones
(`SF.defIncomingAt`, from `Slice.checkFunction` at the flag), and the
units' calls have types with ABI values (`Progress.argList_noAbiAt`,
`funType_noAbiAt`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}

/-- A call into a definition of the units, as C makes it at the call's
node. -/
def CInt (L : C.Linked) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr) (fty : FunType) (vp : C.Val)
    (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b blk u sym d body a'' m'' bs, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
    L.CompatTy u a.unit (.function d.type) (.function fty) ∧
    C.ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty.nonAtomic)) vs ∧
    (∀ v ∈ vs, C.Passable m v) ∧ C.BindParams L (C.Act.start u d body) m body.params.toList vs a'' m'' bs

/-- A call to the environment, as C makes it at the call's node. -/
def CExt (L : C.Linked) (E : C.EnvSpec) (log : List C.Event) (a : C.Act) (m : C.Mem) (cargs : Array Ast.Expr)
    (fty : FunType) (vp : C.Val) (vs : List C.Val) (fps : List C.Footprint) : Prop :=
  ∃ p b blk sym h t knr m₁ abis m₂, vp = .ptr p ∧ C.NoConflict fps ∧ m.norm p = .blk b 0 ∧
    m.blocks b = some blk ∧ blk.alive ∧ blk.kind = .function none sym ∧
    C.ExtCallOK L E m a.unit sym fty (cargs.toList.map (·.ty.ty)) vs h t knr ∧ (E.contract sym).pre (L.profile a.unit).std (C.Event.eraseLog (m₂.histView log)) (vs.map m₂.argView) m₂.sharedView ∧
    C.ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((cargs.toList.map (·.ty.ty)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
    m₁.ExposeClosure vs m₂

/-- **A call C can make is at the call's node.** -/
theorem cstep_at {L : C.Linked} {e₁ : C.RExpr} {c k a stk m fn cargs fty gen ty kids vp vs fps l s}
    (huniq : ∀ fn' cargs' fty' gen' ty' kids' x e'', C.Plug e₁ (.op (.call fn' cargs' fty' gen') ty' kids') x e'' →
      (∀ k ∈ kids', k.done.isSome) → fn' = fn ∧ cargs' = cargs ∧ fty' = fty ∧ gen' = gen ∧ ty' = ty ∧ kids' = kids)
    (hv : C.valsOf kids = some (vp :: vs, fps))
    (hnv : ∀ {u sym d body}, L.funDefIn u sym = some (d, body) → d.type.variadic = false)
    (h : C.CallStep L E log e₁ c k a stk m l s) :
    CInt L a m cargs fty vp vs fps ∨ CExt L E log a m cargs fty vp vs fps := by
  cases h with
  | internalVa _ _ _ _ _ _ _ hdef hvar => rw [hnv hdef] at hvar; cases hvar
  | internal hp hv' hnc hn hb hal hk hdef _ hcomp hargs hpass _ hbind
  | internalVol hp hv' hnc hn hb hal hk hdef _ hcomp hargs hpass _ hbind =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hdef, hcomp, hargs, hpass, hbind⟩
  | external hp hv' hnc hn hb hal hk hext _ _ hpre hta hlen hx =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := huniq _ _ _ _ _ _ _ _ hp (valsOf_done_kids hv')
    rw [hv] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
    exact .inr ⟨_, _, _, _, _, _, _, _, _, _, rfl, hnc, hn, hb, hal, hk, hext, hpre, hta, hlen, hx⟩

/-- The definition C calls, and its lowering, with their facts. -/
theorem def_facts {fl : Bool} (hS : SettingAt fl ps us) {u sym d body}
    (hdef : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P d body fl = .ok fn ∧
      DefOKAt fl P d body fn ∧ Typed.func Target.x86_64_linux P d body fl = true := by
  obtain ⟨P, fn, hP, hfi, hf⟩ := funcIn_of_funDefInAt hS.lower hdef
  obtain ⟨P', hP', ht⟩ := typed_funDefIn hS.units.typed hdef
  rw [hP] at hP'; cases hP'
  exact ⟨P, fn, hP, hfi, hf, hS.defs u sym P d body fn hP hdef hf, ht⟩

/-- The received parameter types of the definition C calls slice as the
declared ones, at either flag (`Slice.checkFunction`). -/
theorem incoming_slice {fl : Bool} (hS : SettingAt fl ps us) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, Slice.QualType.slice? p.incoming = Slice.QualType.slice? p.var.type := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      exact SF.defIncomingAt hS.lower hP (List.mem_of_find?_eq_some hf) hfb

/-- The parameters of a definition `Typed.func` accepts have slice
types, or at `true` floating ones. -/
theorem slice_params {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (ht : Typed.func Target.x86_64_linux P d body fl = true) :
    ∀ p ∈ body.params.toList, (Slice.QualType.slice? p.var.type).isSome ∨ (Slice.QualType.flt? p.var.type).isSome := by
  cases fl with
  | false =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true] at ht
    exact fun p hp => .inl (ht.1.1.1.1.1.1.1.2 p hp)
  | true =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at ht
    exact ht.1.1.1.1.1.1.1.1.2

theorem params_not_bool {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody}
    (ht : Typed.func Target.x86_64_linux P d body fl = true) :
    ∀ p ∈ body.params.toList, Typed.qIsBool p.var.type = false := by
  cases fl with
  | false =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ht
    exact ht.1.1.1.1.1.1.1.1.1.1
  | true =>
    simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ht
    exact ht.1.1.1.1.1.1.1.1.1.1.1

theorem funTypeOk_proto {fl : Bool} {f : FunType} (h : Typed.funTypeOk f fl = true) : f.prototyped = true := by
  cases fl <;> simp only [Typed.funTypeOk, Bool.and_eq_true] at h <;> exact h.1.1.2

/-! ### A call through a prototype of a definition without one

A call through a pointer to a function (fn-ptr F3a) is through a
prototyped type (`Slice.unprotoCallOk`), and may reach a static K&R
definition of a unit (one whose address the unit took). C checks such a
call (`C.CallStep.internal`): the call's type is compatible with the
definition's (`Linked.CompatTy`), and each argument with the type its
parameter is passed as (`ArgsOK`, without the K&R exception, as the call
is through a prototype). The slice receives each parameter at its
declared type (`DefSliceAt.params`), so the definition's entry type
(`Slice.defType`) lowers as the call's type: argument by argument, and
for the result through the compatibility of the two types. -/

/-- Two qualified types with the same slice and floating types, one of
them some, lower alike. -/
theorem styOf?_sameVal {fl : Bool} {a b : QualType} (hs : Slice.QualType.slice? a = Slice.QualType.slice? b)
    (hf : Slice.QualType.flt? a = Slice.QualType.flt? b)
    (h : (Slice.QualType.slice? a).isSome = true ∨ (Slice.QualType.flt? a).isSome = true) :
    styOf? Target.x86_64_linux a.ty fl = styOf? Target.x86_64_linux b.ty fl := by
  rcases h with h | h
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    rw [styOf?_sliceFl hτ, styOf?_sliceFl (hs ▸ hτ)]
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
    rw [flt?_ty hk, flt?_ty (hf ▸ hk)]

/-- An argument `Typed.argList` admits lowers as its parameter's type. -/
theorem argList_sty {Y : Typed.Ctx} {fl : Bool} {e : Ast.Expr} {es : List Ast.Expr} {q : QualType}
    {qs : List QualType} (h : Typed.argList Y (e :: es) (q :: qs) fl = true) :
    styOf? Target.x86_64_linux q.ty fl = styOf? Target.x86_64_linux e.ty.ty fl ∧
      Typed.argList Y es qs fl = true := by
  cases fl with
  | false =>
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq, Typed.tyOf] at h
    obtain ⟨⟨⟨-, h₁⟩, h₂⟩, h₃⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h₂
    exact ⟨by rw [styOf?_sliceFl hτ, styOf?_sliceFl (h₁.trans hτ)], h₃⟩
  | true =>
    simp only [Typed.argList, Typed.sameVal, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨-, h₁, h₂⟩, h₃⟩, h₄⟩ := h
    have h₁' : Slice.QualType.slice? q = Slice.QualType.slice? e.ty := by simpa using h₁.symm
    have h₂' : Slice.QualType.flt? q = Slice.QualType.flt? e.ty := (fltKind_beq.mp h₂).symm
    exact ⟨styOf?_sameVal h₁' h₂' h₃, h₄⟩

/-- The parameters of a definition the slice receives at their declared
types (`DefSliceAt.params`), called through a prototype whose arguments
`Typed.argList` admits and C finds compatible with the types the
parameters are passed as (`ArgsOK`): they lower as the prototype's. -/
theorem params_agree {fl : Bool} {Y : Typed.Ctx} {T : Target} {L : C.Linked} {u₁ u₂ : Nat} :
    ∀ {es : List Ast.Expr} {qs : List QualType} {ps : List Param} {vs : List C.Val},
      Typed.argList Y es qs fl = true →
      C.ArgsOK T (L.CompatTy u₁ u₂) false false (es.map (·.ty.ty)) (ps.map (·.incoming.ty)) vs →
      (∀ p ∈ ps, (∃ τ, Slice.QualType.slice? p.var.type = some τ ∧ Slice.QualType.slice? p.incoming = some τ ∧
        p.var.align = τ.size) ∨ (fl = true ∧ ∃ k, Slice.QualType.flt? p.var.type = some k ∧
          Slice.QualType.flt? p.incoming = some k ∧ p.var.align = Slice.fltAlign k)) →
      Pw (fun (q q' : QualType) => ∀ y y', styOf? Target.x86_64_linux q.ty fl = some y →
        styOf? Target.x86_64_linux q'.ty fl = some y' → y = y') qs (ps.map (·.var.type))
  | [], [], [], _, _, _, _ => .nil
  | e :: es, q :: qs, p :: ps, _, ha, hargs, hp => by
    obtain ⟨he, ha'⟩ := argList_sty ha
    cases hargs with
    | cons hc hargs' =>
      refine .cons ?_ (params_agree ha' hargs' fun p' hp' => hp p' (List.mem_cons_of_mem _ hp'))
      intro y y' hy hy'
      rcases hc with ⟨R, -, -, hc⟩ | ⟨h, -⟩
      · -- The parameter's declared type lowers as its passed one.
        have hvi : styOf? Target.x86_64_linux p.incoming.ty fl = styOf? Target.x86_64_linux p.var.type.ty fl := by
          rcases hp p (List.mem_cons_self ..) with ⟨τ, h₁, h₂, -⟩ | ⟨rfl, k, h₁, h₂, -⟩
          · rw [styOf?_sliceFl h₁, styOf?_sliceFl h₂]
          · rw [flt?_ty h₁, flt?_ty h₂]
        have h₁ := Proof.Common.styOfK?_compatIn_right Target.x86_64_linux hc (he ▸ hy)
        have h₂ := Proof.Common.styOfK?_of_styOf? Target.x86_64_linux
          (C.Linked.enumRel L u₁ u₂).right (hvi.trans hy')
        rw [h₁] at h₂; exact Option.some.inj h₂
      · cases h
  | [], [], _ :: _, _, _, hargs, _ => by cases hargs
  | [], _ :: _, _, _, ha, _, _ | _ :: _, [], _, _, ha, _, _ => by cases fl <;> simp [Typed.argList] at ha
  | _ :: _, _ :: _, [], _, _, hargs, _ => by cases hargs with | extra h => cases h

/-- Two types of one slice type, or of one floating type, are pointers to
functions alike. -/
theorem isFnPtr_sameVal {a b : QualType} (hs : Slice.QualType.slice? a = Slice.QualType.slice? b)
    (hf : Slice.QualType.flt? a = Slice.QualType.flt? b)
    (h : (Slice.QualType.slice? a).isSome = true ∨ (Slice.QualType.flt? a).isSome = true) :
    isFnPtr a.ty = isFnPtr b.ty := by
  rcases h with h | h
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    rw [isFnPtr_slice hτ, isFnPtr_slice (hs ▸ hτ)]
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
    rw [flt?_ty hk, flt?_ty (hf ▸ hk)]

/-- An argument `Typed.argList` admits is a pointer to a function as its
parameter's type is. -/
theorem argList_fn {Y : Typed.Ctx} {fl : Bool} {e : Ast.Expr} {es : List Ast.Expr} {q : QualType}
    {qs : List QualType} (h : Typed.argList Y (e :: es) (q :: qs) fl = true) :
    isFnPtr q.ty = isFnPtr e.ty.ty := by
  cases fl with
  | false =>
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq, Typed.tyOf] at h
    obtain ⟨⟨⟨-, h₁⟩, h₂⟩, -⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h₂
    rw [isFnPtr_slice hτ, isFnPtr_slice (h₁.trans hτ)]
  | true =>
    simp only [Typed.argList, Typed.sameVal, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨-, h₁, h₂⟩, h₃⟩, -⟩ := h
    have h₁' : Slice.QualType.slice? q = Slice.QualType.slice? e.ty := by simpa using h₁.symm
    have h₂' : Slice.QualType.flt? q = Slice.QualType.flt? e.ty := (fltKind_beq.mp h₂).symm
    exact isFnPtr_sameVal h₁' h₂' h₃

/-- The parameters of a definition the slice receives at their declared
types, called through a prototype as in `params_agree`: each is a pointer
to a function as the prototype's parameter is (fn-ptr F3b-i). -/
theorem params_fn {fl : Bool} {Y : Typed.Ctx} {T : Target} {L : C.Linked} {u₁ u₂ : Nat} :
    ∀ {es : List Ast.Expr} {qs : List QualType} {ps : List Param} {vs : List C.Val},
      Typed.argList Y es qs fl = true →
      C.ArgsOK T (L.CompatTy u₁ u₂) false false (es.map (·.ty.ty)) (ps.map (·.incoming.ty)) vs →
      (∀ p ∈ ps, (∃ τ, Slice.QualType.slice? p.var.type = some τ ∧ Slice.QualType.slice? p.incoming = some τ ∧
        p.var.align = τ.size) ∨ (fl = true ∧ ∃ k, Slice.QualType.flt? p.var.type = some k ∧
          Slice.QualType.flt? p.incoming = some k ∧ p.var.align = Slice.fltAlign k)) →
      qs.map (fun q => isFnPtr q.ty) = ps.map (fun p => isFnPtr p.var.type.ty)
  | [], [], [], _, _, _, _ => rfl
  | e :: es, q :: qs, p :: ps, _, ha, hargs, hp => by
    have he := argList_fn ha
    obtain ⟨-, ha'⟩ := argList_sty ha
    cases hargs with
    | cons hc hargs' =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, params_fn ha' hargs' fun p' hp' => hp p' (List.mem_cons_of_mem _ hp')⟩
      rcases hc with ⟨R, -, -, hc⟩ | ⟨h, -⟩
      · have hvi : isFnPtr p.incoming.ty = isFnPtr p.var.type.ty := by
          rcases hp p (List.mem_cons_self ..) with ⟨τ, h₁, h₂, -⟩ | ⟨-, k, h₁, h₂, -⟩
          · rw [isFnPtr_slice h₁, isFnPtr_slice h₂]
          · rw [flt?_ty h₁, flt?_ty h₂]
        rw [he, Proof.Common.isFnPtr_compatIn hc, hvi]
      · cases h
  | [], [], _ :: _, _, _, hargs, _ => by cases hargs
  | [], _ :: _, _, _, ha, _, _ | _ :: _, [], _, _, ha, _, _ => by cases fl <;> simp [Typed.argList] at ha
  | _ :: _, _ :: _, [], _, _, hargs, _ => by cases hargs with | extra h => cases h

theorem mapM_agree {α β γ : Type} {f : α → Option γ} {g : β → Option γ} {R : α → β → Prop}
    (hR : ∀ a b, R a b → ∀ y y', f a = some y → g b = some y' → y = y') :
    ∀ {as : List α} {bs : List β} {ss ss' : List γ}, Pw R as bs → as.mapM f = some ss →
      bs.mapM g = some ss' → ss = ss'
  | [], [], ss, ss', .nil, h, h' => by simp at h h'; rw [h, h']
  | a :: as, b :: bs, ss, ss', .cons hab hr, h, h' => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h h'
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨y', hy', ys', hys', rfl⟩ := h'
    rw [hR a b hab y y' hy hy', mapM_agree hR hr hys hys']

/-- Two function types whose parameters and results lower alike, with
the same marks, have the same signature. -/
theorem sigOf?_agree {fl : Bool} {T : Target} {f g : FunType} {s s' : Sig}
    (hp : ∀ ss ss', f.params.mapM (fun q => styOf? T q.ty fl) = some ss →
      g.params.mapM (fun q => styOf? T q.ty fl) = some ss' → ss = ss')
    (hm : fnMarks f.params = fnMarks g.params)
    (hr : ∀ y y', styOf? T f.ret.ty fl = some y → styOf? T g.ret.ty fl = some y' → y = y')
    (hv : f.ret.ty = .void ↔ g.ret.ty = .void) (hrf : isFnPtr f.ret.ty = isFnPtr g.ret.ty)
    (hs : sigOf? T f fl = some s) (hs' : sigOf? T g fl = some s') : s = s' := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := g
  simp only [sigOf?, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hs hs' hp hm hr hv hrf
  obtain ⟨ss, hss, hs⟩ := hs
  obtain ⟨ss', hss', hs'⟩ := hs'
  obtain rfl := hp ss ss' hss hss'
  rw [← hm] at hs'
  generalize fnMarks ps = fns at hs hs'
  by_cases hrv : r = .void
  · subst hrv
    rw [hv.1 rfl] at hs'
    simp only [Option.pure_def, Option.some.injEq] at hs hs'
    rw [← hs, ← hs']
  · have hrv' : r' ≠ .void := fun h => hrv (hv.2 h)
    have e1 : ∀ x, (match r with
        | .void => (pure { params := ss, ret := none, fnParams := fns } : Option Sig)
        | t => do pure { params := ss, ret := some (← styOf? T t fl), fnParams := fns, fnRet := isFnPtr t }) = some x →
        ∃ y, styOf? T r fl = some y ∧ x = { params := ss, ret := some y, fnParams := fns, fnRet := isFnPtr r } := by
      intro x hx; cases r <;> first | exact absurd rfl hrv | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩)
    have e2 : ∀ x, (match r' with
        | .void => (pure { params := ss, ret := none, fnParams := fns } : Option Sig)
        | t => do pure { params := ss, ret := some (← styOf? T t fl), fnParams := fns, fnRet := isFnPtr t }) = some x →
        ∃ y, styOf? T r' fl = some y ∧ x = { params := ss, ret := some y, fnParams := fns, fnRet := isFnPtr r' } := by
      intro x hx; cases r' <;> first | exact absurd rfl hrv' | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx; obtain ⟨y, hy, rfl⟩ := hx; exact ⟨y, hy, rfl⟩)
    obtain ⟨y, hy, rfl⟩ := e1 s hs
    obtain ⟨y', hy', rfl⟩ := e2 s' hs'
    rw [hr y y' hy hy', hrf]

/-- **The lowered signatures agree** for a call through a prototype of a
definition without one, from C's checks of the call. -/
theorem call_sig_knr {fl : Bool} {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    {fty : FunType} {sig : Sig} {L : C.Linked} {u₁ u₂ : Nat} {Y : Typed.Ctx} {cargs : Array Ast.Expr} {vs : List C.Val}
    (hdp : d.type.prototyped = false) (hf : Lower.func Target.x86_64_linux P d body fl = .ok fn)
    (hsl : SF.DefSliceAt fl d body)
    (hft : Typed.funTypeOk fty fl = true) (hsig : sigOf? Target.x86_64_linux fty fl = some sig)
    (hc : L.CompatTy u₂ u₁ (.function d.type) (.function fty))
    (hal : Typed.argList Y cargs.toList fty.params fl = true)
    (hargs : C.ArgsOK L.target (L.CompatTy u₁ u₂) false false (cargs.toList.map (·.ty.ty))
      (body.params.toList.map (·.incoming.ty)) vs) :
    fn.sig = sig := by
  obtain ⟨-, hfs, -⟩ := func_inv hf
  have hdt : Slice.defType d body = .mk d.type.ret (body.params.toList.map (·.var.type)) d.type.variadic true := by
    simp [Slice.defType, hdp]
  rw [hdt] at hfs
  have hagree := params_agree hal hargs hsl.params
  have hft' := hsl.fnTy
  rw [hdt] at hft'
  obtain ⟨R, -, -, hc⟩ := hc
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := fty
  have hr : C.tyCompatIn R (L.enumRel u₂ u₁) d.type.ret.ty r = true := by
    revert hc
    generalize d.type = D
    intro hc
    obtain ⟨⟨r₀, rq₀, rw₀⟩, ps₀, v₀, p₀⟩ := D
    simp only [C.tyCompatIn, C.funCompatIn, C.qtCompatIn, Bool.and_eq_true] at hc
    exact hc.1.2
  refine (sigOf?_agree (f := .mk ⟨r, rq, rw⟩ ps v p) (g := .mk d.type.ret _ d.type.variadic true) ?_ ?_ ?_ ?_ ?_ hsig hfs).symm
  · intro ss ss' h h'
    exact mapM_agree (fun a b hab => hab) hagree h h'
  · simp only [fnMarks, FunType.params, List.map_map]
    exact params_fn hal hargs hsl.params
  · intro y y' hy hy'
    have h₁ := Proof.Common.styOfK?_compatIn_left Target.x86_64_linux hr hy
    have h₂ := Proof.Common.styOfK?_of_styOf? Target.x86_64_linux (L.enumRel u₂ u₁).left hy'
    exact Option.some.inj (h₁.symm.trans h₂)
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : r = .void := h
      subst h'
      exact Proof.Common.tyCompatIn_void_right hr
    · have h' : d.type.ret.ty = .void := h
      rw [h'] at hr
      exact Proof.Common.tyCompatIn_void_left hr
  · exact (Proof.Common.isFnPtr_compatIn hr).symm

/-- The definition C calls is received at its declared types
(`SF.DefSliceAt`). -/
theorem def_slice {fl : Bool} (hS : SettingAt fl ps us) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) : SF.DefSliceAt fl d body := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      exact SF.defSlice hS.lower hP (List.mem_of_find?_eq_some hf) hfb

/-- **Whenever C can make the call, so can `Lc`.** -/
theorem lc_of_c {fl : Bool} (hS : SettingAt fl ps us) {a : C.Act} {a' : Lc.Act} {K stk' m₁ m' dst f sig args
    cargs fty vp vs fps} (hm₁ : MemEq m₁ m')
    (hcv : Cfg.calleeVal instrSem (a'.ctx us) a'.temps f = some vp)
    (hev : Cfg.evalList instrSem (a'.ctx us) a'.temps args = some vs)
    (habi : Pw (AbiTyRAt fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (args.map (·.1)))
    (hfits : Pw ArgFits (args.map (·.1)) vs)
    (hsig : sigOf? Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some sig)
    (hft : Typed.funTypeOk (Frontend.Slice.callType fty cargs) fl = true) {Y : Typed.Ctx}
    (hal : Typed.argList Y cargs.toList (Frontend.Slice.callType fty cargs).params fl = true)
    (hcd : ∀ p b blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 → m₁.blocks b = some blk →
      blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
      Frontend.Slice.CallDefOK d fty cargs ∨ fty.prototyped = true)
    (hcx : ∀ p b blk sym, vp = .ptr p → m₁.norm p = .blk b 0 → m₁.blocks b = some blk →
      blk.kind = .function none sym → fty.prototyped = true)
    (h : CInt (srcL ps) a m₁ cargs fty vp vs fps ∨ CExt (srcL ps) E log a m₁ cargs fty vp vs fps) :
    ∃ l s, Lc.CallStep us log a' K stk' m' (.call dst f sig args) l s := by
  rcases h with ⟨p, b, blk, u, sym, d, body, a'', m'', bs, rfl, -, hn, hb, hal', hk, hdef, hcomp, hargs, hpass,
    hbind⟩ | ⟨p, b, blk, sym, hu, t, knr, m₂, abis, m₃, rfl, -, hn, hb, hal', hk, hext, -, hta, hlen, hx⟩
  · obtain ⟨P, fn, hP, hfi, hf, hok, htf⟩ := def_facts hS hdef
    -- The call's signature is the definition's: through compatible
    -- prototypes, or at the type the definition is entered at
    -- (`Slice.CallDefOK`).
    rw [hok.variadic, hok.incoming_nonAtomic] at hargs
    have hsg : fn.sig = sig := by
      have hcase : fty.prototyped = true ∨ ∃ b', d.body = some b' ∧
          C.funCompat (Frontend.Slice.defType d b') (Frontend.Slice.callType fty cargs) = true := by
        rcases hcd _ _ _ _ _ _ _ rfl hn hb hk hdef with (⟨-, hfp⟩ | h) | hfp
        · exact .inl hfp
        · exact .inr h
        · exact .inl hfp
      rcases hcase with hfp | ⟨b', hb', hc'⟩
      · -- A call into a definition of the units is through a type that is
        -- not variadic (the definition is not), so it passes its
        -- arguments as it: through compatible prototypes, or through a
        -- prototype of a definition without one (`call_sig_knr`, a call
        -- through a pointer to a function, fn-ptr F3a).
        have hnv := Proof.Common.compatTy_fun_not_variadic hcomp hok.variadic hfp
        rw [Frontend.Slice.callType_of_not_variadic hnv hfp] at hsig hft hal
        cases hdp : d.type.prototyped
        · rw [hfp] at hargs
          exact call_sig_knr hdp hf (def_slice hS hdef) hft hsig hcomp hal hargs
        · exact call_sig hdp hf hft hsig hcomp
      · obtain ⟨P', hP'⟩ := Progress.funDefIn_unit hdef
        rw [(Progress.funDefIn_mem hP' hdef).2] at hb'; cases hb'
        exact call_sig_def hf hc' hsig
    have hpi := incoming_slice hS hdef
    have hids := entryIds_call habi hfits hok.entry.params hargs (slice_params htf) hpi (params_not_bool htf)
    have hcs : (srcL ps).comps (C.Act.start u d body).unit = P.composites := by simp [C.Linked.comps, C.Act.start, hP]
    obtain ⟨σ', hbl⟩ := bindParams_c (σ := fun _ => none) hbind (declTy_of_func hP hf) (by rw [hcs]; exact hok.entry.params) hids
    have hbl' := hbl.ext m'.extDefs
    rw [hm₁] at hbl'
    exact ⟨_, _, .internal hcv hev ⟨p, blk, rfl, by rw [← hm₁]; exact hn, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
      hfi hsg (fun x hx => passable_not_indet (hpass x hx)) hbl'⟩
  · have hta' := (toAbiList_c habi hta).ext m'.extDefs
    rw [hm₁] at hta'
    -- Lane E6's check of the call's signature against the units'
    -- declarations, from C's check against the environment's definition.
    have hproto : fty.prototyped = true := hcx _ _ _ _ rfl hn hb hk
    have hes := Proof.Common.extSigOK_of_extCallOK Target.x86_64_linux hext hproto hsig (us.map (·.decls))
      (decls_protoAt hS.lower sym)
    exact ⟨_, _, .external (w := 0) hcv hev ⟨p, blk, rfl, by rw [← hm₁]; exact hn, by rw [← hm₁.blocks]; exact hb, hal', hk⟩
      hes hta' hlen (hx.ext _)⟩

theorem plus_of_star_step {σ ε} {L : LTS σ ε} {a b c : σ} {l : Option ε} (h₁ : Star L a [] b) (h₂ : L.step b l c) :
    Plus L a l.toList c := by
  simpa using h₁.trans_plus (Plus.step h₂ (.refl _))

theorem calleeBlock_c {m₁ m' : C.Mem} (hm : MemEq m₁ m') {p b blk b' kind} (hn : m₁.norm p = .blk b 0)
    (hb : m₁.blocks b = some blk) (h : CalleeBlock m' (.ptr p) b' kind) : b' = b ∧ blk.kind = kind := by
  obtain ⟨p', blk', hp, hn', hb', -, hk⟩ := h
  injection hp with hp; subst hp
  have hnn : ∀ q, m'.norm q = m₁.norm q := fun q => by rw [← hm]; rfl
  rw [hnn, hn] at hn'; cases hn'
  rw [hm.blocks, hb'] at hb; cases hb
  exact ⟨rfl, hk⟩

/-- **The calls of `Lc`, from a ready call of C** (the calls of `stmtAt_reach`). -/
theorem call_reach {fl : Bool} (hS : SettingAt fl ps us) {i dst f sig args K a' stk' m' e c k a stk m l t'}
    (hms : MSAt EM ps us fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt fl ps (.expr e c k a stk m)) (hR : CallReadyAt fl EM ps us E log dst f sig args K a' m' e c k a stk m)
    (h : Lc.Step us E log (.stmt (.instr (.call dst f sig args)) K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr e c k a stk m, log) l t' := by
  rcases hR with hbad | ⟨e₁, m₁, fn, cargs, fty, gen, ty, kids, vp, vs, fps, X, hst, hm₁, hnc, hrmw, hplug, hvals, huniq, hcv,
    hev, habi, hfits, hsig, hdst, hco, hXE, hXV, hsusp⟩
  · exact .inl hbad
  cases hms with
  | expr hA _ _ _ _ hstk hdc => ?_
  obtain ⟨e', hpe'⟩ := hplug (.hole fps.flatten)
  have hinv₁ : InvAt fl ps (.expr e₁ c k a stk m₁) := InvAt.star hS.units hS.objs hS.novol hst hinv
  obtain ⟨Y, hal, hft⟩ := call_typed hinv₁ hpe'
  -- The definition C enters is the one the call is checked against
  -- (`callTarget`): through the block of the callee's symbol.
  obtain ⟨P, hP, hcc, hup⟩ := call_callee hinv₁ hpe'
  -- The definition C enters is the one a direct call is checked against
  -- (`callTarget`): through the block of the callee's symbol. A call
  -- through a pointer to a function (fn-ptr F3a) is through a prototype
  -- (`Slice.unprotoCallOk`), and C's checks of it fix its signature
  -- (`call_sig_knr`, `call_sig`).
  obtain ⟨hcd, hcx⟩ : (∀ p b blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 → m₁.blocks b = some blk →
      blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
      Frontend.Slice.CallDefOK d fty cargs ∨ fty.prototyped = true) ∧
      (∀ p b blk sym, vp = .ptr p → m₁.norm p = .blk b 0 → m₁.blocks b = some blk →
      blk.kind = .function none sym → fty.prototyped = true) := by
    cases hg : directOf fn with
    | none =>
      have hpro := unprotoCallOk_indirect hup hg
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => .inr hpro, fun _ _ _ _ _ _ _ _ => hpro⟩
    | some g =>
      obtain ⟨d₀, hfd, hcdo⟩ := callee_decl ⟨hcc, hup⟩ hg
      obtain ⟨ln, hln, rfl⟩ := (hXE P hP ▸ hco) g hg
      have hP₀ := hA.prog
      rw [hP] at hP₀; cases hP₀
      have hsym := (hA.atomR hS.lower).sym g ln hln
      obtain ⟨bg, hres, hvpe⟩ : ∃ bg, (srcL ps).resolve a.unit g = some bg ∧ C.Val.ptr (.blk bg 0) = vp := by
        simp only [Cfg.calleeVal, hsym, Option.map_eq_some_iff] at hcv
        exact hcv
      have hfb : FunBlocks (srcL ps) m₁ := hinv₁.funs m₁ rfl
      have hcd : ∀ p b blk u sym d body, vp = .ptr p → m₁.norm p = .blk b 0 → m₁.blocks b = some blk →
          blk.kind = .function (some u) sym → (srcL ps).funDefIn u sym = some (d, body) →
          Frontend.Slice.CallDefOK d fty cargs := by
        intro p b blk u sym d body hvp hn hb hk hdef
        rw [← hvpe] at hvp; cases hvp
        cases hn
        have ⟨hA', hB'⟩ := (callTarget hS.lower hP hfd hres hfb hb).1 u sym d body hk hdef
        rcases hcdo with ⟨hdp₀, hfp⟩ | ⟨b₀, hb₀, hc⟩
        · cases hdp : d.type.prototyped
          · rw [hB' hdp] at hdp; rw [hdp₀] at hdp; cases hdp
          · exact .inl ⟨hdp, hfp⟩
        · obtain ⟨rfl, -⟩ := hA' b₀ hb₀
          exact .inr ⟨b₀, hb₀, hc⟩
      have hcx : ∀ p b blk sym, vp = .ptr p → m₁.norm p = .blk b 0 → m₁.blocks b = some blk →
          blk.kind = .function none sym → fty.prototyped = true := by
        intro p b blk sym hvp hn hb hk
        rw [← hvpe] at hvp; cases hvp
        cases hn
        have hnb := (callTarget hS.lower hP hfd hres hfb hb).2 sym hk
        rcases hcdo with ⟨-, hfp⟩ | ⟨b₀, hb₀, -⟩
        · exact hfp
        · rw [hnb] at hb₀; cases hb₀
      exact ⟨fun p b blk u sym d body hvp hn hb hk hdef => .inl (hcd p b blk u sym d body hvp hn hb hk hdef), hcx⟩
  have hsusp' : SuspRAt EM ps us fl e' c k a dst K a' := ⟨_, X, hA, hXE _ hA.prog, hXV, hsusp e' hpe'⟩
  by_cases hC : ∃ l s, C.CallStep (srcL ps) E log e₁ c k a stk m₁ l s
  case neg =>
    exact .inl ⟨(.wrong, log), hst.trans (Star.single (l := none) ⟨C.Step.callUB hpe'
      (Progress.not_fltCallOut (fun x hx => by rw [hS.units.target]; exact (Progress.argList_noAbiAt hal x hx).1)
        (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1))
      (Progress.not_vaCallOut fun hd => by obtain ⟨_, _, _, _, _, hok, _⟩ := def_facts hS hd; exact hok.variadic)
      ⟨Or.inl ⟨Progress.aggsLaidOut_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2),
          Progress.extVarAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2),
          Progress.intVolAgg_none (Progress.units_paramsNotComp hS.units),
          Progress.intAtomicCplx_none (Progress.units_paramsNotAtomicCplx hS.units)⟩,
        Progress.intEnumCall_none (Progress.units_paramsNotEnum hS.units)⟩
      (valsOf_done_kids hvals) hC hrmw,
      by simp⟩), .inl trivial⟩
  obtain ⟨_, _, hcs⟩ := hC
  have hinfo := cstep_at huniq hvals (fun hd => by obtain ⟨_, _, _, _, _, hok, _⟩ := def_facts hS hd; exact hok.variadic) hcs
  cases h with
  | instr hi => cases hi
  | instrUB hc _ _ => simp [Cfg.isCall] at hc
  | vol hv => cases hv
  | volUB hv => cases hv
  | callUB _ hno => exact absurd (lc_of_c hS hm₁ hcv hev habi hfits hsig hft hal hcd hcx hinfo) hno
  | call hcall => ?_
  cases hcall with
  | internal hcv' hev' hcb hfi hsg _ hb =>
    rw [hcv] at hcv'; cases hcv'
    rw [hev] at hev'; cases hev'
    rcases hinfo with ⟨p, b, blk, u, sym, d, body, -, -, -, rfl, hncf, hn, hbk, hal', hk, hdef, hcomp, hargs, hpass,
      -⟩ | ⟨p, b, blk, sym, -, t, knr, -, -, -, rfl, -, hn, hbk, -, hk, -⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
      obtain ⟨P, fn₀, hP, hfi₀, hf, hok, htf⟩ := def_facts hS hdef
      rw [hfi] at hfi₀; cases hfi₀
      rw [hok.variadic, hok.incoming_nonAtomic] at hargs
      have hids := entryIds_call habi hfits hok.entry.params hargs (slice_params htf) (incoming_slice hS hdef)
        (params_not_bool htf)
      obtain ⟨a'', hbC, hA', hbody⟩ := actR_entry (us := us) hP hf hok.entry hids (hb.ext m₁.extDefs)
      rw [← hm₁.eq_withExt] at hbC
      rw [← hok.variadic, ← hok.incoming_nonAtomic] at hargs
      have hstC := C.Step.call hnc (C.CallStep.internal (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (stk := stk) hpe' hvals hncf hn hbk hal' hk hdef
        hok.variadic hcomp hargs hpass (Typed.func_noVolParamAt htf) hbC) hrmw
      obtain ⟨-, -, -, -, n, hS'⟩ := func_inv hf
      exact .inr ⟨_, (_, log), .inl (plus_of_star_step hst ⟨hstC, by simp⟩), .inl <| .stmt (X := funcCtx Target.x86_64_linux P body) hA' (by rw [hbody]) (by rw [hbody]; rfl)
        (.run hS' (LowKAt.endBlock (K := .stop) (.stop rfl rfl)) (by simp [cfg, kflat]) (memEq_withExt _ _))
        (Nat.le_refl _) (.cons (.internal hsusp') hstk) ⟨by dsimp only [Lc.Act.start]; rw [hsg]; exact hdst, hdc⟩⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
  | @external _ _ _ _ _ _ _ symL _ _ m₂L wL hcv' hev' hcb _ hta hlen hx =>
    rw [hcv] at hcv'; cases hcv'
    rw [hev] at hev'; cases hev'
    rcases hinfo with ⟨p, b, blk, u, sym, d, body, -, -, -, rfl, -, hn, hbk, -, hk, -⟩ |
      ⟨p, b, blk, sym, hu, t, knr, -, -, -, rfl, hncf, hn, hbk, hal', hk, hext, -, -, -, -⟩
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
    · obtain ⟨rfl, hk'⟩ := calleeBlock_c hm₁ hn hbk hcb
      rw [hk] at hk'; cases hk'
      have hta' := (toAbiList_lc (tb := (srcL ps).comps a.unit) (te := (srcL ps).enums a.unit) habi hta).ext m₁.extDefs
      rw [← hm₁.eq_withExt] at hta'
      -- The precondition sees the memory after sharing, at the placement this
      -- call chose: where it fails there, C's call is undefined (`callPreUB`).
      by_cases hpre : (E.contract symL).pre ((srcL ps).profile a.unit).std (C.Event.eraseLog ((m₂L.withExt m₁.extDefs).histView log))
          (vs.map (m₂L.withExt m₁.extDefs).argView) (m₂L.withExt m₁.extDefs).sharedView
      case neg =>
        exact .inl ⟨(.wrong, log), hst.trans (Star.single (l := none) ⟨C.Step.callPreUB (L := srcL ps) (E := E) (log := log)
          (c := c) (k := k) (stk := stk) hpe' hvals hncf hn hbk hal' hk hext
          (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1)
          (fun x hx => by rw [hS.units.target]; exact (Progress.argList_noAbiAt hal x hx).1)
          (Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2)) hpre hta'
          hlen (hx.ext m₁.extDefs) hrmw, by simp⟩), .inl trivial⟩
      have hstC := C.Step.call hnc (C.CallStep.external (L := srcL ps) (E := E) (log := log) (c := c) (k := k) (stk := stk)
        (sp := wL) hpe' hvals hncf hn hbk hal' hk hext
        (by rw [hS.units.target, ← Frontend.Slice.callType_ret fty cargs]; exact (Progress.funType_noAbiAt hft).1)
        (Progress.varAggs_args (fun x hx => (Progress.argList_noAbiAt hal x hx).2)) hpre hta'
        hlen (hx.ext m₁.extDefs)) hrmw
      exact .inr ⟨i, (_, log ++ [.extCall _ _ _]), .inl (plus_of_star_step hst ⟨hstC, rfl⟩), .inl <| .wait
        (.cons (by rw [sigOf?_abiRet hsig, Frontend.Slice.callType_ret fty cargs]
                   exact .pending hsusp' (Frontend.Slice.callType_ret fty cargs ▸ retTyR_of_sig hft hsig)) hstk)
        (fun _ => ⟨by rw [Sig.abiRet_ty]; exact hdst, hdc⟩)
        ((memEq_withExt _ _).bindExt _ _ _ _)⟩

end VerifiedCC.Proof.Lower
