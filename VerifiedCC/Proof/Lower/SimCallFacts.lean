/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCallSig
import VerifiedCC.Proof.Lower.InvStep
import VerifiedCC.Proof.Lower.IntKinds

/-!
# Calls: what the step lemmas take of both sides

* `valsOf_done_kids`: evaluated operands are done (for `C.Step.callUB`);
* `call_typed`: a call node of a C state with the invariants has the
  typing facts of `Typed` (`argList`, `funTypeOk`);
* `typed_funDefIn`: a definition of the units has those of
  `Typed.func`;
* `entryIds_call`: the arguments of a call C can make are their own
  values at the callee's entry (`EntryId`): they agree with the
  parameters (`ArgsOK`) and an integer one is in its lowered type's
  range (`ArgFits`, which constrains integer values only). At a
  floating parameter `C.entryVal` is the identity; the binding's own
  conversion of a K&R `float` parameter's received `double`
  (`C.BindParams.consFlt`) is ruled out by `ParamOK`, whose received and
  declared floating kinds agree;
* `toAbiList_lc`, `toAbiList_c`: the arguments of an external call
  become the same ABI values in both;
* `retTyR_of_sig`: the call's C result type lowers to its signature's.

Each holds at the flag `fl` of the floats slice: the typing at `fl`
(`Typed.argList`, `Typed.funTypeOk`, `Typed.func` at `fl`), the ABI
types at `fl` (`AbiTyRAt fl`, `RetTyRAt fl`) and `sigOf?` at `fl`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C.Mem

theorem valsOf_done_kids : ∀ {kids : List C.RExpr} {vs fps}, C.valsOf kids = some (vs, fps) → ∀ k ∈ kids, k.done.isSome
  | [], _, _, _ => by simp
  | .val v fp :: ks, vs, fps, h => by
    simp only [C.valsOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨vs', fps'⟩, h', -⟩ := h
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · rfl
    · exact valsOf_done_kids h' k hk
  | .src _ :: _, _, _, h | .loc _ _ :: _, _, _, h | .op .. :: _, _, _, h | .seqd .. :: _, _, _, h
  | .hole _ :: _, _, _, h => by simp [C.valsOf] at h

/-- A call node of a C state with the invariants, of a result that is no
structure or union, has the typing facts of `Typed`. At `mem := true` a
call node of a memory statement's stage (`MemRAt.callOp`) is of a
structure or union result (`memCallOk_comp`). -/
theorem call_typed {am : Bool} {fl vo mem : Bool} {ps : List Program} [Profiles ps] {e₁ : C.RExpr} {c k a stk m fn cargs fty gen ty kids x e'}
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e₁ c k a stk m)) (hp : C.Plug e₁ (.op (.call fn cargs fty gen) ty kids) x e')
    (hnc : ∀ k, fty.ret.ty ≠ .composite k) :
    ∃ Y, Y.P.enums = (srcL ps).enums a.unit ∧
      Typed.argList Y cargs.toList (Frontend.Slice.callType fty cargs).params fl false vo am = true ∧
      Typed.funTypeOk Y.P.enums (Frontend.Slice.callType fty cargs) fl vo = true ∧ Typed.callArity fty cargs = true := by
  have htr : ∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, mem⟩ (.op (.call fn cargs fty gen) ty kids) := by
    have hm : ∀ {P}, ps[a.unit]? = some P → MemRAt (actY P a) fl vo am e₁ →
        ∃ P, ps[a.unit]? = some P ∧ TRAt (actY P a) ⟨fl, vo, false, am, true⟩ (.op (.call fn cargs fty gen) ty kids) := by
      intro P hP hmr
      rcases memR_plug hp hmr with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨P, hP, h⟩
      · cases h with
        | tr h _ => exact ⟨P, hP, h⟩
        | callOp hok => obtain ⟨k, hk⟩ := memCallOk_comp hok; exact (hnc k hk).elim
    cases mem with
    | false =>
      rcases hinv.typed.1 with ⟨P, hP, htr, -⟩ | ⟨_, _, _, _, ⟨_, _, hse, _⟩ | hse⟩
      · exact ⟨P, hP, (plug_TR hp htr).1⟩
      · exact absurd rfl (sePre_pos hse hp).not_call
      · exact absurd rfl (sePost_pos hse hp).not_call
    | true =>
      rcases hinv.typed.1 with ⟨P, hP, htr, -⟩ | ⟨_, _, _, _, ⟨_, _, hse, _⟩ | hse⟩ | ⟨_, P, hP, _, hmr⟩
      · exact ⟨P, hP, (plug_TR hp htr).1⟩
      · exact absurd rfl (sePre_pos hse hp).not_call
      · exact absurd rfl (sePost_pos hse hp).not_call
      · exact hm hP hmr
  obtain ⟨P, hP, htr⟩ := htr
  obtain ⟨⟨c', l', hs⟩, -⟩ := tr_op htr
  refine ⟨actY P a, (CStep.enums_of_unit (L := srcL ps) hP).symm, ?_⟩
  cases fl with
  | false =>
    rcases hs with h | h | h | h
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
      exact ⟨h.1.2, h.1.1.1.1.2, h.1.1.2⟩
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h
  | true =>
    rcases hs with h | h | h | h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ite_false, Typed.node', Bool.and_eq_true] at h
      exact ⟨h.1.2, h.1.1.1.1.2, h.1.1.2⟩
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h

/-- A definition of the units has the typing facts of `Typed.func`. -/
theorem typed_funDefIn {am : Bool} {fl vo mem : Bool} {ps : List Program} [Profiles ps]
    (hT : ∀ P ∈ ps, Typed.checkAt fl P false vo am false mem = true)
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P, ps[u]? = some P ∧ Typed.func Target.x86_64_linux P d body fl false vo am false mem = true := by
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
      exact ⟨P, rfl, typed_func (hT P (List.mem_of_getElem? hP)) hf hfb⟩

theorem wrapS_fits {n : Nat} (hn : 1 ≤ n) {z : Int} (h : C.FitsSigned n z) : C.wrapS n z = z := by
  unfold C.wrapS
  rw [BitVec.toInt_ofInt]
  obtain ⟨h1, h2⟩ := h
  have := two_pow_pred hn
  apply Int.bmod_eq_of_le <;> push_cast <;> omega

/-- An `int` argument that fits is its own value at entry. -/
theorem entryVal_int {es : Array LeanCFrontend.Ast.EnumInfo} {z : Int} (h : C.FitsSigned 32 z) :
    C.entryVal Target.x86_64_linux es (.int .int) (.int .int) (.int z) = .int z := by
  show C.Val.int (C.convInt _ .int z) = _
  unfold C.convInt
  rw [ite_eq_right (by decide : ¬ (IntKind.int = IntKind.bool)), ite_eq_left (show Target.x86_64_linux.isSigned .int = true from rfl), show Target.x86_64_linux.intWidth .int = 32 from rfl, wrapS_fits (by decide) h]

/-- An integer in range of an integer type of the slice is its own
conversion to it. -/
theorem convInt_id {k : IntKind} (hk : Slice.intKindOk k = true) {z : Int}
    (h : C.InRange Target.x86_64_linux k z) : C.convInt Target.x86_64_linux k z = z := by
  by_cases hb : k = .bool
  · subst hb
    have h01 : z = 0 ∨ z = 1 := by
      unfold C.InRange Target.intMin Target.intMax at h
      simp (config := {decide := true}) [Target.intWidth] at h
      omega
    rcases h01 with rfl | rfl <;> rfl
  have hf := intFits_of_inRange hk h
  have hc := convTo_fits hf
  unfold C.convInt
  rw [if_neg hb]
  unfold convTo at hc
  cases k <;> simp [Slice.intKindOk] at hk hb <;> exact hc

/-- An argument of an integer type of the slice, of its own value at
entry, is in range of the type. -/
theorem inRange_of_argFits {k : IntKind} (hk : Slice.intKindOk k = true) (hnb : k ≠ .bool) {z : Int}
    (h : ArgFits (sty (.int k)) (.int z)) : C.InRange Target.x86_64_linux k z := by
  unfold ArgFits at h
  unfold C.InRange
  cases k <;> simp [Slice.intKindOk] at hk hnb <;>
    simp (config := {decide := true}) [Target.intMin, Target.intMax, Target.intWidth, Target.isSigned,
      Target.x86_64_linux, sty, kbits, C.FitsSigned, Bits.n] at h ⊢ <;> omega

/-- An argument of an integer type of the slice, in range, is its own
value at entry. -/
theorem entryVal_intK {es : Array LeanCFrontend.Ast.EnumInfo} {k k' : IntKind} (hk : Slice.intKindOk k = true) {z : Int}
    (h : C.InRange Target.x86_64_linux k z) :
    C.entryVal Target.x86_64_linux es (.int k') (.int k) (.int z) = .int z := by
  show C.Val.int (C.convInt _ k z) = _
  rw [convInt_id hk h]

/-- A received type that is, up to typedef names (`CType.erase`), a
declared type of the slice at the flag `vo` is of its shape: the same
integer type, the same enumerated type (of a compatible integer type of
the slice), or a pointer. -/
theorem incoming_shape {es : Array EnumInfo} {vo : Bool} {q v : QualType} {τ : Slice.Ty} (he : q.ty.erase = v.ty.erase)
    (hτ : Slice.QualType.sliceAt? es vo v = some τ) :
    (∃ K, Slice.intKindOk K = true ∧ q.ty = .int K ∧ τ = .int K) ∨
      (∃ e K, Slice.intKindOk K = true ∧ Slice.enumSliceKind? es e = some K ∧ q.ty = .enum e ∧ τ = .int K) ∨
      ∃ q' τ', q.ty = .pointer q' ∧ τ = .ptr τ' := by
  obtain ⟨t, qs, w⟩ := q
  change t.erase = v.ty.erase at he
  obtain ⟨t', qs', w', rfl, ⟨k, hk, rfl | ⟨e, rfl, hek⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape hτ
  · cases t <;> simp [CType.erase, QualType.ty] at he
    subst he
    exact .inl ⟨_, hk, rfl, rfl⟩
  · cases t <;> simp [CType.erase, QualType.ty] at he
    subst he
    exact .inr (.inl ⟨_, _, hk, hek, rfl, rfl⟩)
  · cases t <;> simp [CType.erase, QualType.ty] at he
    exact .inr (.inr ⟨_, _, rfl, rfl⟩)

/-- The compatible integer type of an enumerated type of the slice is not
`_Bool` (it is wider than a byte, `Slice.enumSliceKind?`). -/
theorem enumSliceKind?_ne_bool {es : Array EnumInfo} {e : Nat} {K : IntKind} (h : Slice.enumSliceKind? es e = some K) :
    K ≠ .bool := by
  rintro rfl
  unfold Slice.enumSliceKind? at h
  split at h
  · split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      simp (config := {decide := true}) [Target.x86_64_linux] at hc
    · cases h
  · cases h

/-- **The arguments of a call C can make** are their own values at the
callee's entry. -/
theorem entryIds_call {es : Array LeanCFrontend.Ast.EnumInfo} {fl vo : Bool} {slotOf : String → Option SlotId} {decls : List SlotDecl} {exc : Bool}
    {L : C.Linked} {u₁ u₂ : Nat} {ccs : Array Composite} :
    ∀ {params : List Param} {cs : List CType} {ts : List Sty} {lps : List (SlotId × Sty)} {vs : List C.Val},
      Pw (AbiTyRAt (L.enums u₁) fl Target.x86_64_linux) cs ts → Pw ArgFits ts vs →
      Pw (ParamOK Target.x86_64_linux ccs es slotOf decls) params lps →
      C.ArgsOK Target.x86_64_linux (L.CompatTy u₁ u₂) exc false cs (params.map (·.incoming.ty)) vs →
      (∀ p ∈ params, (Slice.QualType.sliceAt? (L.enums u₂) vo p.var.type).isSome ∨ (Slice.QualType.flt? p.var.type).isSome) →
      (∀ p ∈ params, p.incoming.ty.erase = p.var.type.ty.erase) →
      (∀ p ∈ params, Typed.qIsBool (L.enums u₂) p.var.type vo = false) →
      Pw (EntryId Target.x86_64_linux (L.enums u₂)) params vs
  | [], _, _, _, _, _, _, _, hargs, _, _, _ => by
    cases hargs with
    | nil => exact .nil
    | extra h => cases h
  | p :: params, _, _, _, _, hab, hfit, hpar, hargs, hps, hsl, hnb => by
    simp only [List.map_cons] at hargs
    cases hargs with
    | @cons c cs _ _ v vs hc hargs' =>
      cases hab with
      | @cons _ t _ ts hab₁ hab' =>
        cases hfit with
        | cons hf hf' =>
          cases hpar with
          | cons hp hp' =>
            refine .cons ?_ (entryIds_call hab' hf' hp' hargs' (fun q hq => hps q (List.mem_cons_of_mem _ hq))
              (fun q hq => hsl q (List.mem_cons_of_mem _ hq)) (fun q hq => hnb q (List.mem_cons_of_mem _ hq)))
            unfold EntryId
            rcases hps p (List.mem_cons_self ..) with hτ | hτ
            rotate_left
            · -- A floating parameter: `C.entryVal` is the identity at a
              -- floating declared type (the binding's K&R conversion,
              -- `C.BindParams.consFlt`, is `ParamOK`'s to rule out).
              obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hτ
              rw [(Progress.flt?_inv hfk).1]
              unfold C.entryVal
              split <;> first | rfl | simp_all
            rw [hp.2.1]
            obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hτ
            rcases incoming_shape (hsl p (List.mem_cons_self ..)) hτ with ⟨K, hK, hpi, rfl⟩ | ⟨e, K, hK, hE, hpi, rfl⟩ | ⟨q, τ', hpi, rfl⟩
            · rw [hpi]
              cases v with
              | int z =>
                apply entryVal_intK hK
                rw [hpi] at hc
                rcases abiTyRAt_cases hab₁ with hab₁ | ⟨fk, f, rfl, rfl, -⟩
                rotate_left
                · -- An argument whose converted operand is floating does not
                  -- agree (`ArgsOK`) with an integer received type.
                  rcases hc with ⟨R, -, -, hc⟩ | ⟨-, ⟨_, _, _, hk, -⟩ | ⟨hx, -⟩⟩
                  · simp [C.tyCompatIn] at hc
                  · rcases hk with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                  · simp [C.charOrVoidPtr] at hx
                rcases hc with hc | ⟨-, hx | ⟨-, hx⟩⟩
                · -- `c` is the parameter's integer type.
                  obtain ⟨R, -, -, hc⟩ := hc
                  -- An integer argument of the parameter's type, or an
                  -- enumerated one of the caller's table compatible with it.
                  have : t = sty (.int K) := by
                    cases c with
                    | int k =>
                      simp only [C.tyCompatIn] at hc
                      obtain rfl := IntKind.eq_of_beq' hc
                      have := hab₁.1
                      rw [styOf?_int hK] at this; cases this; rfl
                    | enum e =>
                      simp only [C.tyCompatIn, C.Linked.enumRel, C.Linked.enumInt] at hc
                      obtain ⟨info, -, -, hk, hs⟩ := styOf?_enum_inv hab₁.1
                      rw [Frontend.Slice.enumSliceKind?_enumKind hk] at hc
                      have hck : info.compatible = K := IntKind.eq_of_beq' (by simpa using hc)
                      rw [hck, styOf?_int hK] at hs; cases hs; rfl
                    | _ => simp [C.tyCompatIn] at hc
                  subst this
                  refine inRange_of_argFits hK ?_ hf
                  rintro rfl
                  have := hnb p (List.mem_cons_self ..)
                  cases vo <;> simp_all [Typed.qIsBool]
                · obtain ⟨k, k', x, hk, hu, hx, hr, hr'⟩ := hx
                  cases hx
                  rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩
                  · cases hk; exact hr'
                  · cases hk; exact hr
                · simp [C.charOrVoidPtr] at hx
              | _ => rfl
            · -- An enumerated parameter: the argument is of its compatible
              -- integer type, or of an enumerated type of the caller's
              -- table of that compatible type (`enumRel`), so in range.
              rw [hpi]
              have hEk := Frontend.Slice.enumSliceKind?_enumKind hE
              cases v with
              | int z =>
                show (match C.enumKind (L.enums u₂) e with
                  | some k => C.Val.int (C.convInt _ k z) | none => C.Val.int z) = _
                simp only [hEk]
                rw [hpi] at hc
                have ht : t = sty (.int K) := by
                  rcases abiTyRAt_cases hab₁ with hab₁ | ⟨fk, f, rfl, rfl, -⟩
                  · rcases hc with ⟨R, -, -, hc⟩ | ⟨-, ⟨_, _, _, hk, -⟩ | ⟨-, hx⟩⟩
                    · cases c with
                      | int k =>
                        simp only [C.tyCompatIn, C.Linked.enumRel, C.Linked.enumInt, hEk] at hc
                        have hck : K = k := IntKind.eq_of_beq' (by simpa using hc)
                        subst hck
                        have := hab₁.1
                        rw [styOf?_int hK] at this; cases this; rfl
                      | enum e₁ =>
                        obtain ⟨info, -, -, hk, hs⟩ := styOf?_enum_inv hab₁.1
                        have := Common.enumRel_kinds hc (Frontend.Slice.enumSliceKind?_enumKind hk) hEk
                        subst this
                        rw [styOf?_int hK] at hs; cases hs; rfl
                      | _ => simp [C.tyCompatIn] at hc
                    · rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
                    · simp [C.charOrVoidPtr] at hx
                  · rcases hc with ⟨R, -, -, hc⟩ | ⟨-, ⟨_, _, _, hk, -⟩ | ⟨hx, -⟩⟩
                    · simp [C.tyCompatIn] at hc
                    · rcases hk with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
                    · simp [C.charOrVoidPtr] at hx
                subst ht
                rw [convInt_id hK (inRange_of_argFits hK (enumSliceKind?_ne_bool hE) hf)]
              | _ => rfl
            · rw [hpi]; rfl

theorem toAbiList_lc {fl : Bool} {T : Target} {tb : Array Composite} {te : Array EnumInfo} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt te fl T) cs ts → ∀ {vs : List C.Val} {m m' : C.Mem} {as},
      Cfg.ToAbiList m (ts.zip vs) m' as → C.ToAbiList T tb te m (cs.zip vs) m' as
  | [], [], .nil, _, _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons _ _, [], _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons ht hts, _ :: _, _, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons (toAbiAt_lc ht h1) (toAbiList_lc hts h2)

theorem toAbiList_c {fl : Bool} {T : Target} {tb : Array Composite} {te : Array EnumInfo} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyRAt te fl T) cs ts → ∀ {vs : List C.Val} {m m' : C.Mem} {as},
      C.ToAbiList T tb te m (cs.zip vs) m' as → Cfg.ToAbiList m (ts.zip vs) m' as
  | [], [], .nil, _, _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons _ _, [], _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons ht hts, _ :: _, _, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons (toAbiAt_c ht h1) (toAbiList_c hts h2)

/-- The call's C result type lowers to its signature's, at the flag `fl`
(a floating one at `true`), and either flag `vol`. -/
theorem retTyR_of_sig {es : Array EnumInfo} {fl vo : Bool} {fty : FunType} {sig : Sig} (hft : Typed.funTypeOk es fty fl vo = true)
    (hsig : sigOf? es Target.x86_64_linux fty fl = some sig) : RetTyRAt es fl Target.x86_64_linux fty.ret sig.ret := by
  by_cases hv : fty.ret.ty = .void
  · exact .inl ⟨hv, sigOf?_voidTy hsig hv⟩
  have hr : (Slice.QualType.sliceAt? es vo fty.ret).isSome ∨ (Slice.QualType.flt? fty.ret).isSome ∨
      Slice.isVoidTy fty.ret = true := by
    cases fl with
    | false =>
      simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hft
      rcases hft.2 with h | h
      · exact .inl (sigTyOk_sliceAt h)
      · exact .inr (.inr h)
    | true =>
      simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hft
      rcases hft.2 with (h | h) | h
      · exact .inl (sigTyOk_sliceAt h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have hret : sig.ret = styOf? es Target.x86_64_linux fty.ret.ty fl := by
    show sig.ret = sigStyOf? es Target.x86_64_linux fty.ret.ty fl
    unfold sigOf? at hsig
    cases hm : fty.params.mapM (fun q => sigStyOf? es Target.x86_64_linux q.ty fl) with
    | none => rw [hm] at hsig; cases hsig
    | some ps =>
      rw [hm] at hsig
      simp only [Option.bind_eq_bind, Option.bind_some] at hsig
      cases hs : sigStyOf? es Target.x86_64_linux fty.ret.ty fl with
      | none => rw [hs] at hsig; cases hsig
      | some t => rw [hs] at hsig; cases hsig; rfl
  cases ht : styOf? es Target.x86_64_linux fty.ret.ty fl with
  | none =>
    rcases hr with hr | hr | hr
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hr
      have := (abiTyR_sliceAt hτ).1
      cases fl with
      | false => rw [ht] at this; cases this
      | true =>
        rw [styOf?_true (fun k hk => by rw [hk] at this; simp [styOf?] at this)] at ht
        rw [ht] at this; cases this
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.1 hr
      obtain ⟨hq, hk, -⟩ := Progress.flt?_inv hfk
      cases fl with
      | false =>
        exfalso
        simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hft
        rcases hft.2 with h | h
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (sigTyOk_sliceAt h); exact sliceAt_not_float hτ _ hq
        · exact hv (void_of_isVoidTy h)
      | true =>
        rw [hq] at ht
        rcases hk with rfl | rfl <;> simp [styOf?] at ht <;> cases ht
    · exact absurd (void_of_isVoidTy hr) hv
  | some t =>
    rw [ht] at hret
    exact .inr ⟨t, hret, ht, noAbiTy_of_styOfAt ht⟩

end VerifiedCC.Proof.Lower
