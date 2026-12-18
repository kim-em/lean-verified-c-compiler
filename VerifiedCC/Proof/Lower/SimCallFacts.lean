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
  parameters (`ArgsOK`) and fit their lowered types (`ArgFits`);
* `toAbiList_lc`, `toAbiList_c`: the arguments of an external call
  become the same ABI values in both;
* `retTyR_of_sig`: the call's C result type lowers to its signature's.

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

/-- A call node of a C state with the invariants has the typing facts of
`Typed`. -/
theorem call_typed {ps : List Program} [Profiles ps] {e₁ : C.RExpr} {c k a stk m fn cargs fty gen ty kids x e'}
    (hinv : Inv ps (.expr e₁ c k a stk m)) (hp : C.Plug e₁ (.op (.call fn cargs fty gen) ty kids) x e') :
    ∃ Y, Typed.argList Y cargs.toList fty.params = true ∧ Typed.funTypeOk fty = true := by
  obtain ⟨⟨P, -, htr, -⟩, -⟩ := hinv.typed
  obtain ⟨⟨c', l', hs⟩, -⟩ := tr_op (plug_TR hp htr).1
  refine ⟨actY P a, ?_⟩
  rcases hs with h | h | h
  · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
    exact ⟨h.1.2, h.1.1.1.1.2⟩
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h

/-- A definition of the units has the typing facts of `Typed.func`. -/
theorem typed_funDefIn {ps : List Program} [Profiles ps] (hT : ∀ P ∈ ps, Typed P) {u : Nat} {sym : String} {d : FunctionDecl}
    {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P, ps[u]? = some P ∧ Typed.func Target.x86_64_linux P d body = true := by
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
theorem entryVal_int {z : Int} (h : C.FitsSigned 32 z) :
    C.entryVal Target.x86_64_linux (.int .int) (.int .int) (.int z) = .int z := by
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
theorem entryVal_intK {k k' : IntKind} (hk : Slice.intKindOk k = true) {z : Int}
    (h : C.InRange Target.x86_64_linux k z) :
    C.entryVal Target.x86_64_linux (.int k') (.int k) (.int z) = .int z := by
  show C.Val.int (C.convInt _ k z) = _
  rw [convInt_id hk h]

/-- **The arguments of a call C can make** are their own values at the
callee's entry. -/
theorem entryIds_call {slotOf : String → Option SlotId} {decls : List SlotDecl} {exc : Bool} {L : C.Linked}
    {u₁ u₂ : Nat} {ccs : Array Composite} :
    ∀ {params : List Param} {cs : List CType} {ts : List Sty} {lps : List (SlotId × Sty)} {vs : List C.Val},
      Pw (AbiTyR Target.x86_64_linux) cs ts → Pw ArgFits ts vs →
      Pw (ParamOK Target.x86_64_linux ccs slotOf decls) params lps →
      C.ArgsOK Target.x86_64_linux (L.CompatTy u₁ u₂) exc false cs (params.map (·.incoming.ty)) vs →
      (∀ p ∈ params, (Slice.QualType.slice? p.var.type).isSome) →
      (∀ p ∈ params, Slice.QualType.slice? p.incoming = Slice.QualType.slice? p.var.type) →
      (∀ p ∈ params, Typed.qIsBool p.var.type = false) →
      Pw (EntryId Target.x86_64_linux) params vs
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
            rw [hp.2.1]
            obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (hps p (List.mem_cons_self ..))
            have hct := slice_ctype ((hsl p (List.mem_cons_self ..)).trans hτ)
            rcases ctype_slice hct with ⟨K, hK, hpi, rfl⟩ | ⟨q, τ', hpi, rfl⟩
            · rw [hpi]
              cases v with
              | int z =>
                apply entryVal_intK hK
                rw [hpi] at hc
                rcases hc with hc | ⟨-, hx | ⟨-, hx⟩⟩
                · -- `c` is the parameter's integer type.
                  obtain ⟨R, -, -, hc⟩ := hc
                  have hcint : c = .int K := by
                    cases c with
                    | int k =>
                      simp only [C.tyCompatIn] at hc
                      obtain rfl := IntKind.eq_of_beq' hc; rfl
                    | enum e => exact absurd hab₁.1 (by simp [styOf?])
                    | _ => simp [C.tyCompatIn] at hc
                  subst hcint
                  have : t = sty (.int K) := by
                    have := hab₁.1
                    rw [styOf?_int hK] at this; cases this; rfl
                  subst this
                  refine inRange_of_argFits hK ?_ hf
                  rintro rfl
                  have := hnb p (List.mem_cons_self ..)
                  simp [Typed.qIsBool, hτ] at this
                · obtain ⟨k, k', x, hk, hu, hx, hr, hr'⟩ := hx
                  cases hx
                  rcases hk with ⟨-, hk⟩ | ⟨-, hk⟩
                  · cases hk; exact hr'
                  · cases hk; exact hr
                · simp [C.charOrVoidPtr] at hx
              | _ => rfl
            · rw [hpi]; rfl

theorem toAbiList_lc {T : Target} {tb : Array Composite} {te : Array EnumInfo} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyR T) cs ts → ∀ {vs : List C.Val} {m m' : C.Mem} {as},
      Cfg.ToAbiList m (ts.zip vs) m' as → C.ToAbiList T tb te m (cs.zip vs) m' as
  | [], [], .nil, _, _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons _ _, [], _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons ht hts, _ :: _, _, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons (toAbi_lc ht h1) (toAbiList_lc hts h2)

theorem toAbiList_c {T : Target} {tb : Array Composite} {te : Array EnumInfo} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyR T) cs ts → ∀ {vs : List C.Val} {m m' : C.Mem} {as},
      C.ToAbiList T tb te m (cs.zip vs) m' as → Cfg.ToAbiList m (ts.zip vs) m' as
  | [], [], .nil, _, _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons _ _, [], _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons ht hts, _ :: _, _, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons (toAbi_c ht h1) (toAbiList_c hts h2)

/-- A slice type crosses the ABI boundary at its lowered type. -/
theorem abiTyR_slice {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? q = some τ) :
    AbiTyR Target.x86_64_linux q.ty (sty τ) := by
  refine ⟨styOf?_slice h, fun q' hq f hf => ?_, noAbiTy_of_styOf (styOf?_slice h)⟩
  have := slice_ctype h
  rw [hq] at this
  rcases ptr_slice this with ⟨c, qs', w', rfl, -⟩ | ⟨qs', w', rfl, -⟩ | ⟨σ, hσ, -⟩
  · simp [QualType.ty] at hf
  · simp [QualType.ty] at hf
  have := slice_ctype hσ
  rw [hf] at this
  simp [Slice.CType.slice?] at this

/-- The call's C result type lowers to its signature's. -/
theorem retTyR_of_sig {fty : FunType} {sig : Sig} (hft : Typed.funTypeOk fty = true)
    (hsig : sigOf? Target.x86_64_linux fty = some sig) : RetTyR Target.x86_64_linux fty.ret sig.ret := by
  obtain ⟨sig', h, hret⟩ := sigOf?_ok hft
  rw [hsig] at h; cases h
  have hr : (Slice.QualType.slice? fty.ret).isSome ∨ Slice.isVoidTy fty.ret = true := by
    simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hft; exact hft.2
  rcases hr with hr | hr
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hr
    exact .inr ⟨_, hret τ hτ, abiTyR_slice hτ⟩
  · exact .inl ⟨void_of_isVoidTy hr, sigOf?_voidTy hsig (void_of_isVoidTy hr)⟩

end VerifiedCC.Proof.Lower
