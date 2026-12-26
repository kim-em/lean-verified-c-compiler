/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CallCatchUp
import VerifiedCC.Proof.Lower.CallUniq
import VerifiedCC.Proof.Lower.MatchSeqEq

/-!
# The call-node search

`callSearch : CallSearchAt fl false`, and so `ExprFactsAt.call` for the
expression match at the flag (`exprMatch_call`). At a call instruction heading the operand
match's code:

* the match decomposes at its head (`MRAt.decomp`), which is the call node
  (`OwnAt.callHead`), C having unfolded and evaluated what it needs to
  reach it, in memory it leaves unchanged;
* C catches up on the call's code-less operands (`MCalleeAt.catchUp`,
  `MArgsAt.catchUp`) to the values of the lowered callee and arguments,
  or goes wrong; with conflicting accesses it goes wrong too;
* the caught-up expression is still a match (`MCtxAt`), so it has no hole
  and the call node is its only ready call node (`MRAt.good`);
* the arguments' lowered types are their types at the ABI boundary
  (`AbiTyRAt fl`, from `ArgsTy`: `ValOk`, and at `true` also `FltOk`,
  with `Typed.argList`), the operands' values are the lowered ones
  (`ValR`), an integer one in its lowered type's range (`ArgFits`, which
  constrains integer values only), and the
  call's destination has its lowered result type (`CallRes`);
* filling the call's hole with a value fitting the destination is
  replacing the call node by it (`plug_hole`); that value, in the
  destination temporary, matches the code after the call (`MCtxAt`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-! ### Values and types of the operands -/

theorem valsOf_done : ∀ {ks : List C.RExpr} {ws fps}, C.valsOf ks = some (ws, fps) → ∀ k ∈ ks, k.done.isSome
  | [], _, _, _ => by simp
  | .val _ _ :: ks, ws, fps, h => by
    simp only [C.valsOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨ws', fps'⟩, h', -⟩ := h
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · rfl
    · exact valsOf_done h' k hk
  | .src _ :: _, _, _, h | .loc _ _ :: _, _, _, h | .op _ _ _ :: _, _, _, h | .seqd _ _ _ _ :: _, _, _, h
  | .hole _ :: _, _, _, h => by simp [C.valsOf] at h

theorem evalList_of {G : Cfg.Ctx} {ρ : Cfg.Temps} :
    ∀ {vs : List AExpr} {ws : List C.Val}, Pw (fun (v : AExpr) w => ValR G ρ w (some v)) vs ws →
      Cfg.evalList instrSem G ρ vs = some ws
  | [], [], .nil => rfl
  | v :: vs, w :: ws, .cons h hs => by
    have ih := evalList_of hs
    have hv : instrSem.eval G ρ v.2 = some w := h.1
    unfold Cfg.evalList at ih ⊢
    simp only [List.mapM_cons, hv, ih]
    rfl

theorem argFits_of {G : Cfg.Ctx} {ρ : Cfg.Temps} :
    ∀ {vs : List AExpr} {ws : List C.Val}, Pw (fun (v : AExpr) w => ValR G ρ w (some v)) vs ws →
      Pw ArgFits (vs.map (·.1)) ws
  | [], [], .nil => .nil
  | ⟨t, e⟩ :: vs, w :: ws, .cons h hs => by
    refine .cons ?_ (argFits_of hs)
    have ht : TyOK t w := h.2
    cases t with
    | ptr | flt _ => cases w <;> trivial
    | int b s =>
      cases w with
      | int z => exact ht.fits
      | _ => trivial

/-- A slice type is not a function type. -/
theorem slice_not_fun {es : Array EnumInfo} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? es q = some τ) :
    ∀ f, q.ty ≠ .function f := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> simp [QualType.ty]

/-- `abiTyR_sliceAt` lifted through the floats flag `fl`, the slice
premise still at the flag `vol`. -/
theorem abiTyRAt_of_slice {es : Array EnumInfo} {fl vo : Bool} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    AbiTyRAt es fl Target.x86_64_linux q.ty (sty τ) := by
  have h0 := abiTyR_sliceAt h
  cases fl with
  | false => exact h0
  | true => exact ⟨by rw [styOf?_true (sliceAt_not_float h)]; exact h0.1, h0.2⟩

/-- A `float` or `double` of the floats slice (`flt?`) lowers at `true`
to its floating type at the ABI boundary. -/
theorem abiTyR_of_flt {es : Array EnumInfo} {q : QualType} {k : FloatKind} {t : Sty} (h : Slice.QualType.flt? q = some k)
    (ht : styOf? es Target.x86_64_linux q.ty true = some t) : AbiTyRAt es true Target.x86_64_linux q.ty t := by
  have hq := flt?_ty h
  refine ⟨ht, ?_⟩
  rw [hq] at ht ⊢
  cases k with
  | longDouble =>
    obtain ⟨t₀, qs, w⟩ := q
    simp only [QualType.ty] at hq; subst hq
    simp [Slice.QualType.flt?] at h
  | _ =>
    simp only [styOf?, Option.map_eq_some_iff] at ht
    obtain ⟨f, hf, -⟩ := ht
    simp [C.noAbiTy, C.abiFmt, hf]

theorem argList_abi_false {Y : Typed.Ctx} {vo : Bool} :
    ∀ {es : List Ast.Expr} {qs : List QualType} {vs : List AExpr}, Typed.argList Y es qs false false vo = true →
      ArgsTy Y.P.enums false es vs →
      Pw (AbiTyR Y.P.enums Target.x86_64_linux) (es.map (·.ty.ty)) (vs.map (·.1))
  | [], _, [], _, .nil => .nil
  | e :: es, q :: qs, v :: vs, h, .cons hv hs => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨-, he⟩, hq⟩, h⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
    have hτe : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ := by rw [← tyOf_eq]; exact he.trans hτ
    obtain ⟨v', hv', hvt⟩ := hv τ (sliceV_of_sliceAt hτe)
    cases hv'
    refine .cons ?_ (argList_abi_false h hs)
    show AbiTyR _ _ e.ty.ty v.1
    rw [hvt]
    exact abiTyR_sliceAt hτe
  | _ :: _, [], _, h, _ => by cases vo <;> simp [Typed.argList] at h

theorem argList_abi_true {Y : Typed.Ctx} {vo : Bool} :
    ∀ {es : List Ast.Expr} {qs : List QualType} {vs : List AExpr}, Typed.argList Y es qs true false vo = true →
      ArgsTy Y.P.enums true es vs → Pw (AbiTyRAt Y.P.enums true Target.x86_64_linux) (es.map (·.ty.ty)) (vs.map (·.1))
  | [], _, [], _, .nil => .nil
  | e :: es, q :: qs, v :: vs, h, .cons ⟨hv, hf⟩ hs => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨-, hsv⟩, hq⟩, h⟩ := h
    simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq] at hsv
    obtain ⟨hsl, hfl⟩ := hsv
    refine .cons ?_ (argList_abi_true h hs)
    rcases hq with hq | hq
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
      have hτe : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ := hsl.trans hτ
      obtain ⟨v', hv', hvt⟩ := hv τ (sliceV_of_sliceAt hτe)
      cases hv'
      show AbiTyRAt Y.P.enums true _ e.ty.ty v.1
      rw [hvt]
      exact abiTyRAt_of_slice hτe
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
      have hke : Slice.QualType.flt? e.ty = some k := by
        rw [hk] at hfl
        cases he : Slice.QualType.flt? e.ty with
        | none => rw [he] at hfl; simp at hfl
        | some k' => rw [he] at hfl; cases k <;> cases k' <;> first | rfl | simp at hfl <;> contradiction
      obtain ⟨v', hv', hvt⟩ := hf k hke
      cases hv'
      exact abiTyR_of_flt hke hvt
  | _ :: _, [], _, h, _ => by cases vo <;> simp [Typed.argList] at h

/-- **The arguments' lowered types are their types at the ABI boundary**,
at the flag `fl`. -/
theorem argList_abi {fl vo : Bool} {Y : Typed.Ctx} {es : List Ast.Expr} {qs : List QualType} {vs : List AExpr}
    (h : Typed.argList Y es qs fl false vo = true) (hv : ArgsTy Y.P.enums fl es vs) :
    Pw (AbiTyRAt Y.P.enums fl Target.x86_64_linux) (es.map (·.ty.ty)) (vs.map (·.1)) := by
  cases fl with
  | false => exact argList_abi_false h hv
  | true => exact argList_abi_true h hv

theorem call_argList {am mem : Bool} {fl vo : Bool} {Y : Typed.Ctx} {fn args fty gen ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.call fn args fty gen) ty c l)) :
    Typed.argList Y args.toList (Frontend.Slice.callType fty args).params fl false vo am = true := by
  cases fl with
  | false =>
    rcases h with h | h | h | h
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
      exact h.1.2
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h
  | true =>
    rcases h with h | h | h | h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ite_false, Typed.node', Bool.and_eq_true] at h
      exact h.1.2
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h

@[simp] theorem setDst_ctx (a : Lc.Act) (us : List Lc.Unit) (dst : Option ATemp) (v : C.Val) :
    (a.setDst dst v).ctx us = a.ctx us := by
  cases dst <;> rfl

/-! ### The search -/

section
variable {L : C.Linked} {E : C.EnvSpec} {a : C.Act} {c : C.ExprCont} {k : C.Cont} {stk : List C.Frame}
  {log : List C.Event}

theorem Wrongs.bad {e : C.RExpr} {m : C.Mem} (h : Wrongs L a e m) :
    SilentBad (C.openLTS L E) (.expr e c k a stk m, log) := by
  obtain ⟨K', r', m₁, hK', hs', hw'⟩ := h
  exact silentBad_of_redWrong hK' hs' hw'

end

/-- **The call-node search.** -/
-- atom: at `am := false` until A5-4b (the atomic decomposition, `MRAt.decomp`)
theorem callSearch {fl : Bool} : CallSearchAt fl false := by
  intro vo mem ps us _ hS E log dst f sig args K a' m' e c k a stk m P X n rest r n' tail hA hX hV hinv hmem hm hf hK
  have hAt := hA.atomR hS.lower
  rw [← hX] at hAt
  obtain ⟨hg, _, hP', ht⟩ := hinv.gr_exprT hm
  have hE := hAt.enums.symm.trans (CStep.enums_of_unit (L := srcL ps) hP')
  rcases MRAt.decomp hAt hE rfl hm (by simp) hg ht with hw | ⟨K₁, h, n₀, c₀, r₀, n₀', tail₀, hK₁, hs, hcode, -, ho, hgh, hth, hmc⟩ |
    ⟨_, _, _, _, _, _, _, -, -, hcode, -, ho, -⟩
  · exact .inl hw.bad
  rotate_left
  · cases ho; simp at hcode
  obtain ⟨fn, cargs, fty, gen, ty, kf, ks, callee, n₁, vs, n₂, sig', dst', rfl, hi, rfl, hcal, hargs, hsig, hres, hvo, hco⟩ :=
    OwnAt.callHead ho hcode.symm rfl
  simp only [Instr.call.injEq] at hi
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hcode
  subst hcode
  have hmid := isCtx_mid (.call fn cargs fty gen) ty [] ks
  obtain ⟨hn₀₁, -, hrf⟩ := MCalleeAt.bounds hcal
  have hn₁₂ := (MArgsAt.bounds hargs).1
  rcases MCalleeAt.catchUp hAt hE hcal (gr_kid hgh (by simp)) (tr_kid hth (by simp)) (m := m) with
    ⟨vp, fpf, hsf, hvp⟩ | hwf
  rotate_left
  · exact .inl ((((hwf.ctx hmid).ctx hK₁).pre hs).bad)
  rcases MArgsAt.catchUp hAt hE hargs rfl (fun k hk => gr_kid hgh (by simp [hk])) (fun k hk => tr_kid hth (by simp [hk]))
    (.call fn cargs fty gen) ty [.val vp fpf] (m := m) with hwa | ⟨ks', ws, fps, hsa, hvals, hpw, hmargs⟩
  · exact .inl (((((hwa.ctx hK₁).pre ((hsf.ctx hmid).ctx hK₁)).pre hs)).bad)
  -- The caught-up call node.
  let h' : C.RExpr := .op (.call fn cargs fty gen) ty (.val vp fpf :: ks')
  have hsall : RStar (srcL ps) a e m (K₁ h') m :=
    hs.trans (((hsf.ctx hmid).trans (by simpa using hsa)).ctx hK₁)
  have hmh : MRAt X.E (a'.ctx us) a'.temps m fl h' n₀
      [.instr (.call dst f { sig' with vaTys := vaTysOf fty cargs, va := vaCallOf fty } args)] r₀ n₀' := by
    have hcal' : MCalleeAt X.E (a'.ctx us) a'.temps m fl (.val vp fpf) n₀ [] f n₁ := .val hvp hrf hn₀₁
    have hargs' := hmargs a'.temps m (AgreeBelow.refl _)
    rcases hres with ⟨hret, rfl, rfl, rfl⟩ | ⟨t, hret, rfl, rfl, rfl⟩
    · simpa using MRAt.callVoid hcal' hargs' (.inl rfl) hsig hret hvo hco
    · simpa using MRAt.callVal hcal' hargs' (.inl rfl) hsig hret hvo hco
  have hme := hmc _ _ _ _ hmh (AgreeBelow.refl _)
  have hgood := (MRAt.good hme).1
  have hready : ReadyCall h' := ⟨fn, cargs, fty, gen, ty, _, rfl, fun k hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · rfl
    · exact valsOf_done hvals k hk⟩
  rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) hsall with hstar | hbad
  rotate_left
  · exact .inl hbad
  by_cases hcf : C.ExprConflict (K₁ h')
  · exact .inl (silentBad_of_star hstar (silentBad_of_conflict hcf))
  have hsrc : ∃ c l, SrcTAt _ ⟨fl, vo, false, false, false⟩ (.mk (.call fn cargs fty gen) ty c l) := (tr_op hth).1
  obtain ⟨cc, ll, hsrc⟩ := hsrc
  refine .inr ⟨K₁ h', m, fn, cargs, fty, gen, ty, .val vp fpf :: ks', vp, ws, fpf :: fps, X, hstar, hmem, hcf, hgood.1.2,
    fun x => ⟨_, hK₁ h' x⟩, by simp [C.valsOf, hvals], ?_, hvp, evalList_of hpw,
    (by rw [CStep.enums_of_unit (L := srcL ps) hP']; exact argList_abi (call_argList hsrc) (hE ▸ hvo)), argFits_of hpw,
    (by rw [hAt.enums]; exact hAt.T ▸ sigOf?_call hsig _ _), rfl, rfl, ?_, hco, ?_, hV, ?_⟩
  · intro fn' cargs' fty' gen' ty' kids' x e'' hp hd
    obtain ⟨h1, -⟩ := hgood.2 _ _ x _ _ (hK₁ h' x) hp hready ⟨_, _, _, _, _, _, rfl, hd⟩
    simp only [h', C.RExpr.op.injEq, ExprNode.call.injEq] at h1
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := h1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases hres with ⟨hret, rfl, -, -⟩ | ⟨t, hret, rfl, -, -⟩ <;> simp [DstTy, hret]
  · intro P' hP'
    rw [hA.prog] at hP'
    cases hP'
    exact hX
  · intro e' hp fp e'' v m'' hp2 hdok
    obtain ⟨e₀, hp2', hse⟩ := hp2.plug
    obtain ⟨rfl, hp3⟩ := plug_hole hgood.1.1 hp hp2'
    obtain ⟨-, rfl⟩ := hgood.2 _ _ _ _ _ hp3 (hK₁ h' _) hready hready
    refine .inl ⟨n, rest, r, n', tail, MRAt.seqEq ?_ hse, hK, by rw [setDst_ctx, setDst_fn]; exact hf⟩
    rw [setDst_ctx]
    rcases hres with ⟨hret, rfl, rfl, rfl⟩ | ⟨t, hret, rfl, rfl, rfl⟩
    · have hv : v = .void := DstOK.none hdok
      subst hv
      have := hmc a'.temps m'' (.val .void (C.Footprint.settleCall (fpf :: fps).flatten)) [] (.val (.inl rfl) .none (by omega)) (AgreeBelow.refl _)
      simpa [MRP, Lc.Act.setDst] using this
    · have hv : TyOK t v := DstOK.some hdok
      have := hmc (a'.temps.set ⟨t, ⟨n₂⟩⟩ v) m'' (.val v (C.Footprint.settleCall (fpf :: fps).flatten)) []
        (.val ⟨by simp [Expr.eval, Cfg.Temps.set], hv⟩ (.some (.temp (by omega))) (by omega))
        (AgreeBelow.set _ (by simp; omega) v)
      simpa [MRP, Lc.Act.setDst] using this

/-- **`ExprFactsAt.call` for the expression match at the flag.** -/
-- atom: at `am := false` until A5-4b (the atomic decomposition, `MRAt.decomp`)
theorem exprMatch_call {fl : Bool} {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E log i dst f sig args K a' stk' m' e c k a stk m}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr e c k a stk m)) :
    CallReadyAt ((srcL ps).enums a.unit) fl (exprMatchAt fl us) ps us E log dst f sig args K a' m' e c k a stk m ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt (.instr (.call dst f sig args)) K a' stk' m') :=
  exprMatch_call_of callSearch hS hms hinv

end VerifiedCC.Proof.Lower
