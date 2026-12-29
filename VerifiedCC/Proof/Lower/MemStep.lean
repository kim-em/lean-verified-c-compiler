/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MemDecomp
import VerifiedCC.Proof.Lower.MemNoEff
import VerifiedCC.Proof.Lower.ExprStepOf

/-!
# A step of the operands of a call returned in memory

While C evaluates the callee and the arguments of an unfolded call
returned in memory (`MemMRAt.op`), no `C.Red` rule fires at the call
node itself (`red_call_root`): C's reductions are inside its operands,
which stay of no effect (`rstar_callRoot`). A head of their
decomposition is then of no effect (`head_noEff`), so it is no combined
redex, no `__builtin_trap()` and no volatile access (`NoEffR.not_comb`,
`NoEffR.not_trap`, `NoEffR.not_volHead`); a builtin's step
(`RStarB`) is of none of them (`rstarB_callRoot`).

`memExpr_kidStep`: a step of the operands' code (`MSAt.memExpr` at
`MemMRAt.op`, before its `callMem`) is matched as `exprCode_step` matches
one of another full expression's operands, at a member's `ptrAdd`
(`ownL_step`) or at any other head (`own_headOK`), through
`kids_decomp`; the operands are typed and of `GR` (`InvAt.memOp`), and
the code left has no call (`codeStep_callFree`). It holds at any `mem`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.C VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress
open VerifiedCC.Sem VerifiedCC.C.Mem

/-- **No `C.Red` rule fires at a call node** whose operands are of no
effect (none is a pending store, for `pendLift`). -/
theorem red_call_root {X : C.Ctx} {fn args fty gen ty kids r' m m'} (hk : ∀ k ∈ kids, NoEffR k)
    (h : C.Red X (.op (.call fn args fty gen) ty kids) m r' m') : False := by
  cases h with
  | pendLift _ hi => cases hk _ (List.mem_of_getElem? hi)
  | vmStride hl => simp [vmStride] at hl
  | defer hl => simp [storeLhs] at hl
  | compoundRead hl => simp [compoundLhs] at hl
  | compoundHeld hl => simp [compoundLhs] at hl
  | compoundDrop hl => simp [compoundLhs] at hl

/-- A redex plugged in a node whose operands are of no effect: the node
itself, or a redex of no effect inside an operand, whose replacement by
one of no effect leaves the node's operands of no effect. -/
theorem plug_op_noEff {n ty kids r r' x'} (hk : ∀ k ∈ kids, NoEffR k) (hp : C.Plug (.op n ty kids) r r' x') :
    (r = .op n ty kids ∧ x' = r') ∨
      (NoEffR r ∧ (NoEffR r' → ∃ kids', x' = .op n ty kids' ∧ ∀ k ∈ kids', NoEffR k)) := by
  cases hp with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i k _ _ k' hi hp =>
    obtain ⟨h₁, h₂⟩ := (hk k (List.mem_of_getElem? hi)).plug hp
    refine .inr ⟨h₁, fun h => ⟨_, rfl, fun k₂ hk₂ => ?_⟩⟩
    rcases List.mem_or_eq_of_mem_set hk₂ with hk₂ | rfl
    · exact hk k₂ hk₂
    · exact h₂ h

/-- **C's reductions under a call node** whose operands are of no effect
stay in its operands, which stay of no effect. -/
theorem rstar_callRoot {L : C.Linked} {a : C.Act} {fn args fty gen ty kids x m m'} (hk : ∀ k ∈ kids, NoEffR k)
    (h : RStar L a (.op (.call fn args fty gen) ty kids) m x m') :
    ∃ kids', x = .op (.call fn args fty gen) ty kids' ∧ ∀ k ∈ kids', NoEffR k := by
  generalize he : C.RExpr.op (.call fn args fty gen) ty kids = e at h
  induction h generalizing kids with
  | refl => exact ⟨kids, he.symm, hk⟩
  | step h₁ _ ih =>
    subst he
    obtain ⟨r, r', hp, -, hr⟩ := h₁
    rcases plug_op_noEff hk hp with ⟨rfl, -⟩ | ⟨h₁, h₂⟩
    · exact (red_call_root hk hr).elim
    · obtain ⟨kids', rfl, hk'⟩ := h₂ (h₁.red hr)
      exact ih hk' rfl

/-- **The head of a decomposition under a call node** whose operands are
of no effect is the node, or of no effect. -/
theorem head_noEff {L : C.Linked} {a : C.Act} {K : C.RExpr → C.RExpr} {fn args fty gen ty kids h m m'}
    (hK : IsCtx K) (hk : ∀ k ∈ kids, NoEffR k) (hs : RStar L a (.op (.call fn args fty gen) ty kids) m (K h) m') :
    (∃ kids', h = .op (.call fn args fty gen) ty kids') ∨ NoEffR h := by
  obtain ⟨kids', he, hk'⟩ := rstar_callRoot hk hs
  have hp := hK h h
  rw [he] at hp
  rcases plug_op_noEff hk' hp with ⟨rfl, -⟩ | ⟨h₁, -⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr h₁

/-- A redex a builtin's value fills in an expression of no effect is of
no effect. -/
theorem NoEffR.plugRet {x r r' x' : C.RExpr} (hp : C.PlugRet x r r' x') (hx : NoEffR x) : NoEffR r := by
  induction hp with
  | here => exact hx
  | kid hk _ ih => cases hx with | op _ hks => exact ih (hks _ (List.mem_of_getElem? hk))
  | seqd _ ih => cases hx with | seqd _ he => exact ih he
  | pend _ _ => cases hx

theorem NoEffR.not_builtin {r : C.RExpr} (hr : NoEffR r) : r.isBuiltin = false := by
  cases hr with
  | @op n _ _ hnd _ => cases n <;> simp_all [C.RExpr.isBuiltin, NodeNE, Frontend.Slice.ExprNode.noEffect]
  | _ => rfl

/-- `rstar_callRoot`, with perhaps one more step of any redex
(`RStarB`). -/
theorem rstarB_callRoot {L : C.Linked} {a : C.Act} {fn args fty gen ty kids x m m'} (hk : ∀ k ∈ kids, NoEffR k)
    (h : RStarB L a (.op (.call fn args fty gen) ty kids) m x m') :
    ∃ kids', x = .op (.call fn args fty gen) ty kids' ∧ ∀ k ∈ kids', NoEffR k := by
  obtain ⟨x₁, m₁, hs, ⟨rfl, rfl⟩ | ⟨r, r', hp, hr⟩⟩ := h
  · exact rstar_callRoot hk hs
  obtain ⟨kids₁, rfl, hk₁⟩ := rstar_callRoot hk hs
  unfold C.PlugRed at hp
  split at hp
  · rename_i hb
    cases hp with
    | here => simp [C.RExpr.isBuiltin] at hb
    | kid hi hp' =>
      have := ((hk₁ _ (List.mem_of_getElem? hi)).plugRet hp').not_builtin
      rw [this] at hb; cases hb
  · rcases plug_op_noEff hk₁ hp with ⟨rfl, -⟩ | ⟨h₁, h₂⟩
    · exact (red_call_root hk₁ hr).elim
    · exact h₂ (h₁.red hr)

mutual
theorem NoEffR.seqEq : ∀ {e e' : C.RExpr}, SeqEq e e' → NoEffR e → NoEffR e'
  | _, _, .src, h | _, _, .val, h | _, _, .loc, h | _, _, .hole, h => h
  | _, _, .op hs, .op hnd hks => .op hnd (NoEffR.seqEqL hs hks)
  | _, _, .seqd hs, .seqd hnd he => .seqd hnd (NoEffR.seqEq hs he)
  | _, _, .pend _, h => by cases h

theorem NoEffR.seqEqL : ∀ {ks ks' : List C.RExpr}, SeqEqL ks ks' → (∀ k ∈ ks, NoEffR k) → ∀ k ∈ ks', NoEffR k
  | _, _, .nil, _ => by simp
  | _, _, .cons h hs, hks => by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact NoEffR.seqEq h (hks _ List.mem_cons_self)
    · exact NoEffR.seqEqL hs (fun k hk => hks k (List.mem_cons_of_mem _ hk)) k hk
end

/-- The match of a call returned in memory is up to `SeqEq`. -/
theorem MemMRAt.seqEq {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {e e' n code n'}
    (h : MemMRAt X G ρ m fl e n code n') (hs : SeqEq e e') : MemMRAt X G ρ m fl e' n code n' := by
  cases h with
  | src h₁ h₂ h₃ => cases hs; exact .src h₁ h₂ h₃
  | done h₁ => cases hs; exact .done h₁
  | op hcal hargs hq h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ hcf hne hdir =>
    cases hs with
    | op hs =>
      cases hs with
      | cons hf hks =>
        exact .op (hcal.seqEq hf) (hargs.seqEq hks) (orSrc_seqEqL hq hks) h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ hcf
          (NoEffR.seqEqL (.cons hf hks) hne) hdir

/-- **A typed head of a decomposition under a call returned in memory** is
of no effect: the call node itself is refused by `TRAt`
(`trAt_call_notComp`). -/
theorem head_noEff_mem {L : C.Linked} {a : C.Act} {K : C.RExpr → C.RExpr} {fn args fty gen ty kids h m m'}
    {Y : Typed.Ctx} {fl vo am mem : Bool} {T cs es}
    (hK : IsCtx K) (hk : ∀ k ∈ kids, NoEffR k) (hs : RStar L a (.op (.call fn args fty gen) ty kids) m (K h) m')
    (hrm : C.retInMem T cs es fty.ret.ty = true) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ h) : NoEffR h := by
  rcases head_noEff hK hk hs with ⟨kids', rfl⟩ | hn
  · obtain ⟨c, hc⟩ := C.comp_of_retInMem hrm
    exact (trAt_call_notComp ht (C.Plug.here (r' := .val .undef [])) c hc).elim
  · exact hn

theorem NoEffR.not_comb {h : C.RExpr} (hn : NoEffR h) : ¬CombinedHead h := by
  cases hn with
  | @op n _ _ hnd _ => cases n <;> simp_all [CombinedHead, NodeNE, Frontend.Slice.ExprNode.noEffect]
  | _ => simp [CombinedHead]

theorem NoEffR.not_trap {ty nm fe} (hn : NoEffR (.op (.builtin .trap ⟨[]⟩ nm fe) ty [])) : False := by
  cases hn with
  | op hnd _ => simp [NodeNE, Frontend.Slice.ExprNode.noEffect] at hnd

theorem NoEffR.not_volHead {h : C.RExpr} {c : List St} (hn : NoEffR h) : ¬VolHead h c := by
  rintro ⟨i, -, -, ⟨e, cf, fe, rp, ty, kid, rfl, hv, -⟩ | ⟨lv, rv, ty, kl, kr, rfl, -⟩⟩
  · cases hn with
    | op hnd _ => simp [NodeNE, Frontend.Slice.ExprNode.noEffect, hv] at hnd
  · cases hn with
    | op hnd _ => simp [NodeNE, Frontend.Slice.ExprNode.noEffect] at hnd

/-- No atomic operation is of no effect (`ExprNode.noEffect` admits none). -/
theorem NoEffR.not_atomHead {h : C.RExpr} (hn : NoEffR h) : ¬AtomHead h := by
  intro ha
  cases hn with
  | @op n ty kids hnd _ => cases n <;> simp_all [AtomHead, NodeNE, Frontend.Slice.ExprNode.noEffect]
  | _ => simp [AtomHead] at ha

theorem callFree_flatS : ∀ {s : St}, St.callFree s = true → CallFree (flatS s)
  | .skip, _ => .nil
  | .seq a b, h => by
    simp only [St.callFree, Bool.and_eq_true] at h
    exact (callFree_flatS h.1).append (callFree_flatS h.2)
  | .instr _, h | .callMem .., h | .endFull, h | .exit _, h | .ret _, h | .trap, h | .dynAlloc .., h
  | .dynFree _, h | .alloca .., h | .goto .., h | .ite .., h | .block _, h | .loop _, h | .scope .., h
  | .dynExit .., h | .label .., h | .case .., h | .dflt .., h | .switch .., h => CallFree.cons h .nil

/-- **A step of code with no call** leaves code with no call. -/
theorem codeStep_callFree {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {s s' : St} (h : CodeStep G ρ m s ρ' m' s')
    (hs : St.callFree s = true) : CallFree (flatS s') := by
  cases h with
  | instr => exact .nil
  | @ite _ _ _ s₁ s₂ _ b =>
    simp only [St.callFree, Bool.and_eq_true] at hs
    cases b
    · exact callFree_flatS hs.2
    · exact callFree_flatS hs.1

/-- **The operands of a call returned in memory** in mid-evaluation are
typed (`MemRAt.callOp`; the node itself is refused by `TRAt`, and is no
stage of a statement expression) and of `GR`, at any `mem`, and the call is
of `Typed.memCallOk`. -/
theorem InvAt.memOp {fl vo am mem : Bool} {ps : List Program} [Profiles ps] {W : MemCtx} {fn args fty gen ty kids c k a stk m}
    {T cs es} (hrm : C.retInMem T cs es fty.ret.ty = true)
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (W.plug (.op (.call fn args fty gen) ty kids)) c k a stk m)) :
    ∃ P, ps[a.unit]? = some P ∧ (∀ x ∈ kids, TRAt (actY P a) ⟨fl, vo, false, am, true⟩ x) ∧ (∀ x ∈ kids, GR (srcL ps) a x) ∧
      Typed.memCallOk (actY P a) fn args fty ty fl vo am false = true := by
  obtain ⟨q, hq⟩ := C.comp_of_retInMem hrm
  have hnt : ∀ {Y : Typed.Ctx} {vl}, ¬TRAt Y ⟨fl, vo, vl, am, mem⟩ (W.plug (.op (.call fn args fty gen) ty kids)) := fun ht =>
    trAt_call_notComp ht (W.plug_of (C.Plug.here (r' := .val .undef []))) q hq
  have hnt' : ∀ {Y : Typed.Ctx} {vl}, ¬TRAt Y ⟨fl, vo, vl, am, true⟩ (.op (.call fn args fty gen) ty kids) := fun ht =>
    trAt_call_notComp ht (C.Plug.here (r' := .val .undef [])) q hq
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  have hgr : GR (srcL ps) a (W.plug (.op (.call fn args fty gen) ty kids)) := by
    rcases hg with hg | ⟨_, E, body, hp, _⟩
    · exact hg
    · cases W <;> cases hp
  have hgr' : GR (srcL ps) a (.op (.call fn args fty gen) ty kids) := by
    cases W with
    | top => exact hgr
    | assignR => exact gr_kid hgr (by simp)
  have hse : ¬SETAt ps ⟨fl, vo, false, am, mem⟩ (W.plug (.op (.call fn args fty gen) ty kids)) c k a := by
    rintro ⟨-, _, -, -, ⟨E, body, hp, -⟩ | hp⟩ <;> cases W <;> cases hp
  have hty := hinv.typed.1
  cases mem with
  | false =>
    rcases hty with ⟨_, _, ht, _⟩ | h
    · exact (hnt ht).elim
    · exact (hse h).elim
  | true =>
    rcases hty with ⟨_, _, ht, _⟩ | h | ⟨-, P, hP, -, hmr⟩
    · exact (hnt ht).elim
    · exact (hse h).elim
    · have hc : MemRAt (actY P a) fl vo am (.op (.call fn args fty gen) ty kids) := by
        cases W with
        | top => exact hmr
        | assignR =>
          cases hmr with
          | assignOp _ _ _ _ _ hkc => exact hkc
          | tr ht _ => exact (hnt ht).elim
      cases hc with
      | callOp hok hk => exact ⟨P, hP, hk, fun x hx => gr_kid hgr' hx, hok⟩
      | tr ht _ => exact (hnt' ht).elim

mutual
theorem SeqEq.symm' : ∀ {e e' : C.RExpr}, SeqEq e e' → SeqEq e' e
  | _, _, .src => .src
  | _, _, .val => .val
  | _, _, .loc => .loc
  | _, _, .hole => .hole
  | _, _, .op hs => .op (SeqEqL.symm' hs)
  | _, _, .seqd hs => .seqd (SeqEq.symm' hs)
  | _, _, .pend hs => .pend (SeqEq.symm' hs)

theorem SeqEqL.symm' : ∀ {ks ks' : List C.RExpr}, SeqEqL ks ks' → SeqEqL ks' ks
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (SeqEq.symm' h) (SeqEqL.symm' hs)
end

section
variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

/-- **A step of the code of the operands of a call returned in memory**
(`MemMRAt.op`, before its `callMem`): as for an operand of another full
expression (`exprCode_step`), at a member's `ptrAdd` (`ownL_step`) or at
any other head (`own_headOK`), lifted through the decomposition of the
operands (`kids_decomp`). The heads are of no effect (`head_noEff_mem`):
no combined redex, no `__builtin_trap()` and no volatile access. C
reaches the match of the call with the rest of the code, or goes wrong. -/
theorem memExpr_kidStep {vo am mem : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' fn args fty gen ty kids c k bs a stk m l t' P}
    {X : SCtx} {n code n' L B} {W : MemCtx} {post : List St}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hm : MemMRAt X.E (a'.ctx us) a'.temps m fl (.op (.call fn args fty gen) ty kids) n code n')
    (hW : MemCtxAt X.E (a'.ctx us) a'.temps W n n' post) (hpe : post = [] ∨ bs = [])
    (hc : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hcode : cfg S K = (code ++ post ++ .endFull :: L, B)) (hme : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (W.plug (.op (.call fn args fty gen) ty kids)) c (k.addBases bs) a stk m))
    (hnc : NotCall S) (hns : NoStutter S K) (hres : ActRes a'.fn S K)
    (hcm : ∀ d f sg sz al vs, code ≠ [.callMem d f sg sz al vs])
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (W.plug (.op (.call fn args fty gen) ty kids)) c (k.addBases bs) a stk m, log) l t' := by
  have hAt := hA.atomR hS.lower
  rw [← hX] at hAt
  have hmi : C.MInv m := hinv.sinv.1.1
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hX]; rfl
  have hcf := hm.callFree
  cases hm with
  | @op _ _ _ _ _ kf ks _ cc callee n₁ ca vs n₂ sig sz al hcal hargs hq hrm hna hnf hva hsig hsz hal hat hco hcf₀ hkne hdir =>
  have hne₀ : cc ++ ca ≠ [] := by
    intro h; rw [h] at hcm; exact hcm _ _ _ _ _ _ rfl
  obtain ⟨P', hP', hty, hgr, -⟩ := hinv.memOp hrm
  rw [hA.prog] at hP'; cases hP'
  have hdec := kids_decomp hAt hE hcal hargs hq hne₀ (rest := [.callMem ⟨n₂⟩ callee sig sz al vs])
    (Q := fun ρ' m' e c => CallFree c → (∀ kids, e = .op (.call fn args fty gen) ty kids → ∀ x ∈ kids, NoEffR x) →
      MemMRAt X.E (a'.ctx us) ρ' m' fl e n c (n₂ + 1))
    (fun ρ' m' kf' ks' cc' ca' hcal' hargs' hq' hcf' hne' =>
      .op hcal' hargs' hq' hrm hna hnf hva hsig hsz hal hat hco (by simpa using hcf'.left) (hne' _ rfl) hdir) hgr hty
  have hcode₁ : (cfg S K).1 = (cc ++ ca ++ [.callMem ⟨n₂⟩ callee sig sz al vs]) ++ (post ++ .endFull :: L) := by
    rw [hcode]; simp
  have hcf₁ : CallFree (cc ++ ca ++ [.callMem ⟨n₂⟩ callee sig sz al vs]) := hcf
  -- The new state, from the match of the call after the step.
  have hfin : ∀ {s' : St} {ρ' : Cfg.Temps} {mC' mL' : C.Mem} {y : C.RExpr} {c' : List St},
      Lc.Step us E log (.stmt S K a' stk' m') none (.stmt s' K { a' with temps := ρ' } stk' mL') →
      (kflat K).1 = c' ++ (post ++ .endFull :: L) →
      MemMRAt X.E (a'.ctx us) ρ' mC' fl y n (flatS s' ++ c') (n₂ + 1) → AgreeBelow n a'.temps ρ' →
      (∃ kids', y = .op (.call fn args fty gen) ty kids') → MemEq mC' mL' → meas s' K < meas S K →
      MSAt EM ps us fl (meas s' K) (.stmt s' K { a' with temps := ρ' } stk' mL') (.expr (W.plug y) c (k.addBases bs) a stk mC') := by
    intro s' ρ' mC' mL' y c' hst' hK₁ hmy hag hy hmem' _
    obtain ⟨kids', rfl⟩ := hy
    refine .memExpr (hA.temps ρ' fun _ hp => lcStep_resTemp_stk hst' (hA.resW hres hp).1) htm hX hV hmy
      (hW.agree (Nat.le_refl _) hag) hpe ?_ hk
      ?_ hmem' (Nat.le_refl _) hstk hdc
    · rcases hc with ⟨h₁, h₂⟩ | h
      · exact .inl ⟨h₁, h₂, fun _ _ h => by cases h⟩
      · exact .inr h
    · simp only [cfg, hK₁, List.append_assoc]
      rw [show (kflat K).2 = B from congrArg Prod.snd hcode]
  rcases hdec with hw | ⟨Kx, h, n₀, c₀, r₀, n₀', tail₀, hK, hrs, hc₀, hlo, ho, hgh, hth, hmc⟩ |
    ⟨Kx, h, n₀, c₀, p₀, n₀', tail₀, hK, hrs, hc₀, hlo, ho, hgh, hth, hmc⟩
  · exact .inl (hw.ctx W.isCtx).bad
  rotate_left
  · -- A member's `ptrAdd` (`ownL_step`).
    have hcs : (srcL ps).comps a.unit = X.E.P.composites := by
      rw [CStep.comps_of_unit hA.prog, hX]; rfl
    obtain ⟨s, rfl, hwr, hsh, -, hok₁, hok₂⟩ := ownL_step hAt hE hmi hcs ho hgh hth
    rw [hc₀] at hcode₁ hcf₁
    obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode₁) hns
    obtain ⟨rfl, hstep | ⟨hstuck, -⟩⟩ := lcStep_code hsh hnc hst
    rotate_left
    · exact .inl ((((hok₂ (codeStuck_memEq hme hstuck)).ctx hK).pre hrs).ctx W.isCtx).bad
    obtain ⟨ρ', mL', s', hcs', rfl⟩ := hstep
    obtain ⟨mC', hcs'', hmem'⟩ := codeStep_memEq hme hcs'
    rcases hok₁ ρ' mC' s' hcs'' with hw | ⟨h', hrs', hml'⟩
    · exact .inl (((hw.ctx hK).pre hrs).ctx W.isCtx).bad
    have hag := codeStep_agree hcs'' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
    have hme' := hmc ρ' mC' h' (flatS s' ++ []) (by simpa using hml') hag
    have hrs₂ := hrs.trans (hrs'.ctx hK)
    obtain ⟨kids', hy, hkn⟩ := rstar_callRoot hkne hrs₂
    have hcfs : CallFree (flatS s' ++ [] ++ tail₀) := by
      simpa using (codeStep_callFree hcs'' hcf₁.head).append hcf₁.tail
    have hmy := hme' hcfs (fun _ h => by rw [hy] at h; cases h; exact hkn)
    rcases RStar.star (E := E) (c := c) (k := k.addBases bs) (stk := stk) (log := log) (hrs₂.ctx W.isCtx) with hstar | hbad
    rotate_left
    · exact .inl hbad
    have hlt := codeStep_meas hcs'' K
    refine .inr ⟨meas s' K, _, .inr ⟨hstar, by omega⟩, .inl (hfin (c' := tail₀) hst (by simpa using hK₁) (by simpa using hmy) (fun x hx => hag x (by omega)) ⟨_, hy⟩ hmem' hlt)⟩
  have hnh := head_noEff_mem hK hkne hrs hrm hth
  rcases ho.headOf with hho | ⟨ty', nm, fe, rfl, rfl⟩ | hvh | ⟨hat, -⟩
  rotate_left
  · exact hnh.not_trap.elim
  · exact (hnh.not_volHead hvh).elim
  · exact (hnh.not_atomHead hat).elim
  obtain ⟨s, rest, rfl, hsh⟩ := hho.cons
  rw [hc₀] at hcode₁ hcf₁
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode₁) hns
  have henv : NodeEnv X.E (a'.ctx us) (srcL ps) a h m :=
    ⟨hAt, rfl, hmi, hinv.pos m rfl, by rw [CStep.comps_of_unit hA.prog, hX]; rfl,
      by rw [CStep.enums_of_unit hA.prog, hX]; rfl, (((hinv.volAcc hS.novol).ctx W.isCtx).star hrs).ctx hK, hinv.expAddr m rfl,
      hS.novol.volParam hinv.acts.1⟩
  have hok := own_headOK (stepPartsAt fl) henv hE hgh hth ho hnh.not_comb (by rintro rfl; exact hsh)
    (fun i hi => by subst hi; exact hsh.1) hnh.not_atomHead
  obtain ⟨-, hwr, -⟩ := MRAt.bounds ho.toMR
  obtain ⟨rfl, hstep | ⟨hstuck, -⟩⟩ := lcStep_code hsh hnc hst
  rotate_left
  · exact .inl ((((hok.2 (codeStuck_memEq hme hstuck)).ctx hK).pre hrs).ctx W.isCtx).bad
  obtain ⟨ρ', mL', s', hcs', rfl⟩ := hstep
  obtain ⟨mC', hcs'', hmem'⟩ := codeStep_memEq hme hcs'
  rcases hok.1 ρ' mC' s' hcs'' with hw | ⟨h', hrs', hmr'⟩
  · exact .inl (((hw.ctx hK).pre hrs).ctx W.isCtx).bad
  have hag := codeStep_agree hcs'' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
  obtain ⟨e', hrs'', hse⟩ := hrs'.ctx hK
  have hrs₂ := hrs''.pre hrs
  obtain ⟨kids', hy, hkn⟩ := rstarB_callRoot hkne hrs₂
  have hcfs : CallFree (flatS s' ++ rest ++ tail₀) := by
    have := hcf₁.tail
    simpa using (codeStep_callFree hcs'' hcf₁.head).append this
  have hmy := hmc ρ' mC' h' (flatS s' ++ rest) hmr' hag hcfs (fun kk h => by
    rw [h, hy] at hse
    obtain ⟨_, he, hks⟩ := seqEq_opL hse
    cases he
    exact NoEffR.seqEqL (SeqEqL.symm' hks) hkn)
  obtain ⟨yW, hryW, hsyW⟩ := hrs₂.ctx W.isCtx
  obtain ⟨y', rfl, hsy'⟩ := W.seqEq hsyW
  have hy' : ∃ kids'', y' = .op (.call fn args fty gen) ty kids'' := by
    rw [hy] at hsy'; obtain ⟨ks', h, -⟩ := seqEq_opL hsy'; exact ⟨ks', h⟩
  rcases RStarB.star (E := E) (c := c) (k := k.addBases bs) (stk := stk) (log := log) hryW with hstar | hbad
  rotate_left
  · exact .inl hbad
  have hlt := codeStep_meas hcs'' K
  refine .inr ⟨meas s' K, _, .inr ⟨hstar, by omega⟩, .inl (hfin (c' := rest ++ tail₀) hst (by simpa using hK₁)
    (by simpa using (hmy.seqEq hse).seqEq hsy') (fun x hx => hag x (by omega)) hy' hmem' hlt)⟩

end

/-- The arguments of a call `Typed.memCallOk` admits are typed, of slice
or floating types (`lowArgs_argsTy`'s premise). -/
theorem memCallOk_argsT {Y : Typed.Ctx} {fl vo am : Bool} {fn : Ast.Expr} {args fty ty}
    (h : Typed.memCallOk Y fn args fty ty fl vo am false = true) :
    ∀ e ∈ args.toList, Typed.expr Y e fl false vo am = true ∧
      ((∃ τ, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some τ) ∨ ∃ k, e.ty.ty = .float k) := by
  simp only [Typed.memCallOk, Bool.and_eq_true] at h
  exact fun e he => ⟨argList_typed h.1.2 e he, argList_valTy h.1.2 e he⟩

/-- **A call returned in memory not yet unfolded** is of `Typed.memCallOk`
(`MemRAt.callSrc`; `Typed.expr` refuses it, `srcT_call_notComp`, and it is
no statement expression), at any `mem`. -/
theorem InvAt.memSrc {fl vo am mem : Bool} {ps : List Program} [Profiles ps] {W : MemCtx} {fn args fty gen ty c₀ l c k a stk m}
    {T cs es} (hrm : C.retInMem T cs es fty.ret.ty = true)
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (W.plug (.src (.mk (.call fn args fty gen) ty c₀ l))) c k a stk m)) :
    ∃ P, ps[a.unit]? = some P ∧ Typed.memCallOk (actY P a) fn args fty ty fl vo am false = true := by
  obtain ⟨q, hq⟩ := C.comp_of_retInMem hrm
  have hnt₀ : ∀ {Y : Typed.Ctx}, ¬TRAt Y ⟨fl, vo, false, am, mem⟩ (.src (.mk (.call fn args fty gen) ty c₀ l)) := fun ht => by
    cases ht with
    | src h => exact srcT_call_notComp h q hq
  have hnt : ∀ {Y : Typed.Ctx}, ¬TRAt Y ⟨fl, vo, false, am, mem⟩ (W.plug (.src (.mk (.call fn args fty gen) ty c₀ l))) := fun ht => by
    cases W with
    | top =>
      cases ht with
      | src h => exact srcT_call_notComp h q hq
    | assignR => exact hnt₀ (trAt_redex (MemCtx.plug_of _ (C.Plug.here (r' := .val .undef []))) ht)
  have hse : ¬SETAt ps ⟨fl, vo, false, am, mem⟩ (W.plug (.src (.mk (.call fn args fty gen) ty c₀ l))) c k a := by
    rintro ⟨-, _, -, -, ⟨E, body, hpre, hve, -⟩ | hpost⟩
    · cases W with
      | top =>
        cases hpre
        rcases view_shape hve with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ <;> cases h
      | assignR => cases hpre
    · cases W <;> cases hpost
  have hty := hinv.typed.1
  cases mem with
  | false =>
    rcases hty with ⟨_, _, ht, _⟩ | h
    · exact (hnt ht).elim
    · exact (hse h).elim
  | true =>
    rcases hty with ⟨_, _, ht, _⟩ | h | ⟨-, P, hP, -, hmr⟩
    · exact (hnt ht).elim
    · exact (hse h).elim
    · cases W with
      | top =>
        cases hmr with
        | callSrc h => exact ⟨P, hP, h⟩
        | tr _ hn => exact (hn _ rfl).elim
      | assignR =>
        cases hmr with
        | assignOp _ _ _ _ _ hkc =>
          cases hkc with
          | callSrc h => exact ⟨P, hP, h⟩
          | tr _ hn => exact (hn _ rfl).elim
        | tr ht _ => exact (hnt ht).elim

/-- **The unfolding of a call returned in memory** (`C.Red.unfold`): the
match of its source (`MemMRAt.src`) gives that of its unfolded node, with
its operands in source form, for the same code (`MemMRAt.op`), given the
typing of the call (`Typed.memCallOk`, for `ArgsTy`). -/
theorem MemMRAt.unfold {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl vo am : Bool} {Y : Typed.Ctx}
    {fn args fty gen ty c₀ l n code n'} (hT : X.T = Target.x86_64_linux) (hE : X.P.enums = Y.P.enums)
    (hm : MemMRAt X G ρ m fl (.src (.mk (.call fn args fty gen) ty c₀ l)) n code n')
    (hty : Typed.memCallOk Y fn args fty ty fl vo am false = true) :
    MemMRAt X G ρ m fl (.op (.call fn args fty gen) ty ((fn :: args.toList).map .src)) n code n' := by
  cases hm with
  | src hmc hcf hrm =>
    cases hmc with
    | mk hna hnf hcal hargs hva hsig hsz hal hdir =>
      exact .op (.src hcal) (LowArgs.toM hargs) (.inr (all_src _)) hrm hna hnf hva hsig hsz hal
        (lowArgs_argsTy hT hE hargs (memCallOk_argsT hty)) (calleeOf_of hcal) hcf.left
        (NoEffR.srcMap (es := fn :: args.toList) fun e he => by
          rcases List.mem_cons.mp he with rfl | he
          · exact hnf
          · exact hna e he) hdir

/-- C before the match: a silent execution of C prefixed to a `ReachAt`. -/
theorem ReachAt.pre {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool} {E : C.EnvSpec}
    {i : Nat} {s s₁ : C.State × List C.Event} {l t'} (h : Star (C.openLTS (srcL ps) E) s [] s₁)
    (hr : ReachAt fl EM ps us E i s₁ l t') : ReachAt fl EM ps us E i s l t' := by
  rcases hr with hb | ⟨i', s', hp | ⟨hs, hi⟩, hm⟩
  · exact .inl (silentBad_of_star h hb)
  · exact .inr ⟨i', s', .inl (by simpa using h.trans_plus hp), hm⟩
  · exact .inr ⟨i', s', .inr ⟨by simpa using h.trans hs, hi⟩, hm⟩

/-! ### The end of the full expression -/

theorem addBase_eq_stop {b : BlockId} : ∀ {k : Cont}, k.addBase b = .stop → k = .stop
  | .stop, _ => rfl
  | .endBlock bs k, h => by
    by_cases hk : k = .stop
    · subst hk; simp [Cont.addBase] at h
    · rw [addBase_endBlock hk] at h; cases h
  | .seq .., h | .loopWhile .., h | .loopDo .., h | .loopFor .., h | .initRest .., h | .initSlots .., h
  | .endSwitch .., h | .stmtExpr .., h => by simp [Cont.addBase] at h

theorem addBase_inj {b : BlockId} : ∀ {k k' : Cont}, k.addBase b = k'.addBase b → k = k'
  | .stop, k', h => (addBase_eq_stop h.symm).symm
  | .endBlock bs k, k', h => by
    by_cases hk : k = .stop
    · subst hk
      cases k' with
      | endBlock bs' k'' =>
        by_cases hk' : k'' = .stop
        · subst hk'; simp [Cont.addBase] at h; simp [h]
        · rw [addBase_endBlock hk'] at h; simp [Cont.addBase] at h; exact (hk' (addBase_eq_stop h.2.symm)).elim
      | _ => simp [Cont.addBase] at h
    · rw [addBase_endBlock hk] at h
      cases k' with
      | endBlock bs' k'' =>
        by_cases hk' : k'' = .stop
        · subst hk'; simp [Cont.addBase] at h; exact (hk (addBase_eq_stop h.2)).elim
        · rw [addBase_endBlock hk'] at h; simp at h; rw [h.1, addBase_inj h.2]
      | stop => simp [Cont.addBase] at h
      | _ => simp [Cont.addBase] at h
  | .seq _ k, k', h | .loopWhile _ _ k, k', h | .loopDo _ _ k, k', h | .loopFor _ _ _ _ k, k', h
  | .initRest _ _ _ k, k', h | .initSlots _ _ _ k, k', h | .endSwitch k, k', h | .stmtExpr _ _ _ _ _ k, k', h => by
    cases k' with
    | endBlock bs' k'' =>
      by_cases hk' : k'' = .stop
      · subst hk'; simp [Cont.addBase] at h
      · rw [addBase_endBlock hk'] at h; simp [Cont.addBase] at h
    | _ =>
      simp only [Cont.addBase, reduceCtorEq, Cont.seq.injEq, Cont.loopWhile.injEq, Cont.loopDo.injEq, Cont.loopFor.injEq,
        Cont.initRest.injEq, Cont.initSlots.injEq, Cont.endSwitch.injEq, Cont.stmtExpr.injEq] at h
      all_goals (repeat' (obtain ⟨rfl, h⟩ := h)); rw [addBase_inj h]

theorem addBases_inj : ∀ (bs : List BlockId) {k k' : Cont}, k.addBases bs = k'.addBases bs → k = k'
  | [], _, _, h => h
  | b :: bs, _, _, h => by
    rw [addBases_cons, addBases_cons] at h
    exact addBase_inj (addBases_inj bs h)

section
variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

/-- **The unfolding of a call returned in memory at statement position**:
C unfolds it (`C.Red.unfold`) while the target does not step, to the
match of the unfolded node (`MemMRAt.unfold`), or C silently goes
wrong. -/
theorem memExpr_unfold {vo am mem : Bool} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us)
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' fn args fty gen ty c₀ l₀ c k bs a stk m P}
    {X : SCtx} {n code n' L B} {W : MemCtx} {post : List St}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hm : MemMRAt X.E (a'.ctx us) a'.temps m fl (.src (.mk (.call fn args fty gen) ty c₀ l₀)) n code n')
    (hW : MemCtxAt X.E (a'.ctx us) a'.temps W n n' post) (hpe : post = [] ∨ bs = [])
    (hc : (c = .discard ∧ bs = []) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hcode : cfg S K = (code ++ post ++ .endFull :: L, B)) (hme : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (W.plug (.src (.mk (.call fn args fty gen) ty c₀ l₀))) c (k.addBases bs) a stk m)) :
    SilentBad (C.openLTS (srcL ps) E) (.expr (W.plug (.src (.mk (.call fn args fty gen) ty c₀ l₀))) c (k.addBases bs) a stk m, log) ∨
      Plus (C.openLTS (srcL ps) E) (.expr (W.plug (.src (.mk (.call fn args fty gen) ty c₀ l₀))) c (k.addBases bs) a stk m, log) []
          (.expr (W.plug (.op (.call fn args fty gen) ty ((fn :: args.toList).map .src))) c (k.addBases bs) a stk m, log) ∧
        MSAt EM ps us fl i (.stmt S K a' stk' m')
          (.expr (W.plug (.op (.call fn args fty gen) ty ((fn :: args.toList).map .src))) c (k.addBases bs) a stk m) := by
  have hAt := hA.atomR hS.lower
  rw [← hX] at hAt
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hX]; rfl
  have hrm : C.retInMem X.E.T X.E.P.composites X.E.P.enums fty.ret.ty = true := by
    cases hm with | src _ _ h => exact h
  obtain ⟨P', hP', hty⟩ := hinv.memSrc hrm
  rw [hA.prog] at hP'; cases hP'
  have hm' := hm.unfold hAt.T hE hty
  rcases (RStep.red (L := srcL ps) (a := a) (m := m) (C.Red.unfold (n := .call fn args fty gen) (ty := ty)
      (cat := c₀) (loc := l₀) rfl)).ctx W.isCtx |>.plus (E := E) (c := c) (k := k.addBases bs) (stk := stk) (log := log) with hp | hb
  · refine .inr ⟨hp, .memExpr hA htm hX hV hm' hW hpe ?_ hk hcode hme hi hstk hdc⟩
    rcases hc with ⟨h₁, h₂⟩ | h
    · exact .inl ⟨h₁, h₂, fun _ _ h => by cases h⟩
    · exact .inr h
  · exact .inl hb

/-- **The end of a call returned in memory at statement position**: its
value is back (`MemMRAt.done`, with no code left) and the target ends the full expression
(`Lc.Stmt.endFull`, freeing the call's temporaries); C ends it too
(`Step.tmpsEnd`, freeing the same blocks and leaving the activation's
base as it was, `dropBase_addBases`), then discards the value
(`Step.discardV`), to the `null` statement, matched by the lowered
continuation. -/
theorem memExpr_end {vo am mem : Bool}
    {E : C.EnvSpec} {log : List C.Event} {i S K a' stk' m' v fp c k bs a stk m l t' P}
    {X : SCtx} {L B}
    (hA : ActRAt fl ps us P a { a' with tmps := [] }) (htm : a'.tmps = bs)
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hc : (c = .discard ∧ bs = [] ∧ ∀ v₀ fp₀, C.RExpr.val v fp ≠ .val v₀ fp₀) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (hk : LowKAt fl X k L B) (hcode : cfg S K = ([] ++ .endFull :: L, B)) (hme : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hdc : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (.val v fp) c (k.addBases bs) a stk m)) (hns : NoStutter S K)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.expr (.val v fp) c (k.addBases bs) a stk m, log) l t' := by
  rcases hc with ⟨-, -, hv⟩ | ⟨-, rfl⟩
  · exact (hv _ _ rfl).elim
  obtain ⟨rfl, hK₁⟩ := cfg_consD (S := S) (by rw [hcode]; rfl) hns
  cases hst
  have hB : (kflat K).2 = B := congrArg Prod.snd hcode
  obtain ⟨-, -, _, _, _, -, -, -, -, k₀, hk₀, hf, hgk⟩ := hinv.sinv
  obtain rfl := addBases_inj bs hk₀
  have hdrop : (k.addBases bs).dropBase bs = k := dropBase_addBases bs hgk.based hf
  have h₁ : C.Step (srcL ps) E log (.expr (.val v fp) (.tmps bs .discard) (k.addBases bs) a stk m) none
      (.expr (.val v fp) .discard k a stk (m.freeAll bs)) := by
    have := C.Step.tmpsEnd (L := srcL ps) (E := E) (log := log) (r := .val v fp) (bs := bs) (c := .discard)
      (k := k.addBases bs) (a := a) (stk := stk) (m := m) rfl
    rwa [hdrop] at this
  refine .inr ⟨meas .skip K, (.stmt .null k a stk (m.freeAll bs), log),
    .inl (by simpa using (cstep_plusD h₁).star.trans_plus (cstep_plusD .discardV)), .inl ?_⟩
  refine .stmt hA hX hV (.run (n := 0) .null hk (by simp [cfg, flatS, hK₁, hB]) ?_) (Nat.le_refl _) hstk hdc
  rw [← htm]; exact (hme.freeAll _).2

end
end VerifiedCC.Proof.Lower
