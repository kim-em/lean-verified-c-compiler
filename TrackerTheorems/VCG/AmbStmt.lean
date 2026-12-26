/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbStep

/-!
# The statement steps of the fragment, real against view

`stmt_sim`: a step of a statement state of the fragment is made alike by
its view, to related states of the fragment.
-/

namespace VerifiedCC.Logic.VCG
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

macro "sim_same " c:ident : tactic =>
  `(tactic| focus
    apply Exists.intro
    refine ⟨?_, ?_, ?_⟩
    · apply $c <;> assumption
    · first
        | exact StRel.stmt ‹_›
        | exact StRel.expr ‹_› (ERel.src _)
        | exact StRel.ret ‹_› (.inl (.inl ⟨rfl, .of_ne (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩))
    · simp_all [SFragS, sfragOK, ContOK, ECOK, sfragArr, sfragList, OptOK, rfragOK, InitOK])

theorem ScopeOK.ofSub {m : Mem} {k : Cont} (hsc : ScopeOK m k) {bs : List BlockId} (hs : ∀ b ∈ bs, b ∈ k.scopes) :
    ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.owner ≠ .envHeap := by
  intro b hb blk hblk
  obtain ⟨-, blk', h₁, h₂⟩ := hsc b (hs b hb)
  rw [hblk] at h₁; cases h₁; exact h₂

theorem nofrag_replicate {o : AByte} (ho : ∀ p k, o ≠ .frag p k) (n : Nat) :
    ∀ x ∈ List.replicate n o, ∀ p k, x ≠ .frag p k := by
  intro x hx; rw [List.eq_of_mem_replicate hx]; exact ho

set_option maxHeartbeats 1000000 in
/-- **A statement step, made alike in the view**. -/
theorem stmt_sim {K : List Nat} {L : Linked} {E : EnvSpec} {log : List Event} {st : Stmt} {k : Cont} {a : Act}
    {stk stkv : List Frame} {m mv : Mem} (h : MRel K m mv) (hf : sfragOK st = true ∧ ContOK k = true)
    (hsc : ScopeOK m k) (hty : ContTy (TyOK L a.unit) k)
    {l : Option Event} {s' : State} (hs : Step L E log (.stmt st k a stk m) l s')
    (hnub : ∀ l sv', Step L E log (.stmt st k a stkv mv) l sv' → sv' ≠ .wrong) :
    ∃ sv', Step L E log (.stmt st k a stkv mv) l sv' ∧ StRel K s' sv' ∧ SFragS s' := by
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  case nullSeq => sim_same Step.nullSeq
  case nullSeqEnd => sim_same Step.nullSeqEnd
  case nullWhile => sim_same Step.nullWhile
  case nullDo => sim_same Step.nullDo
  case nullForStep => sim_same Step.nullForStep
  case nullFor => sim_same Step.nullFor
  case nullStop => sim_same Step.nullStop
  case exprS => sim_same Step.exprS
  case initS => sim_same Step.initS
  case initNil => sim_same Step.initNil
  case initStore => sim_same Step.initStore
  case iteS => sim_same Step.iteS
  case whileS => sim_same Step.whileS
  case doS => sim_same Step.doS
  case forS => sim_same Step.forS
  case forNone => sim_same Step.forNone
  case retNone => sim_same Step.retNone
  case retSome => sim_same Step.retSome
  case pragmaS => sim_same Step.pragmaS
  case nullEnd =>
    exact ⟨_, Step.nullEnd, StRel.stmt (h.freeAll _ (hsc.ofSub fun b hb => by simp [Cont.scopes, hb])),
      by simp_all [SFragS, sfragOK, ContOK]⟩
  case breakS =>
    obtain ⟨hk', hbs, -, -⟩ := breakOut_spec ‹_› hf.2
    exact ⟨_, Step.breakS ‹_›, StRel.stmt (h.freeAll _ (hsc.ofSub hbs)), by simp [SFragS, sfragOK, hk']⟩
  case continueS =>
    obtain ⟨hk', hbs, -, -⟩ := continueAt_spec ‹_› hf.2
    exact ⟨_, Step.continueS ‹_›, StRel.stmt (h.freeAll _ (hsc.ofSub hbs)), by simp [SFragS, sfragOK, hk']⟩
  case block =>
    obtain ⟨mv', hv, h', -⟩ := h.allocLocals ‹_›
    refine ⟨_, Step.block hv, StRel.stmt h', ?_⟩
    rename_i body _ _ _ _
    obtain ⟨body⟩ := body
    simp_all [SFragS, sfragOK, ContOK, sfragArr]
  case blockUB =>
    rename_i h₁ h₂
    refine absurd rfl (hnub _ _ (Step.blockUB h₁ fun ⟨a', mv', bs, hv⟩ => h₂ ?_))
    obtain ⟨m', hm'⟩ := h.allocLocals' hv
    exact ⟨a', m', bs, hm'⟩
  case initAgg =>
    obtain ⟨blkv, hv, ha, hsz, h', -⟩ := h.fill ‹m.blocks _ = some _› 0
      (nofrag_replicate (o := .int 0) (fun _ _ e => by cases e) _)
    refine ⟨_, ?_, StRel.stmt (stkv := stkv) h', by simp_all [SFragS, sfragOK, ContOK]⟩
    apply Step.initAgg <;> first | exact hv | assumption | (rw [ha]; assumption) | (rw [hsz]; assumption)
  case initZero =>
    obtain ⟨blkv, hv, ha, hsz, h', -⟩ := h.fill ‹m.blocks _ = some _› _
      (nofrag_replicate (o := .int 0) (fun _ _ e => by cases e) _)
    refine ⟨_, ?_, StRel.stmt (stkv := stkv) h', by simp_all [SFragS, sfragOK, ContOK]⟩
    apply Step.initZero <;> first | exact hv | assumption | (rw [ha]; assumption) | (rw [hsz]; assumption)
  case initIndet =>
    obtain ⟨blkv, hv, ha, hsz, h', -⟩ := h.fill ‹m.blocks _ = some _› 0
      (nofrag_replicate (o := .undef) (fun _ _ e => by cases e) _)
    refine ⟨_, ?_, StRel.stmt (stkv := stkv) h', by simp_all [SFragS, sfragOK]⟩
    apply Step.initIndet <;> first | exact hv | assumption | (rw [ha]; assumption) | (rw [hsz]; assumption)
  case initZeroVol =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroVolUB =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroSplit =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initStoreBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBFUB =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initEarly =>
    exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hf; omega

/-- **A statement state of the fragment steps if its view does.** -/
theorem stmt_prog {K : List Nat} {L : Linked} {E : EnvSpec} {log : List Event} {st : Stmt} {k : Cont} {a : Act}
    {stk stkv : List Frame} {m mv : Mem} (h : MRel K m mv) (hf : sfragOK st = true ∧ ContOK k = true)
    (hty : ContTy (TyOK L a.unit) k)
    {l : Option Event} {sv' : State} (hs : Step L E log (.stmt st k a stkv mv) l sv') :
    ∃ l s', Step L E log (.stmt st k a stk m) l s' := by
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  case nullSeq => exact ⟨_, _, by apply Step.nullSeq <;> assumption⟩
  case nullSeqEnd => exact ⟨_, _, by apply Step.nullSeqEnd <;> assumption⟩
  case nullWhile => exact ⟨_, _, by apply Step.nullWhile <;> assumption⟩
  case nullDo => exact ⟨_, _, by apply Step.nullDo <;> assumption⟩
  case nullForStep => exact ⟨_, _, by apply Step.nullForStep <;> assumption⟩
  case nullFor => exact ⟨_, _, by apply Step.nullFor <;> assumption⟩
  case nullStop => exact ⟨_, _, by apply Step.nullStop <;> assumption⟩
  case exprS => exact ⟨_, _, by apply Step.exprS <;> assumption⟩
  case initS => exact ⟨_, _, by apply Step.initS <;> assumption⟩
  case initNil => exact ⟨_, _, by apply Step.initNil <;> assumption⟩
  case initStore => exact ⟨_, _, by apply Step.initStore <;> assumption⟩
  case iteS => exact ⟨_, _, by apply Step.iteS <;> assumption⟩
  case whileS => exact ⟨_, _, by apply Step.whileS <;> assumption⟩
  case doS => exact ⟨_, _, by apply Step.doS <;> assumption⟩
  case forS => exact ⟨_, _, by apply Step.forS <;> assumption⟩
  case forNone => exact ⟨_, _, by apply Step.forNone <;> assumption⟩
  case breakS => exact ⟨_, _, by apply Step.breakS <;> assumption⟩
  case continueS => exact ⟨_, _, by apply Step.continueS <;> assumption⟩
  case retNone => exact ⟨_, _, by apply Step.retNone <;> assumption⟩
  case retSome => exact ⟨_, _, by apply Step.retSome <;> assumption⟩
  case pragmaS => exact ⟨_, _, by apply Step.pragmaS <;> assumption⟩
  case nullEnd => exact ⟨_, _, by apply Step.nullEnd <;> assumption⟩
  case block =>
    obtain ⟨m', hm'⟩ := h.allocLocals' ‹_›
    exact ⟨_, _, Step.block hm'⟩
  case blockUB =>
    rename_i h₁ h₂
    refine ⟨_, _, Step.blockUB h₁ fun ⟨a', m', bs, hm⟩ => h₂ ?_⟩
    obtain ⟨mv', hv, -, -⟩ := h.allocLocals hm
    exact ⟨a', mv', bs, hv⟩
  case initAgg =>
    obtain ⟨blk, cs, hb, rfl, -⟩ := h.blocks_some' ‹mv.blocks _ = some _›
    exact ⟨_, _, by apply Step.initAgg <;> assumption⟩
  case initZero =>
    obtain ⟨blk, cs, hb, rfl, -⟩ := h.blocks_some' ‹mv.blocks _ = some _›
    exact ⟨_, _, by apply Step.initZero <;> assumption⟩
  case initIndet =>
    obtain ⟨blk, cs, hb, rfl, -⟩ := h.blocks_some' ‹mv.blocks _ = some _›
    exact ⟨_, _, by apply Step.initIndet <;> assumption⟩
  case initZeroVol =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroVolUB =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initZeroSplit =>
    have := hty.1.2 _ _ _ ‹subobject _ _ _ _ _ = some _›; simp_all
  case initStoreBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBF =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initZeroBFUB =>
    have := hty.1.1 _ ▸ ‹bfSubobject _ _ _ _ _ = some _›; cases this
  case initEarly =>
    exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hf; omega

end VerifiedCC.Logic.VCG
