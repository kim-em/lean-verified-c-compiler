/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Goto

/-!
# Linearisation: the `Lc` steps that the code does not take

The `Lc` steps that have no `Cfg` counterpart: entering a sequence, a
`block`, a `loop`, falling to the next statement or out of a `block`,
and an `exit` that leaves no scope, all of which the code of
linearisation does by a jump or by nothing. `catchup`: when the `Cfg`
code jumps to a block, `Lc` reaches, by such steps, a statement that the
block implements; `retnorm`: when the code returns, `Lc` reaches the
`return` (or the end of the function body). Both are by induction on the
size of the statement and its continuation (`csize`).

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

/-- The size measure of a statement and its continuation. -/
abbrev msize (s : Lc.Stmt) (k : Lc.Cont) : Nat := csize.ssize s + csize k

theorem plus_one {σ ε : Type} {L : LTS σ ε} {s s' : σ} {l : Option ε} (h : L.step s l s') : Plus L s l.toList s' := by
  simpa using Plus.step h (Star.refl s')

theorem plus_cons {σ ε : Type} {L : LTS σ ε} {s s₁ s' : σ} {tr : List ε} (h : L.step s none s₁)
    (h' : Star L s₁ tr s') : Plus L s tr s' := by
  simpa using Plus.step h h'

theorem SI.skip {F σ env k kt} (h : KI B F σ env k kt) : SI B F σ env .skip k kt :=
  ⟨kt, ⟨0, []⟩, h, stmtOK_skip, by simp [Built, go], rfl⟩

theorem goto_inj {l l' : Label} (h : (([] : List Cfg.Inst), goto l) = ([], goto l')) : l = l' := by
  simp [goto] at h; exact h

theorem exitTail_shape {env : List Ctl} {n : Nat} {acc : List SlotId} :
    (∃ SS l, exitTail env n acc = (freeOf (acc ++ SS), goto l)) ∨ exitTail env n acc = ([], .ret none []) := by
  induction env generalizing n acc with
  | nil => exact .inr rfl
  | cons c env ih =>
    cases c with
    | scope ss =>
      simp only [exitTail]
      rcases @ih n (acc ++ ss) with ⟨SS, l, h⟩ | h
      · exact .inl ⟨ss ++ SS, l, by simp [h]⟩
      · exact .inr h
    | target l =>
      cases n with
      | zero => exact .inl ⟨[], l, by simp [exitTail]⟩
      | succ n => simp only [exitTail]; exact ih

/-- At a labelled statement whose code is a jump to its label, `Lc`
steps to its statement, which the label's block implements. -/
theorem label_step {F : Cfg.Func} (hl : Labels F) {σ env t k l blk} (hsi : SI B F σ env t k ([], goto l))
    (ht : t.labelId = some l) (hblk : F.block l = some blk) :
    ∃ b env₂, SI B F σ env₂ b k (blk.body, blk.term) ∧
      ∀ a stk m lg, Lc.Step us E lg (.stmt t k a stk m) none (.stmt b k a stk m) := by
  obtain ⟨kt, st, hk, hs, hb, -⟩ := hsi
  obtain ⟨t₀, st₀, -, hblk', hb₀, hbody⟩ := label_code hl ht hb
  rw [hblk] at hblk'; cases hblk'
  cases t with
  | label l' b =>
    simp only [Lc.Stmt.labelBody, Option.some.injEq] at hbody; subst hbody
    exact ⟨_, env, ⟨kt, st₀, hk, hs.label, hb₀, rfl⟩, fun _ _ _ _ => .labelS⟩
  | case l' lo hi b =>
    simp only [Lc.Stmt.labelBody, Option.some.injEq] at hbody; subst hbody
    exact ⟨_, env, ⟨kt, st₀, hk, hs.case, hb₀, rfl⟩, fun _ _ _ _ => .caseS⟩
  | dflt l' b =>
    simp only [Lc.Stmt.labelBody, Option.some.injEq] at hbody; subst hbody
    exact ⟨_, env, ⟨kt, st₀, hk, hs.dflt, hb₀, rfl⟩, fun _ _ _ _ => .dfltS⟩
  | _ => simp [Lc.Stmt.labelBody] at hbody

/-- **Catching up with a jump**: if `s` followed by `k` compiles to a jump
to `l`, then `Lc` reaches silently (without changing the activation or
the memory) a statement that `l`'s block implements, by at least one
step unless the jump is one that `KI.jump` adds. A `goto` whose code
is a bare jump (it leaves and enters no scope) is `hgo`'s. -/
theorem catchup {F : Cfg.Func} (hl : Labels F) (a : Lc.Act) (stk : List Lc.Frame) (m : Mem) (lg : List Event)
    (hgo : ∀ {env k kt st l' path l blk}, KI B F a.slots env k kt → StmtOK B F env (.goto l' path) →
      (go (.goto l' path) env kt st).1 = ([], goto l) → F.block l = some blk →
      ∃ s₂ k₂ env₂, SI B F a.slots env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
        Plus (Lc.lts us E) (.stmt (.goto l' path) k a stk m, lg) [] (.stmt s₂ k₂ a stk m, lg)) :
    ∀ (n : Nat) {s : Lc.Stmt} {k : Lc.Cont} {env : List Ctl} {l : Label}, msize s k < n →
    SI B F a.slots env s k ([], goto l) → ∀ {blk : Cfg.Block}, F.block l = some blk →
    ∃ s₂ k₂ env₂, SI B F a.slots env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
      (Plus (Lc.lts us E) (.stmt s k a stk m, lg) [] (.stmt s₂ k₂ a stk m, lg) ∨
        jidx (blk.body, blk.term) = 0 ∧ s₂ = s ∧ k₂ = k ∧ s = .skip)
  | 0, _, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, k, env, l, hn, ⟨kt, st, hk, hs, hb, ht⟩, blk, hblk => by
    cases s with
    | skip =>
      simp only [go] at ht
      cases hk with
      | top => simp [goto] at ht
      | @seq env s' k₀ kt₀ st' hk' hs' hb' =>
        obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := catchup hl a stk m lg hgo n (s := s') (k := k₀)
          (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) ⟨kt₀, st', hk', hs', hb', ht⟩ hblk
        refine ⟨s₂, k₂, env₂, h1, by simpa [Lc.Cont.scopes] using h2, .inl ?_⟩
        rcases h3 with h3 | ⟨-, rfl, rfl, -⟩
        · exact plus_cons (lcSilent .skipSeq) h3.star
        · exact plus_one (l := none) (lcSilent .skipSeq)
      | @block env₀ k₀ kt₀ l₀ hk' hr =>
        have hl₀ := goto_inj ht; subst hl₀
        rcases hr with rfl | ⟨hb₀, hj⟩
        · obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := catchup hl a stk m lg hgo n (s := .skip) (k := k₀)
            (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) (SI.skip hk') hblk
          refine ⟨s₂, k₂, env₂, h1, by simpa [Lc.Cont.scopes] using h2, .inl ?_⟩
          rcases h3 with h3 | ⟨-, rfl, rfl, -⟩
          · exact plus_cons (lcSilent .skipBlock) h3.star
          · exact plus_one (l := none) (lcSilent .skipBlock)
        · rw [hb₀] at hblk; cases hblk
          exact ⟨.skip, k₀, env₀, SI.skip hk', rfl, .inl (plus_one (l := none) (lcSilent .skipBlock))⟩
      | @loop env₀ k₀ kt₀ l₀ body h st' hk' hr hs' hb' hh =>
        have hl₀ := goto_inj ht; subst hl₀
        rw [hh] at hblk; cases hblk
        refine ⟨body, .loop body k₀, .target l₀ :: env₀, ⟨_, st', .loop hk' hr hs' hb' hh, hs', hb', rfl⟩, rfl, .inl ?_⟩
        exact plus_cons (lcSilent .skipLoop) (Star.single (l := none) (lcSilent .loop))
      | scope => simp [goto] at ht
      | @jump env₀ k₀ kt₀ l₀ hk' hb₀ hj =>
        have hl₀ := goto_inj ht; subst hl₀
        rw [hb₀] at hblk; cases hblk
        exact ⟨.skip, k, env, SI.skip hk', rfl, .inr ⟨hj, rfl, rfl, rfl⟩⟩
    | seq s₁ s₂ =>
      have ⟨hs₁, hs₂⟩ := hs.seq
      have hb₁ : Built F (go s₁ env (go s₂ env kt st).1 (go s₂ env kt st).2).2 := hb
      obtain ⟨s₃, k₃, env₃, h1, h2, h3⟩ := catchup hl a stk m lg hgo n (s := s₁) (k := .seq s₂ k)
        (by simp only [msize, csize, csize.ssize] at hn ⊢; omega)
        ⟨_, _, .seq hk hs₂ hb₁.go, hs₁, hb, ht⟩ hblk
      refine ⟨s₃, k₃, env₃, h1, by simpa [Lc.Cont.scopes] using h2, .inl ?_⟩
      rcases h3 with h3 | ⟨-, rfl, rfl, -⟩
      · exact plus_cons (lcSilent .seq) h3.star
      · exact plus_one (l := none) (lcSilent .seq)
    | block body =>
      have hb₁ : Built F (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb
      obtain ⟨s₃, k₃, env₃, h1, h2, h3⟩ := catchup hl a stk m lg hgo n (s := body) (k := .block k)
        (by simp only [msize, csize, csize.ssize] at hn ⊢; omega)
        ⟨_, _, .block hk (mat_runs hl hb₁.go), hs.block _, hb, ht⟩ hblk
      refine ⟨s₃, k₃, env₃, h1, by simpa [Lc.Cont.scopes] using h2, .inl ?_⟩
      rcases h3 with h3 | ⟨-, rfl, rfl, -⟩
      · exact plus_cons (lcSilent .block) h3.star
      · exact plus_one (l := none) (lcSilent .block)
    | loop body =>
      simp only [go] at ht hb
      have hl₀ := goto_inj ht.symm; subst hl₀
      have hb' : Built F (go body (.target (mat kt st).1 :: env) ([], goto (fresh (mat kt st).2).1)
          (fresh (mat kt st).2).2).2 := hb.of_prefix rfl
      have hh : F.block (fresh (mat kt st).2).1 = some (blkOf (go body (.target (mat kt st).1 :: env)
          ([], goto (fresh (mat kt st).2).1) (fresh (mat kt st).2).2).1) :=
        hl.block (hb _ (by simp [emit, blkOf]))
      rw [hh] at hblk; cases hblk
      refine ⟨body, .loop body k, _, ⟨_, _, .loop hk (mat_runs hl (hb'.go.of_prefix (new := []) (by simp [fresh])))
        (hs.loop _) hb' hh, hs.loop _, hb', rfl⟩, rfl, .inl (plus_one (l := none) (lcSilent .loop))⟩
    | exit n' =>
      obtain ⟨SS, X, k', env', kt', l', h1, h2, h3, h4, h5⟩ := exit_spec hk hs.exit []
      simp only [go] at ht
      rw [h2] at ht
      simp only [List.nil_append, goto, Prod.mk.injEq, Cfg.Term.jump.injEq, Cfg.Edge.mk.injEq, and_true] at ht
      obtain ⟨hf, rfl⟩ := ht
      have hSS := freeOf_nil.1 hf.symm; subst hSS
      have hX : X = [] := by cases X <;> simp_all
      subst hX
      obtain ⟨s₃, k₃, env₃, h1', h2', h3'⟩ := catchup hl a stk m lg hgo n (s := .skip) (k := k')
        (by have := csize_exitOut h1; simp only [msize, csize.ssize] at hn ⊢; omega) (SI.skip (h4.of_runs h5)) hblk
      refine ⟨s₃, k₃, env₃, h1', by rw [h2', Lc.Cont.scopes_exitOut h1]; rfl, .inl ?_⟩
      have hs₀ : (Lc.lts us E).step (.stmt (.exit n') k a stk m, lg) none (.stmt .skip k' a stk m, lg) :=
        lcSilent (Lc.Step.exit h1)
      rcases h3' with h3' | ⟨-, rfl, rfl, -⟩
      · exact plus_cons hs₀ h3'.star
      · exact plus_one hs₀
    | instr i => simp [go, goto] at ht
    | ite c a b => simp [go, goto] at ht
    | scope ss b => simp [go, goto] at ht
    | ret r => simp [go, goto] at ht
    | trap => simp [go, goto] at ht
    | dynAlloc | dynFree | dynExit | alloca => exact absurd hs.static (by simp [Lc.Stmt.isStatic])
    | label l' b =>
      have hll : l = l' := by simp only [go] at ht; exact goto_inj ht
      subst hll
      obtain ⟨b', env₂, h1, h2⟩ := label_step (us := us) (E := E) hl ⟨kt, st, hk, hs, hb, ht⟩ rfl hblk
      exact ⟨b', k, env₂, h1, rfl, .inl (plus_one (l := none) (lcSilent (h2 a stk m lg)))⟩
    | case l' lo hi b =>
      have hll : l = l' := by simp only [go] at ht; exact goto_inj ht
      subst hll
      obtain ⟨b', env₂, h1, h2⟩ := label_step (us := us) (E := E) hl ⟨kt, st, hk, hs, hb, ht⟩ rfl hblk
      exact ⟨b', k, env₂, h1, rfl, .inl (plus_one (l := none) (lcSilent (h2 a stk m lg)))⟩
    | dflt l' b =>
      have hll : l = l' := by simp only [go] at ht; exact goto_inj ht
      subst hll
      obtain ⟨b', env₂, h1, h2⟩ := label_step (us := us) (E := E) hl ⟨kt, st, hk, hs, hb, ht⟩ rfl hblk
      exact ⟨b', k, env₂, h1, rfl, .inl (plus_one (l := none) (lcSilent (h2 a stk m lg)))⟩
    | goto l' path =>
      obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := hgo hk hs ht.symm hblk
      exact ⟨s₂, k₂, env₂, h1, h2, .inl h3⟩
    | switch e body =>
      obtain ⟨c, tl, fl, h⟩ := switch_shape e body env kt st
      rw [h] at ht; cases ht

/-- **Reaching a return**: if `s` followed by `k` compiles to a return,
its `first` is empty, and `Lc` reaches silently the `return`, or
(falling off the end of the body) the end of the function. -/
theorem retnorm {F : Cfg.Func} (hl : Labels F) (a : Lc.Act) (stk : List Lc.Frame) (m : Mem) (lg : List Event) :
    ∀ (n : Nat) {s : Lc.Stmt} {k : Lc.Cont} {env : List Ctl} {r : Option AExpr} {f : List SlotId}, msize s k < n →
    SI B F a.slots env s k ([], .ret r f) → f = [] ∧ ((∃ k₂, k₂.scopes = k.scopes ∧ Star (Lc.lts us E) (.stmt s k a stk m, lg) [] (.stmt (.ret r) k₂ a stk m, lg)) ∨
      (r = none ∧ ∃ bs, k.scopes = bs ++ [] ∧ Star (Lc.lts us E) (.stmt s k a stk m, lg) [] (.stmt .skip (.scope bs .stop) a stk m, lg)))
  | 0, _, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, k, env, r, f, hn, ⟨kt, st, hk, hs, hb, ht⟩ => by
    cases s with
    | skip =>
      simp only [go] at ht
      cases hk with
      | top =>
        simp only [Prod.mk.injEq, Cfg.Term.ret.injEq, true_and] at ht; obtain ⟨rfl, rfl⟩ := ht
        exact ⟨rfl, .inr ⟨rfl, _, rfl, .refl _⟩⟩
      | @seq env s' k₀ kt₀ st' hk' hs' hb' =>
        rcases retnorm hl a stk m lg n (s := s') (k := k₀)
          (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) ⟨kt₀, st', hk', hs', hb', ht⟩ with
          ⟨hf, ⟨k₂, h1, h2⟩ | ⟨hr, bs, h1, h2⟩⟩
        · exact ⟨hf, .inl ⟨k₂, by simpa [Lc.Cont.scopes] using h1, Star.step (l := none) (lcSilent .skipSeq) h2⟩⟩
        · exact ⟨hf, .inr ⟨hr, bs, by simpa [Lc.Cont.scopes] using h1, Star.step (l := none) (lcSilent .skipSeq) h2⟩⟩
      | block => simp [goto] at ht
      | loop => simp [goto] at ht
      | scope => simp at ht
      | jump => simp [goto] at ht
    | seq s₁ s₂ =>
      have ⟨hs₁, hs₂⟩ := hs.seq
      have hb₁ : Built F (go s₁ env (go s₂ env kt st).1 (go s₂ env kt st).2).2 := hb
      rcases retnorm hl a stk m lg n (s := s₁) (k := .seq s₂ k)
        (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) ⟨_, _, .seq hk hs₂ hb₁.go, hs₁, hb, ht⟩ with
        ⟨hf, ⟨k₂, h1, h2⟩ | ⟨hr, bs, h1, h2⟩⟩
      · exact ⟨hf, .inl ⟨k₂, by simpa [Lc.Cont.scopes] using h1, Star.step (l := none) (lcSilent .seq) h2⟩⟩
      · exact ⟨hf, .inr ⟨hr, bs, by simpa [Lc.Cont.scopes] using h1, Star.step (l := none) (lcSilent .seq) h2⟩⟩
    | block body =>
      have hb₁ : Built F (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb
      rcases retnorm hl a stk m lg n (s := body) (k := .block k)
        (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) ⟨_, _, .block hk (mat_runs hl hb₁.go), hs.block _, hb, ht⟩ with
        ⟨hf, ⟨k₂, h1, h2⟩ | ⟨hr, bs, h1, h2⟩⟩
      · exact ⟨hf, .inl ⟨k₂, by simpa [Lc.Cont.scopes] using h1, Star.step (l := none) (lcSilent .block) h2⟩⟩
      · exact ⟨hf, .inr ⟨hr, bs, by simpa [Lc.Cont.scopes] using h1, Star.step (l := none) (lcSilent .block) h2⟩⟩
    | ret r' =>
      simp only [go, Prod.mk.injEq, Cfg.Term.ret.injEq, true_and] at ht; obtain ⟨rfl, rfl⟩ := ht
      exact ⟨rfl, .inl ⟨k, rfl, .refl _⟩⟩
    | exit n' =>
      obtain ⟨SS, X, k', env', kt', l', h1, h2, -⟩ := exit_spec hk hs.exit []
      simp only [go] at ht; rw [h2] at ht; simp [goto] at ht
    | loop body => simp [go, goto] at ht
    | trap => simp [go] at ht
    | dynAlloc | dynFree | dynExit | alloca => exact absurd hs.static (by simp [Lc.Stmt.isStatic])
    | instr i => simp [go] at ht
    | ite c a b => simp [go] at ht
    | scope ss b => simp [go] at ht
    | label l' b | case l' _ _ b | dflt l' b => simp [go, goto] at ht
    | goto l' path => have := congrArg Prod.snd ht; simp [go, goto] at this
    | switch e body =>
      obtain ⟨c, tl, fl, h⟩ := switch_shape e body env kt st
      rw [h] at ht; cases ht

end VerifiedCC.Compile.Linearise
