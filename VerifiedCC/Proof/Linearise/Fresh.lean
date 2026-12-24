/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Correct
import VerifiedCC.Bridge.LiveOwner
import VerifiedCC.Proof.Linearise.SV

/-!
# Linearised code allocates no slot whose instance is live

`Linearise.freshAllocs`: in every state that the linearised units reach,
an `alloc ss` allocates distinct slots, none of which has a live
instance (`Bridge.FreshAllocs'`, which the block-to-flat proof takes).

Two invariants give it.

* Every reachable state is related to an `Lc` state (`reach`): so an
  `alloc ss` is the code of a scope of the function body, under the
  enclosing scopes `env` of the relation, and its slots are distinct and
  none of `env`'s, a parameter or a dynamic slot (`StmtOK`). A live
  block is the instance of a dynamic slot (`LR`) or a block of the `Lc`
  continuation's scopes, which only slots of `env` or the parameters
  have as instance (`KI.owner`).
* In every reachable state, each activation's slot instances are below
  the memory's next block identifier and are distinct for distinct slots
  (`SV`, a property of the block semantics alone): allocation takes new
  identifiers.

So a slot of `ss` whose instance is live would share it with a dynamic
slot, a slot of `env` or a parameter, which it is not.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem
open VerifiedCC.Bridge (frameAct memOf)

variable {B : Lc.Stmt}

/-! ### The first allocation of compiled code -/

theorem exitTail_noalloc : ∀ (env : List Ctl) (n : Nat) (acc : List SlotId) {ss b},
    (exitTail env n acc).1 ≠ .alloc ss :: b
  | [], _, _, _, _ => by simp [exitTail]
  | .scope _ :: env, n, acc, _, _ => exitTail_noalloc env n _
  | .target _ :: _, 0, acc, _, _ => by
    cases acc <;> simp [exitTail, freeOf]
  | .target _ :: env, n + 1, acc, _, _ => exitTail_noalloc env n acc

theorem dynExitTail_noalloc (xs : List SlotId) (t : Tail) {ss b} : (dynExitTail xs t).1 ≠ .alloc ss :: b := by
  unfold dynExitTail; split <;> simp

theorem freeOf_append_alloc {X : List SlotId} {l b : List Cfg.Inst} {ss : List SlotId}
    (h : freeOf X ++ l = .alloc ss :: b) : freeOf X = [] := by
  cases X with
  | nil => rfl
  | cons y ys => simp [freeOf] at h

/-- The slots `ss` that the code of a `goto` of `s` allocates first are
those of a scope on the way to its label, none of an enclosing scope. -/
def GotoAlloc (env : List Ctl) (s : Lc.Stmt) (ss : List SlotId) : Prop :=
  ∀ B : Lc.Stmt, Lc.Stmt.gotosOk B (scopeSlots env) s = true →
    ∃ l fs t, Lc.seek (.label l) B = some (fs, t) ∧ ss ∈ Lc.PathFrame.scopes fs ∧ ∀ x ∈ ss, x ∉ scopeSlots env

/-- The code of `s` starts with `alloc ss` only if `ss` are slots of a
scope of `s`, or the code after `s` starts with it, or a `goto` of `s`
allocates them. -/
theorem go_alloc : ∀ (s : Lc.Stmt) (env : List Ctl) (kt : Tail) (st : St) {ss : List SlotId}
    {b : List Cfg.Inst}, (go s env kt st).1.1 = .alloc ss :: b →
    ss.Sublist s.binders ∨ (∃ b', kt.1 = .alloc ss :: b') ∨ GotoAlloc env s ss
  | .skip, _, _, _, _, _, h => .inr (.inl ⟨_, h⟩)
  | .instr _, _, _, _, _, _, h => by simp [go] at h
  | .seq a c, env, kt, st, _, _, h => by
    rcases go_alloc a env _ _ h with h1 | ⟨b', h1⟩ | h1
    · exact .inl (by simp only [Lc.Stmt.binders]; exact h1.trans (List.sublist_append_left _ _))
    · rcases go_alloc c env kt st h1 with h2 | h2 | h2
      · exact .inl (by simp only [Lc.Stmt.binders]; exact h2.trans (List.sublist_append_right _ _))
      · exact .inr (.inl h2)
      · exact .inr (.inr fun B hg => h2 B (by simp only [Lc.Stmt.gotosOk, Bool.and_eq_true] at hg; exact hg.2))
    · exact .inr (.inr fun B hg => h1 B (by simp only [Lc.Stmt.gotosOk, Bool.and_eq_true] at hg; exact hg.1))
  | .ite _ _ _, _, _, _, _, _, h => by simp [go] at h
  | .block body, env, kt, st, _, _, h => by
    rcases go_alloc body _ _ _ h with h1 | ⟨_, h1⟩ | h1
    · exact .inl h1
    · cases h1
    · exact .inr (.inr fun B hg => h1 B hg)
  | .loop _, _, _, _, _, _, h => by simp [go] at h
  | .exit n, env, _, _, _, _, h => absurd h (exitTail_noalloc env n [])
  | .scope ss' body, _, _, _, _, _, h => by
    simp only [go, List.cons.injEq, Cfg.Inst.alloc.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .inl (List.sublist_append_left _ _)
  | .ret _, _, _, _, _, _, h => by simp [go] at h
  | .callMem .., _, _, _, _, _, h | .endFull, _, _, _, _, _, h => by simp [go] at h
  | .label .., _, _, _, _, _, h | .case .., _, _, _, _, _, h | .dflt .., _, _, _, _, _, h => by simp [go] at h
  | .dynAlloc .., _, _, _, _, _, h | .dynFree _, _, _, _, _, _, h | .alloca .., _, _, _, _, _, h => by
    simp [go] at h
  | .dynExit xs j, env, kt, st, _, _, h => absurd h (dynExitTail_noalloc xs _)
  | .switch e body, env, kt, st, _, _, h => by
    obtain ⟨c, tl, fl, hsh⟩ := switch_shape e body env kt st
    rw [hsh] at h; cases h
  | .goto l path, env, kt, st, ss, b, h => by
    refine .inr (.inr fun B hg => ?_)
    simp only [go] at h
    rw [freeOf_append_alloc h, List.nil_append] at h
    simp only [Lc.Stmt.gotosOk] at hg
    split at hg
    · rename_i fs t hseek
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨hpath, -⟩, hin⟩ := hg
      cases hd : path.drop (Lc.keptScopes (scopeSlots env) path).length with
      | nil => rw [hd] at h; simp [allocs] at h
      | cons ss' rest =>
        rw [hd] at h hin
        simp only [allocs, List.map_cons, List.cons.injEq, Cfg.Inst.alloc.injEq] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨l, fs, t, hseek, ?_, fun x hx => hin x (by simp [hx])⟩
        rw [hpath]
        have : ss' ∈ path.drop (Lc.keptScopes (scopeSlots env) path).length := by rw [hd]; simp
        exact List.mem_of_mem_drop this
    · cases hg

theorem ki_alloc {F σ T Δ env k kt} (h : KI B F σ T Δ env k kt) : ∀ {ss b}, kt.1 = .alloc ss :: b →
    ∃ s, StmtOK B F env s ∧ (ss.Sublist s.binders ∨ GotoAlloc env s ss) := by
  intro ss b hb
  induction h generalizing b with
  | top => cases hb
  | seq _ hs _ _ ih =>
    rcases go_alloc _ _ _ _ hb with h1 | ⟨_, h1⟩ | h1
    · exact ⟨_, hs, .inl h1⟩
    · exact ih h1
    · exact ⟨_, hs, .inr h1⟩
  | block => cases hb
  | loop => cases hb
  | scope => cases hb
  | jump => cases hb

/-- At a related `alloc ss`, the slots are distinct and none has a live
instance, if distinct slots have distinct instances. -/
theorem rel_alloc {us : List Lc.Unit} {i T s} (h : Rel us i T s) {ss body term a stk m}
    (he : T = .run (.alloc ss :: body) term a stk m) (hinj : SlotsInj a.slots) :
    ss.Nodup ∧ ∀ x ∈ ss, a.instances [x] = [] := by
  cases h with
  | @run t s₀ k a₀ stk₀ stk₀' m₀ env T Δ L hck _ hsi hLR hax hsuf hstk =>
    simp only [Cfg.State.run.injEq] at he
    obtain ⟨h1, -, rfl, -, -⟩ := he
    obtain ⟨kt, st, Δ', hk, hs, -, rfl, -⟩ := hsi
    obtain ⟨s', hs', hsub⟩ : ∃ s', StmtOK a₀.fn.body (lineariseFunc a₀.fn) env s' ∧
        (ss.Sublist s'.binders ∨ GotoAlloc env s' ss) := by
      rcases go_alloc _ _ _ _ h1 with h2 | ⟨_, h2⟩ | h2
      · exact ⟨_, hs, .inl h2⟩
      · exact ki_alloc hk h2
      · exact ⟨_, hs, .inr h2⟩
    have hfresh : ss.Nodup ∧ (∀ x ∈ ss, x ∉ scopeSlots env ++ (lineariseFunc a₀.fn).params.map (·.1)) ∧
        ∀ x ∈ ss, x ∉ (lineariseFunc a₀.fn).dyns.map (·.id) := by
      rcases hsub with hsub | hg
      · refine ⟨hs'.nodup.sublist hsub, fun x hx hx' => ?_, fun x hx => hs'.nodyn x (hsub.subset hx)⟩
        rcases List.mem_append.1 hx' with h | h
        · exact hs'.disj x (hsub.subset hx) h
        · exact hs'.par x (hsub.subset hx) h
      · obtain ⟨l, fs, t, hseek, hss, hnot⟩ := hg _ hs'.gotos
        have hB := body_binders hck
        have hm := Lc.mem_cands_binders (Lc.mem_of_seek hseek).1
        have hsub' : ss.Sublist a₀.fn.body.binders :=
          ((List.sublist_flatten_of_mem hss).trans (List.sublist_append_left _ _)).trans hm
        refine ⟨hB.1.sublist hsub', fun x hx hx' => ?_, fun x hx => (stmtOK_body hck).nodyn x (hsub'.subset hx)⟩
        rcases List.mem_append.1 hx' with h | h
        · exact hnot x hx h
        · exact hB.2 x (hsub'.subset hx) h
    refine ⟨hfresh.1, fun x hx => ?_⟩
    simp only [Cfg.Act.instances, List.filterMap_cons, List.filterMap_nil]
    cases hσ : a₀.slots x with
    | none => simp [cact, hσ]
    | some b =>
      simp only [cact, hσ, List.filter_cons, List.filter_nil]
      split
      · rename_i hb
        have hσ' : a₀.slots x = some b := hσ
        rcases hLR.mem b (of_decide_eq_true hb) with ⟨y, hy, hσy⟩ | hbk
        · have hxy := hinj x y b (by simpa [cact] using hσ) (by simpa [cact] using hσy)
          subst hxy
          exact absurd (hLR.dyn x hy) (hfresh.2.2 x hx)
        · exact absurd (hk.owner hax (by simpa [cact] using hinj) b hbk x hσ') (hfresh.2.1 x hx)
      · rfl
  | @enter s₀ k a₀ stk₀ stk₀' m₀ fs K t l done rs σ₁ m₁ L LK Δt hck _ hj hl hfs hA hent hsuf hstk hLR hax hKb hnd
      hfr hdy =>
    simp only [Cfg.State.run.injEq] at he
    obtain ⟨h1, -, rfl, -, -⟩ := he
    cases rs with
    | nil => cases h1
    | cons r rs =>
      simp only [allocs, List.map_cons, List.cons.injEq, Cfg.Inst.alloc.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      simp only [List.flatten_cons] at hnd hfr
      refine ⟨(List.nodup_append.1 hnd).1, fun x hx => ?_⟩
      simp only [Cfg.Act.instances, List.filterMap_cons, List.filterMap_nil]
      cases hσ : σ₁ x with
      | none => simp [cact, hσ]
      | some b =>
        simp only [cact, hσ, List.filter_cons, List.filter_nil]
        split
        · rename_i hb
          exact absurd (of_decide_eq_true hb) (hfr x (List.mem_append_left _ hx) b hσ)
        · rfl
  | @chain w sg e body k a₀ stk₀ stk₀' m₀ env kt st pre cs T Δ L hck _ _ _ _ _ _ _ _ _ _ _ hne =>
    obtain ⟨c', tl, fl, hsh⟩ := chain_shape (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
      (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 (by simpa using hne)
    simp only [Cfg.State.run.injEq] at he
    rw [hsh] at he
    cases he.1
  | wait => cases he
  | halted => cases he
  | trapped => cases he
  | refused => cases he
  | envWrong => cases he
  | wrong => cases he

/-- **No `alloc` of the linearised units allocates a slot whose instance
is live, or a slot twice** (`Bridge.FreshAllocs'`), if every unit is
well formed and dynamically scoped. -/
theorem freshAllocs {us : List Lc.Unit} (hok : ∀ U ∈ us, OkD U) (E : EnvSpec) (m₀ : Mem) :
    Bridge.FreshAllocs' (us.map linearise) E m₀ := by
  intro tr ss body term a stk m lg h
  obtain ⟨i, s, hr⟩ := reach hok h (Rel.wait .nil) (fun _ h => by cases h) ⟨List.nodup_nil, fun _ h => by cases h⟩
  have hsv : SV (.run (.alloc ss :: body) term a stk m) := sv_star h (fun _ h => by cases h)
  exact rel_alloc hr rfl hsv.1.2

end VerifiedCC.Compile.Linearise
