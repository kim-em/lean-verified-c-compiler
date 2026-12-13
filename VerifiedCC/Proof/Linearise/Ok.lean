/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Linearise
import VerifiedCC.IR.Cfg.Check

/-!
# Linearisation produces well-formed `Cfg`

`Linearise.ok_of_pre`: the linearisation of every `Lc` unit whose
functions satisfy `Linearise.FuncPre` (slot declarations distinct, every
slot a scope or a parameter names declared, parameter slots distinct
and typed as the signature says) is `Cfg.Ok`. These are facts about
the `Lc` input only, and each is a conjunct of what `Lc.Ok` (lane A) is
to state, so `Linearise.ok : Lc.Ok q → Cfg.Ok (linearise q)` follows
from `Lc.Ok q → Linearise.Pre q` once `Lc.Ok` exists. Nothing else is
needed: an `exit` out of range becomes a `ret` (see
`Compile/Linearise.lean`), so it does not make the output ill formed.

The proof is an invariant of the block builder (`Inv`): the labels
defined so far are distinct and below the counter; every label below the
counter is defined, or is a loop head whose block is still being built
(`P`); every block built has no parameters, its edges no arguments and
targets below the counter, and its slots declared.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR

/-! ### The precondition -/

/-- Every slot a `scope` of `s` names is in `S`. -/
def ScopesIn (S : List SlotId) : Lc.Stmt → Prop
  | .seq a b => ScopesIn S a ∧ ScopesIn S b
  | .ite _ a b => ScopesIn S a ∧ ScopesIn S b
  | .block b => ScopesIn S b
  | .loop b => ScopesIn S b
  | .scope ss b => (∀ s ∈ ss, s ∈ S) ∧ ScopesIn S b
  | .skip | .instr _ | .exit _ | .ret _ => True

/-- What linearisation needs of an `Lc` function. -/
structure FuncPre (f : Lc.Func) : Prop where
  slotIds : (f.slots.map (·.id)).Nodup
  params : ∀ p ∈ f.params, p.1 ∈ f.slots.map (·.id)
  paramsNodup : (f.params.map (·.1)).Nodup
  sig : f.params.map (·.2) = f.sig.params
  scopes : ScopesIn (f.slots.map (·.id)) f.body

def Pre (u : Lc.Unit) : Prop := ∀ f ∈ u.funcs, FuncPre f

/-! ### The builder's invariant -/

/-- The rest of a block: its edges have no arguments and targets below
`n`; its slots are in `S`. -/
def TailOK (S : List SlotId) (n : Nat) (t : Tail) : Prop :=
  (∀ e ∈ t.2.edges, e.args = [] ∧ e.target < n) ∧ ∀ i ∈ t.1, ∀ s ∈ i.slots, s ∈ S

/-- The enclosing constructs: targets below `n`, scope slots in `S`. -/
def EnvOK (S : List SlotId) (n : Nat) (env : List Ctl) : Prop :=
  (∀ l, Ctl.target l ∈ env → l < n) ∧ ∀ ss, Ctl.scope ss ∈ env → ∀ s ∈ ss, s ∈ S

structure Inv (S : List SlotId) (P : List Label) (st : St) : Prop where
  nodup : (st.blocks.map (·.1)).Nodup
  lt : ∀ l ∈ st.blocks.map (·.1), l < st.next
  blocks : ∀ lb ∈ st.blocks, lb.2.params = [] ∧ TailOK S st.next (lb.2.body, lb.2.term)
  defined : ∀ l < st.next, l ∈ st.blocks.map (·.1) ∨ l ∈ P
  pnodup : P.Nodup
  pending : ∀ l ∈ P, l < st.next ∧ l ∉ st.blocks.map (·.1)

theorem TailOK.mono {S n n' t} (h : TailOK S n t) (hn : n ≤ n') : TailOK S n' t :=
  ⟨fun e he => ⟨(h.1 e he).1, Nat.lt_of_lt_of_le (h.1 e he).2 hn⟩, h.2⟩

theorem EnvOK.mono {S n n' env} (h : EnvOK S n env) (hn : n ≤ n') : EnvOK S n' env :=
  ⟨fun l hl => Nat.lt_of_lt_of_le (h.1 l hl) hn, h.2⟩

theorem inv_init (S : List SlotId) : Inv S [] ⟨0, []⟩ :=
  ⟨List.nodup_nil, by simp, by simp, by simp, List.nodup_nil, by simp⟩

theorem inv_fresh {S P st} (h : Inv S P st) : Inv S (st.next :: P) (fresh st).2 := by
  refine ⟨h.nodup, fun l hl => Nat.lt_succ_of_lt (h.lt l hl),
    fun lb hlb => ⟨(h.blocks lb hlb).1, (h.blocks lb hlb).2.mono (Nat.le_succ _)⟩, fun l hl => ?_, ?_, ?_⟩
  · simp only [fresh] at hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · rcases h.defined l hl with h' | h'
      · exact .inl h'
      · exact .inr (List.mem_cons_of_mem _ h')
    · exact .inr (List.mem_cons_self ..)
  · exact List.nodup_cons.2 ⟨fun hm => Nat.lt_irrefl _ (h.pending _ hm).1, h.pnodup⟩
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨Nat.lt_succ_self _, fun hm => Nat.lt_irrefl _ (h.lt _ hm)⟩
    · exact ⟨Nat.lt_succ_of_lt (h.pending l hl).1, (h.pending l hl).2⟩

theorem inv_emit {S P st h t} (hi : Inv S (h :: P) st) (ht : TailOK S st.next t) : Inv S P (emit h t st) := by
  have hh := hi.pending h (List.mem_cons_self ..)
  have hnp : h ∉ P := (List.nodup_cons.1 hi.pnodup).1
  simp only [emit]
  refine ⟨?_, ?_, ?_, ?_, (List.nodup_cons.1 hi.pnodup).2, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact List.nodup_append.2 ⟨hi.nodup, by simp, by
      intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; exact fun e => hh.2 (e ▸ ha)⟩
  · intro l hl
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hi.lt l hl
    · exact hh.1
  · intro lb hlb
    rcases List.mem_append.1 hlb with hlb | hlb
    · exact hi.blocks lb hlb
    · simp only [List.mem_singleton] at hlb; subst hlb; exact ⟨rfl, ht⟩
  · intro l hl
    rcases hi.defined l hl with h' | h'
    · exact .inl (by simp only [List.map_append, List.mem_append]; exact .inl h')
    · rcases List.mem_cons.1 h' with rfl | h'
      · exact .inl (by simp)
      · exact .inr h'
  · intro l hl
    have := hi.pending l (List.mem_cons_of_mem _ hl)
    refine ⟨this.1, ?_⟩
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, not_or]
    exact ⟨this.2, fun e => hnp (e ▸ hl)⟩

theorem emit_next (h : Label) (t : Tail) (st : St) : (emit h t st).next = st.next := rfl

theorem mat_spec {S P st t} (hi : Inv S P st) (ht : TailOK S st.next t) :
    Inv S P (mat t st).2 ∧ (mat t st).1 < (mat t st).2.next ∧ st.next ≤ (mat t st).2.next := by
  unfold mat
  split
  · rename_i l
    exact ⟨hi, (ht.1 ⟨l, []⟩ (List.mem_singleton_self _)).2, Nat.le_refl _⟩
  · refine ⟨inv_emit (inv_fresh hi) (ht.mono (Nat.le_succ _)), Nat.lt_succ_self _, Nat.le_succ _⟩

theorem freeOf_slots {S : List SlotId} {acc : List SlotId} (ha : ∀ s ∈ acc, s ∈ S) :
    ∀ i ∈ freeOf acc, ∀ s ∈ i.slots, s ∈ S := by
  intro i hi s hs
  unfold freeOf at hi
  split at hi
  · simp at hi
  · simp only [List.mem_singleton] at hi; subst hi; exact ha s hs

theorem exitTail_ok {S n} : ∀ (env : List Ctl) (k : Nat) (acc : List SlotId), EnvOK S n env →
    (∀ s ∈ acc, s ∈ S) → TailOK S n (exitTail env k acc)
  | [], _, acc, _, ha => ⟨by simp [exitTail, Cfg.Term.edges], by simp [exitTail]⟩
  | .scope ss :: env, k, acc, he, ha => by
    simp only [exitTail]
    refine exitTail_ok env k _ ⟨fun l hl => he.1 l (List.mem_cons_of_mem _ hl),
      fun ss' hs => he.2 ss' (List.mem_cons_of_mem _ hs)⟩ ?_
    intro s hs
    rcases List.mem_append.1 hs with hs | hs
    · exact ha s hs
    · exact he.2 ss (List.mem_cons_self ..) s hs
  | .target l :: _, 0, acc, he, ha =>
    ⟨by simp only [exitTail, goto, Cfg.Term.edges, List.mem_singleton]; rintro e rfl
        exact ⟨rfl, he.1 l (List.mem_cons_self ..)⟩, freeOf_slots ha⟩
  | .target _ :: env, k + 1, acc, he, ha => by
    simp only [exitTail]
    exact exitTail_ok env k acc ⟨fun l hl => he.1 l (List.mem_cons_of_mem _ hl),
      fun ss' hs => he.2 ss' (List.mem_cons_of_mem _ hs)⟩ ha

theorem tail_goto {S n l} (h : l < n) : TailOK S n ([], goto l) :=
  ⟨by simp only [goto, Cfg.Term.edges, List.mem_singleton]; rintro e rfl; exact ⟨rfl, h⟩, by simp⟩

theorem env_target {S n l env} (he : EnvOK S n env) (hl : l < n) : EnvOK S n (.target l :: env) :=
  ⟨fun l' h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hl
    · exact he.1 l' h,
   fun ss h => by
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact he.2 ss h⟩

/-- The builder's invariant is preserved by compiling a statement, and
the code it returns is well formed. -/
theorem go_spec {S : List SlotId} : ∀ (s : Lc.Stmt) {P : List Label} {env : List Ctl} {k : Tail} {st : St},
    Inv S P st → TailOK S st.next k → EnvOK S st.next env → ScopesIn S s →
    Inv S P (go s env k st).2 ∧ TailOK S (go s env k st).2.next (go s env k st).1 ∧
      st.next ≤ (go s env k st).2.next
  | .skip, _, _, _, _, hi, hk, _, _ => ⟨hi, hk, Nat.le_refl _⟩
  | .instr i, _, _, k, _, hi, hk, _, _ =>
    ⟨hi, ⟨hk.1, fun i' hi' s hs => by
      rcases List.mem_cons.1 hi' with rfl | hi'
      · simp [Cfg.Inst.slots] at hs
      · exact hk.2 i' hi' s hs⟩, Nat.le_refl _⟩
  | .seq a b, _, env, k, st, hi, hk, he, hs => by
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec b hi hk he hs.2
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec a hi₁ hk₁ (he.mono hn₁) hs.1
    exact ⟨hi₂, hk₂, Nat.le_trans hn₁ hn₂⟩
  | .ite c a b, _, env, k, st, hi, hk, he, hs => by
    dsimp only [go]
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec a hi₁ (tail_goto hl₁) (he.mono hn₁) hs.1
    obtain ⟨hi₃, hl₃, hn₃⟩ := mat_spec hi₂ hk₂
    obtain ⟨hi₄, hk₄, hn₄⟩ := go_spec b hi₃ (tail_goto (Nat.lt_of_lt_of_le hl₁ (Nat.le_trans hn₂ hn₃)))
      (he.mono (Nat.le_trans hn₁ (Nat.le_trans hn₂ hn₃))) hs.2
    obtain ⟨hi₅, hl₅, hn₅⟩ := mat_spec hi₄ hk₄
    refine ⟨hi₅, ⟨?_, by simp⟩, ?_⟩
    · simp only [Cfg.Term.edges, List.mem_cons, List.mem_nil_iff, or_false]
      rintro e (he | he) <;> subst he
      · exact ⟨rfl, Nat.lt_of_lt_of_le hl₃ (Nat.le_trans hn₄ hn₅)⟩
      · exact ⟨rfl, hl₅⟩
    · exact Nat.le_trans hn₁ (Nat.le_trans hn₂ (Nat.le_trans hn₃ (Nat.le_trans hn₄ hn₅)))
  | .block body, _, env, k, st, hi, hk, he, hs => by
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec body hi₁ (tail_goto hl₁) (env_target (he.mono hn₁) hl₁) hs
    exact ⟨hi₂, hk₂, Nat.le_trans hn₁ hn₂⟩
  | .loop body, P, env, k, st, hi, hk, he, hs => by
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    have hf := inv_fresh hi₁
    have hlt : (mat k st).2.next < (fresh (mat k st).2).2.next := Nat.lt_succ_self _
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec body hf (tail_goto hlt)
      (env_target (he.mono (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) (Nat.lt_trans hl₁ hlt)) hs
    refine ⟨inv_emit hi₂ hk₂, tail_goto (Nat.lt_of_lt_of_le hlt hn₂), ?_⟩
    exact Nat.le_trans hn₁ (Nat.le_trans (Nat.le_of_lt hlt) hn₂)
  | .exit n, _, env, _, st, hi, _, he, _ => ⟨hi, exitTail_ok env n [] he (by simp), Nat.le_refl _⟩
  | .scope ss body, _, env, k, st, hi, hk, he, hs => by
    have hk' : TailOK S st.next (.free ss :: k.1, k.2) := ⟨hk.1, fun i hi' s hs' => by
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact hs.1 s hs'
      · exact hk.2 i hi' s hs'⟩
    have he' : EnvOK S st.next (.scope ss :: env) := ⟨fun l h => by
        rcases List.mem_cons.1 h with h | h
        · cases h
        · exact he.1 l h,
      fun ss' h => by
        rcases List.mem_cons.1 h with h | h
        · cases h; exact hs.1
        · exact he.2 ss' h⟩
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec body hi hk' he' hs.2
    refine ⟨hi₁, ⟨hk₁.1, fun i hi' s hs' => ?_⟩, hn₁⟩
    rcases List.mem_cons.1 hi' with rfl | hi'
    · exact hs.1 s hs'
    · exact hk₁.2 i hi' s hs'
  | .ret v, _, _, _, _, hi, _, _, _ => ⟨hi, ⟨by simp [go, Cfg.Term.edges], by simp [go]⟩, Nat.le_refl _⟩

/-! ### The builder only adds blocks

For the simulation proof (`Linearise.correct`, owed): the blocks built
before a statement are kept, so a block's label finds the same block in
the finished function (`lookup_of_mem`, with `Inv.nodup`). -/

theorem mat_prefix (t : Tail) (st : St) : ∃ new, (mat t st).2.blocks = st.blocks ++ new := by
  unfold mat; split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

theorem go_prefix : ∀ (s : Lc.Stmt) (env : List Ctl) (k : Tail) (st : St),
    ∃ new, (go s env k st).2.blocks = st.blocks ++ new
  | .skip, _, _, _ | .instr _, _, _, _ | .exit _, _, _, _ | .ret _, _, _, _ => ⟨[], by simp [go]⟩
  | .seq a b, env, k, st => by
    obtain ⟨n₁, h₁⟩ := go_prefix b env k st
    obtain ⟨n₂, h₂⟩ := go_prefix a env (go b env k st).1 (go b env k st).2
    exact ⟨n₁ ++ n₂, by simp only [go, h₂, h₁, List.append_assoc]⟩
  | .ite c a b, env, k, st => by
    obtain ⟨n₁, h₁⟩ := mat_prefix k st
    obtain ⟨n₂, h₂⟩ := go_prefix a env ([], goto (mat k st).1) (mat k st).2
    obtain ⟨n₃, h₃⟩ := mat_prefix (go a env ([], goto (mat k st).1) (mat k st).2).1
      (go a env ([], goto (mat k st).1) (mat k st).2).2
    obtain ⟨n₄, h₄⟩ := go_prefix b env ([], goto (mat k st).1)
      (mat (go a env ([], goto (mat k st).1) (mat k st).2).1 (go a env ([], goto (mat k st).1) (mat k st).2).2).2
    obtain ⟨n₅, h₅⟩ := mat_prefix (go b env ([], goto (mat k st).1)
      (mat (go a env ([], goto (mat k st).1) (mat k st).2).1 (go a env ([], goto (mat k st).1) (mat k st).2).2).2).1
      (go b env ([], goto (mat k st).1)
      (mat (go a env ([], goto (mat k st).1) (mat k st).2).1 (go a env ([], goto (mat k st).1) (mat k st).2).2).2).2
    exact ⟨n₁ ++ n₂ ++ n₃ ++ n₄ ++ n₅, by simp only [go, h₅, h₄, h₃, h₂, h₁, List.append_assoc]⟩
  | .block body, env, k, st => by
    obtain ⟨n₁, h₁⟩ := mat_prefix k st
    obtain ⟨n₂, h₂⟩ := go_prefix body (.target (mat k st).1 :: env) ([], goto (mat k st).1) (mat k st).2
    exact ⟨n₁ ++ n₂, by simp only [go, h₂, h₁, List.append_assoc]⟩
  | .loop body, env, k, st => by
    obtain ⟨n₁, h₁⟩ := mat_prefix k st
    obtain ⟨n₂, h₂⟩ := go_prefix body (.target (mat k st).1 :: env) ([], goto (fresh (mat k st).2).1)
      (fresh (mat k st).2).2
    let tb := go body (.target (mat k st).1 :: env) ([], goto (fresh (mat k st).2).1) (fresh (mat k st).2).2
    refine ⟨n₁ ++ n₂ ++ [((fresh (mat k st).2).1, Cfg.Block.mk [] tb.1.1 tb.1.2)], ?_⟩
    show tb.2.blocks ++ _ = _
    rw [h₂]
    show (mat k st).2.blocks ++ n₂ ++ _ = _
    rw [h₁]
    simp only [List.append_assoc]
    rfl
  | .scope ss body, env, k, st => by
    obtain ⟨n₁, h₁⟩ := go_prefix body (.scope ss :: env) (.free ss :: k.1, k.2) st
    exact ⟨n₁, by simp only [go, h₁]⟩

/-! ### Lookup in a list of labelled blocks -/

theorem lookup_of_mem_map {β : Type} : ∀ {xs : List (Label × β)} {l : Label}, l ∈ xs.map (·.1) →
    ∃ b, xs.lookup l = some b ∧ (l, b) ∈ xs
  | [], _, h => by simp at h
  | (k, v) :: xs, l, h => by
    by_cases hk : l = k
    · subst hk; exact ⟨v, by simp [List.lookup], List.mem_cons_self ..⟩
    · have : l ∈ xs.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left hk
      obtain ⟨b, hb, hm⟩ := lookup_of_mem_map this
      have hb' : (l == k) = false := by simpa using hk
      exact ⟨b, by simp [List.lookup, hb', hb], List.mem_cons_of_mem _ hm⟩

theorem lookup_of_mem {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β}, (xs.map (·.1)).Nodup →
    (l, b) ∈ xs → xs.lookup l = some b
  | [], _, _, _, h => by simp at h
  | (k, v) :: xs, l, b, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [List.lookup]
    · have hk : l ≠ k := fun e => hn.1 (e ▸ List.mem_map_of_mem h)
      have hb' : (l == k) = false := by simpa using hk
      simp [List.lookup, hb', lookup_of_mem hn.2 h]

/-! ### Well-formedness -/

theorem body_spec (S : List SlotId) (s : Lc.Stmt) (hs : ScopesIn S s) :
    Inv S [] (body s).2 ∧
      ((body s).1, Cfg.Block.mk [] (go s [] ([], .ret none) ⟨0, []⟩).1.1 (go s [] ([], .ret none) ⟨0, []⟩).1.2) ∈
        (body s).2.blocks := by
  obtain ⟨hi, hk, -⟩ := go_spec s (env := []) (k := ([], .ret none)) (inv_init S) ⟨by simp [Cfg.Term.edges], by simp⟩ ⟨by simp, by simp⟩ hs
  refine ⟨inv_emit (inv_fresh hi) (hk.mono (Nat.le_succ _)), ?_⟩
  simp [body, emit]

theorem lineariseFunc_ok (f : Lc.Func) (h : FuncPre f) : Cfg.FuncOk (lineariseFunc f) := by
  obtain ⟨hi, hm⟩ := body_spec _ f.body h.scopes
  refine ⟨hi.nodup, ⟨_, lookup_of_mem hi.nodup hm, rfl⟩, ?_, h.slotIds, ?_, h.params, h.paramsNodup, h.sig⟩
  · intro l blk hlb e he
    obtain ⟨hp, ht⟩ := hi.blocks _ hlb
    obtain ⟨ha, hlt⟩ := ht.1 e he
    rcases hi.defined _ hlt with hd | hd
    · obtain ⟨b, hb, hbm⟩ := lookup_of_mem_map hd
      refine ⟨b, hb, ?_⟩
      rw [(hi.blocks _ hbm).1, ha]; rfl
    · simp at hd
  · intro l blk hlb i hi' s hs
    exact (hi.blocks _ hlb).2.2 i hi' s hs

/-- Linearisation produces well-formed `Cfg` (`Cfg.Ok`) from every unit
satisfying the precondition. -/
theorem ok_of_pre (u : Lc.Unit) (h : Pre u) : Cfg.Ok (linearise u) := by
  intro f hf
  simp only [linearise, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact lineariseFunc_ok g (h g hg)

/-- So the checker accepts it. -/
theorem check_linearise (u : Lc.Unit) (h : Pre u) : Cfg.check (linearise u) = true :=
  (Cfg.check_iff _).2 (ok_of_pre u h)

end VerifiedCC.Compile.Linearise
