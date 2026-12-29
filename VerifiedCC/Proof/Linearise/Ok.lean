/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Linearise
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.Proof.Lc.Seek

/-!
# Linearisation produces well-formed `Cfg`

`Linearise.ok_of_pre`: the linearisation of every `Lc` unit whose
functions satisfy `Linearise.FuncPre` (slot declarations distinct, every
slot a scope or a parameter names declared, parameter slots distinct
and typed as the signature says, the static and dynamic identifiers
distinct together, and every dynamic statement naming declared dynamic
slots, `Lc.Func.dynDeclsOk`) is `Cfg.Ok`. These are facts about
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

variable {D : List SlotId}

/-! ### The precondition -/

/-- Every slot a `scope` of `s` names is in `S`. -/
def ScopesIn (S : List SlotId) : Lc.Stmt → Prop
  | .seq a b => ScopesIn S a ∧ ScopesIn S b
  | .ite _ a b => ScopesIn S a ∧ ScopesIn S b
  | .block b => ScopesIn S b
  | .loop b => ScopesIn S b
  | .scope ss b => (∀ s ∈ ss, s ∈ S) ∧ ScopesIn S b
  | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => ScopesIn S b
  | .dynExit _ b => b.labels = [] ∧ ScopesIn S b
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .goto _ _ | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => True

/-- Every `goto` of `s` jumps to a label below `N`, through scopes of
slots in `S`. -/
def GotosIn (S : List SlotId) (N : Nat) : Lc.Stmt → Prop
  | .seq a b | .ite _ a b => GotosIn S N a ∧ GotosIn S N b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => GotosIn S N b
  | .goto l path => l < N ∧ ∀ ss ∈ path, ∀ s ∈ ss, s ∈ S
  | .dynExit _ b => GotosIn S N b
  | .skip | .instr _ | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. | .callMem .. | .endFull => True

/-- What linearisation needs of an `Lc` function. -/
structure FuncPre (f : Lc.Func) : Prop where
  params : ∀ p ∈ f.params, p.1 ∈ f.slots.map (·.id)
  paramsNodup : (f.params.map (·.1)).Nodup
  sig : f.paramTys = f.sig.params
  scopes : ScopesIn (f.slots.map (·.id)) f.body
  /-- The labels are `0`, ..., `n - 1`, each once. -/
  labels : f.body.labels.Nodup
  labelsLt : ∀ l ∈ f.body.labels, l < f.body.labels.length
  labelsAll : ∀ l < f.body.labels.length, l ∈ f.body.labels
  gotos : GotosIn (f.slots.map (·.id)) f.body.labels.length f.body
  /-- The static and dynamic identifiers are distinct together. -/
  ids : (f.slots.map (·.id) ++ f.dyns.map (·.id)).Nodup
  /-- The dynamic statements name declared dynamic slots. -/
  dynSlots : ∀ x ∈ f.body.dynSlots, x ∈ f.dyns.map (·.id)
  /-- A variadic function has no temp entry parameter. -/
  resVa : f.resParam = none ∨ f.va = none

/-- The static slot declarations are distinct (from `FuncPre.ids`). -/
theorem FuncPre.slotIds {f : Lc.Func} (h : FuncPre f) : (f.slots.map (·.id)).Nodup :=
  (List.nodup_append.mp h.ids).1

def Pre (u : Lc.Unit) : Prop := ∀ f ∈ u.funcs, FuncPre f

/-! ### The builder's invariant -/

/-- An instruction's slots: an `alloc`'s in `S` (the static slots), a
`dynAlloc`'s in `D` (the dynamic ones), a `free`'s in either. -/
def InstOK (S D : List SlotId) (i : Cfg.Inst) : Prop :=
  (∀ s ∈ i.slots, s ∈ S ∨ s ∈ D) ∧ (∀ s ∈ i.allocSlots, s ∈ S) ∧ ∀ s ∈ i.dynSlots, s ∈ D

/-- The rest of a block: its edges have no arguments and targets below
`n`; its instructions' slots are as `InstOK` says, and a return's
`first` is in `D`. -/
def TailOK (S D : List SlotId) (n : Nat) (t : Tail) : Prop :=
  (∀ e ∈ t.2.edges, e.args = [] ∧ e.target < n) ∧ (∀ i ∈ t.1, InstOK S D i) ∧ ∀ s ∈ t.2.first, s ∈ D

theorem instOK_op {S D : List SlotId} (i : Instr) : InstOK S D (.op i) := by
  simp [InstOK, Cfg.Inst.slots, Cfg.Inst.allocSlots, Cfg.Inst.dynSlots]

theorem instOK_callMem {S D : List SlotId} {dst f sig n al args} : InstOK S D (.callMem dst f sig n al args) := by
  simp [InstOK, Cfg.Inst.slots, Cfg.Inst.allocSlots, Cfg.Inst.dynSlots]

theorem instOK_endFull {S D : List SlotId} : InstOK S D .endFull := by
  simp [InstOK, Cfg.Inst.slots, Cfg.Inst.allocSlots, Cfg.Inst.dynSlots]

theorem instOK_alloc {S D ss} (h : ∀ s ∈ ss, s ∈ S) : InstOK S D (.alloc ss) :=
  ⟨fun s hs => .inl (h s hs), h, by simp [Cfg.Inst.dynSlots]⟩

theorem instOK_free {S D ss} (h : ∀ s ∈ ss, s ∈ S ∨ s ∈ D) : InstOK S D (.free ss) :=
  ⟨h, by simp [Cfg.Inst.allocSlots], by simp [Cfg.Inst.dynSlots]⟩

theorem TailOK.cons {S D n i} {t : Tail} (hi : InstOK S D i) (h : TailOK S D n t) : TailOK S D n (i :: t.1, t.2) :=
  ⟨h.1, fun i' hi' => by
    rcases List.mem_cons.1 hi' with rfl | hi'
    · exact hi
    · exact h.2.1 i' hi', h.2.2⟩

/-- The enclosing constructs: targets below `n`, scope slots in `S`. -/
def EnvOK (S : List SlotId) (n : Nat) (env : List Ctl) : Prop :=
  (∀ l, Ctl.target l ∈ env → l < n) ∧ ∀ ss, Ctl.scope ss ∈ env → ∀ s ∈ ss, s ∈ S

structure Inv (S D : List SlotId) (P : List Label) (st : St) : Prop where
  nodup : (st.blocks.map (·.1)).Nodup
  lt : ∀ l ∈ st.blocks.map (·.1), l < st.next
  blocks : ∀ lb ∈ st.blocks, lb.2.params = [] ∧ TailOK S D st.next (lb.2.body, lb.2.term)
  defined : ∀ l < st.next, l ∈ st.blocks.map (·.1) ∨ l ∈ P
  pnodup : P.Nodup
  pending : ∀ l ∈ P, l < st.next ∧ l ∉ st.blocks.map (·.1)

theorem TailOK.mono {S D n n' t} (h : TailOK S D n t) (hn : n ≤ n') : TailOK S D n' t :=
  ⟨fun e he => ⟨(h.1 e he).1, Nat.lt_of_lt_of_le (h.1 e he).2 hn⟩, h.2⟩

theorem EnvOK.mono {S n n' env} (h : EnvOK S n env) (hn : n ≤ n') : EnvOK S n' env :=
  ⟨fun l hl => Nat.lt_of_lt_of_le (h.1 l hl) hn, h.2⟩

theorem inv_init (S D : List SlotId) : Inv S D [] ⟨0, []⟩ :=
  ⟨List.nodup_nil, by simp, by simp, by simp, List.nodup_nil, by simp⟩

theorem inv_fresh {S P st} (h : Inv S D P st) : Inv S D (st.next :: P) (fresh st).2 := by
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

theorem inv_emit {S P st h t} (hi : Inv S D (h :: P) st) (ht : TailOK S D st.next t) : Inv S D P (emit h t st) := by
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

theorem Inv.perm {S P P' st} (h : Inv S D P st) (hp : P.Perm P') : Inv S D P' st :=
  ⟨h.nodup, h.lt, h.blocks, fun l hl => (h.defined l hl).imp id hp.mem_iff.1, hp.nodup_iff.1 h.pnodup,
    fun l hl => h.pending l (hp.mem_iff.2 hl)⟩

theorem mat_spec {S P st t} (hi : Inv S D P st) (ht : TailOK S D st.next t) :
    Inv S D P (mat t st).2 ∧ (mat t st).1 < (mat t st).2.next ∧ st.next ≤ (mat t st).2.next := by
  unfold mat
  split
  · rename_i l
    exact ⟨hi, (ht.1 ⟨l, []⟩ (List.mem_singleton_self _)).2, Nat.le_refl _⟩
  · refine ⟨inv_emit (inv_fresh hi) (ht.mono (Nat.le_succ _)), Nat.lt_succ_self _, Nat.le_succ _⟩

/-- `freeOf` emits a `free` of `acc` or nothing, so its slots are
`acc`'s and it emits no dynamic instruction. -/
theorem freeOf_slots {S : List SlotId} {acc : List SlotId} (ha : ∀ s ∈ acc, s ∈ S) :
    ∀ i ∈ freeOf acc, ∀ s ∈ i.slots, s ∈ S := by
  intro i hi s hs
  unfold freeOf at hi
  split at hi
  · simp at hi
  · simp only [List.mem_singleton] at hi; subst hi; exact ha s hs

theorem freeOf_static (acc : List SlotId) : ∀ i ∈ freeOf acc, i.isDyn = false := by
  intro i hi
  unfold freeOf at hi
  split at hi
  · simp at hi
  · simp only [List.mem_singleton] at hi; subst hi; rfl

theorem freeOf_ok {S : List SlotId} {acc : List SlotId} (ha : ∀ s ∈ acc, s ∈ S) :
    ∀ i ∈ freeOf acc, InstOK S D i := by
  intro i hi
  unfold freeOf at hi
  split at hi
  · simp at hi
  · simp only [List.mem_singleton] at hi; subst hi; exact instOK_free fun s hs => .inl (ha s hs)

theorem exitTail_ok {S n} : ∀ (env : List Ctl) (k : Nat) (acc : List SlotId), EnvOK S n env →
    (∀ s ∈ acc, s ∈ S) → TailOK S D n (exitTail env k acc)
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
        exact ⟨rfl, he.1 l (List.mem_cons_self ..)⟩, freeOf_ok ha, by simp [exitTail, goto]⟩
  | .target _ :: env, k + 1, acc, he, ha => by
    simp only [exitTail]
    exact exitTail_ok env k acc ⟨fun l hl => he.1 l (List.mem_cons_of_mem _ hl),
      fun ss' hs => he.2 ss' (List.mem_cons_of_mem _ hs)⟩ ha

theorem tail_goto {S n l} (h : l < n) : TailOK S D n ([], goto l) :=
  ⟨by simp only [goto, Cfg.Term.edges, List.mem_singleton]; rintro e rfl; exact ⟨rfl, h⟩, by simp, by simp [goto]⟩

theorem env_target {S n l env} (he : EnvOK S n env) (hl : l < n) : EnvOK S n (.target l :: env) :=
  ⟨fun l' h => by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact hl
    · exact he.1 l' h,
   fun ss h => by
    rcases List.mem_cons.1 h with h | h
    · cases h
    · exact he.2 ss h⟩

theorem tail_enter {S n} {sss : List (List SlotId)} {l : Label} (hs : ∀ ss ∈ sss, ∀ x ∈ ss, x ∈ S) (hl : l < n) :
    TailOK S D n (enterTail sss l) :=
  ⟨(tail_goto (S := S) (D := D) hl).1, fun i hi => by
    simp only [enterTail, allocs, List.mem_map] at hi
    obtain ⟨ss, hss, rfl⟩ := hi
    exact instOK_alloc (hs ss hss), by simp [enterTail, goto]⟩

theorem scopeSlots_in {S n env} (he : EnvOK S n env) : ∀ x ∈ scopeSlots env, x ∈ S := by
  induction env with
  | nil => simp [scopeSlots]
  | cons c env ih =>
    cases c with
    | target l => exact fun x hx => ih ⟨fun l' h => he.1 l' (List.mem_cons_of_mem _ h),
        fun ss h => he.2 ss (List.mem_cons_of_mem _ h)⟩ x hx
    | scope ss =>
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact he.2 ss (List.mem_cons_self ..) x hx
      · exact ih ⟨fun l' h => he.1 l' (List.mem_cons_of_mem _ h),
          fun ss h => he.2 ss (List.mem_cons_of_mem _ h)⟩ x hx

/-- The scopes on the way to a labelled statement of `s` have their
slots in `S`. -/
theorem cands_scopes {S : List SlotId} {sw : Bool} : ∀ {s : Lc.Stmt} {p : List Lc.PathFrame × Lc.Stmt},
    ScopesIn S s → p ∈ s.cands sw → ∀ ss ∈ Lc.PathFrame.scopes p.1, ∀ x ∈ ss, x ∈ S
  | .label _ t, p, hs, h | .case _ _ _ t, p, hs, h | .dflt _ t, p, hs, h => by
    simp only [Lc.Stmt.cands, List.mem_cons] at h
    rcases h with rfl | h
    · simp [Lc.PathFrame.scopes]
    · exact cands_scopes (s := t) hs h
  | .seq a b, p, hs, h => by
    simp only [Lc.Stmt.cands, List.mem_append, List.mem_map] at h
    rcases h with ⟨q, hq, rfl⟩ | hq
    · simpa [Lc.PathFrame.scopes] using cands_scopes hs.1 hq
    · exact cands_scopes hs.2 hq
  | .ite _ a b, p, hs, h => by
    simp only [Lc.Stmt.cands, List.mem_append] at h
    rcases h with hq | hq
    · exact cands_scopes hs.1 hq
    · exact cands_scopes hs.2 hq
  | .block b, p, hs, h | .loop b, p, hs, h => by
    simp only [Lc.Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    simpa [Lc.PathFrame.scopes] using cands_scopes (s := b) hs hq
  | .scope ss b, p, hs, h => by
    simp only [Lc.Stmt.cands, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    simp only [Lc.PathFrame.scopes, List.mem_cons]
    rintro ss' (rfl | hss) x hx
    · exact hs.1 x hx
    · exact cands_scopes hs.2 hq ss' hss x hx
  | .switch _ b, p, hs, h => by
    simp only [Lc.Stmt.cands] at h
    split at h
    · simp only [List.mem_map] at h
      obtain ⟨q, hq, rfl⟩ := h
      simpa [Lc.PathFrame.scopes] using cands_scopes (S := S) (s := b) hs hq
    · simp at h
  | .skip, _, _, h | .instr _, _, _, h | .exit _, _, _, h | .ret _, _, _, h | .trap, _, _, h | .goto _ _, _, _, h => by
    simp [Lc.Stmt.cands] at h

theorem chain_spec {S : List SlotId} : ∀ (cs : List (Expr .cint × Tail)) (fb : Tail) {P : List Label} {st : St},
    Inv S D P st → (∀ c ∈ cs, TailOK S D st.next c.2) → TailOK S D st.next fb →
    Inv S D P (chain cs fb st).2 ∧ TailOK S D (chain cs fb st).2.next (chain cs fb st).1 ∧
      st.next ≤ (chain cs fb st).2.next
  | [], fb, _, st, hi, _, hf => ⟨hi, hf, Nat.le_refl _⟩
  | (c, tt) :: cs, fb, _, st, hi, hc, hf => by
    dsimp only [chain]
    obtain ⟨hi₁, hk₁, hn₁⟩ := chain_spec cs fb hi (fun c' h => hc c' (List.mem_cons_of_mem _ h)) hf
    obtain ⟨hi₂, hl₂, hn₂⟩ := mat_spec hi₁ hk₁
    obtain ⟨hi₃, hl₃, hn₃⟩ := mat_spec hi₂ ((hc (c, tt) (List.mem_cons_self ..)).mono (Nat.le_trans hn₁ hn₂))
    refine ⟨hi₃, ⟨?_, by simp⟩, Nat.le_trans hn₁ (Nat.le_trans hn₂ hn₃)⟩
    simp only [Cfg.Term.edges, List.mem_cons, List.mem_nil_iff, or_false]
    rintro e (he | he) <;> subst he
    · exact ⟨rfl, hl₃⟩
    · exact ⟨rfl, Nat.lt_of_lt_of_le hl₂ hn₃⟩

theorem dynExitTail_ok {S n ss} {t : Tail} (hs : ∀ x ∈ ss, x ∈ D) (h : TailOK S D n t) :
    TailOK S D n (dynExitTail ss t) := by
  match t, h with
  | ([], .ret v first), h =>
    refine ⟨h.1, by simp [dynExitTail], fun x hx => ?_⟩
    simp only [dynExitTail, Cfg.Term.first, List.mem_append] at hx
    exact hx.elim (hs x) (h.2.2 x)
  | (.free xs :: rest, t), h =>
    refine ⟨h.1, fun i hi => ?_, h.2.2⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · refine instOK_free fun x hx => ?_
      rcases List.mem_append.1 hx with hx | hx
      · exact .inr (hs x hx)
      · exact (h.2.1 _ (List.mem_cons_self ..)).1 x hx
    · exact h.2.1 i (List.mem_cons_of_mem _ hi)
  | ([], .jump _), h | ([], .branch ..), h | ([], .trap), h | (.op _ :: _, _), h | (.alloc _ :: _, _), h
  | (.dynAlloc .. :: _, _), h | (.alloca .. :: _, _), h | (.callMem .. :: _, _), h | (.endFull :: _, _), h =>
    exact TailOK.cons (instOK_free fun x hx => .inr (hs x hx)) h

/-- The builder's invariant is preserved by compiling a statement, and
the code it returns is well formed. The statement's labels are pending
before, defined after. -/
theorem go_spec {S : List SlotId} {N : Nat} : ∀ (s : Lc.Stmt) {P : List Label} {env : List Ctl} {k : Tail}
    {st : St}, Inv S D (s.labels ++ P) st → TailOK S D st.next k → EnvOK S st.next env → ScopesIn S s →
    GotosIn S N s → N ≤ st.next → (∀ x ∈ s.dynSlots, x ∈ D) →
    Inv S D P (go s env k st).2 ∧ TailOK S D (go s env k st).2.next (go s env k st).1 ∧
      st.next ≤ (go s env k st).2.next
  | .skip, _, _, _, _, hi, hk, _, _, _, _, _ => ⟨hi, hk, Nat.le_refl _⟩
  | .dynAlloc s n _, _, _, k, _, hi, hk, _, _, _, _, hd =>
    ⟨hi, TailOK.cons ⟨by simp [Cfg.Inst.slots], by simp [Cfg.Inst.allocSlots],
      by simpa [Cfg.Inst.dynSlots, Lc.Stmt.dynSlots] using hd⟩ hk, Nat.le_refl _⟩
  | .dynFree ss, _, _, k, _, hi, hk, _, _, _, _, hd =>
    ⟨hi, TailOK.cons (instOK_free fun x hx => .inr (hd x (by simpa [Lc.Stmt.dynSlots] using hx))) hk, Nat.le_refl _⟩
  | .alloca x n, _, _, k, _, hi, hk, _, _, _, _, _ =>
    ⟨hi, TailOK.cons ⟨by simp [Cfg.Inst.slots], by simp [Cfg.Inst.allocSlots], by simp [Cfg.Inst.dynSlots]⟩ hk,
      Nat.le_refl _⟩
  | .dynExit ss j, P, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    have hi' : Inv S D (j.labels ++ P) st := by rw [hs.1]; exact hi
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec j hi' hk he hs.2 hg hN fun x hx => hd x (by simp [Lc.Stmt.dynSlots, hx])
    exact ⟨hi₁, dynExitTail_ok (fun x hx => hd x (by simp [Lc.Stmt.dynSlots, hx])) hk₁, hn₁⟩
  | .instr i, _, _, k, _, hi, hk, _, _, _, _, _ => ⟨hi, TailOK.cons (instOK_op i) hk, Nat.le_refl _⟩
  | .seq a b, P, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    have hi' : Inv S D (b.labels ++ (a.labels ++ P)) st :=
      hi.perm (by simp only [Lc.Stmt.labels, List.append_assoc]; exact List.perm_append_comm_assoc _ _ _)
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec b hi' hk he hs.2 hg.2 hN fun x hx => hd x (by simp [Lc.Stmt.dynSlots, hx])
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec a hi₁ hk₁ (he.mono hn₁) hs.1 hg.1 (Nat.le_trans hN hn₁)
      fun x hx => hd x (by simp [Lc.Stmt.dynSlots, hx])
    exact ⟨hi₂, hk₂, Nat.le_trans hn₁ hn₂⟩
  | .ite c a b, P, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    dsimp only [go]
    have hi' : Inv S D (a.labels ++ (b.labels ++ P)) st := by simpa [Lc.Stmt.labels, List.append_assoc] using hi
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi' hk
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec a hi₁ (tail_goto hl₁) (he.mono hn₁) hs.1 hg.1 (Nat.le_trans hN hn₁)
      fun x hx => hd x (by simp [Lc.Stmt.dynSlots, hx])
    obtain ⟨hi₃, hl₃, hn₃⟩ := mat_spec hi₂ hk₂
    obtain ⟨hi₄, hk₄, hn₄⟩ := go_spec b hi₃ (tail_goto (Nat.lt_of_lt_of_le hl₁ (Nat.le_trans hn₂ hn₃)))
      (he.mono (Nat.le_trans hn₁ (Nat.le_trans hn₂ hn₃))) hs.2 hg.2
      (Nat.le_trans hN (Nat.le_trans hn₁ (Nat.le_trans hn₂ hn₃))) fun x hx => hd x (by simp [Lc.Stmt.dynSlots, hx])
    obtain ⟨hi₅, hl₅, hn₅⟩ := mat_spec hi₄ hk₄
    refine ⟨hi₅, ⟨?_, by simp, by simp⟩, ?_⟩
    · simp only [Cfg.Term.edges, List.mem_cons, List.mem_nil_iff, or_false]
      rintro e (he | he) <;> subst he
      · exact ⟨rfl, Nat.lt_of_lt_of_le hl₃ (Nat.le_trans hn₄ hn₅)⟩
      · exact ⟨rfl, hl₅⟩
    · exact Nat.le_trans hn₁ (Nat.le_trans hn₂ (Nat.le_trans hn₃ (Nat.le_trans hn₄ hn₅)))
  | .block body, _, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec body hi₁ (tail_goto hl₁) (env_target (he.mono hn₁) hl₁) hs hg
      (Nat.le_trans hN hn₁) hd
    exact ⟨hi₂, hk₂, Nat.le_trans hn₁ hn₂⟩
  | .loop body, P, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    have hf := (inv_fresh hi₁).perm (List.perm_middle (a := (mat k st).2.next) (l₁ := body.labels) (l₂ := P)).symm
    have hlt : (mat k st).2.next < (fresh (mat k st).2).2.next := Nat.lt_succ_self _
    obtain ⟨hi₂, hk₂, hn₂⟩ := go_spec body hf (tail_goto hlt)
      (env_target (he.mono (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) (Nat.lt_trans hl₁ hlt)) hs hg
      (Nat.le_trans hN (Nat.le_trans hn₁ (Nat.le_of_lt hlt))) hd
    refine ⟨inv_emit hi₂ hk₂, tail_goto (Nat.lt_of_lt_of_le hlt hn₂), ?_⟩
    exact Nat.le_trans hn₁ (Nat.le_trans (Nat.le_of_lt hlt) hn₂)
  | .exit n, _, env, _, st, hi, _, he, _, _, _, _ => ⟨hi, exitTail_ok env n [] he (by simp), Nat.le_refl _⟩
  | .scope ss body, _, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    have hk' : TailOK S D st.next (.free ss :: k.1, k.2) := TailOK.cons (instOK_free fun x hx => .inl (hs.1 x hx)) hk
    have he' : EnvOK S st.next (.scope ss :: env) := ⟨fun l h => by
        rcases List.mem_cons.1 h with h | h
        · cases h
        · exact he.1 l h,
      fun ss' h => by
        rcases List.mem_cons.1 h with h | h
        · cases h; exact hs.1
        · exact he.2 ss' h⟩
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec body hi hk' he' hs.2 hg hN hd
    exact ⟨hi₁, TailOK.cons (instOK_alloc hs.1) hk₁, hn₁⟩
  | .ret v, _, _, _, _, hi, _, _, _, _, _, _ =>
    ⟨hi, ⟨by simp [go, Cfg.Term.edges], by simp [go], by simp [go]⟩, Nat.le_refl _⟩
  | .trap, _, _, _, _, hi, _, _, _, _, _, _ =>
    ⟨hi, ⟨by simp [go, Cfg.Term.edges], by simp [go], by simp [go]⟩, Nat.le_refl _⟩
  | .callMem .., _, _, _, _, hi, hk, _, _, _, _, _ => ⟨hi, TailOK.cons instOK_callMem hk, Nat.le_refl _⟩
  | .endFull, _, _, _, _, hi, hk, _, _, _, _, _ => ⟨hi, TailOK.cons instOK_endFull hk, Nat.le_refl _⟩
  | .label l b, P, env, k, st, hi, hk, he, hs, hg, hN, hd | .case l _ _ b, P, env, k, st, hi, hk, he, hs, hg, hN, hd
  | .dflt l b, P, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    have hl : l < st.next := (hi.pending l (by simp [Lc.Stmt.labels])).1
    have hi' : Inv S D (b.labels ++ (l :: P)) st :=
      hi.perm (by simp only [Lc.Stmt.labels, List.cons_append]; exact List.perm_middle.symm)
    obtain ⟨hi₁, hk₁, hn₁⟩ := go_spec b hi' hk he hs hg hN hd
    exact ⟨inv_emit hi₁ hk₁, tail_goto (Nat.lt_of_lt_of_le hl hn₁), hn₁⟩
  | .goto l path, _, env, _, st, hi, _, he, _, hg, hN, _ => by
    refine ⟨hi, ⟨(tail_goto (S := S) (D := D) (Nat.lt_of_lt_of_le hg.1 hN)).1, fun i hi' => ?_, by simp [go, goto]⟩,
      Nat.le_refl _⟩
    rcases List.mem_append.1 hi' with hi' | hi'
    · exact freeOf_ok (fun y hy => scopeSlots_in he y (List.mem_filter.1 hy).1) i hi'
    · simp only [allocs, List.mem_map] at hi'
      obtain ⟨ss, hss, rfl⟩ := hi'
      exact instOK_alloc (hg.2 ss (List.mem_of_mem_drop hss))
  | .switch e body, P, env, k, st, hi, hk, he, hs, hg, hN, hd => by
    have hlab : ∀ l ∈ body.labels, l < st.next := fun l hl => (hi.pending l (List.mem_append_left _ hl)).1
    obtain ⟨hi₁, hl₁, hn₁⟩ := mat_spec hi hk
    obtain ⟨hi₂, -, hn₂⟩ := go_spec body hi₁ (tail_goto hl₁) (env_target (he.mono hn₁) hl₁) hs hg
      (Nat.le_trans hN hn₁) hd
    have hn := Nat.le_trans hn₁ hn₂
    have hfb : TailOK S D (go body (.target (mat k st).1 :: env) ([], goto (mat k st).1) (mat k st).2).2.next
        (switchFallback body (mat k st).1) := by
      unfold switchFallback; split
      · rename_i fs t hd
        have ht := (Lc.mem_of_seek hd).1
        obtain ⟨l', h1, h2⟩ := Lc.mem_cands_label ht
        simp only at h1
        rw [h1]
        have hsc := cands_scopes (s := body) hs ht
        exact tail_enter hsc (Nat.lt_of_lt_of_le (hlab _ h2) hn)
      · exact tail_goto (Nat.lt_of_lt_of_le hl₁ hn₂)
    refine chain_spec _ _ hi₂ (fun c hc => ?_) hfb |>.imp id (fun h => ⟨h.1, Nat.le_trans hn h.2⟩)
    unfold switchTests at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact hfb
    · simp only [List.mem_map] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      have ht := (Lc.mem_caseCands hp).1
      obtain ⟨l', h1, h2⟩ := Lc.mem_cands_label ht
      have hsc := cands_scopes (s := body) hs ht
      simp only [caseEntry, h1, Option.getD_some]
      exact tail_enter hsc (Nat.lt_of_lt_of_le (hlab _ h2) hn)

/-! ### The builder only adds blocks

For the simulation proof (`Linearise.correct`, owed): the blocks built
before a statement are kept, so a block's label finds the same block in
the finished function (`lookup_of_mem`, with `Inv.nodup`). -/

theorem mat_prefix (t : Tail) (st : St) : ∃ new, (mat t st).2.blocks = st.blocks ++ new := by
  unfold mat; split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

theorem chain_prefix : ∀ (cs : List (Expr .cint × Tail)) (fb : Tail) (st : St),
    ∃ new, (chain cs fb st).2.blocks = st.blocks ++ new
  | [], _, _ => ⟨[], by simp [chain]⟩
  | (c, tt) :: cs, fb, st => by
    obtain ⟨n₁, h₁⟩ := chain_prefix cs fb st
    obtain ⟨n₂, h₂⟩ := mat_prefix (chain cs fb st).1 (chain cs fb st).2
    obtain ⟨n₃, h₃⟩ := mat_prefix tt (mat (chain cs fb st).1 (chain cs fb st).2).2
    exact ⟨n₁ ++ n₂ ++ n₃, by simp only [chain, h₃, h₂, h₁, List.append_assoc]⟩

theorem go_prefix : ∀ (s : Lc.Stmt) (env : List Ctl) (k : Tail) (st : St),
    ∃ new, (go s env k st).2.blocks = st.blocks ++ new
  | .skip, _, _, _ | .instr _, _, _, _ | .exit _, _, _, _ | .ret _, _, _, _ | .trap, _, _, _ => ⟨[], by simp [go]⟩
  | .dynAlloc .., _, _, _ | .dynFree _, _, _, _ | .alloca .., _, _, _  | .callMem .., _, _, _  | .endFull, _, _, _ => ⟨[], by simp [go]⟩
  | .dynExit _ j, env, k, st => by simpa only [go] using go_prefix j env k st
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
  | .label l b, env, k, st | .case l _ _ b, env, k, st | .dflt l b, env, k, st => by
    obtain ⟨n₁, h₁⟩ := go_prefix b env k st
    exact ⟨n₁ ++ [(l, Cfg.Block.mk [] (go b env k st).1.1 (go b env k st).1.2)],
      by simp only [go, emit, h₁, List.append_assoc]⟩
  | .goto _ _, _, _, _ => ⟨[], by simp [go]⟩
  | .switch e body, env, k, st => by
    obtain ⟨n₁, h₁⟩ := mat_prefix k st
    obtain ⟨n₂, h₂⟩ := go_prefix body (.target (mat k st).1 :: env) ([], goto (mat k st).1) (mat k st).2
    obtain ⟨n₃, h₃⟩ := chain_prefix (switchTests e body (switchFallback body (mat k st).1))
      (switchFallback body (mat k st).1) (go body (.target (mat k st).1 :: env) ([], goto (mat k st).1) (mat k st).2).2
    exact ⟨n₁ ++ n₂ ++ n₃, by simp only [go, h₃, h₂, h₁, List.append_assoc]⟩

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

theorem inv_start (S : List SlotId) (s : Lc.Stmt) (hnd : s.labels.Nodup)
    (hlt : ∀ l ∈ s.labels, l < s.labels.length) (hall : ∀ l < s.labels.length, l ∈ s.labels) :
    Inv S D s.labels ⟨firstLabel s, []⟩ :=
  ⟨List.nodup_nil, by simp, by simp, fun l hl => .inr (hall l hl), hnd, fun l hl => ⟨hlt l hl, by simp⟩⟩

theorem body_spec (S : List SlotId) (s : Lc.Stmt) (hs : ScopesIn S s) (hg : GotosIn S s.labels.length s)
    (hnd : s.labels.Nodup) (hlt : ∀ l ∈ s.labels, l < s.labels.length)
    (hall : ∀ l < s.labels.length, l ∈ s.labels) (hd : ∀ x ∈ s.dynSlots, x ∈ D) :
    Inv S D [] (body s).2 ∧
      ((body s).1, Cfg.Block.mk [] (go s [] ([], .ret none []) ⟨firstLabel s, []⟩).1.1
        (go s [] ([], .ret none []) ⟨firstLabel s, []⟩).1.2) ∈ (body s).2.blocks := by
  obtain ⟨hi, hk, -⟩ := go_spec s (P := []) (env := []) (k := ([], .ret none []))
    (by simpa using inv_start S s hnd hlt hall) ⟨by simp [Cfg.Term.edges], by simp, by simp⟩ ⟨by simp, by simp⟩
    hs hg (Nat.le_refl _) hd
  refine ⟨inv_emit (inv_fresh hi) (hk.mono (Nat.le_succ _)), ?_⟩
  simp [body, emit]

theorem lineariseFunc_ok (f : Lc.Func) (h : FuncPre f) : Cfg.FuncOk (lineariseFunc f) := by
  obtain ⟨hi, hm⟩ := body_spec (D := f.dyns.map (·.id)) _ f.body h.scopes h.gotos h.labels h.labelsLt
    h.labelsAll h.dynSlots
  have hS : (lineariseFunc f).slotIds = f.slots.map (·.id) := rfl
  have hD : (lineariseFunc f).dynIds = f.dyns.map (·.id) := rfl
  have hdis : ∀ s ∈ f.dyns.map (·.id), s ∉ f.slots.map (·.id) := fun s hs hs' =>
    (List.nodup_append.1 h.ids).2.2 s hs' s hs rfl
  refine ⟨hi.nodup, ⟨_, lookup_of_mem hi.nodup hm, rfl⟩, ?_, h.slotIds, by rw [hD]; exact (List.nodup_append.1 h.ids).2.1,
    by rw [hD, hS]; exact hdis, ?_, ?_, ?_, ?_, h.params, h.paramsNodup, h.sig, h.resVa⟩
  · intro l blk hlb e he
    obtain ⟨hp, ht⟩ := hi.blocks _ hlb
    obtain ⟨ha, hlt⟩ := ht.1 e he
    rcases hi.defined _ hlt with hd | hd
    · obtain ⟨b, hb, hbm⟩ := lookup_of_mem_map hd
      refine ⟨b, hb, ?_⟩
      rw [(hi.blocks _ hbm).1, ha]; rfl
    · simp at hd
  · intro l blk hlb i hi' s hs
    exact ((hi.blocks _ hlb).2.2.1 i hi').1 s hs
  · intro l blk hlb i hi' s hs hs'
    exact hdis s (by rw [← hD]; exact hs') (((hi.blocks _ hlb).2.2.1 i hi').2.1 s hs)
  · intro l blk hlb i hi' s hs
    exact ((hi.blocks _ hlb).2.2.1 i hi').2.2 s hs
  · intro l blk hlb s hs
    exact (hi.blocks _ hlb).2.2.2 s hs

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
