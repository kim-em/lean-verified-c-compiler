/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Correct
import VerifiedCC.Bridge.LiveOwner

/-!
# Linearised code allocates no slot whose instance is live

`Linearise.freshAllocs`: in every state that the linearised units reach,
an `alloc ss` allocates distinct slots, none of which has a live
instance (`Bridge.FreshAllocs'`, which the block-to-flat proof takes).

Two invariants give it.

* Every reachable state is related to an `Lc` state (`reach`): so an
  `alloc ss` is the code of a scope of the function body, under the
  enclosing scopes `env` of the relation, and its slots are distinct and
  none of `env`'s or a parameter (`StmtOK`). The live list is the `Lc`
  continuation's scopes, each a scope of `env` or the parameters, with
  those slots' instances (`KI`).
* In every reachable state, each activation's slot instances are below
  the memory's next block identifier and are distinct for distinct slots
  (`SV`, a property of the block semantics alone): allocation takes new
  identifiers.

So a slot of `ss` whose instance is live would share it with a slot of
`env` or a parameter, which it is not.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem
open VerifiedCC.Bridge (frameAct memOf)

/-! ### The first allocation of compiled code -/

theorem exitTail_noalloc : ∀ (env : List Ctl) (n : Nat) (acc : List SlotId) {ss b},
    (exitTail env n acc).1 ≠ .alloc ss :: b
  | [], _, _, _, _ => by simp [exitTail]
  | .scope _ :: env, n, acc, _, _ => exitTail_noalloc env n _
  | .target _ :: _, 0, acc, _, _ => by
    cases acc <;> simp [exitTail, freeOf]
  | .target _ :: env, n + 1, acc, _, _ => exitTail_noalloc env n acc

/-- The code of `s` starts with `alloc ss` only if `ss` are slots of a
scope of `s`, or the code after `s` starts with it. -/
theorem go_alloc : ∀ (s : Lc.Stmt) (env : List Ctl) (kt : Tail) (st : St) {ss : List SlotId}
    {b : List Cfg.Inst}, (go s env kt st).1.1 = .alloc ss :: b →
    ss.Sublist s.binders ∨ ∃ b', kt.1 = .alloc ss :: b'
  | .skip, _, _, _, _, _, h => .inr ⟨_, h⟩
  | .instr _, _, _, _, _, _, h => by simp [go] at h
  | .seq a c, env, kt, st, _, _, h => by
    rcases go_alloc a env _ _ h with h1 | ⟨b', h1⟩
    · exact .inl (by simp only [Lc.Stmt.binders]; exact h1.trans (List.sublist_append_left _ _))
    · rcases go_alloc c env kt st h1 with h2 | h2
      · exact .inl (by simp only [Lc.Stmt.binders]; exact h2.trans (List.sublist_append_right _ _))
      · exact .inr h2
  | .ite _ _ _, _, _, _, _, _, h => by simp [go] at h
  | .block body, env, kt, st, _, _, h => by
    rcases go_alloc body _ _ _ h with h1 | ⟨_, h1⟩
    · exact .inl h1
    · cases h1
  | .loop _, _, _, _, _, _, h => by simp [go] at h
  | .exit n, env, _, _, _, _, h => absurd h (exitTail_noalloc env n [])
  | .scope ss' body, _, _, _, _, _, h => by
    simp only [go, List.cons.injEq, Cfg.Inst.alloc.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact .inl (List.sublist_append_left _ _)
  | .ret _, _, _, _, _, _, h => by simp [go] at h

theorem ki_alloc {F σ env k kt} (h : KI F σ env k kt) : ∀ {ss b}, kt.1 = .alloc ss :: b →
    ∃ s, StmtOK F env s ∧ ss.Sublist s.binders := by
  intro ss b hb
  induction h generalizing b with
  | top => cases hb
  | seq _ hs _ ih =>
    rcases go_alloc _ _ _ _ hb with h1 | ⟨_, h1⟩
    · exact ⟨_, hs, h1⟩
    · exact ih h1
  | block => cases hb
  | loop => cases hb
  | scope => cases hb
  | jump => cases hb

theorem mem_of_map_some {σ : Slots} {xs : List SlotId} {bs : List BlockId} (h : xs.map σ = bs.map some)
    {b : BlockId} (hb : b ∈ bs) : ∃ y ∈ xs, σ y = some b := by
  have : some b ∈ xs.map σ := h ▸ List.mem_map_of_mem hb
  simpa using this

/-- Every instance of the continuation's scopes is the instance of a
slot of an enclosing scope or of a parameter. -/
theorem ki_scopes {F σ env k kt} (h : KI F σ env k kt) :
    ∀ b ∈ k.scopes, ∃ y ∈ scopeSlots env ++ F.params.map (·.1), σ y = some b := by
  induction h with
  | top hm =>
    intro b hb
    simp only [Lc.Cont.scopes, List.append_nil] at hb
    obtain ⟨y, hy, he⟩ := mem_of_map_some hm hb
    exact ⟨y, by simp only [scopeSlots, List.nil_append]; exact hy, he⟩
  | seq _ _ _ ih => exact ih
  | block _ _ ih => exact fun b hb => by simpa [scopeSlots] using ih b hb
  | loop _ _ _ _ _ ih => exact fun b hb => by simpa [scopeSlots] using ih b hb
  | scope _ hm ih =>
    intro b hb
    simp only [Lc.Cont.scopes, List.mem_append] at hb
    rcases hb with hb | hb
    · obtain ⟨y, hy, he⟩ := mem_of_map_some hm hb
      exact ⟨y, by simp [scopeSlots, hy], he⟩
    · obtain ⟨y, hy, he⟩ := ih b hb
      refine ⟨y, ?_, he⟩
      simp only [scopeSlots, List.mem_append] at hy ⊢
      rcases hy with hy | hy <;> simp [hy]
  | jump _ _ _ ih => exact ih

/-- Distinct slots have distinct instances. -/
def SlotsInj (σ : Slots) : Prop := ∀ x y b, σ x = some b → σ y = some b → x = y

/-- At a related `alloc ss`, the slots are distinct and none has a live
instance, if distinct slots have distinct instances. -/
theorem rel_alloc {i T s} (h : Rel i T s) {ss body term a stk m}
    (he : T = .run (.alloc ss :: body) term a stk m) (hinj : SlotsInj a.slots) :
    ss.Nodup ∧ ∀ x ∈ ss, a.instances [x] = [] := by
  cases h with
  | @run t s₀ k a₀ stk₀ stk₀' m₀ env hck hsi hsuf hstk =>
    simp only [Cfg.State.run.injEq] at he
    obtain ⟨h1, -, rfl, -, -⟩ := he
    obtain ⟨kt, st, hk, hs, -, rfl⟩ := hsi
    obtain ⟨s', hs', hsub⟩ : ∃ s', StmtOK (lineariseFunc a₀.fn) env s' ∧ ss.Sublist s'.binders := by
      rcases go_alloc _ _ _ _ h1 with h2 | ⟨_, h2⟩
      · exact ⟨_, hs, h2⟩
      · exact ki_alloc hk h2
    refine ⟨hs'.nodup.sublist hsub, fun x hx => ?_⟩
    have hxb := hsub.subset hx
    simp only [Cfg.Act.instances, List.filterMap_cons, List.filterMap_nil]
    cases hσ : a₀.slots x with
    | none => simp [cact, hσ]
    | some b =>
      simp only [cact, hσ, List.filter_cons, List.filter_nil]
      split
      · rename_i hb
        obtain ⟨y, hy, hσy⟩ := ki_scopes hk b (of_decide_eq_true hb)
        have hxy := hinj x y b (by simpa [cact] using hσ) (by simpa [cact] using hσy)
        subst hxy
        rcases List.mem_append.1 hy with hy | hy
        · exact absurd hy (hs'.disj x hxb)
        · exact absurd hy (hs'.par x hxb)
      · rfl
  | wait => cases he
  | halted => cases he
  | envWrong => cases he
  | wrong => cases he

/-! ### Slot instances are new blocks -/

/-- Each slot instance of `a` is below `n`, and distinct slots have
distinct instances. -/
def ActOK (n : Nat) (a : Cfg.Act) : Prop := (∀ x b, a.slots x = some b → b < n) ∧ SlotsInj a.slots

theorem ActOK.mono {n n' : Nat} {a : Cfg.Act} (h : ActOK n a) (hn : n ≤ n') : ActOK n' a :=
  ⟨fun x b hx => Nat.lt_of_lt_of_le (h.1 x b hx) hn, h.2⟩

theorem actOK_slots {n : Nat} {a a' : Cfg.Act} (h : ActOK n a) (he : a'.slots = a.slots) : ActOK n a' := by
  unfold ActOK; rw [he]; exact h

theorem slotsOK_set {σ : Slots} {n : Nat} (h1 : ∀ x b, σ x = some b → b < n) (h2 : SlotsInj σ) (s : SlotId) :
    (∀ x b, Cfg.setSlot σ s n x = some b → b < n + 1) ∧ SlotsInj (Cfg.setSlot σ s n) := by
  refine ⟨fun x b hx => ?_, fun x y b hx hy => ?_⟩
  · unfold Cfg.setSlot at hx
    split at hx
    · cases hx; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 x b hx)
  · unfold Cfg.setSlot at hx hy
    split at hx <;> split at hy
    · subst_vars; rfl
    · cases hx; exact absurd (h1 y _ hy) (Nat.lt_irrefl _)
    · cases hy; exact absurd (h1 x _ hx) (Nat.lt_irrefl _)
    · exact h2 x y b hx hy

theorem allocSlots_ok {f : Cfg.Func} {σ : Slots} {m : Mem} {ss : List SlotId} {σ' : Slots} {m' : Mem}
    {bs : List BlockId} (h : Cfg.AllocSlots f σ m ss σ' m' bs) :
    (∀ x b, σ x = some b → b < m.next) → SlotsInj σ → (∀ x b, σ' x = some b → b < m'.next) ∧ SlotsInj σ' := by
  induction h with
  | nil => exact fun h1 h2 => ⟨h1, h2⟩
  | @cons σ m s ss d σ₁ m₁ bs _ _ _ ih =>
    intro h1 h2
    have := slotsOK_set h1 h2 s
    exact ih this.1 this.2

theorem bindParams_ok {f : Cfg.Func} {σ : Slots} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ' : Slots} {m' : Mem} {bs : List BlockId} (h : Cfg.BindParams f σ m ps vs σ' m' bs) :
    (∀ x b, σ x = some b → b < m.next) → SlotsInj σ → (∀ x b, σ' x = some b → b < m'.next) ∧ SlotsInj σ' := by
  induction h with
  | nil => exact fun h1 h2 => ⟨h1, h2⟩
  | @cons σ m s t ps v vs d m₂ σ₁ m₁ bs _ _ hS _ ih =>
    intro h1 h2
    have := slotsOK_set h1 h2 s
    have hn := (Bridge.LiveOwner.OwnK.initialise hS).next
    exact ih (fun x b hx => Nat.lt_of_lt_of_le (this.1 x b hx) hn) this.2

theorem start_ok {f : Cfg.Func} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ' : Slots} {m' : Mem} {bs : List BlockId} (h : Cfg.BindParams f (fun _ => none) m ps vs σ' m' bs)
    (u : Nat) (fn : Cfg.Func) : ActOK m'.next (Cfg.Act.start u fn σ' bs) :=
  bindParams_ok h (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

/-- The invariant: every activation's slot instances are below the
memory's next block identifier, distinct for distinct slots. -/
def SV : Cfg.State → Prop
  | .run _ _ a stk m => ActOK m.next a ∧ ∀ fr ∈ stk, ActOK m.next (frameAct fr)
  | .wait stk m => ∀ fr ∈ stk, ActOK m.next (frameAct fr)
  | _ => True

theorem stk_mono {stk : List Cfg.Frame} {n n' : Nat} (h : ∀ fr ∈ stk, ActOK n (frameAct fr)) (hn : n ≤ n') :
    ∀ fr ∈ stk, ActOK n' (frameAct fr) := fun fr hf => (h fr hf).mono hn

theorem stk_recordEv {stk : List Cfg.Frame} {n : Nat} (h : ∀ fr ∈ stk, ActOK n (frameAct fr)) (ev : Event) :
    ∀ fr ∈ Cfg.recordEv stk ev, ActOK n (frameAct fr) := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h => exact h
  | .pending .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h fr (List.mem_cons_of_mem _ hf)

theorem setDst_slots (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).slots = a.slots := by
  cases dst <;> rfl

open Bridge.LiveOwner in
theorem sv_step {gs : List Cfg.Unit} {E : EnvSpec} {s s' : Cfg.State × List Event} {l : Option Event}
    (hs : (Cfg.lts gs E).step s l s') (h : SV s.1) : SV s'.1 := by
  obtain ⟨s, lg⟩ := s
  obtain ⟨s', lg'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  dsimp only at hs h ⊢
  cases hs with
  | op _ hx =>
    have hn := (OwnK.instr hx).next
    exact ⟨h.1.mono hn, stk_mono h.2 hn⟩
  | opUB => trivial
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp _ =>
      have hn := (bindParams hbp).1.next
      refine ⟨start_ok hbp _ _, ?_⟩
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.mono hn
      · exact (h.2 fr hf).mono hn
    | _ =>
      rename_i hta _ hec
      have hn := ((OwnK.toAbiList hta).trans (OwnK.ofGrow (Bridge.exposeClosure_grow hec))).next
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.mono hn
      · exact (h.2 fr hf).mono hn
  | callUB => trivial
  | alloc hal =>
    have hn := (allocSlots hal).1.next
    exact ⟨allocSlots_ok hal h.1.1 h.1.2, stk_mono h.2 hn⟩
  | allocUB => trivial
  | @free ss body term a stk m =>
    have hn := (OwnK.freeAll m (a.instances ss)).next
    exact ⟨h.1.mono hn, stk_mono h.2 hn⟩
  | jump ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact ⟨actOK_slots h.1 rfl, h.2⟩
  | branch _ _ ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact ⟨actOK_slots h.1 rfl, h.2⟩
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | @retInternal r a dst body term a' stk m v =>
    have hn := (OwnK.freeAll m a.live).next
    refine ⟨actOK_slots ((h.2 _ (List.mem_cons_self ..)).mono hn) (setDst_slots ..), ?_⟩
    exact stk_mono (fun fr hf => h.2 fr (List.mem_cons_of_mem _ hf)) hn
  | retIndetUB => trivial
  | retOut _ _ hta hec =>
    have hn := (((OwnK.toAbiRet hta).trans (OwnK.freeAll _ _)).trans (OwnK.ofGrow (Bridge.exposeClosure_grow hec))).next
    exact stk_recordEv (stk_mono h.2 hn) _
  | retOutUB => trivial
  | retUB => trivial
  | extRet _ hops hor =>
    have hn := ((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).next
    refine ⟨actOK_slots ((h _ (List.mem_cons_self ..)).mono hn) (setDst_slots ..), ?_⟩
    exact stk_mono (fun fr hf => h fr (List.mem_cons_of_mem _ hf)) hn
  | callIn _ _ hops hoa hbp _ =>
    have hn := (((OwnK.envOps hops).trans (OwnK.ofAbiList hoa)).trans (bindParams hbp).1).next
    exact ⟨start_ok hbp _ _, stk_recordEv (stk_mono h hn) _⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle _ => exact h
  | envIdleBad _ => trivial
  | envStep _ hops =>
    have hn := (OwnK.envOps hops).next
    intro fr hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (h _ (List.mem_cons_self ..)).mono hn
    · exact (h fr (List.mem_cons_of_mem _ hf)).mono hn
  | envBad _ => trivial

theorem sv_star {gs : List Cfg.Unit} {E : EnvSpec} {s s' : Cfg.State × List Event} {tr : List Event}
    (hs : Star (Cfg.lts gs E) s tr s') (h : SV s.1) : SV s'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (sv_step h₁ h)

/-- **No `alloc` of the linearised units allocates a slot whose instance
is live, or a slot twice** (`Bridge.FreshAllocs'`), if every unit is
well formed. -/
theorem freshAllocs {us : List Lc.Unit} (hok : ∀ U ∈ us, Lc.Ok U) (E : EnvSpec) (m₀ : Mem) :
    Bridge.FreshAllocs' (us.map linearise) E m₀ := by
  intro tr ss body term a stk m lg h
  obtain ⟨i, s, hr⟩ := reach hok h (Rel.wait .nil)
  have hsv : SV (.run (.alloc ss :: body) term a stk m) := sv_star h (fun _ h => by cases h)
  exact rel_alloc hr rfl hsv.1.2

end VerifiedCC.Compile.Linearise
