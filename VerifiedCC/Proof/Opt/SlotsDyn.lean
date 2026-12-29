/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Slots
import VerifiedCC.IR.Cfg.DynOk

/-!
# A slot discipline and `Cfg.DynOk` give fresh dynamic allocations

Milestone 9, docs/design/VLA.md section 6. The slot discipline
(`Opt.SlotDisc`) treats `dynAlloc` and `alloca` as leaving its set
unchanged, and its invariant (`Disc`) claims only the static slots. A
dynamic slot's freshness comes from `Cfg.DynOk` instead: in every state
the linked units reach, a `dynAlloc s` of a declared slot finds the
current instance of `s` dead or absent (`freshDynAllocs`), and an
`alloca`'s new block, at the memory's `next`, is neither live nor any
slot's current instance (`freshAllocas`, from `Disc` alone).

The invariant (`ActDyn`), for each activation of a function with a
dynamic form, running or suspended, whose block continues with `body`
and `term`: for a stack map `σ` of `DynOkWith`, the edges of `term`
reach labels reachable from the entry, and there is a stack `S` from
which `body` steps (`DynOk.bodyStep`) to a stack at which `term` is well
formed (`DynOk.termOk`), such that every dynamic slot off `S` has no
live current instance. `dynAlloc s` needs `s` off `S` and pushes it; a
`free` pops the dynamic slots it frees; a jump enters its target at the
target's `σ`, the stack at the edge; a call starts at the entry, at the
empty stack, with no dynamic slot bound (the parameters are static,
`Cfg.FuncOk`). A function with no dynamic form has no dynamic slot, so
no `dynAlloc` of it can run.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem VerifiedCC.Compile.Opt
open VerifiedCC.C (Mem Event EnvSpec BlockId Val)
open VerifiedCC.Bridge.LiveOwner (OwnK)

/-- **A `dynAlloc` finds its slot dead**: in every execution of the
linked units from `m₀`, a `dynAlloc s` of a declared dynamic slot finds
no live current instance of `s`. -/
def FreshDynAllocs (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr s n dims body term a stk m log, Star (Cfg.lts gs E) (.wait [] m₀, []) tr
    (.run (.dynAlloc s n dims :: body) term a stk m, log) → (a.fn.dynDecl s).isSome → a.instances [s] = []

/-- **An `alloca`'s block is new**: in every execution from `m₀`, the
block an `alloca` takes (the memory's `next`, `allocDyn`) is not live and
is no slot's current instance. -/
def FreshAllocas (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr x n body term a stk m log, Star (Cfg.lts gs E) (.wait [] m₀, []) tr
    (.run (.alloca x n :: body) term a stk m, log) → m.next ∉ a.live ∧ ∀ y, a.slots y ≠ some m.next

/-! ## The stack along a block -/

section
variable {isD : SlotId → Bool} {fn : SymRef}

theorem bodyStep_cons {S S' : List SlotId} {i : Inst} {is : List Inst}
    (h : DynOk.bodyStep isD fn S (i :: is) = some S') :
    ∃ S₁, DynOk.instStep isD fn S i = some S₁ ∧ DynOk.bodyStep isD fn S₁ is = some S' := by
  simp only [DynOk.bodyStep, Option.bind_eq_some_iff] at h
  exact h

theorem instStep_keep {S S₁ : List SlotId} {i : Inst} (hi : i.isDyn = false ∧ ∀ ss, i ≠ .free ss)
    (h : DynOk.instStep isD fn S i = some S₁) : S₁ = S := by
  unfold DynOk.instStep at h
  split at h
  · cases i with
    | op => cases h; rfl
    | alloc => cases h; rfl
    | free ss => exact absurd rfl (hi.2 ss)
    | dynAlloc => simp [Inst.isDyn] at hi
    | alloca => simp [Inst.isDyn] at hi
    | callMem => cases h; rfl
    | endFull => cases h; rfl
  · cases h

theorem instStep_alloca {S S₁ : List SlotId} {x} {n}
    (h : DynOk.instStep isD fn S (.alloca x n) = some S₁) : S₁ = S := by
  unfold DynOk.instStep at h
  split at h
  · simp only at h; split at h <;> cases h; rfl
  · cases h

theorem instStep_dynAlloc {S S₁ : List SlotId} {s : SlotId} {n : Expr _} {dims : List (Expr .size)}
    (h : DynOk.instStep isD fn S (.dynAlloc s n dims) = some S₁) : s ∉ S ∧ S₁ = s :: S := by
  unfold DynOk.instStep at h
  split at h
  · simp only at h
    split at h
    · cases h
    · rename_i hc; cases h; exact ⟨fun hm => hc (List.elem_iff.2 hm), rfl⟩
  · cases h

theorem instStep_free {S S₁ : List SlotId} {ss : List SlotId}
    (h : DynOk.instStep isD fn S (.free ss) = some S₁) : ∀ x ∈ S, x ∉ S₁ → x ∈ ss := by
  unfold DynOk.instStep at h
  split at h
  · simp only at h
    split at h
    · rename_i hp
      cases h
      obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
      intro x hx hx'
      simp only [List.drop_left] at hx'
      rcases List.mem_append.1 hx with hx | hx
      · exact (List.mem_filter.1 hx).1
      · exact absurd hx hx'
    · cases h
  · cases h

end

/-! ## The invariant -/

/-- **The dynamic slots' invariant of an activation** whose block
continues with `body` and `term`. -/
def ActDyn (a : Act) (body : List Inst) (term : Term) : Prop :=
  a.fn.hasDyn = false ∨ ∃ σ, DynOkWith a.fn σ ∧ (∀ e ∈ term.edges, Reachable a.fn e.target) ∧
    ∃ S S', DynOk.bodyStep a.fn.isDynSlot a.fn.name S body = some S' ∧
      DynOk.termOk a.fn.isDynSlot a.fn.name σ S' term = true ∧ ∀ s ∈ a.fn.dynIds, s ∉ S → a.instances [s] = []

def FrameDyn : Frame → Prop
  | .internal _ body term a => ActDyn a body term
  | .pending _ _ _ _ _ body term a => ActDyn a body term

/-- **The invariant**: every activation, running or suspended. -/
def DynDisc : Cfg.State → Prop
  | .run body term a stk _ => ActDyn a body term ∧ ∀ fr ∈ stk, FrameDyn fr
  | .wait stk _ => ∀ fr ∈ stk, FrameDyn fr
  | _ => True

theorem dyns_nil_of_static {f : Func} (h : f.hasDyn = false) : f.dyns = [] := by
  simp only [Func.hasDyn, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
  exact h.1

theorem stkDyn_recordEv {stk : List Frame} (h : ∀ fr ∈ stk, FrameDyn fr) (ev : Event) :
    ∀ fr ∈ Cfg.recordEv stk ev, FrameDyn fr := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h _ (List.mem_cons_self ..)
    · exact stkDyn_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev fr hf
  | .pending .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h fr (List.mem_cons_of_mem _ hf)

/-- The invariant depends on an activation's function, slots and live
list only. -/
theorem ActDyn.congr {a a' : Act} {body term} (h : ActDyn a body term) (hf : a'.fn = a.fn)
    (hs : a'.slots = a.slots) (hl : a'.live = a.live) : ActDyn a' body term := by
  rcases h with h | ⟨σ, hσ, hr, S, S', hb, ht, hi⟩
  · exact .inl (hf ▸ h)
  · refine .inr ⟨σ, hf ▸ hσ, hf ▸ hr, S, S', hf ▸ hb, hf ▸ ht, fun s hs' hS => ?_⟩
    simp only [Act.instances, hs, hl]; exact hi s (hf ▸ hs') hS

theorem ActDyn.setDst {a : Act} {body term} (h : ActDyn a body term) (dst : Option ATemp) (v : Val) :
    ActDyn (a.setDst dst v) body term := by
  apply h.congr <;> cases dst <;> rfl

/-- An instruction that keeps the stack and the activation's slots and
live list. -/
theorem ActDyn.keep {a : Act} {i : Inst} {body term} (h : ActDyn a (i :: body) term)
    (hi : i.isDyn = false ∧ ∀ ss, i ≠ .free ss) : ActDyn a body term := by
  rcases h with h | ⟨σ, hσ, hr, S, S', hb, ht, hin⟩
  · exact .inl h
  · obtain ⟨S₁, h1, h2⟩ := bodyStep_cons hb
    cases instStep_keep hi h1
    exact .inr ⟨σ, hσ, hr, S, S', h2, ht, hin⟩

theorem reachable_succ {f : Func} {l : Label} (hl : Reachable f l) {b : Block} (hb : f.block l = some b)
    {e : Edge} (he : e ∈ b.term.edges) : Reachable f e.target := by
  obtain ⟨ls, hp⟩ := hl
  exact ⟨_, .step hp ⟨b, hb, e, he, rfl⟩⟩

/-- Entering a reachable block at the stack its `σ` gives. -/
theorem ActDyn.enter {a : Act} {σ : Label → List SlotId} (hσ : DynOkWith a.fn σ) {l : Label} (hl : Reachable a.fn l)
    {blk : Block} (hb : a.fn.block l = some blk) (hin : ∀ s ∈ a.fn.dynIds, s ∉ σ l → a.instances [s] = []) :
    ActDyn a blk.body blk.term := by
  have hok := hσ.blocks l blk hb hl
  unfold DynOk.blockOk at hok
  split at hok
  · rename_i S' hS'
    exact .inr ⟨σ, hσ, fun e he => reachable_succ hl hb he, σ l, S', hS', hok, hin⟩
  · cases hok

/-- A jump along an edge of the terminator to a block of the function. -/
theorem ActDyn.take {a : Act} {term : Term} {e : Edge} (h : ActDyn a [] term) (he : e ∈ term.edges)
    {blk : Block} (hb : a.fn.block e.target = some blk) (a' : Act) (hf : a'.fn = a.fn) (hs : a'.slots = a.slots)
    (hl : a'.live = a.live) : ActDyn a' blk.body blk.term := by
  apply ActDyn.congr (a := a) _ hf hs hl
  rcases h with h | ⟨σ, hσ, hr, S, S', hb', ht, hin⟩
  · -- No dynamic form: `ActDyn` holds by its first case.
    exact .inl h
  · simp only [DynOk.bodyStep, Option.some.injEq] at hb'
    subst hb'
    simp only [DynOk.termOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at ht
    have hσt : σ e.target = S := ht.1.2 e he
    exact ActDyn.enter hσ (hr e he) hb (hσt ▸ hin)

/-- A fresh activation, its parameters bound, at its entry block. -/
theorem start_dyn {fn : Func} (hfo : FuncOk fn) (hd : Cfg.DynOk fn) {u₀ : Nat} {m : Mem} {vs : List Val}
    {σ : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (hbp : Cfg.BindParams fn u₀ (fun _ => none) m fn.params vs σ m' bs)
    {eb : Block} (heb : fn.block fn.entry = some eb) (u : Nat) (L : List BlockId) (vf : Option C.VaFrame)
    (vs₀ : List Val) : ActDyn { Act.start u fn σ L vs₀ with va := vf } eb.body eb.term := by
  rcases hd with hd | ⟨-, σd, hσ⟩
  · exact .inl hd
  · obtain ⟨-, -, hsl⟩ := bindParams_fresh hbp
    refine ActDyn.enter (a := { Act.start u fn σ L vs₀ with va := vf }) hσ ⟨_, .refl⟩ heb fun s hs _ => ?_
    have hnp : s ∉ fn.params.map (·.1) := fun hp => by
      obtain ⟨p, hp', hps⟩ := List.mem_map.1 hp
      exact hfo.disjoint _ hs (hps ▸ hfo.params p hp')
    simp [Act.instances, Act.start, hsl s hnp]

/-! ## Preservation -/

variable {gs : List Cfg.Unit} {E : EnvSpec}

theorem funcIn_dynOk (hd : ∀ g ∈ gs, g.DynOk) {u : Nat} {sym : String} {fn : Func}
    (h : Cfg.funcIn gs u sym = some fn) : Cfg.DynOk fn := by
  unfold Cfg.funcIn at h
  split at h
  · rename_i g hgu
    exact hd g (List.mem_of_getElem? hgu) fn (List.mem_of_find?_eq_some h)
  · cases h

theorem callInTarget_dynOk (hd : ∀ g ∈ gs, g.DynOk) {m : Mem} {fa u : Nat} {fn : Func}
    (h : Cfg.CallInTarget gs m fa u fn) : Cfg.DynOk fn := by
  obtain ⟨_, _, _, _, _, _, _, _, hf, -⟩ := h
  exact funcIn_dynOk hd hf

/-- The invariant at the dynamic slots, after a step that keeps each
dynamic slot's instance and adds to the live list only blocks at or
above `n`, which bounds the slots' instances. -/
theorem dynIn_push {a a' : Act} {S : List SlotId} {n : Nat} (h2 : ∀ x c, a.slots x = some c → c < n)
    (hin : ∀ s ∈ a.fn.dynIds, s ∉ S → a.instances [s] = []) (hf : a'.fn = a.fn) (S' : List SlotId)
    (hS : ∀ s, s ∉ S' → s ∉ S) (hs : ∀ s ∈ a.fn.dynIds, s ∉ S' → a'.slots s = a.slots s)
    (hl : ∀ c ∈ a'.live, c ∈ a.live ∨ n ≤ c) :
    ∀ s ∈ a'.fn.dynIds, s ∉ S' → a'.instances [s] = [] := by
  intro s hsd hs'
  rw [hf] at hsd
  have hx := hin s hsd (hS s hs')
  simp only [Act.instances, List.filterMap_cons, List.filterMap_nil, hs s hsd hs'] at hx ⊢
  cases hσ : a.slots s with
  | none => rfl
  | some c =>
    rw [hσ] at hx
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq] at hx ⊢
    split at hx
    · cases hx
    · rename_i hnl
      simp only [ite_eq_right_iff, List.cons_ne_nil, imp_false]
      intro hc
      rcases hl c hc with e | e
      · exact hnl e
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h2 s c hσ) e)

open VerifiedCC.Bridge in
/-- **The invariant is kept by every step** of a state with the slot
discipline's invariant. -/
theorem dyn_step (hok : ∀ g ∈ gs, Cfg.Ok g) (hd : ∀ g ∈ gs, g.DynOk) {s s' : Cfg.State × List Event}
    {l : Option Event} (hs : (Cfg.lts gs E).step s l s') (hD : Disc s.1) (h : DynDisc s.1) : DynDisc s'.1 := by
  obtain ⟨s, lg⟩ := s
  obtain ⟨s', lg'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  dsimp only at hs h hD ⊢
  have nd : ∀ i : Instr, (Inst.op i).isDyn = false ∧ ∀ ss, Inst.op i ≠ .free ss :=
    fun _ => ⟨rfl, fun _ h => by cases h⟩
  cases hs with
  | op _ _ hx => exact ⟨(h.1.keep (nd _)).congr rfl rfl rfl, h.2⟩
  | opUB => trivial
  | vaArgPlacedUB => trivial
  | vol _ _ hx => exact ⟨(h.1.keep (nd _)).congr rfl rfl rfl, stkDyn_recordEv h.2 _⟩
  | atomVol _ _ hx => exact ⟨(h.1.keep (nd _)).congr rfl rfl rfl, stkDyn_recordEv h.2 _⟩
  | volUB => trivial
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ hbp _ heb =>
      refine ⟨start_dyn (funcIn_ok hok hf) (funcIn_dynOk hd hf) hbp heb _ _ _ _, ?_⟩
      intro fr hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact h.1.keep (nd _)
      · exact h.2 fr hf'
    | placeRefused => trivial
    | _ =>
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.keep (nd _)
      · exact h.2 fr hf
  | callUB => trivial
  | @callMem dst f sig n al args body term a stk m l s hc =>
    have hk : ∀ bt, ActDyn (a.withRes dst bt) body term := fun _ =>
      (h.1.keep ⟨rfl, fun _ h => by cases h⟩).congr rfl rfl rfl
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ _ _ _ hbp heb =>
      refine ⟨start_dyn (funcIn_ok hok hf) (funcIn_dynOk hd hf) hbp heb _ _ none _, ?_⟩
      intro fr hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact hk _
      · exact h.2 fr hf'
    | external =>
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact hk _
      · exact h.2 fr hf
    | placeRefused => trivial
    | placeMemRefused => trivial
  | callMemUB => trivial
  | endFull => exact ⟨(h.1.keep ⟨rfl, fun _ h => by cases h⟩).congr rfl rfl rfl, h.2⟩
  | @alloc ss body term a stk m σ m' bs hal =>
    obtain ⟨hge, -, hsl⟩ := allocSlots_fresh hal
    obtain ⟨-, h2, -, -, -, h6⟩ := hD.1
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | ⟨σd, hσ, hr, S, S', hb, ht, hin⟩
    · exact .inl h1
    · obtain ⟨S₁, h1, hb₁⟩ := bodyStep_cons hb
      cases instStep_keep ⟨rfl, fun _ h => by cases h⟩ h1
      refine .inr ⟨σd, hσ, hr, S, S', hb₁, ht, dynIn_push h2 hin (by rfl) S (fun _ => id) (fun x hx _ => ?_) (fun c hc => ?_)⟩
      · exact hsl x fun hxs => h6 _ List.mem_cons_self x (by simpa [Inst.allocSlots] using hxs) hx
      · rcases List.mem_append.1 hc with hc | hc
        · exact .inr (hge c hc)
        · exact .inl hc
  | allocUB => trivial
  | @free ss body term a stk m =>
    obtain ⟨-, -, -, h4, -⟩ := hD.1
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | ⟨σd, hσ, hr, S, S', hb, ht, hin⟩
    · exact .inl h1
    · obtain ⟨S₁, h1, hb₁⟩ := bodyStep_cons hb
      have hfr := instStep_free h1
      have hlive : Cfg.eraseEach a.live (a.instances ss) = a.live.filter (· ∉ a.instances ss) :=
        Compile.Linearise.eraseEach_nodup _ h4
      refine .inr ⟨σd, hσ, hr, S₁, S', hb₁, ht, fun x hx hx₁ => ?_⟩
      show ([x].filterMap a.slots).filter (· ∈ Cfg.eraseEach a.live (a.instances ss)) = []
      rw [hlive]
      cases hσx : a.slots x with
      | none => simp [hσx]
      | some b =>
        have key : ¬ (b ∈ a.live ∧ b ∉ a.instances ss) := by
          rintro ⟨hbl, hbi⟩
          by_cases hxS : x ∈ S
          · apply hbi
            simp only [Act.instances, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
            exact ⟨⟨x, hfr x hxS hx₁, hσx⟩, hbl⟩
          · have := hin x hx hxS
            simp [Act.instances, hσx, hbl] at this
        simp only [List.filterMap_cons, hσx, List.filterMap_nil, List.filter_cons, List.filter_nil,
          List.mem_filter, decide_eq_true_eq]
        rw [if_neg key]
  | @dynAlloc s n dims body term a stk m sz d ds t _ hdd _ _ _ =>
    obtain ⟨-, h2, -, -, -⟩ := hD.1
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | ⟨σd, hσ, hr, S, S', hb, ht, hin⟩
    · exact .inl h1
    · obtain ⟨S₁, h1, hb₁⟩ := bodyStep_cons hb
      obtain ⟨-, rfl⟩ := instStep_dynAlloc h1
      refine .inr ⟨σd, hσ, hr, s :: S, S', hb₁, ht, dynIn_push h2 hin (by rfl) _
        (fun x hx hxS => hx (List.mem_cons_of_mem _ hxS)) (fun x _ hx => ?_) (fun c hc => ?_)⟩
      · show Cfg.setSlot a.slots s _ x = _
        have hxs : x ≠ s := fun e => hx (e ▸ List.mem_cons_self ..)
        simp only [Cfg.setSlot, if_neg hxs]
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr (Nat.le_refl _)
        · exact .inl hc
  | dynAllocUB => trivial
  | @alloca x n body term a stk m sz _ _ =>
    obtain ⟨-, h2, -, -, -⟩ := hD.1
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | ⟨σd, hσ, hr, S, S', hb, ht, hin⟩
    · exact .inl h1
    · obtain ⟨S₁, h1, hb₁⟩ := bodyStep_cons hb
      cases instStep_alloca h1
      refine .inr ⟨σd, hσ, hr, S, S', hb₁, ht, dynIn_push h2 hin (by rfl) S (fun _ => id) (fun _ _ _ => rfl)
        (fun c hc => ?_)⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact .inl hc
      · rw [List.mem_singleton.1 hc]; exact .inr (Nat.le_refl _)
  | allocaUB => trivial
  | jump ht =>
    obtain ⟨hb, vs, -, -, rfl⟩ := ht
    exact ⟨h.1.take (List.mem_singleton_self _) hb _ rfl rfl rfl, h.2⟩
  | @branch w s' c t f a stk m v b blk a' _ _ ht =>
    obtain ⟨hb, vs, -, -, rfl⟩ := ht
    have he : (if b then t else f) ∈ (Term.branch c t f).edges := by
      cases b <;> simp [Term.edges]
    exact ⟨h.1.take he hb _ rfl rfl rfl, h.2⟩
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | @retInternal r first a dst body term a' stk m v =>
    have hfr := h.2 _ (List.mem_cons_self ..)
    exact ⟨ActDyn.setDst hfr dst v, fun fr hf => h.2 fr (List.mem_cons_of_mem _ hf)⟩
  | retIndetUB => trivial
  | retOut _ _ hta hec => exact stkDyn_recordEv h.2 _
  | retOutRefused => trivial
  | retOutUB => trivial
  | retUB => trivial
  | trap => trivial
  | extRet hops hor =>
    have hfr := h _ (List.mem_cons_self ..)
    exact ⟨ActDyn.setDst hfr _ _, fun fr hf => h fr (List.mem_cons_of_mem _ hf)⟩
  | callIn _ hct hops hoa hbp heb =>
    exact ⟨start_dyn (callInTarget_ok hok hct) (callInTarget_dynOk hd hct) hbp heb _ _ none _, stkDyn_recordEv h _⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact h
  | envStep hops =>
    intro fr hf
    rcases List.mem_cons.1 hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h fr (List.mem_cons_of_mem _ hf)
  | envBad _ => trivial

theorem dyn_star (hok : ∀ g ∈ gs, Cfg.Ok g) (hg : ∀ g ∈ gs, SlotDisc g) (hd : ∀ g ∈ gs, g.DynOk)
    {s s' : Cfg.State × List Event} {tr : List Event} (hs : Star (Cfg.lts gs E) s tr s') (h : Disc s.1 ∧ DynDisc s.1) :
    Disc s'.1 ∧ DynDisc s'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih ⟨disc_step hok hg h₁ h.1, dyn_step hok hd h₁ h.1 h.2⟩

/-- **A slot discipline and `Cfg.DynOk` of every unit give fresh dynamic
allocations** (docs/design/VLA.md section 6): in every execution of the
linked units, from any startup memory, in any environment, a `dynAlloc`
of a declared slot finds no live current instance of it. -/
theorem freshDynAllocs (hok : ∀ g ∈ gs, Cfg.Ok g) (hg : ∀ g ∈ gs, SlotDisc g) (hd : ∀ g ∈ gs, g.DynOk)
    (E : EnvSpec) (m₀ : Mem) : FreshDynAllocs gs E m₀ := by
  intro tr s n dims body term a stk m lg h hdd
  obtain ⟨d, hdd⟩ := Option.isSome_iff_exists.1 hdd
  have hsd := mem_dynIds_of_dynDecl hdd
  obtain ⟨-, h1, -⟩ := dyn_star (s := (.wait [] m₀, [])) hok hg hd h (by simp [Disc, DynDisc])
  rcases h1 with h1 | ⟨σ, -, -, S, S', hb, -, hin⟩
  · simp [Func.dynIds, dyns_nil_of_static h1] at hsd
  · obtain ⟨S₁, h1, -⟩ := bodyStep_cons hb
    exact hin s hsd (instStep_dynAlloc h1).1

/-- **A slot discipline gives fresh `alloca` blocks**: in every execution
of the linked units, the block an `alloca` takes is neither live nor any
slot's current instance. -/
theorem freshAllocas (hok : ∀ g ∈ gs, Cfg.Ok g) (hg : ∀ g ∈ gs, SlotDisc g) (E : EnvSpec) (m₀ : Mem) :
    FreshAllocas gs E m₀ := by
  intro tr x n body term a stk m lg h
  obtain ⟨⟨-, h2, h3, -⟩, -⟩ := disc_star (s := (.wait [] m₀, [])) hok hg h (by simp [Disc])
  exact ⟨fun hm => Nat.lt_irrefl _ (h3 _ hm), fun y hy => Nat.lt_irrefl _ (h2 y _ hy)⟩

end VerifiedCC.Proof.Opt
