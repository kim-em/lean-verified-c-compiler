/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Slots
import VerifiedCC.Proof.Linearise.SV

/-!
# A slot discipline gives fresh allocations

docs/design/OPT.md, section 2.2. `freshAllocs_of_slotDisc`: if every unit
of a link has a slot discipline (`Opt.SlotDisc`), then in every state the
linked program reaches, from any startup memory and in any environment,
an `alloc` names distinct slots none of whose current binding is in the
activation's live list (`Bridge.FreshAllocs'`: `a.instances ss = []`).
An older instance of a slot rebound by a second parameter of the same
slot could stay live; `Cfg.Ok.paramsNodup` excludes that case from
`Pre`, and the theorem does not need it. The proof is an invariant of the linked
program's own executions (`Disc`), with no reference to a source
program, so it holds of the output of a pass that removes undefined
behaviour (whose later states may have no reachable source state to
inherit freshness from).

The invariant (`ActDisc`), for each activation, running or suspended,
whose block continues with `body` and `term`: for some annotation `A`
checked of its function, and some set `D` from which the rest of the
block respects `A`, every slot outside `D` has its current binding
absent from the live list; the
live list has no duplicates, and its instances and the slots' current
instances are below the memory's next block identifier, which
allocation takes. So `alloc ss` with `ss` outside `D` finds none of
`ss` live; `alloc ss` adds the slots `ss` to `D` and their new
instances, which are new blocks, to the live list; `free ss` removes
the slots' instances from the live list (and `ss` from `D`); a jump to a label
enters a set its annotation includes, and a call or a call in starts
at the entry, whose set includes the parameter slots, the only slots
`BindParams` gives an instance.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Sem VerifiedCC.Compile.Opt
open VerifiedCC.C (Mem Event EnvSpec BlockId Val)
open VerifiedCC.Bridge (frameAct)
open VerifiedCC.Bridge.LiveOwner (OwnK)

/-! ## Facts about allocation -/

theorem eraseEach_nodup' : ∀ {l : List BlockId} (r : List BlockId), l.Nodup → Cfg.eraseEach l r = l.filter (· ∉ r)
  | l, [], _ => by simp only [Cfg.eraseEach]; exact (List.filter_eq_self.2 fun x _ => by simp).symm
  | l, b :: bs, hn => by
    simp only [Cfg.eraseEach]
    rw [eraseEach_nodup' bs (hn.erase b), List.Nodup.erase_eq_filter hn, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h1 : x = b <;> by_cases h2 : x ∈ bs <;> simp [h1, h2]

theorem setSlot_ne {σ : SlotId → Option BlockId} {s x : SlotId} {b : BlockId} (h : x ≠ s) :
    Cfg.setSlot σ s b x = σ x := by
  simp [Cfg.setSlot, h]

/-- `AllocSlots`: the blocks it takes are distinct and at or above the
memory's `next` (not otherwise known to be absent from `m`: that is the
activation invariant's job, from `next` bounding the live blocks); the
other slots keep their instances. -/
theorem allocSlots_fresh {f : Func} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f σ m ss σ' m' bs) :
    (∀ b ∈ bs, m.next ≤ b) ∧ bs.Nodup ∧ ∀ x, x ∉ ss → σ' x = σ x := by
  induction h with
  | nil => exact ⟨fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl⟩
  | @cons σ m s ss d σ₁ m₁ bs _ _ hrest ih =>
    obtain ⟨hge, hnd, hsl⟩ := ih
    refine ⟨fun b hb => ?_, ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (hge b hb)
    · exact List.nodup_cons.2 ⟨fun hm => Nat.not_succ_le_self _ (hge _ hm), hnd⟩
    · simp only [List.mem_cons, not_or] at hx
      rw [hsl x hx.2, setSlot_ne hx.1]

/-- `BindParams`: as `allocSlots_fresh`, for the parameter slots. -/
theorem bindParams_fresh {f : Func} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f σ m ps vs σ' m' bs) :
    (∀ b ∈ bs, m.next ≤ b) ∧ bs.Nodup ∧ ∀ x, x ∉ ps.map (·.1) → σ' x = σ x := by
  induction h with
  | nil => exact ⟨fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl⟩
  | @cons σ m s t ps v vs d m₂ σ₁ m₁ bs _ _ hS _ ih =>
    obtain ⟨hge, hnd, hsl⟩ := ih
    have hn := (OwnK.initialise hS).next
    refine ⟨fun b hb => ?_, ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans hn (hge b hb))
    · exact List.nodup_cons.2 ⟨fun hm => Nat.not_succ_le_self _ (Nat.le_trans hn (hge _ hm)), hnd⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [hsl x hx.2, setSlot_ne hx.1]

theorem allocSlots_bound {f : Func} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f σ m ss σ' m' bs) :
    (∀ x b, σ x = some b → b < m.next) → ∀ x b, σ' x = some b → b < m'.next := by
  induction h with
  | nil => exact id
  | @cons σ m s ss d σ₁ m₁ bs _ _ _ ih =>
    intro h1
    apply ih
    intro x b hx
    unfold Cfg.setSlot at hx
    split at hx
    · cases hx; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 x b hx)

/-! ## The invariant -/

/-- **The slot discipline's invariant of an activation** whose block
continues with `body` and `term`, below block identifier `n`. -/
def ActDisc (n : Nat) (a : Act) (body : List Inst) (term : Term) : Prop :=
  (∃ A, funcOk a.fn A = true ∧ ∃ D, tailOk A D body term = true ∧ ∀ s, s ∉ D → a.instances [s] = []) ∧
    (∀ x b, a.slots x = some b → b < n) ∧ (∀ b ∈ a.live, b < n) ∧ a.live.Nodup

def FrameDisc (n : Nat) : Frame → Prop
  | .internal _ body term a => ActDisc n a body term
  | .pending _ _ _ _ _ body term a => ActDisc n a body term

/-- **The invariant**: every activation, running or suspended. -/
def Disc : State → Prop
  | .run body term a stk m => ActDisc m.next a body term ∧ ∀ fr ∈ stk, FrameDisc m.next fr
  | .wait stk m => ∀ fr ∈ stk, FrameDisc m.next fr
  | _ => True

theorem ActDisc.mono {n n' : Nat} {a : Act} {body term} (h : ActDisc n a body term) (hn : n ≤ n') :
    ActDisc n' a body term :=
  ⟨h.1, fun x b hx => Nat.lt_of_lt_of_le (h.2.1 x b hx) hn, fun b hb => Nat.lt_of_lt_of_le (h.2.2.1 b hb) hn, h.2.2.2⟩

theorem FrameDisc.mono {n n' : Nat} {fr : Frame} (h : FrameDisc n fr) (hn : n ≤ n') : FrameDisc n' fr := by
  cases fr <;> exact ActDisc.mono h hn

theorem stk_mono {stk : List Frame} {n n' : Nat} (h : ∀ fr ∈ stk, FrameDisc n fr) (hn : n ≤ n') :
    ∀ fr ∈ stk, FrameDisc n' fr := fun fr hf => (h fr hf).mono hn

theorem stk_recordEv {stk : List Frame} {n : Nat} (h : ∀ fr ∈ stk, FrameDisc n fr) (ev : Event) :
    ∀ fr ∈ Cfg.recordEv stk ev, FrameDisc n fr := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h _ (List.mem_cons_self ..)
    · exact stk_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev fr hf
  | .pending .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h fr (List.mem_cons_of_mem _ hf)

/-- The invariant depends on an activation's function, slots and live
list only. -/
theorem ActDisc.congr {n : Nat} {a a' : Act} {body term} (h : ActDisc n a body term) (hf : a'.fn = a.fn)
    (hs : a'.slots = a.slots) (hl : a'.live = a.live) : ActDisc n a' body term := by
  obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4⟩ := h
  refine ⟨⟨A, hf ▸ hA, D, hD, fun s hs' => ?_⟩, hs ▸ h2, hl ▸ h3, hl ▸ h4⟩
  simp only [Act.instances, hs, hl]; exact hi s hs'

theorem ActDisc.setDst {n : Nat} {a : Act} {body term} (h : ActDisc n a body term) (dst : Option ATemp) (v : Val) :
    ActDisc n (a.setDst dst v) body term := by
  apply h.congr <;> cases dst <;> rfl

/-- The block's own instruction other than `alloc` and `free` keeps the
set. -/
theorem ActDisc.op {n : Nat} {a : Act} {i : Instr} {body term} (h : ActDisc n a (.op i :: body) term) :
    ActDisc n a body term := by
  obtain ⟨⟨A, hA, D, hD, hi⟩, h2⟩ := h
  exact ⟨⟨A, hA, D, by simpa [tailOk] using hD, hi⟩, h2⟩

theorem mem_of_lookup' {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β},
    xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, l, b, h => by
    by_cases hk : l = k
    · subst hk; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · have : (l == k) = false := by simpa using hk
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup' h)

theorem funcOk_block {f : Func} {A : Label → List SlotId} (h : funcOk f A = true) {l : Label} {blk : Block}
    (hb : f.block l = some blk) : tailOk A (A l) blk.body blk.term = true := by
  simp only [funcOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 _ (mem_of_lookup' hb)

theorem funcOk_params {f : Func} {A : Label → List SlotId} (h : funcOk f A = true) :
    ∀ x ∈ f.params.map (·.1), x ∈ A f.entry := by
  simp only [funcOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h.1 p hp

/-- A jump along an edge of the terminator to a block of the function. -/
theorem ActDisc.take {n : Nat} {a : Act} {term : Term} {e : Edge} (h : ActDisc n a [] term) (he : e ∈ term.edges)
    {blk : Block} (hb : a.fn.block e.target = some blk) (a' : Act) (hf : a'.fn = a.fn) (hs : a'.slots = a.slots)
    (hl : a'.live = a.live) : ActDisc n a' blk.body blk.term := by
  obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4⟩ := h
  have hsub : ∀ s ∈ D, s ∈ A e.target := by
    simp only [tailOk, List.all_eq_true, decide_eq_true_eq] at hD
    exact hD e he
  refine ⟨⟨A, hf ▸ hA, A e.target, ?_, fun s hs' => ?_⟩, hs ▸ h2, hl ▸ h3, hl ▸ h4⟩
  · exact funcOk_block hA hb
  · simp only [Act.instances, hs, hl]
    exact hi s fun hd => hs' (hsub s hd)

/-- A fresh activation of a function with a slot discipline, its
parameters bound, at its entry block. -/
theorem start_disc {fn : Func} (hfn : FuncDisc fn) {m : Mem} {vs : List Val} {σ : SlotId → Option BlockId}
    {m' : Mem} {bs : List BlockId} (hbp : Cfg.BindParams fn (fun _ => none) m fn.params vs σ m' bs)
    {eb : Block} (heb : fn.block fn.entry = some eb) (u : Nat) :
    ActDisc m'.next (Act.start u fn σ bs) eb.body eb.term := by
  obtain ⟨A, hA⟩ := hfn
  obtain ⟨-, hnd, hsl⟩ := bindParams_fresh hbp
  have hok := Compile.Linearise.start_ok hbp u fn
  refine ⟨⟨A, hA, A fn.entry, funcOk_block hA heb, fun s hs => ?_⟩, hok.1, fun b hb => ?_, hnd⟩
  · have : σ s = none := by
      rw [hsl s fun hp => hs (funcOk_params hA s hp)]
    simp [Act.instances, Act.start, this]
  · exact ((VerifiedCC.Bridge.LiveOwner.bindParams hbp).2 b hb).1

/-! ## Preservation -/

variable {gs : List Cfg.Unit} {E : EnvSpec}

theorem funcIn_disc (hg : ∀ g ∈ gs, SlotDisc g) {u : Nat} {sym : String} {fn : Func}
    (h : Cfg.funcIn gs u sym = some fn) : FuncDisc fn := by
  unfold Cfg.funcIn at h
  split at h
  · rename_i g hgu
    exact hg g (List.mem_of_getElem? hgu) fn (List.mem_of_find?_eq_some h)
  · cases h

theorem callInTarget_disc (hg : ∀ g ∈ gs, SlotDisc g) {m : Mem} {fa u : Nat} {fn : Func}
    (h : Cfg.CallInTarget gs m fa u fn) : FuncDisc fn := by
  obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := h
  exact funcIn_disc hg hf

open VerifiedCC.Bridge in
/-- **The invariant is kept by every step.** -/
theorem disc_step (hg : ∀ g ∈ gs, SlotDisc g) {s s' : Cfg.State × List Event} {l : Option Event}
    (hs : (Cfg.lts gs E).step s l s') (h : Disc s.1) : Disc s'.1 := by
  obtain ⟨s, lg⟩ := s
  obtain ⟨s', lg'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  dsimp only at hs h ⊢
  cases hs with
  | op _ hx =>
    have hn := (OwnK.instr hx).next
    exact ⟨(h.1.op.congr rfl rfl rfl).mono hn, stk_mono h.2 hn⟩
  | opUB => trivial
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ hf _ _ hbp heb =>
      have hn := (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1.next
      refine ⟨start_disc (funcIn_disc hg hf) hbp heb _, ?_⟩
      intro fr hf'
      rcases List.mem_cons.1 hf' with rfl | hf'
      · exact h.1.op.mono hn
      · exact (h.2 fr hf').mono hn
    | _ =>
      rename_i hta _ hec
      have hn := ((OwnK.toAbiList hta).trans (OwnK.ofGrow (Bridge.exposeClosure_grow hec))).next
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.op.mono hn
      · exact (h.2 fr hf).mono hn
  | callUB => trivial
  | @alloc ss body term a stk m σ m' bs hal =>
    have hk := VerifiedCC.Bridge.LiveOwner.allocSlots hal
    have hn := hk.1.next
    obtain ⟨hge, hnd, hsl⟩ := allocSlots_fresh hal
    obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4⟩ := h.1
    simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
    obtain ⟨⟨-, -⟩, hD⟩ := hD
    refine ⟨⟨⟨A, hA, ss ++ D, hD, fun x hx => ?_⟩, allocSlots_bound hal h2, ?_, ?_⟩,
      stk_mono h.2 hn⟩
    · simp only [List.mem_append, not_or] at hx
      have hx' := hi x hx.2
      simp only [Act.instances, List.filterMap_cons, List.filterMap_nil] at hx' ⊢
      rw [hsl x hx.1]
      cases hσ : a.slots x with
      | none => rfl
      | some b =>
        rw [hσ] at hx'
        have hb : b < m.next := h2 x b hσ
        simp only [List.filter_cons, List.filter_nil] at hx' ⊢
        split at hx'
        · cases hx'
        · rename_i hnl
          have : b ∉ bs := fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb (hge b hm))
          simp_all
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact (hk.2 b hb).1
      · exact Nat.lt_of_lt_of_le (h3 b hb) hn
    · refine List.nodup_append.2 ⟨hnd, h4, fun x hx y hy hxy => ?_⟩
      subst hxy
      exact absurd (hge x hx) (Nat.not_le.2 (h3 x hy))
  | allocUB => trivial
  | @free ss body term a stk m =>
    have hn := (OwnK.freeAll m (a.instances ss)).next
    obtain ⟨⟨A, hA, D, hD, hi⟩, h2, h3, h4⟩ := h.1
    have hlive : Cfg.eraseEach a.live (a.instances ss) = a.live.filter (· ∉ a.instances ss) :=
      eraseEach_nodup' _ h4
    refine ⟨⟨⟨A, hA, D.filter (· ∉ ss), by simpa [tailOk] using hD, fun x hx => ?_⟩, ?_, ?_, ?_⟩, stk_mono h.2 hn⟩
    · cases hσ : a.slots x with
      | none => simp [Act.instances, hσ]
      | some b =>
        have hb : b ∉ Cfg.eraseEach a.live (a.instances ss) := by
          rw [hlive]
          intro hm
          obtain ⟨hbl, hbi⟩ := List.mem_filter.1 hm
          simp only [decide_eq_true_eq] at hbi
          by_cases hD' : x ∈ D
          · have hss : x ∈ ss := Classical.byContradiction fun hss =>
              hx (List.mem_filter.2 ⟨hD', by simp [hss]⟩)
            apply hbi
            simp only [Act.instances, List.mem_filter, List.mem_filterMap, decide_eq_true_eq]
            exact ⟨⟨x, hss, hσ⟩, hbl⟩
          · have hx' := hi x hD'
            simp [Act.instances, hσ, hbl] at hx'
        generalize Cfg.eraseEach a.live (a.instances ss) = L at hb ⊢
        simp [Act.instances, hσ, hb]
    · exact fun x b hx => Nat.lt_of_lt_of_le (h2 x b hx) hn
    · intro b hb
      have hb' : b ∈ a.live.filter (· ∉ a.instances ss) := hlive ▸ hb
      exact Nat.lt_of_lt_of_le (h3 b (List.mem_filter.1 hb').1) hn
    · show (Cfg.eraseEach a.live (a.instances ss)).Nodup
      rw [hlive]; exact h4.filter _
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
  | @retInternal r a dst body term a' stk m v =>
    have hn := (OwnK.freeAll m a.live).next
    have hfr := h.2 _ (List.mem_cons_self ..)
    exact ⟨(ActDisc.setDst hfr dst v).mono hn, stk_mono (fun fr hf => h.2 fr (List.mem_cons_of_mem _ hf)) hn⟩
  | retIndetUB => trivial
  | retOut _ _ hta hec =>
    have hn := (((OwnK.toAbiRet hta).trans (OwnK.freeAll _ _)).trans (OwnK.ofGrow (Bridge.exposeClosure_grow hec))).next
    exact stk_recordEv (stk_mono h.2 hn) _
  | retOutUB => trivial
  | retUB => trivial
  | trap => trivial
  | extRet hops hor =>
    have hn := ((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).next
    have hfr := h _ (List.mem_cons_self ..)
    exact ⟨(ActDisc.setDst hfr _ _).mono hn, stk_mono (fun fr hf => h fr (List.mem_cons_of_mem _ hf)) hn⟩
  | callIn _ hct hops hoa hbp heb =>
    have hn := (((OwnK.envOps hops).trans (OwnK.ofAbiList hoa)).trans (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1).next
    exact ⟨start_disc (callInTarget_disc hg hct) hbp heb _, stk_recordEv (stk_mono h hn) _⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact h
  | envStep hops =>
    have hn := (OwnK.envOps hops).next
    intro fr hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (h _ (List.mem_cons_self ..)).mono hn
    · exact (h fr (List.mem_cons_of_mem _ hf)).mono hn
  | envBad _ => trivial

theorem disc_star (hg : ∀ g ∈ gs, SlotDisc g) {s s' : Cfg.State × List Event} {tr : List Event}
    (hs : Star (Cfg.lts gs E) s tr s') (h : Disc s.1) : Disc s'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (disc_step hg h₁ h)

/-- **A slot discipline of every unit gives fresh allocations**
(docs/design/OPT.md, section 2.2): in every execution of the linked
units, from any startup memory, in any environment, an `alloc` names
distinct slots, none whose current binding is in the activation's live
list. -/
theorem freshAllocs_of_slotDisc (hg : ∀ g ∈ gs, SlotDisc g) (E : EnvSpec) (m₀ : Mem) :
    Bridge.FreshAllocs' gs E m₀ := by
  intro tr ss body term a stk m lg h
  have hd : Disc (Cfg.State.run (.alloc ss :: body) term a stk m) :=
    disc_star (s := (.wait [] m₀, [])) hg h (by simp [Disc])
  obtain ⟨⟨⟨A, -, D, hD, hi⟩, -⟩, -⟩ := hd
  simp only [tailOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hD
  obtain ⟨⟨hnd, hout⟩, -⟩ := hD
  exact ⟨hnd, fun x hx => hi x (by simpa using hout x hx)⟩

end VerifiedCC.Proof.Opt
