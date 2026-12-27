/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.KeepsOn
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.CallStmt
import TrackerTheorems.VCG.CallAsg
import TrackerTheorems.VCG.HeapIte

/-!
# The frame across an internal call

A call's effect on the caller's memory is `KeepsOn M M' bs cs`
(`Logic/KeepsOn.lean`, v17's `CallFrame`): only the blocks `bs` are
written, and those stay the same objects; the new blocks are the
environment's heap or dead and private. After such a call the caller's
frame holds again (`FrB.overwrite`): its ghost memories are overlaid with
the written blocks (`overlay`), and the slots whose block was written
forget their values (`forget`). This is stated only at `FrB true`, the
heap mode, since a `Keeps` link (`FrB false`) cannot take a callee's live
heap blocks. Every caller of a callee that may call `malloc` is at the
heap mode.

The statement rules over the frame (`reach_vcg_callGStmt`,
`reach_vcg_retCallG`, `reach_vcg_initCallG`) are `CallStmt.lean`'s rules
with the frame carried, and `reach_vcg_asgCallG` (in any context `c`) and
`reach_vcg_asgCallGStmt` are `CallAsg.lean`'s `x = f(…)` rules so. Their premise `hPK` asks for the callee's
postcondition to give a `KeepsOn` for the blocks `bs` the call may write,
for some constraints (v16's `ChangesOnly m M bs` is `∃ cs, CallFrame m M bs cs`).
Each continuation gets the postcondition, the `KeepsOn` and the frame
again, the slots of the blocks `bs` forgotten. A callee proves its `KeepsOn` from its own frame's return
(`FrB.ret` at the heap mode gives `KeepsH`; `KeepsOn.of_keepsH`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- **A call that writes no block of its caller**: its frame's return
(`KeepsH`) is a `KeepsOn` with nothing written. -/
theorem KeepsOn.of_keepsH {m M : Mem} (h : KeepsH m M) : KeepsOn m M [] [] where
  next_le := h.next_le
  old b hb _ := h.old b hb
  shape _ hb := by cases hb
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  choice i v hv := by rw [h.choice.1]; exact hv
  rep i j e := by rw [h.choice.2]; exact e
  choiceKept i c e := by simp only [Mem.choiceOf, h.choice.1, h.choice.2]; exact e
  cons := by
    have e := congrArg Mem.constraints h.rest; simp only [keepRest] at e; simp [e]
  rest := by
    have e := h.rest
    have hc := congrArg Mem.constraints e
    have ha := congrArg Mem.ambChoice e
    cases m; cases M
    simp only [keepRest, callRest, Mem.mk.injEq] at e hc ha ⊢
    simp_all

/-- A call that keeps every block (`Keeps`) writes none. -/
theorem KeepsOn.of_keeps {m M : Mem} (h : Keeps m M) : KeepsOn m M [] [] :=
  KeepsOn.of_keepsH (KeepsH.of_keeps h)

theorem BlkShape.setBytes_left {blk : Block} {off : Nat} {bs : List AByte} {n : Option Block}
    (h : BlkShape (some (Mem.setBytes blk off bs)) n) : BlkShape (some blk) n := by
  obtain ⟨b', rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨b', rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  simpa [Mem.setBytes, EnvHeap] using h10

theorem BlkShape.setBytes (blk : Block) (off : Nat) (bs : List AByte) :
    BlkShape (some blk) (some (Mem.setBytes blk off bs)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

/-- **A write before a call joins the call's footprint**: a call's effect
on the memory with block `b` written is, on the memory before the write,
an effect writing `b` too. -/
theorem KeepsOn.setMem_left {m M : Mem} {b : BlockId} {off : Nat} {bs : List AByte} {xs : List BlockId}
    {cs : List PlaceCon} (h : KeepsOn (VerifiedCC.Logic.setMem m b off bs) M xs cs) : KeepsOn m M (b :: xs) cs := by
  unfold VerifiedCC.Logic.setMem at h
  split at h
  · rename_i blk hb
    exact {
      next_le := h.next_le
      old := fun b' hb' hn => by
        simp only [List.mem_cons, not_or] at hn
        rw [h.old b' hb' hn.2]; simp [Mem.update, hn.1]
      shape := fun b' hm hb' => by
        by_cases hx : b' ∈ xs
        · have := h.shape b' hx hb'
          by_cases e : b' = b
          · subst e; simp only [Mem.update] at this; rw [hb]; exact this.setBytes_left
          · simpa [Mem.update, e] using this
        · have e : b' = b := by simpa [hx] using hm
          subst e
          rw [h.old b' hb' hx, hb]; simp only [Mem.update]; exact BlkShape.setBytes _ _ _
      dead := h.dead
      priv := h.priv
      fresh := h.fresh
      clock_le := h.clock_le
      ambNext_le := h.ambNext_le
      choice := h.choice
      rep := h.rep
      choiceKept := h.choiceKept
      cons := h.cons
      rest := by have e := h.rest; cases m; cases M; simp_all [callRest, Mem.update] }
  · exact {
      next_le := h.next_le
      old := fun b' hb' hn => h.old b' hb' fun hx => hn (List.mem_cons_of_mem _ hx)
      shape := fun b' hm hb' => by
        by_cases hx : b' ∈ xs
        · exact h.shape b' hx hb'
        · have e : b' = b := by simpa [hx] using hm
          subst e; rw [h.old b' hb' hx]; rename_i hn; rw [hn]; rfl
      dead := h.dead, priv := h.priv, fresh := h.fresh, clock_le := h.clock_le, ambNext_le := h.ambNext_le
      choice := h.choice, rep := h.rep, choiceKept := h.choiceKept, cons := h.cons, rest := h.rest }

/-- Two block shapes in a row are one. -/
theorem BlkShape.trans {a b c : Option Block} (h₁ : BlkShape a b) (h₂ : BlkShape b c) : BlkShape a c := by
  match a, h₁ with
  | none, h₁ => simp only [BlkShape] at h₁; subst h₁; exact h₂
  | some o, ⟨b₁, e₁, s₁, a₁, sh₁, x₁, ad₁, k₁, o₁, bo₁, t₁, l₁⟩ =>
    subst e₁
    obtain ⟨b₂, e₂, s₂, a₂, sh₂, x₂, ad₂, k₂, o₂, bo₂, t₂, l₂⟩ := h₂
    have hE := BlkShape.envHeap_iff sh₁ x₁ o₁
    refine ⟨b₂, e₂, s₂.trans s₁, a₂.trans a₁, sh₂.trans sh₁, x₂.trans x₁, ad₂.trans ad₁, k₂.trans k₁,
      o₂.trans o₁, bo₂.trans bo₁, t₂.trans t₁, ?_⟩
    rcases l₂ with ⟨al₂, d₂⟩ | ⟨hh₂, al₂⟩
    · rcases l₁ with ⟨al₁, d₁⟩ | ⟨hh₁, al₁⟩
      · exact .inl ⟨al₂.trans al₁, d₂.trans d₁⟩
      · exact .inr ⟨hh₁, al₂.trans al₁⟩
    · exact .inr ⟨hE.mp hh₂, al₂⟩

theorem callRest_callRest (a b c : Mem) : callRest a (callRest b c) = callRest a c := by
  cases c; rfl

/-- **Two calls in a row are one call** (v16's `ChangesOnly` composes): the
footprints concatenate and the second call's constraints come first. -/
theorem KeepsOn.trans {m M₁ M₂ : Mem} {bs₁ bs₂ : List BlockId} {cs₁ cs₂ : List PlaceCon}
    (h₁ : KeepsOn m M₁ bs₁ cs₁) (h₂ : KeepsOn M₁ M₂ bs₂ cs₂) : KeepsOn m M₂ (bs₁ ++ bs₂) (cs₂ ++ cs₁) where
  next_le := Nat.le_trans h₁.next_le h₂.next_le
  old b hb hn := by
    rw [h₂.old b (Nat.lt_of_lt_of_le hb h₁.next_le) fun h => hn (List.mem_append_right _ h),
      h₁.old b hb fun h => hn (List.mem_append_left _ h)]
  shape b hm hb := by
    have hb₁ := Nat.lt_of_lt_of_le hb h₁.next_le
    by_cases h₂m : b ∈ bs₂
    · by_cases h₁m : b ∈ bs₁
      · exact (h₁.shape b h₁m hb).trans (h₂.shape b h₂m hb₁)
      · rw [← h₁.old b hb h₁m]; exact h₂.shape b h₂m hb₁
    · have h₁m : b ∈ bs₁ := by simpa [h₂m] using hm
      rw [h₂.old b hb₁ h₂m]; exact h₁.shape b h₁m hb
  dead b blk hb e := by
    by_cases hlt : b < M₁.next
    · by_cases h₂m : b ∈ bs₂
      · have hs := h₂.shape b h₂m hlt
        cases hM : M₁.blocks b with
        | none => rw [hM] at hs; simp only [BlkShape] at hs; rw [hs] at e; cases e
        | some o => rw [hM] at hs; exact (hs.keep e h₂.clock_le).1 (h₁.dead b o hb hM)
      · rw [h₂.old b hlt h₂m] at e
        rcases h₁.dead b blk hb e with h | ⟨ha, d, hd, hl⟩
        · exact .inl h
        · exact .inr ⟨ha, d, hd, Nat.lt_of_lt_of_le hl h₂.clock_le⟩
    · exact h₂.dead b blk (Nat.le_of_not_lt hlt) e
  priv b blk hb e := by
    by_cases hlt : b < M₁.next
    · by_cases h₂m : b ∈ bs₂
      · have hs := h₂.shape b h₂m hlt
        cases hM : M₁.blocks b with
        | none => rw [hM] at hs; simp only [BlkShape] at hs; rw [hs] at e; cases e
        | some o => rw [hM] at hs; exact (hs.keep e (Nat.le_refl 0)).2 (h₁.priv b o hb hM)
      · rw [h₂.old b hlt h₂m] at e; exact h₁.priv b blk hb e
    · exact h₂.priv b blk (Nat.le_of_not_lt hlt) e
  fresh := h₂.fresh
  clock_le := Nat.le_trans h₁.clock_le h₂.clock_le
  ambNext_le := Nat.le_trans h₁.ambNext_le h₂.ambNext_le
  choice i v e := h₂.choice i v (h₁.choice i v e)
  rep i j e := h₂.rep i j (h₁.rep i j e)
  choiceKept i c e := h₂.choiceKept i c (h₁.choiceKept i c e)
  cons := by rw [h₂.cons, h₁.cons, List.append_assoc]
  rest := by rw [← callRest_callRest m M₁ M₂, h₂.rest, h₁.rest]

end VerifiedCC.Logic

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-! ### Slots that forget -/

/-- The slot `s`, its value forgotten if its block is in `bs`. -/
def forgetSlot (bs : List BlockId) (s : Slot) : Slot := if s.b ∈ bs then { s with v := .undef } else s

/-- **The slots whose block is in `bs`, their values forgotten.** -/
def forget (S : List Scope) (bs : List BlockId) : List Scope :=
  S.map fun sc => { sc with σ := sc.σ.map (forgetSlot bs) }

@[simp] theorem forgetSlot_b (bs : List BlockId) (s : Slot) : (forgetSlot bs s).b = s.b := by
  unfold forgetSlot; split <;> rfl
@[simp] theorem forgetSlot_x (bs : List BlockId) (s : Slot) : (forgetSlot bs s).x = s.x := by
  unfold forgetSlot; split <;> rfl
@[simp] theorem forgetSlot_lay (bs : List BlockId) (s : Slot) : (forgetSlot bs s).lay = s.lay := by
  unfold forgetSlot; split <;> rfl

/-- No slot's block written: nothing forgotten. -/
theorem forget_of_disjoint {S : List Scope} {bs : List BlockId} (h : ∀ s ∈ flat S, s.b ∉ bs) : forget S bs = S := by
  unfold forget
  refine (List.map_congr_left fun sc hsc => ?_).trans (List.map_id S)
  have hσ : sc.σ.map (forgetSlot bs) = sc.σ := by
    refine (List.map_congr_left fun s hs => ?_).trans (List.map_id _)
    have hm : s ∈ flat S := List.mem_flatMap.mpr ⟨sc, hsc, hs⟩
    simp [forgetSlot, h s hm]
  simp [hσ]

theorem flat_forget (S : List Scope) (bs : List BlockId) : flat (forget S bs) = (flat S).map (forgetSlot bs) := by
  induction S with
  | nil => rfl
  | cons sc S ih => simp only [forget, flat, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢; rw [ih]

theorem bounds_forget (S : List Scope) (bs : List BlockId) : bounds (forget S bs) = bounds S := by
  simp [bounds, forget, Function.comp_def]

theorem look_forget (S : List Scope) (bs : List BlockId) (x : String) :
    look (forget S bs) x = (look S x).map (forgetSlot bs) := by
  simp only [look, lookL, flat_forget, List.find?_map]
  congr 2
  funext s; simp

/-! ### Slots after a call -/

/-- A slot's cell facts with its value forgotten. -/
theorem SVOK.toUndef {M : Mem} {b : BlockId} {l : Lay} {v : SV} (h : SVOK M b l v) : SVOK M b l .undef := by
  cases l with
  | int n sg al => exact h.cellAt
  | ptr => exact h.slotAt
  | obj n al => exact h.objCell

theorem SVOK.block {M : Mem} {b : BlockId} {l : Lay} {v : SV} (h : SVOK M b l v) : ∃ blk, M.blocks b = some blk := by
  have h := h.toUndef
  cases l with
  | int n sg al => obtain ⟨blk, hb, -⟩ := (show CellAt M b n al from h); exact ⟨blk, hb⟩
  | ptr => obtain ⟨blk, hb, -⟩ := (show SlotAt M b 0 8 8 from h); exact ⟨blk, hb⟩
  | obj n al => obtain ⟨blk, hb, -⟩ := (show CellAt M b n al from h); exact ⟨blk, hb⟩

/-- **A slot's cell after a call that wrote its block**: the block, not
the environment's heap, stays the same object, alive as it was, so the
slot's cell holds with its value forgotten. -/
theorem SVOK.shapeUndef {M M' : Mem} {b : BlockId} {l : Lay} {v : SV} (h : SVOK M b l v)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hs : BlkShape (M.blocks b) (M'.blocks b)) :
    SVOK M' b l .undef := by
  obtain ⟨o, ho⟩ := h.block
  rw [ho] at hs
  obtain ⟨blk, hb, hsz, hal, hshr, -, had, hk, -, -, hty, hl⟩ := hs
  have hli : blk.alive = o.alive := by
    rcases hl with ⟨ha, -⟩ | ⟨⟨-, hh, -⟩, -⟩
    · exact ha
    · rw [hsh o ho] at hh; cases hh
  have h := h.toUndef
  cases l with
  | int n sg al =>
    obtain ⟨o', ho', hc⟩ := (show CellAt M b n al from h); rw [ho] at ho'; cases ho'
    refine ⟨blk, hb, ?_⟩
    simpa only [CellOK, BlkAligned, blockVolFree, blockConstFree, hsz, hal, had, hk, hty, hli] using hc
  | obj n al =>
    obtain ⟨o', ho', hc⟩ := (show CellAt M b n al from h); rw [ho] at ho'; cases ho'
    refine ⟨blk, hb, ?_⟩
    simpa only [CellOK, BlkAligned, blockVolFree, blockConstFree, hsz, hal, had, hk, hty, hli] using hc
  | ptr =>
    obtain ⟨o', ho', hr, hw⟩ := (show SlotAt M b 0 8 8 from h); rw [ho] at ho'; cases ho'
    refine ⟨blk, hb, ?_, ?_⟩
    · simpa only [ReadOK, Block.isObject, BlkAligned, blockVolFree, hsz, hal, had, hk, hty, hli] using hr
    · simpa only [Block.WritableBytes, Block.WritableAt, Block.isWritable, Block.ConstAt, hsz, hk, hty] using hw

/-! ### The frame after a call -/

/-- **A call's chain**: each ghost memory overlaid, the last memory the
call's return memory. -/
theorem ChainB.overwrite {m M M' : Mem} {sc : List (BlockId × Nat)} {bs : List BlockId} {cs : List PlaceCon}
    (h : ChainB true m sc M) (hC : KeepsOn M M' bs cs) : ChainB true (overlay m M' bs cs) sc M' := by
  induction h with
  | top hk => exact .top (KeepsB.true_iff.mpr (KeepsH.overwriteTop (KeepsB.true_iff.mp hk) hC))
  | @push m P E M k sc hk hp hal hc ih =>
    have hle := hc.next_le
    have hPM : ∀ b, b < P.next → M.blocks b = P.blocks b := fun b hb => by
      rw [hc.blocks_lt (by have := hp.next; bomega), hp.old b hb]
    have hpo := Pushed.overwrite hp hC hle (fun b hb => hc.blocks_lt hb)
    exact ChainB.push (P := overlay P M' bs cs) (KeepsB.true_iff.mpr (KeepsH.overwrite (KeepsB.true_iff.mp hk) hC
        (by have := hp.next; bomega) hPM)) hpo.1
      (fun b h1 h2 => hpo.2 b h1 h2 (hal b h1 h2)) (ih hC)

/-- **A slot after a call**: its cell holds, its value forgotten if the
call wrote its block. -/
theorem FrB.slot_overwrite (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) {s : Slot} (hs : s ∈ flat S) : SVOK M' s.b s.lay (forgetSlot bs s).v := by
  have hOK := hF.base.slots s hs
  obtain ⟨o, ho⟩ := hOK.val.block
  have hlt : s.b < M.next := Nat.lt_of_not_le fun hge => by
    rw [hF.base.chain.fresh s.b hge] at ho; cases ho
  by_cases hm : s.b ∈ bs
  · simp only [forgetSlot, hm, ↓reduceIte]
    obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hs
    exact hOK.val.shapeUndef (hF.base.chain.live hck h1 h2).2 (hC.shape s.b hm hlt)
  · simp only [forgetSlot, hm, ↓reduceIte]
    exact hOK.val.of_blocks (hC.old s.b hlt hm)

/-- **The frame after a call** (module documentation), at the heap mode
only. -/
theorem FrB.overwrite (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) (hok : MemOK M') : FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' := by
  refine ⟨⟨hok, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [bounds_forget]; exact hF.base.chain.overwrite hC
  · intro s' hs'
    rw [flat_forget] at hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have hOK := hF.base.slots s hs
    refine ⟨by simpa using hOK.loc, by simpa using hOK.vol, ?_⟩
    simpa using hF.slot_overwrite hC hs
  · intro s' hs'
    rw [flat_forget] at hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    simpa [bounds_forget] using hF.base.live s hs
  · rw [flat_forget, List.map_map]
    have : Slot.b ∘ forgetSlot bs = Slot.b := funext fun s => forgetSlot_b bs s
    rw [this]; exact hF.base.nodup
  · intro sc hsc x hx
    obtain ⟨sc₀, hsc₀, rfl⟩ := List.mem_map.mp hsc
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa using hF.within sc₀ hsc₀ y hy

/-! ### The statements of a call over the frame -/

/-- **A call that writes no slot's block**: the frame holds after it, at
an entry memory with the blocks outside `bs` as they were (a premise
shape a caller states without `overlay`). -/
theorem FrB.overwrite_keep (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) (hd : ∀ s ∈ flat S, s.b ∉ bs) (hok : MemOK M') :
    ∃ m₁ : Mem, m₁.next = m₀.next ∧ (∀ b, b ∉ bs → m₁.blocks b = m₀.blocks b) ∧ FrB true L m₁ A S M' := by
  refine ⟨overlay m₀ M' bs cs, rfl, fun b hb => overlay_blocks_of_not fun h => hb h.1, ?_⟩
  have h := hF.overwrite hC hok
  rwa [forget_of_disjoint hd] at h


/-- The overlay of a memory with no block above its `next` has none. -/
theorem _root_.VerifiedCC.Logic.Mem.Fresh.overlay {m M' : Mem} (h : Mem.Fresh m) (bs : List BlockId)
    (cs : List PlaceCon) : Mem.Fresh (overlay m M' bs cs) := fun b hb => by
  rw [overlay_blocks_of_not (m := m) (M' := M') (bs := bs) (cs := cs) fun h' => absurd h'.2 (Nat.not_lt.mpr hb)]
  exact h b hb

theorem _root_.VerifiedCC.Logic.Mem.Fresh.setChoice {m : Mem} (h : Mem.Fresh m) (f : Nat → Option Bool) :
    Mem.Fresh { m with ambChoice := f } := h

theorem _root_.VerifiedCC.Logic.Mem.Fresh.commit {m : Mem} (h : Mem.Fresh m) (q : Ptr) (s : Bool) :
    Mem.Fresh (m.commit q s) := by
  rw [commit_eq]; exact h.setChoice _

/-- The `KeepsOn` half of `FrB.overwrite_keepOn`: the overlay of a callee's
memory on the frame's entry memory keeps it on the callee's footprint, for an
entry memory with no block at or above its `next` (`Mem.Fresh m₀`). -/
theorem FrB.keepOn_overlay (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) (hf₀ : Mem.Fresh m₀) : KeepsOn m₀ (overlay m₀ M' bs cs) bs cs := by
  have hch := hF.base.chain.choice
  have hlt : ∀ b, b < m₀.next → M.blocks b = m₀.blocks b := fun b h => hF.base.chain.blocks_lt h
  have hab : ∀ b, m₀.next ≤ b → (overlay m₀ M' bs cs).blocks b = none := hf₀.overlay bs cs
  exact {
    next_le := Nat.le_refl _
    old := fun b _ hn => overlay_blocks_of_not fun h => hn h.1
    shape := fun b hm hb' => by
      rw [overlay_blocks_of_mem hm hb', ← hlt b hb']
      exact hC.shape b hm (Nat.lt_of_lt_of_le hb' hF.base.chain.next_le)
    dead := fun b blk h e => by rw [hab b h] at e; cases e
    priv := fun b blk h e => by rw [hab b h] at e; cases e
    fresh := fun b h => hab b h
    clock_le := Nat.le_refl _
    ambNext_le := Nat.le_refl _
    choice := fun i v e => by
      show M'.ambChoice i = some v
      exact hC.choice i v (by rw [hch.1]; exact e)
    rep := fun i j e => by
      show M'.ambRep i = M'.ambRep j
      exact hC.rep i j (by rw [hch.2]; exact e)
    choiceKept := fun i c e => by
      show M'.ambChoice (M'.ambRep i) = some c
      exact hC.choiceKept i c (by simp only [Mem.choiceOf, hch.1, hch.2]; exact e)
    cons := rfl
    rest := by cases m₀; rfl }

/-- **`FrB.overwrite_keep` with the moved entry memory's relation**: the
new entry memory `m₁` (the overlay) is `KeepsOn` of the old one for the
same footprint, so a postcondition stating `KeepsOn` of a whole body (v16's
`ChangesOnly`) composes through each entry memory. The old entry memory
has no block above its `next` (`Mem.Fresh m₀`: a caller's memory at the
entry is `MemOK`, `MemOK.fresh`, and the moves of the entry memory keep it,
`fresh_setMem`, `Mem.Fresh.overlay`, `Mem.Fresh.setChoice`,
`Mem.Fresh.commit`). -/
theorem FrB.overwrite_keepOn (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) (hd : ∀ s ∈ flat S, s.b ∉ bs) (hok : MemOK M') (hf₀ : Mem.Fresh m₀) :
    ∃ m₁ : Mem, m₁.next = m₀.next ∧ (∀ b, b ∉ bs → m₁.blocks b = m₀.blocks b) ∧ KeepsOn m₀ m₁ bs cs ∧
      FrB true L m₁ A S M' := by
  refine ⟨overlay m₀ M' bs cs, rfl, fun b hb => overlay_blocks_of_not fun h => hb h.1, ?_, ?_⟩
  · exact hF.keepOn_overlay hC hf₀
  · have h := hF.overwrite hC hok
    rwa [forget_of_disjoint hd] at h

section
variable {E : EnvSpec} {log : List Event} {u : Nat} {sym : String}
  {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame}
  {I W Q : State × List Event → Prop} {K : BlockId → Prop} {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- **`f(…);` over the frame** (`reach_callGStmt`), `f`'s postcondition
giving its effect on the caller's memory (`hPK`). -/
theorem reach_vcg_callGStmt (hF : FrB true L m₀ A S M) (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hpre : Pre log vs M) (hsc : ∀ w log' M', Post log vs M w log' M' → ScalarVal w)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ w log' M' cs, Post log vs M w log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_callGStmt hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) hI hpre hsc hfs hv
    fun w log' M' hpo hok hI' => by
      obtain ⟨cs, hC⟩ := hPK w log' M' hpo
      exact h w log' M' cs hpo hC (hF.overwrite hC hok) hI'

/-- **`return f(…);` over the frame** (`reach_retCallG`). -/
theorem reach_vcg_retCallG (hF : FrB true L m₀ A S M) (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ret (some (callGE f es fty gen ty cat l))) k A stk M, log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.ret (.int z) k A stk M', log') →
      Reach (openLTS L E) I W Q (.ret (.int z) k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some (callGE f es fty gen ty cat l))) k A stk M, log) :=
  reach_retCallG hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) hI hpre hint hfs hv
    fun z log' M' hpo hok hI' => by
      obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
      exact h z log' M' cs hpo hC (hF.overwrite hC hok) hI'

/-- **`T x = f(…);` over the frame** (`reach_initCallG`), `x` an integer
slot: after the call the slot holds the value returned, wrapped to its
type, the other slots whose block the call wrote forgotten. -/
theorem reach_vcg_initCallG (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) (hd : IntDecl L A x n sg al)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k A stk M, log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (upd (forget S bs) x (.int (wrapInt sg n z))) (storeMem M' s.b n z) →
      I (.stmt .null k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k A stk M, log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  obtain ⟨lv, hlv, hc, hbf, hacc, hvol, -⟩ := hd.lv
  refine reach_initCallG hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) hnk hI
    hpre hint hfs hv (hx ▸ hOK.loc) hlv hc hbf hacc hvol ?_ ?_
  · intro w log' M' hpo
    obtain ⟨cs, hC⟩ := hPK w log' M' hpo
    have := hF.slot_overwrite hC hs
    rw [hlay] at this
    exact this.cellAt.readAt
  · intro z log' M' hpo hok hI'
    obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
    have hl' : look (forget S bs) x = some (forgetSlot bs s) := by rw [look_forget, hl]; rfl
    have := (hF.overwrite hC hok).store hl' (show (forgetSlot bs s).lay = .int n sg al by simpa using hlay) z
    simp only [forgetSlot_b] at this
    exact h z log' M' cs hpo hC this hI'

/-- **`x = f(…)` over the frame, in any non-assignment context `c`**, for an
integer slot `x`: the twin of `reach_asgCallG`. The callee's postcondition gives `KeepsOn M M' bs cs`
(`hPK`), so the slot's cell survives the call (`FrB.slot_overwrite`), and
the continuation gets the frame over the overlay, the written blocks
forgotten and `x` holding the result, wrapped to its cell. -/
theorem reach_vcg_asgCallG (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al))
    {lx : SrcPos} {tyg : QualType} {catg : ValueCat} {lg loc : SrcPos} {c : ExprCont} (hc : NotAsm c) (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.expr (.src (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) c k A stk M,
      log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs fp, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (upd (forget S bs) x (.int (wrapInt sg n z))) (storeMem M' s.b n z) →
      I (.expr (.val (.int z) fp) c k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int z) fp) c k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q
      (.expr (.src (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) c k A stk M,
        log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  have hvar : ∃ r t' l', (Ast.Expr.mk (.var (.local x)) t .lvalue lx) = .mk (.var r) t' .lvalue l' ∧
      refBlock ⟨L, A⟩ r = some s.b ∧ intTy t' = true ∧ declVol ⟨L, A⟩ r = false ∧
      accessOf L.target (L.enums A.unit) t' = some (.int n sg, al) :=
    ⟨_, _, _, rfl, hx ▸ hOK.loc, hlo.1, hx ▸ hOK.vol, hlo.2⟩
  have hcl : CellAt M s.b n al := by have := hOK.val; rw [hlay] at this; exact this.cellAt
  refine reach_asgCallG hc hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) hnk hI
    hpre hint hfs hv ⟨hvar, hcl⟩ ?_ ?_
  · intro w log' M' hpo
    obtain ⟨cs, hC⟩ := hPK w log' M' hpo
    have := hF.slot_overwrite hC hs
    rw [hlay] at this
    exact ⟨hvar, this.cellAt⟩
  · intro z log' M' fp hpo hok hI'
    obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
    have hl' : look (forget S bs) x = some (forgetSlot bs s) := by rw [look_forget, hl]; rfl
    have := (hF.overwrite hC hok).store hl' (show (forgetSlot bs s).lay = .int n sg al by simpa using hlay) z
    simp only [forgetSlot_b] at this
    exact h z log' M' cs fp hpo hC this hI'

/-- **`x = f(…);` over the frame**, for an integer slot `x`: the twin of
`reach_asgCallGStmt`. The callee's postcondition gives `KeepsOn M M' bs cs`
(`hPK`), so the slot's cell survives the call (`FrB.slot_overwrite`), and
the continuation gets the frame over the overlay, the written blocks
forgotten and `x` holding the result, wrapped to its cell, and the return
memory's `MemOK` (from `reach_asgCallGStmt`, for `FrB.overwrite_keepOn`). -/
theorem reach_vcg_asgCallGStmt (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al))
    {lx : SrcPos} {tyg : QualType} {catg : ValueCat} {lg loc : SrcPos} (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs → MemOK M' →
      FrB true L (overlay m₀ M' bs cs) A (upd (forget S bs) x (.int (wrapInt sg n z))) (storeMem M' s.b n z) →
      I (.stmt .null k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
        log) := by
  have hnk := hF.notK hK hl
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hOK := hF.base.slots s hs
  have hvar : ∃ r t' l', (Ast.Expr.mk (.var (.local x)) t .lvalue lx) = .mk (.var r) t' .lvalue l' ∧
      refBlock ⟨L, A⟩ r = some s.b ∧ intTy t' = true ∧ declVol ⟨L, A⟩ r = false ∧
      accessOf L.target (L.enums A.unit) t' = some (.int n sg, al) :=
    ⟨_, _, _, rfl, hx ▸ hOK.loc, hlo.1, hx ▸ hOK.vol, hlo.2⟩
  have hcl : CellAt M s.b n al := by have := hOK.val; rw [hlay] at this; exact this.cellAt
  refine reach_asgCallGStmt hS hstk hk hIK (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) hnk hI
    hpre hint hfs hv ⟨hvar, hcl⟩ ?_ ?_
  · intro w log' M' hpo
    obtain ⟨cs, hC⟩ := hPK w log' M' hpo
    have := hF.slot_overwrite hC hs
    rw [hlay] at this
    exact ⟨hvar, this.cellAt⟩
  · intro z log' M' hpo hok hI'
    obtain ⟨cs, hC⟩ := hPK _ log' M' hpo
    have hl' : look (forget S bs) x = some (forgetSlot bs s) := by rw [look_forget, hl]; rfl
    have := (hF.overwrite hC hok).store hl' (show (forgetSlot bs s).lay = .int n sg al by simpa using hlay) z
    simp only [forgetSlot_b] at this
    exact h z log' M' cs hpo hC hok this hI'

end

/-- The address `&x` of a local whose block is `b` is the pointer to `b`
(an argument `argVals` takes). -/
theorem argVal_addrLocal {X : Ctx} {m : Mem} {x : String} {b : BlockId} (hb : X.act.locals x = some b)
    {t pt : QualType} {cat : ValueCat} {l l' : SrcPos} :
    argVal X m (.mk (.addrOf (.mk (.var (.local x)) t .lvalue l)) pt cat l') = some (.ptr (.blk b 0 .whole)) := by
  simp [argVal, pureVal, ptrVal, locVal, refBlock, hb]

end VerifiedCC.Logic.VCG
