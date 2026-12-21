/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepCases

/-!
# The memory bridge: the environment's operations, in full

`MemInv.envOps` (`Bridge/Access.lean`) with what the step proofs need
besides the memory invariant: the units' blocks keep their shape and
lifetime (`Persist`: only the environment's own allocations die), and
every new block is an object the environment allocated outside the
units' memory (`NewIn`). And the other direction (`wEnvBadOps`): an
operation the flat machine rejects is rejected by the source, given
that no live object meets the reserved bytes and no writable one the
read-only bytes, and that the image's area (`EnvSpec.imageArea`) covers
the units' memory.

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

/-- The blocks of `m` are in `m'` with the same shape and kind; only the
environment's allocations may have died. -/
structure Persist (m m' : Mem) : Prop where
  kept : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    blk'.align = blk.align ∧ blk'.kind = blk.kind ∧ blk'.owner = blk.owner ∧
    (blk'.alive = true → blk.alive = true) ∧ (blk.owner ≠ .envHeap → blk'.alive = blk.alive)
  /-- Every block keeps its declared type. -/
  ty : ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.ty = blk.ty
  /-- Each block keeps its volatile ranges. -/
  vol : ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.volatile = blk.volatile

namespace Persist

theorem refl (m : Mem) : Persist m m :=
  ⟨fun _ blk h => ⟨blk, h, rfl, rfl, rfl, rfl, id, fun _ => rfl⟩, fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl,
    fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl⟩

theorem trans {m m₁ m₂ : Mem} (h₁ : Persist m m₁) (h₂ : Persist m₁ m₂) : Persist m m₂ :=
  ⟨fun b blk h => by
    obtain ⟨b₁, h₁', e1, e2, e3, e4, e5, e6⟩ := h₁.kept b blk h
    obtain ⟨b₂, h₂', f1, f2, f3, f4, f5, f6⟩ := h₂.kept b b₁ h₁'
    refine ⟨b₂, h₂', f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, fun h => e5 (f5 h), fun ho => ?_⟩
    rw [f6 (by rw [e4]; exact ho), e6 ho],
  fun b blk blk₂ hb hb₂ => by
    obtain ⟨blk₁, hb₁, -⟩ := h₁.kept b blk hb
    exact (h₂.ty b blk₁ blk₂ hb₁ hb₂).trans (h₁.ty b blk blk₁ hb hb₁),
   fun b blk blk₂ h h₂' => by
    obtain ⟨blk₁, h₁', -⟩ := h₁.kept b blk h
    exact (h₂.vol b blk₁ blk₂ h₁' h₂').trans (h₁.vol b blk blk₁ h h₁')⟩

theorem ofKeeps {m m' : Mem} (h : Keeps m m') : Persist m m' :=
  ⟨fun b blk hb => by
    obtain ⟨blk', h', e1, e2, e3, e4, e5, -⟩ := h.kept b blk hb
    exact ⟨blk', h', e1, e2, e4, e5, fun h => e3 ▸ h, fun _ => e3⟩, h.ty, h.vol⟩

end Persist

/-- Every block of `m'` not in `m` is an object the environment
allocated, outside `O` at its target address. -/
def NewIn (ta : TA) (m m' : Mem) (O : Nat → Prop) : Prop :=
  ∀ b blk', m.blocks b = none → m'.blocks b = some blk' → blk'.owner = .envHeap ∧ blk'.isObject = true ∧
    ∀ x, ta b = some x → ∀ i, i < blk'.size → ¬ O (x + i)

theorem NewIn.none_of {ta : TA} {m m' : Mem} {O : Nat → Prop} (h : ∀ b, m.blocks b = none → m'.blocks b = none) :
    NewIn ta m m' O := fun b blk' hn h' => by rw [h b hn] at h'; cases h'

theorem NewIn.trans {ta₁ ta' : TA} {m m₁ m' : Mem} {O : Nat → Prop} (h₁ : NewIn ta₁ m m₁ O) (hp : Persist m₁ m')
    (he : MemExt ta₁ ta' m₁ m') (h₂ : NewIn ta' m₁ m' O) : NewIn ta' m m' O := by
  intro b blk' hn h'
  cases h₁b : m₁.blocks b with
  | none => exact h₂ b blk' h₁b h'
  | some blk₁ =>
    obtain ⟨o1, ob1, hx1⟩ := h₁ b blk₁ hn h₁b
    obtain ⟨blk₂, h₂', e1, -, e3, e4, -⟩ := hp.kept b blk₁ h₁b
    rw [h'] at h₂'; cases h₂'
    refine ⟨e4.trans o1, ?_, fun x hx i hi => ?_⟩
    · unfold Block.isObject at ob1 ⊢; rw [e3]; exact ob1
    · rw [he.ta_eq b (by simp [h₁b])] at hx
      exact hx1 x hx i (e1 ▸ hi)

theorem NewIn.mono {ta : TA} {m m' : Mem} {O O' : Nat → Prop} (h : NewIn ta m m' O) (hO : ∀ x, O' x → O x) :
    NewIn ta m m' O' := fun b blk' hn h' =>
  let ⟨h1, h2, h3⟩ := h b blk' hn h'
  ⟨h1, h2, fun x hx i hi ho => h3 x hx i hi (hO _ ho)⟩

variable {ta : TA} {m : Mem} {f : FMem}

/-- **The environment's operations, in full.** `Q` is a set of bytes
containing the target bytes of every live block whose source address is
unrevealed (`Covered`), inside the source's forbidden area `A`; `O` is
the flat area the environment may not allocate in (`Flat.EnvOps.alloc`,
`Owned gs FL` at the callers). In the successful branch, the blocks the
operations announce lie outside `O ∪ A` (`NewIn`). -/
theorem wEnvOps {A R O W Q : Nat → Prop} (hI : MemInv ta m f)
    (hc : Covered ta m Q) (hQ : ∀ x, Q x → A x) {ops : List EnvOp}
    {f' : FMem} (hops : Flat.EnvOps R O W f ops f') :
    Mem.EnvBadOps A m ops ∨
      ∃ ta' m', Mem.EnvOps A m ops m' ∧ MemInv ta' m' f' ∧ MemExt ta ta' m m' ∧ Covered ta' m' Q ∧
        Persist m m' ∧ NewIn ta' m m' (fun x => O x ∨ A x) ∧
        ∀ (gs : List IR.Cfg.Unit) (FL : FlatLayout) (H : Heap), (∀ y, InSym gs FL y → A y) → HeapInv gs FL ta m H →
          HeapInv gs FL ta' m' (heapAfter H ops) := by
  induction hops generalizing ta m with
  | nil => exact Or.inr ⟨ta, m, .nil, hI, MemExt.refl ta m, hc, Persist.refl m, NewIn.none_of fun _ h => h,
      fun _ _ _ _ hH => hH⟩
  | output _ ih =>
    rcases ih hI hc with h | ⟨ta', m', haw, hI', hle, hc', hp, hn, hH'⟩
    · exact Or.inl (.output h)
    · exact Or.inr ⟨ta', m', .output haw, hI', hle, hc', hp, hn, hH'⟩
  | input _ ih =>
    rcases ih hI hc with h | ⟨ta', m', haw, hI', hle, hc', hp, hn, hH'⟩
    · exact Or.inl (.input h)
    · exact Or.inr ⟨ta', m', .input haw, hI', hle, hc', hp, hn, hH'⟩
  | @read f₀ f₁ a v ops _ hv _ ih =>
    by_cases hex : ∃ b blk base, Mem.SharedAt m a b blk base
    · obtain ⟨b, blk, base, he⟩ := hex
      obtain ⟨m₁, hok, hI₁, hg₁⟩ := hI.readOK hv he
      rcases ih hI₁ (hc.grow hg₁) with h | ⟨ta', m', haw, hI', hle, hc', hp, hn, hH'⟩
      · exact Or.inl (.read hok h)
      · refine Or.inr ⟨ta', m', .read hok haw, hI', (hg₁.memExt ta).trans hle, hc',
          (Persist.ofKeeps (Keeps.ofGrow hg₁)).trans hp, ?_, fun gs FL H hg hH => hH' gs FL H hg (hH.keeps (Keeps.ofGrow hg₁))⟩
        exact NewIn.trans (NewIn.none_of fun b h => (hg₁.none_iff b).2 h) hp hle hn
    · exact Or.inl (.readBad fun b blk base h => hex ⟨b, blk, base, h⟩)
  | @write f₀ f₁ f₂ a v ops _ _ hwb _ ih =>
    by_cases hex : ∃ b blk base, Mem.SharedAt m a b blk base ∧ blk.WritableBytes (a - base) 1
    · obtain ⟨b, blk, base, he, hwr⟩ := hex
      have hc₁ : Covered ta (m.update b (Mem.setBytes blk (a - base) [.int v])) Q :=
        hc.update he.1 rfl id id
      have hk := Keeps.setBytes he.1 (a - base) [.int v]
      rcases ih (hI.envWrite hwb he) hc₁ with h | ⟨ta', m', haw, hI', hle, hc', hp, hn, hH'⟩
      · exact Or.inl (.write he hwr h)
      · have hx := memExt_update (ta := ta) (x := Mem.setBytes blk (a - base) [.int v]) he.1 rfl id
        exact Or.inr ⟨ta', m', .write he hwr haw, hI', hx.trans hle, hc', (Persist.ofKeeps hk).trans hp,
          NewIn.trans (NewIn.none_of hk.gone) hp hle hn, fun gs FL H hg hH => hH' gs FL H hg (hH.keeps hk)⟩
    · exact Or.inl (.writeBad fun b blk base h hw => hex ⟨b, blk, base, h, hw⟩)
  | @alloc f₀ f₁ x n ops hfree _ ih =>
    let m₀ := (m.alloc n 1 .unknown [] (.object true) .envHeap false).1
    have hblk₀ : m₀.blocks m.next = some (newBlock m n 1 .unknown [] (.object true) .envHeap false) := by
      simp [m₀, alloc_blocks]
    by_cases hok : 0 < n ∧ (∀ i, i < n → ¬ A (x + i)) ∧
        Mem.ValidAddr m₀ m.next (newBlock m n 1 .unknown [] (.object true) .envHeap false) x
    · obtain ⟨hn, hnA, hva⟩ := hok
      obtain ⟨-, hpos, hlt, hdis, -⟩ := id hva
      have hclear : Clear ta m x (x + n) := by
        intro b blk a hb hal hta
        have hne := hI.ne_next hb
        cases hadd : blk.addr with
        | some a' =>
          have := hI.revealed b blk a' hb hadd
          rw [hta] at this; cases this
          have := hdis b blk a hne (by simp [m₀, alloc_blocks, hne, hb]) hadd
            (by simp [Mem.lifetimesOverlap, (hI.aliveIff b blk hb).1 hal])
          simp [newBlock] at this; omega
        | none =>
          have hcov := hc b blk a hb hal hadd hta
          have hpos' := hI.pos b blk hb
          apply Classical.byContradiction
          intro hno
          by_cases h1 : a ≤ x
          · exact hnA 0 hn (hQ _ (by
              have := hcov (x - a) (by omega); rwa [show a + (x - a) = x + 0 by omega] at this))
          · exact hnA (a - x) (by omega) (hQ _ (by
              have := hcov 0 hpos'; rwa [show a + 0 = x + (a - x) by omega] at this))
      have hI₀ : MemInv (extTa ta m.next x) m₀ f₀ :=
        hI.allocAt (n := n) (al := 1) (kind := .object true) (owner := .envHeap) (rl := false) hn (Nat.mod_one _) hpos hlt
          hclear fun i hi => (hfree i hi).2
      have hI₁ := hI₀.expose (b := m.next) (a := x) (sh := true) hblk₀ (by simp [extTa]) (fun _ => rfl)
      have hext₀ := hI.memExt_alloc x n 1 .unknown [] (.object true) .envHeap (rl := false)
      have hc₁ : Covered (extTa ta m.next x) (exposeM m₀ m.next (newBlock m n 1 .unknown [] (.object true) .envHeap false) x true) Q := by
        intro b blk a h hal hadd hta i hi
        by_cases hbb : b = m.next
        · subst hbb; simp [exposeM] at h; subst h; simp at hadd
        · simp [exposeM, m₀, alloc_blocks, hbb] at h
          simp [extTa, hbb] at hta
          exact hc b blk a h hal hadd hta i hi
      have hp₁ : Persist m (exposeM m₀ m.next (newBlock m n 1 .unknown [] (.object true) .envHeap false) x true) :=
        ⟨fun b blk hb => by
          have hne := hI.ne_next hb
          exact ⟨blk, by simp [exposeM, m₀, alloc_blocks, hne, hb], rfl, rfl, rfl, rfl, id, fun _ => rfl⟩,
         fun b blk blk' hb hb' => by
          have hne := hI.ne_next hb
          simp [exposeM, m₀, alloc_blocks, hne, hb] at hb'; cases hb'; rfl,
         fun b blk blk' hb h' => by
          have hne := hI.ne_next hb
          simp [exposeM, m₀, alloc_blocks, hne, hb] at h'
          subst h'; rfl⟩
      have hn₁ : NewIn (extTa ta m.next x) m (exposeM m₀ m.next (newBlock m n 1 .unknown [] (.object true) .envHeap false) x true)
          (fun x => O x ∨ A x) := by
        intro b blk' hnb h'
        by_cases hbb : b = m.next
        · subst hbb; simp [exposeM] at h'; subst h'
          refine ⟨rfl, rfl, fun x' hx' i hi => ?_⟩
          simp [extTa] at hx'; subst hx'
          have hi' : i < n := by simpa [newBlock] using hi
          exact fun h => h.elim (hfree i hi').1 (hnA i hi')
        · simp [exposeM, m₀, alloc_blocks, hbb, hnb] at h'
      have hext₁ := hext₀.trans (memExt_update (x := (newBlock m n 1 .unknown [] (.object true) .envHeap false).flags (some x) true true)
          hblk₀ rfl (by simp [newBlock]))
      have hH₁ : ∀ (gs : List IR.Cfg.Unit) (FL : FlatLayout) (H : Heap), (∀ y, InSym gs FL y → A y) → HeapInv gs FL ta m H →
          HeapInv gs FL (extTa ta m.next x) (exposeM m₀ m.next (newBlock m n 1 .unknown [] (.object true) .envHeap false) x true)
          ((x, x + n) :: H) := by
        intro gs FL H hg hH
        refine ⟨fun b blk' x' hb hal hown hta => ?_, fun b blk' x' hb hal ho hown hta i hi => ?_,
          fun b blk' x' hb hal ho hw hown hta i hi => ?_, fun b blk' x' hb hal hown hta i hi => ?_,
          fun b blk' hb hal hown => ?_⟩
        · by_cases hbb : b = m.next
          · subst hbb; simp [exposeM] at hb; subst hb
            simp [extTa] at hta; subst hta
            simp [newBlock]
          · simp [exposeM, m₀, alloc_blocks, hbb] at hb
            simp [extTa, hbb] at hta
            exact List.mem_cons_of_mem _ (hH.recorded b blk' x' hb hal hown hta)
        · by_cases hbb : b = m.next
          · subst hbb; simp [exposeM] at hb; subst hb
            simp [newBlock] at hown
          · simp [exposeM, m₀, alloc_blocks, hbb] at hb
            simp [extTa, hbb] at hta
            exact hH.home b blk' x' hb hal ho hown hta i hi
        · by_cases hbb : b = m.next
          · subst hbb; simp [exposeM] at hb; subst hb
            simp [newBlock] at hown
          · simp [exposeM, m₀, alloc_blocks, hbb] at hb
            simp [extTa, hbb] at hta
            exact hH.homeW b blk' x' hb hal ho hw hown hta i hi
        · by_cases hbb : b = m.next
          · subst hbb; simp [exposeM] at hb; subst hb
            simp [extTa] at hta; subst hta
            intro hs
            exact hnA i (by simpa [newBlock] using hi) (hg _ hs)
          · simp [exposeM, m₀, alloc_blocks, hbb] at hb
            simp [extTa, hbb] at hta
            exact hH.apart b blk' x' hb hal hown hta i hi
        · by_cases hbb : b = m.next
          · subst hbb; simp [exposeM] at hb; subst hb; rfl
          · simp [exposeM, m₀, alloc_blocks, hbb] at hb
            exact hH.revealed b blk' hb hal hown
      rcases ih hI₁ hc₁ with h | ⟨ta', m', haw, hI', hle, hc', hp, hn', hH'⟩
      · exact Or.inl (.alloc hn hnA hblk₀ hva hI₁.keepsBound h)
      · exact Or.inr ⟨ta', m', .alloc hn hnA hblk₀ hva hI₁.keepsBound haw, hI', hext₁.trans hle, hc', hp₁.trans hp,
          NewIn.trans hn₁ hp hle hn', fun gs FL H hg hH => hH' gs FL _ hg (hH₁ gs FL H hg hH)⟩
    · refine Or.inl (.allocBad ?_)
      by_cases hn : n = 0
      · exact Or.inl hn
      · by_cases hnA : ∀ i, i < n → ¬ A (x + i)
        · refine Or.inr (Or.inr fun blk h hva => hok ⟨by omega, hnA, ?_⟩)
          rw [hblk₀] at h; cases h; exact hva.1
        · refine Or.inr (Or.inl (Classical.byContradiction fun hno => hnA fun i hi hAi => hno ⟨i, hi, hAi⟩))
  | @free f₀ f₁ x ops _ ih =>
    by_cases hex : ∃ b blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .envHeap ∧ blk.addr = some x
    · obtain ⟨b, blk, hb, hal, hown, hadd⟩ := hex
      have hc₁ : Covered ta (m.free b blk) Q := by
        intro b' blk' a h hl hadd' hta i hi
        rw [free_blocks] at h
        by_cases hbb : b' = b
        · subst hbb; simp at h; subst h; simp at hl
        · simp [hbb] at h; exact hc b' blk' a h hl hadd' hta i hi
      have hp₁ : Persist m (m.free b blk) :=
        ⟨fun b' blk' h => by
          by_cases hbb : b' = b
          · subst hbb; rw [hb] at h; cases h
            exact ⟨{ blk with alive := false, died := some m.clock }, by simp [free_blocks], rfl, rfl, rfl, rfl, fun _ => hal, fun ho => absurd hown ho⟩
          · exact ⟨blk', by simp [free_blocks, hbb, h], rfl, rfl, rfl, rfl, id, fun _ => rfl⟩,
         fun b' blk' blk'' h h' => by
          rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; rw [hb] at h; cases h; simp at h'; cases h'; rfl
          · simp [hbb, h] at h'; cases h'; rfl,
         fun b' blk₀ blk' h h' => by
          rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; rw [hb] at h; cases h; simp at h'; subst h'; rfl
          · simp [hbb, h] at h'; subst h'; rfl⟩
      have hn₁ : NewIn ta m (m.free b blk) (fun x => O x ∨ A x) := NewIn.none_of fun b' h => by
        rw [free_blocks]; by_cases hbb : b' = b
        · subst hbb; rw [hb] at h; cases h
        · simp [hbb, h]
      have hH₁ : ∀ (gs : List IR.Cfg.Unit) (FL : FlatLayout) (H : Heap), (∀ y, InSym gs FL y → A y) → HeapInv gs FL ta m H →
          HeapInv gs FL ta (m.free b blk) (unrecord x H) := by
        intro gs FL H _ hH
        have htab := hI.revealed b blk x hb hadd
        refine ⟨fun b' blk' x' h' hl hown' hta => ?_, fun b' blk' x' h' hl ho hown' hta i hi => ?_,
          fun b' blk' x' h' hl ho hw hown' hta i hi => ?_, fun b' blk' x' h' hl hown' hta i hi => ?_,
          fun b' blk' h' hl hown' => ?_⟩
        · rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; simp at h'; subst h'; simp at hl
          · simp [hbb] at h'
            refine mem_unrecord ?_ (hH.recorded b' blk' x' h' hl hown' hta)
            intro e; simp only at e; subst e
            have hov : Overlap blk' blk := by
              simp [Overlap, Mem.lifetimesOverlap, (hI.aliveIff b' blk' h').1 hl, (hI.aliveIff b blk hb).1 hal]
            have := hI.disjoint b' b blk' blk x' x' hbb h' hb hta htab hov
            have := hI.pos b' blk' h'; have := hI.pos b blk hb
            omega
        · rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; simp at h'; subst h'; simp at hl
          · simp [hbb] at h'
            exact hH.home b' blk' x' h' hl ho hown' hta i hi
        · rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; simp at h'; subst h'; simp at hl
          · simp [hbb] at h'
            exact hH.homeW b' blk' x' h' hl ho hw hown' hta i hi
        · rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; simp at h'; subst h'; simp at hl
          · simp [hbb] at h'
            exact hH.apart b' blk' x' h' hl hown' hta i hi
        · rw [free_blocks] at h'
          by_cases hbb : b' = b
          · subst hbb; simp at h'; subst h'; simp at hl
          · simp [hbb] at h'
            exact hH.revealed b' blk' h' hl hown'
      rcases ih (hI.free hb hal) hc₁ with h | ⟨ta', m', haw, hI', hle, hc', hp, hn', hH'⟩
      · exact Or.inl (.free hb hal hown hadd h)
      · exact Or.inr ⟨ta', m', .free hb hal hown hadd haw, hI', (memExt_free hb).trans hle, hc', hp₁.trans hp,
          NewIn.trans hn₁ hp hle hn', fun gs FL H hg hH => hH' gs FL _ hg (hH₁ gs FL H hg hH)⟩
    · exact Or.inl (.freeBad fun b blk hb hal hown hadd => hex ⟨b, blk, hb, hal, hown, hadd⟩)

end VerifiedCC.Bridge
