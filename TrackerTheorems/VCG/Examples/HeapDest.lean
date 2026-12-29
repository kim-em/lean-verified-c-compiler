/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapDest
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# Stores into a reused block through an ambiguous pointer cell

For `VCG/HeapDest.lean`. `HeapAmb.lean`'s setting (`p` holds the start of
`b₁`, `q` the ambiguity `.amb b₁ b₂ i` with no choice made), but the
upper block `b₂` is known only as `DYNALLOC1`'s reuse case gives it: a
live block below the frame's entry memory's `next` (`LiveAt`), which a
cell points to (`PtrToAt`), not as a block of the environment's heap.
The reuse case is modeled with local pointer cells, and the element's
writability is a separate premise (`SlotAt`): the destination's facts do
not give it. `q[1] = p[0];` stores through `q`'s cell
(`reach_vcg_assignHDestInt`, the destination from `HeapDest.of_reuse`);
the continuation receives the post-store `cellValAt` equality of the
element, and the destination and the cells after the write, as the next
store of a loop needs them (the cells are slots of the frame, at or past
the entry `next`, so not `b₂`). A second fixture takes the other branch,
a block of the environment's heap allocated in this frame (at the entry
`next`).
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapDestEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `q`'s cell points to `b₂`'s start (`PtrToAt`, the ambiguous case). -/
theorem ptrToAt_q {M : Mem} {sq b₁ b₂ : BlockId} {i : Nat} (hq : ptrCellAt M sq 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) : PtrToAt M sq 0 b₂ 0 :=
  ⟨_, hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩⟩

/-- `q[1]`'s location in the view: offset 4 of `b₂`. -/
theorem hloc_q1 {L : Linked} {A : Act} {M : Mem} {E : List HCell} {l : SrcPos} {b₂ : BlockId} {blk₂ : Block}
    (hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E)
      (.mk (.conv .lvalue (.mk (.var (.local "q")) tP .lvalue l) false false []) tP .rvalue l) = some (.blk b₂ 0 .whole))
    (hb₂ : M.blocks b₂ = some blk₂) (hok : ReadOK blk₂ 4 4 4) :
    locVal ⟨L, A⟩ (hview M E) (lidx "q" 1 l) = some (.blk b₂ 4 .whole) := by
  have hbv : (hview M E).blocks b₂ = some (wblk E b₂ blk₂) := by rw [hview_blocks, hb₂]; rfl
  rw [locVal_deref]
  have := ptrVal_ptrAdd (sz := 4) (k := 1) (i := .mk (.intConst 1) tI .rvalue l) (pt := tP) (cat := .rvalue)
    (l := l) hqv rfl hbv hok.2.1 hok.2.2.1 (Nat.zero_le _) (by decide)
    (by have h8 : 4 + 4 ≤ blk₂.size := hok.2.2.2.1; simp only [wblk]; push_cast; omega)
  simpa using this

/-- **`q[1] = p[0];` into a reused block `b₂`**, below the entry memory's
`next`, live and pointed to by `q`'s cell, not known to be the
environment's: the stored element reads back `p[0]`'s value at a real
memory of the run, and the destination and the cells hold after the
write. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (hb : b₂ < m₀.next) (hlv : LiveAt M b₂ 8 4) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) → HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ 4 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hd : HeapDest m₀ M b₂ := HeapDest.of_reuse hb hlv (ptrToAt_q hq hne hch)
  refine reach_vcg_assignHDestInt hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hd (hfrag_idx "p" 0 l) hv hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hd₁ hE₁ hI' => h m₀' M₁ hF₁ hI₁ hd₁ (hE₁ ?_) ?_ hI'
  · intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hp₂ : sp.b ≠ b₂ := fun e => by
      have := hF.slot_ge (lookL_mem hlp).1; subst e; bomega
    have hq₂ : sq.b ≠ b₂ := fun e => by
      have := hF.slot_ge (lookL_mem hlq).1; subst e; bomega
    rcases hc with rfl | rfl
    · exact hp₂
    · exact hq₂
  · exact cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _

/-- **`q[1] = p[0];` into a block of the environment's heap allocated in
this frame** (`HeapDest`'s first branch): `b₂` is the entry memory's
`next`, so not below it, and only `HeapBlock` makes it a destination;
the continuation gets the frame, the destination and the element's
value. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (_hb : b₂ = m₀.next) (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) → HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ 4 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  refine reach_vcg_assignHDestInt hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ (.inl hh) (hfrag_idx "p" 0 l) hv hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hd₁ _ hI' => h m₀' M₁ hF₁ hI₁ hd₁ ?_ hI'
  exact cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _

/-- **The raw choices kept, consumed, `HeapBlock` branch**: the store of
the second example into a block of the environment's heap
(`HeapDest`'s first branch, `.inl`), its continuation given every raw
entry (`some v`) of the entry memory's choice table still recorded in
the written memory (the raw conjunct of `reach_vcg_assignHDestInt`'s
choice export; `setMem` keeps the table). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ M₁ : Mem, (∀ j v, m₀.ambChoice j = some v →
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))).ambChoice j = some v) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  refine reach_vcg_assignHDestInt hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ (.inl hh) (hfrag_idx "p" 0 l) hv hKb hK hI
    fun m₀' M₁ _ _ _ _ hx _ _ _ _ hI' => h M₁ ?_ hI'
  obtain ⟨f, hM, -, hmono⟩ := hx
  intro j v hj
  have e : (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))).ambChoice = M₁.ambChoice := by
    unfold VerifiedCC.Logic.setMem; split <;> rfl
  rw [e, hM]
  exact hmono j v hj

/-- **The raw choices kept, consumed, reuse branch**: the store of the
first example into a reused block `b₂` below the entry memory's `next`
(`HeapDest`'s second branch, from `HeapDest.of_reuse`: fmperm's case),
its continuation given every raw
entry (`some v`) of the entry memory's choice table still recorded in
the written memory (the raw conjunct of `reach_vcg_assignHDestInt`'s
choice export; `setMem` keeps the table). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int} (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁)
    (h₁ : 0 < len₁) (hb : b₂ < m₀.next) (hlv : LiveAt M b₂ 8 4) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log))
    (h : ∀ M₁ : Mem, (∀ j v, m₀.ambChoice j = some v →
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))).ambChoice j = some v) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hd : HeapDest m₀ M b₂ := HeapDest.of_reuse hb hlv (ptrToAt_q hq hne hch)
  refine reach_vcg_assignHDestInt hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hd (hfrag_idx "p" 0 l) hv hKb hK hI
    fun m₀' M₁ _ _ _ _ hx _ _ _ _ hI' => h M₁ ?_ hI'
  obtain ⟨f, hM, -, hmono⟩ := hx
  intro j v hj
  have e : (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))).ambChoice = M₁.ambChoice := by
    unfold VerifiedCC.Logic.setMem; split <;> rfl
  rw [e, hM]
  exact hmono j v hj

end

end VerifiedCC.Logic.VCG.Examples.HeapDestEx
