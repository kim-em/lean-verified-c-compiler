/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapRel
import TrackerTheorems.VCG.Examples.HeapAmb

/-!
# `while (q < t)` with `q`'s cell an uncommitted ambiguity

For `VCG/HeapRel.lean`, in `HeapAmb.lean`'s setting: `p` holds the start
of `b₁` and `q` the ambiguity `.amb b₁ b₂ i` of a `malloc` result with
no choice made (the cells `cells`). `t`, a third `int *` local that is no
cell, holds `b₂` one past its end. The condition shape of longprune's
`while (bottom < top)`, here at the allocation's boundary (longprune's
`top` is the store's cursor, which may be inside the block): `bottom` at
the start of the block, `top` one past its end, the loop entered
(`whileEnters`, and `iteEnters` for `if`). The cells' one ambiguity gives
`HSameRep` by `HSameRep.of_id`; `MemOK` is the frame's. `whileEmpty`
and `whileDeadLow` take ambiguities held in locals that are no cells.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapRelEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx

/-- The value of the `int *` local `x`. -/
abbrev pv (x : String) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tP .lvalue l) false false []) tP .rvalue l

/-- `q < t`. -/
abbrev lt (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .lt .pointer (pv "q" l) (pv "t" l) false) tI .rvalue l

/-- **One ambiguity among the cells**: `HSameRep` by `HSameRep.of_id`. -/
theorem hsame {M : Mem} {sp sq b₁ b₂ : BlockId} {i : Nat} : HSameRep (cells sp sq b₁ b₂ i) M := by
  refine HSameRep.of_id fun c hc d hd _ _ _ _ _ _ _ h₁ h₂ => ?_
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **The view's facts of `q < t`**: the cells, and the comparison `0 <
size`, true. -/
theorem entersView (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st)
    (hspq : sp.b ≠ sq.b) (htp : sp.b ≠ st.b) (htq : sq.b ≠ st.b) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (ht : ptrCellAt M st.b 0 8 = some (.blk b₂ (M.blockSize b₂) .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (hs₁ : 0 < M.blockSize b₁)
    (hlv : M.isLiveObject b₂) (hs₂ : 0 < M.blockSize b₂) :
    HCells M (cells sp.b sq.b b₁ b₂ i) ∧
      condVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (lt l) = some 1 := by
  have ha₂ : M.aliveB b₂ = true := by
    obtain ⟨blk, hb, ha, -⟩ := hlv
    simp only [Mem.aliveB, hb]; exact ha
  have hE := hcells hp hq hne hch ha₁ ha₂ hs₁ hs₂
  have hD : HDisj (cells sp.b sq.b b₁ b₂ i) := by
    intro c hc d hd hcd _ _
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have hqv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (pv "q" l) =
      some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlq hlo (ptrCellAt_hview_lit hD (c := ⟨sq.b, 0, .amb b₁ b₂ i .whole, b₂, 0⟩) (by simp) hq)
  have htv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (pv "t" l) =
      some (.blk b₂ (M.blockSize b₂) .whole) := by
    refine hF.ptrVal_at hlt hlo (ptrCellAt_to_hview_off ?_ ht)
    intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact htp
    · exact htq
  have hv := condVal_ptrRel (X := ⟨L, A⟩) (fe := false) (ty := tI) (cat := .rvalue) (loc := l)
    (o := .lt) (.inl rfl) hqv htv (isLiveObject_to_hview hlv)
  have h1 : (if cmpNum .lt ((0 : Nat) : Int) ((M.blockSize b₂ : Nat) : Int) then (1 : Int) else 0) = 1 := by
    simp [cmpNum, hs₂]
  rw [h1] at hv
  exact ⟨hE, hv⟩

/-- **`while (q < t) body` enters its body**: `q` reads, in the view, the
start of `b₂` and `t` its end, so the test is `0 < size`, true. The body
runs at a real memory of the run (`HInv`: not the choice made), with the
frame and the cells. -/
theorem whileEnters (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st)
    (hspq : sp.b ≠ sq.b) (htp : sp.b ≠ st.b) (htq : sq.b ≠ st.b) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (ht : ptrCellAt M st.b 0 8 = some (.blk b₂ (M.blockSize b₂) .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (hs₁ : 0 < M.blockSize b₁)
    (hlv : M.isLiveObject b₂) (hs₂ : 0 < M.blockSize b₂) {body : Stmt}
    (hI : I (.stmt (.while (lt l) body) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → M'.blocks = M.blocks → HCells M' (cells sp.b sq.b b₁ b₂ i) →
      I (.stmt body (.loopWhile (lt l) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (lt l) body k) A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (lt l) body) k A stk M, log) := by
  obtain ⟨hE, hv⟩ := entersView (l := l) hF hlq hlt hspq htp htq hlo hp hq ht hne hch ha₁ hs₁ hlv hs₂
  refine reach_vcg_whileRelTo hIK hF hE hsame (.inl rfl) (.conv (.inl rfl) .var) (.conv (.inl rfl) .var) hv hI
    (fun m₀' M' hF' _ _ _ hb _ _ hE' _ hI' => h m₀' M' hF' hb hE' hI')
    (fun _ _ _ _ _ _ _ _ _ _ h0 _ => absurd h0 (by decide))

/-- **`if (q < t) tb else eb` takes `tb`**, at the first access through
`q`'s uncommitted class, as `whileEnters`. -/
theorem iteEnters (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st)
    (hspq : sp.b ≠ sq.b) (htp : sp.b ≠ st.b) (htq : sq.b ≠ st.b) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (ht : ptrCellAt M st.b 0 8 = some (.blk b₂ (M.blockSize b₂) .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (hs₁ : 0 < M.blockSize b₁)
    (hlv : M.isLiveObject b₂) (hs₂ : 0 < M.blockSize b₂) {tb eb : Stmt}
    (hI : I (.stmt (.ite (lt l) tb eb) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → M'.blocks = M.blocks → HCells M' (cells sp.b sq.b b₁ b₂ i) →
      I (.stmt tb k A stk M', log) → Reach (openLTS L E') I W Q (.stmt tb k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (lt l) tb eb) k A stk M, log) := by
  obtain ⟨hE, hv⟩ := entersView (l := l) hF hlq hlt hspq htp htq hlo hp hq ht hne hch ha₁ hs₁ hlv hs₂
  exact reach_vcg_iteRelTo hIK hF hE hsame (.inl rfl) (.conv (.inl rfl) .var) (.conv (.inl rfl) .var) hv hI
    fun m₀' M' hF' _ _ _ hb _ _ hE' hI' => by simpa using h m₀' M' hF' hb hE' (by simpa using hI')

/-- **`while (q < t) body` with the store empty**: `q` and `t` both hold
the ambiguity `.amb b₁ b₂ i`, one past the end of `b₁` (`litF`: its
class chose `b₁`, or has no choice and `b₂` is dead), and no cell. The
test is `size < size`, false: the loop exits. -/
theorem whileEmpty (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (ht : ptrCellAt M st.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hch : M.choiceOf i = some false ∨ (M.choiceOf i = none ∧ M.aliveB b₂ = false))
    (hlv : M.isLiveObject b₁) {body : Stmt}
    (hI : I (.stmt (.while (lt l) body) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → M'.blocks = M.blocks →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (lt l) body) k A stk M, log) := by
  have hE : HCells M [] := fun _ hc => absurd hc List.not_mem_nil
  have hv : ∀ {x : String} {s : Slot}, look S x = some s → ptrCellAt M s.b 0 8 = some (.amb b₁ b₂ i .whole) →
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M []) (pv x l) = some (.amb b₁ b₂ i .whole) := fun hl hc =>
    hF.ptrVal_at hl hlo (ptrCellAt_to_hview_off (fun _ hc => absurd hc List.not_mem_nil) hc)
  have hlit : litF (hview M []) (.amb b₁ b₂ i .whole) = .blk b₁ (M.blockSize b₁) .whole := by
    rcases hch with hc | ⟨hc, ha⟩ <;> simp [litF, hview_choiceOf, hview_aliveB, hview_blockSize, *]
  have hk := FKeep.of_noAmb (M := M) (E := []) (fun _ hc => absurd hc List.not_mem_nil) (.amb b₁ b₂ i .whole)
  have hP := PRelH.of hF.base.ok hE
    (fun _ hc => absurd hc List.not_mem_nil) (o := .lt) (.inl rfl) (.conv (.inl rfl) .var) (.conv (.inl rfl) .var)
    (hv hlq hq) (hv hlt ht) hlit hlit hk hk (isLiveObject_to_hview hlv)
  refine reach_vcg_whileRelH hIK hF hP hI (fun _ _ _ _ _ _ _ _ _ _ h0 _ => absurd h0 (by simp [rx, cmpNum]))
    (fun m₀' M' hF' _ _ _ hb _ _ _ _ hI' => h m₀' M' hF' hb hI')

/-- **`while (q < t) body` with `q`'s lower block dead**: `q`, a local
that is no cell, holds the uncommitted ambiguity `.amb b₁ b₂ i` with
`b₁` dead and `b₂` alive (`litF`: the start of `b₂`, as `Mem.norm` reads
it and as a commit would), `t` one past the end of `b₂`: the loop is
entered. -/
theorem whileDeadLow (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (ht : ptrCellAt M st.b 0 8 = some (.blk b₂ (M.blockSize b₂) .whole))
    (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = false) (hlv : M.isLiveObject b₂) (hs₂ : 0 < M.blockSize b₂)
    {body : Stmt} (hI : I (.stmt (.while (lt l) body) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → M'.blocks = M.blocks →
      I (.stmt body (.loopWhile (lt l) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (lt l) body k) A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (lt l) body) k A stk M, log) := by
  have ha₂ : M.aliveB b₂ = true := by
    obtain ⟨blk, hb, ha, -⟩ := hlv
    simp only [Mem.aliveB, hb]; exact ha
  have hE : HCells M [] := fun _ hc => absurd hc List.not_mem_nil
  have hoff : ∀ c ∈ ([] : List HCell), c.sb ≠ sq.b := fun _ hc => absurd hc List.not_mem_nil
  have hqv := hF.ptrVal_at (l₁ := l) (l₂ := l) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := tP)
    hlq hlo (ptrCellAt_to_hview_off hoff hq)
  have htv := hF.ptrVal_at (l₁ := l) (l₂ := l) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := tP)
    hlt hlo (ptrCellAt_to_hview_off (fun _ hc => absurd hc List.not_mem_nil) ht)
  have hlit : litF (hview M []) (.amb b₁ b₂ i .whole) = .blk b₂ 0 .whole := by
    simp [litF, hview_choiceOf, hview_aliveB, hch, ha₁, ha₂]
  have hk := FKeep.of_noAmb (M := M) (E := []) (fun _ hc => absurd hc List.not_mem_nil)
  have hP := PRelH.of hF.base.ok hE (fun _ hc => absurd hc List.not_mem_nil) (o := .lt) (.inl rfl)
    (.conv (.inl rfl) .var) (.conv (.inl rfl) .var) hqv htv hlit (litF_blk _ _ _ _) (hk _) (hk _)
    (isLiveObject_to_hview hlv)
  refine reach_vcg_whileRelH hIK hF hP hI
    (fun m₀' M' hF' _ _ _ hb _ _ _ _ hI' => h m₀' M' hF' hb hI')
    (fun _ _ _ _ _ _ _ _ _ _ h0 _ => absurd h0 (by simp [rx, cmpNum, hs₂]))

/-- **The raw choices kept, consumed** (`reach_vcg_iteRelTo`, through
`reach_vcg_iteRelH`): the test of `iteEnters`, its branch given every
raw entry (`some v`) of the entry memory's choice table still recorded
in the branch memory (the raw conjunct of the rule's choice export). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st)
    (hspq : sp.b ≠ sq.b) (htp : sp.b ≠ st.b) (htq : sq.b ≠ st.b) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (ht : ptrCellAt M st.b 0 8 = some (.blk b₂ (M.blockSize b₂) .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (hs₁ : 0 < M.blockSize b₁)
    (hlv : M.isLiveObject b₂) (hs₂ : 0 < M.blockSize b₂) {tb eb : Stmt}
    (hI : I (.stmt (.ite (lt l) tb eb) k A stk M, log))
    (h : ∀ M', (∀ j v, m₀.ambChoice j = some v → M'.ambChoice j = some v) →
      I (.stmt tb k A stk M', log) → Reach (openLTS L E') I W Q (.stmt tb k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (lt l) tb eb) k A stk M, log) := by
  obtain ⟨hE, hv⟩ := entersView (l := l) hF hlq hlt hspq htp htq hlo hp hq ht hne hch ha₁ hs₁ hlv hs₂
  exact reach_vcg_iteRelTo hIK hF hE hsame (.inl rfl) (.conv (.inl rfl) .var) (.conv (.inl rfl) .var) hv hI
    fun _ M' _ _ _ _ _ hq' _ _ hI' => by
      obtain ⟨f, hM, -, hmono⟩ := hq'
      simpa using h M' (fun j v hj => by rw [hM]; exact hmono j v hj) (by simpa using hI')

/-- **The raw choices kept, consumed, in a loop** (`reach_vcg_whileRelTo`,
through `reach_vcg_whileRelH`): the test of `whileEnters`, the body
given the entry memory's raw choices still recorded, as above. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st)
    (hspq : sp.b ≠ sq.b) (htp : sp.b ≠ st.b) (htq : sq.b ≠ st.b) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (ht : ptrCellAt M st.b 0 8 = some (.blk b₂ (M.blockSize b₂) .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) (ha₁ : M.aliveB b₁ = true) (hs₁ : 0 < M.blockSize b₁)
    (hlv : M.isLiveObject b₂) (hs₂ : 0 < M.blockSize b₂) {body : Stmt}
    (hI : I (.stmt (.while (lt l) body) k A stk M, log))
    (h : ∀ M', (∀ j v, m₀.ambChoice j = some v → M'.ambChoice j = some v) →
      I (.stmt body (.loopWhile (lt l) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (lt l) body k) A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (lt l) body) k A stk M, log) := by
  obtain ⟨hE, hv⟩ := entersView (l := l) hF hlq hlt hspq htp htq hlo hp hq ht hne hch ha₁ hs₁ hlv hs₂
  refine reach_vcg_whileRelTo hIK hF hE hsame (.inl rfl) (.conv (.inl rfl) .var) (.conv (.inl rfl) .var) hv hI
    (fun _ M' _ _ _ _ _ hq' _ _ _ hI' => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ h0 _ => absurd h0 (by decide))
  obtain ⟨f, hM, -, hmono⟩ := hq'
  exact h M' (fun j v hj => by rw [hM]; exact hmono j v hj) hI'

/-- **The raw choices kept, consumed, at the loop's exit**
(`reach_vcg_whileRelTo`'s and `reach_vcg_whileRelH`'s exit
continuation): the test of `whileEmpty`, false, the `.null`
continuation given every raw entry (`some v`) of the entry memory's
choice table still recorded. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sq st : Slot}
    (hlq : look S "q" = some sq) (hlt : look S "t" = some st) (hlo : LayOK L A tP .ptr)
    {b₁ b₂ : BlockId} {i : Nat}
    (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole)) (ht : ptrCellAt M st.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hch : M.choiceOf i = some false ∨ (M.choiceOf i = none ∧ M.aliveB b₂ = false))
    (hlv : M.isLiveObject b₁) {body : Stmt}
    (hI : I (.stmt (.while (lt l) body) k A stk M, log))
    (h : ∀ M', (∀ j v, m₀.ambChoice j = some v → M'.ambChoice j = some v) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (lt l) body) k A stk M, log) := by
  have hE : HCells M [] := fun _ hc => absurd hc List.not_mem_nil
  have hv : ∀ {x : String} {s : Slot}, look S x = some s → ptrCellAt M s.b 0 8 = some (.amb b₁ b₂ i .whole) →
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M []) (pv x l) = some (.amb b₁ b₂ i .whole) := fun hl hc =>
    hF.ptrVal_at hl hlo (ptrCellAt_to_hview_off (fun _ hc => absurd hc List.not_mem_nil) hc)
  have hlit : litF (hview M []) (.amb b₁ b₂ i .whole) = .blk b₁ (M.blockSize b₁) .whole := by
    rcases hch with hc | ⟨hc, ha⟩ <;> simp [litF, hview_choiceOf, hview_aliveB, hview_blockSize, *]
  have hk := FKeep.of_noAmb (M := M) (E := []) (fun _ hc => absurd hc List.not_mem_nil) (.amb b₁ b₂ i .whole)
  have hP := PRelH.of hF.base.ok hE
    (fun _ hc => absurd hc List.not_mem_nil) (o := .lt) (.inl rfl) (.conv (.inl rfl) .var) (.conv (.inl rfl) .var)
    (hv hlq hq) (hv hlt ht) hlit hlit hk hk (isLiveObject_to_hview hlv)
  refine reach_vcg_whileRelH hIK hF hP hI (fun _ _ _ _ _ _ _ _ _ _ h0 _ => absurd h0 (by simp [rx, cmpNum]))
    (fun _ M' _ _ _ _ _ hq' _ _ _ hI' => ?_)
  obtain ⟨f, hM, -, hmono⟩ := hq'
  exact h M' (fun j v hj => by rw [hM]; exact hmono j v hj) hI'

end

end VerifiedCC.Logic.VCG.Examples.HeapRelEx
