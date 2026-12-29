/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAsgCmp
import TrackerTheorems.VCG.Examples.HeapCompound

/-!
# `(q[1] = p[0]) == x` through an ambiguous pointer cell

For `VCG/HeapAsgCmp.lean`, in `HeapAmb.lean`'s setting: `p` holds the
start of `b₁`, `q` the ambiguity `.amb b₁ b₂ i` with no choice made,
`b₂` a block with a writable `int` slot at the written offset, reused
(below the entry memory's `next`) or a block of the environment's heap,
`x` an `int` local. `q[1]` commits `q`'s class at the pointer step
`q + 1`; `*q` (`iteStore0`) at the store itself. orbjoin's
`if ((orbits[i] = orbits[orbits[i]]) == i)` shape: the stored element
reads back `p[0]`'s value and the branch is the comparison of it with
`x`'s. The written block holds none of the cells: they are in `p`'s and
`q`'s slots, and no slot of the frame is in a destination block
(`FrB.dest_ne_slot`). `x`'s value in the view, its reads avoiding `b₂`
and its values agreeing across the write are hypotheses, as in
`Examples/AsgCmp.lean`.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapAsgCmpEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx VerifiedCC.Logic.VCG.Examples.HeapDestEx

/-- The value of the `int` local `x`. -/
abbrev xv (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "x")) tI .lvalue l) false false []) tI .rvalue l

/-- `(q[1] = p[0]) == x`. -/
abbrev cnd (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq (.signed 32) (.mk (.assign (lidx "q" 1 l) (idx "p" 0 l)) tI .rvalue l) (xv l) false) tI .rvalue l

/-- `(*q = p[0]) == x`. -/
abbrev cnd0 (l : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq (.signed 32) (.mk (.assign (lder "q" l) (idx "p" 0 l)) tI .rvalue l) (xv l) false) tI .rvalue l

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if ((q[1] = p[0]) == x) t else f` into a destination `b₂`**, either
branch of `HeapDest`: the branch `p[0] == x` picks, its memory the write
applied to one with `HInv`, where `q[1]` reads back `p[0]`'s value. -/
theorem iteStore (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁)
    (hd : HeapDest m₀ M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {y : Int}
    (hy : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (xv l) = some y)
    (hag : ∀ e₀, Sub e₀ (xv l) → ValsAgree ⟨L, A⟩ (hview (VerifiedCC.Logic.setMem M b₂ 4 (ib (f₁ 0)))
      (cells sp.b sq.b b₁ b₂ i)) (hview M (cells sp.b sq.b b₁ b₂ i)) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) b₂ (xv l)) {t f : Stmt}
    (hI : I (.stmt (.ite (cnd l) t f) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ 4 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q
        (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cnd l) t f) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hcne : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, c.sb ≠ b₂ := by
    intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hne₂ : ∀ {s : Slot} {x : String}, look S x = some s → s.b ≠ b₂ := fun hl =>
      hF.dest_ne_slot hd (lookL_mem hl).1
    rcases hc with rfl | rfl
    · exact hne₂ hlp
    · exact hne₂ hlq
  refine reach_vcg_iteAsgHDest hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hd (hfrag_idx "p" 0 l) hv
    (by decide) (.conv (.inl rfl) .var) hy hag hav hcne hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hd₁ hE₁ hI' => ?_
  have e₁ : (cmpRes .eq (f₁ 0) y ≠ 0) = (f₁ 0 = y) := by
    by_cases hz : f₁ 0 = y <;> simp [cmpRes, cmpNum, hz]
  simp only [e₁] at hI' ⊢
  exact h m₀' M₁ hF₁ hI₁ hd₁ hE₁ (cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _) hI'

/-- **`if ((*q = p[0]) == x) t else f`, the store the first commit of `q`'s
class**: `*q`'s location is the uncommitted ambiguity itself, so the
assignment's own store records the choice (and is not deferred); the
element at `b₂`'s start reads back `p[0]`'s value. -/
theorem iteStore0 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁)
    (hd : HeapDest m₀ M b₂) (hs : SlotAt M b₂ 0 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {y : Int}
    (hy : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (xv l) = some y)
    (hag : ∀ e₀, Sub e₀ (xv l) → ValsAgree ⟨L, A⟩ (hview (VerifiedCC.Logic.setMem M b₂ 0 (ib (f₁ 0)))
      (cells sp.b sq.b b₁ b₂ i)) (hview M (cells sp.b sq.b b₁ b₂ i)) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) b₂ (xv l)) {t f : Stmt}
    (hI : I (.stmt (.ite (cnd0 l) t f) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 0 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 0 (ib (f₁ 0))) (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))) b₂ 0 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q
        (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cnd0 l) t f) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hloc : locVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (lder "q" l) = some (.blk b₂ 0 .whole) := by
    rw [locVal_deref]; exact hqv
  have hcne : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, c.sb ≠ b₂ := by
    intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hne₂ : ∀ {s : Slot} {x : String}, look S x = some s → s.b ≠ b₂ := fun hl =>
      hF.dest_ne_slot hd (lookL_mem hl).1
    rcases hc with rfl | rfl
    · exact hne₂ hlp
    · exact hne₂ hlq
  refine reach_vcg_iteAsgHDest hIK hF hE (hfrag_lder "q" l) hloc rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hd (hfrag_idx "p" 0 l) hv
    (by decide) (.conv (.inl rfl) .var) hy hag hav hcne hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hd₁ hE₁ hI' => ?_
  have e₁ : (cmpRes .eq (f₁ 0) y ≠ 0) = (f₁ 0 = y) := by
    by_cases hz : f₁ 0 = y <;> simp [cmpRes, cmpNum, hz]
  simp only [e₁] at hI' ⊢
  exact h m₀' M₁ hF₁ hI₁ hd₁ hE₁ (cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _) hI'

/-- The reuse case: `b₂` below the entry memory's `next`, live and
pointed to by `q`'s cell. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁)
    (hb : b₂ < m₀.next) (hlv : LiveAt M b₂ 8 4) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂)
    (hK : ∀ b, K b → b < m₀.next) {y : Int}
    (hy : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (xv l) = some y)
    (hag : ∀ e₀, Sub e₀ (xv l) → ValsAgree ⟨L, A⟩ (hview (VerifiedCC.Logic.setMem M b₂ 4 (ib (f₁ 0)))
      (cells sp.b sq.b b₁ b₂ i)) (hview M (cells sp.b sq.b b₁ b₂ i)) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) b₂ (xv l)) {t f : Stmt}
    (hI : I (.stmt (.ite (cnd l) t f) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ 4 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q
        (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cnd l) t f) k A stk M, log) :=
  iteStore hIK hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ (HeapDest.of_reuse hb hlv (ptrToAt_q hq hne hch)) hs
    hKb hK hy hag hav hI h

/-- The other branch: `b₂` a block of the environment's heap. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁)
    (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {y : Int}
    (hy : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (xv l) = some y)
    (hag : ∀ e₀, Sub e₀ (xv l) → ValsAgree ⟨L, A⟩ (hview (VerifiedCC.Logic.setMem M b₂ 4 (ib (f₁ 0)))
      (cells sp.b sq.b b₁ b₂ i)) (hview M (cells sp.b sq.b b₁ b₂ i)) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) b₂ (xv l)) {t f : Stmt}
    (hI : I (.stmt (.ite (cnd l) t f) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (ib (f₁ 0))) (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))) b₂ 4 4 true 4 = some (wrapInt true 4 (f₁ 0)) →
      I (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q
        (.stmt (if f₁ 0 = y then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cnd l) t f) k A stk M, log) :=
  iteStore hIK hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ (.inl hh) hs hKb hK hy hag hav hI h

/-- **The raw choices kept, consumed** (`reach_vcg_iteAsgHDest`): the
test of `iteStore`, the branch given every raw entry (`some v`) of the
entry memory's choice table still recorded in the branch memory (the raw
conjunct of the rule's choice export; `setMem` keeps the table). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁)
    (hd : HeapDest m₀ M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {y : Int}
    (hy : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (xv l) = some y)
    (hag : ∀ e₀, Sub e₀ (xv l) → ValsAgree ⟨L, A⟩ (hview (VerifiedCC.Logic.setMem M b₂ 4 (ib (f₁ 0)))
      (cells sp.b sq.b b₁ b₂ i)) (hview M (cells sp.b sq.b b₁ b₂ i)) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) b₂ (xv l)) {t f : Stmt}
    (hI : I (.stmt (.ite (cnd l) t f) k A stk M, log))
    (h : ∀ M₁ : Mem, (∀ j v, m₀.ambChoice j = some v →
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))).ambChoice j = some v) →
      I (.stmt (if cmpRes .eq (f₁ 0) y ≠ 0 then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q
        (.stmt (if cmpRes .eq (f₁ 0) y ≠ 0 then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (ib (f₁ 0))),
          log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cnd l) t f) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hcne : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, c.sb ≠ b₂ := by
    intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hne₂ : ∀ {s : Slot} {x : String}, look S x = some s → s.b ≠ b₂ := fun hl =>
      hF.dest_ne_slot hd (lookL_mem hl).1
    rcases hc with rfl | rfl
    · exact hne₂ hlp
    · exact hne₂ hlq
  refine reach_vcg_iteAsgHDest hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hd (hfrag_idx "p" 0 l) hv
    (by decide) (.conv (.inl rfl) .var) hy hag hav hcne hKb hK hI
    fun m₀' M₁ _ _ _ _ hq' _ _ _ _ hI' => h M₁ ?_ hI'
  obtain ⟨f, hM, -, hmono⟩ := hq'
  have e : ∀ m : Mem, ∀ bs, (VerifiedCC.Logic.setMem m b₂ 4 bs).ambChoice = m.ambChoice := fun m bs => by
    unfold VerifiedCC.Logic.setMem; split <;> rfl
  intro j v hj
  rw [e, hM]
  exact hmono j v hj

/-- **The raw choices kept, consumed, the store the first commit**
(`reach_vcg_iteAsgHDest`): the test of `iteStore0`,
`if ((*q = p[0]) == x)`, whose store through the uncommitted `*q`
records the choice in the same reduction as the byte write; the branch
is given every raw entry (`some v`) of the entry memory's choice table
still recorded in the branch memory. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ : Nat} {f₁ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁)
    (hd : HeapDest m₀ M b₂) (hs : SlotAt M b₂ 0 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {y : Int}
    (hy : pureVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (xv l) = some y)
    (hag : ∀ e₀, Sub e₀ (xv l) → ValsAgree ⟨L, A⟩ (hview (VerifiedCC.Logic.setMem M b₂ 0 (ib (f₁ 0)))
      (cells sp.b sq.b b₁ b₂ i)) (hview M (cells sp.b sq.b b₁ b₂ i)) e₀)
    (hav : LoadsAvoid ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) b₂ (xv l)) {t f : Stmt}
    (hI : I (.stmt (.ite (cnd0 l) t f) k A stk M, log))
    (h : ∀ M₁ : Mem, (∀ j v, m₀.ambChoice j = some v →
        (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))).ambChoice j = some v) →
      I (.stmt (if cmpRes .eq (f₁ 0) y ≠ 0 then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))), log) →
      Reach (openLTS L E') I W Q
        (.stmt (if cmpRes .eq (f₁ 0) y ≠ 0 then t else f) k A stk (VerifiedCC.Logic.setMem M₁ b₂ 0 (ib (f₁ 0))),
          log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (cnd0 l) t f) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hloc : locVal ⟨L, A⟩ (hview M (cells sp.b sq.b b₁ b₂ i)) (lder "q" l) = some (.blk b₂ 0 .whole) := by
    rw [locVal_deref]; exact hqv
  have hcne : ∀ c ∈ cells sp.b sq.b b₁ b₂ i, c.sb ≠ b₂ := by
    intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hne₂ : ∀ {s : Slot} {x : String}, look S x = some s → s.b ≠ b₂ := fun hl =>
      hF.dest_ne_slot hd (lookL_mem hl).1
    rcases hc with rfl | rfl
    · exact hne₂ hlp
    · exact hne₂ hlq
  refine reach_vcg_iteAsgHDest hIK hF hE (hfrag_lder "q" l) hloc rfl
    (by simp [volFree, namedObj, ptrObj]) hacc rfl ⟨blk₂, hb₂, hok, hw⟩ hd (hfrag_idx "p" 0 l) hv
    (by decide) (.conv (.inl rfl) .var) hy hag hav hcne hKb hK hI
    fun m₀' M₁ _ _ _ _ hq' _ _ _ _ hI' => h M₁ ?_ hI'
  obtain ⟨f, hM, -, hmono⟩ := hq'
  have e : ∀ m : Mem, ∀ bs, (VerifiedCC.Logic.setMem m b₂ 0 bs).ambChoice = m.ambChoice := fun m bs => by
    unfold VerifiedCC.Logic.setMem; split <;> rfl
  intro j v hj
  rw [e, hM]
  exact hmono j v hj

end

end VerifiedCC.Logic.VCG.Examples.HeapAsgCmpEx
