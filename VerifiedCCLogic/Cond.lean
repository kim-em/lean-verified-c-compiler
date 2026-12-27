/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Rules

/-!
# Conditions: pointer equality and the logical operators

A condition is what a `while`, `for` or `if` tests: a pure integer
expression (`pureVal`), or one built from such expressions and from
pointer comparisons with `!`, `&&` and `||`. Its value is `condVal`.
An operand of `!`, `&&` or `||` may also be a pure pointer (`ptrVal`),
as in `!p || !p->next` or `p && p->next`: its truth is its comparison
with null (C17 6.5.3.3p5, 6.5.13p3, 6.5.14p3), 0 for a null pointer and
1 for a pointer into a live block, a nonzero address or an ambiguous
pointer with both candidates live (`ptrTruthVal`, `opTruth`). Where
the evaluation needs the truth of a pointer into a dead block or of an
ambiguous pointer with a dead candidate, `ptrTruthVal` gives none, so the
condition has no `condVal` (a skipped operand, as `p` in `1 || p` or
`0 && p`, is not needed); a bare pointer as the whole condition (#1154)
is outside `condVal`.

`p == q` and `p != q` (`Red.ptrEq`) are covered where `Mem.PtrEq`
determines the outcome (`ptrEqVal`, `ptrEqVal_det`): two pointers into
one live block (`sameBlock`: the comparison of the offsets); a pointer
into a live block and null (unequal, if the block's revealed address, if
any, plus the offset is not 0, `nonNullB`); two pointers strictly inside
two distinct live blocks with overlapping lifetimes and, if both are
revealed, distinct addresses (unequal, `apartB`); an ambiguous pointer
`amb b₁ b₂ i` and null, either order, with both blocks alive and neither
block's address 0 at its end or start (unequal, `ambNonNullB`); two
integer addresses (`known`). So are `<`, `>`, `<=` and `>=` (`Red.ptrRel`, C17 6.5.8p5)
for two pointers into one live object (`Mem.SameObj.blk`), which record
nothing. `Red.ptrEq` records its outcome as a placement constraint
(`Mem.observe`), so evaluating a condition may change the memory, but
only so: the memory it ends in is `Observed` from the one it started in.
An observed memory has the same blocks (`Observed.blocks`), so the same
evaluator results (`Observed.condVal_eq` and the like), and the same
consistent placements (`Observed.consistent_iff`): every constraint it
adds holds in every consistent placement (`ObsCon.holds`). Only its list
of constraints differs, which what reads it (an environment's view of
the memory) can see. `condVal` reads the blocks' addresses and lifetimes
(`ptrEqVal`), so it is kept by a memory with the same blocks
(`condVal_blocks`), not by one with only the same cells.

`a && b` and `a || b` evaluate `a`, then `b` only if `a` does not decide
(`Red.logAndL`, `Red.logOrL`, the `seqd` continuation and `Red.logR`).

`CE X m e r` says that `r` is the condition `e` partly evaluated; its
pure parts are `PE`. Every step of such a state is silent and keeps the
invariant in the observed memory (`step_CE`), and there is one, so a
condition evaluates silently to its value (`exec_cond`). The statement
rules `exec_whileC`, `exec_iteC`, `exec_forC` and `exec_retC` use it.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Observed memories -/

/-- A constraint that records the comparison of two pointers into one
live block of `m`, as `Red.ptrEq` does for them: it holds in every
placement. -/
def SameBlockCon (m : Mem) (c : PlaceCon) : Prop :=
  ∃ b o₁ o₂, m.isAlive b ∧ c = ⟨.blk b o₁, .blk b o₂, o₁ == o₂⟩

/-- **A constraint `Red.ptrEq` records whose outcome holds in every
consistent placement of `m`** (`ObsCon.holds`): two pointers into one live
block (`SameBlockCon`); a pointer into a live block and the null pointer,
unequal (`Consistent` places every block at a positive address); two
integer addresses; two pointers strictly inside two distinct live
blocks whose lifetimes overlap, unequal (`Consistent` keeps such blocks
apart); or an unresolved ambiguous pointer and null, either order,
unequal (`nullAmbR`, `nullAmbL`: its location is `b₂`'s, which
`Consistent` places at a positive address; both blocks are alive, as
`ConsBelow` needs of the location). -/
inductive ObsCon (m : Mem) : PlaceCon → Prop
  | sameBlock {b o₁ o₂} : m.isAlive b → ObsCon m ⟨.blk b o₁, .blk b o₂, o₁ == o₂⟩
  | nullR {b o} : m.isAlive b → ObsCon m ⟨.blk b o, .addr 0, false⟩
  | nullL {b o} : m.isAlive b → ObsCon m ⟨.addr 0, .blk b o, false⟩
  | nullAmbR {b₁ b₂ i} : m.isAlive b₁ → m.isAlive b₂ → ObsCon m ⟨.amb b₁ b₂ i, .addr 0, false⟩
  | nullAmbL {b₁ b₂ i} : m.isAlive b₁ → m.isAlive b₂ → ObsCon m ⟨.addr 0, .amb b₁ b₂ i, false⟩
  | addr {x y} : ObsCon m ⟨.addr x, .addr y, x == y⟩
  | apart {b₁ b₂ o₁ o₂ blk₁ blk₂} : b₁ ≠ b₂ → m.blocks b₁ = some blk₁ → m.blocks b₂ = some blk₂ →
      blk₁.alive → blk₂.alive → o₁ < blk₁.size → o₂ < blk₂.size →
      Mem.lifetimesOverlap blk₁ blk₂ → Mem.lifetimesOverlap blk₂ blk₁ → ObsCon m ⟨.blk b₁ o₁, .blk b₂ o₂, false⟩

theorem SameBlockCon.obsCon {m : Mem} {c : PlaceCon} (h : SameBlockCon m c) : ObsCon m c := by
  obtain ⟨b, o₁, o₂, hb, rfl⟩ := h; exact .sameBlock hb

/-- The blocks of `m` alive there, with the same size and lifetime in
`m'`: what an `ObsCon` asks of a memory. -/
def LiveSame (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.alive = true →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = true ∧ blk'.size = blk.size ∧ blk'.born = blk.born ∧
      blk'.died = blk.died

theorem LiveSame.of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : LiveSame m m' :=
  fun b blk hb ha => ⟨blk, by rw [h]; exact hb, ha, rfl, rfl, rfl⟩

theorem LiveSame.isAlive {m m' : Mem} (h : LiveSame m m') {b : BlockId} (hb : m.isAlive b) : m'.isAlive b := by
  obtain ⟨blk, hb, ha⟩ := hb
  obtain ⟨blk', hb', ha', -⟩ := h b blk hb ha
  exact ⟨blk', hb', ha'⟩

/-- An `ObsCon` moves to a memory with the same live blocks. -/
theorem ObsCon.mono {m m' : Mem} {c : PlaceCon} (h : ObsCon m c) (hl : LiveSame m m') : ObsCon m' c := by
  cases h with
  | sameBlock hb => exact .sameBlock (hl.isAlive hb)
  | nullR hb => exact .nullR (hl.isAlive hb)
  | nullL hb => exact .nullL (hl.isAlive hb)
  | nullAmbR h₁ h₂ => exact .nullAmbR (hl.isAlive h₁) (hl.isAlive h₂)
  | nullAmbL h₁ h₂ => exact .nullAmbL (hl.isAlive h₁) (hl.isAlive h₂)
  | addr => exact .addr
  | apart hne h₁ h₂ ha₁ ha₂ hs₁ hs₂ hov₁ hov₂ =>
    obtain ⟨blk₁', h₁', ha₁', hz₁, hb₁, hd₁⟩ := hl _ _ h₁ ha₁
    obtain ⟨blk₂', h₂', ha₂', hz₂, hb₂, hd₂⟩ := hl _ _ h₂ ha₂
    refine .apart hne h₁' h₂' ha₁' ha₂' (hz₁ ▸ hs₁) (hz₂ ▸ hs₂) ?_ ?_
    · simpa [Mem.lifetimesOverlap, hb₁, hd₂] using hov₁
    · simpa [Mem.lifetimesOverlap, hb₂, hd₁] using hov₂

/-- **An observation holds in every consistent placement.** -/
theorem ObsCon.holds {m : Mem} {c : PlaceCon} (h : ObsCon m c) {pl : BlockId → Nat} (hpl : Mem.Consistent m pl) :
    decide (Mem.locOf pl c.p = Mem.locOf pl c.q) = c.eq := by
  cases h with
  | @sameBlock b o₁ o₂ => by_cases ho : o₁ = o₂ <;> simp [Mem.locOf, ho]
  | nullR hb =>
    obtain ⟨blk, hb, -⟩ := hb
    have := (hpl.1 _ _ hb).2.1
    simp [Mem.locOf]; omega
  | nullL hb =>
    obtain ⟨blk, hb, -⟩ := hb
    have := (hpl.1 _ _ hb).2.1
    simp [Mem.locOf]; omega
  | nullAmbR _ hb =>
    obtain ⟨blk, hb, -⟩ := hb
    have := (hpl.1 _ _ hb).2.1
    simp [Mem.locOf]; omega
  | nullAmbL _ hb =>
    obtain ⟨blk, hb, -⟩ := hb
    have := (hpl.1 _ _ hb).2.1
    simp [Mem.locOf]; omega
  | @addr x y =>
    by_cases e : x = y
    · simp [Mem.locOf, e]
    · have : ¬ x.toNat = y.toNat := fun h' => e (BitVec.eq_of_toNat_eq h')
      simp [Mem.locOf, e, this]
  | apart hne h₁ h₂ _ _ hs₁ hs₂ hov₁ hov₂ =>
    have := hpl.2.1 _ _ _ _ hne h₁ h₂ hov₁ hov₂
    simp only [Mem.locOf]
    exact decide_eq_false (by omega)

/-- `m'` is `m` with more constraints recorded by pointer comparisons
whose outcomes hold in every consistent placement (`ObsCon`). -/
def Observed (m m' : Mem) : Prop :=
  ∃ cs : List PlaceCon, m' = { m with constraints := cs ++ m.constraints } ∧ ∀ c ∈ cs, ObsCon m c

namespace Observed

theorem refl (m : Mem) : Observed m m := ⟨[], by simp, by simp⟩

theorem blocks {m m' : Mem} (h : Observed m m') : m'.blocks = m.blocks := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : Observed m₁ m₂) (h₂ : Observed m₂ m₃) : Observed m₁ m₃ := by
  obtain ⟨cs₁, rfl, hc₁⟩ := h₁
  obtain ⟨cs₂, rfl, hc₂⟩ := h₂
  refine ⟨cs₂ ++ cs₁, by simp, ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact (hc₂ c hc).mono (LiveSame.of_blocks rfl)
  · exact hc₁ c hc

theorem next {m m' : Mem} (h : Observed m m') : m'.next = m.next := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem clock {m m' : Mem} (h : Observed m m') : m'.clock = m.clock := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem ambChoice {m m' : Mem} (h : Observed m m') : m'.ambChoice = m.ambChoice := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem ambRep {m m' : Mem} (h : Observed m m') : m'.ambRep = m.ambRep := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem ambNext {m m' : Mem} (h : Observed m m') : m'.ambNext = m.ambNext := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem extCalls {m m' : Mem} (h : Observed m m') : m'.extCalls = m.extCalls := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

theorem choiceT {m m' : Mem} (h : Observed m m') : ChoiceT m' m := ChoiceT.of_eq h.ambChoice h.ambRep

/-- Everything but the constraints is as it was. -/
theorem rest {m m' : Mem} (h : Observed m m') : { m' with constraints := m.constraints } = m := by
  obtain ⟨cs, rfl, -⟩ := h; rfl

/-- The constraints added, each an `ObsCon`. -/
theorem constraints {m m' : Mem} (h : Observed m m') :
    ∃ cs, m'.constraints = cs ++ m.constraints ∧ ∀ c ∈ cs, ObsCon m c := by
  obtain ⟨cs, rfl, hc⟩ := h; exact ⟨cs, rfl, hc⟩

theorem cellsEq {m m' : Mem} (h : Observed m m') : CellsEq m' m :=
  ⟨fun b => by simp [shapeOf, h.blocks], h.choiceT⟩

theorem cellsLE {m m' : Mem} (h : Observed m m') : CellsLE m' m := h.cellsEq.le

theorem pureVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) : pureVal X m' e = pureVal X m e :=
  pureVal_cellsEq h.cellsEq e

theorem ptrVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) : ptrVal X m' e = ptrVal X m e :=
  ptrVal_cellsEq h.cellsEq e

theorem isAlive_iff {m m' : Mem} (h : Observed m m') (b : BlockId) : m'.isAlive b ↔ m.isAlive b := by
  simp [Mem.isAlive, h.blocks]

/-- The comparison `Red.ptrEq` makes of two pointers into one live block. -/
theorem observe {m : Mem} {b : BlockId} {s₁ s₂ : PtrSub} (hb : m.isAlive b) (o₁ o₂ : Nat) :
    Observed m (m.observe (.blk b o₁ s₁) (.blk b o₂ s₂) (o₁ == o₂)) :=
  ⟨[⟨.blk b o₁, .blk b o₂, o₁ == o₂⟩], rfl, by simpa using ObsCon.sameBlock hb⟩

/-- One recorded comparison whose outcome is an `ObsCon`. -/
theorem observe_obsCon {m : Mem} {p q : Ptr} {r : Bool} (h : ObsCon m ⟨p.loc, q.loc, r⟩) :
    Observed m (m.observe p q r) :=
  ⟨[⟨p.loc, q.loc, r⟩], rfl, by simpa using h⟩

/-- **An observation holds in every placement.** -/
theorem sameBlockCon_holds {m : Mem} {c : PlaceCon} (h : SameBlockCon m c) (pl : BlockId → Nat) :
    decide (Mem.locOf pl c.p = Mem.locOf pl c.q) = c.eq := by
  obtain ⟨b, o₁, o₂, -, rfl⟩ := h
  by_cases ho : o₁ = o₂ <;> simp [Mem.locOf, ho]

/-- **An observed memory has the placements its origin has.** -/
theorem consistent_iff {m m' : Mem} (h : Observed m m') (pl : BlockId → Nat) :
    Mem.Consistent m' pl ↔ Mem.Consistent m pl := by
  obtain ⟨cs, rfl, hc⟩ := h
  simp only [Mem.Consistent, List.mem_append]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩; exact ⟨h₁, h₂, fun c hc' => h₃ c (.inr hc')⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun c hc' => ?_⟩
    rcases hc' with hc' | hc'
    · exact (hc c hc').holds ⟨h₁, h₂, h₃⟩
    · exact h₃ c hc'

theorem placement_iff {m m' : Mem} (h : Observed m m') (pl : BlockId → Nat) :
    Mem.Placement m' pl ↔ Mem.Placement m pl := by
  have hb : ∀ pl, Mem.Bounded m' pl ↔ Mem.Bounded m pl := fun pl => by simp [Mem.Bounded, h.blocks]
  simp only [Mem.Placement, h.consistent_iff, hb]

end Observed

/-! ### The value of a condition -/

/-- The value of a relational comparison `<`, `>`, `<=` or `>=` of two
pointers into one live object (`Red.ptrRel`, `Mem.SameObj.blk`, C17
6.5.8p5): the comparison of their offsets. Any other operator (`==` and
`!=`, which `Red.ptrEq` takes, C17 6.5.9p6) has no value here. -/
def ptrRelVal (m : Mem) (o : CmpOp) : Option Ptr → Option Ptr → Option Int
  | some (.blk b₁ o₁ _), some (.blk b₂ o₂ _) =>
    if (o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) ∧ b₁ = b₂ ∧ liveObjB m b₁ = true then
      some (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)
    else none
  | _, _ => none

theorem ptrRelVal_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (o : CmpOp) (p q : Option Ptr) :
    ptrRelVal m₁ o p q = ptrRelVal m o p q := by
  unfold ptrRelVal
  split <;> simp [liveObjB_liveLE h.liveLE]

/-- The memory reads a pointer as it reads its literal (`litC`). -/
theorem norm_litC (m : Mem) (p : Ptr) : m.norm (litC m p) = m.norm p := by
  cases p with
  | amb b₁ b₂ i s =>
    simp only [litC]; split
    · rename_i h; simp [Mem.norm, h]
    · rfl
  | _ => rfl

/-- `norm_litC` in a memory with at least `m`'s classes committed. -/
theorem norm_litC_le {m₁ m : Mem} (h : ChoiceLE m₁ m) (p : Ptr) : m₁.norm (litC m p) = m₁.norm p := by
  cases p with
  | amb b₁ b₂ i s =>
    simp only [litC]; split
    · rename_i hc; simp [Mem.norm, h i hc]
    · rfl
  | _ => rfl

/-- **The truth of a pointer** (`Mem.ptrTruth`, as `truth` takes it: C17
6.5.3.3p5, 6.5.13p3, 6.5.14p3 and 6.5.15p4 compare the operand with 0):
0 for the null pointer (`.addr 0`), 1 for a pointer into a live block or
another integer address, and 1 for an ambiguous pointer (`.amb b₁ b₂`)
with both candidates live; none for a pointer into a block that is not
live (`ptrTruth` gives that none, the model's undefined use) and for an
ambiguous pointer with a candidate that is not. `truth` takes
`Mem.ptrTruth` of `Mem.norm`, which for an ambiguous pointer is the
pointer itself, `.blk b₁ (blockSize b₁)` or `.blk b₂ 0` by the recorded
choice and the candidates' liveness: with both live each of the three is
true, whatever the choice (`truth_ptr`); with one dead the choice decides
between true and none, so it is not covered (a stated limit). -/
def ptrTruthVal (m : Mem) : Ptr → Option Int
  | .addr a => some (if a = 0 then 0 else 1)
  | .blk b _ _ => if m.aliveB b then some 1 else none
  | .amb b₁ b₂ _ _ => if m.aliveB b₁ && m.aliveB b₂ then some 1 else none

/-- **The truth of an operand of `!`, `&&` or `||`** of type `t`, given its
value as a condition `c` (`condVal`) and as a pointer `p` (`ptrVal`): `c`
if it has one, else, for an operand of pointer type, the pointer's
(`ptrTruthVal`). An expression has at most one of the two
(`condVal_ptrVal`). -/
def opTruth (m : Mem) (t : QualType) (c : Option Int) (p : Option Ptr) : Option Int :=
  match c with
  | some x => some x
  | none => match t.ty with
    | .pointer _ => p.bind (ptrTruthVal m)
    | _ => none

@[simp] theorem opTruth_some (m : Mem) (t : QualType) (x : Int) (p : Option Ptr) : opTruth m t (some x) p = some x :=
  rfl

theorem opTruth_none {m : Mem} {t : QualType} {p : Option Ptr} {x : Int} (h : opTruth m t none p = some x) :
    ∃ q r, t.ty = .pointer q ∧ p = some r ∧ ptrTruthVal m r = some x := by
  simp only [opTruth] at h
  split at h
  · obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.mp h; exact ⟨_, r, ‹_›, hr, hx⟩
  · cases h

/-! ### Pointer equality -/

theorem aliveB_iff {m : Mem} {b : BlockId} : m.aliveB b = true ↔ m.isAlive b := by
  unfold Mem.aliveB Mem.isAlive
  cases h : m.blocks b <;> simp

theorem aliveB_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (b : BlockId) : m₁.aliveB b = m.aliveB b := by
  rcases (h.1 b).core with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, -, -, ha, -⟩ <;> simp [Mem.aliveB, *]

theorem aliveB_cellsEq {m₁ m : Mem} (h : CellsEq m₁ m) (b : BlockId) : m₁.aliveB b = m.aliveB b :=
  aliveB_cellsLE h.le b


/-- **Block `b` at offset `o` is not at address 0**: its address, if
revealed, plus `o` is not 0. This is what `Mem.PtrEq.known` needs to
make a pointer into a live block unequal to null; with no revealed address
`Mem.PtrEq` makes them unequal anyway, since every placement puts a block
at a positive address (`Mem.Consistent`). A memory with a consistent
placement has it for every block (`MemOK.nonNullB`, in
`TrackerTheorems/VCG/PtrEq.lean`). -/
def nonNullB (m : Mem) (b : BlockId) (o : Nat) : Bool :=
  match (m.blocks b).bind (·.addr) with
  | some a => a + o != 0
  | none => true

/-- **An ambiguous pointer `amb b₁ b₂ i` none of whose resolutions is
null**: `b₁` alive and not at address 0 at its one-past-end offset, `b₂`
alive and not at address 0 at its start. `Red.ptrEq` compares `m.norm` of
the pointer (Mem.lean, `norm`), which is the ambiguous pointer itself,
`.blk b₁ (blockSize b₁)` or `.blk b₂ 0`, by the recorded choice and the
blocks' liveness (the ambiguous pointer itself when no choice is recorded
and both blocks are alive, its address `b₂`'s). The test checks both
blocks' addresses, so it covers all three forms: each is unequal to
null, and the outcome does not depend on the choice. With either block
dead `ptrEqVal` gives none (a stated limit): with `b₁` dead, say freed
after the conversion that made the pointer, the choice decides whether
`Red.ptrEq` has a step at all (a dead one-past-end pointer has none, C17
6.2.4p2) or gives false. `IntToPtr.two` makes an ambiguous pointer only of
two live candidates (`Cand`). -/
def ambNonNullB (m : Mem) (b₁ b₂ : BlockId) : Bool :=
  m.aliveB b₁ && m.aliveB b₂ && nonNullB m b₁ (m.blockSize b₁) && nonNullB m b₂ 0

/-- `Mem.lifetimesOverlap` as a `Bool`. -/
def overlapB (k₁ k₂ : Block) : Bool :=
  match k₂.died with
  | none => true
  | some d => decide (k₁.born < d)

theorem overlapB_iff {k₁ k₂ : Block} : overlapB k₁ k₂ = true ↔ Mem.lifetimesOverlap k₁ k₂ := by
  unfold overlapB Mem.lifetimesOverlap; cases k₂.died <;> simp

/-- **Two pointers into distinct blocks that `Mem.PtrEq` makes unequal**:
both blocks alive, the offsets strictly inside them (a pointer one past
the end may be at the next object, C17 6.5.9p6), their lifetimes
overlapping both ways (so `Mem.Consistent` keeps them apart: no placement
makes them equal, `¬ MayAlias`), and, if both addresses are revealed
(`Mem.PtrEq.known`), the addresses apart. -/
def apartB (m : Mem) (b₁ o₁ b₂ o₂ : Nat) : Bool :=
  b₁ != b₂ && match m.blocks b₁, m.blocks b₂ with
  | some k₁, some k₂ =>
    k₁.alive && k₂.alive && decide (o₁ < k₁.size) && decide (o₂ < k₂.size) && overlapB k₁ k₂ && overlapB k₂ k₁ &&
      match k₁.addr, k₂.addr with
      | some a₁, some a₂ => a₁ + o₁ != a₂ + o₂
      | _, _ => true
  | _, _ => false

/-- **The outcome `Red.ptrEq` gives two pointers, when `Mem.PtrEq`
determines it** (`ptrEqVal_ptrEq`, `ptrEqVal_det`): `sameBlock`, the
comparison of the offsets; two distinct blocks kept apart (`apartB`),
unequal; a pointer into a live block and null, unequal if the block is not
at address 0 (`nonNullB`, C17 6.3.2.3p3); two integer addresses, their
comparison (`known`); an ambiguous pointer and null, unequal if both
blocks are alive and not at address 0 (`ambNonNullB`). Any other pair (an
ambiguous pointer otherwise, a block not alive, a nonzero integer address
against a block, a premise failing) is none: there the model may leave
the outcome open. -/
def ptrEqVal (m : Mem) : Ptr → Ptr → Option Bool
  | .blk b₁ o₁ _, .blk b₂ o₂ _ =>
    if b₁ = b₂ then (if m.aliveB b₁ then some (o₁ == o₂) else none)
    else if apartB m b₁ o₁ b₂ o₂ then some false else none
  | .blk b o _, .addr a => if a = 0 ∧ m.aliveB b = true ∧ nonNullB m b o = true then some false else none
  | .addr a, .blk b o _ => if a = 0 ∧ m.aliveB b = true ∧ nonNullB m b o = true then some false else none
  | .amb b₁ b₂ _ _, .addr a => if a = 0 ∧ ambNonNullB m b₁ b₂ = true then some false else none
  | .addr a, .amb b₁ b₂ _ _ => if a = 0 ∧ ambNonNullB m b₁ b₂ = true then some false else none
  | .addr x, .addr y => some (x == y)
  | _, _ => none

/-- Two pointers into one block: `sameBlock`'s comparison of the offsets,
if the block is alive. -/
@[simp] theorem ptrEqVal_blk_self {m : Mem} {b : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} :
    ptrEqVal m (.blk b o₁ s₁) (.blk b o₂ s₂) = if m.aliveB b then some (o₁ == o₂) else none := by
  simp [ptrEqVal]

theorem ptrEqVal_blocks {m₁ m : Mem} (h : m₁.blocks = m.blocks) : ptrEqVal m₁ = ptrEqVal m := by
  funext p q
  cases p <;> cases q <;> (try simp only [ptrEqVal, Mem.aliveB, nonNullB, apartB, ambNonNullB, Mem.blockSize, h]) <;> rfl

theorem ambNonNullB_spec {m : Mem} {b₁ b₂ : BlockId} (h : ambNonNullB m b₁ b₂ = true) :
    m.isAlive b₁ ∧ m.isAlive b₂ ∧ nonNullB m b₁ (m.blockSize b₁) = true ∧ nonNullB m b₂ 0 = true := by
  simp only [ambNonNullB, Bool.and_eq_true] at h
  exact ⟨aliveB_iff.mp h.1.1.1, aliveB_iff.mp h.1.1.2, h.1.2, h.2⟩

theorem nonNullB_addr {m : Mem} {b : BlockId} {o : Nat} (hn : nonNullB m b o = true) {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (ha : blk.addr = some a) : a + o ≠ 0 := by
  simp [nonNullB, hb, ha] at hn; omega

theorem apartB_spec {m : Mem} {b₁ o₁ b₂ o₂ : Nat} (h : apartB m b₁ o₁ b₂ o₂ = true) :
    ∃ k₁ k₂, b₁ ≠ b₂ ∧ m.blocks b₁ = some k₁ ∧ m.blocks b₂ = some k₂ ∧ k₁.alive = true ∧ k₂.alive = true ∧
      o₁ < k₁.size ∧ o₂ < k₂.size ∧ Mem.lifetimesOverlap k₁ k₂ ∧ Mem.lifetimesOverlap k₂ k₁ ∧
      ∀ a₁ a₂, k₁.addr = some a₁ → k₂.addr = some a₂ → a₁ + o₁ ≠ a₂ + o₂ := by
  unfold apartB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hne, h⟩ := h
  split at h
  · rename_i k₁ k₂ h₁ h₂
    simp only [Bool.and_eq_true, decide_eq_true_eq, overlapB_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨ha₁, ha₂⟩, hs₁⟩, hs₂⟩, ho₁⟩, ho₂⟩, hx⟩ := h
    refine ⟨k₁, k₂, hne, h₁, h₂, ha₁, ha₂, hs₁, hs₂, ho₁, ho₂, fun a₁ a₂ e₁ e₂ => ?_⟩
    simp only [e₁, e₂, bne_iff_ne, ne_eq] at hx
    exact hx
  · cases h

/-- **The outcome `ptrEqVal` gives holds in every consistent placement**
(`ObsCon`), so recording it keeps the memory `Observed`. -/
theorem ptrEqVal_obsCon {m : Mem} {p q : Ptr} {r : Bool} (h : ptrEqVal m p q = some r) :
    ObsCon m ⟨p.loc, q.loc, r⟩ := by
  cases p <;> cases q <;> simp only [ptrEqVal] at h
  all_goals first
    | (split at h
       · subst_vars; split at h
         · cases h; exact .sameBlock (aliveB_iff.mp ‹_›)
         · cases h
       · split at h
         · cases h
           obtain ⟨k₁, k₂, hne, h₁, h₂, ha₁, ha₂, hs₁, hs₂, ho₁, ho₂, -⟩ := apartB_spec ‹_›
           exact .apart hne h₁ h₂ ha₁ ha₂ hs₁ hs₂ ho₁ ho₂
         · cases h)
    | (split at h
       · rename_i hc; obtain ⟨rfl, hl, -⟩ := hc; cases h
         first | exact .nullR (aliveB_iff.mp hl) | exact .nullL (aliveB_iff.mp hl)
       · cases h)
    | (split at h
       · rename_i hc; obtain ⟨rfl, hn⟩ := hc; cases h
         obtain ⟨h₁, h₂, -⟩ := ambNonNullB_spec hn
         first | exact .nullAmbR h₁ h₂ | exact .nullAmbL h₁ h₂
       · cases h)
    | (cases h; exact .addr)
    | cases h

/-- **The pointers `ptrEqVal` compares are alive** (`Mem.LivePtr`). -/
theorem ptrEqVal_live {m : Mem} {p q : Ptr} {r : Bool} (h : ptrEqVal m p q = some r) :
    m.LivePtr p ∧ m.LivePtr q := by
  cases p <;> cases q <;> simp only [ptrEqVal] at h
  case blk.blk b₁ o₁ s₁ b₂ o₂ s₂ =>
    split at h
    · subst_vars; split at h
      · exact ⟨aliveB_iff.mp ‹_›, aliveB_iff.mp ‹_›⟩
      · cases h
    · split at h
      · obtain ⟨k₁, k₂, -, h₁, h₂, ha₁, ha₂, -⟩ := apartB_spec ‹_›
        exact ⟨⟨k₁, h₁, ha₁⟩, ⟨k₂, h₂, ha₂⟩⟩
      · cases h
  case blk.addr =>
    split at h
    · rename_i hc; exact ⟨aliveB_iff.mp hc.2.1, trivial⟩
    · cases h
  case addr.blk =>
    split at h
    · rename_i hc; exact ⟨trivial, aliveB_iff.mp hc.2.1⟩
    · cases h
  case amb.addr =>
    split at h
    · rename_i hc; exact ⟨(ambNonNullB_spec hc.2).2.1, trivial⟩
    · cases h
  case addr.amb =>
    split at h
    · rename_i hc; exact ⟨trivial, (ambNonNullB_spec hc.2).2.1⟩
    · cases h
  case addr.addr => exact ⟨trivial, trivial⟩
  all_goals cases h

/-- Two live pointers have an outcome (classically: one of `Mem.PtrEq`'s
cases applies). -/
theorem ptrEq_exists {m : Mem} {p q : Ptr} (hp : m.LivePtr p) (hq : m.LivePtr q) : ∃ r, m.PtrEq p q r := by
  by_cases hs : ∃ b o₁ o₂ s₁ s₂, p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂
  · obtain ⟨b, o₁, o₂, s₁, s₂, rfl, rfl⟩ := hs
    exact ⟨_, .sameBlock hp⟩
  have hs' : ∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂) := fun b o₁ o₂ s₁ s₂ h =>
    hs ⟨b, o₁, o₂, s₁, s₂, h⟩
  cases ha₁ : m.ptrAddr p with
  | some a₁ =>
    cases ha₂ : m.ptrAddr q with
    | some a₂ => exact ⟨_, .known hp hq hs' ha₁ ha₂⟩
    | none =>
      by_cases hm : m.MayAlias p q
      · exact ⟨_, .unknownMay hp hq hs' (.inr ha₂) hm hm⟩
      · exact ⟨_, .unknownNe hp hq hs' (.inr ha₂) hm⟩
  | none =>
    by_cases hm : m.MayAlias p q
    · exact ⟨_, .unknownMay hp hq hs' (.inl ha₁) hm hm⟩
    · exact ⟨_, .unknownNe hp hq hs' (.inl ha₁) hm⟩

theorem ptrAddr_blk {m : Mem} {b : BlockId} {o : Nat} {s : PtrSub} {blk : Block} (hb : m.blocks b = some blk)
    (ha : blk.alive = true) : m.ptrAddr (.blk b o s) = blk.addr.map (· + o) := by
  simp [Mem.ptrAddr, hb, ha]

/-- **`ptrEqVal`'s outcome is the only one `Mem.PtrEq` allows.** -/
theorem ptrEqVal_det {m : Mem} {p q : Ptr} {r r' : Bool} (h : ptrEqVal m p q = some r) (h' : m.PtrEq p q r') :
    r' = r := by
  have hnz : ∀ {pl : BlockId → Nat}, Mem.Placement m pl → ∀ b blk, m.blocks b = some blk → 0 < pl b :=
    fun hpl b blk hb => (hpl.1.1 b blk hb).2.1
  cases p <;> cases q <;> simp only [ptrEqVal] at h
  all_goals first
    | cases h
    | skip
  -- two blocks
  case blk.blk b₁ o₁ s₁ b₂ o₂ s₂ =>
    split at h
    · subst_vars; split at h
      · cases h
        cases h' with
        | sameBlock => rfl
        | known _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn _ o₁ o₂ s₁ s₂)
        | unknownNe _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn _ o₁ o₂ s₁ s₂)
        | unknownMay _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn _ o₁ o₂ s₁ s₂)
      · cases h
    · rename_i hne
      split at h
      · cases h
        obtain ⟨k₁, k₂, -, h₁, h₂, ha₁, ha₂, hs₁, hs₂, ho₁, ho₂, hx⟩ := apartB_spec ‹_›
        cases h' with
        | sameBlock => exact absurd rfl hne
        | known _ _ _ e₁ e₂ =>
          rw [ptrAddr_blk h₁ ha₁] at e₁; rw [ptrAddr_blk h₂ ha₂] at e₂
          obtain ⟨A₁, hA₁, rfl⟩ := Option.map_eq_some_iff.mp e₁
          obtain ⟨A₂, hA₂, rfl⟩ := Option.map_eq_some_iff.mp e₂
          simpa using hx _ _ hA₁ hA₂
        | unknownNe => rfl
        | unknownMay _ _ _ _ hm =>
          exfalso
          obtain ⟨pl, hpl, he⟩ := hm
          have := hpl.1.2.1 _ _ _ _ hne h₁ h₂ ho₁ ho₂
          have he' := of_decide_eq_true he
          simp only [Ptr.loc, Mem.locOf] at he'
          omega
      · cases h
  case blk.addr b o s a =>
    split at h
    · rename_i hc; obtain ⟨rfl, hl, hn⟩ := hc; cases h
      obtain ⟨blk, hb, ha⟩ := aliveB_iff.mp hl
      cases h' with
      | known _ _ _ e₁ e₂ =>
        rw [ptrAddr_blk hb ha] at e₁
        obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp e₁
        simp only [Mem.ptrAddr, Option.some.injEq] at e₂; subst e₂
        simpa using nonNullB_addr hn hb hA
      | unknownNe => rfl
      | unknownMay _ _ _ _ hm =>
        exfalso
        obtain ⟨pl, hpl, he⟩ := hm
        have := hnz hpl b blk hb
        have he' := of_decide_eq_true he
        simp [Ptr.loc, Mem.locOf] at he'; omega
    · cases h
  case addr.blk a b o s =>
    split at h
    · rename_i hc; obtain ⟨rfl, hl, hn⟩ := hc; cases h
      obtain ⟨blk, hb, ha⟩ := aliveB_iff.mp hl
      cases h' with
      | known _ _ _ e₁ e₂ =>
        rw [ptrAddr_blk hb ha] at e₂
        obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp e₂
        simp only [Mem.ptrAddr, Option.some.injEq] at e₁; subst e₁
        have := nonNullB_addr hn hb hA
        simp; omega
      | unknownNe => rfl
      | unknownMay _ _ _ _ hm =>
        exfalso
        obtain ⟨pl, hpl, he⟩ := hm
        have := hnz hpl b blk hb
        have he' := of_decide_eq_true he
        simp [Ptr.loc, Mem.locOf] at he'; omega
    · cases h
  case amb.addr b₁ b₂ i s a =>
    split at h
    · rename_i hc; obtain ⟨rfl, hn⟩ := hc; cases h
      obtain ⟨-, ⟨blk, hb, ha⟩, -, hn₂⟩ := ambNonNullB_spec hn
      cases h' with
      | known _ _ _ e₁ e₂ =>
        simp only [Mem.ptrAddr, hb, ha, ↓reduceIte] at e₁
        simp only [Mem.ptrAddr, Option.some.injEq] at e₂; subst e₂
        have := nonNullB_addr hn₂ hb e₁
        simp; omega
      | unknownNe => rfl
      | unknownMay _ _ _ _ hm =>
        exfalso
        obtain ⟨pl, hpl, he⟩ := hm
        have := hnz hpl b₂ blk hb
        have he' := of_decide_eq_true he
        simp [Ptr.loc, Mem.locOf] at he'; omega
    · cases h
  case addr.amb a b₁ b₂ i s =>
    split at h
    · rename_i hc; obtain ⟨rfl, hn⟩ := hc; cases h
      obtain ⟨-, ⟨blk, hb, ha⟩, -, hn₂⟩ := ambNonNullB_spec hn
      cases h' with
      | known _ _ _ e₁ e₂ =>
        simp only [Mem.ptrAddr, hb, ha, ↓reduceIte] at e₂
        simp only [Mem.ptrAddr, Option.some.injEq] at e₁; subst e₁
        have := nonNullB_addr hn₂ hb e₂
        simp; omega
      | unknownNe => rfl
      | unknownMay _ _ _ _ hm =>
        exfalso
        obtain ⟨pl, hpl, he⟩ := hm
        have := hnz hpl b₂ blk hb
        have he' := of_decide_eq_true he
        simp [Ptr.loc, Mem.locOf] at he'; omega
    · cases h
  case addr.addr x y =>
    cases h' with
    | known _ _ _ e₁ e₂ =>
      simp only [Mem.ptrAddr, Option.some.injEq] at e₁ e₂; subst e₁ e₂
      by_cases e : x = y
      · subst e; simp
      · have e' : x.toNat ≠ y.toNat := fun h' => e (BitVec.eq_of_toNat_eq h')
        rw [beq_eq_false_iff_ne.mpr e', beq_eq_false_iff_ne.mpr e]
    | unknownNe _ _ _ hn => simp [Mem.ptrAddr] at hn
    | unknownMay _ _ _ hn => simp [Mem.ptrAddr] at hn

/-- **`ptrEqVal`'s outcome is one `Mem.PtrEq` gives.** -/
theorem ptrEqVal_ptrEq {m : Mem} {p q : Ptr} {r : Bool} (h : ptrEqVal m p q = some r) : m.PtrEq p q r := by
  obtain ⟨hp, hq⟩ := ptrEqVal_live h
  obtain ⟨r', h'⟩ := ptrEq_exists hp hq
  rwa [ptrEqVal_det h h'] at h'

/-- **An outcome `ptrEqVal` gives the pointers, it gives their `Mem.norm`
too**, which `Red.ptrEq` compares, in any memory `m₁` with the same
blocks, whatever its choices of ambiguous pointers (one direction: with
`b₁` dead the raw ambiguous pointer has none, while a normal form may
have one): an ambiguous pointer compared with null has an outcome only if
every normal form is unequal to null (`ambNonNullB`); any other pointer is
its own normal form. -/
theorem ptrEqVal_norm {m m₁ : Mem} {p q : Ptr} {r : Bool} (hb : m₁.blocks = m.blocks)
    (h : ptrEqVal m p q = some r) : ptrEqVal m (m₁.norm p) (m₁.norm q) = some r := by
  have hal : ∀ b, m₁.aliveB b = m.aliveB b := fun b => by simp [Mem.aliveB, hb]
  have hsz : ∀ b, m₁.blockSize b = m.blockSize b := fun b => by simp [Mem.blockSize, hb]
  cases p <;> cases q <;> simp only [Mem.norm] <;> try exact h
  case amb.addr b₁ b₂ i s a =>
    simp only [ptrEqVal] at h
    split at h
    · rename_i hc; obtain ⟨rfl, hn⟩ := hc; cases h
      obtain ⟨h₁, h₂, hn₁, hn₂⟩ := ambNonNullB_spec hn
      have e₁ := aliveB_iff.mpr h₁; have e₂ := aliveB_iff.mpr h₂
      split <;> (try split) <;> (try split) <;>
        simp_all [ptrEqVal]
    · cases h
  case addr.amb a b₁ b₂ i s =>
    simp only [ptrEqVal] at h
    split at h
    · rename_i hc; obtain ⟨rfl, hn⟩ := hc; cases h
      obtain ⟨h₁, h₂, hn₁, hn₂⟩ := ambNonNullB_spec hn
      have e₁ := aliveB_iff.mpr h₁; have e₂ := aliveB_iff.mpr h₂
      split <;> (try split) <;> (try split) <;>
        simp_all [ptrEqVal]
    · cases h
  all_goals simp [ptrEqVal] at h

theorem livePtr_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) {p : Ptr} (hp : m.LivePtr p) : m₁.LivePtr p := by
  cases p with
  | blk b o s => exact aliveB_iff.mp (by rw [aliveB_cellsLE h]; exact aliveB_iff.mpr hp)
  | addr => trivial
  | amb b₁ b₂ i s => exact aliveB_iff.mp (by rw [aliveB_cellsLE h]; exact aliveB_iff.mpr hp)

theorem livePtr_cellsEq {m₁ m : Mem} (h : CellsEq m₁ m) {p : Ptr} (hp : m.LivePtr p) : m₁.LivePtr p :=
  livePtr_cellsLE h.le hp

/-- The normal forms of the pointers `ptrEqVal` compares are alive, in
any memory whose cells extend `m`'s (`CellsLE`, `progress_CE`). -/
theorem ptrEqVal_norm_live {m m₁ : Mem} {p q : Ptr} {r : Bool} (hc : CellsLE m₁ m)
    (h : ptrEqVal m p q = some r) : m₁.LivePtr (m₁.norm p) ∧ m₁.LivePtr (m₁.norm q) := by
  obtain ⟨hlp, hlq⟩ := ptrEqVal_live h
  have hl₁ := livePtr_cellsLE hc hlp
  have hl₂ := livePtr_cellsLE hc hlq
  cases p <;> cases q <;> simp only [Mem.norm] <;> try exact ⟨hl₁, hl₂⟩
  all_goals first
    | (simp only [ptrEqVal] at h; split at h
       · rename_i hcd
         obtain ⟨h₁, h₂, -⟩ := ambNonNullB_spec hcd.2
         have e₁ : m₁.isAlive _ := aliveB_iff.mp (by rw [aliveB_cellsLE hc]; exact aliveB_iff.mpr h₁)
         have e₂ : m₁.isAlive _ := aliveB_iff.mp (by rw [aliveB_cellsLE hc]; exact aliveB_iff.mpr h₂)
         refine ⟨?_, ?_⟩ <;> (try split) <;> (try split) <;> (try split) <;>
           first | trivial | exact e₁ | exact e₂
       · cases h)
    | (simp [ptrEqVal] at h)

/-- **`==` with an ambiguous operand**: `ptrEqVal`'s outcome, or, where it
has none, `ptrEqVal`'s of the literals (`litC`: an ambiguity committed
to its upper block is the pointer to that block's start, as `Mem.norm`
reads it). -/
def eqFall (m : Mem) (p q : Ptr) : Option Bool :=
  match ptrEqVal m p q with
  | some r => some r
  | none => ptrEqVal m (litC m p) (litC m q)

/-- **The outcome of `==` of two pointers**: for an operand an ambiguity,
`eqFall`'s; for two others, `ptrEqVal`'s, definitionally. -/
def eqOutcome (m : Mem) : Ptr → Ptr → Option Bool
  | p@(.amb ..), q => eqFall m p q
  | p, q@(.amb ..) => eqFall m p q
  | p, q => ptrEqVal m p q

/-- `eqOutcome` is `eqFall` (on two operands other than ambiguities, both
are `ptrEqVal`). -/
theorem eqOutcome_eq (m : Mem) (p q : Ptr) : eqOutcome m p q = eqFall m p q := by
  cases p <;> cases q <;> first
    | rfl
    | (simp only [eqOutcome, eqFall, litC_blk, litC_addr]; split <;> simp_all)

/-- On pointers that are their own literals (`litC`), `eqOutcome` is `ptrEqVal`. -/
theorem eqOutcome_lit {m : Mem} {p q : Ptr} (hp : litC m p = p) (hq : litC m q = q) :
    eqOutcome m p q = ptrEqVal m p q := by
  rw [eqOutcome_eq]; unfold eqFall; rw [hp, hq]; split <;> simp_all

@[simp] theorem eqOutcome_blk_blk {m : Mem} {b₁ o₁ b₂ o₂ : Nat} {s₁ s₂ : PtrSub} :
    eqOutcome m (.blk b₁ o₁ s₁) (.blk b₂ o₂ s₂) = ptrEqVal m (.blk b₁ o₁ s₁) (.blk b₂ o₂ s₂) := rfl

@[simp] theorem eqOutcome_blk_addr {m : Mem} {b o : Nat} {s : PtrSub} {a : BitVec 64} :
    eqOutcome m (.blk b o s) (.addr a) = ptrEqVal m (.blk b o s) (.addr a) := rfl

@[simp] theorem eqOutcome_addr_blk {m : Mem} {b o : Nat} {s : PtrSub} {a : BitVec 64} :
    eqOutcome m (.addr a) (.blk b o s) = ptrEqVal m (.addr a) (.blk b o s) := rfl

@[simp] theorem eqOutcome_addr_addr {m : Mem} {a c : BitVec 64} :
    eqOutcome m (.addr a) (.addr c) = ptrEqVal m (.addr a) (.addr c) := rfl

theorem eqOutcome_of {m : Mem} {p q : Ptr} {r : Bool} (h : ptrEqVal m p q = some r) : eqOutcome m p q = some r := by
  simp [eqOutcome_eq, eqFall, h]

/-- **An outcome `eqOutcome` gives the pointers, `ptrEqVal` gives their
`Mem.norm`**, which `Red.ptrEq` compares. -/
theorem eqOutcome_norm {m : Mem} {p q : Ptr} {r : Bool} (h : eqOutcome m p q = some r) :
    ptrEqVal m (m.norm p) (m.norm q) = some r := by
  rw [eqOutcome_eq] at h; unfold eqFall at h
  split at h
  · rename_i r' hr; cases h; exact ptrEqVal_norm rfl hr
  · have := ptrEqVal_norm (m₁ := m) rfl h
    rwa [norm_litC, norm_litC] at this

theorem eqOutcome_choiceT {m₁ m : Mem} (hb : m₁.blocks = m.blocks) (hc : ChoiceT m₁ m) (p q : Ptr) :
    eqOutcome m₁ p q = eqOutcome m p q := by
  simp only [eqOutcome_eq, eqFall, ptrEqVal_blocks hb, litC_choiceT hc]

/-- The normal forms of the pointers `eqOutcome` compares are alive, in
any memory whose cells extend `m`'s and which keeps `m`'s commitments to
upper blocks (`CellsLE`: its `ChoiceLE` part keeps the literal an
upper-committed operand compares as; `ptrEqVal_norm_live`). -/
theorem eqOutcome_norm_live {m m₁ : Mem} {p q : Ptr} {r : Bool} (hc : CellsLE m₁ m)
    (h : eqOutcome m p q = some r) : m₁.LivePtr (m₁.norm p) ∧ m₁.LivePtr (m₁.norm q) := by
  rw [eqOutcome_eq] at h; unfold eqFall at h
  split at h
  · rename_i r' hr; exact ptrEqVal_norm_live hc hr
  · have := ptrEqVal_norm_live hc h
    rwa [norm_litC_le hc.2, norm_litC_le hc.2] at this

/-- **The value of a condition**: a pointer comparison `==` or `!=` whose
outcome `Mem.PtrEq` determines (`ptrEqVal`), a relational one of two pointers into
one live object (`ptrRelVal`), `!`, `&&` and `||` of conditions or of
pointers (`opTruth`: `!p`, `p && p->next`, C17 6.5.3.3p5, 6.5.13p3,
6.5.14p3), or a pure integer expression (`pureVal`). The value of `&&`
and `||` is 0 or 1, and the second operand is not looked at when the
first decides (6.5.13p4, 6.5.14p4). A pointer alone is no condition
here: its evaluation ends in a pointer value, not an integer (`while
(p)` is not covered, #1154). -/
def condVal (X : Ctx) (m : Mem) : Ast.Expr → Option Int
  | .mk (.cmp o .pointer a b _) _ _ _ =>
    if o = .eq ∨ o = .ne then
      match ptrVal X m a, ptrVal X m b with
      | some p, some q => (eqOutcome m p q).map fun r => if r = (o == .eq) then 1 else 0
      | _, _ => none
    else ptrRelVal m o ((ptrVal X m a).map (litC m)) ((ptrVal X m b).map (litC m))
  | .mk (.logNot a) _ _ _ => (opTruth m a.ty (condVal X m a) (ptrVal X m a)).map fun x => if x = 0 then 1 else 0
  | .mk (.logAnd a b) _ _ _ =>
    match opTruth m a.ty (condVal X m a) (ptrVal X m a) with
    | some x => if x = 0 then some 0 else (opTruth m b.ty (condVal X m b) (ptrVal X m b)).map fun y => if y = 0 then 0 else 1
    | none => none
  | .mk (.logOr a b) _ _ _ =>
    match opTruth m a.ty (condVal X m a) (ptrVal X m a) with
    | some x => if x = 0 then (opTruth m b.ty (condVal X m b) (ptrVal X m b)).map fun y => if y = 0 then 0 else 1 else some 1
    | none => none
  | e => pureVal X m e

/-- The truth of an operand of `!`, `&&` or `||` (`opTruth`). -/
abbrev opVal (X : Ctx) (m : Mem) (e : Ast.Expr) : Option Int := opTruth m e.ty (condVal X m e) (ptrVal X m e)

theorem ptrTruthVal_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (p : Ptr) : ptrTruthVal m₁ p = ptrTruthVal m p := by
  cases p <;> simp [ptrTruthVal, aliveB_cellsLE h]

theorem ptrTruthVal_cellsEq {m₁ m : Mem} (h : CellsEq m₁ m) (p : Ptr) : ptrTruthVal m₁ p = ptrTruthVal m p :=
  ptrTruthVal_cellsLE h.le p

theorem opTruth_cellsLE {m₁ m : Mem} (h : CellsLE m₁ m) (t : QualType) (c : Option Int) (p : Option Ptr) :
    opTruth m₁ t c p = opTruth m t c p := by
  unfold opTruth; split
  · rfl
  · split <;> cases p <;> simp [ptrTruthVal_cellsLE h]

theorem opTruth_int {m : Mem} {t : QualType} (h : intTy t = true) (c : Option Int) (p : Option Ptr) :
    opTruth m t c p = c := by
  obtain ⟨k, hk, -⟩ := intTy_ty h
  cases c <;> simp [opTruth, hk]

theorem cellsEq_of_blocks {m₁ m : Mem} (h : m₁.blocks = m.blocks) (hch : ChoiceT m₁ m) : CellsEq m₁ m :=
  ⟨fun b => by simp [shapeOf, h], hch⟩

/-- **A memory with the same blocks gives every condition its value.**
(With pointer equality across blocks and with null, `condVal` reads the
blocks' addresses and lifetimes, `ptrEqVal`, which `CellsEq` does not
compare: the former `condVal_cellsEq` holds only for conditions without
such comparisons.) -/
theorem condVal_blocks {X : Ctx} {m₁ m : Mem} (h : m₁.blocks = m.blocks) (hch : ChoiceT m₁ m) (e : Ast.Expr) :
    condVal X m₁ e = condVal X m e := by
  have hc := cellsEq_of_blocks h hch
  have hl : litC m₁ = litC m := funext (litC_choiceT hch)
  induction e using condVal.induct (X := X) (m := m) with
  | case11 e h₁ h₂ h₃ h₄ =>
    rw [condVal.eq_5 X m₁ e h₁ h₂ h₃ h₄, condVal.eq_5 X m e h₁ h₂ h₃ h₄]
    exact pureVal_cellsEq hc e
  | _ => simp_all [condVal, ptrVal_cellsEq hc, eqOutcome_choiceT h hch, hl, ptrRelVal_cellsLE hc.le,
      opTruth_cellsLE hc.le]

theorem opVal_blocks {X : Ctx} {m₁ m : Mem} (h : m₁.blocks = m.blocks) (hch : ChoiceT m₁ m) (e : Ast.Expr) :
    opVal X m₁ e = opVal X m e := by
  have hc := cellsEq_of_blocks h hch
  simp only [opVal, condVal_blocks h hch, ptrVal_cellsEq hc, opTruth_cellsLE hc.le]

/-- An observation keeps every condition's value (`c_exec`'s normal form
rewrites with it, `CExec.observedLemmas`). -/
theorem Observed.condVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) :
    condVal X m' e = condVal X m e :=
  condVal_blocks h.blocks h.choiceT e

theorem Observed.opVal_eq {X : Ctx} {m m' : Mem} (h : Observed m m') (e : Ast.Expr) :
    opVal X m' e = opVal X m e :=
  opVal_blocks h.blocks h.choiceT e

theorem condVal_of_pureVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal X m e = some v) :
    condVal X m e = some v := by
  induction e using condVal.induct (X := X) (m := m) generalizing v with
  | case4 a ty cat loc ih =>
    obtain ⟨hi, x, hx, rfl⟩ := pureVal_logNot_inv h
    simp [condVal, ih hx, opTruth_int hi]
  | case11 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄]; exact h
  | _ => simp [pureVal, cmpIsInt] at h

/-- **Whether `e`'s condition value is its pure value**
(`condVal_eq_pureVal`): `e` is no pointer comparison, `&&` or `||`, nor
`!` of one or of an operand `intTy` refuses. Otherwise its pure value is
`none` (`pureVal_eq_none_of_condPure`). A function of `e`'s nodes down
to its first that is not `!`, which `c_exec` tries to decide (`decide`). -/
def condPure : Ast.Expr → Bool
  | .mk (.cmp _ .pointer _ _ _) _ _ _ => false
  | .mk (.logNot a) _ _ _ => intTy a.ty && condPure a
  | .mk (.logAnd _ _) _ _ _ => false
  | .mk (.logOr _ _) _ _ _ => false
  | _ => true

theorem condVal_eq_pureVal {X : Ctx} {m : Mem} {e : Ast.Expr} (h : condPure e = true) :
    condVal X m e = pureVal X m e := by
  induction e using condVal.induct (X := X) (m := m) with
  | case4 a ty cat loc ih =>
    simp only [condPure, Bool.and_eq_true] at h
    simp [condVal, pureVal, h.1, ih h.2, opTruth_int h.1]
  | case11 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄]
  | _ => simp [condPure] at h

theorem pureVal_eq_none_of_condPure {X : Ctx} {m : Mem} {e : Ast.Expr} (h : condPure e = false) :
    pureVal X m e = none := by
  induction e using condVal.induct (X := X) (m := m) with
  | case4 a ty cat loc ih =>
    simp only [condPure, Bool.and_eq_false_iff] at h
    rcases h with h | h <;> simp [pureVal, h, ih]
  | case11 e h₁ h₂ h₃ h₄ =>
    exfalso
    obtain ⟨node, ty, cat, loc⟩ := e
    cases node <;> simp [condPure] at h
    all_goals first
      | exact h₂ _ _ _ _ rfl | exact h₃ _ _ _ _ _ rfl | exact h₄ _ _ _ _ _ rfl
      | (rename_i k _ _ fe; cases k <;> simp [condPure] at h; exact h₁ _ _ _ fe _ _ _ rfl)
  | _ => simp [pureVal, cmpIsInt]

theorem condVal_ptrVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} {p : Ptr} (h : condVal X m e = some v)
    (hp : ptrVal X m e = some p) : False := by
  induction e using condVal.induct (X := X) (m := m) generalizing v with
  | case11 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄] at h; exact pureVal_ptrVal h hp
  | _ => simp [ptrVal] at hp

/-- A pointer comparison with a value: `==` or `!=` with the outcome
`ptrEqVal` gives, or a relational one (`<`, `>`, `<=`, `>=`, C17 6.5.8p5)
of two pointers into one live object. -/
theorem condVal_ptrCmp_inv {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {v : Int} (h : condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some v) :
    ∃ p q, ptrVal X m a = some p ∧ ptrVal X m b = some q ∧
      (((o = .eq ∨ o = .ne) ∧ ∃ r, eqOutcome m p q = some r ∧ v = if r = (o == .eq) then 1 else 0) ∨
        (¬ (o = .eq ∨ o = .ne) ∧ ∃ bk o₁ o₂ s₁ s₂, litC m p = .blk bk o₁ s₁ ∧ litC m q = .blk bk o₂ s₂ ∧ m.isLiveObject bk ∧
          v = if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)) := by
  simp only [condVal] at h
  split at h
  · rename_i ho
    split at h
    · rename_i p q ha hb
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨p, q, ha, hb, .inl ⟨ho, r, hr, rfl⟩⟩
    · cases h
  · rename_i ho
    cases ha : ptrVal X m a with
    | none => simp [ha, ptrRelVal] at h
    | some p =>
      cases hb : ptrVal X m b with
      | none => simp [hb, ptrRelVal] at h
      | some q =>
        rw [ha, hb] at h
        simp only [Option.map_some] at h
        unfold ptrRelVal at h
        split at h
        · rename_i b₁ o₁ s₁ b₂ o₂ s₂ ea eb
          simp only [Option.some.injEq] at ea eb
          split at h
          · rename_i hc
            obtain ⟨-, rfl, hl⟩ := hc
            cases h
            exact ⟨_, _, rfl, rfl, .inr ⟨ho, b₁, o₁, o₂, s₁, s₂, ea, eb, liveObjB_iff.mp hl, rfl⟩⟩
          · cases h
        · cases h

/-- **`==` or `!=` of two pointers**: the outcome `ptrEqVal` gives. -/
theorem condVal_ptrEq_inv {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {v : Int} (h : condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some v)
    (ho : o = .eq ∨ o = .ne) :
    ∃ p q r, ptrVal X m a = some p ∧ ptrVal X m b = some q ∧ eqOutcome m p q = some r ∧
      v = if r = (o == .eq) then 1 else 0 := by
  obtain ⟨p, q, ha, hb, ⟨-, r, hr, rfl⟩ | ⟨ho', -⟩⟩ := condVal_ptrCmp_inv h
  · exact ⟨p, q, r, ha, hb, hr, rfl⟩
  · exact absurd ho ho'

/-- **`==` or `!=` of two pointers with an outcome `ptrEqVal` gives.** -/
theorem condVal_ptrEq {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p q : Ptr} {r : Bool} (ho : o = .eq ∨ o = .ne) (ha : ptrVal X m a = some p)
    (hb : ptrVal X m b = some q) (hr : ptrEqVal m p q = some r) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if r = (o == .eq) then 1 else 0) := by
  simp [condVal, ho, ha, hb, eqOutcome_of hr]

/-- **A relational comparison of two pointers into one live object**
(`<`, `>`, `<=`, `>=`, `Red.ptrRel`, C17 6.5.8p5): the comparison of
their offsets. -/
theorem condVal_ptrRel {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {bk o₁ o₂ : Nat} (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some (.blk bk o₁ .whole)) (hb : ptrVal X m b = some (.blk bk o₂ .whole)) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0) := by
  have hne : ¬ (o = .eq ∨ o = .ne) := by rcases ho with rfl | rfl | rfl | rfl <;> simp
  simp [condVal, hne, ha, hb, ptrRelVal, liveObjB_iff.mpr hl, ho]

theorem condVal_logNot_inv {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : condVal X m (.mk (.logNot a) ty cat loc) = some v) :
    ∃ x, opVal X m a = some x ∧ v = if x = 0 then 1 else 0 := by
  simp only [condVal, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, hx, rfl⟩

theorem condVal_logAnd_inv {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : condVal X m (.mk (.logAnd a b) ty cat loc) = some v) :
    ∃ x, opVal X m a = some x ∧ (x = 0 → v = 0) ∧ (x ≠ 0 → ∃ y, opVal X m b = some y ∧ v = if y = 0 then 0 else 1) := by
  simp only [condVal] at h
  split at h
  · rename_i x hx
    refine ⟨x, hx, fun h0 => by simpa [h0] using h.symm, fun h0 => ?_⟩
    simp only [h0, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hy, rfl⟩
  · cases h

theorem condVal_logOr_inv {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : condVal X m (.mk (.logOr a b) ty cat loc) = some v) :
    ∃ x, opVal X m a = some x ∧ (x ≠ 0 → v = 1) ∧ (x = 0 → ∃ y, opVal X m b = some y ∧ v = if y = 0 then 0 else 1) := by
  simp only [condVal] at h
  split at h
  · rename_i x hx
    refine ⟨x, hx, fun h0 => by simpa [h0] using h.symm, fun h0 => ?_⟩
    simp only [h0, ↓reduceIte, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨y, hy, rfl⟩
  · cases h

/-! ### Partly evaluated conditions -/

/-- **`r` is the condition `e` partly evaluated**: a pure expression
partly evaluated (`PE`), a pointer comparison whose operands are, or `!`,
`&&` and `||` of conditions or of pointer operands (`ptr`: a pure pointer
expression partly evaluated, whose truth `opVal` gives); for `&&` and
`||`, also with the first operand done and not deciding (`seqd`), the
second running. -/
inductive CE (X : Ctx) (m : Mem) : Ast.Expr → RExpr → Prop
  | pure {e r} : (pureVal X m e).isSome → PE X m e r → CE X m e r
  | src {e} : (condVal X m e).isSome → CE X m e (.src e)
  | val {e v fp} : condVal X m e = some v → Reads fp → CE X m e (.val (.int v) fp)
  /-- A pointer operand of `!`, `&&` or `||`, with a truth. -/
  | ptr {e r} : (opVal X m e).isSome → (ptrVal X m e).isSome → PE X m e r → CE X m e r
  | ptrEq {o a b fe ty cat loc ka kb} : (condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb →
      CE X m (.mk (.cmp o .pointer a b fe) ty cat loc) (.op (.cmp o .pointer a b fe) ty [ka, kb])
  | logNot {a ty cat loc ka} : (condVal X m (.mk (.logNot a) ty cat loc)).isSome → CE X m a ka →
      CE X m (.mk (.logNot a) ty cat loc) (.op (.logNot a) ty [ka])
  | logAnd {a b ty cat loc ka} : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome → CE X m a ka →
      CE X m (.mk (.logAnd a b) ty cat loc) (.op (.logAnd a b) ty [ka])
  | logOr {a b ty cat loc ka} : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome → CE X m a ka →
      CE X m (.mk (.logOr a b) ty cat loc) (.op (.logOr a b) ty [ka])
  /-- `a && b` with `a` done and not 0: `b` runs. -/
  | andR {a b ty cat loc fp kb} {x : Int} : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome →
      opVal X m a = some x → x ≠ 0 → Reads fp → CE X m b kb →
      CE X m (.mk (.logAnd a b) ty cat loc) (.seqd (.logAnd a b) ty fp kb)
  /-- `a || b` with `a` done and 0: `b` runs. -/
  | orR {a b ty cat loc fp kb} : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome →
      opVal X m a = some 0 → Reads fp → CE X m b kb →
      CE X m (.mk (.logOr a b) ty cat loc) (.seqd (.logOr a b) ty fp kb)

/-- A partly evaluated condition has a value as a condition, or is a
pointer operand with a truth. -/
theorem CE.isSome {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) :
    (condVal X m e).isSome ∨ (opVal X m e).isSome ∧ (ptrVal X m e).isSome := by
  cases h with
  | pure hv => obtain ⟨v, hv⟩ := isSome_iff.mp hv; simp [condVal_of_pureVal hv]
  | val hv => simp [hv]
  | ptr ho hp => exact .inr ⟨ho, hp⟩
  | _ => exact .inl ‹_›

/-- The source of an operand of `!`, `&&` or `||` with a truth: a
condition, or a pointer. -/
theorem CE.src_op {X : Ctx} {m : Mem} {a : Ast.Expr} {x : Int} (h : opVal X m a = some x) : CE X m a (.src a) := by
  cases hc : condVal X m a with
  | some v => exact .src (by simp [hc])
  | none =>
    have h' := h
    simp only [opVal, hc] at h'
    obtain ⟨q, p, -, hp, -⟩ := opTruth_none h'
    exact .ptr (by simp [h]) (by simp [hp]) (.src (good_of_ptrVal hp))

/-- A condition stays one in a memory with the same blocks. -/
theorem CE.blocks {X : Ctx} {m' m : Mem} (hb : m'.blocks = m.blocks) (hch : ChoiceT m' m) {e : Ast.Expr} {r : RExpr}
    (h : CE X m e r) : CE X m' e r := by
  have hc := cellsEq_of_blocks hb hch
  have hv := condVal_blocks (X := X) hb hch
  have ho := opVal_blocks (X := X) hb hch
  induction h with
  | pure hp he => exact .pure (by rw [pureVal_cellsEq hc]; exact hp) (he.liveLE hc.le.liveLE)
  | src hs => exact .src (by rw [hv]; exact hs)
  | val hs hf => exact .val (by rw [hv]; exact hs) hf
  | ptr hs hp he => exact .ptr (by rw [ho]; exact hs) (by rw [ptrVal_cellsEq hc]; exact hp) (he.liveLE hc.le.liveLE)
  | ptrEq hs ha hb => exact .ptrEq (by rw [hv]; exact hs) (ha.liveLE hc.le.liveLE) (hb.liveLE hc.le.liveLE)
  | logNot hs _ ih => exact .logNot (by rw [hv]; exact hs) ih
  | logAnd hs _ ih => exact .logAnd (by rw [hv]; exact hs) ih
  | logOr hs _ ih => exact .logOr (by rw [hv]; exact hs) ih
  | andR hs hx h0 hf _ ih => exact .andR (by rw [hv]; exact hs) (by rw [ho]; exact hx) h0 hf ih
  | orR hs hx hf _ ih => exact .orR (by rw [hv]; exact hs) (by rw [ho]; exact hx) hf ih

theorem CE.observed {X : Ctx} {m m' : Mem} (ho : Observed m m') {e : Ast.Expr} {r : RExpr} (h : CE X m e r) :
    CE X m' e r := h.blocks ho.blocks ho.choiceT

/-! ### The work left in a condition -/

/-- The work left in a condition not yet started. -/
def cw : Ast.Expr → Nat
  | .mk (.logAnd a b) _ _ _ => cw a + cw b + 3
  | .mk (.logOr a b) _ _ _ => cw a + cw b + 3
  | .mk (.logNot a) _ _ _ => cw a + 2
  | e => ew e

mutual
/-- The work left in a partly evaluated condition: `W`, with the work
of the second operand of `&&` and `||` counted before it starts. -/
def Wc : RExpr → Nat
  | .src e => cw e
  | .op (.logAnd _ b) _ kids => Wcl kids + cw b + 2
  | .op (.logOr _ b) _ kids => Wcl kids + cw b + 2
  | .op _ _ kids => Wcl kids + 1
  | .seqd _ _ _ e => Wc e + 1
  | .pend _ e => Wc e + 1
  | _ => 0

def Wcl : List RExpr → Nat
  | [] => 0
  | k :: ks => Wc k + Wcl ks
end

theorem cw_eq_ew {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) : cw e = ew e := by
  induction e using cw.induct with
  | case3 a ty cat loc ih =>
    rcases hg with hv | ⟨_, _, _, h, _⟩ | hv | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
    · obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨-, x, hx, -⟩ := pureVal_logNot_inv hv
      simp [cw, ew, ih (.inl (by simp [hx]))]
    · cases h
    · simp [ptrVal] at hv
    · cases h
    · cases h
    · cases h
  | case4 e h₁ h₂ h₃ => rw [cw.eq_4 e h₁ h₂ h₃]
  | _ =>
    rcases hg with hv | ⟨_, _, _, h, _⟩ | hv | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
    · simp [pureVal] at hv
    · cases h
    · simp [ptrVal] at hv
    · cases h
    · cases h
    · cases h

theorem PE.wc {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : Wc r = W r := by
  induction h with
  | src hg => simp [Wc, W, cw_eq_ew hg]
  | val | loc | ptr | dloc => simp [Wc, W]
  | arith _ _ _ iha ihb => simp [Wc, Wcl, W, Wl, iha, ihb]
  | cmp _ _ _ iha ihb => simp [Wc, Wcl, W, Wl, iha, ihb]
  | ptrAdd _ _ _ iha ihb => simp [Wc, Wcl, W, Wl, iha, ihb]
  | _ => simp [Wc, Wcl, W, Wl, *]

theorem Wcl_set {kids : List RExpr} {i : Nat} {k k' : RExpr} (hk : kids[i]? = some k) (h : Wc k' < Wc k) :
    Wcl (kids.set i k') < Wcl kids := by
  induction kids generalizing i with
  | nil => simp at hk
  | cons x xs ih =>
    cases i with
    | zero => simp at hk; subst hk; simp [Wcl]; omega
    | succ i => simp at hk; have := ih hk; simp [Wcl]; omega

/-- A step at a position decreases the work of the whole. -/
theorem plug_Wc {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') (h : Wc x < Wc r₀) : Wc r' < Wc r := by
  induction hp with
  | here => exact h
  | @kid n _ _ _ _ _ _ _ hk _ ih =>
    have := Wcl_set hk (ih h)
    cases n <;> simp only [Wc] <;> omega
  | seqd _ ih => simp only [Wc]; have := ih h; omega
  | pend _ ih => simp only [Wc]; have := ih h; omega

/-! ### Shapes -/

/-- A condition with a value is a pure expression or one of the forms
`condVal` looks into. -/
theorem condVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : condVal X m e = some v) :
    pureVal X m e = some v ∨ (∃ o a b fe ty cat loc, e = .mk (.cmp o .pointer a b fe) ty cat loc) ∨
      (∃ a ty cat loc, e = .mk (.logNot a) ty cat loc) ∨ (∃ a b ty cat loc, e = .mk (.logAnd a b) ty cat loc) ∨
      ∃ a b ty cat loc, e = .mk (.logOr a b) ty cat loc := by
  induction e using condVal.induct (X := X) (m := m) generalizing v with
  | case11 e h₁ h₂ h₃ h₄ => rw [condVal.eq_5 X m e h₁ h₂ h₃ h₄] at h; exact .inl h
  | case4 => exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | case5 | case6 | case7 => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩)))
  | case8 | case9 | case10 => exact .inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))
  | _ => exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩)

theorem reads_settle {fp : Footprint} (h : Reads fp) : Reads fp.settle := by
  intro t ht
  simp only [Footprint.settle, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'

theorem CE.not_pend {X : Ctx} {m : Mem} {e : Ast.Expr} {st : PendStore} {r : RExpr} (h : CE X m e (.pend st r)) :
    False := by
  cases h with
  | pure _ hp => exact hp.not_pend
  | ptr _ _ hp => exact hp.not_pend

theorem CE.not_pend' {X : Ctx} {m : Mem} {e : Ast.Expr} {k r : RExpr} {i : Nat} {st : PendStore} (h : CE X m e k)
    (hi : [k][i]? = some (.pend st r)) : False := by
  have := getElem_singleton_pend hi; subst this; exact h.not_pend

/-- A done condition is its value, for an expression with a value as a
condition (so not a pointer operand, `condVal_ptrVal`). -/
theorem CE.done_val {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : CE X m e k) (hd : k.done.isSome)
    (hc : (condVal X m e).isSome) : ∃ v fp, condVal X m e = some v ∧ Reads fp ∧ k = .val (.int v) fp := by
  cases h with
  | pure hv hp =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val hd hv
    exact ⟨v, fp, condVal_of_pureVal hv', hf, rfl⟩
  | val hv hf => exact ⟨_, _, hv, hf, rfl⟩
  | ptr _ hp hpe =>
    obtain ⟨q, -, hq, -, -⟩ := hpe.done_ptr hd hp
    obtain ⟨v, hv⟩ := isSome_iff.mp hc
    exact (condVal_ptrVal hv hq).elim
  | _ => simp [RExpr.done] at hd

theorem CE.val_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Val} {fp : Footprint} (h : CE X m e (.val v fp))
    (hc : (condVal X m e).isSome) : ∃ x, v = .int x ∧ condVal X m e = some x ∧ Reads fp := by
  obtain ⟨x, fp', hx, hf, he⟩ := h.done_val (by simp [RExpr.done]) hc
  cases he
  exact ⟨x, rfl, hx, hf⟩

/-- An operand's truth is its value as a condition, when it has one. -/
theorem opVal_of_condVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v x : Int} (hc : condVal X m e = some v)
    (ho : opVal X m e = some x) : x = v := by
  simp only [opVal, hc, opTruth_some, Option.some.injEq] at ho; exact ho.symm

/-- An operand's truth is its pointer's, when it has one. -/
theorem opVal_of_ptrVal {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {x : Int} (hp : ptrVal X m e = some p)
    (ho : opVal X m e = some x) : ptrTruthVal m p = some x := by
  cases hc : condVal X m e with
  | some v => exact (condVal_ptrVal hc hp).elim
  | none =>
    simp only [opVal, hc] at ho
    obtain ⟨q, r, -, hr, hx⟩ := opTruth_none ho
    rw [hp] at hr; cases hr; exact hx

/-- **The truth of a pointer operand** is its pointer's (`ptrTruthVal`). -/
theorem opVal_ptr {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {q : QualType} (hp : ptrVal X m e = some p)
    (ht : e.ty.ty = .pointer q) : opVal X m e = ptrTruthVal m p := by
  cases hc : condVal X m e with
  | some v => exact (condVal_ptrVal hc hp).elim
  | none => simp [opVal, opTruth, hc, ht, hp]

/-- The truth of an operand of integer type is its value as a condition. -/
theorem opVal_int {X : Ctx} {m : Mem} {e : Ast.Expr} {k : IntKind} (ht : e.ty.ty = .int k) :
    opVal X m e = condVal X m e := by
  cases hc : condVal X m e <;> simp [opVal, opTruth, hc, ht]

/-- **The truth `truth` gives a pointer** is its `ptrTruthVal`, compared
with 0, whenever `ptrTruthVal` gives one (one way: where it gives none,
`truth` may still give a truth, e.g. under a recorded choice of a live
candidate). -/
theorem truth_ptr {m : Mem} {p : Ptr} {x : Int} (h : ptrTruthVal m p = some x) : truth m (.ptr p) = some (x != 0) := by
  cases p with
  | addr a => simp only [ptrTruthVal, Option.some.injEq] at h; subst h; by_cases ha : a = 0#64 <;> simp [truth, Mem.norm, Mem.ptrTruth, ha]
  | blk b o =>
    simp only [ptrTruthVal] at h
    split at h
    · cases h; simp_all [truth, Mem.norm, Mem.ptrTruth]
    · cases h
  | amb b₁ b₂ i s =>
    simp only [ptrTruthVal] at h
    split at h
    · rename_i hl; cases h
      simp only [Bool.and_eq_true] at hl
      obtain ⟨h₁, h₂⟩ := hl
      simp only [truth, Mem.norm]
      split <;> (try split) <;> (try split) <;> simp_all [Mem.ptrTruth]
    · cases h

/-- **A done operand of `!`, `&&` or `||`** is a value whose truth is
the operand's (`opVal`): an integer, or a pointer. -/
theorem CE.done_truth {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : CE X m e k) (hd : k.done.isSome) {x : Int}
    (hx : opVal X m e = some x) : ∃ w fp, k = .val w fp ∧ Reads fp ∧ truth m w = some (x != 0) := by
  cases h with
  | pure hv hp =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val hd hv
    obtain rfl := opVal_of_condVal (condVal_of_pureVal hv') hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | val hv hf =>
    obtain rfl := opVal_of_condVal hv hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | ptr _ hp hpe =>
    obtain ⟨q, fp, hq, hf, rfl⟩ := hpe.done_ptr hd hp
    exact ⟨_, _, rfl, hf, truth_ptr (opVal_of_ptrVal hq hx)⟩
  | _ => simp [RExpr.done] at hd

/-- `CE.done_truth`, its truth read in a memory that reads at least as
`m` does (`CellsLE`: the same cells, or more addresses revealed). -/
theorem CE.done_truth_cellsLE {X : Ctx} {m₁ m : Mem} (hce : CellsLE m₁ m) {e : Ast.Expr} {k : RExpr} (h : CE X m e k)
    (hd : k.done.isSome) {x : Int} (hx : opVal X m e = some x) :
    ∃ w fp, k = .val w fp ∧ Reads fp ∧ truth m₁ w = some (x != 0) := by
  cases h with
  | pure hv hp =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val hd hv
    obtain rfl := opVal_of_condVal (condVal_of_pureVal hv') hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | val hv hf =>
    obtain rfl := opVal_of_condVal hv hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | ptr _ hp hpe =>
    obtain ⟨q, fp, hq, hf, rfl⟩ := hpe.done_ptr hd hp
    exact ⟨_, _, rfl, hf, truth_ptr (by rw [ptrTruthVal_cellsLE hce]; exact opVal_of_ptrVal hq hx)⟩
  | _ => simp [RExpr.done] at hd

theorem CE.done_truth_cellsEq {X : Ctx} {m₁ m : Mem} (hce : CellsEq m₁ m) {e : Ast.Expr} {k : RExpr} (h : CE X m e k)
    (hd : k.done.isSome) {x : Int} (hx : opVal X m e = some x) :
    ∃ w fp, k = .val w fp ∧ Reads fp ∧ truth m₁ w = some (x != 0) :=
  h.done_truth_cellsLE hce.le hd hx

theorem CE.val_truth {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Val} {fp : Footprint} (h : CE X m e (.val v fp)) {x : Int}
    (hx : opVal X m e = some x) : Reads fp ∧ truth m v = some (x != 0) := by
  obtain ⟨w, fp', he, hf, ht⟩ := h.done_truth (by simp [RExpr.done]) hx
  cases he
  exact ⟨hf, ht⟩

/-- **A position of a partly evaluated condition** is a partly evaluated
pure subexpression, or a condition; putting one back gives a partly
evaluated condition, for a condition also in an observed memory. -/
theorem plug_CE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    ∀ {e}, CE X m e r → ∃ e₀, (PE X m e₀ r₀ ∧ (PE X m e₀ x → CE X m e r')) ∨
      (CE X m e₀ r₀ ∧ ∀ m', Observed m m' → CE X m' e₀ x → CE X m' e r') := by
  induction hp with
  | here => intro e he; exact ⟨e, .inr ⟨he, fun _ _ hx => hx⟩⟩
  | @kid n ty kids i k r₀ x k' hk hp' ih =>
    intro e he
    cases he with
    | pure hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.kid hk hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .pure hv (h2 hx)⟩⟩
    | ptr ho hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.kid hk hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .ptr ho hv (h2 hx)⟩⟩
    | ptrEq hs ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := plug_PE hp' ha
        exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.ptrEq hs (h2 hx) hb⟩⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := plug_PE hp' hb
        exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.ptrEq hs ha (h2 hx)⟩⟩
    | logNot hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
        · exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.logNot hs (h2 hx)⟩⟩
        · refine ⟨e₀, .inr ⟨h1, fun m' ho hx => ?_⟩⟩
          simpa using CE.logNot (by rw [condVal_blocks ho.blocks ho.choiceT]; exact hs) (h2 m' ho hx)
    | logAnd hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
        · exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.logAnd hs (h2 hx)⟩⟩
        · refine ⟨e₀, .inr ⟨h1, fun m' ho hx => ?_⟩⟩
          simpa using CE.logAnd (by rw [condVal_blocks ho.blocks ho.choiceT]; exact hs) (h2 m' ho hx)
    | logOr hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
        · exact ⟨e₀, .inl ⟨h1, fun hx => by simpa using CE.logOr hs (h2 hx)⟩⟩
        · refine ⟨e₀, .inr ⟨h1, fun m' ho hx => ?_⟩⟩
          simpa using CE.logOr (by rw [condVal_blocks ho.blocks ho.choiceT]; exact hs) (h2 m' ho hx)
  | @seqd n ty fp k r₀ x k' hp' ih =>
    intro e he
    cases he with
    | pure hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.seqd hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .pure hv (h2 hx)⟩⟩
    | ptr ho hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.seqd hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .ptr ho hv (h2 hx)⟩⟩
    | andR hs hx h0 hf hk₀ =>
      obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
      · exact ⟨e₀, .inl ⟨h1, fun hx' => .andR hs hx h0 hf (h2 hx')⟩⟩
      · refine ⟨e₀, .inr ⟨h1, fun m' ho hx' => ?_⟩⟩
        have hc := condVal_blocks (X := X) ho.blocks ho.choiceT
        exact .andR (by rw [hc]; exact hs) (by rw [opVal_blocks ho.blocks ho.choiceT]; exact hx) h0 hf (h2 m' ho hx')
    | orR hs hx hf hk₀ =>
      obtain ⟨e₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := ih hk₀
      · exact ⟨e₀, .inl ⟨h1, fun hx' => .orR hs hx hf (h2 hx')⟩⟩
      · refine ⟨e₀, .inr ⟨h1, fun m' ho hx' => ?_⟩⟩
        have hc := condVal_blocks (X := X) ho.blocks ho.choiceT
        exact .orR (by rw [hc]; exact hs) (by rw [opVal_blocks ho.blocks ho.choiceT]; exact hx) hf (h2 m' ho hx')
  | pend hp' =>
    intro e he
    cases he with
    | pure hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.pend hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .pure hv (h2 hx)⟩⟩
    | ptr ho hv hpe =>
      obtain ⟨e₀, h1, h2⟩ := plug_PE (.pend hp') hpe
      exact ⟨e₀, .inl ⟨h1, fun hx => .ptr ho hv (h2 hx)⟩⟩

theorem plugRet_CE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') :
    ∀ {e}, CE X m e r → ∃ e₀, PE X m e₀ r₀ ∨ CE X m e₀ r₀ := by
  induction hp with
  | here => intro e he; exact ⟨e, .inr he⟩
  | @kid n ty kids i k r₀ x k' hk hp' ih =>
    intro e he
    cases he with
    | pure hv hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.kid hk hp') hpe; exact ⟨e₀, .inl h⟩
    | ptr _ _ hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.kid hk hp') hpe; exact ⟨e₀, .inl h⟩
    | ptrEq hs ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h⟩ := plugRet_PE hp' ha; exact ⟨e₀, .inl h⟩
      | 1, hk => simp at hk; subst hk; obtain ⟨e₀, h⟩ := plugRet_PE hp' hb; exact ⟨e₀, .inl h⟩
    | logNot _ hk₀ => match i, hk with | 0, hk => simp at hk; subst hk; exact ih hk₀
    | logAnd _ hk₀ => match i, hk with | 0, hk => simp at hk; subst hk; exact ih hk₀
    | logOr _ hk₀ => match i, hk with | 0, hk => simp at hk; subst hk; exact ih hk₀
  | seqd hp' ih =>
    intro e he
    cases he with
    | pure hv hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.seqd hp') hpe; exact ⟨e₀, .inl h⟩
    | ptr _ _ hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.seqd hp') hpe; exact ⟨e₀, .inl h⟩
    | andR _ _ _ _ hk₀ => exact ih hk₀
    | orR _ _ _ hk₀ => exact ih hk₀
  | pend hp' =>
    intro e he
    cases he with
    | pure hv hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.pend hp') hpe; exact ⟨e₀, .inl h⟩
    | ptr _ _ hpe => obtain ⟨e₀, h⟩ := plugRet_PE (.pend hp') hpe; exact ⟨e₀, .inl h⟩

/-! ### Steps of the redexes -/

theorem ptrEq_sameBlock_inv {m : Mem} {b : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} {r : Bool}
    (h : m.PtrEq (.blk b o₁ s₁) (.blk b o₂ s₂) r) : r = (o₁ == o₂) := by
  cases h with
  | sameBlock => rfl
  | known _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn b o₁ o₂ _ _)
  | unknownNe _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn b o₁ o₂ _ _)
  | unknownMay _ _ hn => exact absurd ⟨rfl, rfl⟩ (hn b o₁ o₂ _ _)

/-- The step of a condition not yet started. -/
theorem red_srcC {X : Ctx} {m : Mem} {e : Ast.Expr} (hs : (condVal X m e).isSome) {r' : RExpr} {m' : Mem}
    (hr : Red X (.src e) m r' m') : Observed m m' ∧ CE X m' e r' ∧ Wc r' < Wc (.src e) := by
  by_cases hp : (pureVal X m e).isSome
  · obtain ⟨rfl, hx, hw⟩ := red_src (.inl hp) hr
    refine ⟨.refl _, .pure hp hx, ?_⟩
    rw [hx.wc]; simpa [Wc, cw_eq_ew (.inl hp)] using hw
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  rcases condVal_cases hv with hv' | ⟨o, a, b, fe, ty, cat, loc, rfl⟩ | ⟨a, ty, cat, loc, rfl⟩ |
    ⟨a, b, ty, cat, loc, rfl⟩ | ⟨a, b, ty, cat, loc, rfl⟩
  · simp [hv'] at hp
  · obtain ⟨_, _, ha, hb, -⟩ := condVal_ptrCmp_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      refine ⟨.refl _, .ptrEq hs (.src (good_of_ptrVal ha)) (.src (good_of_ptrVal hb)), ?_⟩
      simp [Wc, Wcl, cw, ew, cw_eq_ew (good_of_ptrVal ha), cw_eq_ew (good_of_ptrVal hb)]
    | _ => simp_all [vmKids]
  · obtain ⟨x, hx, -⟩ := condVal_logNot_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      exact ⟨.refl _, .logNot hs (CE.src_op hx), by simp [Wc, Wcl, cw]⟩
    | _ => simp_all [vmKids]
  · obtain ⟨x, hx, -⟩ := condVal_logAnd_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      exact ⟨.refl _, .logAnd hs (CE.src_op hx), by simp [Wc, Wcl, cw]⟩
    | _ => simp_all [vmKids]
  · obtain ⟨x, hx, -⟩ := condVal_logOr_inv hv
    cases hr with
    | unfold hk =>
      simp only [kidsOf, Option.some.injEq] at hk; subst hk
      exact ⟨.refl _, .logOr hs (CE.src_op hx), by simp [Wc, Wcl, cw]⟩
    | _ => simp_all [vmKids]

/-- The step of a pointer comparison: `Red.ptrEq`, which observes, or
`Red.ptrRel` of two pointers into one live object, which leaves the
memory as it is (`Mem.SameObj.blk`). -/
theorem red_ptrEqC {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka kb : RExpr} (hs : (condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc)).isSome)
    (ha : PE X m a ka) (hb : PE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.cmp o .pointer a b fe) ty [ka, kb]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.cmp o .pointer a b fe) ty cat loc) r' ∧
      Wc r' < Wc (.op (.cmp o .pointer a b fe) ty [ka, kb]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨p, q, hpa, hpb, ⟨ho, r, hrv, rfl⟩ | ⟨ho, bk, o₁, o₂, s₁, s₂, hlp, hlq, hlo, rfl⟩⟩ := condVal_ptrCmp_inv hv
  rotate_left
  · cases hr
    case ptrRel hso =>
      obtain ⟨hpa', hfa⟩ := ha.ptr_inv
      obtain ⟨hpb', hfb⟩ := hb.ptr_inv
      rw [hpa] at hpa'; cases hpa'
      rw [hpb] at hpb'; cases hpb'
      rw [norm_of_litC hlp, norm_of_litC hlq] at hso
      cases hso
      exact ⟨.refl _, .val hv (reads_append hfa hfb), by simp [Wc, Wcl]⟩
    case ptrEq => simp_all
    case cmpNullptr =>
      cases ha with
      | val hv' => exact (pureVal_ptrVal hv' hpa).elim
      | ptr hp' => rw [hpa] at hp'; cases hp'; simp_all
    case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
    all_goals simp_all [cmpIsInt, cmpFltOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]
  cases hr
  case ptrEq hpq =>
    obtain ⟨hpa', hfa⟩ := ha.ptr_inv
    obtain ⟨hpb', hfb⟩ := hb.ptr_inv
    rw [hpa] at hpa'; cases hpa'
    rw [hpb] at hpb'; cases hpb'
    have hrv' := eqOutcome_norm hrv
    obtain rfl := ptrEqVal_det hrv' hpq
    have ho' := Observed.observe_obsCon (ptrEqVal_obsCon hrv')
    exact ⟨ho', .val ((condVal_blocks ho'.blocks ho'.choiceT _).trans hv) (reads_append hfa hfb), by simp [Wc, Wcl]⟩
  case ptrRel => rcases ho with rfl | rfl <;> simp_all
  case cmpNullptr =>
    cases ha with
    | val hv' => exact (pureVal_ptrVal hv' hpa).elim
    | ptr hp' =>
      cases hb with
      | val hv' => exact (pureVal_ptrVal hv' hpb).elim
      | ptr hq' => simp_all
  case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
  all_goals simp_all [cmpIsInt, cmpFltOf, cmpCplxOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

/-- **A relational pointer comparison records nothing**: the step of `<`,
`>`, `<=` or `>=` of two pointers into one live object (`Red.ptrRel`,
`Mem.SameObj.blk`, C17 6.5.8p5) leaves the memory as it is, where
`red_ptrEqC`'s `==` and `!=` may record an observation. -/
theorem red_ptrRelC_mem {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {ka kb : RExpr} (ho : ¬ (o = .eq ∨ o = .ne))
    (hs : (condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc)).isSome)
    (ha : PE X m a ka) (hb : PE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.cmp o .pointer a b fe) ty [ka, kb]) m r' m') : m' = m := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨p, q, hpa, hpb, ⟨ho', -⟩ | ⟨-, bk, o₁, o₂, s₁, s₂, hlp, hlq, -, rfl⟩⟩ := condVal_ptrCmp_inv hv
  · exact absurd ho' ho
  cases hr
  case ptrRel hso =>
    obtain ⟨hpa', -⟩ := ha.ptr_inv
    obtain ⟨hpb', -⟩ := hb.ptr_inv
    rw [hpa] at hpa'; cases hpa'
    rw [hpb] at hpb'; cases hpb'
    rw [norm_of_litC hlp, norm_of_litC hlq] at hso
    cases hso
    rfl
  case ptrEq => simp_all
  case cmpNullptr =>
    cases ha with
    | val hv' => exact (pureVal_ptrVal hv' hpa).elim
    | ptr hp' => rw [hpa] at hp'
  case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
  all_goals simp_all [cmpIsInt, cmpFltOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

theorem red_logNotC {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr}
    (hs : (condVal X m (.mk (.logNot a) ty cat loc)).isSome) (hk : CE X m a ka) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.logNot a) ty [ka]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logNot a) ty cat loc) r' ∧ Wc r' < Wc (.op (.logNot a) ty [ka]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x, hx, rfl⟩ := condVal_logNot_inv hv
  cases hr
  case logNot ht =>
    obtain ⟨hf, ht'⟩ := hk.val_truth hx
    rw [ht'] at ht; cases ht
    refine ⟨.refl _, .val (by rw [hv]; by_cases h0 : x = 0 <;> simp [h0]) hf, by simp [Wc]⟩
  case pendLift => exact (hk.not_pend' ‹_›).elim
  all_goals simp_all [storeLhs, Ast.Expr.ty]

theorem red_logAndC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr}
    (hs : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome) (hk : CE X m a ka) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.logAnd a b) ty [ka]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logAnd a b) ty cat loc) r' ∧ Wc r' < Wc (.op (.logAnd a b) ty [ka]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x, hx, h0, h1⟩ := condVal_logAnd_inv hv
  cases hr
  case logAndL ht =>
    obtain ⟨hf, ht'⟩ := hk.val_truth hx
    rw [ht'] at ht; cases ht
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨.refl _, .val (by rw [hv, h0 rfl]) (reads_settle hf), by simp [Wc, Wcl]⟩
    · obtain ⟨y, hy, -⟩ := h1 hx0
      simp only [hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨.refl _, .andR hs hx hx0 (reads_settle hf) (CE.src_op hy), by simp [Wc, Wcl]⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]

theorem red_logOrC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {ka : RExpr}
    (hs : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome) (hk : CE X m a ka) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.logOr a b) ty [ka]) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logOr a b) ty cat loc) r' ∧ Wc r' < Wc (.op (.logOr a b) ty [ka]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x, hx, h0, h1⟩ := condVal_logOr_inv hv
  cases hr
  case logOrL ht =>
    obtain ⟨hf, ht'⟩ := hk.val_truth hx
    rw [ht'] at ht; cases ht
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨y, hy, -⟩ := h1 rfl
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.refl _, .orR hs hx (reads_settle hf) (CE.src_op hy), by simp [Wc, Wcl]⟩
    · simp only [hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨.refl _, .val (by rw [hv, h0 hx0]) (reads_settle hf), by simp [Wc, Wcl]⟩
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]

theorem red_andRC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {fp : Footprint} {kb : RExpr} {x : Int} (hs : (condVal X m (.mk (.logAnd a b) ty cat loc)).isSome)
    (hx : opVal X m a = some x) (hx0 : x ≠ 0) (hf : Reads fp) (hk : CE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.seqd (.logAnd a b) ty fp kb) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logAnd a b) ty cat loc) r' ∧ Wc r' < Wc (.seqd (.logAnd a b) ty fp kb) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x', hx', -, h1⟩ := condVal_logAnd_inv hv
  rw [hx] at hx'; cases hx'
  obtain ⟨y, hy, rfl⟩ := h1 hx0
  cases hr
  case logR ht =>
    obtain ⟨hf', ht'⟩ := hk.val_truth hy
    rw [ht'] at ht; cases ht
    refine ⟨.refl _, .val (by rw [hv]; by_cases h0 : y = 0 <;> simp [h0]) (reads_append hf hf'), by simp [Wc]⟩
  case pendLiftSeqd => exact hk.not_pend.elim
  all_goals simp_all

theorem red_orRC {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {fp : Footprint} {kb : RExpr} (hs : (condVal X m (.mk (.logOr a b) ty cat loc)).isSome)
    (hx : opVal X m a = some 0) (hf : Reads fp) (hk : CE X m b kb) {r' : RExpr} {m' : Mem}
    (hr : Red X (.seqd (.logOr a b) ty fp kb) m r' m') :
    Observed m m' ∧ CE X m' (.mk (.logOr a b) ty cat loc) r' ∧ Wc r' < Wc (.seqd (.logOr a b) ty fp kb) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hs
  obtain ⟨x', hx', -, h1⟩ := condVal_logOr_inv hv
  rw [hx] at hx'; cases hx'
  obtain ⟨y, hy, rfl⟩ := h1 rfl
  cases hr
  case logR ht =>
    obtain ⟨hf', ht'⟩ := hk.val_truth hy
    rw [ht'] at ht; cases ht
    refine ⟨.refl _, .val (by rw [hv]; by_cases h0 : y = 0 <;> simp [h0]) (reads_append hf hf'), by simp [Wc]⟩
  case pendLiftSeqd => exact hk.not_pend.elim
  all_goals simp_all

/-- **The steps of a partly evaluated condition**: each ends in an
observed memory, keeps the invariant and decreases the work. -/
theorem red_CE {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) {r' : RExpr} {m' : Mem}
    (hr : Red X r m r' m') : Observed m m' ∧ CE X m' e r' ∧ Wc r' < Wc r := by
  cases h with
  | pure hv hpe =>
    obtain ⟨rfl, hx, hw⟩ := red_PE hpe hr
    exact ⟨.refl _, .pure hv hx, by rw [hx.wc, hpe.wc]; exact hw⟩
  | ptr ho hv hpe =>
    obtain ⟨rfl, hx, hw⟩ := red_PE hpe hr
    exact ⟨.refl _, .ptr ho hv hx, by rw [hx.wc, hpe.wc]; exact hw⟩
  | src hs => exact red_srcC hs hr
  | val => cases hr
  | ptrEq hs ha hb => exact red_ptrEqC hs ha hb hr
  | logNot hs hk => exact red_logNotC hs hk hr
  | logAnd hs hk => exact red_logAndC hs hk hr
  | logOr hs hk => exact red_logOrC hs hk hr
  | andR hs hx hx0 hf hk => exact red_andRC hs hx hx0 hf hk hr
  | orR hs hx hf hk => exact red_orRC hs hx hf hk hr

/-- A step at a position of a partly evaluated condition. -/
theorem plug_red_CE {X : Ctx} {m m' : Mem} {e : Ast.Expr} {r r₀ x r' : RExpr} (h : CE X m e r)
    (hp : Plug r r₀ x r') (hr : Red X r₀ m x m') : Observed m m' ∧ CE X m' e r' ∧ Wc r' < Wc r := by
  obtain ⟨e₀, ⟨he₀, back⟩ | ⟨he₀, back⟩⟩ := plug_CE hp h
  · obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hr
    exact ⟨.refl _, back hx, plug_Wc hp (by rw [hx.wc, he₀.wc]; exact hw)⟩
  · obtain ⟨ho, hx, hw⟩ := red_CE he₀ hr
    exact ⟨ho, back _ ho hx, plug_Wc hp hw⟩

/-! ### Progress -/

/-- **A redex of the slice in a partly evaluated condition has a step**,
also in a memory that reads at least as `m` does (`CellsLE`). -/
theorem progress_CE {X : Ctx} {m₁ m : Mem} (hce : CellsLE m₁ m) {e : Ast.Expr} {r : RExpr} (h : CE X m e r)
    (hs : RedInSlice X.L.target (X.L.enums X.act.unit) r) : ∃ r' m', Red X r m₁ r' m' := by
  cases h with
  | pure _ hp => exact progress_slice hce hp hs
  | src => simp [RedInSlice] at hs
  | val => simp [RedInSlice] at hs
  | @ptrEq o _ _ _ _ _ _ _ _ hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨p, q, hpa, hpb, ⟨ho, r, hr, -⟩ | ⟨ho, bk, o₁, o₂, s₁, s₂, hlp, hlq, hlo, -⟩⟩ := condVal_ptrCmp_inv hv
    all_goals
      obtain ⟨pa, fa, hpa', hfa, rfl⟩ := ha.done_ptr (hs.1 _ (by simp)) (by simp [hpa])
      obtain ⟨pb, fb, hpb', hfb, rfl⟩ := hb.done_ptr (hs.1 _ (by simp)) (by simp [hpb])
      rw [hpa] at hpa'; cases hpa'
      rw [hpb] at hpb'; cases hpb'
    · obtain ⟨hlp, hlq⟩ := eqOutcome_norm_live hce hr
      obtain ⟨r₁, h₁⟩ := ptrEq_exists (m := m₁) hlp hlq
      exact ⟨_, _, .ptrEq ho (noConflict_reads (by simp [hfa, hfb])) h₁⟩
    · have hlo₁ : m₁.isLiveObject bk := liveObjB_iff.mp (by rw [liveObjB_liveLE hce.liveLE]; exact liveObjB_iff.mpr hlo)
      have ho' : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge := by cases o <;> simp_all
      have e₁ : m₁.norm p = .blk bk o₁ s₁ := norm_of_litC (litC_choiceLE hce.2 hlp)
      have e₂ : m₁.norm q = .blk bk o₂ s₂ := norm_of_litC (litC_choiceLE hce.2 hlq)
      exact ⟨_, _, .ptrRel ho' (noConflict_reads (by simp [hfa, hfb])) (by rw [e₁, e₂]; exact Mem.SameObj.blk hlo₁)⟩
  | ptr _ _ hp => exact progress_slice hce hp hs
  | logNot hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logNot_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth_cellsLE hce (hs.1 _ (by simp)) hx
    exact ⟨_, _, .logNot ht⟩
  | logAnd hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logAnd_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth_cellsLE hce (hs.1 _ (by simp)) hx
    exact ⟨_, _, .logAndL ht⟩
  | logOr hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logOr_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth_cellsLE hce (hs.1 _ (by simp)) hx
    exact ⟨_, _, .logOrL ht⟩
  | andR hv hx hx0 _ hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x', hx', -, h1⟩ := condVal_logAnd_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, -⟩ := h1 hx0
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth_cellsLE hce hs hy
    exact ⟨_, _, .logR (.inl ⟨_, _, rfl⟩) ht⟩
  | orR hv hx _ hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x', hx', -, h1⟩ := condVal_logOr_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, -⟩ := h1 rfl
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth_cellsLE hce hs hy
    exact ⟨_, _, .logR (.inr ⟨_, _, rfl⟩) ht⟩

/-- **A partly evaluated condition that is not done has a redex with a
step.** -/
theorem exists_red_CE {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ Red X r₀ m x m' := by
  induction h with
  | pure _ hp =>
    obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red hp hd
    exact ⟨r₀, x, r', m, hpl, hr⟩
  | ptr _ _ hp =>
    obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red hp hd
    exact ⟨r₀, x, r', m, hpl, hr⟩
  | @src e hs =>
    by_cases hp : (pureVal X m e).isSome
    · obtain ⟨r', hr⟩ := src_red (.inl hp)
      exact ⟨_, _, _, _, .here, hr⟩
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    rcases condVal_cases hv with hv' | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩
    · simp [hv'] at hp
    all_goals exact ⟨_, _, _, _, .here, .unfold rfl⟩
  | val => simp [RExpr.done] at hd
  | @ptrEq o a b fe ty cat loc ka kb hv ha hb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red ha hda
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hpl, -, hr⟩ := exists_red hb hdb
        exact ⟨r₀, x, _, _, .kid (i := 1) rfl hpl, hr⟩
      | some fb =>
        obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.ptrEq hv ha hb)
          ⟨by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp [hda, hdb], .inr (.inl rfl)⟩
        exact ⟨_, _, _, _, .here, hr⟩
  | @logNot a ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.logNot hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | @logAnd a b ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.logAnd hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | @logOr a b ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.logOr hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | andR hv hx hx0 hf hk ih =>
    cases hdk : RExpr.done _ with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .seqd hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.andR hv hx hx0 hf hk) (by simp [RedInSlice, hdk])
      exact ⟨_, _, _, _, .here, hr⟩
  | orR hv hx hf hk ih =>
    cases hdk : RExpr.done _ with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .seqd hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_CE (cellsLE_refl m) (.orR hv hx hf hk) (by simp [RedInSlice, hdk])
      exact ⟨_, _, _, _, .here, hr⟩

/-! ### No conflicts, no undefined behaviour -/

theorem CE.reads {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) : Reads r.touched := by
  induction h with
  | pure _ hp => exact hp.reads
  | ptr _ _ hp => exact hp.reads
  | src => exact reads_nil
  | val _ hf => exact hf
  | ptrEq _ ha hb => simpa [RExpr.touched, touchedList] using reads_append ha.reads hb.reads
  | logNot _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logAnd _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logOr _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | andR _ _ _ hf _ ih => simpa [RExpr.touched] using reads_append hf ih
  | orR _ _ hf _ ih => simpa [RExpr.touched] using reads_append hf ih

theorem CE.kids_reads {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : CE X m e (.op n ty kids)) : ∀ k ∈ kids, Reads k.touched := by
  cases h with
  | pure _ hp => exact hp.kids_reads
  | ptr _ _ hp => exact hp.kids_reads
  | ptrEq _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | logNot _ hk => intro k h; simp at h; subst h; exact hk.reads
  | logAnd _ hk => intro k h; simp at h; subst h; exact hk.reads
  | logOr _ hk => intro k h; simp at h; subst h; exact hk.reads

theorem CE.not_exprConflict {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) : ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
  obtain ⟨e₀, ⟨he₀, -⟩ | ⟨he₀, -⟩⟩ := plug_CE hp h
  · exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf
  · exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf

theorem CE.not_redUB {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE X m e r) : ¬ RedUB X r m := by
  have hpr : ∀ m₁, CellsLE m₁ m → RedInSlice X.L.target (X.L.enums X.act.unit) r → ∃ r' m', Red X r m₁ r' m' :=
    fun m₁ hc hs => progress_CE hc h hs
  intro hu
  cases h with
  | pure _ hp => exact hp.not_redUB hu
  | ptr _ _ hp => exact hp.not_redUB hu
  | _ =>
    cases hu
    all_goals first
      | exact ‹¬ ∃ _ _, _› (hpr _ (cellsLE_revealMore ‹_›) ‹_›)
      | (cases ‹BFRedex _ _ _›; done)
      | simp_all [RedReadsPick, readTarget, accessed, NullptrRedex, vaAccessed, compoundLhs]

theorem CE.inert {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE ⟨L, a⟩ m e r) :
    Inert L a m r := by
  have hub := h.not_redUB
  have hsl := progress_CE (cellsLE_refl m) h
  cases h with
  | pure _ hp => exact hp.inert
  | ptr _ _ hp => exact hp.inert
  | _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hub, hsl⟩
    all_goals first
      | rfl
      | (intro _ _ _ _ _ _ he; cases he; done)
      | (intro _ _ _ _ _ _ he; cases he; simp [condVal, pureVal] at *; done)
      | (intro _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ hv; cases hv; done)
      | (intro _ _ _ he; cases he; simp [AggNodeIn]; done)
      | (intro _ _ _ he; cases he; done)
      | simp [VolRedex, AtomicRedex, AtomicNodeIn, VolRMWRedex]

/-- Every redex position of a partly evaluated condition is inert. -/
theorem CE.inert_at {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE ⟨L, a⟩ m e r)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a m r₀ := by
  obtain ⟨e₀, ⟨he₀, -⟩ | ⟨he₀, -⟩⟩ := plug_CE hp h
  · exact he₀.inert
  · exact he₀.inert

theorem CE.inert_ret {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : CE ⟨L, a⟩ m e r)
    {r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') : Inert L a m r₀ := by
  obtain ⟨e₀, he₀ | he₀⟩ := plugRet_CE hp h
  · exact he₀.inert
  · exact he₀.inert

/-! ### Evaluating a condition -/

/-- **The steps of a partly evaluated condition**: silent, ending in an
observed memory, with a partly evaluated condition of less work. -/
theorem step_CE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {r : RExpr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : CE ⟨L, a⟩ m e r) (hd : r.done = none)
    (hc : NotAsm c) {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r' m', s = .expr r' c k a stk m' ∧ Observed m m' ∧ CE ⟨L, a⟩ m' e r' ∧ Wc r' < Wc r := by
  obtain ⟨rfl, r₀, x, r', m', hp, hr, rfl⟩ :=
    step_inert (fun _ _ _ hp => h.inert_at hp) (fun _ _ _ hp => h.inert_ret hp) h.not_exprConflict hd hc hs
  obtain ⟨ho, hx, hw⟩ := plug_red_CE h hp hr
  exact ⟨rfl, r', m', rfl, ho, hx, hw⟩

/-- **A partly evaluated condition has a step.** -/
theorem step_CE_exists {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {r : RExpr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : CE ⟨L, a⟩ m e r) (hd : r.done = none) :
    ∃ s, Step L E log (.expr r c k a stk m) none s := by
  obtain ⟨r₀, x, r', m', hp, hr⟩ := exists_red_CE h hd
  refine ⟨.expr r' c k a stk m', .exprStep (e' := r') h.not_exprConflict ?_ hr⟩
  unfold PlugRed; simp only [(h.inert_at hp).notBuiltin, Bool.false_eq_true, ↓reduceIte]; exact hp

/-- The value a condition evaluates to, in the observed memory it ends
in. -/
def CondOut (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (s : State) : Prop :=
  ∃ m' v fp, Observed m m' ∧ condVal ⟨L, a⟩ m e = some v ∧ Reads fp ∧ s = .expr (.val (.int v) fp) c k a stk m'

/-- **A condition evaluates silently to its value** (`condVal`), in an
observed memory. -/
theorem exec_CE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (condVal ⟨L, a⟩ m e).isSome) :
    ∀ r m', Observed m m' → CE ⟨L, a⟩ m' e r → Exec L E log (CondOut L a m e c k stk) (.expr r c k a stk m') := by
  intro r
  induction hw : Wc r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro m' ho h
    cases hd : r.done with
    | some fp =>
      obtain ⟨v, fp', hv', hf, rfl⟩ := h.done_val (by simp [hd]) (by rw [ho.condVal_eq]; exact hv)
      exact .done ⟨m', v, fp', ho, by rw [← condVal_blocks ho.blocks ho.choiceT]; exact hv', hf, rfl⟩
    | none =>
      refine .step (step_CE_exists h hd) (fun l s hs => (step_CE h hd hc hs).1) ?_
      intro s hs
      obtain ⟨-, r', m'', rfl, ho', h', hw'⟩ := step_CE h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl m'' (ho.trans ho') h'

/-- From the source condition. -/
theorem exec_cond {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (condVal ⟨L, a⟩ m e).isSome) :
    Exec L E log (CondOut L a m e c k stk) (.expr (.src e) c k a stk m) :=
  exec_CE hc hv _ m (.refl m) (.src hv)

/-! ### Statement rules -/

section Rules

variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **A `while` loop's test** of a condition, split on its value; the
loop goes on in an observed memory. -/
theorem exec_whileC {c : Ast.Expr} {body k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m c = some x)
    (ht : ∀ m', Observed m m' → x ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m'))
    (hf : ∀ m', Observed m m' → x = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while c body) k a stk m) := by
  refine only_whileS.exec <| (exec_cond notAsm_whileCond (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_whileV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf m' ho hx
  · simpa [hx] using ht m' ho hx

/-- **An `if` statement** on a condition, split on its value. -/
theorem exec_iteC {c : Ast.Expr} {t e : Stmt} {k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m c = some x)
    (ht : ∀ m', Observed m m' → x ≠ 0 → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → x = 0 → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) := by
  refine Exec.det .iteS (by intro l s hs; cases hs <;> simp_all) ?_
  refine (exec_cond notAsm_ite (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_iteV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf m' ho hx
  · simpa [hx] using ht m' ho hx

/-- **A `for` loop's test** of a condition, split on its value. -/
theorem exec_forC {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m} {x : Int}
    (hv : condVal ⟨L, a⟩ m c = some x)
    (ht : ∀ m', Observed m m' → x ≠ 0 → Exec L E log Q (.stmt body (.loopFor (some c) st body i k) a stk m'))
    (hf : ∀ m', Observed m m' → x = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.for (some c) st body i) k a stk m) := by
  refine only_forS.exec <| (exec_cond notAsm_forCond (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  refine only_forV.exec ?_
  by_cases hx : x = 0
  · simpa [hx] using hf m' ho hx
  · simpa [hx] using ht m' ho hx

/-- **`return e`** of a condition. -/
theorem exec_retC {e : Ast.Expr} {k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m e = some x)
    (h : ∀ m', Observed m m' → Exec L E log Q (.ret (.int x) k a stk m')) :
    Exec L E log Q (.stmt (.ret (some e)) k a stk m) := by
  refine only_retSome.exec <| (exec_cond notAsm_ret (by simp [hv])).bind ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩
  rw [hv] at hv'; cases hv'
  exact only_retV.exec (h m' ho)

/-! The forms `c_exec` applies, with the value written `cvalOf`. -/

/-- `condVal` as `c_exec` writes it. -/
abbrev cvalOf (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) : Int := (condVal ⟨L, a⟩ m e).getD 0

theorem condVal_cvalOf {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : (condVal ⟨L, a⟩ m e).isSome) :
    condVal ⟨L, a⟩ m e = some (cvalOf L a m e) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp h; simp [cvalOf, hv]

theorem cvalOf_eq {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {v : Int} (h : condVal ⟨L, a⟩ m e = some v) :
    cvalOf L a m e = v := by simp [cvalOf, h]

theorem cvalOf_eq_valOf {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : condPure e = true) :
    cvalOf L a m e = valOf L a m e := by
  simp [cvalOf, valOf, condVal_eq_pureVal h]

theorem valOf_eq_zero_of_condPure {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} (h : condPure e = false) :
    valOf L a m e = 0 := by
  simp [valOf, pureVal_eq_none_of_condPure h]

theorem Observed.cvalOf_eq {m m' : Mem} (h : Observed m m') (L : Linked) (a : Act) (e : Ast.Expr) :
    cvalOf L a m' e = cvalOf L a m e := by
  simp [cvalOf, h.condVal_eq]

theorem Observed.valOf_eq {m m' : Mem} (h : Observed m m') (L : Linked) (a : Act) (e : Ast.Expr) :
    valOf L a m' e = valOf L a m e := by
  simp [valOf, h.pureVal_eq]

theorem exec_whileC_auto {c : Ast.Expr} {body k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome)
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) a stk m'))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.while c body) k a stk m) :=
  exec_whileC (condVal_cvalOf hv) ht hf

theorem exec_iteC_auto {c : Ast.Expr} {t e : Stmt} {k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome)
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → Exec L E log Q (.stmt t k a stk m'))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → Exec L E log Q (.stmt e k a stk m')) :
    Exec L E log Q (.stmt (.ite c t e) k a stk m) :=
  exec_iteC (condVal_cvalOf hv) ht hf

theorem exec_forC_auto {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    (hv : (condVal ⟨L, a⟩ m c).isSome)
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 →
      Exec L E log Q (.stmt body (.loopFor (some c) st body i k) a stk m'))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → Exec L E log Q (.stmt .null k a stk m')) :
    Exec L E log Q (.stmt (.for (some c) st body i) k a stk m) :=
  exec_forC (condVal_cvalOf hv) ht hf

theorem exec_retC_auto {e : Ast.Expr} {k a stk m} (hv : (condVal ⟨L, a⟩ m e).isSome)
    (h : ∀ m', Observed m m' → Exec L E log Q (.ret (.int (cvalOf L a m e)) k a stk m')) :
    Exec L E log Q (.stmt (.ret (some e)) k a stk m) :=
  exec_retC (condVal_cvalOf hv) h

end Rules

end VerifiedCC.Logic
