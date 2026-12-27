/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.SimCombined
import VerifiedCC.Proof.CStep.EvalOrder
import VerifiedCC.Frontend.MemberReprFacts

/-!
# A load's placement, fixed in advance

`Mem.Load` may reveal blocks (the fragments of a pointer read as an
integer, or bytes read as a pointer), at addresses it chooses. Fixing
those addresses beforehand (`Mem.RevealMore`) leaves the load no choice:
in the memory `fillAddr m m₁`, which is `m` with the addresses the load
revealed into `m₁`, the load has exactly one result, `m₁` and its value
(`load_placed`). The one other choice a load makes, the provenance of
an integer read as a pointer (`Mem.IntToPtr`), is unique when every live
object has a positive size (`ObjPos`): with a zero-size object, three
exposed objects may meet at one address, and `IntToPtr.two` may pick any
two of them.

A character read of an indeterminate (currently `.undef`) byte of an object that is not
`register`-like also picks the byte (`Mem.LoadChar.pick`): its result is
then fixed by the pick (`Mem.PickAt`, `loadV_placed`).

So a combined load-and-compute step whose load has a result with no
completion is undefined (`RedUB.placed` in `fillAddr m m₁`, or
`RedUB.picked` at the byte the load picked), which is the
fact the lowering's proof needs for `Red.compound`, `Red.ptrCompound`,
`Red.incDec`, `Red.ptrIncDec`, `Red.fcompound` and `Red.fincDec`
(`combinedLoadUB`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

/-! ### Filling in addresses -/

/-- `m`, with each block's address the address of the same block in
`m'`. -/
def fillAddr (m m' : Mem) : Mem :=
  { m with blocks := fun b => (m.blocks b).map fun blk => { blk with addr := (m'.blocks b).bind (·.addr) } }

/-- The address of block `b` in `m`. -/
def addrAt (m : Mem) (b : BlockId) : Option Nat := (m.blocks b).bind (·.addr)

theorem fillAddr_blocks (m m' : Mem) (b : BlockId) :
    (fillAddr m m').blocks b = (m.blocks b).map fun blk => { blk with addr := addrAt m' b } := rfl

theorem mem_ext {m n : Mem} (h₁ : m.blocks = n.blocks) (h₂ : m.next = n.next) (h₃ : m.clock = n.clock)
    (h₄ : m.ambChoice = n.ambChoice) (h₅ : m.ambNext = n.ambNext) (h₆ : m.constraints = n.constraints)
    (h₇ : m.extCalls = n.extCalls) (h₈ : m.vaSlots = n.vaSlots) (h₉ : m.vaLive = n.vaLive)
    (h₁₀ : m.ambRep = n.ambRep) (h₁₁ : m.retMasks = n.retMasks)
    (h₁₂ : m.handoffViews = n.handoffViews) (h₁₃ : m.handedOff = n.handedOff := by rfl)
    (h₁₄ : m.loaderOn = n.loaderOn := by rfl) : m = n := by
  cases m; cases n; simp_all


/-- What placement depends on, of a block. -/
def blkPlace (blk : Block) : Nat × Nat × Bool × Option Nat × Nat × Option Nat :=
  (blk.size, blk.align, blk.alive, blk.addr, blk.born, blk.died)

/-- Two memories that agree on everything placement depends on. -/
structure PlaceEq (m n : Mem) : Prop where
  blocks : ∀ b, (m.blocks b).map blkPlace = (n.blocks b).map blkPlace
  cons : n.constraints = m.constraints

theorem PlaceEq.symm {m n : Mem} (h : PlaceEq m n) : PlaceEq n m := ⟨fun b => (h.blocks b).symm, h.cons.symm⟩

theorem PlaceEq.back {m n : Mem} (h : PlaceEq m n) {b : BlockId} {blk' : Block} (hb : n.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ (blkPlace blk) = (blkPlace blk') := by
  have := h.blocks b
  rw [hb] at this
  cases hm : m.blocks b with
  | none => rw [hm] at this; cases this
  | some blk => rw [hm] at this; exact ⟨blk, rfl, Option.some.inj this⟩

theorem place_eq {blk blk' : Block} (h : (blkPlace blk) = (blkPlace blk')) :
    blk.size = blk'.size ∧ blk.align = blk'.align ∧ blk.alive = blk'.alive ∧ blk.addr = blk'.addr ∧
      blk.born = blk'.born ∧ blk.died = blk'.died := by
  simp only [blkPlace, Prod.mk.injEq] at h; exact h

theorem overlap_congr {a a' c c' : Block} (h₁ : a.born = a'.born) (h₂ : c.died = c'.died) :
    lifetimesOverlap a c → lifetimesOverlap a' c' := by
  unfold lifetimesOverlap; rw [h₁, h₂]; exact id

theorem PlaceEq.consistent {m n : Mem} (h : PlaceEq m n) {pl : BlockId → Nat} (hc : Consistent m pl) :
    Consistent n pl := by
  refine consistent_of hc (fun b blk' hb => ?_) (fun b blk' hb a ha => ?_) (fun b blk' hb a ha => ?_)
    (h.cons ▸ hc.2.2)
  · obtain ⟨blk, hb', hp⟩ := h.back hb
    obtain ⟨h1, h2, -, -, h5, h6⟩ := place_eq hp
    exact ⟨blk, hb', h1.symm, h2.symm, h5.symm, .inl h6.symm⟩
  · obtain ⟨blk, hb', hp⟩ := h.back hb
    obtain ⟨-, -, -, h4, -, -⟩ := place_eq hp
    exact (hc.1 b blk hb').2.2.2 a (h4.trans ha)
  · obtain ⟨blk, hb', hp⟩ := h.back hb
    obtain ⟨h1, -, -, h4, -, -⟩ := place_eq hp
    rw [← h1]; exact fit_of_consistent hc hb' (h4.trans ha)

theorem PlaceEq.bounded {m n : Mem} (h : PlaceEq m n) {pl : BlockId → Nat} (hb : Bounded m pl) :
    Bounded n pl := fun b blk' hb' => by
  obtain ⟨blk, hb'', hp⟩ := h.back hb'
  obtain ⟨h1, -, -, -, -, -⟩ := place_eq hp
  rw [← h1]; exact hb b blk hb''

theorem PlaceEq.placement {m n : Mem} (h : PlaceEq m n) {pl : BlockId → Nat} (hc : Placement m pl) :
    Placement n pl :=
  ⟨h.consistent hc.1, fun ⟨pl', hc', hb'⟩ => h.bounded (hc.2 ⟨pl', h.symm.consistent hc', h.symm.bounded hb'⟩)⟩

theorem PlaceEq.validAddr {m n : Mem} (h : PlaceEq m n) {b : BlockId} {blk blk' : Block} {a : Nat}
    (hp : (blkPlace blk) = (blkPlace blk')) (hv : ValidAddr m b blk a) : ValidAddr n b blk' a := by
  obtain ⟨h1, h2, h3, h4, pl, hc, hpl⟩ := hv
  obtain ⟨e1, e2, -, -, e5, e6⟩ := place_eq hp
  refine ⟨e2 ▸ h1, h2, e1 ▸ h3, fun b' x a' hne hx hxa ho => ?_, pl, h.placement hc, hpl⟩
  obtain ⟨y, hy, hq⟩ := h.back hx
  obtain ⟨f1, -, -, f4, -, f6⟩ := place_eq hq
  rw [← e1, ← f1]
  exact h4 b' y a' hne hy (f4.trans hxa) (overlap_congr e5.symm f6.symm ho)

/-! ### Revealing an address keeps a resolution

A read's location resolves in the memory after a reveal (`RevealMore`)
if it did before: the blocks are the same but for addresses, and each
placement after the reveal is one before (the address revealed is that
of some placement before, `ValidAddr`, `DeadAddr`). -/

section setAddr

variable {m : Mem} {b : BlockId} {blk : Block} {a : Nat}

theorem setAddr_back (hb : m.blocks b = some blk) :
    ∀ b' x, (m.update b { blk with addr := some a }).blocks b' = some x →
      ∃ y, m.blocks b' = some y ∧ x.size = y.size ∧ x.align = y.align ∧ x.born = y.born ∧
        (x.died = y.died ∨ y.died = none) := by
  intro b' x hx
  by_cases e : b' = b
  · subst e; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, rfl, .inl rfl⟩
  · rw [update_ne _ _ e] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩

theorem setAddr_fwd (hb : m.blocks b = some blk) :
    ∀ b' y, m.blocks b' = some y →
      ∃ x, (m.update b { blk with addr := some a }).blocks b' = some x ∧ y.size = x.size ∧ y.align = x.align ∧
        y.born = x.born ∧ (y.died = x.died ∨ x.died = none) := by
  intro b' y hy
  by_cases e : b' = b
  · subst e; rw [hb] at hy; cases hy; exact ⟨_, update_self _ _ _, rfl, rfl, rfl, .inl rfl⟩
  · exact ⟨y, by rw [update_ne _ _ e]; exact hy, rfl, rfl, rfl, .inl rfl⟩

/-- A placement after revealing `b`'s address is one before. -/
theorem consistent_setAddr_back (hb : m.blocks b = some blk) (hn : blk.addr = none) {pl : BlockId → Nat}
    (hc : Consistent (m.update b { blk with addr := some a }) pl) : Consistent m pl := by
  refine consistent_of hc (fun b' y hy => ?_) (fun b' y hy a' ha => ?_) (fun b' y hy a' ha => ?_) hc.2.2
  · obtain ⟨x, hx, h1, h2, h3, h4⟩ := setAddr_fwd (a := a) hb b' y hy
    exact ⟨x, hx, h1, h2, h3, h4⟩
  · by_cases e : b' = b
    · subst e; rw [hb] at hy; cases hy; rw [hn] at ha; cases ha
    · exact (hc.1 b' y (by rw [update_ne _ _ e]; exact hy)).2.2.2 a' ha
  · by_cases e : b' = b
    · subst e; rw [hb] at hy; cases hy; rw [hn] at ha; cases ha
    · exact fit_of_consistent hc (by rw [update_ne _ _ e]; exact hy) ha

/-- A placement before that puts `b` at `a` is one after revealing it there. -/
theorem consistent_setAddr_fwd (hb : m.blocks b = some blk) (hfit : a + blk.size ≤ addrBound)
    {pl : BlockId → Nat} (hc : Consistent m pl) (hpl : pl b = a) :
    Consistent (m.update b { blk with addr := some a }) pl := by
  refine consistent_of hc (setAddr_back hb) (fun b' x hx a' ha => ?_) (fun b' x hx a' ha => ?_) hc.2.2
  · by_cases e : b' = b
    · subst e; rw [update_self] at hx; cases hx; cases ha; exact hpl
    · rw [update_ne _ _ e] at hx; exact (hc.1 b' x hx).2.2.2 a' ha
  · by_cases e : b' = b
    · subst e; rw [update_self] at hx; cases hx; cases ha; exact hfit
    · rw [update_ne _ _ e] at hx; exact fit_of_consistent hc hx ha

theorem bounded_setAddr_iff (hb : m.blocks b = some blk) {pl : BlockId → Nat} :
    Bounded (m.update b { blk with addr := some a }) pl ↔ Bounded m pl := by
  constructor
  · intro h b' y hy
    obtain ⟨x, hx, h1, -⟩ := setAddr_fwd (a := a) hb b' y hy
    rw [h1]; exact h b' x hx
  · intro h b' x hx
    obtain ⟨y, hy, h1, -⟩ := setAddr_back hb b' x hx
    rw [h1]; exact h b' y hy

/-- **A placement after a reveal is one before**, the address revealed
being some placement's before. -/
theorem placement_setAddr (hb : m.blocks b = some blk) (hn : blk.addr = none) (hfit : a + blk.size ≤ addrBound)
    (hv : ∃ pl₀, Placement m pl₀ ∧ pl₀ b = a) {pl : BlockId → Nat}
    (h : Placement (m.update b { blk with addr := some a }) pl) : Placement m pl := by
  refine ⟨consistent_setAddr_back hb hn h.1, fun hex => ?_⟩
  obtain ⟨pl₀, hp₀, hpl₀⟩ := hv
  have hb₀ : Bounded m pl₀ := hp₀.2 hex
  exact (bounded_setAddr_iff hb).1
    (h.2 ⟨pl₀, consistent_setAddr_fwd hb hfit hp₀.1 hpl₀, (bounded_setAddr_iff hb).2 hb₀⟩)

theorem norm_setAddr (hb : m.blocks b = some blk) (o : Option Nat) (p : Ptr) :
    (m.update b { blk with addr := o }).norm p = m.norm p := by
  have hs : ∀ b', (m.update b { blk with addr := o }).blockSize b' = m.blockSize b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [blockSize, update_self, hb]
    · simp only [blockSize, update_ne _ _ e]
  have ha : ∀ b', (m.update b { blk with addr := o }).aliveB b' = m.aliveB b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [aliveB, update_self, hb]
    · simp only [aliveB, update_ne _ _ e]
  cases p with
  | amb b₁ b₂ i => simp only [norm, hs, ha]; rfl
  | _ => rfl

theorem resolve_setAddr (hb : m.blocks b = some blk) (hn : blk.addr = none) (hfit : a + blk.size ≤ addrBound)
    (hv : ∃ pl₀, Placement m pl₀ ∧ pl₀ b = a) {q : Ptr} {n al b' off : Nat}
    (h : m.Resolve q n al b' off) : (m.update b { blk with addr := some a }).Resolve q n al b' off := by
  have hal : ∀ {q : Ptr}, m.Aligned q al → (m.update b { blk with addr := some a }).Aligned q al :=
    fun h pl hp => h pl (placement_setAddr hb hn hfit hv hp)
  have hblk : ∀ {b'' x}, m.blocks b'' = some x →
      ∃ y, (m.update b { blk with addr := some a }).blocks b'' = some y ∧ y.alive = x.alive ∧
        y.isObject = x.isObject ∧ y.size = x.size := fun {b'' x} hx => by
    by_cases e : b'' = b
    · subst e; rw [hb] at hx; cases hx; exact ⟨_, update_self _ _ _, rfl, rfl, rfl⟩
    · exact ⟨x, by rw [update_ne _ _ e]; exact hx, rfl, rfl, rfl⟩
  cases h with
  | blk hx h1 h2 h3 h4 =>
    obtain ⟨y, hy, e1, e2, e3⟩ := hblk hx
    exact .blk hy (e1 ▸ h1) (e2 ▸ h2) (e3 ▸ h3) (hal h4)
  | amb hx h1 h2 h3 h4 =>
    obtain ⟨y, hy, e1, e2, e3⟩ := hblk hx
    exact .amb hy (e1 ▸ h1) (e2 ▸ h2) (e3 ▸ h3) (hal h4)

end setAddr

/-- **A read's location resolves after a reveal** if it did before. -/
theorem revealMore_resolve {m m₀ : Mem} (h : RevealMore m m₀) {p : Ptr} {n al b off : Nat}
    (hr : m.Resolve (m.norm p) n al b off) : m₀.Resolve (m₀.norm p) n al b off := by
  induction h with
  | refl => exact hr
  | step hv _ ih =>
    cases hv with
    | known => exact ih hr
    | @fresh blk a hb _ hn hva =>
      apply ih
      rw [norm_setAddr hb]
      exact resolve_setAddr hb hn hva.2.2.1 hva.2.2.2.2 hr
  | dead hd _ ih =>
    cases hd with
    | @fresh _ _ _ blk a hb _ hn hda =>
      apply ih
      rw [norm_setAddr hb]
      exact resolve_setAddr hb hn hda.2.2.1 hda.2.2.2 hr
    | _ => exact ih hr

/-! ### `fillAddr` and the operations a load uses -/

theorem fillAddr_blockSize (m X : Mem) (b : BlockId) : (fillAddr m X).blockSize b = m.blockSize b := by
  simp only [blockSize, fillAddr_blocks]; cases m.blocks b <;> rfl

theorem fillAddr_aliveB (m X : Mem) (b : BlockId) : (fillAddr m X).aliveB b = m.aliveB b := by
  simp only [aliveB, fillAddr_blocks]; cases m.blocks b <;> rfl

theorem fillAddr_norm (m X : Mem) (p : Ptr) : (fillAddr m X).norm p = m.norm p := by
  cases p with
  | amb b₁ b₂ i =>
    simp only [norm, fillAddr_blockSize, fillAddr_aliveB]
    rfl
  | _ => rfl

theorem fillAddr_isAlive (m X : Mem) (b : BlockId) : (fillAddr m X).isAlive b ↔ m.isAlive b := by
  simp only [isAlive, fillAddr_blocks]
  cases m.blocks b <;> simp

theorem fillAddr_livePtr (m X : Mem) (p : Ptr) : (fillAddr m X).LivePtr p ↔ m.LivePtr p := by
  cases p <;> simp only [LivePtr, fillAddr_isAlive]

theorem fillAddr_commit (m X : Mem) (p : Ptr) (s : Bool) : (fillAddr m X).commit p s = fillAddr (m.commit p s) X := by
  cases p with
  | amb b₁ b₂ i =>
    by_cases h : m.choiceOf i = none
    · have h' : (fillAddr m X).choiceOf i = none := h
      simp only [commit, h, h', ↓reduceIte]; rfl
    · have h' : (fillAddr m X).choiceOf i ≠ none := h
      simp only [commit, h, h', ↓reduceIte]
  | _ => rfl

theorem fillAddr_bumpAmb (m X : Mem) : fillAddr m X.bumpAmb = fillAddr m X := rfl

theorem fillAddr_self (m : Mem) : fillAddr m m = m := by
  refine mem_ext (funext fun b => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fillAddr_blocks, addrAt]
  cases m.blocks b <;> rfl

theorem PlaceEq.fillAddr_self {m n : Mem} (h : PlaceEq m n) : fillAddr n m = n := by
  refine mem_ext (funext fun b => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fillAddr_blocks, addrAt]
  cases hn : n.blocks b with
  | none => rfl
  | some blk' =>
    obtain ⟨blk, hb, hp⟩ := h.back hn
    rw [hb]
    simp only [Option.map_some, Option.bind_some, (place_eq hp).2.2.2.1]

/-- Changing one block's address does not change `fillAddr`. -/
theorem fillAddr_update_addr (m X : Mem) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (a : Option Nat) :
    fillAddr (m.update b { blk with addr := a }) X = fillAddr m X := by
  refine mem_ext (funext fun b' => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fillAddr_blocks, update_blocks]
  split
  · subst b'; rw [hb]; rfl
  · rfl

/-! ### Addresses stay revealed -/

/-- Every address revealed in `m` is revealed, the same, in `m'`. -/
def AddrKeep (m m' : Mem) : Prop := ∀ b a, addrAt m b = some a → addrAt m' b = some a

theorem AddrKeep.refl (m : Mem) : AddrKeep m m := fun _ _ h => h

theorem AddrKeep.trans {m₁ m₂ m₃ : Mem} (h₁ : AddrKeep m₁ m₂) (h₂ : AddrKeep m₂ m₃) : AddrKeep m₁ m₃ :=
  fun b a h => h₂ b a (h₁ b a h)

theorem addrAt_update (m : Mem) (b : BlockId) (blk : Block) (b' : BlockId) :
    addrAt (m.update b blk) b' = if b' = b then blk.addr else addrAt m b' := by
  simp only [addrAt, update_blocks]; split <;> rfl

theorem reveal_addrKeep {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) :
    AddrKeep m m' ∧ addrAt m' b = some a := by
  cases h with
  | known hb _ ha => exact ⟨AddrKeep.refl m, by simp [addrAt, hb, ha]⟩
  | fresh hb _ hna _ =>
    refine ⟨fun b' a' h => ?_, by rw [addrAt_update]; simp⟩
    rw [addrAt_update]; split
    · subst b'; simp [addrAt, hb, hna] at h
    · exact h

theorem expose_addrKeep {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) :
    AddrKeep m m' ∧ addrAt m' b = some a := by
  cases h with
  | @mk m₀ blk _ hr hb =>
    obtain ⟨hk, ha⟩ := reveal_addrKeep hr
    have hba : blk.addr = some a := by simpa [addrAt, hb] using ha
    refine ⟨fun b' a' h => ?_, by rw [addrAt_update]; simpa using hba⟩
    rw [addrAt_update]; split
    · subst b'; have := hk _ _ h; simp [addrAt, hb] at this; exact this
    · exact hk _ _ h

theorem ptrToInt_addrKeep {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : PtrToInt m p m' v) : AddrKeep m m' := by
  cases h with
  | blk _ _ he => exact (expose_addrKeep he).1
  | addr => exact AddrKeep.refl m
  | amb he => exact (expose_addrKeep he).1

theorem revealPtr_addrKeep {m m' : Mem} {p : Ptr} (h : RevealPtr m p m') : AddrKeep m m' := by
  cases h with
  | blk hr => exact (reveal_addrKeep hr).1
  | addr => exact AddrKeep.refl m
  | amb hr => exact (reveal_addrKeep hr).1

theorem revealDead_addrKeep {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : AddrKeep m m' := by
  cases h with
  | known => exact AddrKeep.refl m
  | none => exact AddrKeep.refl m
  | other => exact AddrKeep.refl m
  | fresh hb _ hna _ =>
    intro b' a' h
    rw [addrAt_update]; split
    · subst b'; simp [addrAt, hb, hna] at h
    · exact h

theorem exposeFrags_addrKeep {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : AddrKeep m m' := by
  induction h with
  | nil => exact AddrKeep.refl _
  | fragLive _ hp _ ih => exact (ptrToInt_addrKeep hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_addrKeep hd).trans ih
  | other _ _ ih => exact ih

theorem revealFrags_addrKeep {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : AddrKeep m m' := by
  induction h with
  | nil => exact AddrKeep.refl _
  | fragLive _ hp _ ih => exact (revealPtr_addrKeep hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_addrKeep hd).trans ih
  | other _ _ ih => exact ih

/-! ### Fixing the addresses in advance -/

theorem revealMore_trans {m₁ m₂ m₃ : Mem} (h₁ : RevealMore m₁ m₂) (h₂ : RevealMore m₂ m₃) : RevealMore m₁ m₃ := by
  induction h₁ with
  | refl => exact h₂
  | step hr _ ih => exact .step hr (ih h₂)
  | dead hr _ ih => exact .dead hr (ih h₂)

theorem PlaceEq.fwd {m n : Mem} (h : PlaceEq m n) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', n.blocks b = some blk' ∧ blkPlace blk = blkPlace blk' := by
  obtain ⟨blk', h', hp⟩ := h.symm.back hb
  exact ⟨blk', h', hp.symm⟩

theorem PlaceEq.update {m n : Mem} (h : PlaceEq m n) (b : BlockId) {B B' : Block} (hp : blkPlace B = blkPlace B') :
    PlaceEq (m.update b B) (n.update b B') := by
  refine ⟨fun b' => ?_, h.cons⟩
  simp only [update_blocks]; split
  · simp [hp]
  · exact h.blocks b'

theorem PlaceEq.update_left {m n : Mem} (h : PlaceEq m n) {b : BlockId} {blk B : Block} (hb : m.blocks b = some blk)
    (hp : blkPlace B = blkPlace blk) : PlaceEq (m.update b B) n := by
  refine ⟨fun b' => ?_, h.cons⟩
  simp only [update_blocks]; split
  · subst b'; rw [← h.blocks b, hb]; simp [hp]
  · exact h.blocks b'

theorem blkPlace_addr {blk blk' : Block} (hp : blkPlace blk = blkPlace blk') (a : Option Nat) :
    blkPlace { blk with addr := a } = blkPlace { blk' with addr := a } := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := place_eq hp
  simp [blkPlace, h1, h2, h3, h5, h6]

theorem reveal_more {M M' N : Mem} {b : BlockId} {a : Nat} (h : Reveal M b M' a) (hp : PlaceEq M N) :
    ∃ N', Reveal N b N' a ∧ PlaceEq M' N' ∧ ∀ X, fillAddr N' X = fillAddr N X := by
  cases h with
  | known hb hal ha =>
    obtain ⟨blk', hb', hq⟩ := hp.fwd hb
    obtain ⟨-, -, e3, e4, -, -⟩ := place_eq hq
    exact ⟨N, .known hb' (e3 ▸ hal) (e4 ▸ ha), hp, fun _ => rfl⟩
  | @fresh blk _ hb hal hna hv =>
    obtain ⟨blk', hb', hq⟩ := hp.fwd hb
    obtain ⟨-, -, e3, e4, -, -⟩ := place_eq hq
    exact ⟨_, .fresh hb' (e3 ▸ hal) (e4 ▸ hna) (hp.validAddr hq hv), hp.update b (blkPlace_addr hq _),
      fun X => fillAddr_update_addr N X hb' _⟩

theorem expose_more {M M' N : Mem} {b : BlockId} {a : Nat} (h : Expose M b M' a) (hp : PlaceEq M N) :
    ∃ N', Reveal N b N' a ∧ PlaceEq M' N' ∧ ∀ X, fillAddr N' X = fillAddr N X := by
  cases h with
  | mk hr hb =>
    obtain ⟨N', hr', hp', hf⟩ := reveal_more hr hp
    exact ⟨N', hr', hp'.update_left hb rfl, hf⟩

theorem ptrToInt_more {M M' N : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt M q M' v) (hp : PlaceEq M N) :
    ∃ N', RevealMore N N' ∧ PlaceEq M' N' ∧ ∀ X, fillAddr N' X = fillAddr N X := by
  cases h with
  | blk _ _ he => obtain ⟨N', hr, hp', hf⟩ := expose_more he hp; exact ⟨N', .step hr .refl, hp', hf⟩
  | addr => exact ⟨N, .refl, hp, fun _ => rfl⟩
  | amb he => obtain ⟨N', hr, hp', hf⟩ := expose_more he hp; exact ⟨N', .step hr .refl, hp', hf⟩

theorem revealPtr_more {M M' N : Mem} {q : Ptr} (h : RevealPtr M q M') (hp : PlaceEq M N) :
    ∃ N', RevealMore N N' ∧ PlaceEq M' N' ∧ ∀ X, fillAddr N' X = fillAddr N X := by
  cases h with
  | blk hr => obtain ⟨N', hr', hp', hf⟩ := reveal_more hr hp; exact ⟨N', .step hr' .refl, hp', hf⟩
  | addr => exact ⟨N, .refl, hp, fun _ => rfl⟩
  | amb hr => obtain ⟨N', hr', hp', hf⟩ := reveal_more hr hp; exact ⟨N', .step hr' .refl, hp', hf⟩

theorem PlaceEq.deadAddr {m n : Mem} (h : PlaceEq m n) {b : BlockId} {blk blk' : Block} {a : Nat}
    (hp : (blkPlace blk) = (blkPlace blk')) (hv : DeadAddr m b blk a) : DeadAddr n b blk' a := by
  obtain ⟨h1, h2, h3, pl, hc, hpl⟩ := hv
  obtain ⟨e1, e2, -, -, -, -⟩ := place_eq hp
  exact ⟨e2 ▸ h1, h2, e1 ▸ h3, pl, h.placement hc, hpl⟩

theorem revealDead_more {M M' N : Mem} {q : Ptr} (h : RevealDead M q M') (hp : PlaceEq M N) :
    ∃ N', RevealDead N q N' ∧ PlaceEq M' N' ∧ ∀ X, fillAddr N' X = fillAddr N X := by
  cases h with
  | known hb hal ha =>
    obtain ⟨blk', hb', hq⟩ := hp.fwd hb
    obtain ⟨-, -, e3, e4, -, -⟩ := place_eq hq
    exact ⟨N, .known hb' (e3 ▸ hal) (e4 ▸ ha), hp, fun _ => rfl⟩
  | @fresh b _ _ blk _ hb hal hna hv =>
    obtain ⟨blk', hb', hq⟩ := hp.fwd hb
    obtain ⟨-, -, e3, e4, -, -⟩ := place_eq hq
    exact ⟨_, .fresh hb' (e3 ▸ hal) (e4 ▸ hna) (hp.deadAddr hq hv), hp.update b (blkPlace_addr hq _),
      fun X => fillAddr_update_addr N X hb' _⟩
  | @none b _ _ hb =>
    have e := hp.blocks b
    rw [hb] at e
    exact ⟨N, .none (by cases h' : N.blocks b <;> simp_all), hp, fun _ => rfl⟩
  | other hne => exact ⟨N, .other hne, hp, fun _ => rfl⟩

theorem exposeFrags_more {M M₁ : Mem} {bs : List AByte} (h : ExposeFrags M bs M₁) :
    ∀ N, PlaceEq M N → RevealMore N (fillAddr N M₁) := by
  induction h with
  | nil => intro N hp; rw [hp.fillAddr_self]; exact .refl
  | fragLive _ hq _ ih =>
    intro N hp
    obtain ⟨N', hr, hp', hf⟩ := ptrToInt_more hq hp
    exact revealMore_trans hr (hf _ ▸ ih N' hp')
  | fragDead _ hd _ ih =>
    intro N hp
    obtain ⟨N', hr, hp', hf⟩ := revealDead_more hd hp
    exact .dead hr (hf _ ▸ ih N' hp')
  | other _ _ ih => exact ih

theorem revealFrags_more {M M₁ : Mem} {bs : List AByte} (h : RevealFrags M bs M₁) :
    ∀ N, PlaceEq M N → RevealMore N (fillAddr N M₁) := by
  induction h with
  | nil => intro N hp; rw [hp.fillAddr_self]; exact .refl
  | fragLive _ hq _ ih =>
    intro N hp
    obtain ⟨N', hr, hp', hf⟩ := revealPtr_more hq hp
    exact revealMore_trans hr (hf _ ▸ ih N' hp')
  | fragDead _ hd _ ih =>
    intro N hp
    obtain ⟨N', hr, hp', hf⟩ := revealDead_more hd hp
    exact .dead hr (hf _ ▸ ih N' hp')
  | other _ _ ih => exact ih

theorem decode_more {M M₁ : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode M c bs M₁ v) :
    ∀ N, PlaceEq M N → RevealMore N (fillAddr N M₁) := by
  cases h with
  | ptrWhole => intro N hp; rw [hp.fillAddr_self]; exact .refl
  | ptrInts _ hr _ _ => exact fun N hp => revealFrags_more hr N hp
  | int he _ => exact exposeFrags_more he
  | bool he _ _ => exact exposeFrags_more he
  | flt he _ => exact exposeFrags_more he
  | cplx he _ => exact exposeFrags_more he
  | indet _ _ he _ => exact exposeFrags_more he
  | ptrIndet _ hr _ => exact revealFrags_more hr
  | fnWhole => intro N hp; rw [hp.fillAddr_self]; exact .refl
  | fnInts _ hr _ _ => exact fun N hp => revealFrags_more hr N hp
  | fnIndet _ hr _ => exact revealFrags_more hr

/-! ### With the addresses fixed, a load has one result -/

theorem fillAddr_update (M X : Mem) (b : BlockId) (B : Block) :
    fillAddr (M.update b B) X = (fillAddr M X).update b { B with addr := addrAt X b } := by
  refine mem_ext (funext fun b' => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [fillAddr_blocks, update_blocks]
  split
  · subst b'; rfl
  · rfl

theorem fillAddr_some {M X : Mem} {b : BlockId} {blk : Block} (hb : M.blocks b = some blk) :
    (fillAddr M X).blocks b = some { blk with addr := addrAt X b } := by
  rw [fillAddr_blocks, hb]; rfl

theorem reveal_fill {M M' M₁ : Mem} {b : BlockId} {a : Nat} (h : Reveal M b M' a) (hk : AddrKeep M' M₁) :
    fillAddr M' M₁ = fillAddr M M₁ ∧ addrAt M₁ b = some a ∧
      ∀ N' a', Reveal (fillAddr M M₁) b N' a' → N' = fillAddr M M₁ ∧ a' = a := by
  have ha : addrAt M₁ b = some a := hk _ _ (reveal_addrKeep h).2
  have hf : fillAddr M' M₁ = fillAddr M M₁ := by
    cases h with
    | known => rfl
    | fresh hb => exact fillAddr_update_addr M M₁ hb _
  obtain ⟨blk, hb⟩ : ∃ blk, M.blocks b = some blk := by
    cases h with
    | known hb => exact ⟨_, hb⟩
    | fresh hb => exact ⟨_, hb⟩
  refine ⟨hf, ha, fun N' a' h' => ?_⟩
  have hF := fillAddr_some (X := M₁) hb
  cases h' with
  | known hb' _ ha' => rw [hF] at hb'; cases hb'; rw [ha] at ha'; cases ha'; exact ⟨rfl, rfl⟩
  | fresh hb' _ hna => rw [hF] at hb'; cases hb'; rw [ha] at hna; cases hna

theorem expose_fill {M M' M₁ : Mem} {b : BlockId} {a : Nat} (h : Expose M b M' a) (hk : AddrKeep M' M₁) :
    ∀ N' a', Expose (fillAddr M M₁) b N' a' → N' = fillAddr M' M₁ ∧ a' = a := by
  cases h with
  | @mk M₀ blk₀ _ hr hb₀ =>
    have hk₀ : AddrKeep M₀ M₁ := fun b' a' h => hk b' a' (by
      rw [addrAt_update]; split
      · subst b'; simpa [addrAt, hb₀] using h
      · exact h)
    obtain ⟨hf, ha, hdet⟩ := reveal_fill hr hk₀
    intro N' a' h'
    cases h' with
    | @mk N₀ blkF _ hr' hbF =>
      obtain ⟨rfl, rfl⟩ := hdet _ _ hr'
      refine ⟨?_, rfl⟩
      rw [fillAddr_update, hf]
      rw [← hf, fillAddr_some hb₀] at hbF
      cases hbF
      rw [← hf]

theorem ptrToInt_fill {M M' M₁ : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt M q M' v) (hk : AddrKeep M' M₁) :
    ∀ N' v', PtrToInt (fillAddr M M₁) q N' v' → N' = fillAddr M' M₁ ∧ v' = v := by
  intro N' v' h'
  cases h with
  | blk _ _ he =>
    cases h' with
    | blk _ _ he' => obtain ⟨rfl, rfl⟩ := expose_fill he hk _ _ he'; exact ⟨rfl, rfl⟩
  | addr => cases h' with | addr => exact ⟨rfl, rfl⟩
  | amb he =>
    cases h' with
    | amb he' => obtain ⟨rfl, rfl⟩ := expose_fill he hk _ _ he'; exact ⟨rfl, rfl⟩

theorem revealPtr_fill {M M' M₁ : Mem} {q : Ptr} (h : RevealPtr M q M') (hk : AddrKeep M' M₁) :
    ∀ N', RevealPtr (fillAddr M M₁) q N' → N' = fillAddr M' M₁ := by
  intro N' h'
  cases h with
  | blk hr =>
    obtain ⟨hf, -, hdet⟩ := reveal_fill hr hk
    cases h' with | blk hr' => rw [hf]; exact (hdet _ _ hr').1
  | addr => cases h' with | addr => rfl
  | amb hr =>
    obtain ⟨hf, -, hdet⟩ := reveal_fill hr hk
    cases h' with | amb hr' => rw [hf]; exact (hdet _ _ hr').1

theorem revealDead_fill {M M' M₁ : Mem} {q : Ptr} (h : RevealDead M q M') (hk : AddrKeep M' M₁) :
    fillAddr M' M₁ = fillAddr M M₁ ∧ ∀ N', RevealDead (fillAddr M M₁) q N' → N' = fillAddr M M₁ := by
  cases h with
  | @known b _ _ blk a hb hal ha =>
    have ha₁ : addrAt M₁ b = some a := hk _ _ (by simp [addrAt, hb, ha])
    refine ⟨rfl, fun N' h' => ?_⟩
    have hF := fillAddr_some (X := M₁) hb
    cases h' with
    | known => rfl
    | fresh hb' _ hna => rw [hF] at hb'; cases hb'; rw [ha₁] at hna; cases hna
    | none hb' => rw [hF] at hb'
    | other => rfl
  | @fresh b _ _ blk a hb hal hna hv =>
    have ha₁ : addrAt M₁ b = some a := hk _ _ (by rw [addrAt_update]; simp)
    refine ⟨fillAddr_update_addr M M₁ hb _, fun N' h' => ?_⟩
    have hF := fillAddr_some (X := M₁) hb
    cases h' with
    | known => rfl
    | fresh hb' _ hna' => rw [hF] at hb'; cases hb'; rw [ha₁] at hna'; cases hna'
    | none hb' => rw [hF] at hb'
    | other => rfl
  | @none b _ _ hb =>
    refine ⟨rfl, fun N' h' => ?_⟩
    have hF : (fillAddr M M₁).blocks b = none := by rw [fillAddr_blocks, hb]; rfl
    cases h' with
    | known hb' => simp [hF] at hb'
    | fresh hb' => simp [hF] at hb'
    | none => rfl
    | other => rfl
  | other hne =>
    refine ⟨rfl, fun N' h' => ?_⟩
    cases h' with
    | other => rfl
    | _ => exact absurd rfl (hne _ _ _)

theorem exposeFrags_fill {M M₁ : Mem} {bs : List AByte} (h : ExposeFrags M bs M₁) :
    ∀ N₁, ExposeFrags (fillAddr M M₁) bs N₁ → N₁ = M₁ := by
  induction h with
  | nil => intro N₁ h'; cases h' with | nil => exact fillAddr_self _
  | fragLive hl hq hrest ih =>
    intro N₁ h'
    cases h' with
    | fragLive _ hq' hrest' =>
      rw [fillAddr_norm] at hq'
      obtain ⟨rfl, -⟩ := ptrToInt_fill hq (exposeFrags_addrKeep hrest) _ _ hq'
      exact ih _ hrest'
    | fragDead hl' => rw [fillAddr_norm, fillAddr_livePtr] at hl'; exact absurd hl hl'
    | other hne => exact absurd rfl (hne _ _)
  | fragDead hl hd hrest ih =>
    intro N₁ h'
    cases h' with
    | fragLive hl' => rw [fillAddr_norm, fillAddr_livePtr] at hl'; exact absurd hl' hl
    | fragDead _ hd' hrest' =>
      rw [fillAddr_norm] at hd'
      obtain ⟨hf, hdet⟩ := revealDead_fill hd (by first | exact exposeFrags_addrKeep hrest | exact revealFrags_addrKeep hrest)
      rw [hdet _ hd', ← hf] at hrest'
      exact ih _ hrest'
    | other hne => exact absurd rfl (hne _ _)
  | other hne _ ih =>
    intro N₁ h'
    cases h' with
    | fragLive => exact absurd rfl (hne _ _)
    | fragDead => exact absurd rfl (hne _ _)
    | other _ hrest' => exact ih _ hrest'

theorem revealFrags_fill {M M₁ : Mem} {bs : List AByte} (h : RevealFrags M bs M₁) :
    ∀ N₁, RevealFrags (fillAddr M M₁) bs N₁ → N₁ = M₁ := by
  induction h with
  | nil => intro N₁ h'; cases h' with | nil => exact fillAddr_self _
  | fragLive hl hq hrest ih =>
    intro N₁ h'
    cases h' with
    | fragLive _ hq' hrest' =>
      rw [fillAddr_norm] at hq'
      obtain rfl := revealPtr_fill hq (revealFrags_addrKeep hrest) _ hq'
      exact ih _ hrest'
    | fragDead hl' => rw [fillAddr_norm, fillAddr_livePtr] at hl'; exact absurd hl hl'
    | other hne => exact absurd rfl (hne _ _)
  | fragDead hl hd hrest ih =>
    intro N₁ h'
    cases h' with
    | fragLive hl' => rw [fillAddr_norm, fillAddr_livePtr] at hl'; exact absurd hl' hl
    | fragDead _ hd' hrest' =>
      rw [fillAddr_norm] at hd'
      obtain ⟨hf, hdet⟩ := revealDead_fill hd (by first | exact exposeFrags_addrKeep hrest | exact revealFrags_addrKeep hrest)
      rw [hdet _ hd', ← hf] at hrest'
      exact ih _ hrest'
    | other hne => exact absurd rfl (hne _ _)
  | other hne _ ih =>
    intro N₁ h'
    cases h' with
    | fragLive => exact absurd rfl (hne _ _)
    | fragDead => exact absurd rfl (hne _ _)
    | other _ hrest' => exact ih _ hrest'

/-! ### `IntToPtr` has one result when objects have positive sizes -/

theorem cand_disjoint {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hd : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none) {v : Nat}
    {b b' : BlockId} {blk blk' : Block} {a a' : Nat} (h : Cand m v b blk a) (h' : Cand m v b' blk' a')
    (hne : b ≠ b') : a + blk.size ≤ a' ∨ a' + blk'.size ≤ a := by
  obtain ⟨hb, hal, -, -, ha, -, -⟩ := h
  obtain ⟨hb', hal', -, -, ha', -, -⟩ := h'
  have e := (hc.1 b blk hb).2.2.2 a ha
  have e' := (hc.1 b' blk' hb').2.2.2 a' ha'
  have := hc.2.1 b b' blk blk' hne hb hb' (by unfold lifetimesOverlap; rw [hd b' blk' hb' hal']; trivial)
    (by unfold lifetimesOverlap; rw [hd b blk hb hal]; trivial)
  rw [e, e'] at this; exact this

theorem cand_pos {m : Mem} (hpos : ObjPos m) {v : Nat} {b : BlockId} {blk : Block} {a : Nat}
    (h : Cand m v b blk a) : 0 < blk.size := hpos b blk h.1 h.2.1 h.2.2.1

theorem cand_unique {m : Mem} {v : Nat} {b b' : BlockId} {blk blk' : Block} {a a' : Nat}
    (h : Cand m v b blk a) (h' : Cand m v b' blk' a') (he : b = b') : blk = blk' ∧ a = a' := by
  subst he
  obtain ⟨hb, -, -, -, ha, -⟩ := h
  obtain ⟨hb', -, -, -, ha', -⟩ := h'
  rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'; exact ⟨rfl, rfl⟩

theorem intToPtr_det {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hd : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none) (hpos : ObjPos m) {v : BitVec 64}
    {p p' : Ptr} (h : IntToPtr m v p) (h' : IntToPtr m v p') : p = p' := by
  cases h with
  | none hn =>
    cases h' with
    | none => rfl
    | one hc' => exact absurd hc' (hn _ _ _)
    | two _ hc' => exact absurd hc' (hn _ _ _)
  | one hc₁ hu =>
    cases h' with
    | none hn => exact absurd hc₁ (hn _ _ _)
    | one hc₂ =>
      have e := hu _ _ _ hc₂
      subst e
      obtain ⟨rfl, rfl⟩ := cand_unique hc₁ hc₂ rfl
      rfl
    | two hne c₁ c₂ => exact absurd ((hu _ _ _ c₁).trans (hu _ _ _ c₂).symm) hne
  | two hne c₁ c₂ e₁ e₂ =>
    cases h' with
    | none hn => exact absurd c₁ (hn _ _ _)
    | one _ hu => exact absurd ((hu _ _ _ c₁).trans (hu _ _ _ c₂).symm) hne
    | two hne' c₁' c₂' e₁' e₂' =>
      have p₂ := cand_pos hpos c₂
      have p₂' := cand_pos hpos c₂'
      have p₁ := cand_pos hpos c₁
      have p₁' := cand_pos hpos c₁'
      rename_i b₁ blk₁ a₁ b₂ blk₂ a₂ b₁' blk₁' a₁' b₂' blk₂' a₂'
      have h₂ : b₂ = b₂' := by
        by_cases hn : b₂ = b₂'
        · exact hn
        · rcases cand_disjoint hc hd c₂ c₂' hn with h | h <;> omega
      have h₁ : b₁ = b₁' := by
        by_cases hn : b₁ = b₁'
        · exact hn
        · rcases cand_disjoint hc hd c₁ c₁' hn with h | h <;> omega
      subst h₁ h₂; rfl

/-- `IntToFunPtr` has one result. -/
theorem intToFunPtr_det {m : Mem} {v : BitVec 64} {p p' : Ptr} (h : IntToFunPtr m v p) (h' : IntToFunPtr m v p') :
    p = p' := by
  cases h with
  | none hn =>
    cases h' with
    | none => rfl
    | one hc => exact absurd hc (hn _)
  | one hc hu =>
    cases h' with
    | none hn => exact absurd hc (hn _)
    | one hc' => rw [hu _ hc']

/-! ### The invariants along the reveals -/

theorem objPos_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | known => exact hp
  | @fresh blk _ hb =>
    intro b' blk' hb' hal hob
    rw [update_blocks] at hb'
    split at hb'
    · subst b'; cases hb'; exact hp _ blk hb hal hob
    · exact hp _ _ hb' hal hob

theorem objPos_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | blk hr => exact objPos_reveal hr hp
  | addr => exact hp
  | amb hr => exact objPos_reveal hr hp

theorem objPos_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') (hp : ObjPos m) : ObjPos m' := by
  cases h with
  | known => exact hp
  | none => exact hp
  | other => exact hp
  | @fresh b _ _ blk _ hb =>
    intro b' blk' hb' hal hob
    rw [update_blocks] at hb'
    split at hb'
    · subst b'; cases hb'; exact hp _ blk hb hal hob
    · exact hp _ _ hb' hal hob

theorem objPos_revealShared {m m' : Mem} (h : RevealShared m m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | done => exact hp
  | step _ hd _ ih => exact ih (objPos_revealDead hd hp)
  | live _ _ hv _ ih => exact ih (objPos_reveal hv hp)

theorem objPos_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') (hp : ObjPos m) : ObjPos m' := by
  induction h with
  | nil => exact hp
  | fragLive _ hq _ ih => exact ih (objPos_revealPtr hq hp)
  | fragDead _ hd _ ih => exact ih (objPos_revealDead hd hp)
  | other _ _ ih => exact ih hp

theorem decode_fill {M M₁ : Mem} {c : Chunk} {bs : List AByte} {v : Val} (hw : MInv M) (hpos : ObjPos M)
    (h : Decode M c bs M₁ v) : ∀ N₁ v', Decode (fillAddr M M₁) c bs N₁ v' → N₁ = M₁ ∧ v' = v := by
  intro N₁ v' h'
  cases h with
  | ptrWhole hwp =>
    rw [fillAddr_self] at h'
    cases h' with
    | ptrWhole hwp' => rw [hwp] at hwp'; cases hwp'; exact ⟨rfl, rfl⟩
    | ptrInts hwn => rw [hwp] at hwn; cases hwn
    | ptrIndet hwn => rw [hwp] at hwn; cases hwn
    | indet hne => exact absurd rfl hne
  | @ptrInts _ M' ints p hwn hr hi hip =>
    have hF : fillAddr M M'.bumpAmb = fillAddr M M' := rfl
    rw [hF] at h'
    cases h' with
    | ptrWhole hwp => rw [hwn] at hwp; cases hwp
    | ptrInts _ hr' hi' hip' =>
      obtain rfl := revealFrags_fill hr _ hr'
      rw [hi] at hi'; cases hi'
      obtain ⟨hw', -⟩ := revealFrags_pres hr hw
      obtain ⟨pl, hc⟩ := hw'.consistent
      obtain rfl := intToPtr_det hc hw'.died (objPos_revealFrags hr hpos) hip hip'
      exact ⟨rfl, rfl⟩
    | ptrIndet _ hr' hi' =>
      obtain rfl := revealFrags_fill hr _ hr'
      rw [hi] at hi'; cases hi'
    | indet hne => exact absurd rfl hne
  | fnWhole hwp =>
    rw [fillAddr_self] at h'
    cases h' with
    | fnWhole hwp' => rw [hwp] at hwp'; cases hwp'; exact ⟨rfl, rfl⟩
    | fnInts hwn => rw [hwp] at hwn; cases hwn
    | fnIndet hwn => rw [hwp] at hwn; cases hwn
    | indet _ hne => exact absurd rfl hne
  | @fnInts _ M' ints p hwn hr hi hip =>
    cases h' with
    | fnWhole hwp => rw [hwn] at hwp; cases hwp
    | fnInts _ hr' hi' hip' =>
      obtain rfl := revealFrags_fill hr _ hr'
      rw [hi] at hi'; cases hi'
      obtain rfl := intToFunPtr_det hip hip'
      exact ⟨rfl, rfl⟩
    | fnIndet _ hr' hi' =>
      obtain rfl := revealFrags_fill hr _ hr'
      rw [hi] at hi'; cases hi'
    | indet _ hne => exact absurd rfl hne
  | fnIndet hwn hr hi =>
    cases h' with
    | fnWhole hwp => rw [hwn] at hwp; cases hwp
    | fnInts _ hr' hi' =>
      obtain rfl := revealFrags_fill hr _ hr'
      rw [hi] at hi'; cases hi'
    | indet _ hne => exact absurd rfl hne
    | fnIndet _ hr' _ =>
      obtain rfl := revealFrags_fill hr _ hr'
      exact ⟨rfl, rfl⟩
  | int he hi =>
    cases h' with
    | int he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'; exact ⟨rfl, rfl⟩
    | indet _ _ he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
  | bool he hi _ =>
    cases h' with
    | bool he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'; exact ⟨rfl, rfl⟩
    | indet _ _ he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
  | flt he hi =>
    cases h' with
    | flt he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'; exact ⟨rfl, rfl⟩
    | indet _ _ he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
  | cplx he hi =>
    cases h' with
    | cplx he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'; exact ⟨rfl, rfl⟩
    | indet _ _ he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
  | indet hne hne' he hi =>
    cases h' with
    | int he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
    | bool he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
    | flt he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
    | cplx he' hi' =>
      obtain rfl := exposeFrags_fill he _ he'
      rw [hi] at hi'; cases hi'
    | indet _ _ he' _ =>
      obtain rfl := exposeFrags_fill he _ he'
      exact ⟨rfl, rfl⟩
    | ptrWhole => exact absurd rfl hne
    | ptrInts => exact absurd rfl hne
    | ptrIndet => exact absurd rfl hne
    | fnWhole => exact absurd rfl hne'
    | fnInts => exact absurd rfl hne'
    | fnIndet => exact absurd rfl hne'
  | ptrIndet hwn hr hi =>
    cases h' with
    | ptrWhole hwp => rw [hwn] at hwp; cases hwp
    | ptrInts _ hr' hi' =>
      obtain rfl := revealFrags_fill hr _ hr'
      rw [hi] at hi'; cases hi'
    | indet hne => exact absurd rfl hne
    | ptrIndet _ hr' _ =>
      obtain rfl := revealFrags_fill hr _ hr'
      exact ⟨rfl, rfl⟩

theorem resolve_det {m m' : Mem} {q : Ptr} {n n' al al' : Nat} {b b' : BlockId} {off off' : Nat}
    (h : Resolve m q n al b off) (h' : Resolve m' q n' al' b' off') : b' = b ∧ off' = off := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- **A load with its addresses fixed**: revealing in advance what a
load revealed (`fillAddr m m₁`, which `Mem.RevealMore` reaches) leaves
the load exactly one result, the same. -/
theorem load_placed {m m₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {x : Val}
    (hw : MInv m) (hpos : ObjPos m) (h : m.Load c al p b off m₁ x) :
    RevealMore m (fillAddr m m₁) ∧
      ∀ b' off' m₁' x', (fillAddr m m₁).Load c al p b' off' m₁' x' → b' = b ∧ off' = off ∧ m₁' = m₁ ∧ x' = x := by
  cases h with
  | @mk blk _ _ hres hb hd =>
    have hpe : PlaceEq (m.commit p true) m := ⟨fun b => by rw [commit_blocks], by
      unfold Mem.commit; split
      · split <;> rfl
      · rfl⟩
    refine ⟨decode_more hd m hpe, fun b' off' m₁' x' h' => ?_⟩
    cases h' with
    | mk hres' hb' hd' =>
      rw [fillAddr_norm] at hres'
      obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
      rw [fillAddr_some hb] at hb'
      cases hb'
      rw [fillAddr_commit] at hd'
      have hw₁ := (commit_pres m p true hw).1
      have hpos₁ : ObjPos (m.commit p true) := fun b blk h => hpos b blk (by rwa [commit_blocks] at h)
      obtain ⟨rfl, rfl⟩ := decode_fill hw₁ hpos₁ hd _ _ hd'
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Updating a block's bytes keeps what `norm` depends on. -/
theorem norm_setBytes (m : Mem) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (q : Ptr) : (m.update b (setBytes blk off bs)).norm q = m.norm q := by
  have hs : ∀ b', (m.update b (setBytes blk off bs)).blockSize b' = m.blockSize b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [blockSize, update_blocks, ↓reduceIte, hb]; rfl
    · simp only [blockSize, update_blocks, e, ↓reduceIte]
  have ha : ∀ b', (m.update b (setBytes blk off bs)).aliveB b' = m.aliveB b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [aliveB, update_blocks, ↓reduceIte, hb]; rfl
    · simp only [aliveB, update_blocks, e, ↓reduceIte]
  cases q with
  | amb b₁ b₂ i =>
    simp only [norm, hs, ha]
    rfl
  | _ => rfl

theorem commit_update (m : Mem) (b : BlockId) (B : Block) (q : Ptr) (sec : Bool) :
    (m.update b B).commit q sec = (m.commit q sec).update b B := by
  cases q with
  | amb b₁ b₂ i =>
    simp only [commit, Mem.update, choiceOf]
    by_cases h : m.ambChoice (m.ambRep i) = none <;> simp [h]
    funext j; by_cases hj : j = m.ambRep i <;> simp [hj]
  | _ => rfl

/-- **A pick fixed in advance**: with the byte a character read picked
already written (`PickAt`), any result of the read is the pick's (no
existence is claimed). -/
theorem loadV_picked {m m₀ : Mem} {s : Bool} {al : Nat} {p : Ptr} {b off : Nat} {blk : Block} {x : BitVec 8}
    (hl : m.Load (.int 1 s) al p b off m₀ .undef) (hb : m.blocks b = some blk) (hu : blk.contents off = .undef) :
    ∀ b' off' m₁' x', (m.update b (setBytes blk off [.int x])).LoadV (.int 1 s) al p b' off' m₁' x' →
      b' = b ∧ off' = off ∧ m₁' = m₀.update b (setBytes blk off [.int x]) ∧ x' = .int (intOfBytes s [x]) := by
  obtain ⟨rfl, -⟩ := pick_mem hl hb hu
  intro b' off' m₁' x' h'
  have hres : m.Resolve (m.norm p) 1 al b off := by cases hl with | mk hres _ _ => exact hres
  have key : ∀ m₁' x', (m.update b (setBytes blk off [.int x])).Load (.int 1 s) al p b' off' m₁' x' →
      b' = b ∧ off' = off ∧ m₁' = (m.commit p true).update b (setBytes blk off [.int x]) ∧
        x' = .int (intOfBytes s [x]) := by
    intro m₁' x' h'
    cases h' with
    | mk hres' hb' hd =>
      rw [norm_setBytes m hb] at hres'
      obtain ⟨e₁, e₂⟩ := resolve_det hres hres'
      subst b' off'
      rw [update_self] at hb'; cases hb'
      have hg : getBytes (setBytes blk off [.int x]) off (Chunk.int 1 s).size = [.int x] := by
        simp [getBytes, setBytes, Chunk.size]
      rw [hg, commit_update] at hd
      cases hd with
      | int he hi =>
        cases he with
        | other _ he =>
          cases he
          simp only [intBytes, intByte, List.mapM_cons, List.mapM_nil] at hi
          cases hi
          exact ⟨rfl, rfl, rfl, rfl⟩
      | indet _ _ _ hi => simp [intBytes, intByte] at hi
  rcases loadV_cases h' with ⟨h', -⟩ | ⟨s', m₂, blk', y, e, hl', -, -, -, -, -⟩ | ⟨_, _, _, _, hc, -⟩
  · exact key _ _ h'
  · obtain ⟨-, -, -, h⟩ := key _ _ hl'; cases h
  · simp [Chunk.wide] at hc

/-- The choices of a read fixed in advance (`loadV_placed`): more
addresses revealed (`RevealMore`), or, after that, the bytes the read
makes at a chunk that picks, as it resolves them in the memory after
the reveal, picked (`PickAt`), as `RedUB.picked` fixes them. -/
def PickFix (m m₂ : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b off : Nat) : Prop :=
  RevealMore m m₂ ∨ ∃ m₀ xs, RevealMore m m₀ ∧ c.picks = true ∧ c.size = xs.length ∧
    m₀.Resolve (m₀.norm p) c.size al b off ∧ PickAt m₀ b off xs m₂

/-- After a pick of the bytes `[off, off + xs.length)`, none of them is
`.undef` (a pointer fragment kept among them may still read
indeterminate). -/
theorem pickAt_filled {m m₂ : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs m₂) :
    ∃ blk, m₂.blocks b = some blk ∧ ∀ i, i < xs.length → blk.contents (off + i) ≠ .undef := by
  cases h with
  | @mk blk hb _ _ _ =>
    refine ⟨_, update_self _ _ _, fun i hi => ?_⟩
    simp only [setBytes]
    have hl : (fillUndef (getBytes blk off xs.length) xs).length = xs.length :=
      by rw [fillUndef_length (by simp [getBytes]), getBytes]; simp
    rw [if_pos ⟨by omega, by rw [hl]; omega⟩, Nat.add_sub_cancel_left]
    have key : ∀ (bs : List AByte) (ys : List (BitVec 8)) j, ys.length = bs.length → j < bs.length →
        (fillUndef bs ys).getD j .undef ≠ .undef := by
      intro bs
      induction bs with
      | nil => intro _ _ _ hj; simp at hj
      | cons a bs ih =>
        intro ys j hl hj
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          cases j with
          | zero => cases a <;> simp [fillUndef]
          | succ j => have := ih ys j hl (by simpa using hj); cases a <;> simpa [fillUndef] using this
    exact key _ _ _ (by simp [getBytes]) (by simpa [getBytes] using hi)

/-- Writing bytes over a block keeps `MInv` and `ObjPos`. -/
theorem setBytes_inv {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (hw : MInv m) (hpos : ObjPos m) :
    MInv (m.update b (setBytes blk off bs)) ∧ ObjPos (m.update b (setBytes blk off bs)) := by
  refine ⟨(pres_update (blk := blk) (blk' := setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl hw).1,
    fun b' x hx hal hob => ?_⟩
  by_cases e : b' = b
  · subst e; rw [update_self] at hx; cases hx; exact hpos b' blk hb hal hob
  · rw [update_ne _ _ e] at hx; exact hpos _ _ hx hal hob

/-- `{B with addr}` commutes with a write of bytes. -/
theorem setBytes_addr (B : Block) (off : Nat) (bs : List AByte) (a : Option Nat) :
    { setBytes B off bs with addr := a } = setBytes { B with addr := a } off bs := rfl

/-- **A wide pick fixed in advance**: the pick (`PickAt`) of a wide read's
bytes, made in the memory with the addresses its read revealed fixed
(`fillAddr`), is the memory in which, the pick made first, those
addresses are fixed. -/
theorem pickAt_fill {m mP m₁ : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs mP) :
    PickAt (fillAddr m m₁) b off xs (fillAddr mP m₁) := by
  cases h with
  | mk hb hal hr hex =>
    rename_i blk
    rw [fillAddr_update, setBytes_addr]
    exact .mk (fillAddr_some hb) hal hr hex

/-- **A pick fixed in advance**: with the bytes a wide read picked already
written (`PickAt`) and the addresses it revealed fixed, any result of
the read is the pick's (no existence is claimed). -/
theorem loadV_wide_picked {m mP m₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {xs : List (BitVec 8)}
    {x : Val} (hw : MInv m) (hpos : ObjPos m) (hc : c.wide = true) (hx : xs.length = c.size)
    (hpk : PickAt m b off xs mP) (hl : mP.Load c al p b off m₁ x) :
    RevealMore m (fillAddr m m₁) ∧ PickAt (fillAddr m m₁) b off xs (fillAddr mP m₁) ∧
      ∀ b' off' m₁' x', (fillAddr mP m₁).LoadV c al p b' off' m₁' x' → b' = b ∧ off' = off ∧ m₁' = m₁ ∧ x' = x := by
  obtain ⟨blk, hb, -, -, -, rfl⟩ : ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ blk.regLike = false ∧
      (∃ i, i < xs.length ∧ blk.contents (off + i) = .undef) ∧
      mP = m.update b (setBytes blk off (fillUndef (getBytes blk off xs.length) xs)) := by
    cases hpk with
    | mk hb hal hr hex => exact ⟨_, hb, hal, hr, hex, rfl⟩
  obtain ⟨hwP, hposP⟩ := setBytes_inv hb off (fillUndef (getBytes blk off xs.length) xs) hw hpos
  obtain ⟨hmoreP, hdet⟩ := load_placed hwP hposP hl
  refine ⟨?_, pickAt_fill hpk, fun b' off' m₁' x' h' => ?_⟩
  · cases hl with
    | mk _ _ hd =>
      have hpe : PlaceEq ((m.update b (setBytes blk off (fillUndef (getBytes blk off xs.length) xs))).commit p true) m :=
        ⟨fun b'' => by
          rw [commit_blocks]
          by_cases e : b'' = b
          · subst e; rw [update_self, hb]; rfl
          · rw [update_ne _ _ e],
          by unfold Mem.commit; split
             · split <;> rfl
             · rfl⟩
      exact decode_more hd m hpe
  rcases loadV_cases h' with ⟨h', -⟩ | ⟨s, -, -, -, rfl, -⟩ | ⟨_, _, ys, _, -, hl₁, hy, hpk', -⟩
  · exact hdet _ _ _ _ h'
  · simp [Chunk.wide] at hc
  · obtain ⟨rfl, rfl, -, -⟩ := hdet _ _ _ _ hl₁
    obtain ⟨B, hB, hfill⟩ := pickAt_filled hpk
    cases hpk' with
    | mk hb' _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [fillAddr_some (by simpa using hB)] at hb'
      cases hb'
      exact absurd hu (hfill i (by rw [hx, ← hy]; exact hi))

/-- **A load with its choices fixed**: revealing in advance what a read
revealed (`load_placed`), or writing in advance the bytes a read picked
(`loadV_picked`, `loadV_wide_picked`), leaves any result of the read the
original one (no existence is claimed). -/
theorem loadV_placed {m m₁ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {x : Val}
    (hw : MInv m) (hpos : ObjPos m) (h : m.LoadV c al p b off m₁ x) :
    ∃ m₂, PickFix m m₂ c al p b off ∧
      ∀ b' off' m₁' x', m₂.LoadV c al p b' off' m₁' x' → b' = b ∧ off' = off ∧ m₁' = m₁ ∧ x' = x := by
  rcases loadV_cases h with ⟨hl, hn⟩ | ⟨s, m₀, blk, y, rfl, hl, hb, hr, hu, rfl, rfl⟩ |
      ⟨m₀, v₀, xs, mP, hc, hl₀, hx, hpk, hl⟩
  · obtain ⟨hmore, hdet⟩ := load_placed hw hpos hl
    refine ⟨_, .inl hmore, fun b' off' m₁' x' h' => ?_⟩
    rcases loadV_cases h' with ⟨h', -⟩ | ⟨s, m₀, blk', y, rfl, hl', hb', hr', hu', rfl, rfl⟩ |
        ⟨_, _, ys, _, hc, hl₁, hy, hpk', -⟩
    · exact hdet _ _ _ _ h'
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
      obtain ⟨blk, hb, hc⟩ := hn.1 s rfl rfl
      rw [fillAddr_some hb] at hb'; cases hb'
      rcases hc with hc | hc
      · rw [hr'] at hc; cases hc
      · exact absurd hu' hc
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl₁
      cases hpk' with
      | mk hb' _ hr' hex =>
        obtain ⟨i, hi, hu⟩ := hex
        have hb₀ : ∃ blk, m.blocks b' = some blk := by
          cases h' : m.blocks b' with
          | none => rw [fillAddr_blocks, h'] at hb'; cases hb'
          | some blk => exact ⟨blk, rfl⟩
        obtain ⟨blk, hb⟩ := hb₀
        rw [fillAddr_some hb] at hb'; cases hb'
        obtain ⟨bs, rfl⟩ := load_undef_mixed hl hc hb (by rw [← hy]; exact hi) hu
        obtain ⟨blk', hb'', hc'⟩ := hn.2 hc trivial
        rw [hb] at hb''; cases hb''
        rcases hc' with hc' | hc'
        · rw [hr'] at hc'; cases hc'
        · exact absurd hu (hc' i (by rw [← hy]; exact hi))
  · have hres : m.Resolve (m.norm p) 1 al b off := by cases hl with | mk hres _ _ => exact hres
    have hal : blk.alive = true := by
      generalize m.norm p = q at hres
      cases hres with
      | blk hb' ha => rw [hb] at hb'; cases hb'; exact ha
      | amb hb' ha => rw [hb] at hb'; cases hb'; exact ha
    have hpk : PickAt m b off [y] (m.update b (setBytes blk off [.int y])) := by
      have e : fillUndef (getBytes blk off [y].length) [y] = [.int y] := by
        simp [getBytes, hu, fillUndef]
      have := PickAt.mk (xs := [y]) hb hal hr ⟨0, by simp, by simpa using hu⟩
      rwa [e] at this
    exact ⟨_, .inr ⟨m, [y], .refl, rfl, rfl, hres, hpk⟩, loadV_picked hl hb hu⟩
  · obtain ⟨hmore, hpk₂, hdet⟩ := loadV_wide_picked hw hpos hc hx hpk hl
    have hres : m.Resolve (m.norm p) c.size al b off := by cases hl₀ with | mk hres _ _ => exact hres
    have hpc : c.picks = true := by
      cases c with
      | int n s => simp only [Chunk.wide, decide_eq_true_eq] at hc; simp only [Chunk.picks, decide_eq_true_eq]; omega
      | _ => simpa [Chunk.picks] using hc
    exact ⟨_, .inr ⟨_, xs, hmore, hpc, hx.symm, revealMore_resolve hmore hres, hpk₂⟩, hdet⟩

/-- The memory a load is fixed in keeps every block's declared type and size, so
the representation flag of the access (`MemberRepr`). -/
theorem fixed_ty {m m₂ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat}
    (hfix : PickFix m m₂ c al p b off)
    (b' : BlockId) : (m.blocks b').map Frontend.MemberReprFacts.tyz = (m₂.blocks b').map Frontend.MemberReprFacts.tyz := by
  rcases hfix with hmore | ⟨_, _, hmore, -, -, -, hpick⟩
  · exact Frontend.MemberReprFacts.revealMore_ty hmore b'
  · exact (Frontend.MemberReprFacts.revealMore_ty hmore b').trans (Frontend.MemberReprFacts.pickAt_ty hpick b')

/-- `RedUB.placed` or `RedUB.picked`, from a choice `loadV_placed` fixed
for the redex's own read. -/
theorem fixed_redUB {X : Ctx} {r : RExpr} {m m₂ : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat}
    (hfix : PickFix m m₂ c al p b off)
    (hrt : ∃ t, readTarget r = some (t, p) ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (c, al))
    (hin : RedInSlice X.L.target (X.L.enums X.act.unit) r) (hno : ¬ ∃ r' m', Red X r m₂ r' m') : RedUB X r m := by
  rcases hfix with hmore | ⟨m₀, xs, hmore, hpc, hsz, hres, hpick⟩
  · exact .placed hmore hin hno
  · obtain ⟨t, hrt, hacc⟩ := hrt
    exact .picked hmore ⟨t, p, c, al, hrt, hacc, hpc, hsz, hsz ▸ hres⟩ hpick hin hno

/-! ### The combined steps -/

/-- **`CombinedLoadUB`, from `RedUB.placed` and `RedUB.picked`**: in
`fillAddr m m₁`, which fixes in advance the addresses the load revealed,
or once the byte the load picked is fixed (`fixed_redUB`), the load has
the one result `m₁`, `x`, which has no completion, so the redex has no
step. -/
theorem combinedLoadUB (X : Ctx) : CombinedLoadUB X where
  compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x} hw hpos hv hacc hk hkl hkc hnc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl, .inl ⟨hk, hkl, hkc⟩⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | compoundRead _ _ _ hd => simp [RExpr.done] at hd
      | compound _ hacc' _ hl' hc₁ ha hi hc₂ hs hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, _, _, _, _, _, hc₁, ha, hi, hc₂, hs, hwc⟩
      | fcompound _ _ _ _ _ hf => cases k <;> simp [arithIntOf, arithFltOf] at hk hf
  ptrCompound {l i sz sub ty p n f₁ f₂ m al b off m₁ x} hw hpos hv hacc hnc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | compoundRead _ _ _ hd => simp [RExpr.done] at hd
      | ptrCompound _ hacc' _ hl' ha hs hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, rfl, ha, hs, hwc⟩
  incDec {pre inc l k ct fe ty p fp m c al b off m₁ x} hw hpos hv hacc hk hkl hkc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl, .inl ⟨hk, hkl, hkc⟩⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | incDec _ hacc' hl₁ hc₁ ha hl' hi hs hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, _, _, _, _, hl₁, hc₁, ha, rfl, hi, hs, hwc⟩
      | fincDec _ _ hf => cases k <;> simp [arithIntOf, arithFltOf] at hk hf
  ptrIncDec {pre inc l sz ty p fp m al b off m₁ x} hw hpos hv hacc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | ptrIncDec _ hacc' hl' ha hs hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, rfl, ha, hs, hwc⟩
  vmPtrCompound {l i e sub ty p n sz f₁ f₂ f₃ m al b off m₁ x} hw hpos hv hacc hnc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> rfl
    · refine Red.noStep_of_imm' (by simp [RExpr.done]) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | vmPtrCompound _ hacc' _ hl' ha hs hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, rfl, ha, hs, hwc⟩
  vmPtrIncDec {pre inc l e ty p sz fp f₃ m al b off m₁ x} hw hpos hv hacc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | compoundRead hc => simp [compoundLhs] at hc
      | vmPtrIncDec _ hacc' hl' ha hs hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, rfl, ha, hs, hwc⟩
  fcompound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x} hw hpos hv hacc hs hnc hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl, .inr hs⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | compoundRead _ _ _ hd => simp [RExpr.done] at hd
      | compound _ _ _ _ _ hk' =>
        obtain ⟨-, ⟨_, _, -, -, hf⟩, -⟩ := hs
        cases k <;> simp [arithIntOf, arithFltOf] at hk' hf
      | fcompound _ hacc' hnc' hl' hc₁ hk' hfa hc₂ hst hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, _, _, _, _, hc₁, hk', hfa, hc₂, hst, hwc⟩
  fincDec {pre inc l k ct fe ty p fp m c al b off m₁ x} hw hpos hv hacc hs hl ht := by
    obtain ⟨_, hfix, hdet⟩ := loadV_placed hw hpos hl
    refine .inr (fixed_redUB hfix ⟨_, rfl, hacc⟩ ⟨fun k hk => ?_, hv, by rw [hacc]; rfl, .inr hs⟩ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; rfl
    · refine Red.noStep_of_imm (by simp [RExpr.done]) (by simp) fun r' m' hred hnp => ?_
      cases hred with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | incDec _ _ _ _ hk' =>
        obtain ⟨_, _, -, -, -, hf⟩ := hs
        cases k <;> simp [arithIntOf, arithFltOf] at hk' hf
      | fincDec _ hacc' hk' hl' hfa hst hwc =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl'
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (fixed_ty hfix _)] at hwc
        exact ht ⟨_, _, _, hk', hfa, hst, hwc⟩


/-! ### A placement after a read is one before

Volatile part (c), c-2a-iii-3-b-1: the read of a volatile
read-modify-write reveals its block's address for the event
(`Mem.Reveal`), which the store after it must find aligned. A known
reveal leaves the memory as it is; a fresh one is at an address some
placement before it gives the block (`ValidAddr`, `DeadAddr`), so each
placement after it is one before (`placement_setAddr`); the read's other
effects (exposure, a commit, a pick, `bumpAmb`) keep what placements
depend on (`PlaceEq`). -/

theorem PlaceEq.refl (m : Mem) : PlaceEq m m := ⟨fun _ => rfl, rfl⟩

theorem reveal_placement_back {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | known => exact hp
  | fresh hb _ hn hv => exact placement_setAddr hb hn hv.2.2.1 hv.2.2.2.2 hp

theorem expose_placement_back {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | @mk m₀ blk _ hr hb =>
    exact reveal_placement_back hr (((PlaceEq.refl m₀).update_left (B := { blk with exposed := true }) hb rfl).placement hp)

theorem ptrToInt_placement_back {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt m q m' v) {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | blk _ _ he => exact expose_placement_back he hp
  | addr => exact hp
  | amb he => exact expose_placement_back he hp

theorem revealPtr_placement_back {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | blk hr => exact reveal_placement_back hr hp
  | addr => exact hp
  | amb hr => exact reveal_placement_back hr hp

theorem revealDead_placement_back {m m' : Mem} {q : Ptr} (h : RevealDead m q m') {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | fresh hb _ hn hd => exact placement_setAddr hb hn hd.2.2.1 hd.2.2.2 hp
  | _ => exact hp

theorem exposeFrags_placement_back {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  induction h with
  | nil => exact hp
  | fragLive _ hq _ ih => exact ptrToInt_placement_back hq (ih hp)
  | fragDead _ hd _ ih => exact revealDead_placement_back hd (ih hp)
  | other _ _ ih => exact ih hp

theorem revealFrags_placement_back {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') {pl : BlockId → Nat}
    (hp : Placement m' pl) : Placement m pl := by
  induction h with
  | nil => exact hp
  | fragLive _ hq _ ih => exact revealPtr_placement_back hq (ih hp)
  | fragDead _ hd _ ih => exact revealDead_placement_back hd (ih hp)
  | other _ _ ih => exact ih hp

theorem decode_placement_back {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v)
    {pl : BlockId → Nat} (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | ptrWhole => exact hp
  | ptrInts _ hr _ _ => exact revealFrags_placement_back hr hp
  | int he _ => exact exposeFrags_placement_back he hp
  | bool he _ _ => exact exposeFrags_placement_back he hp
  | flt he _ => exact exposeFrags_placement_back he hp
  | cplx he _ => exact exposeFrags_placement_back he hp
  | indet _ _ he _ => exact exposeFrags_placement_back he hp
  | ptrIndet _ hr _ => exact revealFrags_placement_back hr hp
  | fnWhole => exact hp
  | fnInts _ hr _ _ => exact revealFrags_placement_back hr hp
  | fnIndet _ hr _ => exact revealFrags_placement_back hr hp

theorem placeEq_commit (m : Mem) (p : Ptr) (s : Bool) : PlaceEq (m.commit p s) m := by
  refine ⟨fun b => by rw [commit_blocks], ?_⟩
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

theorem load_placement_back {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (h : m.Load c al p b off m' v) {pl : BlockId → Nat} (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | mk _ _ hd => exact (placeEq_commit m p true).placement (decode_placement_back hd hp)

theorem pickAt_placeEq {m m' : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs m') : PlaceEq m' m := by
  cases h with
  | @mk blk hb => exact (PlaceEq.refl m).update_left (B := setBytes blk off (fillUndef (getBytes blk off xs.length) xs)) hb rfl

/-- **A placement after a read is one before.** -/
theorem loadV_placement_back {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (h : m.LoadV c al p b off m' v) {pl : BlockId → Nat} (hp : Placement m' pl) : Placement m pl := by
  cases h with
  | char h =>
    cases h with
    | load hl => exact load_placement_back hl hp
    | regLike hl => exact load_placement_back hl hp
    | undef hl => exact load_placement_back hl hp
    | @pick blk _ x hl hb _ hu =>
      obtain ⟨rfl, hb₀⟩ := Mem.pick_mem hl hb hu
      exact load_placement_back hl
        (((PlaceEq.refl _).update_left (B := setBytes blk off [.int x]) hb₀ rfl).placement hp)
  | wide _ _ _ hpk hl => exact (pickAt_placeEq hpk).placement (load_placement_back hl hp)
  | other _ hl _ => exact load_placement_back hl hp

end VerifiedCC.Proof.CStep
