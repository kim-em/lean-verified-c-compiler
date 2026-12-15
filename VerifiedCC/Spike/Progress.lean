/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Ops

/-!
# Source progress: no unexpected stuck states

Refinement (`Sem.Refines`) lets a target behaviour `.stuck tr` be matched by
an equal source behaviour, so it only rules out unexpected target stuck
states if the source has none (PLAN.md, *Requirements on the lifting*: rule
out unexpected stuck states). This file proves that the spike source
semantics never gets stuck: from a well-formed initial memory, every
reachable state is final, undefined behaviour, an environment contract
violation, or has a step (`no_stuck`). A state where the environment has
control always has a step: the environment may always break its contract
(`Step.envBad`), and an external call can always return.

The invariant (`SInv`) is that the memory is well formed (`Mem.WF`: blocks
are below `next`, live blocks have not died, and some placement is
consistent) and that the blocks the current activation and the suspended
ones will free on leaving their scopes are distinct and alive
(`ScopesOK`). Every memory operation keeps the memory well formed
(`Mem.Pres`), and with it the source's choices always exist: an
integer-to-pointer cast has a result (`Mem.intToPtr_exists`), and so has
the sharing closure taken when control passes to the environment
(`Mem.exposeClosure_exists`).

`Mem.ptrTruth_ptrEq` checks that the truth value of a pointer used as a
condition (`Mem.ptrTruth`) is what `==` against the null pointer gives.
-/

namespace VerifiedCC.Spike

open VerifiedCC.Sem
open Bridge (update_self update_ne update_blocks)

namespace Mem

/-! ### Well-formed memory -/

/-- A well-formed memory: every block is below `next`, live blocks have not
died, live blocks are not empty, and some placement is consistent
(`Consistent`).

Live blocks have a positive size (`pos`, twenty-first review): a scope
allocates only a positive size (`Step.scope`; a zero-size object is
undefined, `MemOpUndefined`) and the initial memory holds only the
globals, each of positive size (`InitRel.positive`). With it, two exposed
live blocks containing an address are the one ending there and the one
starting there, so an integer-to-pointer cast has at most two candidates
(`intToPtr_exists`, `Mem.IntToPtr`). -/
structure WF (m : Mem) : Prop where
  bounded : ∀ b, m.next ≤ b → m.blocks b = none
  died : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none
  pos : ∀ b blk, m.blocks b = some blk → blk.alive = true → 0 < blk.size
  consistent : ∃ pl, Consistent m pl

theorem WF.lt_next {m : Mem} (hw : m.WF) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    b < m.next :=
  Nat.lt_of_not_le fun h => by rw [hw.bounded b h] at hb; cases hb

/-- Lifetimes overlap less once a block that was alive has died. -/
theorem overlap_mono {a a' c c' : Block} (h₁ : a.born = a'.born) (h₂ : c.died = c'.died ∨ c'.died = none) :
    lifetimesOverlap a c → lifetimesOverlap a' c' := by
  rcases h₂ with h₂ | h₂
  · unfold lifetimesOverlap; rw [h₁, h₂]; exact id
  · intro; unfold lifetimesOverlap; rw [h₂]; trivial

/-- A placement stays consistent when the blocks keep their sizes and
births, die only if they were alive, the revealed addresses agree with it,
and so do the recorded comparisons. -/
theorem consistent_of {m m' : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hback : ∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧
      blk'.born = blk.born ∧ (blk'.died = blk.died ∨ blk.died = none))
    (haddr : ∀ b blk', m'.blocks b = some blk' → ∀ a, blk'.addr = some a → pl b = a)
    (hcons : ∀ c ∈ m'.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) : Consistent m' pl := by
  refine ⟨fun b blk' hb => ?_, fun b b' blk₁ blk₂ hne hb hb' ho ho' => ?_, hcons⟩
  · obtain ⟨blk, hb₀, hs, -, -⟩ := hback b blk' hb
    obtain ⟨h1, h2, h3, -⟩ := hc.1 b blk hb₀
    exact ⟨h1, h2, hs ▸ h3, haddr b blk' hb⟩
  · obtain ⟨x, hx, hs, hborn, hdied⟩ := hback b _ hb
    obtain ⟨y, hy, hs', hborn', hdied'⟩ := hback b' _ hb'
    rw [hs, hs']
    exact hc.2.1 b b' x y hne hx hy (overlap_mono hborn hdied' ho) (overlap_mono hborn' hdied ho')

/-- `m'` has the blocks of `m` with the same sizes, liveness, lifetimes and
addresses: only contents, flags and the ambiguity choices may differ. -/
structure Shape (m m' : Mem) : Prop where
  next : m'.next = m.next
  none_iff : ∀ b, m'.blocks b = none ↔ m.blocks b = none
  back : ∀ b blk', m'.blocks b = some blk' → ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧
    blk'.alive = blk.alive ∧ blk'.born = blk.born ∧ blk'.died = blk.died ∧ blk'.addr = blk.addr

theorem Shape.of_blocks {m m' : Mem} (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) : Shape m m' :=
  ⟨hn, fun b => by rw [hb], fun b blk h => ⟨blk, by rw [← hb]; exact h, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem Shape.update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (h : blk'.size = blk.size ∧ blk'.alive = blk.alive ∧ blk'.born = blk.born ∧ blk'.died = blk.died ∧
      blk'.addr = blk.addr) : Shape m (m.update b blk') where
  next := rfl
  none_iff b' := by
    by_cases hbb : b' = b
    · subst hbb; simp [hb]
    · simp [hbb]
  back b' x hx := by
    by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, h⟩
    · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, rfl, rfl⟩

theorem Shape.alive {m m' : Mem} (h : Shape m m') (b : BlockId) : m'.isAlive b ↔ m.isAlive b := by
  constructor
  · rintro ⟨blk', h', ha⟩
    obtain ⟨blk, hb, -, hal, -⟩ := h.back b blk' h'
    exact ⟨blk, hb, by rw [← hal]; exact ha⟩
  · rintro ⟨blk, hb, ha⟩
    cases h' : m'.blocks b with
    | none => rw [(h.none_iff b).1 h'] at hb; cases hb
    | some blk' =>
      obtain ⟨blk₀, hb₀, -, hal, -⟩ := h.back b blk' h'
      rw [hb] at hb₀; cases hb₀
      exact ⟨blk', h', by rw [hal]; exact ha⟩

theorem Shape.wf {m m' : Mem} (h : Shape m m') (hw : m.WF) (hc : ∃ pl, Consistent m' pl) : m'.WF where
  bounded b hb := (h.none_iff b).2 (hw.bounded b (h.next ▸ hb))
  died b blk' hb ha := by
    obtain ⟨blk, hb₀, -, hal, -, hd, -⟩ := h.back b blk' hb
    rw [hd]; exact hw.died b blk hb₀ (hal ▸ ha)
  pos b blk' hb ha := by
    obtain ⟨blk, hb₀, hs, hal, -⟩ := h.back b blk' hb
    rw [hs]; exact hw.pos b blk hb₀ (hal ▸ ha)
  consistent := hc

theorem Shape.consistent {m m' : Mem} (h : Shape m m') {pl : BlockId → Nat} (hc : Consistent m pl)
    (hcons : ∀ c ∈ m'.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) : Consistent m' pl :=
  consistent_of hc (fun b blk' hb => by
      obtain ⟨blk, hb₀, h1, -, h3, h4, -⟩ := h.back b blk' hb; exact ⟨blk, hb₀, h1, h3, .inl h4⟩)
    (fun b blk' hb a ha => by
      obtain ⟨blk, hb₀, -, -, -, -, h5⟩ := h.back b blk' hb
      exact (hc.1 b blk hb₀).2.2.2 a (h5 ▸ ha))
    hcons

/-- `m'` is well formed if `m` is, and has the same live blocks. -/
def Pres (m m' : Mem) : Prop := m.WF → m'.WF ∧ ∀ b, m'.isAlive b ↔ m.isAlive b

theorem Pres.refl (m : Mem) : Pres m m := fun hw => ⟨hw, fun _ => Iff.rfl⟩

theorem Pres.trans {m m' m'' : Mem} (h₁ : Pres m m') (h₂ : Pres m' m'') : Pres m m'' := fun hw =>
  have a := h₁ hw
  have b := h₂ a.1
  ⟨b.1, fun x => (b.2 x).trans (a.2 x)⟩

theorem Shape.pres {m m' : Mem} (h : Shape m m') (hcons : m'.constraints = m.constraints) : Pres m m' :=
  fun hw => ⟨h.wf hw (hw.consistent.elim fun pl hc => ⟨pl, h.consistent hc (by rw [hcons]; exact hc.2.2)⟩),
    h.alive⟩

theorem commit_pres (m : Mem) (p : Ptr) (s : Bool) : Pres m (m.commit p s) := by
  unfold Mem.commit
  split
  · split
    · exact Shape.pres (Shape.of_blocks rfl rfl) rfl
    · exact Pres.refl m
  · exact Pres.refl m

theorem commitAdd_pres (m : Mem) (p : Ptr) (k : Int) : Pres m (m.commitAdd p k) := by
  unfold Mem.commitAdd
  split
  · exact Pres.refl m
  · exact commit_pres m p _

theorem bumpAmb_pres (m : Mem) : Pres m m.bumpAmb := Shape.pres (Shape.of_blocks rfl rfl) rfl

/-- Revealing an address keeps the memory well formed: it is the block's
address in a consistent placement, which stays consistent. -/
theorem reveal_pres {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : Pres m m' := by
  have halive := (Bridge.reveal_grow h).isAlive_iff
  cases h with
  | known => exact Pres.refl m
  | @fresh blk _ hb hal hna hv =>
    intro hw
    obtain ⟨-, -, -, -, pl, hc, hpl⟩ := hv
    refine ⟨⟨fun b' hb' => ?_, fun b' x hx hxa => ?_, fun b' x hx hxa => ?_, pl, consistent_of hc (fun b' x hx => ?_)
      (fun b' x hx a' ha' => ?_) hc.2.2⟩, halive⟩
    · have hne : b' ≠ b := fun e => by subst e; rw [hw.bounded b' hb'] at hb; cases hb
      rw [update_ne _ _ hne]; exact hw.bounded b' hb'
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; exact hw.died b' blk hb hxa
      · rw [update_ne _ _ hbb] at hx; exact hw.died b' x hx hxa
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; exact hw.pos b' blk hb hxa
      · rw [update_ne _ _ hbb] at hx; exact hw.pos b' x hx hxa
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; exact ⟨blk, hb, rfl, rfl, .inl rfl⟩
      · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, .inl rfl⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at hx; cases hx; cases ha'; exact hpl
      · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks := by
  unfold Mem.commit; split
  · split <;> rfl
  · rfl

theorem expose_pres {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : Pres m m' := by
  cases h with
  | mk hr hb =>
    exact (reveal_pres hr).trans (Shape.pres (Shape.update hb (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)) rfl)

theorem share_pres {m m' : Mem} {b : BlockId} {a : Nat} (h : Share m b m' a) : Pres m m' := by
  cases h with
  | mk hr hb =>
    exact (reveal_pres hr).trans (Shape.pres (Shape.update hb (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)) rfl)

theorem ptrToInt_pres {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : PtrToInt m p m' v) : Pres m m' := by
  cases h with
  | blk _ _ he => exact expose_pres he
  | addr => exact Pres.refl m
  | amb he => exact expose_pres he

theorem exposeFrags_pres {m m' : Mem} {bs : List AByte} (h : ExposeFrags m bs m') : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | fragLive _ hp _ ih => exact (ptrToInt_pres hp).trans ih
  | fragDead _ _ ih => exact ih
  | other _ _ ih => exact ih

theorem revealPtr_pres {m m' : Mem} {p : Ptr} (h : RevealPtr m p m') : Pres m m' := by
  cases h with
  | blk hr => exact reveal_pres hr
  | addr => exact Pres.refl m
  | amb hr => exact reveal_pres hr

theorem revealFrags_pres {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | fragLive _ hp _ ih => exact (revealPtr_pres hp).trans ih
  | fragDead _ _ ih => exact ih
  | other _ _ ih => exact ih

theorem exposeClosure_pres {roots : List Val} {m m' : Mem} (h : ExposeClosure roots m m') : Pres m m' := by
  induction h with
  | done => exact Pres.refl _
  | step hs _ ih => cases hs with | mk _ _ _ hsh => exact (share_pres hsh).trans ih

theorem decode_pres {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Decode m c bs m' v) :
    Pres m m' := by
  cases h with
  | ptrWhole => exact Pres.refl m
  | ptrInts _ he _ _ => exact (revealFrags_pres he).trans (bumpAmb_pres _)
  | int _ he _ => exact exposeFrags_pres he
  | indet _ he _ => exact exposeFrags_pres he
  | ptrIndet _ he _ => exact revealFrags_pres he

theorem load_pres {m m' : Mem} {c : Chunk} {p : Ptr} {v : Val} (h : Load m c p m' v) : Pres m m' := by
  cases h with
  | mk _ _ hd => exact (commit_pres m p true).trans (decode_pres hd)

theorem store_pres {m m' : Mem} {c : Chunk} {p : Ptr} {v : Val} (h : Store m c p v m') : Pres m m' := by
  cases h with
  | @mk b off blk bs _ hb _ =>
    exact (commit_pres m p true).trans (Shape.pres (Shape.update (blk := blk) (blk' := setBytes blk off bs)
      (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl)

theorem readOK_pres {m m' : Mem} {a : Nat} {v : BitVec 8} (h : ReadOK m a v m') : Pres m m' := by
  obtain ⟨_, _, _, _, -, he, -, hc⟩ := h
  exact (exposeFrags_pres he).trans (exposeClosure_pres hc)

theorem envAccesses_pres {m m' : Mem} {acc : List Access} (h : EnvAccesses m acc m') : Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | read hr _ ih => exact (readOK_pres hr).trans ih
  | write hs _ ih =>
    exact (Shape.pres (Shape.update hs.1 (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)) rfl).trans ih

theorem locOf_of_ptrAddr {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) {p : Ptr} {a : Nat}
    (h : m.ptrAddr p = some a) : locOf pl p = a := by
  cases p with
  | blk b off =>
    simp only [ptrAddr] at h
    split at h
    · rename_i blk hb
      split at h
      · cases ha : blk.addr with
        | none => rw [ha] at h; cases h
        | some a' =>
          rw [ha] at h; cases h
          simp only [locOf]; rw [(hc.1 b blk hb).2.2.2 a' ha]
      · cases h
    · cases h
  | addr a' => simp only [ptrAddr, Option.some.injEq] at h; exact h
  | amb b₁ b₂ i =>
    simp only [ptrAddr] at h
    split at h
    · rename_i blk hb
      split at h
      · exact (hc.1 b₂ blk hb).2.2.2 a h
      · cases h
    · cases h

/-- Every comparison outcome is that of some consistent placement. -/
theorem ptrEq_place {m : Mem} (hw : m.WF) {p q : Ptr} {r : Bool} (h : PtrEq m p q r) :
    ∃ pl, Consistent m pl ∧ decide (locOf pl p = locOf pl q) = r := by
  obtain ⟨pl, hc⟩ := hw.consistent
  cases h with
  | @sameBlock b o₁ o₂ _ =>
    refine ⟨pl, hc, ?_⟩
    simp only [locOf, Nat.add_left_cancel_iff]
    by_cases h : o₁ = o₂ <;> simp [h]
  | @known _ _ a₁ a₂ _ _ _ h₁ h₂ =>
    refine ⟨pl, hc, ?_⟩
    rw [locOf_of_ptrAddr hc h₁, locOf_of_ptrAddr hc h₂]
    by_cases h : a₁ = a₂ <;> simp [h]
  | unknownNe _ _ _ _ hna =>
    refine ⟨pl, hc, ?_⟩
    cases hd : decide (locOf pl p = locOf pl q)
    · rfl
    · exact absurd ⟨pl, hc, hd⟩ hna
  | unknownMay _ _ _ _ _ hpw => exact hpw

theorem observe_pres {m : Mem} {p q : Ptr} {r : Bool} (h : PtrEq m p q r) : Pres m (m.observe p q r) := by
  intro hw
  have hS : Shape m (m.observe p q r) := Shape.of_blocks rfl rfl
  obtain ⟨pl, hc, hd⟩ := ptrEq_place hw h
  refine ⟨hS.wf hw ⟨pl, hS.consistent hc fun c hc' => ?_⟩, hS.alive⟩
  rcases List.mem_cons.1 hc' with rfl | hc'
  · exact hd
  · exact hc.2.2 c hc'

theorem alloc_pres {m : Mem} {n : Nat} (hw : m.WF) (hn : 0 < n) (hc : ∃ pl, Consistent (m.alloc n).1 pl) :
    (m.alloc n).1.WF ∧ (∀ b, m.isAlive b → (m.alloc n).1.isAlive b) ∧ (m.alloc n).1.isAlive m.next := by
  refine ⟨⟨fun b hb => ?_, fun b blk hb hal => ?_, fun b blk hb hal => ?_, hc⟩, fun b ⟨blk, hb, hal⟩ => ?_, ?_⟩
  · have hb' : m.next + 1 ≤ b := hb
    simp only [Bridge.alloc_blocks, Nat.ne_of_gt (Nat.lt_of_succ_le hb'), ↓reduceIte]
    exact hw.bounded b (Nat.le_of_succ_le hb')
  · rw [Bridge.alloc_blocks] at hb
    split at hb
    · cases hb; rfl
    · exact hw.died b blk hb hal
  · rw [Bridge.alloc_blocks] at hb
    split at hb
    · cases hb; exact hn
    · exact hw.pos b blk hb hal
  · refine ⟨blk, ?_, hal⟩
    simp only [Bridge.alloc_blocks, Nat.ne_of_lt (hw.lt_next hb), ↓reduceIte]; exact hb
  · exact ⟨Bridge.newBlock m n, by simp only [Bridge.alloc_blocks, ↓reduceIte], rfl⟩

theorem free_pres {m : Mem} (hw : m.WF) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) :
    (m.free b blk).WF ∧ ∀ b', b' ≠ b → ((m.free b blk).isAlive b' ↔ m.isAlive b') := by
  have hd := hw.died b blk hb hal
  obtain ⟨pl, hc⟩ := hw.consistent
  refine ⟨⟨fun b' hb' => ?_, fun b' x hx hxa => ?_, fun b' x hx hxa => ?_, pl, consistent_of hc (fun b' x hx => ?_)
    (fun b' x hx a ha => ?_) hc.2.2⟩, fun b' hne => ?_⟩
  · have hb'' : m.next ≤ b' := hb'
    have hne : b' ≠ b := fun e => by subst e; exact absurd (hw.lt_next hb) (Nat.not_lt.2 hb'')
    simp only [Bridge.free_blocks, hne, ↓reduceIte]
    exact hw.bounded b' hb''
  · rw [Bridge.free_blocks] at hx
    split at hx
    · cases hx; cases hxa
    · exact hw.died b' x hx hxa
  · rw [Bridge.free_blocks] at hx
    split at hx
    · cases hx; cases hxa
    · exact hw.pos b' x hx hxa
  · rw [Bridge.free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact ⟨blk, hb, rfl, rfl, .inr hd⟩
    · exact ⟨x, hx, rfl, rfl, .inl rfl⟩
  · rw [Bridge.free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact (hc.1 b' blk hb).2.2.2 a ha
    · exact (hc.1 b' x hx).2.2.2 a ha
  · simp only [isAlive, Bridge.free_blocks, hne, ↓reduceIte]

/-- An integer-to-pointer cast always has a result: two live blocks are
disjoint in a consistent placement, so an address is in at most two
exposed live blocks (one past the end included), the end of one and the
start of the other. -/
theorem intToPtr_exists {m : Mem} (hw : m.WF) (v : BitVec 64) : ∃ p, IntToPtr m v p := by
  obtain ⟨pl, hc⟩ := hw.consistent
  by_cases h0 : ∃ b blk a, Cand m v.toNat b blk a
  · obtain ⟨b, blk, a, hcd⟩ := h0
    by_cases h1 : ∀ b' blk' a', Cand m v.toNat b' blk' a' → b' = b
    · exact ⟨_, .one hcd h1⟩
    · have : ∃ b' blk' a', Cand m v.toNat b' blk' a' ∧ b' ≠ b := by
        apply Classical.byContradiction; intro hne
        exact h1 fun b' blk' a' hc' => Classical.byContradiction fun hb => hne ⟨b', blk', a', hc', hb⟩
      obtain ⟨b', blk', a', hcd', hne⟩ := this
      obtain ⟨hb, hal, -, ha, h1, h2⟩ := id hcd
      obtain ⟨hb', hal', -, ha', h1', h2'⟩ := id hcd'
      have e := (hc.1 b blk hb).2.2.2 a ha
      have e' := (hc.1 b' blk' hb').2.2.2 a' ha'
      have hd := hw.died b blk hb hal
      have hd' := hw.died b' blk' hb' hal'
      have := hc.2.1 b b' blk blk' (Ne.symm hne) hb hb' (by simp [lifetimesOverlap, hd'])
        (by simp [lifetimesOverlap, hd])
      rw [e, e'] at this
      rcases this with h | h
      · exact ⟨_, .two (Ne.symm hne) hcd hcd' (by omega) (by omega)⟩
      · exact ⟨_, .two hne hcd' hcd (by omega) (by omega)⟩
  · exact ⟨_, .none fun b blk a hc => h0 ⟨b, blk, a, hc⟩⟩

theorem reveal_blocks_ne {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) {x : BlockId} (hx : x ≠ b) :
    m'.blocks x = m.blocks x := by
  cases h with
  | known => rfl
  | fresh => exact update_ne _ _ hx

/-- A live unshared block can be shared, and that decreases the number of
unshared blocks. -/
theorem share_exists {m : Mem} (hw : m.WF) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) (he : blk.shared = false) :
    ∃ m₂ a, Share m b m₂ a ∧ Bridge.unexposed m₂ < Bridge.unexposed m := by
  obtain ⟨pl, hc⟩ := hw.consistent
  obtain ⟨m₁, a, hR⟩ := reveal_of_consistent hc hb hal (hw.died b blk hb hal)
  have : ∃ blk₁, m₁.blocks b = some blk₁ ∧ blk₁.shared = false := by
    cases hR with
    | known => exact ⟨blk, hb, he⟩
    | fresh hb' => rw [hb] at hb'; cases hb'; exact ⟨_, update_self _ _ _, he⟩
  obtain ⟨blk₁, hb₁, he₁⟩ := this
  have hn₁ : m₁.next = m.next := (Bridge.reveal_grow hR).next
  refine ⟨_, a, .mk hR hb₁, ?_⟩
  unfold Bridge.unexposed
  simp only [Bridge.update_next, hn₁]
  refine Bridge.filter_length_lt _ _ _ (fun x _ hx => ?_) b (List.mem_range.2 (hw.lt_next hb))
    (by simp [hb, he]) (by simp)
  by_cases hxb : x = b
  · subst hxb; simp at hx
  · rw [update_ne _ _ hxb, reveal_blocks_ne hR hxb] at hx; exact hx

/-- The sharing closure always exists: each step shares one more of the
finitely many blocks. -/
theorem exposeClosure_exists (roots : List Val) {m : Mem} (hw : m.WF) : ∃ m', ExposeClosure roots m m' := by
  by_cases hall : ∀ b blk, Reachable m roots b → m.blocks b = some blk → blk.shared = true
  · exact ⟨m, .done hall⟩
  · have : ∃ b blk, Reachable m roots b ∧ m.blocks b = some blk ∧ blk.shared = false := by
      apply Classical.byContradiction; intro hne
      apply hall; intro b blk hr hb
      cases he : blk.shared
      · exact absurd ⟨b, blk, hr, hb, he⟩ hne
      · rfl
    obtain ⟨b, blk, hr, hb, he⟩ := this
    obtain ⟨blk₀, hb₀, hal⟩ := hr.1
    rw [hb] at hb₀; cases hb₀
    obtain ⟨m₂, a, hS, hlt⟩ := share_exists hw hb hal he
    obtain ⟨m', hc⟩ := exposeClosure_exists roots (share_pres hS hw).1
    exact ⟨m', .step (.mk hr hb he hS) hc⟩
termination_by Bridge.unexposed m

theorem toAbi_pres {m m' : Mem} {vs : List Val} {is : List (BitVec 64)} (h : ToAbi m vs m' is) :
    Pres m m' := by
  induction h with
  | nil => exact Pres.refl _
  | int _ ih => exact ih
  | ptr hp _ ih => exact (ptrToInt_pres hp).trans ih

/-! ### Pointer truth agrees with comparison against null -/

theorem aliveB_iff {m : Mem} {b : BlockId} : m.aliveB b = true ↔ m.isAlive b := by
  unfold aliveB isAlive
  cases m.blocks b <;> simp

/-- The truth value of a pointer (`ptrTruth`, used by conditions) is the
negation of the outcome of comparing it with the null pointer (`PtrEq`
against `.addr 0`), in a memory with a consistent placement: the two are
defined for the same pointers (live ones, and those with empty
provenance), and a pointer with provenance is never equal to null. -/
theorem ptrTruth_ptrEq {m : Mem} (hw : ∃ pl, Consistent m pl) (p : Ptr) (r : Bool) :
    PtrEq m p (.addr 0) r ↔ m.ptrTruth p = some (!r) := by
  obtain ⟨pl, hc⟩ := hw
  -- Placed blocks are at nonzero addresses.
  have hpos : ∀ b blk, m.blocks b = some blk → 0 < pl b := fun b blk hb => (hc.1 b blk hb).2.1
  have hlive : ∀ b, m.isAlive b → ∃ blk, m.blocks b = some blk ∧ blk.alive = true := fun b h => h
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  constructor
  · intro h
    cases h with
    | @known _ _ a₁ a₂ hp _ _ h₁ h₂ =>
      simp only [ptrAddr, Option.some.injEq] at h₂
      subst h₂
      cases p with
      | addr a =>
        simp only [ptrAddr, Option.some.injEq] at h₁
        subst h₁
        simp only [ptrTruth, Option.some.injEq]
        by_cases ha : a = 0
        · subst ha; rfl
        · have : a.toNat ≠ 0 := fun h => ha (BitVec.eq_of_toNat_eq (by simpa using h))
          rw [h0, show (a != 0) = true by simpa using ha, show (a.toNat == 0) = false by simpa using this]
          rfl
      | blk b off =>
        obtain ⟨blk, hb, -⟩ := hlive b hp
        have := locOf_of_ptrAddr hc h₁
        simp only [locOf] at this
        have := hpos b blk hb
        simp only [ptrTruth, aliveB_iff.2 hp, ↓reduceIte, Option.some.injEq]
        have : a₁ ≠ 0 := by omega
        simp [this]
      | amb b₁ b₂ i =>
        obtain ⟨blk, hb, -⟩ := hlive b₂ hp
        have := locOf_of_ptrAddr hc h₁
        simp only [locOf] at this
        have := hpos b₂ blk hb
        simp only [ptrTruth, aliveB_iff.2 hp, ↓reduceIte, Option.some.injEq]
        have : a₁ ≠ 0 := by omega
        simp [this]
    | unknownNe hp _ _ hn _ =>
      cases p with
      | addr a => simp [ptrAddr] at hn
      | blk b off => simp [ptrTruth, aliveB_iff.2 hp]
      | amb b₁ b₂ i => simp [ptrTruth, aliveB_iff.2 hp]
    | unknownMay hp _ _ hn hma _ =>
      exfalso
      obtain ⟨pl', hc', he⟩ := hma
      have he' := of_decide_eq_true he
      cases p with
      | addr a => simp [ptrAddr] at hn
      | blk b off =>
        obtain ⟨blk, hb, -⟩ := hlive b hp
        have := (hc'.1 b blk hb).2.1
        simp only [locOf, h0] at he'
        omega
      | amb b₁ b₂ i =>
        obtain ⟨blk, hb, -⟩ := hlive b₂ hp
        have := (hc'.1 b₂ blk hb).2.1
        simp only [locOf, h0] at he'
        omega
  · intro h
    have hnull : ptrAddr m (.addr 0) = some 0 := rfl
    -- A live pointer with provenance compares unequal to null.
    have hne : ∀ q, LivePtr m q → (∀ a, q ≠ .addr a) → (∀ pl', Consistent m pl' → 0 < locOf pl' q) →
        PtrEq m q (.addr 0) false := by
      intro q hq hqa hloc
      have hnb : ∀ b o₁ o₂, ¬ (q = .blk b o₁ ∧ Ptr.addr 0 = .blk b o₂) := fun _ _ _ h => nomatch h.2
      cases ha : ptrAddr m q with
      | some a =>
        have := locOf_of_ptrAddr hc ha
        have hpos' := hloc pl hc
        have e := @PtrEq.known m q (.addr 0) a 0 hq trivial hnb ha hnull
        rwa [show (a == 0) = false by simp; omega] at e
      | none =>
        refine PtrEq.unknownNe hq trivial hnb (.inl ha) ?_
        rintro ⟨pl', hc', he⟩
        have := hloc pl' hc'
        have he' := of_decide_eq_true he
        rw [show locOf pl' (.addr 0) = 0 from rfl] at he'
        omega
    cases p with
    | addr a =>
      simp only [ptrTruth, Option.some.injEq] at h
      have e := @PtrEq.known m (.addr a) (.addr 0) a.toNat 0 trivial trivial
        (fun _ _ _ h => nomatch h.1) rfl hnull
      have hr : (a.toNat == 0) = r := by
        by_cases ha : a = 0
        · subst ha; cases r <;> simp_all
        · have : a.toNat ≠ 0 := fun h => ha (BitVec.eq_of_toNat_eq (by simpa using h))
          cases r <;> simp_all
      rwa [hr] at e
    | blk b off =>
      simp only [ptrTruth] at h
      split at h
      · rename_i hal
        cases r <;> simp at h
        exact hne _ (aliveB_iff.1 hal) (fun _ h => nomatch h) fun pl' hc' => by
          obtain ⟨blk, hb, -⟩ := hlive b (aliveB_iff.1 hal)
          have := (hc'.1 b blk hb).2.1
          simp only [locOf]; omega
      · cases h
    | amb b₁ b₂ i =>
      simp only [ptrTruth] at h
      split at h
      · rename_i hal
        cases r <;> simp at h
        exact hne _ (aliveB_iff.1 hal) (fun _ h => nomatch h) fun pl' hc' => by
          obtain ⟨blk, hb, -⟩ := hlive b₂ (aliveB_iff.1 hal)
          have := (hc'.1 b₂ blk hb).2.1
          simp only [locOf]; omega
      · cases h

end Mem

/-! ### The invariant -/

/-- The blocks a suspended activation frees when it returns. -/
def Frame.scopes : Frame → List BlockId
  | .internal _ k _ | .pending _ k _ => k.scopes

/-- The blocks the suspended activations free when they return. -/
def stkScopes (stk : List Frame) : List BlockId := stk.flatMap Frame.scopes

/-- The blocks of scopes not yet left are distinct and alive. -/
def ScopesOK (m : Mem) (L : List BlockId) : Prop := L.Nodup ∧ ∀ b ∈ L, m.isAlive b

/-- The progress invariant: the memory is well formed, and the scopes of
the current activation and of the suspended ones hold distinct live
blocks; and where the environment has control, the unit is not inside an
internal call (so the environment may call in, or break its contract
doing so: `EnvViolation` asks for this since the twenty-fourth review). -/
def SInv : State → Prop
  | .run _ k _ stk m => m.WF ∧ ScopesOK m (k.scopes ++ stkScopes stk)
  | .ret _ stk m => m.WF ∧ ScopesOK m (stkScopes stk)
  | .wait stk m => m.WF ∧ ScopesOK m (stkScopes stk) ∧ ∀ x k env stk', stk ≠ .internal x k env :: stk'
  | .wrong | .envWrong => True

theorem pres_inv {m m' : Mem} (h : Mem.Pres m m') {L : List BlockId} (hs : m.WF ∧ ScopesOK m L) :
    m'.WF ∧ ScopesOK m' L :=
  have h' := h hs.1
  ⟨h'.1, hs.2.1, fun b hb => (h'.2 b).2 (hs.2.2 b hb)⟩

/-- Leaving scopes frees distinct live blocks: the memory stays well formed
and the other scopes' blocks stay alive. -/
theorem freeAll_pres : ∀ (L R : List BlockId) {m : Mem}, m.WF → ScopesOK m (L ++ R) →
    (freeAll m L).WF ∧ ScopesOK (freeAll m L) R
  | [], _, _, hw, h => ⟨hw, h⟩
  | b :: L, R, m, hw, ⟨hnd, hal⟩ => by
    obtain ⟨blk, hb, ha⟩ := hal b (List.mem_cons_self ..)
    have hf : freeAll m (b :: L) = freeAll (m.free b blk) L := by simp [freeAll, hb]
    rw [hf]
    obtain ⟨hw', hal'⟩ := Mem.free_pres hw hb ha
    have hnd' := List.nodup_cons.1 hnd
    exact freeAll_pres L R hw' ⟨hnd'.2, fun x hx =>
      (hal' x (fun e => hnd'.1 (e ▸ hx))).2 (hal x (List.mem_cons_of_mem _ hx))⟩

section Semantics

variable {fm : FloatModel} {P : Prog} {genv : String → Option BlockId}

/-- Every step keeps the invariant. -/
theorem SInv.step {s : State} {l : Option Event} {s' : State} (h : Step fm P genv s l s') (hs : SInv s) :
    SInv s' := by
  cases h with
  | skipEnd =>
    obtain ⟨hw, hsc⟩ := hs
    exact freeAll_pres [_] _ hw hsc
  | load _ hL => exact pres_inv (Mem.load_pres hL) hs
  | store _ _ hS => exact pres_inv (Mem.store_pres hS) hs
  | ptrAdd => exact pres_inv (Mem.commitAdd_pres _ _ _) hs
  | ptrToInt _ _ hp => exact pres_inv (Mem.ptrToInt_pres hp) hs
  | intToPtr => exact pres_inv (Mem.bumpAmb_pres _) hs
  | ptrEq _ _ he => exact pres_inv (Mem.observe_pres he) hs
  | @scope x n body k env stk m hn hpl =>
    obtain ⟨hw, hnd, hal⟩ := hs
    obtain ⟨hw', hold, hnew⟩ := Mem.alloc_pres hw hn hpl
    refine ⟨hw', List.nodup_cons.2 ⟨fun hm => ?_, hnd⟩, fun b hb => ?_⟩
    · obtain ⟨blk, hb, -⟩ := hal _ hm
      exact Nat.lt_irrefl _ (hw.lt_next hb)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact hnew
      · exact hold b (hal b hb)
  | ret =>
    obtain ⟨hw, hsc⟩ := hs
    exact freeAll_pres _ _ hw hsc
  | retTop _ _ ht =>
    obtain ⟨hw₁, hsc₁⟩ := pres_inv (Mem.toAbi_pres ht) hs
    exact freeAll_pres _ _ hw₁ hsc₁
  | ext _ ht hc =>
    have h' := pres_inv ((Mem.toAbi_pres ht).trans (Mem.exposeClosure_pres hc)) hs
    exact ⟨h'.1, h'.2, fun _ _ _ _ h => nomatch h⟩
  | extRet ha => exact pres_inv (Mem.envAccesses_pres ha) ⟨hs.1, hs.2.1⟩
  | callIn _ _ _ _ ha => exact pres_inv (Mem.envAccesses_pres ha) ⟨hs.1, hs.2.1⟩
  | retOut hni ht hc =>
    have h' := pres_inv ((Mem.toAbi_pres ht).trans (Mem.exposeClosure_pres hc)) hs
    exact ⟨h'.1, h'.2, hni⟩
  | _ => first | trivial | exact hs

theorem SInv.star {s : State} {tr : List Event} {s' : State} (h : Star (lts fm P genv) s tr s')
    (hs : SInv s) : SInv s' := by
  induction h with
  | refl => exact hs
  | step hst _ ih => exact ih (SInv.step hst hs)

variable (fm P genv) in
/-- **Progress.** A state satisfying the invariant is final, undefined
behaviour, an environment contract violation, or has a step. Where the
environment has control (`wait`), it may always break its contract (here
by calling a function that is not exported or with the wrong arity), so
those states always have a step. -/
theorem progress {s : State} (hs : SInv s) :
    (lts fm P genv).final s ∨ (lts fm P genv).ub s ∨ (lts fm P genv).envBad s ∨
      ∃ l s', Step fm P genv s l s' := by
  -- The environment can always break its contract.
  have envBad : ∀ stk m, (∀ x k env stk', stk ≠ .internal x k env :: stk') → ∃ e, EnvViolation P stk m e := by
    intro stk m hni
    cases hf : findFunc P "" with
    | none => exact ⟨.callIn "" [] [], hni, .inr fun fn h => by rw [hf] at h; cases h⟩
    | some fn =>
      refine ⟨.callIn "" (List.replicate (fn.params.length + 1) 0) [], hni, .inr fun fn' h ⟨_, hl⟩ => ?_⟩
      rw [hf] at h; cases h
      simp at hl
  match s, hs with
  | .wrong, _ => exact Or.inr (Or.inl trivial)
  | .envWrong, _ => exact Or.inr (Or.inr (Or.inl trivial))
  | .wait stk m, ⟨_, _, hni⟩ =>
    obtain ⟨e, he⟩ := envBad stk m hni
    exact Or.inr (Or.inr (Or.inr ⟨_, _, .envBad he⟩))
  | .ret v stk m, ⟨hw, _⟩ =>
    have hret : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
        ∃ l s', Step fm P genv (.ret v stk m) l s' := by
      intro hni
      by_cases ht : ∃ m₁ i, ToAbi m [v] m₁ [i]
      · obtain ⟨m₁, i, ht⟩ := ht
        obtain ⟨m', hc⟩ := Mem.exposeClosure_exists [v] (Mem.toAbi_pres ht hw).1
        exact ⟨_, _, .retOut hni ht hc⟩
      · exact ⟨_, _, .retOutUB hni ht⟩
    match stk with
    | [] => exact Or.inr (Or.inr (Or.inr (hret fun _ _ _ _ h => nomatch h)))
    | .internal x k env :: stk => exact Or.inr (Or.inr (Or.inr ⟨_, _, .retInternal⟩))
    | .pending x k env :: stk => exact Or.inr (Or.inr (Or.inr (hret fun _ _ _ _ h => nomatch h)))
  | .run s k env stk m, ⟨hw, _⟩ =>
    refine Or.inr (Or.inr (Or.inr ?_))
    cases s with
    | skip =>
      cases k with
      | stop => exact ⟨_, _, .skipStop⟩
      | seq => exact ⟨_, _, .skipSeq⟩
      | loop => exact ⟨_, _, .skipLoop⟩
      | endScope => exact ⟨_, _, .skipEnd⟩
    | assign x e =>
      cases hv : evalExpr env e with
      | none => exact ⟨_, _, .memUB hv⟩
      | some v => exact ⟨_, _, .assign hv⟩
    | load x c e =>
      by_cases h : ∃ p m' v, evalPtr env e = some p ∧ Mem.Load m c p m' v
      · obtain ⟨p, m', v, hp, hL⟩ := h; exact ⟨_, _, .load hp hL⟩
      · exact ⟨_, _, .memUB fun p hp ⟨m', v, hL⟩ => h ⟨p, m', v, hp, hL⟩⟩
    | store c e₁ e₂ =>
      by_cases h : ∃ p v m', evalPtr env e₁ = some p ∧ evalExpr env e₂ = some v ∧ Mem.Store m c p v m'
      · obtain ⟨p, v, m', hp, hv, hS⟩ := h; exact ⟨_, _, .store hp hv hS⟩
      · exact ⟨_, _, .memUB fun p v hp hv ⟨m', hS⟩ => h ⟨p, v, m', hp, hv, hS⟩⟩
    | ptrAdd x e₁ e₂ =>
      by_cases h : ∃ p n p', evalPtr env e₁ = some p ∧ evalInt env e₂ = some n ∧
          Mem.PtrAdd m (m.norm p) n.toInt p'
      · obtain ⟨p, n, p', hp, hn, hA⟩ := h; exact ⟨_, _, .ptrAdd hp hn hA⟩
      · exact ⟨_, _, .memUB fun p n hp hn ⟨p', hA⟩ => h ⟨p, n, p', hp, hn, hA⟩⟩
    | ptrToInt x e =>
      by_cases h : ∃ p m' v, evalPtr env e = some p ∧ Mem.LivePtr m (m.norm p) ∧
          Mem.PtrToInt m (m.norm p) m' v
      · obtain ⟨p, m', v, hp, hl, hc⟩ := h; exact ⟨_, _, .ptrToInt hp hl hc⟩
      · exact ⟨_, _, .memUB fun p hp ⟨hl, m', v, hc⟩ => h ⟨p, m', v, hp, hl, hc⟩⟩
    | intToPtr x e =>
      cases hv : evalInt env e with
      | none => exact ⟨_, _, .memUB hv⟩
      | some v =>
        obtain ⟨p, hp⟩ := Mem.intToPtr_exists hw v
        exact ⟨_, _, .intToPtr hv hp⟩
    | ptrEq x e₁ e₂ =>
      by_cases h : ∃ p q r, evalPtr env e₁ = some p ∧ evalPtr env e₂ = some q ∧
          Mem.PtrEq m (m.norm p) (m.norm q) r
      · obtain ⟨p, q, r, hp, hq, he⟩ := h; exact ⟨_, _, .ptrEq hp hq he⟩
      · exact ⟨_, _, .memUB fun p q hp hq ⟨r, he⟩ => h ⟨p, q, r, hp, hq, he⟩⟩
    | addrOf x g =>
      cases hg : genv g with
      | none => exact ⟨_, _, .memUB hg⟩
      | some b => exact ⟨_, _, .addrOf hg⟩
    | fop x op e₁ e₂ =>
      cases h₁ : evalInt env e₁ with
      | none => exact ⟨_, _, .memUB (.inl h₁)⟩
      | some a =>
        cases h₂ : evalInt env e₂ with
        | none => exact ⟨_, _, .memUB (.inr h₂)⟩
        | some b => exact ⟨_, _, .fop h₁ h₂ (fm.eval_permitted op a b)⟩
    | scope x n body =>
      by_cases h : 0 < n ∧ ∃ pl, Mem.Consistent (m.alloc n).1 pl
      · exact ⟨_, _, .scope h.1 h.2⟩
      · refine ⟨_, _, .memUB ?_⟩
        by_cases hn : n = 0
        · exact .inl hn
        · exact .inr fun hpl => h ⟨Nat.pos_of_ne_zero hn, hpl⟩
    | call x f args =>
      cases hv : args.mapM (evalExpr env) with
      | none => exact ⟨_, _, .callUB fun fn _ vs hvs => by rw [hv] at hvs; cases hvs⟩
      | some vs =>
        by_cases hind : ∃ v ∈ vs, v.Indet
        · exact ⟨_, _, .callArgUB hv hind⟩
        · by_cases hc : ∃ fn, findFunc P f = some fn ∧ vs.length = fn.params.length
          · obtain ⟨fn, hf, hl⟩ := hc
            exact ⟨_, _, .call hf hv hl fun v hv hi => hind ⟨v, hv, hi⟩⟩
          · exact ⟨_, _, .callUB fun fn hf vs' hvs' hl => hc ⟨fn, hf, by
              rw [hv] at hvs'; cases hvs'; exact hl⟩⟩
    | ext x f args =>
      by_cases h : ∃ vs m₁ is, args.mapM (evalExpr env) = some vs ∧ ToAbi m vs m₁ is
      · obtain ⟨vs, m₁, is, hv, ht⟩ := h
        obtain ⟨m', hc⟩ := Mem.exposeClosure_exists vs (Mem.toAbi_pres ht hw).1
        exact ⟨_, _, .ext hv ht hc⟩
      · exact ⟨_, _, .extUB fun vs hv ⟨m₁, is, ht⟩ => h ⟨vs, m₁, is, hv, ht⟩⟩
    | seq => exact ⟨_, _, .seq⟩
    | ite c s₁ s₂ =>
      cases hc : evalCond env m c with
      | none => exact ⟨_, _, .condUB (body := .skip) (.inl rfl) hc⟩
      | some r =>
        cases r
        · exact ⟨_, _, .iteF hc⟩
        · exact ⟨_, _, .iteT hc⟩
    | loop c body =>
      cases hc : evalCond env m c with
      | none => exact ⟨_, _, .condUB (s₁ := .skip) (s₂ := .skip) (.inr rfl) hc⟩
      | some r =>
        cases r
        · exact ⟨_, _, .loopF hc⟩
        · exact ⟨_, _, .loopT hc⟩
    | ret e =>
      cases hv : evalExpr env e with
      | none => exact ⟨_, _, .memUB hv⟩
      | some v =>
        have htop : (∀ x k' env' stk', stk ≠ .internal x k' env' :: stk') →
            ∃ l s', Step fm P genv (.run (.ret e) k env stk m) l s' := by
          intro hni
          by_cases ht : ∃ m₁ i, ToAbi m [v] m₁ [i]
          · obtain ⟨m₁, i, ht⟩ := ht; exact ⟨_, _, .retTop hv hni ht⟩
          · exact ⟨_, _, .retTopUB hv hni ht⟩
        match stk with
        | [] => exact htop fun _ _ _ _ h => nomatch h
        | .pending x k' env' :: stk' => exact htop fun _ _ _ _ h => nomatch h
        | .internal x k' env' :: stk' =>
          by_cases hi : v.Indet
          · exact ⟨_, _, .retUB hv ⟨_, _, _, _, rfl⟩ hi⟩
          · exact ⟨_, _, .ret hv ⟨_, _, _, _, rfl⟩ hi⟩

variable (fm P genv) in
/-- A state satisfying the invariant is not stuck. -/
theorem not_stuck {s : State} (hs : SInv s) : ¬ (lts fm P genv).Stuck s := by
  rintro ⟨hf, hu, -, he, -, hn⟩
  rcases progress fm P genv hs with h | h | h | ⟨l, s', h⟩
  · exact hf h
  · exact hu h
  · exact he h
  · exact hn l s' h

variable (fm P genv) in
/-- **No unexpected stuck states.** From a well-formed initial memory, no
execution of the spike semantics gets stuck: every behaviour is
termination, undefined behaviour, an environment contract violation,
divergence or reaction, never `.stuck`. -/
theorem no_stuck {m₀ : Mem} (hw : m₀.WF) (tr : List Event) :
    ¬ Behaves (lts fm P genv) (.wait [] m₀) (.stuck tr) := by
  intro h
  cases h with
  | stuck hst hstk => exact not_stuck fm P genv (SInv.star hst ⟨hw, ⟨List.nodup_nil, nofun⟩, fun _ _ _ _ h => nomatch h⟩) hstk

end Semantics

end VerifiedCC.Spike
