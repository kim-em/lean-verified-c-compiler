/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Rel

/-!
# The memory bridge: exposure and the source's choices

Revealing, exposing and sharing blocks only grows the memory (`Grow`):
every block keeps its size, alignment, kind, owner, contents and
lifetime, and gains a revealed address, exposure or sharing. The source
can always reveal a live block at its target address
(`MemInv.validAddr`), so every exposure the source makes (casts, reads
of pointer bytes as integers, values passed to the environment, the
exposure closure at the boundary) can be made to agree with the flat
machine. Ported from `Spike/Bridge/Ops.lean` to `C.Mem` (function
blocks, per-block alignment, ownership).
-/

namespace VerifiedCC.Bridge

open C Flat LeanCFrontend LeanCFrontend.Ast

/-- `blk` with the given address and exposure and sharing flags. -/
abbrev _root_.VerifiedCC.C.Block.flags (blk : Block) (addr : Option Nat) (e s : Bool) : Block :=
  { blk with addr := addr, exposed := e, shared := s }

/-- `m'` is `m` with more addresses revealed and more blocks exposed and
shared. -/
structure Grow (m m' : Mem) : Prop where
  next : m'.next = m.next
  clock : m'.clock = m.clock
  none_iff : ∀ b, m'.blocks b = none ↔ m.blocks b = none
  same : ∀ b blk, m.blocks b = some blk → ∃ addr e s, m'.blocks b = some (blk.flags addr e s) ∧
    (blk.exposed = true → e = true) ∧ (∀ a, blk.addr = some a → addr = some a) ∧
    (blk.shared = true → s = true)
  amb : m'.ambChoice = m.ambChoice
  rep : m'.ambRep = m.ambRep
  ambNext : m'.ambNext = m.ambNext
  cons : m'.constraints = m.constraints

namespace Grow
variable {m m' m'' : Mem}

theorem refl (m : Mem) : Grow m m :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ blk h => ⟨blk.addr, blk.exposed, blk.shared, h, id, fun _ => id, id⟩,
    rfl, rfl, rfl, rfl⟩

/-- Recording a return's mask (`Mem.recordRet`, #699) grows nothing. -/
theorem recordRet (m : Mem) : Grow m m.recordRet :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ blk h => ⟨blk.addr, blk.exposed, blk.shared, h, id, fun _ => id, id⟩,
    rfl, rfl, rfl, rfl⟩

/-- Pushing or popping a view at a handoff (`Mem.pushView`, `Mem.popView`,
#699) grows nothing. -/
theorem pushView (m : Mem) : Grow m m.pushView :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ blk h => ⟨blk.addr, blk.exposed, blk.shared, h, id, fun _ => id, id⟩,
    rfl, rfl, rfl, rfl⟩

theorem popView (m : Mem) : Grow m m.popView :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ blk h => ⟨blk.addr, blk.exposed, blk.shared, h, id, fun _ => id, id⟩,
    rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : Grow m m') (h₂ : Grow m' m'') : Grow m m'' where
  next := by rw [h₂.next, h₁.next]
  clock := by rw [h₂.clock, h₁.clock]
  none_iff b := (h₂.none_iff b).trans (h₁.none_iff b)
  same b blk h := by
    obtain ⟨a₁, e₁, s₁, h₁', he₁, ha₁, hs₁⟩ := h₁.same b blk h
    obtain ⟨a₂, e₂, s₂, h₂', he₂, ha₂, hs₂⟩ := h₂.same b _ h₁'
    exact ⟨a₂, e₂, s₂, h₂', fun h => he₂ (he₁ h), fun a h => ha₂ a (ha₁ a h), fun h => hs₂ (hs₁ h)⟩
  amb := h₂.amb.trans h₁.amb
  rep := h₂.rep.trans h₁.rep
  ambNext := h₂.ambNext.trans h₁.ambNext
  cons := h₂.cons.trans h₁.cons

theorem back (h : Grow m m') {b : BlockId} {blk' : Block} (hb : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ ∃ addr e s, blk' = blk.flags addr e s ∧
      (blk.exposed = true → e = true) ∧ (∀ a, blk.addr = some a → addr = some a) := by
  cases hm : m.blocks b with
  | none => rw [(h.none_iff b).2 hm] at hb; cases hb
  | some blk =>
    obtain ⟨addr, e, s, h', he, ha, -⟩ := h.same b blk hm
    rw [hb] at h'; cases h'
    exact ⟨blk, rfl, addr, e, s, rfl, he, ha⟩

theorem update_flags {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) {addr' : Option Nat}
    {e' s' : Bool} (haddr : ∀ a, blk.addr = some a → addr' = some a) (hexp : blk.exposed = true → e' = true)
    (hs : blk.shared = true → s' = true) :
    Grow m (m.update b (blk.flags addr' e' s')) where
  next := rfl
  clock := rfl
  none_iff b' := by
    by_cases hbb : b' = b
    · subst hbb; simp [hb]
    · simp [hbb]
  same b' blk' h := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨addr', e', s', Mem.update_self _ _ _, hexp, haddr, hs⟩
    · exact ⟨blk'.addr, blk'.exposed, blk'.shared, by simp [hbb, h], id, fun _ => id, id⟩
  amb := rfl
  rep := rfl
  ambNext := rfl
  cons := rfl

theorem memExt (h : Grow m m') (ta : TA) : MemExt ta ta m m' where
  ta_eq _ _ := rfl
  blk b blk hb := by
    obtain ⟨addr, e, s, h', he, -⟩ := h.same b blk hb
    exact ⟨_, h', rfl, he⟩

theorem isAlive_iff (h : Grow m m') (b : BlockId) : m'.isAlive b ↔ m.isAlive b := by
  constructor
  · rintro ⟨blk', h', ha⟩
    obtain ⟨blk, hb, addr, e, s, rfl, -⟩ := h.back h'
    exact ⟨blk, hb, ha⟩
  · rintro ⟨blk, hb, ha⟩
    obtain ⟨addr, e, s, h', -⟩ := h.same b blk hb
    exact ⟨_, h', ha⟩

theorem isLiveObject_iff (h : Grow m m') (b : BlockId) : m'.isLiveObject b ↔ m.isLiveObject b := by
  constructor
  · rintro ⟨blk', h', ha, ho⟩
    obtain ⟨blk, hb, addr, e, s, rfl, -⟩ := h.back h'
    exact ⟨blk, hb, ha, ho⟩
  · rintro ⟨blk, hb, ha, ho⟩
    obtain ⟨addr, e, s, h', -⟩ := h.same b blk hb
    exact ⟨_, h', ha, ho⟩

theorem livePtr_iff (h : Grow m m') (p : Ptr) : Mem.LivePtr m' p ↔ Mem.LivePtr m p := by
  cases p with
  | blk b _ => exact h.isAlive_iff b
  | addr => exact Iff.rfl
  | amb _ b => exact h.isAlive_iff b

theorem blockSize (h : Grow m m') (b : BlockId) : m'.blockSize b = m.blockSize b := by
  unfold Mem.blockSize
  cases hb : m.blocks b with
  | none => rw [(h.none_iff b).2 hb]
  | some blk =>
    obtain ⟨addr, e, s, h', -⟩ := h.same b blk hb
    rw [h']

theorem aliveB (h : Grow m m') (b : BlockId) : m'.aliveB b = m.aliveB b := by
  unfold Mem.aliveB
  cases hb : m.blocks b with
  | none => rw [(h.none_iff b).2 hb]
  | some blk =>
    obtain ⟨addr, e, s, h', -⟩ := h.same b blk hb
    rw [h']

/-- Exposure does not resolve ambiguities. -/
theorem norm (h : Grow m m') (p : Ptr) : m'.norm p = m.norm p := by
  cases p with
  | amb b₁ b₂ i => simp only [Mem.norm, Mem.choiceOf, h.amb, h.rep, h.blockSize, h.aliveB]
  | _ => rfl

theorem ptrAddr (h : Grow m m') {p : Ptr} {x : Nat} (hp : m.ptrAddr p = some x) : m'.ptrAddr p = some x := by
  cases p with
  | blk b off =>
    simp only [Mem.ptrAddr] at hp ⊢
    cases hb : m.blocks b with
    | none => rw [hb] at hp; cases hp
    | some blk =>
      rw [hb] at hp
      obtain ⟨addr, e, s, h', -, ha, -⟩ := h.same b blk hb
      rw [h']; dsimp only at hp ⊢
      split at hp
      · rw [ite_eq_left ‹_›]
        cases hadd : blk.addr with
        | none => rw [hadd] at hp; cases hp
        | some a => rw [hadd] at hp; rw [ha a hadd]; exact hp
      · cases hp
  | addr => exact hp
  | amb b₁ b _ =>
    simp only [Mem.ptrAddr] at hp ⊢
    cases hb : m.blocks b with
    | none => rw [hb] at hp; cases hp
    | some blk =>
      rw [hb] at hp
      obtain ⟨addr, e, s, h', -, ha, -⟩ := h.same b blk hb
      rw [h']; dsimp only at hp ⊢
      split at hp
      · rw [ite_eq_left ‹_›]; exact ha x hp
      · cases hp

end Grow

/-- `m'` has the blocks of `m`, with the same size, alignment, liveness,
kind and owner, and every revealed address still revealed (their
contents, addresses and flags may differ otherwise): what an instruction
other than a call changes. -/
structure Keeps (m m' : Mem) : Prop where
  gone : ∀ b, m.blocks b = none → m'.blocks b = none
  kept : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    blk'.align = blk.align ∧ blk'.alive = blk.alive ∧ blk'.kind = blk.kind ∧ blk'.owner = blk.owner ∧
    (blk'.addr = none → blk.addr = none)
  /-- Every block keeps its declared type. -/
  ty : ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' → blk'.ty = blk.ty

namespace Keeps
variable {m m' m'' : Mem}

theorem refl (m : Mem) : Keeps m m :=
  ⟨fun _ h => h, fun _ blk h => ⟨blk, h, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl⟩

theorem trans (h₁ : Keeps m m') (h₂ : Keeps m' m'') : Keeps m m'' where
  gone b h := h₂.gone b (h₁.gone b h)
  kept b blk h := by
    obtain ⟨blk₁, h₁', e1, e2, e3, e4, e5, e6⟩ := h₁.kept b blk h
    obtain ⟨blk₂, h₂', f1, f2, f3, f4, f5, f6⟩ := h₂.kept b blk₁ h₁'
    exact ⟨blk₂, h₂', f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, fun h => e6 (f6 h)⟩
  ty b blk blk₂ hb hb₂ := by
    obtain ⟨blk₁, hb₁, -⟩ := h₁.kept b blk hb
    exact (h₂.ty b blk₁ blk₂ hb₁ hb₂).trans (h₁.ty b blk blk₁ hb hb₁)

theorem ofBlocks (h : m'.blocks = m.blocks) : Keeps m m' :=
  ⟨fun b hb => by rw [h]; exact hb, fun b blk hb => ⟨blk, by rw [h]; exact hb, rfl, rfl, rfl, rfl, rfl, id⟩,
    fun b blk blk' hb hb' => by rw [h, hb] at hb'; cases hb'; rfl⟩

theorem ofGrow (h : Grow m m') : Keeps m m' where
  gone b hb := (h.none_iff b).2 hb
  kept b blk hb := by
    obtain ⟨a, e, s, h', -, ha, -⟩ := h.same b blk hb
    refine ⟨_, h', rfl, rfl, rfl, rfl, rfl, fun hn => ?_⟩
    cases hx : blk.addr with
    | none => rfl
    | some x => have := ha x hx; simp at hn; simp [hn] at this
  ty b blk blk' hb hb' := by
    obtain ⟨a, e, s, h', -⟩ := h.same b blk hb
    rw [h'] at hb'; cases hb'; rfl

theorem setBytes {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte) :
    Keeps m (m.update b (Mem.setBytes blk off bs)) where
  gone b' h' := by
    by_cases e : b' = b
    · subst e; rw [hb] at h'; cases h'
    · rw [Mem.update_ne _ _ e]; exact h'
  kept b' blk' h' := by
    by_cases e : b' = b
    · subst e; rw [hb] at h'; cases h'; exact ⟨_, Mem.update_self _ _ _, rfl, rfl, rfl, rfl, rfl, id⟩
    · exact ⟨blk', by rw [Mem.update_ne _ _ e]; exact h', rfl, rfl, rfl, rfl, rfl, id⟩
  ty b' blk₀ blk' h₀ h' := by
    by_cases e : b' = b
    · subst e; rw [hb] at h₀; cases h₀; rw [Mem.update_self] at h'; cases h'; rfl
    · rw [Mem.update_ne _ _ e, h₀] at h'; cases h'; rfl

end Keeps

theorem reveal_grow {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) : Grow m m' := by
  cases h with
  | known => exact Grow.refl m
  | @fresh blk _ hb _ hnone _ =>
    exact Grow.update_flags (addr' := some a) (e' := blk.exposed) (s' := blk.shared) hb (by simp [hnone]) id id

theorem expose_grow {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) : Grow m m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    exact (reveal_grow hr).trans
      (Grow.update_flags (addr' := blk.addr) (e' := true) (s' := blk.shared) hb (fun _ h => h) (fun _ => rfl) id)

theorem share_grow {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Share m b m' a) : Grow m m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    exact (reveal_grow hr).trans
      (Grow.update_flags (addr' := blk.addr) (e' := true) (s' := true) hb (fun _ h => h) (fun _ => rfl)
        (fun _ => rfl))

theorem expose_alive {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) : m.isAlive b := by
  cases h with
  | mk hr _ => cases hr with
    | known hb ha _ => exact ⟨_, hb, ha⟩
    | fresh hb ha _ _ => exact ⟨_, hb, ha⟩

theorem ptrToInt_grow {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m p m' v) : Grow m m' := by
  cases h with
  | blk _ _ he => exact expose_grow he
  | addr => exact Grow.refl m
  | amb he => exact expose_grow he

theorem ptrToInt_live {m m' : Mem} {p : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m p m' v) : Mem.LivePtr m p := by
  cases h with
  | blk _ _ he => exact expose_alive he
  | addr => trivial
  | amb he => exact expose_alive he

theorem revealDead_grow {m m' : Mem} {p : Ptr} (h : Mem.RevealDead m p m') : Grow m m' := by
  cases h with
  | known => exact Grow.refl m
  | none => exact Grow.refl m
  | other => exact Grow.refl m
  | @fresh _ _ _ blk a hb _ hnone _ =>
    exact Grow.update_flags (addr' := some a) (e' := blk.exposed) (s' := blk.shared) hb (by simp [hnone]) id id

theorem exposeFrags_grow {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m') : Grow m m' := by
  induction h with
  | nil => exact Grow.refl _
  | fragLive _ hp _ ih => exact (ptrToInt_grow hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_grow hd).trans ih
  | other _ _ ih => exact ih

theorem revealPtr_grow {m m' : Mem} {p : Ptr} (h : Mem.RevealPtr m p m') : Grow m m' := by
  cases h with
  | blk hr => exact reveal_grow hr
  | addr => exact Grow.refl m
  | amb hr => exact reveal_grow hr

theorem revealFrags_grow {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') : Grow m m' := by
  induction h with
  | nil => exact Grow.refl _
  | fragLive _ hp _ ih => exact (revealPtr_grow hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_grow hd).trans ih
  | other _ _ ih => exact ih

theorem exposeClosure_grow {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m') : Grow m m' := by
  induction h with
  | done => exact Grow.refl _
  | step hs _ ih => cases hs with | mk _ _ _ hS => exact (share_grow hS).trans ih

theorem revealShared_grow {m m' : Mem} (h : Mem.RevealShared m m') : Grow m m' := by
  induction h with
  | done => exact Grow.refl _
  | step _ hd _ ih => exact (revealDead_grow hd).trans ih
  | live _ _ hv _ ih => exact (reveal_grow hv).trans ih

theorem ptrAddr_live {m : Mem} {p : Ptr} {x : Nat} (h : m.ptrAddr p = some x) : Mem.LivePtr m p := by
  cases p with
  | blk b off =>
    simp only [Mem.ptrAddr] at h
    split at h
    · rename_i blk hb; split at h
      · exact ⟨blk, hb, ‹_›⟩
      · cases h
    · cases h
  | addr => trivial
  | amb b₁ b _ =>
    simp only [Mem.ptrAddr] at h
    split at h
    · rename_i blk hb; split at h
      · exact ⟨blk, hb, ‹_›⟩
      · cases h
    · cases h

/-- Reveal (at its target address), expose, and set the sharing flag of
block `b`. -/
def exposeM (m : Mem) (b : BlockId) (blk : Block) (a : Nat) (sh : Bool) : Mem :=
  m.update b (blk.flags (some a) true sh)

variable {ta : TA} {m : Mem} {f : FMem}

namespace MemInv

theorem grow (hI : MemInv ta m f) {m' : Mem} (hg : Grow m m')
    (hrev : ∀ b blk' a, m'.blocks b = some blk' → blk'.addr = some a → ta b = some a)
    (hexp : ∀ b blk', m'.blocks b = some blk' → blk'.exposed = true → blk'.addr.isSome) :
    MemInv ta m' f := by
  have hle := hg.memExt ta
  constructor
  · intro b
    rw [hg.next, ← hI.alloc b]
    have := hg.none_iff b
    cases h : m'.blocks b <;> cases h' : m.blocks b <;> simp_all
  · intro b blk' h
    obtain ⟨blk, hb, addr, e, s, rfl, -⟩ := hg.back h
    exact hI.placed b blk hb
  · intro b blk' h
    obtain ⟨blk, hb, addr, e, s, rfl, -⟩ := hg.back h
    exact hI.pos b blk hb
  · exact hrev
  · exact hexp
  · intro b b' blk₁ blk₂ a a' hne h₁ h₂ hta hta' hov
    obtain ⟨c₁, hc₁, _, _, _, rfl, -⟩ := hg.back h₁
    obtain ⟨c₂, hc₂, _, _, _, rfl, -⟩ := hg.back h₂
    exact hI.disjoint b b' c₁ c₂ a a' hne hc₁ hc₂ hta hta' hov
  · intro b blk' a i h hal hob hta hi
    obtain ⟨blk, hb, _, _, _, rfl, -⟩ := hg.back h
    obtain ⟨w, hw, hr⟩ := hI.contents b blk a i hb hal hob hta hi
    exact ⟨w, hw, hle.byteRel hr⟩
  · intro b blk' h
    obtain ⟨blk, hb, _, _, _, rfl, -⟩ := hg.back h
    rw [hg.clock]; exact hI.born b blk hb
  · intro b blk' d h hd
    obtain ⟨blk, hb, _, _, _, rfl, -⟩ := hg.back h
    rw [hg.clock]; exact hI.died b blk d hb hd
  · intro b blk' h
    obtain ⟨blk, hb, _, _, _, rfl, -⟩ := hg.back h
    exact hI.aliveIff b blk hb
  · exact hle.cons hg.cons hI.cons

/-- Exposing (and sharing, or not) a block at its target address keeps the invariant. -/
theorem expose (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a : Nat} {sh : Bool}
    (hb : m.blocks b = some blk) (ha : ta b = some a) (hsh : blk.shared = true → sh = true) :
    MemInv ta (exposeM m b blk a sh) f := by
  refine hI.grow (Grow.update_flags hb (fun a' h => ?_) (fun _ => rfl) hsh) (fun b' blk' a' h h' => ?_)
    (fun b' blk' h _ => ?_)
  · have := hI.revealed b blk a' hb h; rw [ha] at this; exact this
  · by_cases hbb : b' = b
    · subst hbb; simp [exposeM] at h; subst h; simp at h'; rw [← h']; exact ha
    · simp [exposeM, hbb] at h; exact hI.revealed b' blk' a' h h'
  · by_cases hbb : b' = b
    · subst hbb; simp [exposeM] at h; subst h; rfl
    · simp [exposeM, hbb] at h; exact hI.exposed b' blk' h ‹_›

theorem expose_exposeM (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) :
    Mem.Expose m b (exposeM m b blk a blk.shared) a := by
  cases hadd : blk.addr with
  | none =>
    have hr := Mem.Reveal.fresh hb hal hadd (hI.validAddr hb hal ha)
    have := Mem.Expose.mk (blk := { blk with addr := some a }) hr (Mem.update_self _ _ _)
    rwa [Mem.update_update] at this
  | some a' =>
    have := hI.revealed b blk a' hb hadd
    rw [ha] at this; cases this
    have := Mem.Expose.mk (blk := blk) (Mem.Reveal.known hb hal hadd) hb
    have e : ({ blk with exposed := true } : Block) = blk.flags (some a) true blk.shared := by
      cases blk; simp_all
    rw [e] at this; exact this

theorem share_exposeM (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) :
    Mem.Share m b (exposeM m b blk a true) a := by
  cases hadd : blk.addr with
  | none =>
    have hr := Mem.Reveal.fresh hb hal hadd (hI.validAddr hb hal ha)
    have := Mem.Share.mk (blk := { blk with addr := some a }) hr (Mem.update_self _ _ _)
    rwa [Mem.update_update] at this
  | some a' =>
    have := hI.revealed b blk a' hb hadd
    rw [ha] at this; cases this
    have := Mem.Share.mk (blk := blk) (Mem.Reveal.known hb hal hadd) hb
    have e : ({ blk with exposed := true, shared := true } : Block) = blk.flags (some a) true true := by
      cases blk; simp_all
    rw [e] at this; exact this

/-- The source can expose a live block at its target address. -/
theorem expose_exists (hI : MemInv ta m f) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    ∃ a m', ta b = some a ∧ Mem.Expose m b m' a ∧ MemInv ta m' f ∧ Grow m m' ∧
      ∃ blk', m'.blocks b = some blk' ∧ blk'.addr = some a ∧ blk'.exposed = true ∧ blk'.alive = true := by
  obtain ⟨a, ha⟩ := hI.ta_of_blocks hb
  have hm := hI.expose_exposeM hb hal ha
  exact ⟨a, _, ha, hm, hI.expose hb ha id, expose_grow hm, _, Mem.update_self _ _ _, rfl, rfl, hal⟩

/-- An ambiguous pointer's address is revealed while it is live. -/
theorem ptrAddr_amb (hI : MemInv ta m f) {b₁ b₂ : BlockId} {i t : Nat} (hp : PtrTgt ta m (.amb b₁ b₂ i .whole) t)
    (hl : Mem.LivePtr m (.amb b₁ b₂ i .whole)) : m.ptrAddr (.amb b₁ b₂ i .whole) = some t := by
  obtain ⟨-, blk₂, -, -, hb₂, -, hta, -, -, he⟩ := hp
  obtain ⟨blk, hb, hal⟩ := hl
  rw [hb₂] at hb; cases hb
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hI.exposed b₂ blk₂ hb₂ he)
  have := hI.revealed b₂ blk₂ x hb₂ hx
  rw [hta] at this; cases this
  simp [Mem.ptrAddr, hb₂, hal, hx]

/-- Casting a live, well-formed pointer to an integer: the source can
choose the target address. -/
theorem ptrToInt_exists (hI : MemInv ta m f) {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t)
    (hl : Mem.LivePtr m p) :
    ∃ m', Mem.PtrToInt m p m' (BitVec.ofNat 64 t) ∧ MemInv ta m' f ∧ Grow m m' ∧
      m'.ptrAddr p = some t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := hp
    obtain ⟨blk₀, hb₀, hal⟩ := hl
    rw [hb] at hb₀; cases hb₀
    obtain ⟨a', m', hta', hE, hI', hg, blk', hb', hadd, -, hal'⟩ := hI.expose_exists hb hal
    rw [hta] at hta'; cases hta'
    exact ⟨m', .blk hb hoff hE, hI', hg, by simp [Mem.ptrAddr, hb', hal', hadd]⟩
  | addr a =>
    have hp : t = a.toNat := hp
    refine ⟨m, ?_, hI, Grow.refl m, by simp [Mem.ptrAddr, hp]⟩
    rw [hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact .addr
  | amb b₁ b₂ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    obtain ⟨blk₀, hb₀, hal⟩ := hl
    rw [hb₂] at hb₀; cases hb₀
    obtain ⟨a', m', hta', hE, hI', hg, blk', hb', hadd, -, hal'⟩ := hI.expose_exists hb₂ hal
    rw [hta] at hta'; cases hta'
    exact ⟨m', .amb hE, hI', hg, by simp [Mem.ptrAddr, hb', hal', hadd]⟩

/-- The source has a `Mem.RevealDead` step for a pointer that fails
`Mem.LivePtr`, keeping `MemInv` and growing the memory (`Grow`); in the
`fresh` case the address recorded is the target's. -/
theorem revealDead_exists (hI : MemInv ta m f) {p : Ptr} (hl : ¬ Mem.LivePtr m p) :
    ∃ m', Mem.RevealDead m p m' ∧ MemInv ta m' f ∧ Grow m m' := by
  cases p with
  | blk b off sub =>
    cases hb : m.blocks b with
    | none => exact ⟨m, .none hb, hI, Grow.refl m⟩
    | some blk =>
      have hal : blk.alive = false := by
        cases h : blk.alive
        · rfl
        · exact absurd ⟨blk, hb, h⟩ hl
      cases hadd : blk.addr with
      | some a' => exact ⟨m, .known hb hal hadd, hI, Grow.refl m⟩
      | none =>
        obtain ⟨a, ha, h8, hpos, hlt⟩ := hI.placed b blk hb
        have hr : Mem.RevealDead m (.blk b off sub) (m.update b { blk with addr := some a }) :=
          .fresh hb hal hadd ⟨h8, hpos, hlt, taTot ta, hI.placement, by simp [taTot, ha]⟩
        refine ⟨_, hr, hI.grow (revealDead_grow hr) (fun b' blk' a' h h' => ?_) (fun b' blk' h he => ?_),
          revealDead_grow hr⟩
        · by_cases hbb : b' = b
          · subst hbb; rw [Mem.update_self] at h; cases h; simp at h'; subst h'; exact ha
          · rw [Mem.update_ne _ _ hbb] at h; exact hI.revealed b' blk' a' h h'
        · by_cases hbb : b' = b
          · subst hbb; rw [Mem.update_self] at h; cases h
            exact absurd (hI.exposed b' blk hb he) (by simp [hadd])
          · rw [Mem.update_ne _ _ hbb] at h; exact hI.exposed b' blk' h he
  | addr a => exact ⟨m, .other (by intro b off _ h; cases h), hI, Grow.refl m⟩
  | amb b₁ b₂ i => exact ⟨m, .other (by intro b off _ h; cases h), hI, Grow.refl m⟩

/-- Reading pointer fragments as integers: the source can expose every
live fragment's block at its target address. -/
theorem exposeFrags_exists : ∀ (bs : List AByte) {m : Mem}, MemInv ta m f →
    (∀ p j, (.frag p j : AByte) ∈ bs → ∃ t, PtrTgt ta m p t) →
    ∃ m', Mem.ExposeFrags m bs m' ∧ MemInv ta m' f ∧ Grow m m' ∧
      ∀ p j, (.frag p j : AByte) ∈ bs → Mem.LivePtr m (m.norm p) → (m'.ptrAddr (m'.norm p)).isSome
  | [], m, hI, _ => ⟨m, .nil, hI, Grow.refl m, fun _ _ h => by simp at h⟩
  | x :: bs, m, hI, hwf => by
    cases x with
    | frag p i =>
      by_cases hl : Mem.LivePtr m (m.norm p)
      · obtain ⟨t, ht⟩ := hwf p i (by simp)
        obtain ⟨m₁, hpi, hI₁, hg₁, hadd₁⟩ := hI.ptrToInt_exists ht.norm hl
        obtain ⟨m₂, hef, hI₂, hg₂, hrev⟩ := exposeFrags_exists bs hI₁ fun q j hq => by
          obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
          exact ⟨t, (hg₁.memExt ta).ptrTgt ht⟩
        refine ⟨m₂, .fragLive hl hpi hef, hI₂, hg₁.trans hg₂, fun q j hq hlq => ?_⟩
        rcases List.mem_cons.1 hq with hq | hq
        · cases hq; simp [(hg₁.trans hg₂).norm, hg₂.ptrAddr hadd₁]
        · exact hrev q j hq (by rw [hg₁.norm]; exact (hg₁.livePtr_iff _).2 hlq)
      · obtain ⟨m₁, hrd, hI₁, hg₁⟩ := hI.revealDead_exists hl
        obtain ⟨m₂, hef, hI₂, hg₂, hrev⟩ := exposeFrags_exists bs hI₁ fun q j hq => by
          obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
          exact ⟨t, (hg₁.memExt ta).ptrTgt ht⟩
        refine ⟨m₂, .fragDead hl hrd hef, hI₂, hg₁.trans hg₂, fun q j hq hlq => ?_⟩
        rcases List.mem_cons.1 hq with hq | hq
        · cases hq; exact absurd hlq hl
        · exact hrev q j hq (by rw [hg₁.norm]; exact (hg₁.livePtr_iff _).2 hlq)
    | undef | int _ =>
      obtain ⟨m₂, hef, hI₂, hg₂, hrev⟩ := exposeFrags_exists bs hI fun q j hq => hwf q j (by simp [hq])
      refine ⟨m₂, .other (by intro p i h; cases h) hef, hI₂, hg₂, fun q j hq hlq => ?_⟩
      rcases List.mem_cons.1 hq with hq | hq
      · cases hq
      · exact hrev q j hq hlq

/-- The source can reveal a live block at its target address, without
exposing it. -/
theorem reveal_exists (hI : MemInv ta m f) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    ∃ a m', ta b = some a ∧ Mem.Reveal m b m' a ∧ MemInv ta m' f ∧ Grow m m' ∧
      ∃ blk', m'.blocks b = some blk' ∧ blk'.addr = some a ∧ blk'.alive = true := by
  obtain ⟨a, ha⟩ := hI.ta_of_blocks hb
  cases hadd : blk.addr with
  | some a' =>
    have := hI.revealed b blk a' hb hadd
    rw [ha] at this; cases this
    exact ⟨a, m, ha, .known hb hal hadd, hI, Grow.refl m, blk, hb, hadd, hal⟩
  | none =>
    have hr := Mem.Reveal.fresh hb hal hadd (hI.validAddr hb hal ha)
    refine ⟨a, _, ha, hr, hI.grow (reveal_grow hr) (fun b' blk' a' h h' => ?_) (fun b' blk' h he => ?_),
      reveal_grow hr, _, Mem.update_self _ _ _, rfl, hal⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [Mem.update_self] at h; cases h; simp at h'; subst h'; exact ha
      · rw [Mem.update_ne _ _ hbb] at h; exact hI.revealed b' blk' a' h h'
    · by_cases hbb : b' = b
      · subst hbb; rw [Mem.update_self] at h; cases h; rfl
      · rw [Mem.update_ne _ _ hbb] at h; exact hI.exposed b' blk' h he

/-- Revealing the block of a live, well-formed pointer: the source can
reveal it at its target address. -/
theorem revealPtr_exists (hI : MemInv ta m f) {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t)
    (hl : Mem.LivePtr m p) :
    ∃ m', Mem.RevealPtr m p m' ∧ MemInv ta m' f ∧ Grow m m' ∧ m'.ptrAddr p = some t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := hp
    obtain ⟨blk₀, hb₀, hal⟩ := hl
    rw [hb] at hb₀; cases hb₀
    obtain ⟨a', m', hta', hR, hI', hg, blk', hb', hadd, hal'⟩ := hI.reveal_exists hb hal
    rw [hta] at hta'; cases hta'
    exact ⟨m', .blk hR, hI', hg, by simp [Mem.ptrAddr, hb', hal', hadd]⟩
  | addr a =>
    have hp : t = a.toNat := hp
    exact ⟨m, .addr, hI, Grow.refl m, by simp [Mem.ptrAddr, hp]⟩
  | amb b₁ b₂ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    obtain ⟨blk₀, hb₀, hal⟩ := hl
    rw [hb₂] at hb₀; cases hb₀
    obtain ⟨a', m', hta', hR, hI', hg, blk', hb', hadd, hal'⟩ := hI.reveal_exists hb₂ hal
    rw [hta] at hta'; cases hta'
    exact ⟨m', .amb hR, hI', hg, by simp [Mem.ptrAddr, hb', hal', hadd]⟩

/-- Whether block `b` of `m` has no recorded address. -/
def unplacedDead (m : Mem) (b : BlockId) : Bool :=
  match m.blocks b with
  | some blk => blk.addr.isNone
  | none => false

theorem countP_range_lt {p q : Nat → Bool} {b : Nat} :
    ∀ {N : Nat}, b < N → (∀ x, q x = true → p x = true) → p b = true → q b = false →
      (List.range N).countP q < (List.range N).countP p
  | 0, hb, _, _, _ => absurd hb (Nat.not_lt_zero _)
  | N + 1, hb, hqp, hp, hq => by
    have hle : ∀ M, (List.range M).countP q ≤ (List.range M).countP p := fun M =>
      List.countP_mono_left (fun x _ hx => hqp x hx)
    simp only [List.range_succ, List.countP_append, List.countP_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · have := countP_range_lt (N := N) hlt hqp hp hq
      have : (if q N = true then 1 else 0) ≤ (if p N = true then 1 else 0) := by
        cases hqN : q N
        · simp
        · simp [hqp N hqN]
      omega
    · simp [hp, hq]; exact Nat.lt_succ_of_le (hle _)

/-- **The source can resolve the shared bytes' fragments** at a
handover (`Mem.RevealShared`), each unplaced block, dead or live, at its
target address, keeping `MemInv` and growing the memory. -/
theorem revealShared_exists : ∀ (n : Nat) {m : Mem}, MemInv ta m f →
    (List.range m.next).countP (unplacedDead m) = n →
    ∃ m', Mem.RevealShared m m' ∧ MemInv ta m' f ∧ Grow m m'
  | n, m, hI, hn => by
    by_cases hR : m.SharedResolved
    · exact ⟨m, .done hR, hI, Grow.refl m⟩
    · have hR' : ∃ p, m.SharedFrag p ∧ ∃ b off sb blk, m.norm p = .blk b off sb ∧ m.blocks b = some blk ∧
          blk.addr.isSome = false := by
        apply Classical.byContradiction; intro hne; apply hR
        intro p hp b off sb blk h1 h2
        cases hs : blk.addr.isSome
        · exact absurd ⟨p, hp, b, off, sb, blk, h1, h2, hs⟩ hne
        · rfl
      obtain ⟨p, hsf, b, off, sb, blk, hnp, hb, hna⟩ := hR'
      have hna' : blk.addr = none := by simpa using hna
      -- The step places `b` at some address `a`, decreasing the count.
      have hdec : ∀ a, (List.range (m.update b { blk with addr := some a }).next).countP
          (unplacedDead (m.update b { blk with addr := some a })) < n := by
        intro a
        rw [← hn]
        show (List.range m.next).countP _ < _
        refine countP_range_lt (b := b) ((hI.alloc b).1 (by simp [hb])) (fun x hx => ?_)
          (by simp [unplacedDead, hb, hna']) (by simp [unplacedDead, Mem.update])
        by_cases e : x = b
        · subst e; simp [unplacedDead, Mem.update] at hx
        · simpa [unplacedDead, Mem.update, e] using hx
      cases hal : blk.alive with
      | false =>
        have hl : ¬ Mem.LivePtr m (m.norm p) := by
          rw [hnp]; rintro ⟨blk', hb', ha'⟩; rw [hb] at hb'; cases hb'; simp [hal] at ha'
        obtain ⟨m₁, hd, hI₁, hg₁⟩ := revealDead_exists hI hl
        rw [hnp] at hd
        obtain ⟨a, rfl⟩ : ∃ a, m₁ = m.update b { blk with addr := some a } := by
          cases hd with
          | known hb' _ ha => rw [hb] at hb'; cases hb'; rw [hna'] at ha; cases ha
          | none hb' => rw [hb] at hb'; cases hb'
          | other h => exact absurd rfl (h b off sb)
          | fresh hb' _ _ _ => rw [hb] at hb'; cases hb'; exact ⟨_, rfl⟩
        have hlt := hdec a
        obtain ⟨m', hr, hI', hg'⟩ := revealShared_exists _ hI₁ rfl
        exact ⟨m', .step hsf (by rw [hnp]; exact hd) hr, hI', hg₁.trans hg'⟩
      | true =>
        obtain ⟨a, m₁, -, hv, hI₁, hg₁, -⟩ := hI.reveal_exists hb hal
        obtain rfl : m₁ = m.update b { blk with addr := some a } := by
          cases hv with
          | known hb' _ ha => rw [hb] at hb'; cases hb'; rw [hna'] at ha; cases ha
          | fresh hb' _ _ _ => rw [hb] at hb'; cases hb'; rfl
        have hlt := hdec a
        obtain ⟨m', hr, hI', hg'⟩ := revealShared_exists _ hI₁ rfl
        exact ⟨m', .live hsf hnp hv hr, hI', hg₁.trans hg'⟩
termination_by n => n

/-- Reading pointer fragments as a pointer: the source can reveal every
live fragment's block at its target address, exposing none. -/
theorem revealFrags_exists : ∀ (bs : List AByte) {m : Mem}, MemInv ta m f →
    (∀ p j, (.frag p j : AByte) ∈ bs → ∃ t, PtrTgt ta m p t) →
    ∃ m', Mem.RevealFrags m bs m' ∧ MemInv ta m' f ∧ Grow m m'
  | [], m, hI, _ => ⟨m, .nil, hI, Grow.refl m⟩
  | x :: bs, m, hI, hwf => by
    cases x with
    | frag p i =>
      by_cases hl : Mem.LivePtr m (m.norm p)
      · obtain ⟨t, ht⟩ := hwf p i (by simp)
        obtain ⟨m₁, hpi, hI₁, hg₁, -⟩ := hI.revealPtr_exists ht.norm hl
        obtain ⟨m₂, hef, hI₂, hg₂⟩ := revealFrags_exists bs hI₁ fun q j hq => by
          obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
          exact ⟨t, (hg₁.memExt ta).ptrTgt ht⟩
        exact ⟨m₂, .fragLive hl hpi hef, hI₂, hg₁.trans hg₂⟩
      · obtain ⟨m₁, hrd, hI₁, hg₁⟩ := hI.revealDead_exists hl
        obtain ⟨m₂, hef, hI₂, hg₂⟩ := revealFrags_exists bs hI₁ fun q j hq => by
          obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
          exact ⟨t, (hg₁.memExt ta).ptrTgt ht⟩
        exact ⟨m₂, .fragDead hl hrd hef, hI₂, hg₁.trans hg₂⟩
    | undef | int _ =>
      obtain ⟨m₂, hef, hI₂, hg₂⟩ := revealFrags_exists bs hI fun q j hq => hwf q j (by simp [hq])
      exact ⟨m₂, .other (by intro p i h; cases h) hef, hI₂, hg₂⟩

end MemInv

/-! ### The exposure closure -/

/-- The number of unshared blocks. -/
def unshared (m : Mem) : Nat :=
  ((List.range m.next).filter fun b => match m.blocks b with
    | some blk => !blk.shared
    | none => false).length

theorem unshared_lt (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (he : blk.shared = false) :
    unshared (exposeM m b blk a true) < unshared m := by
  have hlt : b < m.next := (hI.alloc b).1 (by simp [hb])
  unfold unshared
  refine filter_length_lt _ _ _ (fun x _ hx => ?_) b (List.mem_range.2 hlt) (by simp [hb, he])
    (by simp [exposeM])
  by_cases hxb : x = b
  · subst hxb; simp [exposeM] at hx
  · simpa [exposeM, Mem.update, hxb] using hx

namespace MemInv

/-- The exposure closure exists, revealing every block it shares at its
target address. -/
theorem exposeClosure_exists (roots : List Val) {m : Mem} (hI : MemInv ta m f) :
    ∃ m', Mem.ExposeClosure roots m m' ∧ MemInv ta m' f ∧ Grow m m' := by
  by_cases hall : ∀ b blk, Mem.Reachable m roots b → m.blocks b = some blk → blk.shared = true
  · exact ⟨m, .done hall, hI, Grow.refl m⟩
  · have : ∃ b blk, Mem.Reachable m roots b ∧ m.blocks b = some blk ∧ blk.shared = false := by
      apply Classical.byContradiction; intro hne
      apply hall; intro b blk hr hb
      cases he : blk.shared
      · exact absurd ⟨b, blk, hr, hb, he⟩ hne
      · rfl
    obtain ⟨b, blk, hr, hb, he⟩ := this
    obtain ⟨blk₀, hb₀, hal⟩ := hr.1
    rw [hb] at hb₀; cases hb₀
    obtain ⟨a, ha⟩ := hI.ta_of_blocks hb
    have hE := hI.share_exposeM hb hal ha
    have hI₁ := hI.expose (sh := true) hb ha (fun _ => rfl)
    obtain ⟨m', hc, hI', hg⟩ := exposeClosure_exists roots hI₁
    exact ⟨m', .step (.mk hr hb he hE) hc, hI', (share_grow hE).trans hg⟩
termination_by unshared m
decreasing_by exact unshared_lt hI hb he

/-- Passing a value to the environment: the source can make the ABI
value the flat one (for a pointer, by exposing its block at its target
address). -/
theorem toAbi_exists (hI : MemInv ta m f) {T : Target} {t : CType} {v : Val} {n : Nat}
    {w : BitVec (8 * n)} {cs : Array Composite} {es} (hp8 : T.pointer.size = 8) (hn : scalarSize T es t = some n) (hr : ValRel ta m (8 * n) v w)
    (hv : (∃ k i, t = .int k ∧ v = .int i) ∨ (∃ q p, t = .pointer q ∧ v = .ptr p ∧ Mem.LivePtr m (m.norm p))) :
    ∃ m', ToAbi T cs es m t v m' (.mk (8 * n) w) ∧ MemInv ta m' f ∧ Grow m m' := by
  rcases hv with ⟨k, i, rfl, rfl⟩ | ⟨q, p, rfl, rfl, hl⟩
  · have hr : w = BitVec.ofInt (8 * n) i := hr
    subst hr
    exact ⟨m, .int hn, hI, Grow.refl m⟩
  · have h8 : n = 8 := by simp [scalarSize, hp8] at hn; omega
    subst h8
    obtain ⟨t, ht, rfl⟩ := hr
    obtain ⟨m', hpi, hI', hg, -⟩ := hI.ptrToInt_exists ht.norm hl
    exact ⟨m', .ptr hl hpi, hI', hg⟩

end MemInv

end VerifiedCC.Bridge
