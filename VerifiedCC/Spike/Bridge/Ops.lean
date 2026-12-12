/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Lemmas

/-!
# The memory bridge: exposure and the source's choices

Revealing and exposing blocks only grows the memory (`Grow`). The source
can always reveal a block at its target address (`Inv.validAddr`), so every
exposure the source needs (casts, reads of pointer bytes as integers, the
exposure closure at calls to and returns into the environment) can be made
to agree with the flat machine.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

/-- `m'` is `m` with more addresses revealed and more blocks exposed. -/
structure Grow (m m' : Mem) : Prop where
  next : m'.next = m.next
  clock : m'.clock = m.clock
  none_iff : ∀ b, m'.blocks b = none ↔ m.blocks b = none
  same : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    blk'.alive = blk.alive ∧ blk'.contents = blk.contents ∧ blk'.born = blk.born ∧
    blk'.died = blk.died ∧ (blk.exposed = true → blk'.exposed = true) ∧
    (∀ a, blk.addr = some a → blk'.addr = some a)
  amb : m'.ambChoice = m.ambChoice
  cons : m'.constraints = m.constraints
  /-- Shared blocks stay shared. -/
  shared : ∀ b blk, m.blocks b = some blk → blk.shared = true →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.shared = true

namespace Grow
variable {m m' m'' : Mem}

theorem refl (m : Mem) : Grow m m :=
  ⟨rfl, rfl, fun _ => Iff.rfl, fun _ blk h => ⟨blk, h, rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩, rfl, rfl,
    fun _ blk h hs => ⟨blk, h, hs⟩⟩

theorem trans (h₁ : Grow m m') (h₂ : Grow m' m'') : Grow m m'' where
  next := by rw [h₂.next, h₁.next]
  clock := by rw [h₂.clock, h₁.clock]
  none_iff b := (h₂.none_iff b).trans (h₁.none_iff b)
  same b blk h := by
    obtain ⟨blk', h', e1, e2, e3, e4, e5, e6, e7⟩ := h₁.same b blk h
    obtain ⟨blk'', h'', f1, f2, f3, f4, f5, f6, f7⟩ := h₂.same b blk' h'
    exact ⟨blk'', h'', f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5,
      fun h => f6 (e6 h), fun a h => f7 a (e7 a h)⟩
  amb := h₂.amb.trans h₁.amb
  cons := h₂.cons.trans h₁.cons
  shared b blk h hs := by
    obtain ⟨blk', h', hs'⟩ := h₁.shared b blk h hs
    exact h₂.shared b blk' h' hs'

theorem back (h : Grow m m') {b : BlockId} {blk' : Block} (hb : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧
    blk'.alive = blk.alive ∧ blk'.contents = blk.contents ∧ blk'.born = blk.born ∧
    blk'.died = blk.died ∧ (blk.exposed = true → blk'.exposed = true) ∧
    (∀ a, blk.addr = some a → blk'.addr = some a) := by
  cases hm : m.blocks b with
  | none => rw [(h.none_iff b).2 hm] at hb; cases hb
  | some blk =>
    obtain ⟨blk'', h'', rest⟩ := h.same b blk hm
    rw [hb] at h''; cases h''
    exact ⟨blk, rfl, rest⟩

theorem update_flags {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) {addr' : Option Nat}
    {e' : Bool} (haddr : ∀ a, blk.addr = some a → addr' = some a) (hexp : blk.exposed = true → e' = true)
    (s' : Bool := blk.shared) (hs : blk.shared = true → s' = true := by intro h; first | exact h | rfl) :
    Grow m (m.update b { blk with addr := addr', exposed := e', shared := s' }) where
  next := rfl
  clock := rfl
  none_iff b' := by
    by_cases hbb : b' = b
    · subst hbb; simp [hb]
    · simp [hbb]
  same b' blk' h := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨_, update_self _ _ _, rfl, rfl, rfl, rfl, rfl, hexp, haddr⟩
    · exact ⟨blk', by simp [hbb, h], rfl, rfl, rfl, rfl, rfl, id, fun _ => id⟩
  amb := rfl
  cons := rfl
  shared b' blk' h hsh := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨_, update_self _ _ _, hs hsh⟩
    · exact ⟨blk', by simp [hbb, h], hsh⟩

theorem memLe (h : Grow m m') (ta : TA) (lo : Nat) : MemLe ta ta lo m m' where
  ta_eq _ _ := rfl
  blk b blk hb := by
    obtain ⟨blk', h', hs, -, -, -, -, he, -⟩ := h.same b blk hb
    exact ⟨blk', h', hs, he⟩
  alive b blk _ hb ha _ _ := by
    obtain ⟨blk', h', -, hal, -⟩ := h.same b blk hb
    exact ⟨blk', h', by rw [hal, ha]⟩
  back b blk' _ hb ha _ := by
    obtain ⟨blk, h', -, hal, -⟩ := h.back hb
    exact Or.inl ⟨blk, h', by rw [← hal, ha]⟩

theorem isAlive_iff (h : Grow m m') (b : BlockId) : m'.isAlive b ↔ m.isAlive b := by
  constructor
  · rintro ⟨blk', h', ha⟩
    obtain ⟨blk, hb, -, hal, -⟩ := h.back h'
    exact ⟨blk, hb, by rw [← hal]; exact ha⟩
  · rintro ⟨blk, hb, ha⟩
    obtain ⟨blk', h', -, hal, -⟩ := h.same b blk hb
    exact ⟨blk', h', by rw [hal]; exact ha⟩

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
    obtain ⟨blk', h', hs, -⟩ := h.same b blk hb
    rw [h']; exact hs

theorem aliveB (h : Grow m m') (b : BlockId) : m'.aliveB b = m.aliveB b := by
  unfold Mem.aliveB
  cases hb : m.blocks b with
  | none => rw [(h.none_iff b).2 hb]
  | some blk =>
    obtain ⟨blk', h', -, hal, -⟩ := h.same b blk hb
    rw [h']; exact hal

/-- Exposure does not resolve ambiguities. -/
theorem norm (h : Grow m m') (p : Ptr) : m'.norm p = m.norm p := by
  cases p with
  | amb b₁ b₂ i => simp only [Mem.norm, h.amb, h.blockSize, h.aliveB]
  | _ => rfl

theorem ptrAddr (h : Grow m m') {p : Ptr} {x : Nat} (hp : m.ptrAddr p = some x) : m'.ptrAddr p = some x := by
  cases p with
  | blk b off =>
    simp only [Mem.ptrAddr] at hp ⊢
    cases hb : m.blocks b with
    | none => rw [hb] at hp; cases hp
    | some blk =>
      rw [hb] at hp
      obtain ⟨blk', h', -, hal, -, -, -, -, ha⟩ := h.same b blk hb
      rw [h']; dsimp only at hp ⊢; rw [hal]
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
      obtain ⟨blk', h', -, hal, -, -, -, -, ha⟩ := h.same b blk hb
      rw [h']; dsimp only at hp ⊢; rw [hal]
      split at hp
      · rw [ite_eq_left ‹_›]; exact ha x hp
      · cases hp

end Grow

theorem update_update (m : Mem) (b : BlockId) (x y : Block) : (m.update b x).update b y = m.update b y := by
  simp only [Mem.update]
  congr 1
  funext b'
  split <;> rfl

theorem reveal_grow {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) : Grow m m' := by
  cases h with
  | known => exact Grow.refl m
  | @fresh blk _ hb _ hnone _ =>
    exact Grow.update_flags (addr' := some a) (e' := blk.exposed) hb (by simp [hnone]) id

theorem expose_grow {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) : Grow m m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    exact (reveal_grow hr).trans (Grow.update_flags (addr' := blk.addr) (e' := true) hb (fun _ h => h) (fun _ => rfl))

theorem share_grow {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Share m b m' a) : Grow m m' := by
  cases h with
  | @mk m₁ blk _ hr hb =>
    exact (reveal_grow hr).trans
      (Grow.update_flags (addr' := blk.addr) (e' := true) hb (fun _ h => h) (fun _ => rfl) true)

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

theorem exposeFrags_grow {m m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags m bs m') : Grow m m' := by
  induction h with
  | nil => exact Grow.refl _
  | fragLive _ hp _ ih => exact (ptrToInt_grow hp).trans ih
  | fragDead _ _ ih => exact ih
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
  | fragDead _ _ ih => exact ih
  | other _ _ ih => exact ih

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

variable {ta : TA} {lo top sp : Nat} {m : Mem} {f : FMem}

namespace Inv

theorem grow (hI : Inv ta lo top sp m f) {m' : Mem} (hg : Grow m m')
    (hrev : ∀ b blk' a, m'.blocks b = some blk' → blk'.addr = some a → ta b = some a)
    (hexp : ∀ b blk', m'.blocks b = some blk' → blk'.exposed = true → blk'.addr.isSome) :
    Inv ta lo top sp m' f := by
  have hle := hg.memLe ta 0
  constructor
  · intro b
    rw [hg.next, ← hI.alloc b]
    have := hg.none_iff b
    cases h : m'.blocks b <;> cases h' : m.blocks b <;> simp_all
  · intro b blk' h
    obtain ⟨blk, hb, hs, -⟩ := hg.back h
    rw [hs]; exact hI.placed b blk hb
  · exact hrev
  · exact hexp
  · intro b b' blk₁ blk₂ a a' hne h₁ h₂ hta hta' hov
    obtain ⟨c₁, hc₁, hs₁, -, -, hb₁, hd₁, -⟩ := hg.back h₁
    obtain ⟨c₂, hc₂, hs₂, -, -, hb₂, hd₂, -⟩ := hg.back h₂
    rw [hs₁, hs₂]
    exact hI.disjoint b b' c₁ c₂ a a' hne hc₁ hc₂ hta hta' (by
      unfold Overlap at hov ⊢; rw [← hb₁, ← hd₁, ← hb₂, ← hd₂]; exact hov)
  · intro b blk' a i h hal hta hi
    obtain ⟨blk, hb, hs, ha, hc, -⟩ := hg.back h
    rw [hs] at hi; rw [ha] at hal
    obtain ⟨w, hw, hr⟩ := hI.contents b blk a i hb hal hta hi
    exact ⟨w, hw, by rw [hc]; exact hle.byteRel hr⟩
  · intro b blk' h
    obtain ⟨blk, hb, -, -, -, hbo, -⟩ := hg.back h
    rw [hbo, hg.clock]; exact hI.born b blk hb
  · intro b blk' d h hd
    obtain ⟨blk, hb, -, -, -, -, hdi, -⟩ := hg.back h
    rw [hg.clock]; exact hI.died b blk d hb (by rw [← hdi]; exact hd)
  · intro b blk' h
    obtain ⟨blk, hb, -, hal, -, -, hdi, -⟩ := hg.back h
    rw [hal, hdi]; exact hI.aliveIff b blk hb
  · exact hI.mapped
  · intro b blk' a h hal hta
    obtain ⟨blk, hb, hs, ha, -⟩ := hg.back h
    rw [hs]; exact hI.stackFree b blk a hb (by rw [← ha]; exact hal) hta
  · intro b blk' a h hta hz
    obtain ⟨blk, hb, hs, -⟩ := hg.back h
    exact hI.zeroSize b blk a hb hta (by rw [← hs]; exact hz)
  · exact hI.loLe
  · exact hle.cons hg.cons hI.cons

/-- Every block at its target address: a placement consistent with the
source memory (the flat machine's comparisons are real). -/
theorem consistent (hI : Inv ta lo top sp m f) : Mem.Consistent m (taTot ta) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' h1 h2 => ?_, fun c hc => ?_⟩
  · obtain ⟨a, ha, h8, hpos, hlt⟩ := hI.placed b blk hb
    simp only [taTot, ha, Option.getD_some]
    exact ⟨h8, hpos, hlt, fun a' hadd => by
      have := hI.revealed b blk a' hb hadd; rw [ha] at this; cases this; rfl⟩
  · obtain ⟨a, ha, -⟩ := hI.placed b blk hb
    obtain ⟨a', ha', -⟩ := hI.placed b' blk' hb'
    simp only [taTot, ha, ha', Option.getD_some]
    exact hI.disjoint b b' blk blk' a a' hne hb hb' ha ha' ⟨h1, h2⟩
  · obtain ⟨t₁, t₂, h₁, h₂, h₃⟩ := hI.cons c hc
    rw [h₁.locOf, h₂.locOf]; exact h₃

theorem validAddr (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) : Mem.ValidAddr m b blk a := by
  obtain ⟨a', ha', h8, hpos, hlt⟩ := hI.placed b blk hb
  rw [ha] at ha'; cases ha'
  refine ⟨h8, hpos, hlt, fun b' blk' a' hne hb' hadd hov => ?_, taTot ta, hI.consistent, by simp [taTot, ha]⟩
  have hta' := hI.revealed b' blk' a' hb' hadd
  have hd := (hI.aliveIff b blk hb).1 hal
  have := hI.disjoint b b' blk blk' a a' (Ne.symm hne) hb hb' ha hta' (by
    simp only [Overlap, hd]; exact ⟨hov, trivial⟩)
  exact this

theorem expose_exposeM (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) :
    Mem.Expose m b (exposeM m b blk a) a := by
  cases hadd : blk.addr with
  | none =>
    have hr := Mem.Reveal.fresh hb hal hadd (hI.validAddr hb hal ha)
    have := Mem.Expose.mk (blk := { blk with addr := some a }) hr (update_self _ _ _)
    rwa [update_update] at this
  | some a' =>
    have := hI.revealed b blk a' hb hadd
    rw [ha] at this; cases this
    have := Mem.Expose.mk (blk := blk) (Mem.Reveal.known hb hal hadd) hb
    have e : ({ blk with exposed := true } : Block) = { blk with addr := some a, exposed := true } := by
      cases blk; simp_all
    rw [e] at this; exact this

theorem share_shareM (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) :
    Mem.Share m b (exposeM m b blk a true) a := by
  cases hadd : blk.addr with
  | none =>
    have hr := Mem.Reveal.fresh hb hal hadd (hI.validAddr hb hal ha)
    have := Mem.Share.mk (blk := { blk with addr := some a }) hr (update_self _ _ _)
    rwa [update_update] at this
  | some a' =>
    have := hI.revealed b blk a' hb hadd
    rw [ha] at this; cases this
    have := Mem.Share.mk (blk := blk) (Mem.Reveal.known hb hal hadd) hb
    have e : ({ blk with exposed := true, shared := true } : Block) =
        { blk with addr := some a, exposed := true, shared := true } := by
      cases blk; simp_all
    rw [e] at this; exact this

/-- The source can expose a live block at its target address. -/
theorem expose_exists (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    ∃ a m', ta b = some a ∧ Mem.Expose m b m' a ∧ Inv ta lo top sp m' f ∧ Grow m m' ∧
      ∃ blk', m'.blocks b = some blk' ∧ blk'.addr = some a ∧ blk'.exposed = true ∧ blk'.alive = true := by
  obtain ⟨a, ha⟩ := hI.ta_of_blocks hb
  have hm := hI.expose_exposeM hb hal ha
  exact ⟨a, _, ha, hm, hI.expose hb ha, expose_grow hm, _, update_self _ _ _, rfl, rfl, hal⟩

end Inv

/-! ### Pointer targets -/

theorem PtrTgt.unique {p : Ptr} {t t' : Nat} (h : PtrTgt ta m p t) (h' : PtrTgt ta m p t') : t = t' := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := h
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := h'
    rw [hta] at hta'; cases hta'; rfl
  | addr => rw [h, h']
  | amb b₁ b₂ =>
    obtain ⟨-, -, -, -, -, -, hta, -⟩ := h
    obtain ⟨-, -, -, -, -, -, hta', -⟩ := h'
    rw [hta] at hta'; cases hta'; rfl

namespace Inv

/-- A revealed address is the target address. -/
theorem ptrAddr_eq (hI : Inv ta lo top sp m f) {p : Ptr} {t x : Nat} (hp : PtrTgt ta m p t)
    (hx : m.ptrAddr p = some x) : x = t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
    simp only [Mem.ptrAddr, hb] at hx
    split at hx
    · cases hadd : blk.addr with
      | none => rw [hadd] at hx; cases hx
      | some a' =>
        rw [hadd] at hx; simp at hx
        have := hI.revealed b blk a' hb hadd
        rw [hta] at this; cases this; omega
    · cases hx
  | addr => simp [Mem.ptrAddr] at hx; rw [hp, hx]
  | amb b₁ b₂ _ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    simp only [Mem.ptrAddr, hb₂] at hx
    split at hx
    · have := hI.revealed b₂ blk₂ x hb₂ hx
      rw [hta] at this; cases this; rfl
    · cases hx

/-- An ambiguous pointer's address is revealed while it is live. -/
theorem ptrAddr_amb (hI : Inv ta lo top sp m f) {b₁ b₂ : BlockId} {i t : Nat} (hp : PtrTgt ta m (.amb b₁ b₂ i) t)
    (hl : Mem.LivePtr m (.amb b₁ b₂ i)) : m.ptrAddr (.amb b₁ b₂ i) = some t := by
  obtain ⟨-, blk₂, -, -, hb₂, -, hta, -, -, he⟩ := hp
  obtain ⟨blk, hb, hal⟩ := hl
  rw [hb₂] at hb; cases hb
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hI.exposed b₂ blk₂ hb₂ he)
  have := hI.revealed b₂ blk₂ x hb₂ hx
  rw [hta] at this; cases this
  simp [Mem.ptrAddr, hb₂, hal, hx]

/-- Casting a live, well-formed pointer to an integer: the source can choose
the target address. -/
theorem ptrToInt_exists (hI : Inv ta lo top sp m f) {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t)
    (hl : Mem.LivePtr m p) :
    ∃ m', Mem.PtrToInt m p m' (BitVec.ofNat 64 t) ∧ Inv ta lo top sp m' f ∧ Grow m m' ∧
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
    rw [hp, ofNat_toNat_bv]; exact .addr
  | amb b₁ b₂ =>
    have hp' := hp
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    obtain ⟨blk₀, hb₀, hal⟩ := hl
    rw [hb₂] at hb₀; cases hb₀
    obtain ⟨a', m', hta', hE, hI', hg, blk', hb', hadd, -, hal'⟩ := hI.expose_exists hb₂ hal
    rw [hta] at hta'; cases hta'
    exact ⟨m', .amb hE, hI', hg, by simp [Mem.ptrAddr, hb', hal', hadd]⟩

/-- Reading pointer fragments as integers: the source can expose every live
fragment's block at its target address. -/
theorem exposeFrags_exists : ∀ (bs : List AByte) {m : Mem}, Inv ta lo top sp m f →
    (∀ p j, AByte.frag p j ∈ bs → ∃ t, PtrTgt ta m p t) →
    ∃ m', Mem.ExposeFrags m bs m' ∧ Inv ta lo top sp m' f ∧ Grow m m' ∧
      ∀ p j, AByte.frag p j ∈ bs → Mem.LivePtr m (m.norm p) → (m'.ptrAddr (m'.norm p)).isSome
  | [], m, hI, _ => ⟨m, .nil, hI, Grow.refl m, fun _ _ h => by simp at h⟩
  | x :: bs, m, hI, hwf => by
    cases x with
    | frag p i =>
      by_cases hl : Mem.LivePtr m (m.norm p)
      · obtain ⟨t, ht⟩ := hwf p i (by simp)
        obtain ⟨m₁, hpi, hI₁, hg₁, hadd₁⟩ := hI.ptrToInt_exists ht.norm hl
        obtain ⟨m₂, hef, hI₂, hg₂, hrev⟩ := exposeFrags_exists bs hI₁ fun q j hq => by
          obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
          exact ⟨t, (hg₁.memLe ta 0).ptrTgt ht⟩
        refine ⟨m₂, .fragLive hl hpi hef, hI₂, hg₁.trans hg₂, fun q j hq hlq => ?_⟩
        rcases List.mem_cons.1 hq with hq | hq
        · cases hq; simp [(hg₁.trans hg₂).norm, hg₂.ptrAddr hadd₁]
        · exact hrev q j hq (by rw [hg₁.norm]; exact (hg₁.livePtr_iff _).2 hlq)
      · obtain ⟨m₂, hef, hI₂, hg₂, hrev⟩ := exposeFrags_exists bs hI fun q j hq => hwf q j (by simp [hq])
        refine ⟨m₂, .fragDead hl hef, hI₂, hg₂, fun q j hq hlq => ?_⟩
        rcases List.mem_cons.1 hq with hq | hq
        · cases hq; exact absurd hlq hl
        · exact hrev q j hq hlq
    | undef | int _ =>
      obtain ⟨m₂, hef, hI₂, hg₂, hrev⟩ := exposeFrags_exists bs hI fun q j hq => hwf q j (by simp [hq])
      refine ⟨m₂, .other (by intro p i h; cases h) hef, hI₂, hg₂, fun q j hq hlq => ?_⟩
      rcases List.mem_cons.1 hq with hq | hq
      · cases hq
      · exact hrev q j hq hlq

/-- The source can reveal a live block at its target address, without
exposing it. -/
theorem reveal_exists (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    ∃ a m', ta b = some a ∧ Mem.Reveal m b m' a ∧ Inv ta lo top sp m' f ∧ Grow m m' ∧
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
      reveal_grow hr, _, update_self _ _ _, rfl, hal⟩
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at h; cases h; simp at h'; subst h'; exact ha
      · rw [update_ne _ _ hbb] at h; exact hI.revealed b' blk' a' h h'
    · by_cases hbb : b' = b
      · subst hbb; rw [update_self] at h; cases h; rfl
      · rw [update_ne _ _ hbb] at h; exact hI.exposed b' blk' h he

/-- Revealing the block of a live, well-formed pointer: the source can
reveal it at its target address. -/
theorem revealPtr_exists (hI : Inv ta lo top sp m f) {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t)
    (hl : Mem.LivePtr m p) :
    ∃ m', Mem.RevealPtr m p m' ∧ Inv ta lo top sp m' f ∧ Grow m m' ∧ m'.ptrAddr p = some t := by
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

/-- Reading pointer fragments as a pointer: the source can reveal every
live fragment's block at its target address, exposing none. -/
theorem revealFrags_exists : ∀ (bs : List AByte) {m : Mem}, Inv ta lo top sp m f →
    (∀ p j, AByte.frag p j ∈ bs → ∃ t, PtrTgt ta m p t) →
    ∃ m', Mem.RevealFrags m bs m' ∧ Inv ta lo top sp m' f ∧ Grow m m'
  | [], m, hI, _ => ⟨m, .nil, hI, Grow.refl m⟩
  | x :: bs, m, hI, hwf => by
    cases x with
    | frag p i =>
      by_cases hl : Mem.LivePtr m (m.norm p)
      · obtain ⟨t, ht⟩ := hwf p i (by simp)
        obtain ⟨m₁, hpi, hI₁, hg₁, -⟩ := hI.revealPtr_exists ht.norm hl
        obtain ⟨m₂, hef, hI₂, hg₂⟩ := revealFrags_exists bs hI₁ fun q j hq => by
          obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
          exact ⟨t, (hg₁.memLe ta 0).ptrTgt ht⟩
        exact ⟨m₂, .fragLive hl hpi hef, hI₂, hg₁.trans hg₂⟩
      · obtain ⟨m₂, hef, hI₂, hg₂⟩ := revealFrags_exists bs hI fun q j hq => hwf q j (by simp [hq])
        exact ⟨m₂, .fragDead hl hef, hI₂, hg₂⟩
    | undef | int _ =>
      obtain ⟨m₂, hef, hI₂, hg₂⟩ := revealFrags_exists bs hI fun q j hq => hwf q j (by simp [hq])
      exact ⟨m₂, .other (by intro p i h; cases h) hef, hI₂, hg₂⟩

end Inv

/-! ### The exposure closure -/

/-- The number of unshared blocks. -/
def unexposed (m : Mem) : Nat :=
  ((List.range m.next).filter fun b => match m.blocks b with
    | some blk => !blk.shared
    | none => false).length

theorem reachable_alive {m : Mem} {roots : List Val} {b : BlockId} (h : Mem.Reachable m roots b) :
    m.isAlive b := h.1

theorem unexposed_lt (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (he : blk.shared = false) :
    unexposed (Inv.exposeM m b blk a true) < unexposed m := by
  have hlt : b < m.next := (hI.alloc b).1 (by simp [hb])
  unfold unexposed
  refine filter_length_lt _ _ _ (fun x _ hx => ?_) b (List.mem_range.2 hlt) (by simp [hb, he])
    (by simp [Inv.exposeM])
  by_cases hxb : x = b
  · subst hxb; simp [Inv.exposeM] at hx
  · simpa [Inv.exposeM, hxb] using hx

namespace Inv

/-- The exposure closure exists, revealing every block it shares at its target address. -/
theorem exposeClosure_exists (roots : List Val) {m : Mem} (hI : Inv ta lo top sp m f) :
    ∃ m', Mem.ExposeClosure roots m m' ∧ Inv ta lo top sp m' f ∧ Grow m m' := by
  by_cases hall : ∀ b blk, Mem.Reachable m roots b → m.blocks b = some blk → blk.shared = true
  · exact ⟨m, .done hall, hI, Grow.refl m⟩
  · have : ∃ b blk, Mem.Reachable m roots b ∧ m.blocks b = some blk ∧ blk.shared = false := by
      apply Classical.byContradiction; intro hne
      apply hall; intro b blk hr hb
      cases he : blk.shared
      · exact absurd ⟨b, blk, hr, hb, he⟩ hne
      · rfl
    obtain ⟨b, blk, hr, hb, he⟩ := this
    obtain ⟨blk₀, hb₀, hal⟩ := reachable_alive hr
    rw [hb] at hb₀; cases hb₀
    obtain ⟨a, ha⟩ := hI.ta_of_blocks hb
    have hE := hI.share_shareM hb hal ha
    have hI₁ := hI.expose (sh := true) hb ha
    obtain ⟨m', hc, hI', hg⟩ := exposeClosure_exists roots hI₁
    exact ⟨m', .step (.mk hr hb he hE) hc, hI', (share_grow hE).trans hg⟩
termination_by unexposed m
decreasing_by exact unexposed_lt hI hb he

end Inv

/-- The exposure closure only grows the memory. -/
theorem exposeClosure_grow {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m') : Grow m m' := by
  induction h with
  | done => exact Grow.refl _
  | step hs _ ih => cases hs with | mk _ _ _ hS => exact (share_grow hS).trans ih

/-- The exposure closure does nothing when every reachable block is already shared. -/
theorem exposeClosure_eq {roots : List Val} {m m' : Mem}
    (hc : ∀ b blk, Mem.Reachable m roots b → m.blocks b = some blk → blk.shared = true)
    (h : Mem.ExposeClosure roots m m') : m' = m := by
  cases h with
  | done => rfl
  | step hs _ => cases hs with | mk hr hb hsh _ => rw [hc _ _ hr hb] at hsh; cases hsh

/-! ### Values passed to the environment -/

theorem toAbi_spec {m m' : Mem} {vs : List Val} {is : List (BitVec 64)} (h : ToAbi m vs m' is) :
    (∀ v ∈ vs, v ≠ .undef ∧ ∀ bs, v ≠ .mixed bs) ∧ (∀ p, Val.ptr p ∈ vs → Mem.LivePtr m (m.norm p)) := by
  induction h with
  | nil => simp
  | int _ ih =>
    refine ⟨fun v hv => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · exact ih.1 v hv
    · rcases List.mem_cons.1 hp with hp | hp
      · cases hp
      · exact ih.2 p hp
  | ptr hpi _ ih =>
    refine ⟨fun v hv => ?_, fun p hp => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · exact ih.1 v hv
    · rcases List.mem_cons.1 hp with hp | hp
      · cases hp; exact ptrToInt_live hpi
      · have := ih.2 p hp
        rw [(ptrToInt_grow hpi).norm] at this
        exact ((ptrToInt_grow hpi).livePtr_iff _).1 this

theorem Inv.toAbi_exists : ∀ (vs : List Val) (ws : List (BitVec 64)) {m : Mem}, Inv ta lo top sp m f →
    LRel (ValRel ta m) vs ws → (∀ v ∈ vs, v ≠ .undef ∧ ∀ bs, v ≠ .mixed bs) → (∀ p, Val.ptr p ∈ vs → Mem.LivePtr m (m.norm p)) →
    ∃ m', ToAbi m vs m' ws ∧ Inv ta lo top sp m' f ∧ Grow m m'
  | [], [], m, hI, _, _, _ => ⟨m, .nil, hI, Grow.refl m⟩
  | v :: vs, w :: ws, m, hI, hr, hu, hl => by
    cases hr with
    | cons hvw hr =>
      cases v with
      | undef => exact absurd rfl (hu _ (by simp)).1
      | mixed bs => exact absurd rfl ((hu _ (by simp)).2 bs)
      | int v =>
        cases hvw
        obtain ⟨m', h, hI', hg⟩ := Inv.toAbi_exists vs ws hI hr (fun v hv => hu v (by simp [hv]))
          (fun p hp => hl p (by simp [hp]))
        exact ⟨m', .int h, hI', hg⟩
      | ptr p =>
        obtain ⟨t, ht, rfl⟩ := hvw
        obtain ⟨m₁, hpi, hI₁, hg₁, -⟩ := hI.ptrToInt_exists ht.norm (hl p (by simp))
        obtain ⟨m', h, hI', hg⟩ := Inv.toAbi_exists vs ws hI₁
          (hr.imp fun _ _ h => (hg₁.memLe ta 0).valRel h) (fun v hv => hu v (by simp [hv]))
          (fun q hq => by rw [hg₁.norm]; exact (hg₁.livePtr_iff _).2 (hl q (by simp [hq])))
        exact ⟨m', .ptr hpi h, hI', hg₁.trans hg⟩
  | [], _ :: _, _, _, hr, _, _ => by cases hr
  | _ :: _, [], _, _, hr, _, _ => by cases hr

end VerifiedCC.Spike.Bridge
