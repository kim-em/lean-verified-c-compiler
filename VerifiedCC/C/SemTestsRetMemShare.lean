/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Bridge.Basic
import VerifiedCC.C.SemTestsStructAbi

/-!
# Tests: the resource fallback of a result returned in memory

`Step.retOutMem` stores a structure result into the caller's result
object (`Mem.StoreAgg`), exposes the stored pointer fragments
(`Mem.ExposeFrags`), converts the object's address (`ToAbi`) and shares
what the environment can reach (`Mem.ExposeClosure`). Its fallback
`Step.retOutMemShareUB` is undefined where no exposure has a
continuation that both converts the address and completes the sharing,
or where some exposure has none (restriction 1 (b), issue #309;
docs/C-SEMANTICS.md, `c17-1445-1`).

* **The fallback's second case needs the address space to have run
  out** (`shareUB_needs_exhaustion`): while the memory after the store has a
  bounded consistent placement (`Mem.Consistent`, `Mem.Bounded`), every
  exposure of the stored bytes leads to a conversion of the address and
  a sharing closure, whatever the roots and the distinct live blocks
  freed (`LiveDistinct`), given the invariant `MInv` before the store
  and a nonempty result. In two stages: each fresh reveal of the
  exposure takes its address from a placement that counts, which is
  bounded since a bounded one exists, and keeps that placement (not
  necessarily the one given before the exposure); then the conversion
  and the closure follow the placement the exposure kept: the
  conversion exposes the result object, freeing only ends lifetimes, and
  the closure shares one more of the finitely many blocks at each step.
  So, when some exposure exists, neither disjunct of the fallback's
  premise holds (`shareUB_premise_false`); with none, the first holds.
* **A return with room takes `Step.retOutMem`, and is not undefined**
  (`retOutMem_room`): a hand-built return of `s` of `SemTestsRetMem`,
  24 zero bytes into the environment's object at 4096, already shared
  and exposed, stores them, converts the address (setting an exposure
  flag already set) and completes an already-satisfied closure
  (`ExposeClosure.done`); no return rule takes it to `.wrong`, with any
  label, since the
  fallback's premise fails for every padding choice (`PadStore`) and
  store, by the placement of `s` at 64 and the object at 4096
  (`plGood`). With integer bytes and no fragments, the identity is an
  exposure (`exposeFrags_ints` gives that witness).
-/

namespace VerifiedCC.C.SemTestsRetMemShare

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Proof.CStep
open VerifiedCC.C.SemTestsRetMem

variable (log : List Event)

/-! ### Bounded placements along the return -/

/-- `m` has a bounded consistent placement. -/
def HasBound (m : Mem) : Prop := ∃ pl, Mem.Consistent m pl ∧ Mem.Bounded m pl

/-- Changing one block's contents and flags, not its skeleton or
address, keeps a bounded consistent placement. -/
theorem cb_update {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk blk' : Block}
    (hc : Mem.Consistent m pl) (hbd : Mem.Bounded m pl) (hb : m.blocks b = some blk)
    (hs : SameSkel blk blk') (ha : blk'.addr = blk.addr) :
    Mem.Consistent (m.update b blk') pl ∧ Mem.Bounded (m.update b blk') pl := by
  refine ⟨consistent_of hc (fun b' x hx => ?_) (fun b' x hx a' ha' => ?_) (fun b' x hx a' ha' => ?_) hc.2.2,
    fun b' x hx => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx
      exact ⟨blk, hb, hs.1, hs.2.1, hs.2.2.2.1, .inl hs.2.2.2.2.1⟩
    · rw [update_ne _ _ hbb] at hx; exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; exact (hc.1 _ _ hb).2.2.2 a' (ha.symm.trans ha')
    · rw [update_ne _ _ hbb] at hx; exact (hc.1 b' x hx).2.2.2 a' ha'
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; rw [hs.1]; exact fit_of_consistent hc hb (ha.symm.trans ha')
    · rw [update_ne _ _ hbb] at hx; exact fit_of_consistent hc hx ha'
  · by_cases hbb : b' = b
    · subst hbb; rw [update_self] at hx; cases hx; rw [hs.1]; exact hbd _ _ hb
    · rw [update_ne _ _ hbb] at hx; exact hbd _ _ hx

/-- A store of a structure keeps every bounded consistent placement. -/
theorem cb_storeAgg {m m₁ : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : m.StoreAgg n al p bs b off m₁) {pl : BlockId → Nat} (hc : Mem.Consistent m pl) (hbd : Mem.Bounded m pl) :
    Mem.Consistent m₁ pl ∧ Mem.Bounded m₁ pl := by
  cases h with
  | @mk blk _ hb _ _ =>
    have hc' : Mem.Consistent (m.commit p true) pl := by
      unfold Mem.commit; split
      · split <;> exact hc
      · exact hc
    have hbd' : Mem.Bounded (m.commit p true) pl := fun b' x hx => hbd b' x (by rwa [commit_blocks] at hx)
    exact cb_update (blk := blk) (blk' := Mem.setBytes blk off bs) hc' hbd' (by rw [commit_blocks]; exact hb)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl

theorem hasBound_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) (hx : HasBound m) :
    HasBound m' := by
  cases h with
  | mk hr hb =>
    obtain ⟨pl, hc, hbd⟩ := reveal_keeps_bounded hr hx
    exact ⟨pl, cb_update hc hbd hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl⟩

theorem hasBound_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m q m' v) (hx : HasBound m) :
    HasBound m' := by
  cases h with
  | blk _ _ he => exact hasBound_expose he hx
  | addr => exact hx
  | amb he => exact hasBound_expose he hx

/-- A dead block's fresh address is its position in a placement that
counts (`DeadAddr`), so bounded when a bounded one exists. -/
theorem hasBound_revealDead {m m' : Mem} {q : Ptr} (h : Mem.RevealDead m q m') (hx : HasBound m) : HasBound m' := by
  cases h with
  | known => exact hx
  | none => exact hx
  | other => exact hx
  | fresh hb _ _ hv =>
    obtain ⟨-, -, hlt, pl, hP, hpl⟩ := hv
    exact ⟨pl, consistent_reveal hP.1 hb hpl hlt, bounded_reveal (hP.2 hx) hb⟩

/-- **The exposure of the stored fragments keeps a bounded consistent
placement**: every fresh reveal, of a live or a dead block, takes an
address from a placement that counts (`ValidAddr`, `DeadAddr`), which is
bounded when a bounded one exists (`Mem.Placement`). -/
theorem hasBound_exposeFrags {m m' : Mem} {bs : List AByte} (h : m.ExposeFrags bs m') (hx : HasBound m) :
    HasBound m' := by
  induction h with
  | nil => exact hx
  | fragLive _ hp _ ih => exact ih (hasBound_ptrToInt hp hx)
  | fragDead _ hd _ ih => exact ih (hasBound_revealDead hd hx)
  | other _ _ ih => exact ih hx

/-- Freeing a live block that has not died keeps a bounded consistent
placement: its lifetime only ends. -/
theorem cb_free {m : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block}
    (hc : Mem.Consistent m pl) (hbd : Mem.Bounded m pl) (hb : m.blocks b = some blk) (hd : blk.died = none) :
    Mem.Consistent (m.free b blk) pl ∧ Mem.Bounded (m.free b blk) pl := by
  refine ⟨consistent_of hc (fun b' x hx => ?_) (fun b' x hx a ha => ?_) (fun b' x hx a ha => ?_) hc.2.2,
    fun b' x hx => ?_⟩
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact ⟨blk, hb, rfl, rfl, rfl, .inr hd⟩
    · exact ⟨x, hx, rfl, rfl, rfl, .inl rfl⟩
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact (hc.1 _ blk hb).2.2.2 a ha
    · exact (hc.1 b' x hx).2.2.2 a ha
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact fit_of_consistent hc hb ha
    · exact fit_of_consistent hc hx ha
  · rw [free_blocks] at hx
    split at hx
    · cases hx; rename_i e; subst e; exact hbd _ blk hb
    · exact hbd _ x hx

/-- **Freeing distinct live blocks keeps a bounded consistent
placement.** -/
theorem cb_freeAll : ∀ (bs : List BlockId) {m : Mem} {pl : BlockId → Nat}, MInv m → LiveDistinct m bs →
    Mem.Consistent m pl → Mem.Bounded m pl → Mem.Consistent (m.freeAll bs) pl ∧ Mem.Bounded (m.freeAll bs) pl
  | [], _, _, _, _, hc, hbd => ⟨hc, hbd⟩
  | b :: bs, m, _, hw, ⟨hnd, hal⟩, hc, hbd => by
    obtain ⟨blk, hb, ha⟩ := hal b (List.mem_cons_self ..)
    have hf : m.freeAll (b :: bs) = (m.free b blk).freeAll bs := by simp [Mem.freeAll, hb]
    rw [hf]
    obtain ⟨hw', hother⟩ := free_pres hw hb ha
    have hnd' := List.nodup_cons.1 hnd
    have hld : LiveDistinct (m.free b blk) bs := ⟨hnd'.2, fun x hx => by
      obtain ⟨y, hy, hya⟩ := hal x (List.mem_cons_of_mem _ hx)
      exact ⟨y, hother x y (fun e => hnd'.1 (e ▸ hx)) hy, hya⟩⟩
    obtain ⟨hc', hbd'⟩ := cb_free hc hbd hb (hw.died b blk hb ha)
    exact cb_freeAll bs hw' hld hc' hbd'

/-! ### The sharing closure exists under a bounded placement -/

/-- The number of unshared blocks below `next`. -/
def unshared (m : Mem) : Nat :=
  ((List.range m.next).filter fun b => match m.blocks b with
    | some blk => !blk.shared
    | none => false).length

/-- **The sharing closure exists in a memory with a bounded consistent
placement** (and the invariant `MInv`: blocks below `next`, live blocks
not dead): each step reveals a reachable unshared block at its position
in the placement (`reveal_exists_of_bounded`), keeping the placement,
and shares it, one fewer of the finitely many unshared blocks. -/
theorem closure_exists (roots : List Val) (pl : BlockId → Nat) {m : Mem} (hw : MInv m)
    (hc : Mem.Consistent m pl) (hbd : Mem.Bounded m pl) : ∃ m', m.ExposeClosure roots m' := by
  by_cases hall : ∀ b blk, Mem.Reachable m roots b → m.blocks b = some blk → blk.shared = true
  · exact ⟨m, .done hall⟩
  · have : ∃ b blk, Mem.Reachable m roots b ∧ m.blocks b = some blk ∧ blk.shared = false := by
      apply Classical.byContradiction; intro hne
      apply hall; intro b blk hr hb
      cases he : blk.shared
      · exact absurd ⟨b, blk, hr, hb, he⟩ hne
      · rfl
    obtain ⟨b, blk, hr, hb, he⟩ := this
    obtain ⟨blk₀, hb₀, hal⟩ := hr.1
    rw [hb] at hb₀; cases hb₀
    obtain ⟨m₁, a, hR, hc₁, hbd₁⟩ := reveal_exists_of_bounded hc hbd hb hal (hw.died b blk hb hal)
    obtain ⟨x, x', hx, hx', -, -, hsh, hrest⟩ := reveal_blocks hR
    rw [hb] at hx; cases hx
    have hS : Mem.Share m b (m₁.update b { x' with exposed := true, shared := true }) a := .mk hR hx'
    have hw₂ := (share_pres hS hw).1
    obtain ⟨hc₂, hbd₂⟩ := cb_update hc₁ hbd₁ hx' (blk' := { x' with exposed := true, shared := true })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    have hlt : unshared (m₁.update b { x' with exposed := true, shared := true }) < unshared m := by
      unfold unshared
      simp only [update_next, reveal_next hR]
      refine Bridge.filter_length_lt _ _ _ (fun y _ hy => ?_) b (List.mem_range.2 (hw.lt_next hb))
        (by simp [hb, he]) (by simp)
      by_cases hyb : y = b
      · subst hyb; simp at hy
      · rw [update_ne _ _ hyb, hrest y hyb] at hy; exact hy
    obtain ⟨m', hcl⟩ := closure_exists roots pl hw₂ hc₂ hbd₂
    exact ⟨m', .step (.mk hr hb he hS) hcl⟩
termination_by unshared m
decreasing_by exact hlt

/-! ### Blocks and ambiguity choices along the return -/

/-- Every block of `m` is in `m'`, with the same skeleton. -/
def Fwd (m m' : Mem) : Prop := ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ SameSkel blk blk'

theorem SameSkel.trans' {a b c : Block} (h₁ : SameSkel a b) (h₂ : SameSkel b c) : SameSkel a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩

theorem Fwd.refl (m : Mem) : Fwd m m := fun _ blk h => ⟨blk, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fwd.trans {m₁ m₂ m₃ : Mem} (h₁ : Fwd m₁ m₂) (h₂ : Fwd m₂ m₃) : Fwd m₁ m₃ := fun b blk hb => by
  obtain ⟨blk₂, hb₂, hs₂⟩ := h₁ b blk hb
  obtain ⟨blk₃, hb₃, hs₃⟩ := h₂ b blk₂ hb₂
  exact ⟨blk₃, hb₃, SameSkel.trans' hs₂ hs₃⟩

theorem fwd_update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk) (hs : SameSkel blk blk') :
    Fwd m (m.update b blk') := fun b' x hx => by
  by_cases hbb : b' = b
  · subst hbb; rw [hb] at hx; cases hx; exact ⟨blk', update_self _ _ _, hs⟩
  · exact ⟨x, by rw [update_ne _ _ hbb]; exact hx, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fwd_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) : Fwd m m' := by
  cases h with
  | known => exact Fwd.refl m
  | fresh hb => exact fwd_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fwd_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) : Fwd m m' := by
  cases h with
  | mk hr hb => exact (fwd_reveal hr).trans (fwd_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem fwd_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m q m' v) : Fwd m m' := by
  cases h with
  | blk _ _ he => exact fwd_expose he
  | addr => exact Fwd.refl m
  | amb he => exact fwd_expose he

theorem fwd_revealDead {m m' : Mem} {q : Ptr} (h : Mem.RevealDead m q m') : Fwd m m' := by
  cases h with
  | fresh hb => exact fwd_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact Fwd.refl m

theorem fwd_exposeFrags {m m' : Mem} {bs : List AByte} (h : m.ExposeFrags bs m') : Fwd m m' := by
  induction h with
  | nil => exact Fwd.refl _
  | fragLive _ hp _ ih => exact (fwd_ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (fwd_revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem fwd_storeAgg {m m₁ : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : m.StoreAgg n al p bs b off m₁) : Fwd m m₁ := by
  cases h with
  | @mk blk _ hb _ _ =>
    intro b' x hx
    exact fwd_update (m := m.commit p true) (blk := blk) (blk' := Mem.setBytes blk off bs) (by rw [commit_blocks]; exact hb)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ b' x (by rw [commit_blocks]; exact hx)

theorem LiveDistinct.fwd {m m' : Mem} {bs : List BlockId} (h : LiveDistinct m bs) (hf : Fwd m m') :
    LiveDistinct m' bs :=
  ⟨h.1, fun b hb => by
    obtain ⟨blk, h1, h2⟩ := h.2 b hb
    obtain ⟨blk', h1', hs⟩ := hf b blk h1
    exact ⟨blk', h1', hs.2.2.1.trans h2⟩⟩

theorem amb_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m q m' v) :
    m'.ambChoice = m.ambChoice ∧ m'.ambRep = m.ambRep := by
  cases h with
  | blk _ _ he | amb he => cases he with | mk hr _ => cases hr <;> exact ⟨rfl, rfl⟩
  | addr => exact ⟨rfl, rfl⟩

theorem amb_revealDead {m m' : Mem} {q : Ptr} (h : Mem.RevealDead m q m') :
    m'.ambChoice = m.ambChoice ∧ m'.ambRep = m.ambRep := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- The exposure records no ambiguity choice. -/
theorem amb_exposeFrags {m m' : Mem} {bs : List AByte} (h : m.ExposeFrags bs m') :
    m'.ambChoice = m.ambChoice ∧ m'.ambRep = m.ambRep := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | fragLive _ hp _ ih => exact ⟨ih.1.trans (amb_ptrToInt hp).1, ih.2.trans (amb_ptrToInt hp).2⟩
  | fragDead _ hd _ ih => exact ⟨ih.1.trans (amb_revealDead hd).1, ih.2.trans (amb_revealDead hd).2⟩
  | other _ _ ih => exact ih

/-- The pointers an ambiguous pointer can normalise to. -/
theorem norm_amb_cases (m : Mem) (b₁ b₂ : BlockId) (i : Nat) (s : PtrSub) :
    m.norm (.amb b₁ b₂ i s) = .blk b₁ (m.blockSize b₁) .whole ∨
      (m.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s ∧ (m.choiceOf i = some true ∨ m.choiceOf i = none)) ∨
      (m.norm (.amb b₁ b₂ i s) = .amb b₁ b₂ i s ∧ m.choiceOf i = none) := by
  simp only [Mem.norm]
  split
  · exact .inl rfl
  · rename_i h; exact .inr (.inl ⟨rfl, .inl h⟩)
  · rename_i h
    split
    · split
      · exact .inr (.inr ⟨rfl, h⟩)
      · exact .inr (.inl ⟨rfl, .inr h⟩)
    · exact .inl rfl

/-- Committing an ambiguous pointer to its upper block, unless it is
committed to its lower one, records the upper one. -/
theorem commit_choice {m : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub}
    (hc : m.choiceOf i = some true ∨ m.choiceOf i = none) {b : BlockId} {blk : Block} :
    ((m.commit (.amb b₁ b₂ i s) true).update b blk).choiceOf i = some true := by
  show (m.commit (.amb b₁ b₂ i s) true).choiceOf i = some true
  rcases hc with hc | hc
  · have : m.choiceOf i ≠ none := by simp [hc]
    simp only [Mem.commit]
    split
    · exact absurd ‹_› this
    · exact hc
  · simp only [Mem.commit]
    split
    · simp [Mem.choiceOf]
    · exact absurd hc ‹_›

/-- **After a store of `n > 0` bytes, the stored-to pointer designates
the stored block**, at the stored offset: it is that pointer, or an
ambiguous one whose choice, now recorded, is its upper block (the store
commits it, `Mem.commit`). -/
theorem storeAgg_ptr {m m₁ : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : m.StoreAgg n al p bs b off m₁) (hn : 0 < n) :
    (∃ s, p = .blk b off s) ∨ ∃ b₁ i s, p = .amb b₁ b i s ∧ off = 0 ∧ m₁.choiceOf i = some true := by
  cases h with
  | @mk blk hr _ _ _ =>
    cases p with
    | blk b' o s =>
      change Mem.Resolve m (.blk b' o s) n al b off at hr
      cases hr; exact .inl ⟨_, rfl⟩
    | addr a =>
      change Mem.Resolve m (.addr a) n al b off at hr
      cases hr
    | amb b₁ b₂ i s =>
      refine .inr ⟨b₁, i, s, ?_⟩
      rcases norm_amb_cases m b₁ b₂ i s with e | ⟨e, hc⟩ | ⟨e, hc⟩ <;> rw [e] at hr
      · cases hr with
        | blk hb _ _ hle => simp [Mem.blockSize, hb] at hle; omega
      · cases hr; exact ⟨rfl, rfl, commit_choice hc⟩
      · cases hr; exact ⟨rfl, rfl, commit_choice (.inr hc)⟩

/-! ### The fallback needs exhaustion -/

/-- **`Step.retOutMemShareUB`'s new disjunct can hold only when the
address space has run out**: if the memory `m₁` after the store of a
nonempty result has a bounded consistent placement, every exposure
`m₁'` of the stored bytes leads to a conversion of the stored-to
pointer (`ToAbi`, at any pointer type) and a sharing closure after
freeing the blocks `ks` (any roots). The side conditions are plain
facts about the memory before the store: its invariant `MInv` (blocks
below `next`, for the closure's finiteness; live blocks not dead, for
the reveals), and that the freed blocks are distinct and alive
(`LiveDistinct`, as `freeAll_pres` asks: freeing a dead block again
can extend its recorded lifetime, which a placement need not survive). With
`0 < n`, the store gives that the pointer designates a live object at
an offset in bounds (`storeAgg_ptr`). At `n = 0` it need not: an
unresolved ambiguous pointer whose upper block is dead resolves to one
past its lower block, and the store's commit then points it at the
dead upper one, which no conversion accepts. A result returned in
memory has more than 16 bytes (`retInMem`). -/
theorem shareUB_needs_exhaustion {T : Target} {cs : Array Composite} {es : Array EnumInfo} {q : QualType}
    {ks : List BlockId} {roots : List Val} {m m₁ m₁' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte}
    {b : BlockId} {off : Nat}
    (hw : MInv m) (hks : LiveDistinct m ks) (hn : 0 < n) (hs : m.StoreAgg n al p bs b off m₁)
    (hbd : ∃ pl, Mem.Consistent m₁ pl ∧ Mem.Bounded m₁ pl) (he : m₁.ExposeFrags bs m₁') :
    ∃ m₂ r m₃, ToAbi T cs es m₁' (.pointer q) (.ptr p) m₂ r ∧ (m₂.freeAll ks).ExposeClosure roots m₃ := by
  have hw₁' := (exposeFrags_pres he (storeAgg_pres hs hw).1).1
  obtain ⟨pl, hc, hbd'⟩ := hasBound_exposeFrags he hbd
  -- The result object is alive in `m₁`, with the offset in bounds.
  obtain ⟨blk, hb, hal, hle⟩ : ∃ blk, m₁.blocks b = some blk ∧ blk.alive = true ∧ off + n ≤ blk.size := by
    cases hs with
    | @mk blk hr hb _ _ =>
      refine ⟨_, update_self _ _ _, ?_⟩
      generalize m.norm p = q at hr
      cases hr with
      | blk hb' hal _ hle => rw [hb] at hb'; cases hb'; exact ⟨hal, hle⟩
      | amb hb' hal _ hle => rw [hb] at hb'; cases hb'; exact ⟨hal, by simpa [Mem.setBytes] using hle⟩
  obtain ⟨blk', hb', hsk⟩ := fwd_exposeFrags he b blk hb
  have hal' : blk'.alive = true := hsk.2.2.1.trans hal
  have hle' : off ≤ blk'.size := by rw [hsk.1]; omega
  -- The pointer designates it in `m₁'`.
  obtain ⟨s, hnorm⟩ : ∃ s, m₁'.norm p = .blk b off s := by
    rcases storeAgg_ptr hs hn with ⟨s, rfl⟩ | ⟨b₁, i, s, rfl, rfl, hch⟩
    · exact ⟨s, rfl⟩
    · have hch' : m₁'.choiceOf i = some true := by
        obtain ⟨h1, h2⟩ := amb_exposeFrags he
        simp only [Mem.choiceOf, h1, h2] at hch ⊢; exact hch
      exact ⟨s, by simp [Mem.norm, hch']⟩
  -- Its conversion exposes it, at its position in the placement.
  obtain ⟨m'', a, hR, hc'', hbd''⟩ := reveal_exists_of_bounded hc hbd' hb' hal' (hw₁'.died b blk' hb' hal')
  obtain ⟨x, x', hx, hx', -⟩ := reveal_blocks hR
  rw [hb'] at hx; cases hx
  have hE : Mem.Expose m₁' b (m''.update b { x' with exposed := true }) a := .mk hR hx'
  have hpi : Mem.PtrToInt m₁' (.blk b off s) (m''.update b { x' with exposed := true }) (BitVec.ofNat 64 (a + off)) :=
    .blk hb' hle' hE
  have hT : ToAbi T cs es m₁' (.pointer q) (.ptr p) (m''.update b { x' with exposed := true })
      (.mk 64 (BitVec.ofNat 64 (a + off))) :=
    .ptr (by rw [hnorm]; exact ⟨blk', hb', hal'⟩) (by rw [hnorm]; exact hpi)
  obtain ⟨hc₂, hbd₂⟩ := cb_update hc'' hbd'' hx' (blk' := { x' with exposed := true }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  have hw₂ := (ptrToInt_pres hpi hw₁').1
  have hld : LiveDistinct (m''.update b { x' with exposed := true }) ks :=
    LiveDistinct.fwd hks (((fwd_storeAgg hs).trans (fwd_exposeFrags he)).trans (fwd_ptrToInt hpi))
  obtain ⟨hc₃, hbd₃⟩ := cb_freeAll ks hw₂ hld hc₂ hbd₂
  obtain ⟨m₃, hcl⟩ := closure_exists roots pl (freeAll_pres ks hw₂ hld).1 hc₃ hbd₃
  exact ⟨_, _, m₃, hT, hcl⟩

/-- **So, when some exposure exists, the premise of
`Step.retOutMemShareUB` fails** (both of its disjuncts) while the memory
after the store has a bounded consistent placement, under the
hypotheses of `shareUB_needs_exhaustion` (`MInv`, the freed blocks live
and distinct, a store of positive size). -/
theorem shareUB_premise_false {T : Target} {cs : Array Composite} {es : Array EnumInfo} {q : QualType}
    {ks : List BlockId} {roots : List Val} {m m₁ : Mem} {n al : Nat} {p : Ptr} {bs : List AByte}
    {b : BlockId} {off : Nat}
    (hw : MInv m) (hks : LiveDistinct m ks) (hn : 0 < n) (hs : m.StoreAgg n al p bs b off m₁)
    (hbd : ∃ pl, Mem.Consistent m₁ pl ∧ Mem.Bounded m₁ pl) (hex : ∃ m₁', m₁.ExposeFrags bs m₁') :
    ¬ ((¬ ∃ m₁' m₂ r m₃, m₁.ExposeFrags bs m₁' ∧ ToAbi T cs es m₁' (.pointer q) (.ptr p) m₂ r ∧
        (m₂.freeAll ks).ExposeClosure roots m₃) ∨
      ∃ m₁', m₁.ExposeFrags bs m₁' ∧ ¬ ∃ m₂ r m₃, ToAbi T cs es m₁' (.pointer q) (.ptr p) m₂ r ∧
        (m₂.freeAll ks).ExposeClosure roots m₃) := by
  rintro (h | ⟨m₁', he, h⟩)
  · obtain ⟨m₁', he⟩ := hex
    obtain ⟨m₂, r, m₃, hT, hcl⟩ := shareUB_needs_exhaustion (T := T) (cs := cs) (es := es) (q := q) (roots := roots)
      hw hks hn hs hbd he
    exact h ⟨m₁', m₂, r, m₃, he, hT, hcl⟩
  · exact h (shareUB_needs_exhaustion hw hks hn hs hbd he)

/-! ### A return with room -/

/-- The result: `struct t` with every member 0, 24 integer bytes. -/
def zeros : List AByte := List.replicate 24 (.int 0)

/-- The result object: the environment's, block 1. -/
def pRes : Ptr := .blk 1 0 .whole

/-- A placement of `mGood`: `s` at 64, the object at 4096. -/
def plGood : BlockId → Nat := fun b => if b = 0 then 64 else 4096

theorem good_consistent : Mem.Consistent mGood plGood ∧ Mem.Bounded mGood plGood := by
  have hcase : ∀ x : Nat, x = 0 ∨ x = 1 ∨ (x ≠ 0 ∧ x ≠ 1) := fun x => by omega
  refine ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [mGood, mem] at hc⟩, fun b blk hb => ?_⟩
  · rcases hcase b with rfl | rfl | ⟨h0, h1⟩ <;> simp [mGood, mem, *] at hb <;> subst hb <;>
      exact Block.placed_of_le (by decide) (by decide) (by decide) (by simp [sBlk, bufBlk, plGood])
  · rcases hcase b with rfl | rfl | ⟨h0, h1⟩ <;> rcases hcase b' with rfl | rfl | ⟨h0', h1'⟩ <;>
      simp [mGood, mem, *] at hb hb' hne <;> subst hb hb' <;> simp [plGood, sBlk, bufBlk]
  · rcases hcase b with rfl | rfl | ⟨h0, h1⟩ <;> simp [mGood, mem, *] at hb <;> subst hb <;>
      simp [plGood, sBlk, bufBlk, Mem.addrBound]

theorem good_minv : MInv mGood where
  bounded b hb := by
    have hb' : 2 ≤ b := hb
    have h0 : b ≠ 0 := fun h => by subst h; exact absurd hb' (by decide)
    have h1 : b ≠ 1 := fun h => by subst h; exact absurd hb' (by decide)
    simp [mGood, mem, h0, h1]
  died b blk hb _ := by
    by_cases h0 : b = 0
    · subst h0; simp [mGood, mem] at hb; subst hb; rfl
    · by_cases h1 : b = 1
      · subst h1; simp [mGood, mem] at hb; subst hb; rfl
      · simp [mGood, mem, h0, h1] at hb
  consistent := ⟨plGood, good_consistent.1⟩

/-- Integer bytes have no fragment to expose: the identity is an
exposure of them (this gives the witness; it does not state that it is
the only one). -/
theorem exposeFrags_ints {m : Mem} : ∀ {bs : List AByte}, (∀ x ∈ bs, ∃ v, x = .int v) → m.ExposeFrags bs m
  | [], _ => .nil
  | x :: bs, h => by
    obtain ⟨v, rfl⟩ := h x (List.mem_cons_self ..)
    exact .other (fun _ _ h => nomatch h) (exposeFrags_ints fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Whatever the padding takes, the stored bytes of `zeros` are integer
bytes. -/
theorem padStore_zeros_ints {T : Target} {cs : Array Composite} {t : CType} {bs' : List AByte}
    (h : PadStore T cs t zeros bs') : ∀ x ∈ bs', ∃ v, x = .int v := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hl : bs'.length = 24 := h.2.1
  have h1 : zeros[i]? = some (.int 0) := by
    rw [show zeros = List.replicate 24 (.int 0) from rfl, List.getElem?_replicate, ite_eq_left (by omega)]
  rcases h.2.2 i _ _ h1 (List.getElem?_eq_getElem hi) with ⟨e, -⟩ | ⟨-, v, e⟩
  · exact ⟨0, e⟩
  · exact ⟨v, e⟩

theorem sz_t : objSize LS.target (LS.comps aS.unit) aS.fn.type.ret.ty = some 24 := by decide
theorem al_t : objAlign LS.target (LS.comps aS.unit) aS.fn.type.ret.ty = some 8 := by decide

theorem pad_zeros : PadStore LS.target (LS.comps aS.unit) aS.fn.type.ret.ty zeros zeros :=
  SemTestsStructAbi.padStore_refl (SemTestsStructAbi.laidOut_flat rfl (by decide))
    (fun x hx => ⟨0, (List.eq_of_mem_replicate hx)⟩)

/-- The object after the store. -/
def mSt : Mem := (mGood.commit pRes true).update 1 (Mem.setBytes bufBlk 0 zeros)

theorem store_zeros : mGood.StoreAgg 24 8 pRes zeros 1 0 mSt :=
  .mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl
    (by writable_bytes) rfl

/-- The object after the conversion of its address, which sets its
exposure flag (already set in the fixture). -/
def cvBlk : Block := { Mem.setBytes bufBlk 0 zeros with exposed := true }
def mCv : Mem := mSt.update 1 cvBlk

theorem cv_blocks (b : BlockId) :
    mCv.blocks b = if b = 1 then some cvBlk else if b = 0 then some sBlk else none := by
  by_cases h1 : b = 1
  · subst h1; rfl
  · by_cases h0 : b = 0
    · subst h0; rfl
    · simp only [mCv, mSt, update_blocks, commit_blocks, h0, h1, ↓reduceIte]
      simp [mGood, mem, h0, h1]

theorem toAbi_res : ToAbi LS.target (LS.comps aS.unit) (LS.enums aS.unit) mSt (.pointer aS.fn.type.ret) (.ptr pRes) mCv
    (.mk 64 (BitVec.ofNat 64 (4096 + 0))) :=
  .ptr ⟨_, update_self _ _ _, rfl⟩ (.blk (update_self _ _ _) (Nat.zero_le _) (.mk (.known (update_self _ _ _) rfl rfl)
    (update_self _ _ _)))

/-- Every block of `mCv` is shared: the closure is done. -/
theorem cv_closure : (mCv.freeAll Cont.stop.scopes).ExposeClosure [.agg zeros] mCv := by
  refine .done fun b blk _ hb => ?_
  change mCv.blocks b = some blk at hb
  rw [cv_blocks] at hb
  split at hb
  · cases hb; rfl
  · split at hb
    · cases hb; rfl
    · cases hb

/-- The snapshot: every byte 0. -/
theorem cv_snap : mCv.SnapOK fun _ => some 0 := by
  intro a b blk base hs
  obtain ⟨hb, -, ho, -, hbase, h1, h2⟩ := hs
  refine ⟨0, rfl, fun w hw => ?_⟩
  rw [cv_blocks] at hb
  split at hb
  · cases hb
    have hbase' : base = 4096 := by
      have : cvBlk.addr = some 4096 := rfl
      rw [this] at hbase; cases hbase; rfl
    subst hbase'
    have h2' : a - 4096 < 24 := by
      have : cvBlk.size = 24 := rfl
      omega
    have hc : cvBlk.contents (a - 4096) = .int 0 := by
      simp only [cvBlk, Mem.setBytes]
      rw [ite_eq_left ⟨Nat.zero_le _, by simp [zeros]; omega⟩, List.getD_eq_getElem?_getD,
        show zeros = List.replicate 24 (.int 0) from rfl, List.getElem?_replicate, ite_eq_left (by omega)]
      rfl
    rw [hc] at hw
    simp only [Mem.intByte, Option.some.injEq] at hw
    exact hw
  · split at hb
    · cases hb; simp [sBlk, Block.isObject] at ho
    · cases hb

/-- **A return with room takes `Step.retOutMem`, and is not undefined.**
`s` returning `zeros` into the environment's object at 4096, already
shared and exposed, stores the bytes, converts the object's address and
completes an already-satisfied closure (`Step.retOutMem`). And no rule
makes the return `.wrong`, with any label: in particular the premise of
`Step.retOutMemShareUB` fails for every padding choice and store
(`shareUB_premise_false`, from the bounded placement `plGood` kept by
the store), the result object is there (`retOutMemGone` is not `.wrong`
either), and `s` is not `_Noreturn`. -/
theorem retOutMem_room (E : EnvSpec) :
    (∃ r s st, Step LS E log (.ret (.agg zeros) .stop aS [] mGood) (some (.retOut (some r) s)) st) ∧
      ∀ l, ¬ Step LS E log (.ret (.agg zeros) .stop aS [] mGood) l .wrong := by
  refine ⟨⟨_, _, _, .retOutMem (fun _ _ _ _ _ h => nomatch h) rfl rfl sz_t al_t pad_zeros store_zeros
    (exposeFrags_ints fun x hx => ⟨0, List.eq_of_mem_replicate hx⟩) toAbi_res cv_closure cv_snap⟩, ?_⟩
  intro l h
  cases h with
  | retOutUB _ hd => cases hd
  | retOutShareUB _ hd => cases hd
  | retNoreturnUB hnr => simp [Linked.NoreturnFn, aS, sF, Act.startIn, Act.start] at hnr
  | retOutMemShareUB _ hd hv hn hal hpad hst hprem =>
    cases hd; cases hv
    rw [sz_t] at hn; cases hn
    have hbd := cb_storeAgg hst good_consistent.1 good_consistent.2
    exact shareUB_premise_false good_minv ⟨List.nodup_nil, fun _ h => nomatch h⟩ (by decide) hst ⟨plGood, hbd⟩
      ⟨_, exposeFrags_ints (padStore_zeros_ints hpad)⟩ hprem

end VerifiedCC.C.SemTestsRetMemShare
