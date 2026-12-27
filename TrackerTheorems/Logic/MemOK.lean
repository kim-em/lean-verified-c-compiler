/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Stack
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Proof.CallSpec.EnvClosed
import VerifiedCCSpec.C.Libc

/-!
# The memory of a whole program between its calls

`MemOK m`: the invariant of the memory (`MInv`), every block that died
did so before the clock, every recorded comparison naming only blocks
already allocated (`ConsBelow`: the placement facts of the startup
blocks that `Main.pin` records), every exposed block shared, and every
pointer stored whole in a shared block naming a shared block, and the
ambiguity identifiers fresh (`AmbFresh`: an identifier not yet issued is
alone in its class and has no choice, and the ambiguities memory holds,
`Mem.AmbAt`, are issued and of one pair of candidates per class), the
candidates of every ambiguity it holds adjacent (`AmbAdj`: two distinct
blocks with addresses, the second starting where the first ends, the
first exposed and of some bytes, `Mem.AdjPair`), and no live exposed
object empty (`NoEmptyExposed`). It gives
`Mem.EnvClosed` (`MemOK.envClosed`), so a call to the environment with
integer arguments shares nothing, and it is kept by the units'
allocations of private blocks, their stores to them and resets of
them (`MemOK.resetOf`; a store's ambiguities must join the memory,
`AmbJoin`, which `amb_none` discharges for integers and block pointers),
stores of integer bytes to any block, shared
or not (`MemOK.setMem_ints`, `MemOK.storeMem_any`), their frees, a call that keeps its caller's
memory (`Keeps`), and the environment's operations that read nothing (`MemOK.envOps`). A program's proof shows
it of its startup memories (for fib, `Fib.memOK_start`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-- Every exposed block is shared. -/
def ExposedShared (m : Mem) : Prop := ∀ b blk, m.blocks b = some blk → blk.exposed = true → blk.shared = true

/-- Every pointer stored whole in a shared block names shared blocks. -/
def WordsShared (m : Mem) : Prop :=
  ∀ b blk i p, m.blocks b = some blk → blk.shared = true → i + 8 ≤ blk.size →
    Mem.wholePtr (Mem.getBytes blk i 8) = some p → ∀ b₀, PtrBlock p b₀ → ∃ blk₀, m.blocks b₀ = some blk₀ ∧ blk₀.shared = true

/-- Every pointer fragment in a shared object names shared blocks that
have an address: so a shared byte's dead fragment is resolved
(`MemOK.sharedResolved`). -/
def FragsShared (m : Mem) : Prop :=
  ∀ b blk i p k, m.blocks b = some blk → blk.isObject = true → blk.shared = true → i < blk.size →
    blk.contents i = .frag p k → ∀ b₀, PtrBlock p b₀ → ∃ blk₀, m.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true

/-! ### Ambiguity identifiers in memory -/

/-- The value `v` holds the ambiguity `.amb b₁ b₂ j`: it is a pointer
with that location, or bytes of which one is a fragment of one. -/
def _root_.VerifiedCC.C.Val.HasAmb (v : Val) (b₁ b₂ : BlockId) (j : Nat) : Prop :=
  match v with
  | .ptr p => ∃ s, p = .amb b₁ b₂ j s
  | .mixed bs => ∃ s k, AByte.frag (.amb b₁ b₂ j s) k ∈ bs
  | .agg bs => ∃ s k, AByte.frag (.amb b₁ b₂ j s) k ∈ bs
  | _ => False

/-- **A recorded comparison of an ambiguous location with null, found
unequal**: `⟨.amb b₁ b₂ j, .addr 0, false⟩` or its mirror. When both
candidate blocks exist, as they do for every comparison `Red.ptrEq`
records, either candidate's address is positive, so it holds for both and
binds no placement. The predicate checks only the record's shape. -/
def _root_.VerifiedCC.C.PlaceCon.AmbNull (c : PlaceCon) : Prop :=
  c.eq = false ∧ ((∃ b₁ b₂ j, c.p = .amb b₁ b₂ j) ∧ c.q = .addr 0 ∨
    c.p = .addr 0 ∧ ∃ b₁ b₂ j, c.q = .amb b₁ b₂ j)

/-- **The ambiguity `.amb b₁ b₂ j` is somewhere memory holds one**: a
byte of a live object block, in range (the bytes a load can read); a
location of a recorded comparison (`Mem.constraints`) other than one with
null found unequal (`PlaceCon.AmbNull`, which binds no placement when
its candidates exist, as for a comparison `Red.ptrEq` records); or an
argument of a recorded external call (`Mem.extCalls`). -/
def _root_.VerifiedCC.C.Mem.AmbAt (m : Mem) (b₁ b₂ : BlockId) (j : Nat) : Prop :=
  (∃ b blk i s k, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ i < blk.size ∧
      blk.contents i = .frag (.amb b₁ b₂ j s) k) ∨
  (∃ c ∈ m.constraints, ¬ c.AmbNull ∧ (c.p = .amb b₁ b₂ j ∨ c.q = .amb b₁ b₂ j)) ∨
  (∃ f h cs, m.extCalls f = some (h, cs) ∧ ∃ c ∈ cs, ∃ v ∈ c.vals, v.HasAmb b₁ b₂ j)

/-- **Fresh ambiguity identifiers**: an identifier not yet issued
(`Mem.ambNext`, which an integer-to-pointer conversion takes, `IntToPtr.two`)
is alone in its class (`Mem.ambRep`), every ambiguity memory holds
(`Mem.AmbAt`) has an identifier already issued, and the ambiguities of
one class that memory holds have the same candidates. So an identifier a
conversion takes is of no class memory names. A link (`Mem.link`) is made
by `SameObj.ambLink` only of two ambiguities with the same candidates, so
`pairs` extends that agreement to every held member of the two classes.
No identifier not yet issued has a choice (`choice`). `Mem.commit` itself
checks no issuance; freshness is kept when its caller supplies an issued
identifier, whose class `rep` keeps apart from every later one. -/
structure AmbFresh (m : Mem) : Prop where
  rep : ∀ k, m.ambNext ≤ k → ∀ j, j ≠ k → m.ambRep j ≠ m.ambRep k
  below : ∀ b₁ b₂ j, m.AmbAt b₁ b₂ j → j < m.ambNext
  pairs : ∀ b₁ b₂ j b₁' b₂' j', m.AmbAt b₁ b₂ j → m.AmbAt b₁' b₂' j' → m.ambRep j = m.ambRep j' →
    b₁ = b₁' ∧ b₂ = b₂'
  choice : ∀ k, m.ambNext ≤ k → m.choiceOf k = none

/-- **The candidates of an ambiguity, as a conversion makes them**
(`IntToPtr.two`): two distinct blocks with addresses, the second starting
where the first ends, the first exposed (`Mem.Cand`) and of some bytes.
Each lasts: no block moves or changes size once placed, and exposure is
never revoked.

The size is not `Cand`'s, and its creator proves it: `Cand` admits a live
lower candidate of size 0 (the address its one-past-the-end and the upper
candidate's start), and a later `Mem.free` would leave a dead block of
size 0, of which neither `alive` nor `0 < size` holds. `Cand` makes the
lower candidate live, an object and exposed, so a conversion has its
`0 < size` from `NoEmptyExposed`. That invariant holds of the model's
allocations, not of raw `Mem.alloc`, which can make an empty block,
initially unexposed: a variable length array or `alloca` reserves at
least one byte (`vlaBytes`; an evaluated VLA bound is positive anyway,
C17 6.7.6.2p5), an environment allocation asks `0 < n`
(`Mem.EnvOps.alloc`), and the repository's `malloc` contract returns null for `malloc(0)`
(VerifiedCCSpec/C/Libc/Alloc.lean). C17 7.22.3p1 leaves that result
implementation-defined, and glibc's successful `malloc(0)` returns a
non-null pointer (any allocation may fail with null, 7.22.3.4p3); the
contract is the model's choice. -/
def _root_.VerifiedCC.C.Mem.AdjPair (m : Mem) (b₁ b₂ : BlockId) : Prop :=
  b₁ ≠ b₂ ∧ ∃ blk₁ blk₂ a₁, m.blocks b₁ = some blk₁ ∧ m.blocks b₂ = some blk₂ ∧ blk₁.addr = some a₁ ∧
    blk₂.addr = some (a₁ + blk₁.size) ∧ blk₁.exposed = true ∧ 0 < blk₁.size

/-- **Adjacent candidates**: every ambiguity memory holds is of a pair
`AdjPair` (no block moves once placed, so a conversion's pair stays one). -/
def AmbAdj (m : Mem) : Prop := ∀ b₁ b₂ j, m.AmbAt b₁ b₂ j → m.AdjPair b₁ b₂

/-- `m'` keeps every block of `m`, its size, its address once revealed,
and its exposure once exposed. -/
def KeepsAddr (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    (∀ a, blk.addr = some a → blk'.addr = some a) ∧ (blk.exposed = true → blk'.exposed = true)

theorem KeepsAddr.refl (m : Mem) : KeepsAddr m m := fun _ blk hb => ⟨blk, hb, rfl, fun _ h => h, id⟩

theorem KeepsAddr.trans {m₁ m₂ m₃ : Mem} (h₁ : KeepsAddr m₁ m₂) (h₂ : KeepsAddr m₂ m₃) : KeepsAddr m₁ m₃ := by
  intro b blk hb
  obtain ⟨blk₂, hb₂, hs₂, ha₂, he₂⟩ := h₁ b blk hb
  obtain ⟨blk₃, hb₃, hs₃, ha₃, he₃⟩ := h₂ b blk₂ hb₂
  exact ⟨blk₃, hb₃, hs₃.trans hs₂, fun a h => ha₃ a (ha₂ a h), fun h => he₃ (he₂ h)⟩

/-- An adjacent pair stays one. -/
theorem _root_.VerifiedCC.C.Mem.AdjPair.keep {m m' : Mem} {b₁ b₂ : BlockId} (h : m.AdjPair b₁ b₂)
    (hk : KeepsAddr m m') : m'.AdjPair b₁ b₂ := by
  obtain ⟨hne, blk₁, blk₂, a₁, hb₁, hb₂, ha₁, ha₂, he₁, hz₁⟩ := h
  obtain ⟨blk₁', hb₁', hs₁, ha₁', he₁'⟩ := hk _ _ hb₁
  obtain ⟨blk₂', hb₂', -, ha₂', -⟩ := hk _ _ hb₂
  exact ⟨hne, blk₁', blk₂', a₁, hb₁', hb₂', ha₁' _ ha₁, by rw [hs₁]; exact ha₂' _ ha₂, he₁' he₁, hs₁ ▸ hz₁⟩

/-- The lower candidate of an adjacent pair is exposed and of some bytes. -/
theorem _root_.VerifiedCC.C.Mem.AdjPair.low {m : Mem} {b₁ b₂ : BlockId} (h : m.AdjPair b₁ b₂)
    {blk₁ : Block} (hb : m.blocks b₁ = some blk₁) : blk₁.exposed = true ∧ 0 < blk₁.size := by
  obtain ⟨-, blk₁', -, -, hb₁, -, -, -, he, hz⟩ := h
  rw [hb] at hb₁; cases hb₁; exact ⟨he, hz⟩

/-- **Ambiguities `X` that may join memory `m`**: each with an identifier
already issued, with the candidates of every ambiguity of its class
that `m` holds or `X` has, and of an adjacent pair (`AdjPair`). What a store of bytes or values asks of them
(`BytesAmb`, `ValsAmb`). -/
def AmbJoin (m : Mem) (X : BlockId → BlockId → Nat → Prop) : Prop :=
  ∀ b₁ b₂ j, X b₁ b₂ j → j < m.ambNext ∧ (∀ b₁' b₂' j', (m.AmbAt b₁' b₂' j' ∨ X b₁' b₂' j') →
    m.ambRep j = m.ambRep j' → b₁ = b₁' ∧ b₂ = b₂') ∧ m.AdjPair b₁ b₂

/-- The ambiguities of the fragments among the bytes `bs`. -/
def BytesAmb (bs : List AByte) (b₁ b₂ : BlockId) (j : Nat) : Prop := ∃ s k, AByte.frag (.amb b₁ b₂ j s) k ∈ bs

/-- The ambiguities the values `vs` hold. -/
def ValsAmb (vs : List Val) (b₁ b₂ : BlockId) (j : Nat) : Prop := ∃ v ∈ vs, v.HasAmb b₁ b₂ j

/-- No ambiguity joins. -/
theorem AmbJoin.none {m : Mem} {X : BlockId → BlockId → Nat → Prop} (h : ∀ b₁ b₂ j, ¬ X b₁ b₂ j) : AmbJoin m X :=
  fun b₁ b₂ j hx => (h b₁ b₂ j hx).elim

/-- Integer and indeterminate bytes have no ambiguity. -/
theorem BytesAmb.none {bs : List AByte} (h : ∀ x ∈ bs, ∀ p k, x ≠ .frag p k) (b₁ b₂ : BlockId) (j : Nat) :
    ¬ BytesAmb bs b₁ b₂ j := fun ⟨_, _, hm⟩ => h _ hm _ _ rfl

/-- Bytes with no fragment may join any memory. -/
theorem AmbJoin.noFrag {m : Mem} {bs : List AByte} (h : ∀ x ∈ bs, ∀ p k, x ≠ .frag p k) : AmbJoin m (BytesAmb bs) :=
  AmbJoin.none (BytesAmb.none h)

/-- Recorded comparisons that name no ambiguity (as the image's placement
facts, `pins`, are of block pointers and addresses). -/
def ConsNoAmb (cs : List PlaceCon) : Prop := ∀ c ∈ cs, ∀ b₁ b₂ j, c.p ≠ .amb b₁ b₂ j ∧ c.q ≠ .amb b₁ b₂ j

/-- Discharges `AmbJoin m X` by a hypothesis, for bytes with no
fragment, or for an `X` that is empty by `simp`. -/
macro "amb_none" : tactic =>
  `(tactic| first
    | assumption
    | exact AmbJoin.noFrag (fun _ hx _ _ he => by subst he; simp at hx)
    | exact AmbJoin.none (by intro _ _ _ h; simp [ValsAmb, BytesAmb, VerifiedCC.C.Val.HasAmb, VerifiedCC.C.ptrFrags] at h))

namespace AmbFresh

variable {m m' : Mem}

/-- **The memory `m'` holds only what `m` holds or `X` has**, with the
same classes, choices and next identifier (an inclusion: `m'` may hold
less, as after a write over an old ambiguity). -/
theorem join (h : AmbFresh m) {X : BlockId → BlockId → Nat → Prop} (hX : AmbJoin m X)
    (hr : m'.ambRep = m.ambRep) (hn : m'.ambNext = m.ambNext)
    (hat : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ X b₁ b₂ j)
    (hc : m'.ambChoice = m.ambChoice := by rfl) : AmbFresh m' where
  rep k hk j hj := by rw [hr]; exact h.rep k (hn ▸ hk) j hj
  choice k hk := by
    have := h.choice k (hn ▸ hk); simp only [Mem.choiceOf] at this ⊢; rw [hr, hc]; exact this
  below b₁ b₂ j ha := by
    rw [hn]
    rcases hat _ _ _ ha with ha | ha
    · exact h.below _ _ _ ha
    · exact (hX _ _ _ ha).1
  pairs b₁ b₂ j b₁' b₂' j' ha ha' he := by
    rw [hr] at he
    rcases hat _ _ _ ha with ha | ha
    · rcases hat _ _ _ ha' with ha' | ha'
      · exact h.pairs _ _ _ _ _ _ ha ha' he
      · have := (hX _ _ _ ha').2.1 _ _ _ (.inl ha) he.symm
        exact ⟨this.1.symm, this.2.symm⟩
    · exact (hX _ _ _ ha).2.1 _ _ _ (hat _ _ _ ha') he

/-- **The memory `m'` holds only what `m` holds**, with the same classes,
choices and next identifier. -/
theorem sub (h : AmbFresh m) (hr : m'.ambRep = m.ambRep) (hn : m'.ambNext = m.ambNext)
    (hat : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j) (hc : m'.ambChoice = m.ambChoice := by rfl) :
    AmbFresh m' :=
  h.join (X := fun _ _ _ => False) (AmbJoin.none fun _ _ _ h => h) hr hn (fun _ _ _ ha => .inl (hat _ _ _ ha)) hc

/-- A byte of a live object block, in range, has an identifier already
issued (the bytes part of `below`). -/
theorem bytes (h : AmbFresh m) {b : BlockId} {blk : Block} {i : Nat} {p : Ptr} {k : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hi : i < blk.size)
    (hc : blk.contents i = .frag p k) : ∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → j < m.ambNext := by
  rintro b₁ b₂ j s rfl
  exact h.below _ _ _ (.inl ⟨b, blk, i, s, k, hb, hal, hobj, hi, hc⟩)

/-- Two bytes of live object blocks, in range, holding ambiguities of one
class, have the same candidates (the bytes part of `pairs`). -/
theorem pairs_bytes (h : AmbFresh m) {b b' : BlockId} {blk blk' : Block} {i i' : Nat} {b₁ b₂ b₁' b₂' : BlockId}
    {j j' : Nat} {s s' : PtrSub} {k k' : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hi : i < blk.size)
    (hc : blk.contents i = .frag (.amb b₁ b₂ j s) k)
    (hb' : m.blocks b' = some blk') (hal' : blk'.alive = true) (hobj' : blk'.isObject = true) (hi' : i' < blk'.size)
    (hc' : blk'.contents i' = .frag (.amb b₁' b₂' j' s') k') (he : m.ambRep j = m.ambRep j') :
    b₁ = b₁' ∧ b₂ = b₂' :=
  h.pairs _ _ _ _ _ _ (.inl ⟨b, blk, i, s, k, hb, hal, hobj, hi, hc⟩) (.inl ⟨b', blk', i', s', k', hb', hal', hobj', hi', hc'⟩) he

end AmbFresh

/-- A byte written by `setBytes` is one of `bs`, or the block's own. -/
theorem MemOK.setBytes_contents_cases (blk : Block) (off : Nat) (bs : List AByte) (j : Nat) :
    (Mem.setBytes blk off bs).contents j ∈ bs ∨ (Mem.setBytes blk off bs).contents j = blk.contents j := by
  simp only [Mem.setBytes]
  split
  · rename_i hj
    left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j - off < bs.length), Option.getD_some]
    exact List.getElem_mem _
  · right; rfl

@[simp] theorem setMem_ambRep (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    (VerifiedCC.Logic.setMem m b off bs).ambRep = m.ambRep := by
  unfold VerifiedCC.Logic.setMem; split <;> rfl

@[simp] theorem setMem_ambNext (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    (VerifiedCC.Logic.setMem m b off bs).ambNext = m.ambNext := by
  unfold VerifiedCC.Logic.setMem; split <;> rfl

namespace AmbAt

variable {m m' : Mem}

/-- A byte of a live object block, in range, holds what it holds. -/
theorem of_byte {b : BlockId} {blk : Block} {i : Nat} {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub} {k : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true) (hi : i < blk.size)
    (hc : blk.contents i = .frag (.amb b₁ b₂ j s) k) : m.AmbAt b₁ b₂ j :=
  .inl ⟨b, blk, i, s, k, hb, hal, hobj, hi, hc⟩

/-- **A change of the blocks alone**: what `m'` holds is what `m` holds,
or `X`, if so for the bytes of its live object blocks. -/
theorem of_blocks {X : BlockId → BlockId → Nat → Prop} (hc : m'.constraints = m.constraints)
    (he : m'.extCalls = m.extCalls)
    (hb : ∀ b blk' i s k b₁ b₂ j, m'.blocks b = some blk' → blk'.alive = true → blk'.isObject = true →
      i < blk'.size → blk'.contents i = .frag (.amb b₁ b₂ j s) k → m.AmbAt b₁ b₂ j ∨ X b₁ b₂ j)
    {b₁ b₂ : BlockId} {j : Nat} : m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ X b₁ b₂ j := by
  rintro (⟨b, blk, i, s, k, hb', hal, hobj, hi, hcc⟩ | hcs | hex)
  · exact hb b blk i s k b₁ b₂ j hb' hal hobj hi hcc
  · exact .inl (.inr (.inl (hc ▸ hcs)))
  · exact .inl (.inr (.inr (he ▸ hex)))

/-- An update of a block that is `m`'s, with its bytes written by `bs`
(`Mem.setBytes`). -/
theorem update_setBytes {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte)
    {b₁ b₂ : BlockId} {j : Nat} :
    (m.update b (Mem.setBytes blk off bs)).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ BytesAmb bs b₁ b₂ j := by
  refine of_blocks (m := m) (m' := m.update b (Mem.setBytes blk off bs)) rfl rfl fun b' blk' i s k b₁ b₂ j hb' hal hobj hi hc => ?_
  simp only [Mem.update] at hb'
  split at hb'
  · next e =>
    subst e; cases hb'
    rcases MemOK.setBytes_contents_cases blk off bs i with hm | he
    · exact .inr ⟨s, k, hc ▸ hm⟩
    · exact .inl (of_byte hb hal hobj hi (he ▸ hc))
  · exact .inl (of_byte hb' hal hobj hi hc)

/-- A write of bytes (`Logic.setMem`). -/
theorem setMem {b : BlockId} {off : Nat} {bs : List AByte} {b₁ b₂ : BlockId} {j : Nat} :
    (VerifiedCC.Logic.setMem m b off bs).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ BytesAmb bs b₁ b₂ j := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hblk => exact update_setBytes hblk off bs
  · exact .inl

/-- An update of a block to a dead one. -/
theorem update_dead {b : BlockId} {blk' : Block} (hd : blk'.alive = false) {b₁ b₂ : BlockId} {j : Nat} :
    (m.update b blk').AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
  intro ha
  refine (of_blocks (m := m) (m' := m.update b blk') (X := fun _ _ _ => False) rfl rfl (fun b' blk'' i s k b₁ b₂ j hb' hal hobj hi hc => ?_) ha).elim id
    False.elim
  simp only [Mem.update] at hb'
  split at hb'
  · cases hb'; rw [hd] at hal; cases hal
  · exact .inl (of_byte hb' hal hobj hi hc)

/-- An update of a block to one with no fragment. -/
theorem update_noFrag {b : BlockId} {blk' : Block} (hn : ∀ i p k, blk'.contents i ≠ .frag p k)
    {b₁ b₂ : BlockId} {j : Nat} : (m.update b blk').AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
  intro ha
  refine (of_blocks (m := m) (m' := m.update b blk') (X := fun _ _ _ => False) rfl rfl (fun b' blk'' i s k b₁ b₂ j hb' hal hobj hi hc => ?_) ha).elim id
    False.elim
  simp only [Mem.update] at hb'
  split at hb'
  · cases hb'; exact (hn _ _ _ hc).elim
  · exact .inl (of_byte hb' hal hobj hi hc)

/-- A free (`Mem.free`). -/
theorem free {b : BlockId} {blk : Block} {b₁ b₂ : BlockId} {j : Nat} :
    (m.free b blk).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := update_dead rfl

/-- An allocation (`Mem.alloc`): its new block holds no fragment. -/
theorem alloc {size align : Nat} {ty : DeclTy} {kd : BlockKind} {o : Owner} {rl : Bool} {b₁ b₂ : BlockId} {j : Nat} :
    (m.alloc size align ty kd o rl).1.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
  intro ha
  refine (of_blocks (m := m) (m' := (m.alloc size align ty kd o rl).1) (X := fun _ _ _ => False) rfl rfl (fun b' blk'' i s k b₁ b₂ j hb' hal hobj hi hc => ?_) ha).elim id
    False.elim
  simp only [Mem.alloc, Mem.update] at hb'
  split at hb'
  · cases hb'; cases hc
  · exact .inl (of_byte hb' hal hobj hi hc)

/-- A call recorded (`Mem.recordExt`): its arguments join. -/
theorem recordExt {sym : String} {hh : Nat} {c : VerifiedCC.C.ExtCall} {b₁ b₂ : BlockId} {j : Nat} :
    (m.recordExt sym hh c).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ ValsAmb c.vals b₁ b₂ j := by
  rintro (hb | hcs | ⟨f, h, cs, hf, c', hc', v, hv, ha⟩)
  · exact .inl (.inl hb)
  · exact .inl (.inr (.inl hcs))
  · simp only [Mem.recordExt] at hf
    split at hf
    · next e =>
      subst e; cases hf
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact .inr ⟨v, hv, ha⟩
      · cases hx : m.extCalls f with
        | none => rw [hx] at hc'; simp at hc'
        | some x =>
          rw [hx] at hc'
          exact .inl (.inr (.inr ⟨f, x.1, x.2, hx, c', by simpa using hc', v, hv, ha⟩))
    · exact .inl (.inr (.inr ⟨f, h, cs, hf, c', hc', v, hv, ha⟩))

end AmbAt

/-- **Ambiguities `X` still to join, after `Y` joined**: if `Y ∪ X` may join
`m`, and `m'` holds only what `m` holds or `Y` has, with the same classes
and next identifier, keeping the blocks' sizes, addresses and exposure
(`KeepsAddr`), then `X` may join `m'`. -/
theorem AmbJoin.shift {m m' : Mem} {X Y : BlockId → BlockId → Nat → Prop}
    (h : AmbJoin m fun b₁ b₂ j => Y b₁ b₂ j ∨ X b₁ b₂ j)
    (hr : m'.ambRep = m.ambRep) (hn : m'.ambNext = m.ambNext) (hk : KeepsAddr m m')
    (hat : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ Y b₁ b₂ j) : AmbJoin m' X := by
  intro b₁ b₂ j hx
  refine ⟨hn ▸ (h _ _ _ (.inr hx)).1, fun b₁' b₂' j' ha he => ?_, (h _ _ _ (.inr hx)).2.2.keep hk⟩
  rw [hr] at he
  refine (h _ _ _ (.inr hx)).2.1 _ _ _ ?_ he
  rcases ha with ha | ha
  · rcases hat _ _ _ ha with ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
  · exact .inr (.inr ha)

/-- Ambiguities that may join `m` may join it with fewer of them. -/
theorem AmbJoin.mono {m : Mem} {X Y : BlockId → BlockId → Nat → Prop} (h : AmbJoin m X)
    (hxy : ∀ b₁ b₂ j, Y b₁ b₂ j → X b₁ b₂ j) : AmbJoin m Y := by
  intro b₁ b₂ j hy
  refine ⟨(h _ _ _ (hxy _ _ _ hy)).1, fun b₁' b₂' j' ha he => (h _ _ _ (hxy _ _ _ hy)).2.1 _ _ _ ?_ he,
    (h _ _ _ (hxy _ _ _ hy)).2.2⟩
  rcases ha with ha | ha
  · exact .inl ha
  · exact .inr (hxy _ _ _ ha)

/-- Ambiguities that may join `m` may join `m'`, which holds only what `m`
holds, with the same classes and next identifier. -/
theorem AmbJoin.sub {m m' : Mem} {X : BlockId → BlockId → Nat → Prop} (h : AmbJoin m X)
    (hr : m'.ambRep = m.ambRep) (hn : m'.ambNext = m.ambNext) (hk : KeepsAddr m m')
    (hat : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j) : AmbJoin m' X :=
  AmbJoin.shift (Y := fun _ _ _ => False) (AmbJoin.mono h fun _ _ _ h => h.resolve_left id) hr hn hk
    fun _ _ _ ha => .inl (hat _ _ _ ha)

/-- **Adjacent candidates kept**: `m'` holds only what `m` holds or `X`
has (an inclusion), keeping the blocks' sizes, addresses and exposure. -/
theorem AmbAdj.join {m m' : Mem} (h : AmbAdj m) {X : BlockId → BlockId → Nat → Prop} (hX : AmbJoin m X)
    (hk : KeepsAddr m m') (hat : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j ∨ X b₁ b₂ j) : AmbAdj m' := by
  intro b₁ b₂ j ha
  rcases hat _ _ _ ha with ha | ha
  · exact (h _ _ _ ha).keep hk
  · exact (hX _ _ _ ha).2.2.keep hk

/-- `m'` holds only what `m` holds, keeping the blocks' sizes, addresses
and exposure. -/
theorem AmbAdj.sub {m m' : Mem} (h : AmbAdj m) (hk : KeepsAddr m m')
    (hat : ∀ b₁ b₂ j, m'.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j) : AmbAdj m' :=
  fun _ _ _ ha => (h _ _ _ (hat _ _ _ ha)).keep hk

/-- An update of a block to one of the same size and address, exposed if
it was. -/
theorem KeepsAddr.update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (hs : blk'.size = blk.size) (ha : blk'.addr = blk.addr)
    (he : blk.exposed = true → blk'.exposed = true := by exact id) : KeepsAddr m (m.update b blk') := by
  intro b' blk₀ hb'
  by_cases e : b' = b
  · subst e; rw [hb] at hb'; cases hb'
    exact ⟨blk', by simp [Mem.update], hs, fun a h => ha ▸ h, he⟩
  · exact ⟨blk₀, by simp [Mem.update, e, hb'], rfl, fun _ h => h, id⟩

/-- A write of bytes keeps every block's size, address and exposure. -/
theorem KeepsAddr.setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    KeepsAddr m (VerifiedCC.Logic.setMem m b off bs) := by
  intro b' blk hb
  unfold VerifiedCC.Logic.setMem
  split
  · next blk₀ hblk => exact KeepsAddr.update (blk' := Mem.setBytes blk₀ off bs) hblk rfl rfl id b' blk hb
  · exact ⟨blk, hb, rfl, fun _ h => h, id⟩

/-- A change of the blocks only at an index `x` where `m` has no block:
every other lookup agrees. -/
theorem KeepsAddr.of_ne {m m' : Mem} {x : BlockId} (hx : m.blocks x = none)
    (h : ∀ b, b ≠ x → m'.blocks b = m.blocks b) : KeepsAddr m m' := by
  intro b' blk₀ hb'
  have e : b' ≠ x := fun e => by subst e; rw [hx] at hb'; cases hb'
  exact ⟨blk₀, by rw [h b' e]; exact hb', rfl, fun _ h => h, id⟩

/-- An allocation, from a memory with no block at `next`. -/
theorem KeepsAddr.alloc {m : Mem} (hf : m.blocks m.next = none) {size align ty kd o rl} :
    KeepsAddr m (m.alloc size align ty kd o rl).1 :=
  KeepsAddr.of_ne hf fun b e => by simp [Mem.alloc, Mem.update, e]

/-- A change that keeps every block below `next`, of a memory with none
from `next` on. -/
theorem KeepsAddr.of_old {m m' : Mem} (hf : Mem.Fresh m) (h : ∀ b, b < m.next → m'.blocks b = m.blocks b) :
    KeepsAddr m m' := by
  intro b blk hb
  have hlt : b < m.next := Nat.lt_of_not_le fun hle => by rw [hf b hle] at hb; cases hb
  exact ⟨blk, by rw [h b hlt]; exact hb, rfl, fun _ h => h, id⟩

/-- A free. -/
theorem KeepsAddr.free {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    KeepsAddr m (m.free b blk) := KeepsAddr.update hb rfl rfl

/-! ### No empty exposed object -/

/-- **No live exposed object is empty.** Raw `Mem.alloc 0` can make an
empty block, initially unexposed (a later `Mem.Expose` has no size
premise, so a proof that exposes a block shows it of some bytes, as
`MemOK.of_flags` asks), and the model's allocations are of some bytes:
a variable length array or `alloca` reserves at least one
(`vlaBytes`), an environment allocation asks `0 < n` (`Mem.EnvOps.alloc`,
which is how the modelled `malloc` allocates; its contract returns null
for `malloc(0)`, VerifiedCCSpec/C/Libc/Alloc.lean), and the environment's
startup objects are of some bytes (`InitBlock.objEnv`, `EnvStatic`). A
unit's object is of its type's size, which the slice makes positive
(`Frontend.Typed.checkAt`), a premise at startup (`objsPos`). -/
def NoEmptyExposed (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.isObject = true → blk.exposed = true → 0 < blk.size

/-- An update of a block to one that is no empty live exposed object. -/
theorem NoEmptyExposed.update {m : Mem} (h : NoEmptyExposed m) {b : BlockId} {blk' : Block}
    (h' : blk'.alive = true → blk'.isObject = true → blk'.exposed = true → 0 < blk'.size) :
    NoEmptyExposed (m.update b blk') := by
  intro b₀ blk₀ hb₀
  simp only [Mem.update] at hb₀
  split at hb₀
  · cases hb₀; exact h'
  · exact h b₀ blk₀ hb₀

/-- An update of a block to one with the same liveness, kind, exposure
and size. -/
theorem NoEmptyExposed.update_same {m : Mem} (h : NoEmptyExposed m) {b : BlockId} {blk blk' : Block}
    (hb : m.blocks b = some blk) (hal : blk'.alive = blk.alive) (hk : blk'.kind = blk.kind)
    (he : blk'.exposed = blk.exposed) (hs : blk'.size = blk.size) : NoEmptyExposed (m.update b blk') :=
  h.update fun ha ho hx => by
    unfold Block.isObject at ho
    rw [hal] at ha; rw [hk] at ho; rw [he] at hx; rw [hs]; exact h b blk hb ha ho hx

/-- A write of bytes. -/
theorem NoEmptyExposed.setBytes {m : Mem} (h : NoEmptyExposed m) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte) :
    NoEmptyExposed (m.update b (Mem.setBytes blk off bs)) :=
  h.update_same hb rfl rfl rfl rfl

theorem NoEmptyExposed.free {m : Mem} (h : NoEmptyExposed m) {b : BlockId} {blk : Block} :
    NoEmptyExposed (m.free b blk) :=
  NoEmptyExposed.update (m := m) (b := b) h fun ha => by simp at ha

theorem NoEmptyExposed.alloc {m : Mem} (h : NoEmptyExposed m) {size align ty kd o rl} :
    NoEmptyExposed (m.alloc size align ty kd o rl).1 :=
  NoEmptyExposed.update (m := m) h fun _ _ hx => by simp at hx

/-- An ambiguity among a pointer's fragments is the pointer's own. -/
theorem BytesAmb.ptrFrags {q : Ptr} {b₁ b₂ : BlockId} {j : Nat} (h : BytesAmb (ptrFrags q) b₁ b₂ j) :
    (Val.ptr q).HasAmb b₁ b₂ j := by
  obtain ⟨s, k, hm⟩ := h
  simp only [VerifiedCC.C.ptrFrags, List.mem_map] at hm
  obtain ⟨_, -, he⟩ := hm
  injection he with he
  exact ⟨s, he⟩

/-- **The memory between the calls of a whole program** (module
documentation). -/
structure MemOK (m : Mem) : Prop where
  minv : MInv m
  clocked : Clocked m
  cons : ConsBelow m m.next
  exposed : ExposedShared m
  words : WordsShared m
  frags : FragsShared m
  /-- Fresh ambiguity identifiers (`AmbFresh`). -/
  ambFresh : AmbFresh m
  /-- Adjacent candidates (`AmbAdj`). -/
  ambAdj : AmbAdj m
  /-- No live exposed object is empty (`NoEmptyExposed`). -/
  noEmptyExposed : NoEmptyExposed m

/-- **The lower candidate of every ambiguity memory holds is exposed and
of some bytes** (`AmbAdj`, `Mem.AdjPair.low`), live or not. -/
theorem MemOK.ambLowExposed {m : Mem} (h : MemOK m) {b₁ b₂ : BlockId} {j : Nat} (ha : m.AmbAt b₁ b₂ j)
    {blk₁ : Block} (hb : m.blocks b₁ = some blk₁) : blk₁.exposed = true ∧ 0 < blk₁.size :=
  (h.ambAdj b₁ b₂ j ha).low hb

theorem ptrBlock_of_norm {m : Mem} {p : Ptr} {b : BlockId} (h : PtrBlock (m.norm p) b) : PtrBlock p b := by
  cases p with
  | amb b₁ b₂ i =>
    refine .inr ⟨b₁, b₂, i, _, rfl, ?_⟩
    simp only [Mem.norm] at h
    split at h
    · rcases h with ⟨o, _, ho⟩ | ⟨_, _, _, _, ho, _⟩ <;> cases ho; exact .inl rfl
    · rcases h with ⟨o, _, ho⟩ | ⟨_, _, _, _, ho, _⟩ <;> cases ho; exact .inr rfl
    · split at h
      · split at h
        · rcases h with ⟨o, _, ho⟩ | ⟨_, _, _, _, ho, hb⟩ <;> cases ho; exact hb
        · rcases h with ⟨o, _, ho⟩ | ⟨_, _, _, _, ho, _⟩ <;> cases ho; exact .inr rfl
      · rcases h with ⟨o, _, ho⟩ | ⟨_, _, _, _, ho, _⟩ <;> cases ho; exact .inl rfl
  | _ => simpa [Mem.norm] using h

theorem keeps_ambRep {m m₂ : Mem} (hk : Keeps m m₂) : m₂.ambRep = m.ambRep := by
  have := congrArg Mem.ambRep hk.rest; simpa using this

theorem keeps_ambNext {m m₂ : Mem} (hk : Keeps m m₂) : m₂.ambNext = m.ambNext := by
  have := congrArg Mem.ambNext hk.rest; simpa using this

theorem keeps_constraints {m m₂ : Mem} (hk : Keeps m m₂) : m₂.constraints = m.constraints := by
  have := congrArg Mem.constraints hk.rest; simpa using this

theorem keeps_ambChoice {m m₂ : Mem} (hk : Keeps m m₂) : m₂.ambChoice = m.ambChoice := by
  have := congrArg Mem.ambChoice hk.rest; simpa using this

namespace MemOK

variable {m m' : Mem}

theorem fresh (h : MemOK m) : Mem.Fresh m := h.minv.bounded

/-- **Everything the environment can reach is shared.** -/
theorem envClosed (h : MemOK m) : m.EnvClosed := by
  intro b blk hr hb
  obtain ⟨-, ⟨blk₁, hb₁, he⟩ | ⟨w, hw, -⟩ | ⟨b', blk', i, hb', -, hs', hi, p, hp, hpb⟩⟩ := hr
  · rw [hb] at hb₁; cases hb₁; exact h.exposed _ _ hb he
  · simp at hw
  · obtain ⟨blk₀, hb₀, hs₀⟩ := h.words b' blk' i p hb' hs' hi hp b (ptrBlock_of_norm hpb)
    rw [hb] at hb₀; cases hb₀; exact hs₀

/-- **The shared bytes' dead fragments are resolved**, so a handover to
the environment is no placement refusal (`Mem.RevealShared.done`). -/
theorem sharedResolved (h : MemOK m) : m.SharedResolved := by
  rintro p ⟨a, b, blk, base, i, ⟨hb, -, hobj, hsh, -, h1, h2⟩, hc⟩ b₀ off sb blk₀ hn hb₀
  obtain ⟨blk₁, hb₁, -, ha⟩ := h.frags b blk _ p i hb hobj hsh (by omega) hc b₀ (ptrBlock_of_norm (by rw [hn]; exact .inl ⟨off, sb, rfl⟩))
  rw [hb₀] at hb₁; cases hb₁; exact ha

/-- A change of the blocks that keeps every block's flags and size, and
the contents of the shared ones. -/
theorem of_flags (h : MemOK m) (hw : MInv m') (hcl : Clocked m') (hcons : ConsBelow m' m'.next)
    (hfl : ∀ b blk', m'.blocks b = some blk' → (blk'.shared = false ∧ blk'.exposed = false) ∨
      ∃ blk, m.blocks b = some blk ∧ blk'.shared = blk.shared ∧
        blk'.exposed = blk.exposed ∧ blk'.size = blk.size ∧ blk'.kind = blk.kind ∧ blk'.addr = blk.addr ∧
        (blk.shared = true → blk'.contents = blk.contents))
    (hback : ∀ b blk, m.blocks b = some blk → blk.shared = true → ∃ blk', m'.blocks b = some blk' ∧ blk'.shared = true)
    (hamb : AmbFresh m') (hadj : AmbAdj m') (hne : NoEmptyExposed m') :
    MemOK m' where
  ambFresh := hamb
  ambAdj := hadj
  noEmptyExposed := hne
  minv := hw
  clocked := hcl
  cons := hcons
  exposed b blk' hb he := by
    rcases hfl b blk' hb with ⟨-, hx⟩ | ⟨blk, hb₀, hs, hx, -⟩
    · rw [hx] at he; cases he
    rw [hs]; exact h.exposed b blk hb₀ (hx ▸ he)
  words b blk' i p hb hs hi hp b₀ hpb := by
    rcases hfl b blk' hb with ⟨hx, -⟩ | ⟨blk, hb₀, hs', -, hsz, -, -, hc⟩
    · rw [hx] at hs; cases hs
    have hsb : blk.shared = true := hs' ▸ hs
    have hg : Mem.getBytes blk' i 8 = Mem.getBytes blk i 8 := by simp [Mem.getBytes, hc hsb]
    obtain ⟨blk₀, hb₀', hs₀⟩ := h.words b blk i p hb₀ hsb (hsz ▸ hi) (hg ▸ hp) b₀ hpb
    exact hback b₀ blk₀ hb₀' hs₀
  frags b blk' i p k hb hobj hs hi hc b₀ hpb := by
    rcases hfl b blk' hb with ⟨hx, -⟩ | ⟨blk, hb₀, hs', -, hsz, hk, -, hcc⟩
    · rw [hx] at hs; cases hs
    have hsb : blk.shared = true := hs' ▸ hs
    have hobj' : blk.isObject = true := by unfold Block.isObject at hobj ⊢; rw [← hk]; exact hobj
    obtain ⟨blk₀, hb₀', hs₀, ha₀⟩ := h.frags b blk i p k hb₀ hobj' hsb (hsz ▸ hi) (by rw [← hcc hsb]; exact hc) b₀ hpb
    obtain ⟨blk₁, hb₁, hs₁⟩ := hback b₀ blk₀ hb₀' hs₀
    rcases hfl b₀ blk₁ hb₁ with ⟨hx, -⟩ | ⟨blk₂, hb₂, -, -, -, -, ha, -⟩
    · rw [hx] at hs₁; cases hs₁
    rw [hb₀'] at hb₂; cases hb₂
    exact ⟨blk₁, hb₁, hs₁, ha ▸ ha₀⟩

/-- **A write of bytes to a block not shared.** -/
theorem setMem (h : MemOK m) {b : BlockId} (hb : ∀ blk, m.blocks b = some blk → blk.shared = false) (off : Nat)
    (bs : List AByte) (hbs : AmbJoin m (BytesAmb bs) := by amb_none) : MemOK (VerifiedCC.Logic.setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hblk =>
    have hsh := hb blk hblk
    refine h.of_flags ((VerifiedCC.Proof.CStep.pres_update (blk' := Mem.setBytes blk off bs) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) h.minv).1
      ?_ (fun c hc => h.cons c (by simpa [Mem.update] using hc)) (fun b' blk' hb' => ?_) (fun b' blk₀ hb' hs => ?_)
      (h.ambFresh.join hbs rfl rfl fun _ _ _ => AmbAt.update_setBytes hblk off bs)
      (h.ambAdj.join hbs (KeepsAddr.update hblk rfl rfl) fun _ _ _ => AmbAt.update_setBytes hblk off bs)
      (h.noEmptyExposed.setBytes hblk off bs)
    · have := clocked_setMem h.clocked b off bs
      simpa [VerifiedCC.Logic.setMem, hblk] using this
    · by_cases e : b' = b
      · subst e; simp [Mem.update] at hb'; subst hb'
        exact .inr ⟨blk, hblk, rfl, rfl, rfl, rfl, rfl, fun hs => by rw [hsh] at hs; cases hs⟩
      · simp [Mem.update, e] at hb'; exact .inr ⟨blk', hb', rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · by_cases e : b' = b
      · subst e; rw [hblk] at hb'; cases hb'; rw [hsh] at hs; cases hs
      · exact ⟨blk₀, by simp [Mem.update, e, hb'], hs⟩
  · exact h

/-- **A write of integer bytes to any block**, shared or not: integer
bytes are no pointer's, so every whole pointer and every fragment the
block holds afterwards it held before. -/
theorem setMem_ints (h : MemOK m) (b : BlockId) (off : Nat) {bs : List AByte}
    (hbs : ∀ x ∈ bs, ∃ v, x = .int v) : MemOK (VerifiedCC.Logic.setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hblk =>
    have hw := (VerifiedCC.Proof.CStep.pres_update (blk' := Mem.setBytes blk off bs) hblk
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl h.minv).1
    have hcl : Clocked (m.update b (Mem.setBytes blk off bs)) := by
      have := clocked_setMem h.clocked b off bs
      simpa [VerifiedCC.Logic.setMem, hblk] using this
    -- The blocks afterwards, and their flags.
    have hblocks : ∀ b' blk', (m.update b (Mem.setBytes blk off bs)).blocks b' = some blk' →
        ∃ blk₀, m.blocks b' = some blk₀ ∧ blk'.shared = blk₀.shared ∧ blk'.exposed = blk₀.exposed ∧
          blk'.size = blk₀.size ∧ blk'.kind = blk₀.kind ∧ blk'.addr = blk₀.addr ∧
          ∀ j, blk'.contents j ∈ bs ∨ blk'.contents j = blk₀.contents j := by
      intro b' blk' hb'
      by_cases e : b' = b
      · subst e
        simp only [Mem.update, ite_true, Option.some.injEq] at hb'
        subst hb'
        exact ⟨blk, hblk, rfl, rfl, rfl, rfl, rfl, setBytes_contents_cases blk off bs⟩
      · simp only [Mem.update, e, ite_false] at hb'
        exact ⟨blk', hb', rfl, rfl, rfl, rfl, rfl, fun _ => .inr rfl⟩
    have hback : ∀ b' blk₀, m.blocks b' = some blk₀ → ∃ blk', (m.update b (Mem.setBytes blk off bs)).blocks b' =
        some blk' ∧ blk'.shared = blk₀.shared ∧ blk'.addr = blk₀.addr := by
      intro b' blk₀ hb'
      by_cases e : b' = b
      · subst e; rw [hblk] at hb'; cases hb'
        exact ⟨Mem.setBytes blk off bs, by simp [Mem.update], rfl, rfl⟩
      · exact ⟨blk₀, by simp [Mem.update, e, hb'], rfl, rfl⟩
    have hat : ∀ b₁ b₂ j, (m.update b (Mem.setBytes blk off bs)).AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j :=
      fun _ _ _ ha => (AmbAt.update_setBytes hblk off bs ha).resolve_right
        fun ⟨s, k, hm⟩ => by obtain ⟨v, hv⟩ := hbs _ hm; cases hv
    refine ⟨hw, hcl, fun c hc => h.cons c (by simpa [Mem.update] using hc), ?_, ?_, ?_,
      h.ambFresh.sub rfl rfl hat, h.ambAdj.sub (KeepsAddr.update hblk rfl rfl) hat,
      h.noEmptyExposed.setBytes hblk off bs⟩
    · intro b' blk' hb' he
      obtain ⟨blk₀, hb₀, hs, hx, -⟩ := hblocks b' blk' hb'
      rw [hs]; exact h.exposed b' blk₀ hb₀ (hx ▸ he)
    · intro b' blk' i p hb' hs hi hp b₀ hpb
      obtain ⟨blk₀, hb₀, hs', -, hsz, -, -, hc⟩ := hblocks b' blk' hb'
      -- Each byte of the window is a fragment, so the block's own.
      have hwin : Mem.getBytes blk' i 8 = Mem.getBytes blk₀ i 8 := by
        have hfr : ∀ j < 8, ∃ k, blk'.contents (i + j) = .frag p k := by
          intro j hj
          simp only [Mem.wholePtr] at hp
          split at hp
          · rename_i heq
            split at hp
            · rename_i hall
              cases hp
              have := congrArg (fun l => l[j]?) hall
              simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
              exact ⟨j, by simpa using this⟩
            · cases hp
          · cases hp
        apply List.ext_getElem (by simp [Mem.getBytes])
        intro j h1 h2
        simp only [Mem.getBytes, List.length_map, List.length_range] at h1
        obtain ⟨k, hk⟩ := hfr j h1
        simp only [Mem.getBytes, List.getElem_map, List.getElem_range]
        rcases hc (i + j) with hm | he'
        · obtain ⟨v, hv⟩ := hbs _ hm; rw [hk] at hv; cases hv
        · exact he'
      obtain ⟨blk₁, hb₁, hs₁⟩ := h.words b' blk₀ i p hb₀ (hs' ▸ hs) (hsz ▸ hi) (hwin ▸ hp) b₀ hpb
      obtain ⟨blk₂, hb₂, hs₂, -⟩ := hback b₀ blk₁ hb₁
      exact ⟨blk₂, hb₂, hs₂ ▸ hs₁⟩
    · intro b' blk' i p k hb' hobj hs hi hcf b₀ hpb
      obtain ⟨blk₀, hb₀, hs', -, hsz, hk, -, hc⟩ := hblocks b' blk' hb'
      have hobj' : blk₀.isObject = true := by unfold Block.isObject at hobj ⊢; rw [← hk]; exact hobj
      have hcf' : blk₀.contents i = .frag p k := by
        rcases hc i with hm | he'
        · obtain ⟨v, hv⟩ := hbs _ hm; rw [hcf] at hv; cases hv
        · rw [← he']; exact hcf
      obtain ⟨blk₁, hb₁, hs₁, ha₁⟩ := h.frags b' blk₀ i p k hb₀ hobj' (hs' ▸ hs) (hsz ▸ hi) hcf' b₀ hpb
      obtain ⟨blk₂, hb₂, hs₂, ha₂⟩ := hback b₀ blk₁ hb₁
      exact ⟨blk₂, hb₂, hs₂ ▸ hs₁, ha₂ ▸ ha₁⟩
  · exact h

/-- **A store of an integer to any block**, shared or not. -/
theorem storeMem_any (h : MemOK m) (b : BlockId) (n : Nat) (v : Int) : MemOK (VerifiedCC.Logic.storeMem m b n v) := by
  rw [storeMem_eq_setMem]
  exact h.setMem_ints b 0 (by intro x hx; simp at hx; obtain ⟨a, -, rfl⟩ := hx; exact ⟨a, rfl⟩)

/-- **A store of an integer to a block not shared.** -/
theorem storeMem (h : MemOK m) {b : BlockId} (hb : ∀ blk, m.blocks b = some blk → blk.shared = false) (n : Nat)
    (v : Int) : MemOK (VerifiedCC.Logic.storeMem m b n v) := h.setMem hb _ _

/-- **An allocation of a block not shared** (as the units' are). -/
theorem alloc (h : MemOK m) {size align : Nat} {ty : DeclTy} {kd : BlockKind} {o : Owner} {rl : Bool}
    (hal : 0 < align) (hfit : align + size ≤ addrBound) : MemOK (m.alloc size align ty kd o rl).1 := by
  obtain ⟨pl, hc⟩ := h.minv.consistent
  obtain ⟨pl', hc', -⟩ := VerifiedCC.Proof.CStep.alloc_consistent (ty := ty) (k := kd) (o := o) (rl := rl) hc
    h.fresh hal hfit (fun c hc _ => ⟨locOf_upd (h.cons c hc).1 (Nat.le_refl _), locOf_upd (h.cons c hc).2 (Nat.le_refl _)⟩)
  refine h.of_flags ((VerifiedCC.Proof.CStep.alloc_pres ⟨pl', hc'⟩) h.minv).1 (clocked_alloc h.clocked)
    ((consBelow_alloc h.cons).mono (by simp [Mem.alloc])) (fun b blk' hb => ?_) (fun b blk hb hs => ?_)
    (h.ambFresh.sub rfl rfl fun _ _ _ => AmbAt.alloc)
    (h.ambAdj.sub (KeepsAddr.alloc (h.fresh _ (Nat.le_refl _))) fun _ _ _ => AmbAt.alloc) h.noEmptyExposed.alloc
  · simp only [Mem.alloc, Mem.update] at hb
    split at hb
    · cases hb; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨blk', hb, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · refine ⟨blk, ?_, hs⟩
    have hne : b ≠ m.next := fun e => by rw [e, h.fresh _ (Nat.le_refl _)] at hb; cases hb
    simp [Mem.alloc, Mem.update, hne, hb]

/-- **A free of a live block.** -/
theorem free (h : MemOK m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    MemOK (m.free b blk) := by
  refine h.of_flags (VerifiedCC.Proof.CStep.free_pres h.minv hb hal).1 (clocked_free h.clocked)
    (consBelow_free h.cons) (fun b' blk' hb' => ?_) (fun b' blk₀ hb' hs => ?_)
    (h.ambFresh.sub rfl rfl fun _ _ _ => AmbAt.free)
    (h.ambAdj.sub (KeepsAddr.free hb) fun _ _ _ => AmbAt.free) h.noEmptyExposed.free
  · simp only [Mem.free, Mem.update] at hb'
    split at hb'
    · next e => subst e; cases hb'; exact .inr ⟨blk, hb, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact .inr ⟨blk', hb', rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · by_cases e : b' = b
    · subst e; rw [hb] at hb'; cases hb'
      exact ⟨{ blk with alive := false, died := some m.clock }, by simp [Mem.free, Mem.update], hs⟩
    · exact ⟨blk₀, by simp [Mem.free, Mem.update, e, hb'], hs⟩

/-- The end of a scope of one live block. -/
theorem freeAll_one (h : MemOK m) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (hal : blk.alive = true) :
    MemOK (m.freeAll [b]) := by
  simp only [Mem.freeAll, hb]; exact h.free hb hal

/-- The end of a scope of two live blocks. -/
theorem freeAll_two (h : MemOK m) {b c : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ha : blk.alive = true) (hc : m.blocks c = some blk') (ha' : blk'.alive = true) (hne : c ≠ b) :
    MemOK (m.freeAll [b, c]) := by
  have hc' : (m.free b blk).blocks c = some blk' := by simp [Mem.free, Mem.update, hne, hc]
  simp only [Mem.freeAll, hb]
  exact (h.free hb ha).freeAll_one hc' ha'

/-- The end of a scope with no block. -/
theorem freeAll_nil (h : MemOK m) : MemOK (m.freeAll []) := h

/-- **A call that keeps its caller's memory**, and leaves a placement. -/
theorem keeps (h : MemOK m) {m₂ : Mem} (hk : Keeps m m₂) (hpl : ∃ pl, Consistent m₂ pl) : MemOK m₂ := by
  have hat : ∀ b₁ b₂ j, m₂.AmbAt b₁ b₂ j → m.AmbAt b₁ b₂ j := by
    intro b₁ b₂ j ha
    refine (AmbAt.of_blocks (m := m) (m' := m₂) (X := fun _ _ _ => False) (keeps_constraints hk) hk.ext
      (fun b blk' i s k b₁ b₂ j hb hal hobj hi hc => ?_) ha).elim id False.elim
    by_cases hlt : b < m.next
    · rw [hk.old b hlt] at hb; exact .inl (AmbAt.of_byte hb hal hobj hi hc)
    · rw [(hk.dead b blk' (Nat.le_of_not_lt hlt) hb).1] at hal; cases hal
  refine h.of_flags ⟨hk.fresh, fun b blk hb hal => ?_, hpl⟩ (hk.clocked h.clocked) ((hk.consBelow h.cons).mono hk.next_le)
    (fun b blk' hb => ?_) (fun b blk hb hs => ?_) (h.ambFresh.sub (keeps_ambRep hk) (keeps_ambNext hk) hat (keeps_ambChoice hk))
    (h.ambAdj.sub (KeepsAddr.of_old h.fresh hk.old) hat) (fun b blk hb hal => ?_)
  · by_cases hlt : b < m.next
    · rw [hk.old b hlt] at hb; exact h.minv.died b blk hb hal
    · rw [(hk.dead b blk (Nat.le_of_not_lt hlt) hb).1] at hal; cases hal
  · by_cases hlt : b < m.next
    · rw [hk.old b hlt] at hb; exact .inr ⟨blk', hb, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact .inl (hk.priv b blk' (Nat.le_of_not_lt hlt) hb)
  · have hlt : b < m.next := Nat.lt_of_not_le fun hle => by rw [h.fresh b hle] at hb; cases hb
    exact ⟨blk, by rw [hk.old b hlt]; exact hb, hs⟩
  · by_cases hlt : b < m.next
    · rw [hk.old b hlt] at hb; exact h.noEmptyExposed b blk hb hal
    · rw [(hk.dead b blk (Nat.le_of_not_lt hlt) hb).1] at hal; cases hal

/-- A call recorded by an external call step. -/
theorem recordExt (h : MemOK m) (sym : String) (hh : Nat) (c : VerifiedCC.C.ExtCall)
    (hv : AmbJoin m (ValsAmb c.vals) := by amb_none) : MemOK (m.recordExt sym hh c) :=
  ⟨(VerifiedCC.Proof.CStep.recordExt_pres m sym hh c h.minv).1, h.clocked, h.cons, h.exposed, h.words, h.frags,
    h.ambFresh.join hv rfl rfl fun _ _ _ => AmbAt.recordExt,
    h.ambAdj.join hv (KeepsAddr.refl m) fun _ _ _ => AmbAt.recordExt, h.noEmptyExposed⟩

/-- The environment's operations that read nothing keep the invariant's
other parts. -/
theorem envOps_aux {A : Nat → Prop} {ops : List EnvOp} (he : Mem.EnvOps A m ops m') (hr : Libc.NoReads ops) :
    Mem.Fresh m → Clocked m → ConsBelow m m.next → ExposedShared m → WordsShared m → FragsShared m →
      Mem.Fresh m' ∧ Clocked m' ∧ ConsBelow m' m'.next ∧ ExposedShared m' ∧ WordsShared m' ∧ FragsShared m' := by
  induction he with
  | nil => exact fun a b c d e f => ⟨a, b, c, d, e, f⟩
  | read => exact absurd rfl (hr _ List.mem_cons_self _ _)
  | @write m₀ _ a v ops b blk base hs hwr _ ih =>
    intro hfr hcl hcons hex hwd hfg
    have hb := hs.1
    refine ih (fun op hop => hr op (by simp [hop])) ?_ ?_ (fun c hc => hcons c (by simpa [Mem.update] using hc)) ?_ ?_ ?_
    · intro b' hle
      have hne : b' ≠ b := fun e => by subst e; rw [hfr _ hle] at hb; cases hb
      simp [Mem.update, hne, hfr b' hle]
    · intro b' blk' d hb' hd
      simp only [Mem.update] at hb' ⊢
      split at hb'
      · next e => subst e; cases hb'; exact hcl b' blk d hb hd
      · exact hcl b' blk' d hb' hd
    · intro b' blk' hb' he'
      simp only [Mem.update] at hb'
      split at hb'
      · next e => subst e; cases hb'; exact hex b' blk hb he'
      · exact hex b' blk' hb' he'
    · intro b' blk' i p hb' hsh hi hp b₀ hpb
      have hback : ∀ blk₀, m₀.blocks b₀ = some blk₀ → blk₀.shared = true →
          ∃ blk₁, (m₀.update b (Mem.setBytes blk (a - base) [.int v])).blocks b₀ = some blk₁ ∧ blk₁.shared = true := by
        intro blk₀ hb₀ hs₀
        by_cases e : b₀ = b
        · subst e; rw [hb] at hb₀; obtain rfl := Option.some.inj hb₀
          exact ⟨Mem.setBytes blk (a - base) [.int v], by simp [Mem.update], hs₀⟩
        · exact ⟨blk₀, by simp [Mem.update, e, hb₀], hs₀⟩
      simp only [Mem.update] at hb'
      split at hb'
      · next e =>
        subst e; cases hb'
        obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk i p hb hsh hi
          (by rw [← VerifiedCC.Proof.CallSpec.getBytes_setInt hp]; exact hp) b₀ hpb
        exact hback blk₀ hb₀ hs₀
      · obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk' i p hb' hsh hi hp b₀ hpb
        exact hback blk₀ hb₀ hs₀
    · intro b' blk' i p k hb' hobj hsh hi hc b₀ hpb
      have hback : ∀ blk₀, m₀.blocks b₀ = some blk₀ → blk₀.shared = true → blk₀.addr.isSome = true →
          ∃ blk₁, (m₀.update b (Mem.setBytes blk (a - base) [.int v])).blocks b₀ = some blk₁ ∧
            blk₁.shared = true ∧ blk₁.addr.isSome = true := by
        intro blk₀ hb₀ hs₀ ha₀
        by_cases e : b₀ = b
        · subst e; rw [hb] at hb₀; obtain rfl := Option.some.inj hb₀
          exact ⟨Mem.setBytes blk (a - base) [.int v], by simp [Mem.update], hs₀, ha₀⟩
        · exact ⟨blk₀, by simp [Mem.update, e, hb₀], hs₀, ha₀⟩
      simp only [Mem.update] at hb'
      split at hb'
      · next e =>
        subst e; cases hb'
        simp only [Mem.setBytes] at hc
        split at hc
        · next hin =>
          have h0 : i - (a - base) = 0 := by simp at hin; omega
          rw [h0] at hc; simp at hc
        · obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk i p k hb hobj hsh hi hc b₀ hpb
          exact hback blk₀ hb₀ hs₀ ha₀
      · obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk' i p k hb' hobj hsh hi hc b₀ hpb
        exact hback blk₀ hb₀ hs₀ ha₀
  | @alloc m₀ _ a n ops blk _ _ hb _ _ _ ih =>
    intro hfr hcl hcons hex hwd hfg
    have hcont : blk.contents = fun _ => .undef := by simp [Mem.alloc, Mem.update] at hb; rw [← hb]
    have hdied : blk.died = none := by simp [Mem.alloc, Mem.update] at hb; rw [← hb]
    have hold : ∀ b', b' ≠ m₀.next → ((m₀.alloc n 1 .unknown (.object true) .envHeap false).1.update m₀.next
        { blk with addr := some a, exposed := true, shared := true }).blocks b' = m₀.blocks b' := by
      intro b' hne; simp [Mem.alloc, Mem.update, hne]
    have hnew : ((m₀.alloc n 1 .unknown (.object true) .envHeap false).1.update m₀.next
        { blk with addr := some a, exposed := true, shared := true }).blocks m₀.next =
        some { blk with addr := some a, exposed := true, shared := true } := by simp [Mem.update]
    have hlt : ∀ b' blk', m₀.blocks b' = some blk' → b' ≠ m₀.next := fun b' blk' h e => by
      subst e; rw [hfr _ (Nat.le_refl _)] at h; cases h
    refine ih (fun op hop => hr op (by simp [hop])) ?_ ?_
      (fun c hc => (hcons c (by simpa [Mem.alloc, Mem.update] using hc)).imp (·.mono (by simp [Mem.alloc, Mem.update]))
        (·.mono (by simp [Mem.alloc, Mem.update]))) ?_ ?_ ?_
    · intro b' hle
      have hle' : m₀.next + 1 ≤ b' := hle
      have hne : b' ≠ m₀.next := by bomega
      rw [hold b' hne]; exact hfr b' (by bomega)
    · intro b' blk' d hb' hd
      by_cases e : b' = m₀.next
      · subst e; rw [hnew] at hb'; cases hb'; simp [hdied] at hd
      · rw [hold b' e] at hb'
        have := hcl b' blk' d hb' hd
        simp [Mem.alloc, Mem.update]; omega
    · intro b' blk' hb' _
      by_cases e : b' = m₀.next
      · subst e; rw [hnew] at hb'; cases hb'; rfl
      · rw [hold b' e] at hb'; exact hex b' blk' hb' ‹_›
    · intro b' blk' i p hb' hsh hi hp b₀ hpb
      by_cases e : b' = m₀.next
      · subst e; rw [hnew] at hb'; cases hb'
        simp [Mem.getBytes, hcont, List.range_succ, Mem.wholePtr] at hp
      · rw [hold b' e] at hb'
        obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk' i p hb' hsh hi hp b₀ hpb
        exact ⟨blk₀, by rw [hold b₀ (hlt _ _ hb₀)]; exact hb₀, hs₀⟩
    · intro b' blk' i p k hb' hobj hsh hi hc b₀ hpb
      by_cases e : b' = m₀.next
      · subst e; rw [hnew] at hb'; cases hb'
        simp [hcont] at hc
      · rw [hold b' e] at hb'
        obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk' i p k hb' hobj hsh hi hc b₀ hpb
        exact ⟨blk₀, by rw [hold b₀ (hlt _ _ hb₀)]; exact hb₀, hs₀, ha₀⟩
  | @free m₀ _ a ops b blk hb hal hown ha _ ih =>
    intro hfr hcl hcons hex hwd hfg
    refine ih (fun op hop => hr op (by simp [hop])) ?_ (clocked_free hcl) (consBelow_free hcons) ?_ ?_ ?_
    · intro b' hle
      have hne : b' ≠ b := fun e => by subst e; rw [hfr _ hle] at hb; cases hb
      simp [Mem.free, Mem.update, hne, hfr b' hle]
    · intro b' blk' hb' he'
      simp only [Mem.free, Mem.update] at hb'
      split at hb'
      · next e => subst e; cases hb'; exact hex b' blk hb he'
      · exact hex b' blk' hb' he'
    · intro b' blk' i p hb' hsh hi hp b₀ hpb
      have hback : ∀ blk₀, m₀.blocks b₀ = some blk₀ → blk₀.shared = true →
          ∃ blk₁, (m₀.free b blk).blocks b₀ = some blk₁ ∧ blk₁.shared = true := by
        intro blk₀ hb₀ hs₀
        by_cases e : b₀ = b
        · subst e; rw [hb] at hb₀; obtain rfl := Option.some.inj hb₀
          exact ⟨{ blk with alive := false, died := some m₀.clock }, by simp [Mem.free, Mem.update], hs₀⟩
        · exact ⟨blk₀, by simp [Mem.free, Mem.update, e, hb₀], hs₀⟩
      simp only [Mem.free, Mem.update] at hb'
      split at hb'
      · next e =>
        subst e; cases hb'
        obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk i p hb hsh hi hp b₀ hpb
        exact hback blk₀ hb₀ hs₀
      · obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk' i p hb' hsh hi hp b₀ hpb
        exact hback blk₀ hb₀ hs₀
    · intro b' blk' i p k hb' hobj hsh hi hc b₀ hpb
      have hback : ∀ blk₀, m₀.blocks b₀ = some blk₀ → blk₀.shared = true → blk₀.addr.isSome = true →
          ∃ blk₁, (m₀.free b blk).blocks b₀ = some blk₁ ∧ blk₁.shared = true ∧ blk₁.addr.isSome = true := by
        intro blk₀ hb₀ hs₀ ha₀
        by_cases e : b₀ = b
        · subst e; rw [hb] at hb₀; obtain rfl := Option.some.inj hb₀
          exact ⟨{ blk with alive := false, died := some m₀.clock }, by simp [Mem.free, Mem.update], hs₀, ha₀⟩
        · exact ⟨blk₀, by simp [Mem.free, Mem.update, e, hb₀], hs₀, ha₀⟩
      simp only [Mem.free, Mem.update] at hb'
      split at hb'
      · next e =>
        subst e; cases hb'
        obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk i p k hb hobj hsh hi hc b₀ hpb
        exact hback blk₀ hb₀ hs₀ ha₀
      · obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk' i p k hb' hobj hsh hi hc b₀ hpb
        exact hback blk₀ hb₀ hs₀ ha₀
  | output _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | input _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | @loaderWrite m₀ _ sy off v ops b blk _ hb _ _ _ _ _ ih =>
    intro hfr hcl hcons hex hwd hfg
    refine ih (fun op hop => hr op (by simp [hop])) ?_ ?_ (fun c hc => hcons c (by simpa [Mem.update] using hc)) ?_ ?_ ?_
    · intro b' hle
      have hne : b' ≠ b := fun e => by subst e; rw [hfr _ hle] at hb; cases hb
      simp [Mem.update, hne, hfr b' hle]
    · intro b' blk' d hb' hd
      simp only [Mem.update] at hb' ⊢
      split at hb'
      · next e => subst e; cases hb'; exact hcl b' blk d hb hd
      · exact hcl b' blk' d hb' hd
    · intro b' blk' hb' he'
      simp only [Mem.update] at hb'
      split at hb'
      · next e => subst e; cases hb'; exact hex b' blk hb he'
      · exact hex b' blk' hb' he'
    · intro b' blk' i p hb' hsh hi hp b₀ hpb
      have hback : ∀ blk₀, m₀.blocks b₀ = some blk₀ → blk₀.shared = true →
          ∃ blk₁, (m₀.update b (Mem.setBytes blk off [.int v])).blocks b₀ = some blk₁ ∧ blk₁.shared = true := by
        intro blk₀ hb₀ hs₀
        by_cases e : b₀ = b
        · subst e; rw [hb] at hb₀; obtain rfl := Option.some.inj hb₀
          exact ⟨Mem.setBytes blk off [.int v], by simp [Mem.update], hs₀⟩
        · exact ⟨blk₀, by simp [Mem.update, e, hb₀], hs₀⟩
      simp only [Mem.update] at hb'
      split at hb'
      · next e =>
        subst e; cases hb'
        obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk i p hb hsh hi
          (by rw [← VerifiedCC.Proof.CallSpec.getBytes_setInt hp]; exact hp) b₀ hpb
        exact hback blk₀ hb₀ hs₀
      · obtain ⟨blk₀, hb₀, hs₀⟩ := hwd b' blk' i p hb' hsh hi hp b₀ hpb
        exact hback blk₀ hb₀ hs₀
    · intro b' blk' i p k hb' hobj hsh hi hc b₀ hpb
      have hback : ∀ blk₀, m₀.blocks b₀ = some blk₀ → blk₀.shared = true → blk₀.addr.isSome = true →
          ∃ blk₁, (m₀.update b (Mem.setBytes blk off [.int v])).blocks b₀ = some blk₁ ∧ blk₁.shared = true ∧
            blk₁.addr.isSome = true := by
        intro blk₀ hb₀ hs₀ ha₀
        by_cases e : b₀ = b
        · subst e; rw [hb] at hb₀; obtain rfl := Option.some.inj hb₀
          exact ⟨Mem.setBytes blk off [.int v], by simp [Mem.update], hs₀, ha₀⟩
        · exact ⟨blk₀, by simp [Mem.update, e, hb₀], hs₀, ha₀⟩
      simp only [Mem.update] at hb'
      split at hb'
      · next e =>
        subst e; cases hb'
        have hc' : blk.contents i = .frag p k := by
          simp only [Mem.setBytes] at hc
          split at hc
          · next h =>
            have h0 : i - off = 0 := by simp at h; omega
            rw [h0] at hc; simp at hc
          · exact hc
        obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk i p k hb hobj hsh hi hc' b₀ hpb
        exact hback blk₀ hb₀ hs₀ ha₀
      · obtain ⟨blk₀, hb₀, hs₀, ha₀⟩ := hfg b' blk' i p k hb' hobj hsh hi hc b₀ hpb
        exact hback blk₀ hb₀ hs₀ ha₀
  | handoff _ _ _ ih => exact ih (fun op hop => hr op (by simp [hop]))

/-- A change of one block of a memory with none from `next` on. -/
theorem fresh_update {m : Mem} (hf : Mem.Fresh m) {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk) :
    Mem.Fresh (m.update b blk') := by
  intro b' hle
  have hne : b' ≠ b := fun e => by subst e; rw [hf _ hle] at hb; cases hb
  simp [Mem.update, hne, hf b' hle]

/-- The environment's operations that read nothing keep the identifiers
fresh and the candidates adjacent: they write integers, allocate blocks
with no fragment, and move no block. -/
theorem ambFresh_envOps {A : Nat → Prop} {ops : List EnvOp} (he : Mem.EnvOps A m ops m') (hr : Libc.NoReads ops) :
    Mem.Fresh m → AmbFresh m → AmbAdj m → AmbFresh m' ∧ AmbAdj m' := by
  induction he with
  | nil => exact fun _ h h' => ⟨h, h'⟩
  | read => exact absurd rfl (hr _ List.mem_cons_self _ _)
  | @write m₀ _ a v ops b blk base hs hwr _ ih =>
    intro hf h h'
    have hat : ∀ b₁ b₂ j, (m₀.update b (Mem.setBytes blk (a - base) [.int v])).AmbAt b₁ b₂ j → m₀.AmbAt b₁ b₂ j :=
      fun _ _ _ ha => (AmbAt.update_setBytes hs.1 _ _ ha).resolve_right fun ⟨s, k, hm⟩ => by simp at hm
    exact ih (fun op hop => hr op (by simp [hop])) (fresh_update hf hs.1) (h.sub rfl rfl hat)
      (h'.sub (KeepsAddr.update hs.1 rfl rfl) hat)
  | @alloc m₀ _ a n ops blk _ _ hb _ _ _ ih =>
    intro hf h h'
    have hcont : blk.contents = fun _ => .undef := by simp [Mem.alloc, Mem.update] at hb; rw [← hb]
    have hat : ∀ b₁ b₂ j, ((m₀.alloc n 1 .unknown (.object true) .envHeap false).1.update m₀.next
        { blk with addr := some a, exposed := true, shared := true }).AmbAt b₁ b₂ j → m₀.AmbAt b₁ b₂ j :=
      fun _ _ _ ha => AmbAt.alloc (AmbAt.update_noFrag (fun i p k hc => by simp [hcont] at hc) ha)
    refine ih (fun op hop => hr op (by simp [hop])) (fresh_update (fresh_alloc hf) hb) (h.sub rfl rfl hat)
      (h'.sub (KeepsAddr.of_ne (hf _ (Nat.le_refl _)) fun b' e => ?_) hat)
    simp [Mem.alloc, Mem.update, e]
  | @free m₀ _ a ops b blk hb _ _ _ _ ih =>
    intro hf h h'
    exact ih (fun op hop => hr op (by simp [hop])) (fresh_update hf hb) (h.sub rfl rfl fun _ _ _ => AmbAt.free)
      (h'.sub (KeepsAddr.free hb) fun _ _ _ => AmbAt.free)
  | output _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | input _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | @loaderWrite m₀ _ sy off v ops b blk _ hb _ _ _ _ _ ih =>
    intro hf h h'
    have hat : ∀ b₁ b₂ j, (m₀.update b (Mem.setBytes blk off [.int v])).AmbAt b₁ b₂ j → m₀.AmbAt b₁ b₂ j :=
      fun _ _ _ ha => (AmbAt.update_setBytes hb _ _ ha).resolve_right fun ⟨s, k, hm⟩ => by simp at hm
    exact ih (fun op hop => hr op (by simp [hop])) (fresh_update hf hb) (h.sub rfl rfl hat)
      (h'.sub (KeepsAddr.update hb rfl rfl) hat)
  | handoff _ _ _ ih =>
    exact fun hf h h' => ih (fun op hop => hr op (by simp [hop])) hf (h.sub rfl rfl fun _ _ _ ha => ha)
      (h'.sub (KeepsAddr.refl _) fun _ _ _ ha => ha)

/-- The environment's operations that read nothing make no empty live
exposed object: an allocation is of some bytes (`Mem.EnvOps.alloc`). -/
theorem noEmptyExposed_envOps {A : Nat → Prop} {ops : List EnvOp} (he : Mem.EnvOps A m ops m')
    (hr : Libc.NoReads ops) : NoEmptyExposed m → NoEmptyExposed m' := by
  induction he with
  | nil => exact id
  | read => exact absurd rfl (hr _ List.mem_cons_self _ _)
  | @write m₀ _ a v ops b blk base hs _ _ ih =>
    exact fun h => ih (fun op hop => hr op (by simp [hop])) (h.setBytes hs.1 _ _)
  | @alloc m₀ _ a n ops blk hn _ hb _ _ _ ih =>
    intro h
    have hsz : blk.size = n := by simp [Mem.alloc, Mem.update] at hb; rw [← hb]
    exact ih (fun op hop => hr op (by simp [hop]))
      (NoEmptyExposed.update (h.alloc (size := n) (align := 1) (ty := .unknown) (kd := .object true) (o := .envHeap)
        (rl := false)) fun _ _ _ => by simp only; rw [hsz]; exact hn)
  | free _ _ _ _ _ ih => exact fun h => ih (fun op hop => hr op (by simp [hop])) h.free
  | output _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | input _ ih => exact ih (fun op hop => hr op (by simp [hop]))
  | @loaderWrite m₀ _ sy off v ops b blk _ hb _ _ _ _ _ ih =>
    exact fun h => ih (fun op hop => hr op (by simp [hop])) (h.setBytes hb _ _)
  | handoff _ _ _ ih => exact fun h => ih (fun op hop => hr op (by simp [hop])) h

/-- **The environment's operations that read nothing.** -/
theorem envOps (h : MemOK m) {A : Nat → Prop} {ops : List EnvOp} (he : Mem.EnvOps A m ops m')
    (hr : Libc.NoReads ops) : MemOK m' := by
  obtain ⟨-, hcl, hcons, hex, hwd, hfg⟩ := envOps_aux he hr h.fresh h.clocked h.cons h.exposed h.words h.frags
  obtain ⟨hamb, hadj⟩ := ambFresh_envOps he hr h.fresh h.ambFresh h.ambAdj
  exact ⟨(VerifiedCC.Proof.CStep.envOps_pres he h.minv).1, hcl, hcons, hex, hwd, hfg, hamb, hadj,
    noEmptyExposed_envOps he hr h.noEmptyExposed⟩

/-- A declaration with no initialiser that resets a private block's bytes
(`ResetOf`). -/
theorem resetOf {m m' : Mem} (h : MemOK m) {b : BlockId} {n : Nat}
    (hb : ∀ blk, m.blocks b = some blk → blk.shared = false) (hr : ResetOf m b n m') : MemOK m' := by
  rcases hr with rfl | ⟨blk, hblk, -, -, rfl⟩
  · exact h
  have hsh := hb blk hblk
  refine h.of_flags ((VerifiedCC.Proof.CStep.pres_update (blk' := Mem.setBytes blk 0 (List.replicate n .undef)) hblk
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) h.minv).1 ?_ (fun c hc => h.cons c (by simpa [Mem.update] using hc))
    (fun b' blk' hb' => ?_)
    (fun b' blk₀ hb' hs => ?_)
    (h.ambFresh.sub rfl rfl fun _ _ _ ha => (AmbAt.update_setBytes hblk _ _ ha).resolve_right
      fun ⟨s, k, hm⟩ => by simp at hm)
    (h.ambAdj.sub (KeepsAddr.update hblk rfl rfl) fun _ _ _ ha => (AmbAt.update_setBytes hblk _ _ ha).resolve_right
      fun ⟨s, k, hm⟩ => by simp at hm)
    (h.noEmptyExposed.setBytes hblk _ _)
  · intro b' blk' d hb' hd
    by_cases e : b' = b
    · subst e; simp [Mem.update] at hb'; subst hb'
      have := h.clocked b' blk d hblk (by simpa [Mem.setBytes] using hd); simpa [Mem.update] using this
    · simp [Mem.update, e] at hb'; have := h.clocked b' blk' d hb' hd; simpa [Mem.update] using this
  · by_cases e : b' = b
    · subst e; simp [Mem.update] at hb'; subst hb'
      exact .inr ⟨blk, hblk, rfl, rfl, rfl, rfl, rfl, fun hs => by rw [hsh] at hs; cases hs⟩
    · simp [Mem.update, e] at hb'; exact .inr ⟨blk', hb', rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · by_cases e : b' = b
    · subst e; rw [hblk] at hb'; cases hb'; rw [hsh] at hs; cases hs
    · exact ⟨blk₀, by simp [Mem.update, e, hb'], hs⟩

/-- **Ambiguities memory already holds may join it**: they are issued, of
one pair per class with the rest, and adjacent (`AmbFresh`, `AmbAdj`). -/
theorem ambJoin_held (h : MemOK m) {X : BlockId → BlockId → Nat → Prop}
    (hX : ∀ b₁ b₂ j, X b₁ b₂ j → m.AmbAt b₁ b₂ j) : AmbJoin m X :=
  fun _ _ _ hx => ⟨h.ambFresh.below _ _ _ (hX _ _ _ hx),
    fun _ _ _ ha he => h.ambFresh.pairs _ _ _ _ _ _ (hX _ _ _ hx) (ha.elim id (hX _ _ _)) he,
    h.ambAdj _ _ _ (hX _ _ _ hx)⟩

/-- **Bytes read from memory may join it** (a copy: `ReadAt`, a live
object's bytes in range). -/
theorem ambJoin_read (h : MemOK m) {b : BlockId} {off n al : Nat} {bs : List AByte}
    (hr : ReadAt m b off n al) (hb : bytesAt m b off n = some bs) : AmbJoin m (BytesAmb bs) := by
  refine h.ambJoin_held fun b₁ b₂ j ⟨s, k, hm⟩ => ?_
  obtain ⟨blk, hblk, _, hal, hobj, hsz, -⟩ := hr
  simp only [bytesAt, hblk, Option.map_some, Option.some.injEq] at hb
  subst hb
  simp only [Mem.getBytes, List.mem_map, List.mem_range] at hm
  obtain ⟨i, hi, hc⟩ := hm
  exact .inl ⟨b, blk, off + i, s, k, hblk, hal, hobj, by omega, hc⟩

end MemOK

/-! ### Flags and external definitions kept -/

theorem resetOf_extCalls {m m' : Mem} {b : BlockId} {n : Nat} (hr : ResetOf m b n m') : m'.extCalls = m.extCalls := by
  rcases hr with rfl | ⟨blk, -, -, -, rfl⟩ <;> rfl

theorem storeMem_extCalls (m : Mem) (b : BlockId) (n : Nat) (v : Int) : (storeMem m b n v).extCalls = m.extCalls := by
  unfold storeMem; split <;> rfl

theorem alloc_extCalls (m : Mem) {size align ty kd o rl} : (m.alloc size align ty kd o rl).1.extCalls = m.extCalls := rfl

/-- A block's flags, alive and not shared, survive a store to it. -/
theorem storeMem_flags {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (n : Nat) (v : Int) :
    ∃ blk', (storeMem m b n v).blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.shared = blk.shared := by
  simp [storeMem, hb, Mem.update, Mem.setBytes]

/-- A block's flags, alive and not shared, survive a write to it. -/
theorem setMem_flags {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte) :
    ∃ blk', (setMem m b off bs).blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.shared = blk.shared := by
  simp [setMem, hb, Mem.update, Mem.setBytes]

theorem resetOf_flags {m m' : Mem} {b : BlockId} {n : Nat} {blk : Block} (hr : ResetOf m b n m')
    (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.shared = blk.shared := by
  rcases hr with rfl | ⟨blk₀, hb₀, -, -, rfl⟩
  · exact ⟨blk, hb, rfl, rfl⟩
  · rw [hb] at hb₀; cases hb₀; simp [Mem.update, Mem.setBytes]

section
open LeanCFrontend LeanCFrontend.Ast

/-! ### Values that name only ambiguities memory holds

A store's ambiguities must join the memory (`AmbJoin`, `MemOK.setMem`).
A pointer a pure expression evaluates to (`ptrVal`, `locVal`) is a block
pointer, null, or one read whole from a live object's bytes in range,
so an ambiguity it names memory already holds (`ptrVal_held`), and joins
it (`MemOK.ambJoin_ptr`). -/

/-- An ambiguous `q` names an ambiguity memory holds. -/
def PtrHeld (m : Mem) (q : Ptr) : Prop := ∀ b₁ b₂ j s, q = .amb b₁ b₂ j s → m.AmbAt b₁ b₂ j

theorem PtrHeld.blk {m : Mem} {b o s} : PtrHeld m (.blk b o s) := fun _ _ _ _ h => by cases h

theorem ptrCellAt_held {m : Mem} {b : BlockId} {off al : Nat} {q : Ptr} (h : ptrCellAt m b off al = some q) :
    PtrHeld m q := by
  rintro b₁ b₂ j s rfl
  unfold ptrCellAt at h
  split at h
  · next blk hb =>
    split at h
    · next hok =>
      obtain ⟨-, hal, hobj, hsz, -⟩ := hok
      unfold Mem.wholePtr at h
      split at h
      · next p tl hbs =>
        split at h
        · cases h
          have h0 : blk.contents off = .frag (.amb b₁ b₂ j s) 0 := by
            have := congrArg List.head? hbs
            simpa [Mem.getBytes, List.range_succ_eq_map] using this
          exact .inl ⟨b, blk, off, s, 0, hb, hal, hobj, by omega, h0⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem addPtr_blk {m : Mem} {p : Ptr} {k : Int} {q : Ptr} (h : addPtr m p k = some q) : ∃ b o s, q = .blk b o s := by
  unfold addPtr at h; split at h
  · split at h
    · split at h
      · cases h; exact ⟨_, _, _, rfl⟩
      · cases h
    · cases h
  · cases h

/-- A conversion of a pointer keeps it, if it is defined (`castPtr`). -/
theorem castPtr_eq {X : Ctx} {m : Mem} {src dst : CType} {p q : Ptr} (h : castPtr X m src dst p = some q) : q = p := by
  unfold castPtr at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · split at h
      · split at h
        · split at h
          · exact (Option.some.inj h).symm
          · cases h
        · cases h
      · split at h
        · exact (Option.some.inj h).symm
        · cases h
      · cases h
  · cases h

mutual
theorem ptrVal_held {X : Ctx} {m : Mem} (e : Ast.Expr) {q : Ptr} (h : ptrVal X m e = some q) : PtrHeld m q := by
  unfold ptrVal at h
  split at h
  · unfold readPtr at h
    split at h
    · split at h
      · exact ptrCellAt_held h
      · exact ptrCellAt_held h
      · cases h
    · cases h
  · split at h
    · split at h
      · exact ptrCellAt_held h
      · exact ptrCellAt_held h
      · cases h
    · cases h
  · rename_i a _ _ _ _ _ _
    unfold decayPtr at h
    split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
      first | (cases h; exact PtrHeld.blk) | cases h
  · split at h
    · rename_i p hp
      rw [castPtr_eq h]; exact ptrVal_held _ hp
    · cases h
  · split at h
    · obtain ⟨_, _, _, rfl⟩ := addPtr_blk h; exact PtrHeld.blk
    · cases h
  · exact locVal_held _ h
  · split at h
    · rename_i p hp
      split at h
      · cases h; exact ptrVal_held _ hp
      · cases h
    · cases h
  · split at h
    · rename_i p hp
      split at h
      · cases h; exact ptrVal_held _ hp
      · cases h
    · split at h
      · cases h; intro _ _ _ _ h; cases h
      · cases h
  · cases h

theorem locVal_held {X : Ctx} {m : Mem} (e : Ast.Expr) {q : Ptr} (h : locVal X m e = some q) : PtrHeld m q := by
  unfold locVal at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h; exact PtrHeld.blk
  · exact ptrVal_held _ h
  · split at h
    · unfold memberPtr at h
      split at h
      · split at h
        · split at h
          · cases h; exact PtrHeld.blk
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
end

/-- **A held pointer's bytes may join the memory.** -/
theorem MemOK.ambJoin_ptr {m : Mem} (h : MemOK m) {q : Ptr} (hq : PtrHeld m q) :
    AmbJoin m (BytesAmb (ptrFrags q)) :=
  h.ambJoin_held fun b₁ b₂ j hb => by
    obtain ⟨s, rfl⟩ := BytesAmb.ptrFrags hb
    exact hq _ _ _ _ rfl

/-- **An assignment's bytes may join the memory**: integers, or a pointer
a pure expression evaluates to (`ptrVal_held`). -/
theorem AsgL.ambJoin {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk} {al : Nat} {w : Val}
    {bs : List AByte} (hok : MemOK m) (ha : AsgL X m lhs rhs b off c al w bs) : AmbJoin m (BytesAmb bs) := by
  have he := ha.enc
  rcases ha.val with ⟨n, s, v, rfl, rfl, -, -⟩ | ⟨q, rfl, rfl, -, hq⟩
  · simp only [Mem.encode, Option.some.injEq] at he; subst he
    exact AmbJoin.noFrag (by simp)
  · simp only [Mem.encode, Option.some.injEq] at he; subst he
    exact hok.ambJoin_ptr (ptrVal_held _ hq)

end

end VerifiedCC.Logic
