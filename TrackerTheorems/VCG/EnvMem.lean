/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK

/-!
# The memory of the environment's calls

The memories the environment's contracts make (`Mem.EnvOps`): the
block `EnvOps.alloc` creates (`envBlk`, `envAlloc`), the pointer
obtained from the returned ABI address (`Mem.IntToPtr` at `envAlloc`),
and
`MemOK` kept by a call's views (`Mem.pushView`, `Mem.popView`) and by
the conversion of a returned address (`Mem.bumpAmb`).
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- The intermediate block of `Mem.EnvOps.alloc` in `m`: `n` bytes,
alignment 1, no address yet and unexposed, its bytes indeterminate
(C17 7.22.3.4p2). `envAlloc` installs it with its address, exposed and
shared. -/
def envBlk (m : Mem) (n : Nat) : Block :=
  { size := n, align := 1, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := m.clock, died := none, kind := .object true, owner := .envHeap,
    ty := .unknown, eff := fun _ => none, regLike := false }

/-- The memory after `Mem.EnvOps.alloc`'s allocation of `n` bytes at `a`. -/
def envAlloc (m : Mem) (n a : Nat) : Mem :=
  (m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
    { envBlk m n with addr := some a, exposed := true, shared := true }

theorem alloc_blocks_next (m : Mem) (n : Nat) :
    (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some (envBlk m n) := by
  simp [Mem.alloc, Mem.update, envBlk]

theorem envOps_alloc {A : Nat → Prop} {m m₁ : Mem} {a n : Nat} (h : m.EnvOps A [.alloc a n] m₁) :
    0 < n ∧ (∀ i, i < n → ¬ A (a + i)) ∧
    ValidAddr (m.alloc n 1 .unknown (.object true) .envHeap false).1 m.next (envBlk m n) a ∧
    KeepsBound m (envAlloc m n a) ∧ m₁ = envAlloc m n a := by
  cases h with
  | alloc hn hA hb hv hkb hr =>
    cases hr
    rw [alloc_blocks_next] at hb; cases hb
    exact ⟨hn, hA, hv, hkb, rfl⟩

section
variable {m : Mem} {n a : Nat}

@[simp] theorem envAlloc_blocks (b : BlockId) :
    (envAlloc m n a).blocks b = if b = m.next then some { envBlk m n with addr := some a, exposed := true, shared := true }
      else m.blocks b := by
  simp only [envAlloc, Mem.alloc, Mem.update]; split <;> simp_all

@[simp] theorem envAlloc_next : (envAlloc m n a).next = m.next + 1 := rfl
@[simp] theorem envAlloc_ambNext : (envAlloc m n a).ambNext = m.ambNext := rfl
@[simp] theorem envAlloc_choiceOf (i : Nat) : (envAlloc m n a).choiceOf i = m.choiceOf i := rfl
end

/-- No live exposed object of `m` is empty: so no other candidate of an
integer-to-pointer conversion starts where a fresh block does. -/
def NoEmptyExposed (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.isObject = true → blk.exposed = true → 0 < blk.size

theorem alloc_blocks_ne {m : Mem} {n b : Nat} (h : b ≠ m.next) :
    (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks b = m.blocks b := by
  simp [Mem.alloc, Mem.update, h]

/-- **The address of a fresh block, as a pointer** (`Mem.IntToPtr`): the
block at offset 0, or the ambiguity between an object ending there and
the block, the next ambiguity identifier's. -/
theorem intToPtr_envAlloc {m : Mem} {n a : Nat} {v : BitVec 64} {q : Ptr} (hm : MInv m) (hz : NoEmptyExposed m)
    (hn : 0 < n) (hv : ValidAddr (m.alloc n 1 .unknown (.object true) .envHeap false).1 m.next (envBlk m n) a)
    (hva : v.toNat = a) (h : (envAlloc m n a).IntToPtr v q) :
    q = .blk m.next 0 .whole ∨ ∃ b₁, b₁ ≠ m.next ∧ q = .amb b₁ m.next m.ambNext .whole := by
  have hc : Cand (envAlloc m n a) v.toNat m.next { envBlk m n with addr := some a, exposed := true, shared := true } a := by
    refine ⟨by simp, rfl, rfl, rfl, rfl, by omega, by simp [envBlk]; omega⟩
  cases h with
  | none hno => exact (hno _ _ _ hc).elim
  | one hb hu =>
    rename_i b blk a'
    obtain rfl := hu _ _ _ hc
    obtain ⟨hbk, -, -, -, ha, -⟩ := hb
    simp at hbk; subst hbk
    cases ha
    left; simp [hva]
  | two hne h₁ h₂ hv₁ hv₂ =>
    rename_i b₁ blk₁ a₁ b₂ blk₂ a₂
    by_cases hb₂ : b₂ = m.next
    · subst hb₂; exact .inr ⟨b₁, hne, rfl⟩
    exfalso
    obtain ⟨hk₂, hal₂, hob₂, hex₂, ha₂, -, -⟩ := h₂
    simp [hb₂] at hk₂
    obtain ⟨-, -, -, hdis, -⟩ := hv
    have hd := hdis b₂ blk₂ a₂ hb₂ (by rw [alloc_blocks_ne hb₂]; exact hk₂) ha₂
      (by simp [lifetimesOverlap, hm.died _ _ hk₂ hal₂])
    have hsz := hz _ _ hk₂ hal₂ hob₂ hex₂
    simp [envBlk] at hd
    omega

theorem memOK_pushView {m : Mem} (h : MemOK m) : MemOK m.pushView :=
  ⟨⟨h.minv.bounded, h.minv.died, h.minv.consistent⟩, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨h.ambFresh.rep, h.ambFresh.below, h.ambFresh.pairs, h.ambFresh.choice⟩, h.ambAdj, h.noEmptyExposed⟩
theorem memOK_popView {m : Mem} (h : MemOK m) : MemOK m.popView :=
  ⟨⟨h.minv.bounded, h.minv.died, h.minv.consistent⟩, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨h.ambFresh.rep, h.ambFresh.below, h.ambFresh.pairs, h.ambFresh.choice⟩, h.ambAdj, h.noEmptyExposed⟩
/-- A fresh identifier issued (`Mem.bumpAmb`) keeps the ambiguities
fresh: the ones held were below the old next. -/
theorem memOK_bumpAmb {m : Mem} (h : MemOK m) : MemOK m.bumpAmb :=
  ⟨⟨h.minv.bounded, h.minv.died, h.minv.consistent⟩, h.clocked, h.cons, h.exposed, h.words, h.frags,
    ⟨fun k hk j hj => h.ambFresh.rep k (Nat.le_of_succ_le hk) j hj,
      fun b₁ b₂ j ha => Nat.lt_succ_of_lt (h.ambFresh.below b₁ b₂ j ha), h.ambFresh.pairs,
      fun k hk => h.ambFresh.choice k (Nat.le_of_succ_le hk)⟩, h.ambAdj, h.noEmptyExposed⟩

/-- **A converted address's pointer may join the memory once its
identifier is issued**: from a sound memory `m`, the pointer `q` an
integer-to-pointer conversion gives (`IntToPtr`) may be stored into
`m.bumpAmb.popView`. An ambiguous `q` has the fresh identifier
`m.ambNext`, alone in its class, and its candidates adjacent. -/
theorem ambJoin_intToPtr {m : Mem} (h : MemOK m) {v : BitVec 64} {q : Ptr} (hq : m.IntToPtr v q) :
    AmbJoin m.bumpAmb.popView (BytesAmb (ptrFrags q)) := by
  intro b₁ b₂ j hx
  have hx' := BytesAmb.ptrFrags hx
  cases hq with
  | none => obtain ⟨s, hs⟩ := hx'; cases hs
  | one => obtain ⟨s, hs⟩ := hx'; cases hs
  | two hne hc₁ hc₂ ha₁ ha₂ =>
    obtain ⟨s, hs⟩ := hx'
    cases hs
    obtain ⟨hb₁, -, -, -, hA₁, -, -⟩ := hc₁
    obtain ⟨hb₂, -, -, -, hA₂, -, -⟩ := hc₂
    refine ⟨Nat.lt_succ_self _, fun b₁' b₂' j' ha he => ?_, hne, _, _, _, hb₁, hb₂, hA₁, ?_⟩
    · rcases ha with ha | ha
      · have hlt : j' < m.ambNext := h.ambFresh.below _ _ _ ha
        exact absurd he.symm (h.ambFresh.rep _ (Nat.le_refl _) _ (Nat.ne_of_lt hlt))
      · obtain ⟨s', hs'⟩ := BytesAmb.ptrFrags ha
        cases hs'; exact ⟨rfl, rfl⟩
    · rw [hA₂, ← ha₂, ha₁]

/-- **A pointer returned by the environment** (`OfAbi.ptr`), at a pointer
type to an object or `void`: the conversion of its address, the
ambiguity counter bumped. -/
theorem ofAbiRet_ptr {L : Linked} {cs : Array Composite} {es : Array EnumInfo} {m₁ m₂ : Mem} {t : QualType}
    {p : BitVec 64} {v : Val} (h : OfAbiRet L cs es m₁ (.pointer t) (some (.mk 64 p)) m₂ v)
    (ht : ∀ f, t.ty ≠ .function f) : m₂ = m₁.bumpAmb ∧ ∃ q, v = .ptr q ∧ m₁.IntToPtr p q := by
  cases h with
  | val h =>
    cases h with
    | ptr _ hq => exact ⟨rfl, _, rfl, hq⟩
    | funPtr hf _ => exact (ht _ hf).elim

end VerifiedCC.Logic.VCG
