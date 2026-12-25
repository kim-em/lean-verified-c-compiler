/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK

/-!
# Pointers to the start of a block, possibly ambiguous

The environment returns a pointer as an address (`OfAbi.ptr`). When an
exposed object ends exactly where the returned block starts, the
conversion (`Mem.IntToPtr.two`, C17 6.3.2.3p5, TS 6010) gives an
ambiguous pointer `.amb b₁ b i` between the two. Its first use that
tells them apart picks one (`Mem.commit`). Every later use, including
through copies of the pointer stored and reloaded, follows that pick.

`PtrTo m q b off` says that `q` points to offset `off` of `b`: memory
reads it as the block pointer (`Mem.norm`), or, at offset 0, it is such
an ambiguity with no pick yet. `HeapPtr` is the case `off = 0`. The
lemmas say that such a `q` behaves as `.blk b off .whole`:

* an access of bytes inside `b` resolves to `b` at `off` (`resolve`,
  `resolve_inv`, `load_inv`, `store_inv`), and after it memory reads `q`
  as the block pointer (`norm_commit`);
* arithmetic within `[0, size]` gives the block pointer at the new offset
  (`ptrAdd`);
* relational comparison and subtraction of two such pointers is within
  `b`, at their offsets (`sameObj_inv`);
* it is kept by commits of other classes (`commit_other`) and of its own
  class to `b` (`commit_same`), by stores (`update`), allocations
  (`alloc`), frees of other blocks (`free`), and changes of the views,
  the record of external calls and the ambiguity counter (`of_views`).
  The general form is `mono`.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **`q` points to offset `off` of block `b`**: as memory interprets
it now (`Mem.norm`), or, at offset 0, an unresolved ambiguity
(`Mem.IntToPtr.two`) between an object ending where `b` starts and
`b`, with no choice recorded. -/
def PtrTo (m : Mem) (q : Ptr) (b : BlockId) (off : Nat) : Prop :=
  m.norm q = .blk b off .whole ∨ (off = 0 ∧ ∃ b₁ i, b₁ ≠ b ∧ q = .amb b₁ b i .whole ∧ m.choiceOf i = none)

/-- **`q` points to the start of `b`** (`PtrTo` at offset 0): what
`malloc` returns. -/
abbrev HeapPtr (m : Mem) (q : Ptr) (b : BlockId) : Prop := PtrTo m q b 0

namespace PtrTo
variable {m m' : Mem} {q : Ptr} {b : BlockId} {off : Nat}

theorem blk (b : BlockId) (off : Nat) : PtrTo m (.blk b off .whole) b off := .inl rfl

/-- With `b` live, memory reads `q` as the block pointer or as the
ambiguity itself. -/
theorem norm_live (h : PtrTo m q b off) (hb : m.aliveB b = true) :
    m.norm q = .blk b off .whole ∨
      (off = 0 ∧ ∃ b₁ i, b₁ ≠ b ∧ q = .amb b₁ b i .whole ∧ m.choiceOf i = none ∧ m.aliveB b₁ = true ∧ m.norm q = q) := by
  rcases h with h | ⟨rfl, b₁, i, hne, rfl, hc⟩
  · exact .inl h
  · by_cases h₁ : m.aliveB b₁ = true
    · exact .inr ⟨rfl, b₁, i, hne, rfl, hc, h₁, by simp [Mem.norm, hc, hb, h₁]⟩
    · left; simp [Mem.norm, hc, hb, h₁]

/-- **An access of `n` bytes through `q` resolves to `b` at `off`**
(`Mem.Resolve`, on `m.norm q` as `Mem.Load` and `Mem.Store` take it). -/
theorem resolve {n al : Nat} {blk : Block} (h : PtrTo m q b off) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hn : off + n ≤ blk.size) (hA : Aligned m (.blk b off .whole) al) :
    Resolve m (m.norm q) n al b off := by
  rcases h.norm_live (by simp [Mem.aliveB, hb, hal]) with h | ⟨rfl, b₁, i, -, rfl, -, -, hq⟩
  · rw [h]; exact .blk hb hal hob hn hA
  · rw [hq]; exact .amb hb hal hob (by omega) hA

/-- **Every resolution of an access through `q` is `b` at `off`.** -/
theorem resolve_inv {n al : Nat} {b' : BlockId} {off' : Nat} (h : PtrTo m q b off) (hb : m.aliveB b = true)
    (hr : Resolve m (m.norm q) n al b' off') : b' = b ∧ off' = off := by
  rcases h.norm_live hb with h | ⟨rfl, b₁, i, -, rfl, -, -, hq⟩
  · rw [h] at hr; cases hr; exact ⟨rfl, rfl⟩
  · rw [hq] at hr; cases hr; exact ⟨rfl, rfl⟩

/-- **After an access through `q`** (`Mem.commit q true`, as `Mem.Load`
and `Mem.Store` record it), memory reads `q` as the block pointer, for
an offset inside the live block. -/
theorem choiceOf_commit_self {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hc : m.choiceOf i = none) :
    (m.commit (.amb b₁ b₂ i s) true).choiceOf i = some true := by
  have hc' : m.ambChoice (m.ambRep i) = none := hc
  simp [Mem.commit, Mem.choiceOf, hc']

theorem norm_commit (h : PtrTo m q b off) (hb : m.aliveB b = true) (hoff : off < m.blockSize b) :
    (m.commit q true).norm q = .blk b off .whole := by
  rcases h with h | ⟨rfl, b₁, i, -, rfl, hc⟩
  · cases q with
    | blk => simpa [Mem.commit, Mem.norm] using h
    | addr => simp [Mem.norm] at h
    | amb b₁ b₂ i s =>
      cases hci : m.choiceOf i with
      | some c =>
        have hcm : m.commit (.amb b₁ b₂ i s) true = m := by
          simp [Mem.commit, hci]
        rw [hcm]; exact h
      | none =>
        have h' := h
        simp only [Mem.norm, hci] at h'
        have hn : (m.commit (.amb b₁ b₂ i s) true).norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by
          simp only [Mem.norm, choiceOf_commit_self hci]
        rw [hn]
        by_cases h₂ : m.aliveB b₂ = true
        · by_cases h₁ : m.aliveB b₁ = true
          · simp [h₁, h₂] at h'
          · simp [h₁, h₂] at h'; obtain ⟨rfl, rfl, rfl⟩ := h'; rfl
        · simp [h₂] at h'; obtain ⟨rfl, rfl⟩ := h'; omega
  · simp only [Mem.norm, choiceOf_commit_self hc]

theorem commit (h : PtrTo m q b off) (hb : m.aliveB b = true) (hoff : off < m.blockSize b) :
    PtrTo (m.commit q true) q b off := .inl (h.norm_commit hb hoff)

/-- **Pointer arithmetic through `q`** (`Mem.PtrAdd` on `m.norm q`, as
`Red.ptrAdd` takes it) staying within `[0, size]` of the live block `b`:
the block pointer at `off + k`, or, for `k = 0`, the ambiguity itself.
The result points to `b` at `off + k` in the memory after
(`Mem.commitAdd`). -/
theorem ptrAdd {k : Int} {r : Ptr} {blk : Block} (h : PtrTo m q b off) (hb : m.blocks b = some blk)
    (hal : blk.alive = true) (h0 : 0 ≤ (off : Int) + k) (hle : (off : Int) + k ≤ blk.size)
    (hr : m.PtrAdd (m.norm q) k r) :
    (r = .blk b ((off : Int) + k).toNat .whole ∨ (k = 0 ∧ r = q)) ∧ PtrTo (m.commitAdd q k) r b ((off : Int) + k).toNat := by
  have hlive : m.aliveB b = true := by simp [Mem.aliveB, hb, hal]
  rcases h.norm_live hlive with hn | ⟨rfl, b₁, i, hne, rfl, hc, -, hq⟩
  · rw [hn] at hr
    cases hr
    exact ⟨.inl rfl, .blk _ _⟩
  · rw [hq] at hr
    cases hr with
    | ambZero _ =>
      refine ⟨.inr ⟨rfl, rfl⟩, ?_⟩
      simp only [Mem.commitAdd]
      exact .inr ⟨rfl, b₁, i, hne, rfl, hc⟩
    | ambUp hb' _ hk _ =>
      exact ⟨.inl (by simp), .inl (by simp [Mem.norm])⟩
    | ambDown _ _ hk _ => omega

/-- **`q` is still a pointer to `b` at `off`** after a change of memory
that keeps `q`'s choice, keeps `b` live and its size, and brings no
block of `q` back to life. -/
theorem mono (h : PtrTo m q b off)
    (hc : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → m'.choiceOf i = m.choiceOf i)
    (ha : m.aliveB b = true → m'.aliveB b = true) (hs : m'.blockSize b = m.blockSize b)
    (hd : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s →
      (m.aliveB b₁ = false → m'.aliveB b₁ = false) ∧ (m.aliveB b₂ = false → m'.aliveB b₂ = false)) :
    PtrTo m' q b off := by
  rcases h with h | ⟨rfl, b₁, i, hne, rfl, hci⟩
  · left
    cases q with
    | blk => simpa [Mem.norm] using h
    | addr => simp [Mem.norm] at h
    | amb b₁ b₂ i s =>
      have hc' := hc b₁ b₂ i s rfl
      simp only [Mem.norm, hc'] at h ⊢
      split at h
      · obtain ⟨rfl, rfl⟩ : b₁ = b ∧ m.blockSize b₁ = off := by simpa using h
        rw [hs]
      · exact h
      · by_cases h₂ : m.aliveB b₂ = true
        · by_cases h₁ : m.aliveB b₁ = true
          · simp [h₁, h₂] at h
          · simp [h₁, h₂] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            simp [ha h₂, (hd _ _ _ _ rfl).1 (by simpa using h₁)]
        · simp [h₂] at h; obtain ⟨rfl, rfl⟩ := h
          simp [(hd _ _ _ _ rfl).2 (by simpa using h₂), hs]
  · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [hc _ _ _ _ rfl]; exact hci⟩

theorem choiceOf_commit_ne {p : Ptr} {c : Bool} {i : Nat}
    (hp : ∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → m.ambRep j ≠ m.ambRep i) :
    (m.commit p c).choiceOf i = m.choiceOf i := by
  cases p with
  | amb b₁ b₂ j s =>
    have := hp b₁ b₂ j s rfl
    simp only [Mem.commit]; split
    · simp [Mem.choiceOf]; intro h; exact (this h.symm).elim
    · rfl
  | _ => rfl

theorem commit_blocks (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).blocks = m.blocks := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_aliveB (m : Mem) (p : Ptr) (c : Bool) (x : BlockId) : (m.commit p c).aliveB x = m.aliveB x := by
  simp only [Mem.aliveB, commit_blocks]

theorem commit_blockSize (m : Mem) (p : Ptr) (c : Bool) (x : BlockId) : (m.commit p c).blockSize x = m.blockSize x := by
  simp only [Mem.blockSize, commit_blocks]

/-- **A commit of another ambiguity class** keeps `q` (`Mem.commit`):
a pointer `p` that is no ambiguity, or one whose class is not `q`'s. -/
theorem commit_other {p : Ptr} {c : Bool} (h : PtrTo m q b off)
    (hp : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → ∀ b₁' b₂' j s', p = .amb b₁' b₂' j s' → m.ambRep j ≠ m.ambRep i) :
    PtrTo (m.commit p c) q b off := by
  refine h.mono (fun b₁ b₂ i s hq => choiceOf_commit_ne (hp b₁ b₂ i s hq)) (by rw [commit_aliveB]; exact id)
    (commit_blockSize _ _ _ _) (fun _ _ _ _ _ => ⟨fun h => by rw [commit_aliveB]; exact h,
      fun h => by rw [commit_aliveB]; exact h⟩)

/-- **The same class committed to `b`** (`Mem.commit q' true`, `q'` an
ambiguity of `q`'s class whose upper block is `b`; a use of a copy of
`q`): `q` is resolved to `b`, for an offset inside the live block. -/
theorem commit_same {b₁ : BlockId} {j : Nat} {s : PtrSub} (h : PtrTo m q b off) (hb : m.aliveB b = true)
    (hoff : off < m.blockSize b) (hq : ∀ b₁' b₂ i s', q = .amb b₁' b₂ i s' → b₁' = b₁ ∧ b₂ = b ∧ m.ambRep j = m.ambRep i) :
    PtrTo (m.commit (.amb b₁ b j s) true) q b off := by
  cases q with
  | blk => rcases h with h | ⟨-, _, _, _, h, _⟩ <;> simp_all [Mem.norm, PtrTo]
  | addr => rcases h with h | ⟨-, _, _, _, h, _⟩ <;> simp_all [Mem.norm]
  | amb b₁' b₂ i s' =>
    obtain ⟨rfl, rfl, hr⟩ := hq _ _ _ _ rfl
    have hcm : (m.commit (.amb b₁' b₂ j s) true) = m.commit (.amb b₁' b₂ i s') true := by
      simp only [Mem.commit, Mem.choiceOf, hr]; rfl
    rw [hcm]; exact h.commit hb hoff

/-- **A store** (`Mem.update` of a block with the same liveness and size)
keeps `q`. -/
theorem update {x : BlockId} {blk blk' : Block} (h : PtrTo m q b off) (hx : m.blocks x = some blk)
    (hal : blk'.alive = blk.alive) (hsz : blk'.size = blk.size) : PtrTo (m.update x blk') q b off := by
  refine h.mono (fun _ _ _ _ _ => rfl) ?_ ?_ ?_
  · intro hb; by_cases e : b = x
    · subst e; simpa [Mem.aliveB, Mem.update, hx, hal] using hb
    · simpa [Mem.aliveB, Mem.update, e] using hb
  · by_cases e : b = x
    · subst e; simp [Mem.blockSize, Mem.update, hx, hsz]
    · simp [Mem.blockSize, Mem.update, e]
  · have hy : ∀ y, m.aliveB y = false → (m.update x blk').aliveB y = false := by
      intro y hy; by_cases e : y = x
      · subst e; simp [Mem.aliveB, hx] at hy; simp [Mem.aliveB, Mem.update, hal, hy]
      · simpa [Mem.aliveB, Mem.update, e] using hy
    exact fun _ _ _ _ _ => ⟨hy _, hy _⟩

/-- **Freeing another block** keeps `q`. -/
theorem free {x : BlockId} {blk : Block} (h : PtrTo m q b off) (hx : m.blocks x = some blk) (hne : x ≠ b) :
    PtrTo (m.free x blk) q b off := by
  refine h.mono (fun _ _ _ _ _ => rfl) ?_ ?_ ?_
  · intro hb; simpa [Mem.aliveB, Mem.free, Mem.update, Ne.symm hne] using hb
  · simp [Mem.blockSize, Mem.free, Mem.update, Ne.symm hne]
  · have hy : ∀ y, m.aliveB y = false → (m.free x blk).aliveB y = false := by
      intro y hy; by_cases e : y = x
      · subst e; simp [Mem.aliveB, Mem.free, Mem.update]
      · simpa [Mem.aliveB, Mem.free, Mem.update, e] using hy
    exact fun _ _ _ _ _ => ⟨hy _, hy _⟩

/-- **An allocation** keeps `q`, whose blocks exist. -/
theorem alloc {size align : Nat} {ty : DeclTy} {kd : BlockKind} {o : Owner} {rl : Bool} (h : PtrTo m q b off)
    (hf : m.blocks m.next = none) (hbq : m.blocks b ≠ none)
    (hq : ∀ b₁ b₂ i s, q = .amb b₁ b₂ i s → m.blocks b₁ ≠ none ∧ m.blocks b₂ ≠ none) :
    PtrTo (m.alloc size align ty kd o rl).1 q b off := by
  have ne : ∀ x, m.blocks x ≠ none → x ≠ m.next := fun x hx e => hx (e ▸ hf)
  have hk : ∀ x, x ≠ m.next → (m.alloc size align ty kd o rl).1.blocks x = m.blocks x := by
    intro x hx; simp [Mem.alloc, Mem.update, hx]
  refine h.mono (fun _ _ _ _ _ => rfl) (fun h => by simpa [Mem.aliveB, hk b (ne b hbq)] using h)
    (by simp [Mem.blockSize, hk b (ne b hbq)]) ?_
  intro b₁ b₂ i s e
  obtain ⟨h₁, h₂⟩ := hq b₁ b₂ i s e
  exact ⟨fun h => by simpa [Mem.aliveB, hk b₁ (ne b₁ h₁)] using h, fun h => by simpa [Mem.aliveB, hk b₂ (ne b₂ h₂)] using h⟩

/-- **The memory's views, its record of external calls and the ambiguity
counter** do not matter. -/
theorem of_views (h : PtrTo m q b off) (hb : m'.blocks = m.blocks) (ha : m'.ambChoice = m.ambChoice)
    (hr : m'.ambRep = m.ambRep) : PtrTo m' q b off := by
  have hal : ∀ x, m'.aliveB x = m.aliveB x := fun x => by simp only [Mem.aliveB, hb]
  refine h.mono (fun _ _ i _ _ => by simp only [Mem.choiceOf, ha, hr]) (by rw [hal]; exact id)
    (by simp only [Mem.blockSize, hb]) (fun _ _ _ _ _ => ⟨by rw [hal]; exact id, by rw [hal]; exact id⟩)

/-- **Relational comparison and subtraction of two pointers to `b`**
(`Mem.SameObj` on the normalised pointers, as `Red.ptrRel` and
`Red.ptrDiff` take them): every outcome is in `b`, at their offsets. -/
theorem sameObj_inv {q' : Ptr} {off' : Nat} {m₁ : Mem} {b' : BlockId} {x y : Nat}
    (h : PtrTo m q b off) (h' : PtrTo m q' b off') (hb : m.aliveB b = true)
    (hs : m.SameObj (m.norm q) (m.norm q') m₁ b' x y) : b' = b ∧ x = off ∧ y = off' := by
  rcases h.norm_live hb with hn | ⟨rfl, b₁, i, hne, rfl, -, -, hq⟩ <;>
    rcases h'.norm_live hb with hn' | ⟨rfl, b₁', j, hne', rfl, -, -, hq'⟩
  · rw [hn, hn'] at hs; cases hs; exact ⟨rfl, rfl, rfl⟩
  · rw [hn, hq'] at hs; cases hs
    · exact (hne' rfl).elim
    · exact ⟨rfl, rfl, rfl⟩
  · rw [hq, hn'] at hs; cases hs
    · exact (hne rfl).elim
    · exact ⟨rfl, rfl, rfl⟩
  · rw [hq, hq'] at hs; cases hs <;> first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; simp_all)

/-- **A load through `q`** reads `b` at `off` (`Mem.Load`), from the
memory with `q`'s choice committed. -/
theorem load_inv {c : Chunk} {al : Nat} {b' : BlockId} {off' : Nat} {m₁ : Mem} {v : Val}
    (h : PtrTo m q b off) (hb : m.aliveB b = true) (hl : m.Load c al q b' off' m₁ v) :
    b' = b ∧ off' = off ∧ ∃ blk, m.blocks b = some blk ∧ Decode (m.commit q true) c (getBytes blk off c.size) m₁ v := by
  cases hl with
  | mk hr hbk hd =>
    obtain ⟨rfl, rfl⟩ := h.resolve_inv hb hr
    exact ⟨rfl, rfl, _, hbk, hd⟩

/-- **A store through `q`** writes `b` at `off` (`Mem.Store`); `q` then
points to `b` at `off` as a block pointer would. -/
theorem store_inv {c : Chunk} {al : Nat} {v : Val} {b' : BlockId} {off' : Nat} {m₁ : Mem}
    (h : PtrTo m q b off) (hb : m.aliveB b = true) (hs : m.Store c al q v b' off' m₁) :
    b' = b ∧ off' = off ∧ ∃ blk bs, m.blocks b = some blk ∧ blk.WritableBytes off c.size ∧ encode c v = some bs ∧
      m₁ = (m.commit q true).update b (setBytes blk off bs) := by
  cases hs with
  | mk hr hbk hw he =>
    obtain ⟨rfl, rfl⟩ := h.resolve_inv hb hr
    exact ⟨rfl, rfl, _, _, hbk, hw, he, rfl⟩

end PtrTo
end VerifiedCC.Logic.VCG
