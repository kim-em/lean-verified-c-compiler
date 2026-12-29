/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.MemOK

/-!
# Pointers into or one past a block, possibly ambiguous

The environment returns an object or `void *` pointer as an address
(`OfAbi.ptr`; a function pointer takes `OfAbi.funPtr` and
`IntToFunPtr` instead). C17 6.3.2.3p5 leaves the conversion
implementation-defined. The model reads
it as TS 6010 does (`Mem.IntToPtr`): when two distinct live exposed
objects meet at the address, one ending there and one starting there,
the result is the ambiguous pointer `.amb b₁ b i` between them
(`Mem.IntToPtr.two`). A use whose rule commits the class picks one
(`Mem.commit`), and every later use, through copies of the pointer
stored and reloaded included, follows the pick. Not every use that tells
them apart commits: once the lower object has died, say, a comparison
with a pointer to the upper one reads the ambiguity as the upper block
(`Mem.norm`) and records no choice. With no pick, memory
also reads the pointer as the block that is still live when the other
has died (`Mem.norm`).

`PtrTo m q b off` says that `q` points to offset `off` of `b`: memory
reads it as that block pointer, or, at offset 0, it has the shape
`IntToPtr.two` gives, with no pick yet. `HeapPtr` is the case
`off = 0`. A `PtrTo` fact gives no bound on `off` and no liveness of
`b`; an access asks for them separately. The lemmas say that such a `q`
behaves as `.blk b off .whole`:

* an access of a positive width inside the live object `b` resolves to
  `b` at `off` (`resolve`, `resolve_inv`), as do a scalar read and a
  store (`loadV_inv`, `load_inv`, `store_inv`, `store_post`). After the
  access memory reads `q` as the block pointer, for an offset inside `b`
  (`norm_commit`), and the rest of the memory has the shape of the
  commit's (`Shape`);
* arithmetic from an offset in `[0, size]` of a live object to an
  offset in `[0, size]` has a step (`ptrAdd_exists`): both the input
  and the result must be in range, and an out-of-range input is not
  brought back by a negative increment. Every step gives the block
  pointer at the new offset, or, adding 0, the ambiguity itself
  (`ptrAdd`);
* for `b` live, a relational comparison or subtraction of two such
  pointers that steps is within `b`, at their offsets (`sameObj_inv`);
  the step may commit or link the operands' classes (`Mem.SameObj`).
  With `b` dead, both operands may fall back to the live lower object
  and step there;
* it is kept by commits of other classes (`commit_other`) and of its own
  class to `b` (`commit_same`), by links of two identifiers with the
  same choice (`link`), stores (`update`), allocations under their
  block-existence premises (`alloc`), frees (`free`, `free'`,
  `freeAll`), and changes that keep every block's liveness and size and
  the choices (`shape`, `of_views`). The general form is `mono`. Two
  commits may change it: a commit of its own class to the other block,
  and, for a `q` one past `b` that is an unchosen ambiguity memory
  currently reads as its lower block `b`, a commit to the upper block.
  A literal one-past `.blk` is unaffected, as `commit` is the identity
  on it.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **`q` points to offset `off` of block `b`**: as memory interprets
it now (`Mem.norm`), or, at offset 0, an ambiguity of the shape
`Mem.IntToPtr.two` gives, `b` its upper block, with no choice
recorded. -/
def PtrTo (m : Mem) (q : Ptr) (b : BlockId) (off : Nat) : Prop :=
  m.norm q = .blk b off .whole ∨ (off = 0 ∧ ∃ b₁ i, b₁ ≠ b ∧ q = .amb b₁ b i .whole ∧ m.choiceOf i = none)

/-- **`q` points to the start of `b`** (`PtrTo` at offset 0): what a
successful `malloc` of a positive size returns. -/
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

/-- **`q` is aligned as its block pointer is** (`Mem.Aligned`, which
depends only on the location): with `b` live, the normalized pointer
`m.norm q` is `b` at `off` itself, or an unresolved ambiguity at offset 0
whose upper block is `b` and whose location is `b`'s start (`norm_live`,
`Mem.locOf`). -/
theorem aligned {al : Nat} {ps : PtrSub} (h : PtrTo m q b off) (hb : m.aliveB b = true)
    (hA : Aligned m (.blk b off ps) al) : Aligned m (m.norm q) al := by
  intro pl hpl
  have h₁ := hA pl hpl
  rcases h.norm_live hb with h | ⟨rfl, b₁, i, -, rfl, -, -, hq⟩
  · rw [h]; simpa [Mem.locOf, Ptr.loc] using h₁
  · rw [hq]; simpa [Mem.locOf, Ptr.loc] using h₁

/-- **Every resolution of an access through `q` is `b` at `off`.** -/
theorem resolve_inv {n al : Nat} {b' : BlockId} {off' : Nat} (h : PtrTo m q b off) (hb : m.aliveB b = true)
    (hr : Resolve m (m.norm q) n al b' off') : b' = b ∧ off' = off := by
  rcases h.norm_live hb with h | ⟨rfl, b₁, i, -, rfl, -, -, hq⟩
  · rw [h] at hr; cases hr; exact ⟨rfl, rfl⟩
  · rw [hq] at hr; cases hr; exact ⟨rfl, rfl⟩

/-- A commit to the upper block records the choice of an ambiguity with
none yet. -/
theorem choiceOf_commit_self {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (hc : m.choiceOf i = none) :
    (m.commit (.amb b₁ b₂ i s) true).choiceOf i = some true := by
  have hc' : m.ambChoice (m.ambRep i) = none := hc
  simp [Mem.commit, Mem.choiceOf, hc']

/-- **After an access through `q`** (`Mem.commit q true`, as `Mem.Load`
and `Mem.Store` record it), memory reads `q` as the block pointer, for
an offset inside the live block. -/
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

/-- **A step of pointer arithmetic through `q`** (an existing
`Mem.PtrAdd` on `m.norm q`, as `Red.ptrAdd` takes it; `ptrAdd_exists`
gives one) staying within `[0, size]` of the live block `b`:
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

/-- **A store through `q`** writes `b` at `off` (`Mem.Store`), into the
memory with `q`'s choice committed (`store_post` for what it gives `q`). -/
theorem store_inv {c : Chunk} {al : Nat} {v : Val} {b' : BlockId} {off' : Nat} {m₁ : Mem}
    (h : PtrTo m q b off) (hb : m.aliveB b = true) (hs : m.Store c al q v b' off' m₁) :
    b' = b ∧ off' = off ∧ ∃ blk bs, m.blocks b = some blk ∧ blk.WritableBytes off c.size ∧ encode c v = some bs ∧
      m₁ = (m.commit q true).update b (setBytes blk off bs) := by
  cases hs with
  | mk hr hbk hw he =>
    obtain ⟨rfl, rfl⟩ := h.resolve_inv hb hr
    exact ⟨rfl, rfl, _, _, hbk, hw, he, rfl⟩

end PtrTo

/-! ### Changes that keep every block's liveness, size and the choices -/

/-- **`m'` has `m`'s shape**: every block's liveness and size, and the
ambiguity choices and classes (`ambChoice`, `ambRep`). Revealing or
exposing an address, writing a block's bytes, and bumping the ambiguity
counter keep it. -/
structure Shape (m m' : Mem) : Prop where
  alive : ∀ x, m'.aliveB x = m.aliveB x
  size : ∀ x, m'.blockSize x = m.blockSize x
  choice : m'.ambChoice = m.ambChoice
  rep : m'.ambRep = m.ambRep

namespace Shape
variable {m₁ m₂ m₃ : Mem}

theorem refl (m : Mem) : Shape m m := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

theorem trans (h₁ : Shape m₁ m₂) (h₂ : Shape m₂ m₃) : Shape m₁ m₃ :=
  ⟨fun x => (h₂.alive x).trans (h₁.alive x), fun x => (h₂.size x).trans (h₁.size x), h₂.choice.trans h₁.choice,
    h₂.rep.trans h₁.rep⟩

theorem choiceOf (h : Shape m₁ m₂) (i : Nat) : m₂.choiceOf i = m₁.choiceOf i := by
  simp only [Mem.choiceOf, h.choice, h.rep]

/-- An update of a block with one of the same liveness and size. -/
theorem update' {x : BlockId} {blk' : Block} (hal : blk'.alive = m₁.aliveB x) (hsz : blk'.size = m₁.blockSize x) :
    Shape m₁ (m₁.update x blk') := by
  refine ⟨fun y => ?_, fun y => ?_, rfl, rfl⟩ <;> by_cases e : y = x
  · subst e; simp [Mem.aliveB, Mem.update, hal]
  · simp [Mem.aliveB, Mem.update, e]
  · subst e; simp [Mem.blockSize, Mem.update, hsz]
  · simp [Mem.blockSize, Mem.update, e]

theorem update {x : BlockId} {blk blk' : Block} (hx : m₁.blocks x = some blk) (hal : blk'.alive = blk.alive)
    (hsz : blk'.size = blk.size) : Shape m₁ (m₁.update x blk') :=
  update' (by simp [Mem.aliveB, hx, hal]) (by simp [Mem.blockSize, hx, hsz])

theorem bumpAmb (m : Mem) : Shape m m.bumpAmb := ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- Commits of one pointer keep the relation. -/
theorem commit (h : Shape m₁ m₂) (p : Ptr) (c : Bool) : Shape (m₁.commit p c) (m₂.commit p c) := by
  cases p with
  | amb b₁ b₂ i s =>
    have hc := h.choiceOf i
    refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
    · simp only [Mem.aliveB, PtrTo.commit_blocks]; exact h.alive x
    · simp only [Mem.blockSize, PtrTo.commit_blocks]; exact h.size x
    · simp only [Mem.commit, hc]; split
      · simp only [h.choice, h.rep]
      · exact h.choice
    · simp only [Mem.commit, hc]; split
      · exact h.rep
      · exact h.rep
  | _ => exact h

theorem reveal {b : BlockId} {m' : Mem} {a : Nat} (h : Reveal m₁ b m' a) : Shape m₁ m' := by
  cases h with
  | known => exact refl _
  | fresh hb => exact update hb rfl rfl

theorem revealDead {p : Ptr} {m' : Mem} (h : RevealDead m₁ p m') : Shape m₁ m' := by
  cases h with
  | fresh hb => exact update hb rfl rfl
  | _ => exact refl _

theorem expose {b : BlockId} {m' : Mem} {a : Nat} (h : Expose m₁ b m' a) : Shape m₁ m' := by
  cases h with
  | mk hr hb => exact (reveal hr).trans (update hb rfl rfl)

theorem ptrToInt {p : Ptr} {m' : Mem} {v : BitVec 64} (h : PtrToInt m₁ p m' v) : Shape m₁ m' := by
  cases h with
  | blk _ _ he => exact expose he
  | addr => exact refl _
  | amb he => exact expose he

theorem revealPtr {p : Ptr} {m' : Mem} (h : RevealPtr m₁ p m') : Shape m₁ m' := by
  cases h with
  | blk hr => exact reveal hr
  | addr => exact refl _
  | amb hr => exact reveal hr

theorem exposeFrags {bs : List AByte} {m' : Mem} (h : ExposeFrags m₁ bs m') : Shape m₁ m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ hp _ ih => exact (ptrToInt hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

theorem revealFrags {bs : List AByte} {m' : Mem} (h : RevealFrags m₁ bs m') : Shape m₁ m' := by
  induction h with
  | nil => exact refl _
  | fragLive _ hp _ ih => exact (revealPtr hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead hd).trans ih
  | other _ _ ih => exact ih

/-- A decode (`Mem.Decode`, of a load). -/
theorem decode {c : Chunk} {bs : List AByte} {m' : Mem} {v : Val} (h : Decode m₁ c bs m' v) : Shape m₁ m' := by
  cases h <;> first
    | exact refl _
    | exact (revealFrags ‹_›).trans (bumpAmb _)
    | exact exposeFrags ‹_›
    | exact revealFrags ‹_›

/-- A pick of indeterminate bytes (`Mem.PickAt`). -/
theorem pickAt {b off : Nat} {xs : List (BitVec 8)} {m' : Mem} (h : PickAt m₁ b off xs m') : Shape m₁ m' := by
  cases h with
  | mk hb => exact update hb rfl rfl

/-- `Mem.link` of two identifiers with the same choice. -/
theorem choiceOf_link {i j : Nat} (hij : m₁.choiceOf i = m₁.choiceOf j) (k : Nat) :
    (m₁.link i j).choiceOf k = m₁.choiceOf k := by
  simp only [Mem.choiceOf, Mem.link] at hij ⊢
  split
  · rename_i e; rw [hij, e]
  · rfl
end Shape

namespace PtrTo
variable {m m' : Mem} {q : Ptr} {b : BlockId} {off : Nat}

/-- **A change of memory with the same shape** (`Shape`) keeps `q`. -/
theorem shape (h : PtrTo m q b off) (hs : Shape m m') : PtrTo m' q b off :=
  h.mono (fun _ _ i _ _ => hs.choiceOf i) (fun h => by rw [hs.alive]; exact h) (hs.size b)
    (fun _ _ _ _ _ => ⟨fun h => by rw [hs.alive]; exact h, fun h => by rw [hs.alive]; exact h⟩)

/-- **`Mem.link` of two identifiers with the same choice** (as
`SameObj.ambLink` makes it, of two with none) keeps `q`. -/
theorem link {i j : Nat} (h : PtrTo m q b off) (hij : m.choiceOf i = m.choiceOf j) : PtrTo (m.link i j) q b off := by
  have hal : ∀ x, (m.link i j).aliveB x = m.aliveB x := fun _ => rfl
  exact h.mono (fun _ _ k _ _ => Shape.choiceOf_link hij k) (fun h => by rw [hal]; exact h) rfl
    (fun _ _ _ _ _ => ⟨fun h => by rw [hal]; exact h, fun h => by rw [hal]; exact h⟩)

/-- **Freeing any block** keeps `q`, its target included (whose access
then needs its liveness separately, C17 6.2.4p2). -/
theorem free' {x : BlockId} {blk : Block} (h : PtrTo m q b off) (hx : m.blocks x = some blk) :
    PtrTo (m.free x blk) q b off := by
  have hfa : ∀ y, m.aliveB y = false → (m.free x blk).aliveB y = false := by
    intro y hy; by_cases e : y = x
    · subst e; simp [Mem.aliveB, Mem.free, Mem.update]
    · simpa [Mem.aliveB, Mem.free, Mem.update, e] using hy
  have hsz : ∀ y, (m.free x blk).blockSize y = m.blockSize y := by
    intro y; by_cases e : y = x
    · subst e; simp [Mem.blockSize, Mem.free, Mem.update, hx]
    · simp [Mem.blockSize, Mem.free, Mem.update, e]
  have hc : ∀ i, (m.free x blk).choiceOf i = m.choiceOf i := fun _ => rfl
  rcases h with h | ⟨rfl, b₁, i, hne, rfl, hci⟩
  · cases q with
    | blk => exact .inl (by simpa [Mem.norm] using h)
    | addr => simp [Mem.norm] at h
    | amb b₁ b₂ i s =>
      simp only [Mem.norm] at h
      cases hci : m.choiceOf i with
      | some c =>
        rw [hci] at h
        left; simp only [Mem.norm, hc, hci]
        cases c
        · obtain ⟨rfl, rfl⟩ : b₁ = b ∧ m.blockSize b₁ = off := by simpa using h
          rw [hsz]
        · exact h
      | none =>
        rw [hci] at h
        by_cases h₂ : m.aliveB b₂ = true
        · by_cases h₁ : m.aliveB b₁ = true
          · simp [h₁, h₂] at h
          · simp [h₁, h₂] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .inr ⟨rfl, b₁, i, fun e => h₁ (e ▸ h₂), rfl, by rw [hc]; exact hci⟩
        · simp [h₂] at h; obtain ⟨rfl, rfl⟩ := h
          left; simp [Mem.norm, hc, hci, hfa _ (by simpa using h₂), hsz]
  · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [hc]; exact hci⟩

/-- **Freeing a list of blocks** (`Mem.freeAll`, a callee's frame) keeps `q`. -/
theorem freeAll : ∀ (xs : List BlockId) {m : Mem}, PtrTo m q b off → PtrTo (m.freeAll xs) q b off
  | [], _, h => h
  | x :: xs, m, h => by
    simp only [Mem.freeAll]
    split
    · exact freeAll xs (h.free' ‹_›)
    · exact freeAll xs h

/-- **Pointer arithmetic through `q` has a step** (`Mem.PtrAdd` on
`m.norm q`, as `Red.ptrAdd` takes it), for an offset inside the live
object `b`, one past its end included, and a result in `[0, size]`. -/
theorem ptrAdd_exists {k : Int} {blk : Block} (h : PtrTo m q b off) (hb : m.blocks b = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hoff : off ≤ blk.size) (h0 : 0 ≤ (off : Int) + k)
    (hle : (off : Int) + k ≤ blk.size) : ∃ r, m.PtrAdd (m.norm q) k r := by
  rcases h.norm_live (by simp [Mem.aliveB, hb, hal]) with hn | ⟨rfl, b₁, i, -, rfl, -, -, hq⟩
  · rw [hn]; exact ⟨_, .blk hb hal hob hoff h0 hle⟩
  · rw [hq]
    by_cases hk : k = 0
    · subst hk; exact ⟨_, .ambZero ⟨blk, hb, hal⟩⟩
    · exact ⟨_, .ambUp hb hal (by omega) (by omega)⟩

theorem resolve_bound {p : Ptr} {n al b' off' : Nat} (hr : Resolve m p n al b' off') :
    ∃ blk, m.blocks b' = some blk ∧ off' + n ≤ blk.size := by
  cases hr with
  | blk hb _ _ hn _ => exact ⟨_, hb, hn⟩
  | amb hb _ _ hn _ => exact ⟨_, hb, by omega⟩

theorem lt_size_of_resolve {n al : Nat} (hn : 0 < n) (hr : Resolve m (m.norm q) n al b off) : off < m.blockSize b := by
  obtain ⟨blk, hb, hle⟩ := resolve_bound hr
  simp [Mem.blockSize, hb]; omega

/-- **A scalar read through `q`** (`Mem.LoadV`, as `Red.load` makes it)
of a positive width: it reads `b` at `off`; after it memory reads `q` as
the block pointer, and every other block's liveness and size and every
choice are as after the commit of `q` (`Shape`), so other pointers'
facts carry over by `commit_other` or `commit_same`, then `shape`. -/
theorem loadV_inv {c : Chunk} {al : Nat} {b' : BlockId} {off' : Nat} {m₁ : Mem} {v : Val}
    (h : PtrTo m q b off) (hb : m.aliveB b = true) (hc : 0 < c.size) (hl : m.LoadV c al q b' off' m₁ v) :
    b' = b ∧ off' = off ∧ Shape (m.commit q true) m₁ ∧ PtrTo m₁ q b off := by
  have key : ∀ {m₀ m₂ : Mem} {v₀ : Val} {b₀ off₀}, Shape m m₀ → m₀.Load c al q b₀ off₀ m₂ v₀ →
      b₀ = b ∧ off₀ = off ∧ Shape (m.commit q true) m₂ := by
    intro m₀ m₂ v₀ b₀ off₀ hs hl₀
    cases hl₀ with
    | mk hr hbk hd =>
      have h₀ := h.shape hs
      obtain ⟨rfl, rfl⟩ := h₀.resolve_inv (by rw [hs.alive]; exact hb) hr
      exact ⟨rfl, rfl, (hs.commit q true).trans (Shape.decode hd)⟩
  have hfin : ∀ {m₂ v₀}, b' = b → off' = off → Shape (m.commit q true) m₂ → m.Load c al q b' off' m₂ v₀ →
      PtrTo m₂ q b off := by
    intro m₂ v₀ e₁ e₂ hs hl₀
    subst e₁ e₂
    cases hl₀ with
    | mk hr _ _ => exact (h.commit hb (lt_size_of_resolve hc hr)).shape hs
  cases hl with
  | char hl =>
    cases hl with
    | load hl₀ _ =>
      obtain ⟨rfl, rfl, hs⟩ := key (Shape.refl _) hl₀
      exact ⟨rfl, rfl, hs, hfin rfl rfl hs hl₀⟩
    | regLike hl₀ _ _ =>
      obtain ⟨rfl, rfl, hs⟩ := key (Shape.refl _) hl₀
      exact ⟨rfl, rfl, hs, hfin rfl rfl hs hl₀⟩
    | undef hl₀ _ _ =>
      obtain ⟨rfl, rfl, hs⟩ := key (Shape.refl _) hl₀
      exact ⟨rfl, rfl, hs, hfin rfl rfl hs hl₀⟩
    | pick hl₀ hbk _ _ =>
      obtain ⟨rfl, rfl, hs⟩ := key (Shape.refl _) hl₀
      refine ⟨rfl, rfl, hs.trans (Shape.update' ?_ ?_), (hfin rfl rfl hs hl₀).shape (Shape.update' ?_ ?_)⟩ <;>
        first
          | (rw [hs.alive, commit_aliveB]; simp [Mem.aliveB, hbk, setBytes])
          | (rw [hs.size, commit_blockSize]; simp [Mem.blockSize, hbk, setBytes])
  | wide _ hl₁ _ hpk hl₀ =>
    have hsp := Shape.pickAt hpk
    obtain ⟨rfl, rfl, hs⟩ := key hsp hl₀
    refine ⟨rfl, rfl, hs, ?_⟩
    cases hl₀ with
    | mk hr _ hd =>
      have h₀ := h.shape hsp
      exact (h₀.commit ((hsp.alive _).trans hb) (lt_size_of_resolve hc hr)).shape (Shape.decode hd)
  | other _ hl₀ _ =>
    obtain ⟨rfl, rfl, hs⟩ := key (Shape.refl _) hl₀
    exact ⟨rfl, rfl, hs, hfin rfl rfl hs hl₀⟩

/-- **A store through `q` of a positive width**: after it memory reads
`q` as the block pointer, and the rest is as after the commit of `q`
(`Shape`). -/
theorem store_post {c : Chunk} {al : Nat} {v : Val} {b' : BlockId} {off' : Nat} {m₁ : Mem}
    (h : PtrTo m q b off) (hb : m.aliveB b = true) (hc : 0 < c.size) (hs : m.Store c al q v b' off' m₁) :
    Shape (m.commit q true) m₁ ∧ PtrTo m₁ q b off := by
  cases hs with
  | mk hr hbk _ _ =>
    obtain ⟨rfl, rfl⟩ := h.resolve_inv hb hr
    refine ⟨Shape.update' ?_ ?_, (h.commit hb (lt_size_of_resolve hc hr)).shape (Shape.update' ?_ ?_)⟩ <;>
      simp [Mem.aliveB, Mem.blockSize, commit_blocks, hbk, setBytes]

end PtrTo

end VerifiedCC.Logic.VCG
