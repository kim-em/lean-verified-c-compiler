/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Expr

/-!
# The memory facts of an atomic read-modify-write

An atomic read-modify-write (`IR.Instr.armw`, docs/design/ATOMICS.md,
PR A2) is a `Mem.Load` and then a `Mem.Store` of the memory the load
left, in one step (`IR.InstrStep.armw`). The bridge's simulation
(`Bridge.instr_sim`) does not keep the source's load: it takes the one
whose revealed addresses are the flat machine's (`MemInv.load`), so it
needs the store again, in that load's memory, and, for an integer
operation, an integer old value again. This file gives both:

* `store_after_load`: where the source can store through a pointer in
  the memory one result of a load left, it can store any encodable
  value of the same width through it in the memory any other result of
  that load leaves, if that memory has a bounded consistent placement
  (as every memory related to a flat one has, `MemInv.bounded`): the
  load leaves the pointer resolved to the same object, writable as
  before;
* `exposeFrags_intByte`: once a read as integers has exposed or
  revealed the blocks of the fragments it reads, each of a well-formed
  pointer (`PtrTgt`, as `MemInv` relates them), every byte that is not
  indeterminate reads as an integer byte, whatever addresses the
  revelations chose. So an integer read whose bytes the source read as
  an integer once reads as one in every memory its decoding may leave
  (`load_int_again`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA}

/-! ### Placements, alignment and resolution -/

/-- Alignment reads only the blocks and the constraints. -/
theorem aligned_congr {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.constraints = m.constraints)
    {p : Ptr} {al : Nat} (h : m.Aligned p al) : m'.Aligned p al := by
  intro pl hpl
  apply h pl
  simpa only [Mem.Placement, Mem.Consistent, Mem.Bounded, hb, hc] using hpl

theorem resolve_congr {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.constraints = m.constraints)
    {p : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : m.Resolve p n al b off) : m'.Resolve p n al b off := by
  cases h with
  | blk h1 h2 h3 h4 h5 => exact .blk (by rw [hb]; exact h1) h2 h3 h4 (aligned_congr hb hc h5)
  | amb h1 h2 h3 h4 h5 => exact .amb (by rw [hb]; exact h1) h2 h3 h4 (aligned_congr hb hc h5)

/-- Revealing addresses keeps alignment, into a memory with a bounded
consistent placement: each placement of the result places the
original, and is bounded, so it is one of the original's. -/
theorem Grow.aligned {m m' : Mem} (hg : Grow m m') (hB : ∃ pl, Mem.Consistent m' pl ∧ Mem.Bounded m' pl)
    {p : Ptr} {al : Nat} (h : m.Aligned p al) : m'.Aligned p al := by
  intro pl hpl
  have hbd : Mem.Bounded m' pl := hpl.2 hB
  obtain ⟨h1, h2, h3⟩ := hpl.1
  have hc : Mem.Consistent m pl := by
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' o1 o2 => ?_, ?_⟩
    · obtain ⟨addr, e, s, hb', -, ha, -⟩ := hg.same b blk hb
      obtain ⟨r1, r2, r3, r4⟩ := h1 b _ hb'
      exact ⟨r1, r2, ⟨r3.1, r3.2.1, fun a ha' => r3.2.2 a (ha a ha')⟩, fun a ha' => r4 a (ha a ha')⟩
    · obtain ⟨_, _, _, hb₁, -⟩ := hg.same b blk hb
      obtain ⟨_, _, _, hb₂, -⟩ := hg.same b' blk' hb'
      have := h2 b b' _ _ hne hb₁ hb₂
      exact this o1 o2
    · rw [← hg.cons]; exact h3
  refine h pl (Mem.placement_of_bounded hc fun b blk hb => ?_)
  obtain ⟨_, _, _, hb', -⟩ := hg.same b blk hb
  have := hbd b _ hb'
  exact this

theorem Grow.resolve {m m' : Mem} (hg : Grow m m') (hB : ∃ pl, Mem.Consistent m' pl ∧ Mem.Bounded m' pl)
    {p : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (h : m.Resolve p n al b off) : m'.Resolve p n al b off := by
  cases h with
  | blk h1 h2 h3 h4 h5 =>
    obtain ⟨_, _, _, h1', -⟩ := hg.same _ _ h1
    exact .blk h1' h2 h3 h4 (hg.aligned hB h5)
  | amb h1 h2 h3 h4 h5 =>
    obtain ⟨_, _, _, h1', -⟩ := hg.same _ _ h1
    exact .amb h1' h2 h3 h4 (hg.aligned hB h5)

theorem commit_blocks' (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks := by
  unfold Mem.commit; split <;> (try split) <;> rfl

theorem commit_constraints (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).constraints = m.constraints := by
  unfold Mem.commit; split <;> (try split) <;> rfl

/-- A nonempty access through `q` resolves as before once its choice is
committed (`Mem.commit`, as `Mem.Load` and `Mem.Store` commit it). -/
theorem resolve_commit {m : Mem} {q : Ptr} {n al : Nat} {b : BlockId} {off : Nat} (hn : 0 < n)
    (h : m.Resolve (m.norm q) n al b off) : (m.commit q true).Resolve ((m.commit q true).norm q) n al b off := by
  have hb := commit_blocks' m q true
  have hc := commit_constraints m q true
  cases q with
  | amb b₁ b₂ i s =>
    by_cases hch : m.choiceOf i = none
    · have hch' : m.ambChoice (m.ambRep i) = none := hch
      have hn' : (m.commit (.amb b₁ b₂ i s) true).norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by
        simp [Mem.commit, Mem.norm, Mem.choiceOf, hch']
      rw [hn']
      simp only [Mem.norm, hch] at h
      split at h
      · split at h
        · cases h with
          | amb h1 h2 h3 h4 h5 =>
            exact .blk (by rw [hb]; exact h1) h2 h3 (by omega) (aligned_congr hb hc h5)
        · exact resolve_congr hb hc h
      · cases h with
        | blk h1 _ _ h4 _ =>
          simp only [Mem.blockSize, h1] at h4
          omega
    · have : m.commit (.amb b₁ b₂ i s) true = m := by simp [Mem.commit, hch]
      rw [this]; exact h
  | blk => exact resolve_congr hb hc h
  | addr => exact resolve_congr hb hc h

/-- A decoding reveals and exposes, and may count a new ambiguity. -/
theorem decode_grow {M M' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Mem.Decode M c bs M' v) :
    ∃ M₀, Grow M M₀ ∧ (M' = M₀ ∨ M' = M₀.bumpAmb) := by
  cases h with
  | ptrWhole => exact ⟨_, Grow.refl _, .inl rfl⟩
  | ptrInts _ hr _ _ => exact ⟨_, revealFrags_grow hr, .inr rfl⟩
  | int he _ => exact ⟨_, exposeFrags_grow he, .inl rfl⟩
  | bool he _ _ => exact ⟨_, exposeFrags_grow he, .inl rfl⟩
  | flt he _ => exact ⟨_, exposeFrags_grow he, .inl rfl⟩
  | cplx he _ => exact ⟨_, exposeFrags_grow he, .inl rfl⟩
  | indet _ _ he _ => exact ⟨_, exposeFrags_grow he, .inl rfl⟩
  | ptrIndet _ hr _ => exact ⟨_, revealFrags_grow hr, .inl rfl⟩
  | fnWhole => exact ⟨_, Grow.refl _, .inl rfl⟩
  | fnInts _ hr _ _ => exact ⟨_, revealFrags_grow hr, .inl rfl⟩
  | fnIndet _ hr _ => exact ⟨_, revealFrags_grow hr, .inl rfl⟩

theorem norm_bumpAmb (m : Mem) (p : Ptr) : m.bumpAmb.norm p = m.norm p := by
  cases p <;> rfl

/-- A load's object, in the memory it leaves: the same block, with at
most its address, exposure and sharing changed. -/
theorem load_block {m m₁ : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (hL : m.Load c al q b off m₁ v) :
    ∃ blk, m.blocks b = some blk ∧ ∃ addr e s, m₁.blocks b = some (blk.flags addr e s) := by
  cases hL with
  | mk _ hb hD =>
    obtain ⟨M₀, hg, h⟩ := decode_grow hD
    obtain ⟨addr, e, s, h', -⟩ := hg.same _ _ (by rw [commit_blocks']; exact hb)
    refine ⟨_, hb, addr, e, s, ?_⟩
    rcases h with rfl | rfl
    · exact h'
    · exact h'

/-- A nonempty load leaves its pointer resolved to its object, in any
memory it may leave that has a bounded consistent placement. -/
theorem load_resolve {m m₁ : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (hn : 0 < c.size) (hL : m.Load c al q b off m₁ v)
    (hB : ∃ pl, Mem.Consistent m₁ pl ∧ Mem.Bounded m₁ pl) : m₁.Resolve (m₁.norm q) c.size al b off := by
  cases hL with
  | mk hR _ hD =>
    have rc := resolve_commit hn hR
    obtain ⟨M₀, hg, h⟩ := decode_grow hD
    rcases h with rfl | rfl
    · rw [hg.norm]; exact hg.resolve hB rc
    · rw [norm_bumpAmb, hg.norm]
      exact resolve_congr (m := M₀) (m' := M₀.bumpAmb) rfl rfl (hg.resolve hB rc)

/-- **The store after a load** (`IR.InstrStep.armw`): where the source
loads and then stores through `q` in the memory the load left, any
other result of the same load with a bounded consistent placement
allows the store of any encodable value. -/
theorem store_after_load {m m₁ m₁' m₂ : Mem} {c c' : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    {v v' z z' : Val} {bs : List AByte} (hn : 0 < c.size) (hc : c'.size = c.size) (hL : m.Load c al q b off m₁ v)
    (hS : m₁.Store c' al q z b off m₂) (hL' : m.Load c al q b off m₁' v')
    (hB : ∃ pl, Mem.Consistent m₁' pl ∧ Mem.Bounded m₁' pl) (he : Mem.encode c' z' = some bs) :
    ∃ m₂', m₁'.Store c' al q z' b off m₂' := by
  obtain ⟨blk, hb, a₁, e₁, s₁, hb₁⟩ := load_block hL
  obtain ⟨blk', hb', a₂, e₂, s₂, hb₂⟩ := load_block hL'
  rw [hb] at hb'; cases hb'
  have hwr : blk.WritableBytes off c'.size := by
    cases hS with
    | mk _ hb₃ hw _ => rw [hb₁] at hb₃; cases hb₃; exact hw
  exact ⟨_, .mk (hc ▸ load_resolve hn hL' hB) hb₂ hwr he⟩

/-! ### Integer bytes after exposure -/

theorem reveal_addr {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) :
    ∃ blk, m'.blocks b = some blk ∧ blk.addr = some a ∧ blk.alive = true := by
  cases h with
  | known hb hal ha => exact ⟨_, hb, ha, hal⟩
  | fresh hb hal _ _ => exact ⟨_, Mem.update_self _ _ _, rfl, hal⟩

theorem expose_addr {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) :
    ∃ blk, m'.blocks b = some blk ∧ blk.addr = some a ∧ blk.alive = true := by
  cases h with
  | mk hr hb =>
    obtain ⟨blk, hb', ha, hal⟩ := reveal_addr hr
    rw [hb] at hb'; cases hb'
    exact ⟨_, Mem.update_self _ _ _, ha, hal⟩

/-- Revealing keeps a fragment's address known. -/
theorem Grow.fragAddr {m m' : Mem} (hg : Grow m m') {p : Ptr} (h : (m.fragAddr p).isSome) :
    (m'.fragAddr p).isSome := by
  cases p with
  | blk b off =>
    simp only [Mem.fragAddr] at h ⊢
    cases hb : m.blocks b with
    | none => rw [hb] at h; cases h
    | some blk =>
      rw [hb] at h
      obtain ⟨addr, e, s, h', -, ha, -⟩ := hg.same b blk hb
      rw [h']
      cases hblk : blk.addr with
      | none => simp [hblk] at h
      | some x => simp [ha x hblk]
  | addr a => simp [Mem.fragAddr, Mem.ptrAddr]
  | amb b₁ b₂ i s =>
    simp only [Mem.fragAddr] at h ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    rw [hg.ptrAddr hx]; rfl

/-- The normal form of a pointer is ambiguous only while its second
block lives. -/
theorem norm_amb_alive {m : Mem} {p : Ptr} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub}
    (h : m.norm p = .amb b₁ b₂ i s) : m.aliveB b₂ = true := by
  cases p with
  | amb c₁ c₂ j t =>
    simp only [Mem.norm] at h
    split at h
    · cases h
    · cases h
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h
  | blk => simp [Mem.norm] at h
  | addr => simp [Mem.norm] at h

theorem isAlive_of_aliveB {m : Mem} {b : BlockId} (h : m.aliveB b = true) : m.isAlive b := by
  unfold Mem.aliveB at h
  split at h
  · rename_i blk hb; exact ⟨blk, hb, h⟩
  · cases h

/-- The fragment's own address, once its pointer's block is revealed. -/
theorem fragAddr_of_tgt {m m₁ : Mem} {p : Ptr} {t : Nat} (hp : PtrTgt ta m (m.norm p) t)
    (hl : ¬ Mem.LivePtr m (m.norm p)) (hd : Mem.RevealDead m (m.norm p) m₁) :
    (m₁.fragAddr (m.norm p)).isSome := by
  generalize hq : m.norm p = q at hp hl hd
  cases hd with
  | known hb _ ha => simp [Mem.fragAddr, hb, ha]
  | fresh hb _ _ _ => simp [Mem.fragAddr, Mem.update_self]
  | none hb =>
    obtain ⟨blk, _, hb', -⟩ := hp
    rw [hb] at hb'; cases hb'
  | other hne =>
    cases q with
    | blk b off s => exact absurd rfl (hne b off s)
    | addr a => simp [Mem.fragAddr, Mem.ptrAddr]
    | amb b₁ b₂ i s => exact absurd (isAlive_of_aliveB (norm_amb_alive hq)) hl

theorem intByte_frag {m : Mem} {p : Ptr} {j : Nat} (h : (m.fragAddr (m.norm p)).isSome) :
    (m.intByte (.frag p j)).isSome := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
  simp [Mem.intByte, hx]

/-- **Integer bytes after exposure**: once a read as integers has
exposed or revealed the blocks of the fragments it reads (each of a
well-formed pointer, as `MemInv` relates them), every byte of it that
is not indeterminate reads as an integer byte, whatever addresses the
revelations chose. -/
theorem exposeFrags_intByte {M M' : Mem} {bs : List AByte} (h : Mem.ExposeFrags M bs M') :
    (∀ p j, (.frag p j : AByte) ∈ bs → ∃ t, PtrTgt ta M p t) → ∀ x ∈ bs, x ≠ .undef → (M'.intByte x).isSome := by
  induction h with
  | nil => intro _ x hx; simp at hx
  | @fragLive m m₁ m₂ p i bs v hl hpi hrest ih =>
    intro hwf x hx hu
    have hg₁ := ptrToInt_grow hpi
    have hg₂ := exposeFrags_grow hrest
    rcases List.mem_cons.1 hx with rfl | hx
    · refine intByte_frag ?_
      rw [hg₂.norm, hg₁.norm]
      refine hg₂.fragAddr ?_
      generalize m.norm p = q at hpi ⊢
      cases hpi with
      | blk _ _ he =>
        obtain ⟨blk, hb, ha, -⟩ := expose_addr he
        simp [Mem.fragAddr, hb, ha]
      | addr => simp [Mem.fragAddr, Mem.ptrAddr]
      | amb he =>
        obtain ⟨blk, hb, ha, hal⟩ := expose_addr he
        simp [Mem.fragAddr, Mem.ptrAddr, hb, ha, hal]
    · exact ih (fun q j hq => by
        obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
        exact ⟨t, (hg₁.memExt ta).ptrTgt ht⟩) x hx hu
  | @fragDead m m₁ m₂ p i bs hl hd hrest ih =>
    intro hwf x hx hu
    have hg₁ := revealDead_grow hd
    have hg₂ := exposeFrags_grow hrest
    rcases List.mem_cons.1 hx with rfl | hx
    · refine intByte_frag ?_
      rw [hg₂.norm, hg₁.norm]
      obtain ⟨t, ht⟩ := hwf p i (by simp)
      exact hg₂.fragAddr (fragAddr_of_tgt ht.norm hl hd)
    · exact ih (fun q j hq => by
        obtain ⟨t, ht⟩ := hwf q j (by simp [hq])
        exact ⟨t, (hg₁.memExt ta).ptrTgt ht⟩) x hx hu
  | @other m m' b bs hne hrest ih =>
    intro hwf x hx hu
    rcases List.mem_cons.1 hx with rfl | hx
    · cases x with
      | int v => rfl
      | frag p j => exact absurd rfl (hne p j)
      | undef => exact absurd rfl hu
    · exact ih (fun q j hq => hwf q j (by simp [hq])) x hx hu

theorem intBytes_isSome_of {m : Mem} {bs : List AByte} (h : ∀ x ∈ bs, (m.intByte x).isSome) :
    (m.intBytes bs).isSome := by
  unfold Mem.intBytes
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (ih fun z hz => h z (by simp [hz]))
    simp [List.mapM_cons, hy, hys]

theorem not_undef_of_intBytes {m : Mem} {bs : List AByte} {ints : List (BitVec 8)}
    (h : m.intBytes bs = some ints) : ∀ x ∈ bs, x ≠ .undef := by
  intro x hx hu
  subst hu
  obtain ⟨hl, hall⟩ := (mapM_eq_some_iff _ _ _).1 h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have := hall i hi
  rw [he] at this
  simp [Mem.intByte] at this

/-- A memory related to a flat one has a bounded consistent placement:
the target addresses (`MemInv.consistent`, `MemInv.placed`). -/
theorem MemInv.bounded {m : Mem} {f : FMem} (hI : MemInv ta m f) :
    ∃ pl, Mem.Consistent m pl ∧ Mem.Bounded m pl :=
  ⟨taTot ta, hI.consistent, fun b blk hb => by
    obtain ⟨a, ha, -, -, hlt⟩ := hI.placed b blk hb
    simp only [taTot, ha, Option.getD_some]; exact hlt⟩

/-- **An integer read, again**: where the source reads an integer
through `q`, every other result of the same read whose bytes' fragments
are of well-formed pointers (as `MemInv` relates them) is an integer
too. The two may differ in the addresses their revelations chose, never
in whether a byte reads as an integer (`exposeFrags_intByte`). -/
theorem load_int_again {m m₁ m₁' : Mem} {n : Nat} {s : Bool} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    {a : Int} {v' : Val} (hL : m.Load (.int n s) al q b off m₁ (.int a))
    (hL' : m.Load (.int n s) al q b off m₁' v')
    (hwf : ∀ blk, m.blocks b = some blk → ∀ p j, (.frag p j : AByte) ∈ Mem.getBytes blk off (Chunk.int n s).size →
      ∃ t, PtrTgt ta (m.commit q true) p t) :
    ∃ a', v' = .int a' := by
  cases hL with
  | @mk blk _ _ _ hb hD =>
    cases hL' with
    | mk _ hb' hD' =>
      rw [hb] at hb'; cases hb'
      have hnu : ∀ x ∈ Mem.getBytes blk off (Chunk.int n s).size, x ≠ .undef := by
        generalize hv : (Val.int a) = V at hD
        cases hD with
        | int _ hib => exact not_undef_of_intBytes hib
        | indet _ _ _ _ => split at hv <;> cases hv
      cases hD' with
      | int _ _ => exact ⟨_, rfl⟩
      | indet _ _ he hnone =>
        have := intBytes_isSome_of (exposeFrags_intByte he (hwf blk hb) |> fun h x hx => h x hx (hnu x hx))
        rw [hnone] at this; cases this

/-! ### Flagged reads (`IR.LoadAt`, `Mem.LoadV`): the same facts

Since A5-1b an atomic read is a `load`'s read of its kind (`IR.LoadAt`):
for `char` and `entry` a `Mem.LoadV`, which may pick the indeterminate
bytes it reads (`Mem.LoadChar.pick`, `Mem.LoadV.wide`). A pick writes
only the bytes it picks, so the facts above hold of such reads too:
`store_after_loadAt` and `loadAt_int_again`. -/

/-- A `Load` at an integer chunk gives an integer or an indeterminate
value (`Mem.Decode.int`, `Mem.Decode.indet`), `.undef` at one byte. -/
theorem load_int_cases {m m' : Mem} {n : Nat} {s : Bool} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (hL : m.Load (.int n s) al q b off m' v) : (∃ a, v = .int a) ∨ ((n = 1 → v = .undef) ∧ v.Indet) := by
  cases hL with
  | mk _ _ hD =>
    cases hD with
    | int _ _ => exact .inl ⟨_, rfl⟩
    | indet _ _ _ _ =>
      refine .inr ⟨fun hn => ?_, ?_⟩
      · subst hn; simp [Chunk.isByte, Chunk.size]
      · split <;> trivial

/-- **An integer read of defined bytes**: a `Load` at an integer chunk
of bytes none of which is `.undef`, whose fragments are of well-formed
pointers (as `MemInv` relates them), reads an integer
(`exposeFrags_intByte`). -/
theorem load_int_of_defined {m m' : Mem} {n : Nat} {s : Bool} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    {v : Val} {blk : Block} (hL : m.Load (.int n s) al q b off m' v) (hb : m.blocks b = some blk)
    (hnu : ∀ x ∈ Mem.getBytes blk off (Chunk.int n s).size, x ≠ .undef)
    (hwf : ∀ p j, (.frag p j : AByte) ∈ Mem.getBytes blk off (Chunk.int n s).size →
      ∃ t, PtrTgt ta (m.commit q true) p t) :
    ∃ a, v = .int a := by
  cases hL with
  | mk _ hb' hD =>
    rw [hb] at hb'; cases hb'
    cases hD with
    | int _ _ => exact ⟨_, rfl⟩
    | indet _ _ he hnone =>
      have := intBytes_isSome_of (exposeFrags_intByte he hwf |> fun h x hx => h x hx (hnu x hx))
      rw [hnone] at this; cases this

theorem mem_fillUndef {x : AByte} : ∀ {bs : List AByte} {xs : List (BitVec 8)}, x ∈ Mem.fillUndef bs xs →
    x ∈ bs ∨ ∃ y, x = .int y
  | [], _, h => by cases ‹List (BitVec 8)› <;> simp [Mem.fillUndef] at h
  | a :: bs, [], h => .inl (by simpa [Mem.fillUndef] using h)
  | a :: bs, y :: xs, h => by
    cases a with
    | undef =>
      simp only [Mem.fillUndef, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨y, rfl⟩
      · rcases mem_fillUndef h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h
    | _ =>
      simp only [Mem.fillUndef, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inl (List.mem_cons_self ..)
      · rcases mem_fillUndef h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

theorem undef_not_mem_fillUndef : ∀ {bs : List AByte} {xs : List (BitVec 8)}, bs.length ≤ xs.length →
    (.undef : AByte) ∉ Mem.fillUndef bs xs
  | [], _, _ => by cases ‹List (BitVec 8)› <;> simp [Mem.fillUndef]
  | a :: bs, [], h => by simp at h
  | a :: bs, y :: xs, h => by
    have ih := undef_not_mem_fillUndef (bs := bs) (xs := xs) (by simpa using h)
    cases a <;> simp_all [Mem.fillUndef]

theorem getBytes_setBytes_same (blk : Block) (off : Nat) {bs : List AByte} {n : Nat} (h : bs.length = n) :
    Mem.getBytes (Mem.setBytes blk off bs) off n = bs := by
  subst h
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h₁ h₂
  simp only [Mem.getBytes, Mem.setBytes, List.getElem_map, List.getElem_range]
  rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩]
  simp [List.getD_eq_getElem?_getD, h₂]

/-- The object a `LoadV` reads, in the memory it leaves: the same block
but for its address, exposure and sharing and the bytes a pick writes,
so with the same writable bytes. -/
theorem loadV_block {m m₁ : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (hL : m.LoadV c al q b off m₁ v) :
    ∃ blk, m.blocks b = some blk ∧ ∃ B, m₁.blocks b = some B ∧ ∀ o n, B.WritableBytes o n ↔ blk.WritableBytes o n := by
  rcases Mem.loadV_frame hL with h | ⟨m₀, v₀, blk₀, bs, hl, hb₀, rfl, -⟩ | ⟨m₂, v₂, blk, bs, v₀, hl₁, hb, -, hl⟩
  · obtain ⟨blk, hb, addr, e, s, hb₁⟩ := load_block h
    exact ⟨blk, hb, _, hb₁, fun _ _ => Iff.rfl⟩
  · obtain ⟨blk, hb, addr, e, s, hb₁⟩ := load_block hl
    rw [hb₀] at hb₁; cases hb₁
    exact ⟨blk, hb, _, Mem.update_self _ _ _, fun _ _ => Iff.rfl⟩
  · obtain ⟨blk', hb', addr, e, s, hb₁⟩ := load_block hl
    rw [Mem.update_self] at hb'; cases hb'
    exact ⟨blk, hb, _, hb₁, fun _ _ => Iff.rfl⟩

/-- A nonempty `LoadV` leaves its pointer resolved to its object, in
any memory it may leave that has a bounded consistent placement
(`load_resolve`; a pick writes bytes only). -/
theorem loadV_resolve {m m₁ : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (hn : 0 < c.size) (hL : m.LoadV c al q b off m₁ v)
    (hB : ∃ pl, Mem.Consistent m₁ pl ∧ Mem.Bounded m₁ pl) : m₁.Resolve (m₁.norm q) c.size al b off := by
  rcases Mem.loadV_frame hL with h | ⟨m₀, v₀, blk₀, bs, hl, hb₀, rfl, -⟩ | ⟨m₂, v₂, blk, bs, v₀, hl₁, hb, -, hl⟩
  · exact load_resolve hn h hB
  · obtain ⟨pl, hc, hbd⟩ := hB
    have hB₀ : ∃ pl, Mem.Consistent m₀ pl ∧ Mem.Bounded m₀ pl :=
      ⟨pl, (Mem.consistent_update_setBytes hb₀ off bs pl).1 hc, (Mem.bounded_update_setBytes hb₀ off bs pl).1 hbd⟩
    rw [Mem.norm_update_setBytes hb₀ off bs q]
    exact Mem.resolve_update_setBytes hb₀ off bs (load_resolve hn hl hB₀)
  · exact load_resolve hn hl hB

/-- **The store after a `LoadV`** (`store_after_load`): where the source
reads through `q` with `LoadV`, picks included, and then stores in the
memory the read left, any other result of the same read with a bounded
consistent placement allows the store of any encodable value. -/
theorem store_after_loadV {m m₁ m₁' m₂ : Mem} {c c' : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    {v v' z z' : Val} {bs : List AByte} (hn : 0 < c.size) (hc : c'.size = c.size) (hL : m.LoadV c al q b off m₁ v)
    (hS : m₁.Store c' al q z b off m₂) (hL' : m.LoadV c al q b off m₁' v')
    (hB : ∃ pl, Mem.Consistent m₁' pl ∧ Mem.Bounded m₁' pl) (he : Mem.encode c' z' = some bs) :
    ∃ m₂', m₁'.Store c' al q z' b off m₂' := by
  obtain ⟨blk, hb, B, hB₁, hw₁⟩ := loadV_block hL
  obtain ⟨blk', hb', B', hB₁', hw₁'⟩ := loadV_block hL'
  rw [hb] at hb'; cases hb'
  have hwr : B'.WritableBytes off c'.size := by
    cases hS with
    | mk _ hb₃ hw _ => rw [hB₁] at hb₃; cases hb₃; exact (hw₁' _ _).2 ((hw₁ _ _).1 hw)
  exact ⟨_, .mk (hc ▸ loadV_resolve hn hL' hB) hB₁' hwr he⟩

/-- **The store after a flagged load** (`IR.LoadAt`, of any kind; at
kind `fnPtr` the IR type `ptr` reads at `Chunk.fnPtr`, of the same
size). -/
theorem store_after_loadAt {k : LoadKind} {m m₁ m₁' m₂ : Mem} {c c' : Chunk} {al : Nat} {q : Ptr} {b : BlockId}
    {off : Nat} {v v' z z' : Val} {bs : List AByte} (hn : 0 < c.size) (hc : c'.size = c.size)
    (hL : LoadAt k m c al q b off m₁ v) (hS : m₁.Store c' al q z b off m₂) (hL' : LoadAt k m c al q b off m₁' v')
    (hB : ∃ pl, Mem.Consistent m₁' pl ∧ Mem.Bounded m₁' pl) (he : Mem.encode c' z' = some bs) :
    ∃ m₂', m₁'.Store c' al q z' b off m₂' := by
  cases k
  case plain => exact store_after_load hn hc hL hS hL' hB he
  case char => exact store_after_loadV hn hc hL hS hL' hB he
  case entry => exact store_after_loadV hn hc hL hS hL' hB he
  case fnPtr =>
    cases c
    case ptr => exact store_after_loadV (c := .fnPtr) (by decide) hc hL hS hL' hB he
    case fnPtr => exact store_after_loadV hn hc hL hS hL' hB he
    all_goals exact store_after_load hn hc hL hS hL' hB he

/-- **An integer read, again, of a `LoadV`** (`load_int_again`): where
the source reads an integer through `q` with `LoadV`, picks included,
every other result of the same read whose bytes' fragments are of
well-formed pointers is an integer too. A pick reads integer bytes; a
read that is not a pick, where the source's was one, read an
indeterminate byte, which it would have picked. -/
theorem loadV_int_again {m m₁ m₁' : Mem} {n : Nat} {s : Bool} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    {a : Int} {v' : Val} (hL : m.LoadV (.int n s) al q b off m₁ (.int a))
    (hL' : m.LoadV (.int n s) al q b off m₁' v')
    (hwf : ∀ blk, m.blocks b = some blk → ∀ p j, (.frag p j : AByte) ∈ Mem.getBytes blk off (Chunk.int n s).size →
      ∃ t, PtrTgt ta (m.commit q true) p t) :
    ∃ a', v' = .int a' := by
  rcases Mem.loadV_cases hL' with ⟨h', hnp⟩ | ⟨s', m₀, blk, x, -, -, -, -, -, -, rfl⟩ |
      ⟨m₂, v₂, xs, m₀, hw, -, hx, hp, hl⟩
  · -- Not a pick: an integer, or indeterminate where the source picked.
    rcases load_int_cases h' with hi | ⟨h1, hind⟩
    · exact hi
    rcases Mem.loadV_cases hL with ⟨h, -⟩ | ⟨s₁, m₀, blk, x, hc, -, hb, hr, hu, -, -⟩ |
        ⟨m₂, v₂, xs, m₀, hw, -, hx, hp, -⟩
    · exact load_int_again h h' hwf
    · cases hc
      obtain ⟨blk', hb', h⟩ := hnp.1 s rfl (h1 rfl)
      rw [hb] at hb'; cases hb'
      rcases h with h | h
      · rw [hr] at h; cases h
      · exact absurd hu h
    · cases hp with
      | mk hb hal hr hu =>
        obtain ⟨i, hi, hiu⟩ := hu
        obtain ⟨blk', hb', h⟩ := hnp.2 hw hind
        rw [hb] at hb'; cases hb'
        rcases h with h | h
        · rw [hr] at h; cases h
        · exact absurd hiu (h i (by rw [← hx]; exact hi))
  · exact ⟨_, rfl⟩
  · -- A wide pick: the bytes read are defined.
    cases hp with
    | @mk blk hb hal hr hu =>
      have hlen : (Mem.getBytes blk off xs.length).length = xs.length := by simp [Mem.getBytes]
      have hget : Mem.getBytes (Mem.setBytes blk off (Mem.fillUndef (Mem.getBytes blk off xs.length) xs)) off
          (Chunk.int n s).size = Mem.fillUndef (Mem.getBytes blk off xs.length) xs :=
        getBytes_setBytes_same _ _ (by rw [Mem.fillUndef_length hlen.symm, hlen, hx])
      have hext : MemExt ta ta (m.commit q true)
          ((m.update b (Mem.setBytes blk off (Mem.fillUndef (Mem.getBytes blk off xs.length) xs))).commit q true) :=
        ⟨fun _ _ => rfl, fun b' blk' h => by
          rw [commit_blocks'] at h ⊢
          by_cases hbb : b' = b
          · subst hbb; rw [hb] at h; cases h; exact ⟨_, Mem.update_self _ _ _, rfl, id⟩
          · exact ⟨blk', by rw [Mem.update_ne _ _ hbb]; exact h, rfl, id⟩⟩
      refine load_int_of_defined (ta := ta) hl (Mem.update_self _ _ _) ?_ ?_
      · rw [hget]; exact fun x hx hu => undef_not_mem_fillUndef (by rw [hlen]; exact Nat.le_refl _) (hu ▸ hx)
      · rw [hget]
        intro p j hpj
        rcases mem_fillUndef hpj with h | ⟨y, h⟩
        · obtain ⟨t, ht⟩ := hwf blk hb p j (by rw [← hx]; exact h)
          exact ⟨t, hext.ptrTgt ht⟩
        · cases h

/-- **An integer read, again, of a flagged load** (`IR.LoadAt`, of any
kind, at an integer chunk). -/
theorem loadAt_int_again {k : LoadKind} {m m₁ m₁' : Mem} {n : Nat} {s : Bool} {al : Nat} {q : Ptr} {b : BlockId}
    {off : Nat} {a : Int} {v' : Val} (hL : LoadAt k m (.int n s) al q b off m₁ (.int a))
    (hL' : LoadAt k m (.int n s) al q b off m₁' v')
    (hwf : ∀ blk, m.blocks b = some blk → ∀ p j, (.frag p j : AByte) ∈ Mem.getBytes blk off (Chunk.int n s).size →
      ∃ t, PtrTgt ta (m.commit q true) p t) :
    ∃ a', v' = .int a' := by
  cases k
  case plain => exact load_int_again hL hL' hwf
  case char => exact loadV_int_again hL hL' hwf
  case entry => exact loadV_int_again hL hL' hwf
  case fnPtr => exact load_int_again hL hL' hwf

/-- A `LoadV` at a chunk other than a character's reads what some
`Load` at the chunk reads (its own, or the one after a wide pick). -/
theorem loadV_val_of_load {P : Val → Prop} {m m' : Mem} {c : Chunk} {al : Nat} {q : Ptr} {b : BlockId} {off : Nat}
    {v : Val} (hc : ∀ s, c ≠ .int 1 s)
    (hP : ∀ {m₀ m₀' : Mem} {v₀ : Val}, m₀.Load c al q b off m₀' v₀ → P v₀) (h : m.LoadV c al q b off m' v) : P v := by
  rcases Mem.loadV_cases h with ⟨h, -⟩ | ⟨s, m₀, blk, x, e, -⟩ | ⟨m₁, v₁, xs, m₀, hw, hl₁, hx, hp, hl⟩
  · exact hP h
  · exact absurd e (hc s)
  · exact hP hl

end VerifiedCC.Bridge
