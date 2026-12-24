/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# `RedUB.vaArgBad` adds no undefined behaviour for an ordinary list

`RedUB.vaArgBad` makes `va_arg(ap, T)` undefined when, at some placement
of the addresses its reads reveal (`Mem.RevealMore m m₁`), the reads
(`VaArgRead X m₁ p ty Ck`) give values for which the matching rule's
checks `Ck` fail. This file shows that for an ordinary list this adds no
undefined behaviour: when `va_arg` has a step at `m` (`Red.vaArgReg`,
`vaArgOvf`, `vaArgSse`, `vaArgSseOvf`), `Ck` holds at every placement
(`vaArgBad_ck`), so `RedUB.vaArgBad`'s premises at `m` rule the step
out (`vaArgBad_harmless`).

An ordinary list (`OrdList`) has integer bytes for `gp_offset` and
`fp_offset`, a whole block pointer for `overflow_arg_area` and a whole
pointer for `reg_save_area`. A compiled unit's `va_start` writes them so;
its `va_arg` keeps them so while the overflow cursor stays within its
block or one past its end (`VaOvfNext.inBlock`; beyond, the cursor is an
address only, `VaOvfNext.past`); and `va_copy` and a byte copy keep
whatever they copy, an ordinary list or not. The argument slot read must hold no
fragment of a pointer to a block without an address in `m` when the
slot's record (`Mem.vaSlots`) has an integer type (`SlotOK`): that is the
only case where the checks depend on the value read (`VaArgOK`'s
corresponding-unsigned case). Every area a call lays out meets it: an
integer argument is integer bytes, and a pointer argument has a pointer
type in its record.

The proof: `RevealMore` only gives addresses to blocks that had none,
each a multiple of the block's alignment (`Keep`). Decoding integer
bytes and whole pointers exposes nothing and gives the same values at
`m` and at `m₁`; resolution, `PtrAdd` on block pointers, `VaCursor`,
block owners (`VaEnvArea`), `Mem.vaSlots`, the overflow offset
(`vaOvfOff`, by the alignment) and `VaShape` agree; and a slot of
addressed fragments decodes to the same integer.

Only lists with whole-pointer members (case (i)) are covered. A list whose
pointer members are integer bytes, as the environment writes them, is
decoded through `Mem.IntToPtr`, and `IntToPtr.two` may pick different
pairs of candidates (a zero-size candidate at the address, or blocks that
overlap). That case (ii) is a known imprecision (ledger 214 C;
docs/C-SEMANTICS.md, *Known imprecisions*, `ki-va-env-list`), kept out of
the compiled programs by `slice.va-arg-list`, `slice.abi` and
`CallInTarget`.
-/

namespace VerifiedCC.C.VaArgBadHarmless

open LeanCFrontend LeanCFrontend.Ast

/-! ### Memories that differ only in revealed addresses and exposure -/

/-- A block with its address and exposure cleared. -/
def strip (blk : Block) : Block := { blk with addr := none, exposed := false }

theorem strip_align {blk blk' : Block} (hs : strip blk' = strip blk) : blk'.align = blk.align := by
  have := congrArg Block.align hs; exact this
theorem strip_alive {blk blk' : Block} (hs : strip blk' = strip blk) : blk'.alive = blk.alive := by
  have := congrArg Block.alive hs; exact this
theorem strip_size {blk blk' : Block} (hs : strip blk' = strip blk) : blk'.size = blk.size := by
  have := congrArg Block.size hs; exact this
theorem strip_contents {blk blk' : Block} (hs : strip blk' = strip blk) : blk'.contents = blk.contents := by
  have := congrArg Block.contents hs; exact this
theorem strip_owner {blk blk' : Block} (hs : strip blk' = strip blk) : blk'.owner = blk.owner := by
  have := congrArg Block.owner hs; exact this

/-- `m'` is `m` with more addresses revealed (each a multiple of its
block's alignment) and more blocks exposed: `Mem.RevealMore`,
`Mem.ExposeFrags` and the like. -/
structure Keep (m m' : Mem) : Prop where
  blocks : ∀ b, (m'.blocks b).map strip = (m.blocks b).map strip
  addr : ∀ b blk blk', m.blocks b = some blk → m'.blocks b = some blk' →
    (∀ a, blk.addr = some a → blk'.addr = some a) ∧
      (∀ a, blk'.addr = some a → blk.addr = none → a % blk.align = 0)
  choice : m'.ambChoice = m.ambChoice
  rep : m'.ambRep = m.ambRep
  slots : m'.vaSlots = m.vaSlots

variable {m m' m'' M : Mem}

theorem Keep.get (h : Keep m m') {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ strip blk' = strip blk := by
  have := h.blocks b
  rw [hb] at this
  cases h' : m'.blocks b with
  | none => rw [h'] at this; cases this
  | some blk' => rw [h'] at this; exact ⟨blk', rfl, Option.some.inj this⟩

theorem Keep.getNone (h : Keep m m') {b : BlockId} (hb : m.blocks b = none) : m'.blocks b = none := by
  have := h.blocks b
  rw [hb] at this
  cases h' : m'.blocks b with
  | none => rfl
  | some _ => rw [h'] at this; cases this

theorem Keep.get' (h : Keep m m') {b : BlockId} {blk' : Block} (hb : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ strip blk' = strip blk := by
  cases h₀ : m.blocks b with
  | none => rw [h.getNone h₀] at hb; cases hb
  | some blk =>
    obtain ⟨blk'', hb'', hs⟩ := h.get h₀
    rw [hb] at hb''; cases hb''
    exact ⟨blk, rfl, hs⟩

theorem Keep.refl (m : Mem) : Keep m m :=
  ⟨fun _ => rfl, fun _ _ _ h h' => by
    rw [h] at h'; cases h'
    exact ⟨fun _ h => h, fun _ h h' => by rw [h] at h'; cases h'⟩, rfl, rfl, rfl⟩

theorem Keep.trans (h₁ : Keep m m') (h₂ : Keep m' m'') : Keep m m'' := by
  refine ⟨fun b => (h₂.blocks b).trans (h₁.blocks b), fun b blk blk'' hb hb'' => ?_,
    h₂.choice.trans h₁.choice, h₂.rep.trans h₁.rep, h₂.slots.trans h₁.slots⟩
  obtain ⟨blk', hb', hs⟩ := h₁.get hb
  have e₁ := h₁.addr b blk blk' hb hb'
  have e₂ := h₂.addr b blk' blk'' hb' hb''
  have hal : blk'.align = blk.align := strip_align hs
  refine ⟨fun a ha => e₂.1 a (e₁.1 a ha), fun a ha hn => ?_⟩
  cases ha' : blk'.addr with
  | none => rw [← hal]; exact e₂.2 a ha ha'
  | some a' =>
    have := e₂.1 a' ha'
    rw [ha] at this; cases this
    exact e₁.2 a ha' hn

theorem keep_update {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (hs : strip blk' = strip blk) (h₁ : ∀ a, blk.addr = some a → blk'.addr = some a)
    (h₂ : ∀ a, blk'.addr = some a → blk.addr = none → a % blk.align = 0) : Keep m (m.update b blk') := by
  refine ⟨fun b' => ?_, fun b' x x' hx hx' => ?_, rfl, rfl, rfl⟩
  · simp only [Mem.update]
    split
    · subst b'; rw [hb]; simp only [Option.map_some, hs]
    · rfl
  · simp only [Mem.update] at hx'
    split at hx'
    · subst b'; rw [hb] at hx; cases hx; cases hx'; exact ⟨h₁, h₂⟩
    · rw [hx] at hx'; cases hx'
      exact ⟨fun _ h => h, fun _ h h' => by rw [h] at h'; cases h'⟩

theorem reveal_keep {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) : Keep m m' := by
  cases h with
  | known => exact Keep.refl _
  | fresh hb _ hn hv =>
    exact keep_update hb rfl (fun x hx => by rw [hn] at hx; cases hx)
      (fun x hx _ => by simp only [Option.some.injEq] at hx; subst hx; exact hv.1)

theorem revealDead_keep {q : Ptr} (h : Mem.RevealDead m q m') : Keep m m' := by
  cases h with
  | known => exact Keep.refl _
  | fresh hb _ hn hd =>
    exact keep_update hb rfl (fun x hx => by rw [hn] at hx; cases hx)
      (fun x hx _ => by simp only [Option.some.injEq] at hx; subst hx; exact hd.1)
  | none => exact Keep.refl _
  | other => exact Keep.refl _

theorem expose_keep {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) : Keep m m' := by
  cases h with
  | mk hr hb =>
    exact (reveal_keep hr).trans (keep_update hb rfl (fun _ h => h)
      (fun _ h h' => by simp only at h; rw [h] at h'; cases h'))

theorem ptrToInt_keep {q : Ptr} {v : BitVec 64} (h : Mem.PtrToInt m q m' v) : Keep m m' := by
  cases h with
  | blk _ _ he => exact expose_keep he
  | addr => exact Keep.refl _
  | amb he => exact expose_keep he

theorem exposeFrags_keep {bs : List AByte} (h : Mem.ExposeFrags m bs m') : Keep m m' := by
  induction h with
  | nil => exact Keep.refl _
  | fragLive _ hp _ ih => exact (ptrToInt_keep hp).trans ih
  | fragDead _ hd _ ih => exact (revealDead_keep hd).trans ih
  | other _ _ ih => exact ih

theorem revealMore_keep (h : Mem.RevealMore m m') : Keep m m' := by
  induction h with
  | refl => exact Keep.refl _
  | step hr _ ih => exact (reveal_keep hr).trans ih
  | dead hd _ ih => exact (revealDead_keep hd).trans ih

/-! ### What `Keep` preserves -/

theorem Keep.aliveB (h : Keep m m') : m'.aliveB = m.aliveB := by
  funext b
  unfold Mem.aliveB
  cases hb : m.blocks b with
  | none => rw [h.getNone hb]
  | some blk =>
    obtain ⟨blk', hb', hs⟩ := h.get hb
    rw [hb']; exact strip_alive hs

theorem Keep.blockSize (h : Keep m m') : m'.blockSize = m.blockSize := by
  funext b
  unfold Mem.blockSize
  cases hb : m.blocks b with
  | none => rw [h.getNone hb]
  | some blk =>
    obtain ⟨blk', hb', hs⟩ := h.get hb
    rw [hb']; exact strip_size hs

theorem Keep.choiceOf (h : Keep m m') : m'.choiceOf = m.choiceOf := by
  funext i; unfold Mem.choiceOf; rw [h.choice, h.rep]

theorem Keep.norm (h : Keep m m') (p : Ptr) : m'.norm p = m.norm p := by
  cases p with
  | amb b₁ b₂ i s => simp only [Mem.norm, h.choiceOf, h.aliveB, h.blockSize]
  | _ => rfl

/-- The choices `Mem.commit` records, from the choices and
representatives it starts from. -/
def commitChoice (c : Nat → Option Bool) (r : Nat → Nat) (p : Ptr) (s : Bool) : Nat → Option Bool :=
  match p with
  | .amb _ _ i _ => if c (r i) = none then fun j => if j = r i then some s else c j else c
  | _ => c

theorem commit_fields (m : Mem) (p : Ptr) (s : Bool) :
    (m.commit p s).blocks = m.blocks ∧ (m.commit p s).vaSlots = m.vaSlots ∧
      (m.commit p s).ambRep = m.ambRep ∧ (m.commit p s).ambChoice = commitChoice m.ambChoice m.ambRep p s := by
  cases p with
  | amb b₁ b₂ i s' =>
    simp only [Mem.commit, commitChoice, Mem.choiceOf]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_cases hc : m.ambChoice (m.ambRep i) = none <;> simp [hc]
  | _ => exact ⟨rfl, rfl, rfl, rfl⟩

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks :=
  (commit_fields m p s).1

theorem commitAdd_blocks (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).blocks = m.blocks := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_blocks _ _ _

theorem commit_slots (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).vaSlots = m.vaSlots :=
  (commit_fields m p s).2.1

theorem commitAdd_slots (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).vaSlots = m.vaSlots := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_slots _ _ _

theorem Keep.commit (h : Keep m M) (p : Ptr) (s : Bool) : Keep (m.commit p s) (M.commit p s) := by
  obtain ⟨b₁, s₁, r₁, c₁⟩ := commit_fields m p s
  obtain ⟨b₂, s₂, r₂, c₂⟩ := commit_fields M p s
  refine ⟨fun b => ?_, fun b blk blk' hb hb' => ?_, ?_, ?_, ?_⟩
  · rw [b₁, b₂]; exact h.blocks b
  · rw [b₁] at hb; rw [b₂] at hb'; exact h.addr b blk blk' hb hb'
  · rw [c₁, c₂, h.choice, h.rep]
  · rw [r₁, r₂, h.rep]
  · rw [s₁, s₂, h.slots]

theorem Keep.commitAdd (h : Keep m M) (p : Ptr) (k : Int) : Keep (m.commitAdd p k) (M.commitAdd p k) := by
  unfold Mem.commitAdd; split
  · exact h
  · exact h.commit _ _

theorem getBytes_strip {blk blk' : Block} (hs : strip blk' = strip blk) (o n : Nat) :
    Mem.getBytes blk' o n = Mem.getBytes blk o n := by
  have : blk'.contents = blk.contents := strip_contents hs
  simp only [Mem.getBytes, this]

theorem mem_getBytes {blk : Block} {o n : Nat} {x : AByte} :
    x ∈ Mem.getBytes blk o n ↔ ∃ i < n, blk.contents (o + i) = x := by
  simp [Mem.getBytes]

/-! ### Fragments of addressed blocks -/

/-- Block `b`, if it exists, has an address. -/
def BlkAddr (m : Mem) (b : BlockId) : Prop := ∀ blk, m.blocks b = some blk → blk.addr.isSome

/-- Every block the pointer `r` names, if it exists, has an address: a
fragment of `r` read as an integer byte then has the same value at every
placement. -/
def FragAddressed (m : Mem) : Ptr → Prop
  | .blk b _ _ => BlkAddr m b
  | .amb b₁ b₂ _ _ => BlkAddr m b₁ ∧ BlkAddr m b₂
  | .addr _ => True

theorem fragAddressed_of_blocks {r : Ptr} (hb : m'.blocks = m.blocks) (h : FragAddressed m r) :
    FragAddressed m' r := by
  cases r <;> simp only [FragAddressed, BlkAddr, hb] at h ⊢ <;> exact h

theorem norm_addressed {p : Ptr} (h : FragAddressed m p) : FragAddressed m (m.norm p) := by
  cases p with
  | amb b₁ b₂ i s =>
    obtain ⟨h₁, h₂⟩ := h
    simp only [Mem.norm]
    split
    · exact h₁
    · exact h₂
    · split
      · split
        · exact ⟨h₁, h₂⟩
        · exact h₂
      · exact h₁
  | _ => exact h

theorem fragAddr_keep (h : Keep m m') {r : Ptr} (hr : FragAddressed m r) : m'.fragAddr r = m.fragAddr r := by
  cases r with
  | blk b off s =>
    simp only [Mem.fragAddr]
    cases hb : m.blocks b with
    | none => rw [h.getNone hb]
    | some blk =>
      obtain ⟨blk', hb', _⟩ := h.get hb
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hr blk hb)
      have ha' := (h.addr b blk blk' hb hb').1 a ha
      simp only [hb', ha, ha']
  | addr a => rfl
  | amb b₁ b₂ i s =>
    simp only [Mem.fragAddr, Mem.ptrAddr]
    cases hb : m.blocks b₂ with
    | none => rw [h.getNone hb]
    | some blk =>
      obtain ⟨blk', hb', hs⟩ := h.get hb
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hr.2 blk hb)
      have ha' := (h.addr b₂ blk blk' hb hb').1 a ha
      simp only [hb', ha, ha', strip_alive hs]

theorem intByte_keep (h : Keep m m') {x : AByte} (hx : ∀ r i, x = .frag r i → FragAddressed m r) :
    m'.intByte x = m.intByte x := by
  cases x with
  | frag r i =>
    simp only [Mem.intByte]
    rw [h.norm, fragAddr_keep h (norm_addressed (hx r i rfl))]
  | _ => rfl

theorem mapM_congr' {α β : Type} {f g : α → Option β} :
    ∀ {bs : List α}, (∀ x ∈ bs, f x = g x) → bs.mapM f = bs.mapM g
  | [], _ => rfl
  | x :: bs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self,
      mapM_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-! ### The reads agree -/

theorem resolve_det {a A : Mem} {p : Ptr} {n n' al al' : Nat} {b b' : BlockId} {off off' : Nat}
    (h : Mem.Resolve a p n al b off) (h' : Mem.Resolve A p n' al' b' off') : b' = b ∧ off' = off := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem exposeFrags_allInt {a a' : Mem} {bs : List AByte} (hall : ∀ x ∈ bs, ∃ y, x = .int y)
    (he : Mem.ExposeFrags a bs a') : a' = a := by
  induction he with
  | nil => rfl
  | fragLive _ _ _ _ => exact absurd (hall _ List.mem_cons_self) (by rintro ⟨_, h⟩; cases h)
  | fragDead _ _ _ _ => exact absurd (hall _ List.mem_cons_self) (by rintro ⟨_, h⟩; cases h)
  | other _ _ ih => exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Integer bytes decode as an integer without changing the memory, to
the value of their bytes, whatever the memory. -/
theorem decode_allInt {a a' : Mem} {n : Nat} {s : Bool} {bs : List AByte} {v : Val}
    (hall : ∀ x ∈ bs, ∃ y, x = .int y) (h : Mem.Decode a (.int n s) bs a' v) :
    a' = a ∧ ∃ ints, (∀ M : Mem, M.intBytes bs = some ints) ∧ v = .int (intOfBytes s ints) := by
  have he : ∀ {a a' : Mem}, Mem.ExposeFrags a bs a' → a' = a := fun h => exposeFrags_allInt hall h
  have hi : ∀ M M' : Mem, M.intBytes bs = M'.intBytes bs := fun M M' =>
    mapM_congr' fun x hx => by obtain ⟨y, rfl⟩ := hall x hx; rfl
  cases h with
  | int hE hI => exact ⟨he hE, _, fun M => (hi M _).trans hI, rfl⟩
  | indet _ _ hE hI =>
    exfalso
    have : ∃ ints, a'.intBytes bs = some ints := by
      have hsome : ∀ x ∈ bs, (a'.intByte x).isSome := fun x hx => by obtain ⟨y, rfl⟩ := hall x hx; rfl
      clear hI hE he hi hall
      induction bs with
      | nil => exact ⟨[], rfl⟩
      | cons x bs ih =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hsome x List.mem_cons_self)
        obtain ⟨ys, hys⟩ := ih (fun z hz => hsome z (List.mem_cons_of_mem _ hz))
        exact ⟨y :: ys, by simp only [Mem.intBytes] at hys ⊢; rw [List.mapM_cons, hy, hys]; rfl⟩
    obtain ⟨_, h⟩ := this
    rw [hI] at h; cases h

/-- A whole pointer decodes as itself, without changing the memory. -/
theorem vaPtrField_whole {a a' : Mem} {bs : List AByte} {q r : Ptr} (hw : Mem.wholePtr bs = some q)
    (h : VaPtrField a bs a' r) : a' = a ∧ r = q := by
  cases h with
  | dec hd =>
    cases hd with
    | ptrWhole hw' => rw [hw] at hw'; cases hw'; exact ⟨rfl, rfl⟩
    | ptrInts hn => rw [hw] at hn; cases hn
  | none hn => exact absurd (Mem.Decode.ptrWhole hw) (hn a q)

/-- The bytes of an ordinary `va_list` structure at offset `off` of
`blk`: `gp_offset` and `fp_offset` are integer bytes, `overflow_arg_area`
a whole pointer into a block and `reg_save_area` a whole pointer, as
`va_start` (`vaListBytes`) writes them, as `va_arg` (`ptrFrags`,
`bytesOfInt`) keeps them while its overflow cursor is a block pointer
(`VaOvfNext.inBlock`), and as `va_copy` and a byte copy keep them when
they copy an ordinary list. -/
def OrdList (blk : Block) (off : Nat) : Prop :=
  (∀ x ∈ Mem.getBytes blk off 8, ∃ y, x = AByte.int y) ∧
    (∃ b o s, Mem.wholePtr (Mem.getBytes blk (off + 8) 8) = some (.blk b o s)) ∧
    (Mem.wholePtr (Mem.getBytes blk (off + 16) 8)).isSome

theorem ordList_lo {blk : Block} {off : Nat} (h : OrdList blk off) :
    ∀ x ∈ Mem.getBytes blk off 4, ∃ y, x = AByte.int y := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := mem_getBytes.1 hx
  exact h.1 _ (mem_getBytes.2 ⟨i, by omega, rfl⟩)

theorem ordList_hi {blk : Block} {off : Nat} (h : OrdList blk off) :
    ∀ x ∈ Mem.getBytes blk (off + 4) 4, ∃ y, x = AByte.int y := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := mem_getBytes.1 hx
  exact h.1 _ (mem_getBytes.2 ⟨4 + i, by omega, by rw [Nat.add_assoc]⟩)

/-- The pointer fields of an ordinary list read alike. -/
theorem ptrFields_det {a A a₂ a₃ A₂ A₃ : Mem} {blk : Block} {off : Nat} (hL : OrdList blk off)
    {ovf reg ovf' reg' : Ptr}
    (h₁ : VaPtrField a (Mem.getBytes blk (off + 8) 8) a₂ ovf) (h₂ : VaPtrField a₂ (Mem.getBytes blk (off + 16) 8) a₃ reg)
    (h₁' : VaPtrField A (Mem.getBytes blk (off + 8) 8) A₂ ovf')
    (h₂' : VaPtrField A₂ (Mem.getBytes blk (off + 16) 8) A₃ reg') :
    a₃ = a ∧ A₃ = A ∧ ovf' = ovf ∧ reg' = reg ∧ ∃ b o s, ovf = .blk b o s := by
  obtain ⟨-, ⟨bo, oo, so, hw₁⟩, hw₂⟩ := hL
  obtain ⟨q₂, hq₂⟩ := Option.isSome_iff_exists.1 hw₂
  obtain ⟨rfl, rfl⟩ := vaPtrField_whole hw₁ h₁
  obtain ⟨rfl, rfl⟩ := vaPtrField_whole hq₂ h₂
  obtain ⟨rfl, rfl⟩ := vaPtrField_whole hw₁ h₁'
  obtain ⟨rfl, rfl⟩ := vaPtrField_whole hq₂ h₂'
  exact ⟨rfl, rfl, rfl, rfl, _, _, _, rfl⟩

theorem listGet_det {p : Ptr} (hK : Keep m M)
    (hL : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → OrdList blk off)
    {b b' : BlockId} {off off' gp gp' : Nat} {m₁ M₁ : Mem} {ovf reg ovf' reg' : Ptr}
    (h : VaListGet m p b off m₁ gp ovf reg) (h' : VaListGet M p b' off' M₁ gp' ovf' reg') :
    b' = b ∧ off' = off ∧ m₁ = m.commit p true ∧ M₁ = M.commit p true ∧ gp' = gp ∧ ovf' = ovf ∧ reg' = reg ∧
      ∃ bo oo so, ovf = .blk bo oo so := by
  cases h with
  | mk hr hb hd hf₁ hf₂ =>
  cases h' with
  | mk hr' hb' hd' hf₁' hf₂' =>
  rw [hK.norm] at hr'
  obtain ⟨rfl, rfl⟩ := resolve_det hr hr'
  have hO := hL _ _ _ hr hb
  obtain ⟨blk'', hb'', hs⟩ := hK.get hb
  rw [hb'] at hb''; cases hb''
  rw [getBytes_strip hs] at hd' hf₁' hf₂'
  obtain ⟨rfl, ints, hi, hv⟩ := decode_allInt (ordList_lo hO) hd
  obtain ⟨rfl, ints', hi', hv'⟩ := decode_allInt (ordList_lo hO) hd'
  have : ints' = ints := by have := (hi' m).symm.trans (hi m); exact Option.some.inj this
  subst this
  obtain ⟨rfl, rfl, rfl, rfl, hovf⟩ := ptrFields_det hO hf₁ hf₂ hf₁' hf₂'
  cases hv; cases hv'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hovf⟩

theorem listGetFp_det {p : Ptr} (hK : Keep m M)
    (hL : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → OrdList blk off)
    {b b' : BlockId} {off off' fo fo' : Nat} {m₁ M₁ : Mem} {ovf reg ovf' reg' : Ptr}
    (h : VaListGetFp m p b off m₁ fo ovf reg) (h' : VaListGetFp M p b' off' M₁ fo' ovf' reg') :
    b' = b ∧ off' = off ∧ m₁ = m.commit p true ∧ M₁ = M.commit p true ∧ fo' = fo ∧ ovf' = ovf ∧ reg' = reg ∧
      ∃ bo oo so, ovf = .blk bo oo so := by
  cases h with
  | mk hr hb hd hf₁ hf₂ =>
  cases h' with
  | mk hr' hb' hd' hf₁' hf₂' =>
  rw [hK.norm] at hr'
  obtain ⟨rfl, rfl⟩ := resolve_det hr hr'
  have hO := hL _ _ _ hr hb
  obtain ⟨blk'', hb'', hs⟩ := hK.get hb
  rw [hb'] at hb''; cases hb''
  rw [getBytes_strip hs] at hd' hf₁' hf₂'
  obtain ⟨rfl, ints, hi, hv⟩ := decode_allInt (ordList_hi hO) hd
  obtain ⟨rfl, ints', hi', hv'⟩ := decode_allInt (ordList_hi hO) hd'
  have : ints' = ints := by have := (hi' m).symm.trans (hi m); exact Option.some.inj this
  subst this
  obtain ⟨rfl, rfl, rfl, rfl, hovf⟩ := ptrFields_det hO hf₁ hf₂ hf₁' hf₂'
  cases hv; cases hv'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hovf⟩

theorem ptrAdd_det (hK : Keep m M) {p q q' : Ptr} {k : Int} (h : m.PtrAdd p k q) (h' : M.PtrAdd p k q') :
    q' = q := by
  cases h with
  | blk => cases h' with | blk => rfl
  | ambZero => cases h' with
    | ambZero => rfl
    | ambUp _ _ hk => omega
    | ambDown _ _ hk => omega
  | ambUp _ _ hk => cases h' with
    | ambZero => omega
    | ambUp => rfl
    | ambDown _ _ hk' => omega
  | ambDown hb _ hk => cases h' with
    | ambZero => omega
    | ambUp _ _ hk' => omega
    | ambDown hb' =>
      have e := hK.get hb
      rw [hb'] at e
      obtain ⟨_, hh, hs⟩ := e
      cases hh
      rw [strip_size hs]

theorem revealPtr_keep {q : Ptr} (h : Mem.RevealPtr m q m') : Keep m m' := by
  cases h with
  | blk hr => exact reveal_keep hr
  | addr => exact Keep.refl _
  | amb hr => exact reveal_keep hr

theorem revealFrags_slots {bs : List AByte} (h : Mem.RevealFrags m bs m') : m'.vaSlots = m.vaSlots := by
  induction h with
  | nil => rfl
  | fragLive _ hp _ ih => rw [ih, (revealPtr_keep hp).slots]
  | fragDead _ hd _ ih => rw [ih, (revealDead_keep hd).slots]
  | other _ _ ih => exact ih

theorem decode_slots {a a' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Mem.Decode a c bs a' v) :
    a'.vaSlots = a.vaSlots := by
  have hR : ∀ {a a' : Mem}, Mem.RevealFrags a bs a' → a'.vaSlots = a.vaSlots := fun h => revealFrags_slots h
  cases h with
  | ptrWhole => rfl
  | ptrInts _ hr => have := revealFrags_slots hr; exact this
  | int he => exact (exposeFrags_keep he).slots
  | bool he => exact (exposeFrags_keep he).slots
  | flt he => exact (exposeFrags_keep he).slots
  | cplx he => exact (exposeFrags_keep he).slots
  | indet _ _ he => exact (exposeFrags_keep he).slots
  | ptrIndet _ hr => exact hR hr
  | fnWhole => rfl
  | fnInts _ hr => exact hR hr
  | fnIndet _ hr => exact hR hr

/-- Bytes whose fragments are all of addressed blocks decode as an
integer to the same value at any two memories that `Keep` relates. -/
theorem decode_int_det {a A a' A' : Mem} {n : Nat} {s : Bool} {bs : List AByte} {v v' : Val}
    (hK : Keep a A) (hf : ∀ r i, AByte.frag r i ∈ bs → FragAddressed a r)
    (h : Mem.Decode a (.int n s) bs a' v) (h' : Mem.Decode A (.int n s) bs A' v') : v' = v := by
  have agree : ∀ {a₁ A₁ : Mem}, Mem.ExposeFrags a bs a₁ → Mem.ExposeFrags A bs A₁ →
      ∀ x ∈ bs, A₁.intByte x = a₁.intByte x := by
    intro a₁ A₁ he he' x hx
    have hx' : ∀ r i, x = .frag r i → FragAddressed a r := fun r i e => hf r i (e ▸ hx)
    rw [intByte_keep (hK.trans (exposeFrags_keep he')) hx', intByte_keep (exposeFrags_keep he) hx']
  have bytes : ∀ {a₁ A₁ : Mem}, Mem.ExposeFrags a bs a₁ → Mem.ExposeFrags A bs A₁ →
      A₁.intBytes bs = a₁.intBytes bs := fun he he' => mapM_congr' (agree he he')
  cases h with
  | int he hi =>
    cases h' with
    | int he' hi' => rw [bytes he he', hi] at hi'; cases hi'; rfl
    | indet _ _ he' hi' => rw [bytes he he', hi] at hi'; cases hi'
  | indet _ _ he hi =>
    cases h' with
    | int he' hi' => rw [bytes he he', hi] at hi'; cases hi'
    | indet _ _ he' hi' =>
      have : bs.map A'.intAByte = bs.map a'.intAByte :=
        List.map_congr_left fun x hx => by simp only [Mem.intAByte]; rw [agree he he' x hx]
      rw [this]

/-- Two loads through one pointer at memories that `Keep` relates read
the same slot, leave `Mem.vaSlots` alone, and, for an integer chunk and
a slot whose fragments are of addressed blocks, give the same value. -/
theorem load_det {a A a₂ A₂ : Mem} {c : Chunk} {al al' : Nat} {q : Ptr} {bq bq' : BlockId} {oq oq' : Nat}
    {v v' : Val} (hK : Keep a A) (h : Mem.Load a c al q bq oq a₂ v) (h' : Mem.Load A c al' q bq' oq' A₂ v') :
    bq' = bq ∧ oq' = oq ∧ a₂.vaSlots = a.vaSlots ∧ A₂.vaSlots = A.vaSlots ∧
      ((∃ n s, c = .int n s) → (∀ blk, a.blocks bq = some blk →
        ∀ r i, AByte.frag r i ∈ Mem.getBytes blk oq c.size → FragAddressed a r) → v' = v) := by
  cases h with
  | mk hr hb hd =>
  cases h' with
  | mk hr' hb' hd' =>
  rw [hK.norm] at hr'
  obtain ⟨rfl, rfl⟩ := resolve_det hr hr'
  obtain ⟨blk'', hb'', hs⟩ := hK.get hb
  rw [hb'] at hb''; cases hb''
  rw [getBytes_strip hs] at hd'
  refine ⟨rfl, rfl, (decode_slots hd).trans (commit_slots _ _ _), (decode_slots hd').trans (commit_slots _ _ _),
    fun ⟨n, s, hc⟩ hf => ?_⟩
  subst hc
  exact decode_int_det (hK.commit q true)
    (fun r i hri => fragAddressed_of_blocks (commit_blocks _ _ _) (hf _ hb r i hri)) hd hd'

/-! ### The checks agree -/

theorem vaCursor_keep (hK : Keep m M) {p : Ptr} {bo : BlockId} {oo : Nat} (h : VaCursor m p bo oo) :
    VaCursor M p bo oo := by
  cases h with
  | blk hn => exact .blk (by rw [hK.norm]; exact hn)
  | ambLo hn =>
    have := VaCursor.ambLo (m := M) (by rw [hK.norm]; exact hn)
    rwa [hK.blockSize] at this
  | ambHi hn => exact .ambHi (by rw [hK.norm]; exact hn)

theorem vaCursor_blk {b bo : BlockId} {o oo : Nat} {s : PtrSub} (h : VaCursor m (.blk b o s) bo oo) :
    bo = b ∧ oo = o := by
  cases h with
  | blk hn => simp only [Mem.norm, Ptr.blk.injEq] at hn; exact ⟨hn.1.symm, hn.2.1.symm⟩
  | ambLo hn => simp only [Mem.norm] at hn; cases hn
  | ambHi hn => simp only [Mem.norm] at hn; cases hn

theorem vaEnvArea_keep (hK : Keep m M) {b : BlockId} (h : VaEnvArea m b) : VaEnvArea M b := by
  obtain ⟨blk, hb, ho⟩ := h
  obtain ⟨blk', hb', hs⟩ := hK.get hb
  have : blk'.owner = blk.owner := strip_owner hs
  exact ⟨blk', hb', by rw [this]; exact ho⟩

theorem boundVal_keep (hK : Keep m M) : boundVal M = boundVal m := by
  funext b
  cases hb : m.blocks b with
  | none => simp only [boundVal, hb, hK.getNone hb]
  | some blk =>
    obtain ⟨blk', hb', hs⟩ := hK.get hb
    simp [boundVal, hb, hb', getBytes_strip hs]

theorem lenVal_keep (hK : Keep m M) (a : Act) : lenVal a M = lenVal a m := by
  funext l
  cases l <;> simp only [lenVal, boundVal_keep hK]

theorem vaShape_keep (hK : Keep m M) (a : Act) (T t : CType) (h : VaShape a m T t) : VaShape a M T t := by
  have hl := lenVal_keep hK a
  induction T, t using VaShape.induct with
  | case1 T q₁ w₁ l t q₂ w₂ l' ih =>
    simp only [VaShape] at h ⊢; rw [hl]; exact ⟨h.1, ih h.2⟩
  | case2 T q₁ w₁ t q₂ w₂ ih => simp only [VaShape] at h ⊢; exact ih h
  | case3 T s₁ a₁ t s₂ a₂ ih => simp only [VaShape] at h ⊢; exact ih h
  | case4 T q₁ w₁ p₁ v₁ r₁ t q₂ w₂ p₂ v₂ r₂ ih => simp only [VaShape] at h ⊢; exact ih h
  | case5 T t h1 h2 h3 h4 =>
    unfold VaShape
    split <;> first
      | trivial
      | (exfalso; first
          | exact h1 _ _ _ _ _ _ _ _ rfl rfl
          | exact h2 _ _ _ _ _ _ rfl rfl
          | exact h3 _ _ _ _ _ _ rfl rfl
          | exact h4 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl)

theorem vaOvfOff_keep {blo blo' : Block} {w oo : Nat} (_hs : strip blo' = strip blo)
    (ha : (∀ a, blo.addr = some a → blo'.addr = some a) ∧ (∀ a, blo'.addr = some a → blo.addr = none → a % blo.align = 0))
    (hw : w = 2 → 16 ∣ blo.align ∨ blo.addr.isSome) : vaOvfOff blo' w oo = vaOvfOff blo w oo := by
  unfold vaOvfOff
  split
  · rename_i hw2
    cases hA : blo.addr with
    | some a => rw [ha.1 a hA]
    | none =>
      cases hA' : blo'.addr with
      | none => rfl
      | some a =>
        have h16 : 16 ∣ blo.align := by
          rcases hw hw2 with h | h
          · exact h
          · rw [hA] at h; cases h
        have hm := ha.2 a hA' hA
        obtain ⟨j, rfl⟩ := Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero hm)
        dsimp only
        unfold roundUp16; omega
  · rfl

theorem corr_ne_bool {k k' : IntKind} (h : vaCorrUnsigned k = some k') : k ≠ .bool ∧ k' ≠ .bool := by
  cases k <;> simp only [vaCorrUnsigned, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    exact ⟨nofun, nofun⟩

theorem chunkOf_int {T : Target} {es : Array EnumInfo} {k : IntKind} {c : Chunk} (hk : k ≠ .bool) (h : chunkOf T es (.int k) = some c) :
    ∃ n s, c = .int n s := by
  cases k with
  | bool => exact absurd rfl hk
  | bits => simp [chunkOf] at h
  | _ => simp only [chunkOf, Option.some.injEq] at h; exact ⟨_, _, h.symm⟩

/-- `VaArgOK` reads the value only in its case of an integer type and
its corresponding unsigned type, a `_Bool` neither. -/
theorem vaArgOK_of {L : Linked} {u u' : Nat} {t T : CType} {v v' : Val} (h : VaArgOK L u t u' T v)
    (hv : ∀ k k', t = .int k → T = .int k' → k' ≠ .bool → v' = v) : VaArgOK L u t u' T v' := by
  rcases h with h | ⟨k, k', x, hkk, hc, rfl, h₁, h₂⟩ | h | h
  · exact .inl h
  · have hb := corr_ne_bool hc
    have : v' = .int x := by
      rcases hkk with ⟨ht, hT⟩ | ⟨ht, hT⟩
      · exact hv _ _ ht hT hb.2
      · exact hv _ _ ht hT hb.1
    exact .inr (.inl ⟨k, k', x, hkk, hc, this, h₁, h₂⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-! ### The theorem -/

theorem words_not_sse {T : Target} {t : CType} {w : Nat} (h : vaWords T t = some w) (h' : vaClass T t = some .sse) :
    False := by
  unfold vaClass at h'
  split at h'
  · simp [vaWords] at h
  · rw [h] at h'; simp at h'

/-- The slot check's value: the reads at `m` and at a placement read the
slot to the same value where the record's type and `T` are integer
types (not `_Bool`). -/
theorem hv_of {X : Ctx} {ty : QualType} {m a a₂ : Mem} {c : Chunk} {bq : BlockId} {oq : Nat} {v v' : Val}
    (hab : a.blocks = m.blocks) (has : a.vaSlots = m.vaSlots) (h₂ : a₂.vaSlots = a.vaSlots)
    (hval : (∃ n s, c = .int n s) → (∀ blk, a.blocks bq = some blk →
      ∀ r i, AByte.frag r i ∈ Mem.getBytes blk oq c.size → FragAddressed a r) → v' = v)
    (hs : ∀ blk u t g f bo oo k, m.blocks bq = some blk → m.vaSlots bq oq = some (u, t, g, f, bo, oo) →
      t = .int k → ∀ r i, AByte.frag r i ∈ Mem.getBytes blk oq c.size → FragAddressed m r)
    (hc : chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c) :
    ∀ u t g f bo oo, a₂.vaSlots bq oq = some (u, t, g, f, bo, oo) →
      ∀ k k', t = .int k → ty.ty = .int k' → k' ≠ .bool → v' = v := by
  intro u t g f bo oo hrec k k' hk hT hb
  rw [hT] at hc
  refine hval (chunkOf_int hb hc) fun blk hblk r i hr => ?_
  rw [hab] at hblk
  rw [h₂, has] at hrec
  exact fragAddressed_of_blocks hab (hs blk u t g f bo oo k hblk hrec hk r i hr)

theorem ck_cur {L : Linked} {un : Nat} {T : CType} {m₁ M₁ m₂ M₂ : Mem} {ovf : Ptr} {bq : BlockId} {oq : Nat}
    {v v' : Val} {u : Nat} {t : CType} {g f : Nat} {bo : BlockId} {oo : Nat}
    (hK : Keep m₁ M₁) (hsl : M₂.vaSlots = m₂.vaSlots)
    (hv : ∀ u t g f bo oo, m₂.vaSlots bq oq = some (u, t, g, f, bo, oo) →
      ∀ k k', t = .int k → T = .int k' → k' ≠ .bool → v' = v)
    (h : (VaCursor m₁ ovf bo oo ∧ m₂.vaSlots bq oq = some (u, t, g, f, bo, oo) ∧ VaArgOK L u t un T v) ∨
      VaEnvArea m₁ bq) :
    (VaCursor M₁ ovf bo oo ∧ M₂.vaSlots bq oq = some (u, t, g, f, bo, oo) ∧ VaArgOK L u t un T v') ∨
      VaEnvArea M₁ bq := by
  rcases h with ⟨hc, hs, ho⟩ | he
  · exact .inl ⟨vaCursor_keep hK hc, by rw [hsl]; exact hs,
      vaArgOK_of ho fun k k' hk hT hb => hv _ _ _ _ _ _ hs k k' hk hT hb⟩
  · exact .inr (vaEnvArea_keep hK he)

theorem shape_of {a : Act} {T : CType} {m M m₂ M₂ : Mem} {bq : BlockId} {oq : Nat} (hK : Keep m M)
    (hsl : M₂.vaSlots = m₂.vaSlots)
    (h : ∀ u' t' gp' fp' bo' oo', m₂.vaSlots bq oq = some (u', t', gp', fp', bo', oo') → VaShape a m T t') :
    ∀ u' t' gp' fp' bo' oo', M₂.vaSlots bq oq = some (u', t', gp', fp', bo', oo') → VaShape a M T t' :=
  fun u' t' gp' fp' bo' oo' hs => vaShape_keep hK a T t' (h u' t' gp' fp' bo' oo' (by rw [← hsl]; exact hs))

/-- The approved slot hypothesis, as the slot's record has it: a slot
whose record (`Mem.vaSlots`) has an integer type holds no fragment of a
pointer to a block without an address (`FragAddressed`). Implied by
"the slot holds no such fragment"; every area a call lays out meets it
(an integer argument is integer bytes; a pointer argument's record has
a pointer type), and so does every slot without a record. -/
def SlotOK (X : Ctx) (m : Mem) (p : Ptr) (ty : QualType) : Prop :=
  ∀ c bq oq m₂ blk u t g f bo oo k, VaArgLoad X m p ty c bq oq m₂ → m.blocks bq = some blk →
    m.vaSlots bq oq = some (u, t, g, f, bo, oo) → t = .int k →
    ∀ r i, AByte.frag r i ∈ Mem.getBytes blk oq c.size → FragAddressed m r

/-- **A `va_arg` step at `m` makes the checks hold at every placement**:
for an ordinary list (`OrdList`, case (i): its representation
conditions, as `va_start` writes it, `va_arg` keeps it within its
overflow block, and a copy of an ordinary list keeps it) and a slot as
`SlotOK` has it, the checks `Ck` of the reads `VaArgRead` at any
`Mem.RevealMore` placement of `m` hold. -/
theorem vaArgBad_ck {X : Ctx} {ap : Ast.Expr} {ty : QualType} {p : Ptr} {fp m r m' M} {Ck : Prop}
    (hlist : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → OrdList blk off)
    (hslot : SlotOK X m p ty)
    (hred : Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m r m') (hM : Mem.RevealMore m M)
    (hread : VaArgRead X M p ty Ck) : Ck := by
  have hK := revealMore_keep hM
  have hK1 := hK.commit p true
  cases hred with
  | vaArgReg h1 h2 h3 h4 h5 h6 h7 _ _ _ h11 =>
    have hl := VaArgLoad.reg h1 h2 h3 h4 h5 h6
    cases hread with
    | reg g1 g2 g3 g4 g5 g6 =>
      rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := listGet_det hK hlist h3 g3
      rw [hK1.norm] at g5
      obtain rfl := ptrAdd_det hK1 h5 g5
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hK1.commitAdd _ _) h6 g6
      have hsl := hS₂.trans ((hK1.commitAdd _ _).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commitAdd_blocks, commit_blocks]) (by rw [commitAdd_slots, commit_slots]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      refine ⟨?_, shape_of hK hsl h11⟩
      rcases h7 with ⟨hc, hs, ho⟩ | he
      · exact ⟨_, _, _, _, _, ck_cur hK1 hsl hv (.inl ⟨hc, hs, ho⟩)⟩
      · exact ⟨0, 0, 0, .void, 0, .inr (vaEnvArea_keep hK1 he)⟩
    | ovf g1 g2 g3 g4 =>
      rw [h1] at g1; cases g1
      obtain ⟨-, -, -, -, rfl, -⟩ := listGet_det hK hlist h3 g3
      omega
    | sse g1 => exact (words_not_sse h1 g1).elim
    | sseOvf g1 => exact (words_not_sse h1 g1).elim
  | vaArgOvf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ _ h14 =>
    have hl := VaArgLoad.ovf h1 h2 h3 h4 h5 h6 h7 h8 h9
    cases hread with
    | ovf g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
      rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ob, oo0, so, rfl⟩ := listGet_det hK hlist h3 g3
      obtain ⟨rfl, rfl⟩ := vaCursor_blk h5
      obtain ⟨rfl, rfl⟩ := vaCursor_blk g5
      have e := hK1.get h6
      rw [g6] at e
      obtain ⟨_, hh, hsb⟩ := e
      cases hh
      rw [vaOvfOff_keep hsb (hK1.addr _ _ _ h6 g6) h7] at g8
      subst h8 g8
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hK1.commit _ true) h9 g9
      have hsl := hS₂.trans ((hK1.commit _ true).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commit_blocks, commit_blocks]) (by rw [commit_slots, commit_slots]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      refine ⟨?_, shape_of hK hsl h14⟩
      rcases h10 with ⟨hs, ho⟩ | he
      · rw [hsl]
        exact .inl ⟨_, _, _, hs, vaArgOK_of ho fun k k' hk hT hb => hv _ _ _ _ _ _ hs k k' hk hT hb⟩
      · exact .inr (vaEnvArea_keep hK1 he)
    | reg g1 g2 g3 g4 =>
      rw [h1] at g1; cases g1
      obtain ⟨-, -, -, -, rfl, -⟩ := listGet_det hK hlist h3 g3
      omega
    | sse g1 => exact (words_not_sse h1 g1).elim
    | sseOvf g1 => exact (words_not_sse h1 g1).elim
  | vaArgSse h1 h2 h3 h4 h5 h6 h7 =>
    have hl := VaArgLoad.sse h1 h2 h3 h4 h5 h6
    cases hread with
    | sse g1 g2 g3 g4 g5 g6 =>
      rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := listGetFp_det hK hlist h3 g3
      rw [hK1.norm] at g5
      obtain rfl := ptrAdd_det hK1 h5 g5
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hK1.commitAdd _ _) h6 g6
      have hsl := hS₂.trans ((hK1.commitAdd _ _).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commitAdd_blocks, commit_blocks]) (by rw [commitAdd_slots, commit_slots]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      rcases h7 with ⟨hc, hs, ho⟩ | he
      · exact ⟨_, _, _, _, _, ck_cur hK1 hsl hv (.inl ⟨hc, hs, ho⟩)⟩
      · exact ⟨0, 0, 0, .void, 0, .inr (vaEnvArea_keep hK1 he)⟩
    | sseOvf g1 g2 g3 g4 =>
      obtain ⟨-, -, -, -, rfl, -⟩ := listGetFp_det hK hlist h3 g3
      omega
    | reg g1 => exact (words_not_sse g1 h1).elim
    | ovf g1 => exact (words_not_sse g1 h1).elim
  | vaArgSseOvf h1 h2 h3 h4 h5 h6 h7 =>
    have hl := VaArgLoad.sseOvf h1 h2 h3 h4 h5 h6
    cases hread with
    | sseOvf g1 g2 g3 g4 g5 g6 =>
      rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ob, oo0, so, rfl⟩ := listGetFp_det hK hlist h3 g3
      obtain ⟨rfl, rfl⟩ := vaCursor_blk h5
      obtain ⟨rfl, rfl⟩ := vaCursor_blk g5
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hK1.commit _ true) h6 g6
      have hsl := hS₂.trans ((hK1.commit _ true).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commit_blocks, commit_blocks]) (by rw [commit_slots, commit_slots]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      rcases h7 with ⟨hs, ho⟩ | he
      · rw [hsl]
        exact .inl ⟨_, _, _, hs, vaArgOK_of ho fun k k' hk hT hb => hv _ _ _ _ _ _ hs k k' hk hT hb⟩
      · exact .inr (vaEnvArea_keep hK1 he)
    | sse g1 g2 g3 g4 =>
      obtain ⟨-, -, -, -, rfl, -⟩ := listGetFp_det hK hlist h3 g3
      omega
    | reg g1 => exact (words_not_sse g1 h1).elim
    | ovf g1 => exact (words_not_sse g1 h1).elim
  | @pendLift _ _ _ i _ _ _ _ hk => rcases i with _ | _ <;> cases hk

/-- **`RedUB.vaArgBad` adds no undefined behaviour for an ordinary
list** (case (i): a list of `OrdList`'s representation, as `va_start`
writes it, `va_arg` keeps it within its overflow block, and a copy of an
ordinary list keeps it; the slot as `SlotOK` has it): when its
premises hold at `m` (some placement whose reads fail their checks), the
redex has no `Red` step at `m`. -/
theorem vaArgBad_harmless {X : Ctx} {ap : Ast.Expr} {ty : QualType} {p : Ptr} {fp m m₁} {Ck : Prop}
    (hlist : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → OrdList blk off)
    (hslot : SlotOK X m p ty) (hM : Mem.RevealMore m m₁) (hread : VaArgRead X m₁ p ty Ck) (hn : ¬ Ck) :
    ¬ ∃ r m', Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m r m' :=
  fun ⟨_, _, hred⟩ => hn (vaArgBad_ck hlist hslot hred hM hread)

end VerifiedCC.C.VaArgBadHarmless
