/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# `RedUB.vaArgBad` adds no undefined behaviour for an ordinary list or a list of integer bytes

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

That is case (i), lists with whole-pointer members. Case (ii) is the
subset of lists an environment wrote whose 24 bytes are all integer
bytes (`EnvList`; an environment may leave a member it does not use
unwritten, and such a list is not covered here). Its pointer members are
decoded through `Mem.IntToPtr`, and `IntToPtr.two` may pick different
pairs of candidates (a zero-size candidate at the address, beside the
blocks that end and start there). The theorem has the hypotheses of
case (i) on the slot (`SlotOK`), that the type's chunks have nonzero
size, and `EnvPlaced`: the memory has a consistent placement
(`Mem.Consistent`), no live block records a death, and every exposed
block has an address. Then the candidates are the same at every
placement; the register rules' checks accept any decoding of
`overflow_arg_area` (`VaArgRead`'s `ovf'`); and where two decodings are
ambiguous pointers whose accesses load, they load from the same block,
the upper block at the address (the lower one ends there). In a memory
without `EnvPlaced`, two live objects of nonzero size could share an
address, and the decodings of either pointer member could read different
slots. So `vaArgBad_harmless_env` holds under those hypotheses.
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

theorem words_not_sse {T : Target} {es : Array EnumInfo} {t : CType} {w : Nat} (h : vaWords T (vaTy es t) = some w)
    (h' : vaClass T t = some .sse) : False := by
  unfold vaClass at h'
  split at h'
  · simp [vaTy, vaWords] at h
  · cases hw : vaWords T t <;> simp [hw] at h'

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
      · rcases ck_cur hK1 hsl hv (.inl ⟨hc, hs, ho⟩) with ⟨hc', hs', ho'⟩ | he'
        · exact ⟨_, _, _, _, _, _, .inl ⟨g3, hc', hs', ho'⟩⟩
        · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr he'⟩
      · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr (vaEnvArea_keep hK1 he)⟩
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
      · rcases ck_cur hK1 hsl hv (.inl ⟨hc, hs, ho⟩) with ⟨hc', hs', ho'⟩ | he'
        · exact ⟨_, _, _, _, _, _, .inl ⟨g3, hc', hs', ho'⟩⟩
        · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr he'⟩
      · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr (vaEnvArea_keep hK1 he)⟩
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

/-! ### Case (ii): a list the environment wrote as integer bytes

This covers lists whose 24 bytes are all integer bytes (`EnvList`), a
subset of the lists an external variadic function can leave (it may
leave a member it does not use unwritten). Their pointer members are
integer bytes, which `Mem.IntToPtr` decodes. Its candidates are the
exposed live objects at the address. A placement (`Mem.RevealMore`)
gives addresses only to blocks without one, and those are not exposed
when every exposed block has an address (`ExposedAddr`), so the
candidates, and the decodings, are the same at `m` and at every
placement (`intToPtr_fwd`, `intToPtr_bwd`). Two decodings can still
pick different pairs of candidates (`IntToPtr.two`). The register
rules' checks accept any decoding of `overflow_arg_area` (`VaArgRead`'s
`ovf'`), and where two decodings differ, both ambiguous, an access
through either that loads is to its upper block, at the address, with
room for the access (a unique `.one` decoding is the same in both and
may point into a block), and in a memory with a consistent placement
(`Mem.Consistent`) in which no live block records a death, two live
objects with room at one address are one (`upper_eq`).
-/

/-- `M` is `m` with more addresses revealed (`Keep`), the same blocks
exposed and the same next ambiguity, as `Mem.RevealMore` gives. -/
structure KeepX (m M : Mem) : Prop where
  keep : Keep m M
  exposed : ∀ b blk blk', m.blocks b = some blk → M.blocks b = some blk' → blk'.exposed = blk.exposed
  next : M.ambNext = m.ambNext

theorem KeepX.refl (m : Mem) : KeepX m m :=
  ⟨Keep.refl m, fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl, rfl⟩

theorem KeepX.trans (h₁ : KeepX m m') (h₂ : KeepX m' m'') : KeepX m m'' := by
  refine ⟨h₁.keep.trans h₂.keep, fun b blk blk'' hb hb'' => ?_, h₂.next.trans h₁.next⟩
  obtain ⟨blk', hb', -⟩ := h₁.keep.get hb
  rw [h₂.exposed b blk' blk'' hb' hb'', h₁.exposed b blk blk' hb hb']

theorem keepX_update {b : BlockId} {blk : Block} {x : Option Nat} (hb : m.blocks b = some blk)
    (hk : Keep m (m.update b { blk with addr := x })) : KeepX m (m.update b { blk with addr := x }) := by
  refine ⟨hk, fun b' y y' hy hy' => ?_, rfl⟩
  simp only [Mem.update] at hy'
  split at hy'
  · subst b'; rw [hb] at hy; cases hy; cases hy'; rfl
  · rw [hy] at hy'; cases hy'; rfl

theorem revealMore_keepX (h : Mem.RevealMore m m') : KeepX m m' := by
  induction h with
  | refl => exact KeepX.refl _
  | step hr _ ih =>
    refine KeepX.trans ?_ ih
    have hk := reveal_keep hr
    cases hr with
    | known => exact KeepX.refl _
    | fresh hb => exact keepX_update hb hk
  | dead hd _ ih =>
    refine KeepX.trans ?_ ih
    have hk := revealDead_keep hd
    cases hd with
    | fresh hb => exact keepX_update hb hk
    | _ => exact KeepX.refl _

theorem commit_next (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).ambNext = m.ambNext := by
  cases p with
  | amb => simp only [Mem.commit]; split <;> rfl
  | _ => rfl

theorem KeepX.commit (h : KeepX m M) (p : Ptr) (s : Bool) : KeepX (m.commit p s) (M.commit p s) :=
  ⟨h.keep.commit p s, fun b blk blk' hb hb' =>
    h.exposed b blk blk' (by rwa [commit_blocks] at hb) (by rwa [commit_blocks] at hb'),
    by rw [commit_next, commit_next, h.next]⟩

theorem KeepX.bump (h : KeepX m M) : KeepX m.bumpAmb M.bumpAmb :=
  ⟨⟨h.keep.blocks, h.keep.addr, h.keep.choice, h.keep.rep, h.keep.slots⟩, h.exposed,
    by simp only [Mem.bumpAmb, h.next]⟩

/-- Every exposed block has an address (`Mem.Expose` reveals a block
before it exposes it). -/
def ExposedAddr (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.exposed = true → blk.addr.isSome = true

theorem exposedAddr_of_blocks (hb : m'.blocks = m.blocks) (h : ExposedAddr m) : ExposedAddr m' :=
  fun b blk hb' => h b blk (by rw [← hb]; exact hb')

/-- The facts about `m` that case (ii) uses: a consistent placement
(`Mem.Consistent`), live blocks that have not died, and exposed blocks
with addresses. These are explicit hypotheses of case (ii); nothing
here derives them from an execution (`Step` takes a memory as given). -/
structure EnvPlaced (m : Mem) : Prop where
  consistent : ∃ pl, Mem.Consistent m pl
  died : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.died = none
  exposed : ExposedAddr m

theorem strip_isObject {blk blk' : Block} (hs : strip blk' = strip blk) : blk'.isObject = blk.isObject := by
  have := congrArg Block.isObject hs; exact this

theorem cand_fwd (h : KeepX m M) {v : Nat} {b : BlockId} {blk : Block} {a : Nat} (hc : Mem.Cand m v b blk a) :
    ∃ blk', Mem.Cand M v b blk' a ∧ strip blk' = strip blk := by
  obtain ⟨hb, hal, hob, hex, ha, h1, h2⟩ := hc
  obtain ⟨blk', hb', hs⟩ := h.keep.get hb
  exact ⟨blk', ⟨hb', by rw [strip_alive hs]; exact hal, by rw [strip_isObject hs]; exact hob,
    by rw [h.exposed b blk blk' hb hb']; exact hex, (h.keep.addr b blk blk' hb hb').1 a ha, h1,
    by rw [strip_size hs]; exact h2⟩, hs⟩

theorem cand_bwd (h : KeepX m M) (he : ExposedAddr m) {v : Nat} {b : BlockId} {blk' : Block} {a : Nat}
    (hc : Mem.Cand M v b blk' a) : ∃ blk, Mem.Cand m v b blk a ∧ strip blk' = strip blk := by
  obtain ⟨hb', hal, hob, hex, ha, h1, h2⟩ := hc
  obtain ⟨blk, hb, hs⟩ := h.keep.get' hb'
  have hex' : blk.exposed = true := by rw [← h.exposed b blk blk' hb hb']; exact hex
  obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (he b blk hb hex')
  have e := (h.keep.addr b blk blk' hb hb').1 a₀ ha₀
  rw [ha] at e; cases e
  exact ⟨blk, ⟨hb, by rw [← strip_alive hs]; exact hal, by rw [← strip_isObject hs]; exact hob, hex', ha₀, h1,
    by rw [← strip_size hs]; exact h2⟩, hs⟩

theorem intToPtr_fwd (h : KeepX m M) (he : ExposedAddr m) {v : BitVec 64} {r : Ptr} (hi : Mem.IntToPtr m v r) :
    Mem.IntToPtr M v r := by
  cases hi with
  | none hn => exact .none fun b blk a hc => by obtain ⟨_, hc', -⟩ := cand_bwd h he hc; exact hn _ _ _ hc'
  | one hc hu =>
    obtain ⟨_, hc', -⟩ := cand_fwd h hc
    exact .one hc' fun b' blk' a' hc'' => by obtain ⟨_, h3, -⟩ := cand_bwd h he hc''; exact hu _ _ _ h3
  | two hne c₁ c₂ e₁ e₂ =>
    obtain ⟨_, c₁', hs₁⟩ := cand_fwd h c₁
    obtain ⟨_, c₂', -⟩ := cand_fwd h c₂
    have := Mem.IntToPtr.two hne c₁' c₂' (by rw [strip_size hs₁]; exact e₁) e₂
    rwa [h.next] at this

theorem intToPtr_bwd (h : KeepX m M) (he : ExposedAddr m) {v : BitVec 64} {r : Ptr} (hi : Mem.IntToPtr M v r) :
    Mem.IntToPtr m v r := by
  cases hi with
  | none hn => exact .none fun b blk a hc => by obtain ⟨_, hc', -⟩ := cand_fwd h hc; exact hn _ _ _ hc'
  | one hc hu =>
    obtain ⟨_, hc', -⟩ := cand_bwd h he hc
    exact .one hc' fun b' blk' a' hc'' => by obtain ⟨_, h3, -⟩ := cand_fwd h hc''; exact hu _ _ _ h3
  | two hne c₁ c₂ e₁ e₂ =>
    obtain ⟨_, c₁', hs₁⟩ := cand_bwd h he c₁
    obtain ⟨_, c₂', -⟩ := cand_bwd h he c₂
    have := Mem.IntToPtr.two (m := m) hne c₁' c₂' (by rw [← strip_size hs₁]; exact e₁) e₂
    rwa [← h.next] at this

/-- Integer bytes. -/
def IntBytes (bs : List AByte) : Prop := ∀ x ∈ bs, ∃ y, x = AByte.int y

theorem wholePtr_int {bs : List AByte} (h : IntBytes bs) : Mem.wholePtr bs = none := by
  cases bs with
  | nil => rfl
  | cons x xs => obtain ⟨y, rfl⟩ := h x List.mem_cons_self; rfl

theorem revealFrags_int {a a' : Mem} {bs : List AByte} (h : IntBytes bs) (hr : Mem.RevealFrags a bs a') :
    a' = a := by
  induction hr with
  | nil => rfl
  | fragLive => exact absurd (h _ List.mem_cons_self) (by rintro ⟨_, h⟩; cases h)
  | fragDead => exact absurd (h _ List.mem_cons_self) (by rintro ⟨_, h⟩; cases h)
  | other _ _ ih => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem revealFrags_int_mk {a : Mem} : ∀ {bs : List AByte}, IntBytes bs → Mem.RevealFrags a bs a
  | [], _ => .nil
  | x :: xs, h => by
    obtain ⟨y, rfl⟩ := h x List.mem_cons_self
    exact .other (fun p i e => by cases e) (revealFrags_int_mk fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem intBytes_int : ∀ {bs : List AByte}, IntBytes bs → ∃ ints, ∀ M : Mem, M.intBytes bs = some ints
  | [], _ => ⟨[], fun _ => rfl⟩
  | x :: xs, h => by
    obtain ⟨y, rfl⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys⟩ := intBytes_int fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨y :: ys, fun M => by simp only [Mem.intBytes] at hys ⊢; rw [List.mapM_cons, hys M]; rfl⟩

/-- The address integer bytes spell (`Decode.ptrInts`). -/
def bytesAddr (ints : List (BitVec 8)) : BitVec 64 := BitVec.ofNat 64 (natOfBytes ints)

theorem vaPtrField_int {a a' : Mem} {bs : List AByte} {r : Ptr} {ints : List (BitVec 8)} (h : IntBytes bs)
    (hi : ∀ M : Mem, M.intBytes bs = some ints) (hf : VaPtrField a bs a' r) :
    (a' = a.bumpAmb ∧ Mem.IntToPtr a (bytesAddr ints) r) ∨
      (a' = a ∧ r = .addr 0 ∧ ∀ q, ¬ Mem.IntToPtr a (bytesAddr ints) q) := by
  cases hf with
  | dec hd =>
    cases hd with
    | ptrWhole hw => rw [wholePtr_int h] at hw; cases hw
    | ptrInts _ hr hi' hp =>
      obtain rfl := revealFrags_int h hr
      rw [hi] at hi'; cases hi'
      exact .inl ⟨rfl, hp⟩
  | none hn =>
    exact .inr ⟨rfl, rfl, fun q hq => hn _ _ (.ptrInts (wholePtr_int h) (revealFrags_int_mk h) (hi a) hq)⟩

theorem vaPtrField_of_int {a : Mem} {bs : List AByte} {r : Ptr} {ints : List (BitVec 8)} (h : IntBytes bs)
    (hi : ∀ M : Mem, M.intBytes bs = some ints) (hp : Mem.IntToPtr a (bytesAddr ints) r) :
    VaPtrField a bs a.bumpAmb r :=
  .dec (.ptrInts (wholePtr_int h) (revealFrags_int_mk h) (hi a) hp)

/-- The live blocks `b₁` and `b₂` of an ambiguous pointer, the upper one
at `x`. -/
def Upper (m : Mem) (x : Nat) (b₁ b₂ : BlockId) : Prop :=
  (∃ blk, m.blocks b₁ = some blk ∧ blk.alive = true) ∧
    ∃ blk, m.blocks b₂ = some blk ∧ blk.alive = true ∧ blk.addr = some x

theorem upper_of_blocks {a : Mem} {x : Nat} {b₁ b₂ : BlockId} (hb : a.blocks = m.blocks) (h : Upper a x b₁ b₂) :
    Upper m x b₁ b₂ := by
  unfold Upper at *; rw [hb] at h; exact h

/-- Two decodings of a pointer member, judged by the blocks of `m`: the
same pointer, or two ambiguous pointers of one identifier whose upper
blocks are at one address. -/
def PtrAltB (m : Mem) (r r' : Ptr) : Prop :=
  r' = r ∨ ∃ b₁ b₂ b₁' b₂' i x, r = .amb b₁ b₂ i .whole ∧ r' = .amb b₁' b₂' i .whole ∧
    Upper m x b₁ b₂ ∧ Upper m x b₁' b₂'

theorem intToPtr_alt {a : Mem} {v : BitVec 64} {r r' : Ptr} (h : Mem.IntToPtr a v r) (h' : Mem.IntToPtr a v r') :
    PtrAltB a r r' := by
  cases h with
  | none hn =>
    cases h' with
    | none => exact .inl rfl
    | one hc => exact absurd hc (hn _ _ _)
    | two _ hc => exact absurd hc (hn _ _ _)
  | one hc hu =>
    cases h' with
    | none hn => exact absurd hc (hn _ _ _)
    | one hc' =>
      have e := hu _ _ _ hc'
      subst e
      obtain ⟨hb, -, -, -, ha, -⟩ := hc
      obtain ⟨hb', -, -, -, ha', -⟩ := hc'
      rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'; exact .inl rfl
    | two hne c₁ c₂ => exact absurd ((hu _ _ _ c₁).trans (hu _ _ _ c₂).symm) hne
  | two hne c₁ c₂ _ e₂ =>
    cases h' with
    | none hn => exact absurd c₁ (hn _ _ _)
    | one _ hu => exact absurd ((hu _ _ _ c₁).trans (hu _ _ _ c₂).symm) hne
    | two _ c₁' c₂' _ e₂' =>
      exact .inr ⟨_, _, _, _, _, v.toNat, rfl, rfl, ⟨⟨_, c₁.1, c₁.2.1⟩, _, c₂.1, c₂.2.1, by rw [e₂]; exact c₂.2.2.2.2.1⟩,
        ⟨⟨_, c₁'.1, c₁'.2.1⟩, _, c₂'.1, c₂'.2.1, by rw [e₂']; exact c₂'.2.2.2.2.1⟩⟩

theorem ptrAltB_of_blocks {a : Mem} (hb : a.blocks = m.blocks) {r r' : Ptr} (h : PtrAltB a r r') : PtrAltB m r r' := by
  rcases h with h | ⟨_, _, _, _, _, _, h₁, h₂, u, u'⟩
  · exact .inl h
  · exact .inr ⟨_, _, _, _, _, _, h₁, h₂, upper_of_blocks hb u, upper_of_blocks hb u'⟩

/-- A pointer member of integer bytes, read at `a` and at `A` (`KeepX`):
the read at `a` is one at `A` too, and the two decode alike or
alternatively (`PtrAltB`). -/
theorem ptrField_env {a A a' A' : Mem} {bs : List AByte} {r r' : Ptr} (hX : KeepX a A) (he : ExposedAddr a)
    (hb : IntBytes bs) (h : VaPtrField a bs a' r) (h' : VaPtrField A bs A' r') :
    KeepX a' A' ∧ a'.blocks = a.blocks ∧ a'.vaSlots = a.vaSlots ∧ VaPtrField A bs A' r ∧ PtrAltB a r r' := by
  obtain ⟨ints, hi⟩ := intBytes_int hb
  rcases vaPtrField_int hb hi h with ⟨rfl, hp⟩ | ⟨rfl, rfl, hn⟩ <;>
    rcases vaPtrField_int hb hi h' with ⟨rfl, hp'⟩ | ⟨rfl, rfl, hn'⟩
  · exact ⟨hX.bump, rfl, rfl, vaPtrField_of_int hb hi (intToPtr_fwd hX he hp),
      intToPtr_alt hp (intToPtr_bwd hX he hp')⟩
  · exact absurd (intToPtr_fwd hX he hp) (hn' _)
  · exact absurd (intToPtr_bwd hX he hp') (hn _)
  · exact ⟨hX, rfl, rfl, h', .inl rfl⟩

/-- The bytes of a `va_list` structure are all integer bytes (its
offsets and its two addresses): the lists an external variadic function
wrote in full as integers. One that left a member unwritten is not
covered. -/
def EnvList (blk : Block) (off : Nat) : Prop := IntBytes (Mem.getBytes blk off vaListSize)

theorem envList_sub {blk : Block} {off : Nat} (h : EnvList blk off) {o n : Nat} (h₁ : off ≤ o)
    (h₂ : o + n ≤ off + vaListSize) : IntBytes (Mem.getBytes blk o n) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := mem_getBytes.1 hx
  exact h _ (mem_getBytes.2 ⟨o - off + i, by omega, congrArg blk.contents (by omega)⟩)

theorem listGet_env {p : Ptr} (hX : KeepX m M) (he : ExposedAddr m)
    (hL : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → EnvList blk off)
    {b b' : BlockId} {off off' gp gp' : Nat} {m₁ M₁ : Mem} {ovf reg ovf' reg' : Ptr}
    (h : VaListGet m p b off m₁ gp ovf reg) (h' : VaListGet M p b' off' M₁ gp' ovf' reg') :
    b' = b ∧ off' = off ∧ gp' = gp ∧ KeepX m₁ M₁ ∧ m₁.blocks = m.blocks ∧ m₁.vaSlots = m.vaSlots ∧
      VaListGet M p b off M₁ gp ovf reg' ∧ PtrAltB m ovf ovf' ∧ PtrAltB m reg reg' := by
  cases h with
  | mk hr hb hd hf₁ hf₂ =>
  cases h' with
  | mk hr' hb' hd' hf₁' hf₂' =>
  have hr'0 := hr'
  rw [hX.keep.norm] at hr'
  obtain ⟨rfl, rfl⟩ := resolve_det hr hr'
  have hE := hL _ _ _ hr hb
  obtain ⟨blk'', hb'', hs⟩ := hX.keep.get hb
  rw [hb'] at hb''; cases hb''
  have hd'0 := hd'
  rw [getBytes_strip hs] at hd' hf₁' hf₂'
  obtain ⟨rfl, ints, hi, hv⟩ := decode_allInt (envList_sub hE (Nat.le_refl _) (by unfold vaListSize; omega)) hd
  obtain ⟨rfl, ints', hi', hv'⟩ := decode_allInt (envList_sub hE (Nat.le_refl _) (by unfold vaListSize; omega)) hd'
  have : ints' = ints := by have := (hi' m).symm.trans (hi m); exact Option.some.inj this
  subst this
  cases hv; cases hv'
  have hX1 := hX.commit p true
  have he1 : ExposedAddr (m.commit p true) := exposedAddr_of_blocks (commit_blocks _ _ _) he
  obtain ⟨hX2, hb2, hs2, hf₁M, halt₁⟩ :=
    ptrField_env hX1 he1 (envList_sub hE (by omega) (by unfold vaListSize; omega)) hf₁ hf₁'
  obtain ⟨hX3, hb3, hs3, -, halt₂⟩ :=
    ptrField_env hX2 (exposedAddr_of_blocks hb2 he1) (envList_sub hE (by omega) (by unfold vaListSize; omega)) hf₂ hf₂'
  have hbm : (m.commit p true).blocks = m.blocks := commit_blocks _ _ _
  refine ⟨rfl, rfl, rfl, hX3, hb3.trans (hb2.trans hbm), hs3.trans (hs2.trans (commit_slots _ _ _)),
    .mk hr'0 hb' hd'0 (by rw [getBytes_strip hs]; exact hf₁M) (by rw [getBytes_strip hs]; exact hf₂'),
    ptrAltB_of_blocks hbm halt₁, ptrAltB_of_blocks (hb2.trans hbm) halt₂⟩

theorem listGetFp_env {p : Ptr} (hX : KeepX m M) (he : ExposedAddr m)
    (hL : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → EnvList blk off)
    {b b' : BlockId} {off off' fo fo' : Nat} {m₁ M₁ : Mem} {ovf reg ovf' reg' : Ptr}
    (h : VaListGetFp m p b off m₁ fo ovf reg) (h' : VaListGetFp M p b' off' M₁ fo' ovf' reg') :
    b' = b ∧ off' = off ∧ fo' = fo ∧ KeepX m₁ M₁ ∧ m₁.blocks = m.blocks ∧ m₁.vaSlots = m.vaSlots ∧
      VaListGetFp M p b off M₁ fo ovf reg' ∧ PtrAltB m ovf ovf' ∧ PtrAltB m reg reg' := by
  cases h with
  | mk hr hb hd hf₁ hf₂ =>
  cases h' with
  | mk hr' hb' hd' hf₁' hf₂' =>
  have hr'0 := hr'
  rw [hX.keep.norm] at hr'
  obtain ⟨rfl, rfl⟩ := resolve_det hr hr'
  have hE := hL _ _ _ hr hb
  obtain ⟨blk'', hb'', hs⟩ := hX.keep.get hb
  rw [hb'] at hb''; cases hb''
  have hd'0 := hd'
  rw [getBytes_strip hs] at hd' hf₁' hf₂'
  obtain ⟨rfl, ints, hi, hv⟩ := decode_allInt (envList_sub hE (by omega) (by unfold vaListSize; omega)) hd
  obtain ⟨rfl, ints', hi', hv'⟩ := decode_allInt (envList_sub hE (by omega) (by unfold vaListSize; omega)) hd'
  have : ints' = ints := by have := (hi' m).symm.trans (hi m); exact Option.some.inj this
  subst this
  cases hv; cases hv'
  have hX1 := hX.commit p true
  have he1 : ExposedAddr (m.commit p true) := exposedAddr_of_blocks (commit_blocks _ _ _) he
  obtain ⟨hX2, hb2, hs2, hf₁M, halt₁⟩ :=
    ptrField_env hX1 he1 (envList_sub hE (by omega) (by unfold vaListSize; omega)) hf₁ hf₁'
  obtain ⟨hX3, hb3, hs3, -, halt₂⟩ :=
    ptrField_env hX2 (exposedAddr_of_blocks hb2 he1) (envList_sub hE (by omega) (by unfold vaListSize; omega)) hf₂ hf₂'
  have hbm : (m.commit p true).blocks = m.blocks := commit_blocks _ _ _
  refine ⟨rfl, rfl, rfl, hX3, hb3.trans (hb2.trans hbm), hs3.trans (hs2.trans (commit_slots _ _ _)),
    .mk hr'0 hb' hd'0 (by rw [getBytes_strip hs]; exact hf₁M) (by rw [getBytes_strip hs]; exact hf₂'),
    ptrAltB_of_blocks hbm halt₁, ptrAltB_of_blocks (hb2.trans hbm) halt₂⟩

/-! #### Accesses through alternative decodings reach one block -/

/-- Two live objects at one address, each with room, are one. -/
theorem upper_eq (hP : EnvPlaced m) {b b' : BlockId} {blk blk' : Block} {x : Nat}
    (hb : m.blocks b = some blk) (hb' : m.blocks b' = some blk') (hal : blk.alive = true) (hal' : blk'.alive = true)
    (ha : blk.addr = some x) (ha' : blk'.addr = some x) (hs : 0 < blk.size) (hs' : 0 < blk'.size) : b' = b := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨pl, hc⟩ := hP.consistent
  have e := (hc.1 b blk hb).2.2.2 x ha
  have e' := (hc.1 b' blk' hb').2.2.2 x ha'
  have := hc.2.1 b b' blk blk' (Ne.symm hne) hb hb'
    (by unfold Mem.lifetimesOverlap; rw [hP.died b' blk' hb' hal']; trivial)
    (by unfold Mem.lifetimesOverlap; rw [hP.died b blk hb hal]; trivial)
  rw [e, e'] at this; omega

theorem aliveB_of {a : Mem} {b : BlockId} {blk : Block} (hb : a.blocks b = some blk) (h : blk.alive = true) :
    a.aliveB b = true := by
  simp [Mem.aliveB, hb, h]

theorem blockSize_of {a : Mem} {b : BlockId} {blk : Block} (hb : a.blocks b = some blk) : a.blockSize b = blk.size := by
  simp [Mem.blockSize, hb]

theorem norm_amb_live {a : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (h₁ : a.aliveB b₁ = true)
    (h₂ : a.aliveB b₂ = true) :
    a.norm (.amb b₁ b₂ i s) = match a.choiceOf i with
      | some false => .blk b₁ (a.blockSize b₁) .whole
      | some true => .blk b₂ 0 s
      | none => .amb b₁ b₂ i s := by
  cases hc : a.choiceOf i with
  | none => simp only [Mem.norm, hc, h₁, h₂, ↓reduceIte]
  | some x => cases x <;> simp only [Mem.norm, hc]

theorem commit_amb (m : Mem) (b₁ b₂ b₁' b₂' : BlockId) (i : Nat) (s s' : PtrSub) (x : Bool) :
    m.commit (.amb b₁ b₂ i s) x = m.commit (.amb b₁' b₂' i s') x := rfl

theorem commitAdd_amb (m : Mem) (b₁ b₂ b₁' b₂' : BlockId) (i : Nat) (s s' : PtrSub) (k : Int) :
    m.commitAdd (.amb b₁ b₂ i s) k = m.commitAdd (.amb b₁' b₂' i s') k := by
  unfold Mem.commitAdd; split <;> rfl

/-- The live blocks of `Upper` at a memory with `m`'s blocks, and at one
`Keep` relates to it. -/
theorem upper_alive {a A : Mem} {x : Nat} {b₁ b₂ : BlockId} (hb : a.blocks = m.blocks) (hK : Keep a A)
    (h : Upper m x b₁ b₂) : a.aliveB b₁ = true ∧ a.aliveB b₂ = true ∧ A.aliveB b₁ = true ∧ A.aliveB b₂ = true := by
  obtain ⟨⟨B₁, hB₁, hl₁⟩, B₂, hB₂, hl₂, -⟩ := h
  have a₁ := aliveB_of (a := a) (by rw [hb]; exact hB₁) hl₁
  have a₂ := aliveB_of (a := a) (by rw [hb]; exact hB₂) hl₂
  exact ⟨a₁, a₂, by rw [hK.aliveB]; exact a₁, by rw [hK.aliveB]; exact a₂⟩

/-- An overflow cursor of an ambiguous pointer whose blocks are live,
with room after it, is at the start of the upper block. -/
theorem cursor_amb {a : Mem} {b₁ b₂ : BlockId} {i : Nat} {bo : BlockId} {oo : Nat}
    (h₁ : a.aliveB b₁ = true) (h₂ : a.aliveB b₂ = true) (h : VaCursor a (.amb b₁ b₂ i .whole) bo oo)
    (hr : oo < a.blockSize bo) : bo = b₂ ∧ oo = 0 := by
  cases h with
  | blk e =>
    rw [norm_amb_live h₁ h₂] at e
    split at e
    · simp only [Ptr.blk.injEq] at e; obtain ⟨rfl, rfl, -⟩ := e; omega
    · simp only [Ptr.blk.injEq] at e; obtain ⟨rfl, rfl, -⟩ := e; exact ⟨rfl, rfl⟩
    · cases e
  | ambLo => omega
  | ambHi e =>
    rw [norm_amb_live h₁ h₂] at e
    split at e
    · cases e
    · cases e
    · simp only [Ptr.amb.injEq] at e; obtain ⟨-, rfl, -⟩ := e; exact ⟨rfl, rfl⟩

/-- Cursors of alternative decodings of `overflow_arg_area` (`PtrAltB`)
with room after them are at one place, and commit alike. -/
theorem ovf_swap (hP : EnvPlaced m) {m₁ M₁ : Mem} (hK : Keep m₁ M₁) (hb₁ : m₁.blocks = m.blocks)
    {ovf ovf' : Ptr} {bo bo' : BlockId} {oo oo' : Nat}
    (halt : PtrAltB m ovf ovf') (hc : VaCursor m₁ ovf bo oo) (hr : oo < m₁.blockSize bo)
    (gc : VaCursor M₁ ovf' bo' oo') (gr : oo' < M₁.blockSize bo') :
    bo' = bo ∧ oo' = oo ∧ M₁.commit ovf' true = M₁.commit ovf true := by
  rcases halt with rfl | ⟨b₁, b₂, b₁', b₂', i, x, rfl, rfl, u, u'⟩
  · have hn := hK.norm
    have : bo' = bo ∧ oo' = oo := by
      cases hc with
      | blk e =>
        cases gc with
        | blk e' => rw [hn, e] at e'; cases e'; exact ⟨rfl, rfl⟩
        | ambLo => omega
        | ambHi e' => rw [hn, e] at e'; cases e'
      | ambLo => omega
      | ambHi e =>
        cases gc with
        | blk e' => rw [hn, e] at e'; cases e'
        | ambLo => omega
        | ambHi e' => rw [hn, e] at e'; cases e'; exact ⟨rfl, rfl⟩
    exact ⟨this.1, this.2, rfl⟩
  · obtain ⟨a₁, a₂, -, -⟩ := upper_alive hb₁ hK u
    obtain ⟨-, -, A₁, A₂⟩ := upper_alive hb₁ hK u'
    obtain ⟨rfl, rfl⟩ := cursor_amb a₁ a₂ hc hr
    obtain ⟨rfl, rfl⟩ := cursor_amb A₁ A₂ gc gr
    obtain ⟨-, B₂, hB₂, hl₂, ha₂⟩ := u
    obtain ⟨-, B₂', hB₂', hl₂', ha₂'⟩ := u'
    rw [hK.blockSize, blockSize_of (by rw [hb₁]; exact hB₂')] at gr
    rw [blockSize_of (by rw [hb₁]; exact hB₂)] at hr
    exact ⟨upper_eq hP hB₂ hB₂' hl₂ hl₂' ha₂ ha₂' hr gr, rfl, commit_amb _ _ _ _ _ _ _ _ _⟩

/-- A read at an offset of a block pointer has room there. -/
theorem room {a : Mem} {c : Chunk} {al : Nat} {bo : BlockId} {o : Nat} {bq : BlockId} {oq : Nat} {a₂ : Mem}
    {v : Val} (hpos : 0 < c.size) (h : a.Load c al (.blk bo o .whole) bq oq a₂ v) :
    ∃ blk, a.blocks bo = some blk ∧ o < blk.size := by
  cases h with
  | mk hr _ _ =>
    cases hr with
    | blk hb _ _ hle _ => exact ⟨_, hb, by omega⟩

theorem vaOvfOff_ge (blk : Block) (w o : Nat) : o ≤ vaOvfOff blk w o := by
  unfold vaOvfOff roundUp16
  split
  · split <;> omega
  · exact Nat.le_refl _

theorem load_swap {A : Mem} {c : Chunk} {al : Nat} {q q' : Ptr} {bq : BlockId} {oq : Nat} {A₂ : Mem} {v : Val}
    (hn : ∀ n bq oq, Mem.Resolve A (A.norm q') n al bq oq → Mem.Resolve A (A.norm q) n al bq oq)
    (hc : A.commit q' true = A.commit q true) (h : A.Load c al q' bq oq A₂ v) : A.Load c al q bq oq A₂ v := by
  cases h with
  | mk hr hb hd => exact .mk (hn _ _ _ hr) hb (by rw [← hc]; exact hd)

/-- The upper blocks of two alternative decodings, each with room, are
one. -/
theorem upper_same (hP : EnvPlaced m) {m₁ M₁ : Mem} (hK : Keep m₁ M₁) (hb₁ : m₁.blocks = m.blocks)
    {b₁ b₂ b₁' b₂' : BlockId} {x : Nat} (u : Upper m x b₁ b₂) (u' : Upper m x b₁' b₂') {B B' : Block}
    (hB : m₁.blocks b₂ = some B) (hs : 0 < B.size) (hB' : M₁.blocks b₂' = some B') (hs' : 0 < B'.size) :
    b₂' = b₂ := by
  obtain ⟨-, B₂, hB₂, hl₂, ha₂⟩ := u
  obtain ⟨-, B₂', hB₂', hl₂', ha₂'⟩ := u'
  obtain ⟨C, hC, hCs⟩ := hK.get' hB'
  rw [hb₁] at hB hC
  rw [hB] at hB₂; cases hB₂
  rw [hB₂'] at hC; cases hC
  exact upper_eq hP hB hB₂' hl₂ hl₂' ha₂ ha₂' hs (by rw [strip_size hCs] at hs'; exact hs')

/-- A read through a block pointer has room in that block. -/
theorem roomC (c : Chunk) {a : Mem} {p : Ptr} {K : Int} {b : BlockId} {o : Nat} {bq : BlockId} {oq : Nat}
    {a₂ : Mem} {v : Val} (h : (a.commitAdd p K).Load c 8 (.blk b o .whole) bq oq a₂ v) :
    ∃ blk, a.blocks b = some blk ∧ o + c.size ≤ blk.size := by
  cases h with
  | mk hr _ _ =>
    cases hr with
    | blk hb _ _ hle _ => rw [commitAdd_blocks] at hb; exact ⟨_, hb, hle⟩

/-- A read through an unresolved ambiguous pointer whose blocks are live
is of its upper block, which has room. -/
theorem roomA (c : Chunk) (i : Nat) {a : Mem} {b₁ b₂ : BlockId} {bq : BlockId} {oq : Nat} {a₂ : Mem} {v : Val}
    (hc : a.choiceOf i = none) (h₁ : a.aliveB b₁ = true) (h₂ : a.aliveB b₂ = true)
    (h : a.Load c 8 (.amb b₁ b₂ i .whole) bq oq a₂ v) : ∃ blk, a.blocks b₂ = some blk ∧ c.size ≤ blk.size := by
  cases h with
  | mk hr _ _ =>
    rw [norm_amb_live h₁ h₂] at hr
    simp only [hc] at hr
    cases hr with
    | amb hb _ _ hle _ => exact ⟨_, hb, hle⟩

/-- Reads through alternative decodings of `reg_save_area` (`PtrAltB`)
read one slot: the read through the alternative is one through the
first decoding. -/
theorem reg_swap (hP : EnvPlaced m) {m₁ M₁ : Mem} (hK : Keep m₁ M₁) (hb₁ : m₁.blocks = m.blocks)
    {reg reg' q q' : Ptr} {k : Nat} {c : Chunk} {bq bq' : BlockId} {oq oq' : Nat} {m₂ M₂ : Mem} {v v' : Val}
    (hpos : 0 < c.size) (halt : PtrAltB m reg reg')
    (hP' : m₁.PtrAdd (m₁.norm reg) k q) (hL : (m₁.commitAdd reg k).Load c 8 q bq oq m₂ v)
    (gP : M₁.PtrAdd (M₁.norm reg') k q') (gL : (M₁.commitAdd reg' k).Load c 8 q' bq' oq' M₂ v') :
    (M₁.commitAdd reg k).Load c 8 q bq' oq' M₂ v' := by
  rcases halt with rfl | ⟨b₁, b₂, b₁', b₂', i, x, rfl, rfl, u, u'⟩
  · rw [hK.norm] at gP
    obtain rfl := ptrAdd_det hK hP' gP
    exact gL
  · rw [commitAdd_amb M₁ b₁' b₂' b₁ b₂ i .whole .whole] at gL
    have same := @upper_same _ hP _ _ hK hb₁ _ _ _ _ _ u u'
    obtain ⟨a₁, a₂, -, -⟩ := upper_alive hb₁ hK u
    obtain ⟨-, -, A₁, A₂⟩ := upper_alive hb₁ hK u'
    obtain ⟨-, B₂, hB₂, hl₂, ha₂⟩ := u
    obtain ⟨-, B₂', hB₂', hl₂', ha₂'⟩ := u'
    have hch : M₁.choiceOf i = m₁.choiceOf i := congrFun hK.choiceOf i
    rw [norm_amb_live a₁ a₂] at hP'
    rw [norm_amb_live A₁ A₂, hch] at gP
    have roomB := @roomC c
    generalize hk : (k : Int) = K at hP' gP hL gL
    cases hc : m₁.choiceOf i with
    | some x =>
      cases x with
      | false =>
        simp only [hc] at hP'
        cases hP' with
        | blk hb _ _ _ _ h₂ =>
          obtain ⟨B, hB, hle⟩ := roomB hL
          rw [hb] at hB; cases hB
          rw [blockSize_of hb] at h₂ hle
          omega
      | true =>
        simp only [hc] at hP' gP
        cases hP' with
        | blk =>
          cases gP with
          | blk =>
            obtain ⟨B, hB, hs⟩ := roomB hL
            obtain ⟨B', hB', hs'⟩ := roomB gL
            obtain rfl := same hB (by omega) hB' (by omega)
            exact gL
    | none =>
      simp only [hc] at hP' gP
      cases hP' with
      | ambZero _ =>
        cases gP with
        | ambZero _ =>
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [Mem.commitAdd, ↓reduceIte] at hL gL ⊢
          -- Both reads are through ambiguous pointers, to the upper block.
          have rA := @roomA c i
          obtain ⟨B, hB, hs⟩ := rA hc a₁ a₂ hL
          obtain ⟨B', hB', hs'⟩ := rA (by rw [hch]; exact hc) A₁ A₂ gL
          obtain rfl := same hB (by omega) hB' (by omega)
          refine load_swap (q' := Ptr.amb b₁' _ i .whole) (fun n bq oq hr => ?_) (commit_amb _ _ _ _ _ _ _ _ _) gL
          rw [norm_amb_live A₁ A₂] at hr
          rw [norm_amb_live (by rw [hK.aliveB]; exact a₁) A₂]
          simp only [hch, hc] at hr ⊢
          cases hr with
          | amb hb h1 h2 h3 h4 => exact .amb hb h1 h2 h3 h4
        | ambUp _ _ h => omega
        | ambDown _ _ h => omega
      | ambUp _ _ h₀ _ =>
        cases gP with
        | ambZero _ => omega
        | ambUp =>
          obtain ⟨B, hB, hs⟩ := roomB hL
          obtain ⟨B', hB', hs'⟩ := roomB gL
          obtain rfl := same hB (by omega) hB' (by omega)
          exact gL
        | ambDown _ _ h => omega
      | ambDown _ _ h _ => omega

/-! #### The theorem for case (ii) -/

/-- **A `va_arg` step at `m` makes the checks hold at every placement,
for a list of integer bytes** (case (ii)): for a list whose 24 bytes
are integer bytes (`EnvList`), in a memory with `EnvPlaced` (a
consistent placement, no live block that records a death, exposed
blocks with addresses: without them, two live objects could share an
address), a slot as `SlotOK` has it, and a type whose chunk has bytes,
if the redex has a `Red` step at `m` then the checks `Ck` of every
reading `VaArgRead` at any `Mem.RevealMore` placement of `m` hold. -/
theorem vaArgBad_ck_env {X : Ctx} {ap : Ast.Expr} {ty : QualType} {p : Ptr} {fp m r m' M} {Ck : Prop}
    (hlist : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → EnvList blk off)
    (hP : EnvPlaced m) (hslot : SlotOK X m p ty)
    (hcs : ∀ c, chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c → 0 < c.size)
    (hred : Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m r m') (hM : Mem.RevealMore m M)
    (hread : VaArgRead X M p ty Ck) : Ck := by
  have hX := revealMore_keepX hM
  have hK := hX.keep
  cases hred with
  | vaArgReg h1 h2 h3 h4 h5 h6 h7 _ _ _ h11 =>
    have hl := VaArgLoad.reg h1 h2 h3 h4 h5 h6
    cases hread with
    | reg g1 g2 g3 g4 g5 g6 =>
      rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, hX1, hb1, hs1, hgM, -, halt₂⟩ := listGet_env hX hP.exposed hlist h3 g3
      have g6' := reg_swap hP hX1.keep hb1 (hcs _ h2) halt₂ h5 h6 g5 g6
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hX1.keep.commitAdd _ _) h6 g6'
      have hsl := hS₂.trans ((hX1.keep.commitAdd _ _).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commitAdd_blocks, hb1]) (by rw [commitAdd_slots, hs1]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      refine ⟨?_, shape_of hK hsl h11⟩
      rcases h7 with ⟨hc, hs, ho⟩ | he
      · rcases ck_cur hX1.keep hsl hv (.inl ⟨hc, hs, ho⟩) with ⟨hc', hs', ho'⟩ | he'
        · exact ⟨_, _, _, _, _, _, .inl ⟨hgM, hc', hs', ho'⟩⟩
        · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr he'⟩
      · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr (vaEnvArea_keep hX1.keep he)⟩
    | ovf g1 g2 g3 g4 =>
      rw [h1] at g1; cases g1
      obtain ⟨-, -, rfl, -⟩ := listGet_env hX hP.exposed hlist h3 g3
      omega
    | sse g1 => exact (words_not_sse h1 g1).elim
    | sseOvf g1 => exact (words_not_sse h1 g1).elim
  | vaArgOvf h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ _ _ h14 =>
    have hl := VaArgLoad.ovf h1 h2 h3 h4 h5 h6 h7 h8 h9
    cases hread with
    | ovf g1 g2 g3 g4 g5 g6 g7 g8 g9 =>
      rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, hX1, hb1, hs1, -, halt₁, -⟩ := listGet_env hX hP.exposed hlist h3 g3
      subst h8 g8
      obtain ⟨B, hB, hr⟩ := room (hcs _ h2) h9
      obtain ⟨B', hB', gr⟩ := room (hcs _ h2) g9
      rw [commit_blocks] at hB hB'
      rw [h6] at hB; cases hB
      rw [g6] at hB'; cases hB'
      obtain ⟨rfl, rfl, hcm⟩ := ovf_swap hP hX1.keep hb1 halt₁ h5
        (by rw [blockSize_of h6]; exact Nat.lt_of_le_of_lt (vaOvfOff_ge _ _ _) hr) g5
        (by rw [blockSize_of g6]; exact Nat.lt_of_le_of_lt (vaOvfOff_ge _ _ _) gr)
      have e := hX1.keep.get h6
      rw [g6] at e
      obtain ⟨_, hh, hsb⟩ := e
      cases hh
      rw [vaOvfOff_keep hsb (hX1.keep.addr _ _ _ h6 g6) h7, hcm] at g9
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hX1.keep.commit _ true) h9 g9
      have hsl := hS₂.trans ((hX1.keep.commit _ true).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commit_blocks, hb1]) (by rw [commit_slots, hs1]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      refine ⟨?_, shape_of hK hsl h14⟩
      rcases h10 with ⟨hs, ho⟩ | he
      · rw [hsl]
        exact .inl ⟨_, _, _, hs, vaArgOK_of ho fun k k' hk hT hb => hv _ _ _ _ _ _ hs k k' hk hT hb⟩
      · exact .inr (vaEnvArea_keep hX1.keep he)
    | reg g1 g2 g3 g4 =>
      rw [h1] at g1; cases g1
      obtain ⟨-, -, rfl, -⟩ := listGet_env hX hP.exposed hlist h3 g3
      omega
    | sse g1 => exact (words_not_sse h1 g1).elim
    | sseOvf g1 => exact (words_not_sse h1 g1).elim
  | vaArgSse h1 h2 h3 h4 h5 h6 h7 =>
    have hl := VaArgLoad.sse h1 h2 h3 h4 h5 h6
    cases hread with
    | sse g1 g2 g3 g4 g5 g6 =>
      rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, hX1, hb1, hs1, hgM, -, halt₂⟩ := listGetFp_env hX hP.exposed hlist h3 g3
      have g6' := reg_swap hP hX1.keep hb1 (hcs _ h2) halt₂ h5 h6 g5 g6
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hX1.keep.commitAdd _ _) h6 g6'
      have hsl := hS₂.trans ((hX1.keep.commitAdd _ _).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commitAdd_blocks, hb1]) (by rw [commitAdd_slots, hs1]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      rcases h7 with ⟨hc, hs, ho⟩ | he
      · rcases ck_cur hX1.keep hsl hv (.inl ⟨hc, hs, ho⟩) with ⟨hc', hs', ho'⟩ | he'
        · exact ⟨_, _, _, _, _, _, .inl ⟨hgM, hc', hs', ho'⟩⟩
        · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr he'⟩
      · exact ⟨.addr 0, 0, 0, 0, .void, 0, .inr (vaEnvArea_keep hX1.keep he)⟩
    | sseOvf g1 g2 g3 g4 =>
      obtain ⟨-, -, rfl, -⟩ := listGetFp_env hX hP.exposed hlist h3 g3
      omega
    | reg g1 => exact (words_not_sse g1 h1).elim
    | ovf g1 => exact (words_not_sse g1 h1).elim
  | vaArgSseOvf h1 h2 h3 h4 h5 h6 h7 =>
    have hl := VaArgLoad.sseOvf h1 h2 h3 h4 h5 h6
    cases hread with
    | sseOvf g1 g2 g3 g4 g5 g6 =>
      rw [h2] at g2; cases g2
      obtain ⟨rfl, rfl, rfl, hX1, hb1, hs1, -, halt₁, -⟩ := listGetFp_env hX hP.exposed hlist h3 g3
      obtain ⟨B, hB, hr⟩ := room (hcs _ h2) h6
      obtain ⟨B', hB', gr⟩ := room (hcs _ h2) g6
      rw [commit_blocks] at hB hB'
      obtain ⟨rfl, rfl, hcm⟩ := ovf_swap hP hX1.keep hb1 halt₁ h5 (by rw [blockSize_of hB]; exact hr) g5
        (by rw [blockSize_of hB']; exact gr)
      rw [hcm] at g6
      obtain ⟨rfl, rfl, hs₂, hS₂, hval⟩ := load_det (hX1.keep.commit _ true) h6 g6
      have hsl := hS₂.trans ((hX1.keep.commit _ true).slots.trans hs₂.symm)
      have hv := hv_of (by rw [commit_blocks, hb1]) (by rw [commit_slots, hs1]) hs₂ hval
        (fun blk u t g f bo oo k => hslot _ _ _ _ blk u t g f bo oo k hl) h2
      rcases h7 with ⟨hs, ho⟩ | he
      · rw [hsl]
        exact .inl ⟨_, _, _, hs, vaArgOK_of ho fun k k' hk hT hb => hv _ _ _ _ _ _ hs k k' hk hT hb⟩
      · exact .inr (vaEnvArea_keep hX1.keep he)
    | sse g1 g2 g3 g4 =>
      obtain ⟨-, -, rfl, -⟩ := listGetFp_env hX hP.exposed hlist h3 g3
      omega
    | reg g1 => exact (words_not_sse g1 h1).elim
    | ovf g1 => exact (words_not_sse g1 h1).elim
  | @pendLift _ _ _ i _ _ _ _ hk => rcases i with _ | _ <;> cases hk

/-- **`RedUB.vaArgBad` adds no undefined behaviour for a list the
environment wrote** (case (ii), under the hypotheses of
`vaArgBad_ck_env`, among them a consistent placement of `m`): when its
premises hold at `m`, the redex has no `Red` step at `m`. -/
theorem vaArgBad_harmless_env {X : Ctx} {ap : Ast.Expr} {ty : QualType} {p : Ptr} {fp m m₁} {Ck : Prop}
    (hlist : ∀ b off blk, m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → EnvList blk off)
    (hP : EnvPlaced m) (hslot : SlotOK X m p ty)
    (hcs : ∀ c, chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c → 0 < c.size)
    (hM : Mem.RevealMore m m₁) (hread : VaArgRead X m₁ p ty Ck) (hn : ¬ Ck) :
    ¬ ∃ r m', Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m r m' :=
  fun ⟨_, _, hred⟩ => hn (vaArgBad_ck_env hlist hP hslot hcs hred hM hread)

end VerifiedCC.C.VaArgBadHarmless
