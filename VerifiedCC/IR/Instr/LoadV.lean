/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# Character reads (`Mem.LoadV`, `Mem.LoadChar`)

The ordinary scalar lvalue conversion of the C semantics, and a flagged
`load` of the intermediate languages (`IR.LoadAt`), read with
`Mem.LoadV` (other scalar reads, such as an `asm` block's read-write
operand, `AsmArgs.outRW`, keep `Mem.Load`): `Mem.Load`, except
that a character read of an indeterminate (currently `.undef`) byte of an object that is not
`register`-like picks the byte and writes it back (`Mem.LoadChar.pick`;
docs/design/CHOICE-ORACLE.md, section 9). Every such read is either a
`Load` that is not a pick, or a pick (`loadV_cases`).
-/

namespace VerifiedCC.C.Mem

private theorem commit_blocks' (m : Mem) (p : Ptr) (s : Bool) : (m.commit p s).blocks = m.blocks := by
  cases p with
  | amb _ _ i => simp only [commit]; split <;> rfl
  | _ => rfl

/-- A `Load` of an indeterminate (currently `.undef`) byte read as a character leaves the
memory committed only (`Mem.Decode.indet`: there is no fragment to
expose). -/
theorem pick_mem {m m₀ : Mem} {s : Bool} {al : Nat} {p : Ptr} {b off : Nat} {blk : Block} {v : Val}
    (h : Load m (.int 1 s) al p b off m₀ v) (hb : m.blocks b = some blk) (hu : blk.contents off = .undef) :
    m₀ = m.commit p true ∧ m₀.blocks b = some blk := by
  cases h with
  | mk _ hb' hd =>
    rw [hb] at hb'; cases hb'
    have hg : getBytes blk off (Chunk.int 1 s).size = [.undef] := by
      simp [getBytes, Chunk.size, hu]
    rw [hg] at hd
    have he : ∀ {m₁ m₂ : Mem}, ExposeFrags m₁ [.undef] m₂ → m₂ = m₁ := by
      intro m₁ m₂ h
      cases h with
      | other _ h => cases h; rfl
    cases hd with
    | int he' hi => simp [intBytes, intByte] at hi
    | indet _ _ he' _ => obtain rfl := he he'; exact ⟨rfl, by rw [commit_blocks']; exact hb⟩

theorem fillUndef_length {bs : List AByte} {xs : List (BitVec 8)} (h : xs.length = bs.length) :
    (fillUndef bs xs).length = bs.length := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp [fillUndef]
  | cons a bs ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases a <;> simp [fillUndef, ih h]

/-! ### Rewriting a block's bytes keeps what an access's resolution reads -/

theorem update_setBytes_forall {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) {Q : BlockId → Block → Prop} (hq : Q b (setBytes blk off bs) ↔ Q b blk) :
    (∀ b' x, (m.update b (setBytes blk off bs)).blocks b' = some x → Q b' x) ↔
      ∀ b' x, m.blocks b' = some x → Q b' x := by
  constructor
  · intro h b' x hx
    by_cases e : b' = b
    · subst e; rw [hb] at hx; cases hx; exact hq.1 (h _ _ (by simp [update]))
    · exact h b' x (by simp [update, e, hx])
  · intro h b' x hx
    by_cases e : b' = b
    · subst e; simp [update] at hx; subst hx; exact hq.2 (h _ _ hb)
    · simp [update, e] at hx; exact h b' x hx

theorem consistent_update_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (pl : BlockId → Nat) :
    Consistent (m.update b (setBytes blk off bs)) pl ↔ Consistent m pl := by
  unfold Consistent
  have h₁ := update_setBytes_forall hb off bs (Q := fun b x => pl b % x.align = 0 ∧ 0 < pl b ∧ x.Fits ∧
    ∀ a, x.addr = some a → pl b = a) Iff.rfl
  have h₂ : (∀ b₁ b₂ x₁ x₂, b₁ ≠ b₂ → (m.update b (setBytes blk off bs)).blocks b₁ = some x₁ →
      (m.update b (setBytes blk off bs)).blocks b₂ = some x₂ → lifetimesOverlap x₁ x₂ → lifetimesOverlap x₂ x₁ →
      pl b₁ + x₁.size ≤ pl b₂ ∨ pl b₂ + x₂.size ≤ pl b₁) ↔
      ∀ b₁ b₂ x₁ x₂, b₁ ≠ b₂ → m.blocks b₁ = some x₁ → m.blocks b₂ = some x₂ → lifetimesOverlap x₁ x₂ →
        lifetimesOverlap x₂ x₁ → pl b₁ + x₁.size ≤ pl b₂ ∨ pl b₂ + x₂.size ≤ pl b₁ := by
    have := update_setBytes_forall hb off bs (Q := fun b₁ x₁ => ∀ b₂ x₂, b₁ ≠ b₂ →
      (m.update b (setBytes blk off bs)).blocks b₂ = some x₂ → lifetimesOverlap x₁ x₂ → lifetimesOverlap x₂ x₁ →
      pl b₁ + x₁.size ≤ pl b₂ ∨ pl b₂ + x₂.size ≤ pl b₁) Iff.rfl
    rw [show (∀ b₁ b₂ x₁ x₂, b₁ ≠ b₂ → (m.update b (setBytes blk off bs)).blocks b₁ = some x₁ →
      (m.update b (setBytes blk off bs)).blocks b₂ = some x₂ → lifetimesOverlap x₁ x₂ → lifetimesOverlap x₂ x₁ →
      pl b₁ + x₁.size ≤ pl b₂ ∨ pl b₂ + x₂.size ≤ pl b₁) ↔ _ from
      ⟨fun h b₁ x₁ h₁ b₂ x₂ hne h₂ => h b₁ b₂ x₁ x₂ hne h₁ h₂, fun h b₁ b₂ x₁ x₂ hne h₁ h₂ => h b₁ x₁ h₁ b₂ x₂ hne h₂⟩,
      this]
    constructor
    · intro h b₁ b₂ x₁ x₂ hne h₁ h₂ o₁ o₂
      exact (update_setBytes_forall hb off bs (Q := fun b₂ x₂ => b₁ ≠ b₂ → lifetimesOverlap x₁ x₂ →
        lifetimesOverlap x₂ x₁ → pl b₁ + x₁.size ≤ pl b₂ ∨ pl b₂ + x₂.size ≤ pl b₁) Iff.rfl).1
        (fun b₂ x₂ h₂ hne => h b₁ x₁ h₁ b₂ x₂ hne h₂) b₂ x₂ h₂ hne o₁ o₂
    · intro h b₁ x₁ h₁ b₂ x₂ hne h₂ o₁ o₂
      exact (update_setBytes_forall hb off bs (Q := fun b₂ x₂ => b₁ ≠ b₂ → lifetimesOverlap x₁ x₂ →
        lifetimesOverlap x₂ x₁ → pl b₁ + x₁.size ≤ pl b₂ ∨ pl b₂ + x₂.size ≤ pl b₁) Iff.rfl).2
        (fun b₂ x₂ h₂ hne => h b₁ b₂ x₁ x₂ hne h₁ h₂) b₂ x₂ h₂ hne o₁ o₂
  rw [h₁, h₂]
  rfl

theorem bounded_update_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (pl : BlockId → Nat) :
    Bounded (m.update b (setBytes blk off bs)) pl ↔ Bounded m pl :=
  update_setBytes_forall hb off bs (Q := fun b x => pl b + x.size ≤ addrBound) Iff.rfl

theorem placement_update_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (pl : BlockId → Nat) :
    Placement (m.update b (setBytes blk off bs)) pl ↔ Placement m pl := by
  unfold Placement
  simp only [consistent_update_setBytes hb, bounded_update_setBytes hb]

theorem aligned_update_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (q : Ptr) (al : Nat) :
    Aligned (m.update b (setBytes blk off bs)) q al ↔ Aligned m q al := by
  unfold Aligned
  simp only [placement_update_setBytes hb]

theorem norm_update_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) (q : Ptr) : (m.update b (setBytes blk off bs)).norm q = m.norm q := by
  have hs : ∀ b', (m.update b (setBytes blk off bs)).blockSize b' = m.blockSize b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [blockSize, update, ↓reduceIte, hb]; rfl
    · simp only [blockSize, update, e, ↓reduceIte]
  have ha : ∀ b', (m.update b (setBytes blk off bs)).aliveB b' = m.aliveB b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [aliveB, update, ↓reduceIte, hb]; rfl
    · simp only [aliveB, update, e, ↓reduceIte]
  cases q with
  | amb b₁ b₂ i =>
    simp only [norm, hs, ha]
    rfl
  | _ => rfl

theorem resolve_update_setBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat)
    (bs : List AByte) {q : Ptr} {n al : Nat} {b' : BlockId} {off' : Nat} (h : m.Resolve q n al b' off') :
    (m.update b (setBytes blk off bs)).Resolve q n al b' off' := by
  have hbk : ∀ {b'' x}, m.blocks b'' = some x → ∃ x', (m.update b (setBytes blk off bs)).blocks b'' = some x' ∧
      x'.alive = x.alive ∧ x'.isObject = x.isObject ∧ x'.size = x.size := fun {b'' x} hx => by
    by_cases e : b'' = b
    · subst e; rw [hb] at hx; cases hx
      exact ⟨setBytes blk off bs, by simp [update], rfl, rfl, rfl⟩
    · exact ⟨x, by simp only [update]; rw [if_neg e]; exact hx, rfl, rfl, rfl⟩
  cases h with
  | blk h1 h2 h3 h4 h5 =>
    obtain ⟨x', hx', e1, e2, e3⟩ := hbk h1
    exact .blk hx' (e1 ▸ h2) (e2 ▸ h3) (e3 ▸ h4) ((aligned_update_setBytes hb off bs _ _).2 h5)
  | amb h1 h2 h3 h4 h5 =>
    obtain ⟨x', hx', e1, e2, e3⟩ := hbk h1
    exact .amb hx' (e1 ▸ h2) (e2 ▸ h3) (e3 ▸ h4) ((aligned_update_setBytes hb off bs _ _).2 h5)

/-- A character read's pick of an indeterminate byte: a `Load` of
`.undef` into `m₀`, then the byte written. -/
def PickOf (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b off : Nat) (m' : Mem) (v : Val) : Prop :=
  ∃ s m₀ blk x, c = .int 1 s ∧ Load m c al p b off m₀ .undef ∧ m.blocks b = some blk ∧ blk.regLike = false ∧
    blk.contents off = .undef ∧ m' = m₀.update b (setBytes blk off [.int x]) ∧ v = .int (intOfBytes s [x])

/-- A wide read's pick (`Mem.LoadV.wide`): the indeterminate bytes
written (`PickAt`), then a `Load` of the bytes; the `Load` before the
pick checks the access. -/
def WideOf (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b off : Nat) (m' : Mem) (v : Val) : Prop :=
  ∃ m₁ v₁ xs m₀, c.wide = true ∧ Load m c al p b off m₁ v₁ ∧ xs.length = c.size ∧ PickAt m b off xs m₀ ∧
    Load m₀ c al p b off m' v

/-- A `Load` that is not a pick: of a byte a character read does not
pick (a `register`-like object's, or one that is not `.undef`), or not
of an indeterminate character; and, at a wide chunk, not partly
indeterminate, or of a `register`-like object, or of bytes none of which
is `.undef`. -/
def NoPick (m : Mem) (c : Chunk) (b off : Nat) (v : Val) : Prop :=
  (∀ s, c = .int 1 s → v = .undef → ∃ blk, m.blocks b = some blk ∧ (blk.regLike = true ∨ blk.contents off ≠ .undef)) ∧
    (c.wide = true → v.Indet → ∃ blk, m.blocks b = some blk ∧
      (blk.regLike = true ∨ ∀ i, i < c.size → blk.contents (off + i) ≠ .undef))

theorem loadV_cases {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) :
    (Load m c al p b off m' v ∧ NoPick m c b off v) ∨ PickOf m c al p b off m' v ∨
      WideOf m c al p b off m' v := by
  cases h with
  | char h =>
    cases h with
    | load h hv => exact .inl ⟨h, fun _ _ e => absurd e hv, fun e => by simp [Chunk.wide] at e⟩
    | regLike h hb hr => exact .inl ⟨h, fun _ _ _ => ⟨_, hb, .inl hr⟩, fun e => by simp [Chunk.wide] at e⟩
    | undef h hb hu => exact .inl ⟨h, fun _ _ _ => ⟨_, hb, .inr hu⟩, fun e => by simp [Chunk.wide] at e⟩
    | pick h hb hr hu => exact .inr (.inl ⟨_, _, _, _, rfl, h, hb, hr, hu, rfl, rfl⟩)
  | wide hc h₁ hx hp h => exact .inr (.inr ⟨_, _, _, _, hc, h₁, hx, hp, h⟩)
  | other hc h hw => exact .inl ⟨h, fun s e => absurd e (hc s), hw⟩

/-- A `Load` that is not a pick is a `LoadV`. -/
theorem LoadV.ofNoPick {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) (hn : NoPick m c b off v) : LoadV m c al p b off m' v := by
  by_cases hc : ∃ s, c = .int 1 s
  · obtain ⟨s, rfl⟩ := hc
    by_cases hv : v = .undef
    · subst hv
      obtain ⟨blk, hb, hr | hu⟩ := hn.1 s rfl rfl
      · exact .char (.regLike h hb hr)
      · exact .char (.undef h hb hu)
    · exact .char (.load h hv)
  · exact .other (fun s e => hc ⟨s, e⟩) h hn.2

/-- Every `LoadV` is its `Load`; or a `Load` into `m₀` followed by a
write of bytes `bs` (as many as the chunk's) over the block read, as it
is in `m₀` (a character's pick); or a write of such bytes over the block
read, as it is in `m`, followed by a `Load` (a wide pick), whose access
a `Load` from `m` checks: the frame of a pick. -/
theorem loadV_frame {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) :
    Load m c al p b off m' v ∨
      (∃ m₀ v₀ blk bs, Load m c al p b off m₀ v₀ ∧ m₀.blocks b = some blk ∧
        m' = m₀.update b (setBytes blk off bs) ∧ bs.length = c.size) ∨
      ∃ m₁ v₁ blk bs v₀, Load m c al p b off m₁ v₁ ∧ m.blocks b = some blk ∧ bs.length = c.size ∧
        Load (m.update b (setBytes blk off bs)) c al p b off m' v₀ := by
  rcases loadV_cases h with ⟨h, -⟩ | ⟨s, m₀, blk, x, rfl, hl, hb, -, hu, rfl, -⟩ |
      ⟨m₁, v₁, xs, m₀, -, hl₁, hx, hp, hl⟩
  · exact .inl h
  · obtain ⟨rfl, hb₀⟩ := pick_mem hl hb hu
    exact .inr (.inl ⟨_, _, _, _, hl, hb₀, rfl, rfl⟩)
  · cases hp with
    | mk hb _ _ _ =>
      refine .inr (.inr ⟨_, _, _, _, _, hl₁, hb, ?_, hl⟩)
      rw [fillUndef_length (by simp [getBytes, hx])]; simp [getBytes, hx]

/-- A wide chunk is not a byte's. -/
theorem Chunk.isByte_of_wide {c : Chunk} (hw : c.wide = true) : c.isByte = false := by
  cases c with
  | int n s => simp [Chunk.wide] at hw; simp [Chunk.isByte, Chunk.size]; omega
  | flt f => cases f <;> rfl
  | cplx f => cases f <;> rfl
  | ptr | fnPtr => rfl
  | _ => simp [Chunk.wide] at hw

/-- A `Load` at a wide chunk is never `.undef`: an indeterminate wide
read is `mixed` (`Decode.indet`), so `LoadV.other`'s `Val.Indet` premise
is about `mixed` only. -/
theorem load_wide_ne_undef {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : m.Load c al p b off m' v) (hw : c.wide = true) : v ≠ .undef := by
  cases h with
  | mk _ _ hd =>
    generalize getBytes _ _ _ = bs at hd
    cases hd with
    | indet => simp [Chunk.isByte_of_wide hw]
    | int => simp
    | bool => simp
    | @flt f => cases f <;> simp [fltOfBytes]
    | @cplx f => cases f <;> simp [cplxOfBytes]
    | ptrWhole | ptrInts | ptrIndet | fnWhole | fnInts | fnIndet => simp

/-- A `Load` at a chunk other than a character's, of a value that is not
partly indeterminate, is a `LoadV` (at a wide chunk a `Load` is never
`.undef`, `load_wide_ne_undef`). -/
theorem LoadV.ofNonChar {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) (hc : ∀ s, c ≠ .int 1 s) (hm : ∀ bs, v ≠ .mixed bs := by simp) :
    LoadV m c al p b off m' v :=
  .other hc h fun hw hi => by
    cases v with
    | undef => exact absurd rfl (load_wide_ne_undef h hw)
    | mixed bs => exact absurd rfl (hm bs)
    | _ => simp [Val.Indet] at hi

/-- A `Load` at a chunk whose read picks nothing (`Chunk.picks`) is a
`LoadV`. -/
theorem LoadV.ofNonPick {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) (hc : c.picks = false) : LoadV m c al p b off m' v :=
  .other (fun s e => by subst e; simp [Chunk.picks] at hc) h fun e => by
    cases c <;> simp_all [Chunk.picks, Chunk.wide]

/-- A `LoadV` at a chunk whose read picks nothing (`Chunk.picks`) is a
`Load`. -/
theorem LoadV.load_of_nonPick {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) (hc : c.picks = false) : Load m c al p b off m' v := by
  rcases loadV_cases h with ⟨h, -⟩ | ⟨s, -, -, -, rfl, -⟩ | ⟨-, -, -, -, hw, -⟩
  · exact h
  · simp [Chunk.picks] at hc
  · cases c <;> simp_all [Chunk.picks, Chunk.wide]

/-- A `LoadV` at a chunk that is neither a character's nor wide
(`Chunk.wide = false`: `_Bool` and the pointer chunks) is a `Load`,
whatever its value (`mixed` included). -/
theorem LoadV.load_of_nonChar {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) (hc : ∀ s, c ≠ .int 1 s) (hw : c.wide = false) :
    Load m c al p b off m' v := by
  rcases loadV_cases h with ⟨h, -⟩ | ⟨s, -, -, -, rfl, -⟩ | ⟨-, -, -, -, hw', -⟩
  · exact h
  · exact absurd rfl (hc s)
  · rw [hw] at hw'; cases hw'

/-- A `Load` of a byte not stored as `.undef`, at a chunk that is not
wide, is a `LoadV`: no pick. -/
theorem LoadV.ofLoadSet {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val} {blk : Block}
    (h : Load m c al p b off m' v) (hb : m.blocks b = some blk) (hu : blk.contents off ≠ .undef)
    (hw : c.wide = false := by rfl) : LoadV m c al p b off m' v := by
  by_cases hc : ∃ s, c = .int 1 s
  · obtain ⟨s, rfl⟩ := hc
    by_cases hv : v = .undef
    · subst hv; exact .char (.undef h hb hu)
    · exact .char (.load h hv)
  · exact .other (fun s e => hc ⟨s, e⟩) h fun e => by rw [hw] at e; cases e

/-- A `LoadV` is its `Load`, a pick of a byte stored as `.undef`, or a
wide pick (`Chunk.wide`), whose access a `Load` checks. -/
theorem LoadV.load_or_pick {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) :
    Load m c al p b off m' v ∨
      (∃ blk m₀, m.blocks b = some blk ∧ blk.contents off = .undef ∧ Load m c al p b off m₀ .undef) ∨
      ∃ m₀ v₀, c.wide = true ∧ Load m c al p b off m₀ v₀ := by
  cases h with
  | other _ h => exact .inl h
  | wide hc h => exact .inr (.inr ⟨_, _, hc, h⟩)
  | char h =>
    cases h with
    | load h _ | regLike h _ _ | undef h _ _ => exact .inl h
    | pick h hb _ hu => exact .inr (.inl ⟨_, _, hb, hu, h⟩)

/-- Revealing addresses keeps every block but for its address. -/
theorem RevealMore.fields {m m₁ : Mem} (h : RevealMore m m₁) :
    ∀ {b blk}, m.blocks b = some blk → ∃ blk', m₁.blocks b = some blk' ∧ { blk' with addr := blk.addr } = blk := by
  induction h with
  | refl => exact fun hb => ⟨_, hb, rfl⟩
  | @step _ _ _ b' _ hr _ ih =>
    intro b blk hb
    cases hr with
    | known => exact ih hb
    | fresh hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        obtain ⟨blk', h1, h2⟩ := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact ⟨blk', h1, by simpa using congrArg (fun x : Block => { x with addr := blk.addr }) h2⟩
      · exact ih (by simp [Mem.update, hbb, hb])
  | dead hr _ ih =>
    intro b blk hb
    cases hr with
    | @fresh b' _ _ _ _ hb' =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb'; cases hb'
        obtain ⟨blk', h1, h2⟩ := @ih b _ (by simp only [Mem.update, ↓reduceIte]; try exact rfl)
        exact ⟨blk', h1, by simpa using congrArg (fun x : Block => { x with addr := blk.addr }) h2⟩
      · exact ih (by simp [Mem.update, hbb, hb])
    | _ => exact ih hb

/-- A pick (`PickAt`) after revealing addresses is of bytes indeterminate
before: the block is not register-like and one of the bytes is `.undef`. -/
theorem RevealMore.pickAt {m m₀ m₁ : Mem} {b off : Nat} {xs : List (BitVec 8)} {blk : Block}
    (h : RevealMore m m₀) (hb : m.blocks b = some blk) (hp : PickAt m₀ b off xs m₁) :
    blk.regLike = false ∧ ∃ i, i < xs.length ∧ blk.contents (off + i) = .undef := by
  obtain ⟨blk', hb', he⟩ := h.fields hb
  cases hp with
  | mk hb₀ _ hr hex =>
    rw [hb'] at hb₀; cases hb₀
    have hc : blk.contents = blk'.contents := by rw [← he]
    have hl : blk.regLike = blk'.regLike := by rw [← he]
    exact ⟨hl ▸ hr, hc ▸ hex⟩

theorem mapM_none_of_mem {α β : Type} (g : α → Option β) {a : α} (hg : g a = none) :
    ∀ {l : List α}, a ∈ l → l.mapM g = none
  | x :: l, h => by
    rw [List.mapM_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hg]; rfl
    · rw [mapM_none_of_mem g hg h]; cases g x <;> rfl

/-- A bare `Load` at a wide chunk of bytes one of which is `.undef` (the
read before a pick; `LoadV.wide` of the same bytes may give a
determinate value) reads a partly indeterminate value. -/
theorem load_undef_mixed {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val} {blk : Block}
    {i : Nat} (h : m.Load c al p b off m' v) (hw : c.wide = true) (hb : m.blocks b = some blk) (hi : i < c.size)
    (hu : blk.contents (off + i) = .undef) : ∃ bs, v = .mixed bs := by
  cases h with
  | mk _ hb' hd =>
    rw [hb] at hb'; cases hb'
    have hmem : blk.contents (off + i) ∈ getBytes blk off c.size := by
      simp only [getBytes, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
    have hnone : ∀ m₁, intBytes m₁ (getBytes blk off c.size) = none := fun m₁ => by
      unfold intBytes
      rw [mapM_none_of_mem (intByte m₁) (by rw [hu]; rfl) hmem]
    have hbyte : c.isByte = false := Chunk.isByte_of_wide hw
    cases hd with
    | indet => simp only [hbyte]; exact ⟨_, rfl⟩
    | int _ hi' => rw [hnone] at hi'; cases hi'
    | bool _ hi' => rw [hnone] at hi'; cases hi'
    | flt _ hi' => rw [hnone] at hi'; cases hi'
    | cplx _ hi' => rw [hnone] at hi'; cases hi'
    | ptrInts _ _ hi' => rw [hnone] at hi'; cases hi'
    | fnInts _ _ hi' => rw [hnone] at hi'; cases hi'
    | ptrIndet => exact ⟨_, rfl⟩
    | fnIndet => exact ⟨_, rfl⟩
    | ptrWhole hw' | fnWhole hw' =>
      exfalso
      have hm : ∀ q j, (.frag q j : AByte) ≠ .undef := by intro q j h; cases h
      unfold wholePtr at hw'
      split at hw'
      · rename_i q rest heq
        split at hw'
        · rename_i heq2
          rw [heq2] at hmem
          simp only [List.mem_map, List.mem_range] at hmem
          obtain ⟨j, -, hj⟩ := hmem
          rw [hu] at hj; exact hm _ _ hj
        · cases hw'
      · cases hw'

/-- **Every read of an indeterminate wide scalar picks**: at a wide chunk,
where the read resolves to one place only and one byte of the range is
`.undef` in a block that is not register-like, each result of
`LoadV` is a pick (`LoadV.wide`): a `Load` from the block with the
`.undef` bytes filled from some `xs`. -/
theorem LoadV.wide_inv {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val} {blk : Block} {i : Nat}
    (h : LoadV m c al p b off m' v) (hc : c.wide = true) (hb : m.blocks b = some blk) (hr : blk.regLike = false)
    (hi : i < c.size) (hu : blk.contents (off + i) = .undef) :
    ∃ xs : List (BitVec 8), xs.length = c.size ∧
      Load (m.update b (setBytes blk off (fillUndef (getBytes blk off c.size) xs))) c al p b off m' v := by
  cases h with
  | char h => simp [Chunk.wide] at hc
  | wide _ _ hx hp hl =>
    cases hp with
    | mk hb' _ _ _ =>
      rw [hb] at hb'; cases hb'
      exact ⟨_, hx, hx ▸ hl⟩
  | other _ hl hw =>
    obtain ⟨bs, rfl⟩ := load_undef_mixed hl hc hb hi hu
    obtain ⟨blk', hb', hc'⟩ := hw hc trivial
    rw [hb] at hb'; cases hb'
    rcases hc' with hc' | hc'
    · rw [hr] at hc'; cases hc'
    · exact absurd hu (hc' i hi)

end VerifiedCC.C.Mem
