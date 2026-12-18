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

/-- A character read's pick of an indeterminate byte: a `Load` of
`.undef` into `m₀`, then the byte written. -/
def PickOf (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b off : Nat) (m' : Mem) (v : Val) : Prop :=
  ∃ s m₀ blk x, c = .int 1 s ∧ Load m c al p b off m₀ .undef ∧ m.blocks b = some blk ∧ blk.regLike = false ∧
    blk.contents off = .undef ∧ m' = m₀.update b (setBytes blk off [.int x]) ∧ v = .int (intOfBytes s [x])

/-- A `Load` that is not a pick: of a byte a character read does not
pick (a `register`-like object's, or one that is not `.undef`), or not
of an indeterminate character. -/
def NoPick (m : Mem) (c : Chunk) (b off : Nat) (v : Val) : Prop :=
  ∀ s, c = .int 1 s → v = .undef → ∃ blk, m.blocks b = some blk ∧ (blk.regLike = true ∨ blk.contents off ≠ .undef)

theorem loadV_cases {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) :
    (Load m c al p b off m' v ∧ NoPick m c b off v) ∨ PickOf m c al p b off m' v := by
  cases h with
  | char h =>
    cases h with
    | load h hv => exact .inl ⟨h, fun _ _ e => absurd e hv⟩
    | regLike h hb hr => exact .inl ⟨h, fun _ _ _ => ⟨_, hb, .inl hr⟩⟩
    | undef h hb hu => exact .inl ⟨h, fun _ _ _ => ⟨_, hb, .inr hu⟩⟩
    | pick h hb hr hu => exact .inr ⟨_, _, _, _, rfl, h, hb, hr, hu, rfl, rfl⟩
  | other hc h => exact .inl ⟨h, fun s e => absurd e (hc s)⟩

/-- A `Load` that is not a pick is a `LoadV`. -/
theorem LoadV.ofNoPick {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) (hn : NoPick m c b off v) : LoadV m c al p b off m' v := by
  by_cases hc : ∃ s, c = .int 1 s
  · obtain ⟨s, rfl⟩ := hc
    by_cases hv : v = .undef
    · subst hv
      obtain ⟨blk, hb, hr | hu⟩ := hn s rfl rfl
      · exact .char (.regLike h hb hr)
      · exact .char (.undef h hb hu)
    · exact .char (.load h hv)
  · exact .other (fun s e => hc ⟨s, e⟩) h

/-- A `Load` at a chunk other than a character's is a `LoadV`. -/
theorem LoadV.ofNonChar {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) (hc : ∀ s, c ≠ .int 1 s) : LoadV m c al p b off m' v :=
  .other hc h

/-- A `LoadV` at a chunk other than a character's is a `Load`. -/
theorem LoadV.load_of_nonChar {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) (hc : ∀ s, c ≠ .int 1 s) : Load m c al p b off m' v := by
  rcases loadV_cases h with ⟨h, -⟩ | ⟨s, -, -, -, rfl, -⟩
  · exact h
  · exact absurd rfl (hc s)

/-- A `Load` of a byte not stored as `.undef` is a `LoadV`: no pick. -/
theorem LoadV.ofLoadSet {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val} {blk : Block}
    (h : Load m c al p b off m' v) (hb : m.blocks b = some blk) (hu : blk.contents off ≠ .undef) :
    LoadV m c al p b off m' v := by
  by_cases hc : ∃ s, c = .int 1 s
  · obtain ⟨s, rfl⟩ := hc
    by_cases hv : v = .undef
    · subst hv; exact .char (.undef h hb hu)
    · exact .char (.load h hv)
  · exact .other (fun s e => hc ⟨s, e⟩) h

/-- A `LoadV` is its `Load`, or a pick of a byte stored as `.undef`. -/
theorem LoadV.load_or_pick {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) :
    Load m c al p b off m' v ∨
      ∃ blk m₀, m.blocks b = some blk ∧ blk.contents off = .undef ∧ Load m c al p b off m₀ .undef := by
  cases h with
  | other _ h => exact .inl h
  | char h =>
    cases h with
    | load h _ | regLike h _ _ | undef h _ _ => exact .inl h
    | pick h hb _ hu => exact .inr ⟨_, _, hb, hu, h⟩

/-- A `LoadV` whose value is not an integer is a `Load`: a pick's value
is an integer. -/
theorem LoadV.load_of_notInt {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) (hv : ∀ i, v ≠ .int i) : Load m c al p b off m' v := by
  rcases loadV_cases h with ⟨h, -⟩ | h
  · exact h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := h
    exact absurd he (hv _)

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

end VerifiedCC.C.Mem
