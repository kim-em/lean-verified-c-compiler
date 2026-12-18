/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# A pointer's bytes rewritten through a character view (issue #440)

Definitions-only tests of the memory model (`VerifiedCC.C.Mem`) for the
character views of pointer storage that docs/C-SEMANTICS.md discusses
under *Byte, member and union views through converted pointers*. With
`int x; int *p = &x; unsigned char *v = (unsigned char *)&p;`, where `x`
has a revealed address but has not been exposed:

* `v[7] = v[7]` keeps `*p` defined: the character read of the
  pointer's fragment exposes `x` (`char_read_exposes`; `Mem.ExposeFrags`,
  TS 6010: a non-pointer read of a pointer's representation), the store
  writes an integer byte in its place (`char_store`), and the
  pointer-typed reload of the 8 bytes, no longer one pointer's fragments
  in order, is the integer-to-pointer conversion of their value
  (`Mem.Decode.ptrInts`), which finds the exposed `x`
  (`charcopy_keeps_access`, `Mem.IntToPtr.one`);
* `v[7] = 0` with no read (`char_store`), the same byte value, gives a
  pointer with empty provenance (`charwrite_no_access`,
  `addr_no_access`): nothing
  exposed `x`. This is the DR 260 reading, which TS 6010 adopts: two
  bitwise identical pointers need not be the same value, so the program
  is not less defined than C17 (docs/C-SEMANTICS.md, *Byte, member and
  union views through converted pointers*);
* every decode of integer bytes as a pointer makes a fresh ambiguity
  (`ptrInts_amb_fresh`), and `Mem.SameObj` has no rule for two distinct
  ambiguities (`sameObj_distinct_amb_none`), so `*slot < *slot`, two
  loads of a pointer's integer bytes at the boundary of two adjacent
  exposed objects, is undefined (#440).
-/

namespace VerifiedCC.C.SemTestsPtrBytes

open VerifiedCC.C

/-- `int x`, block 0: revealed at `0x1000`, exposed when `exp`. -/
def xBlk (exp : Bool) : Block :=
  { size := 4, align := 4, contents := fun _ => .int 0, alive := true, addr := some 0x1000,
    exposed := exp, born := 0, died := none, volatile := [] }

/-- `int *p`, block 1, holding the bytes `c`. -/
def pBlk (c : Nat → AByte) : Block :=
  { size := 8, align := 8, contents := c, alive := true, addr := none, exposed := false, born := 1,
    died := none, volatile := [] }

/-- The bytes of `p = &x`: the 8 fragments of the pointer. -/
def pFrags : Nat → AByte := fun i => .frag (.blk 0 0) i

def pm (x : Block) (c : Nat → AByte) : Mem :=
  { blocks := fun b => if b = 0 then some x else if b = 1 then some (pBlk c) else none,
    next := 2, clock := 2, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem liveX (x : Bool) (c : Nat → AByte) : Mem.LivePtr (pm (xBlk x) c) (.blk 0 0) := ⟨_, rfl, rfl⟩

/-- The memory before: `x` not exposed, `p` holding `&x`. -/
def m₀ : Mem := pm (xBlk false) pFrags

/-- After `v[7]` is read: `x` exposed. -/
def m₁ : Mem := pm (xBlk true) pFrags

/-- `p`'s bytes after a store of the integer byte 0 at `v[7]`. -/
def pStored : Nat → AByte := fun j => if j = 7 then .int 0 else pFrags j

/-- The fragment `v[7]`, read as `unsigned char`, is the high byte of
`x`'s address, 0, and exposes `x`. -/
theorem char_read_exposes : m₀.Load (.int 1 false) 1 (.blk 1 7) 1 7 m₁ (.int 0) := by
  have hm : m₁ = m₀.update 0 { xBlk false with exposed := true } := by
    simp only [m₁, m₀, pm, Mem.update]; congr; funext b; split <;> simp_all [xBlk]
  rw [hm]
  refine .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  show Mem.Decode m₀ (.int 1 false) [.frag (.blk 0 0) 7] _ (.int 0)
  have hE : Mem.ExposeFrags m₀ [.frag (.blk 0 0) 7] (m₀.update 0 { xBlk false with exposed := true }) :=
    .fragLive (liveX _ _) (.blk (blk := xBlk false) rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  exact .int (ints := [0]) hE rfl

/-- The store of the byte 0 at `v[7]`, whether or not `x` is exposed:
after the read, the store of `v[7] = v[7]` (`e = true`); with no read,
`v[7] = 0` (`e = false`). -/
theorem char_store (e : Bool) :
    (pm (xBlk e) pFrags).Store (.int 1 false) 1 (.blk 1 7) (.int 0) 1 7 (pm (xBlk e) pStored) := by
  have hm : pm (xBlk e) pStored = (pm (xBlk e) pFrags).update 1 (Mem.setBytes (pBlk pFrags) 7 [.int 0]) := by
    simp only [pm, Mem.update]; congr; funext b
    by_cases h0 : b = 0
    · subst h0; simp
    · by_cases h1 : b = 1
      · subst h1; simp only [pBlk, Mem.setBytes]
        simp only [show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true]
        congr; funext j; by_cases hj : j = 7
        · subst hj; rfl
        · simp [pStored, hj]; intro h; omega
      · simp [h0, h1]
  rw [hm]
  exact .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl rfl rfl

/-- `x` is a candidate of the address `0x1000` once exposed. -/
theorem x_cand : Mem.Cand (pm (xBlk true) pStored) 0x1000 0 (xBlk true) 0x1000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- `x` is the only candidate of the address `0x1000` once exposed. -/
theorem x_only_cand (b : BlockId) (blk : Block) (a : Nat) :
    Mem.Cand (pm (xBlk true) pStored) 0x1000 b blk a → b = 0 := by
  rintro ⟨hb, -, -, -, ha, -⟩
  by_cases h0 : b = 0
  · exact h0
  · by_cases h1 : b = 1
    · subst h1; simp [pm] at hb; subst hb; simp [pBlk] at ha
    · simp [pm, h0, h1] at hb

/-- The integer value of `p`'s bytes, converted to a pointer, is `&x`. -/
theorem cast_x : (pm (xBlk true) pStored).IntToPtr (BitVec.ofNat 64 (natOfBytes [0, 0x10, 0, 0, 0, 0, 0, 0]))
    (.blk 0 0) :=
  Mem.IntToPtr.one (v := BitVec.ofNat 64 0x1000) x_cand x_only_cand

/-- **`v[7] = v[7]` keeps `*p` defined.** After the read and the store,
`p` reloads as `&x` (`Mem.Decode.ptrInts`, `Mem.IntToPtr.one`), and `*p`
reads `x`. -/
theorem charcopy_keeps_access :
    (pm (xBlk true) pStored).Load .ptr 8 (.blk 1 0) 1 0 (pm (xBlk true) pStored).bumpAmb (.ptr (.blk 0 0)) ∧
      Mem.Resolve (pm (xBlk true) pStored).bumpAmb (.blk 0 0) 4 4 0 0 := by
  refine ⟨.mk (.blk rfl rfl rfl (by decide) ?_) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) ?_ rfl
      cast_x), ?_⟩
  · intro pl hc
    have h := (hc.1 1 _ rfl).1
    simpa [Mem.locOf, pBlk] using h
  · show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
    exact .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <| .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <|
      .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <| .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <|
      .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <| .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <|
      .fragLive (liveX _ _) (.blk (.known rfl rfl rfl)) <| .other (fun _ _ h => by cases h) .nil
  · refine .blk rfl rfl rfl (by decide) ?_
    intro pl hc
    have h := (hc.1 0 _ rfl).1
    simpa [Mem.locOf, xBlk] using h

/-! ### A store with no read -/

/-- `RevealPtr` exposes nothing. -/
theorem revealPtr_exposed {m m' : Mem} {q : Ptr} (h : Mem.RevealPtr m q m') (b : BlockId) :
    (m'.blocks b).map (·.exposed) = (m.blocks b).map (·.exposed) := by
  cases h with
  | blk hv | amb hv =>
    cases hv with
    | known => rfl
    | fresh hb =>
      simp only [Mem.update]; split
      · subst_vars; rw [hb]; rfl
      · rfl
  | addr => rfl

/-- `RevealPtr` keeps the ambiguity counter. -/
theorem revealPtr_ambNext {m m' : Mem} {q : Ptr} (h : Mem.RevealPtr m q m') : m'.ambNext = m.ambNext := by
  cases h with
  | blk hv | amb hv => cases hv <;> rfl
  | addr => rfl

/-- `RevealFrags` exposes nothing. -/
theorem revealFrags_exposed {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') (b : BlockId) :
    (m'.blocks b).map (·.exposed) = (m.blocks b).map (·.exposed) := by
  induction h with
  | nil => rfl
  | fragLive _ hr _ ih =>
    rw [ih]; exact revealPtr_exposed hr b
  | fragDead _ _ ih => exact ih
  | other _ _ ih => exact ih

/-- **`v[7] = 0` with no read leaves `*p` undefined.** The store is of
the byte `v[7]` holds, but nothing exposed `x`: every pointer the 8 bytes
reload as has empty provenance. -/
theorem charwrite_no_access (b : BlockId) (off : Nat) (m' : Mem) (q : Ptr) :
    (pm (xBlk false) pStored).Load .ptr 8 (.blk 1 0) b off m' (.ptr q) → ∃ a, q = .addr a := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.blk 1 0) _ _ _ _ at hR
  cases hR
  simp only [pm, show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true, Option.some.injEq] at hb
  subst hb
  generalize hv : Val.ptr q = v at hD
  cases hD with
  | ptrWhole hw =>
    have h : Mem.wholePtr (Mem.getBytes (pBlk pStored) 0 8) = none := by decide
    rw [show Chunk.ptr.size = 8 from rfl, h] at hw; cases hw
  | ptrInts _ hr _ hi =>
    cases hv
    cases hi with
    | none => exact ⟨_, rfl⟩
    | @one b' _ _ hc _ =>
      obtain ⟨hb', -, -, hx, -⟩ := hc
      have := revealFrags_exposed hr b'
      rw [hb'] at this
      by_cases h0 : b' = 0
      · subst h0; simp [pm, Mem.commit, xBlk] at this; simp [this] at hx
      · by_cases h1 : b' = 1
        · subst h1; simp [pm, Mem.commit, pBlk] at this; simp [this] at hx
        · simp [pm, Mem.commit, h0, h1] at this
    | @two b' _ _ _ _ _ _ hc _ _ _ =>
      obtain ⟨hb', -, -, hx, -⟩ := hc
      have := revealFrags_exposed hr b'
      rw [hb'] at this
      by_cases h0 : b' = 0
      · subst h0; simp [pm, Mem.commit, xBlk] at this; simp [this] at hx
      · by_cases h1 : b' = 1
        · subst h1; simp [pm, Mem.commit, pBlk] at this; simp [this] at hx
        · simp [pm, Mem.commit, h0, h1] at this
  | ptrIndet => cases hv
  | indet hc => exact absurd rfl hc

/-- A pointer with empty provenance accesses nothing (`Mem.Resolve`). -/
theorem addr_no_access (m : Mem) (a : BitVec 64) (n al : Nat) (b : BlockId) (off : Nat) :
    ¬ Mem.Resolve m (.addr a) n al b off := nofun

/-! ### Two decodes of one pointer's integer bytes -/

/-- `RevealFrags` keeps the ambiguity counter. -/
theorem revealFrags_ambNext {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') :
    m'.ambNext = m.ambNext := by
  induction h with
  | nil => rfl
  | fragLive _ hr _ ih =>
    rw [ih]; exact revealPtr_ambNext hr
  | fragDead _ _ ih => exact ih
  | other _ _ ih => exact ih

/-- Each decode of bytes as an ambiguous pointer gives it the next
ambiguity and moves the counter on: two loads of the same integer bytes
are two distinct ambiguities. -/
theorem ptrInts_amb_fresh {m m' : Mem} {bs : List AByte} {b₁ b₂ i : Nat}
    (h : Mem.Decode m .ptr bs m' (.ptr (.amb b₁ b₂ i))) (hw : Mem.wholePtr bs = none) :
    i = m.ambNext ∧ m'.ambNext = m.ambNext + 1 := by
  generalize hv : Val.ptr (.amb b₁ b₂ i) = v at h
  cases h with
  | ptrWhole hw' => rw [hw] at hw'; cases hw'
  | ptrInts _ hr _ hi =>
    cases hi with
    | none => cases hv
    | one => cases hv
    | two =>
      cases hv
      exact ⟨revealFrags_ambNext hr, by simp [Mem.bumpAmb, revealFrags_ambNext hr]⟩
  | ptrIndet => cases hv
  | indet hc => exact absurd rfl hc

/-- **No relational comparison of two distinct ambiguities** (#440): two
ambiguous pointers with the same candidates but distinct ambiguities are
not in one object for `Mem.SameObj`, so `*slot < *slot` and `*slot -
*slot` are undefined. -/
theorem sameObj_distinct_amb_none (m m' : Mem) (b₁ b₂ i j : Nat) (hij : i ≠ j) (b : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.amb b₁ b₂ i) (.amb b₁ b₂ j) m' b o₁ o₂ := by
  intro h
  cases h
  exact hij rfl

end VerifiedCC.C.SemTestsPtrBytes
