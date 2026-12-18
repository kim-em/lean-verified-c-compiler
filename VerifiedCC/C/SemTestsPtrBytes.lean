/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# A pointer's bytes rewritten through a character view (issue #440)

Definitions-only tests of the memory model (`VerifiedCC.C.Mem`) for the
character views of pointer storage that docs/C-SEMANTICS.md discusses
under *Byte, member and union views through converted pointers*. The
fixture is `int x = 0; int *p = &x; unsigned char *v = (unsigned char
*)&p;`, all automatic, writable and not volatile: `x` (block 0) has
been revealed at `0x1000`, an assumption of the fixture, but not
exposed, and no other object is a candidate of that address; `p`
(block 1) holds the 8 fragments of `&x`.

* `v[7] = v[7]` keeps `*p` defined. The character read of the
  fragment exposes `x` and reads 0, the high byte of its address, in
  every execution (`char_read_exposes`, `char_read_every`;
  `Mem.ExposeFrags`, TS 6010: a non-pointer read of a pointer's
  representation); the store writes the integer byte 0 in its place
  (`char_store`); the pointer-typed reload of the 8 bytes, no longer one
  pointer's fragments in order, is the integer-to-pointer conversion of
  their value (`Mem.Decode.ptrInts`), which finds the exposed `x`, the
  only candidate, in every execution (`charcopy_keeps_access`,
  `charcopy_reload_every`, `Mem.IntToPtr.one`); and `*p` reads 0
  (`charcopy_deref`).
* `v[7] = 0` with no read, the same byte value (`char_store`), reloads
  `p` as the address `0x1000` with empty provenance, in every execution
  (`charwrite_reload`, `charwrite_no_access`), and `*p` accesses nothing
  (`addr_no_access`): nothing exposed `x`, so the address has no
  candidate. This is the DR 260 reading, which TS 6010 adopts: bitwise
  identical pointers need not be the same value, so the program is not
  less defined than C17 (docs/C-SEMANTICS.md, *Byte, member and union
  views through converted pointers*).
* At the boundary of two adjacent exposed objects (`y`, block 2, just
  below `x`), a decode of the address's integer bytes as a pointer is an
  ambiguity between them, and each decode gets a fresh one
  (`ptrInts_amb_fresh`): two loads of `p`, holding the integer bytes of
  `0x1000` or the bytes `v[7] = v[7]` left, give two distinct
  ambiguities, which `Mem.norm` keeps, and `Mem.SameObj` relates neither
  pair (`boundary_two_loads_ints`, `boundary_two_loads_stored`,
  `sameObj_distinct_amb_none`), so `*slot < *slot` and `p <= p` there
  are undefined (#440). Nor does it relate two ambiguities that share
  only one candidate (`sameObj_shared_amb_none`).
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

/-- `m₁` is `m₀` with `x` exposed. -/
theorem m₁_eq : m₁ = m₀.update 0 { xBlk false with exposed := true } := by
  simp only [m₁, m₀, pm, Mem.update]; congr; funext b; split <;> simp_all [xBlk]

/-- The fragment `v[7]`, read as `unsigned char`, is the high byte of
`x`'s address, 0, and exposes `x`. -/
theorem char_read_exposes : m₀.Load (.int 1 false) 1 (.blk 1 7) 1 7 m₁ (.int 0) := by
  rw [m₁_eq]
  refine .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  show Mem.Decode m₀ (.int 1 false) [.frag (.blk 0 0) 7] _ (.int 0)
  have hE : Mem.ExposeFrags m₀ [.frag (.blk 0 0) 7] (m₀.update 0 { xBlk false with exposed := true }) :=
    .fragLive (liveX _ _) (.blk (blk := xBlk false) rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  exact .int (ints := [0]) hE rfl

/-- Reading the fragment exposes `x` in every execution. -/
theorem expose_frag7 {m' : Mem} (h : Mem.ExposeFrags m₀ [.frag (.blk 0 0) 7] m') : m' = m₁ := by
  rw [m₁_eq]
  cases h with
  | fragLive _ hp hn =>
    change Mem.PtrToInt m₀ (.blk 0 0) _ _ at hp
    cases hn
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hr hb2 =>
        cases hr with
        | known => simp only [m₀, pm, ite_true, Option.some.injEq] at hb2; subst hb2; rfl
        | fresh hb' _ ha' => simp [m₀, pm, xBlk] at hb'; subst hb'; simp at ha'
  | fragDead hl => exact absurd (liveX _ _) hl
  | other hne => exact absurd rfl (hne _ _)

/-- **Every** read of `v[7]` exposes `x` and reads 0. -/
theorem char_read_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    m₀.Load (.int 1 false) 1 (.blk 1 7) b off m' v → m' = m₁ ∧ v = .int 0 := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.blk 1 7) _ _ _ _ at hR
  cases hR
  simp only [m₀, pm, show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true, Option.some.injEq] at hb
  subst hb
  change Mem.Decode m₀ (.int 1 false) [.frag (.blk 0 0) 7] m' v at hD
  cases hD with
  | int hE hi =>
    have := expose_frag7 hE; subst this
    have h0 : Mem.intBytes m₁ [.frag (.blk 0 0) 7] = some [0] := rfl
    rw [h0] at hi; cases hi
    exact ⟨rfl, rfl⟩
  | indet _ _ hE hi =>
    have := expose_frag7 hE; subst this
    have h0 : Mem.intBytes m₁ [.frag (.blk 0 0) 7] = some [0] := rfl
    rw [h0] at hi; cases hi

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

/-- `p`'s storage is aligned to 8 in every placement. -/
theorem p_aligned (x : Block) (c : Nat → AByte) : Mem.Aligned (pm x c) (.blk 1 0) 8 := by
  intro pl hc
  have h := (hc.1 1 _ rfl).1
  simpa [Mem.locOf, pBlk] using h

/-- The bytes `v[7] = v[7]` leaves reveal nothing more: every fragment's
block, `x`, is already revealed. -/
theorem revealFrags_stored (x : Block) (hx : x.addr = some 0x1000) (hl : x.alive = true) :
    Mem.RevealFrags (pm x pStored) (Mem.getBytes (pBlk pStored) 0 8) (pm x pStored) := by
  have hL : Mem.LivePtr (pm x pStored) (.blk 0 0) := ⟨_, rfl, hl⟩
  show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
  exact .fragLive hL (.blk (.known rfl hl hx)) <| .fragLive hL (.blk (.known rfl hl hx)) <|
    .fragLive hL (.blk (.known rfl hl hx)) <| .fragLive hL (.blk (.known rfl hl hx)) <|
    .fragLive hL (.blk (.known rfl hl hx)) <| .fragLive hL (.blk (.known rfl hl hx)) <|
    .fragLive hL (.blk (.known rfl hl hx)) <| .other (fun _ _ h => by cases h) .nil

/-- **`v[7] = v[7]` keeps `*p` defined.** After the read and the store,
`p` reloads as `&x` (`Mem.Decode.ptrInts`, `Mem.IntToPtr.one`), which
resolves for the read of `x`. -/
theorem charcopy_keeps_access :
    (pm (xBlk true) pStored).Load .ptr 8 (.blk 1 0) 1 0 (pm (xBlk true) pStored).bumpAmb (.ptr (.blk 0 0)) ∧
      Mem.Resolve (pm (xBlk true) pStored).bumpAmb (.blk 0 0) 4 4 0 0 := by
  refine ⟨.mk (.blk rfl rfl rfl (by decide) (p_aligned _ _)) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) (revealFrags_stored _ rfl rfl) rfl
      cast_x), ?_⟩
  refine .blk rfl rfl rfl (by decide) ?_
  intro pl hc
  have h := (hc.1 0 _ rfl).1
  simpa [Mem.locOf, xBlk] using h

/-- And `*p` reads `x`'s value, 0. -/
theorem charcopy_deref :
    (pm (xBlk true) pStored).bumpAmb.Load (.int 4 true) 4 (.blk 0 0) 0 0
      (pm (xBlk true) pStored).bumpAmb (.int 0) :=
  .mk charcopy_keeps_access.2 rfl
    (.int (ints := [0, 0, 0, 0])
      (.other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
        .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil) rfl)

/-- A `RevealFrags` over fragments of pointers into revealed blocks
changes nothing. -/
theorem revealFrags_id {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m')
    (hk : ∀ p i, (.frag p i : AByte) ∈ bs →
      ∃ b o blk a, m.norm p = .blk b o ∧ m.blocks b = some blk ∧ blk.addr = some a) :
    m' = m := by
  induction h with
  | nil => rfl
  | @fragLive m m₁ m₂ p i bs _ hr _ ih =>
    obtain ⟨b, o, blk, a, hn, hb, ha⟩ := hk p i (by simp)
    rw [hn] at hr
    have h1 : m₁ = m := by
      cases hr with
      | blk hv =>
        cases hv with
        | known => rfl
        | fresh hb' _ ha' => rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'
    subst h1
    exact ih (fun p' i' hm => hk p' i' (by simp [hm]))
  | fragDead _ _ ih => exact ih (fun p' i' hm => hk p' i' (by simp [hm]))
  | other _ _ ih => exact ih (fun p' i' hm => hk p' i' (by simp [hm]))

/-- The fragments `v[7] = v[7]` or `v[7] = 0` leaves are all of `&x`. -/
theorem stored_frags (x : Block) (hx : x.addr = some 0x1000) (p : Ptr) (i : Nat)
    (h : (.frag p i : AByte) ∈ Mem.getBytes (pBlk pStored) 0 8) :
    ∃ b o blk a, (pm x pStored).norm p = .blk b o ∧ (pm x pStored).blocks b = some blk ∧ blk.addr = some a := by
  simp only [Mem.getBytes, List.mem_map, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  by_cases h7 : 0 + j = 7
  · simp [pBlk, pStored, h7] at hj
  · simp only [pBlk, pStored, pFrags, h7, ite_false, Spike.AByte.frag.injEq] at hj
    obtain ⟨rfl, -⟩ := hj
    exact ⟨0, 0, x, 0x1000, rfl, rfl, hx⟩

/-- **Every** reload of `p` after `v[7] = v[7]` is `&x`. -/
theorem charcopy_reload_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (pm (xBlk true) pStored).Load .ptr 8 (.blk 1 0) b off m' v → v = .ptr (.blk 0 0) := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.blk 1 0) _ _ _ _ at hR
  cases hR
  simp only [pm, show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true, Option.some.injEq] at hb
  subst hb
  change Mem.Decode (pm (xBlk true) pStored) .ptr (Mem.getBytes (pBlk pStored) 0 8) m' v at hD
  cases hD with
  | ptrWhole hw =>
    have h : Mem.wholePtr (Mem.getBytes (pBlk pStored) 0 8) = none := by decide
    rw [h] at hw; cases hw
  | ptrInts _ hr hi hc =>
    have := revealFrags_id hr (stored_frags _ rfl); subst this
    have h0 : Mem.intBytes (pm (xBlk true) pStored) (Mem.getBytes (pBlk pStored) 0 8) =
      some [0, 0x10, 0, 0, 0, 0, 0, 0] := rfl
    rw [h0] at hi; cases hi
    cases hc with
    | none hn => exact absurd x_cand (hn 0 _ _)
    | one hc' _ =>
      have := x_only_cand _ _ _ hc'; subst this
      obtain ⟨hb', -, -, -, ha, -⟩ := hc'
      simp only [pm, ite_true, Option.some.injEq] at hb'; subst hb'
      simp only [xBlk, Option.some.injEq] at ha; subst ha
      rfl
    | two hne hc₁ hc₂ => exact absurd ((x_only_cand _ _ _ hc₁).trans (x_only_cand _ _ _ hc₂).symm) hne
  | ptrIndet _ hr hi =>
    have := revealFrags_id hr (stored_frags _ rfl); subst this
    have h0 : Mem.intBytes (pm (xBlk true) pStored) (Mem.getBytes (pBlk pStored) 0 8) =
      some [0, 0x10, 0, 0, 0, 0, 0, 0] := rfl
    rw [h0] at hi; cases hi
  | indet hc => exact absurd rfl hc

/-! ### A store with no read -/

/-- With `x` unexposed, no object is a candidate of any address. -/
theorem no_cand (c : Nat → AByte) (v : Nat) (b : BlockId) (blk : Block) (a : Nat) :
    ¬ Mem.Cand (pm (xBlk false) c) v b blk a := by
  rintro ⟨hb, -, -, hx, ha, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [pm] at hb; subst hb; simp [xBlk] at hx
  · by_cases h1 : b = 1
    · subst h1; simp [pm] at hb; subst hb; simp [pBlk] at ha
    · simp [pm, h0, h1] at hb

/-- **`v[7] = 0` with no read reloads `p` as an address with empty
provenance**: the same bytes as after `v[7] = v[7]`, but nothing exposed
`x`. -/
theorem charwrite_reload :
    (pm (xBlk false) pStored).Load .ptr 8 (.blk 1 0) 1 0 (pm (xBlk false) pStored).bumpAmb (.ptr (.addr 0x1000)) :=
  .mk (.blk rfl rfl rfl (by decide) (p_aligned _ _)) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) (revealFrags_stored _ rfl rfl) rfl
      (.none (no_cand _ _)))

/-- **Every** reload of `p` after `v[7] = 0` with no read is the address
`0x1000` with empty provenance. -/
theorem charwrite_no_access (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (pm (xBlk false) pStored).Load .ptr 8 (.blk 1 0) b off m' v → v = .ptr (.addr 0x1000) := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.blk 1 0) _ _ _ _ at hR
  cases hR
  simp only [pm, show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true, Option.some.injEq] at hb
  subst hb
  change Mem.Decode (pm (xBlk false) pStored) .ptr (Mem.getBytes (pBlk pStored) 0 8) m' v at hD
  cases hD with
  | ptrWhole hw =>
    have h : Mem.wholePtr (Mem.getBytes (pBlk pStored) 0 8) = none := by decide
    rw [h] at hw; cases hw
  | ptrInts _ hr hi hc =>
    have := revealFrags_id hr (stored_frags _ rfl); subst this
    have h0 : Mem.intBytes (pm (xBlk false) pStored) (Mem.getBytes (pBlk pStored) 0 8) =
      some [0, 0x10, 0, 0, 0, 0, 0, 0] := rfl
    rw [h0] at hi; cases hi
    cases hc with
    | none => rfl
    | one hc' => exact absurd hc' (no_cand _ _ _ _ _)
    | two _ hc' => exact absurd hc' (no_cand _ _ _ _ _)
  | ptrIndet _ hr hi =>
    have := revealFrags_id hr (stored_frags _ rfl); subst this
    have h0 : Mem.intBytes (pm (xBlk false) pStored) (Mem.getBytes (pBlk pStored) 0 8) =
      some [0, 0x10, 0, 0, 0, 0, 0, 0] := rfl
    rw [h0] at hi; cases hi
  | indet hc => exact absurd rfl hc

/-- A pointer with empty provenance accesses nothing (`Mem.Resolve`). -/
theorem addr_no_access (m : Mem) (a : BitVec 64) (n al : Nat) (b : BlockId) (off : Nat) :
    ¬ Mem.Resolve m (.addr a) n al b off := nofun

/-! ### Two decodes at the boundary of two objects -/

/-- `RevealPtr` keeps the ambiguity counter. -/
theorem revealPtr_ambNext {m m' : Mem} {q : Ptr} (h : Mem.RevealPtr m q m') : m'.ambNext = m.ambNext := by
  cases h with
  | blk hv | amb hv => cases hv <;> rfl
  | addr => rfl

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
ambiguity and moves the counter on, so two decodes with nothing between
them are two distinct ambiguities. -/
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

/-- `int y[4]`, block 2, exposed at `0x0ff0`, just below `x`. -/
def yBlk : Block :=
  { size := 16, align := 8, contents := fun _ => .int 0, alive := true, addr := some 0x0ff0,
    exposed := true, born := 2, died := none, volatile := [] }

/-- `x` exposed, `y` just below it, `p` holding `c`, and `n` ambiguities
made so far. -/
def qm (n : Nat) (c : Nat → AByte) : Mem :=
  { blocks := fun b => if b = 0 then some (xBlk true) else if b = 1 then some (pBlk c)
      else if b = 2 then some yBlk else none,
    next := 3, clock := 3, ambNext := n, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The integer bytes of `0x1000`, as a store through an integer member
of a union holding `p` leaves them. -/
def pInts : Nat → AByte := fun j => .int ((bytesOfInt 8 0x1000).getD j 0)

/-- A load of `p` at the boundary is the ambiguity between `y` (one past
its end) and `x` (its start), the next one. -/
theorem boundary_load (n : Nat) (c : Nat → AByte)
    (hr : Mem.RevealFrags (qm n c) (Mem.getBytes (pBlk c) 0 8) (qm n c))
    (hi : Mem.intBytes (qm n c) (Mem.getBytes (pBlk c) 0 8) = some [0, 0x10, 0, 0, 0, 0, 0, 0])
    (hw : Mem.wholePtr (Mem.getBytes (pBlk c) 0 8) = none) :
    (qm n c).Load .ptr 8 (.blk 1 0) 1 0 (qm (n + 1) c) (.ptr (.amb 2 0 n)) :=
  .mk (.blk rfl rfl rfl (Nat.le_refl _) (fun pl hc => by
      have h := (hc.1 1 _ rfl).1
      simpa [Mem.locOf, pBlk] using h)) rfl
    (.ptrInts hw hr hi (.two (b₁ := 2) (b₂ := 0) (by decide) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ rfl rfl))

/-- Two distinct ambiguities with the same candidates, both unresolved,
are not in one object (`Mem.SameObj`). -/
theorem sameObj_distinct_amb_none (m m' : Mem) (b₁ b₂ i j : Nat) (hij : i ≠ j) (b : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.amb b₁ b₂ i) (.amb b₁ b₂ j) m' b o₁ o₂ := by
  intro h
  cases h
  exact hij rfl

/-- Nor are two ambiguities that share only one candidate: `.amb a b i`
and `.amb b c j`, for three adjacent objects `a`, `b`, `c`. -/
theorem sameObj_shared_amb_none (m m' : Mem) (a b c i j : Nat) (hab : a ≠ b) (bk : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.amb a b i) (.amb b c j) m' bk o₁ o₂ := by
  intro h
  cases h
  exact hab rfl

/-- **`*slot < *slot` at the boundary.** Two loads of `p` holding the
integer bytes of `0x1000` give `.amb 2 0 0` and `.amb 2 0 1`, which
`Mem.norm` keeps (neither is resolved, both objects are alive), and
`Mem.SameObj` relates them in no way: `Red.ptrRel` and `Red.ptrDiff`
compare the normalised operands, so the comparison is undefined (#440;
subtraction only in the semantics, the intake refuses it, `slice.expr`). -/
theorem boundary_two_loads_ints :
    (qm 0 pInts).Load .ptr 8 (.blk 1 0) 1 0 (qm 1 pInts) (.ptr (.amb 2 0 0)) ∧
      (qm 1 pInts).Load .ptr 8 (.blk 1 0) 1 0 (qm 2 pInts) (.ptr (.amb 2 0 1)) ∧
      (qm 2 pInts).norm (.amb 2 0 0) = .amb 2 0 0 ∧ (qm 2 pInts).norm (.amb 2 0 1) = .amb 2 0 1 ∧
      ∀ m' b o₁ o₂, ¬ Mem.SameObj (qm 2 pInts) (.amb 2 0 0) (.amb 2 0 1) m' b o₁ o₂ := by
  have hr (n : Nat) : Mem.RevealFrags (qm n pInts) (Mem.getBytes (pBlk pInts) 0 8) (qm n pInts) := by
    show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
    exact .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
      .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
      .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
      .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil
  exact ⟨boundary_load 0 _ (hr 0) rfl (by decide), boundary_load 1 _ (hr 1) rfl (by decide), rfl, rfl,
    fun m' b o₁ o₂ => sameObj_distinct_amb_none _ m' 2 0 0 1 (by decide) b o₁ o₂⟩

/-- **`p <= p` after `v[7] = v[7]` at the boundary**: the same, for the
bytes the character copy leaves (seven fragments of `&x` and an integer
byte). -/
theorem boundary_two_loads_stored :
    (qm 0 pStored).Load .ptr 8 (.blk 1 0) 1 0 (qm 1 pStored) (.ptr (.amb 2 0 0)) ∧
      (qm 1 pStored).Load .ptr 8 (.blk 1 0) 1 0 (qm 2 pStored) (.ptr (.amb 2 0 1)) ∧
      (qm 2 pStored).norm (.amb 2 0 0) = .amb 2 0 0 ∧ (qm 2 pStored).norm (.amb 2 0 1) = .amb 2 0 1 ∧
      ∀ m' b o₁ o₂, ¬ Mem.SameObj (qm 2 pStored) (.amb 2 0 0) (.amb 2 0 1) m' b o₁ o₂ := by
  have hr (n : Nat) : Mem.RevealFrags (qm n pStored) (Mem.getBytes (pBlk pStored) 0 8) (qm n pStored) := by
    have hL : Mem.LivePtr (qm n pStored) (.blk 0 0) := ⟨_, rfl, rfl⟩
    have hk : Mem.RevealPtr (qm n pStored) ((qm n pStored).norm (.blk 0 0)) (qm n pStored) :=
      .blk (.known rfl rfl rfl)
    show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
    exact .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <|
      .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .other (fun _ _ h => by cases h) .nil
  exact ⟨boundary_load 0 _ (hr 0) rfl (by decide), boundary_load 1 _ (hr 1) rfl (by decide), rfl, rfl,
    fun m' b o₁ o₂ => sameObj_distinct_amb_none _ m' 2 0 0 1 (by decide) b o₁ o₂⟩

end VerifiedCC.C.SemTestsPtrBytes
