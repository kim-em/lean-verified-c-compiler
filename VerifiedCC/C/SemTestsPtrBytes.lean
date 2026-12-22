/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCCSpec.C.Mem

/-!
# A pointer's bytes rewritten through a character view (issue #440)

Definitions-only tests of the memory model (`VerifiedCC.C.Mem`) for the
character views of pointer storage that docs/C-SEMANTICS.md discusses
under *Byte, member and union views through converted pointers*. The
fixture is `int x = 0; int *p = &x; unsigned char *v = (unsigned char
*)&p;`, all automatic, writable and not volatile, `x` (block 0) not yet
exposed and `p` (block 1) holding the 8 fragments of `&x`. In `xBlk`,
`x`'s address is revealed at `0x1000`, an assumption of the fixture; in
`xU`, `x`'s address is not yet revealed. "Every" theorems quantify over
all the executions of their step from their fixture; the full chains are
for the fixed placement at `0x1000` (a test of every placement would
need the byte lemmas of the address encoding, out of this file's scope).

* `v[7] = v[7]` keeps `*p` defined. The character read of the fragment
  exposes `x` and reads 0, the high byte of its address
  (`char_read_exposes`, `char_read_every`; with `x`'s address not yet
  revealed, the read reveals and exposes it, `char_read_unrevealed`,
  and every such read exposes it, `char_read_unrevealed_every`;
  `Mem.ExposeFrags`, TS 6010: a non-pointer read of a pointer's
  representation); the store writes the integer byte 0 in its place
  (`char_store`, `char_store_every`); the pointer-typed reload of the 8
  bytes, no longer one pointer's fragments in order, is the
  integer-to-pointer conversion of their value (`Mem.Decode.ptrInts`),
  which finds `x`, the only candidate (`charcopy_keeps_access`,
  `charcopy_reload_every`, `Mem.IntToPtr.one`); and `*p` reads 0
  (`charcopy_deref`, `charcopy_deref_every`). At an interior offset,
  `p = &a[1]` reloads as `&a[1]` and `*p` reads `a[1]`
  (`interior_chain`).
* `v[7] = 0` with no read, the same byte value (`char_store`), reloads
  `p` as the address `0x1000` with empty provenance (`charwrite_reload`,
  `charwrite_no_access`; with the address not yet revealed, the store
  and then one reload, which reveals `x` at `0x1000` and exposes
  nothing, `charwrite_unrevealed_chain`, and every pointer result of
  the reload has empty provenance, `charwrite_unrevealed_no_access`), and
  `*p` accesses nothing (`addr_no_access`): nothing exposed `x`, so the
  address has no candidate. With an exposed `y` ending at `x`'s address,
  the store and then the reload give `y`'s one-past pointer, and `*p` is
  out of its bounds (`lower_only_chain`, `lower_only_reload_every`,
  `lower_only_no_access`). DR 260 lets an implementation treat bitwise
  identical pointers of different origins as distinct; TS 6010, which
  the project takes as its baseline, gives the reload the provenance of
  an integer-to-pointer conversion of its address, whose candidates are
  the live, exposed object blocks with a revealed address whose range,
  including one past the end, contains it (`Mem.Cand`). So the program is not less defined than C17
  (docs/C-SEMANTICS.md, *Byte, member and union views through converted
  pointers*).
* In `qm`, at the boundary of two adjacent exposed objects (`y`, block
  2, just below `x`), the only candidates at `0x1000`, every decode of two representations that reconstruct the
  same address (`pInts`, eight integer bytes, or `pStored`, the seven
  fragments and one integer byte that `v[7] = v[7]` leaves) as a
  pointer is the
  ambiguity between them with the next identifier (`ptrInts_amb_fresh`,
  `boundary_load`; every load, `boundary_load_every`, specialised as
  `boundary_load_every_ints` and in `boundary_stored_chain`). Two loads of `p` give two
  distinct ambiguities, which `Mem.norm` keeps while both objects are
  alive and neither identifier has a recorded choice, and `Mem.SameObj`
  relates them at equal offsets and links them (`Mem.link`), so that
  later uses of either pick alike (`boundary_two_loads_ints`,
  `boundary_two_loads_stored`, `boundary_stored_chain` from the read of
  `v[7]` on, `sameObj_distinct_amb`, `link_picks_alike`): these pin the
  memory premise of `Red.ptrRel` after its operands are evaluated; the
  steps, `*slot < *slot` 0 and `p <= p` 1, as under either
  interpretation of TS 6010, are VerifiedCC/C/SemTestsPtrBytesRed.lean
  `boundary_rel` on the operand values with empty footprints, and
  `boundary_rel_reads`, a positive witness with one supplied read of
  `p`'s slot per operand (#440). Two ambiguities that share exactly
  one candidate, the upper of one and the lower of the other, a live
  object block, with distinct representatives and no recorded choice, are
  both in it, in either order, and both record it (`sameObj_shared_amb`
  for identity representatives; VerifiedCC/C/SemTestsPtrBytesRed.lean
  `shared_rel`, `shared_sameObj_every` for linked aliases; a pair sharing
  it in the same position, or in one class, has no rule). With either of two raw operands with
  distinct identifiers and the same two candidates already committed, no
  rule applies
  (`sameObj_amb_committed_none`), and one past the other candidate (an
  operand normalised by its choice) is in no common block with an
  ambiguity sharing the other (`sameObj_shared_committed_other_none`);
  the crossed rules with a committed operand, linked aliases, and the
  steps of `Red.ptrRel` and `Red.ptrDiff` are in
  VerifiedCC/C/SemTestsPtrBytesRed.lean.
  The controls: one past `y`, intact, against the ambiguity commits it to
  `y` (`sameObj_blk_amb_control`); and `p` holding an ambiguous
  pointer's fragments intact reloads as that same ambiguity
  (`Mem.Decode.ptrWhole`), twice, and `SameObj.ambSame` relates the two
  without a choice (`whole_amb_control`). A dereference of a fresh
  ambiguity reads `x`, its upper candidate, and records that choice,
  in every execution (`boundary_deref`, `boundary_deref_every`).
-/

namespace VerifiedCC.C.SemTestsPtrBytes

open VerifiedCC.C

/-! ### Fixtures -/

/-- The declared type `t` of a fixture's object (x86-64, unit 0, no
tables), and `int`. -/
def declTy (t : LeanCFrontend.Ast.QualType) : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := t }
def intQ : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none
/-- `int[n]`. -/
def intsQ (n : Nat) : LeanCFrontend.Ast.QualType := .mk (.array intQ (.fixed n)) {} none

/-- `int x = 0`, block 0: revealed at `0x1000`, exposed when `exp`. -/
def xBlk (exp : Bool) : Block :=
  { size := 4, align := 4, contents := fun _ => .int 0, alive := true, addr := some 0x1000,
    exposed := exp, born := 0, died := none, kind := .object true, owner := .unit, ty := declTy intQ }

/-- `x` with its address not yet revealed. -/
def xU : Block := { xBlk false with addr := none }

/-- `int *p`, block 1, holding the bytes `c`. -/
def pBlk (c : Nat → AByte) : Block :=
  { size := 8, align := 8, contents := c, alive := true, addr := none, exposed := false, born := 1,
    died := none, kind := .object true, owner := .unit, ty := declTy (.mk (.pointer intQ) {} none) }

/-- The bytes of `p = &x`: the 8 fragments of the pointer. -/
def pFrags : Nat → AByte := fun i => .frag (.blk 0 0 .whole) i

/-- `p`'s bytes after a store of the integer byte 0 at `v[7]`. -/
def pStored : Nat → AByte := fun j => if j = 7 then .int 0 else pFrags j

/-- The integer bytes of `0x1000`, as a store through an 8-byte integer
member (`unsigned long` on the pinned target) of a union holding `p`
leaves them. -/
def pInts : Nat → AByte := fun j => .int ((bytesOfInt 8 0x1000).getD j 0)

/-- `x` and `p`. -/
def pm (x : Block) (c : Nat → AByte) : Mem :=
  { blocks := fun b => if b = 0 then some x else if b = 1 then some (pBlk c) else none,
    next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `int y[4]`, block 2, exposed at `0x0ff0`, just below `x`. -/
def yBlk : Block :=
  { size := 16, align := 16, contents := fun _ => .int 0, alive := true, addr := some 0x0ff0,
    exposed := true, born := 2, died := none, kind := .object true, owner := .unit, ty := declTy (intsQ 4) }

/-- `x` (exposed when `ex`), `p` holding `c`, and `y` just below `x`;
`n` is the next ambiguity identifier. -/
def qm (ex : Bool) (n : Nat) (c : Nat → AByte) : Mem :=
  { blocks := fun b => if b = 0 then some (xBlk ex) else if b = 1 then some (pBlk c)
      else if b = 2 then some yBlk else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], ambNext := n, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The memory before: `x` not exposed, `p` holding `&x`. -/
def m₀ : Mem := pm (xBlk false) pFrags

/-- After `v[7]` is read: `x` exposed. -/
def m₁ : Mem := pm (xBlk true) pFrags

theorem liveX (x : Bool) (c : Nat → AByte) : Mem.LivePtr (pm (xBlk x) c) (.blk 0 0 .whole) := ⟨_, rfl, rfl⟩

theorem pm_upd0 (x x' : Block) (c : Nat → AByte) : (pm x c).update 0 x' = pm x' c := by
  simp only [pm, Mem.update]; congr; funext b; split <;> simp_all

theorem qm_upd0 (ex : Bool) (n : Nat) (c : Nat → AByte) :
    (qm ex n c).update 0 { xBlk ex with exposed := true } = qm true n c := by
  simp only [qm, Mem.update]; congr; funext b; split <;> simp_all [xBlk]

/-- The store of the integer byte 0 at `p`'s byte 7 in a memory holding
`p`'s fragments: `pStored`. -/
theorem setBytes_stored : Mem.setBytes (pBlk pFrags) 7 [.int 0] = pBlk pStored := by
  simp only [pBlk, Mem.setBytes]; congr; funext j; by_cases hj : j = 7
  · subst hj; rfl
  · simp [pStored, hj]; intro h; omega

theorem pm_upd1 (x : Block) : (pm x pFrags).update 1 (Mem.setBytes (pBlk pFrags) 7 [.int 0]) = pm x pStored := by
  rw [setBytes_stored]; simp only [pm, Mem.update]; congr; funext b
  by_cases h0 : b = 0
  · subst h0; simp
  · by_cases h1 : b = 1
    · subst h1; simp
    · simp [h0, h1]

theorem qm_upd1 (ex : Bool) (n : Nat) :
    (qm ex n pFrags).update 1 (Mem.setBytes (pBlk pFrags) 7 [.int 0]) = qm ex n pStored := by
  rw [setBytes_stored]; simp only [qm, Mem.update]; congr; funext b
  by_cases h0 : b = 0
  · subst h0; simp
  · by_cases h1 : b = 1
    · subst h1; simp
    · simp [h0, h1]

/-- `p`'s storage is aligned to 8 in every placement. -/
theorem p_aligned (m : Mem) (c : Nat → AByte) (hb : m.blocks 1 = some (pBlk c)) : Mem.Aligned m (.blk 1 0 .whole) 8 := by
  intro pl hc
  have h := (hc.1.1 1 _ hb).1
  simpa [Mem.locOf, pBlk] using h

/-- `x` is aligned to 4 in every placement. -/
theorem x_aligned (m : Mem) (ex : Bool) (hb : m.blocks 0 = some (xBlk ex)) : Mem.Aligned m (.blk 0 0 .whole) 4 := by
  intro pl hc
  have h := (hc.1.1 0 _ hb).1
  simpa [Mem.locOf, xBlk] using h

/-! ### Generic steps on `p`'s storage -/

/-- Every character read of `p`'s byte 7, holding the fragment 7 of a
pointer `q`: an `ExposeFrags` of that fragment, and, where its integer
byte is determinate (`intBytes` succeeds), the value it gives. -/
theorem read_every {M : Mem} {c : Nat → AByte} (hB : M.blocks 1 = some (pBlk c))
    {q : Ptr} (h7 : c 7 = .frag q 7) {b off m' v}
    (h : M.Load (.int 1 false) 1 (.blk 1 7 .whole) b off m' v) :
    b = 1 ∧ off = 7 ∧ Mem.ExposeFrags M [.frag q 7] m' ∧
      ∀ ints, Mem.intBytes m' [.frag q 7] = some ints → v = .int (intOfBytes false ints) := by
  obtain ⟨hR, hb, hD⟩ := h
  change Mem.Resolve _ (.blk 1 7 .whole) _ _ _ _ at hR
  cases hR
  rw [hB] at hb; cases hb
  have hg : Mem.getBytes (pBlk c) 7 (Chunk.int 1 false).size = [.frag q 7] := by
    simp [Mem.getBytes, pBlk, Chunk.size, h7]
  rw [hg] at hD
  change Mem.Decode M _ _ m' v at hD
  cases hD with
  | int hE hi => exact ⟨rfl, rfl, hE, fun ints h => by rw [hi] at h; cases h; rfl⟩
  | indet _ _ hE hi => exact ⟨rfl, rfl, hE, fun ints h => by rw [hi] at h; cases h⟩

/-- Reading the fragment of `&x`, for `x` live and revealed, exposes it,
and changes nothing else, in every execution (`Mem.ExposeFrags.fragLive`;
a dead block's fragment takes `Mem.ExposeFrags.fragDead` instead). -/
theorem expose_known {M m' : Mem} {X : Block} {a : Nat} (hX : M.blocks 0 = some X) (hl : X.alive = true)
    {o : Nat} (ha : X.addr = some a) (h : Mem.ExposeFrags M [.frag (.blk 0 o .whole) 7] m') :
    m' = M.update 0 { X with exposed := true } := by
  cases h with
  | fragLive _ hp hn =>
    change Mem.PtrToInt M (.blk 0 o .whole) _ _ at hp
    cases hn
    cases hp with
    | blk _ _ he =>
      cases he with
      | mk hr hb2 =>
        cases hr with
        | known => rw [hX] at hb2; cases hb2; rfl
        | fresh hb' _ ha' => rw [hX] at hb'; cases hb'; rw [ha] at ha'; cases ha'
  | fragDead hl' => exact absurd (show Mem.isAlive M 0 from ⟨X, hX, hl⟩) hl'
  | other hne => exact absurd rfl (hne _ _)

/-- Reading the fragment of `&x`, for `x` live, exposes `x` in every
execution, revealed or not (`Mem.ExposeFrags`). -/
theorem expose_any {M m' : Mem} {X : Block} (hX : M.blocks 0 = some X) (hl : X.alive = true)
    (h : Mem.ExposeFrags M [.frag (.blk 0 0 .whole) 7] m') : (m'.blocks 0).map (·.exposed) = some true := by
  cases h with
  | fragLive _ hp hn =>
    change Mem.PtrToInt M (.blk 0 0 .whole) _ _ at hp
    cases hn
    cases hp with
    | blk _ _ he =>
      cases he with
      | mk _ _ => simp [Mem.update]
  | fragDead hl' => exact absurd (show Mem.isAlive M 0 from ⟨X, hX, hl⟩) hl'
  | other hne => exact absurd rfl (hne _ _)

/-- Every store of the byte 0 at `p`'s byte 7. -/
theorem store_every {M : Mem} {B : Block} (hB : M.blocks 1 = some B) {b off m'}
    (h : M.Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) b off m') :
    m' = M.update 1 (Mem.setBytes B 7 [.int 0]) := by
  cases h with
  | mk hR hb _ he =>
    change Mem.Resolve _ (.blk 1 7 .whole) _ _ _ _ at hR
    cases hR
    rw [hB] at hb; cases hb
    have h0 : Mem.encode (.int 1 false) (.int 0) = some [.int 0] := by decide
    rw [h0] at he; cases he
    rfl

/-- Every pointer-typed load of `p`, holding bytes that are not one
pointer's fragments in order, whose fragments reveal nothing more, and
whose integer value is determinate (`intBytes = some ints`): the
conversion of that value, with the counter moved on. -/
theorem reload_every {M : Mem} {c : Nat → AByte} {ints : List (BitVec 8)} (hB : M.blocks 1 = some (pBlk c))
    (hw : Mem.wholePtr (Mem.getBytes (pBlk c) 0 8) = none)
    (hr : ∀ M', Mem.RevealFrags M (Mem.getBytes (pBlk c) 0 8) M' → M' = M)
    (hi : Mem.intBytes M (Mem.getBytes (pBlk c) 0 8) = some ints) {b off m' v}
    (h : M.Load .ptr 8 (.blk 1 0 .whole) b off m' v) :
    b = 1 ∧ off = 0 ∧ m' = M.bumpAmb ∧ ∃ q, v = .ptr q ∧ M.IntToPtr (BitVec.ofNat 64 (natOfBytes ints)) q := by
  obtain ⟨hR, hb, hD⟩ := h
  change Mem.Resolve _ (.blk 1 0 .whole) _ _ _ _ at hR
  cases hR
  rw [hB] at hb; cases hb
  change Mem.Decode M .ptr (Mem.getBytes (pBlk c) 0 8) m' v at hD
  cases hD with
  | ptrWhole hw' => rw [hw] at hw'; cases hw'
  | ptrInts _ hr' hi' hc =>
    have := hr _ hr'; subst this
    rw [hi] at hi'; cases hi'
    exact ⟨rfl, rfl, rfl, _, rfl, hc⟩
  | ptrIndet _ hr' hi' => have := hr _ hr'; subst this; rw [hi] at hi'; cases hi'
  | indet hc => exact absurd rfl hc

/-- A `RevealFrags` over fragments of pointers that normalise to a block
pointer with a revealed address changes nothing. -/
theorem revealFrags_id {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m')
    (hk : ∀ p i, (.frag p i : AByte) ∈ bs →
      ∃ b o blk a, m.norm p = .blk b o .whole ∧ m.blocks b = some blk ∧ blk.addr = some a) :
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
  | @fragDead m m₁ m₂ p i bs _ hr _ ih =>
    obtain ⟨b, o, blk, a, hn, hb, ha⟩ := hk p i (by simp)
    rw [hn] at hr
    have h1 : m₁ = m := by
      cases hr with
      | known => rfl
      | fresh hb' _ ha' => rw [hb] at hb'; cases hb'; rw [ha] at ha'; cases ha'
      | none hb' => simp [hb] at hb'
      | other hne => exact absurd rfl (hne _ _ _)
    subst h1
    exact ih (fun p' i' hm => hk p' i' (by simp [hm]))
  | other _ _ ih => exact ih (fun p' i' hm => hk p' i' (by simp [hm]))

/-- Every fragment of `pStored` is of a pointer that normalises to a
block pointer into a block with a revealed address (they are of `&x`,
which the proof reads off, but the statement asserts only this). -/
theorem stored_frags (M : Mem) (X : Block) (hX : M.blocks 0 = some X) (hx : X.addr = some 0x1000)
    (p : Ptr) (i : Nat) (h : (.frag p i : AByte) ∈ Mem.getBytes (pBlk pStored) 0 8) :
    ∃ b o blk a, M.norm p = .blk b o .whole ∧ M.blocks b = some blk ∧ blk.addr = some a := by
  simp only [Mem.getBytes, List.mem_map, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  by_cases h7 : 0 + j = 7
  · simp [pBlk, pStored, h7] at hj
  · simp only [pBlk, pStored, pFrags, h7, ite_false, C.AByte.frag.injEq] at hj
    obtain ⟨rfl, -⟩ := hj
    exact ⟨0, 0, X, 0x1000, rfl, hX, hx⟩

/-- `pInts` has no fragment. -/
theorem ints_frags (M : Mem) (p : Ptr) (i : Nat) (h : (.frag p i : AByte) ∈ Mem.getBytes (pBlk pInts) 0 8) :
    ∃ b o blk a, M.norm p = .blk b o .whole ∧ M.blocks b = some blk ∧ blk.addr = some a := by
  simp only [Mem.getBytes, List.mem_map, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  simp [pBlk, pInts] at hj

/-- A witness: revealing the bytes `v[7] = v[7]` or `v[7] = 0` leaves
can change nothing, as `x` is revealed (`revealFrags_id` with
`stored_frags` gives that every reveal changes nothing). -/
theorem revealFrags_stored (M : Mem) (X : Block) (hX : M.blocks 0 = some X) (hx : X.addr = some 0x1000)
    (hl : X.alive = true) : Mem.RevealFrags M (Mem.getBytes (pBlk pStored) 0 8) M := by
  have hL : Mem.LivePtr M (.blk 0 0 .whole) := ⟨_, hX, hl⟩
  have hk : Mem.RevealPtr M (M.norm (.blk 0 0 .whole)) M := .blk (.known hX hl hx)
  show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
  exact .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <|
    .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .other (fun _ _ h => by cases h) .nil

theorem revealFrags_ints (M : Mem) : Mem.RevealFrags M (Mem.getBytes (pBlk pInts) 0 8) M := by
  show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
  exact .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
    .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
    .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
    .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil

/-! ### `v[7] = v[7]`: read, store, reload, dereference -/

theorem m₁_eq : m₁ = m₀.update 0 { xBlk false with exposed := true } := (pm_upd0 _ _ _).symm

/-- The fragment `v[7]`, read as `unsigned char`, is the high byte of
`x`'s address, 0, and exposes `x`. -/
theorem char_read_exposes : m₀.Load (.int 1 false) 1 (.blk 1 7 .whole) 1 7 m₁ (.int 0) := by
  rw [m₁_eq]
  refine .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  show Mem.Decode m₀ (.int 1 false) [.frag (.blk 0 0 .whole) 7] _ (.int 0)
  have hE : Mem.ExposeFrags m₀ [.frag (.blk 0 0 .whole) 7] (m₀.update 0 { xBlk false with exposed := true }) :=
    .fragLive (liveX _ _) (.blk (blk := xBlk false) rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  exact .int (ints := [0]) hE rfl

/-- **Every** read of `v[7]` exposes `x`, changes nothing else, and reads 0. -/
theorem char_read_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    m₀.Load (.int 1 false) 1 (.blk 1 7 .whole) b off m' v → m' = m₁ ∧ v = .int 0 := by
  intro h
  obtain ⟨-, -, hE, hv⟩ := read_every (M := m₀) rfl rfl h
  have := expose_known (X := xBlk false) rfl rfl rfl hE
  rw [← m₁_eq] at this; subst this
  exact ⟨rfl, hv [0] rfl⟩

/-- The store of the byte 0 at `v[7]`, whatever `x`'s block: after the
read, the store of `v[7] = v[7]` (`x` exposed); with no read, `v[7] = 0`
(`x` unexposed, or not yet revealed). -/
theorem char_store (X : Block) :
    (pm X pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) 1 7 (pm X pStored) := by
  rw [← pm_upd1]
  exact .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl

/-- **Every** such store gives `pStored`. -/
theorem char_store_every (X : Block) (b : BlockId) (off : Nat) (m' : Mem) :
    (pm X pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) b off m' → m' = pm X pStored := by
  intro h; rw [store_every (B := pBlk pFrags) rfl h, pm_upd1]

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

/-- The integer `0x1000`, converted to a pointer, is `&x`; that it is
the value of `p`'s bytes is checked by the reloads that use it
(`charcopy_keeps_access`, `charcopy_reload_every`). -/
theorem cast_x : (pm (xBlk true) pStored).IntToPtr (BitVec.ofNat 64 (natOfBytes [0, 0x10, 0, 0, 0, 0, 0, 0]))
    (.blk 0 0 .whole) :=
  Mem.IntToPtr.one (v := BitVec.ofNat 64 0x1000) x_cand x_only_cand

/-- **`v[7] = v[7]` keeps `*p` defined.** After the read and the store,
`p` reloads as `&x` (`Mem.Decode.ptrInts`, `Mem.IntToPtr.one`), which
resolves for the read of `x`. -/
theorem charcopy_keeps_access :
    (pm (xBlk true) pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (pm (xBlk true) pStored).bumpAmb (.ptr (.blk 0 0 .whole)) ∧
      Mem.Resolve (pm (xBlk true) pStored).bumpAmb (.blk 0 0 .whole) 4 4 0 0 :=
  ⟨.mk (.blk rfl rfl rfl (by decide) (p_aligned _ _ rfl)) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) (revealFrags_stored _ _ rfl rfl rfl) rfl
      cast_x),
   .blk rfl rfl rfl (by decide) (x_aligned _ true rfl)⟩

/-- **Every** reload of `p` after `v[7] = v[7]` is `&x`, with nothing but
the counter changed. -/
theorem charcopy_reload_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (pm (xBlk true) pStored).Load .ptr 8 (.blk 1 0 .whole) b off m' v →
      m' = (pm (xBlk true) pStored).bumpAmb ∧ v = .ptr (.blk 0 0 .whole) := by
  intro h
  obtain ⟨-, -, hm, q, rfl, hc⟩ := reload_every (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) rfl (by decide)
    (fun _ h => revealFrags_id h (stored_frags _ (xBlk true) rfl rfl)) rfl h
  refine ⟨hm, ?_⟩
  cases hc with
  | none hn => exact absurd x_cand (hn 0 _ _)
  | one hc' _ =>
    have := x_only_cand _ _ _ hc'; subst this
    obtain ⟨hb', -, -, -, ha, -⟩ := hc'
    simp only [pm, ite_true, Option.some.injEq] at hb'; subst hb'
    simp only [xBlk, Option.some.injEq] at ha; subst ha
    rfl
  | two hne hc₁ hc₂ => exact absurd ((x_only_cand _ _ _ hc₁).trans (x_only_cand _ _ _ hc₂).symm) hne

/-- And `*p` reads `x`'s value, 0. -/
theorem charcopy_deref :
    (pm (xBlk true) pStored).bumpAmb.Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0
      (pm (xBlk true) pStored).bumpAmb (.int 0) :=
  .mk charcopy_keeps_access.2 rfl
    (.int (ints := [0, 0, 0, 0])
      (.other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
        .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil) rfl)

/-- `x`'s bytes are integers, so reading them exposes nothing. -/
theorem exposeFrags_x {M m' : Mem} (h : Mem.ExposeFrags M (Mem.getBytes (xBlk true) 0 4) m') : m' = M := by
  change Mem.ExposeFrags M [.int 0, .int 0, .int 0, .int 0] m' at h
  cases h with
  | other _ h =>
    cases h with
    | other _ h =>
      cases h with
      | other _ h =>
        cases h with
        | other _ h => cases h; rfl

/-- **Every** read of `*p` from the reload's memory reads 0 and changes
nothing: with `charcopy_reload_every`, `char_store_every` and
`char_read_every`, every execution of `v[7] = v[7]` then `*p` reads 0. -/
theorem charcopy_deref_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (pm (xBlk true) pStored).bumpAmb.Load (.int 4 true) 4 (.blk 0 0 .whole) b off m' v →
      m' = (pm (xBlk true) pStored).bumpAmb ∧ v = .int 0 := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.blk 0 0 .whole) _ _ _ _ at hR
  cases hR
  simp only [pm, Mem.bumpAmb, ite_true, Option.some.injEq] at hb; subst hb
  change Mem.Decode (pm (xBlk true) pStored).bumpAmb (.int 4 true) (Mem.getBytes (xBlk true) 0 4) m' v at hD
  cases hD with
  | int hE hi =>
    have := exposeFrags_x hE; subst this
    have h0 : Mem.intBytes (pm (xBlk true) pStored).bumpAmb (Mem.getBytes (xBlk true) 0 4) = some [0, 0, 0, 0] := rfl
    rw [h0] at hi; cases hi; exact ⟨rfl, rfl⟩
  | indet _ _ hE hi =>
    have := exposeFrags_x hE; subst this
    have h0 : Mem.intBytes (pm (xBlk true) pStored).bumpAmb (Mem.getBytes (xBlk true) 0 4) = some [0, 0, 0, 0] := rfl
    rw [h0] at hi; cases hi

/-! ### An interior offset: `p = &a[1]` -/

/-- `int a[2] = {0, 1}`, block 0, revealed at `0x1000`, exposed when `ex`. -/
def aBlk (ex : Bool) : Block :=
  { size := 8, align := 4, contents := fun j => if j = 4 then .int 1 else .int 0, alive := true,
    addr := some 0x1000, exposed := ex, born := 0, died := none, kind := .object true, owner := .unit,
    ty := declTy (intsQ 2) }

/-- The bytes of `p = &a[1]`. -/
def aFrags : Nat → AByte := fun i => .frag (.blk 0 4 .whole) i

def aStored : Nat → AByte := fun j => if j = 7 then .int 0 else aFrags j

theorem pm_upd1_a (X : Block) : (pm X aFrags).update 1 (Mem.setBytes (pBlk aFrags) 7 [.int 0]) = pm X aStored := by
  simp only [pm, Mem.update, pBlk, Mem.setBytes]; congr; funext b
  by_cases h0 : b = 0
  · subst h0; simp
  · by_cases h1 : b = 1
    · subst h1; simp only [show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true]
      congr; funext j; by_cases hj : j = 7
      · subst hj; rfl
      · simp [aStored, hj]; intro h; omega
    · simp [h0, h1]

theorem a_cand : Mem.Cand (pm (aBlk true) aStored) 0x1004 0 (aBlk true) 0x1000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem a_only_cand (b : BlockId) (blk : Block) (a : Nat) :
    Mem.Cand (pm (aBlk true) aStored) 0x1004 b blk a → b = 0 := by
  rintro ⟨hb, -, -, -, ha, -⟩
  by_cases h0 : b = 0
  · exact h0
  · by_cases h1 : b = 1
    · subst h1; simp [pm] at hb; subst hb; simp [pBlk] at ha
    · simp [pm, h0, h1] at hb

theorem a_frags (p : Ptr) (i : Nat) (h : (.frag p i : AByte) ∈ Mem.getBytes (pBlk aStored) 0 8) :
    ∃ b o blk a, (pm (aBlk true) aStored).norm p = .blk b o .whole ∧ (pm (aBlk true) aStored).blocks b = some blk ∧
      blk.addr = some a := by
  simp only [Mem.getBytes, List.mem_map, List.mem_range] at h
  obtain ⟨j, -, hj⟩ := h
  by_cases h7 : 0 + j = 7
  · simp [pBlk, aStored, h7] at hj
  · simp only [pBlk, aStored, aFrags, h7, ite_false, C.AByte.frag.injEq] at hj
    obtain ⟨rfl, -⟩ := hj
    exact ⟨0, 4, aBlk true, 0x1000, rfl, rfl, rfl⟩

theorem revealFrags_a_stored :
    Mem.RevealFrags (pm (aBlk true) aStored) (Mem.getBytes (pBlk aStored) 0 8) (pm (aBlk true) aStored) := by
  have hL : Mem.LivePtr (pm (aBlk true) aStored) (.blk 0 4 .whole) := ⟨_, rfl, rfl⟩
  have hk : Mem.RevealPtr (pm (aBlk true) aStored) ((pm (aBlk true) aStored).norm (.blk 0 4 .whole))
      (pm (aBlk true) aStored) := .blk (.known rfl rfl rfl)
  show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
  exact .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <|
    .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .other (fun _ _ h => by cases h) .nil

/-- **`v[7] = v[7]` with `p = &a[1]`**: the read exposes `a` and reads 0,
the store gives `aStored`, a reload is `&a[1]` (the original offset in
the exposed block) and every reload is, and `*p` reads `a[1]`, 1. -/
theorem interior_chain :
    (pm (aBlk false) aFrags).Load (.int 1 false) 1 (.blk 1 7 .whole) 1 7 (pm (aBlk true) aFrags) (.int 0) ∧
      (pm (aBlk true) aFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) 1 7 (pm (aBlk true) aStored) ∧
      (pm (aBlk true) aStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (pm (aBlk true) aStored).bumpAmb (.ptr (.blk 0 4 .whole)) ∧
      (∀ b off m' v, (pm (aBlk true) aStored).Load .ptr 8 (.blk 1 0 .whole) b off m' v →
        m' = (pm (aBlk true) aStored).bumpAmb ∧ v = .ptr (.blk 0 4 .whole)) ∧
      (pm (aBlk true) aStored).bumpAmb.Load (.int 4 true) 4 (.blk 0 4 .whole) 0 4
        (pm (aBlk true) aStored).bumpAmb (.int 1) := by
  refine ⟨?_, ?_, ?_, fun b off m' v h => ?_, ?_⟩
  · rw [← pm_upd0 (aBlk false) (aBlk true) aFrags]
    refine .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
    show Mem.Decode _ (.int 1 false) [.frag (.blk 0 4 .whole) 7] _ (.int 0)
    exact .int (ints := [0]) (.fragLive (show Mem.isAlive (pm (aBlk false) aFrags) 0 from ⟨_, rfl, rfl⟩)
      (.blk (blk := aBlk false) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl
  · rw [← pm_upd1_a]
    exact .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl
  · exact .mk (.blk rfl rfl rfl (by decide) (p_aligned _ _ rfl)) rfl
      (.ptrInts (ints := [4, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) revealFrags_a_stored rfl
        (Mem.IntToPtr.one (v := BitVec.ofNat 64 0x1004) a_cand a_only_cand))
  · obtain ⟨-, -, hm, q, rfl, hc⟩ := reload_every (ints := [4, 0x10, 0, 0, 0, 0, 0, 0]) rfl (by decide)
      (fun _ h => revealFrags_id h a_frags) rfl h
    refine ⟨hm, ?_⟩
    cases hc with
    | none hn => exact absurd a_cand (hn 0 _ _)
    | one hc' _ =>
      have := a_only_cand _ _ _ hc'; subst this
      obtain ⟨hb', -, -, -, ha, -⟩ := hc'
      simp only [pm, ite_true, Option.some.injEq] at hb'; subst hb'
      simp only [aBlk, Option.some.injEq] at ha; subst ha
      rfl
    | two hne hc₁ hc₂ => exact absurd ((a_only_cand _ _ _ hc₁).trans (a_only_cand _ _ _ hc₂).symm) hne
  · refine .mk (.blk rfl rfl rfl (by decide) (fun pl hc => ?_)) rfl
      (.int (ints := [1, 0, 0, 0])
        (.other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
          .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil) rfl)
    have h := (hc.1.1 0 _ rfl).1
    simp only [Mem.locOf, Ptr.loc, aBlk] at h ⊢
    omega

/-! ### `x`'s address not yet revealed -/

/-- A placement of `x` and `p`. -/
def plU : BlockId → Nat := fun b => if b = 0 then 0x1000 else 0x2000

theorem pmU_blocks (c : Nat → AByte) (b : BlockId) (blk : Block) (hb : (pm xU c).blocks b = some blk) :
    (b = 0 ∧ blk = xU) ∨ (b = 1 ∧ blk = pBlk c) := by
  by_cases h0 : b = 0
  · subst h0; simp [pm] at hb; exact .inl ⟨rfl, hb.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [pm] at hb; exact .inr ⟨rfl, hb.symm⟩
    · simp [pm, h0, h1] at hb

theorem consistent_U (c : Nat → AByte) : Mem.Consistent (pm xU c) plU := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun _ hc => by simp [pm] at hc⟩
  · rcases pmU_blocks c b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [plU, xU, xBlk, pBlk, Mem.addrBound, Block.Fits]
  · rcases pmU_blocks c b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases pmU_blocks c b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [plU, xU, xBlk, pBlk]

/-- `0x1000` is a valid address for `x`. -/
theorem bounded_U (c : Nat → AByte) : Mem.Bounded (pm xU c) plU := by
  intro b blk hb
  rcases pmU_blocks c b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [plU, xU, xBlk, pBlk, Mem.addrBound]

theorem validU (c : Nat → AByte) : Mem.ValidAddr (pm xU c) 0 xU 0x1000 := by
  refine ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' ha' _ => ?_, plU,
    Mem.placement_of_bounded (consistent_U c) (bounded_U c), rfl⟩
  rcases pmU_blocks c b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne
  · simp [pBlk] at ha'

/-- **With `x` unrevealed**, the read of `v[7]` may reveal it at `0x1000`;
it exposes it, and reads 0. -/
theorem char_read_unrevealed : (pm xU pFrags).Load (.int 1 false) 1 (.blk 1 7 .whole) 1 7 m₁ (.int 0) := by
  refine .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
  show Mem.Decode (pm xU pFrags) (.int 1 false) [.frag (.blk 0 0 .whole) 7] _ (.int 0)
  have hE : Mem.ExposeFrags (pm xU pFrags) [.frag (.blk 0 0 .whole) 7]
      (((pm xU pFrags).update 0 { xU with addr := some 0x1000 }).update 0
        { { xU with addr := some 0x1000 } with exposed := true }) :=
    .fragLive (show Mem.isAlive (pm xU pFrags) 0 from ⟨_, rfl, rfl⟩)
      (.blk (blk := xU) rfl (Nat.zero_le _) (.mk (.fresh rfl rfl rfl (validU _)) rfl)) .nil
  rw [pm_upd0, pm_upd0] at hE
  exact .int (ints := [0]) hE rfl

/-- **Every** read of `v[7]` with `x` unrevealed exposes `x`. -/
theorem char_read_unrevealed_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (pm xU pFrags).Load (.int 1 false) 1 (.blk 1 7 .whole) b off m' v → (m'.blocks 0).map (·.exposed) = some true := by
  intro h
  obtain ⟨-, -, hE, -⟩ := read_every (M := pm xU pFrags) rfl rfl h
  exact expose_any (X := xU) rfl rfl hE

/-! ### A store with no read -/

/-- In `pm` with `x` unexposed, neither of its two blocks is a candidate
of any address. -/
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
    (pm (xBlk false) pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (pm (xBlk false) pStored).bumpAmb (.ptr (.addr 0x1000)) :=
  .mk (.blk rfl rfl rfl (by decide) (p_aligned _ _ rfl)) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) (revealFrags_stored _ _ rfl rfl rfl) rfl
      (.none (no_cand _ _)))

/-- **Every** reload of `p` after `v[7] = 0` with no read is the address
`0x1000` with empty provenance. -/
theorem charwrite_no_access (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (pm (xBlk false) pStored).Load .ptr 8 (.blk 1 0 .whole) b off m' v → v = .ptr (.addr 0x1000) := by
  intro h
  obtain ⟨-, -, -, q, rfl, hc⟩ := reload_every (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) rfl (by decide)
    (fun _ h => revealFrags_id h (stored_frags _ (xBlk false) rfl rfl)) rfl h
  cases hc with
  | none => rfl
  | one hc' => exact absurd hc' (no_cand _ _ _ _ _)
  | two _ hc' => exact absurd hc' (no_cand _ _ _ _ _)

/-- A pointer with empty provenance accesses nothing (`Mem.Resolve`). -/
theorem addr_no_access (m : Mem) (a : BitVec 64) (n al : Nat) (b : BlockId) (off : Nat) :
    ¬ Mem.Resolve m (.addr a) n al b off := nofun

/-- **With `x` unrevealed**, `v[7] = 0` with no read, then the reload:
the reload may reveal `x` at `0x1000`, and exposes nothing. -/
theorem charwrite_reload_unrevealed :
    (pm xU pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (pm (xBlk false) pStored).bumpAmb (.ptr (.addr 0x1000)) := by
  have hL : Mem.LivePtr ((pm xU pStored).update 0 { xU with addr := some 0x1000 }) (.blk 0 0 .whole) := ⟨_, rfl, rfl⟩
  have hk : Mem.RevealPtr ((pm xU pStored).update 0 { xU with addr := some 0x1000 }) (.blk 0 0 .whole)
      ((pm xU pStored).update 0 { xU with addr := some 0x1000 }) := .blk (.known rfl rfl rfl)
  have hRF : Mem.RevealFrags (pm xU pStored) (Mem.getBytes (pBlk pStored) 0 8)
      ((pm xU pStored).update 0 { xU with addr := some 0x1000 }) := by
    show Mem.RevealFrags _ [_, _, _, _, _, _, _, _] _
    exact .fragLive (show Mem.isAlive (pm xU pStored) 0 from ⟨_, rfl, rfl⟩) (.blk (.fresh rfl rfl rfl (validU _))) <|
      .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <| .fragLive hL hk <|
      .fragLive hL hk <| .other (fun _ _ h => by cases h) .nil
  rw [pm_upd0] at hRF
  exact .mk (.blk rfl rfl rfl (by decide) (p_aligned _ _ rfl)) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) hRF rfl (.none (no_cand _ _)))

/-- **With `x`'s address not yet revealed, from the start**: the store
`v[7] = 0` needs no address, and the reload after it reveals `x` and
gives empty provenance (`charwrite_unrevealed_no_access` for every
pointer result of the reload). -/
theorem charwrite_unrevealed_chain :
    (pm xU pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) 1 7 (pm xU pStored) ∧
      (∀ b off m', (pm xU pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) b off m' → m' = pm xU pStored) ∧
      (pm xU pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (pm (xBlk false) pStored).bumpAmb (.ptr (.addr 0x1000)) :=
  ⟨char_store xU, char_store_every xU, charwrite_reload_unrevealed⟩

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

/-- `RevealDead` exposes nothing. -/
theorem revealDead_exposed {m m' : Mem} {q : Ptr} (h : Mem.RevealDead m q m') (b : BlockId) :
    (m'.blocks b).map (·.exposed) = (m.blocks b).map (·.exposed) := by
  cases h with
  | fresh hb =>
    simp only [Mem.update]; split
    · subst_vars; rw [hb]; rfl
    · rfl
  | _ => rfl

/-- `RevealFrags` exposes nothing. -/
theorem revealFrags_exposed {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') (b : BlockId) :
    (m'.blocks b).map (·.exposed) = (m.blocks b).map (·.exposed) := by
  induction h with
  | nil => rfl
  | fragLive _ hr _ ih =>
    rw [ih]; exact revealPtr_exposed hr b
  | fragDead _ hr _ ih => rw [ih]; exact revealDead_exposed hr b
  | other _ _ ih => exact ih

/-- **Every** pointer the reload gives, with `x` unrevealed and `v[7] = 0`
written with no read, has empty provenance. -/
theorem charwrite_unrevealed_no_access (b : BlockId) (off : Nat) (m' : Mem) (q : Ptr) :
    (pm xU pStored).Load .ptr 8 (.blk 1 0 .whole) b off m' (.ptr q) → ∃ a, q = .addr a := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.blk 1 0 .whole) _ _ _ _ at hR
  cases hR
  simp only [pm, show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true, Option.some.injEq] at hb
  subst hb
  generalize hv : Val.ptr q = v at hD
  change Mem.Decode (pm xU pStored) .ptr (Mem.getBytes (pBlk pStored) 0 8) m' v at hD
  have hun : ∀ (M : Mem), Mem.RevealFrags (pm xU pStored) (Mem.getBytes (pBlk pStored) 0 8) M →
      ∀ v b blk a, ¬ Mem.Cand M v b blk a := by
    rintro M hr v b blk a ⟨hb', -, -, hx, -⟩
    have := revealFrags_exposed hr b
    rw [hb'] at this
    by_cases h0 : b = 0
    · subst h0; simp [pm, xU, xBlk] at this; simp [this] at hx
    · by_cases h1 : b = 1
      · subst h1; simp [pm, pBlk] at this; simp [this] at hx
      · simp [pm, h0, h1] at this
  cases hD with
  | ptrWhole hw =>
    have h : Mem.wholePtr (Mem.getBytes (pBlk pStored) 0 8) = none := by decide
    rw [h] at hw; cases hw
  | ptrInts _ hr _ hi =>
    cases hv
    cases hi with
    | none => exact ⟨_, rfl⟩
    | one hc => exact absurd hc (hun _ hr _ _ _ _)
    | two _ hc => exact absurd hc (hun _ hr _ _ _ _)
  | ptrIndet => cases hv
  | indet hc => exact absurd rfl hc

/-! ### Boundaries: `y` just below `x` -/

/-- The candidates of `0x1000` with `y` exposed just below `x` are at
most `y` (one past its end) and, when exposed, `x` (its start); that
they are candidates is `y_cand` and `x_cand_qm`. -/
theorem cand_qm (ex : Bool) (n : Nat) (c : Nat → AByte) (b : BlockId) (blk : Block) (a : Nat) :
    Mem.Cand (qm ex n c) 0x1000 b blk a →
      (b = 2 ∧ blk = yBlk ∧ a = 0x0ff0) ∨ (b = 0 ∧ ex = true ∧ blk = xBlk ex ∧ a = 0x1000) := by
  rintro ⟨hb, -, -, hx, ha, -⟩
  by_cases h0 : b = 0
  · subst h0; simp [qm] at hb; subst hb; simp [xBlk] at hx ha; exact .inr ⟨rfl, hx, rfl, ha.symm⟩
  by_cases h1 : b = 1
  · subst h1; simp [qm] at hb; subst hb; simp [pBlk] at ha
  by_cases h2 : b = 2
  · subst h2; simp [qm] at hb; subst hb; simp [yBlk] at ha; exact .inl ⟨rfl, rfl, ha.symm⟩
  simp [qm, h0, h1, h2] at hb

theorem y_cand (ex : Bool) (n : Nat) (c : Nat → AByte) : Mem.Cand (qm ex n c) 0x1000 2 yBlk 0x0ff0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem x_cand_qm (n : Nat) (c : Nat → AByte) : Mem.Cand (qm true n c) 0x1000 0 (xBlk true) 0x1000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

/-- **The lower-only boundary.** With `x` unexposed and `y` exposed
ending at `x`'s address, `v[7] = 0` with no read reloads `p` as `y`'s
one-past pointer: nonempty provenance. -/
theorem lower_only_reload :
    (qm false 0 pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm false 1 pStored) (.ptr (.blk 2 16 .whole)) :=
  .mk (.blk rfl rfl rfl (by decide) (p_aligned _ _ rfl)) rfl
    (.ptrInts (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) (by decide) (revealFrags_stored _ (xBlk false) rfl rfl rfl) rfl
      (.one (v := BitVec.ofNat 64 0x1000) (y_cand false 0 pStored) (fun b' blk' a' h => by
        rcases cand_qm false 0 pStored b' blk' a' h with ⟨rfl, -, -⟩ | ⟨-, h, -⟩
        · rfl
        · cases h)))

/-- **Every** such reload is `y`'s one-past pointer. -/
theorem lower_only_reload_every (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (qm false 0 pStored).Load .ptr 8 (.blk 1 0 .whole) b off m' v → v = .ptr (.blk 2 16 .whole) := by
  intro h
  obtain ⟨-, -, -, q, rfl, hc⟩ := reload_every (ints := [0, 0x10, 0, 0, 0, 0, 0, 0]) rfl (by decide)
    (fun _ h => revealFrags_id h (stored_frags _ (xBlk false) rfl rfl)) rfl h
  cases hc with
  | none hn => exact absurd (y_cand false 0 pStored) (hn 2 _ _)
  | one hc' _ =>
    rcases cand_qm false 0 pStored _ _ _ hc' with ⟨rfl, rfl, rfl⟩ | ⟨-, h, -⟩
    · rfl
    · cases h
  | two hne hc₁ hc₂ =>
    rcases cand_qm false 0 pStored _ _ _ hc₁ with ⟨rfl, -, -⟩ | ⟨-, h, -⟩
    · rcases cand_qm false 0 pStored _ _ _ hc₂ with ⟨rfl, -, -⟩ | ⟨-, h, -⟩
      · exact absurd rfl hne
      · cases h
    · cases h

/-- **The lower-only boundary, from the start**: the store `v[7] = 0`
with `x` unexposed and `y` exposed, in every execution, then the reload
(every one is `y`'s one-past pointer, `lower_only_reload_every`). The
bytes still spell the boundary address `0x1000`; a store that changes the
address (`4` into the low byte, `0x1004`) would not reload past `y`, an
untested consequence of `Mem.Cand`. -/
theorem lower_only_chain :
    (qm false 0 pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) 1 7 (qm false 0 pStored) ∧
      (∀ b off m', (qm false 0 pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) b off m' →
        m' = qm false 0 pStored) ∧
      (qm false 0 pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm false 1 pStored) (.ptr (.blk 2 16 .whole)) := by
  refine ⟨?_, fun b off m' h => ?_, lower_only_reload⟩
  · rw [← qm_upd1]
    exact .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl
  · rw [store_every (B := pBlk pFrags) rfl h, qm_upd1]

/-- And `*p`, an access of 4 bytes one past `y`'s end, is undefined: no
`Mem.Resolve`, so no `Mem.Load`. -/
theorem lower_only_no_access (m : Mem) (hm : m.blocks 2 = some yBlk) (al : Nat) (b : BlockId) (off : Nat)
    (m' : Mem) (v : Val) : ¬ m.Load (.int 4 true) al (.blk 2 16 .whole) b off m' v := by
  rintro ⟨hR, -, -⟩
  change Mem.Resolve _ (.blk 2 16 .whole) _ _ _ _ at hR
  cases hR with
  | blk hb _ _ hsz => rw [hm] at hb; cases hb; simp [yBlk, Chunk.size] at hsz

/-! ### Two decodes at the boundary of two exposed objects -/

/-- `RevealPtr` keeps the ambiguity counter. -/
theorem revealPtr_ambNext {m m' : Mem} {q : Ptr} (h : Mem.RevealPtr m q m') : m'.ambNext = m.ambNext := by
  cases h with
  | blk hv | amb hv => cases hv <;> rfl
  | addr => rfl

/-- `RevealDead` keeps the ambiguity counter, every class and every
recorded choice. -/
theorem revealDead_amb {m m' : Mem} {q : Ptr} (h : Mem.RevealDead m q m') :
    m'.ambNext = m.ambNext ∧ m'.ambRep = m.ambRep ∧ m'.ambChoice = m.ambChoice := by
  cases h <;> exact ⟨rfl, rfl, rfl⟩

/-- `RevealFrags` keeps the ambiguity counter. -/
theorem revealFrags_ambNext {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') :
    m'.ambNext = m.ambNext := by
  induction h with
  | nil => rfl
  | fragLive _ hr _ ih =>
    rw [ih]; exact revealPtr_ambNext hr
  | fragDead _ hr _ ih => rw [ih]; exact (revealDead_amb hr).1
  | other _ _ ih => exact ih

/-- A decode by `Mem.Decode.ptrInts` (bytes that are not one pointer's
fragments in order, `wholePtr bs = none`) that gives an ambiguous pointer
gives it the next identifier and moves the counter on: two such decodes
with nothing between them get successive, distinct identifiers. (A
pointer copied whole, `Decode.ptrWhole`, keeps its own.) -/
theorem ptrInts_amb_fresh {m m' : Mem} {bs : List AByte} {b₁ b₂ i : Nat}
    (h : Mem.Decode m .ptr bs m' (.ptr (.amb b₁ b₂ i .whole))) (hw : Mem.wholePtr bs = none) :
    i = m.ambNext ∧ m'.ambNext = m.ambNext + 1 := by
  generalize hv : Val.ptr (.amb b₁ b₂ i .whole) = v at h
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

/-- `RevealPtr` keeps every class and recorded choice. -/
theorem revealPtr_choices {m m' : Mem} {q : Ptr} (h : Mem.RevealPtr m q m') :
    m'.ambRep = m.ambRep ∧ m'.ambChoice = m.ambChoice := by
  cases h with
  | blk hv | amb hv => cases hv <;> exact ⟨rfl, rfl⟩
  | addr => exact ⟨rfl, rfl⟩

/-- `RevealFrags` keeps every class and recorded choice. -/
theorem revealFrags_choices {m m' : Mem} {bs : List AByte} (h : Mem.RevealFrags m bs m') :
    m'.ambRep = m.ambRep ∧ m'.ambChoice = m.ambChoice := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | fragLive _ hr _ ih =>
    obtain ⟨h₁, h₂⟩ := revealPtr_choices hr
    exact ⟨ih.1.trans h₁, ih.2.trans h₂⟩
  | fragDead _ hr _ ih =>
    obtain ⟨-, h₁, h₂⟩ := revealDead_amb hr
    exact ⟨ih.1.trans h₁, ih.2.trans h₂⟩
  | other _ _ ih => exact ih

/-- **A reconstructing decode keeps earlier links and choices**: a decode
by `Mem.Decode.ptrInts` that gives an ambiguity changes no class and no
recorded choice of the memory supplied to the decoder (including any
commitment the access made before decoding) (it moves the counter, `ptrInts_amb_fresh`, and may
reveal the address of a live fragment's block, `Mem.RevealFrags`), so a
reload after a link and a commit leaves both in place. -/
theorem ptrInts_keeps_choices {m m' : Mem} {bs : List AByte} {b₁ b₂ i : Nat}
    (h : Mem.Decode m .ptr bs m' (.ptr (.amb b₁ b₂ i .whole))) (hw : Mem.wholePtr bs = none) :
    m'.ambRep = m.ambRep ∧ m'.ambChoice = m.ambChoice := by
  generalize hv : Val.ptr (.amb b₁ b₂ i .whole) = v at h
  cases h with
  | ptrWhole hw' => rw [hw] at hw'; cases hw'
  | ptrInts _ hr _ hi =>
    cases hi with
    | none => cases hv
    | one => cases hv
    | two => exact ⟨(revealFrags_choices hr).1, (revealFrags_choices hr).2⟩
  | ptrIndet => cases hv
  | indet hc => exact absurd rfl hc

/-- A load of `p` whose bytes reconstruct the boundary address is the
ambiguity between `y` (one past its end) and `x` (its start), with the
next identifier. -/
theorem boundary_load (n : Nat) (c : Nat → AByte)
    (hr : Mem.RevealFrags (qm true n c) (Mem.getBytes (pBlk c) 0 8) (qm true n c))
    (hi : Mem.intBytes (qm true n c) (Mem.getBytes (pBlk c) 0 8) = some [0, 0x10, 0, 0, 0, 0, 0, 0])
    (hw : Mem.wholePtr (Mem.getBytes (pBlk c) 0 8) = none) :
    (qm true n c).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true (n + 1) c) (.ptr (.amb 2 0 n .whole)) :=
  .mk (.blk rfl rfl rfl (Nat.le_refl _) (p_aligned _ _ rfl)) rfl
    (.ptrInts hw hr hi (.two (b₁ := 2) (b₂ := 0) (by decide) (y_cand true n c) (x_cand_qm n c) rfl rfl))

/-- **Every** such load is that ambiguity. -/
theorem boundary_load_every (n : Nat) (c : Nat → AByte)
    (hr : ∀ M', Mem.RevealFrags (qm true n c) (Mem.getBytes (pBlk c) 0 8) M' → M' = qm true n c)
    (hi : Mem.intBytes (qm true n c) (Mem.getBytes (pBlk c) 0 8) = some [0, 0x10, 0, 0, 0, 0, 0, 0])
    (hw : Mem.wholePtr (Mem.getBytes (pBlk c) 0 8) = none) (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (qm true n c).Load .ptr 8 (.blk 1 0 .whole) b off m' v → m' = qm true (n + 1) c ∧ v = .ptr (.amb 2 0 n .whole) := by
  intro h
  obtain ⟨-, -, hm, q, rfl, hc⟩ := reload_every rfl hw hr hi h
  refine ⟨hm, ?_⟩
  cases hc with
  | none hn => exact absurd (y_cand true n c) (hn 2 _ _)
  | one _ hu => exact absurd ((hu _ _ _ (y_cand true n c)).trans (hu _ _ _ (x_cand_qm n c)).symm) (by decide)
  | two hne hc₁ hc₂ h₁ h₂ =>
    rcases cand_qm true n c _ _ _ hc₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
    · rcases cand_qm true n c _ _ _ hc₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, rfl, rfl⟩
      · exact absurd rfl hne
      · rfl
    · exact absurd h₁ (by decide)

/-- Two distinct ambiguities with the same candidates, neither with a
recorded choice, the upper candidate a live object block
(`isLiveObject`), are related only by a link at
equal offsets (`Mem.SameObj.ambLink`, `Mem.link`), and every result is
that one. With both candidates live, as after normalisation, they are in
one object at equal offsets under either common interpretation, so
neither is picked; with the lower dead, normalisation has already made
both `&b₂`, compared by the block rule. `Red.ptrRel` and `Red.ptrDiff`
apply `Mem.norm` to their operands first, so this is the case of operands
that are still distinct unresolved ambiguities after normalisation. -/
theorem sameObj_distinct_amb (m : Mem) (b₁ b₂ i j : Nat) (hij : i ≠ j) (hi : m.choiceOf i = none)
    (hj : m.choiceOf j = none) (hl : m.isLiveObject b₂) :
    Mem.SameObj m (.amb b₁ b₂ i .whole) (.amb b₁ b₂ j .whole) (m.link i j) b₂ 0 0 ∧
      ∀ m' b o₁ o₂, Mem.SameObj m (.amb b₁ b₂ i .whole) (.amb b₁ b₂ j .whole) m' b o₁ o₂ →
        m' = m.link i j ∧ b = b₂ ∧ o₁ = 0 ∧ o₂ = 0 := by
  refine ⟨.ambLink hij hi hj hl, fun m' b o₁ o₂ h => ?_⟩
  cases h with
  | ambSame => exact absurd rfl hij
  | ambLink => exact ⟨rfl, rfl, rfl, rfl⟩
  | ambUpLow hac => exact absurd rfl hac
  | ambLowUp hac => exact absurd rfl hac

/-- With one of two distinct identifiers already committed (a raw
pointer, before normalisation), no rule relates them, in either order.
When `j` is in another, unresolved class, `link i j` would make `j`
inherit `i`'s choice while the rule reports the upper block, and
`link j i` would make `i` follow `j`'s class, discarding `i`'s choice;
when the two already share a class, the link changes nothing, and the
premise that neither has a choice is what rules the pair out. -/
theorem sameObj_amb_committed_none (m : Mem) (b₁ b₂ i j : Nat) (hij : i ≠ j) (s : Bool)
    (hi : m.choiceOf i = some s) (m' : Mem) (b : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.amb b₁ b₂ i .whole) (.amb b₁ b₂ j .whole) m' b o₁ o₂ ∧
      ¬ Mem.SameObj m (.amb b₁ b₂ j .whole) (.amb b₁ b₂ i .whole) m' b o₁ o₂ := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h <;> simp_all

/-- Two ambiguities that share exactly one candidate `b`, the upper of
`.amb a b i .whole` and the lower of `.amb b c j .whole` (what two reconstructed loads
of pointers to the start of `b` and one past its end give, for three
adjacent live, exposed objects `a`, `b`, `c`; the statement takes the two
values as given), with `i ≠ j`, every identifier its own representative,
no recorded choice for either, and `b` a live object block, are in `b`,
at its start and one past its end, in either order, and both record
`b`. -/
theorem sameObj_shared_amb (m : Mem) (a b c i j : Nat) (hac : a ≠ c) (hrep : ∀ k, m.ambRep k = k)
    (hij : i ≠ j) (hi : m.ambChoice i = none) (hj : m.ambChoice j = none) (hl : m.isLiveObject b) :
    (∃ m', Mem.SameObj m (.amb a b i .whole) (.amb b c j .whole) m' b 0 (m.blockSize b) ∧
      m'.choiceOf i = some true ∧ m'.choiceOf j = some false) ∧
    (∃ m', Mem.SameObj m (.amb b c j .whole) (.amb a b i .whole) m' b (m.blockSize b) 0 ∧
      m'.choiceOf i = some true ∧ m'.choiceOf j = some false) := by
  have hi' : m.choiceOf i = none := by simp [Mem.choiceOf, hrep, hi]
  have hj' : m.choiceOf j = none := by simp [Mem.choiceOf, hrep, hj]
  have hr : m.ambRep i ≠ m.ambRep j := by simp [hrep, hij]
  refine ⟨⟨_, .ambUpLow hac (by simp [Mem.choiceOf, hrep, hi]) hj' hr hl, ?_⟩, ⟨_, .ambLowUp hac hi' hj' hr hl, ?_⟩⟩ <;>
    simp [Mem.commit, Mem.choiceOf, hrep, hi, hj, hij, Ne.symm hij]

/-- With the first committed to its other candidate `a` (so normalised to
one past `a`), the pair is undefined: neither block rule applies to one
past `a` against the ambiguity between `b` and `c`. -/
theorem sameObj_shared_committed_other_none (m m' : Mem) (a b c j : Nat) (hab : a ≠ b) (hac : a ≠ c)
    (bk : BlockId) (o₁ o₂ : Nat) :
    ¬ Mem.SameObj m (.blk a (m.blockSize a) .whole) (.amb b c j .whole) m' bk o₁ o₂ := by
  intro h; cases h <;> simp_all

/-- **The positive control** for one reconstructed and one intact
pointer: one past `y` (intact, `.blk 2 16 .whole`) against the boundary ambiguity
commits it to `y` (`Mem.SameObj.firstAmb`). -/
theorem sameObj_blk_amb_control (n : Nat) (c : Nat → AByte) :
    Mem.SameObj (qm true (n + 1) c) (.blk 2 16 .whole) (.amb 2 0 n .whole)
      ((qm true (n + 1) c).commit (.amb 2 0 n .whole) false) 2 16 16 ∧
      ((qm true (n + 1) c).commit (.amb 2 0 n .whole) false).norm (.amb 2 0 n .whole) = .blk 2 16 .whole :=
  ⟨.firstAmb ⟨_, rfl, rfl, rfl⟩, by simp [Mem.commit, Mem.choiceOf, Mem.norm, qm, Mem.blockSize, yBlk]⟩

/-- The two loads, threaded, and the memory premise of `Red.ptrRel`
after its operands are evaluated: neither identifier has a recorded
choice and both objects are alive, so `Mem.norm` keeps them, and
`Mem.SameObj` relates them only by linking them, at equal offsets
(`sameObj_distinct_amb`). -/
theorem boundary_two_loads (c : Nat → AByte)
    (hr : ∀ n, Mem.RevealFrags (qm true n c) (Mem.getBytes (pBlk c) 0 8) (qm true n c))
    (hi : ∀ n, Mem.intBytes (qm true n c) (Mem.getBytes (pBlk c) 0 8) = some [0, 0x10, 0, 0, 0, 0, 0, 0])
    (hw : Mem.wholePtr (Mem.getBytes (pBlk c) 0 8) = none) :
    (qm true 0 c).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 1 c) (.ptr (.amb 2 0 0 .whole)) ∧
      (qm true 1 c).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 2 c) (.ptr (.amb 2 0 1 .whole)) ∧
      (qm true 2 c).norm (.amb 2 0 0 .whole) = .amb 2 0 0 .whole ∧ (qm true 2 c).norm (.amb 2 0 1 .whole) = .amb 2 0 1 .whole ∧
      Mem.SameObj (qm true 2 c) (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) ((qm true 2 c).link 0 1) 0 0 0 ∧
      ∀ m' b o₁ o₂, Mem.SameObj (qm true 2 c) (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) m' b o₁ o₂ →
        m' = (qm true 2 c).link 0 1 ∧ b = 0 ∧ o₁ = 0 ∧ o₂ = 0 :=
  ⟨boundary_load 0 c (hr 0) (hi 0) hw, boundary_load 1 c (hr 1) (hi 1) hw, rfl, rfl,
    sameObj_distinct_amb _ 2 0 0 1 (by decide) rfl rfl ⟨_, rfl, rfl, rfl⟩⟩

/-- **The link makes later uses pick alike.** After `p <= q` links the
two boundary ambiguities `r` (identifier 0) and `s` (1), a use of `s`
that picks `x` (as a load does, `boundary_deref`) picks `x` for `r` too,
so `r - 1`, the last element of `y` under `r`'s lower interpretation
(6.5.6p8), is no longer available, and the same in the other direction;
without the link `r` would stay ambiguous. A later opposite pick through
the other alias is no overwrite: after committing through `r` to `x`, a
commit through `s` to `y` leaves both at `x`. The load and arithmetic
themselves are in VerifiedCC/C/SemTestsPtrBytesRed.lean
(`link_load_then_sub`, `link_sub_then_load`). -/
theorem link_picks_alike (c : Nat → AByte) :
    (((qm true 2 c).link 0 1).commit (.amb 2 0 1 .whole) true).norm (.amb 2 0 0 .whole) = .blk 0 0 .whole ∧
      (((qm true 2 c).link 0 1).commit (.amb 2 0 0 .whole) true).norm (.amb 2 0 1 .whole) = .blk 0 0 .whole ∧
      ((qm true 2 c).commit (.amb 2 0 1 .whole) true).norm (.amb 2 0 0 .whole) = .amb 2 0 0 .whole ∧
      ((((qm true 2 c).link 0 1).commit (.amb 2 0 0 .whole) true).commit (.amb 2 0 1 .whole) false).norm (.amb 2 0 0 .whole) =
        .blk 0 0 .whole ∧
      ((((qm true 2 c).link 0 1).commit (.amb 2 0 0 .whole) true).commit (.amb 2 0 1 .whole) false).norm (.amb 2 0 1 .whole) =
        .blk 0 0 .whole := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Mem.link, Mem.commit, Mem.choiceOf, Mem.norm, qm, Mem.aliveB, xBlk, yBlk]

/-- **The memory premise of `*slot < *slot` at the boundary**: `p`
holding the integer bytes of `0x1000`. The two loads give the
ambiguities with successive identifiers (`boundary_load_every_ints`),
`Mem.norm` keeps them, and `Mem.SameObj` relates them only by linking
them, at equal offsets; the comparison steps themselves, `<` 0 and `<=`
1, are VerifiedCC/C/SemTestsPtrBytesRed.lean `boundary_rel` on the
operand values with empty footprints, and `boundary_rel_reads`, a
positive witness with one supplied read of `p`'s slot per operand (#440;
subtraction takes the same `Mem.SameObj` rules: the intake admits the
fixed-stride `int *` subtraction since #706, and refuses one of variably
modified pointers by `slice.vla`). -/
theorem boundary_two_loads_ints :
    (qm true 0 pInts).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 1 pInts) (.ptr (.amb 2 0 0 .whole)) ∧
      (qm true 1 pInts).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 2 pInts) (.ptr (.amb 2 0 1 .whole)) ∧
      (qm true 2 pInts).norm (.amb 2 0 0 .whole) = .amb 2 0 0 .whole ∧ (qm true 2 pInts).norm (.amb 2 0 1 .whole) = .amb 2 0 1 .whole ∧
      Mem.SameObj (qm true 2 pInts) (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) ((qm true 2 pInts).link 0 1) 0 0 0 ∧
      ∀ m' b o₁ o₂, Mem.SameObj (qm true 2 pInts) (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) m' b o₁ o₂ →
        m' = (qm true 2 pInts).link 0 1 ∧ b = 0 ∧ o₁ = 0 ∧ o₂ = 0 :=
  boundary_two_loads pInts (fun _ => revealFrags_ints _) (fun _ => rfl) (by decide)

/-- **Every** load of `p` holding the integer bytes of `0x1000`, from any
counter, is the boundary ambiguity with that identifier. -/
theorem boundary_load_every_ints (n : Nat) (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (qm true n pInts).Load .ptr 8 (.blk 1 0 .whole) b off m' v →
      m' = qm true (n + 1) pInts ∧ v = .ptr (.amb 2 0 n .whole) :=
  boundary_load_every n pInts (fun _ h => revealFrags_id h (ints_frags _)) rfl (by decide) b off m' v

/-- **The memory premise of `p <= p` after `v[7] = v[7]` at the
boundary**: the same, for the bytes the character copy leaves (the
comparison step: `boundary_rel`, and with one supplied read of `p`'s
slot per operand, `boundary_rel_reads`). -/
theorem boundary_two_loads_stored :
    (qm true 0 pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 1 pStored) (.ptr (.amb 2 0 0 .whole)) ∧
      (qm true 1 pStored).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 2 pStored) (.ptr (.amb 2 0 1 .whole)) ∧
      (qm true 2 pStored).norm (.amb 2 0 0 .whole) = .amb 2 0 0 .whole ∧ (qm true 2 pStored).norm (.amb 2 0 1 .whole) = .amb 2 0 1 .whole ∧
      Mem.SameObj (qm true 2 pStored) (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) ((qm true 2 pStored).link 0 1) 0 0 0 ∧
      ∀ m' b o₁ o₂, Mem.SameObj (qm true 2 pStored) (.amb 2 0 0 .whole) (.amb 2 0 1 .whole) m' b o₁ o₂ →
        m' = (qm true 2 pStored).link 0 1 ∧ b = 0 ∧ o₁ = 0 ∧ o₂ = 0 :=
  boundary_two_loads pStored (fun _ => revealFrags_stored _ (xBlk true) rfl rfl rfl) (fun _ => rfl) (by decide)

/-- **The boundary, from the start.** Only `y` is exposed and `p` holds
`&x`: the read of `v[7]` exposes `x` (so `x` becomes the second
candidate) and reads 0, the store gives `pStored`, and the reloads are
the ambiguities of `boundary_two_loads_stored`, each step in every
execution. -/
theorem boundary_stored_chain :
    (qm false 0 pFrags).Load (.int 1 false) 1 (.blk 1 7 .whole) 1 7 (qm true 0 pFrags) (.int 0) ∧
      (∀ b off m' v, (qm false 0 pFrags).Load (.int 1 false) 1 (.blk 1 7 .whole) b off m' v →
        m' = qm true 0 pFrags ∧ v = .int 0) ∧
      (qm true 0 pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) 1 7 (qm true 0 pStored) ∧
      (∀ b off m', (qm true 0 pFrags).Store (.int 1 false) 1 (.blk 1 7 .whole) (.int 0) b off m' →
        m' = qm true 0 pStored) ∧
      (∀ n b off m' v, (qm true n pStored).Load .ptr 8 (.blk 1 0 .whole) b off m' v →
        m' = qm true (n + 1) pStored ∧ v = .ptr (.amb 2 0 n .whole)) := by
  refine ⟨?_, fun b off m' v h => ?_, ?_, fun b off m' h => ?_, fun n => ?_⟩
  · rw [← qm_upd0]
    refine .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl ?_
    show Mem.Decode (qm false 0 pFrags) (.int 1 false) [.frag (.blk 0 0 .whole) 7] _ (.int 0)
    exact .int (ints := [0]) (.fragLive (show Mem.isAlive (qm false 0 pFrags) 0 from ⟨_, rfl, rfl⟩)
      (.blk (blk := xBlk false) rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl
  · obtain ⟨-, -, hE, hv⟩ := read_every (M := qm false 0 pFrags) rfl rfl h
    have := expose_known (X := xBlk false) rfl rfl rfl hE
    rw [qm_upd0] at this; subst this
    exact ⟨rfl, hv [0] rfl⟩
  · rw [← qm_upd1]
    exact .mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl (by writable_bytes) rfl
  · rw [store_every (B := pBlk pFrags) rfl h, qm_upd1]
  · exact boundary_load_every n pStored
      (fun _ h => revealFrags_id h (stored_frags _ (xBlk true) rfl rfl)) rfl (by decide)

/-- **A dereference at the boundary** reads `x`, the upper candidate, and
records that choice (`Mem.Load` commits the second block). -/
theorem boundary_deref (n : Nat) (c : Nat → AByte) :
    (qm true (n + 1) c).Load (.int 4 true) 4 (.amb 2 0 n .whole) 0 0
      ((qm true (n + 1) c).commit (.amb 2 0 n .whole) true) (.int 0) ∧
      ((qm true (n + 1) c).commit (.amb 2 0 n .whole) true).ambChoice n = some true := by
  refine ⟨.mk (.amb rfl rfl rfl (by decide) (x_aligned _ true rfl)) rfl
    (.int (ints := [0, 0, 0, 0])
      (.other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) <|
        .other (fun _ _ h => by cases h) <| .other (fun _ _ h => by cases h) .nil) rfl), ?_⟩
  simp [Mem.commit, Mem.choiceOf, qm]

/-- **Every** load through a fresh boundary ambiguity reads `x`, the
upper candidate, at offset 0, reads 0, and records the choice: never
`y`'s one-past location (6.5.3.2p4, 6.5.6p8). -/
theorem boundary_deref_every (n : Nat) (c : Nat → AByte) (b : BlockId) (off : Nat) (m' : Mem) (v : Val) :
    (qm true (n + 1) c).Load (.int 4 true) 4 (.amb 2 0 n .whole) b off m' v →
      b = 0 ∧ off = 0 ∧ m' = (qm true (n + 1) c).commit (.amb 2 0 n .whole) true ∧ v = .int 0 := by
  rintro ⟨hR, hb, hD⟩
  change Mem.Resolve _ (.amb 2 0 n .whole) _ _ _ _ at hR
  cases hR with
  | amb hb₂ =>
    simp only [qm, ite_true, Option.some.injEq] at hb₂; subst hb₂
    simp only [qm, ite_true, Option.some.injEq] at hb; subst hb
    change Mem.Decode ((qm true (n + 1) c).commit (.amb 2 0 n .whole) true) (.int 4 true)
      (Mem.getBytes (xBlk true) 0 4) m' v at hD
    cases hD with
    | int hE hi =>
      have := exposeFrags_x hE; subst this
      have h0 : Mem.intBytes ((qm true (n + 1) c).commit (.amb 2 0 n .whole) true) (Mem.getBytes (xBlk true) 0 4) =
        some [0, 0, 0, 0] := rfl
      rw [h0] at hi; cases hi; exact ⟨rfl, rfl, rfl, rfl⟩
    | indet _ _ hE hi =>
      have := exposeFrags_x hE; subst this
      have h0 : Mem.intBytes ((qm true (n + 1) c).commit (.amb 2 0 n .whole) true) (Mem.getBytes (xBlk true) 0 4) =
        some [0, 0, 0, 0] := rfl
      rw [h0] at hi; cases hi

/-- `p` holding the fragments of the ambiguous pointer `.amb 2 0 0 .whole`,
intact. -/
def ambFrags : Nat → AByte := fun i => .frag (.amb 2 0 0 .whole) i

/-- **The whole-pointer control.** Every load of `p` holding an
ambiguous pointer's fragments intact is that same ambiguity
(`Mem.Decode.ptrWhole`), with the memory unchanged and no new
identifier, so two loads of it are `SameObj.ambSame`, with no choice
recorded. -/
theorem whole_amb_control :
    (qm true 1 ambFrags).Load .ptr 8 (.blk 1 0 .whole) 1 0 (qm true 1 ambFrags) (.ptr (.amb 2 0 0 .whole)) ∧
      (∀ b off m' v, (qm true 1 ambFrags).Load .ptr 8 (.blk 1 0 .whole) b off m' v →
        m' = qm true 1 ambFrags ∧ v = .ptr (.amb 2 0 0 .whole)) ∧
      Mem.SameObj (qm true 1 ambFrags) (.amb 2 0 0 .whole) (.amb 2 0 0 .whole) (qm true 1 ambFrags) 0 0 0 := by
  have hw : Mem.wholePtr (Mem.getBytes (pBlk ambFrags) 0 8) = some (.amb 2 0 0 .whole) := by decide
  refine ⟨.mk (.blk rfl rfl rfl (by decide) (p_aligned _ _ rfl)) rfl (.ptrWhole hw), fun b off m' v h => ?_,
    .ambSame ⟨_, rfl, rfl, rfl⟩⟩
  obtain ⟨hR, hb, hD⟩ := h
  change Mem.Resolve _ (.blk 1 0 .whole) _ _ _ _ at hR
  cases hR
  simp only [qm, show ((1 : Nat) = 0) = False from by decide, ite_false, ite_true, Option.some.injEq] at hb
  subst hb
  change Mem.Decode (qm true 1 ambFrags) .ptr (Mem.getBytes (pBlk ambFrags) 0 8) m' v at hD
  cases hD with
  | ptrWhole hw' => rw [hw] at hw'; cases hw'; exact ⟨rfl, rfl⟩
  | ptrInts hw' => rw [hw] at hw'; cases hw'
  | ptrIndet hw' => rw [hw] at hw'; cases hw'
  | indet hc => exact absurd rfl hc

/-! ### A round trip through an integer (#440 PR 3b)

The model's side of tests/intake/accept/ptr-int.c: a pointer-to-integer
conversion of a pointer into the unexposed `x` exposes it
(`Mem.PtrToInt.blk`, `Mem.Expose`), and once exposed, the integers of
an interior byte and of one past the end convert back to pointers with
`x`'s provenance (`Mem.IntToPtr.one`), where before the exposure there
is no candidate. -/

/-- A pointer-to-integer conversion of `&x`, `x` not yet exposed, leaves
`x` exposed. -/
theorem ptrToInt_exposes {m' : Mem} {v : BitVec 64}
    (h : (pm (xBlk false) pStored).PtrToInt (.blk 0 0 .whole) m' v) :
    ∃ blk, m'.blocks 0 = some blk ∧ blk.exposed = true := by
  cases h with
  | blk _ _ hE =>
    obtain ⟨-, -⟩ := hE
    exact ⟨_, rfl, rfl⟩

/-- Before the exposure, `x` is no candidate of any address. -/
theorem unexposed_no_cand (v : Nat) (blk : Block) (a : Nat) :
    ¬ Mem.Cand (pm (xBlk false) pStored) v 0 blk a := by
  rintro ⟨hb, -, -, hx, -⟩
  simp [pm] at hb; subst hb; simp [xBlk] at hx

/-- Once exposed, any candidate of an address is `x`. -/
theorem x_only_cand_any (v : Nat) (b : BlockId) (blk : Block) (a : Nat) :
    Mem.Cand (pm (xBlk true) pStored) v b blk a → b = 0 := by
  rintro ⟨hb, -, -, -, ha, -⟩
  by_cases h0 : b = 0
  · exact h0
  · by_cases h1 : b = 1
    · subst h1; simp [pm] at hb; subst hb; simp [pBlk] at ha
    · simp [pm, h0, h1] at hb

/-- After the exposure, the integer of an interior byte of `x` and the
integer one past its end convert back to pointers into `x`. -/
theorem intToPtr_interior_onePast :
    (pm (xBlk true) pStored).IntToPtr (BitVec.ofNat 64 0x1002) (.blk 0 2 .whole) ∧
      (pm (xBlk true) pStored).IntToPtr (BitVec.ofNat 64 0x1004) (.blk 0 4 .whole) :=
  ⟨Mem.IntToPtr.one (v := BitVec.ofNat 64 0x1002) (b := 0) (blk := xBlk true) (a := 0x1000)
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ (x_only_cand_any _),
    Mem.IntToPtr.one (v := BitVec.ofNat 64 0x1004) (b := 0) (blk := xBlk true) (a := 0x1000)
      ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ (x_only_cand_any _)⟩

end VerifiedCC.C.SemTestsPtrBytes
