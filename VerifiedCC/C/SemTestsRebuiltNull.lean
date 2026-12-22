/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# A rebuilt pointer's test against null after its block dies (issue #805)

Definitions-only tests of the memory model for a pointer that a unit
loads from foreign integer bytes (a foreign thread-local's, or a foreign
data object's, initial pointer one past a private foreign object, which
has no block). The fixture: the address is `0x2000`, where an exposed
live object `n` (block 0, 4 bytes) begins. `Mem.IntToPtr` rebuilds the
address as `n`'s start (`rebuilt_into_neighbour`). While `n` lives, the
rebuilt pointer compares unequal to null (`rebuilt_ne_null_live`). Once
`n` has died, no `Mem.PtrEq` outcome exists for it against null
(`rebuilt_null_after_death_stuck`), so `Red.ptrEq` has no normal
reduction, although
in C17 the original pointer is still one past a live object, and
`p != 0` is defined and true (6.2.4p2, 6.5.6p8, 6.5.9p6):
docs/C-SEMANTICS.md, *Restrictions*, 7, and `docs/TRUST.md`'s
foreign-TLS premise. The load itself goes through `Mem.Decode.ptrInts`
(`load_live_into_neighbour`); a fresh load after the death rebuilds empty
provenance, whose test is defined (`load_dead_empty`,
`fresh_ne_null_dead`).
-/

namespace VerifiedCC.C.SemTestsRebuiltNull

open VerifiedCC.C

/-- `n`, the exposed `int` object at `0x2000`, live or dead. -/
def nBlk (alive : Bool) : Block :=
  { size := 4, align := 4, contents := fun _ => .int 0, alive := alive, addr := some 0x2000,
    exposed := true, born := 0, died := if alive then none else some 1, kind := .object true, owner := .unit,
    ty := .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := .mk (.int .int) {} none } }

/-- The memory with `n` only. -/
def nm (alive : Bool) : Mem :=
  { blocks := fun b => if b = 0 then some (nBlk alive) else none,
    next := 1, clock := 2, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

theorem n_only_cand (alive : Bool) (b : BlockId) (blk : Block) (a : Nat) :
    Mem.Cand (nm alive) 0x2000 b blk a → b = 0 := by
  rintro ⟨hb, -⟩
  by_cases h : b = 0
  · exact h
  · simp [nm, h] at hb

/-- **The address is rebuilt as `n`'s start** while `n` lives
(`Mem.IntToPtr.one`): the original object has no block, so `n` is the
only candidate. -/
theorem rebuilt_into_neighbour : (nm true).IntToPtr (BitVec.ofNat 64 0x2000) (.blk 0 0 .whole) :=
  .one (blk := nBlk true) (a := 0x2000) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    (n_only_cand true)

/-- While `n` lives, the rebuilt pointer compares unequal to null. -/
theorem rebuilt_ne_null_live : (nm true).PtrEq (.blk 0 0 .whole) (.addr 0) false := by
  have hl : Mem.LivePtr (nm true) (.blk 0 0 .whole) := ⟨nBlk true, rfl, rfl⟩
  have h := Mem.PtrEq.known (m := nm true) (p := .blk 0 0 .whole) (q := .addr 0) (a₁ := 0x2000) (a₂ := 0)
    hl trivial (fun b o₁ o₂ _ _ h => by cases h.2) rfl rfl
  simpa using h

/-- **Once `n` has died, the test against null has no outcome**: every
`Mem.PtrEq` rule needs both pointers live (`Mem.LivePtr`), so the
comparison has no normal reduction (`Red.ptrEq`) and the source goes
`wrong` (`RedUB.placed`), where C17 defines it. -/
theorem rebuilt_null_after_death_stuck (r : Bool) : ¬ (nm false).PtrEq (.blk 0 0 .whole) (.addr 0) r := by
  intro h
  have hl : ¬ Mem.LivePtr (nm false) (.blk 0 0 .whole) := by
    rintro ⟨blk, hb, ha⟩
    simp [nm] at hb; subst hb; simp [nBlk] at ha
  cases h with
  | known hp => exact hl hp
  | unknownNe hp => exact hl hp
  | unknownMay hp => exact hl hp

/-- The rebuilt pointer is a block pointer, which `Mem.norm` leaves as it
is, so `Red.ptrEq` asks exactly the `Mem.PtrEq` above. -/
theorem rebuilt_norm (alive : Bool) : (nm alive).norm (.blk 0 0 .whole) = .blk 0 0 .whole := rfl

/-- The foreign startup bytes of the pointer: the address `0x2000` as
eight little-endian integer bytes, with no provenance. -/
def pBytes : List AByte := [.int 0x00, .int 0x20, .int 0, .int 0, .int 0, .int 0, .int 0, .int 0]

theorem pBytes_reveal (m : Mem) : Mem.RevealFrags m pBytes m := by
  unfold pBytes
  repeat (first | exact .nil | refine .other (fun p i h => by cases h) ?_)

/-- **The load path**: a unit's pointer load of the bytes while `n`
lives (`Mem.Decode.ptrInts`) gives `n`'s start, the value
`rebuilt_null_after_death_stuck` tests once `n` has died (a copy of it,
held in a variable, keeps it: `Mem.Decode.ptrWhole`). -/
theorem load_live_into_neighbour : Mem.Decode (nm true) .ptr pBytes (nm true).bumpAmb (.ptr (.blk 0 0 .whole)) :=
  .ptrInts rfl (pBytes_reveal _) rfl rebuilt_into_neighbour

/-- The control: a fresh load after `n` has died finds no candidate and
rebuilds empty provenance, whose comparison with null is defined:
`q == 0` is false (`fresh_ne_null_dead`). -/
theorem load_dead_empty : Mem.Decode (nm false) .ptr pBytes (nm false).bumpAmb (.ptr (.addr (BitVec.ofNat 64 0x2000))) :=
  .ptrInts rfl (pBytes_reveal _) rfl (.none (fun b blk a h => by
    obtain ⟨hb, ha, -⟩ := h
    by_cases h0 : b = 0
    · subst h0; simp [nm] at hb; subst hb; simp [nBlk] at ha
    · simp [nm, h0] at hb))

theorem fresh_ne_null_dead : (nm false).PtrEq (.addr (BitVec.ofNat 64 0x2000)) (.addr 0) false := by
  have h := Mem.PtrEq.known (m := nm false) (p := .addr (BitVec.ofNat 64 0x2000)) (q := .addr 0)
    (a₁ := 0x2000) (a₂ := 0) trivial trivial (fun b o₁ o₂ _ _ h => by cases h.1) rfl rfl
  simpa using h

/-- The memory after the load (`load_live_into_neighbour`), and then after
`n` dies (`Mem.free`). -/
def mLoaded : Mem := (nm true).bumpAmb
def mDead : Mem := mLoaded.free 0 (nBlk true)

/-- The saved copy's bytes, as a typed store writes the loaded pointer
(`Mem.encode`): its eight fragments. -/
def savedBytes : List AByte := (List.range 8).map fun i => (.frag (.blk 0 0 .whole) i : AByte)

theorem encode_saved : Mem.encode .ptr (.ptr (.blk 0 0 .whole)) = some savedBytes := rfl

theorem n_dead : ¬ Mem.LivePtr mDead (.blk 0 0 .whole) := by
  simp [Mem.LivePtr, Mem.isAlive, mDead, mLoaded, Mem.free, Mem.update, Mem.bumpAmb, nBlk]

/-- **The saved copy**: reloaded after `n` has died, the stored bytes
are still `n`'s start (`Mem.Decode.ptrWhole`). -/
theorem saved_reload_dead : Mem.Decode mDead .ptr savedBytes mDead (.ptr (.blk 0 0 .whole)) :=
  .ptrWhole (by decide)

/-- Its comparison with null has no `Mem.PtrEq` outcome. -/
theorem saved_null_dead_stuck (r : Bool) : ¬ mDead.PtrEq (mDead.norm (.blk 0 0 .whole)) (mDead.norm (.addr 0)) r := by
  intro h
  cases h with
  | known hp => exact n_dead hp
  | unknownNe hp => exact n_dead hp
  | unknownMay hp => exact n_dead hp

/-- **The expression `saved != 0` has no normal reduction** there: no
`Red` rule takes the comparison of the reloaded pointer with null. -/
theorem saved_ne_null_no_red (X : Ctx) {a b fe ty} {f₁ f₂ : Footprint} :
    ¬ ∃ r' m', Red X (.op (.cmp .ne .pointer a b fe) ty [.val (.ptr (.blk 0 0 .whole)) f₁, .val (.ptr (.addr 0)) f₂])
      mDead r' m' := by
  rintro ⟨r', m', h⟩
  cases h <;> first
    | exact saved_null_dead_stuck _ (by assumption)
    | (rename_i ho _ _; rcases ho with h | h | h | h <;> cases h)
    | (rename_i i _ _ _ h; rcases i with _ | _ | i <;> simp at h)
    | (rename_i hn _ _ _; cases hn)
    | (rename_i h; simp [vmStride] at h)

end VerifiedCC.C.SemTestsRebuiltNull
