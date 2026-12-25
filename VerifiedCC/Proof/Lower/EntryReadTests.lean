/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.ExprStuck
import VerifiedCC.C.SemTestsVolatile

/-!
# Entry reads of volatile parameters (c-2a-iii-2d-2d)

The lowering reads an lvalue conversion by `LoadKind.entry` exactly at
`C.EntryRead` (`convKind`, `convKind_entry_iff`): an lvalue conversion
carrying the entry-only marker (`fromCast`) of a variable read of a
volatile parameter through its type with `volatile` removed, as
`C.paramRead` reads it. Fixtures, over `SemTestsVolatile`'s body
`bodyV` (`int a`, `volatile int b`):

* `b` read at `int` with the marker is `entry`, and C's read is
  `C.EntryRead` (through `convKind_entry_iff`, at an `AtomR` of the
  activation);
* `b` read at `int` without the marker (as every source read is) is not
  `entry`, nor `C.EntryRead`: the shape alone is not the entry read;
* `b` read at `volatile int` and `a` read at `int`, marked, are not
  `entry`, nor `C.EntryRead`;
* `b` read at another unqualified integer type (`unsigned int`), or at
  `int` spelt under another name (`written`), marked, is not `entry`: the
  test is the exact stripped type;
* a non-parameter local `volatile int y` read at `int` (the parameter's
  shape, at a local), marked, is not `entry`;
* a stuck `entry` load whose slot condition holds: `b`'s slot 0 is a
  2-byte block, too short for the 4-byte read, so the lowered `entry`
  load has no step, and C's read of `b` goes wrong too
  (`step_loadEntry_stuck`).
-/

namespace VerifiedCC.Proof.Lower.EntryReadTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C VerifiedCC.Proof.Lower
open VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.SemTestsVolatile (L intTy vintTy pVol bodyV actV readB entryRd entry_read)

/-- A hand-built context for `actV`: `b` in slot 0, and the entry-read
test of `bodyV` (`entryAtOf`, as `funcCtx` sets it; `funcCtx` itself
would give `a` slot 0 and `b` slot 1). -/
def ctxV : Lower.ECtx :=
  { T := Target.x86_64_linux, P := default, slotOf := fun x => if x = "b" then some 0 else none,
    entryAt := entryAtOf bodyV }

/-- The lowered activation: slot 0 is block 0, `actV`'s `b`. -/
def GV : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 0 else none }

theorem atomV : AtomR ctxV GV L actV where
  T := rfl
  LT := rfl
  enums := rfl
  va := rfl
  slot x s h := by
    simp only [ctxV] at h
    split at h
    · subst_vars; cases h; rfl
    · cases h
  sym g ln h := by cases h
  str s _ h := by
    simp only [ctxV] at h
    obtain ⟨i, hi, -⟩ := by simpa using h
    exact absurd hi (by simp [show (default : Lower.UnitView).strings = #[] from rfl])
  entry _ _ := rfl

def readBV : Ast.Expr := .mk (.var (.local "b")) vintTy .lvalue default
def readA : Ast.Expr := .mk (.var (.local "a")) intTy .lvalue default

/-- **`volEntry`'s read of `b` is an `entry` load** ... -/
example : convKind ctxV readB true = .entry := by decide +kernel

/-- ... and its C read is the entry read, by the pin `convKind_entry_iff`
(here in the direction `head_load`'s `.entry` branch does not need, as a
check that the lemma's two sides agree on this instance). -/
example : C.EntryRead ⟨L, actV⟩ entryRd := (convKind_entry_iff atomV).1 (by decide +kernel)

/-- **The read of `b` at `int` without the marker is not `entry`**: the
shape of `C.paramRead`'s read, by an unmarked conversion, as a source
read would be, reads by `readKind`; and its conversion is no entry read. -/
example : convKind ctxV readB false = readKind ctxV.T ctxV.P.enums intTy ∧ convKind ctxV readB false ≠ .entry := by
  decide +kernel
example : ¬ C.EntryRead ⟨L, actV⟩ (.op (.conv .lvalue readB false false []) intTy [.loc (.blk 0 0 .whole) []]) :=
  fun h => absurd ((convKind_entry_iff atomV).2 h) (by decide +kernel)

/-- The load kinds of the lowered `b` read at `int` (`Lower.rvalue`, through
`rvalueNode`'s lvalue-conversion arm, which passes the conversion's own
`fromCast` to `convKind`), marked (`cst := true`) or not. -/
def loadKindsOf (cst : Bool) : List LoadKind :=
  match (rvalue ctxV (.mk (.conv .lvalue readB cst false []) intTy .rvalue default)).run {} with
  | .ok (_, st) => st.out.toList.filterMap fun | .instr (.load _ _ _ k) => some k | _ => none
  | .error _ => []

/-- **The lowering reads by the conversion's own marker**: the marked read
is one `entry` load, the unmarked one of the same shape one `readKind`
load. -/
example : loadKindsOf true = [.entry] ∧ loadKindsOf false = [readKind ctxV.T ctxV.P.enums intTy] ∧
    readKind ctxV.T ctxV.P.enums intTy ≠ .entry := by
  decide +kernel

/-- **A read of `b` at its declared `volatile int` is not `entry`** (it
reads by `readKind`, a `vload`), and its conversion is no entry read. -/
example : convKind ctxV readBV true ≠ .entry := by decide +kernel
example : ¬ C.EntryRead ⟨L, actV⟩ (.op (.conv .lvalue readBV true false []) intTy [.loc (.blk 0 0 .whole) []]) :=
  fun h => absurd ((convKind_entry_iff atomV).2 h) (by decide +kernel)

/-- **A read of the plain parameter `a` at `int` is not `entry`.** -/
example : convKind ctxV readA true ≠ .entry := by decide +kernel
example : ¬ C.EntryRead ⟨L, actV⟩ (.op (.conv .lvalue readA true false []) intTy [.loc (.blk 0 4 .whole) []]) :=
  fun h => absurd ((convKind_entry_iff atomV).2 h) (by decide +kernel)

/-- **`b` at another type with `volatile` removed is not `entry`**: at
`unsigned int` ... -/
example : convKind ctxV (.mk (.var (.local "b")) (.mk (.int .uint) {} none) .lvalue default) true ≠ .entry := by
  decide +kernel
/-- ... and at `int` as written through a typedef name (the `written`
field differs from the parameter's). -/
example : convKind ctxV (.mk (.var (.local "b")) (.mk (.int .int) {} (some "myint")) .lvalue default) true ≠ .entry := by
  decide +kernel

/-- A body with the volatile parameter `b` and a volatile automatic
object `y`. -/
def bodyY : FunctionBody :=
  { params := #[pVol], locals := #[{ name := "y", type := vintTy, align := 4, loc := default }], body := .block #[] #[] }
def ctxY : Lower.ECtx :=
  { T := Target.x86_64_linux, P := default, slotOf := fun _ => none, entryAt := entryAtOf bodyY }

/-- **A non-parameter local read at the stripped type is not `entry`**:
`y` read at `int` has the parameter read's shape, but `y` is no
parameter (`entryAtOf` tests the parameters only) ... -/
example : convKind ctxY (.mk (.var (.local "y")) intTy .lvalue default) true = readKind ctxY.T ctxY.P.enums intTy ∧
    convKind ctxY (.mk (.var (.local "y")) intTy .lvalue default) true ≠ .entry := by decide +kernel
/-- ... while `b` at `int`, in the same body, is. -/
example : convKind ctxY readB true = .entry := by decide +kernel

/-! ### A stuck entry read -/

/-- `b`'s block, 2 bytes: too short for an `int`. -/
def mShort : C.Mem := C.SemTestsVolatile.mem 2

/-- **The lowered `entry` read of slot 0 has no step** in `mShort`:
its block is a slot's (`IR.LoadOk` holds), but the 4-byte read is past
its end (`Mem.LoadV`). -/
theorem lc_entry_short (ρ : Cfg.Temps) :
    ¬ ∃ ρ' m', InstrStep GV ρ (.load (⟨0⟩ : Temp (.int .b32 true)) (.slot 0) 4 .entry) mShort ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | load he hl _ =>
    have hq : (Expr.slot 0).eval GV ρ = some (.ptr (.blk 0 0 .whole)) := by simp [Expr.eval, GV]
    rw [hq] at he; cases he
    obtain ⟨_, _, hL⟩ := C.Mem.LoadV.toLoad hl
    cases hL with
    | mk hr hb _ =>
      have : mShort.norm (.blk 0 0 .whole) = .blk 0 0 .whole := rfl
      rw [this] at hr
      cases hr with
      | blk hb' _ _ hsz _ =>
        simp [mShort, C.SemTestsVolatile.mem] at hb'; subst hb'
        simp [C.SemTestsVolatile.blk, Cfg.chunkOf] at hsz
        exact absurd hsz (by decide)

/-- **... and C's read of `b` at `int` goes wrong there**, by the
simulation's stuck-entry case (`step_loadEntry_stuck`), from the slot's
address. -/
theorem c_entry_short (ρ : Cfg.Temps) :
    Wrongs L actV (.op (.conv .lvalue readB true false []) intTy [.loc (.blk 0 0 .whole) []]) mShort :=
  step_loadEntry_stuck (n₁ := 0) (s := 0) (by decide) (by decide +kernel)
    (.inl ⟨_, _, .refl, by simp [Expr.eval, GV]⟩) (lc_entry_short ρ)

end VerifiedCC.Proof.Lower.EntryReadTests
