/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.C.SemTestsVolatile

/-!
# Entry reads of volatile parameters (c-2a-iii-2d-2d)

The lowering reads an lvalue conversion by `LoadKind.entry` exactly at
`C.EntryRead`'s shape (`convKind`, `convKind_entry_iff`): a variable
read of a volatile parameter through its type with `volatile` removed,
as `C.paramRead` reads it. Fixtures, over `SemTestsVolatile`'s body
`bodyV` (`int a`, `volatile int b`):

* `b` read at `int` is `entry`, and C's read is `C.EntryRead`
  (through `convKind_entry_iff`, at an `AtomR` of the activation);
* `b` read at `volatile int` and `a` read at `int` are not `entry`, nor
  `C.EntryRead`;
* a non-parameter local `volatile int y` read at `int` (the parameter's
  shape, at a local) is not `entry`.
-/

namespace VerifiedCC.Proof.Lower.EntryReadTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C VerifiedCC.Proof.Lower
open VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.SemTestsVolatile (L intTy vintTy pVol bodyV actV readB entryRd entry_read)

/-- The lowered context of `bodyV`: `b` in slot 0, the body's entry-read
test (`entryAtOf`, as `funcCtx` sets it). -/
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
example : convKind ctxV readB = .entry := by decide +kernel

/-- ... and its C read is the entry read, by the pin `convKind_entry_iff`
(here in the direction `head_load`'s `.entry` branch does not need, as a
check that the lemma's two sides agree on this instance). -/
example : C.EntryRead ⟨L, actV⟩ entryRd := (convKind_entry_iff atomV).1 (by decide +kernel)

/-- **A read of `b` at its declared `volatile int` is not `entry`** (it
reads by `readKind`, a `vload`), and its conversion is no entry read. -/
example : convKind ctxV readBV ≠ .entry := by decide +kernel
example : ¬ C.EntryRead ⟨L, actV⟩ (.op (.conv .lvalue readBV false false []) intTy [.loc (.blk 0 0 .whole) []]) :=
  fun h => absurd ((convKind_entry_iff atomV).2 h) (by decide +kernel)

/-- **A read of the plain parameter `a` at `int` is not `entry`.** -/
example : convKind ctxV readA ≠ .entry := by decide +kernel
example : ¬ C.EntryRead ⟨L, actV⟩ (.op (.conv .lvalue readA false false []) intTy [.loc (.blk 0 4 .whole) []]) :=
  fun h => absurd ((convKind_entry_iff atomV).2 h) (by decide +kernel)

/-- A body with the volatile parameter `b` and a volatile automatic
object `y`. -/
def bodyY : FunctionBody :=
  { params := #[pVol], locals := #[{ name := "y", type := vintTy, align := 4, loc := default }], body := .block #[] #[] }
def ctxY : Lower.ECtx :=
  { T := Target.x86_64_linux, P := default, slotOf := fun _ => none, entryAt := entryAtOf bodyY }

/-- **A non-parameter local read at the stripped type is not `entry`**:
`y` read at `int` has the parameter read's shape, but `y` is no
parameter (`entryAtOf` tests the parameters only) ... -/
example : convKind ctxY (.mk (.var (.local "y")) intTy .lvalue default) = readKind ctxY.T ctxY.P.enums intTy ∧
    convKind ctxY (.mk (.var (.local "y")) intTy .lvalue default) ≠ .entry := by decide +kernel
/-- ... while `b` at `int`, in the same body, is. -/
example : convKind ctxY readB = .entry := by decide +kernel

end VerifiedCC.Proof.Lower.EntryReadTests
