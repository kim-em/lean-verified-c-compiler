/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open

/-!
# Fixtures of the declaration-fit tests (`Open.declsFit`)

Definitions only, no assertions: `OpenTests` and `ImageTests` share
them here, so neither test module imports the other (code round 1 of
#1076, P2-9). That removes the one import dependency between them; it
does not by itself make every mutant fail first at its named test
(issue #1103 tracks the remaining attribution cases).
-/

namespace VerifiedCC.Target.OpenTests

open VerifiedCC.Target VerifiedCC.Target.Open

/-- A linked program with only foreign pieces: `.text` at `0x1000` (the
function `f` at offset 0, the object `t` at 8) and `.data` at `0x2000`
(the objects `x` at 0 and `y` at 16, the function `g` at 32), 48 bytes. -/
def declsL : Link.Linked where
  relro := []
  profile := .exe
  pieces := [Link.opaquePiece .text 0x1000 16 [("f", 0), ("t", 8)],
    Link.opaquePiece .data 0x2000 48 [("x", 0), ("y", 16), ("g", 32)]]
  externs := [("f", 1)]
  exported := []
  envRet := "f"
  symbols := [{ name := "f", size := 8, arity := some 1 }, { name := "t", func := false, size := 8 },
    { name := "x", func := false, size := 16 }, { name := "y", func := false, size := 16 },
    { name := "g", size := 16 }]

def declsF (objs : List (Label × Nat × Nat)) : Iface := { extNames := [], objs, objAligns := [], vols := [] }

/-- `declsL` with a split common tail at `[0x2010, 0x2018)`, where `y`
starts, and `y`'s symbol of recorded size `ySize`. -/
def tailL (ySize : Nat) : Link.Linked :=
  { declsL with
    symbols := declsL.symbols.map fun d => if d.name == "y" then { d with size := ySize } else d
    commonTails := [(0x2010, 0x2018)] }

/-- `tailL ySize` with the data piece's labels moved: `x` at `0x2000`
and `y` at `0x2000 + yOff`. -/
def tailAt (ySize yOff : Nat) (tails : List (Nat × Nat) := [(0x2010, 0x2018)]) : Link.Linked :=
  { tailL ySize with
    pieces := [Link.opaquePiece .text 0x1000 16 [("f", 0), ("t", 8)],
      Link.opaquePiece .data 0x2000 48 [("x", 0), ("y", yOff)]]
    commonTails := tails }

end VerifiedCC.Target.OpenTests
