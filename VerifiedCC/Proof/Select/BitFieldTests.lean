/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.BitField

/-!
# Tests of the bit-field accesses' selected code

BF-2 (docs/design/BITFIELDS.md, section 3). The code selection gives a
bit-field load and store (`Select.selInstr`, by `Rules.bfLoadRule` and
`bfStoreRule`), run on `Mx` (`Mx.execs`) from a pointer in a register
to stack bytes, checked against the values the flat semantics gives
(`Bridge/FlatTests.lean`'s fixtures, the same bytes):

* `sel_bf_load`: an unsigned and a signed 3-bit field at bit 4 of
  `0x5F` (5 and -3), a signed 5-bit field across two bytes (bits 14 to
  18 of `0x7FFF`, `0x15`: -11), and a 64-bit field covering 8 bytes;
* `sel_bf_store`: 2 into the unsigned 3-bit field of `0x5F` (`0x2F`,
  the other bits and the next byte kept); 12 bits at bit 6 over three
  bytes, the middle one filled; a 32-bit `-1` into a 40-bit field (its
  sign extended); and an initialisation, the same code;
* `sel_bf_reserved`: a store whose middle byte, which the field fills,
  is reserved (`R`, which holds the flat machine's volatile bytes,
  `FAct.instr`'s `R x || V x`) goes wrong, as the flat store is
  undefined there: the store reads every byte that holds the field, so
  this rests on volatile bytes being refused (docs/design/BITFIELDS.md,
  BF-2), as are the flat semantics' and the bridge's (`NoVolHit`).

Selection's guard (`Rules.BfSel`) is `Proof/Select/OkTests.lean`'s
`bf_accepted`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select.BitFieldTests

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Rules

def fn0 : Mx.Func :=
  { name := { name := "f" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [] }

def FL0 : FlatLayout :=
  { symAddr := fun _ => none, frame := fun _ => none, stackLo := 0x100, top := 0x400, vols := [] }

/-- The pointer temporary, holding `0x100`. -/
def tp : Temp .ptr := ⟨0⟩

def act0 : Act :=
  { unit := 0, fn := fn0, base := 0x400, frame := { size := 0, outArea := 0, slotOff := fun _ => none },
    outSP := 0x400, regs := fun r => if r = tempReg tp then 0x100 else 0, heap := [], sp := 0x400 }

/-- Stack bytes `0x100` to `0x10F`: `bs` from `0x100`, then zeros. -/
def memOf (bs : List (BitVec 8)) : FMem := fun x =>
  if 0x100 ≤ x ∧ x < 0x110 then some (bs.getD (x - 0x100) 0) else none

/-- The bytes `0x100` to `0x107` of a memory. -/
def bytes8 (m : FMem) : List (Option (BitVec 8)) := (List.range 8).map fun i => m (0x100 + i)

/-- The 32-bit result of the selected load of `bf` (into `int`). -/
def runLoad (bf : LeanCFrontend.Ast.BitFieldLayout) (bs : List (BitVec 8)) : Option (BitVec 64) :=
  let x : Temp (.int .b64 true) := ⟨1⟩
  match execs [] FL0 (fun _ => false) act0 (memOf bs)
      (selInstr [] none (.bfload x (.temp tp) bf 8) 0).1 with
  | .ok (ρ, _) => some (ρ (tempReg x))
  | _ => none

/-- The bytes after the selected store of the `int` value `v` to `bf`. -/
def runStore (R : Nat → Bool) (bf : LeanCFrontend.Ast.BitFieldLayout) (bs : List (BitVec 8)) (v : BitVec 32)
    (ini : Bool := false) : Option (List (Option (BitVec 8))) :=
  match execs [] FL0 R act0 (memOf bs)
      (selInstr [] none (.bfstore (.temp tp) (.const (w := .b32) (s := true) v) bf 8 ini) 0).1 with
  | .ok (_, m) => some (bytes8 m)
  | _ => none

def bfU3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, false⟩
def bfS3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, true⟩
def bfW5s : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 14, 5, true⟩
def bf64 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 8, 0, 64, false⟩
def bf12 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 6, 12, false⟩
def bf40 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 8, 4, 40, true⟩

theorem sel_bf_load :
    runLoad bfU3 [0x5F] = some 5 ∧ runLoad bfS3 [0x5F] = some (BitVec.ofInt 64 (-3)) ∧
      runLoad bfW5s [0xFF, 0x7F, 0x05] = some (BitVec.ofInt 64 (-11)) ∧
      runLoad bf64 [1, 2, 3, 4, 5, 6, 7, 0x88] = some 0x8807060504030201 := by
  decide +kernel

theorem sel_bf_store :
    runStore (fun _ => false) bfU3 [0x5F, 0x09] 2 =
        some [some 0x2F, some 0x09, some 0, some 0, some 0, some 0, some 0, some 0] ∧
      runStore (fun _ => false) bf12 [0xAA, 0xAA, 0xAA] 0xABC =
        some [some 0x2A, some 0xAF, some 0xAA, some 0, some 0, some 0, some 0, some 0] ∧
      runStore (fun _ => false) bf40 [0x0A, 0, 0, 0, 0, 0xA0] (BitVec.ofInt 32 (-1)) =
        some [some 0xFA, some 0xFF, some 0xFF, some 0xFF, some 0xFF, some 0xAF, some 0, some 0] ∧
      runStore (fun _ => false) bfU3 [0x5F, 0x09] 2 (ini := true) =
        some [some 0x2F, some 0x09, some 0, some 0, some 0, some 0, some 0, some 0] := by
  decide +kernel

theorem sel_bf_reserved : runStore (fun x => x = 0x101) bf12 [0xAA, 0xAA, 0xAA] 0xABC = none := by
  decide +kernel

end VerifiedCC.Backend.X64.Select.BitFieldTests
