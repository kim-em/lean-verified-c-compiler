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
(or a slot) to stack bytes, against literal expected values (the
three-bit field at bit 4, the twelve-bit field at bit 6 and the
operand-signedness pair are also `Bridge/FlatTests.lean`'s cases). Each
memory maps only the bytes from `0x100` it is given, and each store's
result is the whole mapped range with one unmapped byte either side.

* `sel_bf_load`: an unsigned and a signed 3-bit field at bit 4 of
  `0x5F` (5 and -3), a signed 5-bit field at bits 14 to 18 of the
  little-endian `0x057FFF` (raw `0x15`: -11), a 64-bit field covering 8
  bytes, and a field at a nonzero unit offset and byte (through a
  register and through a slot);
* `sel_bf_load_dest`: the signed field's -3 into a signed 8-bit
  destination (low byte `0xFD`);
* `sel_bf_load_bounds`: a load succeeds with only its cover mapped, and
  goes wrong when a cover byte is reserved or unmapped;
* `sel_bf_store`: 2 into the unsigned 3-bit field of `0x5F` (`0x2F`,
  the other bits and bytes kept); 13 (truncated to 5) into it; 12 bits
  at bit 6 over three bytes, the middle one filled; a 32-bit `-1` into a
  40-bit field (its sign extended); the bits `0xFF` from a signed and an
  unsigned 8-bit operand into a 12-bit field (`0xFFF` and `0x0FF`, by
  the operand's signedness); a full 64-bit store; a field at a nonzero
  unit offset and byte; and an initialisation, the same code;
* `sel_bf_store_order`: the store's field-byte accesses, every read of a
  cover byte before the first write, and its reads' word;
* `sel_bf_reserved`: a store whose middle byte, which the field fills,
  is reserved (`R`, the ordinary reserved bytes) goes wrong;
* `sel_bf_readonly`: with the cover's last byte mapped but not writable,
  the load succeeds and the store and initialisation go wrong;
* `sel_bf_scratch` (by `#guard`): each rule's scratch registers lie in the range it
  returns and are written once, the load's destination last; and in a
  function, a load then a store with a computed value write distinct
  scratch registers.

Selection's guard (`Rules.BfSel`) is `Proof/Select/OkTests.lean`'s
`bf_accepted`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select.BitFieldTests

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Rules

def fn0 : Mx.Func :=
  { name := { name := "f" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [] }

/-- The stack: `0x100` to `0x3FF`, or to `top`. -/
def FLt (top : Nat := 0x400) : FlatLayout :=
  { symAddr := fun _ => none, frame := fun _ => none, stackLo := 0x100, top := top, vols := [] }

/-- The pointer temporary, holding `0x100`. -/
def tp : Temp .ptr := ⟨0⟩

/-- Slot 0 is at `0x100` too (`0x400 - 0x300`). -/
def act0 : Act :=
  { unit := 0, fn := fn0, base := 0x400,
    frame := { size := 0, outArea := 0, slotOff := fun s => if s = 0 then some 0x300 else none },
    outSP := 0x400, regs := fun r => if r = tempReg tp then 0x100 else 0, heap := [], sp := 0x400 }

/-- The bytes `bs` from `0x100`, and no other byte mapped. -/
def memOf (bs : List (BitVec 8)) : FMem := fun x =>
  if 0x100 ≤ x ∧ x < 0x100 + bs.length then bs[x - 0x100]? else none

/-- The bytes `0xFF` to `0x110`: past every fixture's mapped bytes. -/
def window (m : FMem) : List (Option (BitVec 8)) := (List.range 18).map fun i => m (0xFF + i)

/-- The register value the selected load of `bf` writes to `x`. -/
def runLoad {w : Bits} {s : Bool} (bf : LeanCFrontend.Ast.BitFieldLayout) (bs : List (BitVec 8))
    (R : Nat → Bool := fun _ => false) (x : Temp (.int w s) := ⟨1⟩) (p : Expr .ptr := .temp tp)
    (m : FMem := memOf bs) (top : Nat := 0x400) : Option (BitVec 64) :=
  match execs [] (FLt top) R act0 m (selInstr [] (vaFn none) (.bfload x p bf 8) 0).1 with
  | .ok (ρ, _) => some (ρ (tempReg x))
  | _ => none

/-- `runLoad` into a signed 64-bit destination. -/
abbrev load64 (bf : LeanCFrontend.Ast.BitFieldLayout) (bs : List (BitVec 8)) (R : Nat → Bool := fun _ => false)
    (p : Expr .ptr := .temp tp) (m : FMem := memOf bs) (top : Nat := 0x400) : Option (BitVec 64) :=
  runLoad (w := .b64) (s := true) bf bs R ⟨1⟩ p m top

/-- The bytes after the selected store of `v` to `bf`. -/
def runStore {w : Bits} {s : Bool} (bf : LeanCFrontend.Ast.BitFieldLayout) (bs : List (BitVec 8))
    (v : Expr (.int w s)) (ini : Bool := false) (R : Nat → Bool := fun _ => false) (p : Expr .ptr := .temp tp)
    (top : Nat := 0x400) : Option (List (Option (BitVec 8))) :=
  match execs [] (FLt top) R act0 (memOf bs) (selInstr [] (vaFn none) (.bfstore p v bf 8 ini) 0).1 with
  | .ok (_, m) => some (window m)
  | _ => none

/-- An `int` constant. -/
abbrev ci (v : BitVec 32) : Expr (.int .b32 true) := .const v

def bfU3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, false⟩
def bfS3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, true⟩
def bfW5s : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 14, 5, true⟩
def bf64 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 8, 0, 64, false⟩
def bf12 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 6, 12, false⟩
def bf40 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 8, 4, 40, true⟩
/-- Unit offset 2, bits 9 to 11: the cover is the one byte `0x103`, at bit 1. -/
def bfOff : LeanCFrontend.Ast.BitFieldLayout := ⟨2, 4, 9, 3, false⟩

/-- Distinct bytes around `bfOff`'s cover `0x0E` (its field 7). -/
def offBytes : List (BitVec 8) := [0x11, 0x22, 0x33, 0x0E, 0x55, 0x66]

theorem sel_bf_load :
    load64 bfU3 [0x5F] = some 5 ∧ load64 bfS3 [0x5F] = some (BitVec.ofInt 64 (-3)) ∧
      load64 bfW5s [0xFF, 0x7F, 0x05] = some (BitVec.ofInt 64 (-11)) ∧
      load64 bf64 [1, 2, 3, 4, 5, 6, 7, 0x88] = some 0x8807060504030201 ∧
      load64 bfOff offBytes = some 7 ∧ load64 bfOff offBytes (p := .slot 0) = some 7 := by
  decide +kernel

theorem sel_bf_load_dest :
    ((runLoad (w := .b8) (s := true) bfS3 [0x5F]).map (·.setWidth 8)) = some 0xFD ∧
      ((runLoad (w := .b8) (s := false) bfU3 [0x5F]).map (·.setWidth 8)) = some 5 := by
  decide +kernel

theorem sel_bf_load_bounds :
    load64 bf12 [0xAA, 0xAA, 0xAA] = some 0xAAA ∧ load64 bf12 [0xAA, 0xAA] = none ∧
      load64 bf12 [0xAA, 0xAA, 0xAA] (R := fun x => x = 0x101) = none ∧
      load64 bf12 [0xAA, 0xAA, 0xAA] (R := fun x => x = 0x102) = none ∧
      load64 bfU3 [0x5F] (R := fun x => x = 0x100) = none ∧ load64 bfU3 [] = none := by
  decide +kernel

theorem sel_bf_store :
    runStore bfU3 [0x5F, 0x09] (ci 2) = some (window (memOf [0x2F, 0x09])) ∧
      runStore bfU3 [0x0F, 0x09] (ci 13) = some (window (memOf [0x5F, 0x09])) ∧
      runStore bf12 [0xAA, 0xAA, 0xAA, 0xAA] (ci 0xABC) = some (window (memOf [0x2A, 0xAF, 0xAA, 0xAA])) ∧
      runStore bf40 [0x0A, 0, 0, 0, 0, 0xA0, 0x77] (ci (BitVec.ofInt 32 (-1))) =
        some (window (memOf [0xFA, 0xFF, 0xFF, 0xFF, 0xFF, 0xAF, 0x77])) ∧
      runStore bf12 [0, 0, 0, 0x77] (.const (w := .b8) (s := true) 0xFF) =
        some (window (memOf [0xC0, 0xFF, 0x03, 0x77])) ∧
      runStore bf12 [0, 0, 0, 0x77] (.const (w := .b8) (s := false) 0xFF) =
        some (window (memOf [0xC0, 0x3F, 0x00, 0x77])) ∧
      runStore bf64 [0xEE, 0xEE, 0xEE, 0xEE, 0xEE, 0xEE, 0xEE, 0xEE, 0x77]
          (.const (w := .b64) (s := false) 0x8807060504030201) =
        some (window (memOf [1, 2, 3, 4, 5, 6, 7, 0x88, 0x77])) ∧
      runStore bfOff offBytes (ci 2) = some (window (memOf [0x11, 0x22, 0x33, 0x04, 0x55, 0x66])) ∧
      runStore bfOff offBytes (ci 2) (p := .slot 0) =
        some (window (memOf [0x11, 0x22, 0x33, 0x04, 0x55, 0x66])) ∧
      runStore bfU3 [0x5F, 0x09] (ci 2) (ini := true) = some (window (memOf [0x2F, 0x09])) := by
  decide +kernel

/-- The memory accesses of selected code, in order: `(write?, displacement)`. -/
def accesses (is : List Mx.Instr) : List (Bool × Int) :=
  is.filterMap fun
    | .mov _ _ (.mem a) => some (false, a.disp)
    | .store _ a _ => some (true, a.disp)
    | _ => none

/-- The store of 0xABC to `bf12`'s three bytes (scratch from 0: the
merged word is computed from `tmpReg 9`, the word read). -/
def store12 : List Mx.Instr := (selInstr [] (vaFn none) (.bfstore (.temp tp) (ci 0xABC) bf12 8 false) 0).1

/-- The word the store's reads leave in `tmpReg 9`, run on its own:
every cover byte, the filled middle one included. -/
def readWord (bs : List (BitVec 8)) : Option (BitVec 64) :=
  match execs [] (FLt) (fun _ => false) act0 (memOf bs) (store12.takeWhile fun i => !(i matches .store ..)) with
  | .ok (ρ, _) => some (ρ (tmpReg 9))
  | _ => none

theorem sel_bf_store_order :
    accesses store12 = [(false, 2), (false, 1), (false, 0), (true, 0), (true, 1), (true, 2)] ∧
      readWord [0x12, 0x34, 0x56] = some 0x563412 := by
  decide +kernel

theorem sel_bf_reserved : runStore bf12 [0xAA, 0xAA, 0xAA] (ci 0xABC) (R := fun x => x = 0x101) = none := by
  decide +kernel

theorem sel_bf_readonly :
    load64 bf12 [0xAA, 0xAA, 0xAA] (top := 0x102) = some 0xAAA ∧
      runStore bf12 [0xAA, 0xAA, 0xAA] (ci 0xABC) (top := 0x102) = none ∧
      runStore bf12 [0xAA, 0xAA, 0xAA] (ci 0xABC) (ini := true) (top := 0x102) = none := by
  decide +kernel

/-- The scratch register a selected instruction writes (the ones a
bit-field access's code has), as its index. -/
def scratchOf : Mx.Instr → Option Nat
  | .mov _ d _ | .movx _ _ d _ | .alu _ _ d _ _ | .shift _ _ d _ _ =>
    if d.id % 3 = 1 then some (d.id / 3) else none
  | _ => none

/-- The scratch registers a tile from `k` writes are written once and lie
in `[k, k')`, for the `k'` it returns. -/
def scratchIn (c : List Mx.Instr × Nat) (k : Nat) : Bool :=
  let ss := c.1.filterMap scratchOf
  ss.Nodup && ss.all fun j => k ≤ j && j < c.2

/-- An `int` value with scratch of its own: `1 + 2`. -/
def sum12 : Expr (.int .b32 true) := .bin .add (ci 1) (ci 2)

def ld5 := selInstr [] (vaFn none) (.bfload (w := .b64) (s := true) ⟨1⟩ (.temp tp) bf12 8) 5
def st5 := selInstr [] (vaFn none) (.bfstore (.temp tp) sum12 bf12 8 false) 5

/-- A load of a field, then a store of a computed value to it. -/
def bfBody : List Cfg.Inst :=
  [.op (.bfload (w := .b32) (s := true) ⟨1⟩ (.slot 0) bf12 4),
    .op (.bfstore (.slot 0) (.bin .add (.temp ⟨1⟩) (ci 1)) bf12 4 false)]

def bfBlock : Cfg.Block := { params := [], body := bfBody, term := .ret none }

/-- A function of `bfBody`. -/
def bfFn : Cfg.Func :=
  { name := ⟨"f", false⟩, sig := { params := [], ret := none },
    slots := [{ id := 0, size := 8, align := 8, type := .mk (.int .long) {} none }], params := [], entry := 0,
    blocks := [(0, bfBlock)] }

/-! `sel_bf_scratch` (checked by evaluation, as `Mx/SelectTests.lean`'s
`scratchDefs`: `decide` gets stuck in `selExpr`'s well-founded
recursion here). -/

#guard ld5.2 == 5 + bfLoadScratch 3 && scratchIn ld5 5
#guard ld5.1.getLast?.map (fun | .shift _ _ d _ _ => d == tempReg (⟨1⟩ : Temp (.int .b64 true)) | _ => false)
  == some true
#guard st5.2 > 5 + bfStoreScratch 3 && scratchIn st5 5
#guard ((selFunc [] false bfFn).blocks.flatMap fun lb => lb.2.body.filterMap scratchOf).Nodup
#guard ((selFunc [] false bfFn).blocks.flatMap fun lb => lb.2.body.filterMap scratchOf).length ≥
  bfLoadScratch 3 + bfStoreScratch 3

end VerifiedCC.Backend.X64.Select.BitFieldTests
