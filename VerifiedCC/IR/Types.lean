/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# Types shared by the intermediate languages

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Intermediate
languages*). These are the types every target-neutral intermediate
language (`IR.Lc`, `IR.Cfg`) shares: scalar types, typed temporaries,
stack slots, symbol references and signatures.

Temporaries carry their type in their own type (`Temp t`), so an
expression or instruction that mixes types is unrepresentable and
well-typedness is structural (PLAN.md, *The compiler*: typed
intermediate languages, restricted by construction).

Owner: lane A (lowering). Changes are announced to lanes B, C and D,
which build on these types.
-/

namespace VerifiedCC.IR

/-- Integer widths, in bits. -/
inductive Bits where
  | b8 | b16 | b32 | b64
  deriving DecidableEq, Repr, Inhabited

/-- The number of bits. -/
def Bits.n : Bits → Nat
  | .b8 => 8 | .b16 => 16 | .b32 => 32 | .b64 => 64

/-- The number of bytes. -/
def Bits.bytes (w : Bits) : Nat := w.n / 8

/-- Scalar types of the intermediate languages. An integer type has a
width and a signedness, so that the values the C semantics gives it (a
mathematical integer representable in the type, `C.Val.int`) are its
values unchanged: the target-neutral languages reuse the C semantics'
values and memory (`C.Val`, `C.Mem`). Pointers are 64-bit, as on every
planned target (x86-64, AArch64). A floating type is a format of the C
semantics (`C.FFmt`: binary32 for `float`, binary64 for `double`), whose
values are the C semantics' bit patterns (`C.Val.f32`, `C.Val.f64`;
docs/design/FLOATS.md, F14). -/
inductive Sty where
  | int (w : Bits) (signed : Bool)
  | ptr
  /-- A floating type of format `f` (the floats slice). -/
  | flt (f : C.FFmt)
  deriving DecidableEq, Repr, Inhabited

/-- The number of bits of a value of the floating format: its bit
pattern's. -/
@[reducible] def _root_.VerifiedCC.C.FFmt.bits : C.FFmt → Nat
  | .f32 => 32
  | .f64 => 64

/-- A floating type (the floats slice). -/
def Sty.isFlt : Sty → Bool
  | .flt _ => true
  | _ => false

/-- C's `int` on the targets of this project. -/
abbrev Sty.cint : Sty := .int .b32 true

/-- `ptrdiff_t` and `intptr_t`: the type of pointer offsets. -/
abbrev Sty.offset : Sty := .int .b64 true

/-- A temporary of type `t`. Temporaries are function-local and
unbounded; they are not memory: their addresses cannot be taken. -/
structure Temp (t : Sty) where
  idx : Nat
  deriving DecidableEq, Repr

/-- A temporary of some type. -/
abbrev ATemp := Σ t : Sty, Temp t

/-- A stack slot: one automatic object of a function (a parameter or a
block-scope object), numbered within the function. In the block memory
each live instance of a slot is a block of the C semantics; after the
memory bridge it is a fixed range of the function's frame. -/
abbrev SlotId := Nat

/-- The declaration of a slot: the object's size and alignment in bytes,
from the frontend's layout, and whether the object may be modified (a
`const` object's block is read-only, as the C semantics' `localKind`:
C11 6.7.3p6; its initialisation, `Instr.init`, is no modification). -/
structure SlotDecl where
  id : SlotId
  size : Nat
  align : Nat
  writable : Bool := true
  /-- The bytes of the object's volatile-qualified subobjects
  (`C.volRanges`), which its block records (`C.Mem.Block.volatile`). -/
  volatile : List (Nat × Nat)
  /-- The object is in C17 6.3.2.1p2's case, as `C.regLikeIn` takes it
  (named, not a parameter, with no alignment or initialiser, never
  addressed nor assigned to), which its block records
  (`C.Mem.Block.regLike`): a character read of its indeterminate byte
  gives an indeterminate value, not a picked one (`C.Mem.LoadChar`). -/
  regLike : Bool := false
  deriving DecidableEq, Repr

/-- A reference to a symbol of the translation unit: an object or a
function with external linkage (`internal = false`, one entity across the
linked program) or internal linkage (`internal = true`, this unit's own;
emission qualifies the label by the unit's tag so that labels stay
distinct across a link, docs/design/LINKING.md). -/
structure SymRef where
  name : String
  internal : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A function signature: parameter types and the result type (`none`
for `void`). -/
structure Sig where
  params : List Sty
  ret : Option Sty
  deriving DecidableEq, Repr, Inhabited

/-- Block labels of the graph-shaped languages. -/
abbrev Label := Nat

end VerifiedCC.IR
