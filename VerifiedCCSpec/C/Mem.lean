/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Ptr
import LeanCFrontend.Ast.Types
import VerifiedCCSpec.C.Layout

/-!
# The memory model of the C semantics

This is the memory model fixed by the milestone-2 spike
(`VerifiedCCSpec/Spike/Mem.lean`, `docs/design/MEMORY-SPIKE.md`), generalised
for C (`docs/C-SEMANTICS.md`, *Memory*). Pointer values (`Ptr`) and
abstract bytes (`AByte`) are copies of the spike's (`C/Ptr.lean`).
What changes:

* **Per-block alignment.** A block records its own alignment (the
  frontend gives each object's), instead of the spike's uniform 8. The
  placement conditions (`Consistent`, `ValidAddr`) use it.
* **Kinds and owners.** A block is an object (writable storage, its `const`
  bits read-only by its declared type, or read-only storage) or
  the designator of a function (so that function pointers are ordinary
  pointers, and a function whose address escapes can be called back). It
  is owned by the units or by the environment (external objects and
  functions, and objects the environment allocates).
* **Chunks** of every integer width, `_Bool`, pointers, and the two
  floating formats; integer values are mathematical integers (`Int`),
  their type given by the expression; floating values are bit patterns
  (`Val.f32`, `Val.f64`).
* **Accesses**: see `Aligned`, `Placement`, `Store` and `Initialise`.
* **Relational comparison and subtraction** of pointers (`PtrCmp`,
  `PtrDiff`), which the spike did not have.
* **The environment** may allocate and free objects of its own
  (`EnvOps`), besides reading and writing shared memory.
* **Classes of ambiguities** (#440): an ambiguity follows the choice
  recorded for its representative (`ambRep`, `choiceOf`), so a relation
  of two distinct ambiguities can link them (`link`) and later uses pick
  alike (`SameObj`).

Everything else (lazy revelation of addresses, exposure, the
user-disambiguation ambiguity (one choice per identifier there), the
placement constraints of unspecified comparisons, the sharing closure of ledger decision 7a, the
uninitialised-read rule) is the spike's, transcribed.
-/

namespace VerifiedCC.C

/-- What a block is. -/
inductive BlockKind where
  /-- An object (C11 3.15). `writable` is `false` only for read-only
  storage whose declared type does not carry it: a string literal's
  block (6.4.5p7), an object no unit defines every declaration of
  which is `const` (`InitBlock.objEnv`: a definition that is not
  `const` would have a type incompatible with theirs, undefined by C17
  6.2.7p2, so this is no less defined than C17), and any other read-only storage
  the environment provides (`EnvStatic` leaves its kind open); modifying
  one is undefined. Every object the program defines is `object true`,
  and which of its
  bits are `const` is its declared type's (`Block.ConstAt`, C11 6.7.3p6:
  modifying an object defined with a `const`-qualified type is
  undefined; `Block.WritableAt`). -/
  | object (writable : Bool)
  /-- The designator of function `sym`, defined in translation unit
  `unit` (an index into the linked units), or by the environment
  (`unit = none`). A function block has size 1 and holds no bytes the
  program may access; it exists so that function pointers have
  provenance and an address. -/
  | function (unit : Option Nat) (sym : String)
  deriving DecidableEq, Repr

/-- Who owns a block: the linked units; the environment, for an external
object or function (static storage, never freed); or the environment,
for an object it allocated while it had control (`EnvOp.alloc`), which it
may free. -/
inductive Owner where
  | unit
  | env
  | envHeap
  deriving DecidableEq, Repr

structure Block where
  size : Nat
  /-- The alignment every placement of the block respects (positive). -/
  align : Nat
  contents : Nat → AByte
  alive : Bool
  /-- The revealed address, if any. -/
  addr : Option Nat
  /-- TS 6010 exposure. Only blocks with a revealed address are exposed. -/
  exposed : Bool
  /-- Logical time of allocation and (if dead) of deallocation. -/
  born : Nat
  died : Option Nat
  /-- Shared with the environment (as in the spike, `Spike.Block.shared`). -/
  shared : Bool := false
  kind : BlockKind
  owner : Owner
  /-- The declared type of the object (C17 6.5p6), `untyped` for storage
  with no declared type and for a function, `unknown` where it is not
  available (`DeclTy`; docs/design/C17-PROFILE.md, section 4.5, for
  each allocation site). The per-bit attributes (`Block.ConstAt`,
  `Block.VolatileAt`, `Block.AtomicAt`, `Block.MemLoc`) are read from
  it. Set at every allocation, with no default. -/
  ty : DeclTy
  /-- The effective type of each byte of storage with no declared type
  (C17 6.5p6): a type, an offset in it, and the object occurrence the
  tag belongs to (docs/design/C17-PROFILE.md, section 4.2).
  Representation only: every allocation sets `fun _ => none`, and no
  rule reads or sets it until the rule that enforces 6.5p7. -/
  eff : Nat → Option (ObjType × Nat × Nat) := fun _ => none
  /-- An automatic object that could have been declared with the
  `register` storage class and is uninitialised (C17 6.3.2.1p2), as
  `regLikeIn` takes it: named, not a parameter, declared with no
  alignment and no initialiser, never addressed nor assigned to. A
  character read of an indeterminate byte of such an object yields an indeterminate value, as
  any read does (`LoadChar.regLike`), whichever member's lvalue names the
  byte (C-SEMANTICS.md `c17-146`), where a byte stored as `.undef` in a
  block with `regLike = false` yields an unspecified byte
  (`LoadChar.pick`; for a wide read, `Chunk.wide`, as `LoadV.wide` and
  `LoadV.other` have it); a byte holding anything else (a pointer's
  fragment, `intByte`) is read as `Load` reads it. The default, `false`, is the more
  defined side (docs/design/CHOICE-ORACLE.md, section 9, the
  indeterminate-read fix). -/
  regLike : Bool := false
  /-- **The block is the loader's data object `s`** (ledger 195 T a;
  docs/C-SEMANTICS.md, *Linking*): the startup block of the external
  symbol `s` that `Linked.loaderObjs` lists (`InitMem.loaderData`), which
  a dynamic loader running before the program may write until the
  handoff (`Mem.EnvOps.loaderWrite`, `Mem.handedOff`). `none` for every
  other block, every allocation's included. -/
  loaderData : Option String := none
  /-- **The environment may no longer write the block**: the result
  buffer of a call out returned in memory (psABI §3.2.3: the hidden
  argument), after that call's return. C17 6.2.4p8 gives a non-lvalue
  expression of structure or union type with an array member (including,
  recursively, members of all contained structures and unions) an object
  with temporary lifetime, which ends at the end of the containing full
  expression (6.8p4) or full declarator (6.7.6p3); the model gives every
  such buffer a lifetime, a model choice (docs/C-SEMANTICS.md, row
  c17-1568-1), that ends where the model's full expression ends
  (`Step.tmpsEnd` frees the buffer) or, where a jump out of a statement
  expression abandons the full expression, when the caller's activation
  is left (the buffer is among its scopes' blocks, which `Mem.freeAll`
  frees, `Cont.addBase`). That the environment's write access to it
  ends at the return is the premise of Quake Q5 PR C2, F2 (docs/TRUST.md).
  Set only by `Step.extRet`, on the block `Act.outDest` keeps. During
  an execution, of the step rules only the environment's write rules read
  it (`Block.EnvWritable`: the `write` rules of `Mem.EnvOps`,
  `Mem.EnvBadOps` and `Mem.EnvPlaceFail`, and `Mem.EnvBadOps.writeBad`);
  a startup memory must have it clear on every block, read-only ones and
  functions' included (`InitMem.noEnvMark`). It is erased from the views
  contracts get
  (`Mem.envView`; `Mem.sharedView` has no such field), and erased where
  the placement fallback asks whether the operations could complete
  (`Mem.eraseEnvMarks`, `Step.envPlaceUB`). The block stays
  shared: the environment still reads it and contracts still see it
  (`Mem.SharedAt`, `Mem.sharedView`), and neither a store of the units'
  nor an `asm` block's own access (`AsmAccess`) reads the mark. `false`
  for every other block: every startup block's (`InitMem.noEnvMark`),
  and every allocation's when it is made (`Mem.alloc`), the call out's
  result buffer's included, until that call's return marks it. -/
  envNoWrite : Bool := false

/-- The block is an object (not a function designator). -/
def Block.isObject (blk : Block) : Bool :=
  match blk.kind with
  | .object _ => true
  | .function _ _ => false

/-- Bit `k` of byte `j` of the block is `const` (`C.ConstAt` of its
declared type), for a byte of the block (a declared type larger than its
block, as an environment object's can be, says nothing past the block);
never in storage with no declared type, nor where the type is unknown. -/
def Block.ConstAt (blk : Block) (j k : Nat) : Prop :=
  match blk.ty with
  | .declared O => j < blk.size ∧ C.ConstAt .empty O blk.size j k
  | .untyped | .unknown => False

/-- Bit `k` of byte `j` of the block is volatile (`C.VolatileAt` of its
declared type), for a byte of the block; never without a declared type. -/
def Block.VolatileAt (blk : Block) (j k : Nat) : Prop :=
  match blk.ty with
  | .declared O => j < blk.size ∧ C.VolatileAt .empty O blk.size j k
  | .untyped | .unknown => False

/-- Some bit `mask j` of a byte `j` in `[off, off + n)` of the block is
volatile (`Block.VolatileAt`: volatile at every leaf covering it). A
byte access touches all eight bits of its bytes; a bit-field access
the field's bits. -/
def Block.VolBits (blk : Block) (off n : Nat) (mask : Nat → BitVec 8) : Prop :=
  ∃ j k, off ≤ j ∧ j < off + n ∧ (mask j).getLsbD k = true ∧ blk.VolatileAt j k

/-- Byte `j` of the block lies in an atomic object (`C.AtomicAt` of its
declared type), for a byte of the block; never without a declared type. -/
def Block.AtomicAt (blk : Block) (j : Nat) : Prop :=
  match blk.ty with
  | .declared O => j < blk.size ∧ C.AtomicAt .empty O blk.size j
  | .untyped | .unknown => False

/-- Bit `k` of byte `j` of the block lies in the memory location
designated by `path` (`C.MemLoc` of its declared type), for a byte of
the block; none is known without a declared type. -/
def Block.MemLoc (blk : Block) (path : List LeanCFrontend.Ast.SubobjectStep) (j k : Nat) : Prop :=
  match blk.ty with
  | .declared O => j < blk.size ∧ C.MemLoc .empty O blk.size path j k
  | .untyped | .unknown => False

/-- The block is storage that may be written: an object of kind `object
true` (not a string literal's, nor the environment's read-only storage,
nor a function). Which of its bits a write may change is its declared
type's (`Block.WritableAt`). -/
def Block.isWritable (blk : Block) : Bool :=
  match blk.kind with
  | .object w => w
  | .function _ _ => false

/-- The bits `mask j` of each byte `j` in `[off, off + n)` of the block
may be modified (C17 6.7.3p6: no bit an object defined with a
`const`-qualified type holds, `Block.ConstAt`): the block is writable
storage (`isWritable`) and no bit written is `const`. A byte store
writes all eight bits (`WritableBytes`); a bit-field store the field's
bits. Initialisation is no modification and asks none (6.7.9). -/
def Block.WritableAt (blk : Block) (off n : Nat) (mask : Nat → BitVec 8) : Prop :=
  blk.isWritable = true ∧ ∀ j k, off ≤ j → j < off + n → (mask j).getLsbD k = true → ¬ blk.ConstAt j k

/-- All bits of the bytes `[off, off + n)` of the block may be modified. -/
def Block.WritableBytes (blk : Block) (off n : Nat) : Prop :=
  blk.WritableAt off n (fun _ => 255)

/-- The byte-writability premise of the environment's write rules,
used with `Mem.SharedAt` (which gives the block's liveness, sharing and
range): byte `off` of the block may be modified (`WritableBytes`), and
the block is not a returned call out's result buffer
(`Block.envNoWrite`). -/
def Block.EnvWritable (blk : Block) (off : Nat) : Prop :=
  blk.WritableBytes off 1 ∧ blk.envNoWrite = false

/-! ### Bytes, chunks and values -/

/-- The `n` little-endian bytes of the integer `v` (two's complement,
modulo `2 ^ (8 n)`). -/
def bytesOfInt (n : Nat) (v : Int) : List (BitVec 8) :=
  (List.range n).map fun i => (BitVec.ofInt (8 * n) v).extractLsb' (8 * i) 8

/-- The unsigned value of little-endian bytes. -/
def natOfBytes : List (BitVec 8) → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * natOfBytes bs

/-- The value of little-endian bytes as an integer of their width, signed
(two's complement) or unsigned (C11 6.2.6.2). -/
def intOfBytes (signed : Bool) (bs : List (BitVec 8)) : Int :=
  if signed then (BitVec.ofNat (8 * bs.length) (natOfBytes bs)).toInt else natOfBytes bs

/-- Memory chunks: an integer of `size` bytes (1, 2, 4 or 8), signed or
not; `_Bool`; a pointer to an object type or `void` (8 bytes); a pointer
to a function type (8 bytes); a floating value of a format (4 bytes for
binary32, 8 for binary64). The two pointer chunks differ only in how
bytes that are not one pointer's fragments are read (`Decode.ptrInts`,
`Decode.fnInts`): as the address of an object, or of a function. -/
inductive Chunk where
  | int (size : Nat) (signed : Bool)
  | bool
  | ptr
  | fnPtr
  | flt (f : FFmt)
  -- The complex slice (docs/C-SEMANTICS.md, *Complex types*).
  /-- A complex value whose parts are of format `f` (`float _Complex`,
  `double _Complex`): the two parts, real first (C11 6.2.5p13), `2 *
  f.bytes` bytes in all. -/
  | cplx (f : FFmt)
  deriving DecidableEq, Repr

/-- A whole complex object's chunk (`touchKind`). -/
def Chunk.isCplx : Chunk → Bool
  | .cplx _ => true
  | _ => false

def Chunk.size : Chunk → Nat
  | .int n _ => n
  | .bool => 1
  | .ptr | .fnPtr => 8
  | .flt f => f.bytes
  | .cplx f => 2 * f.bytes

/-- A character-sized chunk: reading an indeterminate byte through it
yields an indeterminate value rather than a partly indeterminate one. -/
def Chunk.isByte (c : Chunk) : Bool := c.size == 1

/-- A chunk of more than one byte every bit pattern of which is a value
of its type on the target: an integer type other than a character type
(`.int n s` with `n > 1`, `__int128` among them, and a complete
enumerated type wider than a byte, which has its compatible integer
type's chunk, `chunkOf`), with no padding bits and
no trap representation (C17 6.2.6.2p1, p2: two's complement, the sign
bit and value bits only), and `float`, `double` and their complex types
(binary32 and binary64: every pattern a value, a NaN included,
docs/design/FLOATS.md, F1; 6.2.5p13 for the complex types' two parts).
A read at such a chunk of an indeterminate byte of an object that is not
`register`-like picks the byte (`LoadV.wide`), as a character read does
(`LoadChar.pick`): C17 gives the value read an unspecified value
(6.2.6.1p5, 3.19.3). Since #839 the pointer chunks are wide too, a
pointer to an object type (`.ptr`) and one to a function type
(`.fnPtr`): on this target every 64-bit pattern is the representation of
a pointer value, the model's policy (docs/C-SEMANTICS.md, *Pointer
representations* under `c17-147`: the x86-64 psABI's pointer is an
eight-byte word, and GCC documents no trap representation of a pointer
type; that none traps, non-canonical words included, is the policy
itself, not a guarantee of either); the value a completed pattern
represents is its decode's (`Decode.ptrInts`, `Decode.fnInts`: the
integer-to-pointer conversion of the address it spells, nothing
exposed). `_Bool` (a byte other than 0 or 1 is a non-value
representation) is not wide. -/
def Chunk.wide : Chunk → Bool
  | .int n _ => decide (1 < n)
  | .flt _ | .cplx _ | .ptr | .fnPtr => true
  | .bool => false

/-- A chunk whose read picks its indeterminate bytes in an object that is
not `register`-like (`LoadV`): a character's (`LoadChar.pick`) or a
wide one (`Chunk.wide`, `LoadV.wide`). -/
def Chunk.picks : Chunk → Bool
  | .int n _ => decide (1 ≤ n)
  | c => c.wide

/-- Values. -/
inductive Val where
  /-- An indeterminate value (C11 3.19.2): the result of a byte-sized read
  of an indeterminate byte, or the value of an uninitialised object read
  byte-sized. -/
  | undef
  /-- An integer, of the type of the expression it is the value of; it is
  always representable in that type. -/
  | int (v : Int)
  | ptr (p : Ptr)
  /-- A partly indeterminate value: a wider-than-byte read of bytes some
  of which are indeterminate. It carries its bytes, so that storing it
  writes them back unchanged. Only copying it is defined. -/
  | mixed (bytes : List AByte)
  /-- The value of an expression of type `void`. -/
  | void
  /-- A value of type `float`: its IEEE 754 binary32 bit pattern (C11
  F.2), with no canonicalisation (a NaN keeps its sign and payload). -/
  | f32 (b : BitVec 32)
  /-- A value of type `double`: its binary64 bit pattern. -/
  | f64 (b : BitVec 64)
  -- The complex slice (docs/C-SEMANTICS.md, *Complex types*).
  /-- A value of type `float _Complex`: the binary32 bit patterns of its
  real and imaginary parts (C11 6.2.5p13). -/
  | c32 (re im : BitVec 32)
  /-- A value of type `double _Complex`: the binary64 bit patterns of its
  parts. -/
  | c64 (re im : BitVec 64)
  -- Structures and unions as values (milestone 4, the ABI step).
  /-- A value of structure or union type: its object representation, the
  `objSize` bytes of the object it was read from (C11 6.2.6.1p4),
  padding included. Its bytes may be indeterminate: a structure or union
  value is never a trap representation (6.2.6.1p6), so copying, passing
  and returning one is defined whatever its bytes; only a use of an
  indeterminate member is not (docs/C-SEMANTICS.md, *Structures and
  unions as values*). -/
  | agg (bytes : List AByte)
  deriving DecidableEq, Repr, Inhabited

/-- An indeterminate or partly indeterminate value. Using it other than
by copying it (into an object) is undefined (docs/C-SEMANTICS.md,
*Uninitialised reads*). -/
def Val.Indet : Val → Prop
  | .undef | .mixed _ => True
  | _ => False

/-- A floating value from its little-endian bytes (C11 6.2.6.1p4: the
value is its object representation): the bit pattern, with no
canonicalisation, so every NaN keeps its sign and payload. -/
def fltOfBytes : FFmt → List (BitVec 8) → Val
  | .f32, bs => .f32 (BitVec.ofNat 32 (natOfBytes bs))
  | .f64, bs => .f64 (BitVec.ofNat 64 (natOfBytes bs))

/-- A complex value from its little-endian bytes (C11 6.2.5p13: the
representation of an array of two elements of the real type, the real
part first): the two bit
patterns, unchanged. -/
def cplxOfBytes : FFmt → List (BitVec 8) → Val
  | .f32, bs => .c32 (BitVec.ofNat 32 (natOfBytes (bs.take 4))) (BitVec.ofNat 32 (natOfBytes (bs.drop 4)))
  | .f64, bs => .c64 (BitVec.ofNat 64 (natOfBytes (bs.take 8))) (BitVec.ofNat 64 (natOfBytes (bs.drop 8)))

/-- What a live shared block is: an object, writable or not, owned by the
units, by the environment's static storage, or by its allocations
(`Owner`); or the designator of the function `name`, defined in unit
`unit` or by the environment (`unit = none`), as its block's kind says
(`BlockKind.function`), so that a contract can tell which function is at
an address. -/
inductive ShKind where
  | object (writable : Bool) (owner : Owner)
  | function (unit : Option Nat) (name : String)
  deriving DecidableEq, Repr

/-- A live block shared with the environment, as a contract sees it: its
address, size and kind. -/
structure ShBlock where
  base : Nat
  size : Nat
  kind : ShKind
  deriving DecidableEq, Repr

/-- A variadic argument slot of a shared `va_list` area (`Mem.vaSlots`),
by address: the slot holds an argument that the call from unit `unit`
passed with the promoted type `ty`, and it is the next argument in the
call's order when the `va_list`'s `gp_offset` is `gp`, its `fp_offset`
`fp` and its `overflow_arg_area` the address `overflow` (a `va_arg`
compares only its own bank's offset and `overflow_arg_area`,
docs/C-SEMANTICS.md, c17-165): none unless that area is in a
live shared block with a revealed address, so a private overflow area's
placement is not in the view. -/
structure VaSlotView where
  unit : Nat
  ty : LeanCFrontend.Ast.CType
  gp : Nat
  fp : Nat
  overflow : Option Nat

/-- **The shared view** (`Mem.sharedView`): the memory the environment
shares with the units, by address. -/
structure SharedView where
  /-- The live shared blocks. -/
  blocks : ShBlock → Prop
  /-- `byte a v`: the address `a` is in a live shared object whose byte
  there has the integer value `v`. A masked byte (indeterminate, or a
  fragment of a pointer with no revealed address) has no value. -/
  byte : Nat → BitVec 8 → Prop
  /-- `vaSlot a s`: the variadic argument slot at address `a`, inside a
  live shared object, is `s` (`Mem.vaSlots`). -/
  vaSlot : Nat → VaSlotView → Prop
  /-- `vaLive a`: a `va_list` structure at address `a`, its 24 bytes
  (`vaListSize`) inside a live shared object, was initialised by
  `va_start` or `va_copy` and not ended by `va_end` since
  (`Mem.vaLive`). -/
  vaLive : Nat → Prop

/-- A call of a function the environment defines, as an execution made
it (`CallStep.external`, `Mem.recordExt`): from unit `unit`, through the
function type `fty`, with arguments of the types `argTys` (as the call
converted or promoted them) and the values `vals`. -/
structure ExtCall where
  unit : Nat
  fty : LeanCFrontend.Ast.FunType
  argTys : List LeanCFrontend.Ast.CType
  vals : List Val

/-- The empty shared view: no block, no byte. -/
def SharedView.empty : SharedView where
  blocks _ := False
  byte _ _ := False
  vaSlot _ _ := False
  vaLive _ := False

structure Mem where
  blocks : BlockId → Option Block
  next : BlockId
  clock : Nat
  ambChoice : Nat → Option Bool := fun _ => none
  /-- The identifier whose recorded choice an ambiguity follows (`choiceOf`):
  itself, until `SameObj.ambLink` links two distinct ambiguities with the
  same candidates, so that every later use of either picks alike (TS 6010
  user disambiguation: one interpretation for both). -/
  ambRep : Nat → Nat
  ambNext : Nat := 0
  constraints : List PlaceCon := []
  /-- The calls of each external function the execution has made, once
  one has: the home unit the first call chose, whose composite table the
  function's type is read in, and the calls, latest first
  (`Mem.recordExt`). The environment defines each function once (C17
  6.5.2.2p6, p9 are about the one definition of the function), so a call
  is defined only if some definition in that home matches it and every
  earlier call too (`ExtDefAgrees`). -/
  extCalls : String → Option (Nat × List ExtCall) := fun _ => none
  -- Varargs (docs/C-SEMANTICS.md, *Variadic functions*).
  /-- The variadic argument slots of the register save areas and overflow
  areas of the variadic activations (`Mem.vaInstall`): the slot at offset
  `off` of block `b` holds an argument that the call from unit `u` passed
  with the promoted type `t`, and it is the next argument when the
  `va_list`'s `gp_offset` is `gp`, its `fp_offset` `fp` and its
  `overflow_arg_area` at offset `o` of block `bo` (the call's overflow
  area), recorded as `(u, t, gp, fp, bo, o)`. The semantics keeps this record so that
  `va_arg` can check that it reads the next argument of its class, in the call's order,
  and its type against the argument's (C11 7.16.1.1p2). Every `va_arg`
  rule reading a slot with a record, from the registers or the overflow
  area, compares its own bank's
  register offset and the overflow cursor, which the two classes share,
  and ignores the other bank's register offset. The bytes of the
  argument are in the block itself. -/
  vaSlots : BlockId → Nat → Option (Nat × LeanCFrontend.Ast.CType × Nat × Nat × BlockId × Nat)
  /-- The `va_list` structures that a `va_start` or `va_copy` initialised
  and no `va_end` has ended since: the one at offset `off` of block `b`.
  C makes that state abstract: after `ap` is passed to a function that
  applies `va_arg` to it, the caller's `ap` is indeterminate and is to be
  passed to `va_end` (C11 7.16p3), whatever its bytes then hold. So
  `va_end` asks this record, or a structure that reads as a `va_list`
  (`Red.vaEnd`); nothing else reads it. -/
  vaLive : BlockId → Nat → Bool
  /-- **The masks of the past returns' snapshots** (#699, the projected
  history): for each return to the environment so far (`Step.retOut`),
  in order, the addresses inside live objects shared with the
  environment at that return (`SharedAt`). The semantics' bookkeeping,
  not state of the program: no operation of the units or of the
  environment reads it. A contract and a function specification receive
  the history with each `retOut`'s snapshot restricted to its mask
  (`Mem.histView`), so that they see no byte that was private at that
  return; the full snapshot stays in the trace for the boundary
  relation. -/
  retMasks : List (Nat → Prop)
  /-- **The views at the last handoffs** (#699, the second view): for
  each context that is waiting for the environment or may wait for it
  again, innermost first, the shared view (`Mem.sharedView`) of memory
  when control last passed to the environment in it. The innermost is
  the current context's: a pending external call's or `asm` block's,
  or, with nothing pending, the top-level caller's; the outermost is
  the top-level caller's. A call out and an `asm` block push the view
  of memory as they hand over (`Mem.pushView`), their response pops it
  (`Mem.popView`), and each return to the environment replaces the
  innermost with the view after it (`Mem.recordRet`); at startup it is
  the startup memory's view (`InitMem.handoffViews`). The semantics'
  bookkeeping, not state of the program: no operation of the units or
  of the environment reads it. The contracts receive the innermost
  (`Mem.lastView`) beside the current view, so that a response can be
  judged against memory as it was when the environment got control (a
  decrement that must change a shared count by one). -/
  handoffViews : List SharedView
  /-- **The loader has handed control to the program** (ledger 195 T a):
  set by the environment's handoff operation (`EnvOp.handoff`,
  `Mem.EnvOps.handoff`), at most once, and never cleared. From then on no
  loader write is permitted (`Mem.EnvOps.loaderWrite`). `false` at
  startup (`InitMem.handedOff`). -/
  handedOff : Bool := false
  /-- **The link lists loader data objects** (`Linked.loaderObjs`,
  `InitMem.loaderOn`): only then is the loader's handoff permitted
  (`Mem.EnvOps.handoff`). Never changed. -/
  loaderOn : Bool := false

namespace Mem

def empty : Mem :=
  { blocks := fun _ => none, next := 0, clock := 0, ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

def update (m : Mem) (b : BlockId) (blk : Block) : Mem :=
  { m with blocks := fun b' => if b' = b then some blk else m.blocks b' }

/-- Allocate a fresh block of `size` bytes, alignment `align`, declared
type `ty` (`Block.ty`), with indeterminate contents and no stored
effective-type tag (`Block.eff`); which of its bits are `const` or
volatile is its declared type's (`Block.ConstAt`, `Block.VolatileAt`).
Every argument is given at each allocation site. -/
def alloc (m : Mem) (size align : Nat) (ty : DeclTy) (kind : BlockKind)
    (owner : Owner) (regLike : Bool) : Mem × BlockId :=
  let blk : Block := { size, align, contents := fun _ => .undef, alive := true, addr := none,
                       exposed := false, born := m.clock, died := none, kind, owner, ty,
                       eff := fun _ => none, regLike }
  ({ (m.update m.next blk) with next := m.next + 1, clock := m.clock + 1 }, m.next)

/-- End the lifetime of a block. -/
def free (m : Mem) (b : BlockId) (blk : Block) : Mem :=
  { (m.update b { blk with alive := false, died := some m.clock }) with clock := m.clock + 1 }

/-- Free a list of blocks. -/
def freeAll (m : Mem) : List BlockId → Mem
  | [] => m
  | b :: bs => match m.blocks b with
    | some blk => freeAll (m.free b blk) bs
    | none => freeAll m bs

def isAlive (m : Mem) (b : BlockId) : Prop := ∃ blk, m.blocks b = some blk ∧ blk.alive

/-- Block `b` exists, is alive, and is an object. -/
def isLiveObject (m : Mem) (b : BlockId) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ blk.isObject

def blockSize (m : Mem) (b : BlockId) : Nat :=
  match m.blocks b with
  | some blk => blk.size
  | none => 0

def aliveB (m : Mem) (b : BlockId) : Bool :=
  match m.blocks b with
  | some blk => blk.alive
  | none => false

/-- The choice ambiguity `i` follows: the one recorded for its
representative (`ambRep`). -/
def choiceOf (m : Mem) (i : Nat) : Option Bool := m.ambChoice (m.ambRep i)

/-- Make `j`, and every identifier linked to it, follow `i`'s choice
(`SameObj.ambLink`). -/
def link (m : Mem) (i j : Nat) : Mem :=
  { m with ambRep := fun k => if m.ambRep k = m.ambRep j then m.ambRep i else m.ambRep k }

/-- A pointer value as memory currently interprets it (the spike's
`Spike.Mem.norm`): a resolved ambiguous pointer is the pointer it was
resolved to; an unresolved one with exactly one live candidate is the
pointer to that one; with both dead it is one past the lower, whose block
is dead, so every use that asks a live block rejects it (6.2.4p2). -/
def norm (m : Mem) : Ptr → Ptr
  | .amb b₁ b₂ i s => match m.choiceOf i with
    | some false => .blk b₁ (m.blockSize b₁) .whole
    | some true => .blk b₂ 0 s
    | none => if m.aliveB b₂ then (if m.aliveB b₁ then .amb b₁ b₂ i s else .blk b₂ 0 s)
      else .blk b₁ (m.blockSize b₁) .whole
  | p => p

/-- Record that a use of `p` picked the second block (`second = true`)
or the first, for `p`'s identifier and every one linked to it, if its
class has no recorded choice yet; otherwise the earlier choice stays. -/
def commit (m : Mem) (p : Ptr) (second : Bool) : Mem :=
  match p with
  | .amb _ _ i _ => if m.choiceOf i = none then
      { m with ambChoice := fun j => if j = m.ambRep i then some second else m.ambChoice j } else m
  | _ => m

/-- Pointer arithmetic by `k` picks the second block if `k > 0`, the
first if `k < 0`. -/
def commitAdd (m : Mem) (p : Ptr) (k : Int) : Mem :=
  if k = 0 then m else m.commit p (decide (0 < k))

def bumpAmb (m : Mem) : Mem := { m with ambNext := m.ambNext + 1 }

def lifetimesOverlap (b₁ b₂ : Block) : Prop :=
  match b₂.died with
  | none => True
  | some d => b₁.born < d

def locOf (pl : BlockId → Nat) : Loc → Nat
  | .blk b off => pl b + off
  | .addr a => a.toNat
  | .amb _ b₂ _ => pl b₂

/-- The bound of the address space: `2 ^ 47` (see `Target.X64.Canonical`,
`Block.Fits`, `Consistent` and `ValidAddr`; issue #309,
docs/design/RESOURCE-FAULT.md). -/
def addrBound : Nat := 2 ^ 47

/-- **The address-space bound on a block** (see `Mem.Consistent` and
`Block.fits_of_le`; issue #309). -/
def _root_.VerifiedCC.C.Block.Fits (blk : Block) : Prop :=
  0 < blk.align ∧ blk.align + blk.size ≤ addrBound ∧ ∀ a ∈ blk.addr, a + blk.size ≤ addrBound

instance (blk : Block) : Decidable blk.Fits := by unfold Block.Fits; infer_instance

/-- See `Block.Fits`. -/
theorem _root_.VerifiedCC.C.Block.fits_of_le {blk : Block} {x : Nat} (h₀ : x % blk.align = 0) (h₁ : 0 < x)
    (h₂ : x + blk.size ≤ addrBound) (h₃ : ∀ a, blk.addr = some a → x = a) : blk.Fits := by
  have hal : 0 < blk.align := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mod_zero] at h₀; omega
  have hle : blk.align ≤ x := Nat.le_of_dvd h₁ (Nat.dvd_of_mod_eq_zero h₀)
  exact ⟨hal, by omega, fun a ha => h₃ a ha ▸ h₂⟩

/-- The placement conditions on one block (see `Consistent`). -/
theorem _root_.VerifiedCC.C.Block.placed_of_le {blk : Block} {x : Nat} (h₀ : x % blk.align = 0) (h₁ : 0 < x)
    (h₂ : x + blk.size ≤ addrBound) (h₃ : ∀ a, blk.addr = some a → x = a) :
    x % blk.align = 0 ∧ 0 < x ∧ blk.Fits ∧ ∀ a, blk.addr = some a → x = a :=
  ⟨h₀, h₁, Block.fits_of_le h₀ h₁ h₂ h₃, h₃⟩

/-- `pl` places all the blocks of `m` (see `Block.Fits` and
`Mem.Placement`). -/
def Consistent (m : Mem) (pl : BlockId → Nat) : Prop :=
  (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧ blk.Fits ∧
    ∀ a, blk.addr = some a → pl b = a) ∧
  (∀ b b' blk blk', b ≠ b' → m.blocks b = some blk → m.blocks b' = some blk' →
    lifetimesOverlap blk blk' → lifetimesOverlap blk' blk →
    pl b + blk.size ≤ pl b' ∨ pl b' + blk'.size ≤ pl b) ∧
  ∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq

/-- **A bounded placement** of `m` (`addrBound`). With `Consistent`,
these are the placements before issue #309. -/
def Bounded (m : Mem) (pl : BlockId → Nat) : Prop :=
  ∀ b blk, m.blocks b = some blk → pl b + blk.size ≤ addrBound

/-- **The placements that observations range over** (issue #309; see
`ValidAddr`, `PlaceWith`, `Aligned` and `placement_of_consistent`). The
reason is decision 72: in every memory the semantics reached before
#309, observations mean what they meant then. -/
def Placement (m : Mem) (pl : BlockId → Nat) : Prop :=
  Consistent m pl ∧ ((∃ pl', Consistent m pl' ∧ Bounded m pl') → Bounded m pl)

/-- A bounded consistent placement counts. -/
theorem placement_of_bounded {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) (hb : Bounded m pl) :
    Placement m pl :=
  ⟨hc, fun _ => hb⟩

/-- **A memory with a consistent placement has one that counts**: a
bounded one if there is any, else any. So `Placement` never strands a
memory that `Consistent` admits. -/
theorem placement_of_consistent {m : Mem} (h : ∃ pl, Consistent m pl) : ∃ pl, Placement m pl := by
  by_cases hb : ∃ pl', Consistent m pl' ∧ Bounded m pl'
  · obtain ⟨pl, hc, hbd⟩ := hb; exact ⟨pl, placement_of_bounded hc hbd⟩
  · obtain ⟨pl, hc⟩ := h; exact ⟨pl, hc, fun h' => absurd h' hb⟩

/-- **A step from `m` to `m'` keeps the bound** (issue #309; the
reason is decision 72). -/
def KeepsBound (m m' : Mem) : Prop :=
  (∃ pl, Consistent m pl ∧ Bounded m pl) → ∃ pl, Consistent m' pl ∧ Bounded m' pl

/-- A bounded consistent placement of the result is enough for
`KeepsBound` from any predecessor. -/
theorem keepsBound_of_bounded {m m' : Mem} (h : ∃ pl, Consistent m' pl ∧ Bounded m' pl) :
    KeepsBound m m' :=
  fun _ => h

/-- A valid address for block `b` (`Reveal.fresh`). -/
def ValidAddr (m : Mem) (b : BlockId) (blk : Block) (a : Nat) : Prop :=
  a % blk.align = 0 ∧ 0 < a ∧ a + blk.size ≤ addrBound ∧
  (∀ b' blk' a', b' ≠ b → m.blocks b' = some blk' → blk'.addr = some a' →
    lifetimesOverlap blk blk' → a + blk.size ≤ a' ∨ a' + blk'.size ≤ a) ∧
  ∃ pl, Placement m pl ∧ pl b = a

/-- Reveal the address of a live block. -/
inductive Reveal (m : Mem) (b : BlockId) : Mem → Nat → Prop
  | known {blk a} : m.blocks b = some blk → blk.alive → blk.addr = some a → Reveal m b m a
  | fresh {blk a} : m.blocks b = some blk → blk.alive → blk.addr = none →
      ValidAddr m b blk a → Reveal m b (m.update b { blk with addr := some a }) a

/-- The addresses `RevealDead.fresh` may give the dead block `b`. -/
def DeadAddr (m : Mem) (b : BlockId) (blk : Block) (a : Nat) : Prop :=
  a % blk.align = 0 ∧ 0 < a ∧ a + blk.size ≤ addrBound ∧ ∃ pl, Placement m pl ∧ pl b = a

/-- Reveal the address of the dead block a fragment's normalised pointer
designates, for a read of the fragment's byte as an integer byte
(`ExposeFrags.fragDead`, `RevealFrags.fragDead`; part C2 of the
indeterminate-read fix, docs/design/CHOICE-ORACLE.md, section 9), by
the constructors (`fresh` takes a `DeadAddr`). For a fragment, the
address determines only the byte's value (`intByte`); recording it
neither exposes the block nor makes a use of the dead block valid (C17
6.2.4p2). -/
inductive RevealDead (m : Mem) : Ptr → Mem → Prop
  | known {b off s blk a} : m.blocks b = some blk → blk.alive = false → blk.addr = some a →
      RevealDead m (.blk b off s) m
  | fresh {b off s blk a} : m.blocks b = some blk → blk.alive = false → blk.addr = none →
      DeadAddr m b blk a → RevealDead m (.blk b off s) (m.update b { blk with addr := some a })
  | none {b off s} : m.blocks b = none → RevealDead m (.blk b off s) m
  | other {p} : (∀ b off s, p ≠ .blk b off s) → RevealDead m p m

/-- `m'` is `m` with the addresses of some more blocks revealed
(`Reveal`, `RevealDead`): an address refinement, fixing part of a
placement in advance, as the implementation chooses the placement (TS
6010, PNVI-ae-udi). `RedUB.placed` is a typical use; a
step from `m'` need not be one from `m`. -/
inductive RevealMore : Mem → Mem → Prop
  | refl {m} : RevealMore m m
  | step {m m₁ m₂ b a} : Reveal m b m₁ a → RevealMore m₁ m₂ → RevealMore m m₂
  | dead {m m₁ m₂ p} : RevealDead m p m₁ → RevealMore m₁ m₂ → RevealMore m m₂


/-- Reveal and expose a live block. -/
inductive Expose (m : Mem) (b : BlockId) : Mem → Nat → Prop
  | mk {m' blk a} : Reveal m b m' a → m'.blocks b = some blk →
      Expose m b (m'.update b { blk with exposed := true }) a

/-- Reveal, expose and share a live block. -/
inductive Share (m : Mem) (b : BlockId) : Mem → Nat → Prop
  | mk {m' blk a} : Reveal m b m' a → m'.blocks b = some blk →
      Share m b (m'.update b { blk with exposed := true, shared := true }) a

/-- The address of a pointer whose block is alive and revealed. -/
def ptrAddr (m : Mem) : Ptr → Option Nat
  | .blk b off _ => match m.blocks b with
    | some blk => if blk.alive then blk.addr.map (· + off) else none
    | none => none
  | .addr a => some a.toNat
  | .amb _ b₂ _ _ => match m.blocks b₂ with
    | some blk => if blk.alive then blk.addr else none
    | none => none

/-- A pointer that may be used: its block (if any) is alive (C11 6.2.4p2:
the value of a pointer to an object whose lifetime has ended is
indeterminate). -/
def LivePtr (m : Mem) : Ptr → Prop
  | .blk b _ _ => m.isAlive b
  | .addr _ => True
  | .amb _ b₂ _ _ => m.isAlive b₂

/-- Pointer-to-integer conversion, as a 64-bit value (C11 6.3.2.3p6; TS
6010: it exposes the provenance). A function pointer converts to its
function's address. -/
inductive PtrToInt (m : Mem) : Ptr → Mem → BitVec 64 → Prop
  | blk {b off s m' a blk} : m.blocks b = some blk → off ≤ blk.size → Expose m b m' a →
      PtrToInt m (.blk b off s) m' (BitVec.ofNat 64 (a + off))
  | addr {a} : PtrToInt m (.addr a) m a
  | amb {b₁ b₂ i s m' a} : Expose m b₂ m' a → PtrToInt m (.amb b₁ b₂ i s) m' (BitVec.ofNat 64 a)

/-- `b` is an exposed live object whose range, one past the end
included, contains address `v`. Function blocks are never candidates of
a conversion to a pointer to an object type (`IntToFunPtr` is the one to
a function pointer type). -/
def Cand (m : Mem) (v : Nat) (b : BlockId) (blk : Block) (a : Nat) : Prop :=
  m.blocks b = some blk ∧ blk.alive ∧ blk.isObject ∧ blk.exposed ∧ blk.addr = some a ∧ a ≤ v ∧
    v ≤ a + blk.size

/-- `b` is an exposed live function block at address `v` exactly: the
function a pointer-sized value from the environment, or an integer
converted to a pointer to a function type, designates (C11 6.3.2.3p5, p6
and p8; the ABI passes a function pointer as its function's address). -/
def FunCand (m : Mem) (v : Nat) (b : BlockId) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ blk.isObject = false ∧ blk.exposed ∧ blk.addr = some v

/-- An address as a pointer to a function: the function block exposed at
that address, if there is one, or else empty provenance (calling it is
undefined, docs/C-SEMANTICS.md, *Restrictions*). Object blocks are never
candidates: the value has a function pointer type. -/
inductive IntToFunPtr (m : Mem) (v : BitVec 64) : Ptr → Prop
  | none : (∀ b, ¬ FunCand m v.toNat b) → IntToFunPtr m v (.addr v)
  | one {b} : FunCand m v.toNat b → (∀ b', FunCand m v.toNat b' → b' = b) → IntToFunPtr m v (.blk b 0 .whole)

/-- Integer-to-pointer conversion (C11 6.3.2.3p5; TS 6010, PNVI-ae-udi),
as in the spike: the unique exposed live object containing the address,
an ambiguity between two distinct adjacent ones, or empty provenance. -/
inductive IntToPtr (m : Mem) (v : BitVec 64) : Ptr → Prop
  | none : (∀ b blk a, ¬ Cand m v.toNat b blk a) → IntToPtr m v (.addr v)
  | one {b blk a} : Cand m v.toNat b blk a → (∀ b' blk' a', Cand m v.toNat b' blk' a' → b' = b) →
      IntToPtr m v (.blk b (v.toNat - a) .whole)
  | two {b₁ blk₁ a₁ b₂ blk₂ a₂} : b₁ ≠ b₂ → Cand m v.toNat b₁ blk₁ a₁ → Cand m v.toNat b₂ blk₂ a₂ →
      v.toNat = a₁ + blk₁.size → v.toNat = a₂ → IntToPtr m v (.amb b₁ b₂ m.ambNext .whole)

/-- Pointer arithmetic by `k` bytes (C11 6.5.6p8: the operand and the
result must both point into the same array object or one past its end; a
non-array object is an array of one element, 6.5.6p7). Only object
pointers; a pointer with empty provenance (null included) points into no
object, so there is no rule.

The bound is the whole block, also for a character pointer obtained by
converting a pointer to an element of an array (docs/C-SEMANTICS.md,
*Pointer operations*: the bytes of the array object are the elements of
its object representation, 6.2.6.1p4, and 6.3.2.3p7 only guarantees the
bytes of the element; 7.24.1p1 and `memcpy(d, a, sizeof a)`, where `a`
decays to a pointer to its first element, need the whole array). -/
inductive PtrAdd (m : Mem) : Ptr → Int → Ptr → Prop
  | blk {b : BlockId} {off : Nat} {s : PtrSub} {k : Int} {blk} : m.blocks b = some blk → blk.alive → blk.isObject →
      off ≤ blk.size → 0 ≤ (off : Int) + k → (off : Int) + k ≤ blk.size →
      PtrAdd m (.blk b off s) k (.blk b ((off : Int) + k).toNat s)
  | ambZero {b₁ b₂ i s} : m.isAlive b₂ → PtrAdd m (.amb b₁ b₂ i s) 0 (.amb b₁ b₂ i s)
  | ambUp {b₁ b₂ i s} {k : Int} {blk} : m.blocks b₂ = some blk → blk.alive → 0 < k → k ≤ blk.size →
      PtrAdd m (.amb b₁ b₂ i s) k (.blk b₂ k.toNat s)
  | ambDown {b₁ b₂ i s} {k : Int} {blk} : m.blocks b₁ = some blk → blk.alive → k < 0 → 0 ≤ (blk.size : Int) + k →
      PtrAdd m (.amb b₁ b₂ i s) k (.blk b₁ ((blk.size : Int) + k).toNat .whole)

/-- A comparison outcome `r` of `p` and `q` (see `Placement`). -/
def PlaceWith (m : Mem) (p q : Ptr) (r : Bool) : Prop :=
  ∃ pl, Placement m pl ∧ decide (locOf pl p.loc = locOf pl q.loc) = r

def MayAlias (m : Mem) (p q : Ptr) : Prop := PlaceWith m p q true

def observe (m : Mem) (p q : Ptr) (r : Bool) : Mem :=
  { m with constraints := ⟨p.loc, q.loc, r⟩ :: m.constraints }

/-- Pointer equality (C11 6.5.9p6; see `MayAlias`, `PlaceWith` and
`observe`). -/
inductive PtrEq (m : Mem) : Ptr → Ptr → Bool → Prop
  | sameBlock {b o₁ o₂ s₁ s₂} : m.isAlive b → PtrEq m (.blk b o₁ s₁) (.blk b o₂ s₂) (o₁ == o₂)
  | known {p q a₁ a₂} : LivePtr m p → LivePtr m q →
      (∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂)) →
      ptrAddr m p = some a₁ → ptrAddr m q = some a₂ → PtrEq m p q (a₁ == a₂)
  | unknownNe {p q} : LivePtr m p → LivePtr m q →
      (∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂)) →
      (ptrAddr m p = none ∨ ptrAddr m q = none) → ¬ MayAlias m p q → PtrEq m p q false
  | unknownMay {p q r} : LivePtr m p → LivePtr m q →
      (∀ b o₁ o₂ s₁ s₂, ¬ (p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂)) →
      (ptrAddr m p = none ∨ ptrAddr m q = none) → MayAlias m p q → PlaceWith m p q r → PtrEq m p q r

/-- Two pointers read as pointers into one live object `b`, at offsets
`o₁` and `o₂`, for relational comparison and subtraction, which are
defined only within one object, one past its end included (C11 6.5.8p5,
6.5.6p9; a non-array object is an array of one element, 6.5.8p4,
6.5.6p7). An unresolved ambiguous pointer `amb b₁ b₂ i` compared with a
pointer into `b₁` is one past the end of `b₁`, with one into `b₂` the
start of `b₂`: the use tells the candidates apart, and `commit` records
the pick (TS 6010 user disambiguation). Two copies of one ambiguous value
are equal whichever is picked. Two distinct unresolved ambiguities with
the same candidates, normalised with both candidates live, compare alike
under either interpretation, so neither is picked, and `link` makes later
uses of either pick alike (`ambLink`; the rule itself asks only that the
upper candidate be a live object block (`isLiveObject`: it exists, is
live, and is an object, not a function), since normalisation has already turned an
ambiguity with a dead candidate into a block pointer);
two that share exactly one candidate `b`, the upper of one and the lower
of the other, with distinct representatives and neither with a recorded
choice, are both in `b`, and both record it (`ambUpLow`, `ambLowUp`;
with one representative the offsets would require opposite choices for
one class, and `commit` keeps the first, so the second operand would
contradict the reported witness: no rule applies). `SameObj` is applied to normalised pointers (`Red.ptrRel`,
`Red.ptrDiff`, `Red.vmPtrDiff`), so an ambiguity with a recorded choice is
a block pointer there (as by `InstrStep.ptrRel`, for the `.ptrCmp`
instruction, and `InstrStep.ptrDiff`). In an execution
reached from the initial memory, the identifiers it meets are ones a
decode or conversion issued (below `ambNext`). The premises that neither
has a choice keep a link or a commit from contradicting a choice already
made; they do not make an identifier not yet issued safe to link: the
rules, `Red.ptrRel` and `InstrStep.ptrRel` included, accept such inputs
when a fixture supplies them, and a later reconstruction can then inherit
the link, when the identifier it issues is already in the linked class;
no reachable execution has them. The
common block is at the model's block granularity, as for block
pointers. Any other pair is undefined. -/
inductive SameObj (m : Mem) : Ptr → Ptr → Mem → BlockId → Nat → Nat → Prop
  | blk {b o₁ o₂ s₁ s₂} : m.isLiveObject b → SameObj m (.blk b o₁ s₁) (.blk b o₂ s₂) m b o₁ o₂
  | ambFirst {b₁ b₂ i o s₁ s₂} : m.isLiveObject b₁ →
      SameObj m (.amb b₁ b₂ i s₁) (.blk b₁ o s₂) (m.commit (.amb b₁ b₂ i s₁) false) b₁ (m.blockSize b₁) o
  | ambSecond {b₁ b₂ i o s₁ s₂} : m.isLiveObject b₂ →
      SameObj m (.amb b₁ b₂ i s₁) (.blk b₂ o s₂) (m.commit (.amb b₁ b₂ i s₁) true) b₂ 0 o
  | firstAmb {b₁ b₂ i o s₁ s₂} : m.isLiveObject b₁ →
      SameObj m (.blk b₁ o s₁) (.amb b₁ b₂ i s₂) (m.commit (.amb b₁ b₂ i s₂) false) b₁ o (m.blockSize b₁)
  | secondAmb {b₁ b₂ i o s₁ s₂} : m.isLiveObject b₂ →
      SameObj m (.blk b₂ o s₁) (.amb b₁ b₂ i s₂) (m.commit (.amb b₁ b₂ i s₂) true) b₂ o 0
  | ambSame {b₁ b₂ i s₁ s₂} : m.isLiveObject b₂ → SameObj m (.amb b₁ b₂ i s₁) (.amb b₁ b₂ i s₂) m b₂ 0 0
  | ambLink {b₁ b₂ i j s₁ s₂} : i ≠ j → m.choiceOf i = none → m.choiceOf j = none → m.isLiveObject b₂ →
      SameObj m (.amb b₁ b₂ i s₁) (.amb b₁ b₂ j s₂) (m.link i j) b₂ 0 0
  | ambUpLow {a b c i j s₁ s₂} : a ≠ c → m.choiceOf i = none → m.choiceOf j = none → m.ambRep i ≠ m.ambRep j →
      m.isLiveObject b →
      SameObj m (.amb a b i s₁) (.amb b c j s₂) ((m.commit (.amb a b i s₁) true).commit (.amb b c j s₂) false) b 0 (m.blockSize b)
  | ambLowUp {a b c i j s₁ s₂} : a ≠ c → m.choiceOf i = none → m.choiceOf j = none → m.ambRep i ≠ m.ambRep j →
      m.isLiveObject b →
      SameObj m (.amb b c j s₁) (.amb a b i s₂) ((m.commit (.amb b c j s₁) false).commit (.amb a b i s₂) true) b (m.blockSize b) 0

/-! ### Alignment and resolution of accesses -/

/-- **`p` is aligned to `al`** (see `Placement`; C11 6.5.3.2p4;
docs/C-SEMANTICS.md, *Alignment*; `SemTestsPlacement.forced_aligned`). -/
def Aligned (m : Mem) (p : Ptr) (al : Nat) : Prop :=
  ∀ pl, Placement m pl → locOf pl p.loc % al = 0

/-- Resolve a pointer for an access of `n` bytes with alignment `al`
(see `Aligned`; C11 6.5.3.2p4, 6.2.4p2, 6.3.2.3p7; TS 6010: empty
provenance). -/
inductive Resolve (m : Mem) : Ptr → Nat → Nat → BlockId → Nat → Prop
  | blk {b off s n al blk} : m.blocks b = some blk → blk.alive → blk.isObject → off + n ≤ blk.size →
      Aligned m (.blk b off s) al → Resolve m (.blk b off s) n al b off
  | amb {b₁ b₂ i s n al blk} : m.blocks b₂ = some blk → blk.alive → blk.isObject → n ≤ blk.size →
      Aligned m (.blk b₂ 0 s) al → Resolve m (.amb b₁ b₂ i s) n al b₂ 0

/-- A valid pointer argument of `__builtin_memcpy` of 0 bytes
(`Red.memcpyZero`), which accesses no byte through it, and an object `b`
it may point into or just past: a pointer into a live object, or one just
past it. C17 7.24.1p2 requires a valid pointer even for 0 characters but
does not say whether a pointer just past an object is one (6.5.6p8 lets
it be formed, not dereferenced); accepting it is the model's reading. Unlike `Resolve`, an unresolved ambiguous
pointer may be taken as either of its blocks, just past the lower one
(`ambLo`) or at the start of the upper one (`ambHi`): `ZeroArg` itself
picks nothing; `ZeroPick` records a pick when only one candidate is
valid. -/
inductive ZeroArg (m : Mem) : Ptr → BlockId → Prop
  | blk {b off s blk} : m.blocks b = some blk → blk.alive → blk.isObject → off ≤ blk.size →
      ZeroArg m (.blk b off s) b
  | ambLo {b₁ b₂ i s blk} : m.blocks b₁ = some blk → blk.alive → blk.isObject → ZeroArg m (.amb b₁ b₂ i s) b₁
  | ambHi {b₁ b₂ i s blk} : m.blocks b₂ = some blk → blk.alive → blk.isObject → ZeroArg m (.amb b₁ b₂ i s) b₂

/-- A valid destination of a copy that accesses no byte: a valid pointer
argument (`ZeroArg`) whose block `b` is writable (C17 7.24.1p2, 7.1.4p1).
For a pointer just past an object (C17 6.5.6p8; it compares equal to
the start of an object that immediately follows it in the address
space, 6.5.9p6), C17 does not say how 7.1.4p1's
restriction to modifiable storage applies when nothing is accessed; the
model checks the writability of the block it is just past, so each
candidate of an ambiguous pointer is judged by its own block. A block
`const` at every bit (`Block.ConstAt`: a `const` object) is no valid
destination, whatever the pointer designates in it. One with a bit that
is not `const` is, even for a pointer to its `const` member: the pointer
may also designate a writable enclosing object, and the model does not
know which subobject it designates (more defined than C17 for a pointer
that designates only the `const` member, docs/C-SEMANTICS.md, `c17-7`,
until decision 52). -/
def ZeroDst (m : Mem) (p : Ptr) (b : BlockId) : Prop :=
  ZeroArg m p b ∧ ∃ blk, m.blocks b = some blk ∧ blk.isWritable ∧
    ¬ (0 < blk.size ∧ ∀ j < blk.size, ∀ k < 8, blk.ConstAt j k)

/-- What a check that accesses no byte learns about a pointer `p`, valid
as `ok p b`. A block pointer learns nothing. An ambiguous one valid under
both candidates keeps both. One valid under only one candidate has had
that use tell them apart (TS 6010 user disambiguation), so the choice is
recorded with `Mem.commit`, as `Load` records the block it reads. The
callers apply it to `Mem.norm p`, so an ambiguous `p` here has no
recorded choice yet; on one that had, `commit` would keep the earlier
choice. -/
inductive ZeroPick (m : Mem) (ok : Ptr → BlockId → Prop) : Ptr → BlockId → Mem → Prop
  | blk {b off s} : ok (.blk b off s) b → ZeroPick m ok (.blk b off s) b m
  | both {b₁ b₂ i s b} : ok (.amb b₁ b₂ i s) b₁ → ok (.amb b₁ b₂ i s) b₂ → (b = b₁ ∨ b = b₂) →
      ZeroPick m ok (.amb b₁ b₂ i s) b m
  | lo {b₁ b₂ i s} : ok (.amb b₁ b₂ i s) b₁ → ¬ ok (.amb b₁ b₂ i s) b₂ →
      ZeroPick m ok (.amb b₁ b₂ i s) b₁ (m.commit (.amb b₁ b₂ i s) false)
  | hi {b₁ b₂ i s} : ¬ ok (.amb b₁ b₂ i s) b₁ → ok (.amb b₁ b₂ i s) b₂ →
      ZeroPick m ok (.amb b₁ b₂ i s) b₂ (m.commit (.amb b₁ b₂ i s) true)

/-! ### Bytes, chunks, loads and stores -/

def getBytes (blk : Block) (off n : Nat) : List AByte := (List.range n).map fun i => blk.contents (off + i)

def setBytes (blk : Block) (off : Nat) (bs : List AByte) : Block :=
  { blk with contents := fun j =>
      if off ≤ j ∧ j < off + bs.length then bs.getD (j - off) .undef else blk.contents j }

/-- The bytes `bs` with each indeterminate one (`.undef`) replaced by the
byte of `xs` at its position (a pick, `LoadV.wide`, `PickAt`); the
others, a pointer's fragment among them, kept. -/
def fillUndef : List AByte → List (BitVec 8) → List AByte
  | .undef :: bs, x :: xs => .int x :: fillUndef bs xs
  | b :: bs, _ :: xs => b :: fillUndef bs xs
  | bs, [] => bs
  | [], _ => []

/-- Prepare each pointer fragment in `bs` for a read as integer bytes,
by `LivePtr` of its normalised pointer: `fragLive` takes a `PtrToInt`
step (reading a pointer's representation as integers exposes it, TS
6010), `fragDead` a `RevealDead` step (no exposure). -/
inductive ExposeFrags : Mem → List AByte → Mem → Prop
  | nil {m} : ExposeFrags m [] m
  | fragLive {m m₁ m₂ p i bs v} : LivePtr m (m.norm p) → PtrToInt m (m.norm p) m₁ v → ExposeFrags m₁ bs m₂ →
      ExposeFrags m (.frag p i :: bs) m₂
  | fragDead {m m₁ m₂ p i bs} : ¬ LivePtr m (m.norm p) → RevealDead m (m.norm p) m₁ → ExposeFrags m₁ bs m₂ →
      ExposeFrags m (.frag p i :: bs) m₂
  | other {m m' b bs} : (∀ p i, b ≠ .frag p i) → ExposeFrags m bs m' → ExposeFrags m (b :: bs) m'

/-- `PtrToInt`'s offset check (issue #309). -/
def PtrInBlock (m : Mem) : Ptr → Prop
  | .blk b off _ => ∃ blk, m.blocks b = some blk ∧ off ≤ blk.size
  | _ => True

/-- A premise of the resource fallbacks that a failed exposure reaches
(issue #309; see `PtrInBlock`). -/
def FragsInBlock (m : Mem) (bs : List AByte) : Prop :=
  ∀ p i, (.frag p i : AByte) ∈ bs → LivePtr m (m.norm p) → PtrInBlock m (m.norm p)

/-- A premise of `EnvPlaceFail.readExpose` (issue #309; pinned by
`SemTestsDeep.read_frag_classified`, `SemTestsDeep.byteMayRead_of_bounded`
and `SemTestsDeep.mFrC_no_read`). -/
def ByteMayRead (m : Mem) : AByte → BitVec 8 → Prop
  | .frag p i, v => ∃ pl, (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧
        blk.Fits ∧ ∀ a, blk.addr = some a → pl b = a) ∧
      (∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq) ∧
      (∀ b blk, m.blocks b = some blk →
        ((∃ off s, m.norm p = .blk b off s) ∨ ∃ b₁ j s, m.norm p = .amb b₁ b j s) →
        pl b + blk.size ≤ addrBound) ∧
      (bytesOfInt 8 (locOf pl (m.norm p).loc)).getD i 0 = v
  | _, _ => True

inductive RevealPtr (m : Mem) : Ptr → Mem → Prop
  | blk {b off s m' a} : Reveal m b m' a → RevealPtr m (.blk b off s) m'
  | addr {a} : RevealPtr m (.addr a) m
  | amb {b₁ b₂ i s m' a} : Reveal m b₂ m' a → RevealPtr m (.amb b₁ b₂ i s) m'

/-- Split by `LivePtr` as `ExposeFrags` is, without exposure: `fragLive`
takes a `RevealPtr` step (which, unlike `PtrToInt`, has no offset
check) and `fragDead` a `RevealDead` step (a pointer-typed load of bytes that are not one pointer's fragments in
order; the spike's twentieth review). -/
inductive RevealFrags : Mem → List AByte → Mem → Prop
  | nil {m} : RevealFrags m [] m
  | fragLive {m m₁ m₂ p i bs} : LivePtr m (m.norm p) → RevealPtr m (m.norm p) m₁ → RevealFrags m₁ bs m₂ →
      RevealFrags m (.frag p i :: bs) m₂
  | fragDead {m m₁ m₂ p i bs} : ¬ LivePtr m (m.norm p) → RevealDead m (m.norm p) m₁ → RevealFrags m₁ bs m₂ →
      RevealFrags m (.frag p i :: bs) m₂
  | other {m m' b bs} : (∀ p i, b ≠ .frag p i) → RevealFrags m bs m' → RevealFrags m (b :: bs) m'

/-- The address a pointer fragment's byte is taken from (`intByte`):
`ptrAddr` without its liveness check on a `.blk`. `Mem.free` keeps
`Block.addr`, and `RevealDead` records one for a block that died with
none, so a byte resolved while the block lived keeps its value after
the block dies. -/
def fragAddr (m : Mem) : Ptr → Option Nat
  | .blk b off _ => match m.blocks b with
    | some blk => blk.addr.map (· + off)
    | none => none
  | p => m.ptrAddr p

/-- The integer value of an abstract byte, once its fragments are
revealed (`fragAddr` for a fragment). For a byte copied while the pointee lived into storage that does not
then represent a pointer to the pointee (a detached copy), that is
C17's (6.2.6.1p4, 7.24.1p3: a copy of a representation's byte keeps its
value; 6.2.4p2 makes the pointer's value indeterminate, not a byte copied
from it); for a detached copy made after the death (one byte of the
pointer copied into an `unsigned char`, also when that member is later
passed through `ToAbi.agg`), it is a byte of an indeterminate
representation, kept stable, as for the pointer object's own bytes
below (`c17-145`); for a byte of a pointer object whose represented pointer is
to the dead pointee (its own, or a copy into another pointer object, made
before or after the death), it is one of the bytes C17 allows, kept stable, more defined than this
repository's reading of DR 451 (docs/C-SEMANTICS.md, `c17-145`). Part C2 of the indeterminate-read fix
(docs/design/CHOICE-ORACLE.md, section 9). -/
def intByte (m : Mem) : AByte → Option (BitVec 8)
  | .int v => some v
  | .frag p i => (m.fragAddr (m.norm p)).map fun a => (bytesOfInt 8 a).getD i 0
  | .undef => none

def intAByte (m : Mem) (x : AByte) : AByte :=
  match intByte m x with
  | some v => .int v
  | none => .undef

def intBytes (m : Mem) (bs : List AByte) : Option (List (BitVec 8)) := bs.mapM (intByte m)

def wholePtr (bs : List AByte) : Option Ptr :=
  match bs with
  | .frag p 0 :: _ => if bs = (List.range 8).map (fun i => (.frag p i : AByte)) then some p else none
  | _ => none

/-- Decode bytes read as `chunk` (the spike's `Spike.Mem.Decode`,
generalised to every chunk). -/
inductive Decode (m : Mem) : Chunk → List AByte → Mem → Val → Prop
  /-- A pointer copied whole keeps its provenance. -/
  | ptrWhole {bs p} : wholePtr bs = some p → Decode m .ptr bs m (.ptr p)
  /-- Other bytes read as a pointer: their integer value, with provenance
  as for an integer-to-pointer conversion of it; nothing is exposed. -/
  | ptrInts {bs m' ints p} : wholePtr bs = none → RevealFrags m bs m' → intBytes m' bs = some ints →
      IntToPtr m' (BitVec.ofNat 64 (natOfBytes ints)) p → Decode m .ptr bs m'.bumpAmb (.ptr p)
  /-- Integer bytes read as an integer (pointer fragments read as integers
  expose their blocks). -/
  | int {n s bs m' ints} : ExposeFrags m bs m' → intBytes m' bs = some ints →
      Decode m (.int n s) bs m' (.int (intOfBytes s ints))
  /-- A `_Bool` holds 0 or 1; any other byte is a non-value
  representation, and reading it is undefined (C11 6.2.6.1p5, 6.2.5p2:
  `_Bool` holds only 0 and 1), so there is no rule for it. -/
  | bool {bs m' v} : ExposeFrags m bs m' → intBytes m' bs = some [v] → v.toNat ≤ 1 →
      Decode m .bool bs m' (.int v.toNat)
  /-- Bytes read as a floating value (C11 6.2.6.1p4): their bit pattern,
  unchanged (`fltOfBytes`; no canonicalisation, so a stored NaN reads
  back with its sign and payload). Pointer fragments read as floating
  bytes expose their blocks, as for an integer read (TS 6010: a
  non-pointer read of a pointer's representation). -/
  | flt {f bs m' ints} : ExposeFrags m bs m' → intBytes m' bs = some ints →
      Decode m (.flt f) bs m' (fltOfBytes f ints)
  -- The complex slice (docs/C-SEMANTICS.md, *Complex types*).
  /-- Bytes read as a complex value (C11 6.2.5p13, 6.2.6.1p4): the two
  parts' bit patterns, unchanged, as for `flt`. -/
  | cplx {f bs m' ints} : ExposeFrags m bs m' → intBytes m' bs = some ints →
      Decode m (.cplx f) bs m' (cplxOfBytes f ints)
  /-- Any indeterminate byte makes the value indeterminate: a byte-sized
  read yields `undef`, a wider read the partly indeterminate value of its
  bytes read as integers. -/
  | indet {c bs m'} : c ≠ .ptr → c ≠ .fnPtr → ExposeFrags m bs m' → intBytes m' bs = none →
      Decode m c bs m' (if c.isByte then .undef else .mixed (bs.map m'.intAByte))
  | ptrIndet {bs m'} : wholePtr bs = none → RevealFrags m bs m' → intBytes m' bs = none →
      Decode m .ptr bs m' (.mixed (bs.map m'.intAByte))
  /-- A function pointer copied whole keeps its provenance. -/
  | fnWhole {bs p} : wholePtr bs = some p → Decode m .fnPtr bs m (.ptr p)
  /-- Other bytes read as a pointer to a function type (integer bytes the
  environment wrote, say), each of a determinate integer value: the
  function exposed at the address they spell, or, with none there, that
  address with empty provenance (the null pointer among them), as for an
  integer-to-pointer conversion to a function pointer type
  (`IntToFunPtr`, C11 6.3.2.3p5), so that the environment can store a
  callback the units then call. When the fragments are revealed
  (`RevealFrags`) and a byte then has no integer value, `fnIndet` gives
  `mixed`. -/
  | fnInts {bs m' ints p} : wholePtr bs = none → RevealFrags m bs m' → intBytes m' bs = some ints →
      IntToFunPtr m' (BitVec.ofNat 64 (natOfBytes ints)) p → Decode m .fnPtr bs m' (.ptr p)
  | fnIndet {bs m'} : wholePtr bs = none → RevealFrags m bs m' → intBytes m' bs = none →
      Decode m .fnPtr bs m' (.mixed (bs.map m'.intAByte))

/-- Encode a value stored as `chunk`. -/
def encode : Chunk → Val → Option (List AByte)
  | .int n _, .int v => some ((bytesOfInt n v).map .int)
  | .bool, .int v => some ((bytesOfInt 1 v).map .int)
  | .ptr, .ptr p | .fnPtr, .ptr p => some ((List.range 8).map (fun i => (.frag p i : AByte)))
  | .flt .f32, .f32 b => some ((bytesOfInt 4 b.toNat).map .int)
  | .flt .f64, .f64 b => some ((bytesOfInt 8 b.toNat).map .int)
  | .cplx .f32, .c32 a b => some ((bytesOfInt 4 a.toNat ++ bytesOfInt 4 b.toNat).map .int)
  | .cplx .f64, .c64 a b => some ((bytesOfInt 8 a.toNat ++ bytesOfInt 8 b.toNat).map .int)
  | c, .undef => some (List.replicate c.size .undef)
  | c, .mixed bs => if bs.length = c.size then some bs else none
  | _, _ => none

/-- Load (C11 6.5.3.2p4, 6.3.2.1p2). `b` and `off` are the object and
offset accessed. An access through an unresolved ambiguous pointer picks
its second block. -/
inductive Load (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) : BlockId → Nat → Mem → Val → Prop
  | mk {b off blk m' v} : Resolve m (m.norm p) c.size al b off → m.blocks b = some blk →
      Decode (m.commit p true) c (getBytes blk off c.size) m' v → Load m c al p b off m' v

/-- A character-typed read (`signed char`, `unsigned char`, `char`; not
`_Bool`): as `Load`, except that a byte whose current contents are
indeterminate (`.undef`: never written, or since made so by a copy of
an indeterminate byte, by `va_end`, by an `asm` block's write-only memory output (`"=m"`) that no memory input or read-write memory output of the block covers (`asmKill`) or by reaching
the object's declaration again, `Step.initIndet`, C17 6.8p3, 6.7.9p10)
of a block with `regLike = false` (the two premises: the byte stored is
`.undef`, and the block is not `register`-like, which covers 6.3.2.1p2's
case and, for a member's lvalue, more, C-SEMANTICS.md `c17-146`) reads as an unspecified
byte, chosen here and written back, so that the byte stays fixed and
later reads of it with the same signedness agree (C17 3.19.3,
6.2.6.1p4, p5: a read through a character lvalue is exempt from the
trap-representation rule; every byte is a value of `unsigned char`,
6.2.6.1p3, and, on this target, whose `signed char` is two's complement
with `SCHAR_MIN` equal to -128 and no trap encoding, of `signed char`
too, 6.2.6.2p2, which would allow a trap encoding elsewhere; so the
value is unspecified; the access's own checks,
`Load`'s, still apply). Chosen
once and then kept: σ_gcc's outcome, the stable one. That the bits stay
fixed is within what DR 260's response allows, not a requirement it
makes; that the value read is determinate, so that an operation on it
gives the result of its chosen bits, is this model's choice under C17
3.19.3 and 6.2.6.1p4, p5 (an unspecified value is a valid value), and
DR 451's proposed response is the source of the alternative it does not
install, indeterminacy that propagates. DR 260's committee response says that for an indeterminate value "all
bit-patterns are valid representations and the actual bit-pattern may
change without direct action of the program", and DR 451's proposed
committee response (for types
with no trap representation) that "an uninitialized value under the
conditions described can appear to change its value" and that "any
operation performed on indeterminate values will have an indeterminate
value as a result". An execution in which the value never changes, and
an operation on it gives the result of its chosen bits, is so this
model's choice; the executions in which it changes are PR 4's unstable
alternative, behind its guard (docs/design/CHOICE-ORACLE.md, sections 3
and 9; docs/SOURCES.md). A `register`-like
object's byte stored as `.undef` reads as an indeterminate value (`regLike`), which may be
copied or discarded where no read or write needs a determinate value (a
volatile access does, for its event), while a use that needs one goes
`wrong` (6.3.2.1p2, `c17-2`). A pointer's fragment is read
as `Load` reads it (`intByte`; the indeterminate-read fix's C2). -/
inductive LoadChar (m : Mem) (s : Bool) (al : Nat) (p : Ptr) : BlockId → Nat → Mem → Val → Prop
  | load {b off m' v} : Load m (.int 1 s) al p b off m' v → v ≠ .undef → LoadChar m s al p b off m' v
  | regLike {b off blk m'} : Load m (.int 1 s) al p b off m' .undef → m.blocks b = some blk → blk.regLike →
      LoadChar m s al p b off m' .undef
  | undef {b off blk m'} : Load m (.int 1 s) al p b off m' .undef → m.blocks b = some blk →
      blk.contents off ≠ .undef → LoadChar m s al p b off m' .undef
  | pick {b off blk m' x} : Load m (.int 1 s) al p b off m' .undef → m.blocks b = some blk →
      blk.regLike = false → blk.contents off = .undef →
      LoadChar m s al p b off (m'.update b (setBytes blk off [.int x])) (.int (intOfBytes s [x]))

/-- The pick of the bytes `[off, off + xs.length)` of block `b` as `xs`,
as a character read (`LoadChar.pick`) or a wide read (`LoadV.wide`)
makes it: each byte whose current contents are `.undef` (an
indeterminate byte; there is one at least) is written as the byte of
`xs` at its position, the others kept, in an object that is not
`register`-like. It checks no
access: its callers (`RedUB.picked`, `RevealPick.pick`) ask for the
redex's own read of the bytes (`RedReadsPick`, which resolves them).
`RedUB.picked` is witnessed by one pick that leaves the redex no step
(`c += INT_MAX` picked as 1), as `RedUB.placed` is by one placement;
showing it does not apply means considering every pick of the bytes the
redex reads. -/
inductive PickAt (m : Mem) (b off : Nat) (xs : List (BitVec 8)) : Mem → Prop
  | mk {blk} : m.blocks b = some blk → blk.alive → blk.regLike = false →
      (∃ i, i < xs.length ∧ blk.contents (off + i) = .undef) →
      PickAt m b off xs (m.update b (setBytes blk off (fillUndef (getBytes blk off xs.length) xs)))

/-- A scalar read at chunk `c`: a character read (`LoadChar`) for a
one-byte integer chunk (the character types', and a one-byte enumerated
type's, `chunkOf`); for a wide
chunk (`Chunk.wide`) of bytes of which one at least is indeterminate, in
an object that is not `register`-like, a pick (`wide`); `Load`
otherwise.

`wide` is `LoadChar.pick` for the bytes of a wider read: each byte whose
current contents are `.undef` (never written, or since made so, as
`LoadChar` lists) is given an unspecified byte, chosen here and written
back (`PickAt`), and the bytes are then read as `Load` reads them (a
pointer's fragment exposed, `ExposeFrags`, at a pointer chunk only
revealed, `RevealFrags`, the completed pattern then the
integer-to-pointer conversion of the address it spells,
`Decode.ptrInts`, `Decode.fnInts`, since #839; the read before the pick, as
`Load` makes it, checks the access as `LoadChar.pick`'s does): C17 6.2.6.1p5, 3.19.3, as
`Chunk.wide` gives it (these types have no trap representation on this
target, so the read of an object holding an indeterminate value is not
undefined, and gives an unspecified value: any completion of the
`.undef` bytes, the bytes written being kept; determinate when the
pointer fragments kept resolve).
Chosen once and then kept, as for a character read: later reads of the
bytes, of any width, agree, and a copy copies the bytes picked
(`c17-145`, the stable choice; a deferred read-modify-write,
`Red.defer`, puts back the bytes before the redex over its pending
store's range until the store fires). A wide read of a `register`-like
object (6.3.2.1p2, `Block.regLike`) with an indeterminate byte in range
reads as `mixed` (`other`), whose later use that needs
a determinate value goes `wrong` (`c17-2`); so do bytes none of which is
`.undef` that still read as `mixed` (a fragment of a pointer to no
block, as `LoadChar.undef` has it for a character read). At a wide chunk
`other` gives an indeterminate value (`Val.Indet`: `.undef` or `mixed`)
only in these cases. -/
inductive LoadV (m : Mem) : Chunk → Nat → Ptr → BlockId → Nat → Mem → Val → Prop
  | char {s al p b off m' v} : LoadChar m s al p b off m' v → LoadV m (.int 1 s) al p b off m' v
  | wide {c al p b off m₁ v₁ xs m₀ m' v} : c.wide = true → Load m c al p b off m₁ v₁ → xs.length = c.size →
      PickAt m b off xs m₀ → Load m₀ c al p b off m' v → LoadV m c al p b off m' v
  | other {c al p b off m' v} : (∀ s, c ≠ .int 1 s) → Load m c al p b off m' v →
      (c.wide = true → v.Indet → ∃ blk, m.blocks b = some blk ∧
        (blk.regLike = true ∨ ∀ i, i < c.size → blk.contents (off + i) ≠ .undef)) →
      LoadV m c al p b off m' v

/-- A `Load` of a value other than `.undef` and not partly indeterminate
is a `LoadV`: only an indeterminate read can pick. -/
theorem LoadV.ofLoad {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Load m c al p b off m' v) (hv : v ≠ .undef) (hm : ∀ bs, v ≠ .mixed bs := by simp) :
    LoadV m c al p b off m' v := by
  by_cases hc : ∃ s, c = .int 1 s
  · obtain ⟨s, rfl⟩ := hc; exact .char (.load h hv)
  · refine .other (fun s e => hc ⟨s, e⟩) h ?_
    intros
    cases v with
    | undef => exact absurd rfl hv
    | mixed bs => exact absurd rfl (hm bs)
    | _ => simp_all [Val.Indet]

/-- A `LoadV` makes the checks of a `Load`: every read resolves to a
live object and decodes its bytes. -/
theorem LoadV.toLoad {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : LoadV m c al p b off m' v) : ∃ m₀ v₀, Load m c al p b off m₀ v₀ := by
  cases h with
  | char h => cases h <;> exact ⟨_, _, ‹_›⟩
  | wide _ h => exact ⟨_, _, h⟩
  | other _ h => exact ⟨_, _, h⟩

/-- Store (C11 6.5.16.1p2). The object must be writable (C11 6.7.3p6). -/
inductive Store (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (v : Val) : BlockId → Nat → Mem → Prop
  | mk {b off blk bs} : Resolve m (m.norm p) c.size al b off → m.blocks b = some blk → blk.WritableBytes off c.size →
      encode c v = some bs → Store m c al p v b off ((m.commit p true).update b (setBytes blk off bs))

/-- The initialisation of (a scalar subobject of) an object with its
initial value (C11 6.7.9, 6.9.1p10): a store, also into an object
defined with a `const`-qualified type, which only a later modification
may not change (6.7.3p6). -/
inductive Initialise (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (v : Val) : BlockId → Nat → Mem → Prop
  | mk {b off blk bs} : Resolve m (m.norm p) c.size al b off → m.blocks b = some blk →
      encode c v = some bs → Initialise m c al p v b off ((m.commit p true).update b (setBytes blk off bs))

/-! ### Whole structures and unions (milestone 4, the ABI step)

An access to a whole structure or union object reads or writes its
`n` bytes as they are (C11 6.2.6.1p4: the object has an object
representation of `n` bytes; 6.5.16.1p2), pointer fragments and
indeterminate bytes included: this model represents the value by those
bytes (`Val.agg`), though two byte sequences that differ only in padding
represent the same value (docs/C-SEMANTICS.md, *Structures and unions as
values*), with the same checks as a scalar access (`Resolve`: a live
object, in bounds, aligned for the type). -/

/-- Read the `n` bytes of a structure or union object at `p`, aligned to
`al`. -/
inductive LoadAgg (m : Mem) (n al : Nat) (p : Ptr) : BlockId → Nat → Mem → List AByte → Prop
  | mk {b off blk} : Resolve m (m.norm p) n al b off → m.blocks b = some blk →
      LoadAgg m n al p b off (m.commit p true) (getBytes blk off n)

/-- Store the `n` bytes `bs` into a structure or union object at `p`
(C11 6.5.16.1p2); the object must be writable (6.7.3p6). -/
inductive StoreAgg (m : Mem) (n al : Nat) (p : Ptr) (bs : List AByte) : BlockId → Nat → Mem → Prop
  | mk {b off blk} : Resolve m (m.norm p) n al b off → m.blocks b = some blk → blk.WritableBytes off n →
      bs.length = n → StoreAgg m n al p bs b off ((m.commit p true).update b (setBytes blk off bs))

/-- Initialise a structure or union (sub)object at `p` with the `n` bytes
`bs` (C11 6.7.9p13, 6.9.1p10): a store, also into an object defined with
a `const`-qualified type, as `Initialise`. -/
inductive InitAgg (m : Mem) (n al : Nat) (p : Ptr) (bs : List AByte) : BlockId → Nat → Mem → Prop
  | mk {b off blk} : Resolve m (m.norm p) n al b off → m.blocks b = some blk →
      bs.length = n → InitAgg m n al p bs b off ((m.commit p true).update b (setBytes blk off bs))

/-- The truth value of a pointer: whether it compares unequal to a null
pointer (C11 6.8.4.1p2, 6.8.5p4, 6.3.2.3p3); the spike's
`Spike.Mem.ptrTruth`. A pointer to a dead object is indeterminate. -/
def ptrTruth (m : Mem) : Ptr → Option Bool
  | .addr a => some (a != 0)
  | .blk b _ _ => if m.aliveB b then some true else none
  | .amb _ b₂ _ _ => if m.aliveB b₂ then some true else none

/-! ### Sharing with the environment (the spike's rules, ledger decision 7a) -/

/-- An address inside a live object shared with the environment. -/
def SharedAt (m : Mem) (a : Nat) (b : BlockId) (blk : Block) (base : Nat) : Prop :=
  m.blocks b = some blk ∧ blk.alive ∧ blk.isObject ∧ blk.shared ∧ blk.addr = some base ∧ base ≤ a ∧
    a < base + blk.size

def PtrBlock (p : Ptr) (b : BlockId) : Prop :=
  (∃ o s, p = .blk b o s) ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ (b = b₁ ∨ b = b₂)

def ValReach (m : Mem) : Val → BlockId → Prop
  | .ptr p, b => PtrBlock (m.norm p) b
  | _, _ => False

def WordReach (m : Mem) (bs : List AByte) (b : BlockId) : Prop :=
  ∃ p, wholePtr bs = some p ∧ PtrBlock (m.norm p) b

/-- A live block is reachable by the environment: it is exposed, or a
value crossing the boundary points to it, or a pointer to it is stored
whole in shared memory (the spike's `Spike.Mem.Reachable`). Function
blocks are reachable like objects: a function whose address escapes can
be called back. -/
def Reachable (m : Mem) (roots : List Val) (b : BlockId) : Prop :=
  m.isAlive b ∧
  ((∃ blk, m.blocks b = some blk ∧ blk.exposed = true) ∨
   (∃ v ∈ roots, ValReach m v b) ∨
   ∃ b' blk' i, m.blocks b' = some blk' ∧ blk'.alive ∧ blk'.shared ∧
    i + 8 ≤ blk'.size ∧ WordReach m (getBytes blk' i 8) b)

inductive ExposeStep (roots : List Val) : Mem → Mem → Prop
  | mk {m m' b blk a} : Reachable m roots b → m.blocks b = some blk → blk.shared = false →
      Share m b m' a → ExposeStep roots m m'

/-- Share with the environment everything reachable from `roots`. -/
inductive ExposeClosure (roots : List Val) : Mem → Mem → Prop
  | done {m} : (∀ b blk, Reachable m roots b → m.blocks b = some blk → blk.shared = true) →
      ExposeClosure roots m m
  | step {m m₁ m₂} : ExposeStep roots m m₁ → ExposeClosure roots m₁ m₂ → ExposeClosure roots m m₂

/-- The environment may read address `a` and see `v` (the spike's
`Spike.Mem.ReadOK`). -/
def ReadOK (m : Mem) (a : Nat) (v : BitVec 8) (m' : Mem) : Prop :=
  ∃ b blk base m₁, SharedAt m a b blk base ∧ ExposeFrags m [blk.contents (a - base)] m₁ ∧
    (intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) ∧
    ExposeClosure [] m₁ m'

/-- The pointer `p` is a fragment's pointer in a byte of a live object
shared with the environment (`SharedAt`). -/
def SharedFrag (m : Mem) (p : Ptr) : Prop :=
  ∃ a b blk base i, SharedAt m a b blk base ∧ blk.contents (a - base) = .frag p i

/-- Every block, live or dead, that a shared byte's fragment points into
or just past (`SharedFrag`, after `norm`) has a recorded address. -/
def SharedResolved (m : Mem) : Prop :=
  ∀ p, m.SharedFrag p → ∀ b off sb blk, m.norm p = .blk b off sb → m.blocks b = some blk →
    blk.addr.isSome = true

/-- **The shared bytes' fragments resolved** at a handover to the
environment (`Step.retOut`, `CallStep.external`; part C2b of the
indeterminate-read fix, docs/design/CHOICE-ORACLE.md, section 10): `m'`
is `m` after `RevealDead` steps for shared fragments' pointers into dead
blocks and `Reveal` steps for those into live ones (#1132), ending
`SharedResolved`, so that the snapshot (`SnapOK`) and the shared view
(`sharedView`) give such a byte the byte of its pointer's address
(`intByte`), and the execution continues from that memory. Where no
such `m'` exists, the units refuse to go on, a fault, not undefined
behaviour (`Step.retOutRefused`, `CallStep.placeRefused`, `State.refused`;
issue #309). -/
inductive RevealShared : Mem → Mem → Prop
  | done {m} : m.SharedResolved → RevealShared m m
  | step {m m₁ m₂ p} : m.SharedFrag p → RevealDead m (m.norm p) m₁ → RevealShared m₁ m₂ → RevealShared m m₂
  /-- A live block a shared fragment points into is placed (`Reveal`,
  without exposure or sharing: a lone byte makes nothing reachable,
  `Reachable`), so that its byte is its address's (#1132). -/
  | live {m m₁ m₂ p b off s a} : m.SharedFrag p → m.norm p = .blk b off s → Reveal m b m₁ a → RevealShared m₁ m₂ →
      RevealShared m m₂

/-- `m` with the address `f b` recorded for each block `b` that has
none (`Block.addr`) and for which `f b` is some address, every other
field as in `m`. `withAddrs` itself asks nothing of the addresses (no
`ValidAddr`, `DeadAddr` or `Placement`); the call's and `main`'s
return's shapes take it at a choice that could be a placement but for
the bound (`ShapeAddrs`), the open returns' at any choice. The first
steps of a handover's preparation at such a memory, the conversion (or
the exposure) and the sharing, without the resolution of the shared
bytes' fragments that the full preparation also asks, are its
**placement-free shape** (#1132; `Step.retOut`, `CallStep.external`,
`ExtPrepShape`): where `f` gives an
address to every block the preparation reveals, the choice could be a
placement (`ShapeAddrs`) and what the preparation reaches is finite (as
in any memory the units reach; the sharing closure fails at every
choice where infinitely many blocks are reachable), only its operand
checks can fail there (`LivePtr`, `PtrToInt`'s offset check, the types' sizes
and layouts), and where it gives none to a block, the preparation may
still reveal it as at `m`. Where some shape holds but the preparation
at `m` itself does not, only the placement is missing, a resource limit
(`State.refused`, or undefined where a contract's precondition fails at
every completion, `Step.callPreCompUB`); where no shape holds, the
operands are at fault: undefined where the rule's own guards on the
operands and the domain allow (a `long double` result, with no ABI
value, is outside the domain instead, `noAbiTy`). -/
def withAddrs (m : Mem) (f : BlockId → Option Nat) : Mem :=
  { m with blocks := fun b => (m.blocks b).map fun blk => { blk with addr := blk.addr <|> f b } }

/-- **The addresses `f` chooses could be a placement** (#1132): they
agree with some consistent placement of `m` (`Consistent`: aligned,
nonzero, disjoint for blocks whose lifetimes overlap, and agreeing with
every recorded address and pointer comparison), only not necessarily a
bounded one (`Bounded`). Each block's own fit (`Block.Fits`) and its
recorded address are still checked, so a block too large for the
address space has no such choice. The placement-free shape
(`withAddrs`) of a call or of `main`'s return is taken at such a choice,
so that a block it places shares no address with another whose lifetime
overlaps its own (a block allocated after another has died may reuse
its addresses), so no two live shared objects overlap where live
blocks' lifetimes overlap (as in any memory the units reach), and the
addresses it records agree with a consistent placement, the bound on
the placement as a whole (`Bounded`) alone set aside. The view at it
can still have unresolved bytes: a block to which `f` gives no address
stays unplaced (`mFrF` with no address chosen). -/
def ShapeAddrs (m : Mem) (f : BlockId → Option Nat) : Prop :=
  ∃ pl, Consistent m pl ∧ ∀ b a, f b = some a → pl b = a

/-- Address `a` is in a live object shared with the environment
(`SharedAt`) whose byte there has no integer value (`intByte` is
`none`): an indeterminate byte (`.undef`), which a character read may
read as any byte (C17 6.2.6.1p4-6; `Mem.ReadOK`), or a pointer fragment
with none, mostly of a pointer into a block with no address yet, which
a resolution (`RevealShared`) would place, but also one of an ambiguous
pointer whose choice is not made (`.amb`, which no resolution places;
#1295) or of a pointer into a block that is not there. The shared view
(`sharedView`) masks each such byte, and a completion of the view
(`viewCompletion`) gives it any value (#1132; for `.undef`, #1294
round 3). -/
def UnresolvedAt (m : Mem) (a : Nat) : Prop :=
  ∃ b blk base, m.SharedAt a b blk base ∧ intByte m (blk.contents (a - base)) = none

/-- **The snapshot `s` agrees with the memory `m`** at a return to the
environment (#36's snapshot part, decision 61:a): every byte of a live
object shared with the environment (`SharedAt`) is mapped in `s`, to
the byte's integer value where that is defined (`intByte`). An
indeterminate byte, or a fragment of a pointer with no address, may be
any byte; an address that no shared object holds may be anything,
mapped or not. Taking the snapshot changes no block's address,
exposure or sharing (unlike a read, `ReadOK`): it is a condition on the
memory, not a step of it, though the bytes it carries are in the trace,
where the boundary relation compares them with the target's; a contract
sees a past snapshot only at the addresses its return shared
(`Mem.histView`, #699). -/
def SnapOK (m : Mem) (s : Nat → Option (BitVec 8)) : Prop :=
  ∀ a b blk base, SharedAt m a b blk base →
    ∃ v, s a = some v ∧ ∀ w, intByte m (blk.contents (a - base)) = some w → v = w

end Mem

end VerifiedCC.C
