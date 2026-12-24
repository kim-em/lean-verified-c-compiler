/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# GNU inline assembly: operands and memory permissions

An `asm` statement (GCC manual, *Basic Asm*, *Extended Asm*) is foreign
code inside a function of the units. The semantics treats each block as
an interaction with the environment (`Event.asm`, `Event.asmRet`,
`Event.asmStep`; the rules are in `Step.lean`), with a trusted contract
(`AsmContract`). This file defines what the semantics itself fixes about
a block, from its operands and clobbers:

* how its evaluated operands become what the block receives
  (`AsmArgs`): register and immediate inputs as ABI values, memory
  operands as the addresses of their objects, and the objects its
  register outputs are stored to afterwards;
* the memory it may access (`AsmRegion`, `Mem.AsmOps`, `Mem.AsmBadOps`):
  its memory operands' objects, and with a `"memory"` clobber whatever the
  environment may access too;
* the stores of its register outputs after it (`AsmStores`).

docs/C-SEMANTICS.md, *Inline assembly*.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The block may access memory beyond its operands': it has a
`"memory"` clobber (GCC manual, *Clobbers and Scratch Registers*: the
block reads or writes memory other than that of its operands), or it is
a basic `asm` with a non-empty template, which has no clobbers and may
read and write globally accessible objects (GCC manual, *Basic Asm*: "For
basic `asm` with non-empty assembler string"). An empty basic `asm ("")`
may not: GCC 11.5 and 14 at `-O2` fold a load of a global across it, and
reload it across `asm (" ")` or `asm ("nop")`. The clobber must be
written `"memory"`: GCC accepts `"%memory"` (the frontend records the
`%`, `AsmInfo.percentClobbers`) but does not treat it as a memory
clobber (GCC 11.5 and 14 at `-O2` keep a global's stored value in a
register across it, and reload it across `"memory"`). -/
def asmMemory (info : AsmInfo) : Bool :=
  (info.basic && !info.template.isEmpty) ||
    (List.range info.clobbers.size).any fun i => info.clobbers[i]? == some "memory" && !info.percentClobbers.contains i

/-- An operation of the environment that touches no memory of the units:
observable input or output. -/
def EnvOp.isIO : EnvOp → Bool
  | .output .. | .input .. => true
  | _ => false

/-- The responses during a block other than its own (`asmRet`,
`asmStep`) that its permissions allow, whatever its contract says
(`ContractOK`): a callback (`callIn`) only from a block that may access
memory beyond its operands (`mem`: the function called may read and
write any memory the units share), and a callback, `exit` or `abort`
with operations of input and output only. A block makes its memory
operations in its own responses (`asmStep`), where they are checked
against its permissions (`Mem.AsmOps`); the operations of the other
responses are checked as the environment's (`EnvOps`), which would let
a block without `"memory"` write shared memory. -/
def asmRespOK (mem : Bool) : Event → Prop
  | .callIn _ _ ops _ _ => mem = true ∧ ∀ o ∈ ops, o.isIO = true
  | .exit _ ops | .abort ops => ∀ o ∈ ops, o.isIO = true
  | _ => True

/-- An object a block may access through a memory operand: `size` bytes
at offset `off` of block `blk`, writable for an output operand, and
`dead` for a write-only (`=`) memory output, whose previous value the
block does not read (`asmKill`). -/
structure AsmRegion where
  blk : BlockId
  off : Nat
  size : Nat
  writable : Bool
  dead : Bool
  deriving DecidableEq, Repr

/-- Whether byte `j` of block `b` is in one of the regions `rs` whose
`dead` flag is `d`. -/
def asmCovers (rs : List AsmRegion) (d : Bool) (b : BlockId) (j : Nat) : Bool :=
  rs.any fun r => r.dead == d && r.blk == b && r.off ≤ j && j < r.off + r.size

/-- The memory when a block starts: the bytes of its write-only memory
outputs are indeterminate (their previous values are dead: GCC drops a
store to such an object before the block), except those that a memory input
or read-write memory output of the block covers (`"=m"(x)` with `"m"(x)`
as an input: GCC keeps the input's value; two overlapping write-only
outputs leave the byte dead), after every operand has been prepared. -/
def asmKill (rs : List AsmRegion) (m : Mem) : Mem :=
  { m with blocks := fun b => (m.blocks b).map fun blk =>
      { blk with contents := fun j =>
          if asmCovers rs true b j && !asmCovers rs false b j then .undef else blk.contents j } }

/-- With a `"memory"` clobber, the block may access the memory the
environment may: what is reachable from the values it receives is
shared with the environment first, as at an external call
(`Mem.ExposeClosure`). Without one, nothing is shared. -/
inductive AsmShare : Bool → List Val → Mem → Mem → Prop
  | memory {roots m m'} : m.ExposeClosure roots m' → AsmShare true roots m m'
  | none {roots m} : AsmShare false roots m m

namespace Mem

/-- The placement of an execution, fixed by `RevealMore` for the `asm`
entry rules (`Step.asmEnter`, `Step.asmUB` and the others that ask
`AllPlaced`), dead blocks included: the contract sees every block
through `Mem.envView`, and operand reads may resolve dead blocks'
fragments (`Mem.RevealDead`), so one placement gives one memory. -/
def AllPlaced (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.addr.isSome = true

/-- The byte at address `a`, of the block `b` placed at `base`, is one a
block may access, for a write if `write`: it is inside one of the
objects of its memory operands (`rs`; for a write, an output's), or
with a `"memory"` clobber (`mem`) inside a live object shared with the
environment (for a write, the byte writable, `Block.WritableBytes`), as an external call may access. -/
def AsmAccess (mem : Bool) (rs : List AsmRegion) (m : Mem) (write : Bool) (a : Nat) (b : BlockId) (blk : Block)
    (base : Nat) : Prop :=
  (∃ r ∈ rs, r.blk = b ∧ (write = true → r.writable = true) ∧ m.blocks b = some blk ∧ blk.alive ∧
    blk.addr = some base ∧ base + r.off ≤ a ∧ a < base + r.off + r.size) ∨
  (mem = true ∧ SharedAt m a b blk base ∧ (write = true → blk.WritableBytes (a - base) 1))

/-- The operations of an `asm` block, applied in order (as `EnvOps`, for
the image's area `A`), within its memory permissions (`AsmAccess`):

* a read sees a byte of a memory operand's object, or with a `"memory"`
  clobber of a live shared object, as the environment reads one
  (`ReadOK`: pointer fragments read as integers expose their blocks;
  with `"memory"` what is then reachable is shared, `AsmShare`, and
  without it nothing is);
* a write changes a byte of an output memory operand's object, or with
  a `"memory"` clobber of a live, shared, writable object;
* an allocation or a free (a system call that maps or unmaps memory)
  needs a `"memory"` clobber, and is then as the environment's
  (`EnvOps`);
* observable input and output (a system call that reads or writes a
  file) touches no memory of the units, and is always permitted.

A block without `"memory"` may access no memory but its operands' (GCC
manual, *Extended Asm*: an `asm` that reads or writes memory not named by
its operands must say so): any other access is not permitted
(`AsmBadOps`), a contract violation of the environment. -/
inductive AsmOps (A : Nat → Prop) (mem : Bool) (rs : List AsmRegion) : Mem → List EnvOp → Mem → Prop
  | nil {m} : AsmOps A mem rs m [] m
  | read {m m₁ m₂ m' a v ops b blk base} : AsmAccess mem rs m false a b blk base →
      ExposeFrags m [blk.contents (a - base)] m₁ →
      (intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) →
      AsmShare mem [] m₁ m₂ → AsmOps A mem rs m₂ ops m' → AsmOps A mem rs m (.read a v :: ops) m'
  | write {m m' a v ops b blk base} : AsmAccess mem rs m true a b blk base →
      AsmOps A mem rs (m.update b (setBytes blk (a - base) [.int v])) ops m' → AsmOps A mem rs m (.write a v :: ops) m'
  | alloc {m m₁ m' a n ops} : mem = true → EnvOps A m [.alloc a n] m₁ → AsmOps A mem rs m₁ ops m' →
      AsmOps A mem rs m (.alloc a n :: ops) m'
  | free {m m₁ m' a ops} : mem = true → EnvOps A m [.free a] m₁ → AsmOps A mem rs m₁ ops m' →
      AsmOps A mem rs m (.free a :: ops) m'
  | output {m m' fd v ops} : AsmOps A mem rs m ops m' → AsmOps A mem rs m (.output fd v :: ops) m'
  | input {m m' fd v ops} : AsmOps A mem rs m ops m' → AsmOps A mem rs m (.input fd v :: ops) m'

/-- The operations of an `asm` block break its permissions: the first
operation that is not permitted (`AsmOps`) comes after operations that
were. A read or write outside them, an allocation or free without a
`"memory"` clobber, or one the environment could not make either
(`EnvBadOps`). As for `EnvBadOps`, a read that disagrees with memory
before any violation makes the response impossible: it is neither
permitted nor a violation. -/
inductive AsmBadOps (A : Nat → Prop) (mem : Bool) (rs : List AsmRegion) : Mem → List EnvOp → Prop
  | readBad {m a v ops} : (∀ b blk base, ¬ AsmAccess mem rs m false a b blk base) →
      AsmBadOps A mem rs m (.read a v :: ops)
  | read {m m₁ m₂ a v ops b blk base} : AsmAccess mem rs m false a b blk base →
      ExposeFrags m [blk.contents (a - base)] m₁ →
      (intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) →
      AsmShare mem [] m₁ m₂ → AsmBadOps A mem rs m₂ ops → AsmBadOps A mem rs m (.read a v :: ops)
  | writeBad {m a v ops} : (∀ b blk base, ¬ AsmAccess mem rs m true a b blk base) →
      AsmBadOps A mem rs m (.write a v :: ops)
  | write {m a v ops b blk base} : AsmAccess mem rs m true a b blk base →
      AsmBadOps A mem rs (m.update b (setBytes blk (a - base) [.int v])) ops → AsmBadOps A mem rs m (.write a v :: ops)
  | allocBad {m a n ops} : (mem = false ∨ EnvBadOps A m [.alloc a n]) → AsmBadOps A mem rs m (.alloc a n :: ops)
  | alloc {m m₁ a n ops} : mem = true → EnvOps A m [.alloc a n] m₁ → AsmBadOps A mem rs m₁ ops →
      AsmBadOps A mem rs m (.alloc a n :: ops)
  | freeBad {m a ops} : (mem = false ∨ EnvBadOps A m [.free a]) → AsmBadOps A mem rs m (.free a :: ops)
  | free {m m₁ a ops} : mem = true → EnvOps A m [.free a] m₁ → AsmBadOps A mem rs m₁ ops →
      AsmBadOps A mem rs m (.free a :: ops)
  | output {m fd v ops} : AsmBadOps A mem rs m ops → AsmBadOps A mem rs m (.output fd v :: ops)
  | input {m fd v ops} : AsmBadOps A mem rs m ops → AsmBadOps A mem rs m (.input fd v :: ops)
  -- Thread-local storage (docs/C-SEMANTICS.md, *Thread-local storage*).
  /-- Starting a thread (`EnvOp.threadStart`) is never permitted in an
  `asm` block, as in an external call (`EnvBadOps.threadStart`):
  `AsmOps` has no rule for it. -/
  | threadStart {m ops} : AsmBadOps A mem rs m (.threadStart :: ops)
  /-- Nor is ending the main thread (`EnvOp.threadExit`,
  `EnvBadOps.threadExit`). -/
  | threadExit {m ops} : AsmBadOps A mem rs m (.threadExit :: ops)
  /-- Nor is a loader write (`EnvOp.loaderWrite`): the loader writes
  before the handoff, in the environment's own responses, never in a
  block's. -/
  | loaderWrite {m s off v ops} : AsmBadOps A mem rs m (.loaderWrite s off v :: ops)
  /-- Nor is the handoff (`EnvOp.handoff`), the loader's alone. -/
  | handoff {m ops} : AsmBadOps A mem rs m (.handoff :: ops)

end Mem

/-- One evaluated operand of an `asm` block: whether it is an output,
and for an output whether it is read-write (`+`) and whether its
constraint allows a register; its type; and its evaluation (an lvalue
`.loc` for an output and a memory input, an rvalue `.val` for any other
input: lean-c-frontend `docs/AST.md`, *Inline assembly*). -/
structure AsmItem where
  output : Bool
  rw : Bool
  reg : Bool
  ty : QualType
  res : RExpr
  /-- `lvRepr` of the operand's expression: its accesses may be to the
  representation of another object (`Touch.repr`). -/
  repr : Bool
  /-- `rootedLv` of the operand's expression: its syntax names the object
  from a declared one, so the touches the block's entry makes for it
  are never `TouchKind.opaque` (`asmKindAt`). -/
  rooted : Bool

/-- The operands of the block `info`, outputs then inputs, with their
evaluations `rs` in the same order. -/
def asmItems (info : AsmInfo) (outs ins : Array Ast.Expr) (rs : List RExpr) : List AsmItem :=
  List.zipWith (fun (f : RExpr → AsmItem) r => f r)
    ((info.outputs.toList.zip outs.toList).map (fun (o, e) => fun r =>
        ({ output := true, rw := o.mode == .readWrite, reg := o.constraint.hasReg, ty := e.ty, res := r, repr := lvRepr e, rooted := rootedLv e } : AsmItem)) ++
      ins.toList.map (fun e => fun r => ({ output := false, rw := false, reg := false, ty := e.ty, res := r, repr := lvRepr e, rooted := rootedLv e } : AsmItem)))
    rs

/-- The kind of a touch the block's entry makes for a register output
of `n` bytes at offset `off` of block `b` in `m` (`AsmArgs.outW`, the
read and the write of `AsmArgs.outRW`; memory operands and inputs make
no entry touch): `plain`, or, for an operand that is not rooted
(`AsmItem.rooted`) on bytes that two members of a union may share
(`SharedBytes`), `TouchKind.opaque`, as for an ordinary access
(`touchKindAt`). -/
def asmKindAt (m : Mem) (b : BlockId) (off n : Nat) (rooted : Bool) : TouchKind :=
  if !rooted && SharedBytes m b off n then .opaque .plain else .plain

/-- An output is a *register output*, whose value the block gives in its
`asmRet` and the semantics stores afterwards, when its constraint allows
a register and it is of a scalar type (lean-c-frontend: a register
operand has a scalar type of at most 8 bytes; an output that allows a
register and is of another type is an aggregate in memory). Any other
output is a *memory output*: the block writes its object itself. Which
place GCC chooses for `"=rm"` is the compiler's business: the C meaning
is that the object holds the output after the block. -/
def AsmItem.regOut (T : Target) (es : Array EnumInfo) (it : AsmItem) : Bool := it.output && it.reg && (scalarSize T es it.ty.ty).isSome

/-- A type whose values cross to and from a block in a register as ABI
values (`ToAbi`, `OfAbi`): an integer, a pointer, or a floating type with
an ABI format (`float`, `double`: an SSE value, `abiFmt`; not `long
double`). -/
def asmAbiType (T : Target) : CType → Bool
  | .int _ | .pointer _ => true
  | .float k => (abiFmt T k).isSome
  | _ => false

/-- A type of a register output, whose value the block gives back as an
ABI value (`OfAbi`): an integer type other than GCC's exact-width
`bits` types (the type of a value of a wide bit-field, `__typeof__((0,
s.a))`), which `OfAbi` does not read, a pointer type, or `float` or
`double`. -/
def asmOutType (T : Target) : CType → Bool
  | .int k => !k.isBits
  | .pointer _ => true
  | .float k => (abiFmt T k).isSome
  | _ => false

/-- The `asm` operand check (see `asmOutType` and `asmAbiType`). -/
def AsmItemsOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (items : List AsmItem) : Prop :=
  ∀ it ∈ items,
    (it.regOut T es = true → it.ty.quals.volatile = false ∧ (accessOf T es it.ty).isSome ∧ asmOutType T it.ty.ty = true) ∧
    ((it.output = false ∧ ∃ v fp, it.res = .val v fp) → asmAbiType T it.ty.ty = true) ∧
    ((it.regOut T es = false ∧ (it.output = true ∨ ∃ p fp, it.res = .loc p fp)) →
      (∃ n, objSize T cs es it.ty.ty = some n ∧ 0 < n) ∧ (objAlign T cs es it.ty.ty).isSome)

/-- What an `asm` block receives, from its evaluated operands `items`, in
the memory `m` (C11 6.3.2.1p1: an lvalue that designates no object when
it is evaluated is undefined; the cases below are those of an ordinary
access): `ins`, for `Event.asm`, and `vals`, the same as unit values for
the contract's precondition; the objects of its memory operands
(`regions`); the destinations of its register outputs (`dests`); the
accesses its operands make beyond their evaluation, one footprint per
operand (`extra`: the read of a read-write register output); the
objects its register outputs will be stored to (`writes`); and the
values that cross to the environment (`roots`, shared with it by a
`"memory"` clobber, `AsmShare`). Per operand:

* `outW`: a write-only register output designates a live object,
  aligned for its type (`Mem.Resolve`), stored to after the block (an
  ambiguous pointer is resolved now, `Mem.commit`, so the store goes to
  the object chosen here); it receives nothing. Whether the object may
  be modified is checked by the store itself, when the block returns
  (`AsmStores`, `Mem.Store`: C11 6.7.3p6 makes the modification of a
  `const` object undefined, and a block that traps or ends the process
  modifies nothing);
* `outRW`: a read-write register output is also read first, as an
  lvalue conversion (`Mem.Load`, not `Mem.LoadV`: a character-typed
  operand's never-written byte is not picked but read as indeterminate,
  as `asm` is GNU's and C17 has no rule for it, and a pick would leave
  the block's precondition to be judged over each pick), and the block receives its value as
  an ABI value (`ToAbi`: an indeterminate value has none, restriction 2;
  a pointer is its address and exposes its block, TS 6010, as the
  environment receives it);
* `outMem`: a memory output designates a live writable object of its
  type's size and alignment, which the block may write (and read); it
  receives the object's address, which exposes the object (TS 6010: the
  address has escaped to foreign code, which may give it back as an
  output, `lea`), but does not share it: without `"memory"` the block may
  access no more than the object. A write-only (`=`) memory output's
  region is `dead`: its previous value is made indeterminate when the
  block starts, after every operand (`asmKill`, `Step.asmEnter`). An
  ambiguous pointer (TS 6010) is resolved as an access resolves it
  (`Mem.commit`, as `Mem.Load`);
* `inVal`: a register or immediate input is a value, received as an ABI
  value (`ToAbi`);
* `inMem`: a memory input designates a live object of its type's size
  and alignment, which the block may read; it receives its address,
  which exposes the object and resolves an ambiguous pointer, as for
  `outMem`. -/
inductive AsmArgs (T : Target) (cs : Array Composite) (es : Array EnumInfo) : Mem → List AsmItem → Mem → List (Option AbiVal) →
    List (Option Val) → List AsmRegion → List (Ptr × QualType) → List Footprint → List Touch → List Val → Prop
  | nil {m} : AsmArgs T cs es m [] m [] [] [] [] [] [] []
  | outW {m it items p fp c al b off m' ins vals rs ds xs ws roots} : it.regOut T es = true → it.rw = false →
      it.res = .loc p fp → it.ty.quals.volatile = false → accessOf T es it.ty = some (c, al) →
      m.Resolve (m.norm p) c.size al b off →
      AsmArgs T cs es (m.commit p true) items m' ins vals rs ds xs ws roots →
      AsmArgs T cs es m (it :: items) m' (none :: ins) (none :: vals) rs ((p, it.ty) :: ds) ([] :: xs)
        (⟨true, b, off, c.size, false, false, it.repr, asmKindAt m b off c.size it.rooted⟩ :: ws) roots
  | outRW {m it items p fp c al b off m₁ v m₂ av m' ins vals rs ds xs ws roots} : it.regOut T es = true →
      it.rw = true → it.res = .loc p fp → it.ty.quals.volatile = false → accessOf T es it.ty = some (c, al) →
      m.Load c al p b off m₁ v → ToAbi T cs es m₁ it.ty.ty v m₂ av →
      AsmArgs T cs es m₂ items m' ins vals rs ds xs ws roots →
      AsmArgs T cs es m (it :: items) m' (some av :: ins) (some v :: vals) rs ((p, it.ty) :: ds)
        ([⟨false, b, off, c.size, false, false, it.repr, asmKindAt m b off c.size it.rooted⟩] :: xs)
        (⟨true, b, off, c.size, false, false, it.repr, asmKindAt m b off c.size it.rooted⟩ :: ws) (v :: roots)
  | outMem {m it items p fp n al b off blk m₁ base m' ins vals rs ds xs ws roots} : it.output = true →
      it.regOut T es = false → it.res = .loc p fp → objSize T cs es it.ty.ty = some n → objAlign T cs es it.ty.ty = some al →
      m.Resolve (m.norm p) n al b off → m.blocks b = some blk → blk.WritableBytes off n →
      (m.commit p true).Expose b m₁ base → AsmArgs T cs es m₁ items m' ins vals rs ds xs ws roots →
      AsmArgs T cs es m (it :: items) m' (some (.mk 64 (BitVec.ofNat 64 (base + off))) :: ins) (some (.ptr p) :: vals)
        (⟨b, off, n, true, !it.rw⟩ :: rs) ds ([] :: xs) ws roots
  | inVal {m it items v fp m₁ av m' ins vals rs ds xs ws roots} : it.output = false → it.res = .val v fp →
      ToAbi T cs es m it.ty.ty v m₁ av → AsmArgs T cs es m₁ items m' ins vals rs ds xs ws roots →
      AsmArgs T cs es m (it :: items) m' (some av :: ins) (some v :: vals) rs ds ([] :: xs) ws (v :: roots)
  | inMem {m it items p fp n al b off m₁ base m' ins vals rs ds xs ws roots} : it.output = false →
      it.res = .loc p fp → objSize T cs es it.ty.ty = some n → objAlign T cs es it.ty.ty = some al →
      m.Resolve (m.norm p) n al b off → (m.commit p true).Expose b m₁ base →
      AsmArgs T cs es m₁ items m' ins vals rs ds xs ws roots →
      AsmArgs T cs es m (it :: items) m' (some (.mk 64 (BitVec.ofNat 64 (base + off))) :: ins) (some (.ptr p) :: vals)
        (⟨b, off, n, false, false⟩ :: rs) ds ([] :: xs) ws roots

/-- The objects the register outputs are stored to after the block
(`AsmArgs`'s `writes`) do not overlap: no byte of one is a byte of
another, whatever their widths (an `int` and a `short` member of one
union overlap). -/
def AsmDisjoint (ws : List Touch) : Prop :=
  ∀ (i j : Nat) (t u : Touch), i ≠ j → ws[i]? = some t → ws[j]? = some u →
    t.blk ≠ u.blk ∨ t.off + t.size ≤ u.off ∨ u.off + u.size ≤ t.off

/-- The register outputs' objects do not overlap, as `AsmDisjoint` asks,
checked on the items alone, whether or not the other operands can be
prepared (`Step.asmUB`): any two register outputs, however their
lvalues resolve in `m` (an ambiguous pointer either way), share no
byte. -/
def AsmOutsDisjoint (T : Target) (es : Array EnumInfo) (m : Mem) (items : List AsmItem) : Prop :=
  ∀ (i j : Nat) (it jt : AsmItem) p fp q fq c al c' al' b off b' off', i ≠ j → items[i]? = some it →
    items[j]? = some jt → it.regOut T es = true → jt.regOut T es = true → it.res = .loc p fp → jt.res = .loc q fq →
    accessOf T es it.ty = some (c, al) → accessOf T es jt.ty = some (c', al') →
    m.Resolve (m.norm p) c.size al b off → m.Resolve (m.norm q) c'.size al' b' off' →
    b ≠ b' ∨ off + c.size ≤ off' ∨ off' + c'.size ≤ off

/-- The register-output overlap guard of `Step.asmPlaceUB` (see
`AsmOutsDisjoint`). -/
def AsmOutsApart (T : Target) (es : Array EnumInfo) (m : Mem) (items : List AsmItem) : Prop :=
  ∀ (i j : Nat) (it jt : AsmItem) p fp q fq c al c' al' b off b' off', i ≠ j → items[i]? = some it →
    items[j]? = some jt → it.regOut T es = true → jt.regOut T es = true → it.res = .loc p fp → jt.res = .loc q fq →
    accessOf T es it.ty = some (c, al) → accessOf T es jt.ty = some (c', al') →
    m.Resolve (m.norm p) c.size 1 b off → m.Resolve (m.norm q) c'.size 1 b' off' →
    b ≠ b' ∨ off + c.size ≤ off' ∨ off' + c'.size ≤ off

/-- The footprints of the operands' evaluations, each with the accesses
the block's entry makes for it (`AsmArgs`'s `extra`). The operands are
unsequenced with respect to each other (lean-c-frontend `docs/AST.md`,
*Sequencing*), so these must not conflict (C11 6.5p2). -/
def asmFootprints (items : List AsmItem) (extra : List Footprint) : List Footprint :=
  List.zipWith (fun it x => it.res.touched ++ x) items extra

/-- The stores of a block's register outputs after it, in order: each
value, of the output's type, stored to the object its lvalue designates
(`Mem.Store`, as a simple assignment stores, C11 6.5.16.1p2). The
objects do not overlap (the entry asks it, `AsmDisjoint`,
`Step.asmEnter`), so the order does not matter. -/
inductive AsmStores (T : Target) (es : Array EnumInfo) : Mem → List (Ptr × QualType) → List Val → Mem → Prop
  | nil {m} : AsmStores T es m [] [] m
  | cons {m p ty ds v vs c al b off m₁ m'} : accessOf T es ty = some (c, al) → m.Store c al p v b off m₁ →
      AsmStores T es m₁ ds vs m' → AsmStores T es m ((p, ty) :: ds) (v :: vs) m'

end VerifiedCC.C
