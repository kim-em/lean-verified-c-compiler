/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr.Flat
import VerifiedCC.IR.VaEntry
import VerifiedCCSpec.C.BitField
import VerifiedCC.Bridge.Layout
import VerifiedCC.Bridge.SlotVol
import VerifiedCC.Bridge.FlatMem
import VerifiedCCSpec.Sem.Behaviour

/-!
# `Cfg` over flat memory

The second semantics of the `Cfg` language (`docs/design/COMPILER-
ARCH.md`, *The memory bridge*, decision D3): the same program as the
block semantics (`IR/Cfg/Sem.lean`, lane B), run over flat bytes and one
machine stack under a layout `FL` (`Bridge.FlatLayout`). The memory
bridge (`Bridge/*`) proves that this refines the block semantics, for
every well-formed layout; selection (lane D) proves that `Mx` refines
this. The design is the spike's flat machine (`Spike/Flat.lean`),
promoted:

* **Values** are bit vectors: a temporary of type `t` holds `t.width`
  bits (`IR/Expr/Flat.lean`); pointers are addresses, and pointer
  operations are integer operations on them.
* **Memory** is the mapped bytes (`Flat.FMem`). Symbols are at
  `FL.symAddr`. Each activation has a frame `[B - size, B)` below its
  frame base `B` (the spike's `frameBase` of the caller's stack pointer,
  or the stack pointer the environment calls in with), with slot `s` at
  `B - off s` (`FrameLayout`), and runs with stack pointer `B - size`.
  `alloc` and `free` of static slots change no byte: a slot's bytes are
  where the layout put them for the whole activation, and the block
  semantics decides which accesses to them are defined. A dynamic
  allocation (`dynAlloc`, `alloca`) places its block below the stack
  pointer, which it lowers past the block and the outgoing area, and the
  `free` of dynamic slots restores it (docs/design/VLA.md section 4.4);
  a return ends every block and leaves `[sp, B)`, the dynamic blocks
  included, to `FrameMem`, whatever its `first`.
* **Reserved bytes.** The frame bytes that are not slots, and a pending
  external call's alignment pad, are the back end's (return address,
  spills, saved registers). A program access to one is undefined
  (`wrong`), an environment access to one breaks the environment's
  contract (`envWrong`), as in the spike, but for a pending call's
  argument window: the environment may use it (`envReserved`), and the
  program may access a stack buffer the environment announced there
  (`accReserved`). A returning activation's frame
  may hold anything afterwards (`FrameMem`).
* **Volatile bytes.** An ordinary access (`FAct.instr`) to a volatile
  byte is undefined too: `ordReserved` rejects a byte of the volatile
  parts of the units' static objects (`FlatLayout.vols`) or of the live
  frames' slots (`frameVolB`, `Bridge.slotVolB`: the bytes at which a
  slot's declared type has a volatile bit; the third volatile flip), as
  an ordinary access to a volatile byte is on the block side
  (`IR.NoVolHit`); a volatile access (`FAct.vinstr`) is not, and an
  atomic access that touches one is a hit (`FAct.atomHit`, the
  classifier), which makes an event (`FStep.atomVol`) or, where the
  access's own checks fail, goes wrong (`FStep.atomVolWrong`). The block side's
  one exception, an ordinary `load` of kind `entry` of an activation's
  slot (`IR.LoadOk`), is checked against `entryReserved`, which leaves
  the frames' volatile bytes out (`instrReserved`); the bridge shows from
  stack-slot placement that a slot is in none of the static ranges
  (`ActRel.slot_notVol`).
* **The stack is finite.** A call whose frame would reach below
  `FL.stackLo` faults (`fault`, the spike's `callFault`): the back end
  probes each new page, so the machine faults in the guard.
* **Undefined behaviour.** The flat machine goes wrong only where the
  block semantics does: an undefined integer operation (the C operator
  has no result, `Expr.feval`), an access to reserved or unmapped bytes,
  a store to a byte not known to be writable (`writableB`: the stack,
  the units' objects that are not read-only, the environment's live
  allocations),
  a call that cannot be made, a block or frame that does not exist.
* **The environment** is unconstrained except as `Flat.EnvOps` says (no
  `EnvSpec` here: contracts are checked on the block side only, and a
  violation there is permitted by refinement). It may return from the
  innermost pending external call, call any function the units define
  at its address (with a stack pointer of its choice, below the current
  one), exit, abort, or, during an external call, make operations and
  keep control (`envStep`) or compute silently (for ever, as
  on the block side, `Cfg.Step.envIdle`, whatever the contracts'
  `diverge`); and whenever it
  has control it may use the free stack below the stack pointer, as a
  System V process does, and the pending calls' argument windows,
  outside its live allocations (`EnvFree`), and change its private bytes
  (`FlatLayout.Private`: outside the stack, the units' symbols and its
  live allocations) without listing it (`Flat.Scribble`, as
  `Target.Open`). Its live allocations are recorded (`FAct.heap`, the
  `heap` of a wait state).

Events are the C semantics' (`C.Event`): an argument or result of type
`t` crosses the boundary as its `t.width` bits.

**Agreement with the block semantics** (`Cfg.ltsWith IR.instrSem`,
`IR/Cfg/Sem.lean`): a symbol reference of unit `u` denotes
`Cfg.symOfRef u g`; a call is internal exactly when the callee symbol is
defined by a unit (`findDef`), with the definition's signature equal to
the call's; the environment calls a function at its address
(`C.Event.callIn`), the layout's address of its symbol; `alloc` and `free` change no byte, and `ret`
frees nothing on the flat side (the slots' bytes are the frame's).

Owner: lane C.
-/

namespace VerifiedCC.IR.Cfg

open VerifiedCC.Bridge VerifiedCC.Bridge.Flat VerifiedCC.Sem

/-! ### Activations, frames and reserved bytes -/

/-- A live dynamic block of an activation (docs/design/VLA.md section
4.4): an instance of the dynamic slot `slot` (`some s`, from `dynAlloc
s n`) or an `alloca` block (`none`), with its exact extent `[addr, addr +
size)` and its mark, the stack pointer before its allocation, which the
release of a `dynAlloc` instance restores. -/
structure FDyn where
  slot : Option SlotId
  addr : Nat
  size : Nat
  mark : Nat
  deriving DecidableEq, Repr

/-- An activation of a function of unit `unit`: its frame layout, its
frame base `base`, the environment's free-stack bound to give back
when it returns there (`callerSp`: its wait state's bound when it
called in, not the stack pointer of the call in), its temporaries, the
environment's live allocations (`heap`: the running activation's is
current, a suspended one's is replaced when it resumes), its current
stack pointer `sp` (docs/design/VLA.md section 4.4), which calls,
returns and the reserved bytes read, and its live dynamic blocks `dyn`,
newest first. Entry (`FCallStep.internal`, `FStep.callIn`) sets `sp` to
`base - fl.size` and `dyn` to `[]` (`FAct.SpStatic`); only `dynAlloc`,
`alloca` and the release of dynamic slots change them. `vaOut` is the
size of the overflow area of the variadic call the activation is
suspended at (varargs-defs 1a-ii): the callee's overflow area is
`[frameBase sp, frameBase sp + vaOut)`, at the bottom of this frame's
outgoing area, and is no reserved byte while the call is in progress; 0
otherwise. -/
structure FAct where
  unit : Nat
  fn : Func
  fl : FrameLayout
  base : Nat
  callerSp : Nat
  temps : FTemps
  heap : Heap
  sp : Nat
  dyn : List FDyn
  vaOut : Nat := 0

/-- The activation has no live dynamic block, and its stack pointer is
the static frame's floor. -/
def FAct.SpStatic (a : FAct) : Prop := a.sp = a.base - a.fl.size ∧ a.dyn = []

/-- The address of slot `s` in the frame with base `base`. -/
def slotAddrAt (fl : FrameLayout) (base : Nat) (s : SlotId) : Option Nat := (fl.slotOff s).map (base - ·)

/-- `s` is a dynamic slot of the activation's function (`Func.dyns`). -/
def FAct.isDynSlot (a : FAct) (s : SlotId) : Bool := a.fn.dyns.any (·.id == s)

/-- The address of slot `s`: a dynamic slot's (declared in `Func.dyns`
and not in `Func.slots`, from which `Cfg.Ok` keeps it apart) is its live
instance's base (none if it has none), never through `slotOff`, which
`FrameLayout.WF` constrains on static slots only; any other slot's is
its frame offset's. -/
def FAct.slotAddr (a : FAct) (s : SlotId) : Option Nat :=
  if !(a.fn.slots.any (·.id == s)) && a.isDynSlot s then (a.dyn.find? (·.slot == some s)).map (·.addr)
  else slotAddrAt a.fl a.base s

theorem FAct.slotAddr_static {a : FAct} (h : a.fn.dyns = []) : a.slotAddr = slotAddrAt a.fl a.base := by
  funext s; simp [FAct.slotAddr, FAct.isDynSlot, h]

theorem FAct.slotAddr_of_slots {a : FAct} {s : SlotId} (h : a.fn.slots.any (·.id == s) = true) :
    a.slotAddr s = slotAddrAt a.fl a.base s := by
  simp [FAct.slotAddr, h]

/-- Address `x` lies in one of the activation's slots. -/
def FAct.inSlot (a : FAct) (x : Nat) : Bool :=
  a.fn.slots.any fun d => match a.fl.slotOff d.id with
    | some o => decide (a.base - o ≤ x ∧ x < a.base - o + d.size)
    | none => false

/-- Address `x` lies in the extent of one of the activation's live
dynamic blocks. -/
def FAct.inDyn (a : FAct) (x : Nat) : Bool := a.dyn.any fun e => decide (e.addr ≤ x ∧ x < e.addr + e.size)

/-- Address `x` lies in the register save area of a variadic activation
(varargs-defs 1a-ii): the `C.vaRegSaveSize` bytes at the frame offset
`vaOff` (`FrameLayout.vaOff`). -/
def FAct.inVa (a : FAct) (x : Nat) : Bool :=
  a.fn.va.isSome && match a.fl.vaOff with
    | some r => decide (a.base - r ≤ x ∧ x < a.base - r + C.vaRegSaveSize)
    | none => false

/-- Address `x` lies in the overflow area of the variadic call the
activation is suspended at (`FAct.vaOut`). -/
def FAct.inOut (a : FAct) (x : Nat) : Bool := decide (frameBase a.sp ≤ x ∧ x < frameBase a.sp + a.vaOut)

/-- Address `x` is a reserved byte of the activation's frame: between its
stack pointer and its base, in no static slot and no live dynamic block's
extent (the dynamic rounding padding and outgoing areas are reserved,
docs/design/VLA.md section 4.4), and in neither its register save area
nor the overflow area of the variadic call it is suspended at, which are
the variadic entry's blocks (varargs-defs 1a-ii). -/
def FAct.reserved (a : FAct) (x : Nat) : Bool :=
  decide (a.sp ≤ x ∧ x < a.base) && !a.inSlot x && !a.inDyn x && !a.inVa x && !a.inOut x

/-- A reserved byte lies in the frame, between the stack pointer and the base. -/
theorem FAct.reserved_bounds {a : FAct} {z : Nat} (h : a.reserved z = true) : a.sp ≤ z ∧ z < a.base := by
  simp only [FAct.reserved, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1

theorem FAct.reserved_static {a : FAct} (h : a.dyn = []) (x : Nat) :
    a.reserved x = (decide (a.sp ≤ x ∧ x < a.base) && !a.inSlot x && !a.inVa x && !a.inOut x) := by
  simp [FAct.reserved, FAct.inDyn, h]

/-- Call-stack frames: a caller suspended at an internal call, or at a
pending external call (with the call's result type and callee). -/
inductive FFrame where
  | internal (a : FAct) (dst : Option ATemp) (rest : List Inst) (term : Term)
  | pending (a : FAct) (dst : Option ATemp) (ret : Option Sty) (f : String) (rest : List Inst) (term : Term)

/-- The reserved bytes of a call stack: each suspended activation's frame
bytes that are not slots, and, for each pending external call, its
alignment pad `[frameBase sp, sp)` (the spike's `StackReserved`; the
call's return slot, just below the pad, is not reserved: the callee may
pop it and reuse it). -/
def stackReserved : List FFrame → Nat → Bool
  | [], _ => false
  | .internal a .. :: stk, x => a.reserved x || stackReserved stk x
  | .pending a .. :: stk, x => decide (frameBase a.sp ≤ x ∧ x < a.sp) || a.reserved x || stackReserved stk x

/-- The reserved bytes while activation `a` runs on call stack `stk`. -/
def runReserved (a : FAct) (stk : List FFrame) (x : Nat) : Bool := a.reserved x || stackReserved stk x

/-- The stack pointers of the pending external calls of a call stack,
innermost first: their argument windows are the environment's
(`inWindows`, docs/design/CODE-MODELS.md, section 10). -/
def pendSps : List FFrame → List Nat
  | [] => []
  | .internal .. :: stk => pendSps stk
  | .pending a .. :: stk => a.sp :: pendSps stk

/-- The frame base of the outermost activation of `a`'s chain on call
stack `stk`: `a`, or the outermost of the internal callers above it (the
top of the stack the chain holds, `C.ActiveCall`'s `top`). When the
chain resumes after a call out (`FStep.extRet`), the environment's stack
buffers below it are forgotten (`heapDrop`). -/
def chainBase : FAct → List FFrame → Nat
  | _, .internal c .. :: stk => chainBase c stk
  | a, _ => a.base

/-- The bytes a program access may not touch while activation `a` runs
on call stack `stk`: the reserved bytes (`runReserved`), except those of
a pending call's argument window that a live allocation of the
environment covers (a stack buffer the environment announced there, such
as its callee's stack parameter, which it may pass to a callback). -/
def accReserved (FL : FlatLayout) (a : FAct) (stk : List FFrame) (x : Nat) : Bool :=
  runReserved a stk x && !(inHeap a.heap x && inWindows FL.top (pendSps stk) x)

/-- The volatile bytes of the activation's static slots (`Bridge.slotVolB`:
byte `j` of a slot whose declared type has a volatile bit at `j`, at
the slot's place in the frame; the third volatile flip,
docs/design/VOLATILE.md). They are the frame's for the whole activation,
as its slots' bytes are, whichever instances are live: the block
semantics decides which accesses to them are defined. -/
noncomputable def FAct.volSlotB (a : FAct) (x : Nat) : Bool :=
  slotVolB a.fn.tables a.unit a.fn.slots a.fl a.base x

/-- The volatile slot bytes of the suspended activations of a call stack. -/
noncomputable def stackVolB : List FFrame → Nat → Bool
  | [], _ => false
  | .internal a .. :: stk, x => a.volSlotB x || stackVolB stk x
  | .pending a .. :: stk, x => a.volSlotB x || stackVolB stk x

/-- **The volatile bytes of the live frames** while activation `a` runs
on call stack `stk`: its own slots' and the suspended activations'
(`FAct.volSlotB`). -/
noncomputable def frameVolB (a : FAct) (stk : List FFrame) (x : Nat) : Bool := a.volSlotB x || stackVolB stk x

/-- **The volatile bytes** while activation `a` runs on call stack `stk`:
the units' static objects' (`FlatLayout.volB`) and the live frames'
(`frameVolB`). This is the volatility mask of `ordReserved` and of
`FAct.atomHit`; which access is defined at it is `instrReserved`'s and
`FStep`'s: an ordinary access other than an entry read is not
(`ordReserved`), an entry read is checked against `entryReserved`
instead, and an atomic access that touches it is a hit, with an event
(`FStep.atomVol`) or wrong (`FStep.atomVolWrong`). -/
noncomputable def volAllB (FL : FlatLayout) (a : FAct) (stk : List FFrame) (x : Nat) : Bool :=
  FL.volB x || frameVolB a stk x

/-- The bytes an ordinary program access (`FAct.instr`, `FStep.instr`)
may not touch: those of `accReserved`, and the volatile bytes
(`volAllB`: the units' static objects', `FlatLayout.volB`, volatile part
(c), c-1c-ii-b; and the live frames' slots', `frameVolB`, the third
volatile flip). A volatile access (`FAct.vinstr`) is checked against
`accReserved` only, and an entry read (`Instr.isEntryLoad`) against
`entryReserved` (`instrReserved`). -/
noncomputable def ordReserved (FL : FlatLayout) (a : FAct) (stk : List FFrame) (x : Nat) : Bool :=
  accReserved FL a stk x || volAllB FL a stk x

theorem ordReserved_eq (FL : FlatLayout) (a : FAct) (stk : List FFrame) :
    ordReserved FL a stk = fun x => accReserved FL a stk x || volAllB FL a stk x := rfl

/-- The bytes the entry read of a volatile parameter (`Instr.isEntryLoad`)
may not touch: those of `accReserved`, and the units' static objects'
volatile bytes (`FlatLayout.volB`), not the frames' (`frameVolB`);
`instrReserved` applies it to an entry read in place of `ordReserved`.
The block semantics defines the read, an ordinary `load` of kind
`entry`, at one of the activation's slots whatever its volatile bits
(`IR.LoadOk`; C's `paramRead`, `C.EntryRead`). The flat machine's read
is still undefined where its address does not evaluate, or a byte is in
`entryReserved` or unmapped; a byte of `frameVolB` alone does not make
it undefined, at any frame, more than the block semantics, which the
refinement permits. -/
def entryReserved (FL : FlatLayout) (a : FAct) (stk : List FFrame) (x : Nat) : Bool :=
  accReserved FL a stk x || FL.volB x

/-- An ordinary `load` of kind `entry` (`IR.LoadKind.entry`): the entry
read of a volatile parameter's bound value. -/
def _root_.VerifiedCC.IR.Instr.isEntryLoad : Instr → Bool
  | .load _ _ _ .entry => true
  | _ => false

/-- The bytes instruction `i` may not touch, when it is run by `FAct.instr`
(`FStep.instr`): `entryReserved` for an entry read, `ordReserved`
otherwise. -/
noncomputable def instrReserved (FL : FlatLayout) (a : FAct) (stk : List FFrame) (i : Instr) : Nat → Bool :=
  if i.isEntryLoad then entryReserved FL a stk else ordReserved FL a stk

theorem instrReserved_of_not_entry {FL : FlatLayout} {a : FAct} {stk : List FFrame} {i : Instr}
    (h : i.isEntryLoad = false) : instrReserved FL a stk i = ordReserved FL a stk := by
  simp [instrReserved, h]

theorem instrReserved_of_entry {FL : FlatLayout} {a : FAct} {stk : List FFrame} {i : Instr}
    (h : i.isEntryLoad = true) : instrReserved FL a stk i = entryReserved FL a stk := by
  simp [instrReserved, h]

/-- Every byte `instrReserved` holds, `ordReserved` holds. -/
theorem instrReserved_le {FL : FlatLayout} {a : FAct} {stk : List FFrame} {i : Instr} {x : Nat}
    (h : instrReserved FL a stk i x = true) : ordReserved FL a stk x = true := by
  unfold instrReserved at h
  split at h
  · simp only [entryReserved, Bool.or_eq_true] at h
    simp only [ordReserved, volAllB, Bool.or_eq_true]
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact h

/-- `instrReserved` holds the static objects' volatile bytes and
`accReserved`'s. -/
theorem instrReserved_ge {FL : FlatLayout} {a : FAct} {stk : List FFrame} (i : Instr) {x : Nat}
    (h : (accReserved FL a stk x || FL.volB x) = true) : instrReserved FL a stk i x = true := by
  unfold instrReserved
  split
  · exact h
  · simp only [Bool.or_eq_true] at h
    simp only [ordReserved, volAllB, Bool.or_eq_true]
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- The reserved bytes the environment's listed reads and writes may
not touch at a wait state with call stack `stk`: the suspended frames'
reserved bytes outside every pending call's argument window
(`inWindows`). The windows leave the return addresses reserved for the
layouts `Bridge.FrameLayout.WF.out` admits (a function that calls out
keeps its window below its slots and return address); the semantics
does not check it. -/
def envReserved (FL : FlatLayout) (stk : List FFrame) (x : Nat) : Bool :=
  stackReserved stk x && !inWindows FL.top (pendSps stk) x

/-- The memory the units own whatever the state, over which the
environment may not allocate: the profile's exclusion below the stack
(`FlatProfile.excl`, 16 bytes on x86-64), and every
object and function the units define. The stack is not among them: the
units' calls in progress hold parts of it, which the block semantics
reads off the trace (`C.EnvSpec.area`), and the environment may announce
storage in the rest. -/
def Owned (gs : List Unit) (FL : FlatLayout) (x : Nat) : Prop :=
  (FL.stackLo - FL.prof.excl ≤ x ∧ x < FL.stackLo) ∨
  (∃ u g y a, gs[u]? = some g ∧ y ∈ g.globals ∧ y.init.isSome ∧ FL.symAddr (symOfRef u y.name) = some a ∧
    a ≤ x ∧ x < a + y.size) ∨
  ∃ u f, (u, f) ∈ funcsOf gs ∧ FL.symAddr (symOfRef u f.name) = some x

/-- The bytes of the read-only objects the units define (`const`
objects, C11 6.7.3p6): neither the program nor the environment may
write them. -/
def readOnlyB (gs : List Unit) (FL : FlatLayout) (x : Nat) : Bool :=
  gs.zipIdx.any fun (g, u) => g.globals.any fun y =>
    y.readOnly && y.init.isSome && match FL.symAddr (symOfRef u y.name) with
      | some b => decide (b ≤ x) && decide (x < b + y.size)
      | none => false

/-- The bytes a program store may write, with the environment's live
allocations `h`: the stack; the extent of every object the units define
or declare that is not read-only (a declared object is the environment's,
writable as the declaration says: C11 6.2.7p2 makes a `const` definition
of a non-`const` declaration undefined); and the environment's live
allocations, outside the extent of every symbol of the units. Every
other byte is not known to be writable (foreign read-only data, the
padding between the units' objects, code): a store to it is undefined.
The C semantics agrees for the slice's objects: a store needs a live
writable block (`C.Mem.Store`), which is a slot in the stack, a
symbol's object, or an allocation of the environment. (The environment's
own static objects, `C.EnvStatic`, which the layout places nowhere, are
outside the bridge's start memories, `Bridge.StartMem.noOther`.) -/
def writableB (gs : List Unit) (FL : FlatLayout) (h : Heap) (x : Nat) : Bool :=
  decide (FL.stackLo ≤ x ∧ x < FL.top) ||
    (gs.zipIdx.any fun (g, u) => g.globals.any fun y => !y.readOnly && covers (FL.symAddr (symOfRef u y.name)) y.size x) ||
    (inHeap h x && !(symsOf gs).any fun (s, n) => covers (FL.symAddr s) n x)

/-! ### Symbols and calls -/

/-- The definition of the function symbol `s`, with its unit. -/
def findDef (gs : List Unit) (s : C.Sym) : Option (Nat × Func) :=
  (funcsOf gs).find? fun (u, f) => symOfRef u f.name == s

/-- The function the environment calls at address `fa` (the ABI calls an
address, `C.Event.callIn`): the function the units define whose symbol
the layout puts at `fa` (as `Cfg.CallInTarget`, the function block
revealed at `fa`; the layout puts distinct symbols at distinct
addresses, `FlatLayout.WF.disjoint`). -/
def findByAddr (gs : List Unit) (FL : FlatLayout) (fa : Nat) : Option (Nat × Func) :=
  (funcsOf gs).find? fun (u, fn) => FL.symAddr (symOfRef u fn.name) == some fa

/-- `s` is a function symbol of the units (declared or defined). -/
def isFuncSym (gs : List Unit) (s : C.Sym) : Bool :=
  gs.zipIdx.any fun (g, u) => g.decls.any (fun d => symOfRef u d.name == s) ||
    g.funcs.any (fun f => symOfRef u f.name == s)

/-- The address of a symbol of the activation's unit. -/
def FAct.symAddr (FL : FlatLayout) (a : FAct) (g : SymRef) : Option Nat := FL.symAddr (symOfRef a.unit g)

def FAct.eval (FL : FlatLayout) (a : FAct) {t : Sty} (e : Expr t) : Option (BitVec t.width) :=
  e.feval (a.symAddr FL) a.slotAddr a.temps

/-- The size of a dynamic allocation, as it evaluates (`some none` if it
fails to); none for any other instruction, and for a `dynAlloc` of an
undeclared slot, which has no step, as in the block semantics. -/
def FAct.dynSize (FL : FlatLayout) (a : FAct) : Inst → Option (Option (BitVec 64))
  | .dynAlloc s n _ => if a.isDynSlot s then some (a.eval FL n) else none
  | .alloca _ n => some (a.eval FL n)
  | _ => none

/-- A dynamic allocation's stack reservation for `n` bytes: `n` rounded
up to 16 (docs/design/VLA.md section 4.4). -/
def dynRound (n : Nat) : Nat := (n + 15) / 16 * 16

/-- The dynamic slots among `ss`, in order. -/
def FAct.dynOf (a : FAct) (ss : List SlotId) : List SlotId := ss.filter a.isDynSlot

def FAct.evalList (FL : FlatLayout) (a : FAct) (es : List AExpr) : Option (List FVal) :=
  Expr.fevalList (a.symAddr FL) a.slotAddr a.temps es

/-- The function symbol a callee denotes: a direct callee's symbol, or the
function symbol at a callee pointer's address. -/
def resolveCallee (gs : List Unit) (FL : FlatLayout) (a : FAct) : Callee → Option C.Sym
  | .direct f => some (symOfRef a.unit f)
  | .indirect p => (a.eval FL p).bind fun v =>
      ((symsOf gs).find? fun (s, _) => isFuncSym gs s && FL.symAddr s == some v.toNat).map (·.1)

/-- A flat value as an ABI value: of class SSE for a floating value
(`Cfg.ToAbi.f32`, `f64`), else INTEGER. -/
def FVal.abi : FVal → C.AbiVal
  | ⟨.flt f, v⟩ => .sse f.bits v
  | v => .mk v.1.width v.2

theorem FVal.abi_nf {t : Sty} (h : t.isFlt = false) (v : BitVec t.width) :
    FVal.abi ⟨t, v⟩ = .mk t.width v := by
  cases t with
  | flt => cases h
  | _ => rfl

/-- An ABI value as a flat value of type `t`, if it has `t`'s class and
width. -/
def ofAbi : (t : Sty) → C.AbiVal → Option (BitVec t.width)
  | .int w s, .mk n v => if h : n = (Sty.int w s).width then some (h ▸ v) else none
  | .ptr, .mk n v => if h : n = Sty.ptr.width then some (h ▸ v) else none
  | .flt f, .sse n v => if h : n = (Sty.flt f).width then some (h ▸ v) else none
  | _, _ => none

def ofAbiList : List Sty → List C.AbiVal → Option (List FVal)
  | [], [] => some []
  | t :: ts, a :: as => do
      let v ← ofAbi t a
      let vs ← ofAbiList ts as
      pure (⟨t, v⟩ :: vs)
  | _, _ => none

/-- An ABI result as a flat result of type `ret` (`none` for `void`). -/
def ofAbiRet : Option Sty → Option C.AbiVal → Option (Option FVal)
  | none, none => some none
  | some t, some a => (ofAbi t a).map fun v => some ⟨t, v⟩
  | _, _ => none

/-- Store the arguments into the parameter slots of a frame. -/
def bindParams (slotAddr : SlotId → Option Nat) : FMem → List (SlotId × Sty) → List FVal → Option FMem
  | m, [], [] => some m
  | m, (s, t) :: ps, v :: vs => if v.1 = t then do
      let a ← slotAddr s
      let m' ← writeBytes m a (bytesOf v.2 (v.1.width / 8))
      bindParams slotAddr m' ps vs
    else none
  | _, _, _ => none

/-- Set temporaries (block parameters, simultaneously: the values are
computed before any is set). -/
def _root_.VerifiedCC.IR.FTemps.setAll (env : FTemps) : List ATemp → List FVal → Option FTemps
  | [], [] => some env
  | ⟨t, x⟩ :: ps, ⟨t', v⟩ :: vs => if h : t' = t then (env.set x (h ▸ v)).setAll ps vs else none
  | _, _ => none

/-- The temporaries at a function's entry, given its arguments `vs` (as
`Cfg.Temps.start`): zero, but the temp entry parameter `r`
(`Func.resParam`), which holds the first argument when it has the
parameter's type. -/
def _root_.VerifiedCC.IR.FTemps.start : Option ATemp → List FVal → FTemps
  | some ⟨t, x⟩, ⟨t', v⟩ :: _ => if h : t' = t then FTemps.zero.set x (h ▸ v) else FTemps.zero
  | _, _ => FTemps.zero

@[simp] theorem _root_.VerifiedCC.IR.FTemps.start_none (vs : List FVal) : FTemps.start none vs = FTemps.zero := rfl

/-- Deliver a call's result to its destination (a result without a
destination is discarded). -/
def setDst (env : FTemps) : Option ATemp → Option FVal → Option FTemps
  | none, _ => some env
  | some ⟨t, x⟩, some ⟨t', v⟩ => if h : t' = t then some (env.set x (h ▸ v)) else none
  | some _, none => none

/-- Take an edge: the target block, with its parameters set to the
arguments. -/
def FAct.edge (FL : FlatLayout) (a : FAct) (e : Edge) : Option (FAct × Block) := do
  let blk ← a.fn.blocks.lookup e.target
  let vs ← a.evalList FL e.args
  let temps ← a.temps.setAll blk.params vs
  pure ({ a with temps }, blk)

/-! ### Instructions -/

/-- Read `n` bytes for a program load: none of them reserved, all mapped. -/
def loadBytes (R : Nat → Bool) (m : FMem) (a n : Nat) : Option (List (BitVec 8)) :=
  if touches R a n then none else readBytes m a n

/-- Write bytes for a program store: none of them reserved (`R`) or
not writable (`W`: `FStep.instr`, and for a volatile store `FStep.vol`
and `FStep.volWrong`, pass the bytes not `writableB`), all mapped. -/
def storeBytes (R W : Nat → Bool) (m : FMem) (a : Nat) (bs : List (BitVec 8)) : Option FMem :=
  if touches R a bs.length || touches W a bs.length then none else writeBytes m a bs

/-- A relational comparison of addresses (unsigned: no object wraps). -/
def ptrCmpB (op : Cmp) (p q : BitVec 64) : Bool :=
  match op with
  | .eq => p == q | .ne => p != q | .lt => p.ult q | .le => p.ule q | .gt => q.ult p | .ge => q.ule p

/-- Copy `q` pieces of `k` bytes from `s + o` to `d + o` and up, in
order; each piece is a program load and a program store. -/
def copyPieces (R W : Nat → Bool) (d s : BitVec 64) (k : Nat) : Nat → Nat → FMem → Option FMem
  | _, 0, m => some m
  | o, q + 1, m => do
      let bs ← loadBytes R m (s + BitVec.ofNat 64 o).toNat k
      let m' ← storeBytes R W m (d + BitVec.ofNat 64 o).toNat bs
      copyPieces R W d s k (o + k) q m'

/-- Copy `n` bytes from `s` to `d`, forward: eight bytes at a time while
at least eight remain, then one at a time (the order selection's tile
copies them in). Where no source byte is written before it is read
(disjoint ranges, or the same), the result holds the source's original
bytes (`Bridge.copyPieces_spec`, `Bridge.copyBytes_spec`). -/
def copyBytes (R W : Nat → Bool) (d s : BitVec 64) (n : Nat) (m : FMem) : Option FMem := do
  let m' ← copyPieces R W d s 8 0 (n / 8) m
  copyPieces R W d s 1 (8 * (n / 8)) (n % 8) m'

/-- Write the byte 0 at `d + o` for each offset `o` of `pad`, in order
(a structure assignment's padding, `Instr.copy`), each a program store. -/
def zeroBytes (R W : Nat → Bool) (d : BitVec 64) : List Nat → FMem → Option FMem
  | [], m => some m
  | o :: os, m => do
      let m' ← storeBytes R W m (d + BitVec.ofNat 64 o).toNat [0]
      zeroBytes R W d os m'

/-- The 24 bytes of a `va_list` object (psABI §3.5.7) with offsets `gp`
and `fp`, overflow area address `O` and register save area address
`R`: as `C.vaListBytes` spells them. -/
def fvaListBytes (gp fp O R : Nat) : List (BitVec 8) :=
  bytesOf (BitVec.ofNat 32 gp) 4 ++ bytesOf (BitVec.ofNat 32 fp) 4 ++ bytesOf (BitVec.ofNat 64 O) 8 ++
    bytesOf (BitVec.ofNat 64 R) 8

/-- The word an atomic read-modify-write (`Instr.armw`) stores, from the
old word `x` read and the operand `y`: the operand for `xchg`, else the
operation on the words, wrapping at their width (the locked
instructions of docs/design/CONCURRENCY.md 7.1). Wherever
`IR.ARmwOp.apply` gives a value, this is its word (`Bridge.armw_value`).
Where `apply` gives none (an operation other than `xchg` at an IR type
that is not an integer type, a pointer or a floating one, or with an
old value or an evaluated operand that is not an integer, such as
indeterminate bytes or `.undef`), the block rule has no step, so the
source is undefined there, and the flat machine still computes this word
from the bytes and the operand it holds. -/
def _root_.VerifiedCC.IR.ARmwOp.bits {n : Nat} : ARmwOp → BitVec n → BitVec n → BitVec n
  | .xchg, _, y => y
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

/-- What `va_arg` does with a `va_list` whose 24 bytes are `hd`
(psABI §3.5.7, one eightbyte; `sse` for a floating argument): the offset
member it uses (`gp_offset` at 0, or `fp_offset` at 4), the address it
reads the argument at (`src`: the register save area's plus the offset
while that leaves room, else `overflow_arg_area`), and the new offset
and `overflow_arg_area`, one of them moved past the argument and the
other as it was. -/
structure FVaArg where
  offAt : Nat
  src : Nat
  off' : Nat
  ovf' : BitVec 64

def fvaArgStep (sse : Bool) (hd : List (BitVec 8)) : FVaArg :=
  let offAt := if sse then 4 else 0
  let off := (ofBytes 32 ((hd.drop offAt).take 4)).toNat
  let ovf := ofBytes 64 ((hd.drop 8).take 8)
  let reg := ofBytes 64 ((hd.drop 16).take 8)
  let inReg := decide (off ≤ (if sse then 160 else 40))
  { offAt
    src := if inReg then (reg + BitVec.ofNat 64 off).toNat else ovf.toNat
    off' := if inReg then off + (if sse then 16 else 8) else off
    ovf' := if inReg then ovf else ovf + 8 }

/-- One instruction other than a call or a volatile access (those are
`FAct.vinstr`'s), with reserved bytes `R` and
bytes `W` a store may not write: the new temporaries and memory, or `none` if it is
undefined. -/
def FAct.instr (FL : FlatLayout) (a : FAct) (R W : Nat → Bool) (m : FMem) : Instr → Option (FTemps × FMem)
  | .set x e => do
      let v ← a.eval FL e
      pure (a.temps.set x v, m)
  | @Instr.load t x p _ _ => do
      let addr ← a.eval FL p
      let bs ← loadBytes R m addr.toNat (t.width / 8)
      pure (a.temps.set x (ofBytes t.width bs), m)
  | @Instr.store t p v _ => do
      let addr ← a.eval FL p
      let x ← a.eval FL v
      let m' ← storeBytes R W m addr.toNat (bytesOf x (t.width / 8))
      pure (a.temps, m')
  /- An initialisation behaves exactly as a store here. Soundness: the
  block rule (`IR.InstrStep.init`) defines an `init` only of the current
  instance of one of the activation's slots, and is undefined on any
  other object (a writable global included, where a `store` is
  defined); the lowering emits `init` only for automatic objects (locals
  and parameters, including `const` ones), and every automatic object is
  a stack slot in the compiled image, writable in Flat and Mx. Within a
  slot, Lc and Cfg tell `init` from `store` only on read-only objects,
  where `init` is defined (`Mem.Initialise`) and `store` is undefined;
  so giving `init` Flat's store semantics refines the source's `init` on
  every target the lowering can produce. -/
  | @Instr.init t p v _ => do
      let addr ← a.eval FL p
      let x ← a.eval FL v
      let m' ← storeBytes R W m addr.toNat (bytesOf x (t.width / 8))
      pure (a.temps, m')
  | .ptrAdd x p k scale _ => do
      let v ← a.eval FL p
      let n ← a.eval FL k
      pure (a.temps.set x (v + (show BitVec 64 from n) * BitVec.ofNat 64 scale), m)
  | .ptrCmp x op p q => do
      let v ← a.eval FL p
      let w ← a.eval FL q
      pure (a.temps.set x (boolBits (ptrCmpB op v w)), m)
  | .ptrDiff x p q scale => do
      let v ← a.eval FL p
      let w ← a.eval FL q
      -- The exact distance of the addresses, divided by `scale` (an
      -- implementation must not let the byte distance overflow).
      if scale = 0 then none else
        pure (a.temps.set x (BitVec.ofInt 64 (((v.toNat : Int) - w.toNat) / scale)), m)
  | @Instr.ptrToInt w _ x p => do
      let v ← a.eval FL p
      pure (a.temps.set x (v.setWidth w.n), m)
  | @Instr.intToPtr _ s x e => do
      let v ← a.eval FL e
      pure (a.temps.set x (BitVec.ofInt 64 (ival s v)), m)
  | .ptrTruth x p => do
      let v ← a.eval FL p
      pure (a.temps.set x (boolBits (v != 0)), m)
  | .copy d s n pad => do
      let dv ← a.eval FL d
      let sv ← a.eval FL s
      let m' ← copyBytes R W dv sv n m
      let m'' ← zeroBytes R W dv pad m'
      pure (a.temps, m'')
  | .call .. => none
  | @Instr.farith f x op p q => do
      let v ← a.eval FL p
      let w ← a.eval FL q
      pure (a.temps.set x (FL.prof.flt.arith op f v w), m)
  | @Instr.fconv f f' x p => do
      let v ← a.eval FL p
      pure (a.temps.set x (FL.prof.flt.conv f f' v), m)
  | .vload .. | .vstore .. => none
  /- Milestone 9's dynamic pointer arithmetic (docs/design/VLA.md
  section 4.4). Addition: the index at its own signedness, negated for
  `sub`, times the stride's unsigned value, added modulo 2^64 (a zero
  stride gives `p` back). Difference: the exact byte distance divided by
  the stride's unsigned value, rounding toward negative infinity as
  `ptrDiff` does (the block rule asks exact division, so the rounding is
  seen only where the source is undefined); a zero stride is undefined,
  as the block rule's positive divisor. -/
  | @Instr.ptrAddDyn x p _ s k sub st => do
      let v ← a.eval FL p
      let n ← a.eval FL k
      let z ← a.eval FL st
      pure (a.temps.set x (v + BitVec.ofInt 64 ((if sub then -ival s n else ival s n) * z.toNat)), m)
  | .ptrDiffDyn x p q st => do
      let v ← a.eval FL p
      let w ← a.eval FL q
      let z ← a.eval FL st
      if z.toNat = 0 then none else
        pure (a.temps.set x (BitVec.ofInt 64 (((v.toNat : Int) - w.toNat) / z.toNat)), m)
  /- Milestone 9's atomic operations (docs/design/ATOMICS.md, PR A2),
  under the sequential semantics: with one thread an atomic access that
  is no volatile hit (`FAct.atomHit`, taken by `FStep.atomVol` and
  `FStep.atomVolWrong` instead) is an ordinary one, and its order
  changes nothing. An atomic load reads as
  `load` does (for `fn`, a pointer to a function, the same eight bytes),
  an atomic store writes as `store` does, and a fence does nothing. -/
  | @Instr.aload t x p _ _ _ => do
      let addr ← a.eval FL p
      let bs ← loadBytes R m addr.toNat (t.width / 8)
      pure (a.temps.set x (ofBytes t.width bs), m)
  | @Instr.astore t p v _ _ => do
      let addr ← a.eval FL p
      let x ← a.eval FL v
      let m' ← storeBytes R W m addr.toNat (bytesOf x (t.width / 8))
      pure (a.temps, m')
  /- A read-modify-write: the object's bytes read, the word
  `ARmwOp.bits` gives from them and the operand written back, in one
  step; `x` gets the old word. The flat machine computes the word from
  whatever bytes and operand it holds, also where the block rule has no
  step because `IR.ARmwOp.apply` gives none (see `ARmwOp.bits`), where
  the source is undefined. -/
  | @Instr.armw t op x p v _ _ _ => do
      let addr ← a.eval FL p
      let y ← a.eval FL v
      let bs ← loadBytes R m addr.toNat (t.width / 8)
      let old : BitVec t.width := ofBytes t.width bs
      let m' ← storeBytes R W m addr.toNat (bytesOf (op.bits old y) (t.width / 8))
      pure (a.temps.set x old, m')
  | .afence _ | .asfence _ => pure (a.temps, m)
  /- `va_arg` (varargs-defs PR 2-ii): the `va_list` object's 24 bytes at
  `p` are read (`fvaArgStep`); the argument is read at the register save
  area's address plus the class's offset (`gp_offset`, or `fp_offset`
  for a floating `t`) while that offset leaves room for it (at most
  `48 - 8`, or `176 - 16`), else at `overflow_arg_area`; then the offset
  and `overflow_arg_area` are stored back, the one the read moved past
  it (by 8 for an INTEGER, 16 for an SSE register slot, 8 in the
  overflow area) and the other with its own bytes, as selection's
  branch-free code does (`Rules.vaArgCode`). Undefined where the 24
  bytes run past `2 ^ 64`, as for `va_start`. -/
  | @Instr.vaArg t x p _ => do
      let addr ← a.eval FL p
      if addr.toNat + 24 ≤ 2 ^ 64 then
        let hd ← loadBytes R m addr.toNat 24
        let st := fvaArgStep t.isFlt hd
        let bs ← loadBytes R m st.src (t.width / 8)
        let m₁ ← storeBytes R W m (addr.toNat + st.offAt) (bytesOf (BitVec.ofNat 32 st.off') 4)
        let m₂ ← storeBytes R W m₁ (addr.toNat + 8) (bytesOf st.ovf' 8)
        pure (a.temps.set x (ofBytes t.width bs), m₂)
      else none
  /- `va_start` (varargs-defs PR 1b-ii): a program store of the
  `va_list` object's 24 bytes at `p` (`fvaListBytes`): `gp_offset` and
  `fp_offset`, the function's variadic offsets (`Func.va`), the
  overflow area's address at the offset `o` past the named parameters
  passed on the stack (the area starts at the frame base, `FVaEntry`),
  and the register save area's address (`FrameLayout.vaOff`). Undefined
  in a function that is not variadic, and where the 24 bytes run past
  `2 ^ 64`: selection stores the four fields separately, each at its
  address modulo `2 ^ 64` (`Rules.vaStartCode`), which is the same
  bytes only where the object does not wrap (no object of the source
  does, `C.Mem.addrBound`). -/
  | .vaStart p => do
      let (gp, fp, o) ← a.fn.va
      let r ← a.fl.vaOff
      let addr ← a.eval FL p
      if addr.toNat + 24 ≤ 2 ^ 64 then
        let m' ← storeBytes R W m addr.toNat (fvaListBytes gp fp (a.base + o) (a.base - r))
        pure (a.temps, m')
      else none
  /- `va_end`: nothing. The block rule keeps the object's bytes, clears
  the mark and commits the pointer's resolution (`IR.InstrStep.vaEnd`,
  `MemInv.vaEnd`), so the flat bytes stay related to them. -/
  | .vaEnd _ => pure (a.temps, m)
  /- `va_copy` (varargs-defs PR 3): the 24 bytes at `s` read, then written
  at `d` as a program store, so that a source overlapping the destination
  is read whole first, as the block rule copies `Mem.getBytes` of the
  source (`IR.InstrStep.vaCopy`). Undefined where either object's 24
  bytes run past `2 ^ 64`, as for `va_start`: selection moves the three
  eightbytes separately, each at its address modulo `2 ^ 64`
  (`Rules.vaCopyCode`). -/
  | .vaCopy d s => do
      let dv ← a.eval FL d
      let sv ← a.eval FL s
      if dv.toNat + 24 ≤ 2 ^ 64 ∧ sv.toNat + 24 ≤ 2 ^ 64 then
        let bs ← loadBytes R m sv.toNat 24
        let m' ← storeBytes R W m dv.toNat bs
        pure (a.temps, m')
      else none
  /- docs/design/BITFIELDS.md, BF-1: a bit-field's access reads the bytes that hold
  its bits (`C.bfCoverOff`, `C.bfCoverLen`), from the structure's
  address; a load takes the field's value from them (`C.bfValue`), in
  its temporary's width, and a store writes them back with the field's
  bits replaced (`C.bfMerge`, of the value at the temporary's
  signedness), the other bits as they were. An initialisation behaves as
  a store, as `init` does. Undefined where those bytes run past `2 ^ 64`,
  as for `va_start` (no object of the source does, `C.Mem.addrBound`). -/
  | @Instr.bfload w _ x p bf _ => do
      let addr ← a.eval FL p
      if addr.toNat + C.bfCoverOff bf + C.bfCoverLen bf ≤ 2 ^ 64 then
        let bs ← loadBytes R m (addr.toNat + C.bfCoverOff bf) (C.bfCoverLen bf)
        pure (a.temps.set x (show BitVec w.n from BitVec.ofInt w.n (C.bfValue bf bs)), m)
      else none
  | @Instr.bfstore _ s p v bf _ _ => do
      let addr ← a.eval FL p
      let y ← a.eval FL v
      if addr.toNat + C.bfCoverOff bf + C.bfCoverLen bf ≤ 2 ^ 64 then
        let bs ← loadBytes R m (addr.toNat + C.bfCoverOff bf) (C.bfCoverLen bf)
        let m' ← storeBytes R W m (addr.toNat + C.bfCoverOff bf) (C.bfMerge bf bs (ival s y))
        pure (a.temps, m')
      else none

/-- One volatile access (`Cfg.isVol`), with reserved bytes `R` and bytes
`W` a store may not write: its event, the new temporaries and memory, or
`none` if it is undefined. The access is `load`'s or `store`'s; the
event has the accessed address and the bits read or written, at the
type's width (as `IR.VolVal` gives them on the block side, and
`C.VolAbi` on the source's: a pointer's are its address). -/
def FAct.vinstr (FL : FlatLayout) (a : FAct) (R W : Nat → Bool) (m : FMem) : Instr → Option (C.Event × FTemps × FMem)
  | @Instr.vload t x p _ _ => do
      let addr ← a.eval FL p
      let bs ← loadBytes R m addr.toNat (t.width / 8)
      let v : BitVec t.width := ofBytes t.width bs
      pure (.vol false addr.toNat (.mk t.width v), a.temps.set x v, m)
  | @Instr.vstore t p v _ => do
      let addr ← a.eval FL p
      let x ← a.eval FL v
      let m' ← storeBytes R W m addr.toNat (bytesOf x (t.width / 8))
      pure (.vol true addr.toNat (.mk t.width x), a.temps, m')
  | _ => none

/-- An atomic access (`aload`, `astore`, `armw`) whose bytes touch the
volatile bytes while `a` runs on call stack `stk` (`volAllB`: the
layout's static volatile byte ranges, `FlatLayout.volB`, docs/design/ATOMICS.md,
A5-1c-iii; and the live frames' volatile slot bytes, `frameVolB`, the
third volatile flip): the flat counterpart of the block rule's hit
(`IR.AtomVolInstrStep`, `¬ IR.NoVolHit`), which the bridge shows agrees
with it (`Bridge.VolAt`, `Bridge.VolCover`).
`false` for every other instruction, and where the address does not
evaluate. -/
noncomputable def FAct.atomHit (FL : FlatLayout) (a : FAct) (stk : List FFrame) : Instr → Bool
  | @Instr.aload t _ p _ _ _ | @Instr.astore t p _ _ _ | @Instr.armw t _ _ p _ _ _ _ =>
      match a.eval FL p with
      | some addr => touches (volAllB FL a stk) addr.toNat (t.width / 8)
      | none => false
  | _ => false

/-- An atomic access that hits a volatile byte (`FAct.atomHit`), with
reserved bytes `R` and bytes `W` a store may not write: its event, as a
volatile access makes one (`FAct.vinstr`), the new temporaries and
memory, or `none` if it is undefined. An atomic load and store make
`vload`'s and `vstore`'s events; a read-modify-write reads the old word,
writes `ARmwOp.bits` of it and the operand, and makes one `volRMW`
event with both words (`IR.AtomVolInstrStep.rmw`). -/
def FAct.avinstr (FL : FlatLayout) (a : FAct) (R W : Nat → Bool) (m : FMem) : Instr → Option (C.Event × FTemps × FMem)
  | @Instr.aload t x p _ _ _ => do
      let addr ← a.eval FL p
      let bs ← loadBytes R m addr.toNat (t.width / 8)
      let v : BitVec t.width := ofBytes t.width bs
      pure (.vol false addr.toNat (.mk t.width v), a.temps.set x v, m)
  | @Instr.astore t p v _ _ => do
      let addr ← a.eval FL p
      let x ← a.eval FL v
      let m' ← storeBytes R W m addr.toNat (bytesOf x (t.width / 8))
      pure (.vol true addr.toNat (.mk t.width x), a.temps, m')
  | @Instr.armw t op x p v _ _ _ => do
      let addr ← a.eval FL p
      let y ← a.eval FL v
      let bs ← loadBytes R m addr.toNat (t.width / 8)
      let old : BitVec t.width := ofBytes t.width bs
      let m' ← storeBytes R W m addr.toNat (bytesOf (op.bits old y) (t.width / 8))
      pure (.volRMW addr.toNat (.mk t.width old) (.mk t.width (op.bits old y)), a.temps.set x old, m')
  | _ => none

/-- A superset of touched bytes is touched. -/
theorem touches_mono {R V : Nat → Bool} (h : ∀ x, V x = true → R x = true) {a n : Nat}
    (hv : touches V a n = true) : touches R a n = true := by
  simp only [touches, List.any_eq_true] at hv ⊢
  obtain ⟨i, hi, hx⟩ := hv
  exact ⟨i, hi, h _ hx⟩

/-- An atomic access that hits a volatile byte has no ordinary flat step:
`ordReserved` holds the volatile bytes, which its bytes touch
(`FAct.atomHit`). -/
theorem FAct.instr_none_of_atomHit {FL : FlatLayout} {a : FAct} {stk : List FFrame} {W : Nat → Bool} {m : FMem}
    {i : Instr} (h : a.atomHit FL stk i = true) : a.instr FL (instrReserved FL a stk i) W m i = none := by
  have hR : ∀ {x n : Nat}, touches (volAllB FL a stk) x n = true → touches (ordReserved FL a stk) x n = true :=
    touches_mono fun x hx => by simp [ordReserved, hx]
  cases i with
  | @aload t x p al o k | @astore t p v al o | @armw t op x p v al o k =>
    simp only [FAct.atomHit] at h
    rw [instrReserved_of_not_entry rfl]
    cases he : a.eval FL p with
    | none => simp [he] at h
    | some addr =>
      simp only [he] at h
      simp [FAct.instr, he, loadBytes, storeBytes, bytesOf, hR h]
  | _ => simp [FAct.atomHit] at h

/-! ### Fewer reserved bytes

A flat instruction that is defined under reserved bytes `R` is defined,
with the same result, under any fewer (`FAct.instr_mono`): `Mx`, whose
ordinary accesses refuse the static volatile bytes only
(`Mx.ordReserved`, `entryReserved`'s bytes), runs selection's tiles of
an instruction the flat machine runs under `instrReserved`. -/

section Mono
variable {R R' : Nat → Bool} (hR : ∀ x, R' x = true → R x = true)
include hR

theorem touches_false_mono {a n : Nat} (h : touches R a n = false) : touches R' a n = false := by
  cases h' : touches R' a n
  · rfl
  · rw [touches_mono hR h'] at h; cases h

theorem loadBytes_mono {m : FMem} {a n : Nat} {bs : List (BitVec 8)} (h : loadBytes R m a n = some bs) :
    loadBytes R' m a n = some bs := by
  unfold loadBytes at h ⊢
  cases ht : touches R a n
  · rw [ht] at h; rw [touches_false_mono hR ht]; exact h
  · rw [ht] at h; cases h

theorem storeBytes_mono {W : Nat → Bool} {m m' : FMem} {a : Nat} {bs : List (BitVec 8)}
    (h : storeBytes R W m a bs = some m') : storeBytes R' W m a bs = some m' := by
  unfold storeBytes at h ⊢
  cases ht : touches R a bs.length
  · rw [ht] at h; rw [touches_false_mono hR ht]; exact h
  · rw [ht] at h; simp at h

theorem copyPieces_mono {W : Nat → Bool} {d s : BitVec 64} {k : Nat} :
    ∀ {o q : Nat} {m m' : FMem}, copyPieces R W d s k o q m = some m' → copyPieces R' W d s k o q m = some m'
  | _, 0, _, _, h => h
  | o, q + 1, m, m', h => by
    simp only [copyPieces, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨bs, h1, m₁, h2, h3⟩ := h
    exact ⟨bs, loadBytes_mono hR h1, m₁, storeBytes_mono hR h2, copyPieces_mono h3⟩

theorem copyBytes_mono {W : Nat → Bool} {d s : BitVec 64} {n : Nat} {m m' : FMem}
    (h : copyBytes R W d s n m = some m') : copyBytes R' W d s n m = some m' := by
  simp only [copyBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨m₁, h1, h2⟩ := h
  exact ⟨m₁, copyPieces_mono hR h1, copyPieces_mono hR h2⟩

theorem zeroBytes_mono {W : Nat → Bool} {d : BitVec 64} :
    ∀ {pad : List Nat} {m m' : FMem}, zeroBytes R W d pad m = some m' → zeroBytes R' W d pad m = some m'
  | [], _, _, h => h
  | o :: os, m, m', h => by
    simp only [zeroBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m₁, h1, h2⟩ := h
    exact ⟨m₁, storeBytes_mono hR h1, zeroBytes_mono h2⟩

/-- **A defined flat instruction is defined under fewer reserved bytes**,
with the same result. -/
theorem FAct.instr_mono {FL : FlatLayout} {a : FAct} {W : Nat → Bool} {m : FMem} {i : Instr}
    {r : FTemps × FMem} (h : a.instr FL R W m i = some r) : a.instr FL R' W m i = some r := by
  cases i <;> simp only [FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨x₁, h₁, h⟩ := h
       first
        | exact ⟨x₁, h₁, h⟩
        | exact ⟨x₁, h₁, by
            first
              | (obtain ⟨x₂, h₂, h⟩ := h; exact ⟨x₂, loadBytes_mono hR h₂, h⟩)
              | (obtain ⟨x₂, h₂, h⟩ := h; exact ⟨x₂, h₂, by
                  first
                    | (obtain ⟨x₃, h₃, h⟩ := h; exact ⟨x₃, storeBytes_mono hR h₃, h⟩)
                    | (obtain ⟨x₃, h₃, h⟩ := h; exact ⟨x₃, loadBytes_mono hR h₃, by
                        obtain ⟨x₄, h₄, h⟩ := h; exact ⟨x₄, storeBytes_mono hR h₄, h⟩⟩)
                    | (obtain ⟨x₃, h₃, h⟩ := h; exact ⟨x₃, copyBytes_mono hR h₃, by
                        obtain ⟨x₄, h₄, h⟩ := h; exact ⟨x₄, zeroBytes_mono hR h₄, h⟩⟩)
                    | exact h⟩)
              | exact h⟩)
    | skip
  case vaStart =>
    obtain ⟨g, h1, r₀, h2, x, h3, h⟩ := h
    refine ⟨g, h1, r₀, h2, x, h3, ?_⟩
    split at h
    · rw [if_pos (by assumption)]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨m₁, h4, h5⟩ := h
      exact ⟨m₁, storeBytes_mono hR h4, h5⟩
    · cases h
  case vaArg =>
    obtain ⟨x, h3, h⟩ := h
    refine ⟨x, h3, ?_⟩
    split at h
    · rw [if_pos (by assumption)]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨hd, h4, bs, h5, m₁, h6, m₂, h7, h8⟩ := h
      exact ⟨hd, loadBytes_mono hR h4, bs, loadBytes_mono hR h5, m₁, storeBytes_mono hR h6, m₂,
        storeBytes_mono hR h7, h8⟩
    · cases h
  case vaCopy =>
    obtain ⟨x, h3, y, h4, h⟩ := h
    refine ⟨x, h3, y, h4, ?_⟩
    split at h
    · rw [if_pos (by assumption)]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨bs, h5, m₁, h6, h7⟩ := h
      exact ⟨bs, loadBytes_mono hR h5, m₁, storeBytes_mono hR h6, h7⟩
    · cases h
  case bfload =>
    obtain ⟨x, h3, h⟩ := h
    refine ⟨x, h3, ?_⟩
    split at h
    · rw [if_pos (by assumption)]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨bs, h5, h6⟩ := h
      exact ⟨bs, loadBytes_mono hR h5, h6⟩
    · cases h
  case bfstore =>
    obtain ⟨x, h3, y, h4, h⟩ := h
    refine ⟨x, h3, y, h4, ?_⟩
    split at h
    · rw [if_pos (by assumption)]
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨bs, h5, m₁, h6, h7⟩ := h
      exact ⟨bs, loadBytes_mono hR h5, m₁, storeBytes_mono hR h6, h7⟩
    · cases h

end Mono

/-! ### States and steps -/

inductive FState where
  /-- Activation `a` runs the rest `body` of a block, then its terminator. -/
  | run (a : FAct) (body : List Inst) (term : Term) (stk : List FFrame) (m : FMem)
  /-- The environment has control, with free-stack bound `sp` and live
  allocations `heap`. -/
  | wait (stk : List FFrame) (m : FMem) (sp : Nat) (heap : Heap)
  /-- Stack exhaustion, witnessed at the guard. -/
  | fault
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract. -/
  | envWrong
  /-- The process has terminated. -/
  | halted
  /-- The program has trapped (`Term.trap`). -/
  | trapped

/-- The highest stack pointer the environment may call in with: below a
pending external call's pad (the spike's `envTop`), otherwise `sp`. -/
def envTop : List FFrame → Nat → Nat
  | .pending .. :: _, sp => frameBase sp
  | _, sp => sp

/-- The stack pointers the environment may call in with: 16-byte
aligned, above the guard with room for what the call leaves on the
stack (the profile's `envSlot`: x86-64's return address, 8 bytes), at or
below `envTop`. -/
def EnvSP (FL : FlatLayout) (stk : List FFrame) (sp sp' : Nat) : Prop :=
  sp' % 16 = 0 ∧ FL.stackLo + FL.prof.envSlot ≤ sp' ∧ sp' ≤ envTop stk sp

/-- **The snapshot at a return to the environment** (`C.Event.retOut`):
`s` holds the memory `m` the environment resumes with at every byte that
is neither the environment's (`EnvFree`: the free stack `[FL.stackLo,
sp)` and the pending calls' argument windows, outside its live
allocations `h`) nor a reserved byte of the suspended frames `stk`
outside the stack buffers the environment announced in an argument
window; an unreserved byte at `sp` outside every argument window must
agree. The environment's
bytes and those reserved bytes are unconstrained: the target's bytes
there need not be the flat memory's (`Mx.SnapAt`). -/
def SnapAt (FL : FlatLayout) (stk : List FFrame) (sp : Nat) (h : Heap) (m : FMem) (s : C.Snapshot) : Prop :=
  ∀ x, (stackReserved stk x && !(inHeap h x && inWindows FL.top (pendSps stk) x)) = false →
    ¬ EnvFree FL.stackLo FL.top sp (pendSps stk) h x → s x = m x

/-- The stack is not inside an internal call (where the environment
cannot have control). -/
def NotInternal (stk : List FFrame) : Prop := ∀ a dst rest term stk', stk ≠ .internal a dst rest term :: stk'

section Semantics

variable (gs : List Unit) (FL : FlatLayout)

/-- The environment's operations at a wait state (call stack `stk`, stack
pointer `sp`, live allocations `h`): its unlisted changes to the free
stack and its private bytes, its operations, and its unlisted changes
again, private as the operations left its allocations (`heapAfter h ops`;
as `Target.Open.EnvMem`). -/
def EnvResp (stk : List FFrame) (sp : Nat) (m : FMem) (h : Heap) (ops : List C.EnvOp) (m' : FMem) : Prop :=
  ∃ m₁ m₂, Scribble (FL.Private (symsOf gs) h) (EnvFree FL.stackLo FL.top sp (pendSps stk) h) m m₁ ∧
    EnvOps (fun x => envReserved FL stk x = true) (Owned gs FL) (fun x => readOnlyB gs FL x = true) m₁ ops m₂ ∧
    Scribble (FL.Private (symsOf gs) (heapAfter h ops)) (EnvFree FL.stackLo FL.top sp (pendSps stk) (heapAfter h ops))
      m₂ m'

def EnvRespBad (stk : List FFrame) (sp : Nat) (m : FMem) (h : Heap) (ops : List C.EnvOp) : Prop :=
  ∃ m₁, Scribble (FL.Private (symsOf gs) h) (EnvFree FL.stackLo FL.top sp (pendSps stk) h) m m₁ ∧
    EnvBadOps (fun x => envReserved FL stk x = true) (Owned gs FL) (fun x => readOnlyB gs FL x = true) m₁ ops

/-! ### The variadic entry (varargs-defs 1a-ii) -/

/-- The layout of a variadic entry's trailing arguments, after the
register save area's bytes up to `gp` and `fp` and the `o` stack bytes
the named parameters take: each argument's place and bytes, as
`C.vaLayout` lays them out, with the class of the argument's IR type
(`IR.vaClassOfSty`: SSE for a floating type, one INTEGER eightbyte
otherwise) and its `width / 8` little-endian bytes; and the overflow
area's size. (`IR.SigFits` relates the call's trailing C types to these
IR types, `IR.VaTysFit`.) -/
def fvaLayout : Nat → Nat → Nat → List FVal → List (C.VaPlace × List (BitVec 8)) × Nat
  | _, _, o, [] => ([], o)
  | gp, fp, o, v :: vs =>
    let (pl, gp', fp', o') := C.vaNext gp fp o (vaClassOfSty v.1)
    let (r, n) := fvaLayout gp' fp' o' vs
    ((pl, bytesOf v.2 (v.1.width / 8)) :: r, n)

/-- The size of the overflow area of an entry of a function with
variadic offsets `va` and trailing arguments `vs`: the layout's, at least
one byte, as the block semantics allocates it (`IR.vaAlloc`); 0 for a
function that is not variadic. -/
def fvaSize : Option (Nat × Nat × Nat) → List FVal → Nat
  | some (gp, fp, o), vs => max (fvaLayout gp fp o vs).2 1
  | none, _ => 0

/-- A slot's bytes `bs` at its place `pl`, in the register save area's
bytes `rb` or the overflow area's `ob`. -/
def FVaSlotIn (rb ob : List (BitVec 8)) : C.VaPlace → List (BitVec 8) → Prop
  | .reg off, bs => ∀ i (h : i < bs.length), rb[off + i]? = some bs[i]
  | .ovf off, bs => ∀ i (h : i < bs.length), ob[off + i]? = some bs[i]

/-- **The flat variadic entry** of a function with variadic offsets `va`
and frame layout `fl`, entered with frame base `B` and trailing
arguments `vs`, before its named parameters are bound (`FCallStep.internal`
passes its memory to `bindParams`): nothing for a
function that is not variadic; for a variadic one, the register save
area's `C.vaRegSaveSize` bytes at `B - r` (`fl.vaOff = some r`) and the
overflow area's `fvaSize` bytes at `B`, the caller's aligned stack
pointer (the bottom of its outgoing area), are written: the arguments'
bytes where `fvaLayout` places them, anything elsewhere (as the block
semantics leaves those bytes indeterminate). -/
inductive FVaEntry (fl : FrameLayout) (B : Nat) : Option (Nat × Nat × Nat) → List FVal → FMem → FMem → Prop
  | plain {vs m} : FVaEntry fl B none vs m m
  | va {gp fp o vs m r rb ob m₁ m₂} : fl.vaOff = some r → rb.length = C.vaRegSaveSize →
      ob.length = fvaSize (some (gp, fp, o)) vs →
      (∀ x ∈ (fvaLayout gp fp o vs).1, FVaSlotIn rb ob x.1 x.2) →
      writeBytes m (B - r) rb = some m₁ → writeBytes m₁ B ob = some m₂ →
      FVaEntry fl B (some (gp, fp, o)) vs m m₂

/-- The psABI class of an ABI value as a trailing argument of a variadic
call (as `IR.vaClassOfSty` of its type): SSE for a value of class SSE,
one INTEGER eightbyte otherwise (the machine's arguments are of the
first two shapes, `Backend.X64.Mx.abiArgs`). -/
def abiVaClass : C.AbiVal → C.VaClass
  | .sse .. => .sse
  | _ => .int 1

/-- The bytes of an ABI value as a trailing argument: its width's
`w / 8` little-endian bytes (none for the shapes no machine argument
has). -/
def abiVaBytes : C.AbiVal → List (BitVec 8)
  | .mk w v => bytesOf v (w / 8)
  | .sse w v => bytesOf v (w / 8)
  | _ => []

/-- `fvaLayout` over ABI values (the machine semantics' variadic entry,
`Backend.X64.Mx`): the same places and bytes as the flat values'
(`avaLayout_abi`). -/
def avaLayout : Nat → Nat → Nat → List C.AbiVal → List (C.VaPlace × List (BitVec 8)) × Nat
  | _, _, o, [] => ([], o)
  | gp, fp, o, v :: vs =>
    let (pl, gp', fp', o') := C.vaNext gp fp o (abiVaClass v)
    let (r, n) := avaLayout gp' fp' o' vs
    ((pl, abiVaBytes v) :: r, n)

/-- `fvaSize` over ABI values. -/
def avaSize : Option (Nat × Nat × Nat) → List C.AbiVal → Nat
  | some (gp, fp, o), vs => max (avaLayout gp fp o vs).2 1
  | none, _ => 0

theorem avaLayout_abi (gp fp o : Nat) (vs : List FVal) :
    avaLayout gp fp o (vs.map FVal.abi) = fvaLayout gp fp o vs := by
  induction vs generalizing gp fp o with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨t, x⟩ := v
    have hc : abiVaClass (FVal.abi ⟨t, x⟩) = vaClassOfSty t ∧
        abiVaBytes (FVal.abi ⟨t, x⟩) = bytesOf x (t.width / 8) := by
      cases t <;> exact ⟨rfl, rfl⟩
    simp only [List.map_cons, avaLayout, fvaLayout, hc.1, hc.2, ih]

theorem avaSize_abi (va : Option (Nat × Nat × Nat)) (vs : List FVal) :
    avaSize va (vs.map FVal.abi) = fvaSize va vs := by
  rcases va with _ | ⟨gp, fp, o⟩
  · rfl
  · simp only [avaSize, fvaSize, avaLayout_abi]

/-- `FVaEntry` over ABI values (the machine semantics' variadic entry):
`FVaEntry` of the flat values whose ABI values they are
(`aVaEntry_abi`). -/
inductive AVaEntry (fl : FrameLayout) (B : Nat) : Option (Nat × Nat × Nat) → List C.AbiVal → FMem → FMem → Prop
  | plain {vs m} : AVaEntry fl B none vs m m
  | va {gp fp o vs m r rb ob m₁ m₂} : fl.vaOff = some r → rb.length = C.vaRegSaveSize →
      ob.length = avaSize (some (gp, fp, o)) vs →
      (∀ x ∈ (avaLayout gp fp o vs).1, FVaSlotIn rb ob x.1 x.2) →
      writeBytes m (B - r) rb = some m₁ → writeBytes m₁ B ob = some m₂ →
      AVaEntry fl B (some (gp, fp, o)) vs m m₂

theorem aVaEntry_abi {fl : FrameLayout} {B : Nat} {va : Option (Nat × Nat × Nat)} {vs : List FVal} {m m' : FMem} :
    AVaEntry fl B va (vs.map FVal.abi) m m' ↔ FVaEntry fl B va vs m m' := by
  constructor
  · intro h
    cases h with
    | plain => exact .plain
    | va h1 h2 h3 h4 h5 h6 =>
      rw [avaSize_abi] at h3; rw [avaLayout_abi] at h4
      exact .va h1 h2 h3 h4 h5 h6
  · intro h
    cases h with
    | plain => exact .plain
    | va h1 h2 h3 h4 h5 h6 =>
      rw [← avaSize_abi] at h3; rw [← avaLayout_abi] at h4
      exact .va h1 h2 h3 h4 h5 h6

/-- A call instruction whose operands are evaluated: into a function the
units define (its frame below the aligned stack pointer), a fault if
that frame would reach the guard, or an external call (whose signature
agrees with every declaration of the callee, `Lc.ExtSigOK`: equal, or,
for a variadic declaration, it starts with the declaration's parameters
and has its result, as in the block semantics). -/
inductive FCallStep : FAct → Option ATemp → Callee → Sig → List AExpr → List Inst → Term → List FFrame → FMem →
    Option C.Event → FState → Prop
  /-- Into a function of the units whose signature fits the call's
  (`IR.SigFits`: equal, or for a variadic function, the call's starts
  with its parameters and fits the trailing types): for a variadic
  callee the variadic entry (`FVaEntry`), whose overflow area must fit
  in the caller's argument window, then the named parameters bound in
  the callee's frame (`IR.namedArgs`), of the arguments after the temp
  entry parameter's (`Func.slotArgs`; the first argument initialises
  that temporary, `FTemps.start`), in the machine's order (the
  caller's arguments and the callee's register spills, then its
  parameter stores); the caller records the area's size
  (`FAct.vaOut`). -/
  | internal {a dst f sig args rest term stk m s u fn fl vs m' m'' blk} :
      resolveCallee gs FL a f = some s → findDef gs s = some (u, fn) → SigFits fn.va fn.sig sig →
      a.evalList FL args = some vs → FL.frame (symOfRef u fn.name) = some fl →
      FL.stackLo + fl.size ≤ frameBase a.sp → fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) ≤ argWindow →
      FVaEntry fl (frameBase a.sp) fn.va ((fn.slotArgs vs).drop fn.params.length) m m' →
      bindParams (slotAddrAt fl (frameBase a.sp)) m' fn.params (namedArgs fn.va fn.params.length (fn.slotArgs vs)) = some m'' →
      fn.blocks.lookup fn.entry = some blk →
      FCallStep a dst f sig args rest term stk m none
        (.run ⟨u, fn, fl, frameBase a.sp, a.sp, FTemps.start fn.resParam vs, a.heap, frameBase a.sp - fl.size, [], 0⟩ blk.body blk.term
          (.internal { a with vaOut := fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) } dst rest term :: stk) m'')
  /-- The callee's frame would reach the guard, or a variadic callee's
  overflow area would not fit in the caller's argument window (an
  outgoing-area limit: the emitted code never makes such a call,
  `Emit.callArgsOk`). -/
  | fault {a dst f sig args rest term stk m s u fn fl vs} :
      resolveCallee gs FL a f = some s → findDef gs s = some (u, fn) → SigFits fn.va fn.sig sig →
      a.evalList FL args = some vs → FL.frame (symOfRef u fn.name) = some fl →
      frameBase a.sp < FL.stackLo + fl.size ∨ argWindow < fvaSize fn.va ((fn.slotArgs vs).drop fn.params.length) →
      FCallStep a dst f sig args rest term stk m none .fault
  | external {a dst f sig args rest term stk m s vs} :
      resolveCallee gs FL a f = some s → findDef gs s = none → s.unit = none →
      Lc.ExtSigOK (gs.map (·.decls)) s.name sig → a.evalList FL args = some vs →
      FCallStep a dst f sig args rest term stk m (some (.extCall s.name (vs.map FVal.abi) (min (a.sp + argWindow) FL.top)))
        (.wait (.pending a dst sig.ret s.name rest term :: stk) m a.sp a.heap)

/-- The shape rule for a call in (as `Cfg.CallInShape`): where no
function the environment may call is (none, or a variadic one, as
`Cfg.CallInTarget`), any arguments; at a function, its parameters'
shapes. -/
def FCallInShape (fa : Nat) (args : List C.AbiVal) : Prop :=
  findByAddr gs FL fa = none ∨ (∃ u fn, findByAddr gs FL fa = some (u, fn) ∧ fn.va.isSome) ∨
    ∃ u fn, findByAddr gs FL fa = some (u, fn) ∧ fn.va = none ∧ ArgsFit fn.paramTys args

/-- The environment breaks its contract: a return to a pending external
call, or a call in outside an internal call, whose first impermissible
operation touches reserved bytes or allocates over the units' memory, or
whose values do not have the types' widths, or operations during a
pending external call (`envStep`) whose first impermissible operation
does; or a call in at an address where the units define no function or a variadic one (which `Cfg.CallInTarget`
refuses), after permitted operations (operations that are
neither permitted nor impermissible, such as a read that disagrees with
memory, make the response impossible, as in the block semantics); or an `exit` or `abort` whose operations are
impermissible. A response without the shapes of the pending call's
result is none (`RetFits`), and so is a call in without the shapes of
the parameters of a function it can enter (`FCallInShape`); at no
function or a variadic one, a call in of any shape is a violation. -/
def EnvWrong (stk : List FFrame) (m : FMem) (sp : Nat) (h : Heap) : C.Event → Prop
  | .extRet r ops => ∃ a dst ret f rest term stk', stk = .pending a dst ret f rest term :: stk' ∧ RetFits ret r ∧
      (EnvRespBad gs FL stk sp m h ops ∨ (∃ m', EnvResp gs FL stk sp m h ops m' ∧ ofAbiRet ret r = none))
  | .callIn fa args ops _ _ => NotInternal stk ∧ FCallInShape gs FL fa args ∧
      (EnvRespBad gs FL stk sp m h ops ∨ (∃ m', EnvResp gs FL stk sp m h ops m' ∧ findByAddr gs FL fa = none) ∨
        (∃ u fn m', findByAddr gs FL fa = some (u, fn) ∧ EnvResp gs FL stk sp m h ops m' ∧ fn.va.isSome) ∨
        ∃ u fn m', findByAddr gs FL fa = some (u, fn) ∧ EnvResp gs FL stk sp m h ops m' ∧
          ofAbiList fn.paramTys args = none)
  | .exit _ ops | .abort ops => EnvRespBad gs FL stk sp m h ops
  | .envStep ops => ∃ a dst ret f rest term stk', stk = .pending a dst ret f rest term :: stk' ∧
      EnvRespBad gs FL stk sp m h ops
  | _ => False

inductive FStep : FState → Option C.Event → FState → Prop
  /-- `alloc`, and `free` of static slots only, change no byte. -/
  | alloc {a ss body term stk m} : FStep (.run a (.alloc ss :: body) term stk m) none (.run a body term stk m)
  | free {a ss body term stk m} : a.dynOf ss = [] →
      FStep (.run a (.free ss :: body) term stk m) none (.run a body term stk m)
  /-- The release of dynamic slots (with any static ones): their live
  instances must be the newest dynamic blocks `seg`, in `ss`'s order
  (`Cfg.DynOk`'s top segment; otherwise there is no step); the stack
  pointer becomes the oldest one's mark, and the reclaimed bytes `[sp,
  mark)` may hold anything afterwards, their mapping unchanged
  (`FrameMem`, as at a return). -/
  | freeDyn {a ss body term stk m seg rest e m'} : a.dyn = seg ++ rest →
      seg.map (·.slot) = (a.dynOf ss).map some → seg.getLast? = some e → FrameMem a.sp e.mark m m' →
      FStep (.run a (.free ss :: body) term stk m) none (.run { a with sp := e.mark, dyn := rest } body term stk m')
  /-- A new instance of the declared dynamic slot `s` of the size `n`
  evaluates to (`vlaBytes`), below the stack pointer: with `N` the size
  rounded up to 16 and `O` the frame's outgoing area, the block is
  `[sp - N, sp - N + vlaBytes)`, and the stack pointer becomes `sp - N -
  O`, the old one its mark (docs/design/VLA.md section 4.4). The
  dimensions `dims` are not read: they give the block semantics' block
  its declared type (ruling Q-D), and flat memory has none. -/
  | dynAlloc {a s n dims body term stk m v} : a.isDynSlot s = true → a.eval FL n = some v →
      16 + C.vlaBytes v.toNat ≤ C.Mem.addrBound → FL.stackLo + dynRound (C.vlaBytes v.toNat) + a.fl.outArea ≤ a.sp →
      FStep (.run a (.dynAlloc s n dims :: body) term stk m) none
        (.run { a with sp := a.sp - dynRound (C.vlaBytes v.toNat) - a.fl.outArea,
                       dyn := ⟨some s, a.sp - dynRound (C.vlaBytes v.toNat), C.vlaBytes v.toNat, a.sp⟩ :: a.dyn }
          body term stk m)
  /-- `x := __builtin_alloca(n)`: a block as for `dynAlloc`, its base in
  `x`; no `free` names it (it ends at the return). -/
  | alloca {a x n body term stk m v} : a.eval FL n = some v →
      16 + C.vlaBytes v.toNat ≤ C.Mem.addrBound → FL.stackLo + dynRound (C.vlaBytes v.toNat) + a.fl.outArea ≤ a.sp →
      FStep (.run a (.alloca x n :: body) term stk m) none
        (.run { a with temps := a.temps.set x (BitVec.ofNat 64 (a.sp - dynRound (C.vlaBytes v.toNat))),
                       sp := a.sp - dynRound (C.vlaBytes v.toNat) - a.fl.outArea,
                       dyn := ⟨none, a.sp - dynRound (C.vlaBytes v.toNat), C.vlaBytes v.toNat, a.sp⟩ :: a.dyn }
          body term stk m)
  /-- A dynamic allocation (of a declared dynamic slot) in the size
  domain that the stack cannot hold: the stack fault, as for a call's
  frame. -/
  | dynFault {a i body term stk m v} : a.dynSize FL i = some (some v) →
      16 + C.vlaBytes v.toNat ≤ C.Mem.addrBound → a.sp < FL.stackLo + dynRound (C.vlaBytes v.toNat) + a.fl.outArea →
      FStep (.run a (i :: body) term stk m) none .fault
  /-- A dynamic allocation (of a declared dynamic slot) whose size fails
  to evaluate (`Expr.feval`, as unsigned `1 / 0`, C17 6.5.5p5), or
  outside the size domain, `16 + vlaBytes n ≤ addrBound`, where no block
  can be placed (the source's `dynAllocUB`, `allocaUB`): undefined. -/
  | dynWrong {a i body term stk m} :
      (a.dynSize FL i = some none ∨ ∃ v, a.dynSize FL i = some (some v) ∧ C.Mem.addrBound < 16 + C.vlaBytes v.toNat) →
      FStep (.run a (i :: body) term stk m) none .wrong
  | instr {a i body term stk m temps m'} :
      a.instr FL (instrReserved FL a stk i) (fun x => !writableB gs FL a.heap x) m i = some (temps, m') →
      FStep (.run a (.op i :: body) term stk m) none (.run { a with temps } body term stk m')
  /-- An instruction the flat machine does not run: an undefined one (an
  undefined integer operation, an access to reserved, volatile
  (`ordReserved`) or unmapped bytes, a store to a byte not known to be
  writable, `writableB`; `instrReserved`). Not an atomic access that hits a volatile byte
  (`FAct.atomHit`), which `atomVol` runs. -/
  | instrWrong {a i body term stk m} : (∀ dst f sig args, i ≠ .call dst f sig args) → isVol i = false →
      a.atomHit FL stk i = false →
      a.instr FL (instrReserved FL a stk i) (fun x => !writableB gs FL a.heap x) m i = none →
      FStep (.run a (.op i :: body) term stk m) none .wrong
  /-- An atomic access that hits a volatile byte (`FAct.atomHit`,
  `FAct.avinstr`), with its event, checked against `accReserved` as a
  volatile access is (docs/design/ATOMICS.md, A5-1c-iii). -/
  | atomVol {a i body term stk m ev temps m'} : a.atomHit FL stk i = true →
      a.avinstr FL (accReserved FL a stk) (fun x => !writableB gs FL a.heap x) m i = some (ev, temps, m') →
      FStep (.run a (.op i :: body) term stk m) (some ev) (.run { a with temps } body term stk m')
  /-- An undefined atomic access that hits a volatile byte (as `volWrong`). -/
  | atomVolWrong {a i body term stk m} : a.atomHit FL stk i = true →
      a.avinstr FL (accReserved FL a stk) (fun x => !writableB gs FL a.heap x) m i = none →
      FStep (.run a (.op i :: body) term stk m) none .wrong
  /-- A volatile access (`FAct.vinstr`), with its event. -/
  | vol {a i body term stk m ev temps m'} : isVol i = true →
      a.vinstr FL (accReserved FL a stk) (fun x => !writableB gs FL a.heap x) m i = some (ev, temps, m') →
      FStep (.run a (.op i :: body) term stk m) (some ev) (.run { a with temps } body term stk m')
  /-- An undefined volatile access (as `instrWrong`). -/
  | volWrong {a i body term stk m} : isVol i = true →
      a.vinstr FL (accReserved FL a stk) (fun x => !writableB gs FL a.heap x) m i = none →
      FStep (.run a (.op i :: body) term stk m) none .wrong
  | call {a dst f sig args body term stk m l s} : FCallStep gs FL a dst f sig args body term stk m l s →
      FStep (.run a (.op (.call dst f sig args) :: body) term stk m) l s
  /-- A call that cannot be made. -/
  | callWrong {a dst f sig args body term stk m} :
      (¬ ∃ l s, FCallStep gs FL a dst f sig args body term stk m l s) →
      FStep (.run a (.op (.call dst f sig args) :: body) term stk m) none .wrong
  | jump {a e stk m a' blk} : a.edge FL e = some (a', blk) →
      FStep (.run a [] (.jump e) stk m) none (.run a' blk.body blk.term stk m)
  | branch {a w s c t f stk m v a' blk} : a.eval FL c = some v →
      a.edge FL (if v ≠ 0 then t else f) = some (a', blk) →
      FStep (.run a [] (@Term.branch w s c t f) stk m) none (.run a' blk.body blk.term stk m)
  | jumpWrong {a e stk m} : a.edge FL e = none → FStep (.run a [] (.jump e) stk m) none .wrong
  | branchWrong {a w s c t f stk m} :
      (a.eval FL c = none ∨ ∃ v, a.eval FL c = some v ∧ a.edge FL (if v ≠ 0 then t else f) = none) →
      FStep (.run a [] (@Term.branch w s c t f) stk m) none .wrong
  /-- Returning into a caller of the units; the frame may hold anything
  afterwards. -/
  | retInternal {a v r stk m m' c dst rest term temps first} :
      (v.map fun e => (a.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> r →
      (r.map (·.1)) = a.fn.sig.ret → FrameMem a.sp a.base m m' → setDst c.temps dst r = some temps →
      FStep (.run a [] (.ret v first) (.internal c dst rest term :: stk) m) none
        (.run { c with temps, heap := a.heap, vaOut := 0 } rest term stk m')
  /-- Returning to the environment, which resumes with the free-stack
  bound it had when it called in (`callerSp`); the event carries the
  memory at the return (`SnapAt`). -/
  | retOut {a v r stk m m' s first} : NotInternal stk →
      (v.map fun e => (a.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> r →
      (r.map (·.1)) = a.fn.sig.ret → FrameMem a.sp a.base m m' → SnapAt FL stk a.callerSp a.heap m' s →
      FStep (.run a [] (.ret v first) stk m) (some (.retOut (r.map FVal.abi) s)) (.wait stk m' a.callerSp a.heap)
  /-- A `ret none` of a non-`void` function (it reached the end of its
  body, or ran `return;`) returns bits of the function's type that mean
  nothing, any of them: the source returns `.void`, which only a use by
  the caller makes undefined (C11 6.9.1p12 for reaching the end; a bare
  `return;` there violates the constraint of 6.8.6.4p1;
  `Cfg.ToAbiRet.missing`). Into
  a caller of the units ... -/
  | retInternalMissing {a t x stk m m' c dst rest term temps first} : a.fn.sig.ret = some t →
      FrameMem a.sp a.base m m' → setDst c.temps dst (some ⟨t, x⟩) = some temps →
      FStep (.run a [] (.ret none first) (.internal c dst rest term :: stk) m) none
        (.run { c with temps, heap := a.heap, vaOut := 0 } rest term stk m')
  /-- ... and to the environment. -/
  | retOutMissing {a t x stk m m' s first} : NotInternal stk → a.fn.sig.ret = some t → FrameMem a.sp a.base m m' →
      SnapAt FL stk a.callerSp a.heap m' s →
      FStep (.run a [] (.ret none first) stk m) (some (.retOut (some (FVal.abi ⟨t, x⟩)) s)) (.wait stk m' a.callerSp a.heap)
  /-- A return whose value is undefined or not of the function's type. -/
  | retWrong {a v stk m first} :
      (¬ ∃ r, (v.map fun e => (a.eval FL e.2).map fun x => (⟨e.1, x⟩ : FVal)) = some <$> r ∧
        (r.map (·.1)) = a.fn.sig.ret ∧ ∀ c dst rest term stk', stk = .internal c dst rest term :: stk' →
          (setDst c.temps dst r).isSome) →
      (¬ ∃ t x, v = none ∧ a.fn.sig.ret = some t ∧ ∀ c dst rest term stk', stk = .internal c dst rest term :: stk' →
          (setDst c.temps dst (some ⟨t, x⟩)).isSome) →
      FStep (.run a [] (.ret v first) stk m) none .wrong
  /-- A trap (`Cfg.Step.trap`). -/
  | trap {a stk m} : FStep (.run a [] .trap stk m) none .trapped
  -- The environment.
  /-- The innermost external call returns. The environment's stack
  buffers below the stack its chain holds (`chainBase`) are forgotten
  (`heapDrop`): the chain's frames grow there. In the block semantics
  none is live: one below the call out's witness is the environment's
  violation (`C.RetBreach`), and none lies above it, in the stack the
  chain holds (it lies in the environment's area, `C.EnvSpec.area`,
  where the environment may not allocate). -/
  | extRet {a dst ret f rest term stk m sp h r ops m' res temps} :
      EnvResp gs FL (.pending a dst ret f rest term :: stk) sp m h ops m' → ofAbiRet ret r = some res →
      setDst a.temps dst res = some temps →
      FStep (.wait (.pending a dst ret f rest term :: stk) m sp h) (some (.extRet r ops))
        (.run { a with temps, heap := heapDrop FL.stackLo (chainBase a stk) (heapAfter h ops) } rest term stk m')
  /-- The environment calls a function of the units, with a stack pointer
  `sp'` of its choice; returning gives control back with the free-stack
  bound `sp`. The environment's stack buffers below `sp'` are forgotten
  (`heapDrop`; in the block semantics a live one is the environment's
  violation, `C.Mem.EnvMeets`). -/
  | callIn {stk m sp h sp' f args ops u fn m₁ vs fl m' blk} : NotInternal stk →
      findByAddr gs FL f = some (u, fn) → fn.va = none → EnvResp gs FL stk sp m h ops m₁ →
      ofAbiList fn.paramTys args = some vs → EnvSP FL stk sp sp' →
      FL.frame (symOfRef u fn.name) = some fl → FL.stackLo + fl.size ≤ sp' →
      bindParams (slotAddrAt fl sp') m₁ fn.params (fn.slotArgs vs) = some m' → fn.blocks.lookup fn.entry = some blk →
      FStep (.wait stk m sp h) (some (.callIn f args ops FL.stackLo sp'))
        (.run ⟨u, fn, fl, sp', sp, FTemps.start fn.resParam vs, heapDrop FL.stackLo sp' (heapAfter h ops), sp' - fl.size, [], 0⟩ blk.body blk.term stk m')
  /-- The environment calls in with too little stack for the callee's frame. -/
  | callInFault {stk m sp h sp' f args ops u fn m₁ vs fl} : NotInternal stk →
      findByAddr gs FL f = some (u, fn) → fn.va = none → EnvResp gs FL stk sp m h ops m₁ →
      ofAbiList fn.paramTys args = some vs → EnvSP FL stk sp sp' →
      FL.frame (symOfRef u fn.name) = some fl → sp' < FL.stackLo + fl.size →
      FStep (.wait stk m sp h) (some (.callIn f args ops FL.stackLo sp')) .fault
  /-- The environment terminates the process, after its operations. -/
  | exit {stk m sp h s ops m'} : EnvResp gs FL stk sp m h ops m' →
      FStep (.wait stk m sp h) (some (.exit s ops)) .halted
  | abort {stk m sp h ops m'} : EnvResp gs FL stk sp m h ops m' →
      FStep (.wait stk m sp h) (some (.abort ops)) .halted
  /-- During an external call, the environment may compute silently
  (for ever, as `Cfg.Step.envIdle`: no contract is checked on either
  side, a forbidden divergence is a silent divergence). -/
  | envIdle {a dst ret f rest term stk m sp h} :
      FStep (.wait (.pending a dst ret f rest term :: stk) m sp h) none
        (.wait (.pending a dst ret f rest term :: stk) m sp h)
  /-- During an external call, the environment makes operations and keeps
  control; the call stays pending (`Cfg.Step.envStep`). -/
  | envStep {a dst ret f rest term stk m sp h ops m'} :
      EnvResp gs FL (.pending a dst ret f rest term :: stk) sp m h ops m' →
      FStep (.wait (.pending a dst ret f rest term :: stk) m sp h) (some (.envStep ops))
        (.wait (.pending a dst ret f rest term :: stk) m' sp (heapAfter h ops))
  | envWrong {stk m sp h e} : EnvWrong gs FL stk m sp h e → FStep (.wait stk m sp h) (some e) .envWrong

end Semantics

theorem shapeOf_ofAbi {t : Sty} {a : C.AbiVal} {x : BitVec t.width} (h : ofAbi t a = some x) :
    shapeOf t = a.shape := by
  cases t <;> cases a <;> simp only [ofAbi, reduceCtorEq] at h <;> split at h <;>
    simp_all [shapeOf, C.AbiVal.shape, Sty.width]

/-- A result read is of the result's shape. -/
theorem retFits_of_ofAbiRet {ret : Option Sty} {r : Option C.AbiVal} {res : Option FVal}
    (h : ofAbiRet ret r = some res) : RetFits ret r := by
  cases ret <;> cases r <;> simp only [ofAbiRet, reduceCtorEq, Option.map_eq_some_iff] at h
  · trivial
  · rename_i t a
    obtain ⟨x, hx, -⟩ := h
    have := shapeOf_ofAbi hx
    cases a <;> first | exact this | (simp [ofAbi] at hx)

/-- Arguments read are of the parameters' shapes. -/
theorem argsFit_of_ofAbiList : ∀ {ts : List Sty} {args : List C.AbiVal} {vs : List FVal},
    ofAbiList ts args = some vs → ArgsFit ts args
  | [], [], _, _ => rfl
  | t :: ts, a :: as, vs, h => by
    simp only [ofAbiList, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, vs', hvs, -⟩ := h
    simp only [ArgsFit, List.map_cons, List.cons.injEq]
    exact ⟨shapeOf_ofAbi hx, argsFit_of_ofAbiList hvs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [ofAbiList] at h

/-- The flat semantics of the units `gs` under the layout `FL`. -/
def flatLTS (gs : List Unit) (FL : FlatLayout) : LTS FState C.Event where
  step := FStep gs FL
  final := fun | .wait [] _ _ _ => True | .halted => True | _ => False
  ub := fun | .wrong => True | _ => False
  envBad := fun | .envWrong => True | _ => False
  fault := fun | .fault => True | _ => False
  trap := fun | .trapped => True | _ => False

/-- The initial flat state: the loaded image `f₀`, the environment in
control with the stack pointer at the top of the stack, no live
allocation of the environment. -/
def flatInit (FL : FlatLayout) (f₀ : FMem) : FState := .wait [] f₀ FL.top []

end VerifiedCC.IR.Cfg
