/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine
import VerifiedCCSpec.C.Env

/-!
# The machine events of the open target semantics (decision 50)

The machine events the open process (`Open.lts`) is labelled with
(docs/design/ABI-MATCH.md, sections 2 and 3): facts about the machine
alone, which no source signature and no table the compiler emits
decides. The statements relate them to the C semantics' events through
the boundary relation (`Abi.EvMatch`, `Sem.RefinesBy`).

* A transfer of control from our code to an address outside it
  (`callOut`), and one from the environment into our code (`callIn`),
  carry the address and the whole machine data at the transfer: every
  register, the direction flag, and the data memory. The memory holds the
  stack arguments and the `va_list` a call may pass.
* A return (`extRet`, `retOut`) carries the machine data at the return:
  of it, `Abi.AbiMatch` reads the result registers (`%rax`, then `%rdx`,
  or `%xmm0`), and for `retOut` also the data memory, which the source
  event's snapshot must be (#36's snapshot part).
* Every data access of an instruction of our code (`mem`): its address,
  its width and, when they are determined, the bytes it read or wrote,
  taken when that access was made (an instruction may make several, as
  `rep movsb` does; `liftAccesses`), and whether the instruction is an
  `xchg`.
* The environment's operations (`envStep`, `exit`, `abort`, and those of
  `extRet` and `callIn`) are the C semantics' `EnvOp`s, as before.

`Abi.EvMatch` (`Target/X64/Abi.lean`) relates them to blocks of the C
semantics' events: `Abi.AccsMatch` for a memory event, `Abi.AbiMatch` for
every other.
-/

namespace VerifiedCC.Target.Abi

open VerifiedCC.C (EnvOp)
open VerifiedCC.Target (DataAccess)

/-- One data access of an instruction: its first address, its width in
bytes, and the bytes it read or wrote, in address order, as they were
when this access was made, when they are determined (`liftAccesses`).
Each byte is decided on its own, and the access's bytes are `none` if
any of its bytes is: a byte a write stores is determined only when the
step ends in a successor state and writes that byte exactly once (every
write to a byte written twice is `none`); a byte a read sees is looked
up in the memory before the step if no earlier access of the step wrote
it, and otherwise determined only as that write's byte is; a failed
lookup in the memory selected (an unmapped byte) leaves it
undetermined. The width is kept apart from the bytes, so that whether
the access touches a range (`Abi.Touches`) never depends on them. -/
inductive Access where
  | read (addr width : Nat) (bytes : Option (List (BitVec 8)))
  | write (addr width : Nat) (bytes : Option (List (BitVec 8)))
  deriving DecidableEq, Repr

/-- Whether an access writes. -/
def Access.isWrite : Access → Bool
  | .read .. => false
  | .write .. => true

/-- The first address of an access. -/
def Access.addr : Access → Nat
  | .read a _ _ | .write a _ _ => a

/-- The width of an access, in bytes. -/
def Access.width : Access → Nat
  | .read _ w _ | .write _ w _ => w

/-- The bytes of an access, when determined. -/
def Access.bytes : Access → Option (List (BitVec 8))
  | .read _ _ bs | .write _ _ bs => bs

/-! ## The accesses of one step

Kraken's step lists the spans its permissions granted
(`Target.OutA`), not their bytes. In a loaded image these are the
accesses it makes: a load that wraps could have its high span granted
and its low span refused, recorded before the load occurs, but the
canonical mapping of a loaded image excludes it
(docs/TARGET-SEMANTICS.md). The bytes are reconstructed from the
memories before and after the step. A read of a byte no earlier access
of the step wrote sees the memory before the step. A byte the step
writes exactly once holds, after the step, the value that write
stored, which a later read of it in the same step also sees (a
forward `rep movsb`, the direction flag clear, of two bytes or more
from `a` to `a + 1` reads at `a + 1` the byte its first iteration
wrote). Otherwise a byte is not determined: one a write stores when the
step ends in a fault (no memory after it) or writes the byte more than
once (every write to it), and one a read sees after an earlier write of
the step stored it, in the same cases. A byte the memory it is taken
from does not map is not determined either, even for a read no write
of the step precedes. Every byte is determined when the step ends in a
successor state, writes no byte twice and has every byte of its spans
mapped before and after it (`liftAccesses_isSome`); in the open step,
the permissions grant only spans mapped in the memory before the
instruction, and the instruction keeps the mapping, so they are mapped
after it too. An access's bytes are `none` if any of its
bytes is (docs/design/ABI-MATCH.md, section 2). -/

/-- The number of the writes among `accs` that cover the byte at `x`. -/
def writesAt (accs : List DataAccess) (x : Nat) : Nat :=
  (accs.filter fun
    | .write s => decide (s.lower.val ≤ x ∧ x < s.upper.val)
    | .read _ => false).length

/-- The byte at `x` as the access after the accesses `before` of a step
whose accesses are `all` sees it (a read, `write` false) or stores it (a
write): `m` is the memory before the step, `m'` the one after it, if the
step ended in a successor state. -/
def accByte (m : DataMem) (m' : Option DataMem) (all before : List DataAccess) (write : Bool) (x : Nat) :
    Option (BitVec 8) :=
  if !write && writesAt before x = 0 then X64.byte m x
  else if writesAt all x = 1 then m'.bind fun m'' => X64.byte m'' x
  else none

/-- One access of a step, after the accesses `before`, with its bytes. -/
def liftAccess (m : DataMem) (m' : Option DataMem) (all before : List DataAccess) (a : DataAccess) : Access :=
  let lo := a.span.lower.val
  let w := a.span.upper.val - a.span.lower.val
  match a with
  | .read _ => .read lo w ((List.range w).mapM fun i => accByte m m' all before false (lo + i))
  | .write _ => .write lo w ((List.range w).mapM fun i => accByte m m' all before true (lo + i))

/-- The accesses `rest` of a step whose accesses are `all`, after
`before`. -/
def liftFrom (m : DataMem) (m' : Option DataMem) (all : List DataAccess) : List DataAccess → List DataAccess → List Access
  | _, [] => []
  | before, a :: rest => liftAccess m m' all before a :: liftFrom m m' all (before ++ [a]) rest

/-- **The data accesses of one step**, in order, with their bytes when
determined: `accs` are the spans Kraken's step was granted (`OutA`), `m`
the memory before the step, and `m'` the memory after it, `none` if the
step has no successor state (it faulted, or Kraken does not implement
its instruction). -/
def liftAccesses (m : DataMem) (m' : Option DataMem) (accs : List DataAccess) : List Access :=
  liftFrom m m' accs [] accs

/-- The events of the open target semantics. -/
inductive X64Event where
  /-- Our code reached `pc`, outside our code and not the return address
  of the innermost call in, with machine data `d`: a call leaving our
  code. `top` is the end of the stack region, which bounds the window
  the stack arguments are read from. -/
  | callOut (pc : Nat) (d : MachineData) (top : Nat)
  /-- The innermost pending call out returns, with machine data `d`, after
  the environment's operations `ops`. -/
  | extRet (d : MachineData) (ops : List EnvOp)
  /-- The environment transferred control to `pc` in our code, with
  machine data `d` (its operations `ops` done). `lo` is the bottom of
  the stack (`X64.Image.stackLo`), and `top` the geometric bound
  `Open.bound`: the end of a pending call out's return slot, or the
  stack's top. `Open.Step.callIn` requires the incoming return slot
  below it; `Abi.ArgsInAt` uses it, with the mapping, to decide which
  stack arguments' value bytes are readable (an argument past it is
  `AbiVal.unread`, not a refused event). What the environment may change unlisted is another bound's
  (`Open.envBound`, which adds a pending call out's argument window, and
  `Open.FreeStack`). -/
  | callIn (pc : Nat) (d : MachineData) (lo top : Nat) (ops : List EnvOp)
  /-- Control reached the return address of the innermost call in, with
  machine data `d`. -/
  | retOut (d : MachineData)
  /-- The data accesses of one instruction of our code, in order
  (`liftAccesses`). `xchg` says that the instruction is an `xchg` with
  a memory operand: its read and its write of one span may then be one
  source volatile write (`Abi.AccsMatch.xchg`). -/
  | mem (xchg : Bool) (accs : List Access)
  /-- During a pending call out, the environment's operations `ops`. -/
  | envStep (ops : List EnvOp)
  /-- The environment ended the process with `exit(status)`. -/
  | exit (status : BitVec 32) (ops : List EnvOp)
  /-- The environment ended the process abnormally. -/
  | abort (ops : List EnvOp)
  /-- The closed model's return from `main` (`CStep.mainRet`): exit
  processing with the status `main` returned, without a call. -/
  | mainExit (status : BitVec 32)

end VerifiedCC.Target.Abi
