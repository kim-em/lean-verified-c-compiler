/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine
import VerifiedCCSpec.C.Env

/-!
# The machine events of the open target semantics (decision 50)

The open process's boundary events are facts about the machine alone
(docs/design/ABI-MATCH.md, section 2): no source signature and no table
the compiler emits decides them.

* A transfer of control from our code to an address outside it
  (`callOut`), and one from the environment into our code (`callIn`),
  carry the address and the whole machine data at the transfer: every
  register, the direction flag, and the data memory. The memory holds the
  stack arguments and the `va_list` a call may pass.
* A return (`extRet`, `retOut`) carries the machine data at the return:
  of it, `Abi.AbiMatch` reads the result registers (`%rax`, then `%rdx`,
  or `%xmm0`), and for `retOut` also the data memory, which the source
  event's snapshot must be (#36's snapshot part).
* Every data access of an instruction of our code (`mem`): its address
  and the bytes it read or wrote, taken when that access was made (an
  instruction may make several, as `rep movsb` does).
* The environment's operations (`envStep`, `exit`, `abort`, and those of
  `extRet` and `callIn`) are the C semantics' `EnvOp`s, as before.

`Abi.AbiMatch` (`Target/X64/Abi.lean`) relates them to the C semantics'
events.
-/

namespace VerifiedCC.Target.Abi

open VerifiedCC.C (EnvOp)

/-- One data access of an instruction: its first address and the bytes
it read or wrote, in address order, as they were when this access was
made. -/
inductive Access where
  | read (addr : Nat) (bytes : List (BitVec 8))
  | write (addr : Nat) (bytes : List (BitVec 8))
  deriving DecidableEq, Repr

/-- Whether an access writes. -/
def Access.isWrite : Access → Bool
  | .read .. => false
  | .write .. => true

/-- The first address of an access. -/
def Access.addr : Access → Nat
  | .read a _ | .write a _ => a

/-- The bytes of an access. -/
def Access.bytes : Access → List (BitVec 8)
  | .read _ bs | .write _ bs => bs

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
  machine data `d` (its operations `ops` done). `top` is the end of the
  stack the environment may use: our pending frames, if any, lie above
  it. -/
  | callIn (pc : Nat) (d : MachineData) (top : Nat) (ops : List EnvOp)
  /-- Control reached the return address of the innermost call in, with
  machine data `d`. -/
  | retOut (d : MachineData)
  /-- The data accesses of one instruction of our code, in order. -/
  | mem (accs : List Access)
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
