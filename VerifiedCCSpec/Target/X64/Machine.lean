/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Kraken
import VerifiedCCSpec.Target.Lift
import VerifiedCCSpec.Spike.Lang

/-!
# An open x86-64 process (spike)

The compiled unit runs inside a SysV x86-64 process whose other code (the
environment) is not modelled instruction by instruction. Instructions of the
unit are Kraken's (`Executable.step`, lifted by `Target.Out`). The boundary
with the environment is the SysV calling convention:

* **Calls out.** Control reaching the address of an external function's
  label is a call to the environment. It emits `extCall g args`, with the
  arguments taken from `rdi, rsi, rdx, rcx, r8, r9` (at most six integer
  arguments in the spike). The stack must be aligned as the ABI requires
  (`rsp + 8` a multiple of 16), the return address's slot (the eight bytes
  at `rsp`) mapped and inside the stack `[stackLo, top)`, and the direction
  flag clear, or the machine is stuck. The pending call saves the return
  address the slot holds. An unmapped return slot is stuck, not a fault: no
  instruction of the unit accesses it at the boundary, so no stack access
  witnesses it. A slot outside the stack is stuck too: the call's `rsp`
  bounds the free stack the environment may use until it returns (and the
  stack of its calls in), which must not reach memory above `top`.
* **Returns from the environment.** The environment answers with
  `extRet v accesses`. `rax` becomes `v`; the callee-saved registers
  (`rbx, rbp, r12–r15`) keep their values; every other register, flag and
  vector register may hold anything; the return address is popped and
  control resumes at the address saved at the call. The environment may
  have used the free stack below the call's stack pointer, and the return
  slot it popped, so those bytes may hold anything; then its listed
  accesses (reads and writes of bytes) are applied in order. The return
  slot need not hold the saved address afterwards: a SysV callee may pop
  it, reuse the slot and jump to the saved address (twenty-second review;
  before, a response that changed the slot had no step).
* **Calls in.** The environment may call an exported function with
  `callIn f args accesses`, with its own choice of stack pointer below
  the bound (the end of the pending call's return slot, `rsp + 8` at the
  call, since the callee may pop the return address and reuse the slot;
  or the top of the stack), the return address of `envRet` pushed, and
  any values in the other registers.
* **Returns to the environment.** Reaching `envRet` returns to the
  environment, emitting `retOut rax`; the callee-saved registers and the
  stack pointer must be as the environment left them, or the machine is
  stuck.

The environment's reads must see mapped bytes (after its earlier writes in
the same response). Its writes must hit mapped bytes. Memory is Kraken's `DataMem`; a byte is mapped when the map holds it.

Read and write permission is checked against the mapping (`Image.perms`):
an access is permitted when every byte of its span is mapped, and refused
otherwise, so an access to the guard, the code or any other unmapped byte
is refused before Kraken touches memory. A fault is a permitted outcome
only for a refused read or write whose first unmapped byte (in address
order from the access's base) is in the stack guard, `[guardLo, stackLo)`,
by a stack access (`StackFaultAt`), so
that exhaustion is witnessed by an actual stack access or probe (PLAN.md,
*Finite stack*). The faulting access is a stack access when every
instruction at `pc` accesses memory only at its implicit stack access
and through memory operands based on `rsp` with no segment override,
each addressing the stack slot it names (`StackInstrAt`: its regular
arm through `StackOp`, its AVX arm directly; the slot by `StackAddr`,
with the registers Kraken uses, `Operation.accessRegs`, and a bit
test's word offset added at the address size before zero extension,
`opAddrOff`); or
when the fault is
that of the instruction's implicit stack access (`ImplicitStackFault`): a
write at `rsp - n` by `push` of `n` bytes or at `rsp - 8` by `call`, a
read at `rsp` by `pop` or `ret`, whatever their explicit operand and at any
address size (the implicit access uses all of `rsp`). So `call [rax]`
whose return-address push faults in the guard is a permitted fault, and
the same instruction whose load of `[rax]` faults in the guard is stuck,
while `call [rsp - 8]` whose target load faults in the guard is a permitted
fault. Every
other fault (an access in the guard by any other instruction, a divide
error, ...) is recorded, by a silent step, in the failed state `failHw`,
and an unimplemented instruction in the failed state `unsupported`; the
failed states have no step and are not final, so the execution is stuck,
and is never the permitted `fault` (seventeenth review). A jump to an
address with no sized instruction, a directive at `pc` that does not lie
inside the code (`Fetch`), and a broken calling convention leave the
machine stuck where it is.
Requiring a sized instruction at `pc` rules out silent stuttering and
silent skips: Kraken's step at an address holding only zero-size labels
returns the same state, and at a label that claims bytes it moves on past
them. Requiring
every directive at `pc` to lie inside the code, its extent computed on
natural numbers, rules out the other stutter: Kraken computes the end of a
directive's span modulo `2 ^ 64`, so a directive whose size is a nonzero
multiple of `2 ^ 64` has the empty span `[pc, pc)`, which execute
permission alone would grant, and its step returns to `pc`. Requiring
every other directive at `pc` to be inert as Kraken runs it (`Inert`)
rules out data reached before the instruction: Kraken runs a nonempty
`byteArray` declared with size zero, at the instruction's address, before
the instruction, and reports `unimplemented`.

The loader assumption `Loaded` lists what the semantics assumes of the
initial state: the code range is not mapped as data, the guard is
unmapped, the stack is mapped, the code range is disjoint from the guard
and the stack, the bounds are ordered (`guardLo ≤ stackLo ≤ top`), the
last byte of the address space is unmapped, and the boundary's addresses
are the loader's (`Boundary`): an intercepted address holds no
instruction and lies inside the code (so outside the guard and the
stack), externals have at
most six arguments and distinct addresses other than `envRet`'s,
no exported function is at an intercepted address, every external has an
address, `envRet` has one if a function is exported, and every exported
function's label is at a fetchable instruction; every label the
executable references resolves (`LabelsResolve`); and the code, the stack
and every mapped byte lie in the canonical lower half `[0, 2 ^ 47)`
(`Canonical`; the model is otherwise a flat address space, and an access
or fetch outside it is refused or stuck, where the hardware raises `#GP`).
No step maps a byte (`Target/Loaded.lean`), so code and data stay
disjoint.

This file is the spike's version of what `docs/TARGET-SEMANTICS.md` will
describe; that document and the definitions it describes wait for human
review.
-/

namespace VerifiedCC.Target.X64

open VerifiedCC.Sem
open VerifiedCC.Spike (Event Access)


/-- The process around the compiled unit. -/
structure Image where
  exe : Executable
  /-- External functions, with their number of integer arguments. Each has
  a label in `exe` at an address of its own that holds no instruction
  (the loader assumption, `Loaded.boundary`). -/
  extArity : Label → Option Nat
  /-- The functions the environment may call. -/
  exported : Label → Prop
  /-- The label of the return address the environment pushes. -/
  envRet : Label
  /-- Executable code: the ranges `[lo, hi)` for each `(lo, hi)`, one per
  loaded object with `.text` (a dynamically linked process has the
  executable's `.text` and a shared library's, and data may lie between
  them; a single static link has one range, or none when it has no
  `.text`). -/
  code : List (Nat × Nat)
  /-- The guard `[guardLo, stackLo)` is unmapped; the stack is
  `[stackLo, top)`. -/
  guardLo : Nat
  stackLo : Nat
  top : Nat
  /-- Read-only data, `[lo, hi)` for each `(lo, hi)` (milestone 3: the
  linked image's `.rodata` hull, and, since D5 of
  docs/design/CODE-MODELS.md, the `PT_GNU_RELRO` ranges the link keeps,
  `Link.Linked.toImage`): `perms` admits reads of its mapped bytes and
  refuses writes. A single unit has none (the default). -/
  readOnly : List (Nat × Nat) := []

def Image.addr (I : Image) (l : Label) : Option Int64 := I.exe.labels.label? l

/-- The address `a` lies in one of the image's code ranges. -/
def Image.InCode (I : Image) (a : Nat) : Prop := ∃ r ∈ I.code, r.1 ≤ a ∧ a < r.2

instance (I : Image) (a : Nat) : Decidable (I.InCode a) :=
  inferInstanceAs (Decidable (∃ r ∈ I.code, r.1 ≤ a ∧ a < r.2))

/-- The byte at an address, if mapped. -/
def byte (m : DataMem) (a : Nat) : Option (BitVec 8) :=
  if a < 2 ^ 64 then (m.get? (BitVec.ofNat 64 a)).map (·.toBitVec) else none

/-- Execute permission covers the code: a fetch span `[lower, upper)` may
execute when, as unsigned addresses, `lo ≤ lower ≤ upper ≤ hi` for one
code range `[lo, hi)` (so a span that wraps around the address space is
refused, and so is one that runs from one code range into another). Kraken's span
ends modulo `2 ^ 64`, so the permission alone cannot see a directive whose
size wraps all the way round; `Fetch` checks the directive's own extent
before a step consults it. -/
def Image.canExec (I : Image) (span : Std.Rco Int64) : Prop :=
  ∃ r ∈ I.code, r.1 ≤ span.lower.toBitVec.toNat ∧ span.lower.toBitVec.toNat ≤ span.upper.toBitVec.toNat ∧
    span.upper.toBitVec.toNat ≤ r.2

/-- Every byte of the span `[lower, upper)` (unsigned addresses, `upper ≤
2 ^ 64`) is mapped in `m`. -/
def SpanMapped (m : DataMem) (span : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a, span.lower.val ≤ a → a < span.upper.val → (byte m a).isSome

/-- The byte at `a` is read-only: it lies in one of the image's read-only
ranges (`Image.readOnly`). -/
def Image.ReadOnlyAt (I : Image) (a : Nat) : Prop := ∃ r ∈ I.readOnly, r.1 ≤ a ∧ a < r.2

/-- No byte of the span `[lower, upper)` is read-only. -/
def Image.SpanWritable (I : Image) (span : Std.Rco Kraken.AddressBound) : Prop :=
  ∀ a, span.lower.val ≤ a → a < span.upper.val → ¬ I.ReadOnlyAt a

/-- **The permissions of the address space whose data memory is `m`.**
Execute permission is `Image.canExec`. A read of a span is permitted
exactly when every byte of the span is mapped in `m`; a write exactly when
every byte is mapped and none is read-only (`Image.readOnly`, the linked
image's `.rodata` hull and kept `PT_GNU_RELRO` ranges; milestone 3, D5). The code is not mapped (`Loaded.code`,
and no step maps a byte), so every read or write of a byte of the code is
refused, as is every access touching the guard or any other unmapped byte,
and every write touching read-only data. A step's permissions are those of
the memory at its start: no step maps or unmaps a byte
(`Target/Loaded.lean`), so the mapping is the same throughout it. -/
def Image.perms (I : Image) (m : DataMem) : Perms where
  read := SpanMapped m
  write := fun span => SpanMapped m span ∧ I.SpanWritable span
  exec := I.canExec

/-- An image without read-only data writes every mapped span (the spike's
permissions). -/
theorem Image.spanWritable_of_nil {I : Image} (h : I.readOnly = []) (span : Std.Rco Kraken.AddressBound) :
    I.SpanWritable span := by
  intro a _ _ ⟨r, hr, _⟩; rw [h] at hr; cases hr

/-- **A directive Kraken runs as a no-op** (twenty-first review): Kraken's
step of it (`Directive.interp`), on any span, from any machine data and
with any continuations, is its fall-through continuation `next` on the same
data. Kraken's `Directive.interp` makes a label, an empty `byteArray` and a
`word` of `0` bytes inert, whatever size the directive declares; it runs a
nonempty `byteArray`, or a `word` of a positive number of bytes, as
`unimplemented`, whatever size the directive declares (zero included); it
runs an instruction. The condition is stated as Kraken executes the
directive, not by the size the image declares for it. -/
def Inert (I : Image) (d : Directive) : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects),
    (letI := I.exe.labels; letI := I.exe.resolver; Directive.interp d s p next jmp) = next s

/-- **The directives at `pc` may be fetched.** One of them is an
instruction with a size, every instruction among them has a size, every
other directive among them is inert as Kraken runs it (`Inert`), and each
lies inside one code range `[lo, hi)`, its extent computed on natural
numbers: `lo ≤ pc` and `pc + size ≤ hi`.

The sized directive must be an instruction (the thirteenth review). Kraken
runs a label, or empty data, by moving on to `pc + size`, so at an address
holding only zero-size directives its step returns the same state, and at
one holding a label (or empty data) that claims bytes its step silently
moves past them to whatever follows, which no compiled program does.

Kraken's step runs every directive at `pc` in order, each on the span
`[pc, pc + size)`, so an instruction of size zero executes on the empty
span `[pc, pc)`, which `Image.canExec` grants: a zero-size relative jump
by `0` returns to `pc`, a silent self-loop, even when a sized instruction
follows it at the same address (the twelfth review). Zero-size labels, and
empty data, are inert and allowed.

Kraken runs the directives at `pc` in order whatever sizes they declare, so
a nonempty `byteArray` (or a `word` of positive width) declared with size
zero, before the sized instruction at the same address, is run first and
the step is `unimplemented`: the instruction is never reached. So every
directive at `pc` that is not an instruction must be inert as Kraken runs
it (`Inert`, the twenty-first review), not merely of size zero. Every
directive of the group but the last has size zero (a sized one moves the
next directive's address, by less than `2 ^ 64` under the extent check),
so the last is the sized instruction and each other one runs before it.

Kraken checks execute permission with the span's end computed modulo
`2 ^ 64`, so a directive whose size is a nonzero multiple of `2 ^ 64` also
has the empty span `[pc, pc)` and its step returns to `pc`. With the
extent check (every range's `hi < 2 ^ 64` by `Loaded.codeHi`) every directive at
`pc` is shorter than `2 ^ 64`, so its span does not wrap and is the one
`Image.canExec` checks. -/
def Fetch (I : Image) (pc : Int64) : Prop :=
  (∃ d ∈ I.exe.directivesAtAddress pc, (∃ i, d.directive = .instr i) ∧ 0 < d.size) ∧
    (∀ d ∈ I.exe.directivesAtAddress pc, ∀ i, d.directive = .instr i → 0 < d.size) ∧
    (∀ d ∈ I.exe.directivesAtAddress pc, (∀ i, d.directive ≠ .instr i) → Inert I d.directive) ∧
    ∀ d ∈ I.exe.directivesAtAddress pc, ∃ r ∈ I.code, r.1 ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat + d.size ≤ r.2

/-- The label at `pc`, if it is one the boundary intercepts. -/
def Intercepted (I : Image) (pc : Int64) : Prop :=
  I.addr I.envRet = some pc ∨ ∃ g n, I.extArity g = some n ∧ I.addr g = some pc

/-- **The boundary's addresses** (the invariant documented on `Image`,
which the loader establishes; twentieth review). An intercepted address
(an external function's, or `envRet`'s) holds no instruction of the unit;
two externals at the same address are the same external; no external is
at `envRet`'s address; and the address of an exported function is not
intercepted. Without it an image may route the boundary through the unit's
code: marking an exported function as external gives `callIn f` and then,
at once, `extCall f`, and an exported function at `envRet`'s address
returns to the environment before it runs.

The constraints above bind only the labels that resolve; the boundary
also needs its labels to resolve (twenty-first review). Every external
has an address (`extAddr`), so the unit's calls to it reach the boundary;
if some function is exported, `envRet` has an address (`envAddr`), the
return address `callIn` pushes, without which `callIn` has no step; and
every exported function's label is at an address whose directives may be
fetched (`entryFetch`), so the unit's first step after `callIn` is one of
`exec`, `guard`, `hwFault` or `unimpl`, not a stuck state.

An intercepted address lies inside the code (one of its ranges)
(`inCode`; twenty-third review), where the loader puts the boundary's
stubs: so a jump to mapped data (or to any other address outside the
code), which execute permission refuses, is never intercepted by
`extCall` or `retOut`, which check no fetch. With the code outside the
guard and the stack (`Loaded.codeSep`) an intercepted address is then
outside them too (`Loaded.offStack`, in `Target/Loaded.lean`): there
the unit's own accesses (a stack access, a guard fault) are what the
semantics defines. (The twenty-second review required only that,
`offStack`, which left a boundary label in mapped non-executable data
outside the guard and the stack possible.) And every external takes at
most six arguments (`arity`): `Step.extCall` passes only the six integer
argument registers, so a call to an external of greater arity would have
no step (twenty-second review). -/
structure Boundary (I : Image) : Prop where
  stub : ∀ pc, Intercepted I pc → ∀ d ∈ I.exe.directivesAtAddress pc, ∀ i, d.directive ≠ .instr i
  inCode : ∀ pc, Intercepted I pc → I.InCode pc.toBitVec.toNat
  arity : ∀ g n, I.extArity g = some n → n ≤ 6
  extInj : ∀ g g' n n' pc, I.extArity g = some n → I.extArity g' = some n' →
    I.addr g = some pc → I.addr g' = some pc → g = g'
  extRet : ∀ g n pc, I.extArity g = some n → I.addr g = some pc → I.addr I.envRet ≠ some pc
  entry : ∀ f pc, I.exported f → I.addr f = some pc → ¬ Intercepted I pc
  extAddr : ∀ g n, I.extArity g = some n → ∃ pc, I.addr g = some pc
  envAddr : ∀ f, I.exported f → ∃ ret, I.addr I.envRet = some ret
  entryFetch : ∀ f, I.exported f → ∃ pc, I.addr f = some pc ∧ Fetch I pc

/-- An image with no external functions, no exported functions and no
address for `envRet` has nothing at the boundary. -/
theorem Boundary.of_none {I : Image} (hext : ∀ g, I.extArity g = none) (hexp : ∀ f, ¬ I.exported f)
    (henv : I.addr I.envRet = none) : Boundary I where
  stub := by
    rintro pc (h | ⟨g, n, hg, -⟩)
    · rw [henv] at h; cases h
    · rw [hext] at hg; cases hg
  inCode := by
    rintro pc (h | ⟨g, n, hg, -⟩)
    · rw [henv] at h; cases h
    · rw [hext] at hg; cases hg
  arity := fun g _ hg => by rw [hext] at hg; cases hg
  extInj := fun g _ _ _ _ hg => by rw [hext] at hg; cases hg
  extRet := fun g _ _ hg => by rw [hext] at hg; cases hg
  entry := fun f _ hf => absurd hf (hexp f)
  extAddr := fun g _ hg => by rw [hext] at hg; cases hg
  envAddr := fun f hf => absurd hf (hexp f)
  entryFetch := fun f hf => absurd hf (hexp f)

/-- **Every label the executable references resolves** (twenty-fifth
review): each label a directive of the executable names (Kraken's
`Directive.usedLabels`: a `jcc` or `jrcxz` target, a label in a relative
`jmp` or `call` target, in an immediate, in a memory operand's
displacement, or in a data `word`) has an address in the image
(`Image.addr`, Kraken's resolver `Executable.labels`). Kraken evaluates an
unresolved label to its opaque `unresolvedLabel` value, so without this a
taken `jcc` to a missing label would pass `Fetch` and `Step.exec` would
continue at an address the model does not determine. -/
def LabelsResolve (I : Image) : Prop :=
  ∀ d ∈ I.exe.program, ∀ l ∈ Directive.usedLabels d.directive, (I.addr l).isSome

/-- **The address space is the canonical lower half** (twenty-fifth
review): x86-64 in 48-bit mode faults (`#GP`) on an access or fetch at a
non-canonical address, which Kraken's flat 64-bit memory does not model.
User space is the lower canonical half `[0, 2 ^ 47)`, so the loader puts
the code and the stack there (every code range's `hi ≤ 2 ^ 47`,
`top ≤ 2 ^ 47`, and so
the guard, below `stackLo ≤ top`) and maps no byte at or above `2 ^ 47`.
No step maps a byte (`Target/Loaded.lean`), so in every reachable state an
access touching a non-canonical byte is refused (`Loaded.canonical_star`),
so it faults (`failHw`, or `fault` only if its first unmapped byte is in
the guard) and never completes, and a `pc` at or above `2 ^ 47` fails
`Fetch` and is stuck: where the hardware faults, the model never continues. -/
def Canonical (I : Image) (m : DataMem) : Prop :=
  (∀ r ∈ I.code, r.2 ≤ 2 ^ 47) ∧ I.top ≤ 2 ^ 47 ∧ ∀ a, 2 ^ 47 ≤ a → byte m a = none

/-- **The loader assumption.** The facts the target semantics assumes of
the initial machine state `s₀`, which the loader establishes: the code is
not data (no byte of any code range is mapped), the code ranges are
pairwise disjoint, the guard
`[guardLo, stackLo)` is unmapped, the stack `[stackLo, top)` is mapped, the
code lies outside the guard and the stack (for every code range
`[lo, hi)`, `hi ≤ guardLo` or `top ≤ lo`: endpoint order, so an empty
range inside `[guardLo, top)` fails it too; no instruction is fetched
from the guard), the bounds are ordered (`guardLo ≤ stackLo ≤ top`), the last byte
of the address space is unmapped, the code and the stack lie below
`2 ^ 64`, and every read-only range (`Image.readOnly`) lies in the
canonical lower half (below `2 ^ 47`, as `Canonical` asks of every mapped
byte) and outside the guard and the stack; and the boundary's addresses are the loader's (`Boundary`: no
instruction at an intercepted address, which lies inside the code,
externals of at most six arguments at distinct addresses
other than `envRet`'s, no exported function at an intercepted address;
every external has an address, so does `envRet` if a function is
exported, and every exported function's label is at a fetchable
instruction); and the executable's end, its start address plus
the sum of its directives' sizes, is at most `2 ^ 47`, so every byte it
occupies has an address in the canonical lower half, no directive's
address wraps, and only a zero-sized directive at the end (a label, say,
or empty data) may be at `2 ^ 47` itself (`extent`; twenty-fourth review: an oversized directive
could otherwise wrap a later instruction round onto an intercepted
address, which Kraken's `directivesAtAddress` hides from `Boundary.stub`).
The executable may extend past the code range on either side: a linked
program's executable is its pieces in address order (`Link.Linked.exe`);
only an instruction does work when fetched (`Fetch` asks, of the group
of directives at `pc`, for an instruction of positive size, every
instruction of positive size, every other directive inert, and every
directive's extent inside one code range; data bytes are data memory). Until PR 10's first review `extent` bounded it by the code's end; until
issue #244 it also asked the code's start `≤` its start, which no lld link with
`.rodata` below `.text` satisfies. Every label the
executable references resolves (`labels`, `LabelsResolve`; twenty-fifth
review); and the code, the stack and every mapped byte lie in the
canonical lower half `[0, 2 ^ 47)` (`canonical`, `Canonical`;
twenty-fifth review); and the stack's bounds `stackLo` and `top` are multiples of 16
(`stackAlign`; the psABI's page size and process-entry stack pointer).
Nothing maps a byte later (`Step.unmapped` in `Target/Loaded.lean`), so
the code stays out of data memory. -/
structure Loaded (I : Image) (s₀ : MachineState) : Prop where
  code : ∀ r ∈ I.code, ∀ a, r.1 ≤ a → a < r.2 → byte s₀.data.dmem a = none
  codeHi : ∀ r ∈ I.code, r.2 < 2 ^ 64
  /-- The code ranges are apart: of every two ranges of the list, one's
  upper endpoint is at or below the other's lower endpoint (an empty
  range too, so an empty range inside another is refused). -/
  codeDisjoint : I.code.Pairwise fun r r' => r.2 ≤ r'.1 ∨ r'.2 ≤ r.1
  guard : ∀ a, I.guardLo ≤ a → a < I.stackLo → byte s₀.data.dmem a = none
  stack : ∀ a, I.stackLo ≤ a → a < I.top → (byte s₀.data.dmem a).isSome
  top : I.top < 2 ^ 64
  last : byte s₀.data.dmem (2 ^ 64 - 1) = none
  codeSep : ∀ r ∈ I.code, r.2 ≤ I.guardLo ∨ I.top ≤ r.1
  order : I.guardLo ≤ I.stackLo ∧ I.stackLo ≤ I.top
  boundary : Boundary I
  extent : I.exe.startAddr.toBitVec.toNat + (I.exe.program.map (·.size)).sum ≤ 2 ^ 47
  labels : LabelsResolve I
  canonical : Canonical I s₀.data.dmem
  /-- Read-only data lies outside the guard and the stack (so the stack is
  writable), in the canonical lower half, as every mapped byte
  (`Canonical`; milestone 3). -/
  readOnly : ∀ r ∈ I.readOnly, r.2 ≤ 2 ^ 47 ∧ (r.2 ≤ I.guardLo ∨ I.top ≤ r.1)
  /-- **The stack's bounds are 16-byte aligned** (milestone 3, integration
  round 3). `stackLo` is the lowest mapped byte of the stack above the
  unmapped guard and `top` its end or the stack pointer at process entry.
  The System V x86-64 psABI (docs/SOURCES.md: version 1.0 at the pinned
  commit), §3.3.3, *Page Size*: "Systems are permitted to use any
  power-of-two page size between 4KB and 64KB, inclusive", so a boundary
  between mapped and unmapped memory, and the end of a mapping, is a
  multiple of 4096; §3.4.1, *Initial Stack and Register State*: `%rsp`
  "is guaranteed to be 16-byte aligned at process entry". Either way both
  bounds are multiples of 16, which the flat layout's stack asks
  (`Bridge.FlatLayout.WF`'s `stackLo` and `top`). -/
  stackAlign : I.stackLo % 16 = 0 ∧ I.top % 16 = 0

/-- The environment's accesses, in order: a read sees the mapped byte
(after the earlier writes), a write hits a mapped byte. -/
inductive Accesses : DataMem → List Access → DataMem → Prop
  | nil {m} : Accesses m [] m
  | read {m a v acc m'} : byte m a = some v → Accesses m acc m' → Accesses m (.read a v :: acc) m'
  | write {m a v acc m'} : (byte m a).isSome →
      Accesses (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) acc m' →
      Accesses m (.write a v :: acc) m'

/-- Memory after the environment had control: anything in the free stack
below `bound`, with the same bytes mapped, then its accesses in order. -/
def EnvMem (I : Image) (bound : Nat) (m : DataMem) (acc : List Access) (m' : DataMem) : Prop :=
  ∃ mh, (∀ a, (¬ (I.stackLo ≤ a ∧ a < bound) → byte mh a = byte m a) ∧
      (I.stackLo ≤ a ∧ a < bound → (byte mh a).isSome = (byte m a).isSome)) ∧
    Accesses mh acc m'

/-- The registers the callee preserves, and the stack pointer. -/
structure Saved where
  rbx : UInt64
  rbp : UInt64
  r12 : UInt64
  r13 : UInt64
  r14 : UInt64
  r15 : UInt64
  rsp : UInt64

def Saved.Holds (sv : Saved) (r : Reg64s) : Prop :=
  r.rbx = sv.rbx ∧ r.rbp = sv.rbp ∧ r.r12 = sv.r12 ∧ r.r13 = sv.r13 ∧
    r.r14 = sv.r14 ∧ r.r15 = sv.r15 ∧ r.rsp = sv.rsp

def Saved.of (r : Reg64s) : Saved := ⟨r.rbx, r.rbp, r.r12, r.r13, r.r14, r.r15, r.rsp⟩

/-- Who is waiting for a return. -/
inductive Ctl where
  /-- The unit called the environment; `sv` is as at the call, and `ra` is
  the return address the unit pushed (the eight bytes at `sv.rsp` at the
  call), saved here: the return resumes at `ra` whatever the slot holds by
  then. -/
  | ext (sv : Saved) (ra : BitVec 64)
  /-- The environment called the unit; on return `sv` must hold. -/
  | env (sv : Saved)

inductive XState where
  | run (s : MachineState) (ctl : List Ctl)
  /-- The environment has control. -/
  | wait (s : MachineState) (ctl : List Ctl)
  /-- A guard-page fault: stack exhaustion, a permitted outcome. -/
  | fault
  /-- The unit's instruction at `s.pc` raised the hardware fault `f`, which
  is not a permitted stack exhaustion (seventeenth review): a divide error,
  a general-protection fault, a refused access outside the guard or not by
  a stack access, and so on. A failure the compiler must rule out: the
  state has no step and is not final, so the execution is `stuck`. -/
  | failHw (s : MachineState) (f : Fault)
  /-- The unit's instruction at `s.pc` is one Kraken does not model
  (`Outcome.unimplemented msg`). A failure the compiler must rule out, as
  `failHw`, recorded apart from it. -/
  | unsupported (s : MachineState) (msg : String)

/-- The failed states, `failHw` and `unsupported`: failures the compiler
must rule out, recorded apart from the permitted stack exhaustion
`fault`. -/
def XState.Failed : XState → Prop
  | .failHw _ _ | .unsupported _ _ => True
  | _ => False

/-- The integer argument registers, in order. -/
def argRegs (r : Reg64s) : List (BitVec 64) :=
  [r.rdi.toBitVec, r.rsi.toBitVec, r.rdx.toBitVec, r.rcx.toBitVec, r.r8.toBitVec, r.r9.toBitVec]

/-- The stack the environment may use when it has control: below the end
of the pending call's return slot (`rsp + 8` at the call: the callee may
pop the return address and reuse the slot, as `extRet` allows, and so may
push there the return address of a call in; twenty-third review), or the
whole stack. -/
def bound (I : Image) : List Ctl → Nat
  | .ext sv _ :: _ => sv.rsp.toNat + 8
  | _ => I.top

/-- The first unmapped byte of the span `[lower, upper)` in `m`, in address
order, lies in the guard: the bytes `lower, lower + 1, …` are mapped up to
some `a < upper`, which is unmapped and in `[guardLo, stackLo)`. -/
def FirstUnmappedInGuard (I : Image) (m : DataMem) (span : Std.Rco Kraken.AddressBound) : Prop :=
  ∃ a, span.lower.val ≤ a ∧ a < span.upper.val ∧ byte m a = none ∧
    (∀ b, span.lower.val ≤ b → b < a → (byte m b).isSome) ∧ I.guardLo ≤ a ∧ a < I.stackLo

/-- Faults the target may have, with data memory `m` at the start of the
step: a read or write refused by `Image.perms` (some byte of its span is
unmapped) whose first unmapped byte is in the guard. An access that starts
in mapped memory just below `guardLo` and runs into the guard qualifies;
one whose first unmapped byte is outside the guard does not. A refused
write qualifies only if no byte of its span is read-only
(`Image.SpanWritable`): a write that touches read-only data (say mapped
read-only bytes just below the guard, then the guard) is forbidden
whether or not the guard is there, so it is a hardware fault, never
permitted stack exhaustion (PR 10, second review). Kraken checks
an access that wraps around the address space as two spans, `[base, 2 ^
64)` and then `[0, …)`; the last byte of the address space is unmapped
(`Loaded.last`), so the first span of such an access is refused. Under
`Image.perms` every unmapped byte is refused before Kraken loads or stores
it, so Kraken's unmapped-load and unmapped-store faults do not arise and
are not guard faults. -/
def GuardFault (I : Image) (m : DataMem) : Fault → Prop
  | .noRead span => FirstUnmappedInGuard I m span
  | .noWrite span => FirstUnmappedInGuard I m span ∧ I.SpanWritable span
  | _ => False

/-- A memory operand based on the stack pointer: base `rsp`, any index
and displacement, and no segment override (an `fs:` or `gs:` operand adds
that segment's base, so it does not address the stack). Whether it
addresses the stack slot `rsp + disp` is decided by the address Kraken
computes (`StackAddr`, seventeenth review), not by its syntax:
`[rsp + rcx*8 - 8]` with `rcx = 0` addresses the same byte as
`[rsp - 8]`. -/
def OnStack (a : AddrExpr) : Prop := a.base = some (.reg .rsp) ∧ a.seg = none

/-- The memory operands of an operand. -/
def RegOrMem.addrs {w : Width} : RegOrMem w → List AddrExpr
  | .reg _ => []
  | .mem a => [a]

def Operand.addrs {w : Width} : Operand w → List AddrExpr
  | .regOrMem o => RegOrMem.addrs o
  | .imm _ => []

def RelRegOrMem.addrs : RelRegOrMem → List AddrExpr
  | .rel _ | .reg _ => []
  | .mem a => [a]

def AvxRegOrMem.addrs {w : AvxWidth} : AvxRegOrMem w → List AddrExpr
  | .avx _ => []
  | .mem a => [a]

/-- The explicit memory accesses of an operation: `some as` when, apart
from its implicit stack access (`Operation.ImplicitStack`), the operation
reads or writes memory only at its memory operands, which are among `as`;
`none` when it also accesses memory elsewhere. Every constructor of
Kraken's `Operation` is listed. Kraken's semantics (`Operation.interp`)
accesses memory only through `RegOrMem.interp`, `Operand.interp` and
`RelRegOrMem.interp` at the operand's address, except for: the implicit
stack accesses of `push`, `pop`, `call` and `ret`; `movs` and `stos`,
which access `[rsi]` and `[rdi]` (`none`); `leave`, which reads at `rbp`
(`none`, so it is never a stack access); and the bit tests `bt`, `bts`,
`btr` and `btc [m], r`, which access the word at `m` displaced by a number
of words given by `r` (`some [m]`, the displacement
`Operation.wordOffset`; until the eighteenth review `none`, so it was never
a stack access). `cmpxchg16b [m]` accesses `m` only. `lea` and `prefetch`
take an address but access no memory (`some []`). -/
def Operation.memOperands {w : Width} : Operation w → Option (List AddrExpr)
  | .mov d o | .cmp d o | .test d o => some (RegOrMem.addrs d ++ Operand.addrs o)
  | .add d o | .adc d o | .sub d o | .sbb d o | .and d o | .or d o | .xor d o =>
      some (RegOrMem.addrs d ++ Operand.addrs o)
  | .movsx d m => some (RegOrMem.addrs d ++ RegOrMem.addrs m)
  | .movzx d m => some (RegOrMem.addrs d ++ RegOrMem.addrs m)
  | .push o => some (Operand.addrs o)
  | .pop d => some (RegOrMem.addrs d)
  | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .xchg d _ => some (RegOrMem.addrs d)
  | .cmovcc _ _ m | .adcx _ m | .adox _ m | .mulx _ _ m
  | .tzcnt _ m | .lzcnt _ m | .bsf _ m | .bsr _ m | .popcnt _ m
  | .shlx _ m _ | .shrx _ m _ | .sarx _ m _ | .rorx _ m _ => some (RegOrMem.addrs m)
  | .imul d m o => some (d.elim [] RegOrMem.addrs ++ RegOrMem.addrs m ++ Operand.addrs o)
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _
  | .shld d _ _ | .shrd d _ _ => some (RegOrMem.addrs d)
  | .bt d o | .bts d o | .btr d o | .btc d o => some (RegOrMem.addrs d ++ Operand.addrs o)
  | .xadd d _ | .cmpxchg d _ => some (RegOrMem.addrs d)
  | .cmpxchg16b a => some [a]
  | .call t _ => some (RelRegOrMem.addrs t)
  | .jmp t _ => some (RelRegOrMem.addrs t)
  | .movs _ => none
  | .stos _ => none
  | .leave => none
  | .lea _ _ | .prefetch _ _ => some []
  | .bswap _ | .cld | .std | .ret | .nop _ | .nopalign _ _ | .jcc _ _ | .jrcxz _
  | .cbw | .cwd | .ud2 | .hlt | .endbr64 | .mfence => some []

/-- The operations with an implicit stack access that this file covers:
`push`, `pop`, `call` and `ret` (see `ImplicitStackFault`). Kraken's
`leave` also reads memory implicitly, at `rbp`; it is not listed here
(`Operation.memOperands` gives it `none`), so it is never a stack
access. -/
def Operation.ImplicitStack {w : Width} : Operation w → Prop
  | .push _ | .pop _ | .call _ _ | .ret => True
  | _ => False

/-- An operation that accesses the stack and nothing else in memory: it
accesses memory (implicitly on the stack, `Operation.ImplicitStack`, or
through at least one memory operand), and every memory operand it
accesses is based on `rsp` with no segment override (`OnStack`, which an
`fs:[rsp]` operand fails; `StackInstrAt` checks the addresses, displaced
by `Operation.wordOffset`). So, whatever the
operation (`mov`, `movzx`, `add`, `cmp`, `xchg`, `call [m]`, `jmp [m]`,
`bt`/`bts`/`btr`/`btc [m], r`, ...), a refused access is a stack access
through `StackInstrAt` exactly when the operation is a `StackOp` and
every explicit memory operand addresses its stack slot (`leave`, whose
memory accesses `Operation.memOperands` does not list, never is); `movs` and `stos`, which access memory away
from their operands, never are this way. This characterises
`StackInstrAt` only: a fault of the implicit stack access qualifies on
its own (`ImplicitStackFault`, in `StackFaultAt`), so the pushes of
`call [rax]` and `push qword [rbx]` are stack accesses although neither
operation is a `StackOp` (its explicit operand fails `OnStack` by its
base register), while their explicit operand's load is not. -/
def StackOp {w : Width} (op : Operation w) : Prop :=
  match Operation.memOperands op with
  | some as => (Operation.ImplicitStack op ∨ as ≠ []) ∧ ∀ a ∈ as, OnStack a
  | none => False

/-- The memory operands of an AVX operation, all of which it may access;
Kraken's AVX operations have no other memory access. Every constructor of
Kraken's `AvxOperation` is listed. -/
def AvxOperation.addrs {w : AvxWidth} : AvxOperation w → List AddrExpr
  | .movups d m | .vmovups d m | .movaps d m | .vmovaps d m | .movapd d m | .vmovdqa d m
  | .subps d m | .addps d m | .movss d m | .movsd d m
  | .movdqu d m | .movdqa d m | .paddd d m | .pshufb d m | .vmovdqu d m | .sha256rnds2 d m
  | .sha256msg1 d m | .sha256msg2 d m | .vmovdqu32 d m | .vmovdqa32 d m
  | .pshufd d m _ | .palignr d m _ | .pblendw d m _ | .vprord d m _ | .vpsrld d m _ =>
      AvxRegOrMem.addrs d ++ AvxRegOrMem.addrs m
  | .vpaddd d m₁ m₂ | .vpshufb d m₁ m₂ | .vpermi2q d m₁ m₂ | .vpermi2d d m₁ m₂
  | .vpternlogd d m₁ m₂ _ | .vshufps d m₁ m₂ _ =>
      AvxRegOrMem.addrs d ++ AvxRegOrMem.addrs m₁ ++ AvxRegOrMem.addrs m₂
  | .vinserti64x4 d m₁ m₂ _ => AvxRegOrMem.addrs d ++ AvxRegOrMem.addrs m₁ ++ AvxRegOrMem.addrs m₂
  | .vmovIn _ _ m | .movIn _ _ m => RegOrMem.addrs m
  | .vmovOut _ d _ | .movOut _ d _ => RegOrMem.addrs d
  | .andps d m | .andpd d m | .andnps d m | .andnpd d m | .orps d m | .orpd d m
  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>
      AvxRegOrMem.addrs d ++ AvxRegOrMem.addrs m
  | .addss _ m | .addsd _ m | .subss _ m | .subsd _ m | .mulss _ m | .mulsd _ m
  | .divss _ m | .divsd _ m | .sqrtss _ m | .sqrtsd _ m | .minss _ m | .minsd _ m
  | .maxss _ m | .maxsd _ m | .cvtss2sd _ m | .cvtsd2ss _ m | .ucomiss _ m | .ucomisd _ m
  | .comiss _ m | .comisd _ m
  | .cvttss2si _ _ m | .cvttsd2si _ _ m =>
      AvxRegOrMem.addrs m
  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => RegOrMem.addrs m
  | .vfmadd132ss _ _ m | .vfmadd132sd _ _ m | .vfmadd213ss _ _ m | .vfmadd213sd _ _ m
  | .vfmadd231ss _ _ m | .vfmadd231sd _ _ m | .vfmsub132ss _ _ m | .vfmsub132sd _ _ m
  | .vfmsub213ss _ _ m | .vfmsub213sd _ _ m | .vfmsub231ss _ _ m | .vfmsub231sd _ _ m
  | .vfnmadd132ss _ _ m | .vfnmadd132sd _ _ m | .vfnmadd213ss _ _ m | .vfnmadd213sd _ _ m
  | .vfnmadd231ss _ _ m | .vfnmadd231sd _ _ m | .vfnmsub132ss _ _ m | .vfnmsub132sd _ _ m
  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m =>
      AvxRegOrMem.addrs m
  | .vmovq _ _ | .movq _ _ | .vzeroupper => []

/-- The register of a bit test `bt`, `bts`, `btr` or `btc [m], r`
(`Operation.wordOffset`); `none` for every other operation. -/
@[simp] def Operation.offsetReg {w : Width} : Operation w → Option (Reg w)
  | .bt (.mem _) (.regOrMem (.reg x)) | .bts (.mem _) (.regOrMem (.reg x))
  | .btr (.mem _) (.regOrMem (.reg x)) | .btc (.mem _) (.regOrMem (.reg x)) => some x
  | _ => none

/-- The displacement, in bytes, that Kraken adds to the address of the
memory operand of `op` (eighteenth review): for a bit test `bt`, `bts`,
`btr` or `btc [m], r` of width `w` with a register bit index
(`Operation.offsetReg`), the bit index `r` (signed) divided by `w` bits,
rounded down, times `w` bytes, so the word holding bit `r` counted from
`m` (Kraken's `MachineData.bitTest`, which `Operation.interp` runs for
all four bit tests, its `wordOff`); `0` for every other
operation. With registers `r` at the start of the step: Kraken reads the
register before it changes one. -/
def Operation.wordOffset {w : Width} (r : Reg64s) (op : Operation w) : Int :=
  match Operation.offsetReg op with
  | some x => (r.get x).toInt.fdiv w.bits * w.bytes
  | none => 0

/-- A stack access whatever the registers: a stack operation at the 64-bit
address size (so that the base is all of `rsp`) none of whose memory
operands has an index, and with no word offset (`Operation.offsetReg`);
for AVX, an operation with at least one memory operand, every one on the
stack with no index. (An indexed operand, or a bit test `bt`, `bts`,
`btr` or `btc [m], r` with a register bit index, is a stack access only
for some register values, `StackInstrAt`.) -/
def StackInstr : Instr → Prop
  | .regular .W64 _ op _ => StackOp op ∧ Operation.offsetReg op = none ∧
      ∀ a ∈ (Operation.memOperands op).getD [], a.idx = none
  | .avx .W64 _ op => AvxOperation.addrs op ≠ [] ∧ ∀ a ∈ AvxOperation.addrs op, OnStack a ∧ a.idx = none
  | _ => False

/-- The effective address Kraken computes for the memory operand `a` of an
instruction at address size `aw`, executing on the span `p` with registers
`r`, which must be those at the explicit operand's access
(`Operation.accessRegs`: for `pop qword [rsp]`, `rsp` already
incremented): `AddrExpr.interp` at that address size, with the image's labels,
zero-extended to 64 bits as Kraken's loads and stores do
(`RegOrMem.interp`, `MachineData.set`, `RelRegOrMem.interp`, and their AVX
forms). At a narrower address size Kraken takes the low bits of the base
and index registers, adds the scaled index and the displacement and
truncates the sum. It is the
operand's unadjusted effective address: an instruction's word offset
(`Operation.wordOffset`, of a bit test with a register bit index) is
added by `opAddrOff`, and the FS or GS base of an `fs:` or `gs:` operand
by Kraken's linear address (`MachineData.linear`). So for an operand
with no segment override, as `OnStack` requires, and no word offset, it
is the accessed address; `bt qword [rsp], rcx` with `rcx = 64` reads at
`rsp + 8`. -/
def opAddr (I : Image) (aw : Width) (a : AddrExpr) (r : Reg64s) (p : Std.Rco Int64) : BitVec 64 :=
  letI := I.exe.labels
  letI := I.exe.resolver
  (AddrExpr.interp (address_size := ⟨aw⟩) a r p).zeroExtend 64

/-- The effective address of the memory operand `a` displaced by `off`
bytes (`Operation.wordOffset`), before any segment base, as `opAddr`:
the displacement is added to
`AddrExpr.interp` at the address size, modulo `2 ^ aw.bits`, before the
zero extension, as for the bit tests `bt`, `bts`, `btr` and `btc [m], r`
(the operand-plus-offset expression Kraken passes to `s.linear` to get
its `effAddr`; eighteenth review). With `off = 0` it is `opAddr` (`opAddrOff_zero`). -/
def opAddrOff (I : Image) (aw : Width) (a : AddrExpr) (r : Reg64s) (p : Std.Rco Int64) (off : Int) :
    BitVec 64 :=
  letI := I.exe.labels
  letI := I.exe.resolver
  (AddrExpr.interp (address_size := ⟨aw⟩) a r p + BitVec.ofInt aw.bits off).zeroExtend 64

theorem opAddrOff_zero (I : Image) (aw : Width) (a : AddrExpr) (r : Reg64s) (p : Std.Rco Int64) :
    opAddrOff I aw a r p 0 = opAddr I aw a r p := by
  simp only [opAddrOff, opAddr]; exact congrArg _ (BitVec.add_zero _)

/-- The memory operand `a`, displaced by `off` bytes
(`Operation.wordOffset`), addresses, at address size `aw` (registers `r`,
span `p`), the stack slot it names: the effective address Kraken computes
(`opAddrOff`, before any segment base) equals the address of `a` at the 64-bit address size
without its index (`{a with idx := none}`; its displacement `disp`
kept), without the word offset `off` and without truncation. It is an
equality of the final addresses only: the index, the word offset and the
truncation need not each contribute nothing, and they may cancel (with
`rcx = 1` and `rdx = -1`, `btc qword [rsp + rcx*8 - 8], rdx` adds `8`
for the index and `-8` for the word offset, and satisfies it). The
relation uses the base in both addresses but does not restrict the
choice of base register: at the 64-bit address size, with no index and
no word offset, `[rbx + 8]` satisfies it, and so does an `fs:` operand,
whose segment base neither side adds. Specialised to a base of `rsp`
with no segment (`OnStack`, as `StackInstrAt` requires), the baseline is
`rsp + disp`, the effective address is the accessed address, and this is
the semantic, address-based condition for an
access to the stack slot `rsp + disp` (seventeenth review;
eighteenth: the displacement; the sixteenth review's `FullAddr` compared
with the 64-bit address of `a` itself and required no index
syntactically). -/
def StackAddr (I : Image) (aw : Width) (r : Reg64s) (p : Std.Rco Int64) (off : Int) (a : AddrExpr) : Prop :=
  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := none } r p

/-- The registers with which Kraken computes the addresses of the explicit
memory operands of `op`, from the registers `r` at the start of the step:
`pop` computes its destination's address after incrementing `rsp` by the
popped width; every other operation computes its operands' addresses
before it changes a register. -/
def Operation.accessRegs {w : Width} (r : Reg64s) : Operation w → Reg64s
  | .pop _ => r.set64 .rsp (r.get64 .rsp + w.bytesv)
  | _ => r

/-- A stack access at any address size, with registers `r` at the start of
the step and the instruction's span `p` (sixteenth and seventeenth
reviews): a stack operation (`StackOp`: every memory operand based on
`rsp`; for AVX, at least one memory operand, every one based on `rsp`)
each of whose memory operands addresses the stack slot `rsp + disp`
(`StackAddr`, computed with the registers Kraken uses,
`Operation.accessRegs`). So `movzx rax, byte [esp - 8]` accesses the
same stack byte as `movzx rax, byte [rsp - 8]`, and is a stack access,
exactly when `rsp - 8` (computed modulo `2 ^ 64`) lies below `2 ^ 32`:
with `rsp = 0x11000` it does; with `rsp = 0x1_0001_1000` the truncated
address `0x10FF8` is another byte, and it is not. Likewise
`movzx rax, byte [rsp + rcx*8 - 8]` is a stack access exactly when
`rcx * 8` is `0` modulo `2 ^ 64`, and `btc qword [rsp - 8], rcx`
(which accesses the word of bit `rcx` counted from `rsp - 8`) exactly
when that word is the one at `rsp - 8`: for `0 ≤ rcx < 64`, not for
`rcx = 64` (eighteenth review). An access through another base register
(`[rbx]` with `rbx` pointing into the guard) never is, whatever its
address. Without an index or a word offset, at the 64-bit address size
this is `StackInstr` (`StackInstr.at`). -/
def StackInstrAt (I : Image) (r : Reg64s) (p : Std.Rco Int64) : Instr → Prop
  | .regular aw _ op _ => StackOp op ∧
      ∀ a ∈ (Operation.memOperands op).getD [],
        StackAddr I aw (Operation.accessRegs r op) p (Operation.wordOffset (Operation.accessRegs r op) op) a
  | .avx aw _ op => AvxOperation.addrs op ≠ [] ∧ ∀ a ∈ AvxOperation.addrs op, OnStack a ∧ StackAddr I aw r p 0 a

theorem StackAddr.of_idx {I : Image} {r : Reg64s} {p : Std.Rco Int64} {a : AddrExpr} (h : a.idx = none) :
    StackAddr I .W64 r p 0 a := by
  cases a; cases h; simp [StackAddr, opAddrOff_zero]

theorem StackInstr.at {I : Image} {i : Instr} (h : StackInstr i) (r : Reg64s) (p : Std.Rco Int64) :
    StackInstrAt I r p i := by
  cases i with
  | regular aw _ op _ =>
    cases aw <;> first | exact h.elim | exact ⟨h.1, fun a ha => by
      rw [Operation.wordOffset, h.2.1]; exact StackAddr.of_idx (h.2.2 a ha)⟩
  | avx aw _ op =>
    cases aw <;> first | exact h.elim | exact ⟨h.1, fun a ha => ⟨(h.2 a ha).1, StackAddr.of_idx (h.2 a ha).2⟩⟩

/-- Every instruction at `pc` is a stack access. -/
def StackAccessAt (I : Image) (pc : Int64) : Prop :=
  ∀ d ∈ I.exe.directivesAtAddress pc, ∀ i, d.directive = .instr i → StackInstr i

/-- The fault `f` is one of the implicit stack access of `i` at stack
pointer `rsp`: for `push` and `call` (any operand), the refused write of
the span starting at `rsp - n`, the `n`-byte pushed value (the return
address for `call`); for `pop` (any operand), the refused read of the span
starting at `rsp`; for `ret`, the refused read of the return address's
span at `rsp`. These are the implicit stack accesses this relation
covers, not all of Kraken's: `leave` also reads memory implicitly (at
`rbp`), and it is not a stack access here (`Operation.memOperands` gives it
`none`), so its fault is not one. The fault is identified by its kind (read or write) and the
start of its span, so a fault of the instruction's explicit memory operand
(the read of `push [m]` or `call [m]`, the write of `pop [m]`) is not one,
whatever its address. The implicit access uses all of `rsp` whatever the
instruction's address size (which governs only the explicit operand), so
the rule holds at every address size. -/
def ImplicitStackFault (rsp : UInt64) : Instr → Fault → Prop
  | .regular _ w (.push _) _, .noWrite span => span.lower.val = (rsp.toBitVec - w.bytesv).toNat
  | .regular _ _ (.call _ _) _, .noWrite span => span.lower.val = (rsp.toBitVec - 8).toNat
  | .regular _ _ (.pop _) _, .noRead span => span.lower.val = rsp.toNat
  | .regular _ _ .ret _, .noRead span => span.lower.val = rsp.toNat
  | _, _ => False

/-- The fault `f` of the instruction at `pc`, with registers `r`, is by a
stack access (PLAN.md, *Finite stack*): every instruction at `pc` is a
stack access whatever it touches (`StackInstrAt`, on the instruction's
span `[pc, pc + size)`, as Kraken runs it), or `f` is the fault of its
implicit stack access (`ImplicitStackFault`). So for `call [rax]`, a fault
of the return-address push is a stack access, a fault of the load of
`[rax]` is not. -/
def StackFaultAt (I : Image) (pc : Int64) (r : Reg64s) (f : Fault) : Prop :=
  ∀ d ∈ I.exe.directivesAtAddress pc, ∀ i, d.directive = .instr i →
    StackInstrAt I r ⟨pc, pc + Int64.ofNat d.size⟩ i ∨ ImplicitStackFault r.rsp i f

theorem StackAccessAt.fault {I : Image} {pc : Int64} (h : StackAccessAt I pc) (r : Reg64s) (f : Fault) :
    StackFaultAt I pc r f :=
  fun d hd i hi => .inl ((h d hd i hi).at r _)

/-- Eight bytes, little-endian. -/
def load64 (m : DataMem) (a : Nat) : Option (BitVec 64) :=
  match byte m a, byte m (a+1), byte m (a+2), byte m (a+3),
      byte m (a+4), byte m (a+5), byte m (a+6), byte m (a+7) with
  | some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
      some (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0)
  | _, _, _, _, _, _, _, _ => none

inductive Step (I : Image) : XState → Option Event → XState → Prop
  /-- One instruction of the unit, at a `pc` whose directives may be
  fetched (`Fetch`). -/
  | exec {s ctl s'} : ¬ Intercepted I s.pc → Fetch I s.pc →
      Out (I.perms s.data.dmem) (Executable.step I.exe s .done) (.next s') →
      Step I (.run s ctl) none (.run s' ctl)
  | guard {s ctl f} : ¬ Intercepted I s.pc → Fetch I s.pc →
      Out (I.perms s.data.dmem) (Executable.step I.exe s .done) (.fault f) → GuardFault I s.data.dmem f →
      StackFaultAt I s.pc s.data.regs f →
      Step I (.run s ctl) none .fault
  /-- A hardware fault that is not a permitted stack exhaustion is recorded,
  by a silent step, in a dead state (`failHw`, no step, not final, not a
  fault of `lts`). The silent step leaves the trace as it was, so the
  execution is `stuck` exactly as when the machine had no step here. -/
  | hwFault {s ctl f} : ¬ Intercepted I s.pc → Fetch I s.pc →
      Out (I.perms s.data.dmem) (Executable.step I.exe s .done) (.fault f) →
      ¬ (GuardFault I s.data.dmem f ∧ StackFaultAt I s.pc s.data.regs f) →
      Step I (.run s ctl) none (.failHw s f)
  /-- An instruction Kraken does not model is recorded, by a silent step, in
  the dead state `unsupported`, apart from hardware faults. -/
  | unimpl {s ctl msg} : ¬ Intercepted I s.pc → Fetch I s.pc →
      Out (I.perms s.data.dmem) (Executable.step I.exe s .done) (.unimplemented msg) →
      Step I (.run s ctl) none (.unsupported s msg)
  /-- A call to the environment. -/
  | extCall {s ctl g n ra} : I.extArity g = some n → n ≤ 6 → I.addr g = some s.pc →
      (s.data.regs.rsp.toNat + 8) % 16 = 0 → s.data.df = false →
      load64 s.data.dmem s.data.regs.rsp.toNat = some ra →
      I.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat + 8 ≤ I.top →
      Step I (.run s ctl) (some (.extCall g ((argRegs s.data.regs).take n)))
        (.wait s (.ext (Saved.of s.data.regs) ra :: ctl))
  /-- The environment returns `v`, to the return address `ra` saved at the
  call, with `rsp` just above the return slot (`sv.rsp + 8`), as `ret`
  leaves it, and the callee-saved registers preserved. The return slot is
  then below `rsp`, dead: the environment may have popped the return
  address and reused the slot (a SysV callee may pop it and jump to the
  saved address), so its bytes, with the free stack below them, may hold
  anything (`EnvMem` up to `sv.rsp + 8`; twenty-second review, where a
  response that changed the slot had no step). -/
  | extRet {s sv ctl v acc m' d' ra} :
      EnvMem I (sv.rsp.toNat + 8) s.data.dmem acc m' →
      d'.dmem = m' → sv.Holds { d'.regs with rsp := sv.rsp } →
      d'.regs.rsp = sv.rsp + 8 → d'.regs.rax = UInt64.ofBitVec v → d'.df = false →
      Step I (.wait s (.ext sv ra :: ctl)) (some (.extRet v acc))
        (.run ⟨d', Int64.ofBitVec ra⟩ ctl)
  /-- The environment calls an exported function, with a stack pointer
  `rsp` of its choice whose return slot `[rsp, rsp + 8)`, holding the
  address of `envRet`, lies in the free stack below `bound I ctl`: inside
  an external call, the callback's slot may be the call's own return
  slot, which the callee popped (twenty-third review). -/
  | callIn {s ctl f args acc m' d' pc ret} :
      (∀ sv ctl', ctl ≠ .env sv :: ctl') →
      I.exported f → I.addr f = some pc → I.addr I.envRet = some ret →
      args.length ≤ 6 →
      EnvMem I (bound I ctl) s.data.dmem acc m' →
      (d'.regs.rsp.toNat + 8) % 16 = 0 → I.stackLo ≤ d'.regs.rsp.toNat →
      d'.regs.rsp.toNat + 8 ≤ bound I ctl →
      load64 m' d'.regs.rsp.toNat = some ret.toBitVec →
      (argRegs d'.regs).take args.length = args → d'.dmem = m' → d'.df = false →
      Step I (.wait s ctl) (some (.callIn f args acc))
        (.run ⟨d', pc⟩ (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } :: ctl))
  /-- The unit returns to the environment. -/
  | retOut {s sv ctl} : I.addr I.envRet = some s.pc → sv.Holds s.data.regs →
      s.data.df = false →
      Step I (.run s (.env sv :: ctl)) (some (.retOut s.data.regs.rax.toBitVec)) (.wait s ctl)

def lts (I : Image) : LTS XState Event where
  step := Step I
  final := fun | .wait _ [] => True | _ => False
  ub := fun _ => False
  fault := fun | .fault => True | _ => False

end VerifiedCC.Target.X64
