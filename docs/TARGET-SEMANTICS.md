# Target semantics

Status: **draft from the milestone-2 spike; waits for human review.**
The definitions described here are in `VerifiedCCSpec/Target/Lift.lean`,
`VerifiedCCSpec/Target/X64/Machine.lean`, (milestone 3, *Linked programs* below)
`VerifiedCCSpec/Target/X64/Link.lean` and `VerifiedCC/Target/LinkCheck.lean`, and
(milestone 3, *The open semantics, labelled by machine events* below)
`VerifiedCCSpec/Target/X64/Open.lean`. Changes to this file, or to those
definitions, go through a `needs-human-review` PR (PLAN.md, *Ground rules*).

The target is Kraken's x86-64 instruction semantics (`Executable.step`,
pinned in `docs/TOOLCHAIN.md`), lifted to an open process: the compiled
unit runs among other code (the environment) that is described only by
the System V calling convention and the trace events it exchanges with the
unit. The spike covers code, data in one flat mapping, and a stack with a
guard. Milestone 3 adds read-only data and linked programs (non-PIC static
linking: sections, the symbol table, preemption by strong definitions,
foreign components; *Linked programs* below); TLS, the GOT and PLT come
with milestones 6 and 9.

### The floating-point model under Kraken's semantics

Kraken's instruction semantics gives its SSE/AVX floating-point
operations meaning through hardwarefloat's IEEE 754 model, so the main
theorems depend on that model even though lean-cc does not yet emit
floating-point instructions. The path, from `scripts/statement-deps.sh`'s
edges: `Open.lts` → `Open.Step` → `Step.exec` → `X64.Fetch` →
`X64.Inert` → `Directive.interp` → Kraken's `Instr.interp` →
`AvxOperation.interp` → `X86Float.F32.cmpRflags` / `X86Float.F32.toF64`
→ `IEEEFloat.Spec.cmp` / `IEEEFloat.Spec.convert` →
`IEEEFloat.decode` / `IEEEFloat.encode`.

The v4.37.0 toolchain (PR #127) pins hardwarefloat to its v4.37.0 tag. From
that tag, `IEEEFloat.decode` and `IEEEFloat.encode` are defined through Lean
core's float model (`Float.Model.UnpackedFloat.unpack` and `pack`, over
`Float.Model.Format`), not by hardwarefloat's own bit manipulation. Each
tracked statement therefore gains 50 constants:
- 34 from core's `Float.Model` (`Format`, `UnpackedFloat`, its `Sign`,
  `pack` and `unpack`);
- 5 from `IEEEFloat.Format`;
- 11 from `IEEEFloat.Spec.Value`.

`decode` and `encode` change fingerprint, and nothing is removed.

What a reviewer should check:
- `decode` and `encode` still map the binary32 and binary64 bit patterns to
  the same IEEE values as before: signed zeros, subnormals, infinities and
  NaNs, with the NaN payload where the old definition kept it.
- Core's `Format` parameters for binary32 and binary64 are the IEEE ones:
  8/23 and 11/52 exponent and mantissa bits, and biases 127 and 1023.

When this repin landed, lean-cc emitted no floating-point instructions,
so the code it compiled never ran these operations. Since #692's S3b it
does (`double f(double x) { return x + 1.0; }` gives an SSE signature
and `addsd`), so the change now matters for lean-cc's own code as well
as for any other code that runs them.

## Lifting Kraken's effects (`Target/Lift.lean`)

`Executable.step` returns an effect tree. `Target.Out P e o` is the
relation "tree `e` can end in outcome `o` under permissions `P`":

| Kraken effect | Outcome |
|---|---|
| `done s` | `next s` |
| `undefined k` | every `k a`, for every value `a` (all machine choices) |
| `require_read_access span k` | `k ()` if `P.read span`, else fault `noRead` |
| `require_write_access span k` | `k ()` if `P.write span`, else fault `noWrite` |
| `require_exec_access span k` | `k ()` if `P.exec span`, else fault `noExec` |
| `gp_unaligned`, `divide_error`, `invalid_opcode`, `halt`, `unaligned_sp` | faults `gpUnaligned`, `divide`, `invalidOpcode`, `halt`, `unalignedSp` |
| `breakpoint imm`, `pac_fail` | faults `breakpoint imm`, `pacFail` (Kraken's AArch64 `BRK` and pointer-authentication failure; no x86-64 instruction produces them) |
| `nonmem_load dmem addr bits`, `nonmem_store dmem addr v` | faults `unmappedLoad dmem addr bits`, `unmappedStore dmem addr bits` (no MMIO), keeping the memory, base address and width (under the open process's permissions, which refuse every access touching an unmapped byte first, these do not arise) |
| `unimplemented msg` | `unimplemented msg`, kept apart from faults |

Every tree has an outcome (`Out.exists`). With every access permitted, the
successor states are exactly those Kraken's `Effects.All` constrains
(`Out.all_of`). Every choice survives into the machine's steps: `shl rax,
1` leaves the adjust flag undefined, and from the same state the machine
has a step (`Step.exec`) to a state with `af` set and one with `af` clear
(`shl_af_both` in `Spike/TargetTests.lean`, sixteenth review).

## The open process (`Target/X64/Machine.lean`)

An `Image` gives the laid-out executable, the external functions and their
integer-argument counts (at most six in the spike), the exported
functions, the label `envRet` of the environment's return address, the
code ranges `Image.code`, a list of half-open ranges `[lo, hi)`, one per
loaded object with `.text` (a single-image link has one, or none without
`.text`; data may lie between two ranges; execute permission: a
fetch span `[lower, upper)` may execute when `lo ≤ lower ≤ upper ≤ hi` for
one range `[lo, hi)` of the list, as unsigned addresses, so a span that
crosses from one range into another is refused, and so a span that wraps around `2^64` is refused; a
directive whose size wraps all the way round has an empty span, which only
`Fetch`, below, refuses), and the stack
`[stackLo, top)` with an unmapped guard `[guardLo, stackLo)`.

Read and write permission is checked against the mapping
(`Image.perms I m`, for the data memory `m` at the start of the step; the
fourteenth review): a read of a span `[lower, upper)` is permitted
exactly when every byte of it is mapped in `m` (`SpanMapped`); a write
exactly when every byte is mapped and none is read-only
(`Image.SpanWritable`: no byte in a range of `Image.readOnly`, milestone
3); otherwise the access is refused (fault `noRead` or `noWrite`).
Execute permission is `Image.canExec`, the code range above. A single
unit has no read-only data (`readOnly = []`, the default; the spike's
theorems take `hro : I.readOnly = []`), so there every mapped byte is
readable and writable. A refused write that touches read-only data is a
hardware fault (`hwFault`, so `failHw`), never a guard fault, even when
its span also runs into the guard: `GuardFault` admits a refused write
only if no byte of its span is read-only (`Image.SpanWritable`). Read-only
data lies outside the guard and the stack (`Loaded.readOnly`), but that
disjointness alone does not settle it, since one span can cover read-only
bytes just below `guardLo` and then guard bytes (PR 10, second review;
TargetTests `readOnly_write_not_guard`). Code is not in data memory (the loader assumption below), so
every read or write of a byte of the code is refused, as is every access
that touches the guard or any other unmapped byte. No step maps or unmaps a
byte (`Target/Loaded.lean`), so the mapping is the same throughout a step
and from the loaded state on. Kraken checks an access of `n` bytes at `a`
that does not wrap as the one span `[a, a + n)`, and one that wraps as
`[a, 2^64)` then `[0, …)`; the last byte of the address space is unmapped
(the loader assumption), so the first span of a wrapping access is
refused. Because the permission check comes first, Kraken's own
unmapped-load and unmapped-store faults (`unmappedLoad`, `unmappedStore`)
no longer arise. (Fourteenth review: read and write permission used to be
granted unconditionally, so a refused access was seen only as Kraken's
unmapped-access fault, contrary to PLAN.md, *The target semantics*.)

### The loader assumption (`Loaded I s₀`)

The semantics assumes these facts of the image and of the initial state
`s₀`, which the loader establishes. They are one definition, `X64.Loaded`, and every
theorem about a loaded unit (`compile_correct`, `spike_correct`) takes it
as a hypothesis; it is also a trust assumption (`docs/TRUST.md`).

- **Code is not data:** no byte of any code range `[lo, hi)` is mapped in
  `s₀.data.dmem`, and every `hi < 2^64`.
- **Code ranges apart** (`codeDisjoint`): of every two ranges of the
  list, one's upper endpoint is at or below the other's lower endpoint
  (an empty range too, so an empty range inside another is refused).
- **Guard:** no byte of `[guardLo, stackLo)` is mapped.
- **Stack:** every byte of `[stackLo, top)` is mapped, and `top < 2^64`.
- **Code outside the guard and stack:** for every code range `[lo, hi)`,
  `hi ≤ guardLo` or `top ≤ lo` (endpoint order: an empty range inside
  `[guardLo, top)` fails it too), so
  execute permission never covers a guard byte and no stack access is
  excused as exhaustion at an address the image maps as code.
- **Last byte:** the byte at `2^64 - 1` is not mapped (no access wraps
  around the address space).
- **Read-only data outside the stack** (milestone 3, `readOnly`): every
  read-only range `[lo, hi)` ends at most at `2^47` (in the canonical
  lower half, where `canonical` puts every mapped byte; PR 10's first
  review: it was `2^64`) and lies outside the guard and the stack
  (`hi ≤ guardLo` or `top ≤ lo`), so the stack is writable.
- **Stack alignment** (milestone 3, integration round 3, `stackAlign`):
  `stackLo` and `top` are multiples of 16. The psABI (§3.3.3, *Page
  Size*) allows only power-of-two page sizes between 4KB and 64KB, so the
  stack's lowest mapped byte above the unmapped guard, and the end of its
  mapping, are multiples of 4096; and `%rsp` "is guaranteed to be 16-byte
  aligned at process entry" (§3.4.1, *Initial Stack and Register
  State*), so `top` is aligned also when it is the entry stack pointer.
  The flat layout of the memory bridge asks it of its stack
  (`Bridge.FlatLayout.WF`, `stackLo` and `top`); TargetTests
  `unaligned_stack_not_loaded` checks that an image with `top` off by 8 is
  not loaded.
- **Ordered bounds:** `guardLo ≤ stackLo ≤ top`. (Fourth spike review:
  without it an inverted stack range, `top < stackLo`, satisfied the
  separation condition while executable code lay inside the declared
  guard.)
- **Boundary addresses** (`Boundary`): an intercepted address (the
  address of an external function's label, or of `envRet`) holds no
  instruction directive of the unit; two externals with the same address
  are the same external; no external is at `envRet`'s address; and the
  address of an exported function is not intercepted. These are the
  `Image` invariant that each external has a label at an address of its
  own holding no instruction. For an image of a compiled unit they are a
  theorem (`boundary_of_compile`: every external and `envRet` has a stub,
  a label and one byte, after all the functions' code). (Twentieth
  review: `Loaded` did not require them, so an image marking the exported
  `main` as external was loaded, and the environment's `callIn main` was
  followed at once by `extCall main`; `tinyMis_not_loaded` checks that
  such an image is not loaded.) And the boundary's labels resolve
  (twenty-first review): every external has an address (`extAddr`); if
  some function is exported, `envRet` has an address (`envAddr`), the
  return address `callIn` pushes; and every exported function's label is
  at an address whose directives may be fetched (`entryFetch`: `Fetch`),
  so the unit's first step after `callIn` exists or records a failure.
  Before, `Boundary` constrained only the labels that resolve: an image
  could declare an external with no label, export a function with no
  `envRet` (so `callIn` had no step), or export a function whose label
  was at no instruction (so the state after `callIn` was stuck at once).
  `extNoAddr_not_boundary`, `envNoAddr_not_boundary` and
  `entryNoInstr_not_boundary` (`Spike/TargetTests.lean`) check that such
  images are not loaded. For a compiled unit the new fields are part of
  `boundary_of_compile`, which now takes the code range (`hcode`): the
  stubs give the addresses, and a function's label is followed at once
  by the first instruction of its prologue (`grow`), inside the code.
  Twenty-second review: an intercepted address lies outside the guard and
  the stack, `¬ (guardLo ≤ pc < top)` (`offStack`), and every external
  takes at most six arguments (`arity`). Before, an image could put an
  external's label (or `envRet`'s) in the guard or the stack, where no
  instruction is, so `Boundary.stub` held; a jump there was then
  intercepted by `extCall` (or `retOut`) with no guard check, where it
  should have been a fault or stuck; and an image could declare an
  external of seven or more arguments, at whose address the machine has
  no step, since `extCall` passes the six integer argument registers and
  requires `n ≤ 6`. `extGuard_not_boundary` and `extSeven_not_boundary`
  (`Spike/TargetTests.lean`) check that such images are not loaded. For a
  compiled unit, `boundary_of_compile` shows that every stub is a label
  and one byte inside the code. And it proves the arity bound from the compiler (`externs_le`: code
  generation rejects a call with more than six arguments, `callSeq`).
  `envRet` is treated as every other intercepted address: it is the
  address of a stub in the code, not a sentinel outside the image.
  Twenty-third review: an intercepted address lies inside the code,
  in one of its ranges, `Image.InCode` (`inCode`, replacing `offStack`, which follows
  from it and `codeSep`: `Loaded.offStack` in `Target/Loaded.lean`). With
  only `offStack` an image could still put `envRet` (or an external) at a
  label in mapped non-executable data outside the guard and the stack:
  `callIn` pushed that address and `retOut` accepted a jump there with no
  fetch check, against the stub invariant above. `envData_not_boundary`
  checks that such an image is not loaded (and that `offStack` held
  there, and `retOut` stepped). For a compiled unit the stubs are in the
  code, so `boundary_of_compile` no longer takes `hsep`.
- **Executable extent** (`extent`): the executable's start address plus
  the sum of its directives' sizes is at most `2^47`: no directive's
  address wraps, every byte it occupies lies in the canonical lower half,
  and only a zero-sized directive at its end (a label, say, or empty
  data) may be at `2^47` itself. The executable may extend past
  the code range on either side: a linked program's executable is its
  pieces in address order, and the labels and data directives of its
  data sections give the data labels their addresses, and only an instruction does work when fetched (`Fetch` asks, of the group of directives at `pc`, for an instruction of positive size, every instruction of positive size, every other directive inert, and every directive's extent inside the code range). Tests:
  `edge_extent_inclusive`, `edge_loaded`, `edge_not_loaded`. Until PR 10's first review
  the bound was `codeHi`, which no linked program with data could meet,
  so its loader assumption was vacuous; `fixture_loaded`
  (`Target/LinkTests.lean`) shows a linked program with `.rodata`,
  `.data` and `.bss` that is loaded. Until issue #244 the start address
  also had to be at least `codeLo`, which no lld link with `.rodata`
  below `.text` meets; `fixture_loaded` (`Target/LinkLowTests.lean`)
  shows such a program loaded. Twenty-fourth review: without it an oversized
  directive could wrap a later instruction round the address space onto
  an external's stub; Kraken's `directivesAtAddress` returns only the
  first group of directives at an address (the label and the stub), so
  `Boundary.stub` held and the wrapped instruction was invisible to it.
  `wrapStub_not_loaded` (`Spike/TargetTests.lean`) checks that such an
  image is not loaded (while its boundary holds), and `wrapNop_not_loaded`
  that the eleventh review's `wrapImage`, whose one directive claims
  `2^64` bytes, is no longer loaded either (`Fetch` still refuses that
  directive, `wrapNop_no_step`). For a compiled unit the extent is the
  code range `compile_correct` takes, below `2^47` with the code
  (`extent_of_compile`, `Spike/CodegenProof/Compile.lean`).
- **Referenced labels resolve** (`labels`, `LabelsResolve`): every label
  any directive of the executable references (Kraken's
  `Directive.usedLabels`: the target of a `jcc` or `jrcxz`, a label in a
  relative `jmp` or `call` target, in an immediate, in a displacement or
  in a data `word`) has an address in the image. Twenty-fifth review:
  `Boundary` required only the boundary's own labels to resolve, so a
  `jcc` to a missing internal label passed `Fetch`, and a taken jump made
  `Step.exec` continue at Kraken's opaque `unresolvedLabel` value, an
  address the model does not determine. `missJcc_not_loaded`
  (`Spike/TargetTests.lean`) checks that such an image, fetchable at the
  jump and with its boundary holding, is not loaded. For a compiled unit
  it is a theorem (`labels_of_compile`, `Spike/CodegenProof/Compile.lean`:
  every label the code references is a label of an `ite` or `loop` in the
  same statement, a function of the unit, or an external called, which
  has a stub; `compiles_labels`, `labels_mem_of_compile`).
- **Canonical addresses** (`canonical`, `Canonical`): every code range ends at most at `2^47`,
  `top ≤ 2^47` (so the guard, below `stackLo`, too), and no byte at or
  above `2^47` is mapped: the code, the stack and the data lie in the
  lower canonical half of 48-bit mode, user space. Twenty-fifth review:
  x86-64 raises `#GP` on an access or fetch at a non-canonical address,
  which Kraken's flat 64-bit address space does not model. With this
  premise, and no step mapping a byte (`Loaded.canonical_star`,
  `Target/Loaded.lean`), an access touching a non-canonical byte is
  refused and faults (`failHw`, or the permitted `fault` only when its
  first unmapped byte is in the guard), and a `pc` at or above `2^47`
  fails `Fetch` (outside the code) and is stuck; so wherever the hardware
  faults on a non-canonical address the model fails too, and never
  continues. The model is otherwise a flat address space: it does not
  record a `#GP` as such. `highCode_not_loaded` checks that an image whose
  code is at `2^47`, fetchable there, is not loaded. Every compiled
  fixture uses addresses below `0x20000` and satisfies it directly.

No step maps a byte or unmaps one (`Step.sameDom` in
`Target/Loaded.lean`): a Kraken store to an unmapped byte faults instead of
writing, and the environment's writes and its use of the free stack keep
the same bytes mapped. So code and data stay disjoint in every reachable
state (`Step.code`, `Loaded.code_star`): a store can never change a byte
that instruction fetch reads from `exe`.

States: `run s ctl` (the unit executes), `wait s ctl` (the environment has
control), `fault` (a guard fault: the permitted stack exhaustion), and the
two failed states (`XState.Failed`, seventeenth review): `failHw s f` (the
instruction at `s.pc` raised the hardware fault `f`, which is no
permitted exhaustion) and `unsupported s msg` (Kraken does not model the
instruction at `s.pc`). The failed states record why the unit failed; they
have no step and are neither final nor `fault`, so an execution that
reaches one is `stuck`, which the theorem rules out. `ctl` is the stack of pending boundary
crossings: `ext sv ra` (the unit called out; `sv` holds the callee-saved
registers and `rsp` at the call, `ra` the return address in the slot at
`rsp` at the call) or `env sv` (the environment called in;
`sv` must hold on return).

A `wait` state steps only by an event of the environment (`extRet`,
`callIn`); it has no silent step. So an external function that diverges
without calling back after `extCall` (or never returns in another way,
such as `exit`) has no execution here, and the theorems say nothing about
such environments (the source semantics' `wait` has no silent step
either). They are outside the spike until the external-contract format,
whose contracts can state non-return, lands (PLAN.md, *External
functions* and milestone 3; `docs/TRUST.md`).

Steps:

- **exec.** At a `pc` that is not a boundary label and whose directives
  may be fetched (`Fetch I pc`), take any `next` outcome of
  `Executable.step`. `Fetch I pc` holds when some instruction at `pc` has a
  nonzero size, every instruction at `pc` has a nonzero size, every other
  directive at `pc` is inert as Kraken runs it (`Inert`: Kraken's
  `Directive.interp` of it is its fall-through continuation, on any span,
  data and continuations), and every
  directive at `pc` lies inside the code, its extent computed on natural
  numbers: `lo ≤ pc` and `pc + size ≤ hi` for one code range `[lo, hi)`. Kraken's step runs
  every directive at `pc` in order, each on its span `[pc, pc + size)`, so
  a zero-size instruction executes on the empty span `[pc, pc)`, which
  execute permission grants: a zero-size relative jump by `0` returns to
  `pc`, even when a sized instruction follows it at the same address.
  Zero-size labels and empty data are inert and allowed. Kraken runs the
  directives at `pc` whatever sizes they declare: a nonempty `byteArray`
  (or a `word` of positive width) declared with size zero, before the
  instruction at the same address, is run first and the step is
  `unimplemented`; so `Fetch` asks that every non-instruction there be
  inert as Kraken runs it, not that it have size zero (twenty-first
  review, below). A label (or
  empty data) that claims bytes is not an instruction: Kraken runs it by
  moving on to `pc + size`, so an address holding only such directives
  has no step.
  Kraken checks execute permission on the span `[pc, pc + size)` with the
  end computed modulo `2^64`, so without the check a directive whose size
  is a nonzero multiple of `2^64` (a raw image can declare a NOP of size
  `2^64`) has the empty span `[pc, pc)`, which execute permission grants,
  and its step returns to `pc`: a silent self-loop. With it (and
  every code range ending below `2^64`) every directive at `pc` is shorter than `2^64`, so its
  span does not wrap and is the span execute permission checks. Compiled
  images satisfy it from the layout's code range (`hcode` of
  `compile_correct`). (Eleventh spike review: `exec` and `guard` required
  only a sized directive, and the wrapped NOP satisfied `Loaded` and
  stepped to itself; `wrapNop_no_step` in `Spike/TargetTests.lean` checks
  that it now has no step; since the twenty-fourth review `Loaded.extent`
  also excludes the image, `wrapNop_not_loaded`. Twelfth review: `Fetch` asked for some sized
  directive at `pc`, not that the instructions there be sized, and a
  zero-size jump before a one-byte NOP satisfied `Loaded` and stepped to
  itself; `jmp0_no_step` checks that it now has no step. Compiled images
  satisfy the new conjunct because every laid-out instruction is sized,
  `instrSize_pos` of Kraken's layouts. Thirteenth review: the sized
  directive at `pc` could be any directive, and a one-byte label at
  `0x1000` before a NOP at `0x1001` satisfied `Loaded` and stepped
  silently from the label to the NOP; `sizedLabel_no_step` checks that it
  now has no step. Compiled images satisfy it because the code proof
  fetches only at the address of a laid-out instruction, which is sized.
  Twenty-first review: `Fetch` did not look at the directives before the
  instruction, and a one-byte `byteArray` declared with size zero before
  a NOP at `0x1000` satisfied `Loaded` and `Fetch`, while Kraken's step
  ran the data and returned `unimplemented`, so the machine stepped to
  `unsupported`, not to the NOP; `zData_no_step` checks that it now has no
  step. Compiled images satisfy the new conjunct because the directives
  before a laid-out instruction at its address are laid out with size
  zero, and Kraken's layout gives a `byteArray` its length and a `word`
  its width, so they are labels, empty data or empty words, all inert
  (`inert_of_size_zero`, in `fetch_at`).)
- **guard.** At a `pc` as for **exec**, a refused read or write (`noRead`,
  `noWrite`) whose first unmapped byte is in the guard, by a stack access,
  steps to `fault` (`GuardFault I m`, `m` the memory at the start of the
  step). The first unmapped byte of the refused span `[lower, upper)` is
  the least `a` with `lower ≤ a < upper` not mapped in `m`
  (`FirstUnmappedInGuard`); so an access that starts in mapped memory just
  below `guardLo` and runs into the guard is a guard fault, and one whose
  first unmapped byte lies outside the guard is not. A refused write
  qualifies only if no byte of its span is read-only
  (`Image.SpanWritable`): one that touches read-only data is forbidden
  before it reaches the guard, so it is a hardware fault. This is the only permitted fault.
  Stack exhaustion must be witnessed by an actual stack access or probe
  (PLAN.md, *Finite stack*), so `StackFaultAt I pc r f` (`r` the
  registers at the start of the step) requires, of every instruction at
  `pc`, that the faulting access is a stack access: either the instruction
  is a stack access whatever it touches (`StackInstrAt I r p`, `p` the
  instruction's span `[pc, pc + size)` as Kraken runs it): an operation
  that accesses memory, implicitly on the stack (`push`, `pop`, `call`,
  `ret`) or through at least one memory operand, and every one of whose
  memory operands is based on `rsp` (`StackOp`, `OnStack`), each memory
  operand addressing the stack slot it names (`StackAddr`): the address
  Kraken accesses for it, at the instruction's address size, is
  `rsp + disp` at the 64-bit address size (the address of the operand
  without its index, untruncated). For a bit test with a register bit
  index (`bt`, `bts`, `btr` or `btc [m], r`) Kraken accesses the
  word holding bit `r` counted from `m`: it adds to the operand's address
  the word offset `Operation.wordOffset` (`r`, signed, divided by the
  operand width in bits rounded down, times its width in bytes), modulo
  the address size, before the zero extension (`opAddrOff`); every other
  operation has word offset `0`. The address is Kraken's
  (`opAddr`: `AddrExpr.interp` at the address size, which takes the low
  bits of the base and index registers, adds the scaled index and the
  displacement and truncates the sum, zero-extended to 64 bits as Kraken's
  loads and stores do), computed with
  the registers Kraken uses (`Operation.accessRegs`: `pop` addresses its
  destination after incrementing `rsp`, every other operation before it
  changes a register). The condition is on the address, not the syntax:
  it is an equality of the final address with the index-free, untruncated
  64-bit baseline `rsp + disp`, so the index, the word offset and the
  truncation may cancel (with `rcx = 1` and `rdx = -1`,
  `btc qword [rsp + rcx*8 - 8], rdx` adds `8` for the index and `-8` for
  the word offset, and accesses `rsp - 8`). `StackAddr` uses the base
  register in both calculations and places no restriction on which
  register it is (`[rbx + 8]` satisfies it at the 64-bit address size,
  with no index and a zero word offset); the base `rsp` comes from
  `OnStack`.
  At the 64-bit address size, for an operand without an index and an
  operation without a word-offset register (`Operation.offsetReg`), it
  always holds, and `StackInstrAt` is `StackInstr` (`StackInstr.at`). So
  `movzx rax, byte [esp - 8]` with `rsp = 0x11000` reads the stack slot
  `[rsp - 8]` and is a stack access; with `rsp = 0x1_0001_1000` the
  truncated address `0x10FF8` is another byte than `rsp - 8` and it is
  not. Likewise `movzx rax, byte [rsp + rcx*8 - 8]` is a stack access
  when `rcx * 8` is `0` modulo `2^64` (for `rcx = 0` it reads the byte of
  `[rsp - 8]`), and not when the index moves the address (`rcx = -1`
  reads `rsp - 16`). And `btc qword [rsp - 8], rcx` is a stack access
  when the bit lies in the word at `rsp - 8` (`0 ≤ rcx < 64`: it accesses
  the bytes `btc qword [rsp - 8], 0` does), and not when the word offset
  moves the address (`rcx = 64` accesses `rsp`). At a narrower address
  size the same equality of final addresses decides
  (`X64.StackAddr`, the offset added at the address size by
  `X64.opAddrOff`): `bt dword [esp - 8], ecx` is a stack access exactly
  when the 64-bit baseline `rsp - 8` lies below `2^32` and
  `0 ≤ ecx < 32`. The base must be `rsp`: an explicit access through another
  register (`[rbx]` with `rbx` pointing into the guard) is never a stack
  access, whatever its address, since no stack access of the unit
  witnesses it (an instruction's implicit stack access is classified on
  its own: the return-address push of `call [rax]` is one,
  `ImplicitStackFault` below). This holds whatever the operation:
  `mov`, `movzx`, `movsx`, `add`, `sub`, `and`, `cmp`, `test`, `xchg`,
  `inc`, the shifts, the bit tests, `push [m]`, `pop [m]`, `call [m]` and
  `jmp [m]` (the target is loaded from the stack), the AVX moves, and so
  on.
  `Operation.memOperands` lists each of Kraken's operations' memory
  operands, read off Kraken's `Operation.interp`; an operation that also
  accesses memory away from its operands, other than the recognised
  implicit stack accesses of `push`, `pop`, `call` and `ret` (a bit
  test's register-index displacement is part of its explicit operand's
  access), is never a stack access this way:
  `movs` and `stos` (through `rsi` and `rdi`), and `leave` (which reads
  at `rbp`). The bit tests `bt`, `bts`, `btr` and `btc` with a register
  bit index access their operand displaced by the word offset. `lea` and
  `prefetch` access no memory. A memory
  operand is on the stack when its base is `rsp` and it has no segment
  override, even one whose segment base is zero (`X64.OnStack`; any index and
  displacement, and `StackAddr` then checks the address); or the fault is that of the instruction's
  implicit stack access (`ImplicitStackFault`), at any address size and
  whatever the explicit operand (the implicit access uses all of `rsp`; the
  address size governs only the explicit operand):
  - `push` of `n` bytes: a refused write of the span starting at `rsp - n`;
  - `call`: a refused write of the span starting at `rsp - 8` (the return
    address);
  - `pop`: a refused read of the span starting at `rsp`;
  - `ret`: a refused read of the span starting at `rsp` (Kraken loads the
    eight-byte return address from all of `rsp` whatever the address size);

  these are the implicit stack accesses `ImplicitStackFault` recognises
  (Kraken models no `enter`; it models `leave`, whose implicit load is
  at `rbp`,
  not `rsp`, and which `Operation.memOperands` excludes, so its fault is
  never a stack access; `movs` and `stos` address through `rsi`/`rdi`,
  not the stack);

  where `rsp` is its value before the instruction. The fault's kind (read
  or write) and the start of its span identify the access, so for `call [rax]` a
  fault of the return-address push is a stack access while a fault of the
  load of `[rax]` is not, and likewise for the explicit operand of
  `push [m]` (a load) and `pop [m]` (a store). (Fourth spike review: the
  whole instruction used to be classified, so `call [rax]` with `[rax]`
  mapped and `rsp - 8` in the guard was stuck. Sixth spike review: `ret`
  had no implicit case, so `ret` at the 32-bit address size whose
  return-address load hit the guard was stuck. Seventh spike review:
  `call [rsp - 8]` with `rsp` at `stackLo`, whose target load from the
  stack hit the guard, was stuck, because `StackOp` had no memory form of
  `call`; it and `jmp [m]` with `m` on the stack are now stack accesses,
  which closes the class: every form of `push`, `pop`, `call` and `jmp`
  whose memory accesses are all on the stack is one. Fifteenth spike
  review: `movzx rax, byte [rsp - 8]` with `rsp` at `stackLo`, whose load
  hit the guard, was stuck, because among the operations with memory
  operands `StackOp` listed only `mov`, `cmp` and `test`; it now treats
  every operation alike (`movzxGuard_faults`, `addGuard_faults`,
  `movzxRbx_stuck` in `Spike/TargetTests.lean`). Sixteenth spike review:
  `movzx rax, byte [esp - 8]` with `rsp` at `stackLo`, which reads the
  same byte as the `rsp` form, was stuck, because `StackInstr` refused
  every explicit operand at an address size below 64 bits; it is now a
  stack access exactly when the truncation does not move the address
  (`movzxEspGuard_faults`, `movzxEspMoved_stuck`, `popEsp_accessRegs`).
  Seventeenth spike review: `movzx rax, byte [rsp + rcx*8 - 8]` with
  `rsp` at `stackLo` and `rcx = 0`, which reads the same byte as
  `[rsp - 8]`, was stuck, because `OnStack` refused every indexed operand;
  the condition is now on Kraken's address (`StackAddr`;
  `movzxIdxGuard_faults`, `movzxIdxMoved_fails`). Eighteenth spike
  review: `btc qword [rsp - 8], rcx` with `rsp` at `stackLo` and
  `rcx = 0`, which accesses the same eight guard bytes as
  `btc qword [rsp - 8], 0`, went to `failHw`, because
  `Operation.memOperands` gave the register form of `btc` no operand
  (`none`); it now lists the operand, and `StackAddr` checks the address
  displaced by the word offset (`btcGuard_faults`, `btcMoved_fails`).) An access refused in
  the guard by any other instruction or operand (for example a load
  through another register) is a failure (**hwFault**, below), as is any
  refused access outside the guard, including a read or write of the code
  (`guardRead_denied`, `codeRead_denied` in `Spike/TargetTests.lean`). The generator's probe
  `cmp byte [rsp], 0` and its `call`s qualify.
- **hwFault.** At a `pc` as for **exec**, a fault outcome `f` that is not
  a permitted guard fault (not `GuardFault I m f ∧ StackFaultAt I pc r f`)
  steps silently to `failHw s f`: a divide error, a general-protection or
  alignment fault, a refused access outside the guard or not by a stack
  access. The step is silent, so the trace is the one at
  `run s ctl`, and `failHw` has no step and is not final: the execution is
  `stuck`, as it was when the machine had no step here, but the reason is
  recorded in the state, and it is never `fault` (`divZero_failHw`).
  A refused fetch is not among these outcomes (twenty-fourth review).
  `hwFault`, like **exec**, requires `Fetch`, which puts every directive
  at `pc` inside one code range, its extent computed on natural numbers;
  with the loader's `Loaded.codeHi` (every code range ends below `2^64`)
  no such directive wraps, so `Image.canExec` grants each of their
  fetches and Kraken's step never
  yields the `noExec` fault there. At a `pc` that is not intercepted and
  whose directives are not all inside the code (a jump to mapped data,
  say), `Fetch` fails and no rule applies: the machine is stuck where it
  is, with no `failHw` step and no reason recorded. The `noExec` outcome
  belongs to the standalone lifting `Out` alone: under a permission that
  refuses a fetch, an execute check has only that outcome
  (`exec_refused`), as a read or write permission denial has only
  `noRead` or `noWrite`; those two do reach `hwFault` (or `guard`),
  since `Fetch` constrains only the fetch.
- **unimpl.** At a `pc` as for **exec**, an `unimplemented msg` outcome
  steps silently to `unsupported s msg`, a failed state apart from
  `failHw` (`unimpl_unsupported`). By inspection of Kraken, no
  instruction reaches this outcome under `Fetch` and the mapping's
  permissions: Kraken reports it for data directives that execution
  reaches (which `Fetch` excludes: every directive at `pc` but the
  instruction is inert, `Inert`)
  and for AVX loads and stores of unmapped bytes (which the permission
  check refuses first). The rule keeps the reason should another Kraken
  version add such outcomes. (Seventeenth spike review: both kinds of
  failure used to leave the machine without a step, so a divide error and
  an unimplemented instruction were the same `stuck`, with no reason
  recorded.)
- **extCall.** At the label of external `g` with `n ≤ 6` arguments
  (every external of a loaded image has at most six, `Boundary.arity`), with
  `rsp + 8 ≡ 0 (mod 16)`, the return address's slot mapped (the eight
  bytes at `rsp`, `load64 dmem rsp` defined; every mapped byte is readable)
  and inside the stack (`stackLo ≤ rsp` and `rsp + 8 ≤ top`)
  and the direction flag clear: emit
  `extCall g [rdi, rsi, rdx, rcx, r8, r9].take n` and wait, saving the
  return address `ra = load64 dmem rsp` in the pending `ext` frame. An unmapped
  return slot leaves the machine stuck rather than faulting: the
  environment's code is not modelled, so no access of the unit's witnesses
  exhaustion there, and a fault must be witnessed by one (PLAN.md,
  *Finite stack*); a `call` that pushed the return address would itself
  have faulted first, so reaching the label with an unmapped slot is a
  broken calling convention. (Seventh spike review: `extCall` used to be
  emitted with `rsp` in unmapped memory; only `extRet` noticed.) The slot
  must lie in `[stackLo, top)` because the call's `rsp + 8` bounds the free
  stack while the environment has control: the `extRet` response and any
  `callIn` before it may change the bytes in `[stackLo, rsp + 8)`, so an `rsp`
  above `top` (over mapped data such as globals) would let the environment
  silently change those bytes. A call at such an `rsp` is a broken calling
  convention and is stuck. (Ninth spike review: `extCall` used to accept
  any aligned `rsp` whose slot was mapped. With it, every bound on the free
  stack, the end of the pending call's return slot or `top`, is at most `top`, so the
  free stack of `extRet` and of `callIn` is always inside the stack.)
- **extRet v accesses.** The free stack below the call's `rsp + 8` may hold
  anything (same bytes mapped); then the accesses, an ordered list of
  `read a v` and `write a v`, are applied in order (`Accesses`): a read
  must see the mapped byte as left by the earlier writes, a write must hit
  a mapped byte. (Third spike review: responses used to carry a list of
  reads, checked before, and a list of writes, applied after, which could
  not record an environment that writes a byte and reads it back; the free
  stack use still comes before the accesses.) `rax = v`;
  `rbx, rbp, r12–r15` as at the call; `rsp` the call's plus 8; `pc` is
  the return address `ra` saved at the call; every other register, flag
  and vector register is any value; the direction flag is clear. The
  return slot (the eight bytes at the call's `rsp`) may hold anything
  afterwards: it is part of the free stack of the return, which ends at
  the call's `rsp + 8` (`EnvMem I (sv.rsp + 8)`), and it is below the
  `rsp` the return leaves, so it is dead. The SysV callee returns through
  the address its caller pushed (psABI §3.2), but it may do so by popping
  the address, reusing the slot and jumping to the address, so the slot's
  bytes say nothing about the return. The machine resumes at the saved
  `ra`, never at the address left in the slot, which would let the
  environment send control anywhere in the unit. (Eighth spike review:
  `extRet` used to load the return address after the environment's
  writes, so a response that rewrote the slot resumed at the rewritten
  address. From the eighth to the twenty-second review the slot had to
  still hold `ra` after the accesses, and a response that changed it had
  no `extRet` step: an assumption about the environment the convention
  does not make. Now the slot is free (`extRet_slot_reused`: a response
  that leaves another byte there, unlisted or by a listed write, returns
  to `ra`). The compiled code never reads the slot after the return; the
  flat machine already let the environment change it, as part of its
  free stack below the frame's `sp`, so the proof needed no new fact. A
  listed access to the slot, like any listed access outside the memory
  shared with the environment, is a contract violation in the source; the
  environment's own reuse of the slot is the unlisted change.)
- **callIn f args accesses.** For exported `f`, when no `env` frame is
  on top: free stack and accesses as above, with the free stack below the bound
  (`bound`: the end of the pending call's return slot, its `rsp + 8`, or
  `top`); the environment's `rsp` is any value with
  `rsp + 8 ≡ 0 (mod 16)`, `stackLo ≤ rsp` and `rsp + 8 ≤` bound, the
  return address `envRet` at `[rsp]`; the argument registers hold `args`;
  every other register is any value. Inside an external call the
  callback's return slot may be the call's own: the callee may pop the
  return address (as `extRet` allows) and then make an ABI-aligned call
  in, whose `call` pushes into the vacated slot, so `rsp` may be the
  call's `rsp` (`callIn_vacated_slot`). (Twenty-third review: the bound
  was the call's `rsp`, so the callback's whole return slot had to lie
  below it, and that call in had no step, although `extRet` already
  counted the slot as the environment's. The flat machine follows: a
  pending call's return address is no longer reserved, only its
  alignment pad `[frameBase sp, sp)`, and the environment may call in at
  or below `frameBase sp`, `Flat.envTop`; before, the 16 bytes below
  `sp` were reserved and the bound was `sp - 16`.)
- **retOut.** At `envRet`, if the callee-saved registers and `rsp` are as
  the environment left them and the direction flag is clear: emit
  `retOut rax` and wait. With the direction flag set there is no `retOut`
  step (`retOut_needs_df_clear`), as there is no `extCall` step with it
  set (`extCall_needs_df_clear`); the SysV ABI requires the flag clear at
  calls and returns. (Twentieth review: neither check had a test.)

A fault that is not a permitted exhaustion (including a guard access by
an instruction that is not a stack access) reaches `failHw`, and an
unimplemented outcome `unsupported`; both are stuck. A fetch that
execute permission would refuse is not such a fault (twenty-fifth
review, correcting this summary to match **hwFault**): every rule that
runs Kraken's step requires `Fetch`, under which `Image.canExec` grants
every fetch at `pc`, so a `pc` outside the code (a jump to mapped data,
say) has no step at all, with no fault recorded; the `noExec` outcome
belongs to the standalone lifting `Out` alone (`exec_refused`). Anything
else leaves the machine stuck where it is: `pc`
at an address with no sized instruction (only labels or data, whatever
their sizes, or no directive), an instruction at `pc` without a size, a
directive at `pc` that does not lie inside the code (`Fetch`), a broken
calling convention. A
directive whose extent leaves the code is stuck rather than a fault: the
only fault outcome is a witnessed stack exhaustion, which the theorem
permits, whereas such a directive is a malformed image that the compiler
must never produce, and a stuck state is what the theorem rules out.

Stuck target states count against the compiler, but `Beh.Improves` alone
does not exclude them: it accepts a target `.stuck tr` when the source
behaviour is the same `.stuck tr`, or when the source reaches UB or an
environment contract violation (`envBad`) after a prefix of `tr`. The
guarantee is `EndToEnd.spike_no_stuck`: under the hypotheses of
`spike_correct` (a successful compilation, the image laid out from its
output with its code inside one code range, `Loaded I s₀`, the initial
memories related), every machine behaviour is permitted by a source
behaviour that is not `.stuck` (the source never gets stuck), so a machine
behaviour `.stuck tr` is possible only when the source reaches UB or an
environment contract violation after a prefix of `tr` (`BadAfter`).

The final states are `wait s []`: the environment has control and no call
is pending.

## Linked programs (milestone 3, `Target/X64/Link.lean`)

Design notes: `docs/design/LINKING.md`. A linked program is again one
`Image`, so `X64.Step` is unchanged: only where the boundary's labels lie
changes.

**Pieces and components.** A `Piece` is one placed input section, or
storage the link with commons generates for a common allocation
(`Link.commonPiecesFor`: our prefix and the foreign rest): its
kind (`SecKind`: `.text`, `.rodata`, `.data`, `.bss`), its load address
`base`, and its laid-out directives (`Kraken.Sized Directive`). A
`Component` is one of our compiled units (`foreign = false`) or a foreign
object, with its pieces and its global and weak symbol definitions
(`SymDef`: name, weak, function or object, size, and for a foreign
function our units may call its number of integer arguments, from its
contract, and its form: `regular`, with storage or code in the
component's sections, or `common align`, a common request (`.comm`,
`SHN_COMMON`) whose storage the linker allocates; `Link.link` reads
every definition as regular, `Link.linkWith` resolves common requests,
docs/design/COMMONS.md). Our units' pieces are their Kraken directives. A foreign
piece is opaque (`opaquePiece`): the labels of its symbols, and between
them `blank n`, an empty `byteArray` claiming `n` bytes, which Kraken runs
as a no-op and `Fetch` refuses (no instruction): foreign code is the
environment, entered only at a foreign function's label, where `extCall`
intercepts it. Well-formedness enforces it (`notOpaque`, PR 10's first
review): a foreign piece holding anything but labels and empty
`byteArray`s does not link, so no foreign instruction, which the
linked-image check never compares with the image, can be fetched
(`foreign_instr`). Since a foreign piece holds no reference, a foreign
component's `mentions` and `refs` are empty; metadata on the non-local
names its objects name and do not define is kept apart, in
`Component.extSyms` (default `[]`), filled by the rule of the reader that
built the component (docs/TRUST.md, *A foreign component's external
names*). No step reads it, and no current correctness statement uses a
foreign component's value: it is for the planned joint statement of an
executable with `libc.so`.

**One base per section** (lane E6). `Obj.component o bases` places the
`i`-th section of a compiled unit at `bases[i]` and drops the sections
past the end of `bases` (`List.zip`), so a short list links a unit
without some of its code. The statements' link premise
(`Main.LinkedFrom`, and `EmitCorrectStatement` with it) asks for exactly one base per section (`b.length =
o.sections.length`), as the driver supplies (each section's placement is
read from its start label, *The linked-image check* below). Tests:
`Proof/Emit/Tests.lean` (a short list drops a section); mutation
`main-e6-bases-per-section` (killed in `Chain.refines`).

**Aligned sections** (integration round 3). Emission aligns each object
relative to its section's start (`.align`, `emitGlobal`) and records the
section's alignment, the largest of its objects' (`ObjSection.align`,
`secAlign`; every defined object's alignment is a power of two,
`unitChecks`' `globalAlignOk`). `LinkedFrom` therefore also asks each
section's base to be a multiple of its alignment (`base % s.align = 0`):
the linker places an input section at a multiple of its `sh_addralign`,
which the assembler sets from the section's `.align` directives. The
premise is checked on real images: the driver reads the bases from the
produced image and the linked-image check rejects a misaligned one
(`LinkCheck.alignErrors` of `Obj.placements objs bases`;
`Main.basesAligned_of_alignErrors`). With it our defined objects are
aligned in the linked program (`Proof.Emit.linked_global_aligned`).
Tests: LinkTests `misaligned_section_rejected`, Proof/Emit/Tests
`secAlign_cases`, `global_align_cases`; mutations `main-bases-aligned`,
`linkcheck-align-unchecked`.

**Resolution** (`link cs envRet`). Every name has at most one strong
definition (`multiplyDefined`); a reference binds to the strong one, else
the first weak one in link order (`winner`); every name one of our units
mentions and does not define has a definition (`undefinedRef`). A losing
definition is preempted: its label is erased (`erase`), so the name
resolves to the winner everywhere. Every definition names a label of its
component (`defNotLabel`); for an executable (`link cs envRet`, the
default profile `.exe`) the environment's return label is a label of a
foreign `.text` piece (`envRet`), while a shared object's link
(`link cs envRet .lib`) asks for none and takes a fresh label that
resolves nowhere (`freshLabel`); every foreign function one of our
units refers to has an ABI arity (`noArity`, PR 10's fourth review: it
is otherwise no external of the image, and a call of it gets stuck;
every name a unit mentions counts, its own weak functions included,
since a foreign definition may win: PR 18's third review); no
object one of our units may modify (`Component.writable`: those it
defines or declares that are not read-only, `Obj.writable`) overlaps the
`.rodata` range of a loaded object (`readOnlyObject`, lane E6;
`Linked.readOnlyObjects`): a store the source permits to
a non-`const` object (C17 6.7.3p7 (N1570's p6); a declaration and its definition have
one type, 6.2.7p2) must not fault, so a link where such an object's
extent meets such a range fails (`link`'s `.rodata` check; this check comes first, whatever `PT_GNU_RELRO` ranges cover the same bytes).
The ranges are those `Linked.toImage` maps read-only, one for each
loaded object with `.rodata` pieces (`Linked.hulls .rodata`), not one
hull over all the pieces: when the executable and a library mapped above
it both have `.rodata`, the executable's `.data` lies between the two
ranges, and the objects our units may modify there pass this check
(B(iv)a). A link of one object, every link of today's components, is
checked against its one `.rodata` hull, if it has `.rodata`
(`Proof.Emit.readOnlyObjects_of_const`).
A `PT_GNU_RELRO` range alone leaves an otherwise successful link
successful: a candidate range meeting a byte of the resolved, nonempty
extent of such a declaration is dropped (`Linked.relroKept`,
`relro_over_writable_dropped`), and the full image check then refuses
the file (`Problem.relroDropped`). A `const`
declaration is no entry (lowering marks it read-only, Integration A), so
it links against foreign `.rodata`. Tests: `Target/LinkTests.lean`
(`writable_outside_rodata`, `writable_in_rodata_rejected`,
`writable_foreign_rodata_rejected`, `writable_foreign_unchecked`,
`two_object_writable_links`, `two_object_own_rodata_rejected`);
mutations `link-e6-readonly-object` and `link-roobj-one-hull`.
A component may carry candidate GOT slots (`Component.gotSlots`, #859,
docs/design/CODE-MODELS.md section 11). These are metadata: each is a
claimed name and a claimed address of an 8-byte slot. G2a checks no
import, relocation or reference behind the claim. The image reader that
will fill the field checks those. The link keeps a candidate in its GOT
(`Linked.got`, `gotKept`, in link order) only when all of these hold
(`Component.gotSlotBad`):
- its component is foreign;
- it lies inside one of that component's own `.data` pieces, a single
  piece as given;
- it meets no other candidate slot that reaches `gotKept`, kept or not;
- it is the only candidate for its name;
- its name is neither a definition row (`Component.defs`) nor a label
  of our units.

A candidate that breaks any rule is dropped, not refused: it adds no
link error, so a link that is otherwise valid succeeds without it. A
rule involving two candidates (two that meet, or two for one name) drops
both, never only the later one. As a result, the kept slots of a
successful link are for distinct names and pairwise apart:
`LinkWithFacts.gotKept_pairwise` proves this from the rules and does not
assume it. G2a attaches no memory claim to any slot, kept or dropped.
The 8 bytes at a dropped candidate's address (whether they fall in its
piece's data, our data, code, or no piece) stay under the ordinary rules
of pieces and the loader, as do the bytes of the name it is for, and the
slot metadata adds no premise about either. This stays sound
when the GOT is read (later G2 PRs) because only kept slots will carry
the loaded-address premise, and a retained GOT load will need a kept
slot for its name (a reference relaxed to the address of a name the
image defines needs none). For now `Linked.wfErrors` refuses every
`.got` operand (`modifier`, when the link reaches that check), whether
or not its name has a kept slot. A slot defines nothing: when no
component has a definition row for the name of an external reference
of one of our units, that reference also gets `undefinedRef`, slot or
not. In the joint link (`Main.dynComps`), slot names are renamed with
the image's other names (`renameComp`). A candidate whose name as
written holds a `$` is not renamed but listed twice. Such a spelling
could be another image's qualified private name, so the clash rule
drops it, together with any candidate of that name. Its range still
reaches `gotKept`, so a candidate it meets is dropped too. Dropping rather than
refusing keeps Theorem 1's totality, whose foreign components
(`ForeignFor`) say nothing of slots. The link also sets
`Linked.fixedLoad` when any component has `Component.fixedLoad`
(`cs.any`). Nothing reads that flag yet. With no candidate slots the
GOT is empty (`LinkWithFacts.gotKept_eq_nil`). With, in addition, no
component's `fixedLoad` set, the flag is `false`
(`LinkWithFacts.linkWith_got_free`). Tests: `Target/LinkTests.lean`
(`got_slots_kept`, `got_fixedLoad_any`, `got_slot_outside_data_dropped`,
`got_slot_overlap_dropped`, `got_slot_twice_dropped`,
`got_slot_ours_dropped`, `got_slot_renamed`,
`got_ref_dropped_slot_rejected`, `Commons.got_slot_common`). The result is a `Linked` program: the
pieces sorted by address, the externals (foreign functions with an arity
that won), the exported functions (our functions that won), `envRet` and
the symbol table (the winners).

**Loaded objects** (`Linked.imageErrors`, the loader assumption's
`LinkLoaded.images`; not checked by `Link.link`): `Piece.image` numbers
the loaded objects in load order (`0` the executable, then the shared
libraries in lookup order, as `C.LinkImages` numbers images), whatever
their addresses, so a library may lie below the executable
(`lib_below_exe`). In address order the pieces of each object form one
run: once a run of an object ends, no later piece is of it
(`images_interleaved`; the linked-image check refuses a supplied linked
model that fails it, `ImageCheck.imageRunProblems`, through
`imageProblems` and the driver's `imageProblemsFast`,
`image_runs_checked`; the driver today builds its model from one ELF
file and does not yet combine an executable with its libraries). A static link,
all of object `0`, meets it (`ImageRuns.imageErrors_of_image0`).

**Well-formedness** (`Linked.wfErrors`, part of the loader assumption):
each piece, empty or not, starts at or after the previous one's
exclusive end, and the pieces of one loaded object (`Piece.image`) consecutive in address
order come in section order (`SecKind.rank`:
`.text` and `.rodata` share a rank, so their pieces may come in any
order, interleaved too, then `.data`, `.bss`; the image check still
refuses any non-executable section meeting the code range,
`LinkCheck.codeUnmappedOk`); the pieces end at most at `2^47` (`tooHigh`; it was
`2^64` until PR 10's first review; the kept `PT_GNU_RELRO` ranges are
not bounded here: that every read-only range `(lo, hi)` has `hi ≤ 2^47`
and `(hi ≤ guardLo ∨ top ≤ lo)` is `X64.Loaded.readOnly`'s, part of the
loader premise); no label is defined twice
(local labels and static symbols of different units have distinct names);
instructions only in `.text`; `.bss` only labels and zero fill; foreign
pieces opaque (`notOpaque`); every external has at most six fixed
INTEGER-class parameters (its arity, `SymDef.arity`). The bound is on the
fixed parameters, not on the arguments of a call: a variadic call can pass
more (`sink(0, 1, …, 8)` to `void sink(int, ...)` passes nine); no directive uses a relocation modifier (`modifier`: a
`sym@MOD` such as `call helper@PLT` or a `counter@tpoff` word; PR 10's
third review). Kraken's `usedLabels` omits modified symbols, so
`Loaded.labels` does not catch them, and since `Linked.exe` resolves no
modifier Kraken would use its unresolved-symbol fallback.

**The executable** (`Linked.exe`): the pieces' directives in address
order, gaps `blank`, starting at the first piece. It may extend past the
code range on either side (lld puts `.rodata` below `.text`): of the
data pieces' directives only zero-sized inert ones (labels, empty data)
may be in a group `Fetch` admits; their bytes are data
memory (`InitMem`), and `Loaded.extent` bounds the executable by `2^47`,
not by the code range. Kraken resolves labels
within it (`addr_eq`: `exe.labels.label? l = Linked.addr l`, computed
structurally); no relocation modifier is resolved (no GOT, PLT or TLS).

**The link model** (`Linked.model`, the asm library's `LinkModel`):
nothing indirect (`pre = false`: the static link unit is the whole
executable), every name binds to its label's address, no GOT slots, PLT
entries or TLS blocks, and no name `inUnit` or `localBound` (the
defaults, so the loader assumptions `Wf.sel_inUnit` and `Wf.lookup` of
lean-verified-asm hold vacuously). `model_wf` (`LinkModel.Wf`) and `model_place` (the
layout's labels are the definitions, the hypothesis of the asm library's
lowering theorems) hold.

**The image** (`Linked.toImage st`): `exe`; externals `externs`; exported
`exported`; `envRet`; the code ranges are the `.text` hulls of the loaded
objects (`Linked.hulls .text`: for each object, `Piece.image`, with text,
its first text piece to the end of its last; one range for a single-image
link, none for a link with no text); `readOnly` is the `.rodata` hulls
of the objects with `.rodata` pieces, and the nonempty intervals the
link keeps of the components' `Component.relro` (`Linked.relro`: kept
only where they meet no other component's piece and no object our
units may modify, `Linked.relroKept`; none for our units). The check's
foreign component gets in `Component.relro` the nonempty ranges of the
file's candidate `PT_GNU_RELRO` headers, rounded to pages
as glibc rounds them (`ImageCheck.relroRanges`; the check refuses a dynamically loaded file with more than one
header), and the full check requires each to survive the link; that
correspondence is the image check's, not the link's, which takes any
intervals. The guard and stack are the loader's `Stack`.

**Data** (`Linked.dirBytes`, `InitMem`). The bytes of our units' data
directives: a `byteArray`'s bytes (an empty one claiming `n` bytes is
zero fill); a data word's value, by the asm library's word shapes and
relocation arithmetic (`wordBytes`: constant, label difference, or
`S + A` / `S + A − P` by `Fixup.value`, failing on overflow). `InitMem L
mem`: every byte of every piece outside `.text` is mapped; our `.rodata`
and `.data` hold their directives' bytes; our `.bss` is zero; foreign data
is mapped with any contents.

**The loader assumption** (`LinkLoaded L st s₀`): `L.wfErrors = []`,
`Loaded (L.toImage st) s₀`, `InitMem L (byte s₀.data.dmem)`, and
(`pieces`, integration round 3) every piece lies above address 0 and
outside the guard and the stack (`0 < p.base`, and `p.hi ≤ guardLo` or
`top ≤ p.base`): the loader maps the program's segments apart from the
stack (psABI §3.3.2, *Virtual Address Space*: "Processes begin with three
logical segments, commonly called text, data, and stack") and nothing at
0 (§3.3.4, *Virtual Address Assignments*: "a process should not expect
0x0 to be a valid address"; its conventional arrangement leaves 0
unmapped). `Loaded` said so of the code (`codeSep`) and the read-only
data (`readOnly`) only; the layout's symbol fields need it of every
piece. The static half, no piece at 0, the linked-image check verifies
(`ImageCheck.zeroPieceProblems`, carried by `checkFile_nil`; PR 21's
third review: `ld -Ttext=0` puts the startup code's `.text` at 0,
`tests/link-image.sh`). `atZero_not_loaded`, `onStack_not_loaded`. It is
satisfiable for a program with data: `fixture_loaded`
(`Target/LinkTests.lean`) proves it for the test fixture, with the stack
and the image's data sections mapped.

**A single unit** (`Linked.single`): one `.text` piece holding the
unit's code with its stubs. Its executable is the unit's laid-out code
(`single_exe`), its code range the code (`single_code`), and it has no
read-only data (`single_readOnly`), so `compile_correct` and
`spike_correct` are the case of a linked program with one unit
(`compile_correct_single`, `spike_correct_single` in
`Spike/LinkedSingle.lean`).

**Separate compilation** (`SepCompCorrect`): the statement shape of the
primary theorem, with the source side as parameters (the compiler, the
semantics of linked sources with foreign specifications, the relation
`Meets` of a foreign object to its specification, and the relation of
initial states): compiled units linked with foreign objects that meet
their specifications, under `LinkLoaded`, refine the linked sources.
Calls between linked components are Kraken steps and leave no event; the
traces are the boundary's (`extCall`, `extRet`, `callIn`, `retOut`).

### The linked-image check (`Target/LinkCheck.lean`)

`check L R` compares a produced image `R` (`RawImage`: allocated
sections with their flags and bytes, global and weak symbols, and the
localised definitions of a shared object or a dynamically linked
executable, and the dynamic definitions and PLT entries the reader adds,
`Elf.File.rawSymbols`) with `L`:
no overlapping sections, none writable and executable, no data mapped in
the code range, each nonempty section inside the hull of its
`RawSection.kind` (`check` sees no program header, and a page
that the loader makes read-only after relocation, usually in a writable
segment, is the full check's separate `PT_GNU_RELRO` path,
`ImageCheck.modelWith` and `ImageCheck.dynamicProblems`); every byte of every piece in a section of its kind; at
every instruction of our units the asm library's encoding (near or short
branches), of the layout's size, with no GOT/PLT/TLS relocation, resolved
against the model without overflow, equal to the image's bytes; our data
bytes (words resolved, in range) and zero `.bss`; every model symbol at
its label's address in the image's symbol table. Separately,
`alignErrors` checks that each of our sections is placed at a multiple of
its alignment (the `LinkedFrom` premise, *Aligned sections* above). A passing check gives
`InitMem L R.dataByte` (`check_initMem`) and an unmapped code range
(`check_code_unmapped`). Trusted: that the loader maps the image's
allocated non-executable sections as `RawImage.dataByte` says. Tests:
`Target/LinkTests.lean`.

**The image read from the file** (`Target/Elf.lean`, `File.toRawImage`):
an x86-64 ELF image of the kinds `Target/Elf.lean` lists: an
`ET_EXEC`, static or dynamically linked with eager binding, or a PIE
read at its link addresses, or a shared object under the checker's
shared-object profile (*Shared objects* in docs/TRUST.md; no indirect functions;
thread-local storage only another object's, *Foreign thread-local
storage* there), its `PT_LOAD` segments disjoint at page
granularity; each allocated section of the loader's view in one
segment (see `File.rawSections`, `File.tlsErrors`); with its segment's permissions, which grant what its flags ask
for; an executable's entry point executable (a shared object's
`e_entry` is not validated as a startup address);
read-only notes and the dynamic linking metadata left out (loader
metadata, `File.dynMeta`), as is lld's `.relro_padding` under the
conditions of `File.relroPadding`: the notes and metadata only where
their segment grants neither write nor execute, the padding only where
it grants no execute, and each after being read as any section
(`File.rawSections` gives the full rule); its symbols as
`Target/Elf.lean` describes them. **The model** (`Target/ImageCheck.lean`, `model`): our units'
pieces placed at their anchor labels' addresses in the symbol table, every
other part of an allocated section an opaque foreign piece labelled with
the image's global and weak symbols in it, the declared foreign functions'
arities, and as its external names (`Component.extSyms`, whose value
for this merged component no correctness statement uses, now or in the
planned joint statement with `libc.so`; docs/TRUST.md, *A foreign
component's external names*) the non-local
symbols the image's retained relocations of allocated sections name
outside our pieces, less its own definitions, linked by `link` (well formed: no relocation modifier, an arity
for every foreign function our units refer to); plus every retained
relocation in our pieces a static kind, and every one of our instructions
read back from the image by the asm library's decoder and by `objdump`
as the model's instruction (`Target/Disasm.lean`). A passing file gives
the `wf` and `init` parts of `LinkLoaded`, and the boundary's address
facts, for exactly the `model` of the units (`checkFile_nil`). The driver
runs it after the links docs/TRUST.md, *Which links get the check*, lists
(`Driver/CheckImage.lean`); its other final links of an executable
that are otherwise admissible, such as one with `-z lazy`, run with a
note that the link was not checked, or are refused under
`-fvcc-require-image-check` (a freestanding link the driver links with
its own checked startup code, one with C input or unit records, is
refused without a checked `main` whatever the flags; a `-nostdlib` link
of objects with neither, which supply their own `_start`, gets the
note). A partial
link (`-r`) makes an object, checked when `lean-cc` links it into an
executable that meets those rules, or into a shared object under
`-shared` (docs/DRIVER.md, *Shared objects*); a link `lean-cc` does not run (Lake's
own `clang`, say) gets neither, and can be given to the standalone
check, `lean-cc --check-image=FILE`, afterwards, which accepts the
configurations docs/DRIVER.md lists (*Checking separate links*,
*Lean's Lake*).

## The open semantics, labelled by machine events (milestone 3, decision 50, `Target/X64/Open.lean`)

The milestone-3 theorems are about `Open.lts (Open.image L st F)`, not
`X64.lts`. It runs the same machine as `X64.Step`: the rules **exec**,
**guard**, **hwFault** and **unimpl** are those above (`Fetch`,
`Image.perms`, `GuardFault`, `StackFaultAt` of the linked image
`L.toImage st`), at an address of our code that is not the innermost
call in's return address, and labelled with their data accesses
(*Labels*, below); the states `fault`, `failHw` and `unsupported` mean
what they mean there, with one exception (milestone 4,
`__builtin_trap()`): the invalid-opcode exception (`#UD`, Kraken's
`invalid_opcode`, which only `ud2` raises) is the rule **trap**, to the
state `trap`, rather than `hwFault` (whose fault is now any other). Linux
then ends the process by `SIGILL`; `trap` is the LTS's `trap`, so the
execution's behaviour is `Beh.trap tr`. Refinement permits it only if the
source traps after a trace the relation matches, or reaches UB or
`envBad` after a prefix of it (`Beh.ImprovesBy`). The converse is not
required: a source trap may be matched by an earlier permitted fault,
such as stack exhaustion (docs/C-SEMANTICS.md, *Builtins*). What changes
is the boundary. Since PR C2c (decision 50, docs/design/ABI-MATCH.md)
every label is a **machine event** (`Abi.X64Event`,
`Target/X64/Event.lean`): a fact about the machine alone, which no
source signature, no list of entries and no table the compiler emits
decides. The statements compare the target's traces with the C
semantics' (`C.Event`, docs/C-SEMANTICS.md, *The environment*) through
one trusted relation, `Abi.EvMatch` (`Sem.RefinesBy`; *The boundary
relation* below; docs/design/COMPILER-ARCH.md, decision D7). The
milestone-2 lifting and its theorems are unchanged, as the spike's
evidence.

**The interface** (`Iface`, `Image`). `extNames`: the foreign functions
our units call, by label: for linked C units with unit tags `tags`
(`ifaceOf S tags`), the functions declared with external linkage that
no unit defines, in a unit that uses them (`C.usedSyms`), whatever their
type. They carry no signature, so the interface asks nothing of an
unused header declaration, and nothing of a used one's arity: how a call
appears on the machine is `AbiMatch`'s. `objs`: the objects our units
declare, no unit defines and some unit uses or retains (as
`C.InitBlock.objEnv`), with the size `C.objSize` gives each of their
declarations and its alignment; `objAligns`: (label, alignment) pairs,
the alignments of their declarations to which `C.objSize` gives no
size. A retained declaration (`C.Linked.retained`) is a common that a
rewrite of the source made a declaration, of one of two origins: the
statements' `srcAt` makes it a declaration of an object foreign code
provides (`C.Linked.overrideCommons`), and its object, which no unit
then defines, is in `objs` when `C.objSize` gives the declaration's
type a size and has its alignment in `objAligns` when it gives none
(`Open.objsOf`, `Open.objAlignsOf`); `srcJ` makes it a declaration of an object
another unit defines strongly (`C.Linked.dropShadowedCommons`), and its
object, which that unit defines, is in neither list; `vols`: the objects with a volatile part (*Volatile accesses*
below). The open process `image L st F` records our code (`ourText`:
our `.text` pieces), the foreign code (the foreign `.text` pieces), every
piece's range, the foreign function symbols' addresses (`foreignFuns`),
the addresses of the labels our placed pieces mention (`ourRefs`, from
`ourMentionsOf`: instruction operands and branch targets, plain or with
a relocation modifier, and data words), `extNames`, and the
bytes the units' objects may occupy (`visible`: our units' pieces,
`ourRanges`, and the extent `[addr, addr + size)` of every object symbol
of the symbol table that the interface declares, `objRanges L
F.declares`: the foreign objects our units declare and some unit uses,
`F.objs` and `F.objAligns`). A foreign object that no unit declares and
uses (the fixture's `count`, which no unit declares; or one only
declared) contributes no visible extent under its own name; its bytes
are the environment's private memory, which it changes unlisted, where
`Open.Private` holds of them: in the canonical lower half `[0, 2^47)`,
and outside the code hull (a
foreign `.rodata` piece between two `.text` pieces is inside it), the
guard, the stack, our pieces, every other visible extent and every live
recorded allocation (PR 21's sixth review; test
`Target/ForeignPrivateTests.lean`).
Its symbol's extent is still in the footprint (`Open.footprint`) when
the linked symbol table keeps it with a nonzero size, and it is reserved
against the environment's allocations by the statements' premise that
`E.imageArea` covers the footprint (the target's `Open.Ops.alloc` has no
footprint check, though its mapping and read-only checks still apply;
the source makes such a response `envBad` when it has an admissible shape
and its operations before the allocation are permitted, as
`Open.footprint`'s docstring states).

**Labels** (`Abi.X64Event`). An instruction of ours that makes no data
access is silent. One that makes data accesses is labelled `.mem xchg
accs`: its accesses in order (`Open.memLabel`, from the spans
`Target.OutA` lists), each with its address, its width and, when they
are determined, the bytes it read or wrote, taken when the access was
made (`Abi.liftAccesses`; a forward `rep movsb` of two bytes or more
from `a` to `a + 1` reads at `a + 1` the byte its first iteration
wrote), and `xchg` set for an `xchg` with a memory operand
(`Open.xchgAt`). The fault rules carry the accesses made before the
fault the same way. The boundary steps' labels carry the machine data
(`MachineData`: every register, the direction flag and the data
memory): `callOut pc d top`, `extRet d ops`, `callIn pc d lo top ops` (`lo`
the bottom of the stack, `Image.stackLo`) and
`retOut d`; the environment's own steps carry its operations as before
(`envStep ops`, `exit status ops`, `abort ops`); and the closed model's
return from `main` is `mainExit status` (*The closed program*).

**The boundary relation** (`Abi.EvMatch`, `Target/X64/Abi.lean`;
docs/design/ABI-MATCH.md, section 4; docs/TRUST.md). A memory event is
matched to the volatile events its accesses perform, in order
(`AccsMatch`, *Volatile accesses* below); every other machine event to
one C event (`AbiMatch`):

- `callOut pc d top` is `extCall f vs sp` when `pc` is the address the link
  gives `f`, the arguments `vs` are where the System V psABI puts them
  as lean-verified-asm's shared classifier (`X86Asm.Call.classify`)
  places them (`ArgsAt`, psABI §3.2.3: by eightbytes, each INTEGER
  eightbyte in the next of `%rdi, %rsi, %rdx, %rcx, %r8, %r9` and each
  SSE one in the next of `%xmm0`–`%xmm7`, Kraken's `zmm0`–`zmm7`, whatever
  their order in the parameter list; an argument whose eightbytes do not
  all fit in the registers its class has left goes wholly to the stack,
  in slots above the return address, inside `[rsp + 8, top)`),
  `%al` bounds the vector registers used, at most 8 (`AlOk`, psABI
  §3.5.7, on every call out: decision 50, Q2), the direction flag is
  clear, `rsp + 8` is a multiple of 16, and the layout witness `sp` is
  the end of the call's argument window, `min (rsp + 8 + argWindow) top`
  (`Abi.outWitness`, the bound `envBound` gives while the call is the
  innermost pending one; docs/TRUST.md, *The layout witness*). So `double f(int a, double
  b, long c)` reads `a` from `%edi`, `b` from `%xmm0` and `c` from
  `%rsi`;
- `extRet d ops` and `retOut d` are `extRet v ops` and `retOut v mem`
  with the result in the registers the classifier's `retLocOf` names
  (`RetAt`: `%rax`, then `%rdx` for an `__int128`, or `%xmm0`), at the
  value's width (the other bits are not part of it, as the psABI leaves
  them unspecified, §3.2.3), and for `retOut` the snapshot `mem` the
  data memory at the return (`X64.byte d.dmem`; #36's snapshot part);
- `callIn pc d lo top ops` is `callIn pc vs ops lo w`, with the layout
  witness the bottom of the stack `lo` and `w` the call's stack top
  `rsp + 8` (`Abi.inWitness`), and the arguments where
  the psABI puts them, as for `callOut`: in the INTEGER and SSE argument
  registers, and an argument that does not fit in its class's registers
  in a stack slot above the return address, whose value bytes are
  readable when they are mapped and lie in the geometric stack window
  below `top` (`ArgsInAt`, which does not consult the live recorded
  allocations; an argument that is not readable is `AbiVal.unread`, not
  a refused event; an argument in a stack slot the
  environment could not pass is `AbiVal.unread`; registers are always
  readable), or `callInUncovered pc ops`;
- `envStep`, `exit` and `abort` carry the same operations and status;
  `mainExit s` is `extCall "exit" [s] sp` for any witness `sp` (the
  closed machine's return from `main` carries no stack pointer).

The event records each value's class (`AbiVal.sse` for SSE), and the
class decides where the relation reads it: an `int` in the next INTEGER
register, a `float` in the next `%xmm` register. The machine label
carries no class, so one machine call whose `%edi` holds `1` and whose
`%xmm0` holds the bits of `1.0f` matches both an `int` and a `float`
argument list; which of them the source has is the source's (the type it
calls through at that state, `ToAbi`). The relation does not infer where
the machine passed an argument: `ArgsAt` checks only that the locations
the source's types give hold the values (so if `%edi` already holds `1`,
code that writes `1.0f` only into `%xmm0` still matches the `int`
list), and each of the two outbound matches also needs its own `AlOk`
bound (the `float` list needs `%al` at least 1, so it fails with
`%al = 0` even with both bit patterns present) and the common call
guards. Whether the two source types are compatible is C's question,
separately (C17 6.2.7p2, 6.5.2.2p9). Aggregates, `_Complex`, `long
double` and a result of class MEMORY have no case, so no event with one
matches: such calls are outside the domain (`C.SigCovered`,
`C.DefCovered`), but a call in whose result `C.retInMem` puts in memory
(since Quake Q5 PR C1a-i) matches as one of scalars: the C side passes
the hidden address as an INTEGER argument and returns an INTEGER result
(`C.InArgs.mem`, `C.Step.retOutMem`, `C.Step.retOutMemMissing`). `long double` is excluded as a type, whatever the
profile (class X87 on the default target): under `-mlong-double-64` it has `double`'s format and GCC 11.5
passes and returns it in `%xmm0` (a bare `ret` for `long double id(long
double x) { return x; }`), and it is still a distinct type (C17
6.2.5p10), which `abiFmt` gives no ABI format.
Every `%xmm` register is caller-saved
(§3.2.1): `Saved` has none, so after `extRet`, and at a call in, every
`%xmm` register holds any value. The classifier is trusted with the
relation (docs/TRUST.md, *The boundary relation*); before PR C2c the
open semantics placed arguments by its own register rule, whose
agreement with the classifier was proved outside the trusted base. The
compiler's emitter does not use the shared classifier yet: it places
arguments with its own register list (`Backend/X64/Frame.lean`), and the
emission proof relates it to the classifier for INTEGER arguments
(`Target/AbiClassify.lean`); it moves to the classifier with the
compiler's floating calls (docs/design/FLOATS.md, section 8).

The C semantics produces an `AbiVal.sse` for a `float` or `double`
argument, result or callback argument (`C.ToAbi`, `C.OfAbi`;
docs/C-SEMANTICS.md, *Floating point*), the bit pattern `AbiMatch` reads
where the classifier places a value of class SSE. The intake refuses
floating point, so no compiled program reaches such a step. The
linked-image check's foreign functions count their arguments per class
(`ImageCheck.ForeignFn`: INTEGER, `arity`, the link model's arity, which
`LinkError.arity` bounds by six; SSE, `sse`, at most eight; and the
result's class, `sseRet`; `--foreign=NAME:N[+M][:sse|:int]`). Emission's
caps are about INTEGER-only units today: `unitChecks` counts a defined
function's or used declaration's parameters against 22 (`Emit.maxArgs`,
since stack parameters, #755; a foreign callee's fixed parameters stay
at most six, `LinkError.arity`), and
`Emit.callArgsOk` a call's arguments against 22 (`Emit.maxArgs`: six in
registers, sixteen in the outgoing stack area, since call-stack-args),
until the compiler passes floating values and both count per bank
(docs/design/FLOATS.md, section 8).

**The floating-point environment at the boundary** (docs/TRUST.md,
*The floating-point environment*). Kraken has no MXCSR: its SSE
operations compute in the default environment (round to nearest, ties
to even; all exceptions masked; no FTZ or DAZ). That the hardware's
control bits are at those defaults whenever compiled code has control
is a premise on concrete executions, not a rule of this semantics. The
psABI gives the premise at process entry (§3.4.1: MXCSR `0x1F80`, x87
control word `0x037F`) and at a return from foreign code, because the
control bits are callee-saved (§3.2.1): foreign code may change them
while it has control if it restores them before it returns. At a call
in the psABI gives nothing (foreign code may call back with another
rounding mode in force), so the defaults there are a further premise of
the theorems: foreign code that changed the control bits restores them
before it calls in. The status
flags are not modelled: no foreign component's observable behaviour may
depend on the status flags as they were when compiled code last
transferred control to it (it may clear them and test the exceptions of
its own computation).

**States.** `run s ctl heap`, `wait s ctl heap`, `fault`, `failHw`,
`unsupported`, `trap` (a `ud2` ended the process), and `halted` (the environment ended the process). `ctl`
holds the pending crossings: `ext sv ra dest` (our call out: the
registers to preserve and `rsp` at the call, the saved return address,
and where the call went, `.at pc`, or `.noReturn` for the closed model's
exit processing) and `env sv ra` (a call in: the registers and `rsp` to
restore, the return address the environment pushed). `heap` is
the environment's live allocations, as ranges. The initial state is
`wait s₀ [] []`; the final states are `wait _ [] _` and `halted`. The
target checks no contract, so its states carry no trace (the C open
semantics' states do, `State × List Event`, for its contracts to see):
the environment's responses are unrestricted at the target, and the
theorems compare the traces (`Sem.RefinesBy`).

**Steps at the boundary.**

- **callOut.** In a running state, at an address `pc` outside our code
  that is not the innermost call in's return address, with the return
  slot at `rsp` mapped (`load64 rsp = some ra`) and inside the stack:
  emit `callOut pc data top`, `top` the end of the stack, and wait,
  saving the callee-saved registers, `rsp`, the return address `ra` and
  the destination `.at pc`. Whether it is a call of the source's, with
  its arguments in place, the stack aligned and the direction flag
  clear, is `AbiMatch`'s (above): a misaligned call out is an unmatched
  machine event.
- **extRet.** As `X64.Step.extRet` (resume at the saved return address,
  `rsp` the call's plus 8, `rbx, rbp, r12–r15` preserved, the direction
  flag clear, every other register, every `%xmm` one included, any
  value), with the memory of `EnvMem` below up to `envBound` (the free
  stack and the call's argument window, outside the live recorded
  allocations, `FreeStack`), and the event `extRet d'
  ops`, the machine data at the return.
- **callIn, by address.** At any address `pc` of our code: memory as
  `EnvMem` up to `envBound ctl` (the free stack and, while a call out is pending, its argument window (`argWindow`: the 128 bytes above its return slot, cut at `top`), outside the live recorded allocations, `FreeStack`); an `rsp` of the environment's choice
  with `rsp + 8 ≡ 0 (mod 16)`, `stackLo ≤ rsp` and `rsp + 8 ≤ bound
  ctl` (the end of the pending call's return slot, or `top`: the
  callback's return slot is never in the window); the return slot holding an address `ra` **in foreign code that
  is no foreign function's address** (`ForeignRet`; foreign code is the
  image's foreign `.text`, outside the foreign function symbols and the
  targets of our relocations, or, in a dynamically linked program, the
  environment's code outside the image, `EnvCode`: canonical, outside
  the code range, the guard, the stack and the units' objects, where
  the shared libraries are; lane D); the direction flag clear; every
  other register any value. These are the environment's contract on how
  it calls us. Emit `callIn pc data' stackLo (bound ctl) ops`, run from `pc`,
  and record `env sv ra`. Which addresses are functions the environment
  may call, and with which arguments, is the C semantics'
  (`C.CallInTarget`, `C.CallInShape`): a call in where no function may
  be called is the environment's violation there, whatever arguments it
  passes, if its operations are admissible (a read that disagrees with
  memory before any violation makes the response impossible; docs/TRUST.md). The return address is the environment's choice for
  each call in, so a callback from inside an external call returns into
  the caller's code (this resolves the open point of COMPILER-ARCH.md:
  the milestone-2 lifting had one `envRet` label for every call in).
- **retOut.** When `pc` is the `ra` of the innermost call in, with the
  callee-saved registers and `rsp` as the environment left them and the
  direction flag clear: emit `retOut data`, the data memory at the
  return included, the snapshot `AbiMatch` compares with the source's
  (#36's snapshot part; a matching source return's snapshot satisfies
  `Mem.SnapOK`, which relates it to the shared objects), and wait. At
  that address no instruction of ours executes, and no call out is
  made.
- **exit, abort.** While it has control, the environment may end the
  process, after its operations `ops` (as `EnvMem` up to `envBound ctl`,
  the free stack and, while a call out is pending, its argument window (`argWindow`: the 128 bytes above its return slot, cut at `top`), outside the live recorded allocations: the output of flushing the streams, the reads of the
  buffers it flushes): `wait` steps by `exit status ops` or `abort ops`
  to `halted`.
- **envStep.** While an external call is pending, the environment may
  make operations `ops` (as `EnvMem` up to the call's `envBound`, the
  free stack and its argument window outside the live recorded
  allocations, as for `extRet`) and keep control: the event is
  `envStep ops`, the state stays `wait` with the same pending frame, its
  memory `EnvMem`'s final one (after the operations and the unlisted
  changes after them) (as `C.Step.envStep`: a library
  function that writes output and then computes for ever has the output
  in its trace).
- **envIdle.** While an external call is pending, the environment may
  step silently, leaving the state as it is; so a call that never
  returns diverges. The target checks no contract, so the step has no
  premise, and nor does `C.Step.envIdle` in the C semantics, whatever
  the call's contract says: a forbidden divergence is then the source's
  silent divergence, which permits only this one (PR 21's second review;
  the former `C.Step.envIdleBad`, a finite contract violation, excused
  any target continuation after the call).

**The environment's memory** (`EnvMem`). Unlisted changes, then the
listed operations in order, then unlisted changes again:

- *unlisted* (`Scribble`): a byte of `[stackLo, envBound)`, the free
  stack and the pending call out's argument window (`Open.envBound`;
  psABI §3.2.3: the callee owns its stack arguments), outside every live
  allocation of the environment (`Open.FreeStack`: a stack buffer the
  environment announced keeps its contents but for listed writes, as any
  allocation does; #645's PR C1), may hold anything and keeps its mapping; a *private* byte (`Private`:
  below `2 ^ 47`, the canonical lower half (`X64.Canonical`), which is
  also the C semantics' bound (`C.Mem.addrBound`, issue #309; the same
  number: test `addrBound_canonical`), outside the code, the guard and the stack, outside
  `visible`, outside every live allocation of the environment) may hold
  anything, and may be mapped or unmapped; every other byte is
  unchanged. Private bytes are the C library's own state (its static
  data, its heap's bookkeeping, its other mappings), which no C object
  of the source occupies.
- *listed* (`Ops`, the C semantics' `EnvOp`s): `read a v` sees the mapped
  byte `v` at `a`; `write a v` hits a mapped byte; `alloc a n` names `n`
  mapped bytes at `a`, none of them the image's read-only data (lane E6: what the C
  library allocates is storage the program may write, C17 7.22.3p1, so
  `malloc` never returns `.rodata`; test `OpenTests.alloc_not_readOnly`),
  and records `[a, a + n)`; `free a` ends the first recorded
  allocation at `a` if there is one, removing that record (with none it
  changes nothing here; the source counts such a `free` as the
  environment's violation, `C.Mem.EnvBadOps.freeBad`); the later unlisted changes
  classify each of its bytes by the resulting heap, the image and the
  current bound: `Private` (which may change and be unmapped),
  `FreeStack` (which may change but stays mapped or unmapped as it was),
  or neither and so kept (a stack byte above the bound, for one); `output fd v` and `input fd v` (the
  observable I/O, C11 5.1.2.3p6) touch no memory: they put the bytes the
  process writes and reads into the trace, where the source's contracts
  constrain them. Writes to read-only data are not
  refused (as in `X64.Accesses`): a write to our `.rodata` breaks the
  contract in the source. `Open.Ops.write` applies its mapping check in a
  kept `PT_GNU_RELRO` range too, though the process would fault there, in a
  checked execution whose loader protection is still in effect (an
  announcement of storage there is refused, `alloc` above).

**The loader assumption** (`Open.LinkLoaded L st F s₀`): the linked
program's `Link.LinkLoaded L st s₀`, and `Open.Boundary`: no foreign
function symbol lies in our code (`extOutside`); two functions our units
call (`extNames`) are at different addresses (`extInj`; `Open.Boundary`
allows foreign aliases at one address that no unit names, but the
legacy `X64.Boundary.extInj` below still refuses two externs with arity
metadata at one address); the foreign code lies
inside the code range (`foreignInCode`); and the guard below the stack is at
least `guardMin` (4096) bytes, a page, the stride of the compiled code's
stack probes (the spike's `hguard`; a Linux loader's stack guard gap is
larger, `guard`). Since PR C2c `Open.Boundary` asks no arity and no entry
of the source's: the signatures and the entry list are gone with the
source's signatures from the target. `Link.LinkLoaded`'s `X64.Loaded`
still carries the closed path's `X64.Boundary`, with its `arity` (at most
six) and legacy `extInj` over the link's externs, until their removal
from the open path (#552). Besides `Boundary`, `Open.LinkLoaded` asks `objsFit`: every
object in `objs` whose name the symbol table defines as an object is
defined at least as large as its declarations (the C semantics gives an
environment object a block of the declared size, `C.InitBlock.objEnv`,
and a smaller foreign definition would leave bytes the units may access
outside the object's visible extent, where `Open.Private` decides
whether the environment may change them unlisted). `objsFit` compares sizes only: an ELF
symbol's size establishes nothing about the C types of the declarations
(C11 6.2.7p2 is a question about types, and a foreign definition may
have none, in assembly say), so a link it refuses need not be undefined
C. `objsFit` is decidable, for a link check to establish.
Each entry of `objs` carries the declarations' size and alignment (the
frontend's `GlobalVar.align`, `_Alignas` included, as the lowering
aligns the object). It also asks `declsFit` (integration round 3),
since the link model does not determine where a foreign symbol lies,
how it is aligned or of what kind it is: (a) every object in `objs` has
an address, a multiple of its alignment (which is positive), with its
declared extent inside one foreign piece that is not `.text`, and its
symbol is an object; (b) the extents of two different objects in `objs`
are disjoint; (c) every foreign function the interface lists
(`F.extNames`) and every external (`L.externs`) has an address inside a
foreign `.text` piece whose labels include it, and its
link symbol is marked as a function (`SymDef.func`), so the address is in
`Image.foreignFuns`, which `ForeignRet` excludes. A call in's return
address can equal the start of a function when a `noreturn` call ends
the previous function, and a call of ours to it would otherwise be a
return out. An `F.extNames` function only dead code names (`C.usedSyms`
is syntactic) must have an address too; the image check's contract rule
already refuses an image without one, so this missing-address
strengthening makes the driver accept no fewer images (an external
always has one). The image check models a foreign function with a
contract as a function only when the ELF type of the symbol the reader
selected is a function's (`STT_FUNC`) or none (`STT_NOTYPE`, `RawSym.notype`:
an assembly label may have no type). An object stays an object: an
`STT_OBJECT`, or an allocated `STT_COMMON` (the ELF gABI's *Symbol
Table* has a link editor that allocates a common symbol keep the type
`STT_COMMON`, which the reader classifies as an object, `RawSym.obj`),
even in an executable section (#1068), whether global, weak, or a shared
object's localised definition the reader keeps. A symbol of any other
type the reader keeps is not made a function either. Such a symbol's
contract is refused ("declared foreign function
get is not a function defined outside our units": tests/link-image.sh
`get-obj.s` for an `STT_OBJECT`, statically and in a shared object;
ImageTests `contract_kind_by_type` and ElfTests `common_is_object` for a
synthetic final-image `STT_COMMON` row and another type, since in a
probed x86-64 final link GNU ld 2.41 wrote an allocated common's output
row as `STT_OBJECT`, also from an `STT_COMMON` input of
`as --elf-stt-common=yes` placed in `.text` by a linker script). That object-kind rule
is a refusal the driver did not make before C2c (C17 6.2.7p2). The ELF
reader refuses `STT_GNU_IFUNC` symbols.
(d) every entry of `F.objAligns` (a declaration of a linked object
symbol that has no size, `objSize` none, such as an array of unknown
length or an incomplete structure, with its alignment `al`;
`Open.objAlignsOf`) has an address that is a multiple of `al`, which is
positive: such a declaration with a resolved label can still fail here,
at a misaligned address (OpenTests `decls_incomplete_aligned`,
`decls_incomplete_misaligned`, `decls_incomplete_unplaced`).
(e) every label our pieces mention (`ourMentionsOf`: instruction
operands, branch targets, data words) has an address. The pieces are
those the link placed: a link resolves every reference of a section it
keeps, and none of a section `--gc-sections` discarded.
(f) when the link has a split common tail (`Link.Linked.commonTails`:
the foreign suffix `[b + o, b + s)` of a common allocation whose first
`o` bytes are our units' object, `Link.commonTailFor`; the
environment's storage outside the interface, which it may change
unlisted), every interface range `[lo, hi)` ends at or before each
tail's start or starts at or past its end (`hi ≤ tlo` or `thi ≤ lo`, for
the tail `[tlo, thi)`): both the source extent `[a, a + n)` of an entry
of `F.objs` and the recorded range of an object symbol the interface
declares (`objRanges`, the symbol table's address and size, the ranges
of `Image.visible` besides our pieces). A range may end exactly at a
tail's start or begin exactly at its end; an empty range strictly
inside a tail fails both inequalities and is refused, though it holds
no byte. A symbol whose recorded size reaches into a tail is refused
even when its source extent ends before it; and the label of an `F.objAligns`
entry with no `F.objs` entry has an address at or past the end of every
tail, since the C semantics gives its block a positive size
(`C.InitBlock.objEnv`) with no checked extent, and a block starting
there cannot reach back into a tail. A link with no common allocation
has no tail, and (f) holds at once (OpenTests `tail_source_range`,
`tail_recorded_range`, `tail_boundary_ok`, `tail_objAligns_only`,
`tail_objAligns_at_end`, `tail_objAligns_at_start`,
`tail_objAligns_two_tails`, `tail_objAligns_sized_label`).
Every foreign function our units refer to is an
external: `link` fails with `LinkError.noArity` on a foreign function
our units refer to that has no arity, and `externs` holds every winning
foreign function with one. Rejecting an image that fails it is sound,
since the theorems assume it, but it can refuse a defined program:
an image failing it need not show incompatible declarations (C17
6.2.7p2, 6.7.5p8): the checks are on symbol kinds, sizes and addresses,
not C types, so, for example, an address less aligned than a
declaration's alignment does not show which alignment specifiers the
definition was written with. The section rules, an object in a foreign piece
that is not `.text` (clause (a)) and a function's label in a foreign
`.text` piece (clause (c)), are the model's restriction: C17 prescribes no ELF section, so a correctly
declared and aligned foreign `const int` of `F.objs` that a custom linker script
places in readable `.text` is refused although the program is defined
(as docs/TRUST.md says of the loader premise). The section rule for an
object is clause (a)'s, so it covers the objects of `F.objs`; one only
in `F.objAligns` has its alignment checked, clause (d), not its piece
(OpenTests `decls_incomplete_in_text`).
`declsFit` is decidable too. OpenTests `decls_fit`,
`decls_misaligned`, `decls_too_large`, `decls_in_text`,
`decls_func_symbol`, `decls_overlap`, `decls_extern_not_text`,
`decls_ext_not_text`.

**The loaded image's footprint** (`Open.footprint L st F`): the
addresses the loaded program occupies, from the link and the loader
alone: for an executable the stack with the 16 bytes below it
(`[stackLo - 16, top)`), for a shared object (`Link.Linked.profile =
.lib`) only those 16 bytes (`[stackLo - 16, stackLo)`), the
`.text` hulls (`Linked.hulls .text`, one per loaded object with `.text` pieces), our pieces of every kind and the
extent of every object of the symbol table (`ourRanges L ++ objRanges L
fun _ => true`: wider than `Image.visible`, so it reserves the foreign
objects no unit declares too; the half-open extents, so a symbol of
modelled size 0 reserves no byte). The footprint bounds allocations: the
main statements take an environment whose image area
(`C.EnvSpec.imageArea`) covers it, so the environment keeps its
allocations out of our image. Which bytes the environment may change
without listing the change is a separate rule (`Open.Scribble`): its
private bytes (`Open.Private`, a predicate of each byte: outside the
`.text` hull, the guard and the stack, the visible ranges and its live
allocations, and below `2 ^ 47`), and the free stack and a pending
call's argument window, whose bytes stay mapped or unmapped as they
were.
An undeclared foreign object's byte is private only where that
predicate holds of it: not inside the `.text` hull (a `.rodata` piece
the hull covers), nor where a unit's name for the same storage makes it
visible.

**The closed program** (`closedLTS`, the target side of `C.closedLTS`):
`start s₀` steps silently to the state after the open semantics'
`callIn` at `main`'s address from `wait s₀ [] []` (the startup code calls
`main`, with no listed memory operation), starting at the address of
the label `main`. Which `main` that is, is no premise of the step since
PR C2c (a `main` with parameters boots too when the machine guards
hold): the planned applicability condition of the closed corollary,
which is not proved yet (`Main/Compose` proves the open theorem; the
freestanding driver has its own source restriction), asks `int
main(void)` (`C.MainDef` with no parameters), one of the two forms the
closed C semantics boots (the other, `int main(int argc, char
*argv[])`, needs the System V entry stack, not modelled yet:
docs/C-SEMANTICS.md, *The program's arguments*). Then every open step
except a call in with nothing pending, a return to the top level, and a
return from a pending call that never returns (`NoReturn`: a call out
to the address of `exit` when our units call `exit`, `"exit" ∈
extNames`, so that by `Open.Boundary.extInj` no other function our units
call is at that address; or the exit processing after `main`). The
return of `main` is the machine event `mainExit s`, `s` the low 32 bits
of `%rax`, which `AbiMatch` matches to `extCall "exit" [s] sp`, at any witness `sp` (as in
`C.closedLTS`, where the C runtime passes `main`'s result to `exit`),
leaving an `exit` frame (`exitCtl`, whose destination is `.noReturn`)
pending; the environment then ends the process (`exit`/`abort`, to
`halted`) or computes idly, but never returns from it. Before it ends the
process it may take its own steps (`envStep`, output) and call in to our
code, an `atexit` handler say, which returns to it (C17 7.22.4.4p3–5, as
the source model allows), so such events may lie between `mainExit` and
`exit`. The frame records
the stack pointer at the synthetic call's entry, `rsp - 8` (`rsp` after
`main` returned), as every call out's frame does, so the free stack
during exit processing ends at `rsp`, and the startup code's live stack
at and above `rsp` is unchanged but for the argument window, the 128
bytes above `rsp` cut at `top` (`envBound`, as for every call out; PR
21's sixth review; tests `exit_bound`, `exit_keeps_caller_stack`,
`envBound_le_top`).
Final: `halted`; the permitted fault is `fault`.

Tests: `Target/OpenTests.lean` (definitions only), with mutations in
docs/design/MUTATIONS.md (*Milestone 3, lane G*).

## Volatile accesses (milestone 4; decision 50, `Target/X64/Open.lean`, `Event.lean`, `Abi.lean`)

A volatile event of the C semantics is `C.Event.vol write addr v`
(docs/C-SEMANTICS.md, *Volatile accesses*) or `C.Event.volRMW addr old
new`, the one event of a volatile scalar atomic exchange,
read-modify-write or compare-exchange of the non-buffer form
(`C.AtomicVolStep.exchange`, and `C.HitEv` for the hits of
`hitExchange`, `hitRMW` and `hitCas`, whose premises give the rest;
docs/C-SEMANTICS.md, *Atomics*). Which accesses make events is
the profile's (docs/PROFILE.md, *Volatile*, C17 5.1.2.3p6 and 6.7.3p8
(N1570's p7)), as the step rules define it: in the initialisation of an
automatic volatile structure or union object, a write into the object
makes an event for a scalar subobject whose own type is volatile, or
that inherits the qualifier from the enclosing object (`C.inheritVol`,
`C.volAbove`; not a complex or `nullptr_t` one), explicit or
implicit zero (`C.Step.initVol`, `C.Step.initZeroVol`; the other
initialisation rules include `C.Step.initS`, `initAgg`, `initStore` and
`initAggV`), and a static object's bytes are in the startup memory
(`C.InitMem`), before the trace starts.
*Matching* below matches `volRMW` to one instruction's read and then
write of one span (`rmw`); the intake refuses every atomic operation
(`slice.atomic`, and on the source path the driver's `profile.atomics`
first). An ordinary and a volatile access
can use the same instruction, so the target cannot tell them apart from the bytes. Since PR C2c the target
does not try: every data access of ours is in a machine event (*Labels*
above), and the trusted relation decides which accesses are the source's
volatile ones (*Matching*, below), against the static volatile ranges,
which are taken from the source and the link, not from the compiler.

**The accesses of a step** (`Target.OutA`). Kraken's step asks for every
data access before making it (`require_read_access`,
`require_write_access`, with the span of the bytes). `OutA P e o accs` is
`Out P e o` (*Lifting Kraken's effects*) that also lists the granted
accesses on the way to `o`, in order (`DataAccess.read span`, `DataAccess.write
span`); a refused access ends in a fault before it is made and is not
listed, and nor is the fetch. `OutA.out` and `Out.outA` relate the two.
A granted check is listed as the access it asks for: Kraken checks
both spans of an access that wraps around the address space before
making it, so for a wrapping access whose first span is granted and
whose second is refused `OutA` lists a read or write that was never
made (and the fault's label lists it). A
loaded image maps no byte at or above `2 ^ 47` (`X64.Canonical`; no step
maps one, `Loaded.canonical_star`, and the environment maps only private
bytes below `2 ^ 47`, `Open.Private`), so the first span of a wrapping
access, which reaches `2 ^ 64`, is refused, and for the images the
theorems are about every listed access is one that was made (Codex's
eighth review of PR #142).

**The table** (`Link.VolAcc`, `Link.Component.vols`,
`Link.Component.ownVols`, `Link.Linked.vols`, `Object.vols`). Since PR
C2c the open semantics does not read it (`Open.Image.vol` is gone), and
decision 50's PR E moves it out of the spec, into the compiler, as a
proof aid the linked-image check verifies (docs/design/ABI-MATCH.md,
section 7). What follows is the link's handling of it, which is
unchanged until then. A compiled unit lists, for each instruction that makes
a volatile access, a label of the unit at the instruction (a zero-size
label just before it) with the access's kind (write or read) and width
in bytes. The link keeps our components' entries, in link order, and
ignores a foreign component's. Of a component's entries it keeps those
at a label of the component, of size zero, directly followed by an
instruction of the same piece (`instrLabels`: a label at the end of a
piece is the address of whatever follows it, another component's
instruction say, and a sized label is not the address of the instruction
after it) that is no
symbol the component defines (`ownVols`): a symbol's label is erased when
its definition is preempted, and the name then resolves to the winner, so
an entry there would mark another instruction; every other label of the
link is distinct. Labels are resolved like every other, so the table
follows the code through relocation. The linked-image check
(`Target.ImageCheck`) carries the table it is given (`CompiledUnit.vols`,
from `Obj.vols` by `CUnit.unitOfObj`) into the components it places,
but does not validate its entries, so a passing check says nothing about
a table. The compiler labels each volatile access just before its access
instruction (`Seq.volLabel`, `SCtx.instrAt`) and builds the table from
every `Mx.vload` and `Mx.vstore` of every block, in code order (one entry
each, at its volatile read or final write), with its kind and width
(`Emit.unitVols`; `emit_vols_eq`: an emitted object's table is it);
`emit_vols` proves that every entry present labels such an instruction.

**The volatile ranges** (`Iface.vols`, `Open.volsOf`, `Open.volRangesOf`,
`Abi.Ctx.volRanges`). The interface lists the globals whose type has a
volatile part (`C.hasVolatile`: a
volatile-qualified type or an array of volatile elements; members of a
structure or union are not looked at, unlike the C semantics' byte
masks, `C.volRanges`, and the slice has no volatile member) that a unit defines, or declares and uses,
or declares and retains (`C.Linked.retained`: a common `srcAt` makes a
declaration of an object foreign code provides keeps its range, as it
keeps its symbol),
at their labels (the symbol for external linkage, `localLabel` of the
unit's tag otherwise), with their sizes (`C.objSize`: a definition and
a used declaration have one, `C.Linked.WF`; the semantics has no object
of incomplete array type, #1107; a retained declaration keeps the type
of the common it was rewritten from, and, like every selected
declaration, has an entry only when `C.objSize` gives that type a size,
`Open.volsOf`). The selection
does not look at storage duration; these are objects of static storage
duration because the slice refuses `_Thread_local`. The boundary
relation's volatile ranges (`Ctx.volRanges`, `volRangesOf` of the
units' interface) are their extents at their labels' addresses. The
loader assumption (`LinkLoaded.volsFit`) asks each one, at an address
`a` and of size `n`, to keep `[a, a + n)` apart from the declared extent
of every other object our units declare and no unit defines
(`Iface.objs`): `LinkLoaded.declsFit`'s non-overlap clause, (b),
compares only the extents of `Iface.objs` (clause (f) also reads
recorded ranges and the placement of size-free declarations, but only
against split common tails), so an overlapping foreign definition would otherwise leave
ordinary accesses to it inside the volatile range, unmatched (Codex's
sixth review of PR #142). It holds when the units have no volatile
object, and the linked-image check does not check it. These are
taken from the source and the link, not from the compiler.

**Matching** (`Abi.AccsMatch`, through `Abi.EvMatch.mem`; since PR C2c,
which removed the target's `vol` step, `Ordinary`, `NoVolTouch`,
`FaultOk`, `VolMatch` and `Image.vol`). An instruction's `.mem xchg
accs` event is matched to a block of the source's events, in order:

- an access is the next source volatile event `vol write addr v` when it
  is of the same kind, at `addr`, of the value's width, with its bytes
  determined and equal to the value's little-endian bytes (`vol`); a
  read-modify-write instruction (`add [m], 1`) makes a read and a write,
  and so matches the two events of `v += 1`;
- an `xchg`'s read and then write of one span match one volatile write
  of the bytes written, only with the tag set (`xchg`): GCC lowers an
  inline store to a `volatile _Atomic int` to `xchg` when its order is
  sequentially consistent or not a compile-time constant (with a constant
  relaxed or release order it emits a plain `mov`; a 16-byte type, a
  `long double` say, goes to `__atomic_store_16`, and a wider one to the
  generic `__atomic_store`);
- an instruction's read and then write of one span match one source
  `volRMW addr old new` when the bytes read are `old`'s and the bytes
  written `new`'s, all determined (`rmw`): the one event of a volatile
  atomic exchange, read-modify-write or compare-exchange where x86-64
  makes it in one locked instruction (`xchg`, `lock xadd`, a `lock`ed
  arithmetic or bitwise instruction, `lock cmpxchg`); in one lowered to a
  `cmpxchg` loop (an atomic `x *= 3`, a bitwise fetch whose old value is
  used), only the successful `lock cmpxchg` can match the `volRMW`, the
  loop's load and failed attempts being accesses of their own, and
  matching the whole loop is A7's (docs/design/ATOMICS.md). A failed
  compare-exchange's event has the value read as both, as `lock
  cmpxchg` writes the bytes it read back into its destination when the
  comparison fails (Intel SDM, `CMPXCHG`: "the destination operand is
  written back if the comparison fails"; C17 6.7.3p8, N1570's p7, makes
  what constitutes a volatile access implementation-defined). A separate
  load and store are two instructions, each with one access, and match
  no such event;
- an access that performs no event matches when it touches no range of
  `Ctx.volRanges` (`skip`);
- an access that performs no event and touches a range ends the block
  with `C.Event.forbidden` (`forbidden`), which no C step on a trace
  from startup makes, so the instruction matches only a source that went
  wrong before that access (`Sem.Beh.HasPrefixBy`), with the accesses
  before it matched.

So, on the matched part of a trace, every access a unit's instruction
makes to the bytes of the volatile ranges performs a source volatile
access, in order, and none is missing; an unmatched one ends the matched
part. The ranges are addresses; since #29 the initial states pin each
static object whose label the link places to that address, revealed
or not (`Main.pins`), so the source cannot place an unshared static volatile
object at another's linked address, and the guarantee is per object
over the bytes of its range inside its pinned block (for an object of
no C size the range is the symbol's extent, which need not be the
block's size, and the bytes past the block are matched by address
only; docs/TRUST.md, *Volatile accesses*). For an automatic volatile
object, and a volatile access to an object outside the ranges, every
source access is matched in order, and the target may make others.
(While the environment has control, its reads and writes of those
bytes, `Open.Ops.read` and `Open.Ops.write`, are its own operations,
`EnvOp`s, not volatile events.) At the source, an access through a
non-volatile lvalue that touches an object defined `volatile` is
undefined (C17 6.7.3p7 (N1570's p6), `C.RedUB.volObj`, `C.VolTouch`), so an
unmatched target access there, which ends the matched part, is allowed
for the storage both models track: the objects of our units with static
storage whose type has a volatile part (here) and whose blocks record
those bits (`Block.VolatileAt` of the block's declared type). Storage
the C semantics gives no declared type (a foreign unit's private static, or an object with no linked symbol
of ours, docs/C-SEMANTICS.md, *Volatile accesses*) is not covered by this
correspondence; a volatile bit-field, whose bits the C semantics
records, is outside it because the intake refuses every volatile member
(`Slice.memberOk`), whether or not the program names it. A defined
program's C code makes the accesses the volatility check covers
(`RedUB.volObj` and its siblings) to the tracked bytes only through
volatile lvalues (an `asm` register output through a non-volatile lvalue
of them is undefined, `Step.asmVolUB`, `Step.asmRetVolUB`; what an `asm`
block itself does to memory while it has control, through a memory
operand or a `"memory"` clobber, is the environment's, not a C access).
An atomic access through a non-volatile `_Atomic` lvalue of them
(`*(_Atomic int *)(void *)&v`) is not undefined for being one but a
volatile access with its event (undefined still if the operation's other
premises fail, an overflowing `x += 1` say) (`C.AtomicAcc.VolHit`; docs/C-SEMANTICS.md, *Atomics*,
*Hits*), more defined than C17, and is matched as the volatile accesses
are; the intake refuses atomic types and operations, so no accepted
program makes one.

Since volatile part (c)'s c-2c, the lowering lowers a global object
with a volatile part of the shape `Compile.volScopeB` accepts (an
integer, a pointer, or a fixed array of them; `Lower.global`, and the
intake's `Bounds.checkGlobal` refuses the rest, `bounds.volatile`), so
for programs compiled from C the boundary relation can have volatile
ranges. The chain does not assume any are empty:
the layout's facts about the ranges (`Main.vols_in`,
`Main.vols_correspond`) are proved for any volatile entries of the
units' interface, each a global the lowering admits, of its own type's
size (`Proof.Iface.volsOf_mem`; c-2b-i). Since c-1c-iii the emission proof runs
the source under the link's ranges (`Emit.layout`'s `vols` is
`Open.volRangesOf`, and the boundary context is `ECtx.X`), and makes no
assumption that they are empty: every access of an ordinary instruction
is shown to avoid them (`WpA`, `OReachIn`), the stack's because no
volatile byte lies in the stack (`Placed.volsOff`), so its memory label
is matched to no source event (`ECtx.quiet`, issue #998). (The backend simulation itself matches a volatile event of a
hand-built `Mx` unit's `vload` or `vstore`.)

Tests: `Target/OpenVolTests.lean`, with mutations in
docs/design/MUTATIONS.md (*The switch to machine events (decision 50, PR
C2c)* for the current matching; the table of *Milestone 4, volatile,
part (b)*, with `m4vb-vol-entry`, is historical).

## Known gaps

- Volatile accesses (*Volatile accesses*): only the globals with a
  volatile type have volatile ranges. An automatic volatile object's
  bytes are on the stack, which is reused, so an extra access to one is
  not refused (its source accesses are still matched in order). The same
  holds for a volatile access to an object whose declared type is not
  volatile, `*(volatile int *)&x` for a plain global `int x` say (C17
  6.3.2.3p2 allows adding the qualifier; under this project's profile
  the access is volatile): `x` has no range, so its accesses are matched
  in order, and an extra one is not excluded. The ranges are addresses,
  which the pins of #29 tie to the objects on the bytes where a selected
  range and its object's pinned block overlap (*Matching*): a source
  access there must match, and a target access outside every selected
  range is not excluded. A volatile member of a structure or union is
  outside the model, and so is a volatile access the target makes as
  several accesses (GCC splits a `volatile __int128` into two 8-byte
  moves): `AccsMatch.vol` takes one access of the value's width.
- The target steps scalar SSE, and emission passes an argument or
  result of class SSE in `%xmm0`-`%xmm7` (`%xmm0` for a result; floats
  S2b2b, docs/design/FLOATS.md), at most eight SSE arguments, none on
  the stack (`Emit.callArgsOk`, `unitChecks`).
- The compiler's functions and the declarations a unit uses have at
  most 22 INTEGER parameters (`Bounds`, since stack parameters, #755)
  and eight SSE ones, in registers (since floats S2b2b), and a call
  passes up to 22 INTEGER arguments (`Slice.maxCallArgs`), the seventh
  and later in the caller's outgoing argument area at the bottom of its
  frame (`Frame.outArea`, 128 bytes, which a function allocates when it
  may call out or makes any call passing more than six arguments,
  `Frame.callsOut`), where a function of the units reads them at its
  entry, and up to eight SSE ones, in registers; a foreign callee's fixed parameters stay at most six
  INTEGER ones (the link's arity gate, `LinkError.arity`, which counts
  INTEGER parameters, until abi-match PR C3) and eight SSE ones (the
  image check's `sseProblems`); the C pipeline admits floating
  signatures since #692's S3b. Only during a
  pending call out may the environment change that area
  (`Open.argWindow`); an internal call creates no pending call and no
  such permission. `AbiMatch` covers stack arguments, but no aggregate
  arguments or results.
- Linked programs: the model has no GOT, TLS or undefined weak
  references. `Link.link`, the opaque image checker's model, has no
  common symbols (it reads every definition as regular). `Link.linkWith`,
  the link with commons (docs/design/COMMONS.md) and the link the main
  correctness statements read (`LinkedFrom`), lifts that restriction:
  it resolves common requests as GNU ld does and places their storage
  at the allocation it is given (our compiler still refuses common
  definitions of its own). The model has no PLT or RELRO as section
  kinds (milestones 6 and 9; hooks in `Linked.model` and
  `Linked.exe`). The image check still accepts what the loader makes of
  them in an eagerly bound executable or shared object (a shared
  object's `R_X86_64_JUMP_SLOT` fields on the pages `PT_GNU_RELRO` protects, docs/TRUST.md,
  *Shared objects*): a PLT entry is a foreign call
  target, the environment's (docs/design/LINKING.md, *Dynamically linked
  executables*), and the pages `PT_GNU_RELRO` protects are checked to meet none of our
  pieces, no code and no object our units mention (its extent, or, of
  modeled size 0, its start below the range's end; an object our units
  do not mention may lie there) under the dynamic check's rules
  (docs/TRUST.md, *The dynamic loader*; it may cover
  mapped padding no piece holds), and modeled as read-only ranges
  (`Linked.relro`), not as its own section kind (#169's fourteenth
  review; D5). Reading `.text` as data is refused
  (stricter than the hardware; compiled code never does it). The
  environment's own writes are not checked against read-only data.
- The open semantics (`Target/X64/Open.lean`): the environment may call
  in at any address of our code, and a call in where the C semantics has
  no function it may call (`C.CallInTarget`) is the environment's
  violation there, whatever arguments it passes (if its operations are
  admissible: a read that disagrees with memory before any violation
  makes it impossible), so the guarantee ends at it (by
  design: docs/TRUST.md, *The shape of a call in or a return*). The
  environment's return address of a call in is assumed to be no foreign
  function's address, nor the address of a label our placed pieces
  mention (`ForeignRet`, `ourRefs`): reaching such an address while it is
  the innermost call in's return address is taken as a return
  (`InnerRet` disables `callOut` there), so a transfer meant as a call
  would be classified as a return to the environment, or be stuck, and
  neither priority is right for both directions (a
  return address equal to a function's entry needs the environment's call
  to be the last instruction before that function, which compilers emit
  only for calls that do not return). The environment's changes to
  memory that is not private to it, outside the free stack and the
  pending call's argument window, are listed operations (so its writes to its own objects our units can see, and to
  the frames of its functions above the free stack, are in the trace).
  With nothing pending the environment has no `envStep` and the state
  is final: its operations then are in the trace only as those of its
  next call in, `exit` or `abort`, so top-level activity followed by
  neither (a host reading the units' state for ever after the last
  return) is outside the guarantee (PR 21's seventh review;
  docs/C-SEMANTICS.md, *Restrictions*, 10). A foreign global no unit
  declares and uses (a use as `C.usedSyms` defines it, from function
  bodies and flattened initialisers, so a reference only a typed
  initialiser keeps is none; a global only declared counts as
  undeclared) is in
  the footprint where the linked model keeps
  its symbol with a nonempty modelled extent (`Open.objRanges`: a kept
  symbol of modelled size 0, a writable assembly `count` with no
  `.size`, say, reserves no byte). A foreign function returning its
  address may announce a span meeting that extent on the target
  (`Open.Ops.alloc` has no footprint check); in the source, with
  `E.imageArea` covering the footprint (`Open.footprint`), such an
  announcement is a bad operation (`C.Mem.EnvBadOps.allocBad`) once
  the operations before it are permitted, and the response is an
  environment violation, which ends the guarantee, when the premises
  of `C.EnvViolation` hold; outside the
  image area, an announcement is still subject to the allocation's
  other guards (`Mem.EnvOps.alloc`, `Open.Ops.alloc`; *Restrictions*,
  8 (d)).
- **The stack is fixed** (PR 21's eighth review): the guard
  `[guardLo, stackLo)` is unmapped for ever, and a stack access into it
  is exhaustion (`Open.Step.guard`, final). Linux's main stack grows
  down instead: an access just below its mapping extends it, up to
  `RLIMIT_STACK`. Taking `stackLo` the bottom of the initial mapping, a
  real execution is the model's up to its first access below that
  mapping, where the model ends in `fault`; what it does after its stack
  grows is not covered (docs/C-SEMANTICS.md, *Restrictions*, 11;
  FOLLOWUP-2).
- **The read-only `.rodata` is one range** (PR 21's eighth review): the
  hull of the `.rodata` pieces, when there are any (`Link.Linked.toImage`;
  the nonempty `PT_GNU_RELRO` range a dynamic loader applies to the
  checked file, if it has one, is read-only besides it, as a separate
  range, `Linked.relro`), so an environment
  allocation whose span holds a byte of that hull is no
  `Open.Ops.alloc`, in an unmapped gap between two `.rodata` pieces in
  different segments (a far read-only section) too (the space between the hull and a RELRO range adds no
  read-only restriction: an allocation whose whole span lies there,
  when its bytes are mapped, is a step; one that reaches into
  either range is not, `ImageTests.relro_gap_alloc`,
  `relro_page_alloc`). An execution with any positive span meeting a
  read-only range is not covered from that allocation on
  (docs/C-SEMANTICS.md, *Restrictions*, 12; for the `.rodata` hull's
  gaps, FOLLOWUP-3).
- The driver's post-link check has no units to check until the verified
  backend produces them (`Driver/CheckImage.lean`). The reader refuses a
  static glibc (`STT_GNU_IFUNC`; its `PT_TLS` alone would pass as
another object's thread-local storage). It reads a shared object
  (`ET_DYN` without `PT_INTERP`) under the checker's shared-object
  profile (PIC PRs 4a and 4b; docs/TRUST.md, *Shared objects*), which
  the standalone `lean-cc --check-image` checks, and so does the
  driver's checked `-shared` link (PIC PR 6b; docs/DRIVER.md, *Shared
  objects*). A PIE or shared object given
  to `lean-cc --check-image` is checked at its link addresses; a
  passing full check (not `--loader-only`) gives the `AtBias` facts at
  every bias `BiasOk` admits (`PieTransfer.checkFile_nil_at`,
  docs/design/CODE-MODELS.md). For a hosted link within the check's
  scope, the driver's post-link check reads a dynamically linked
  `ET_EXEC` executable or a PIE, or under `-shared` a shared object
  (with no start symbol and `_fini` as the return label); an
  executable's link outside it (`Driver.uncheckedReason`: lazy binding,
  `-static`, …) is not checked, gets a note, and is refused under
  `-fvcc-require-image-check` (docs/DRIVER.md; #169's twenty-third and
  #187's twelfth reviews).
