# Notes on Kraken for the target lifting

Read at upstream `AeneasVerif/kraken` `7f5cad11d` (2026-12). Kraken is a
recorded source (`docs/SOURCES.md`). These notes record the facts the
lifting (`docs/TARGET-SEMANTICS.md`, milestone 2/3) must account for.

## Programs and layout
- `Program Instr Const := List (Directive Instr Const)`; directives are
  `instr`, `label`, `byteArray`, `word bytes constExpr` (`Layout.lean:53,71`).
- Layouts are abstract: `class Layout p` (start address, instruction sizes),
  `WellFormedLayout` (no overflow, unique labels); theorems quantify over
  layouts. `Executable.addrOf`, `directivesAtAddress` (`Layout.lean:190,210`).
- Labels resolve through `class Labels`; unresolved labels map to an opaque
  `unresolvedLabel`. There is no link step, no sections, relocations,
  GOT/PLT, visibility or preemption: these come from `lean-verified-asm`'s link
  model.
- Immediates/displacements are `ConstExpr` (label, int64, current-instruction
  bounds, add, sub); `sym(%rip)` resolves to `label! sym`.

## State
- `MachineState Data := { data, pc : Int64 }`; x64 `MachineData` = 16 GPRs,
  32 zmm, six status flags, `df`, `dmem : ExtHashMap (BitVec 64) UInt8`.
  No MXCSR, x87 or segment registers.
- Memory is partial: loads need all bytes present, stores never add keys
  (otherwise `nonmem_load`/`nonmem_store`, i.e. MMIO). The stack is plain
  `dmem` through `rsp`; the stack region must be pre-populated.
- Code and data are separate: instructions cannot read code bytes;
  `byteArray`/`word` directives are not placed in `dmem`.

## Step and effects
- `Executable.step e s ret : Effects` (`X64/Semantics.lean:1002`).
- `Effects`: `done`, `unimplemented`, `gp_unaligned`, `divide_error`,
  `invalid_opcode` and `halt` (from Kraken `b20d114`),
  `unaligned_sp` (AArch64 only), `nonmem_load/store`, `undefined` (a
  nondeterministic choice of a `NondetSupportingType`), and
  `require_read/write/exec_access span ok` hooks (`Effects.lean:21`).
- `Effects.All` (`OmniSemantics.lean:73`) is an all-choices interpreter, but
  discharges access requests unconditionally and maps every fault,
  unsupported instruction and MMIO to `False`. **The lifting needs its own
  interpreter**: check `require_*` against the stated mapping, keep faults
  distinct from `unimplemented`, and add trace events.
- **If `pc` is at no directive, `step` returns the same state** (a silent
  stutter). The lifting must turn "pc outside the code" into an explicit
  external-call event or fault.
- Undefined choices: flags of `mul`/`imul` (sf, zf, af, pf), `div`/`idiv`
  (all), logic ops (af), shifts and rotates in several count cases,
  16-bit `bswap` result, remaining flags of `tzcnt`/`lzcnt`/`bsf`/`bsr`/`btc`,
  some `rep` upper-half clearing.
- `divide_error` on zero divisor or quotient overflow. Alignment is checked
  only by aligned SSE/AVX moves and `addps`/`subps`.

## ABI
- `X64/SysV.lean`: `SavedRegs`, `Call d R ra t` (entry alignment, `df = 0`,
  return cell and reservation in separation logic), `Ret`, `ArgU64`,
  `RetU64`. TODOs: vector args, MXCSR/x87 control. No stack arguments,
  structs or varargs.
- Specs are total-correctness Hoare triples (`CallSpec`, `FragmentSpec`,
  `Eventually`), not simulations. External callees need a lifting-level rule
  ("pc at an external symbol ⇒ apply its contract, emit events").

## Coverage gaps relevant to a C compiler
Scalar SSE floating point (`addsd`, `movsd`, `cvt*`, `ucomisd`), `cqo`/`cdq`,
`bt*`, `leave`, `cmps`/`scas`/`lods`, `lock` and atomics, `fs:`/`gs:`,
`ud2`, `syscall`. These are `lean-verified-asm` fork work (its milestones 3, 10).
The milestone-1 placeholder backend (now removed) used `cltd` and `leave`.

## Build
No dependencies (Lean core and `Std` only); module system on; ~25k lines;
about a minute to build on the 192-core host.
