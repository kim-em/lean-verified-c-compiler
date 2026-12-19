# Milestone 13: AArch64, plan

Status: **plan for milestone 13** (PLAN.md, *Milestones* 13), written on
2026-12-19, before any AArch64 code in this repository, against the
commits listed under *Inputs*. It says which parts of the pipeline are
target-independent today and which are x86-64-specific, what target
semantics AArch64 needs and where each part comes from, the ABI
relation, emission and linking, testing, and a sequence of PRs. The
first PRs are refactors that separate target-specific code without
changing what the x86-64 compiler does or what its theorems say.
Section 8 lists the questions that need Kim.

Inputs:
- PLAN.md: *Components*, *Provenance statement*, *The target
  semantics*, *The memory bridge*, *Shared decisions*, milestones 3, 10
  and 13, and *Definition of done*;
- `docs/TARGET-SEMANTICS.md`, `docs/TRUST.md` (*Target genericity*),
  `docs/design/COMPILER-ARCH.md`, `docs/design/ABI-MATCH.md` and
  `docs/design/LINKING.md`;
- the pins in `lake-manifest.json`: `lean-verified-asm` `888f0308`,
  Kraken `35c1bf14` (the fork's `integration` branch), `hardwarefloat`
  `030807f8` and `CFrontend` `82abe900`, read in `.lake/packages`,
  including `lean-verified-asm`'s PLAN.md, STATUS.md and
  `docs/AARCH64-TOOLCHAIN.md`.

**Provenance.** The AArch64 parts are designed from the Arm
Architecture Reference Manual for A-profile (the Arm ARM), the
Procedure Call Standard for the Arm 64-bit Architecture (AAPCS64), ELF
for the Arm 64-bit Architecture (AAELF64) and the System V ABI for the
Arm 64-bit Architecture (SYSVABI64), together with GCC's documentation and
observed `aarch64-linux-gnu-gcc` behaviour. PLAN.md's provenance rules
apply unchanged: no other verified compiler, formal C semantics or
paper about either is consulted. The pinned `Kraken.AArch64` model is
this project's target semantics (it is to AArch64 what `Kraken.X64` is
to x86-64), not a source to copy a design from; no other formalisation
of the Arm architecture is read.

## 0. Summary

- **The pins already carry an AArch64 layer, and no new package is
  needed.** `lean-verified-asm` has `AArch64Asm` (its milestones 14–16
  done: integer encoder, decoder, checker, layout, relocation kinds,
  code models, link model and ELF hygiene; milestone 17, frames and
  calls, in progress). Kraken has `Kraken.AArch64` (integer
  instructions, `AAPCS64` over the integer registers, stack arguments,
  the GOT and TLS relocation operators, linked executables).
  `hardwarefloat` has `AArch64Float`. Missing upstream: the SIMD and FP
  register file and the scalar FP instructions in Kraken, `d8`–`d15` in
  the `AAPCS64` contract, the atomics, and the asm library's frames,
  calls, FP, TLS, hardening and direct ELF output (its milestones 17–22;
  section 3.1).
- **Above `Cfg` the passes are target-neutral in their code but not in
  their proofs.** `Lower.unit` takes the frontend's `Target`, but `lower`
  fixes `Target.x86_64_linux`, the intake asks for that target by name,
  and about 420 occurrences of `x86_64_linux` in the lowering, progress
  and well-typedness proofs (outside the tests) fix it too. Three rules of the trusted C
  semantics follow x86-64 whatever the target is (`C.Mem.addrBound`,
  `C.localAlign`, the `va_list` of an internal variadic call; section
  2.1).
- **Below `Cfg` everything is x86-64's**: the machine language `Mx`,
  selection, the allocator, destruction, placement and emission, their
  proofs, the whole trusted target instance `VerifiedCCSpec/Target/X64/`,
  the ELF reader and the linked-image check, and the driver's tool
  invocations. The `Backend` record (`VerifiedCC/Backend/Target.lean`)
  is the seam, but the shared `Compile.compileWith` still names
  `X64.Select.ShapeExtra`.
- **The plan has five phases** (section 7). In phase R, refactors keep
  x86-64 byte-identical and its statements unchanged. Phase S is the
  AArch64 trusted instance (Kim reviews it). In phase B, the integer
  back end reaches a first linked AArch64 program, with its theorem.
  Phase F brings floating point, varargs, aggregates and complex values
  in AAPCS64. Phase X covers PIE, TLS and hardening as upstream lands
  them. Phases R and S can start now. Phase B's emission waits for the
  asm library's milestone 17, and phase F's FP for its milestone 18 and
  Kraken's FP model.
- **Testing** is by cross GCC and QEMU user mode on x86-64 hosts, using
  the asm library's pinned setup script, plus real hardware for the
  authoritative run (section 6; question Q3).

## 1. Scope and exit

PLAN.md's milestone 13 is "AArch64, as a separately scoped target",
built on Kraken's AArch64 semantics, the companions' AArch64 instances,
"AAPCS64 aggregate and varargs rules (complex values pass as
homogeneous floating-point aggregates), relocations, FP/SIMD register
preservation, and an Arm floating-point environment". It adds "a back
end, not a redesign": the intermediate languages stay target-neutral
above instruction selection.

The milestone's exit, as this plan reads it:
1. `lean-cc --target=aarch64-linux` compiles every unit the AArch64
   intake accepts. Its refinement, safety and totality theorems are
   proved for the AArch64 back end, against an AArch64 target semantics
   over `Kraken.AArch64`, with only the standard axioms.
2. The AArch64 intake covers what the x86-64 intake covers, except for
   the refusals that section 2.1 and the AArch64 rows of
   `docs/C-SEMANTICS.md` document. Each refusal follows from a missing
   upstream feature or from a scope ruling.
3. The tests of PLAN.md's *Testing* that are not x86-64-specific pass on
   AArch64. That means the differential tests against `aarch64-linux-gnu-gcc`,
   the ABI tests in both directions (including HFAs, composites passed
   by reference and varargs), the linked-image check on every linked
   AArch64 output, and the c-testsuite subset the x86-64 intake
   accepts.

Not in this milestone, assuming Q4's recommended option *(pending Q4)*: the concurrency
theorem on AArch64. Milestone 10's theorem is an x86-TSO lifting, and
Arm's memory model (the Arm ARM, *The AArch64 Application Level Memory
Model*) is a separate lifting. Kraken also has no exclusive,
acquire/release or LSE instructions yet. Until then the AArch64 intake
refuses `_Atomic` objects, the atomic builtins and `_Thread_local`
(TLS waits on the asm library's milestone 20 anyway).

## 2. What is target-independent today, and what is x86-64-specific

The survey covers the files at the base commit. "Neutral" means the
definition mentions no x86-64 fact, so an AArch64 back end can use it
as it is. "Fixed" means the definition is generic in shape but
instantiated at x86-64 in a place an AArch64 pipeline would have to
change. "x86-64" means the definition is x86-64's own.

### 2.1 The specification (`VerifiedCCSpec`)

| Part | Files | Status |
|---|---|---|
| C semantics: values, memory, steps, the environment, contracts | `C/*.lean` | neutral in shape: rules take the frontend's `T : Target`; three rules follow x86-64 whatever `T` is (below) |
| Behaviours, refinement, `BSim` | `Sem/Behaviour.lean`, `Sem/Progress.lean` | neutral |
| The trace relation through the ABI | `Sem/Match.lean`, `Sem/MatchSim.lean` | neutral in shape (`EvMatch` is a parameter); its instance is x86-64's |
| Intake predicates | `Frontend/Slice.lean`, `Typed.lean`, `Bounds.lean`, `Names.lean`, `Scoped.lean` | fixed: sizes, alignments and subobjects at `x86_64_linux`, and `Slice.targetName` names it (docs/TRUST.md, *Target genericity*) |
| Compile errors | `Compile/Error.lean` | neutral in content; imports `VerifiedAsm` names only |
| The lifting of Kraken's effect trees | `Target/X64/Lift.lean` | neutral in content: `Out`, `OutA`, `Fault` and `Perms` are generic over Kraken's machine data, and `Fault` already has AArch64's `breakpoint` and `pacFail`. It sits in `Target/X64/` and imports `Kraken.X64` through `Target/X64/Kraken.lean` |
| The machine, loader assumption, link model, events, ABI relation, open semantics, object interface | `Target/X64/{Machine,Link,Event,Abi,Open,Obj}.lean` | x86-64 |
| The main statements | `Correctness.lean` | fixed: `RefinesAt T` and `SafeAt T` take the C-level target, but their machine side names the x86-64 instance (`Open.lts`, `Link.Linked`, `Object`, whose `asm` is a `VerifiedAsm.Program X86Asm.x86_64`); `NoStuckStatement` and the totality statements are x86-64 Linux's only |

The three rules of the C semantics that follow x86-64 whatever `T` is
(docs/TRUST.md, *Target genericity*). Each must change, or be refused
on AArch64, before an AArch64 theorem can mean what it says:
- **`C.Mem.addrBound := 2 ^ 47`** (`C/Mem.lean`). This is x86-64's
  lower canonical half. With the usual 48-bit user address space,
  AArch64 Linux places the initial stack just below `2 ^ 48`, so a
  loaded AArch64 image would have no source state whose blocks fit.
  It has to become a field of the target (`2 ^ 48` for `aarch64_linux`,
  decided with the loader assumption of section 3.2). This is a trusted
  change. It also touches `Bounds`'s `2 ^ 47` rationale.
- **`C.localAlign`** (`C/Step.lean`). It gives an automatic array of 16
  bytes or more an alignment of 16, the System V x86-64 rule that GCC
  follows there. For AArch64, GCC's actual alignment of such locals must
  be observed (probes with `aarch64-linux-gnu-gcc -O0`/`-O2`, `_Alignof`
  versus addresses). Then either the rule becomes per target, or, if GCC
  does the same, the documentation says AAPCS64 does not require it and
  the semantics follows GCC (decision 43).
- **`va_list` of an internal variadic call.** `CallStep.internalVa`
  asks `T.vaList = .sysvX86_64`. On `aarch64_linux` (`vaList =
  .aapcs64`) a call to a variadic function of our units therefore has no
  rule (`C.VaCallOut`). The cursor is abstract at the C level
  (ABI-MATCH.md section 8), so the AAPCS64 case is a new rule plus its
  case of `AbiMatch` for a `va_list` passed to the environment (section 4).

Also: `C.fltFmt` gives AArch64's binary128 `long double` no format, so
a unit that uses a `long double` object fails `C.Linked.WF.objTypes`, as
x86-64's x87 one does. The AArch64 intake refuses `long double` as the
x86-64 intake does *(pending Q5, which covers binary128)*.

### 2.2 The compiler (`VerifiedCC`)

| Part | Files | Status |
|---|---|---|
| Lowering | `Compile/Lower.lean` | fixed: `Lower.unit T` is generic, `lower` applies it at `Target.x86_64_linux` |
| Lowering, progress and well-typedness proofs | `Proof/Lower/*`, `Proof/Progress/*`, `Proof/WellTyped/*`, `Proof/Iface/Lower.lean` | fixed: most theorems are stated at `x86_64_linux` (about 420 occurrences in these four directories, outside the tests); a few are generic in `T` |
| `Lc`, `Cfg`, linearisation, SSA, liveness | `IR/*`, `Compile/{Linearise,Ssa}.lean`, `Proof/{Linearise,Ssa,Lc}/*` | neutral |
| The flat `Cfg` semantics and the memory bridge | `IR/Cfg/Flat.lean`, `Bridge/*` | neutral in what they mention: 64-bit values, a stack growing down from `Image.top`, a 16-byte aligned frame base, 16 bytes below the stack owned (`Flat.Owned`). An AArch64 back end must meet the same layout (`FlatLayout.WF`), and AAPCS64's 16-byte `sp` alignment allows that. Whether AArch64 needs anything the flat layout lacks (for example an `x8` indirect-result register) is settled by B1 (section 7) |
| The pipeline | `Compile/Pipeline.lean` | fixed: `compileWith B` takes a back end but checks `X64.Select.ShapeExtra` itself (`checkLinearised`) whatever `B` is; `compileUnit`, `compileObj` are x86-64's |
| The back-end record | `Backend/Target.lean` | neutral (`target`, `Mach`, `Obj`, `select`, `emit`) |
| `Mx`, its semantics and liveness, selection and its rules, the allocator, destruction, placement, frames, emission | `Backend/X64/*`, `Proof/{Select,Alloc,Destruct,Emit}/*` | x86-64. The allocator and destruction are generic algorithms, but over x86-64's `Mx` and proved against `Mx.lts` (Q2) |
| The shared ABI classifier | `Target/AbiClassify.lean` | x86-64 (`X86Asm.Call.classify`) |
| ELF reader, linked-image model and check, disassembly, PIE transfer | `Target/{Elf,ImageCheck,ImageFast,LinkCheck,Loaded,Disasm,PieTransfer}*` | x86-64: `EM_X86_64`, the `R_X86_64_*` relocations, the x86-64 decoder |

### 2.3 The driver and tests

- The driver (`Driver/*`) has no target option. It prints the target
  `x86_64-pc-linux-gnu` for `-v` and `-dumpmachine` (`Driver/Build.lean`)
  and passes `-march=x86-64 -mtune=generic` to GCC. Its option tables
  are those of x86-64 `as` and `ld` (`Driver/ToolArgs.lean`).
- The frontend's external preprocessor needs a host compiler whose
  `-dumpmachine` starts with the target's `arch`. Preprocessing for
  `aarch64_linux` therefore needs an AArch64 GCC (native, or the cross
  toolchain of section 6).
- Every `tests/` area runs x86-64 code natively. None runs AArch64 code.

## 3. Target semantics: what is needed and where it comes from

### 3.1 Upstream (the pinned packages)

| Need | Where | State at the pins |
|---|---|---|
| Instruction semantics | Kraken `Kraken.AArch64` (`KrakenAArch64`) | integer instructions, loads and stores of every width and addressing mode, `adr`/`adrp`, branches, `brk`/`udf`, `mrs TPIDR_EL0`, BTI/PAC hints, `retaa`/`retab`; the same `Kraken.Effects` trees as x86-64 (so the lifting of section 2.1 applies) |
| SIMD and FP registers, FPCR/FPSR, scalar FP instructions | Kraken fork | missing (asm library milestone 18) |
| Exclusives, acquire/release, LSE, `dmb` | Kraken fork | missing (asm library milestone 20) |
| Calling-convention contract | Kraken `Kraken.AArch64.AAPCS64` | `x19`–`x29` and `sp` preserved, stack arguments; `d8`–`d15` and FPCR missing (its TODO) |
| Program, checker, layout and branch relaxation, printer, JSON | `lean-verified-asm` `AArch64Asm` | done (asm milestone 15) |
| Relocation kinds, code models, link model, range and lowering theorems | `AArch64Asm.Link.*`, `AArch64Asm.Program.CodeModel` | done for the 17 non-TLS kinds (asm milestone 16); TLS kinds in its milestone 20 |
| Encoder and decoder | `AArch64Asm.Encode`, `AArch64Asm.Decode` | done; the encoder's inverse theorem is asm milestone 19 (tested by its oracle until then) |
| Frames, CFI, classifier, varargs | `AArch64Asm` | `VerifiedAsm.Call.Types`, `LayoutRules.aapcs64` and the core's `FrameDesc` done; the rest is asm milestone 17 (in progress), and HFAs and FP arguments are milestone 18 |
| Generic verified fragments | `VerifiedAsm.{Fragment,Verified,Guarded,Linked}`, `AArch64Asm.{Clobbers,Guarded,Linked}` | done (asm 17.1a, 17.1b) |
| Block operations, jump tables, integer builtins, `csel` | `AArch64Asm` | asm milestone 19 |
| Dynamic stack, BTI, PAC, stack protector | `AArch64Asm` | asm milestone 21 |
| Direct ELF output, peephole | `AArch64Asm` | asm milestone 22; until then the object is assembled by `as` from printed text, as x86-64's was before its direct output |
| Floating point (binary32/64 bit-exact, Arm's NaN rules, FPCR) | `hardwarefloat` `AArch64Float` | present at the pin; Kraken does not use it on AArch64 yet |

No new external dependency is needed. As upstream lands each milestone,
the plan needs repins of `lean-verified-asm`, Kraken (through the asm
library's pin) and `hardwarefloat`. Each repin is its own PR, as on
x86-64 (#44, #66).

Cross-repository requests this plan expects to file. Issues go on the
asm library's repository. Kraken changes go through its *Working with
Kraken* rules, and none is posted on a third-party repository:
- an `AAPCS64` contract with `d8`–`d15` (the low 64 bits of `v8`–`v15`)
  and the FPCR control bits, for phase F (asm milestone 18 lists it);
- an AArch64 classifier with the shape of `X86Asm.Call.classify`, shared
  by the compiler and the asm library (PLAN.md, *Components*: "one
  argument classifier and one frame-layout contract"; asm milestone 17);
- a declarative specification of the AArch64 `Program.check`, as asked
  for x86-64 in asm issue #14, so that AArch64 emission's totality can
  be proved.

### 3.2 In this repository: `VerifiedCCSpec/Target/AArch64/`

One instance per target, with the same roles as `Target/X64/`
(docs/TRUST.md, *Target genericity*). Each file is trusted, mutation
tested, and reviewed as the x86-64 ones were:
- `Kraken.lean`: the one import point for `KrakenAArch64`.
- `Machine.lean`: the open process over `Kraken.AArch64`'s
  `Executable.step`, through the shared lifting. Its `Image` and
  loader assumption (`Loaded`) give the code range, the read-only
  ranges, and the stack with its unmapped guard. Every access is checked
  against the mapping, and faults are kept apart from unimplemented
  instructions. Items that differ from x86-64:
  - `sp` alignment: Kraken's `unaligned_sp` effect is a fault, and the
    loader gives a 16-byte aligned `sp`;
  - the return address is in `x30`, not on the stack;
  - `x18`, the platform register, is never written by our code and is
    not assumed preserved by the environment (AAPCS64 6.1.1 leaves it to
    the platform);
  - `x16` and `x17` (IP0, IP1) may be changed between a `bl` and the
    callee's first instruction (veneers and PLT entries), so the
    relation never reads them;
  - the address bound of section 2.1: user addresses below `2 ^ 48`.
- `Link.lean`: linked programs as LINKING.md describes them for x86-64,
  over the asm library's AArch64 link model (`AArch64Asm.Link.Model`),
  with the AArch64 relocation kinds: `R_AARCH64_CALL26`, `JUMP26`,
  `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, the `LDST*_ABS_LO12_NC`
  family, `ABS64` and `PREL32` first. The GOT kinds come with PIE
  (phase X). A linker veneer is code that no unit of ours contains. The
  first slice refuses links that need one: the image check proves that
  every `bl`/`b` of ours reaches its target directly. A link whose
  `.text` hull exceeds the ±128 MiB of `CALL26` is refused, so the
  theorem says nothing of it.
- `Event.lean` and `Abi.lean`: section 4.
- `Open.lean`: the open semantics labelled by `A64Event`, with the
  boundary at our `.text` and the environment's return label, as
  `Target/X64/Open.lean` has it.
- `Obj.lean`: the object interface (`Object` with a
  `VerifiedAsm.Program AArch64Asm.aarch64`).

The floating-point environment (PLAN.md, *Shared decisions*, and
milestone 13's "Arm floating-point environment") is the FPCR analogue of
MXCSR: round to nearest, no traps enabled, flush-to-zero (`FZ`) clear,
`DN` (default NaN) clear, and `AH` and `FIZ` clear where FEAT_AFP is
implemented,
whenever compiled code has control. This is a premise on concrete
executions, recorded in `docs/PROFILE.md` and `docs/TRUST.md`. Which NaN
bits each operation may produce is `AArch64Float`'s (its `Policy` and
`C/Permitted` modules), the counterpart of the x86-64 rules in
`docs/C-SEMANTICS.md`, *Floating point*.

The statements (`Correctness.lean`) need AArch64 instances: Q1.

## 4. The ABI relation

The x86-64 relation is `Abi.EvMatch` over `Abi.AbiMatch : C.Event →
X64Event → Prop` (ABI-MATCH.md). The AArch64 relation has the same
shape in its own trusted files:
- **`A64Event`** (`Event.lean`). The constructors are those of
  `X64Event` (`callOut`, `extRet`, `callIn`, `retOut`, `mem`, `envStep`,
  `exit`, `abort`, `mainExit`). The states differ: `ArgState` holds
  `x0`–`x7`, `x8` (the indirect-result location register), `v0`–`v7`
  (once Kraken has them), `sp`, `x30` and the data memory. `RetState`
  holds `x0`–`x1` (a composite of up to 16 bytes comes back in `x0`/`x1`),
  `v0`–`v3` (an HFA of up to four members) and the data memory. AArch64
  has no `%al` rule, and on Linux a variadic call passes its named and
  unnamed arguments by the same rules (AAPCS64, *Parameter passing*), so
  `callOut` needs no extra field. `mem` keeps the per-instruction
  accesses. AArch64 has no `xchg` flag; the atomic forms come with Q4.
- **`AbiMatch` for AAPCS64** (`Abi.lean`). It goes through the shared
  AArch64 classifier (section 3.1) and covers, by AAPCS64's
  parameter-passing stages:
  - integer and pointer arguments in `x0`–`x7`, then 8-byte slots on
    the stack from the entry `sp` (the NSAA). Unlike x86-64 there is no
    return address on the stack. AAPCS64 leaves the upper bits of an
    argument narrower than its register unspecified, and the relation
    reads only the argument's own width;
  - a 16-byte-aligned argument (`__int128`, a composite aligned to 16)
    in an even-numbered register pair, or on the stack with the
    NSAA rounded up to 16;
  - composites of at most 16 bytes in one or two registers, or on the
    stack; composites larger than 16 bytes passed by reference to a
    caller-made copy, and the relation reads that copy from the
    snapshot memory;
  - a result larger than 16 bytes in caller memory at `x8` (indirect
    result), not passed as a hidden first argument as on x86-64;
  - `float`/`double` in `v0`–`v7` (low 32/64 bits), and HFAs (up to
    four members of one floating type) in consecutive `v` registers or
    entirely on the stack. `float _Complex` and `double _Complex`
    are HFAs of two members (PLAN.md, milestone 13);
  - `va_list` passed to the environment: AAPCS64's structure (`__stack`,
    `__gr_top`, `__vr_top`, `__gr_offs`, `__vr_offs`, AAPCS64 Appendix
    *Variable argument lists*), related to the C-level cursor as the
    x86-64 case relates System V's (ABI-MATCH.md section 8).
- **`AccsMatch`**: the volatile-access correspondence is
  target-neutral in content (address, width, bytes) and carries over.

The integer part (everything above except FP, HFAs and `va_list`)
lands first, in phase S. The FP part lands in phase F.

## 5. Emission and linking

- **Machine language.** `Backend/AArch64/Mx.lean` plays the role of
  x86-64's `Mx`, with the same restrictions by construction:
  - virtual registers;
  - flags fused with their consumers (D4 of COMPILER-ARCH.md), using
    `cmp` with `cset`, `csel` and `b.cond`;
  - pseudo-instructions for calls and division;
  - three-address arithmetic, which AArch64 has natively, with
    immediates restricted to what the asm library's encoder accepts
    (bitmask and shifted immediates), and a general lowering through
    `movz`/`movk` otherwise (totality: oversized constants have a
    general lowering).

  Integer division does not fault on AArch64: `sdiv`/`udiv` by zero give
  0. The source's undefined cases are still undefined in `Mx`, so
  selection needs no check.
- **Allocation, destruction and placement.** Either reused from x86-64,
  made generic over the machine language (Q2, recommended), or copied.
  Placement uses the callee-saved `x19`–`x28` and spill slots. It never
  uses `x18`, and never keeps a value in `x16`/`x17` across a call.
  Scratch registers for sequences come from `x9`–`x15`.
- **Frames.** The asm library's AAPCS64 frame (`FrameDesc`, asm
  milestone 17): `stp x29, x30, [sp, #-n]!`, the frame record, callee
  saves, the 16-byte `sp` alignment and CFI. Stack probes go one page at
  a time for frames larger than the guard, as on x86-64 (`str xzr` at
  each new page).
- **Output.** The emitted unit is an `AArch64Asm` checked program,
  printed and assembled by `as` (direct ELF output is asm milestone 22).
  The printer is trusted, as on x86-64. The linked-image check (below)
  checks what `as` and `ld` produced.
- **Linking.** `gcc`/`ld` for AArch64, non-PIC static linking first (the
  small code model: `adrp` with a `:lo12:` offset for data, `bl` for
  calls). The ELF reader gets `EM_AARCH64` (183) and the `R_AARCH64_*`
  dynamic relocations (`GLOB_DAT`, `JUMP_SLOT`, `RELATIVE`, `COPY`) when
  PIE lands. The linked-image model decodes our pieces with
  `AArch64Asm.Decode` and compares them with the directives, as
  `Target/ImageCheck.lean` does with the x86-64 decoder.
- **Driver.** `--target=aarch64-linux` (default `x86_64-linux`). The
  target selects the frontend's `Target`, the back end, the tool
  prefix or the tool names (section 6), the `-march` flag
  (`-march=armv8-a`), and the image check's ELF machine. `-dumpmachine`
  prints an AArch64 Linux triple for that target.

## 6. Testing

- **Where AArch64 code runs.** x86-64 hosts use cross tools and QEMU
  user mode. Real AArch64 hardware gives the authoritative run. The asm
  library already has both: `scripts/setup-aarch64-cross.sh` installs
  the pinned Arm GNU Toolchain 15.2.Rel1 (GCC 15.2.1, binutils 2.45.1,
  glibc 2.42) and QEMU 11.1.4 user mode, with checked hashes and no
  root. Its hosted `ubuntu-24.04-arm` job is the authoritative check
  (`docs/AARCH64-TOOLCHAIN.md`). This plan reuses its conventions:
  - tools are called by their native names, through a wrapper
    directory on `PATH`;
  - every AArch64 program a test runs is prefixed with `${LXA_EXEC:-}`;
  - Lean programs run natively.

  The x86-64 baseline here is the benchmark machine's GCC 11.5 and
  binutils 2.41 (`docs/TOOLCHAIN.md`). The AArch64 baseline is a
  separate pin (Q3).
- **Areas** *(pending Q3)*. A new `tests/run.sh` area, `aarch64`, holds the AArch64
  counterparts of `fixtures`, `abi`, `difftest`, `link-image` and
  `separate-link`. It runs only where the tools are present, and reports
  a skip as a skip, never as a pass.
- **What is checked:**
  - differential tests against `aarch64-linux-gnu-gcc -O0`/`-O2` on the
    accepted corpus;
  - ABI tests in both directions: generated code calls GCC and GCC calls
    generated code. They use the asm library's acceptance signature (an
    HFA, a composite over 16 bytes, an even-register-pair argument, a
    stack-spilled argument, the indirect result) and a variadic version;
  - the linked-image check on every linked AArch64 output, including a
    negative test that changes one instruction word;
  - c-testsuite under QEMU for the subset the AArch64 intake accepts;
  - the AArch64 refusal fixtures (section 2.1).
- **Lean-level tests.** Selection, `Mx` semantics and emission get
  `#guard` tests as the x86-64 back end has them. They run in the
  ordinary `lake build`, with no AArch64 tools.

## 7. The sequence of PRs

Each PR is one PR-brief unit with its own Codex rounds. "TRUSTED" marks
a change to `VerifiedCCSpec`. A change to `Correctness.lean`'s statement
text waits for Kim.

**Pending Kim's answers.** This sequence assumes the recommended option
of each question in section 8. Each step that depends on one is marked
*(pending Qn)*: R5 and B3 (Q2), S6 (Q1), the `aarch64` test area and
its tool pins (Q3), the refusal of atomics and `_Thread_local` in S2
(Q4), and the refusal of `long double` in S2 (Q5). If Kim chooses
another option, those steps change and the rest stand. R1–R4, S1, S3–S5,
B1, B2 and B4–B6 do not depend on any of the five questions.

**Phase R: refactors, x86-64 unchanged.** Each keeps every emitted
`.s`/`.o` byte-identical and every statement in `scripts/main-statements.txt`
unchanged (`scripts/statement-deps.sh` goldens unchanged, apart from
moved modules).
- **R1. The back end owns its selection premise.** `Backend` gains
  `ready : Cfg.Unit → Bool`, the decided premise its selection takes
  beyond `Cfg.Ok`. `Compile.checkLinearised` and `compileWith` read
  `B.ready` instead of naming `X64.Select.ShapeExtra.check`, and
  `Backend.x64.ready` is `ShapeExtra.check`. After this, the shared
  pipeline names no x86-64 definition. Untrusted, small.
- **R2. The lifting leaves `Target/X64/`.** `Target/X64/Lift.lean` moves
  to `VerifiedCCSpec/Target/Lift.lean` and imports only the target-neutral Kraken
  modules it uses (effect trees, machine states, `Mem`), not
  `Kraken.X64`, with names unchanged. TRUSTED by location, no change in content.
- **R3. The C-level target is a back-end field.** `Backend` gains
  `cTarget : LeanCFrontend.Target`, and `lower` becomes `lowerAt T` with
  `compileWith` passing `B.cTarget`. `Backend.x64.cTarget =
  Target.x86_64_linux`, and the x86-64 lemmas are restated through
  `lowerAt Target.x86_64_linux` (definitional, no proof change beyond
  unfolding).
- **R4. Proofs generic in the C-level target** (several PRs, one
  directory each: `Proof/WellTyped`, `Proof/Progress`, then
  `Proof/Lower` in two or three parts). Theorems stated at
  `x86_64_linux` become theorems for every `T` satisfying a
  `Target.Supported T` predicate (LP64, little-endian, 8-bit bytes,
  `T.pointer = ⟨8, 8⟩`, and whatever else the proofs use; each use is
  listed in the PR). `Target.Supported x86_64_linux` and
  `Target.Supported aarch64_linux` are each proved by `decide`. The
  x86-64 theorems become instances. This is the largest refactor, and
  phase B's theorem needs it. It can run in parallel with phase S.
- **R5. Generic machine-level passes** *(pending Q2)*. Liveness, the allocator,
  destruction and their proofs become generic over a machine language
  given by a structure: blocks, terminators, edges, uses and defines of
  virtual registers, renaming, and a semantics with the rename lemma
  the allocator's proof uses. x86-64's `Mx` is the first instance.
  Two or three PRs, once Q2 is answered.

**Phase S: the AArch64 trusted instance** (TRUSTED; the coordinator
reviews it, and Kim's ledger gets each new TRUST premise):
- **S1. Target-dependent C rules** (section 2.1): `addrBound` per
  target; `localAlign` after the GCC probes; AAPCS64 `va_list` and
  `internalVa`. Each rule gets its own mutants. x86-64's values are
  unchanged.
- **S2. Intake per target**: `Slice`, `Typed` and `Bounds` take `T`,
  and the AArch64 refusals of sections 1 and 2.1 (atomics and TLS,
  *pending Q4*; `long double`, *pending Q5*; FP until phase F) are rows of `docs/C-SEMANTICS.md`. The x86-64
  intake keeps exactly its current acceptance, and the intake fixtures
  are unchanged.
- **S3. `Target/AArch64/{Kraken,Machine}.lean`** and the loader
  assumption, with `docs/TARGET-SEMANTICS.md`'s AArch64 sections and
  `docs/TRUST.md` entries.
- **S4. `Target/AArch64/{Link,Obj}.lean`**: linked programs and the
  object interface, with veneers refused.
- **S5. `Target/AArch64/{Event,Abi,Open}.lean`**: the integer part of
  the ABI relation and the open semantics.
- **S6. The AArch64 statements** in the form Kim chooses *(pending Q1)*.

**Phase B: the integer back end** (needs R1, R3 and R5, and asm
milestone 17 for B4):
- **B1.** `Backend/AArch64/Mx.lean` and its semantics, with `#guard`
  tests.
- **B2.** Selection from proved rules with the coverage check, as
  SSA.md section 10 did for x86-64.
- **B3** *(pending Q2)*. Allocation, destruction and placement, through R5's generic
  passes (or copies, Q2).
- **B4.** Frames, calls and emission against `Kraken.AArch64`, with
  `Emit.correct` for AArch64. This needs the asm library's frames and
  classifier (its milestone 17) and a repin.
- **B5.** The ELF reader and the linked-image check for AArch64, and the
  driver's `--target`.
- **B6.** The AArch64 theorems proved (refinement, safety, totality),
  and the `aarch64` test area with the differential, ABI and image-check
  tests: the first exit point, integer programs end to end.

**Phase F: FP, aggregates and varargs** (needs asm milestone 18 and
Kraken's FP model): FP selection and emission; the FPCR premise; HFAs
and complex values; composites passed by reference; AAPCS64 varargs in
both directions; the FP part of `AbiMatch`; `d8`–`d15` preservation.

**Phase X: what upstream unlocks later**: PIE and PIC (the GOT kinds,
asm 16 and 19), TLS (asm 20), BTI/PAC and the stack protector (asm 21),
direct ELF output (asm 22), and the concurrency theorem if Q4 includes
it.

The order constraints: R1, R2 and R3 are independent of each other. R4
follows R3. S1 and S2 follow R3. S3–S5 follow R2. B1–B3 follow R5. B4
follows S3–S5 and asm 17. B6 follows everything else in phases R, S and
B.

## 8. Questions for Kim

- **Q1. The form of the AArch64 statements.**
  - (a) Generalise `Correctness.lean` over a machine-target record (its
    object type, link, image, open semantics, loader assumption,
    footprint and ABI relation). The x86-64 statements become instances
    of it, and `scripts/CheckStatementType.lean` checks that each
    instance unfolds to today's statement.
  - (b) A second trusted file, `CorrectnessAArch64.lean`, with parallel
    statements. The x86-64 text is untouched.
  - (c) (a) restricted to `RefinesAt`/`SafeAt` now, and the other
    statements later.

  Recommendation: (a), written after S5, when both instances exist, so
  that the record's fields come from two real instances. One audit
  surface is easier to review than two copies of 700 lines.
- **Q2. The allocator and destruction for a second machine language.**
  - (a) Make them generic (R5) and prove them once.
  - (b) Copy them and their proofs for AArch64.
  - (c) Make the algorithms generic but keep two proofs.

  Recommendation: (a). The proofs use few properties of instructions
  (uses, defines, renaming), and a copy doubles every later change.
- **Q3. Where AArch64 tests run, and the AArch64 tool pins.**
  - (a) Locally on x86-64 with the asm library's pinned cross toolchain
    and QEMU (GCC 15.2.1, binutils 2.45.1, glibc 2.42, QEMU 11.1.4),
    plus a weekly hosted `ubuntu-24.04-arm` run on `main`.
  - (b) An AArch64 EC2 instance (Graviton) as a second bench, natively.
  - (c) QEMU only.

  Recommendation: (a). It needs no new machine, matches the asm
  library's gate, and keeps hosted CI off the PR path (#207). (b) can
  follow if AArch64 benchmarks are wanted.
- **Q4. Concurrency on AArch64.**
  - (a) Out of milestone 13: the AArch64 intake refuses atomics, and
    Arm's memory model is a later milestone.
  - (b) In milestone 13, once Kraken has the instructions.
  - (c) Atomics under the sequential semantics only (milestone 9's
    scope), with the concurrency theorem later.

  Recommendation: (a). PLAN.md's milestone 13 does not list it, and
  neither Kraken nor the asm library has the instructions yet.
- **Q5. `long double` on AArch64** (binary128, which `hardwarefloat`
  models in `AArch64Float.F128`).
  - (a) Refuse it, as on x86-64 today.
  - (b) Support it through soft-float calls (`__addtf3` and the rest of
    libgcc), which would be new external calls with contracts.
  - (c) Support it inline.

  Recommendation: (a) for milestone 13.

## 9. Risks

- **R4's size.** Making the lowering proofs generic in `T` touches many
  files that other agents change. Doing it one directory at a time, each
  PR mechanical (a `variable (T) (hT : Target.Supported T)` plus
  restatements), keeps the conflicts short.
- **Upstream timing.** B4 waits for asm milestone 17, and phase F waits
  for Kraken's FP model. Phases R and S, and B1–B3, do not wait.
- **Veneers and the image check.** Refusing links that need veneers keeps
  the first slice simple. Large programs (milestone 12's) will need them
  modelled. The asm library's link model already has `relocSym` through
  a veneer, so modelling them belongs with that milestone's work.
- **`x18` and foreign code.** Never using `x18` is safe whatever the
  platform reserves it for, and costs one register.
