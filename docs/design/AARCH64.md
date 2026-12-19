# Milestone 13: AArch64, plan

Status: **plan for milestone 13** (PLAN.md, *Milestones* 13), written on
2026-12-19, before the AArch64 back end exists, against the commits
listed under *Inputs*. Some AArch64 work is already in the tree: the
frontend's `Target.aarch64_linux` profile, and the C semantics'
explicit AAPCS64 restrictions with their tests (`docs/C-SEMANTICS.md`:
the AAPCS64 `va_list` and the AArch64 complex-division guard). This plan
says:
- which parts of the pipeline are target-independent today and which
  are x86-64-specific;
- what target semantics AArch64 needs, and where each part comes from;
- the ABI relation, emission and linking, and testing;
- a sequence of PRs.

The first PRs are refactors that separate target-specific code without
changing what the x86-64 compiler does or what its theorems say.
Section 8 lists the questions that need Kim.

Inputs:
- PLAN.md: *Components*, *Provenance statement*, *The target
  semantics*, *The memory bridge*, *Shared decisions*, *Testing*,
  milestones 3, 10 and 13, and *Definition of done*;
- `docs/TARGET-SEMANTICS.md`, `docs/TRUST.md` (*Target genericity*, *The
  finite stack*), `docs/C-SEMANTICS.md`, `docs/design/COMPILER-ARCH.md`,
  `docs/design/ABI-MATCH.md` and `docs/design/LINKING.md`;
- the pins in `lakefile.toml` and `lake-manifest.json`, read in
  `.lake/packages` at these revisions:
  - `lean-verified-asm` `d905d0e3`, including its PLAN.md, STATUS.md,
    `docs/ASM-aarch64.md` and `docs/AARCH64-TOOLCHAIN.md`;
  - Kraken `35c1bf14`, the fork's `integration` branch. This repository
    pins Kraken directly and the asm library pins it too, at the same
    revision;
  - `hardwarefloat` `030807f8`;
  - `LeanCFrontend` `92db4912`.

**Provenance.** The AArch64 parts are designed from these documents:
- the Arm Architecture Reference Manual for A-profile (the Arm ARM);
- the Procedure Call Standard for the Arm 64-bit Architecture (AAPCS64);
- ELF for the Arm 64-bit Architecture (AAELF64);
- the System V ABI for the Arm 64-bit Architecture (SYSVABI64);
- GCC's documentation and observed behaviour of the AArch64 GCC.

PLAN.md's provenance rules apply unchanged: no other verified compiler,
formal C semantics, or paper about either is consulted. The pinned
`Kraken.AArch64` model is this project's target semantics: it is to
AArch64 what `Kraken.X64` is to x86-64, not a source to copy a design
from. No other formalisation of the Arm architecture is read.

## 0. Summary

- **The pins already carry an AArch64 layer, and no new package is
  needed.**
  - `lean-verified-asm` has `AArch64Asm`. Its milestones 14–16 are done:
    the integer encoder, decoder, checker, layout, relocation kinds,
    code models, link model and ELF hygiene. Milestone 17, frames and
    calls, is in progress.
  - Kraken has `Kraken.AArch64`: integer instructions, `AAPCS64` over
    the integer registers with stack arguments, the GOT and TLS
    relocation operators, and linked executables.
  - `hardwarefloat` has `AArch64Float`.

  Missing upstream (section 3.1): in Kraken, the SIMD and FP register
  file, the scalar FP instructions, `d8`–`d15` in the `AAPCS64`
  contract, and the atomics; in the asm library, frames, calls, FP,
  TLS, hardening and direct ELF output (its milestones 17–22).
- **Above `Cfg` the passes are target-neutral in their code but not in
  their proofs or checks.**
  - `Lower.unit` takes the frontend's `Target`, but `lower` fixes
    `Target.x86_64_linux`.
  - The intake asks for that target by name, and so do
    `checkLowered`'s `Typed.check`.
  - About 420 occurrences of `x86_64_linux` in the lowering, progress
    and well-typedness proofs (outside the tests) fix it too.
  - The trusted C semantics and the memory bridge have x86-64 facts
    built in (section 2.1, section 2.2): the `2 ^ 47` address bound,
    the 8-byte return slot below the frame base, `C.localAlign`, and
    System V `va_list` steps.
- **Below `Cfg` everything is x86-64's**:
  - the machine language `Mx`, selection, the allocator, destruction,
    placement, emission and their proofs;
  - the whole trusted target instance `VerifiedCCSpec/Target/X64/`;
  - the ELF reader and the linked-image check;
  - the driver's tool invocations and its separate-link replay.

  The `Backend` record (`VerifiedCC/Backend/Target.lean`) is the seam,
  but the shared `Compile.compileWith` still names
  `X64.Select.ShapeExtra`.
- **The plan has five phases** (section 7):
  - **R**, refactors that keep x86-64 byte-identical and its statements
    unchanged;
  - **S**, the AArch64 trusted instance, with source and bridge
    parameters (Kim reviews it);
  - **B**, the integer back end over the then-current integer domain of
    the intake, with its theorems: the first exit;
  - **F**, floating point, then aggregates, HFAs, complex values and
    AAPCS64 varargs as the target-neutral intake admits them;
  - **X**, PIE, TLS and hardening as upstream lands them.

  Phases R and S can start now, and section 7 gives the dependencies.
  B4 waits for the asm library's milestone 17. F's FP part waits for
  its milestone 18 and for Kraken's FP model.
- **Testing** uses cross GCC and QEMU user mode on x86-64 hosts, with
  the asm library's pinned setup script, plus real AArch64 hardware
  (section 6; Q3).

## 1. Scope and exit

PLAN.md's milestone 13 is "AArch64, as a separately scoped target". It
is built on Kraken's AArch64 semantics, the companions' AArch64
instances, and "AAPCS64 aggregate and varargs rules (complex values
pass as homogeneous floating-point aggregates), relocations, FP/SIMD
register preservation, and an Arm floating-point environment". It adds
"a back end, not a redesign": the intermediate languages stay
target-neutral above instruction selection.

The milestone's exit, as this plan reads it:
1. **Theorems.** `lean-cc --target=aarch64-linux` compiles every unit the
   AArch64 intake accepts. The AArch64 instances of all four main
   statements are proved for the AArch64 back end against an AArch64
   target semantics over `Kraken.AArch64`, with only the standard
   axioms and an independent kernel's recheck. The four are
   refinement, the absence of unexpected stuck states
   (`NoStuckStatement`'s counterpart), safety and totality (section 8,
   Q1).
2. **Domain.** The AArch64 intake accepts what the x86-64 intake accepts,
   except for the refusals in section 2.4's matrix. Each refusal has a
   row in `docs/C-SEMANTICS.md` and its reason: a missing upstream
   feature, or a scope ruling.
3. **Tests.** The items of PLAN.md's *Testing* that the chosen domain
   reaches pass on AArch64, as section 6 lists them:
   - the differential tests against the AArch64 GCC;
   - the ABI tests in both directions;
   - the linked-image check on every linked AArch64 output;
   - unwinding through emitted frames (`gdb` backtraces, as on x86-64);
   - reproducibility (the same object from the same input);
   - the proof-hygiene gates (axioms, audit, statement dependencies),
     which run on the host and need no AArch64 tools;
   - the c-testsuite runs, over the AArch64 accepted set (section 6).

   Not in this exit: the real-program tests of milestone 12, and the
   performance targets. Those are measured on the x86-64 bench, and an
   AArch64 bench is Q3(b).

Not in this milestone, assuming Q4's recommended option *(pending Q4)*:
the concurrency theorem on AArch64. Milestone 10's theorem is an
x86-TSO lifting. Arm's memory model (the Arm ARM, *The AArch64
Application Level Memory Model*) would be a separate lifting, and
Kraken has no exclusive, acquire/release or LSE instructions yet. Until
then the AArch64 intake refuses `_Atomic` objects and the atomic
builtins. `_Thread_local` is refused for a separate reason: TLS waits
for the asm library's milestone 20 (phase X), whatever Q4 says.

## 2. What is target-independent today, and what is x86-64-specific

The survey covers the files at the base commit. The tables use three
terms:
- **neutral**: the definition mentions no x86-64 fact, so an AArch64
  back end can use it as it is;
- **fixed**: the definition is generic in shape, but instantiated at
  x86-64 in a place an AArch64 pipeline must change;
- **x86-64**: the definition is x86-64's own.

### 2.1 The specification (`VerifiedCCSpec`)

| Part | Files | Status |
|---|---|---|
| C semantics: values, memory, steps, the environment, contracts | `C/*.lean` | neutral in shape: the rules take the frontend's `T : Target`. Some rules follow x86-64 whatever `T` is, and a few have explicit AArch64 cases (below) |
| Behaviours, refinement, `BSim` | `Sem/Behaviour.lean`, `Sem/Progress.lean` | neutral |
| The trace relation through the ABI | `Sem/Match.lean`, `Sem/MatchSim.lean` | neutral in shape (`EvMatch` is a parameter); its instance is x86-64's |
| Layout-sensitive intake predicates | `Frontend/Slice.lean`, `Typed.lean`, `Bounds.lean` | fixed: sizes, alignments and subobjects at `x86_64_linux`, and `Slice.targetName` names it (docs/TRUST.md, *Target genericity*). `Names.lean` (symbol spelling) and `Scoped.lean` (lexical binding) do not depend on the target |
| Compile errors | `Compile/Error.lean` | neutral in content; imports `VerifiedAsm` names only |
| The lifting of Kraken's effect trees | `Target/X64/Lift.lean` | neutral in content: `Out`, `OutA`, `Fault` and `Perms` are generic over Kraken's machine data, and `Fault` already has AArch64's `breakpoint` and `pacFail`. It sits in `Target/X64/` and imports `Kraken.X64` through `Target/X64/Kraken.lean` |
| The machine, loader assumption, link model, events, ABI relation, open semantics, object interface | `Target/X64/{Machine,Link,Event,Abi,Open,Obj}.lean` | x86-64 |
| The main statements | `Correctness.lean` | fixed: `RefinesAt T` and `SafeAt T` take the C-level target, but their machine side names the x86-64 instance (`Open.lts`, `Link.Linked`, and `Object`, whose `asm` is a `VerifiedAsm.Program X86Asm.x86_64`); `NoStuckStatement` and the totality statements are x86-64 Linux's only |

These parts of the C semantics follow x86-64 or the System V ABI. Each
must change before an AArch64 theorem can mean what it says, or the
construct must be refused on AArch64:
- **`C.Mem.addrBound := 2 ^ 47`** (`C/Mem.lean`). This is x86-64's lower
  canonical half. With a 48-bit user address space, AArch64 Linux places
  the initial stack just below `2 ^ 48`, so a loaded AArch64 image would
  have no source state whose blocks fit. The bound has to become a
  property of the target. The AArch64 profile is a 48-bit address space,
  `2 ^ 48`, stated with the loader assumption (section 3.2). It is
  carried through the ELF reader, the loader assumption and the memory
  bridge (section 2.2), which repeats the bound. This is a trusted change,
  and it touches `Bounds`'s `2 ^ 47` rationale.
- **`C.localAlign`** (`C/Step.lean`). It gives an automatic array of 16
  bytes or more an alignment of 16. That is the System V x86-64 rule
  (psABI §3.1.2), which GCC follows. The alignment in the semantics is a
  guarantee that a program may observe, through a pointer-to-integer
  conversion (C17 6.3.2.3p6). One compiled frame's addresses show a
  placement, not a guarantee, so the AArch64 rule is not taken from GCC
  probes. AAPCS64 has no such rule, and C17 guarantees only the
  alignment of the type and of an alignment specifier (6.2.8, 6.7.5p6).
  So `localAlign` on AArch64 gives exactly that. The AArch64 back end may
  still place locals more strictly, which refines it. The rule becomes
  per target (S1), and x86-64's value is unchanged.
- **Variadic definitions on AArch64.** On `aarch64_linux`
  (`vaList = .aapcs64`), the semantics is explicitly outside its domain
  at a call to a variadic function of our units (`C.VaCallOut`,
  `call_va_aapcs64_out`) and at `va_start`
  (`NodeInSlice`, `va_out_of_slice_aapcs64`; docs/C-SEMANTICS.md). The
  System V parts are `vaFixed`, `vaLayout`, `VaListGet`, the slot
  metadata and the environment's operations on the save area. Supporting
  AAPCS64 needs rules for:
  - `va_start`, `va_arg` from the general and the FP/SIMD save areas
    and from the stack, `va_copy` and `va_end`;
  - the save areas' lifetime;
  - the foreign access to the 32-byte record and its save areas
    (section 4).

  They must keep C17's compatible-type exceptions and lifetime rules
  (6.5.2.2p7, 7.16.1.1–7.16.1.4). This is phase F's (F3), not S1's. Until
  then the AArch64 intake refuses variadic definitions, as the x86-64
  intake does today (`checkFunction`).
- **Complex division** (`C/Complex.lean`, `CplxOpOk`). A `double
  _Complex` division is defined only when `T.arch = "x86_64"`, because
  AArch64 GCC contracts parts of the division algorithm
  (docs/C-SEMANTICS.md). The AArch64 complex slice (F2) needs an AArch64
  rule and its refinement, or the intake refuses the operation. Its
  tests use runtime operands, since constant folding removes the
  guarded operation.
- **`long double`.** `C.fltFmt` gives AArch64's binary128 `long double`
  no format, so a unit that uses a `long double` object fails
  `C.Linked.WF.objTypes`, as one that uses x86-64's x87 type does. The
  AArch64 intake refuses `long double` as the x86-64 intake does *(pending
  Q5)*.
- **Floating-point results.** The C and IR layers relate floating
  operations through the C-level predicates (`C.FltBin` and its kin in
  `C/Float.lean`). These include the sets of permitted quiet-NaN
  payloads, and they stay as they are. On AArch64 the target-side
  obligation is an admission lemma per operation: Kraken's result, which
  follows `AArch64Float`'s hardware policy, is in the C relation's
  permitted set. `AArch64Float.C.Permitted` is the place for those
  lemmas. The C relation is not replaced by the hardware result
  (decision 72).

### 2.2 The compiler (`VerifiedCC`)

| Part | Files | Status |
|---|---|---|
| Lowering | `Compile/Lower.lean` | fixed: `Lower.unit T` is generic; `lower` applies it at `Target.x86_64_linux`, after `sourceCheck`, which is x86-64's |
| The pipeline's checks after lowering | `Compile/Pipeline.lean` (`checkLowered`) | fixed: `Typed.check` at `x86_64_linux` |
| Lowering, progress and well-typedness proofs | `Proof/Lower/*`, `Proof/Progress/*`, `Proof/WellTyped/*`, `Proof/Iface/Lower.lean` | fixed: most theorems are stated at `x86_64_linux` (about 420 occurrences in these four directories, outside the tests); a few are generic in `T` |
| `Lc`, `Cfg`, linearisation, SSA, liveness | `IR/*`, `Compile/{Linearise,Ssa}.lean`, `Proof/{Linearise,Ssa,Lc}/*` | neutral, within what the IR can express: `IR.Bits` stops at 64 and signatures carry scalar types, so `__int128` values and composite arguments are not representable yet, on either target |
| The flat `Cfg` semantics and the memory bridge | `IR/Cfg/Flat.lean`, `Bridge/*` | fixed, by three x86-64 facts besides the 64-bit values and a stack growing down from `Image.top`: `FlatLayout.Private` tests `a < 2 ^ 47`; `FrameLayout.WF` reserves 8 bytes below the frame base (x86-64's return slot); `EnvStackOk` uses `stackLo + 8`. An AArch64 call pushes nothing, so the AArch64 layout has no return slot: its frame record is part of the callee's frame. These become parameters (R6) |
| The pipeline | `Compile/Pipeline.lean` | fixed: `compileWith B` takes a back end, but checks `X64.Select.ShapeExtra` itself (`checkLinearised`) whatever `B` is; `compileUnit` and `compileObj` are x86-64's |
| The back-end record | `Backend/Target.lean` | neutral (`target`, `Mach`, `Obj`, `select`, `emit`) |
| `Mx`, its semantics and liveness, selection and its rules, the allocator, destruction, placement, frames, emission | `Backend/X64/*`, `Proof/{Select,Alloc,Destruct,Emit}/*` | x86-64. The allocator and destruction are generic algorithms, but run over x86-64's `Mx` and are proved against `Mx.lts` (Q2) |
| The shared ABI classifier | `Target/AbiClassify.lean` | x86-64 (`X86Asm.Call.classify`) |
| ELF reader, linked-image model and check, disassembly, PIE transfer | `Target/{Elf,ImageCheck,ImageFast,LinkCheck,Loaded,Disasm,PieTransfer}*` | x86-64: `EM_X86_64`, the `R_X86_64_*` relocations, the x86-64 decoder and `objdump` cross-check, 4 KiB pages for `PT_LOAD` congruence |

### 2.3 The driver and tests

- **Target.** The driver (`Driver/*`) has no target option:
  - it prints the target `x86_64-pc-linux-gnu` for `-v` and
    `-dumpmachine` (`Driver/Build.lean`);
  - it passes `-march=x86-64 -mtune=generic` to GCC;
  - its option tables are those of x86-64 `as` and `ld`
    (`Driver/ToolArgs.lean`).
- **Separate-link replay** (`Driver/UnitRecord.lean`,
  `Driver/CUnit.lean`). The note an object carries records no target.
  Replay rebuilds the default options and builds the interface at
  x86-64.
- **Preprocessing.** The frontend's external preprocessor validates the
  host compiler against the target (`Preprocess/External.lean`): the
  triple's architecture component and its `linux` component, the
  compiler's built-in target facts against the frontend's `Target`
  record, and its ABI macros. Preprocessing for `aarch64_linux`
  therefore needs an AArch64 compiler. This plan uses the AArch64 GCC of
  section 6 as both the reference compiler and the driver's tool.
- **Tests.** Every test that executes generated code runs x86-64 code
  natively. The areas with architecture-specific fixtures are
  `fixtures`, `abi`, `difftest`, `link-image`, `separate-link`,
  `driver`, `emit`, `regalloc` and `bench`. The others (`scripts`,
  `pipefail`, `tracker`, `workflows` and the like) run on the host and
  need no target.

### 2.4 The AArch64 refusal matrix

What the AArch64 intake refuses beyond the x86-64 intake, and when each
refusal ends. Each refusal is a row of `docs/C-SEMANTICS.md`. Each has an
intake fixture with a positive neighbour: the same program minus the
refused construct, accepted.

| Construct | Refused until | Reason |
|---|---|---|
| floating types and operations | F1 | Kraken has no FP model on AArch64 |
| `double _Complex` division | F2 (an AArch64 rule) | `CplxOpOk` |
| variadic definitions | F3 | AAPCS64 `va_list` rules (section 2.1) |
| `_Atomic`, the atomic builtins | *(pending Q4)* | no Kraken instructions; memory model |
| `_Thread_local` | X (asm milestone 20) | TLS relocations and blocks |
| `long double` | *(pending Q5)* | binary128 has no C format |
| PIE and PIC code models | X | GOT kinds, image reader |

## 3. Target semantics: what is needed and where it comes from

### 3.1 Upstream (the pinned packages)

| Need | Where | State at the pins |
|---|---|---|
| Instruction semantics | Kraken `Kraken.AArch64` (`KrakenAArch64`) | integer instructions; integer loads and stores of 8, 16, 32 and 64 bits (`MemWidth`) in the addressing forms its syntax has (base with immediate offset, pre- and post-indexed, register offset; pairs); `adr`/`adrp`; branches; `csel` and its kin; `brk`/`udf`; `mrs TPIDR_EL0`; the BTI/PAC hints; `retaa`/`retab`. Its effects are the same `Kraken.Effects` trees as x86-64's, so the lifting of section 2.1 applies. A form the semantics has may still be one the asm library's encoder refuses (for example the literal `LDRSW`). Selection uses only forms both accept |
| SIMD and FP registers, FPCR/FPSR, scalar FP instructions, 128-bit loads and stores | Kraken fork | missing (asm library milestone 18) |
| Exclusives, acquire/release, LSE, `dmb` | Kraken fork | missing (asm library milestone 20) |
| Calling-convention contract | Kraken `Kraken.AArch64.AAPCS64` | `x19`–`x29` and `sp` preserved, stack arguments; `d8`–`d15` and FPCR missing (its TODO) |
| Program, checker, layout and branch relaxation, printer, JSON | `lean-verified-asm` `AArch64Asm` | done (asm milestone 15) |
| Relocation kinds, code models, link model, range and lowering theorems, copy relocations and canonical PLT entries | `AArch64Asm.Link.*`, `AArch64Asm.Program.CodeModel` | done for the 17 non-TLS kinds (asm milestone 16); TLS kinds come in its milestone 20 |
| Encoder and decoder | `AArch64Asm.Encode`, `AArch64Asm.Decode` | done; the encoder's inverse theorem is asm milestone 19 (its oracle tests it until then) |
| Frames, CFI, classifier, varargs | `AArch64Asm` | `VerifiedAsm.Call.Types`, `LayoutRules.aapcs64` and the core's `FrameDesc` are done; the rest is asm milestone 17 (in progress); HFAs and FP arguments are milestone 18 |
| Generic verified fragments | `VerifiedAsm.{Fragment,Verified,Guarded,Linked}`, `AArch64Asm.{Clobbers,Guarded,Linked}` | done (asm 17.1a, 17.1b) |
| Verified building blocks: block copy and set, jump tables, integer builtins, the select block | `AArch64Asm` | asm milestone 19 |
| Dynamic stack, BTI, PAC, stack protector | `AArch64Asm` | asm milestone 21 |
| Direct ELF output, peephole | `AArch64Asm` | asm milestone 22. Until then the object is assembled by `as` from printed text |
| Floating point (binary32/64 bit-exact, Arm's NaN rules, FPCR) | `hardwarefloat` `AArch64Float` | present at the pin; Kraken does not use it on AArch64 yet |

No new external dependency is needed. As upstream lands each milestone,
the pins move in repin PRs, one per move, as on x86-64 (#44, #66). This
repository's root Kraken requirement and the asm library's must name the
same revision. A repin that needs a newer Kraken moves both together, and
`hardwarefloat` with them when Kraken's pin of it moves.

Cross-repository requests this plan expects to file. Issues go on the
asm library's repository. Kraken changes follow its *Working with
Kraken* rules. Nothing is posted on a third-party repository.
- an `AAPCS64` contract with `d8`–`d15` (the low 64 bits of `v8`–`v15`)
  and the FPCR control bits, for phase F (asm milestone 18 lists it);
- an AArch64 classifier with the shape of `X86Asm.Call.classify`, shared
  by the compiler and the asm library. PLAN.md, *Components*, asks for
  "one argument classifier and one frame-layout contract"; this is asm
  milestone 17;
- a declarative specification of the AArch64 `Program.check`, as asm
  issue #14 asks for x86-64, so that AArch64 emission's totality can be
  proved.

### 3.2 In this repository: `VerifiedCCSpec/Target/AArch64/`

One instance per target, with the same roles as `Target/X64/`
(docs/TRUST.md, *Target genericity*). Each file is trusted, mutation
tested, and reviewed as the x86-64 ones were.

**`Kraken.lean`** is the one import point for `KrakenAArch64`.

**`Machine.lean`** is the open process over `Kraken.AArch64`'s
`Executable.step`, through the shared lifting:
- its `Image` and loader assumption (`Loaded`) give the code range, the
  read-only ranges, and the stack with its unmapped guard;
- every access is checked against the mapping;
- faults are kept apart from unimplemented instructions.

Its differences from x86-64:
- **`sp` alignment.** Kraken's `unaligned_sp` effect is a fault, and the
  loader gives a 16-byte aligned `sp`.
- **The address bound.** The profile is a 48-bit user address space
  (section 2.1).
- **Pages.** Linux on AArch64 runs with 4, 16 or 64 KiB pages, and GNU
  `ld`'s default maximum page size for AArch64 is 64 KiB. The loader
  assumption takes the page size `P` as a parameter, with `P` one of
  4, 16 or 64 KiB. The reader checks `PT_LOAD` congruence modulo 64 KiB,
  so its verdict holds for every such `P`, and the guard is at least one
  page of `P`. RELRO rules use the same `P`. All of this is separate
  from `ADRP`'s architectural 4 KiB pages, which are a property of the
  instruction.
- **`x18`.** The platform register is never written by our code, and the
  environment is not assumed to preserve it (AAPCS64 leaves it to the
  platform).
- **`x16` and `x17`** (IP0 and IP1) may be changed between a branch and
  its target by a PLT entry or a veneer, so the relation never reads
  them.
- **Calls and returns: the link-register protocol.** A call out leaves
  the return address in `x30`, not on the stack. When control leaves our
  code, the open semantics records, for that pending call, the
  continuation (`x30` at the transfer), the entry `sp` and the
  callee-saved state. The environment returns by reaching that
  continuation address. It need not do so through `x30`: a non-leaf
  foreign function saves `x30` and may return with `ret xN` after
  restoring it. At the return, `sp` must equal the entry `sp`, and
  `x19`–`x29` (and later `d8`–`d15`) must equal their values at the
  call. Pending calls and callbacks nest as on x86-64.

  Our code reaching any address outside our `.text` other than a known
  entry point is a call out, as on x86-64. The environment reaching an
  address of our code that is not a pending continuation or an exported
  entry is an environment violation (`envBad`). A continuation outside
  our `.text` is never recorded, since our code makes every call.

**`Link.lean`** describes linked programs as LINKING.md does for x86-64,
over the asm library's AArch64 link model (`AArch64Asm.Link.Model`).
- **First profile.** It is the one x86-64 checks today: a non-PIE
  executable, linked against the shared C library with `-z now`
  (LINKING.md, *Dynamically linked executables*). A fully static glibc
  is refused, as on x86-64, because its `IRELATIVE` relocations are
  outside the model.
- **Static relocation kinds.** `R_AARCH64_CALL26` and `JUMP26`,
  `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, `LDST8_ABS_LO12_NC`,
  `LDST16_ABS_LO12_NC`, `LDST32_ABS_LO12_NC`, `LDST64_ABS_LO12_NC`,
  `ABS64` and `PREL32`. `LDST128_ABS_LO12_NC` comes with 128-bit
  accesses in phase F.
- **Dynamic relocations.** `R_AARCH64_JUMP_SLOT` (calls through the
  PLT), `GLOB_DAT`, `COPY` (non-PIC reads of a shared library's objects)
  and `ABS64` (a writable pointer initialised to a preemptible
  symbol's address, C17 6.6p9). Each comes with its symbol, addend and
  binding rules, as the asm library's model has them. Any other kind is
  a reader error.
- **Placement premises.** Every resolved reference satisfies its
  relocation's range and alignment, as a checked predicate on the
  placement. For `CALL26` and `JUMP26`, `S + A − P` must lie in
  `[-2^27, 2^27)` and be a multiple of 4. For `ADR_PREL_PG_HI21`, the
  page delta must lie in `[-2^32, 2^32)`. These predicates are premises
  of the AArch64 link statement (the counterpart of `Placed`) and of
  link totality, and the linked-image check decides them.
- **Veneers.** A veneer is code that no unit of ours contains. The first
  profile refuses links that need one: the image check proves that each
  of our `bl`/`b` instructions reaches its resolved target (the callee,
  or its PLT entry) directly. Whether a link needs a veneer depends on
  the placement of each call edge, not on the program's size, so no
  separate size limit is needed.

**`Event.lean`, `Abi.lean`**: section 4.

**`Open.lean`** is the open semantics labelled by `A64Event`. Its
boundary is at our `.text`, with the protocol above.

**`Obj.lean`** is the object interface: an `Object` with a
`VerifiedAsm.Program AArch64Asm.aarch64`.

**The floating-point environment** (PLAN.md, *Shared decisions*, and
milestone 13's "Arm floating-point environment"). This is the FPCR
analogue of the MXCSR premise. Whenever compiled code has control
(at loader entry, after every return from the environment, and at every
call into our code), FPCR has:
- round to nearest, ties to even (C17 F.8.3's default);
- no trap enabled;
- `FZ` (flush to zero) and `DN` (default NaN) clear;
- where FEAT_AFP is implemented, `AH`, `FIZ` and `NEP` clear (`NEP` set
  would merge the upper lanes of a scalar result's register, which the
  model clears).

This is a premise on concrete executions, recorded in `docs/PROFILE.md`
and `docs/TRUST.md`. The NaN payloads the C semantics permits are
section 2.1's C relation. `AArch64Float`'s policy is the hardware side
of the admission lemmas.

The statements (`Correctness.lean`) need AArch64 instances: Q1.

## 4. The ABI relation

The x86-64 relation is `Abi.EvMatch` over `Abi.AbiMatch : C.Event →
X64Event → Prop` (ABI-MATCH.md). The AArch64 relation has the same
shape, in its own trusted files.

### `A64Event` (`Event.lean`)

The constructors are those of `X64Event`: `callOut`, `extRet`, `callIn`,
`retOut`, `mem`, `envStep`, `exit`, `abort` and `mainExit`.

The states differ:
- **`ArgState`** holds `x0`–`x7`, `x8` (the indirect-result location
  register), `v0`–`v7` (once Kraken has them), `sp`, `x30` and the data
  memory.
- **`RetState`** holds `x0`–`x1`, `v0`–`v3` and the data memory.

There is no `%al` rule. On Linux a variadic call passes its named and
unnamed arguments by the same rules (AAPCS64, *Parameter passing*), so
`callOut` needs no extra field. `mem` keeps the per-instruction
accesses. There is no `xchg` flag: any atomic forms come with Q4.

### `AbiMatch` for AAPCS64 (`Abi.lean`)

The types of a call's arguments and result come from the C side: the
source signature at a call out, and the interface (`ifaceOf`) at a call
in, as on x86-64. Bytes alone do not tell an HFA from an integer
composite of the same size. The classification goes through the shared
AArch64 classifier (section 3.1).

The relation follows AAPCS64's parameter-passing stages, in their order:
1. **Indirect replacement first.** A composite that is not an HFA and is
   larger than 16 bytes is replaced by a pointer to a caller-made copy,
   which is then allocated like a pointer. The relation reads the copy
   from the snapshot memory within its extent. The copy is the callee's
   to modify, so C's pass-by-value is preserved when a foreign callee
   writes it (C17 6.5.2.2p4).
2. **HFA classification before the size rules**, for arguments and
   results alike. An HFA (one to four members of one floating type) goes
   in consecutive `v` registers, or entirely on the stack, whatever its
   size. Two `float`s come back in `v0`–`v1`, and four `double`s (32
   bytes) are passed in `v0`–`v3`, not by reference. `float _Complex` and
   `double _Complex` are HFAs of two members (PLAN.md, milestone 13).
3. **Alignment for register pairs.** An argument whose natural alignment
   is 16 (for example `__int128`, or a composite with a member aligned to
   16) starts at an even-numbered general register, or takes the stack
   with the NSAA rounded up to 16. The natural alignment is the one
   AAPCS64 defines for the type. An alignment the type's declaration
   overrides (`packed`, or `aligned` on the whole type) follows AAPCS64's
   rule for such types, which the classifier implements. An argument
   replaced by a pointer in stage 1 is a pointer here, and needs no pair.
4. **Allocation.** Integer and pointer values and small composites take
   the general registers `x0`–`x7` (a composite of at most 16 bytes takes
   one or two). Floating values and HFAs take `v0`–`v7`. The two banks
   are independent, with one shared stack cursor (the NSAA), which starts
   at the entry `sp`: no return address is on the stack. When an argument
   does not fit in the remaining registers of its bank, it goes entirely
   on the stack and that bank is closed: every later argument of that
   bank goes on the stack too. So after seven `long`s, a 16-byte integer
   composite and then a `long` both go on the stack. After seven
   `double`s, a two-member HFA and then a `double` both go on the stack.
   Stack slots are 8-byte multiples, rounded up to the argument's
   alignment, at most 16. AAPCS64 leaves the bits of a register or slot
   beyond a narrow argument unspecified, and the relation reads only the
   argument's own width.
5. **Results.** A result goes in `x0`/`x1` (at most 16 bytes), in
   `v0`–`v3` (a floating value or an HFA), or, for a larger result that
   is not an HFA, in caller memory at the address in `x8` at the call.
   That address is not a hidden argument, unlike x86-64's. The callee may
   change `x8` before returning. So the relation records the buffer's
   address and extent with the pending call, and matches the result
   there at the return. The buffer must be writable and aligned for the
   type, and the environment's writes to it are its own.
6. **Bounds.** At a call in, the stack arguments are read from a bounded
   window above the entry `sp`, inside the stack the environment owns,
   as x86-64's `InWindow` does. A by-reference copy must be readable over
   its extent and aligned for its type. A call in whose arguments fail
   these checks is an environment violation (`envBad`). The precedence of
   the checks (window, then alignment, then extent) is fixed in the
   relation, so the verdict does not depend on evaluation order.
7. **`va_list` passed to the environment** (F3). AAPCS64's `va_list` is a
   32-byte structure (`__stack`, `__gr_top`, `__vr_top`, `__gr_offs`,
   `__vr_offs`), not x86-64's array of one element. `vprintf(fmt, ap)`
   therefore passes a copy of the structure by reference (stage 1), and
   the copy's pointers still name the caller's save areas. Passing a
   `va_list *` explicitly is a different case: a pointer to the caller's
   own record. The relation covers both. It specifies what the two
   records share (the pointed-to areas), and the caller's state after
   the callee's `va_arg`s (C17 7.16p3 with its footnote, 7.16.1.1–7.16.1.3,
   7.21.6.8).

### `AccsMatch`

The volatile-access correspondence is target-neutral in content
(address, width, bytes) and carries over, with one emission condition.
Kraken models `ldp` and `stp` as two ordered accesses, but the
architecture does not order or single-copy-guarantee the pair as two
separate accesses would be. So a volatile access is always emitted as
its own single load or store of its width, never paired. Pairs remain
available for frame traffic and other private accesses.

### Phasing

S5b's relation covers what the phase-B intake can produce: scalar
integer and pointer arguments and results, and outgoing calls with
stack arguments. The rest arrives with phase F, as the target-neutral
intake and IR admit it: FP values (F1), then complex values, HFAs and
composites passed by value or by reference (F2), and varargs (F3). The
x86-64 intake does not admit composite parameters and results today
either.

## 5. Emission and linking

- **Machine language.** `Backend/AArch64/Mx.lean` plays the role of
  x86-64's `Mx`, with the same restrictions by construction:
  - virtual registers;
  - flags fused with their consumers (D4 of COMPILER-ARCH.md), using
    `cmp` with `cset`, `csel` and `b.cond`;
  - pseudo-instructions for calls and division;
  - three-address arithmetic, which AArch64 has natively;
  - immediates restricted to what the asm library's encoder accepts
    (bitmask and shifted immediates), with a general lowering through
    `movz`/`movk` otherwise. Totality requires that oversized constants
    have a general lowering.

  Integer division does not fault on AArch64: `sdiv` and `udiv` by zero
  give 0. The source's undefined cases stay undefined in `Mx`, so
  selection needs no check.
- **Every accepted IR instruction has a proved lowering in B2 and B4**
  that uses only Kraken instructions the encoder accepts. It does not
  wait for the asm library's building blocks. A memory copy
  (`__builtin_memcpy` of a constant size, which the intake admits) is
  lowered to integer loads and stores of at most 8 bytes, in a loop for
  large sizes, and proved here. A select uses the `csel` instruction
  directly. When asm milestone 19's verified blocks land, using them is
  an optimisation.
- **Allocation, destruction and placement** use R5's generic passes
  *(pending Q2)*. Placement uses the callee-saved `x19`–`x28` and spill
  slots. It never uses `x18`, and never keeps a value in `x16` or `x17`
  across a branch that may leave the unit. Scratch registers for
  sequences come from `x9`–`x15`.
- **Frames** use the asm library's AAPCS64 frame (`FrameDesc`, asm
  milestone 17), its companion plan's form:
  - a small encodable push of the frame record, `stp x29, x30, [sp,
    #-16]!` (the pre-index displacement is a signed 7-bit immediate
    scaled by 8);
  - then `mov x29, sp`;
  - then the allocation of the rest by `sub sp, sp, #k` steps;
  - the callee saves, keeping `sp` 16-byte aligned;
  - CFI at each transition.
- **Stack probes.** The rule is x86-64's (`Frame.grow`; docs/TRUST.md,
  *The finite stack*): the stack grows in steps of at most the guard
  size, and each step, including the last partial step and the first,
  is followed by a store at the new `sp` (`str xzr, [sp]`). So every
  exhaustion is witnessed by a stack access in the guard. This holds
  for small frames as well: a frame of 2 KiB just above the stack's
  floor still probes. The frame-record push counts as the first probe,
  since it writes at the new `sp`. Tests cover a small frame just below
  the floor and a multi-step frame with a trailing remainder.
- **Output.** The emitted unit is an `AArch64Asm` checked program,
  printed and assembled by `as`; direct ELF output is asm milestone 22.
  The printer is trusted, as on x86-64. The linked-image check (below)
  checks what `as` and `ld` produced.
- **Linking.** The profile is section 3.2's: `gcc`/`ld` for AArch64, the
  small code model (`adrp` with a `:lo12:` offset for data, `bl` for
  calls, a PLT entry for a shared library's function), non-PIE, the
  shared C library, `-z now`.
- **The linked-image check.**
  - The ELF reader gets `EM_AARCH64` (183), the dynamic relocations of
    section 3.2, and AArch64's page geometry.
  - The linked-image model decodes our pieces with `AArch64Asm.Decode`
    and compares them with the directives, as `Target/ImageCheck.lean`
    does with the x86-64 decoder.
  - As on x86-64, it also compares them with an independent
    disassembler: the AArch64 `objdump`, with its aliases normalised and
    the `$x`/`$d` mapping symbols (AAELF64, *Mapping symbols*) telling
    code from data. That way an encoder and a decoder that agree on the
    same wrong field are still caught (PLAN.md, *Testing*, item 6).
  - It decides the placement premises of section 3.2.
- **Driver.** `--target=aarch64-linux`, with `x86_64-linux` the default.
  - The target selects the frontend's `Target`, the back end, the
    toolchain (section 6), the `-march` flag (`-march=armv8-a`) and the
    image check's ELF machine.
  - `-dumpmachine` prints an AArch64 Linux triple for that target.
  - The target is recorded in the object's note. Separate-link replay
    and the interface it builds use the recorded target, and refuse a
    note without one. A test replays an AArch64 object in an invocation
    without the original command line.

## 6. Testing

- **Where AArch64 code runs.** x86-64 hosts use cross tools and QEMU
  user mode, and real AArch64 hardware runs natively. The asm library
  has both setups:
  - `scripts/setup-aarch64-cross.sh` installs the pinned Arm GNU
    Toolchain 15.2.Rel1 (GCC 15.2.1, binutils 2.45.1, glibc 2.42) and
    QEMU 11.1.4 user mode, with checked hashes and no root;
  - its `ubuntu-24.04-arm` job runs natively with Ubuntu's GCC 13,
    binutils 2.42 and glibc 2.39, on pushes and pull requests
    (`docs/AARCH64-TOOLCHAIN.md`, which also records the known
    differences between the two GCCs).

  Q3 decides which run gates merges and which toolchain settles a
  disagreement.
- **One toolchain description.** Every script reaches the AArch64 tools
  through one target-selected description: a wrapper directory whose
  `gcc`, `as`, `ld` and `objdump` are the AArch64 tools, as the asm
  library's convention has it. The same scripts then run natively on an
  AArch64 host, where the tools have their native names, and with Arm's
  cross toolchain, whose triple is `aarch64-none-linux-gnu`. Setup
  checks that each tool targets AArch64 (`gcc -dumpmachine`, `as
  --version`, `objdump -i`) before any test runs. Lean programs run
  natively.
- **The test area** *(pending Q3)*. A new `tests/run.sh` area,
  `aarch64`, holds the AArch64 counterparts of `fixtures`, `abi`,
  `difftest`, `link-image` and `separate-link`.
  - The area sets up its own `PATH`. The x86-64 prelude (assembling
    `start.s` and the like) runs only for the x86-64 areas.
  - The emulator, an argument vector (`${LXA_EXEC:-}` split into
    words), is applied only where an AArch64 program is executed. The
    Python harnesses (`abi.py`, `difftest.py`) take it as an argument.
  - Where the area is required (Q3's gate), missing tools fail the run.
    Elsewhere it reports a skip as a skip, never as a pass.
- **What is checked:**
  - **Differential tests** against the AArch64 GCC, over the AArch64
    accepted set. GCC gets the repository's profile flags
    (docs/PROFILE.md), among them `-ffp-contract=off`. The verdict keeps
    the interpreter's distinction between a unique result and a
    permitted set: for example, a call whose operands' evaluation order
    is unspecified (C17 6.5.2.2p10) may give either allowed observation.
    Inconclusive runs are counted separately.
  - **Acceptance comparison.** The AArch64 and x86-64 accepted sets of
    the corpora are compared against a recorded list of intended
    differences (section 2.4's matrix). A program the x86-64 intake
    accepts that the AArch64 intake refuses for an unlisted reason fails
    the test, so a regression cannot hide by leaving the differential
    corpus.
  - **ABI tests in both directions**: generated code calls GCC, and GCC
    calls generated code. Every argument and result is checked in each
    direction, with signatures the intake of the phase admits:
    - in phase B, a function of six integer and pointer parameters (the
      intake's `Bounds.maxParams`) with mixed widths and signedness, and
      outgoing calls with up to 22 arguments, those after the eighth on
      the stack;
    - outgoing calls to a foreign variadic function;
    - in phase F, the asm library's acceptance signature (an HFA, a
      composite over 16 bytes passed by reference, an even-register-pair
      argument, a stack-spilled argument, the indirect result), each
      part once the intake admits it, and a variadic definition called
      from GCC.

    Fixed incoming stack arguments wait for the intake's
    `Bounds.maxParams` to grow, as on x86-64.
  - **The linked-image check** on every linked AArch64 output, with
    negative tests:
    - a word changed to an invalid encoding;
    - a valid word that retargets one of our `bl`s, which must be refused
      because of the resolved target mismatch;
    - a link that needs a veneer.
  - **c-testsuite** under QEMU, over the AArch64 accepted set.
  - **Refusals.** The refusal fixtures of section 2.4, each with its
    positive neighbour.
  - **Unwinding.** `gdb` backtraces through emitted frames, at
    intermediate instruction addresses.
  - **Reproducibility**: the same object twice from the same input.
- **Lean-level tests.** Selection, `Mx` semantics and emission get
  `#guard` tests as the x86-64 back end has them. They run in the
  ordinary `lake build`, with no AArch64 tools.

## 7. The sequence of PRs

Each PR is one PR-brief unit with its own Codex rounds. "TRUSTED" marks
a change to `VerifiedCCSpec`. A change to `Correctness.lean`'s statement
text waits for Kim.

**Pending Kim's answers.** This sequence assumes the recommended option
of each question in section 8. Each step that depends on one is marked
*(pending Qn)*, and section 8 says what changes under each other
option.

**Phase R: refactors, x86-64 unchanged.** Each keeps every emitted
`.s`/`.o` byte-identical and every statement in
`scripts/main-statements.txt` unchanged. The `scripts/statement-deps.sh`
goldens stay unchanged, apart from moved modules.
- **R1. The back end owns its selection premise.** `Backend` gains
  `ready : Cfg.Unit → Bool`, the decided premise its selection takes
  beyond `Cfg.Ok`. `Compile.checkLinearised` and `compileWith` read
  `B.ready` instead of naming `X64.Select.ShapeExtra.check`, and
  `Backend.x64.ready` is `ShapeExtra.check`. This moves only the
  selection premise. The lowering and its checks stay x86-64's until R3
  and S2, so the shared pipeline is target-neutral only after those.
  Untrusted, small.
- **R2. The lifting leaves `Target/X64/`.** `Target/X64/Lift.lean` moves
  to `VerifiedCCSpec/Target/Lift.lean`, with names unchanged. It imports
  only the target-neutral Kraken modules it uses (effect trees, machine
  states, `Mem`), not `Kraken.X64`. TRUSTED by location, with no change
  in content.
- **R3. The C-level target flows from the back end.** `Backend` gains
  `cTarget : LeanCFrontend.Target`, with `Backend.x64.cTarget =
  Target.x86_64_linux`. `lower`, `sourceRejections`, `sourceCheck` and
  `checkLowered` take the target. `compileWith` passes `B.cTarget` to
  all four. The x86-64 lemmas are restated at `Target.x86_64_linux`
  (definitional, with no proof change beyond unfolding). At this point
  `sourceCheck` at any other target still refuses every unit, through
  `Slice.targetName`, until S2.
- **R4. Proofs generic in the C-level target.** There are two kinds:
  - **R4a.** Proofs that need no intake fact about the target become
    theorems for every `T` satisfying a `Target.Supported T` predicate.
    There are several PRs, one directory each: `Proof/WellTyped`,
    `Proof/Progress`, then `Proof/Lower` in two or three parts.
    `Supported` holds only facts that `x86_64_linux` and `aarch64_linux`
    share: LP64, little-endian, 8-bit bytes, `T.pointer = ⟨8, 8⟩`, and
    whatever else the proofs use, each use listed in its PR. It must
    not include facts on which they differ, such as the signedness of
    plain `char` (C17 6.2.5p15), `vaList` and `long double`.
    `Target.Supported x86_64_linux` and `Target.Supported aarch64_linux`
    are each proved by `decide`, and the x86-64 theorems become
    instances.
  - **R4b**, after S2. Proofs that use the intake's acceptance are
    generalised with it.

  Each R4b PR exhibits an AArch64 AST the AArch64 intake accepts as a
  witness, so that no generalised theorem is vacuous at
  `aarch64_linux`. This is the largest refactor, and phase B's theorems
  need it.
- **R5. Generic machine-level passes** *(pending Q2)*. Liveness, the
  allocator, destruction and their proofs become generic over a machine
  language given by a structure. The structure provides:
  - blocks, terminators and edges;
  - the uses and defines of virtual registers, and renaming;
  - a semantics with the rename lemma the allocator's proof uses.

  x86-64's `Mx` is the first instance. Two or three PRs.
- **R6. Bridge parameters.** The memory bridge's x86-64 facts (section
  2.2: the address bound in `FlatLayout.Private`, the 8-byte return slot
  in `FrameLayout.WF` and `EnvStackOk`) become fields of a flat-layout
  profile, with x86-64's values. The bridge's proofs are restated over
  the profile. Untrusted.

**Phase S: the AArch64 trusted instance.** All TRUSTED. The coordinator
reviews it, and each new TRUST premise goes to Kim's ledger.
- **S1. Target-dependent C rules** (section 2.1): `addrBound` per
  target, and `localAlign` per target (AArch64: the type's and the
  specifier's alignment only). Each rule gets its own mutants, and
  x86-64's values are unchanged.
- **S2. Intake per target**: `Slice`, `Typed` and `Bounds` take `T`, and
  section 2.4's refusals are rows of `docs/C-SEMANTICS.md` with
  fixtures. The x86-64 intake keeps exactly its current acceptance, and
  the intake fixtures are unchanged.
- **S3. `Target/AArch64/{Kraken,Machine}.lean`**, with the loader
  assumption (page geometry, address bound, guard) and the link-register
  protocol of section 3.2, `docs/TARGET-SEMANTICS.md`'s AArch64
  sections and the `docs/TRUST.md` entries.
- **S4. `Target/AArch64/{Link,Obj}.lean`**: linked programs in the first
  profile, the placement premises, veneers refused, and the object
  interface.
- **S5a. `Target/AArch64/{Event,Open}.lean`**: the events and the open
  semantics, with their control rules. These do not depend on the
  classifier.
- **S5b. `Target/AArch64/Abi.lean`**: the integer part of `AbiMatch`
  (section 4, *Phasing*). It needs the shared AArch64 classifier (asm
  milestone 17 and a repin). Until then, a classifier for the integer
  scalar case can be defined here, with a checked agreement test against
  the asm library's AAPCS64 layout rules and GCC probe tables. It is
  replaced by the shared one when that lands.
- **S6. The AArch64 statements**, all four (section 1), in the form Kim
  chooses *(pending Q1)*.

Order inside S: S3, S4, S5a, S5b, S6. S1 and S2 are independent of
S3–S5b.

**Phase B: the integer back end.** It covers the x86-64 intake's domain at
the time, without floating types and without section 2.4's other
refusals: today, integers and pointers, objects in memory, and calls,
including calls to foreign variadic functions.
- **B1.** `Backend/AArch64/Mx.lean` and its semantics, over R6's profile
  with AArch64's values, with `#guard` tests.
- **B2.** Selection from proved rules, with the coverage check (as
  SSA.md section 10 did for x86-64), and a proved lowering of every IR
  instruction the domain admits (section 5).
- **B3** *(pending Q2)*. Allocation, destruction and placement, through
  R5's generic passes.
- **B4.** Frames, calls and emission against `Kraken.AArch64`, with
  `Emit.correct` for AArch64. This needs the asm library's frames and
  classifier (its milestone 17) and a repin.
- **B5.** The ELF reader, the linked-image check (with the `objdump`
  cross-check and the placement premises), the driver's `--target` and
  the replay's recorded target.
- **B6.** The AArch64 theorems proved (refinement, no unexpected stuck
  states, safety and totality), and the `aarch64` test area *(pending
  Q3)* with section 6's tests. This is **exit B**: integer programs end
  to end, with every PLAN.md *Testing* item of section 1 that the
  domain reaches.

**Phase F: floating point, aggregates and varargs.** It needs asm
milestone 18 and Kraken's FP model. Each part ends with the intake,
ABI, theorem and test updates for its accepted options. The AArch64
exit after each part is a re-run of B6's proofs and tests over the
larger domain.
- **F1. Scalar FP.** FP selection and emission, the FPCR premise, the
  admission lemmas of section 2.1, `d8`–`d15` preservation, and the FP
  part of `AbiMatch` for scalars.
- **F2. Aggregates and complex values**, as the target-neutral intake
  and IR admit composite parameters and results: HFAs, composites
  passed by value and by reference, indirect results, complex values,
  and complex division's AArch64 rule.
- **F3. AAPCS64 varargs**: section 2.1's rules, a variadic definition
  called in both directions, and the `va_list` case of `AbiMatch`.

**Phase X: what upstream unlocks later.**
- PIE and PIC: the GOT kinds (asm 16 and 19), a PIE image reader.
- TLS (asm 20).
- BTI/PAC and the stack protector (asm 21).
- Direct ELF output (asm 22).
- The concurrency theorem, if Q4 includes it.

**Dependencies.**
- R1, R2, R3, R5 and R6 are independent of each other.
- R4a follows R3. S2 follows R3. R4b follows S2.
- S1 is independent.
- S3 follows R2. Then S4, S5a and S5b follow in that order, and S5b
  also needs the classifier, upstream or local. S6 follows S5b and Q1.
- B1 follows R6. B2 follows B1. B3 follows R5 and B1.
- B4 follows B2, B3, S3–S5b and asm 17.
- B5 follows S4. B6 follows R4, S1–S6 and B1–B5.
- F follows B6 and its upstream milestones. X follows B6.

## 8. Questions for Kim

Each question lists what changes in section 7 if Kim chooses an option
other than the recommended one.

- **Q1. The form of the AArch64 statements.**
  - (a) Generalise `Correctness.lean` over a machine-target record: its
    object type, link, image, open semantics, loader assumption,
    footprint, placement premises and ABI relation. The x86-64
    statements become instances of the record. To show that the x86-64
    statements did not change, the PR keeps a frozen copy of today's
    statement text in an untrusted check module, and proves each
    instance equal to its frozen copy by `rfl`, or `Iff.rfl` after
    unfolding. `scripts/statement-deps.sh` lists the expected
    fingerprint changes of the moved and generalised definitions, each
    reviewed. The existing theorem-to-compiler check
    (`scripts/CheckStatementType.lean`) stays.
  - (b) A second trusted file, `CorrectnessAArch64.lean`, with parallel
    statements for all four theorems. The x86-64 text is untouched.
  - (c) (a) for `RefinesAt` and `SafeAt` now. `NoStuckStatement` and
    the totality statements get AArch64 counterparts in a second file,
    as in (b), until they too are generalised.

  Recommendation: (a), written after S5b, when both instances exist, so
  that the record's fields come from two real instances. One audit
  surface is easier to review than two copies of 700 lines.

  Under (b) or (c), S6 is a new file instead of a restatement, and the
  frozen-copy check is not needed for the x86-64 statements that stay
  as they are.
- **Q2. The allocator and destruction for a second machine language.**
  - (a) Make them generic (R5), and prove them once.
  - (b) Copy them and their proofs for AArch64.
  - (c) Make the algorithms generic, but keep two proofs.

  Recommendation: (a). The proofs use few properties of instructions
  (uses, defines, renaming), and a copy doubles every later change.

  Under (b), R5 is dropped, and B3 copies `Backend/X64/{Regalloc,Destruct}`
  and `Proof/{Alloc,Destruct}` over AArch64's `Mx`. Under (c), R5 covers
  only the algorithms, and B3 adds the AArch64 proofs.
- **Q3. Where AArch64 tests run, and which run is authoritative.**
  - (a) The merge gate is the local cross run on x86-64, with the asm
    library's pinned cross toolchain and QEMU (GCC 15.2.1, binutils
    2.45.1, glibc 2.42, QEMU 11.1.4). A weekly hosted `ubuntu-24.04-arm`
    run on `main` (GCC 13, binutils 2.42, glibc 2.39) checks native
    behaviour. A disagreement between the two is a bug filed against
    whichever is wrong by the documents: the Arm ARM and AAPCS64 decide,
    not one GCC. Known GCC 13/15 differences are recorded, as the asm
    library records them.
  - (b) An AArch64 EC2 instance (Graviton) as a second bench, which runs
    the gate natively on each PR.
  - (c) QEMU only.

  Recommendation: (a). It needs no new machine, and keeps hosted CI off
  the PR path (#207). Unlike the asm library, whose arm job runs on
  every push, native results come at most a week late. (b) can follow if
  AArch64 benchmarks are wanted.

  Under (b), the `aarch64` area's gate runs on the instance, and the
  instance's toolchain is the pinned one. Under (c), nothing runs
  natively, and the Arm ARM and AAPCS64 are the only check on QEMU.
- **Q4. Concurrency on AArch64.**
  - (a) Out of milestone 13. The AArch64 intake refuses atomics, and
    Arm's memory model is a later milestone.
  - (b) In milestone 13, once Kraken has the instructions.
  - (c) Atomics under the sequential semantics only (milestone 9's
    scope), with the concurrency theorem later.

  Recommendation: (a). PLAN.md's milestone 13 does not list it, and
  neither Kraken nor the asm library has the instructions yet.

  Under (b) or (c), phase X gains an atomics part after asm milestone
  20, with:
  - the exclusive, acquire/release and LSE instructions in the trusted
    machine;
  - their events and `AbiMatch` cases (the `libatomic` helper ABI);
  - lowering and selection of the atomic operations;
  - tests;
  - and, under (b), the Arm memory-model lifting and its theorem.

  TLS is unaffected: it waits for asm milestone 20 whatever Q4 says.
- **Q5. `long double` on AArch64** (binary128, which `hardwarefloat`
  models in `AArch64Float.F128`).
  - (a) Refuse it, as on x86-64 today.
  - (b) Support it through soft-float calls (`__addtf3` and the rest of
    libgcc), which would be new external calls with contracts.
  - (c) Support it inline.

  Recommendation: (a) for milestone 13.

  Under (b) or (c), phase F gains a part covering:
  - a binary128 value domain in the C semantics and the IR;
  - 16-byte layout;
  - the ABI case (`q` registers, which need Kraken's 128-bit registers);
  - the arithmetic: under (b), contracts for the libgcc helpers; under
    (c), inline sequences proved against `AArch64Float.F128`.

## 9. Risks

- **R4's size.** Making the lowering proofs generic in `T` touches many
  files that other agents change. Doing it one directory at a time keeps
  the conflicts short. Each PR is mechanical: a `variable (T) (hT :
  Target.Supported T)` plus restatements.
- **Upstream timing.** B4 waits for asm milestone 17, and phase F waits
  for Kraken's FP model. Phases R and S (apart from S5b's shared
  classifier) and B1–B3 do not wait.
- **Veneers.** Whether a link needs a veneer depends on where its call
  edges' ends are placed. A large program whose calls stay local needs
  none, and a small unit calling a far symbol may need one. The first
  profile refuses every veneer. Modelling them, with the asm library's
  link model (which has `relocSym` through a veneer), is phase X work.
- **`x18` and foreign code.** Never using `x18` is safe whatever the
  platform reserves it for, and costs one register.
