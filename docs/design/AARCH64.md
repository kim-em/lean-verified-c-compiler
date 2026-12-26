# Milestone 13: AArch64, plan

Snapshot base: `main` at `4a8c98352bae30936b04e1a83fbc33b15637a8fc`
(2026-12-20). Its statements about the tree, and the statuses of PRs
and issues, are as of that commit, except where a passage names a later
one.

**Refresh of 2026-12-25** (against `main` at
`6708021bd00e1a61927d8651353927d5336dac45`, with the pins Kraken
`ced3a53d`, `lean-verified-asm` `4bd7a3c3`, `hardwarefloat` `c992de6c`
and `LeanCFrontend` `3e8cb26e`). It updates:
- section 0;
- section 2.1's floating-point results (the split between R7 and F1);
- section 2.2's proof inventory, the varargs, VLA and IR rows;
- section 3.1's upstream table and its list of requests;
- section 4's S5b dependency on the classifier;
- section 5's sentence on using the asm library's verified blocks;
- section 7: Kim's answers, R0, R2's status, R7, S1, S5b, B4 and the
  dependencies;
- section 8's status and section 9's upstream timing.

The rest is as of `4a8c98352`. The main changes:
- Kim accepted the five recommendations of section 8, Q1a–Q5a, on
  2026-12-20 (ledger 163).
- The asm library's milestones 17 (AArch64 frames and calls, integer
  part, with the shared AAPCS64 classifier) and 19 (the remaining
  integer building blocks, the proofs of milestone 17's contracts and
  the encoder's inverse theorem) are complete at its pin, so S5b's
  integer part and B4 no longer wait for a repin.
- Since `4a8c98352`, `main` has gained further System V couplings above
  selection, mostly from the varargs definitions (section 2.2), and
  more theorems stated at `x86_64_linux`: phase R gains R0 and R7.

Status: **plan for milestone 13** (PLAN.md, *Milestones* 13), written on
2026-12-19, before the AArch64 back end exists, against the commits
listed under *Inputs*. Some AArch64 work is already in the tree: the
frontend's `Target.aarch64_linux` profile, and the C semantics'
explicit AAPCS64 restrictions with their tests (`docs/C-SEMANTICS.md`:
the AAPCS64 `va_list` restriction, and the AArch64 floating-point
restriction on complex division, which admits the fused arithmetic
inside libgcc's `__divdc3` helper, separately from source-expression
contraction under C17 6.5p8; see F2). This plan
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

The editions this plan's claims were checked against are AAPCS64 and
SYSVABI64 2026Q3 (parameter passing, result return, the variable
argument list appendix, the SIMD and floating-point registers, the
PLT and dynamic linking), the Arm ARM DDI 0487 (FPCR and NEP, `FCMP`,
`LDAR`/`STLR`, single-copy atomicity), and AAELF64 through the asm
pin's relocation tables and GNU binutils 2.45.1. The full Arm ARM and
AAELF64 texts were not consulted for this plan, so it records no
revision of either: S3 records the Arm ARM revision and the pseudocode
section behind each architectural claim it relies on (FEAT_AFP, FPCR,
single-copy atomicity), and S4 the AAELF64 edition, separately from what
the asm pin and binutils show. AAPCS64 and SYSVABI64 2026Q3, which this
plan already uses, are recorded in docs/SOURCES.md by this PR.

PLAN.md's provenance rules apply unchanged: no other verified compiler,
formal C semantics, or paper about either is consulted. The pinned
`Kraken.AArch64` model is this project's target semantics: it is to
AArch64 what `Kraken.X64` is to x86-64, not a source to copy a design
from. No other formalisation of the Arm architecture is read. Each S PR
records in docs/SOURCES.md the further editions and sections it uses
(Kraken cites AAPCS64 2026Q3, for example).

## 0. Summary

- **The pins already carry an AArch64 layer, and no new package is
  needed.**
  - `lean-verified-asm` has `AArch64Asm`. Its milestones 14–17 and 19
    are done: the integer encoder, decoder, checker, layout, relocation
    kinds, code models, link model and ELF hygiene (14–16); the AAPCS64
    frame, CFI, the shared classifier (integer, pointer and non-HFA
    composite arguments and results) and `va_start` over the general
    registers (17); and the integer building blocks, the proofs of
    milestone 17's frame, call and `va_start` contracts, and the
    encoder's inverse theorem (19). Milestones 18 (floating point), 20
    (TLS and atomics), 21 (hardening, the dynamic stack and stack-clash
    probes) and 22 (direct ELF output and the peephole pass) remain.
    The pinned frame code allocates a static frame of 4 KiB or more
    without probes (`AArch64Asm/Frame/Code.lean`), while section 5 has
    B4 probe every frame that can reach the guard, so B4 needs a proved
    probing path of its own at this pin.
  - Kraken has `Kraken.AArch64`: integer instructions, `AAPCS64` over
    the integer registers with stack arguments, the GOT and TLS
    relocation operators, and linked executables.
  - `hardwarefloat` has `AArch64Float`.

  Missing upstream (section 3.1): in Kraken, the SIMD and FP register
  file, the scalar FP instructions, `d8`–`d15` in the `AAPCS64`
  contract, and the atomics; in the asm library, FP, TLS, atomics,
  hardening and direct ELF output (its milestones 18 and 20–22).
- **Above `Cfg` most of the shared passes' code is target-neutral, but
  their entry points fix x86-64 (`lower`), the lowering's alignment of
  locals is x86-64's (`C.localAlign`), and their proofs and checks are
  x86-64's** (and the flat evaluator's floating results
  are the layout profile's, x86-64's by default, section 2.1).
  - `Lower.unit` takes the frontend's `Target`, but `lower` fixes
    `Target.x86_64_linux`; and even at another target, `Lower.func`
    sizes locals with `C.localAlign`, whose 16-byte minimum for arrays
    is x86-64's rule (section 2.1), so R3's threading of the target
    does not finish the lowering's change (S1 does).
  - The intake checks the AST's recorded target name (`Slice.checkAt`),
    and `checkLowered`'s `Typed.check` applies x86-64's typing facts
    without testing the name, so R3's mismatch fixture goes through
    the intake.
  - The literal `x86_64_linux` occurs 767 times in the lowering,
    progress, well-typedness and interface proofs (excluding `*Tests*`
    files) at `6708021bd`: 584 times in `Proof/Lower`, 75 in
    `Proof/WellTyped`, 80 in `Proof/Progress` and 28 in `Proof/Iface`.
    At `4a8c98352` this plan counted 443 over `Proof/Lower`,
    `Proof/Progress`, `Proof/WellTyped` and `Proof/Iface/Lower.lean`. A
    textual count is not a count of theorems: some theorems fix the
    target only through the definitions they name.
  - The IR's `va_list` semantics is System V's (since the varargs
    definitions, section 2.2), and the Lc and Cfg semantics take a
    variadic entry at `x86_64_linux` whatever the unit's target is.
  - `Compile/Pipeline.lean` holds the x86-64 instance (`compileUnit`,
    `compileObj`) beside the shared pipeline, so every proof that
    imports the pipeline imports the x86-64 back end (R0).
  - The trusted C semantics has x86-64 facts built in (section 2.1):
    the `2 ^ 47` placement bound `C.Mem.addrBound`, `C.localAlign`, and
    System V `va_list` steps. The memory bridge's (section 2.2) are
    the x86-64 defaults of its flat-layout profile since R6-i: the
    `2 ^ 47` layout bound and the 8-byte return slot below the frame
    base.
- **Below `Cfg` everything is x86-64's**:
  - the machine language `Mx`, selection, the allocator, destruction,
    placement, emission and their proofs;
  - the whole trusted target instance `VerifiedCCSpec/Target/X64/`;
  - the ELF reader and the linked-image check;
  - the driver's tool invocations and its separate-link replay.

  The `Backend` record (`VerifiedCC/Backend/Target.lean`) is the seam.
  Since R1 (#760, merged), the shared `Compile.compileWith` checks the
  back end's own selection premise `B.ready`, and x86-64's is
  `X64.Select.ShapeExtra.check`. Its preservation through SSA
  (`Proof.Ssa.ssa_shapeExtra`, `Proof/Ssa/Preserve.lean`) is proved for
  x86-64's predicate only (in its strict form `ShapeExtraI`), and so is the optimisation schedule's
  (`X64Keeps`, `Proof/Opt/X64.lean`), so an AArch64 premise needs its
  own preservation proofs.
- **The plan has five phases** (section 7):
  - **R**, refactors that keep x86-64 byte-identical and its statements
    unchanged;
  - **S**, the AArch64 trusted instance and the target-dependent source
    rules (Kim reviews it); the bridge's parameters are R6's, and S
    supplies the trusted rules they support;
  - **B**, the integer back end over the then-current integer domain of
    the intake, with its theorems: the first exit;
  - **F**, floating point, then aggregates, HFAs, complex values and
    AAPCS64 varargs as the target-neutral intake admits them;
  - **X**, PIE, TLS and hardening as upstream lands them.

  Phases R and S can start now, and section 7 gives the dependencies.
  B4 no longer waits for the asm library (its milestones 17 and 19 are
  at the pin), apart from the gaps section 3.1 lists. F's FP part waits
  for its milestone 18 and for Kraken's FP model.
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
   Q1). Totality is stated, as on x86-64, under `Opts.TagOk`, in both
   its intake and its well-typed variants, and the link premises are
   separate hypotheses. `TagOk` admits every code model, so until phase
   X both AArch64 totality variants add a decidable supported-options
   premise (non-PIE: `codeModel` neither `.pie` nor `.pic`), as does
   B6. The driver enforces it by reporting an option error, which is
   outside the totality statement.
2. **Domain.** The AArch64 intake accepts what the x86-64 intake accepts,
   except for the refusals in section 2.4's matrix. The comparison is
   over the inputs that elaborate on both targets, each target's
   intake applied to its own AST: `int x = (char)-1;` elaborates on
   both, to different initialisers, and is compared. Only inputs that
   fail to elaborate on one target (`_Static_assert((char)-1 < 0, "")`)
   are excluded, as target-dependent frontend exclusions.
   A shared intake predicate can also give different verdicts on the
   two ASTs because the elaborated values differ
   (`__builtin_memcpy(d, s, sizeof(char[((char)-1 < 0) ? 4096 :
   4097]))` passes `Slice.memcpySize?` on x86-64 and fails it on
   AArch64): such cases are reviewed differences, and the gate checks
   the actual predicate and reason on each target. Both kinds are
   recorded, each with its reason. Each refusal has a
   row in `docs/C-SEMANTICS.md` and its reason: a missing upstream
   feature, or a scope ruling.
3. **Tests.** The items of PLAN.md's *Testing* that the chosen domain
   reaches pass on AArch64, as section 6 lists them:
   - the differential tests against the AArch64 GCC;
   - the ABI tests in both directions;
   - the linked-image check on every linked AArch64 output in the
     delivery scope S4 settles (section 3.2);
   - unwinding through emitted frames (the system unwinder, as the
     x86-64 `unwind` area tests it, the public `backtrace()` entry
     point under `-g` (PLAN.md's debugging item), plus `gdb` backtraces checked
     against the expected ordered frames); the variable-value and
     availability checks of PLAN.md's debugging item are owned by B4
     (which emits the frames and their debug information) if it emits
     variable locations, and otherwise are a named dependency of the
     milestone's exit, marked deferred at earlier gates;
   - reproducibility (section 6's cases of PLAN.md's item 8);
   - the proof-hygiene gates (axioms, audit, statement dependencies),
     which run on the host and need no AArch64 tools;
   - the c-testsuite runs, over the manifest's cases minus its
     exclusions, selected by the AArch64 intake (section 6);
   - the frontend corpus; the generated inputs (the in-tree generator,
     Csmith and YARPGen); all four compiler pairings of the ABI tests
     (both mixed and both same-compiler); PLAN.md's gates of zero
     validator rejections, zero fallbacks and zero malformed
     certificates; the mutants; and the independent kernel. B6 and each
     later phase gate name which of these its accepted domain cannot
     reach yet.

   B6's gate also names PLAN.md's *Testing* item 4 (the generated-C
   bootstrap) and records which of its prerequisites keep it deferred
   (atomics, under Q4's recommended option, among them).

   Not in this exit: the real-program tests of milestone 12, and the
   performance targets. Those are measured on the x86-64 bench, and an
   AArch64 bench is Q3(b).

Not in this milestone, assuming Q4's recommended option *(pending Q4)*:
the concurrency theorem on AArch64. Milestone 10's theorem is an
x86-TSO lifting. Arm's memory model (the Arm ARM, *The AArch64
Application Level Memory Model*) would be a separate lifting, and
Kraken has no exclusive, acquire/release or LSE instructions yet. Until
then the AArch64 intake refuses retained `_Atomic` objects, atomic
operations and the frontend-generated atomic helper calls in the AST
(`.call … true`). An ordinary call with the flag clear reaches the
ordinary external-call checks, as it does on x86-64. A direct
`__atomic_load_8(p, 0)` call in the source still meets the driver's
`profile.atomics` refusal, so the positive control calls a C identifier
declared with `__asm__("__atomic_load_8")`, or is a constructed
`.call … false` AST, and the direct spelling is the profile-refusal
test. That is separate from
the driver's frontend profile, which refuses atomics during
elaboration, before any folding: an atomic builtin
(`__atomic_always_lock_free(4, 0)`, which the frontend could otherwise
fold to a constant) and an `_Atomic` type spelling, even unevaluated
(`return sizeof(_Atomic int);`). A retained `_Thread_local` definition, or a use of a thread-local
declaration, is refused for a separate reason (an unused `extern
_Thread_local int x;` declaration passes the intake, and is a positive
control): TLS waits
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
| Compile errors | `Compile/Error.lean` | neutral in content: `Opts` uses `VerifiedAsm.CodeModel` and `C.Profile`; `CompileError.rejected` carries an `Array Frontend.Slice.Rejection`, the reasons the source checks gathered (one unit can give several), and `internal` carries strings |
| The lifting of Kraken's effect trees | `Target/Lift.lean` (`Target/X64/Lift.lean` before R2) | neutral: `Out`, `OutA`, `Fault` and `Perms` are generic over Kraken's machine data, and `Fault` already has AArch64's `breakpoint` and `pacFail`. Since R2 it sits in `Target/` and imports only the target-neutral `Kraken.OmniSemantics` through `Target/Kraken.lean`; before R2 it sat in `Target/X64/` and imported `Kraken.X64` through `Target/X64/Kraken.lean` |
| The machine, loader assumption, link model, events, ABI relation, open semantics, object interface | `Target/X64/{Machine,Link,Event,Abi,Open,Obj}.lean` | x86-64 |
| The main statements | `Correctness.lean` | fixed: `RefinesAt T` and `SafeAt T` take the C-level target, but their machine side names the x86-64 instance (`Open.lts`, `Link.Linked`, and `Object`, whose `asm` is a `VerifiedAsm.Program X86Asm.x86_64`); `NoStuckStatement` and the totality statements are x86-64 Linux's only |

These parts of the C semantics follow x86-64 or the System V ABI. Each
must change before an AArch64 theorem can mean what it says, or the
construct must be refused on AArch64:
- **`C.Mem.addrBound := 2 ^ 47`** (`C/Mem.lean`). This is x86-64's lower
  canonical half under four-level paging, the regime the repository
  models (five-level paging admits user addresses above it). With a 48-bit user address space, AArch64 Linux places
  the initial stack just below `2 ^ 48`. Two obligations follow, and
  they are separate. First, the bridge's `FlatLayout.WF.top` bounds the
  stack top by the layout profile's `FL.prof.addrBound` (R6-i; before
  it, `C.Mem.addrBound`), and `Bridge.Correct` separately requires that
  bound to be at most `C.Mem.addrBound`, so the loader assumption and
  the layout must admit a top above `2 ^ 47` (S3 and R6); a small image's
  static blocks still fit below `2 ^ 47`. Second, once a stack address
  above `2 ^ 47` has to represent a source block, the C placement bound
  must admit it (S1). S1 settles how the bound
  becomes a property of the target, and which value the AArch64 profile
  states (section 3.2's S3 questions): it is carried through the ELF
  reader, the loader assumption and the memory bridge (section 2.2),
  which repeats the bound. It is a trusted change, and it touches
  `Bounds`'s `2 ^ 47` rationale.
- **`C.localAlign`** (`C/Step.lean`). It raises the alignment of an
  automatic array of 16 bytes or more to a minimum of 16, over the
  frontend's effective alignment `lv.align`. That is the System V x86-64
  rule (psABI §3.1.2). The alignment in the semantics is a guarantee
  that a program may observe, through a pointer-to-integer conversion
  (C17 6.3.2.3p6), so the AArch64 rule is not taken from the addresses
  of compiled frames. AAPCS64 has no such rule, and C17 guarantees the
  alignment of the type and of an alignment specifier (6.2.8, 6.7.5).
  S1's question is whether `localAlign` on AArch64 keeps the frontend's
  effective `lv.align` with no minimum; the back end may still place
  locals more strictly, which refines it, so observing a stricter
  placement cannot establish the source guarantee (an address that is
  8 modulo 16 only refutes the stronger one). S1 checks the rule directly at the source level
  (`char a[16]` and `_Alignas(8) char b[16]` on both targets, the
  x86-64 rule as the control, and `char a[15]`, below x86-64's
  16-byte threshold, whose alignment is the type's on both targets, so
  a rule applying the minimum to every array is caught, and
  `_Alignas(16) char a[15]`, alignment 16 on both targets, so a rule
  that recomputes natural alignment for short arrays is caught; C17
  6.2.8, 6.7.5p7). x86-64's value is unchanged.
- **A structure result returned in memory** (Quake Q5 PR C1a-i). On
  `x86_64_linux` its address is a call in's first argument
  (`C.retInMem`, `C.InArgs.mem`, `C.Step.retOutMem`). `C.retInMem` is
  false on `aarch64_linux`, so such a definition stays outside the
  covered domain there. AAPCS64 passes an indirect result's address in
  `x8`, which is no argument register, so its rule needs an input
  outside `InArgs`' argument list: a later branch of its own.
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

  They must keep C17's argument promotions (6.5.2.2p7) and `va_arg`'s
  compatible-type exceptions (7.16.1.1p2), the save areas' lifetime
  and the checks on a later `va_arg`, and the repository's lifecycle
  policy, which defines several cases 7.16.1 leaves undefined (a
  return without `va_end`, `va_end` in another function, a repeated
  `va_start` or `va_copy`; docs/C-SEMANTICS.md, *Model choices*;
  section 4's F3). This is phase F's (F3), not S1's. Until
  then the AArch64 intake refuses variadic definitions, which the
  x86-64 intake admits since varargs-defs PR 1a with the varargs
  builtins still refused (`slice.expr`).
- **Complex division** (`C/Complex.lean`, `CplxOpOk`). A quotient
  whose arithmetic kind is `double _Complex` and whose right operand is
  complex is outside the slice unless `T.arch = "x86_64"`: the AArch64
  model has no reduction for it, because AArch64 GCC
  contracts parts of the division algorithm (docs/C-SEMANTICS.md). So
  `double x; double _Complex z; x / z` is guarded, while `z / d` (a real
  right operand) and a `float _Complex` quotient `u / w` (with
  `float _Complex u, w`; `z / w` would still be double complex, C17
  6.3.1.8p1) are not. F2
  decides whether it gives the guarded quotient an AArch64 rule with
  its refinement, or keeps refusing it. Its tests use runtime operands
  for all three cases, since constant folding removes the guarded
  operation, plus a folded quotient.
- **`long double`.** `C.fltFmt` gives AArch64's binary128 `long double`
  no format. `C.Linked.WF.objTypes` reaches only linked globals, so a
  `long double` global fails it, as one of x86-64's x87 type does; the
  intake refuses `long double` objects (not a member that only occupies
  storage in an admitted aggregate, nor an unused declaration), values,
  signatures and
  operations. The AArch64 intake refuses the same constructs as the
  x86-64 intake does *(pending Q5)*. A use that needs no floating value,
  such as `sizeof(long double)`, stays accepted on both, and is a
  positive control.
- **Floating-point results.** The C and IR layers relate floating
  operations through the C-level predicates (`C.FltArith` and
  `C.FltConv` in `C/Float.lean`). These include the sets of permitted quiet-NaN
  payloads, and they stay as they are. On AArch64 the target-side
  obligation is an admission lemma per operation: Kraken's result, which
  follows `AArch64Float`'s hardware policy, is in the C relation's
  permitted set. `AArch64Float.C.Permitted` is the place for those
  lemmas. The C relation is not replaced by the hardware result
  (decision 72). Below the C level the flat evaluator's binary arithmetic
  and conversions between formats are the layout profile's
  (`Bridge.FlatProfile.flt`, an `IR.FltOps`, since R7-i), whose x86-64
  instance is `farithBits` and `fconvBits` (`IR/Expr/Flat.lean`),
  x86-64's exact results. Those operations produce the bits; the bridge
  writes them into the related state, and `FltOps.OK` shows that the C
  relation permits them, so the bridge can choose a source step with
  those bits (`Bridge/Instr.lean`). Runtime `0.0 / 0.0` gives
  `0xfff8000000000000` on x86-64 and `0x7ff8000000000000` on AArch64,
  both permitted by the C relation and observable by a foreign caller.
  R7-i made the evaluator target-parametric and kept
  the x86-64 instance exact; F1 gives the AArch64 instance and its
  admission lemmas, and adds a control that observes the NaN bits for
  arithmetic. For a conversion between different formats,
  with `DN = 0` both targets keep the sign, resize the payload and set
  the quiet bit, so a bit test cannot tell which evaluator ran: F1 uses
  a direct dispatch control, plus, if it admits `DN = 1`, a signed NaN
  with a nonzero payload. A same-format conversion keeps a signalling
  NaN's bits (`C.FltConv` and the floating-point profile,
  docs/PROFILE.md; C17 6.5.4p5 for the cast, and 6.5.4p6 for the
  conversion of an operand with extra range and precision), with a bit-identity control.
- **The linker-script rules** (`C/Program.lean`: `ldAssigned`;
  `C/LinkAttrs.lean`: `ldProvided`, `sectionOK`) encode the x86-64 GNU linker's default
  script. The pinned AArch64 default script also assigns
  `__bss_start__`, `__bss_end__`, `_bss_end__` and `__end__`
  unconditionally, none of them in the x86-64 `ldAssigned` list (S4
  checks the names against each admitted default script, with a
  `PROVIDE`d name such as `end` as the control for the
  assigned-versus-provided distinction); taking `__bss_end__`, so a unit naming it through a GNU asm label would
  collide unseen under the x86-64 list. That is inside phase B's
  domain: `int g __asm__("__bss_end__") = 7;` needs no attribute, and
  `Slice.checkAttrs` and `Names.nameOk` accept it. So S4 gives phase B
  a rule for AArch64's linker-defined names, with a plain asm-label
  definition of an unreserved name as the control; the attributed-unit
  rules (`sectionOK` and the rest) become per target when S4 admits
  attributed units.

### 2.2 The compiler (`VerifiedCC`)

| Part | Files | Status |
|---|---|---|
| Lowering | `Compile/Lower.lean` | fixed: `Lower.unit T` is generic in its entry point, but `Lower.func` aligns locals by `C.localAlign`, x86-64's rule whatever `T` is (S1); `lower` applies it at `Target.x86_64_linux`, after `sourceCheck`, which is x86-64's |
| The pipeline's checks after lowering | `Compile/Pipeline.lean` (`checkLowered`) | fixed: `Typed.check` at `x86_64_linux` |
| Lowering, progress, well-typedness and interface proofs | `Proof/Lower/*`, `Proof/Progress/*`, `Proof/WellTyped/*`, `Proof/Iface/*` | fixed: many theorems are stated at `x86_64_linux` (the literal occurs 767 times in these four places at `6708021bd`, excluding `*Tests*` files: a textual count, which includes proofs and comments; 443 at `4a8c98352` over `Proof/Lower`, `Proof/Progress`, `Proof/WellTyped` and `Proof/Iface/Lower.lean`); a few are generic in `T` |
| The variadic entry and `va_list` operations in the IR (since the varargs definitions, after `4a8c98352`) | `IR/VaEntry.lean`, `IR/Lc/Sem.lean`, `IR/Cfg/Sem.lean`, `IR/Instr/Sem.lean`, `IR/Cfg/Flat.lean`, `Compile/Lower.lean`, `Bridge/{VaEntry,VaArgSim,StepCall}.lean` | fixed, at System V's layout, in the IR's semantics, its flat semantics and the bridge (`Bridge/Instr.lean` for `va_start`, `va_copy` and `va_end`, `Bridge/VaArgSim.lean` for `va_arg`): the lowering computes the named arguments' cursors with `C.vaFixed` at `x86_64_linux` (`vaOf`); the variadic entry (`VaEntry` at `x86_64_linux` in the Lc and Cfg semantics, `fvaFixed`, `FVaEntry` and `AVaEntry` in the flat one) fills the register save area (`vaRegSaveSize`); `va_start` writes the 24-byte record; `va_arg` reads the register save area while `gp_offset` or `fp_offset` is below `vaGpEnd` or `vaFpEnd`, and the overflow area otherwise; `va_copy` copies the 24 bytes without following their pointers; and `va_end` resolves a writable 24-byte object (a no-op in the flat semantics). This was the state at the survey (2026-12-25). Since R7-ii, `vaOf` computes the cursors at the lowering's target; the layout and AAPCS64's rules are F3's |
| The VLA alignment | `IR/Cfg/Sem.lean` (`allocDyn_vla`), `IR/Types.lean`, from `C.vlaAlign` | fixed: the trusted source rule `C.vlaAlign al = max al 16` (already at `4a8c98352`) is the System V minimum, and the IR allocates every dynamic slot at exactly 16 (`DynDecl.align`), so the typed-allocation lemma `allocDyn_vla` (added after `4a8c98352`) needs `C.vlaAlign al = 16`, which fails for an element alignment above 16, such as `_Alignas(32)`. The VLA's declared alignment must be kept (C17 6.2.8, 6.7.5). S1 decides `vlaAlign`'s AArch64 value, and the phase that admits VLAs on AArch64 (section 2.4) owns the IR's alignment |
| Selection-premise preservation through SSA | `Proof/Ssa/Preserve.lean` (it opens `Backend.X64.Select`): `ssa_shapeExtra` and the lemmas it rests on, which name the x86-64 selector's predicates (`scaleOkI_renI`, `instExtraI_rwInst`, and `termExtra_rwTerm`) | fixed: they preserve `X64.Select.ShapeExtraI`'s parts only; an AArch64 `ready` needs its own preservation (B2) |
| `Lc`, `Cfg`, linearisation, SSA, liveness | `IR/*`, `Compile/{Linearise,Ssa}.lean`, `Proof/{Linearise,Lc}/*`, and `Proof/Ssa/*` apart from `Preserve.lean` | neutral as passes; the flat evaluator's binary floating arithmetic and conversions between formats are parameters of the layout profile (`FlatProfile.flt`, R7-i; x86-64's `farithBits` and `fconvBits` by default, section 2.1); the IR's semantics has the variadic and VLA exceptions of the two rows above, and in addition one fixed rule, integer-to-float conversion (flat `itof` calls `IR.intToFltS`, which uses `X86Float.C` for both widths and signednesses; F1 checks agreement with AArch64 under the selected rounding premise), and within what the IR can express: `IR.Bits` stops at 64 and signatures carry scalar types, so `__int128` values and composite arguments are not representable yet, on either target |
| The flat `Cfg` semantics and the memory bridge | `IR/Cfg/Flat.lean`, `Bridge/*` | parameterised (R6-i) by the layout's profile (`Bridge.FlatProfile`, `FlatLayout.prof`), besides the 64-bit values and a stack growing down from `Image.top`: `FlatLayout.Private` tests `a < privBound`; `FlatLayout.WF` (`Bridge/Layout.lean`) bounds the top and the symbols' extents by the profile's `addrBound`, kept apart from `C.Mem.addrBound` by an agreement premise of `Bridge.Correct`; `FrameLayout.WF` reserves `retSlot` bytes below the frame base (`Cfg.Func.headerSize`); `Cfg.EnvSP` (`IR/Cfg/Flat.lean`) admits an environment stack pointer from `stackLo + envSlot`; and the `excl` bytes below `stackLo` are owned by the layout, an ownership the proofs use in `Cfg.Owned`, `Bridge/Inv.lean`, `Bridge/Init.lean` and `Bridge/StepWait.lean`. The default profile, `FlatProfile.x86_64`, has x86-64's values: `privBound = 2 ^ 47`, `addrBound = C.Mem.addrBound`, `retSlot = 8`, `envSlot = 8` and `excl = 16`. An AArch64 call pushes nothing, so the AArch64 layout has no return slot. The outgoing argument window `Flat.argWindow` and the saved `%rbp` in `headerSize` stay x86-64's, for B1 (the call ABI; R7 no longer covers it since R7-ii's narrowing). R6-ii's tests run the profiled flat semantics on an environment callback that enters with `sp = stackLo` and assert the call-in event followed by the frame-exhaustion outcome, with a neighbour that enters with room for the frame and returns |
| The pipeline | `Compile/Pipeline.lean` | fixed: `compileWithPasses ps B` (with `compileWith B` running the schedule, #713) lowers, linearises and prunes (`Cfg.prune`, milestone 9), runs SSA and then the optimisation passes of the unit's level, prunes again, checks the back end's premise `B.ready`, then `progExtra`, then the dynamic slots' discipline `DynOk.checkUnit` (`checkLinearised`; R1, #760), selects and emits, and attaches the passes' outcomes with `B.report`; `compileUnit` and `compileObj` are x86-64's, in the same file at `6708021bd` and in `Compile/X64.lean` after R0 (#1629) |
| The back-end record | `Backend/Target.lean` | neutral (`target`, `Mach`, `Obj`, `ready`, `select`, `emit`) |
| `Mx`, its semantics and liveness, selection and its rules, the allocator, destruction, placement, frames, emission | `Backend/X64/*`, `Proof/{Select,Alloc,Destruct,Emit}/*` | x86-64. The allocator and destruction are generic algorithms, but run over x86-64's `Mx` and are proved against `Mx.lts` (Q2). Since R5-i, `Mx`'s liveness is the machine-language one (next row) at `Mx.lang`, and since R5-ii its allocator too; its destruction is proved equal to the machine-language one (`Destruct.func_lang`) |
| the machine language, its liveness (since R5-i), the allocator and destruction (since R5-ii) | `Backend/Mach/*`, `Proof/Mach/Seq.lean`, with `Backend/X64/Mx/Lang.lean` the `Mx` instance | neutral: written over any `Mach.Lang` |
| The shared ABI classifier | defined in the asm pin (`X86Asm/Call/Classify.lean`, `X86Asm.Call.classify`), used directly by the trusted `Target/X64/Abi.lean`; `VerifiedCC/Target/AbiClassify.lean` holds the compiler's classifier lemmas, connecting it to the ABI relation for scalar calls | x86-64 |
| ELF reader, linked-image model and check, disassembly, PIE transfer | `Target/{Elf,ImageCheck,ImageFast,LinkCheck,Loaded,Disasm,PieTransfer}*` | x86-64: `EM_X86_64`, the `R_X86_64_*` relocations, the x86-64 decoder and `objdump` cross-check, 4 KiB pages for `PT_LOAD` congruence |

### 2.3 The driver and tests

- **Target.** The driver (`Driver/*`) has no target option:
  - it prints the target `x86_64-pc-linux-gnu` for `-v` and
    `-dumpmachine` (`Driver/Build.lean`), and `--version` prints its
    own hard-coded target banner (`Driver/Main.lean`);
  - it passes `-march=x86-64 -mtune=generic` to GCC;
  - its option tables are those of x86-64 `as` and `ld`
    (`Driver/ToolArgs.lean`).
- **Freestanding startup.** The driver generates a startup object for a
  final `-nostdlib` link (not a partial `-r` link) that contains C compiled in the invocation or
  discovered unit records (`startupAsm` in `Driver/Build.lean`; an
  assembly-only link with its own `_start` gets none), in x86-64
  assembly (`call main` and the x86-64 exit sequence). If S4 admits the
  freestanding profile on AArch64, B5b ports the stub and its return
  label.
- **Separate-link replay** (`Driver/UnitRecord.lean`,
  `Driver/CUnit.lean`). The note an object carries records no target.
  Replay reconstructs the recorded options (the PIC level, the dialect,
  the preprocessor arguments), and selects the x86-64 target and builds
  the interface at it.
- **Preprocessing.** The frontend's external preprocessor validates the
  host compiler against the target (`Preprocess/External.lean`): the
  triple's architecture component and its `linux` component, the
  compiler's built-in target facts against the frontend's `Target`
  record, and its ABI macros. Preprocessing for `aarch64_linux`
  therefore needs an AArch64 compiler. This plan uses the AArch64 GCC of
  section 6 as both the reference compiler and the driver's tool. On
  the driver's normal path for a `.c` file, the frontend's internal
  preprocessor tokenises, and `ExternalCpp.probeChecked` asks GCC for
  its target facts and header directories (`Driver/Frontend.lean`), so
  the target-selection fixture is an ordinary C compile, not only a
  GCC-preprocessed one.
- **Tests.** Every test that executes generated code runs x86-64 code
  natively. The areas with architecture-specific fixtures are
  `fixtures`, `separate-link`, `intake`, `driver`, `build-systems`,
  `link-image`, `unwind`, `visibility`, `emit`, `regalloc`, `bench`,
  `lake`, `difftest`, `abi` and `theorems` (#714, #769: its proof checks run
  on the host, but `theorem-ast.py --check` regenerates each configured
  tracker sample's AST record (`scripts/tracker/theorems.toml`: fib and
  hanoi today) through `lean-cc -c`, the x86-64 driver, so on an
  AArch64 host it needs the x86-64 compiler or an AArch64 sample) (the
  names `tests/run.sh --list`
  prints). `tracker` is target-dependent too: its final integration
  test runs the real `lean-cc` and GCC through `collect.py` and runs
  the compiled demos. The others (`scripts`, `pipefail`, `workflows`
  and the like) need no target of their own, but `tests/run.sh` builds
  its x86-64 foreign components (`gcc` and `as` on
  `tests/link-image/start.s`) before any area guard, so today every
  selection needs x86-64 tools. Section 6's test area moves that prelude
  behind the areas that use it, with a control that selects a
  host-only area on a host without x86-64 tools.

### 2.4 The AArch64 refusal matrix

What the AArch64 intake refuses, and when each refusal ends. "Today on
x86-64" says whether the x86-64 intake (or the compiler after it)
refuses the same construct now; a refusal common to both ends on
AArch64 in the named phase only if the target-neutral intake admits the
construct by then. Each refusal is a row of `docs/C-SEMANTICS.md` and
has an intake fixture with a positive neighbour: the same program minus
the refused construct, accepted. For the floating and complex rows
before F the neighbour is an integer program (`sizeof(double)` for the
floating row); the `CplxOpOk` cases are F2's tests.

| Construct | Today on x86-64 | First AArch64 phase | Reason on AArch64 |
|---|---|---|---|
| floating objects, values, named-parameter signatures and operations, as the integer slice (`checkAt false`) refuses them (not `sizeof` of a floating type, not a floating member that only occupies storage, as in `struct S { double x; } g; int main(void) { return sizeof g; }`, which the x86-64 intake accepts and is a parity fixture, and, since #869, not arrays of `float` and `double` and pointers to them, which `checkAt false` admits as storage and addresses, though no floating value: their element reads and writes need the flag, and a floating element's designator is refused even under `&`, so `&a[1]` and `&*p` are refused there while `a + 1` and `p` are not) | accepted since #692's S3b (`Slice.check` is `checkAt true`), and since #869 arrays of floating types, their element accesses and pointers to them too (`long double` values and standalone objects and qualified floating types stay refused), so the AArch64 refusal is by target | F1 | Kraken has no FP model on AArch64 |
| unnamed `double` arguments of a variadic call, a promoted `float` included (`sink(0, x)` with `float x`) | accepted since #868 (`x` promoted to `double`, `checkVaArgs`, `checkVaArgTy`), so the AArch64 refusal is by target (a `long double` one stays refused on both, by the slice's policy) | F3 | AAPCS64 variadic passing of the promoted `double` in the FP bank; its fixture observes the `double` there |
| complex objects and arithmetic | refused by the intake, by type and node | F2 | the intake's refusal; once F2 admits complex types, `CplxOpOk`'s guarded quotient is either given an AArch64 rule or kept refused (section 2.1) |
| variadic definitions | accepted since varargs-defs PR 1a, with a prototype (`checkFunction`); `va_start`, `va_arg`, `va_copy` and `va_end` refused | F3 | AAPCS64 `va_list` rules (section 2.1) |
| composite parameters and results | refused (not representable in the IR's signatures) | F2, fixed: phase B never admits them, even if x86-64 does first | AAPCS64 aggregate rules (section 4): the classifier's composite stages, the ABI relation's aggregate cases, their proofs and F2's tests; until then this row keeps AArch64 refusing them |
| VLAs, `alloca` (a VLA is refused first by the driver's frontend profile, during elaboration, so the intake's refusal is tested on a permissively elaborated AST and the driver's on ordinary source; phase X's profile change, C17 6.7.6.2p5, 6.10.8.3p1) | refused | the phase that has asm milestone 21's dynamic stack, or B if x86-64 admits them first and B takes the prerequisite | dynamic stack frames and probes |
| retained `_Atomic` objects, atomic operations and frontend-generated helper calls (`.call … true`) in the AST; an ordinary call to a declared `__atomic_*` function is an ordinary external call | refused | *(pending Q4)* | no Kraken instructions; memory model. The source-profile refusal during elaboration is the driver's, and is listed separately below |
| `_Thread_local` definitions and used declarations (not an unused declaration, as in a header, which stays accepted and is a positive control) | refused | X (asm milestone 20) | TLS relocations and blocks |
| `long double` objects, values, signatures and operations (not `sizeof(long double)` or `_Alignof(long double)`, not an unused declaration (`tests/intake/accept/unused-ldouble.c`), and not a member that only occupies storage, as in `union U { long double x; char c; } g;` used through `sizeof g`; these are the positive controls) | refused | *(pending Q5)* | binary128 has no C format |

Driver and link options are a separate matrix. Each option row has a
same-source neighbour: the same unit built with the accepted options.
Compile and link options are also crossed in both directions:
`-fno-pie -pie` gives a supported non-PIC unit with a PIE link request,
and the phase-B fixtures assert the link-profile verdict separately
from the unit's compile verdict; `-fPIE -no-pie` gives a `.pie` unit
with a non-PIE link, and the fixture asserts the compile-option
refusal before any linked image is delivered. PIC and shared links are
crossed independently of PIE: `-fPIC -no-pie` (a `.pic` unit) and a
non-PIC unit with a `-shared` request, each asserting the applicable
compile-option and link-profile verdicts separately.
The source-profile row has a source-level neighbour instead.

| Option | First AArch64 phase | Reason |
|---|---|---|
| `-fPIE`/`-pie`, `-fPIC`/`-shared` | X | the compiler-side code models, the image reader and the checked link profile; the GOT relocation kinds already exist upstream |
| atomic builtins and `_Atomic` type spellings in the source, under the driver's frontend profile (a direct call to an `__atomic_*` name included; a call through another identifier declared with `__asm__("__atomic_load_8")` passes it) | as on x86-64 | the same refusal, during elaboration before folding (section 1). Its positive neighbour is the same source without the atomic spelling; a separate Lean-level control elaborates the builtin under a permissive profile and checks that the folded AST passes the intake |
| `-z lazy`, static glibc | not in milestone 13 | on x86-64 these hosted executable links are delivered unchecked, with a note on standard error, and refused under `-fvcc-require-image-check` (LINKING.md); a freestanding link with C input or replayed records (`-nostdlib -Wl,-z,lazy -fvcc-require-image-check main.c`) takes the checked freestanding path instead, since `Driver.Main` applies `uncheckedReason` to hosted links only, while a foreign-only one (`start.s` with its own `_start`, no unit record) links unchecked, or is refused by `linkRefusal` under the require flag. The binding-option control uses a checked C `main`; the foreign-only case is separate. S4 decides the AArch64 verdict. For the hosted compiled-program lane the plan's assumption is that both are refused, since that lane's links are checked |

## 3. Target semantics: what is needed and where it comes from

### 3.1 Upstream (the pinned packages)

| Need | Where | State at the pins |
|---|---|---|
| Instruction semantics | Kraken `Kraken.AArch64` (`KrakenAArch64`) | unchanged between `35c1bf14` and `ced3a53d`, whose one commit ports `Kraken.X64` to `hardwarefloat`'s value-type API; integer instructions; integer loads and stores of 8, 16, 32 and 64 bits (`MemWidth`) in the addressing forms its syntax has (base with immediate offset, pre- and post-indexed, register offset; pairs); `adr`/`adrp`; branches; `csel` and its kin; `brk`/`udf`; `mrs TPIDR_EL0`; the BTI/PAC hints; `retaa`/`retab`. Its effects are the same `Kraken.Effects` trees as x86-64's, so the lifting of section 2.1 applies. A form the semantics has may still be one the asm library's encoder refuses (for example the literal `LDRSW`). Selection uses only forms both accept |
| SIMD and FP registers, FPCR/FPSR, scalar FP instructions, 128-bit loads and stores | Kraken fork | missing (asm library milestone 18) |
| Exclusives, acquire/release, LSE, `dmb` | Kraken fork | missing (asm library milestone 20) |
| Calling-convention contract | Kraken `Kraken.AArch64.AAPCS64` | `x19`–`x29` and `sp` preserved, stack arguments; `d8`–`d15` and FPCR missing (its TODO) |
| Program, checker, layout and branch relaxation, printer, JSON | `lean-verified-asm` `AArch64Asm` | done (asm milestone 15) |
| Relocation kinds, code models, link model, range and lowering theorems, copy relocations and canonical PLT entries | `AArch64Asm.Link.*`, `AArch64Asm.Program.CodeModel` | done for the 17 non-TLS kinds (asm milestone 16); TLS kinds come in its milestone 20 |
| Encoder and decoder | `AArch64Asm.Encode`, `AArch64Asm.Decode` | done, with the encoder's inverse theorem (asm milestone 19, `encode_resolveWith_decode`, `AArch64Asm/Decode/Inverse/Main.lean`): for an instruction the encoder accepts and whose fixups resolve, decoding its encoding gives `normalise L G pc i`, so a symbolic branch decodes to its resolved displacement, not to its label |
| Frames, CFI, classifier, varargs | `AArch64Asm` (`Frame/*`, `Call/{Classify,Properties,Start,Varargs}`) | done for the integer part (asm milestone 17), with the frame, call and `va_start` contracts proved (asm milestone 19). The classifier `AArch64Asm.Call.classify` takes integer, pointer, `__int128` and non-HFA composite arguments and results. A non-HFA composite argument above 16 bytes is passed as a pointer to a caller's copy, in an ordinary general register or stack slot; a result returned in memory has its buffer's address in `x8`, which is no argument register. It refuses floating-point scalars and HFAs (`.error .fp`) until milestone 18, and a composite containing the x87 `long double` (`.error .x87`); GCC-specific classifications, such as GNU zero-sized composites, which take no slot, are reported through `gccRules`. For a variadic function the prologue saves the unnamed general registers (`x_NGRN` to `x7`), and `va_start` writes the 32-byte list with `__vr_offs` zero (no FP save area until milestone 18). The asm library records one open composition gap (its STATUS.md, *Known limits*; docs/ASM-aarch64.md, *What `FunctionContract` cannot yet compose*): `FunctionContract`'s body premise asks `BodyInv` at every state whose `pc` is in the body and whose `sp` is the activation's, callee and veneer states included, while the proved `CallRule` keeps only the unwind cells there and `ValidEntry` constrains only a callee's entry, so a callee that later reaches the caller's body (its `bl`, with `x29` changed) meets `CalleeContract` and breaks the premise. A body with calls must either show such states unreachable or prove the rest of `BodyInv` at them (a frame pointer's value, a valid callee at a call, a declared target at a dispatch `br`), from the callees and control flow that the admitted link and environment contracts guarantee |
| Generic verified fragments | `VerifiedAsm.{Fragment,Verified,Guarded,Linked}`, `AArch64Asm.{Clobbers,Guarded,Linked}` | done (asm 17.1a, 17.1b) |
| Verified building blocks: block copy and set, jump tables, integer builtins, the select block | `AArch64Asm` (`Block/*`, `Jump/*`, `Builtin*`, `Select*`, `Const/MovImm`) | done, with their specifications proved (asm milestone 19); `Block.copy` and `Block.set` return a plain `Fragment` |
| Dynamic stack, BTI, PAC, stack protector | `AArch64Asm` | asm milestone 21 |
| Direct ELF output, peephole | `AArch64Asm` | asm milestone 22 (the asm library's own AArch64 CLI refuses `--emit=obj` at the pin, while its x86-64 CLI has a direct writer). The compiler does not need it: on x86-64 too, `lean-cc -c` prints assembly and assembles it with the host GCC (`Driver/Build.lean`), and an AArch64 object is assembled the same way |
| Floating point (binary32/64 bit-exact, Arm's NaN rules, FPCR) | `hardwarefloat` `AArch64Float` | present at the pin; Kraken does not use it on AArch64 yet. Between `030807f8` and `c992de6c` the package moved to a value-type API and renamed some modules, so a name this plan cites from the old pin is to be checked at the current one. The pin's `Env.ofFPCR` drops `AH`, `FIZ` and `NEP`, while `Env.ofFPCR?` refuses them, so S3 states which one its premise uses |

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
- the floating-point and HFA part of the shared AArch64 classifier
  (PLAN.md, *Components*: "one argument classifier and one frame-layout
  contract"), which is asm milestone 18 and needs no request; its
  integer part is at the pin (`AArch64Asm.Call.classify`);
- a generic route from the asm library's `CallRule` to
  `FunctionContract`'s body premise, for B4 (section 3.1's frames row);
- a declarative specification of the complete checker API that
  emission calls: `AArch64Asm.check`, which computes the relaxation
  flags, runs `checkErrorsWith` (`Program.check`, encodability, branch
  ranges, relaxation and the code model), expands the program, rechecks
  the result and returns the `CheckedProgram`, as
  asm issue #14 asks for x86-64, so that AArch64 emission's totality can
  be proved.

### 3.2 In this repository: `VerifiedCCSpec/Target/AArch64/`

There is one instance per target, with the same roles as `Target/X64/`
(docs/TRUST.md, *Target genericity*):
- `Kraken.lean`, the one import point for `KrakenAArch64`;
- `Machine.lean`, the open process and the loader assumption;
- `Link.lean`, linked programs;
- `Event.lean` and `Abi.lean`, the ABI relation (section 4);
- `Open.lean`, the open semantics labelled by machine events;
- `Obj.lean`, the object interface: an `Object` with a
  `VerifiedAsm.Program AArch64Asm.aarch64`.

Each file is trusted and mutation tested, and is reviewed as the x86-64
ones were. **This plan does not design their rules.** Each S PR designs
its own rules, in its own design note, from the documents of
*Provenance*. Below are the questions each S PR must settle. Under each
question are the cases its design and tests must cover, which the
reviews of this plan found. A case is listed because an obvious rule
gets it wrong, not because the plan prescribes an answer.

**S3: the machine and the loader assumption** (`Kraken.lean`,
`Machine.lean`)
- **The address space.** Which bound on modelled mappings the AArch64
  profile uses (section 2.1), and how it relates to the Linux VA
  configurations it claims to cover. Cases:
  - an image wholly below `2 ^ 47`;
  - a stack just below `2 ^ 48`;
  - at the high stack placement, an access to the last byte below the
    bound, the formation of the one-past pointer, and the refusal to
    dereference it (C17 6.5.6p8);
  - the same three for a foreign-owned object placed above `2 ^ 47`
    and passed into compiled code, so that the environment's placement
    path is tested and not only the stack's.
- **Pages.** Linux on AArch64 runs with 4, 16 or 64 KiB pages, and GNU
  `ld`'s default maximum page size for AArch64 is 64 KiB. The S3 design
  must say which page sizes the loader assumption covers, and how
  mapping, overlap, zero-fill, permissions and RELRO follow from the page
  size `P`. Cases:
  - a `PT_LOAD` with `p_filesz < p_memsz` whose zero-filled tail starts
    partway through a page, asserting both the file bytes and the
    zeroed bytes, for each admitted page size;
  - a writable BSS-only `PT_LOAD` with `p_filesz = 0` and
    `p_memsz = P`, whose whole mapped page is zero-filled with the
    segment's permissions, for each admitted page size;
  - the existing trailing-partial-page RELRO control
    (`Target/ElfTests.lean`), ported to each admitted page size, with
    the trailing page's permissions asserted, and a RELRO interval
    whose start is not page-aligned, `[base + 8, base + P + 8)` for
    each admitted `P`, with the first page read-only and the trailing
    page writable, so a checker that rounds the start up is caught;
  - two load segments that are each congruent modulo 64 KiB but share
    one 64 KiB page with different permissions; if S3 admits several
    page sizes, the same image at each: two short segments starting
    32 KiB apart within one 64 KiB page share it at 64 KiB and sit in
    separate pages at 4 and 16 KiB, with the overlap and permission
    verdicts asserted for each;
  - `ADRP`'s architectural 4 KiB pages, which are independent of `P`;
  - ELF `p_align`, which is validated separately from congruence
    modulo `P`: `p_align = 2P` with `p_vaddr − p_offset = P` (congruent
    modulo `P`, not modulo `p_align`) against an otherwise identical
    segment whose difference is `2P`; and the ELF gABI's own rule, with
    loader-page congruence valid in each: a non-power-of-two
    `p_align = 3` with `p_vaddr − p_offset = 3P` (negative), and
    `p_align = 0` and `1` (controls). The gABI states the power-of-two
    and modulo-`p_align` conditions with "should", so both negatives
    (this one and the `2P` one) assert S3's strict validation rule,
    a checker policy, not a gABI requirement.
- **The stack and its guard.** `sp` alignment: Kraken's `unaligned_sp`
  effect is a fault. S3 states an untagged loader premise (no MTE
  tagging of the stack, so `sp` carries no tag that could differ from
  the inactive region's, AAPCS64's universal stack constraints);
  `-march=armv8-a` constrains the emitted instructions, not the
  loader, so the premise is stated, and admitting MTE would add a
  same-address, different-tag fixture. The exhaustion premise must be stated for a fixed
  guard, as x86-64's is (docs/TRUST.md). Cases:
  - an ordinary Linux main stack, which grows when a probe hits the page
    below its present mapping while the kernel permits expansion, and
    faults once it has reached `RLIMIT_STACK` or another mapping, so a
    hosted fault does not show that the modelled fixed guard was hit;
  - executable exhaustion fixtures need a genuinely fixed mapping, and
    identify the fault address and the trace before it.
- **Registers the environment may change.** `x18` (the platform
  register); `x16` and `x17` (IP0 and IP1) and NZCV across a branch that
  a PLT entry or a veneer may interpose; and NZCV across every public
  call, even a direct one (AAPCS64 leaves it undefined at public
  entries and returns), with a case where a nearby foreign callee
  changes the flags and the caller's next condition uses its own
  comparison.
- **The link-register protocol.** A call leaves the return address in
  `x30`, not on the stack. Cases:
  - the hosted startup path: the pinned non-PIE `crt1.o` enters `main`
    through `__wrap_main`, which tail-branches with `b main`
    (`JUMP26`), so the continuation comes from glibc's call of the
    wrapper and the incoming `x30` is preserved through the branch;
    the fixture's `main(int argc, char **argv)` checks the count, an
    argument's value and `argv[argc] == 0` (C17 5.1.2.2.1p2), and a
    model assertion checks that the call-in records the inherited
    address as `main`'s continuation and returns to it, with the
    instruction after the wrapper's `b main` as the negative control
    (the argument checks alone pass on the real executable whatever
    continuation the model records);
  - a non-leaf foreign function that saves `x30` and returns with
    `ret xN`;
  - a normal return from a callback (GCC calls our `f`): it reaches
    GCC's continuation, an interior foreign address, which must not be
    taken for a new call out. The innermost pending call in's
    continuation takes precedence;
  - the two address collisions, as separate fixtures: a return from
    foreign code to a continuation in compiled code that is also an
    exported entry (when the return's checks fail, the verdict is the
    failed return, not a fresh call in, with a genuine fresh-call
    control); and a callback returning to an address that is also a
    foreign call-out target (x86-64's `ForeignRet` case);
  - a return with `sp` or a callee-saved register (`x19`–`x29`, later
    `d8`–`d15`) changed;
  - our code's own continuation for a call it makes must be fetchable in
    our code;
  - the environment entering our code at an address that is neither a
    pending continuation nor an exported entry;
  - nested calls and callbacks, including a GCC callback that
    re-enters the same compiled function, which calls out through the
    same instruction: the two pending calls share a return address,
    and the inner return must consume only the inner descriptor;
  - a nested call with distinct continuations whose inner callee jumps
    to the older continuation: the older pending call survives in the
    state, and the jump takes the intended violation path.
- **The floating-point environment** (with F1; PLAN.md, *Shared
  decisions*, and milestone 13's "Arm floating-point environment"). Which
  FPCR state is a premise, and where it holds: at loader entry, after
  each return from the environment, and at each call in. Cases:
  - reserved FPCR bits: the pin's `Env.ofFPCR?` refuses every set bit
    outside `modelledMask`, and AAPCS64 leaves reserved bits' readback
    unspecified, so S3 states which readback facts its admitted CPUs
    guarantee and tests the premise that follows, so that a state whose
    relevant controls are right is not refused for a reserved bit;
  - a foreign function that changes the rounding mode, calls into
    compiled code, and restores FPCR before returning, with the verdict
    at callback entry, against a neighbour that restores it before the
    call;
  - the rounding mode, traps, `FZ` and `DN`;
  - three model-level callback entries, one each with only `FIZ`,
    only `AH` and only `NEP` set, each asserting the selected
    premise's refusal or the modelled behaviour, not the default input
    behaviour that `Env.ofFPCR`'s dropping of those bits would give;
  - where FEAT_AFP is implemented, `AH`, `FIZ` and `NEP`: with `NEP`
    set, the scalar arithmetic and conversion instructions that NEP
    affects merge the upper lanes of the result instead of clearing
    them. This machine case is separate from AAPCS64's requirement that
    `NEP` be zero at a public entry and return;
  - FPSR: a compiled inexact operation sets `IXC`, which a foreign
    function can read. x86-64 has a status-independence premise for
    this (docs/TRUST.md), and S3 must carry it over or model the flags.

**S4: linked programs and the object interface** (`Link.lean`,
`Obj.lean`)
- **The link profiles admitted first.** x86-64's checked domain is the
  hosted non-PIE lane, freestanding static links, eager-bound PIE and
  shared objects (`-shared`; LINKING.md). PIE and shared objects are
  phase X on AArch64. Exit B needs the hosted non-PIE profile, since
  B5b's unflagged `lean-cc --target=aarch64-linux hello.c` must link;
  S4 decides whether phase B also admits the freestanding profile, and
  what the driver does for the others. Cases:
  - a fully static glibc link, with `IRELATIVE`;
  - a dynamically linked non-PIE executable in the hosted lane that
    calls a non-preemptible IFUNC defined in a foreign object, so the
    executable itself carries `R_AARCH64_IRELATIVE` (SYSVABI64's IFUNC
    requirements for static linkers), from the hosted reader to S4's
    chosen handling or refusal;
  - `-z lazy`, by its effective setting, in the hosted lane (a
    freestanding link with C input or replayed records takes the
    checked freestanding path on x86-64, and a foreign-only one is the
    delivery-scope case below), with a checked C `main`:
    `-Wl,-z,lazy,-z,now` and the reverse order, which the driver
    already resolves to opposite settings.
- **Delivery scope.** Which outputs the checked-delivery guarantee
  covers, and the verdict for the others: a foreign-only link
  (`lean-cc --target=aarch64-linux -nostdlib start.s` with its own
  `_start`), and a link whose replay is empty (a recorded archive of
  which no member is taken). On x86-64: a hosted executable link of
  these gets a note, or is refused under `-fvcc-require-image-check`;
  an assembly-only `-nostdlib start.s` link with its own `_start` and
  no discovered records links unchecked, as a hosted one does; a
  freestanding link that takes the driver's startup path (C compiled
  in the invocation, or discovered records, as with `-nostdlib
  foreign-main.o librecorded.a` where the linker takes no recorded
  member) is refused when no checked unit has `main`
  (`CLinkCheck.mainProblem`), whatever the options; and a `-shared`
  link has its own refusal policy (docs/DRIVER.md, *Shared objects*).
  S4 records the AArch64 verdict for each of these separately. The exit criteria, the matrix and
  section 6 use the scope S4 settles.
- **Relocations.** Which kinds are modelled in our compiled pieces, and
  how the reader treats the rest. Cases:
  - `CALL26`, `JUMP26`, `ADR_PREL_PG_HI21`, `ADD_ABS_LO12_NC`, the
    8-, 16-, 32- and 64-bit `LDST*_ABS_LO12_NC` kinds, `ABS64` and
    `PREL32`, with `LDST128_ABS_LO12_NC` only once 128-bit accesses exist;
  - the startup objects' own relocations: in the pinned toolchain both
    `crti.o` and `crtbegin.o` carry `ADR_GOT_PAGE` and
    `LD64_GOT_LO12_NC` even in a non-PIE link; `crti.o` carries `ABS32`
    debug relocations, and `crtbegin.o` `PREL32` CFI relocations;
    `crti.o`'s GOT slot for the weak `__gmon_start__` resolves to zero
    in an ordinary link, which the checker must accept, against a
    neighbour where a definition supplies it;
  - the `.eh_frame` relocations from our CFI, with signed `PREL32`
    endpoints, so a checker that treats `S + A − P` as unsigned is
    caught (the asm pin's `Link/Range.lean` states the interval). An
    FDE's initial-location field and its target are both word-aligned,
    so through emitted CFI the endpoints are `−2^31` and `2^31 − 4`
    accepted, with `−2^31 − 4` and `2^31` as the first aligned overflow
    cases; the full signed endpoints `−2^31` and `2^31 − 1`, with the
    adjacent integers beyond them, are a raw relocation test;
  - if S4 admits GOT access for a shared library's data, the
    `ADR_GOT_PAGE` and `LD64_GOT_LO12_NC` of a checked unit, with a
    positive and a wrong-slot control on B5a's checklist, a
    right-slot, wrong-binding control (the `ADRP`/`LDR` and the slot
    fixed, its `GLOB_DAT` bound to a same-sized mapped `other_counter`,
    with the reader-to-verdict rejection asserted), and a slot at
    the edge of `ADRP`'s reach against the first slot beyond it (GNU
    `ld` can wrap `ADR_GOT_PAGE` silently, as the asm pin records);
  - an imported function's address (`void (*p)(void) = f;`, an `ABS64`
    word), separately from a call to it. Typing the symbol (`STT_FUNC`)
    is a way to obtain GNU `ld`'s canonical PLT entry; it does not by
    itself give address identity (for a protected symbol the executable
    sees the PLT address and the DSO its own, as the asm pin records).
    S4 states the binding and an explicit address-identity premise
    (C17 6.5.9p6), and the fixture compares the pointer obtained in the
    executable with the one obtained inside the DSO, or asserts the
    checked-link refusal. The intake admits function pointers since
    fn-ptr F3a (x86-64), but an imported function's
    address is refused under each code model in a checked build (by the
    driver, or in a PIE
    by the link or the image check, CODE-MODELS §2) until #859 (CODE-MODELS §2, §10), so
    in S4 this is a hand-assembled object or a link-model fixture. The
    C17 6.5.9p6 equality test runs through the compiler once the AArch64
    back end and that address are both in;
  - in phase X, `RELATIVE` for a PIE's local binding (`static int x;
    int *p = &x;`), with a nonzero load bias and a wrong-addend control;
  - the dynamic relocations `JUMP_SLOT`, `GLOB_DAT`, `COPY` and `ABS64`,
    the last for a writable pointer initialised to a preemptible symbol
    (C17 6.6p9).
- **Placement premises.** Each resolved reference must satisfy its
  relocation's range and alignment, as a checked predicate that is a
  premise of the AArch64 link statement and of link totality. Cases:
  - `CALL26`/`JUMP26`: the displacement to the branch's first hop
    (`PLT(S) + A − P` for an imported function, `S + A − P` otherwise)
    in `[-2^27, 2^27)` and a multiple of 4, at both endpoints: `−2^27`
    and `2^27 − 4` accepted, `−2^27 − 4` and `2^27` refused; the
    onward binding through the PLT is checked separately, and the
    no-veneer profile admits this PLT path;
  - `ADRP`'s page delta, at both signed endpoints, in 4 KiB steps: the
    last page in range on each side accepted and the next one refused;
  - a low-12 access with the wrong scale or alignment;
  - a far foreign callee from a small `.text`;
  - a branch into the middle of a PLT entry: GNU `ld` resolves `bl f+4`
    to `f@plt+4` (as the asm pin records), in range and with the right
    slot binding, while skipping the entry's `adrp`. S4 states a
    zero-addend condition for the compiler's imported calls, and a
    link-model or assembly fixture tells an entry address from an
    interior one.
- **External calls through the PLT.** A `bl` that reaches `f@plt` fixes
  only the first hop. The PLT instructions, the GOT slot and the
  `JUMP_SLOT` binding decide the rest, so the S4 design must say how the
  whole path is established. Cases:
  - a PLT entry with the wrong GOT slot, with its positive neighbour;
  - the right slot with a wrong binding: the `bl`, the PLT
    instructions and the slot address fixed, and only the eager
    `JUMP_SLOT` binding changed to a different callable function of
    the same type, with the binding diagnostic asserted; and a symbol
    version case: a DSO exporting `f@V1` and `f@@V2`, both callable at
    the same C type, with the branch, PLT, slot and base name the same
    and the binding picking the wrong version, asserting the binding
    verdict or S4's explicit refusal for that profile;
  - a link requested with a PAC-enabled PLT (`DT_AARCH64_PAC_PLT`),
    which reaches phase B's refusal or the verdict S4 chooses, against a
    plain eager PLT;
  - a BTI-guarded image (the pinned `ld` supports `-z force-bti`, and
    Kraken treats `bti` as a no-op without enforcing landing pads),
    with S4's refusal or loader premise asserted, against a plain eager
    image;
  - glibc's `memcpy`, an `STT_GNU_IFUNC` in a foreign DSO, through an
    actual imported call (not an inlined `__builtin_memcpy`): the
    fixture distinguishes the runtime-selected callable binding from
    the resolver's symbol value (the asm pin's call theorem excludes
    IFUNC bindings), or exercises the intended refusal;
  - the registers and flags the path may clobber.
- **Data in a shared library.** Non-PIC code that reads a shared
  library's object (`extern int counter; return counter;`) can use a GOT
  access, which the asm library supports in non-PIC code, or a direct
  access that relies on a copy relocation, which needs the asm library's
  opt-in (`assumeCopyRelocs`) and a checked `COPY` binding. S4 chooses
  the binding paths the link model admits, and B4 emits one of them. If
  both are admitted, each has its own fixture. If `COPY` is admitted,
  its extent is tested separately from the symbol binding: a four-byte
  `counter` copied into a destination with two bytes available, with
  the binding otherwise valid, against a correctly sized neighbour,
  both carried through B5a's reader-to-verdict path.
- **Veneers.** A veneer is code no unit of ours contains. Phase B keeps a
  no-veneer profile: each of our branches must reach its permitted
  first hop directly (its target, or the PLT entry of an imported
  function, whose onward binding is checked separately), which the
  image check decides, for every branch relocation of a checked unit
  that admits a veneer (`CALL26` and `JUMP26`); S4 decides whether
  foreign branch paths are checked too. The negatives must reach the
  image checker: GNU `ld` produces the ELF, the checked branch is shown
  to go through a veneer, and the checker's rejection is asserted. They
  are a far `bl` first hop
  and a far `b` (`JUMP26`), for example between two executable
  sections each within the size cap; the positive is a far DSO
  function with a reachable PLT entry. This profile stays through
  milestone 13 (section 9). Whether a link needs a veneer depends on
  the placement of each branch's ends, not on the program's size. A veneer can also appear for a reason unrelated to reach: the
  pinned GCC passes `--fix-cortex-a53-843419` to `ld` by default, even
  with `-march=armv8-a`, and `ld` can rewrite a qualifying `adrp` and
  memory-access sequence near a 4 KiB page edge, possibly through a
  workaround veneer. S4 settles the driver's policy: either the driver
  disables the workaround with a CPU premise that excludes the erratum
  (through the pinned GCC, `-mno-fix-cortex-a53-843419`, which stops it
  forwarding the linker flag; the pinned `ld` has no
  `--no-fix-cortex-a53-843419`, so a direct `ld` invocation omits the
  positive flag), or emission avoids the qualifying sequences. Case: a
  qualifying sequence placed at a page edge, and its neighbour away
  from it.

**S5a: events and the open semantics** (`Event.lean`, `Open.lean`)
- **What the machine events carry.** The argument and return states, and
  what a return event must carry for the relation to find the pending
  call's descriptor (for example, the indirect-result buffer below).
  Cases:
  - a foreign return after a nested callback, with `x8` clobbered, where
    two pending calls have different result buffers. S5a's own test
    constructs the pending descriptors directly, before the classifier
    and aggregate results exist; F2 runs the C/GCC interop case.
- **Traps.** `__builtin_trap()` is in the integer slice and lowers to a
  trap terminator. Cases: an intended AArch64 trap after an observable
  prefix, against a control with an unexpected invalid word at the
  same marked trap PC, which must be an unexpected fault, not the
  source trap (if the trap encoding shares Kraken's `invalidOpcode`
  outcome with that word, the distinction is asserted at image
  validation), and a second control with
  the selected trap word at a PC not marked as a source trap, which must
  also be an unexpected fault or an image rejection.
- **Variadic calls.** On Linux there is no `%al`, and for the
  hard-float scalars and ordinary composites this plan covers (after
  C17's default argument promotions) a variadic call passes its named
  and unnamed arguments by the same rules. AAPCS64's stage C.7
  scalable-register path applies only to named Pure Scalable Types,
  which no phase admits.
- **Data accesses.** Kraken models `ldp`/`stp` as two accesses in a
  fixed order, lower address first (a model limitation, #803). Volatile accesses must be emitted one by one, at their
  own width, under the implementation's volatile policy (C17 5.1.2.3p6,
  6.7.3p8). The test is a trace of address, direction, width and order
  for adjacent volatile bytes, a model-level fixture while the intake
  excludes the source case, since one 8-byte read of a volatile byte
  still gives the right value and event count. Pairs stay available for private frame traffic. Under
  FEAT_LSE2 conditions an aligned pair may be single-copy atomic, which
  differs from Kraken's two ordered accesses. A private frame pair at
  the guard's boundary must be preceded by a single-access probe, or
  both halves shown accessible before it runs; S5a and B4 test that.

## 4. The ABI relation (`Abi.lean`: S5b, then F1–F3)

The x86-64 relation is `Abi.EvMatch` over `Abi.AbiMatch : C.Event →
X64Event → Prop` (ABI-MATCH.md). The AArch64 relation has the same
shape. Its rules are S5b's to design for integer scalars, then F1's,
F2's and F3's as the intake admits more. The cases below come from
AAPCS64's parameter-passing stages and from the reviews of this plan.

**S5b: integer scalars** (the phase-B domain: integer and pointer
arguments and results, outgoing calls with stack arguments, compiled
definitions with up to 22 fixed parameters (`Bounds.maxParams = 22`
since #776, so incoming stack parameters), and calls of foreign variadic
functions; a foreign callee's fixed parameters stay at most 6 at the
link boundary, the arity gate, a separate restriction). It needs the shared AArch64 classifier
(section 3.1, asm milestone 17, at the pin since the refresh of
2026-12-25). PLAN.md allows only two stand-ins for another repository's
deliverable, so S5b uses it rather than defining a local one. Its cases:
- **Types.** Argument and result types come from the C side: at a call
  out, the effective call-site types (`Slice.callType`), which for a
  variadic callee such as `void sink(int tag, ...)` include the unnamed
  arguments after the default promotions (C17 6.5.2.2p7), the ninth at
  the entry `sp`; at a call in, the interface.
- **Unspecified bits.** AAPCS64 leaves the bits of a register or slot
  beyond a narrow argument or result unspecified. For an argument the
  caller poisons them and the callee must ignore them; for a result the
  callee poisons them and the caller must ignore them. The tests cover
  both, as the asm library's do. `_Bool` keeps its canonical low byte
  (C17 6.3.1.2p1; AAPCS64, *Arm C and C++ Language Mappings*), and a
  malformed low byte (`0x02`) from a foreign assembly callee's `_Bool`
  return, with a model-level incoming-argument counterpart, catches a
  receiver that masks to bit zero before validating; `Slice.checkFunction` refuses a compiled definition
  with a `_Bool` parameter, so the incoming `_Bool` argument case is a
  model or assembly fixture while that refusal applies, and the
  C-level controls cover the admitted arguments and results.
- **Bank exhaustion.** After eight integer arguments the rest go on the
  stack, from the entry `sp`. No return address is on the stack.
- **The stack window.** Two obligations, tested separately. At a call
  out, the argument window authorises the callee to write its incoming
  argument area and nothing beyond it; writes the program authorises
  otherwise (through a passed pointer to a caller's local, a
  by-reference copy or an indirect-result buffer, section 4's F2) are
  separate (C17 6.5.3.2p4, 6.5.16.1p2). At a call in, the stack
  arguments are read from a window bounded by the caller's reserved
  area. Cases:
  - call out: a foreign callee that overwrites its last stack-argument
    slot and then calls back (section 6's 22-argument test), with an
    adjacent canary that no pointer is passed to, protected; and a
    control where the callee writes through a passed `&x` for a local
    `int x`, which the caller reads after the return;
  - call in: a compiled definition may take up to 22 fixed parameters,
    the ninth and later from the entry `sp`; a model-level fixture
    decodes one slot ending at the bound (readable) and one extending
    past it (refused), where S5b states which bytes it checks (x86-64's
    `unread` checks the value bytes): if the geometry admits it, a
    narrow argument whose payload bytes are readable and whose padding
    is not tells that rule from an eight-byte read, and the compiled call-in is ported from x86-64's
    (`tests/intake/accept-env/stack-params.c`): GCC calls compiled
    definitions with nine and with 22 parameters, the ninth and the
    twenty-second values each independently observable in the result,
    and a 23-parameter source is refused;
  - malformed incoming arguments, which keep x86-64's `unread`/`envBad`
    path: an environment response with an unreadable argument
    (`envBad`); and a read that reports the wrong value of a live
    shared byte, whose verdict is the C step's, not the relation's
    (`AbiMatch` compares the operation lists and the arguments, so both
    event lists can report the same wrong value and match;
    `C.EnvViolation` checks the operations in order, ABI-MATCH.md), in
    both orders: the wrong read before any violating operation makes
    the response impossible, and an operation that is the violation
    (`EnvBadOps`) before the same read takes `envBad`.

**F1: scalar FP.** Floating arguments in `v0`–`v7` (then on the
stack: a classifier fixture checks eight FP registers, then the first
stack slot, with a following integer argument still in the general
bank, and since `Bounds.maxParams` is 22, an F1 execution test has GCC
call a compiled definition with nine named `double` parameters and a
following `int`, the ninth `double` on the stack and the `int` in
`x0`, with no variadic call involved), and a scalar result in the matching view of `v0` (`s0` for a
`float`, `d0` for a `double`), whatever register the value came from;
multi-register results are F2's. `d8`–`d15` preserved. The tests check the low 64 bits of `v8`–`v15`
independently of the upper halves, across foreign calls and callbacks:
both halves are seeded, a foreign callee that clobbers only the upper
half must pass, and one that clobbers the lower half is the violation
control; the same holds when a foreign FP caller calls a phase-B
integer function.

**F2: aggregates, HFAs, indirect results and complex values.** Cases:
- **A storage-only `long double` member at the boundary.** `struct S {
  long double x; }` can be passed or returned without evaluating `x`
  (C17 6.5.2.2p4 for the argument, 6.8.6.4p3 for the return). AAPCS64 classifies it as an HFA of one binary128
  member, so a generic 16-byte composite path through `x0`/`x1` is
  wrong. Section 2.4's storage and layout control stays, and a
  separate F2 fixture asserts the HFA passing or, under Q5(a), a named
  boundary refusal.
- **HFA classification after layout.** A homogeneous aggregate is
  decided on the laid-out type. `struct __attribute__((aligned(16))) {
  float a, b; }` is 16 bytes with padding, so it is not an HFA, while its
  unpadded neighbour is. A 32-byte four-`double` HFA is passed in
  `v0`–`v3`, not by reference. `float _Complex` and `double _Complex`
  are HFAs of two members (PLAN.md, milestone 13). The first non-HFA
  size that needs a copy: `struct { unsigned char b[17]; }` is replaced
  by one pointer (stage B.4), while its 16-byte neighbour takes two GP
  registers.
- **Register pairs.** Naturally 16-aligned arguments in the general
  bank start at an even register; the rule applies to the argument after
  marshalling. A naturally 16-aligned 32-byte non-HFA after a `long` is
  passed as a pointer to a copy, which can go in `x1`; its 16-byte
  neighbour, passed directly, starts at `x2`. A 16-byte composite aligned to 16 as a
  whole can start at `x1` after a `long`, while the same alignment on a
  member forces `x2`. A naturally 16-aligned HFA is eligible for the FP/SIMD
  bank. On the stack, the start address is aligned independently of the
  slot's rounded size.
- **Spills.** An argument that does not fit in the remaining registers
  of its bank goes entirely on the stack and closes that bank. After
  seven `long`s, a 16-byte composite and then a `long` both go on the
  stack. After seven `double`s, a two-member HFA and then a `double` do,
  and the case is repeated with the naturally 16-aligned HFA
  `struct { _Alignas(16) double a; double b; }`, which goes in FP/SIMD
  registers when two are free and entirely on the stack after seven
  `double`s. The pinned GCC passes it in two FP registers, as an HFA,
  while AAPCS64's *Homogeneous Aggregates* says a homogeneous
  aggregate's alignment is its base type's; F2 records the observed
  GCC verdict and states how it reads that sentence (as a statement of
  the alignment, not an eligibility condition) together with stages
  C.2–C.4 for this C17 6.7.5 alignment adjustment. These need nine fixed parameters, within the intake's
  `Bounds.maxParams = 22`, as does the seven-`long` case: they are
  classifier fixtures, and their execution tests (compiled definitions
  called by GCC) come with F2's admission of composites at the
  boundary. The overaligned HFA also waits for the intake
  to admit a member alignment above its type's (`memberOk` requires
  them equal today). A classifier case spills one GP argument, then an
  aligned HFA, then another GP argument, and checks their offsets from
  the one shared stack cursor (NSAA, stages A and C).
- **By-reference copies.** A non-HFA composite of more than 16 bytes is
  passed as a pointer to a caller-made copy. A readable copy is not
  enough for pass-by-value (C17 6.5.2.2p4, 6.9.1p9–10). The copy must be
  separate from the caller's object and writable by the callee, with its
  initial bytes, its lifetime and the ownership of callee writes stated,
  in both directions. The tests compare member values and callee-write
  isolation, not padding (C17 6.2.6.1p6, p8), and use explicitly
  initialised bytes where an operation owes a byte-for-byte copy. A
  call `f(s, s)` with a non-HFA larger than 16 bytes, where `f` changes
  its first parameter and reads the same member of its second, checks
  that the two copies are separate (the second keeps its value). The
  pinned GCC at `-O2` drops the store and loads only through `x1`, so
  the callee is an assembly probe or a separately compiled helper whose
  store and later load are observable, and a control that aliases the
  two argument addresses must fail.
- **Indirect results.** `x8` is an additional argument, not one of
  `x0`–`x7`. Cases:
  - the callee changes `x8` before returning;
  - `s = foreign(&s)` for a large structure: using `&s` as the buffer
    exposes a partial result to `foreign`'s reads and to callbacks (C17
    6.5.16p3), so the caller uses a temporary unless a proof justifies
    reuse. The execution fixture observes it: a foreign assembly
    callee writes a result member through `x8`, then reads that member
    through its ordinary `&s` argument (or a callback does), asserting
    the old value during the call and the new value after the
    assignment (AAPCS64, *Result return*, lets the callee write the
    buffer during the call);
  - a foreign caller's buffer, checked for extent, alignment and
    writability.
- **Composite values in events.** `AbiVal.agg` carries only bytes, and
  the same bytes can be an HFA, a direct composite or an indirect one,
  so the classification witness comes from the C type.

**F3: AAPCS64 varargs.** Cases:
- **`va_list` is a 32-byte structure**, not x86-64's array of one.
  `vprintf(fmt, ap)` (C17 7.21.6.10) passes a copy by reference, which
  still points to the caller's save areas, and the caller's `ap` is then
  indeterminate: the caller must apply `va_end` before any further
  reference, and must start or copy a new list (`va_start`, `va_copy`)
  before another `va_arg` (7.16p3, 7.16.1.1p2). `advance(&ap)` passes the
  caller's own record, which the caller may use afterwards (7.16p3's
  footnote). A by-value helper that leaves the list untouched
  (`peek(ap); va_arg(ap, int)`) is a positive case against one that
  consumes an argument. A list made by `va_copy` is a third case: a
  helper that receives `ap`, does `va_copy(tmp, ap)`, fetches from
  `tmp` and ends `tmp` leaves the caller's next fetch from `ap`
  returning the first argument, since C17 7.16p3 ties the
  indeterminacy to the list the helper's `va_arg` used. The
  consuming case asserts the source verdict for the caller's
  indeterminate list (C17 7.16p3): on AArch64 the helper advances its
  own copy and the caller's bytes stay unchanged, so a native fetch
  from the caller's record could appear to work; `peek(ap)` and
  `advance(&ap)` stay the positive controls.
  Lifecycle controls, each asserting the repository's verdict
  (docs/C-SEMANTICS.md, *Model choices*, which defines cases C17
  leaves undefined): `va_start` twice on a live list and `va_copy`
  onto a live destination (undefined in C17 7.16.1.2p2, 7.16.1.4p3;
  defined here, the structure set again: a second `va_start` restarts
  the cursor, and `va_copy(dst, src)` gives `dst` the source's current
  cursor, so with unnamed `11, 22`, a source that has consumed `11` and
  a destination still at the start, the next `va_arg(dst, int)` is
  `22`),
  against `va_end` then reinitialisation and two live copies that
  advance independently. A helper that advances the caller's list
  through `&ap` while the caller ends it, a helper's `va_end(*p)` on
  the caller's list (undefined in C17 7.16.1p1; defined here, and the
  end takes effect, since `Mem.vaLive` is by the structure's location),
  and a helper-owned `va_copy` that the helper ends itself. An initialised, empty foreign
  list (a variadic call with no unnamed arguments) that a helper copies
  without fetching, ending its own copy with `va_end` while the foreign
  variadic function ends the source, is a positive control (C17
  7.16.1p1, 7.16.1.2p2), separate from the exhausted-`va_arg` negative (C17
  7.16.1.1p2).
- **Foreign-created lists.** GCC may `va_start` a list and pass `&ap` to
  our non-variadic function. Its areas are GCC's save areas or its
  outgoing stack. A fixture crosses from a register save area to stacked
  arguments. A second fixture uses the flattened form AAPCS64 permits a
  GP-only implementation: `__stack` points into the contiguous GP save
  area and the other cursor fields are zero. A third fixture is a GP-only
  list with zero FP save-area fields whose GP area stays separate from
  the stack area (`va_arg(ap, int)` defined), with a control where the
  selected bank's area is unavailable. An unnamed HFA read from the FP
  save area is reassembled from separate 16-byte register slots, with a
  neighbour that spills the whole HFA when one fewer FP register is
  free. A naturally 16-aligned 16-byte non-HFA read when one GP save
  slot remains spills past it (the alignment rule first), against the
  last placement that fits, with the next argument read to check the
  cursor. A `va_start` after named arguments that leave a hole in the
  GP bank (a `long` in `x0`, then a naturally 16-aligned 16-byte
  composite in `x2`–`x3`) starts the cursor at `x4`, the classifier's
  final NGRN, not at the count of occupied registers, with the first
  and the following unnamed values checked (AAPCS64 stages A and
  C.10–C.12, and the variable argument list appendix). A `va_start`
  after a named stack argument: GCC calls a compiled variadic
  definition with nine named integer parameters and two distinct
  unnamed integers, and both fetches are asserted, since `__stack`
  starts after the last named stack argument, not at the entry `sp`. A copied list record stored outside the variadic frame but
  pointing into it outlives that frame, with two verdicts, for a
  global `saved`: `va_copy(saved, ap); return;` without the `va_end`
  returns normally (C17 7.16.1p1 and 7.16.1.3p2 make it undefined, and
  the repository defines it, docs/C-SEMANTICS.md); and a later fetch
  through the surviving record, whose variadic activation has ended,
  is refused even if the stale bytes remain mapped (C17 6.2.4p2,
  7.16.1.1p2). An
  unnamed 24-byte non-HFA is passed as a pointer to a copy (stage B.4,
  which the `va_arg` appendix's pseudocode leaves out), so it consumes
  one GP slot: a GCC interop case fetches it and a following scalar,
  with the pointer in a GP register and on the stack.
- **Incoming variadic calls.** `C.CallInTarget` requires `variadic =
  false`, and the interface carries only the named signature. GCC calling
  our `int f(int tag, ...)` with a trailing `double` therefore needs a
  source call-in transition and a boundary representation of the
  unnamed arguments.
- **The C checks.** `va_start`'s restrictions on its last named
  parameter (7.16.1.4p4) are not checks here: the repository defines a
  `parmN` that is not the rightmost named parameter, or is `register`,
  an array, a function or of a type that promotes (`short`), as GCC
  does, and `va_start` does not depend on `parmN`, which the frontend
  drops (docs/C-SEMANTICS.md, *Model choices*). F3 keeps those
  verdicts, with AArch64 fixtures that these cases run as their
  rightmost-`int` neighbours do (`void f(int first, int last, ...)` with
  `va_start(ap, first)` against `va_start(ap, last)`, and a `short tag`
  against `int tag`); making them rejections would be a source-policy
  change, outside milestone 13. The checks are the default argument
  promotions (C17 6.5.2.2p7), and `va_arg`'s type match with its exceptions (7.16.1.1p2:
  signed and unsigned versions of a type for values representable in
  both types (a `UINT_MAX` read as `int` is the negative, and an
  `unsigned int` `INT_MAX` read as `int` the positive, so a rule that
  checks only the supplied type is caught),
  character pointers and `void *`). Two fetches in one expression keep
  the repository's choice (docs/C-SEMANTICS.md: cursor updates are
  outside the expression footprint, so they are not an unsequenced
  write): `va_arg(ap, int) - va_arg(ap, int)` with unnamed arguments
  `11, 22` has the outcomes `-11` and `11` in the repository's model,
  which is more defined than C17 there (docs/C-SEMANTICS.md, c17-48:
  under 7.16.1.1p2 and 6.5p2 an implementation's unsequenced cursor
  updates may make it undefined), and the compiled result must be one
  of them. The machine payload has no C type
  tag, so the steps are: access and validate the list record (for a
  helper's `va_arg(*p, int)` with `p == 0`, the null/live pair is the
  rejection control; the pin elaborates the operand `*p` as `&*p`,
  which gives no separate dereference failure (C17 6.5.3.2p3), and
  both failures can project to the same verdict, so the order is
  checked by asserting the record-resolution rule, or an access trace
  showing that the cursor metadata was never reached); identify
  the next argument from the record's current offsets (which a callee
  given `&ap`, or a callback, may have moved) and a witness of the
  original argument order for a tracked list; check its promoted type
  and slot against the source or contract information for that
  argument; fetch and decode the payload; then make the value-dependent
  check of 7.16.1.1p2's signed/unsigned exception (`VaArgOK` takes the
  value), and the saved array-bound check (`VaShape`, ABI-MATCH.md):
  `&row` for `int row[3]` passed through `...` and read through a
  pointer-to-VLA typedef whose evaluated bound is 2 is refused (C17
  6.7.6.2p6, 7.16.1.1p2), with a matching bound and an
  unspecified-bound pointer as positive neighbours, carried over from
  the existing regression (`C/SemTestsVarargs.lean`). Cases: a `char *` read as `void *` (permitted) against an
  incompatible pointer pairing; `1` and `-1` passed as `int` and read as `unsigned
  int`, through the same call site. For a list GCC created and passed
  as `&ap` to a non-variadic function of ours, the helper's signature
  carries only the pointer and the cursors cannot tell `(int, double)`
  from `(double, int)`; F3 must say how that list's metadata is
  supplied, or keep a foreign-area rule that admits the defined
  execution. A case where the two interact: a foreign helper calls
  back into a reader of ours that advances the live list through
  `&ap`, and the original caller then reads the following argument,
  checking its value and type (C17 7.16p3, 7.16.1.1p2). Cases: a `va_arg` past the last
  unnamed argument while the cursor's bytes are still readable, and one
  after `va_end`, both undefined (7.16.1.1p2), against a control that
  reads the last valid argument. The past-the-last negative uses a list
  with known argument metadata: if F3 keeps a foreign-area rule like
  x86-64's `VaEnvArea`, which can read a foreign slot without order or
  type metadata, an exhausted GCC-created list with a readable next
  slot is not a rejection fixture, and that rule's behaviour is
  asserted separately. The ended list object's
  representation has two separate boundaries (C17 7.16.1.3p2,
  6.2.6.1p4–5): a character read of its bytes, which the C model
  permits, and the case the intake refuses today (decision 72;
  docs/C-SEMANTICS.md, `tests/intake/reject/va-end-bytes.c`), which
  copies the representation and then uses a wider member read. F3
  carries both cases; a positive character-read control comes before
  that refusal is lifted, and so does a read of a live list: its initialised
  representation copied to `unsigned char[]` (C17 6.2.6.1p4, 7.24.2.1),
  with the destination bytes compared against the source's bytes from
  the same execution (or the transfer asserted in a semantic trace),
  since C17 leaves the representation to the implementation, after
  which the original is consumed and ended normally. x86-64 also
  restores such a byte copy into another `va_list` (an extension under
  C17 7.16.1.1p2, docs/C-SEMANTICS.md); F3 records its AArch64 policy,
  and if it carries the extension over, the bytes are restored into a
  second record and the two advance independently while their save
  areas are live
  (ABI-MATCH.md records this as a decision-72 case).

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
  selection needs no check. `sdiv` truncates toward zero and there is no
  remainder instruction, so `%` is `msub` after the division; B2's tests
  include `-7 / 3`, `-7 % 3`, `INT_MIN / -1`'s neighbours at the
  extrema that are defined, and the unsigned extrema, all with runtime
  operands, and semantic negatives asserting the source and `Mx`
  verdicts for `/ 0`, `% 0`, `INT_MIN / -1` and `INT_MIN % -1` (C17
  6.5.5p5–6), which the hardware would answer with ordinary values.
- **Every accepted IR instruction has a proved lowering in B2 and B4**
  that uses only Kraken instructions the encoder accepts. It does not
  wait for the asm library's building blocks. A memory copy
  (`__builtin_memcpy` of a constant size, which the intake admits) is
  lowered to integer loads and stores of at most 8 bytes, in a loop for
  large sizes, and proved here. A select uses the `csel` instruction
  directly. Using asm milestone 19's verified blocks (at the pin since
  the refresh of 2026-12-25) is an optimisation, under a premise the
  loader assumption states: their contracts run in Kraken, which models
  no data-alignment fault, so a wide access at an unaligned address
  needs the admitted memory profile to allow it (normal memory), or the
  block's access width chosen from both endpoints' alignment. The copy's tests cover a 9-byte copy whose two
  endpoints are both unaligned with different nonzero residues (source
  7 and destination 1 mod 8, so a lowering that aligns the destination
  and assumes the source aligned is caught; C17 7.24.2.1 gives no
  shared-alignment precondition), in a fixture that establishes and checks
  both address residues mod 8, with the source end against a guard page
  and destination canaries, so an extra word read or written is caught,
  and a read trace over the whole source interval, so that a first
  load aligned down to read before the source is caught too (a guard
  page before the source cannot catch it: a source just after the
  guard is 8-aligned, and an unaligned one rounds down inside its own
  readable page), and whose lowering is either valid under the
  alignment controls S3 admits (an 8-byte `ldr` at an odd address
  faults if alignment checking is enabled; C17 7.24.2.1 gives `memcpy`
  no alignment precondition) or rests on an S3 premise on Normal memory
  and the alignment control; the existing 4,096-byte case
  (`tests/intake/accept/memcpy.c`), whose byte comparison passes with
  a fully unrolled copy too (what the x86-64 lowering emits today), so
  a selection-level assertion checks that it takes the loop lowering,
  with a small-copy control, and a
  large copy whose size is not a multiple of 8, with the same
  different residues and both source
  endpoints protected or traced, for the loop's tail; a semantic negative for an overlapping
  copy (`__builtin_memcpy(a + 1, a, 8)`, C17 7.24.2.1p2); a
  zero-length copy whose operands have side effects, with valid
  pointers including a one-past pointer, where the C fixture checks the
  side effects and guard-page addresses for both the source and the
  destination (or an execution trace of reads and writes) check that
  no byte is accessed; semantic controls for a null operand in each
  position and for the existing shared-pointer commitment case
  (docs/C-SEMANTICS.md), judged by the semantic verdict, since a zero
  count still needs valid arguments (C17 7.1.4p1, 7.24.1p2); and a copy
  of a pointer object, whose bytes must keep their pointer
  representation and provenance: an unexposed `int *` copied into a
  second pointer object with `__builtin_memcpy` and dereferenced, with
  the semantic verdict that the decoded pointer designates the original
  live object (the repository's byte-copy rule; C17 6.2.6.1p4,
  7.24.2.1).
- **Allocation and destruction** use R5's generic passes (Q2a); **placement**, AArch64's own, maps the colours allocation
  assigned to physical registers and spill slots.
  Placement uses the callee-saved `x19`–`x28` and spill
  slots. It never uses `x18`, and never keeps a value in `x16` or `x17`
  across a branch that may leave the unit. Scratch registers for
  sequences come from `x9`–`x15`.
- **Frames and stack probes** are B4's obligations, met with the asm
  library's AAPCS64 frame (`FrameDesc`, asm milestone 17). The
  obligations below hold for every invocation, whatever the hardening
  flags: an ordinary multi-step frame can exhaust the stack too, and
  the refinement and no-stuck statements need its guard fault
  witnessed, with a no-flag exhaustion control. x86-64's stack-clash
  criterion (`VerifiedCC/Target/StackProbed.lean`, milestone 11, #792)
  is a syntactic rule over x86-64 directives (`sub rsp, k` followed by
  `cmp [rsp], imm`) for `-fstack-clash-protection`'s additional checked
  guarantee; if AArch64 admits that flag, B4 adds its own criterion
  over AArch64 frames. The obligations:
  - the frame record (`x29`, `x30`) is saved and `x29` set, with an
    encoding the asm library's encoder accepts for every frame size,
    and a control independent of CFI (an emitter could swap the saved
    words and describe them correctly in CFI): at an observation point
    where the frame is established, the two words through `x29` are the
    caller's `x29` and the return address, or the chain is walked
    without CFI;
  - `sp` is 16-byte aligned at every instruction that accesses memory
    through it (the architecture's SP alignment check), and, separately,
    at every public interface, including each call to a foreign
    function (AAPCS64's public interface rule); the second is tested by
    a mutant that misaligns `sp` after the last SP-relative access and
    before a foreign call, with the verdict asserted at the foreign
    entry;
  - AAPCS64's universal stack constraints: the extent
    `T.limit ≤ T.SP ≤ T.base`, so a body that raises `sp` above
    `T.base` with no memory access and restores it before the next
    public call takes the violation path. The exhaustion witness is
    not intercepted by it. The frame rule below decrements and then
    probes at the new `sp` (a probe of the prospective address before
    the decrement would touch the mapped inactive stack on a
    successful allocation, which the next item forbids). Entering
    with `sp = T.limit` and a nonempty frame, the decrement takes `sp`
    below `T.limit` and the next instruction's probe faults on the
    guard; the fixture asserts the trace, the fault address and the
    `sp` transition, with an in-bounds step as the successful
    neighbour, and the extent rule states this terminal probe
    transition and its precedence (the
    guard fault after the call-in event is the positive case, and an
    unrelated out-of-extent adjustment the violation). AAPCS64's
    constraint holds at all times, so B4 states that the exhaustion
    sequence ends in a terminal exception of the compiler's exhaustion
    model, outside the ABI guarantee from the decrement through the
    fault (an unrelated out-of-extent adjustment keeps the violation
    verdict); no access to the inactive
    stack interval `[T.limit, T.SP)` through any base register (an
    address in `x9` in that interval is mapped and escapes the SP
    alignment check, but is on the inactive stack). The positive
    neighbour reads a global below the stack mapping through `x9`,
    which the rule allows, and the guard-fault fixture asserts its own
    verdict separately;
  - the callee-saved registers the placement uses are saved and
    restored, with CFI at each transition;
  - the stack grows in steps of at most the guard size, and each step,
    including the first and a last partial step, is followed by an
    access at the new `sp`, so every exhaustion is witnessed by an
    access in the guard. This is x86-64's rule (`Frame.grow`;
    docs/TRUST.md, *The finite stack*), with the guard size an S3
    question (section 3.2). It holds for small frames too.

  Tests cover a small frame just above the stack's floor and a
  multi-step frame with a trailing remainder.
- **Output.** The emitted unit is an `AArch64Asm` checked program,
  printed and assembled by `as`; direct ELF output is asm milestone 22.
  The printer is trusted, as on x86-64. The linked-image check (below)
  checks what `as` and `ld` produced.
- **Linking.** The checked link profiles, the relocation kinds and the
  placement premises are S4's questions (section 3.2). Phase B builds
  what S4 settles; the small code model (`adrp` with a `:lo12:` offset
  for data, `bl` for calls) is what the asm library's milestone 16
  provides.
- **The linked-image check.**
  - The ELF reader gets `EM_AARCH64` (183), the dynamic relocations of
    section 3.2, and AArch64's page geometry.
  - The linked-image model decodes our pieces with `AArch64Asm.Decode`
    and compares them with the directives, as `Target/ImageCheck.lean`
    does with the x86-64 decoder.
  - As on x86-64, it also compares them with an independent
    disassembler: the AArch64 `objdump`, with its aliases normalised and
    the `$x`/`$d` mapping symbols (AAELF64, *Mapping symbols*) telling
    code from data. A mixed text section with its mapping symbols is
    tested against the same layout with them removed, whose verdict
    S4 and B5a specify (and where the check runs, if stripping is
    supported). The mixed section's data includes a word that does not
    decode in the admitted instruction set, asserted to stay data (or
    the classified intervals are asserted directly), since a `.word`
    that encodes a valid instruction leaves every comparison intact; so
    a checker that treats the whole section as code is caught. That way an encoder and a decoder that agree on the
    same wrong field are still caught (PLAN.md, *Testing*, item 6). A
    test exercises that verdict directly: a case that passes the
    decoder-and-directive comparison and fails only because the
    independent description disagrees, with an agreeing neighbour.
  - It decides the placement premises S4 states.
  - Two obligations, owned separately. B4 owes the acceptance of the
    emitted program by the asm library's complete checker API (success
    of `AArch64Asm.check`, with its returned `CheckedProgram`; an empty
    `checkErrorsWith` array for one set of flags is not enough): it consumes the
    upstream declarative specification (section 3.1) if it has landed,
    or proves acceptance for its own output directly. The checker's
    size limits (an executable section above 127 MiB, any section
    reaching `2 ^ 64` bytes) are not implied by the source's `Bounds`,
    which caps neither the total code nor the sum of the globals: a
    large accepted unit in one `.text`, or eight tentative `2 ^ 61`-byte
    arrays in one `.bss`, fails before any link. B4 settles this, by a
    layout strategy that never reaches the limits or by a source limit;
    a placement premise cannot discharge it. Separately, B4's frame
    proof owns the emitted frame's arithmetic and probing bound, which
    the checker does not compute: individually encodable stack
    adjustments can pass `AArch64Asm.check` while the frame's total
    wraps and skips probes. The asm pin's `Feasibility/Frame.lean`
    states such a bound for one frame shape (`N + 32 + e < 2 ^ 64`, with
    four saved registers and `e` of callee space); B4 states its own for
    the actual layout, tested on the arithmetic or a bounded prefix. The policy is chosen before
    S2 lands, so that any cap is an S2 intake rule with a row in
    section 2.4's matrix, a boundary fixture and a totality premise.
    The boundary is exercised after layout: a `.text` whose unrelaxed
    instructions total exactly 127 MiB can grow when a conditional
    branch expands, so both sides of the cap are tested after
    relaxation and alignment through `AArch64Asm.check`, with a
    size-model fixture rather than a large build. B5a owes the
    soundness of an accepted ELF verdict against the trusted link model,
    and the acceptance of the eligible, correctly produced images; an
    accepted assembler program says nothing about a wrong PLT slot, bad
    permissions or a wrong data relocation in the linked image.
  - Which of S4's admitted paths for a shared library's data B4 emits
    (a GOT access, or a direct access with a checked `COPY` binding),
    with `extern int counter; return counter;` as the case.
- **Driver.** `--target=aarch64-linux`, with `x86_64-linux` the default.
  - The target selects the frontend's `Target`, the back end, the
    toolchain (section 6), the `-march` flag (`-march=armv8-a`) and the
    image check's ELF machine.
  - The unflagged invocation (`lean-cc --target=aarch64-linux hello.c`)
    selects a supported code model whatever the toolchain's PIE default
    is, and is tested on both toolchain descriptions without the fixed
    flags of section 6.
  - The target-sensitive flags and queries: `classifyM`
    (`Driver/Flags.lean`) accepts x86-64 `-m` switches such as `-msse2`
    and refuses `-march=armv8-a`; `hostQueryArgs` adds `-m64` to
    forwarded queries such as `-print-file-name=crt1.o`; the CRT lookup
    has a second `-m64`. The pinned AArch64 GCC 15.2.1 does not fail on
    it: `-m64 -print-file-name=crt1.o` prints an unrecognised-option
    error on standard error, the right absolute path on standard output,
    and exits 0, so `hostOutput` returns the path and forwards the
    error, and the CRT lookup, which reads standard error only on a
    nonzero exit, accepts the path silently. Each becomes target-aware,
    with tests of a matching architecture flag, a mismatched one and a
    forwarded query, where the query control asserts a clean standard
    error or captures the forwarded arguments, and the CRT lookup's
    arguments are asserted when its profile is enabled (it drops
    standard error on success, so a path-only test cannot see `-m64`). The plain-`char` switches
    too: `classifyF` accepts `-fsigned-char` as a no-op and refuses
    `-funsigned-char`, which is x86-64's verdict; on AArch64 both
    spellings and their negations get the target's verdict, tested with
    `((char)-1 < 0)`.
  - `-dumpmachine` and the `Target:` line of `-v`, both of which print
    `x86_64-pc-linux-gnu` today (`Driver/Build.lean`), and the
    `--version` banner (`Driver/Main.lean`), report the selected target
    and toolchain, with a test of each query.
  - The target is recorded in the object's note. Replay chooses the
    target before it selects any tool, in this order: an explicit
    `--target`; the records discoverable in the direct inputs, by a
    target-independent discovery pass (today `memberNotes` filters an
    archive's members by `elfForTarget` before reading their notes,
    which would hide an AArch64 record); the default. Records in an
    archive found through `-l` on a target-specific search path, and
    inputs with no note (compiled by GCC), cannot decide it. Once the
    linker has run, the records and ELF headers of the inputs it
    actually took are checked against the chosen target. The library
    scan also fixes x86-64's linker emulation (`ldDefaultDirs` queries
    `-m elf_x86_64`) and BFD format (`scriptFormatsCompat` refuses
    `OUTPUT_FORMAT(elf64-littleaarch64)`, which the pinned sysroot's
    `libc.so` script uses); both become the target's. Cases: a
    no-`--target` replay of a directly named archive (`main.o
    libcompiled.a`, with `main.o` an unnoted GCC object that calls a
    symbol of a recorded member, asserting that member was selected
    and replayed), a `-l` replay through the default search
    directories, an `OUTPUT_FORMAT` linker script, and an
    explicit-target mismatch, which asserts the driver's own
    target-mismatch diagnostic before the linker runs (the linker could
    fail first), and a direct test of the replay record check if it has
    a separate verdict. The `-l` case gets its target explicitly
    or from a direct recorded input, since `-l` cannot select it. A
    direct archive with both an x86-64 and an AArch64 record is
    ambiguous for inference and refused when no `--target` is given,
    with a fixture, so that archive order never decides the toolchain;
    with an explicit `--target=aarch64-linux`, the same archive is
    accepted if the link takes only AArch64 members (the post-link
    check of selected members applies), tested both ways. A note from before
    the change (no target) or for another target is refused, with a
    test for each. `UnitRecord.elfForTarget` accepts machine 62 only
    today, and becomes a function of the target. A test replays an
    AArch64 object in an invocation without the original command line.
  - The target is threaded through every place that fixes
    `x86_64_linux` today: `CLinkCheck.problem` and its `Linked`,
    `CUnit`'s interface and prototypes, and `FrozenIntake`'s target
    check. B5b decides whether the frozen-AST, image-certificate and
    ordinary AST-record (`--check-ast-record=REC OBJ`,
    `Driver/AstRecord.lean`, which uses the x86-64 ELF predicate and
    `checkWellTyped` at `x86_64_linux` today) modes support AArch64 in
    this milestone, and tests each one's selected-target check or its
    unsupported-target diagnostic.
    Equal scalar sizes do not give equal object alignment: the
    pinned x86-64 frontend gives a plain `int g[6]` a 16-byte effective
    global alignment and the AArch64 frontend gives it 4. So a two-unit
    link with `_Alignas(4) int g[6];` in one unit and `extern int g[6];`
    in the other (docs/C-SEMANTICS.md records the case) has different
    link verdicts on the two targets, and is the test that `CLinkCheck`
    uses the recorded target end to end, from the frontend through
    replay (C17 6.7.5p8 governs the alignment specifiers). The
    alignment subcheck alone cannot show the check's target: the
    frontend writes the effective alignments into the AST and it reads
    `d'.2.align ∣ d.2.align`. The check does read the target already,
    though: it first compares every `Program.target` with
    `L.target.name`, and uses `L.target` for object types and sizes. So
    B5b also has a fixed-AST control: the same correctly tagged AArch64
    ASTs under an x86-64 `Linked.target`, asserting the target-mismatch
    diagnostic, and the test asserts the `Linked.target` `CLinkCheck`
    builds. A two-unit
    `char` case (one unit defines `char c = '\xc8';`, the other returns
    `c < 0`) is a smoke test of the whole path, not of the link check.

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

  Q3 decides which run gates merges. No toolchain settles a
  disagreement: it is classified by the applicable contract (Q3(a)).
- **One toolchain description.** Every script reaches the AArch64 tools
  through one target-selected description: a wrapper directory whose
  `gcc`, `as`, `ld`, `objdump`, `gdb` and the other binary utilities
  the selected tests invoke (`ar`, `nm`, `readelf`, `objcopy`; the
  compile-only corpus uses `nm` and `readelf`) are the AArch64 tools,
  the pinned setup's full wrapper directory, with the preflight
  checking each tool the selected tests use (the
  asm library's setup script installs the full Arm GNU Toolchain, whose
  `aarch64-none-linux-gnu-gdb` it does not wrap; the description wraps
  that binary, and the preflight checks it), as the asm
  library's convention has it. The same scripts then run natively on an
  AArch64 host, where the tools have their native names, and with Arm's
  cross toolchain, whose triple is `aarch64-none-linux-gnu`. Setup
  checks that each tool targets AArch64 (`gcc -dumpmachine`, `as
  --version`, `ld -V`, `objdump -i`) before any test runs. Lean
  programs run natively.
- **Fixed build flags.** Both lanes build with the driver's own flags
  and `-std=gnu17`. Since the driver supports C99 and replay restores
  the recorded dialect, phase B also has a compile-and-replay control
  at `-std=gnu99` that checks `__STDC_VERSION__ == 199901L` (C17
  6.10.8.1p1 gives the C17 value) and an AArch64 target fact, whose
  source fails preprocessing if either macro is wrong, then replays
  without the original `-std` under checked delivery, asserting that
  the unit was replayed (so an omitted replay and a replay at the
  default dialect are told apart). The non-PIE tests pin `-fno-pie -no-pie` (the cross
  GCC and Ubuntu's native GCC differ in their PIE default) and assert
  that each linked output is `ET_EXEC`; phase X's PIE and shared-object
  tests assert `ET_DYN` and the applicable profile check instead,
  running the PIE as an executable and loading the DSO from a separate
  caller, so that a wrong link mode is caught. The reference interpreter runs at
  `aarch64_linux` for the AArch64 runs.
- **Generated ABI tests.** For each phase's admitted types, all four
  compiler pairings (both mixed and both same-compiler) and generated
  signatures, including narrow scalars, alongside the directed
  fixtures below (PLAN.md's ABI item).
- **The test area** *(pending Q3)*. A new `tests/run.sh` area,
  `aarch64`, holds the AArch64 counterparts of the target-dependent
  areas of section 2.3 that the phase reaches. The compile-only corpus
  check (`difftest.py`'s `object_problem`, for a file with no `main`)
  hard-codes ELF machine 62, so it becomes target-indexed, with an
  AArch64 compile-only positive and a wrong-machine negative.
  - The generated ABI tests (`tests/abi/gen_abi.py`, `tests/abi/abi.py`)
    give every pair stack arguments (at most 14 fixed parameters),
    which the slice passes since #776 (`Bounds.maxParams = 22`), and a
    compiler that refuses a pair fails the harness (the
    `bounds.params` exemption is gone; docs/TESTING.md). The four interop pairings keep the harness's external GCC links
    (a compiled caller of a GCC-defined nine-parameter function would
    hit the checked link's arity gate), and a further checked-delivery
    case has both units compiled by `lean-cc`, with the arity
    diagnostic asserted separately. The port keeps
    that fail-on-refusal behaviour and the stack-argument coverage: on
    AArch64 the designated stack cases have at least nine arguments,
    since eight integer arguments fit in registers (the forced ranges
    can select eight for `callee_0` and seven for its callback). The
    forced writable pointer (`gen_abi.py`, argument index 7, today in
    `x7` on AArch64) moves to a stack position for the selected target,
    with the callee's write through it observed, and the generator's two
    register-versus-stack site labels (`j < 6`, `a < 6`) take the same
    target boundary. The
    area ports `abi.py`'s assembly probe (`abi_asm.S`, x86-64 source
    the AArch64 assembler rejects) to a target-selected one, with a
    control that makes its callee-save check fail, and adds a phase
    profile for the types each phase admits, and asserts nonzero executed
    cases and check sites in every required pairing.
  - The area sets up its own `PATH`. The x86-64 prelude (assembling
    `start.s` and the like), which today runs before any area guard,
    runs only for the x86-64 areas (section 2.3's control).
  - The emulator, an argument vector (`${LXA_EXEC:-}` split into
    words), is applied only where an AArch64 program is executed. The
    Python harnesses (`abi.py`, `difftest.py`) take it as an argument,
    and so do the sanitizer probes (`harness.detect_sanitizers`'s clean
    and erroneous probes), with the candidates selected for the target,
    as are the corpus initialisation guard's compiler candidates
    (`difftest.py`), so discovery neither drops the AArch64 GCC
    configuration nor picks a host one.
  - Where the area is required (Q3's gate), missing tools fail the run.
    Elsewhere it reports a skip as a skip, never as a pass.
- **What is checked:**
  - **Differential tests** against the AArch64 GCC (with the AArch64
    interpreter hook required in the required lane: `difftest.py` takes
    it from `--interp` or `INTERP_UNDER_TEST`, and with neither it runs
    two-way without any interpreter, so the gate checks that the hook
    produced a verdict at `aarch64_linux`, with a plain-`char`
    discriminator), over the AArch64
    accepted set. GCC gets the repository's profile flags
    (docs/PROFILE.md), among them `-ffp-contract=off`, made
    target-specific for the reference, sanitizer and
    initialisation-guard builds: the x86-64 profile's signed plain
    `char` (`-fsigned-char`) would give `((char)-1 < 0)` x86-64's
    result (C17 6.2.5p15), so the plain-`char` discriminator checks
    GCC's observation as well as the interpreter's verdict. The verdict keeps
    the interpreter's distinction between a unique result and a
    permitted set: for example, a call whose operands' evaluation order
    is unspecified (C17 6.5.2.2p10) may give either allowed observation.
    Inconclusive runs are counted separately.
  - **Target-dependent composite layout.** `struct S { char c;
    unsigned int : 7; };` with `return sizeof(struct S);` passes the
    intake; the pinned AArch64 GCC gives 4 and x86-64's gives 2 (C17
    6.7.2.1p11 leaves the allocation unit's alignment unspecified, and
    the frontend pin records both policies). Phase B asserts the
    recorded layout and the compiled result on both targets, so a port
    with the right plain `char` but x86-64's composite layout is
    caught. `sizeof` only reads the size recorded in the AST, so a
    retained `struct S g` with its emitted size asserted (or a
    mixed-compiler array access that observes the element stride)
    checks the object placement path too.
  - **Acceptance comparison.** Over the corpus programs that elaborate
    on both targets, the AArch64 and x86-64 accepted sets are compared
    against a recorded list of intended differences (section 2.4's
    matrix), each target's intake on its own AST. Programs that fail to
    elaborate on one target are the target-dependent frontend
    exclusions of section 1, and programs on which a shared predicate
    gives different verdicts because their elaborated values differ
    are section 1's reviewed differences, checked by predicate and
    reason on each target; both are recorded separately and compared with a
    reviewed list of cases and reasons, so that a regression into an
    elaboration failure is caught; a tool-probe failure in the required
    lane is a test failure. A program the x86-64 intake
    accepts that the AArch64 intake refuses for an unlisted reason fails
    the test, so a regression cannot hide by leaving the differential
    corpus.
  - **ABI tests in both directions**: generated code calls GCC, and GCC
    calls generated code. Every argument and result is checked in each
    direction, including the bits of a narrow argument or result above
    its width, which AAPCS64 leaves unspecified (the supplying side
    poisons them and the receiving side must ignore them: the caller
    for an argument, the callee for a result; since ordinary C on both
    sides can extend its values consistently, the poison is injected
    in assembly, as the asm pin does (`docs/CALLS.md`), for register
    arguments, stack arguments and return registers, with two fills
    of identical payload bytes whose difference the receiver must
    ignore), with signatures the intake of the phase admits:
    - in phase B, functions of integer and pointer parameters with
      mixed widths and signedness, up to the intake's `Bounds.maxParams`
      (22); outgoing calls to foreign variadic functions with 8 and 9
      integer arguments (the ninth on the stack) and with 22; and the
      corresponding fixed-arity compiled-to-compiled calls with 8, 9
      and 22 arguments, including a recursive one with stack arguments
      (as x86-64's `tests/intake/accept/stack-params.c`). A foreign
      callee's fixed parameters stay at most 6, a restriction of the
      link boundary (the arity gate);
    - outgoing calls to a foreign variadic function;
    - in phase F, the asm library's acceptance signature (an HFA, a
      composite over 16 bytes passed by reference, an even-register-pair
      argument, a stack-spilled argument, the indirect result), each
      part once the intake admits it, a variadic definition called
      from GCC, a variadic call with an indirect result (a large
      structure result with named and unnamed arguments, in both
      mixed-compiler directions, checking the returned members and the
      consumed arguments, so that a wrong buffer address in `x8` at
      entry or a named argument shifted out of `x0` is caught, while a
      callee that saves the address, writes the result and then
      overwrites `x8` before returning is a positive control; PLAN.md's
      ABI item) once both are
      admitted, and, in F3, a generated call that passes an unnamed
      `float` (promoted to `double`) to a GCC variadic callee.

    The 22-argument call's 14 stack slots test the call-out
    obligation of section 4's stack window at its upper endpoint (the callee changes the last passed slot and calls
    back, while the adjacent caller storage stays protected, with a
    model-level attempted write to the first byte beyond the admitted
    interval and its verdict), and a
    23-argument call is refused while the cap applies.

    Fixed incoming stack arguments are in phase B (section 4's S5b):
    the GCC-to-compiled call-in at nine and 22 parameters, with the
    ninth and twenty-second values independently observable, and the
    23-parameter source refusal.
  - **The linked-image check** on every linked AArch64 output in S4's
    delivery scope (the others get S4's verdict, each with a test), with
    negative tests:
    - a word changed to an invalid encoding;
    - a valid word that retargets one of our `bl`s, which must be refused
      because of the resolved target mismatch;
    - a link that needs a veneer;
    - an `adrp` pair whose target crosses a 4 KiB page edge and one
      within a page are both positive cases; the negative encodes the
      wrong page or wrong low bits in the crossing case;
    - a scaled `:lo12:` offset that the scale does not divide: `ld`
      refuses this itself, so the checker is tested with controlled
      linked bytes and relocation metadata (or by a direct placement
      test) that assert its scale diagnostic, plus a reader-to-verdict
      fixture for `LDST64_ABS_LO12_NC` with an incompatible resolved
      address and an aligned neighbour, so the checker's wiring is
      tested and not only the arithmetic;
    - a PLT entry that loads the wrong GOT slot;
    - an `ABS64` pointer initialiser redirected to a different mapped
      object, with instructions and permissions valid, which must be
      refused for the resolved-data mismatch.
  - **c-testsuite**: the cases `tests/MANIFEST` pins, minus its
    recorded exclusions (such as `00141.c`'s uninitialised reads and
    the signed negative left shift), then selected by the AArch64
    intake; under QEMU in the cross lane, natively in the native lane.
    The quick harness skips c-testsuite when the corpus cache is empty
    (`tests/difftest/quick.sh`), so a required lane verifies or
    provisions the pinned corpus, asserts that eligible cases ran, and
    tests the empty-cache outcome.
  - **Refusals.** The refusal fixtures of section 2.4, each with its
    positive neighbour.
  - **Unwinding.** The port of the `unwind` area's fixture: the system
    unwinder walks emitted frames and must print the all-GCC build's
    backtrace. That fixture calls libgcc's `_Unwind_Backtrace`
    directly, so a second one calls the public `backtrace()` under
    `-g` (PLAN.md's debugging item). `backtrace()` can also return the
    probe's own frame and startup frames, which `_Unwind_Backtrace`'s
    callback drops, so the fixture resolves the addresses and asserts
    the exact contiguous tested sequence through `main`, with the
    surrounding frames handled explicitly. Its controls are behavioural: without the CFI the walk
    stops early, and a mutation that makes a CFI row the fixture reaches
    wrong makes it go wrong (if the back end uses
    `.cfi_remember_state`/`.cfi_restore_state`, the existing check that
    the call follows an epilogue in address order is kept). In addition,
    `gdb` (attached to QEMU's gdbstub in the cross lane) stops at chosen
    prologue, body and epilogue addresses, and the test fails unless
    each backtrace is the expected ordered list of frames. The missing-CFI
    control is observed by the system unwinder, since `gdb` can follow
    the `x29` chain without `.eh_frame`.
  - **Reproducibility**: the same object twice from the same input,
    compiled from two distinct working directories with the same
    absolute input, absolute include and forced-include paths and
    controlled include-path variables (`CPATH` and the like, since
    `recordOf` stores the working directory when a path is relative),
    with a relative-path control that checks the directory is still
    recorded. Identical sources in two checkout roots change the
    canonical path, the tag derived from it and the replay note, so the
    relocated-tree case is claimed only once B5b settles a path policy
    for them. Plus the reachable cases of PLAN.md's *Testing* item 8
    (sources using `__FILE__`, `__DATE__` and `__TIME__` under
    controlled inputs, archives, debug information), and two x86-64
    hosts with the same pinned cross toolchain, inputs and path policy
    comparing their AArch64 objects.
- **Lean-level tests.** Selection, `Mx` semantics and emission get
  `#guard` tests as the x86-64 back end has them. They run in the
  ordinary `lake build`, with no AArch64 tools.

## 7. The sequence of PRs

Each PR is one PR-brief unit with its own Codex rounds. "TRUSTED" marks
a change to `VerifiedCCSpec`. A change to `Correctness.lean`'s statement
text waits for Kim.

**Kim's answers.** This sequence assumes the recommended option of
each question in section 8. Each step that depends on one is marked
*(pending Qn)*, and section 8 says what changes under each other
option. Kim accepted all five recommendations on 2026-12-20 (ledger
163), so the marked steps stand as written.

**Phase R: refactors, x86-64 unchanged.** Each keeps every emitted
`.s`/`.o` byte-identical and every statement in
`scripts/main-statements.txt` unchanged. The `scripts/statement-deps.sh`
goldens stay unchanged, apart from moved modules.
- **R0. The pipeline names no back end** (added in the refresh of
  2026-12-25; PR #1629). The whole x86-64 specialisation of the pipeline
  (`compileUnit`, `compileBare`, `compileObj`, `x64_select`,
  `x64_emit`, `x64_ready`, and the check lemmas `hasDyn_of_funcExtra`,
  `checkUnit_of_shapeExtra` and `checkLinearised_ok`) moves out of
  `Compile/Pipeline.lean` into `Compile/X64.lean`, with the imports
  only it needs (`Backend.X64`, `Proof.Select.Ok`); the x86-64
  selection and allocation lemmas move out of `Proof/Iface/Lower.lean`
  into `Proof/Iface/Select.lean`, with the imports only they need
  (`Proof.Opt.Post`, `Proof.Destruct.Prepare`, `Proof.Select.Syms`;
  `VerifiedCCSpec.Target.X64.Open` was unused). Names are unchanged. A
  test checks that the import closure of the two shared modules has no
  module of a back end or target instance (`Compile/NeutralTests.lean`),
  since byte-identical output would not notice a stray import.
  `scripts/main-compiler.txt` and the statements are unchanged.
  Untrusted, apart from the import line of the driver module that calls
  `compileUnit`; small.
- **R1. The back end owns its selection premise.** `Backend` gains
  `ready : Cfg.Unit → Bool`, the decided premise its selection takes
  beyond `Cfg.Ok`. `Compile.checkLinearised` and `compileWith` read
  `B.ready` instead of naming `X64.Select.ShapeExtra.check`, and
  `Backend.x64.ready` is `ShapeExtra.check`. This moves only the
  selection premise. R3 threads the target and S2 makes the intake's
  checks per target; target-correct lowering also needs S1
  (`C.localAlign`), and the flat semantics R6 (the bridge's layout) and
  F1 (floating results).
  `Proof.Ssa.ssa_shapeExtra` stays x86-64's: an AArch64 `ready` needs
  its own preservation through SSA (B2) and through every pass of the
  admitted schedule, the counterpart of `Proof/Opt/X64.lean`'s
  `X64Keeps` (B6). `compileWithPasses` and `Backend.report` take the
  back end as they are. Byte identity cannot show that the check reads
  `B.ready`, since `x64.ready` is `ShapeExtra.check`, so R1's tests
  (`Compile/PipelineTests.lean`) take each `tests/intake/accept/*.c`
  fixture without a preprocessor directive (`checkPipeline` skips those, `hasDirective`) through
  two test back ends whose `ready` disagree on its lowered unit
  (`refuseAll`, `onlyFor`), and assert the verdicts of both
  `checkLinearised` and the compiler entry point `compileWith`. Untrusted, small (PR #760, merged).
- **R2. The lifting leaves `Target/X64/`.** `Target/X64/Lift.lean` moves
  to `VerifiedCCSpec/Target/Lift.lean`, with names unchanged. It imports
  only the target-neutral Kraken modules it uses (effect trees, machine
  states, `Mem`), not `Kraken.X64`. TRUSTED by location, with no change
  in content (PR #823, merged).
- **R3. The C-level target flows from the back end.** `Backend` gains
  `cTarget : LeanCFrontend.Target`, with `Backend.x64.cTarget =
  Target.x86_64_linux`. The shared pipeline lowers through
  `Compile.lowerFor B.cTarget`: the intake's decision (`sourceCheck`,
  its error unchanged), then an internal error if the unit's recorded
  target name (`Program.target`) is not `B.cTarget.name`, then
  `Lower.unit B.cTarget`. The intake (`sourceRejections`, `sourceCheck`,
  `Slice.checkAt`'s fixed `x86_64-linux`) and `checkLowered`'s typing
  facts do not take the target; that is S2. At x86-64 the name check is
  proved unreachable (`Proof.Lower.sourceCheck_target`, from
  `slice.target`; docs/COMPLETENESS.md, row 3b), and `lowerFor
  Target.x86_64_linux = lower` (`Proof.Lower.lowerFor_x86_64`). `lower`
  stays as the x86-64 specialisation that the lowering's proofs and the
  composition are stated about. Its test (`Compile/PipelineTests.lean`)
  sends every accepted x86-64 AST to a back end whose `cTarget` is
  AArch64 and checks the mismatch diagnostic, with x86-64 and the same
  AST as the positive control; an AArch64-named AST fails with
  `slice.target` at either back end. Two choices made in R3:
  - the target-parametric lowering is named `lowerFor`, not `lowerAt`,
    because `Proof.Lower.lowerAt` (the lowering at the floats flag) is
    already taken and both namespaces are opened together;
  - `lower` keeps its own body (`sourceCheck`, then `Lower.unit
    Target.x86_64_linux`) instead of being defined as `lowerFor
    Target.x86_64_linux`, so that proofs which unfold it (for example
    `lowerAt_true`, by `rfl`) are unchanged; `lowerFor_x86_64` is the
    bridge.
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
    R4a's last PR removes `Compile.lower`, R3's x86-64 specialisation,
    together with its bridge `Proof.Lower.lowerFor_x86_64`: the proofs
    and the composition are then stated about `lowerFor T` for
    `Supported T`, and `Compile/X64.lean` instantiates them at
    `x64.cTarget`.
  - **R4b**, after S2. Proofs that use the intake's acceptance are
    generalised with it.

  Each R4b PR checks that no generalised theorem is vacuous at
  `aarch64_linux`: for each target-sensitive theorem family, it audits
  the target-dependent premises directly (for example, that none still
  requires `T.isSigned .char = true`), and exhibits an AArch64 AST the
  AArch64 intake accepts that satisfies the complete premises and
  exercises the target difference (a plain `char` comparison). Some
  proofs use a fact on which the targets differ and need new proofs,
  not unfolding: the lowering's `sty` (`Proof/Lower/Expr.lean`) and
  `IntKinds.lean`, which depend on plain `char`'s signedness. This is
  the largest refactor, and phase B's theorems need it.
- **R5. Generic machine-level passes** (Q2 answered: Q2a). Liveness, the
  allocator, destruction and their proofs become generic over a machine
  language given by a structure. The structure provides:
  - blocks, terminators and edges;
  - the uses and defines of virtual registers, and renaming;
  - the move and edge-splitting operations destruction builds, with
    their laws;
  - a semantics with the rename lemma the allocator's proof uses.

  As built, the syntax is one structure (`Mach.Lang`, R5-i) and the
  semantics and its rename lemmas another (R5-iii). x86-64's `Mx` is
  the first instance. Two or three PRs were planned;
  the interface reviewed on 2026-12-26 splits R5 into five stacked
  PRs, each untrusted:
  - **R5-i.** The language (`Backend/Mach/Lang.lean`, `Mach.Lang`):
    registers, edges, instructions, terminators, blocks and functions,
    with what an instruction reads, writes and names, renaming, the
    coalescing hint and destruction's move, and their laws. The
    liveness of `Backend/Mach/Live.lean` is written over it; x86-64's
    `Mx.lang` (`Backend/X64/Mx/Lang.lean`) is the first instance, and
    `Mx/Live.lean`'s definitions are the generic ones at it, its
    theorems with their statements unchanged (`Mx.Visit` is now
    `Mach.Visit` itself). Its test (`Backend/Mach/LiveTests.lean`)
    computes live-in sets over a test-only second language, and
    `Backend/X64/Mx/LangTests.lean` checks `Mx`'s edge replacement,
    jumps and copies.
  - **R5-ii.** The colouring, `Respects`, destruction's algorithm and
    its sequentialisation lemma, over `Mach.Lang`. As built: the
    allocator (`Backend/Mach/Regalloc.lean`), of which x86-64's
    `Backend/X64/Regalloc.lean` is the instance at `Mx.lang`; the
    names other modules use keep their statements (`Respects` is
    restated over `Mx`'s syntax, `unit` is x86-64's own), and the
    helpers they are built from, such as `instrPairs` and
    `colour_sep`, are `Mach.Regalloc`'s only. Destruction
    (`Backend/Mach/Destruct.lean`) replaces the edge list of a
    terminator other than a jump in place (`Lang.setEdges`): an edge
    that needs moves goes to a split block of its own, and one whose
    copies are all coalesced keeps its target. Edge `j` of block `l`
    splits to label `base + w * l + j`, where `w` is the number of
    edges of the function's widest terminator, at least two, and
    `base` is above every label; edges left unsplit leave gaps. `Backend/X64/DestructLang.lean` proves x86-64's
    `Destruct.func` equal to it at `Mx.lang` (`func_lang`), so the
    output is unchanged. The sequentialisation lemma
    (`Proof/Mach/Seq.lean`) is over register files of any value type.
    Their tests (`Backend/Mach/{Regalloc,Destruct}Tests.lean`) run over
    the test-only language, with one- and three-way branches. Decided (2026-12-26): the facts that allocation
    and destruction keep `Mx.Ok` and emission's checks (x86-64's
    `Proof/Alloc/Keep.lean`, `Proof/Destruct/Keep.lean`) are stated
    over the semantics' well-formedness, so they move to R5-iv
    (allocation) and R5-v (destruction), with the shape lemmas those
    proofs use (`Proof/Destruct/Shape.lean`; some, such as the entry's,
    hold unconditionally).
  - **R5-iii.** The shared semantics (`Mach.Step`: activations, frames,
    calls and returns, the environment, edges and the dynamic stack),
    over the per-language pieces and their rename lemmas, and
    `Mx.lts_eq`, which equates `Mx.lts` with it at x86-64. A move
    (`body_mv`) steps the same way in every activation and stack, and
    the related outcomes of a call relate the frames pushed, the
    caller's continuation renamed. It adds the edge-replacement law
    (a branch of `setEdges t es` takes `es[j]` where `t` takes its
    edge `j`), which R5-v needs for a branch whose chosen edge goes to
    a split block.
  - **R5-iv.** The allocator's proof over the shared semantics, with
    x86-64's `Alloc.correct` from it.
  - **R5-v.** Destruction's proof likewise, with `Destruct.correct`
    and `prepare_correct`.

  `Mx.Step`, `Alloc.correct`, `Destruct.correct` and `prepare_correct`
  keep their statements throughout. B1 defines AArch64's semantics as
  the shared one.
- **R6. Bridge parameters.** A high stack top also reaches
  `MemInv.placed` (`Bridge/Rel.lean`), the parameter-binding lemmas
  (`Bridge/CallLemmas.lean`, which assume `B ≤ Mem.addrBound`) and
  `Bridge/StepWait.lean`, and the bridge's 16-byte exclusion below
  `stackLo` (not the machine guard, which is at least 4,096 bytes;
  R6 and S3 name the two quantities and state their relation) is also
  fixed in `FlatLayout.WF.stackLo` and `sym`, independently of the ownership
  predicates. R6 names each of these obligations and states how the
  layout's bound agrees with S1's C-memory bound. R6's own tests are
  flat-only: they bind a parameter and access a local above `2 ^ 47`
  under a larger layout profile, assert `FlatLayout.WF` of that high
  layout (the flat call step does not require it, so the access alone
  cannot show `WF.top` changed), and exercise `FlatLayout.Private`
  above `2 ^ 47` through an unlisted environment change (a `Scribble`
  that maps or changes a byte outside the stack, the symbols and the
  live allocations; a listed `.read` does not use the predicate), or
  assert the predicate directly, with the same address under the
  x86-64 profile as the negative control; and place a small referenced
  symbol above `2 ^ 47`, outside the stack and its exclusion interval,
  asserting `WF.sym` (or accessing it under a layout whose
  well-formedness is checked), with the same placement under the
  x86-64 profile as the negative control, since high stack and locals
  alone leave the symbol bound untested. The C-to-flat integration control,
  which also establishes `MemInv.placed`, comes after S1 and R6 (in
  B1). The return slot's removal is exercised by a flat slot directly
  against the frame base in the zero-return-slot profile, bound and
  accessed, and the checklist includes the old `+ 8` premises in
  `StepWait`, `StepSlot` and the slot and call lemmas
  (`Bridge/SlotLemmas.lean`). Every x86-64 fact of the memory bridge
  that section 2.2 lists (`FlatLayout.Private`'s bound, `FlatLayout.WF`'s
  use of `C.Mem.addrBound`, `FrameLayout.WF`'s return slot,
  `Cfg.EnvSP`'s `stackLo + 8`, and the ownership of the 16 bytes below
  `stackLo`) becomes a field of a flat-layout profile, with x86-64's
  values. The bridge's proofs are restated over the profile, and the
  callback-at-`stackLo` test of section 2.2 is added. The exclusion
  below `stackLo` gets its own fixture: a profile with a different
  exclusion, and addresses whose verdict changes with it, at the
  boundary on each side, so a residual literal `16` in `Owned`,
  `Private`, `OutStack` or the well-formedness checks is caught. Untrusted.

  *R6-i (landed in the PR that adds `Bridge.FlatProfile`).* The profile
  is `FlatProfile` (`Bridge/Layout.lean`): `privBound` (`Private`'s
  bound), `addrBound` (`WF.top`, `WF.sym`), `excl` (the exclusion below
  `stackLo`: `Owned`, `Private`, `OutStack`, `WF.stackLo`, `WF.sym`),
  `envSlot` (`Cfg.EnvSP` and `Mx.EnvSP`) and `retSlot` (the return slot
  in `Cfg.Func.headerSize`, so in `FrameLayout.WF`, which takes the
  profile). `FlatProfile.x86_64` has `2 ^ 47`, `C.Mem.addrBound`, 16, 8
  and 8, and is `FlatLayout.prof`'s default. Of the five profiled
  facts, the bridge's proofs use only `FlatProfile.WF` (the layout bound
  is strictly below `2 ^ 64`; the exclusion is not empty), which is a
  field of `FlatLayout.WF`, and the agreement premise below. They do not
  use the x86-64 values of these five. The bridge's other target rules
  stay in place: the variadic entry at `x86_64_linux` and System V's
  register save area (F3, since R7-ii), and the floating results
  (R7-i). The C bound and the layout bound agree by option
  (a). The profile carries its own `addrBound`. `MemInv.placed`, the
  VLA size domain and `Mx`'s dynamic-allocation domain keep
  `C.Mem.addrBound`, the C rule, which is S1's. Where the bridge
  places layout addresses as source blocks (startup, the parameter and
  slot allocations, the environment's call in), it takes the premise
  `FL.prof.addrBound ≤ C.Mem.addrBound`. That premise is a premise of
  `Bridge.Correct`, not part of `FlatLayout.WF`, so a high layout can
  be well formed. S1 makes the C bound per target, and the AArch64
  profile then states its agreement. Two x86-64 facts stay outside the
  profile. The first is `Flat.argWindow`, the 128-byte outgoing argument
  window: it is part of the call ABI, so it belongs to B1 (R7 since
  R7-ii no longer covers the call ABI). The
  second is the saved `%rbp`'s 8 bytes in `headerSize`: B1 decides
  AArch64's frame record (the `x29`/`x30` pair), which reshapes the
  header.

  *R6-ii (landed in the PR that adds `Bridge/ProfileTests.lean`).* The
  tests listed above, flat-only, in `Bridge/ProfileTests.lean`. They use
  two fixture profiles: a 48-bit one with no return slot and an
  `envSlot` of 0, and one with x86-64's values and a 64-byte exclusion.
  Each test has `FlatProfile.x86_64` as its negative control. The cases:
  - a parameter bound and loaded back from a slot at `[2 ^ 48 - 4,
    2 ^ 48)`, directly against the frame base, in a layout whose
    `FlatLayout.WF` is asserted;
  - `FlatLayout.Private` asserted at an address above `2 ^ 47`;
  - a referenced symbol above `2 ^ 47`, checked through `WF.sym`;
  - the verdicts of `Owned`, `Private`, `OutStack`, `WF.stackLo` and
    `WF.sym`, on each side of each profile's exclusion boundary;
  - the call in at `stackLo` and its neighbour.
- **R7. The named parameters' `va_list` cursors at the target, and
  floating results as parameters** (added in the refresh of
  2026-12-25; narrowed by R7-ii's ruling). Two parts.
  - **Variadic.** The lowering computes a variadic definition's
    named-parameter cursors (`vaOf`, `C.vaFixed`) at its target, with
    test-only fixture targets at which they differ (R7-ii below). The
    variadic layout profile first planned here, over every producer
    and consumer of section 2.2's varargs row, is F3's (R7-ii gives the
    reasons).
  - **Floating.** The flat evaluator's floating results (`farithBits`,
    `fconvBits`) become target-parametric, consistently in the flat
    semantics, `Mx` and the bridge, with x86-64's instance exact (R7-i,
    below: the parametric form, ruled over the relational one).
    Integer-to-floating conversion (`intToFltS`, which both the block
    evaluation and the flat `itof` call, and which the lowering's proofs
    relate by equality, `Proof/Lower/CombinedFlt.lean`) stays the C
    rule's function, C17 6.3.1.4p2's choice fixed by `C.intToFlt` (the
    R7-i ruling below).
  AAPCS64's variadic rules stay F3's and AArch64's floating instance
  F1's: R7 removes the fixed floating instance (R7-i) and the fixed
  target of the cursors (R7-ii), and F3 the System V `va_list`
  representation. Untrusted. It follows R3,
  which threads the target.

  *R7-i (landed in the PR that adds `IR.FltOps`).* The floating part,
  in the parametric form. `IR.FltOps` (`IR/Expr/Flat.lean`) holds the
  flat semantics' `arith` and `conv`, and `FltOps.OK` says each result
  is in `C.FltArith` or `C.FltConv`. `FltOps.x86_64` is `farithBits`
  and `fconvBits`, and `FltOps.x86_64_ok` restates the bridge's earlier
  permittedness lemmas. The layout's profile (`FlatProfile`, R6-i)
  carries the operations in a field R7-i adds (`FlatProfile.flt`), and `FlatProfile.WF` requires `flt.OK`, so
  the back end supplies them with the layout. The flat step
  (`IR/Cfg/Flat.lean`) and `Mx`'s `fbin` and `fcvt` (whose semantics
  are the flat machine's) read them. The bridge (`Bridge.instr_sim`)
  uses only `FltOps.OK`. Emission, which writes x86-64's instructions,
  takes `E.FL.prof.flt = .x86_64` from `EnvAgree.flt`, as R6-i's
  `envSlot`. The block semantics needed no change: its arithmetic and
  conversions step through `C.FltArith` and `C.FltConv`. Integer-to-
  floating conversion stays out of `FltOps` (coordinator ruling): its C
  rule `C.intToFlt` is a function, so a profile operation would be
  pinned to it by its own premise. `intToFltS` restates that rule at a
  signedness (`Proof.Lower.intToFlt_S`). If S1 or F1 makes
  `C.intToFlt` per target, `intToFltS` follows it. The tests
  (`Bridge/FltProfileTests.lean`) use a default-NaN profile, which is a
  test fixture and not F1's instance.

  *R7-ii (landed in the PR that adds `IR/Lc/LowerTestsVaTarget.lean`).*
  The variadic part, narrowed by a coordinator ruling. `Lower.vaOf`
  now computes a variadic definition's named-parameter offsets by
  `C.vaFixed` at the lowering's target, as `C.CallStep.internalVa`
  does at the program's. Before, it used x86-64's whatever the target.
  Its test uses a fixture target with a 16-byte `int`, at which the
  offsets differ. The variadic layout profile and its test (eight
  general registers, seven consumed) move to F3, after the trusted
  per-target `va_list` model, for three reasons:
  - The block IR's `va_start`, `va_arg`, `va_copy` and `va_end` and its
    variadic entry step through the trusted C rules (`C.VaListGet`,
    `C.VaListGetFp`, `C.vaListSize`, `C.vaGpEnd`, `C.vaFpEnd`,
    `C.vaRegSaveSize`, `C.vaNext`): the IR shares C's representation
    and memory operations, and the lowering relates its steps to C's
    under its simulation hypotheses (C's `va_arg` adds the type check of
    C17 7.16.1.1p2, `VaArgOK`).
  - The flat side lays out the corresponding bytes, and the bridge
    relates the two memories bytewise (`ByteRel`: a pointer field's
    fragments on the block side are its placed address's bytes on the
    flat side).
  - The layout is visible outside the program: C17 7.16p3 makes
    `va_list` a complete object type that may be passed to another
    function, 6.2.6.1p4 lets its object representation be copied into a
    character array, and the applicable ABI (System V's psABI) fixes the
    record a foreign consumer reads.

  So an IR profile would be pinned to System V by its own agreement
  premise, as `itof` would have been (R7-i), and its System V shape
  (offsets into one save area) cannot express AAPCS64's `va_list`
  (`__stack`, `__gr_top`, `__vr_top`, `__gr_offs`, `__vr_offs`). F3
  gives the trusted C semantics a per-target `va_list`, and the IR and
  the bridge follow it there.

**Phase S: the AArch64 trusted instance.** All TRUSTED. The coordinator
reviews it, and each new TRUST premise goes to Kim's ledger.
- **S1. Target-dependent C rules** (section 2.1): `addrBound` per
  target, `localAlign` per target, and `vlaAlign` per target (section
  2.2's VLA row), answering section 2.1's questions. Each rule gets its own mutants, and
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
  (section 4, *S5b: integer scalars*). It needs the shared AArch64 classifier (asm
  milestone 17), which is at the pin since the refresh of 2026-12-25:
  PLAN.md allows no local stand-in for it.
- **S6. The AArch64 statements**, all four (section 1), in the form Kim
  chooses *(pending Q1)*.

Order inside S: S1, then S3, S4, S5a, S5b, S6. S1 settles the shared
address-bound definition that S3 and B1 import. S2 is independent of
S3–S5b.

**Phase B: the integer back end.** It covers the x86-64 intake's domain at
the time, without the floating constructs of section 2.4's matrix and
without its other refusals: today, integers and pointers, objects in memory, and calls,
including calls to foreign variadic functions. If the x86-64 intake
admits more before B6 (VLAs, `alloca`, inline assembly, as milestone
9 may), each such feature either enters B with its prerequisites or
gets a phased row in section 2.4's matrix in the PR that admits it on
x86-64; composite parameters and results are not among them, and stay
F2's whatever x86-64 does (section 2.4's matrix); each parity gate
compares against the x86-64 intake at a named commit, with section 1's
reviewed differences.
- **B1.** `Backend/AArch64/Mx.lean` and its semantics, over R6's profile
  with AArch64's values, with `#guard` tests. The semantics is R5-iii's
  shared one, at AArch64's instructions.
- **B2.** Selection from proved rules, with the coverage check (as
  SSA.md section 10 did for x86-64), and a proved lowering of every IR
  instruction the domain admits (section 5).
- **B3** (Q2 answered: Q2a). Allocation and destruction, through R5's
  generic passes, and AArch64's placement, which maps their colours to
  registers and spill slots.
- **B4.** Frames, calls and emission against `Kraken.AArch64`, with
  `Emit.correct` for AArch64. This needs the asm library's frames and
  classifier (its milestone 17, at the pin since the refresh of
  2026-12-25), and either the generic `CallRule` composition of section
  3.1 or a direct proof of the body premise from the callees and
  control flow the admitted link and environment contracts guarantee.
- **B5a.** The ELF reader and the linked-image check, with the
  `objdump` cross-check and the placement premises.
- **B5b.** The driver: `--target`, the toolchain selection, the
  replay's recorded target, the threading of section 5's *Driver*
  item, and, if S4 admits the freestanding profile, the startup stub
  (section 2.3), inserted under today's condition: a final `-nostdlib`
  link that contains C compiled in the invocation or discovered unit
  records, so that an assembly-only link with its own `_start` gets no
  second one. B5b also owns the `-g` change: `verifiedUnhonoured`
  (Driver/Build.lean) accepts `-g` (levels 1 and 2) for x86-64 C input
  since M11 D1b3a, with line rows from the x86-64 emitter; B5b makes the
  AArch64 target honour it with the debug information B4 supplies, and
  the unwinding gate compiles ordinary C input under `-g`.
- **B6.** The AArch64 theorems proved (refinement, no unexpected stuck
  states, safety, and totality under `Opts.TagOk` and the decidable
  supported-options premise of section 1 (non-PIE code models), in its
  intake and well-typed variants and for every unit of the link
  component, with the link premises separate and restricted to phase
  B's link profiles), and the `aarch64` test area *(pending
  Q3)* with section 6's tests, and the `docs/COMPLETENESS.md` update
  that accounts for every new error branch (PLAN.md), so that, for
  example, an accepted phase-B source compiled with `-fPIE`, refused at
  the option boundary outside totality, is told apart from intake,
  link-profile, placement and internal errors. This is **exit B**: integer programs end
  to end, with every PLAN.md *Testing* item of section 1 that the
  domain reaches.

**Phase F: floating point, aggregates and varargs.** It needs asm
milestone 18 and Kraken's FP model. Each part ends with the intake,
ABI, theorem and test updates for its accepted options. The AArch64
exit after each part is a re-run of B6's proofs and tests over the
larger domain.
- **F1. Scalar FP.** FP selection and emission, the FPCR premise, the
  target-parametric flat floating results and the admission lemmas of
  section 2.1, an unordered-comparison control (runtime quiet NaNs in
  each operand position for every relational and equality operator,
  `<`, `<=`, `>`, `>=`, `==` and `!=`, with ordered neighbours, and
  the separate truth conversion (`IR.Expr.ftruth`: a runtime `if (x)`
  and `_Bool` conversion for `-0.0`, false, and a quiet NaN, true, with
  a nonzero finite neighbour; C17 6.3.1.2p1), and
  runtime `+0.0` against `-0.0`, for which `==`, `<=` and `>=` give 1
  and `!=`, `<` and `>` give 0, so a comparison of bit patterns is
  caught; C17 6.5.8p6, 6.5.9p3),
  float-to-integer conversions at the truncated range's edges, with
  runtime operands (`(unsigned int)-0.5` is defined and gives 0;
  `-1.0`, for which `FCVTZU` also gives 0, is undefined and asserted at
  the source or IR boundary, and at the upper edge runtime binary64
  `4294967295.5` gives `UINT_MAX` while `4294967296.0` is undefined and
  asserted the same way, C17 6.3.1.4p1; for `int`, binary64
  `-2147483648.75` gives `INT_MIN` and `-2147483649.0` is undefined;
  runtime NaN and both infinities converted to an integer type are
  undefined, asserted the same way, under the ordinary-C profile's
  C17 4p2), integer-to-float
  conversion against AArch64 under the rounding premise (runtime
  `16777217` and `16777219` to `float`: the first tells
  round-to-nearest-even from round-up, the second, for which
  nearest-even gives `16777220` and round-down and round-toward-zero
  give `16777218`, tells it from those; and for the signedness
  dispatch, a runtime `unsigned long` `1UL << 63`, exactly `2^63` in
  binary32 and binary64, with the signed `LONG_MIN` as the neighbour,
  so an unsigned conversion through `SCVTF` is caught, and the same at
  32 bits, runtime `1U << 31` and `INT_MIN`, with exact results of
  opposite sign at both floating widths; C17 6.3.1.4p2), a scalar
  contraction control (runtime binary64 `1 + 2^-27`, `1 - 2^-27` and
  `-1`, for which separate multiply and add give zero and a fused one
  gives `-2^-54`, asserting zero under the profile's choice, C17
  6.5p8), `d8`–`d15` preservation, and the FP
  part of `AbiMatch` for scalars.
- **F2. Aggregates and complex values**, as the target-neutral intake
  and IR admit composite parameters and results: HFAs, composites
  passed by value and by reference, indirect results and complex
  values. If F2 admits a complex member (`struct S { double _Complex z;
  }`), the checked link admits it too: `CLinkCheck.enumUnitsOK` walks
  the declarations of linked symbols through `Slice.linkFree`,
  including declarations the intake skipped as unused, so a checked
  multi-unit case covers the admitted member type, keeping the
  declaration-compatibility check (C17 6.2.7p1–2). For the guarded complex quotient, F2 chooses one of two
  branches and tests it: an AArch64 rule with its refinement, or the
  kept refusal with its fixture. With `-ffp-contract=off` the pinned
  GCC still calls libgcc's `__divdc3`, whose code uses fused
  instructions, so GCC is an oracle for a rule that admits the helper's
  fused results, and not for a non-fused rule on inputs that tell them
  apart. The pinned frontend's AArch64 interpreter also fuses the
  multiply-adds (`divDoubleM`, whose regression vector already tells
  the two results apart), so a non-fused rule also needs an interpreter
  hook or configuration for its permitted set. The harness today also
  requires GCC's observation to be in the interpreter's set, so under a
  non-fused rule a quotient on which the fused and non-fused results
  differ (the frontend pin's one-bit vector) would be
  `interp-disagree` for a correct compiler; and since `classify`
  compares the sanitizer builds' observations with the interpreter's
  set before it checks the reference result, a GCC sanitizer build
  that calls the same helper could make it `invalid` first. Those cases
  get an explicit interpreter-only verdict that governs both the
  reference and the sanitizer output comparisons, keeping the
  sanitizer diagnostics and abnormal-exit checks, tested with
  sanitizers enabled, with a permitted compiler result and an
  incorrect one. `classify` also compares GCC's output with a suite's
  `.expected` file before it invokes the interpreter (and sanitizer
  runs have their own `oracle_ok`), so a case with `.expected` is
  exercised too, with the selected numerical oracle applied
  consistently while the suite checks for the compiled paths and the
  crash and sanitizer checks stay. The driver defines `__STDC_NO_COMPLEX__` independently
  of the frontend's profile (`Driver/Frontend.lean`), so F2 records its
  C17 6.10.8.3 policy, and a source fixture shows the complex path
  executes, not an integer fallback under the macro, both in a normal
  compile (internal preprocessing, `frontendMacros`) and in the `.i`
  that `-E` and `-save-temps` emit (host preprocessing,
  `profileCppArgs`). The section 6 verdict follows the rule F2 selects, justified by C17 5.2.4.2.2p6, 6.5p8,
  6.5.5 and the floating-point profile.
- **F3. AAPCS64 varargs**: section 2.1's rules, a variadic definition
  called in both directions, and the `va_list` case of `AbiMatch`.
  Since R7-ii it also covers the per-target `va_list` model in the
  trusted C semantics (TRUSTED), and the IR's and the bridge's varargs
  over it. R7's variadic layout profile and its test (eight general
  registers, seven consumed, asserting the entry cursor, the last
  register fetch, the first stack fetch and the end check) are F3's.
  That test names its operations: a variadic definition with seven
  named `long` parameters, called with two more `long` arguments, so
  the first `va_arg` reads the eighth register and the second the first
  stack argument; then a third `va_arg` past the last argument, which
  is undefined (C17 7.16.1.1p2), as the expected verdict, and, in a
  separate run, `va_end` after the second (7.16.1.3p2), which is
  defined.

**Phase X: what upstream unlocks later.**
- PIE and PIC: the compiler-side code models (the GOT relocation kinds
  exist upstream), a PIE image reader and its checked link profile.
- Shared objects (`-shared`): their profile, checker and delivery gate,
  with a fixture of a DSO loaded by a separate caller.
- TLS (asm 20), with the initialisation controls ported to the
  AArch64 main-thread profile: an initialised `_Thread_local` object
  and a `.tbss` one, which must start zero, each read directly and
  through a same-thread callback (C17 6.2.4p4 for the lifetime and
  the time of initialisation, 6.7.9p10 for the `.tbss` object's zero).
  `CLinkCheck.symOK` calls `symOKWith false` and rejects a TLS
  declaration today, so that gate is tied to the selected TLS profile
  and both controls pass through checked delivery and separate-link
  replay, keeping the declaration-consistency negative (C17 6.7.1p3).
  That negative must reach the C link checker, since GNU `ld` can
  reject a TLS/non-TLS mismatch first when both declarations produce
  relocations: the inconsistent declaration sits in a retained unit
  that never references the symbol, the matching definition and a use
  in the other, and the C link diagnostic is asserted after replay.
- BTI/PAC and the stack protector (asm 21).
- Dynamic stack (asm 21), once its prerequisites land, if the x86-64
  intake admits VLAs or `alloca` and B has not taken them (whenever
  x86-64 first admitted them): runtime allocation and probes, with each
  lifetime stated separately. A VLA's storage ends when execution
  leaves the scope of its declaration (C17 6.2.4p7 and its footnote),
  which a backward `goto` to a label before the declaration does
  without leaving the block; reaching the declaration again makes a
  new instance, and the existing backward-jump control carries over.
  The VLA alignment rule is separate from `C.localAlign`
  (`Step.vlaAlloc` uses `vlaAlign`, `max al 16`), so it gets its own
  source-level alignment case. The driver's frontend profile excludes
  `.vla` today (`frontendProfile`), so admission also updates the
  profile and its `__STDC_NO_VLA__` policy, tested with ordinary
  source through both preprocessing paths (the internal one and the
  host one behind `-E`, `profileCppArgs`; C17 6.10.8.3). `__builtin_alloca`'s storage survives an inner block's exit
  until the function returns (docs/C-SEMANTICS.md), so restoring the
  stack at that block's exit would let a later allocation overwrite it.
  The mixed case of docs/PROFILE.md's lifetime rule carries over: an
  `alloca` after a VLA's stack mark, the VLA's scope left, another
  allocation, then a read of the first `alloca` object.
  The existing block-exit and return controls carry over, with the
  matrix row, proofs and gates. Runtime bounds are tested too (C17
  6.7.6.2p5): a positive `int a[n]` whose `n` changes after the
  declaration, with `sizeof a` observing the original size, and
  semantic negatives for runtime bounds `0` and `-1`.
- Direct ELF output (asm 22).
- The concurrency theorem, if Q4 includes it.

**Dependencies.**
- R0, R1, R2, R3, R5 and R6 are independent of each other.
- R4a follows R3. R7 follows R3. S2 follows R3. R4b follows S2.
- S1 is independent, and precedes S3 and B1: S1 fixes the shared
  address-bound definition that S3's loader assumption and B1's layout
  values import. The lowering proofs that use `C.Mem.addrBound = 2 ^ 47`
  by `rfl` (`Proof/Lower/CombinedPtr.lean`, `ExprStepOf.lean`,
  `ExprInit.lean`, `InitString.lean`, `InitZero.lean`) are rewritten by
  S1 to a shared arithmetic premise enough for the 64-bit proofs that
  keeps C17 6.5.6p8's one-past case; R4's work on those files follows
  S1.
- S3 follows R2 and S1. Then S4, S5a and S5b follow in that order, and S5b
  also needs the shared classifier (asm 17, at the pin). S6 follows S2, S5b and Q1, and checks
  that a concrete accepted AArch64 unit satisfies each source-premise
  variant of its statements; B6 also uses the hosted non-PIE hello
  image to exhibit the checked link and loader premises.
- B1 follows R5-iii, R6, S1 and S3. B2 follows B1. B3 follows R5 and B1.
- B4 follows B2, B3, S3–S5b and asm 17. The asm library proves its
  frame and call blocks in milestone 19, which is also at the pin, so
  B4 uses those proofs; the `CallRule` composition gap of section 3.1 is
  met by a stronger generic rule upstream or by B4's direct proof from
  the admitted contracts.
- S2 follows B4's early design decision on the section-size policy
  (section 5); its implementation and proof are B4's.
- B5a follows S4. B5b follows R1, R3, S2, B4 and B5a: within S4's
  delivery scope the driver delivers AArch64 links only checked, so any
  earlier driver work stays behind an option that refuses delivery.
- B6 follows R1, R4, S1–S6, B1–B4, B5a and B5b.
- F follows B6 and its upstream milestones; F1 also follows R7's
  floating part, and F3 its variadic part. X follows B6.

## 8. Questions for Kim

Each question lists what changes in section 7 if Kim chooses an option
other than the recommended one.

**Answered.** Kim accepted the recommended option of all five, Q1a–Q5a,
on 2026-12-20 (ledger 163), and kept `long double` refused on both
targets (ledger 166): its standalone objects, values, signatures and
operations, with Q5a's exceptions (layout queries such as
`sizeof(long double)`, unused declarations and storage-only members stay
accepted).

- **Q1. The form of the AArch64 statements.**
  - (a) Generalise `Correctness.lean` over a machine-target record: its
    object type, link, image, open semantics, loader assumption,
    footprint, placement premises and ABI relation. The x86-64
    statements become instances of the record. To show that the x86-64
    statements did not change, the PR keeps a frozen copy of today's
    statement text in an untrusted check module, and proves each
    instance equal to its frozen copy by `rfl`, or `Iff.rfl` after
    unfolding. `rfl` compares the statements only up to the
    definitions they name, so the definitions matter too: either the
    check module also freezes the bodies of the dependencies the
    x86-64 statements reach, or the PR states which definitions the
    reviewed `scripts/statement-deps.sh` fingerprint changes protect,
    with a control that changes one such definition and is caught.
    The theorem-to-driver check (`scripts/main-compiler.txt`,
    `scripts/CheckStatementType.lean`) names one compiler, entry point,
    object projection and driver equation, all x86-64's. Extending it
    to `--target=aarch64-linux` (a target-indexed dispatch or a second
    audited configuration) is staged: S6 adds the statement declarations
    and their equivalence checks; B5b wires the dispatch and its
    wrong-dispatch control; B6 gates the theorem-to-driver binding when
    it registers the proved statements. This staging of the
    theorem-to-driver check applies under every option; the frozen-copy
    equivalence checks apply only to the statements (a) or (c)
    generalises.
  - (b) A second trusted file, `CorrectnessAArch64.lean`, with parallel
    statements for all four theorems. The x86-64 text is untouched.
  - (c) (a) for `RefinesAt` and `SafeAt` now. `NoStuckStatement` and
    the totality statements get AArch64 counterparts in a second file,
    as in (b), until they too are generalised. That is two edits to
    trusted statement text: the generalisation now, and the second
    file's removal when the rest is generalised.

  Recommendation: (a), written after S5b, when both instances exist, so
  that the record's fields come from two real instances. One audit
  surface is easier to review than two copies of 700 lines.

  Under (b), S6 is a new file instead of a restatement, and the
  frozen-copy check is not needed. Under (c), S6 makes both edits: it
  restates `RefinesAt` and `SafeAt` over the record, with the
  equivalence check for those two, and adds the second file for the
  others.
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
    run, sampling `main`, (GCC 13, binutils 2.42, glibc 2.39) checks native
    behaviour. A disagreement between the two is classified by the
    contract that applies: the Arm ARM for instruction behaviour,
    AAPCS64 for calls, the ELF for AArch64 specification for links, and
    C17 with the AArch64 profile for the reference compiler's output.
    Not one GCC decides. docs/PROFILE.md's machine and floating-point
    entries are x86-64's (SSE), so S3 and F1 add the AArch64 profile
    entries their premises establish. Known GCC 13/15 differences are recorded, as the asm
    library records them.
  - (b) An AArch64 EC2 instance (Graviton) as a second bench, which runs
    the gate natively on each PR, with its own pinned native-hosted
    toolchain (the cross toolchain's versions, built or installed for
    an AArch64 host).
  - (c) QEMU only.

  Recommendation: (a). It needs no new machine, and keeps hosted CI off
  the PR path (#207). Unlike the asm library, whose arm job runs on
  every push, native runs sample `main` weekly, so a given commit may
  never run natively. (b) can follow if
  AArch64 benchmarks are wanted.

  Under (b), the `aarch64` area's gate runs on the instance, and the
  instance's toolchain is the pinned one. Under (c), there is no native
  execution sample, and disagreements are still classified by Q3(a)'s
  applicable contract (the Arm ARM, AAPCS64, the ELF specification for
  links such as `JUMP_SLOT` resolution, and C17 with the profile).
- **Q4. Concurrency on AArch64.**
  - (a) Out of milestone 13. The AArch64 intake refuses atomics, and
    Arm's memory model is a later milestone.
  - (b) In milestone 13, once Kraken has the instructions.
  - (c) Atomics under the sequential semantics only (milestone 9's
    scope), with the concurrency theorem later.

  Recommendation: (a). PLAN.md's milestone 13 does not list it, and
  neither Kraken nor the asm library has the instructions yet.

  Under (b) or (c), phase X gains an atomics part after asm milestone
  20, with a baseline CPU rule for `-march=armv8-a`: acquire loads and
  release stores of 1, 2, 4 and 8 bytes are the `LDAR`/`STLR` families;
  16-byte ones have no single baseline load or store with the
  required semantics (the pair-exclusive instructions exist, but an
  `LDAXP`/`STXP` loop writes back, so it faults on read-only storage,
  which C17 7.17.7.2's `const volatile A *` admits); they are checked
  helper calls or sequences against the admitted storage contract, or
  a named refusal (the frontend's AArch64 profile lists only 1, 2, 4
  and 8 as lock-free); read-modify-write operations are exclusive
  sequences or `libatomic` helper calls; and LSE-dependent forms are
  behind a feature gate. It also has:
  - the exclusive, acquire/release and LSE instructions in the trusted
    machine;
  - their events and `AbiMatch` cases (the `libatomic` helper ABI);
  - lowering and selection of the atomic operations;
  - the target- and phase-specific updates to the driver's frontend
    profile (`.atomics`) and the AST intake that admit them, with a
    fixture that checks the selected `__STDC_NO_ATOMICS__` policy (C17
    6.10.8.3) through both preprocessing paths, and reaches the atomic
    operation when the policy advertises it;
  - tests, including a source-to-execution test (C17 7.17.7.2); a
    16-byte atomic load is tested on a read-only mapping with a
    writable neighbour, since writable memory cannot tell a load from
    an exclusive loop that writes the value back, asserting the load
    result or the profile's named refusal; under (b), a model-level
    interleaving check with a concurrent writer also catches a torn
    result from two ordinary 64-bit loads; and for each atomic member
    type the option admits (`struct S { _Atomic int x; }`), a checked
    link that exercises `enumUnitsOK`'s declaration walk (C17 6.7.2.4,
    6.2.7);
  - and, under (b), the Arm memory-model lifting and its theorem.

  TLS is unaffected: it waits for asm milestone 20 whatever Q4 says.
- **Q5. `long double` on AArch64** (binary128, which `hardwarefloat`
  models in `AArch64Float.F128`).
  - (a) Refuse its values and objects, as on x86-64 today; unused
    declarations, layout queries and storage-only members stay
    accepted.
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
  the conflicts short. Most of each PR is mechanical, except the
  target-sensitive proof families (R4: `sty` and `IntKinds.lean`), which
  need new reasoning for an unsigned plain `char`. The mechanical part is a `variable (T) (hT :
  Target.Supported T)` plus restatements.
- **Upstream timing.** At the refresh of 2026-12-25 the asm library's
  milestones 17 and 19 are at the pin, and need no repin. B4 still has
  three upstream-related obligations: the `CallRule` composition gap
  of section 3.1 (a stronger rule upstream, or B4's direct proof from
  the admitted contracts); the checker's acceptance (the declarative
  specification of section 3.1's requests, or B4's direct proof that
  `AArch64Asm.check` accepts what it emits, relaxation included, since
  a section near a branch range's limit can grow when relaxed); and its
  own proved stack probes (section 0). Phase F waits for asm milestone
  18 and Kraken's FP model. Phases R and
  S and B1–B3 do not wait.
- **Veneers.** Whether a link needs a range veneer depends on where the
  ends of its `CALL26` and `JUMP26` branches are placed. A large program
  whose every relevant first hop is in range needs no range veneer
  (it may still get the erratum veneer below), and a small unit calling a far
  symbol, or with a far `b` between two executable sections, may need
  one. The
  Cortex-A53 erratum workaround can add one to a program with a
  qualifying `adrp` and memory-access sequence at a page edge (S4). The first
  profile refuses every veneer on a checked branch path (a branch of a
  checked unit to its permitted first hop, the PLT hop included), and
  that stays so through milestone 13. Branches between foreign
  sections, and foreign erratum sequences, are outside the check
  unless S4 puts them inside it. Modelling them, with the asm library's link model (which has
  `relocSym` through a veneer), is a later milestone's work.
- **`x18` and foreign code.** Never using `x18` is safe whatever the
  platform reserves it for, and costs one register.
