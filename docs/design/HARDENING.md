# Milestone 11: hardening and debug information (plan)

Status: **plan for milestone 11** (PLAN.md, *Milestones* 11), written on
2026-12-19 before any of its code, against main at `33330ef68` and the
pinned companions (`lake-manifest.json`: lean-verified-asm `d905d0e3`,
Kraken `35c1bf14`, lean-c-frontend `92db4912`). It lists what the
milestone needs, what already exists, what will be trusted and what
proved, and a sequence of PRs, each about a day's review or less, with
their prerequisites.

**Pending rulings.** Section 9 lists open questions (Q1 to Q13). The
plan is written on the recommended option of each, and every place
that depends on one says so ("pending Qn"). A PR that does not depend
on a pending question can proceed. A PR whose guarantee depends on one is not merged, and its
exit criterion in section 7 is not met, until the question is ruled; if
the ruling differs from the recommendation, this document is amended
first.

Inputs: PLAN.md (*Ground rules*, *The compiler*: *Hardening options*,
*Debug information*, *Reproducibility*; *Driver*; *Testing* items 5, 7
and 8; *Milestones* 9, 11 and 14; *Definition of done*), STATUS.md,
`docs/design/COMPILER-ARCH.md`, `docs/design/CODE-MODELS.md`,
`docs/TRUST.md` (*Call frame information*, *The finite stack*),
`docs/DRIVER.md` (*The rule*, *Code-generation settings*, *C input and
predefined macros*), `docs/C-SEMANTICS.md` (*Object sizes, overflow
predicates and the checking functions*), issue #247 with its PRs #637
and #657 and the follow-up issue #656, and the pinned companions'
sources, `PLAN.md` and `STATUS.md`.

Sources this plan relies on, with the edition read and what for. This PR
registers in `docs/SOURCES.md` the ones not yet there (PLAN.md, *Adding
sources*):

| Source | Edition | Used for |
|---|---|---|
| System V AMD64 psABI | the pinned commit `e1ce0983` of `docs/SOURCES.md`, its program-property section | `GNU_PROPERTY_X86_FEATURE_1_AND` and its IBT and SHSTK bits (C1c, C2a, C2b) |
| Intel SDM | Vol. 1, order number 253665-093US, and Vol. 2 (combined), 325383-093US (September 2026); Vol. 1's *Control-flow Enforcement Technology* chapter and Vol. 2's `ENDBR64`, `CALL`, `RET`, `JMP` | what IBT tracks and what a shadow stack checks (section 3, CET) |
| DWARF 5 | as recorded | line programs, location lists, expressions, compilation units (D1b2, D1b3, D2) |
| DWARF 4 | DWARF Debugging Information Format, Version 4 (June 10, 2010) | `.debug_loc` location lists, for `-gdwarf-4` (D2e1) |
| GCC manual | 11.5, *Instrumentation Options*, *Debugging Options*, *x86 Options*, *Common Predefined Macros*; and 14.2 for `__FILE_NAME__` (added in GCC 12) | the options' meaning and the macros they define, compared with the host gcc 11.5 (and gcc 14.2 for `__FILE_NAME__`) as black boxes |
| GNU binutils | 2.41 (`as` and `ld` manuals: `-mx86-used-note`, `-z ibt`, `-z shstk`, `-z cet-report`) | how the assembler writes the property note and how the linker merges it |
| glibc | 2.34 (the host's), its manual's *Source Fortification* and the headers `features.h`, `sys/cdefs.h`, `bits/stdio2.h`, `bits/string_fortified.h` | when fortification is active and what each wrapper checks (F2a–F2c, F3) |
| Linux kernel | `Documentation/arch/x86/shstk.rst` as of Linux 6.12 (the build hosts' kernel) | how user shadow stacks are enabled and reported (C2b) |

No other compiler, verified compiler or formal C semantics was
consulted.

## 1. What milestone 11 has to deliver

From PLAN.md, *Hardening options*, *Debug information* and
*Reproducibility*, and milestone 11 ("the hardening options with their
guarantees, DWARF variable locations with their validator, and
reproducibility"):

| Item | Required guarantee |
|---|---|
| `-fstack-protector-strong` | the canary check provably never fails spuriously on covered executions; a failed check is a stated trap behaviour, which can occur only after a stack-overwriting UB prefix |
| `-fstack-clash-protection` | the probes provably never skip the guard page the stack premise assumes; ends the dated exception (decision 62:b) |
| `-fcf-protection` | the CET targets and the ELF GNU property bits match the selected IBT or shadow-stack mode (a property note alone does not enforce CET) |
| `-D_FORTIFY_SOURCE` | through the object-size builtins (milestone 4's builtins slice) |
| `-g` line information | line tables; PLAN.md gives them to milestone 14 ("this milestone takes the part of that work that `-g` needs, line tables") |
| DWARF variable locations | location lists for parameters and locals, checked by a proved validator against the simulation relation; it covers DWARF expressions, pieces, PC ranges and inline scopes; only the subset the validator covers is claimed |
| Reproducibility | byte-identical output for identical inputs (same target, toolchain, sysroot, headers, date and time policy, paths and linker options); `-ffile-prefix-map` and `-fdebug-prefix-map` |
| Testing item 5 | `gdb bt` and `backtrace()` under `-g`; variable values at observation points equal to `-O0`'s; availability tracked as a coverage goal |
| Testing item 8 | SQLite built twice, in different directories and on different hosts, with debug information, `__FILE__`, date and time macros and archives, outputs compared |
| Compile time | the location validator, like every validator, fast enough for the compile-time target (PLAN.md, *Compile time*): its time and peak memory measured per pass |

PLAN.md's Driver section also lists "the hardening options above" among
the flags `lean-cc` must support, and `-g` with `-O0`…`-O2`. Testing
item 7 (zero validator rejections) applies to the location validator.

## 2. What already exists

**Call frame information (#247: PR A #637, PR B #657; follow-ups #656).**
The verified backend emits absolute-form CFI for every function within
its limits (no CFI for a frame whose CFA offset reaches `2 ^ 31`, or for
code that might reach `2 ^ 31` bytes; ledger 97), independently of the
debug settings and of the unwind-table flags. (The driver compiles C
today only at debug level zero: `-g1` and above stop before emission,
below.) The object model passes over CFI
directives (`itemsModel`, trusted, #637), so every theorem is unchanged
by them; `Emit.total` proves the directives well nested (`CfiOk`,
`cfiNested`). The rows themselves are unverified metadata outside the
theorem (decision 63:a; docs/TRUST.md, *Call frame information*),
checked by the `unwind` area of `tests/run.sh` against gcc's backtrace.
#656 lists the open P3s and pre-existing findings (among them: `emitUnit`
builds each function's code for its model and `funcItems` builds it
again for the text items; native stack proportional to the frame in
`withEpilogues`/`growCfi`; asynchronous rows not observed; no end-to-end
oracle for saved-register recovery; the stale-object message after a
compiler upgrade). CFI is the model for how this milestone treats other
metadata: trusted only in that the model passes over it, tested
otherwise.

**Stack probes.** Every compiled prologue grows its frame in steps of at
most `guardSize` (4096 bytes), each `sub rsp, k` immediately followed by
the probe `cmp byte [rsp], 0` (`Backend/X64/Frame.lean`, `grow`,
`growStep`; the CFI form `growCfi` in `Emit.lean` puts a
`.cfi_def_cfa_offset`, which the model passes over, between them). The
only other writes of `%rsp` in emitted code are the epilogue's
`add rsp, k` with `0 < k ≤ 2 ^ 30` (`shrink`, `shrinkCfi`), `call` and
`ret`. `grow_fault` (`Proof/Emit/SimCallIn.lean`) proves that, on an
entry to a compiled prologue that is placed and runnable, with the
memory in the modelled shape, `%rsp` inside the modelled stack and the
guard unmapped and at least 4096 bytes wide, a frame that does not fit
faults in the guard by a stack access (docs/TRUST.md, *The finite
stack*). There is no dynamic stack allocation yet: VLAs and `alloca` are
milestone 9, and the intake refuses them. The driver accepts
`-fstack-clash-protection` under the dated exception (decision 62:b) and
records it in `Codegen.stackClashProtection`, which nothing reads.

**Branches.** Every jump between blocks is register-indirect:
`jumpTo l` is `lea r11, [rip + l]; jmp r11`, and a conditional
terminator loads both targets with `lea`, selects one with `cmov` and
jumps through `r11` (`Seq.lean`, `jumpTo`, `SCtx.term`). An
unconditional edge does its argument moves inline before its `jumpTo`; a
conditional edge with arguments goes through a trampoline (a label after
the function's blocks, its moves, then a `jumpTo`), which the `lea`
names in place of the block. Even `int f(void) { return 0; }` jumps
from its prologue to its entry block this way. (Direct `jcc` and
`jmp rel` are refused by the object model, `layoutBranch`, since the
assembler chooses their size.) Calls are direct (`call rel`); the
backend's form for a call through a function pointer is `call r10`,
which no admitted C source reaches yet (the intake admits such calls
with function-pointer F3a/F3b, section 4). This shape matters for CET
and for the companion's hardening checkers (below).

**What the driver refuses today** (docs/DRIVER.md, *The rule*):
`-fstack-protector*`, `-fcf-protection` (other than `=none`) and
`-mshstk`, as "arrives in a later milestone"; code generation at an
effective debug level above 0, as a setting the verified backend does
not honour (`Build.verifiedUnhonoured`): the `-g` flags themselves are
parsed, `-fsyntax-only -g1` passes, and so does `-c -gdwarf-4 -g0`,
whose effective level is 0; and, when the driver compiles or checks C
(`-fsyntax-only`, `-c`, `-S`, linking), `-ffile-prefix-map=` and
`-fmacro-prefix-map=` (issue #19: the frontend's preprocessor does not
apply them), which `-E`, `-M` and `-MM` keep through the host
preprocessor. It accepts `-fno-stack-protector`, `-fcf-protection=none`
and `-fdebug-prefix-map=`, none of which changes anything today (no
protection is ever on, and no debug paths are emitted).

**Predefined macros.** C input is preprocessed by the frontend with its
own predefined macros (docs/DRIVER.md, *C input and predefined
macros*): `__OPTIMIZE__` is not defined at any `-O` level and
`__NO_INLINE__` is, and the frontend advertises GNU C 4.2.1. So in the
predefined environment glibc's `<features.h>` leaves
`__USE_FORTIFY_LEVEL` at 0 even under `-D_FORTIFY_SOURCE=2`, and no
`__CET__`, `__SHSTK__` or `__SSP*__` is defined. A unit can force the gate
on (`-D__OPTIMIZE__=1 -D_FORTIFY_SOURCE=2` gives `__USE_FORTIFY_LEVEL == 2`);
it then compiles only if it calls no wrapper that uses an object-size
builtin, which the intake refuses (section 6). Activation, in this plan,
means the setting lean-cc defines itself (F3).

**What the objects carry.** A lean-cc object has the sections its unit
needs among `.text`, `.rodata`, `.data` and `.bss`, the unit note
`.note.vcc.unit`, `.note.GNU-stack`, an `.eh_frame` when some function
gets CFI. The compiler writes no property note. On the build hosts
(binutils 2.41), `as` adds a `.note.gnu.property` with only the "x86 ISA
used" and "x86 feature used" properties (it omits the note under
`-mx86-used-note=no`, and `-B` can select another assembler), so the
presence of that note is a host observation, not an invariant. What the
compiler establishes is only what it requests: no directive it emits
sets a `GNU_PROPERTY_X86_FEATURE_1_AND` bit, and the host `as` invoked as
the driver invokes it writes none. No check reads the bits back today;
an object invariant exists only from C1c on, on the checked path. Under the
linker's ordinary merge rule (the output has a `FEATURE_1_AND` bit only
when every input has it) a link with a lean-cc object is not marked for
IBT or SHSTK; `ld -z ibt` or `-z shstk` set the bit in the output
whatever the inputs say. The inputs that count are the relocatable ones
(including archive members the link extracts and the startup objects);
GNU ld 2.41 ignores a shared library's note for this merge. The host gcc on the build machines (GCC 11.5,
Red Hat build) does not enable CET by default (no `__CET__`, no
`endbr64` in an ordinary function); `-fcf-protection=full` does. The
linked-image check accepts read-only notes as foreign loader metadata
without reading their bits (`Target/Elf.lean`), and `endbr64`-prefixed
PLT entries (`-z ibtplt`).

**Kraken** executes `endbr64` as a no-operation and models the `%fs`
and `%gs` bases (`fsBase`, `gsBase`, segment-override addressing). It
has no model of CET enforcement (no IBT tracker, no shadow stack).

**lean-verified-asm (pinned `d905d0e3`), its milestone 11** (its
STATUS.md, *Milestone 11: dynamic stack, CET and the stack protector*):
- the dynamic area: `Frame.dynAlloc` probes every page;
  `dynAllocProg_spec` proves the probe loop for a reservation that fits
  its contract (a size that would wrap takes a `ud2` path the contract
  excludes rather than proves); `Frame.alloca`, `Frame.mark`/`release`;
- the stack protector building blocks: a canary slot above every slot
  and below the saves, the store from `%fs:0x28`, the check, the
  `__stack_chk_fail` path; proved `canaryStore_spec`,
  `canaryCheck_contract`, and `function_correct_dyn_sp` for a protected
  dynamic frame (the static-frame composition is deferred);
- the checkers: under `Target.cet`, the landing-pad check, which
  requires `endbr64` at every code label whose address is taken (found
  also through `lea`), at every exported code symbol whether or not its
  address is taken, at every label of the explicit `Target.landingPads`
  list (`X86Asm/Interface.lean`, the `cet` branch of the checker); it
  also refuses, independently, a recognised address expression into code
  that no admitted label names (a nonzero addend from a code label,
  outside its jump-table entry form); and the property note, which declares IBT, and SHSTK as
  well exactly when the shadow-stack checker passes, with no SHSTK-only
  mode; the shadow-stack checker `Hardening.shstkIssues`, which turns
  SHSTK off for every register-indirect jump and for indirect calls other
  than its recognised forms; under `Target.stackProtector`, a check that
  every `ret` of the whole program is preceded by the canary check in the
  epilogue shape it recognises (`Hardening.protectorIssues`). The
  checkers have proved syntactic consequences (acceptance implies the
  landing pads and named code addresses; the equivalence with the
  generic landing-pad checker), but **no enforcement or semantic
  soundness theorems**;
- `.loc` items (with numbered files in the `Program.files` table, not
  items), and its own `.debug_line` writer (DWARF 3) with a single
  assembler-language compilation unit and no child DIEs
  (`VerifiedAsm.Elf.Dwarf`), used by its direct object output. The
  compiler's normal path prints assembly for the host `as`, which writes
  the debug sections itself.

The compiler does not use the companion's frames: its frames and calls
are its own (`Backend/X64/Frame.lean`), so the companion's frame
theorems do not apply to its code. With today's branch shape, its
landing-pad check needs `endbr64` at every block label and trampoline
that a `lea` names, its shadow-stack checker never grants SHSTK to a
unit with code (a unit with no code passes it, so its printer then adds
SHSTK under `Target.cet`), and its
protector check refuses the backend's epilogue (callee-saved registers
reloaded by `mov` before the `add rsp`) and any unit that mixes
protected and unprotected functions.

**Object sizes and the checking functions.** docs/C-SEMANTICS.md gives
`__builtin_object_size` and `__builtin_dynamic_object_size` their rules
(`Red.objectSize`, builtins2): for modes 0 and 1 the result is always
the unknown-size answer `(size_t) -1`. The checking functions have their
contract shape (`Contract.chk`), which overapproximates them: where a
check may fire, it allows a late abort after work (`ChkLate`). The
intake refuses the builtin nodes
(`slice.builtin`); a call of a checking function such as `__printf_chk`
is an ordinary external call.

**Reproducibility.** Existing comparisons, all in the `driver` area of
`tests/run.sh`: one absolute source compiled to assembly from two working
directories, compared byte for byte; `tests/driver/ast-record.sh`
compiles a source twice with `-fvcc-ast-record=` and compares the two
objects and records; `tests/driver/frozen-ast.sh` compiles a frozen
package twice and in a second checkout, compares the ASTs, records and
objects, and checks one checkout's record against the other's object
(frozen units already have a logical identity: their tag and
classification are of logical names only). Not covered: objects of
ordinary (non-frozen) sources across roots, archives, checked
executables, and compiles under the translation-time macros. The unit tag,
which is part of the emitted labels and section anchors, is the stem
and a hash of the source's canonical path (`CUnit.tagOf`), so one source
copied to two directories compiles to different assembly; the unit note
also records the source's path, canonical path and working directory
(the sentinel `/` for an absolute source with no relative operands,
which is how the driver avoids a directory dependency there) and
the `-I` and `-include` operands (`UnitRecord`), which the checked link's
replay reads. `SOURCE_DATE_EPOCH` is read by the frontend's
preprocessor and by the replay (docs/DRIVER.md, the stale-record entry). `__TIMESTAMP__`
is the modification time, in local time, of the file that contains the
expansion (`timestampOf`; an included header's own time when the header
expands it), which the frontend's host records. A frozen package's
preprocessed AST instead carries the date, time and timestamp the
pinned manifest supplies (`Pinned.Manifest`, which may give a timestamp
unrelated to any mtime), and compiling it elsewhere does not recompute
them.

## 3. Trusted and proved, per item

The rule throughout: a guarantee PLAN.md calls *provable* is a theorem
about the compiled code, stated over trusted definitions kept as small
as possible and listed in docs/TRUST.md; metadata no execution rule reads
(unwind and line tables) stays outside the theorem, as CFI does (decision
63:a), trusted only in that the object model passes over it, and tested.
A PR is TRUSTED when it changes a trusted document or a definition one
of them describes (PLAN.md, *Changes that wait for the human*), wherever
the definition lives: `VerifiedCCSpec` (including `Compile.Opts` in
`Compile/Error.lean`, the intake's `Frontend/Slice.lean`, and the
premises of the statements, such as `Open.LinkLoaded`), docs/TRUST.md,
docs/TARGET-SEMANTICS.md, docs/C-SEMANTICS.md, and the parts of the
driver docs/TRUST.md describes (the linked-image check, the unit and AST
records and their replay).

Every theorem below is about the model `emit` produces (the program and
its `ObjSection`s), as the main theorems are; the printed assembly and
the host assembler are bound to that model by the existing serialization
premise (docs/TRUST.md: the companion's printer and the host `as`). A
read-back of the assembled object, where one is listed, checks the
metadata that premise does not cover.

- **Stack clash** (pending Q7). Two layers:
  - *A sufficient syntactic criterion, untrusted:* `StackProbed`, over a
    code section's model directives (which have no CFI or other
    zero-size items between instructions other than labels): every
    instruction that may write `%rsp` is a `sub rsp, k` with
    `0 ≤ k ≤ guardMin` whose very next directive (no label between) is
    the probe `cmp [rsp], imm`, or an `add rsp, k` with `k ≥ 0`, or a
    direct `call` or a `call` through a register, or a `ret`. All have
    the 64-bit address size and no `lock` (and no `notrack`); `sub`,
    `add`, `call` and `ret` have the 64-bit operation size, while the
    probe may have any operand width (emission's reads a byte). The
    probe's form is exact: its memory operand is exactly `[rsp]` (base
    `%rsp`, no index, displacement 0, no segment), its only access is that
    read, so it cannot fault elsewhere first. A direct or register `call`
    makes no access before its push at `%rsp - 8`, so the push is the
    access that reaches the guard; a `call` through memory could fault on
    its operand first and is excluded. Proved: every code
    section `emit` produces is `StackProbed`.
  - *The guarantee, trusted:* `StackFrontier`, over the target semantics,
    for a placed and runnable image with the stack premises
    (`Open.Boundary.guard` and the modelled stack `[stackLo, top)`, with
    the loader's exclusive bound `top ≤ 2 ^ 47`, `X64.Canonical`). For a
    state at an instruction of our code with `stackLo ≤ %rsp ≤ top`: if the step succeeds, either the new
    `%rsp` is at least `stackLo`, or it is in the guard
    (`[guardLo, stackLo)`) and the next instruction is ours and its
    step from the new state is a fault at an address in the guard; a
    step that faults is terminal and no `%rsp` is claimed for it. (With
    `%rsp ≤ top ≤ 2 ^ 47`, an `add` of a nonnegative 64-bit immediate
    cannot wrap, at equality too.) The whole-execution form: on a covered
    execution, whose related states keep `%rsp` in the modelled stack,
    compiled code never moves `%rsp` below the guard without faulting in
    it. Proved: `StackProbed` code satisfies `StackFrontier` (with a
    proof that the register classifier `StackProbed` uses agrees with
    Kraken's semantics), hence so does all emitted code. It makes no claim
    about accesses below the guard that do not move `%rsp`: the source
    simulation establishes that covered accesses are valid (an access
    through an invalid pointer is undefined, C17 6.5.3.2p4).
- **Stack protector** (pending Q1, Q2, Q5). Trusted:
  - the protection mode in `Compile.Opts` and its projection to the
    loaded image (which units of a link are protected);
  - a mode-conditioned premise of the loaded image and the environment:
    in a link with a protected unit, `%fs` holds a base whose 8 bytes at
    `+0x28` are mapped, readable and outside every region the simulation
    relates, and the span is reserved in the premises every environment
    operation goes through: the common memory-operation premise
    (`EnvMem`, which `Scribble`, `envStep` and termination use), the
    allocation premise (`Open.footprint` and the source side's
    allocation announcements, which may not announce the span), and the
    machine data `extRet` and `callIn` supply (which keep `%fs`). No
    environment step may change the span, unmap it or move `%fs`. An
    unprotected link keeps today's premises unchanged;
  - the meaning of reaching the failure call (Q1: abnormal termination,
    and separately the diagnostic actually delivered, which may be none
    when standard error is closed), and the synthesized
    external `__stack_chk_fail` in the link model (a definition, arity
    and contract for a name the source unit need not declare), with the
    run-time resource premise that the library's own path (which adjusts
    `%rsp` and makes further calls) has the stack it needs, separate from
    the call-entry headroom the compiled code is proved to give. The
    main theorems quantify over links whose foreign components define
    `foreignSyms`, the source's uses (`Correctness.lean`), which do not
    include `__stack_chk_fail`; so P1 must add it, for a protected unit,
    to the definitions a foreign component owes, with its arity, which
    changes the text of `VerifiedCCSpec/Correctness.lean` (or a
    definition it names) and so waits for Kim (Q1's option (c) needs no
    such change).

  Proved: the emission relation keeps "the canary slot holds the canary
  word" for every live activation of a protected function, from the
  prologue's store until its epilogue's check, including while the
  activation is suspended across a call out and a callback into compiled
  code; so the check falls through on every covered execution (no
  spurious failure; part of `Emit.correct` and so of the main theorems).
  (The frame, slot included, is emission's own memory, which the existing
  boundary keeps across calls out; P1 checks that this covers the slot,
  and extends the boundary if it does not.) And a failure-edge theorem,
  stated with the environment's contract hypotheses, in two parts.
  Arrival, from a well-formed activation at the mismatch edge: our
  code's own steps reach the call of `__stack_chk_fail`, made from
  inside the intact frame (as GCC does), so the canary slot, the return
  address and the CFI rows are untouched; the call either enters the
  library or, when the stack is exhausted, faults in the guard (the
  finite stack's ordinary outcome). Outcome: the call's only
  permitted responses are those Q1 fixes, and the process ends that way
  under the environment's progress premise (the environment answers the
  call; an environment that idles forever after it, `Open.Step.envIdle`,
  is a non-terminating execution outside this part). And the target
  takes that branch, in a run from related initial states, only after a
  matched prefix through the edge in which the source has already
  reached UB (or an environment contract violation), witnessed there. `Beh.Improves` alone
  does not give this (it also admits an unmatched target behaviour after
  `envBad`, and does not identify which check failed), so the theorem is
  about the specific failure edge. That the UB is a *stack-overwriting*
  one is Q2.
- **CET** (pending Q4, Q10). Trusted:
  - `IbtOk`, over an object's model: every *defined code target*, namely
    the entry of every function the unit defines (an alias label of an
    entry, `aliasCode`, is at the same address and shares its
    `endbr64`), and every code label that a `lea` of our code names for
    a tracked transfer (`jmp r11`, `call r10`): block labels,
    trampolines, the protector's failure blocks and any other label
    emission synthesizes, starts with `endbr64`. The predicate quantifies
    over the emitted transfers, not over a list of label kinds. Data labels are
    not code targets and need none (`int x; int *p = &x;` is an address
    constant, C17 6.6p9, of a data object). A reference to a function
    the unit does not define is classified foreign: the obligation that
    the resolved address starts with `endbr64` is the linked program's,
    including a canonical PLT entry or other linker-generated stub that
    an indirect call may land at (`-z ibtplt`), not only the defining
    object's; a linked claim is made only with that evidence;
  - `ShstkOk`, over covered entries and activations: a legal entry is a
    call by our code of one of our functions, or a call in (`callIn`) at
    the entry of one of our functions (an entry elsewhere is outside the
    guarantee); the activation's slot is the 8 bytes at `%rsp` just
    after the call's push, owned by the activation from its entry until
    its `ret`. The obligations: no instruction of ours writes the slot of
    a live activation, its own or a suspended caller's; each activation's
    `ret` executes with `%rsp` at its own slot; our code makes no other
    transfer a shadow stack checks. The boundary assumptions, stated as
    such: the environment returns from a call out to the address our call
    pushed (as `Open` already has it) and does not write the slots of our
    live activations;
  - the rule that the object's `GNU_PROPERTY_X86_FEATURE_1_AND` bits are
    exactly the mode's, for a unit with code and a unit without alike,
    and are set only when the predicates hold.

  Proved: every object `emit` produces under the mode satisfies the
  predicates, over its model, and the main theorems are unchanged
  (`endbr64` is a no-operation in Kraken). The bits are read back from
  the assembled object's note, not only from the program, so a printer
  or assembler that writes other bits is caught. Not claimed: that
  anything is enforced at run time. Three separate things: the linker's
  merge rule (an output bit is set when every relocatable input has it,
  archive members and startup objects included, or under
  `ld -z ibt`/`-z shstk`); the loader's enablement policy (on Linux, user
  shadow stacks are enabled by the C library or by the program with
  `arch_prctl(ARCH_SHSTK_ENABLE)`; the kernel does not act on the ELF
  bit itself); and the thread's observed status (`ARCH_SHSTK_STATUS`). A
  marked binary can run unenforced, and an unmarked one can enable the
  feature.
- **`_FORTIFY_SOURCE`** (pending Q8, Q9, Q12). Today's `Red.objectSize`
  answers "unknown" for modes 0 and 1, so the capacity comparisons see
  the unknown-size sentinel and pass; arithmetic guards that do not use
  the size, such as `__fread_chk`'s overflow check of `size * nmemb`,
  still abort; the level-2 format checks (the flag of
  `__printf_chk` and its family: `%n` in a writable format) do not depend
  on sizes. A known-size rule is a TRUSTED change of the C semantics
  (F0). Activation (Q9) changes which header code is selected, so it is a
  documented driver setting replayed with the unit. The existing
  `Contract.chk` overapproximates the checking functions: where the check
  may fire it allows a late abort after work (`ChkLate`), even on a call
  C17 defines, such as a `strcpy` whose source and terminator fit. That
  contract is not the contract of an ISO C call. So F2b replaces it, for
  every admitted checking function, by its exact abort condition
  (TRUSTED), and proves that an admitted call C17 defines aborts only in
  the listed cases. The list is F2a's inventory, per admitted wrapper
  (wide-character and unlocked forms included where admitted), of the
  calls C17 defines that glibc's check aborts. Examples:
  `snprintf(buf, 8, "")` with a four-byte `buf` (defined, C17
  7.21.6.5p2; `__snprintf_chk` with the known size aborts) and its
  `vsnprintf` counterpart (7.21.6.12p2); `fread(buf, 1, 8, stream)` into
  a two-byte `buf` from a stream holding one byte (defined, 7.21.8.1p2–3;
  `__fread_chk` aborts on the requested size); and `%n` through a format
  glibc judges writable, at level 2 (7.21.6.1p8). Each is less defined
  than C17, so decision 72 applies: Q12 asks Kim to rule them once F2a
  has listed them, and none is admitted before the ruling. The `%n`
  decision needs an input the shared view does not have: whether the
  format lies in a mapping glibc judges read-only (a `const` object may
  be in read-only storage, C17 6.7.3p6, but the qualifier does not say
  it is), and glibc's own classification is not the image's permissions:
  it asks the loader (`_dl_readonly_area`), may fall back to
  `/proc/self/maps`, and treats a failure to inspect differently from a
  writable mapping. So F2b does not derive the verdict from
  `Image.perms`; it restricts the admitted domain: a `%n` through a
  string-literal format (in our `.rodata`) is admitted under the stated
  run-time premise that glibc classifies that read-only segment as
  read-only; any other format containing `%n` at level 2 gets a contract
  that allows the abort (every outcome glibc's inspection can give), a
  case less defined than C17 7.21.6.1p8 and so on Q12's list. The
  writable-format fixture of F3 is in that second domain.
  The exact contracts are glibc's, so the provider is part of the claim:
  a foreign definition of a `__*_chk` name from another library could
  check differently, and the loader model admits any definition of a
  foreign name (docs/TRUST.md). F2b makes the resolved provider (the
  pinned glibc's `libc.so.6`) an explicit premise of each verdict that
  uses those contracts, checked on the paths that can check it (the
  linked image's needed libraries and the resolved symbol's object) and
  stated as a run-time premise otherwise. The authoritative F3 job runs
  on the build hosts, whose glibc is the registered one; the hosted
  Ubuntu CI (glibc 2.39) reports its fortify results as drift
  observations, not as evidence for the contracts.
- **Line tables.** Trusted: the object model passes over `.loc` items, as
  it does over CFI (`itemsModel`; the file table `Program.files` is a
  field of the program, not an item, and is not in the model). The line
  rows are unverified metadata.
- **Variable locations** (pending Q11). Trusted: the meaning of the DWARF
  subset claimed, an interpreter over a machine state of the location
  forms the validator accepts: a register (`DW_OP_reg*`), an
  `%rsp`-relative slot (`DW_OP_breg7`) and `DW_OP_piece` composites over
  half-open PC ranges; and what a variable holds at a related source
  state. `DW_OP_call_frame_cfa` and `DW_OP_fbreg` through a CFA are
  excluded. The guarantee is for the *active* frame, the innermost one,
  whose registers and `%rsp` are the machine's: a suspended caller's
  frame is reached through unwinding, which reads the unverified CFI
  rows, so even its `DW_OP_breg7` entries are outside the claim (tested
  only). Proved: the validator's soundness, for every debugger-visible
  PC (instruction boundary) in every half-open range of an accepted
  entry, and every reachable machine state at that PC, the location
  holds the variable's value in the corresponding source state. The
  quantifier is over reachable states, not only over the states the
  simulation relates: so the passes provide a debug relation at every
  instruction boundary a range includes, and where they do not (inside a
  multi-instruction lowering, between a register's overwrite and the next
  related state) the validator splits the range or omits it, so no such
  PC is claimed vacuously. An entry's range therefore never spans an
  instruction where the location holds another value, and a PC reached on
  several paths is accepted only if the location holds that path's value
  on each of them. Emitted bytes
  are bound to the validated entries by a read-back of the assembled
  object's DWARF and its relocations (D2e2, D2e3), and, for a linked
  program, by a read-back of the linked DWARF that compares the decoded
  entries themselves with the validated ones (D2e4).
- **Reproducibility.** Tests, plus the records' and the replay's handling
  of mapped paths (R2a, R2b, R3), which change the inputs the driver's
  replay reconstructs for the linked-image check and the identity the AST
  record's check re-derives, parts of the driver docs/TRUST.md
  describes: those PRs are TRUSTED in that sense.

## 4. Dependencies on other work

| Dependency | Needed by | State |
|---|---|---|
| milestone 9, VLAs and `alloca` | S2a, S2b (dynamic allocations probed, with their exhaustion proof); P4 (the protector for functions with dynamic allocations) | semantics in progress; compiler slice not started |
| milestone 4, the builtins slice (object sizes through the intake) | F1 discharges its object-size part itself | semantics merged (builtins2); intake refuses `slice.builtin`; no owner |
| glibc's fortify wrappers through the intake and lowering (`extern __inline … __attribute__((__always_inline__, __gnu_inline__, __artificial__))`, macro forms, redirected aliases, `__builtin_constant_p` paths; F2a's inventory) | F2 | the frontend elaborates them; the C semantics and the intake limit them |
| milestone 14's line-table deliverable (no issue yet) | D1b1–D1b3, and everything in D2 that needs a line or a compilation unit | not started |
| milestone 8, optimisation passes and inlining | D2g, D2h | in progress |
| lean-verified-asm: CET bits chosen independently (IBT only, SHSTK only, both), for units with and without code (section 8) | C1c | not requested |
| lean-verified-asm: SHSTK acceptance of the backend's branch, conditional-branch and register-call shapes and of its references to non-entry code labels (section 8) | C2a (needed whichever branch shape it uses) | not requested |
| lean-verified-asm: debug-section emission on the printed path (section 8) | D2e1 | not requested |
| lean-c-frontend: `-fmacro-prefix-map=` applied to `__FILE__` (with `#line` names), `__FILE_NAME__` and `__BASE_FILE__`, each from R3's input spelling | R3 | not requested |
| lean-c-frontend: statement positions for statements without an expression | D1b4 | not requested |
| function-pointer F3a/F3b (#752 and its successor: calls through function pointers) | C2b's indirect-call fixtures (the `call r10` path) | in review |
| milestone 12's SQLite build through `lean-cc` | R4 | not started |

C1a to C1c have no function-pointer dependency: C1a pads every function
entry, whether or not its address is taken. Each cross-repository change
is filed and tracked before the PR that needs it is scheduled, and its
separate repin is that PR's predecessor (section 8).

## 5. The PRs

Each is about a day's review or less; a PR that would combine
independent review work is split below, with its end-to-end tests on the
last slice. **TRUSTED** marks a PR under the rule of section 3 (title
prefix TRUSTED, label `needs-human-review` where the trusted-base rule
asks for it). None changes the text of `VerifiedCCSpec/Correctness.lean`,
except P1 on Q1's recommended option and possibly F2c (each flagged
there), which wait for Kim.
Tests that a mutant must be killed by are named declarations in test
modules (not bare `#guard`s), so the mutation harness can credit them.

### S: stack-clash protection

- **S1a. The criterion and its proof for emitted code.** No dependency;
  not TRUSTED. `StackProbed` (section 3, with its exact forms and
  widths) and its register classifier (every constructor of Kraken's
  `Operation` and `AvxOperation` listed), in `VerifiedCC`;
  `emit_stackProbed`: every code section of every object `emit`
  produces, under any assignment that keeps values out of `%rsp` (as
  `place`'s allocatable registers do), is `StackProbed`; then the same
  for `compileObj`. Tests: named negative cases (a `sub rsp, 4097`, a
  step without its probe, a probe at `[rsp + 8]`, a load from `[rsp]` or
  a `lock`ed `cmp` in the probe's place, a `pop`, a negative `add rsp`,
  a `mov`, `lea` or `push` writing `%rsp`, a `call` through memory, a
  `notrack` call) and the emitter's `grow` and `shrink` across several
  guard pages.
- **S1b1. The classifier against Kraken.** Needs S1a; not TRUSTED. An
  instruction whose classifier omits `%rsp` leaves it unchanged; the
  `sub`, `add`, direct and register `call` and `ret` forms move it as
  stated; the probe's only access is its read at `%rsp`; tested on
  hand-built instruction witnesses.
- **S1b2. TRUSTED: the guarantee; the dated exception ends.** Needs S1b1.
  `StackFrontier` (section 3, with its domain) in `VerifiedCCSpec`, with
  its statement about the compiler; adjacency in the model's directives
  bound to adjacency of the placed instructions (`ObjSection.Models`);
  the proof for `compileObj`. Tests: a state at the top of the address
  space outside the domain; a `call` from `%rsp = stackLo` faulting on
  its push; a fitting frame ending exactly at `stackLo`. docs/TRUST.md
  (*The finite stack*) and docs/DRIVER.md: the exception's text becomes
  the guarantee, with its domain (the static frames of today's slice).
  The PLAN.md note is Kim's: the coordinator removes it through a PLAN
  PR when S1b2 merges. The flag stays recorded and changes no code
  (every frame is probed).
- **S2a. Dynamic allocations, the code.** Part of milestone 9's VLA and
  `alloca` slice; not TRUSTED. Its allocation sequence probes every page,
  and the slice proves the dynamic outcome itself (size and alignment
  arithmetic, exact-page boundaries, an allocation that does not fit
  reaching the witnessed guard fault, and restoration on the scope exits
  it supports), which the companion's fitting-reservation theorem does
  not give.
- **S2b. TRUSTED: the guarantee for dynamic allocations.** Needs S2a and
  S1b2. `StackProbed` gains the allocation form (with the same exactness
  and its own negative witnesses), and `StackFrontier`'s domain is
  extended to dynamic frames. Until S2b, the guarantee's domain is
  static frames, and a unit with a dynamic allocation compiled with
  `-fstack-clash-protection` is refused.

### P: the stack protector

The backend checks its own protected code by proof, not with the
companion's `Target.stackProtector` check, which refuses its epilogues
and mixed units (section 2).

- **P1. TRUSTED: the mode, the canary premise and the failure call.** No
  dependency (pending Q1, Q5). The protection mode in `Compile.Opts` (no
  default value) and its projection to the loaded image; the
  mode-conditioned premise of section 3 in `Open.LinkLoaded`'s family,
  the reserved span in the common memory-operation and allocation
  premises and in the machine data `extRet` and `callIn` supply; the
  synthesized `__stack_chk_fail` (its definition in the image, its arity
  and contract, the run-time resource premise, the boundary of the
  call, and what is refused when it is supplied by something other than
  the supported C library); and the freestanding refusal (Q5). Exact
  text to the coordinator. Named tests and mutants on each clause, among
  them an environment memory operation on the span during a pending call
  and an allocation announced over it, both excluded by the premise.
- **P2a. The canary slot.** No dependency. A protected function's frame
  gets an 8-byte slot directly below the return address, at
  `[B - 16, B - 8)`, above every slot. The layout property stated is
  exactly that: the slot lies between every slot and the return address
  in address order, so a write that proceeds upward from inside a slot
  past its end reaches the canary before the return address; nothing
  else is claimed (an out-of-bounds write may skip it, C17 6.5.6p8). An
  unprotected function's frame is byte-identical to today's. The frame
  lemmas and `Assignment.Valid` re-proved; the slot is emission's own
  reserved bytes.
- **P2b1. The store and the check.** Needs P1 and P2a. The prologue
  copies `%fs:0x28` into the slot through a scratch register; every
  epilogue compares the slot with `%fs:0x28` before its restores,
  addressing the slot by the same large-offset forms as the other frame
  accesses (no signed-32-bit assumption), and on a match falls through.
  Proofs: `Emit.correct` with the slot invariant of section 3, and
  `Emit.total`, for the matching path.
- **P2b2. The failure block.** Needs P2b1. The mismatch branch in the
  backend's own form (`lea`, `cmov`, `jmp r11`) to a failure block placed
  in the function after its trampolines. Its `lea`'s RIP-relative
  displacement is bounded by the function's code size: P2b2 proves that
  bound from a code-size bound in `Emit.total`'s domain, and adds that
  bound (with its refusal in the failure census) if the domain has none,
  as is the case today for the block jumps' `lea`s (reported to the
  coordinator as pre-existing). Any such bound that refuses a source the
  intake admits today changes the admission domain, so it is a TRUSTED
  change of the intake with `Main.total_intake` re-established, or it is
  proved never to bind on the existing domain; the same rule applies to
  C1a and C1b, whichever lands first. The failure block calls
  `__stack_chk_fail` from inside the intact frame, with `%rsp` where the
  body keeps it (16-byte aligned for calls), as GCC does: the frame, the
  canary slot and the return-address slot are not released or written,
  so the CFI rows of the body apply and a debugger stopped in the helper
  recovers the protected function's caller (checked in the `unwind`
  area), `ShstkOk`'s slot rule holds, and no `%rsp` adjustment is made,
  so the block is `StackProbed` (tested with the protector, stack-clash
  protection and SHSTK together). At an exact fit the call's push faults
  in the guard, which is the finite stack's ordinary outcome.
- **P2b3. The failure-edge theorem.** Needs P2b2. Section 3's three
  statements: arrival and the outcome under the progress premise, from a
  well-formed activation at the mismatch edge; and the edge-specific
  prefix implication, over a run from related initial states (the
  matched prefix through the edge, with the source's UB or contract
  violation already witnessed in it, its UB class as Q2 rules). Tests in
  the model: the exact-fit boundary (the guard fault at the call).
- **P3. TRUSTED: the driver setting and the tests.** Needs P2b3. Flag
  parsing into the mode, the records and replay (section 6).
  `-fstack-protector-strong` protects every function with an array or an
  address-taken object, a superset of GCC's `-strong`;
  `-fstack-protector-all` protects every function; `-fstack-protector`
  protects the `-strong` set (pending Q3); `-fstack-protector-explicit`
  stays refused; `-fno-stack-protector` turns protection off, the last of
  these options winning, which today's driver does not do. The
  predefined macros follow GCC 11.5: `__SSP__=1` under
  `-fstack-protector`, `__SSP_STRONG__=3` under `-strong`, `__SSP_ALL__=2`
  under `-all`, none when protection is off; recorded and replayed.
  Tests: a source fixture that reads each macro; the structural
  differences (the slot, the store, the checks, the failure block and its
  import, the frame size and CFI) for each mode; a same-unit mix of
  protected and unprotected functions; separate links with mixed
  records; a controlled fixture in which a gcc-compiled callee overwrites
  the caller's canary slot through a pointer the caller passes, so the
  mismatch branch is known to be taken, stopped with glibc's message and
  abort status, run with ordinary stack headroom (the library's own path
  needs more than the call's entry); a corpus with protection on giving
  the same output as without.
- **P4. Dynamic allocations under the protector.** Needs P3 and
  milestone 9's VLA and `alloca` slice. Functions with a VLA or `alloca`
  join the `-strong` set, with the slot, invariant and failure-edge
  proofs over dynamic frames. Until P4, a unit with a dynamic allocation
  compiled with a protector option is refused.

### C: control-flow protection

- **C1a. TRUSTED: `IbtOk` and the landing pads.** No dependency (pending
  Q4, Q10). `IbtOk` (section 3) and `emit_ibtOk` over the model. On the
  recommended Q10 option, emission puts `endbr64` at every function
  entry and at every label a `lea` of our code names for a tracked
  transfer (every block label, since every jump between blocks is
  indirect, and every trampoline; with the protector, every failure
  block, once P2b2 has added them). `Emit.correct` over the extra
  no-operation instructions; the larger code needs the code-size bound
  of P2b2, which whichever of C1a and P2b2 lands first adds. Tests: a
  mutant without one block label's `endbr64` refused by `IbtOk`'s named
  test; data labels and foreign references outside the predicate. The
  combined fixture (a unit with both the protector and IBT, whose
  failure blocks are padded) lands with whichever of C1a and P2b2 lands
  second.
- **C1b. The companion's CET check, proved to pass.** Needs C1a. Emission
  runs the companion's checker with `Target.cet`, and `Emit.total` is
  extended to that `X86Asm.check` path: its landing-pad check, and its
  range, link and architecture checks beyond `Program.check`, proved to
  pass on the admitted domain (or a rejection decided upstream, in the
  admission domain, with totality proved on that domain).
- **C1c. TRUSTED: the note, the driver and the link fixtures.** Needs C1b
  and the companion's independent CET bits (section 8). The property
  note has exactly the mode's bits, IBT only under `branch`, for a unit
  with code and a unit without alike. The driver reads the assembled
  object's note back and refuses the object if its bits are not those.
  Driver: `-fcf-protection=branch` accepted, `-fcf-protection=none`
  turning it off, the last winning; `__CET__` predefined as GCC does
  (bit 0 for branch); recorded and replayed (section 6). Tests: the note
  of our objects for `branch` and `none`, for a unit with functions and
  for a declarations-only and a data-only unit; the IBT bit of a link
  whose every relocatable input is IBT-marked (inputs inspected, gcc's
  built with `-fcf-protection=branch`, startup objects included), with an
  unmarked relocatable control that removes it and an unmarked shared
  library, tested separately, that does not; `ld -z cet-report=warning`
  reporting no missing IBT for our objects (IBT warnings told from SHSTK
  ones); a source fixture that reads `__CET__`.
- **C2a. TRUSTED: `ShstkOk`.** Needs C1c and the companion's SHSTK shapes
  (section 8), which it needs whichever branch shape it uses (with
  direct block branches, register calls still need acceptance).
  `ShstkOk` (section 3) and `emit_shstkOk`, with tests on the
  unconditional and the `cmov` conditional block branches, a callback,
  and a return to a suspended caller.
- **C2b. TRUSTED: shadow-stack modes in the driver, and the run-time
  harness.** Needs C2a and function-pointer F3a/F3b. The note's SHSTK
  bit for `return` and `full`; `-fcf-protection=return`, `=full` and
  bare `-fcf-protection` (`full`) accepted, with `__CET__` bit 1.
  `-mshstk` stays refused: GCC defines `__SHSTK__` under it, and the
  frontend has neither the macro nor the shadow-stack builtins. Tests:
  the exact bits for every mode; indirect calls through function
  pointers. Run-time checks, each reported separately: the linker's
  merged bit on the executable; enablement, either by the loader where
  the host's C library does it, or by the fixture on a path that never
  returns through a frame entered before enablement (the
  `arch_prctl(ARCH_SHSTK_ENABLE)` system call made inline, then the
  measured code entered, and the process ended by `_exit`); the
  thread's status (`ARCH_SHSTK_STATUS`). A host without the feature is
  reported as skipped, with the reason; an enablement or return failure
  on a capable host is a failure.

### F: `_FORTIFY_SOURCE`

- **F0. TRUSTED: object sizes that are known.** No dependency (pending
  Q8). A rule for `__builtin_object_size` and
  `__builtin_dynamic_object_size` that keeps the unevaluated-operand rule
  (the argument is not evaluated, as today: `p++` does not increment `p`)
  and specifies the four modes: modes 0 and 2 the bytes from the pointer
  to the end of the whole object, modes 1 and 3 to the end of the closest
  enclosing subobject; where the pointer may point into one of several
  objects, the maximum (modes 0 and 1) or the minimum (modes 2 and 3),
  and only when every possible target and offset is bounded: if any
  possible target is not (a conditional operand selecting a local array
  or an opaque incoming pointer), the unknown answer; an operand with a
  side effect also gives the unknown answer, unevaluated, as GCC 11.5
  gives (with `char a[4], b[8]`, `i ? a : b` gives 8 in mode 0 and
  `i++ ? a : b` gives `(size_t) -1`, `i` unchanged; tests for both the
  answer and the lack of evaluation); a pointer one past
  the end of the object the mode selects gives 0 (for
  `struct { char a[4], b[4]; } s`, `s.a + 4` gives 4 in mode 0 and 0 in
  mode 1, as GCC 11.5 gives; a fixture); where the object is not known, the sentinels
  `(size_t) -1` (modes 0 and 1) and `0` (modes 2 and 3). The analysis is
  syntactic over the operand (the address of a named object, array
  decay, member access, constant offsets, both arms of a conditional),
  evaluated in the caller's context once a wrapper is inlined (F2c), so
  a wrapper's parameter carries the caller's object. The dynamic form
  gives the static form's answers (no run-time size information) unless
  a ruling asks otherwise. Tests: whole object against subobject,
  maximum against minimum, one past the end against unknown (in modes 0
  and 1, where they differ), the shared answer of the static and the
  dynamic forms, a partially unknown target set, side-effecting and
  invalid pointer operands left unevaluated, and the boundary sizes (one
  less, equal, one more).
- **F1. TRUSTED: object sizes through the intake.** Needs F0. It
  discharges milestone 4's builtins slice for the object-size builtins:
  the intake's object-size refusal in `Frontend/Slice.lean` lifted
  (trusted), and the lowering and its proofs for the builtin nodes, which
  can merge first as an untrusted PR.
- **F2a. The wrapper inventory.** Needs nothing. A document, against
  glibc 2.34 and the frontend's advertised GNU C 4.2.1, for each
  configuration Q9 allows (with and without `__USE_EXTERN_INLINES`, and
  `-Os`, under which glibc selects other paths, such as `vprintf`
  through `__vprintf_chk` rather than `__vfprintf_chk`): the expansion
  of every wrapper reached at levels 1 and 2 (functions, macros such as
  `snprintf` and `printf`, which use macros because `__va_arg_pack` is
  not defined for GCC 4.2.1, redirected aliases, `__builtin_constant_p`
  paths as in `fgets` and `fread`, and checking calls absent from
  `chkSpec?`), per call form (a call through the macro, and one that
  suppresses it, `(printf)(…)` or after `#undef`, C17 7.1.4p1), with the
  result recorded separately for the pinned frontend's macro
  configuration (where suppression reaches the unfortified function)
  and for stock GCC's inline configuration (where it does not: GCC 11.5
  still calls `__printf_chk` for `(printf)("%s", p)`), so the oracle for
  each row is the configuration it is compared with; which level fortifies
  each (`printf` only above level 1); and, per wrapper, the calls C17
  defines that its check aborts (section 3), for Q12. It also says how
  the expansions change if the advertised version is raised (level 3
  needs GCC 12's gate). The frontend folds `__builtin_constant_p` during
  elaboration, before any inlining, so a wrapper's test of its parameter
  takes the non-constant path; the inventory says what that selects. It
  fixes the admitted wrapper matrix the rest of F uses.
- **F2b. TRUSTED: exact checking contracts.** Needs F2a (pending Q12).
  `Contract.chk` replaced, for every admitted checking function, by its
  exact abort condition (the `%n` input of section 3 included); the
  proof that an admitted call C17 defines aborts only in the cases Q12
  admits; and the checked-provider binding: the driver installs those
  contracts for the `__*_chk` symbols on the ordinary and the standalone
  checked links and their replay, so a call of one is not judged under
  a generic foreign contract.
- **F2c. TRUSTED: the wrappers through the intake.** Needs F1 and F2b,
  one PR per wrapper mechanism (inline-only `gnu_inline` and
  `always_inline` functions, each with its linkage case, C17 6.7.4p7;
  macro forms; redirected aliases; variadic definitions). The intake's
  inline-only and variadic-definition refusals (`Frontend/Slice.lean`)
  lifted only for wrappers whose exact contract and Q12 ruling are in
  place, the rest still refused, under any macro setting (including a
  forced `-D__OPTIMIZE__`); the wrapper lowered in the caller's context.
  The main theorems cover only programs with `C.Linked.WF`, whose
  `noInlineOnly` excludes live inline-only bodies, and the inline
  resolution model asks a used inline-only body's external definition
  to be in the C units, which a glibc wrapper's (`fread`'s) is not (C17
  6.7.4p7). So F2c's first slice is the trusted source-side change:
  either a source normalization of the admitted wrappers with its
  semantic bridge, or the change of `C.Linked.WF` and the inline
  resolution model for an inline-only body whose external definition is
  foreign, with the main totality and refinement instances
  re-established; if that changes `Correctness.lean`'s text, it waits
  for Kim.
  The gate is at the checking call itself, so it also sees the macro
  forms (a forced `__OPTIMIZE__` at level 2 makes `printf` expand
  straight to `__printf_chk`, with no builtin or inline definition to
  refuse): a call of a `__*_chk` function whose exact contract is not
  installed is refused at intake, whether it came from a macro or was
  written explicitly. F2c's first slice adds that gate; until it lands,
  such calls remain ordinary external calls, as today (section 2).
- **F3. TRUSTED: activation and the end-to-end tests.** Needs F2c
  (pending Q9). The predefined-macro policy of Q9 for every `-O` level,
  with GCC's precedence (the command line's `-D` and `-U` after the
  predefined macros, in order), recorded and replayed; level 3 as F4 or
  Q13 decides. Tests: the effective level and the header environment
  asserted before the corpus runs (`__USE_FORTIFY_LEVEL`,
  `__USE_EXTERN_INLINES` and the other `features.h` results compared with
  gcc's at the same options, explicit overrides included). Each matrix
  entry (a wrapper, a call form, an effective level and a configuration)
  has one expected outcome: checked, unfortified or refused. For every
  checked entry, a structural assertion that its check is present (the object calls the
  checking function, from a fixture that prevents the compile-time
  discharge GCC is allowed, such as `printf("%s\n", s)` becoming `puts`)
  and a semantic one that it is exercised (the entry's actual check: an
  overflow for a size check, a `%n` through a writable format for a
  format check), stopped with glibc's message, compared with F2a's
  oracle for that entry's configuration (gcc under the GNU C 4.2.1 macro
  configuration where the frontend has it, so an expected header
  difference from stock gcc is not counted as a regression); each independent check of a wrapper witnessed on its
  own, with the checks before it satisfied (`snprintf`'s size check and
  its `%n` check separately); for an unfortified entry (a
  suppressed-macro call under the frontend's configuration), that it
  calls the unchecked function and behaves as C17 says; for a refused
  entry, the refusal; defined cases at the size boundaries the source defines,
  zero lengths and `snprintf(NULL, 0, …)` (n zero allows a null `s`, C17
  7.21.6.5p2), told apart from library precondition violations (C17
  7.1.4p1, 7.24.1p2).
- **F4. TRUSTED (on option (a) of Q13): level 3.** Needs F3 (pending
  Q13). On option (b) it is a documentation and diagnostic PR, TRUSTED
  only if it changes a trusted document. The frontend advertising a GCC
  version that glibc's level-3 gate accepts (with the header constructs
  that newer version selects through the intake), and a dynamic object
  size from run-time information, with a run-time-sized object witness;
  or, as Q13 rules, level 3 documented as giving level 2, with a
  diagnostic.

### D: debug information

- **D1a. TRUSTED: the object model passes over `.loc`.** No dependency.
  As #637 did for CFI: `itemsModel` skips `.loc` items, which move no
  offset; named tests that the model, the offsets and the placement are
  the same with and without them, and that a `Program.files` table
  changes neither; mutants as #637's. This is the model only:
  `Emit.total`'s acceptance of rows and files is D1b2's.
- **D1b1. Positions through the passes.** Needs nothing. Each
  expression's presumed file and line (`SrcPos`) carried through `Lc`,
  `Cfg` and `Mx` as annotations no semantics reads; statements without
  an expression (a bare `return`, `break`, `goto`) get the position of
  the nearest enclosing one until D1b4.
- **D1b2. Line rows and the file table.** Needs D1a and D1b1. One `.loc`
  before the first instruction of each sequence that has one, coalesced,
  never left pending after a sequence that emits nothing. The file table
  and the rows are built together so the companion's checker accepts
  both: a presumed name or line it refuses (C17 6.10.4p3–4 allows names
  and lines it does not, such as `#line 1 ""`) drops the row and keeps
  the name out of the table, never refusing the program. `Emit.total`
  updated for rows and a nontrivial table. Tests: an unrepresentable
  presumed name, the largest valid `#line` operand (2147483647), and a
  sequence with no instructions.
- **D1b3. TRUSTED: `-g` in the driver, records and replay.** Needs D1b2.
  PLAN.md gives line tables to milestone 14; D1b1–D1b4 implement that
  deliverable on its behalf and are gated by its exit criterion (the
  Meson `-g` build), and the work below depends on them. Levels and
  versions are independent settings, as GCC 11.5 has them (determined
  against it and documented): the level from `-g0`, `-g1`, `-g2`, `-g`,
  `-ggdb` (the last wins; `-g0` turns debug information off; `-g1` is
  line tables and functions without local variables), the version from
  `-gdwarf-N` (which also turns debug information on where GCC's does),
  and `-gdwarf`; the versions accepted are those the host `as` writes on
  the printed path, each output checked with `readelf`; `-g3` refused
  (GCC's macro information, not emitted). Prefix maps have one owner:
  the compiler maps every name it writes and never passes the user's
  list to `as`. Neither assembler route alone gives the compilation
  directory without touching other names (with `as` 2.41, `.file 0` sets
  `.debug_line`'s directory 0 but not the CU's `DW_AT_comp_dir`, and a
  `--debug-prefix-map` rule for the directory also remaps a `.file` name
  under it), so D1b3 sets `.file 0` and passes `as` the single rule
  `--debug-prefix-map=<working directory>=<its mapped spelling>`, a
  recorded spelling that need not exist on the host, and refuses, with a
  stated reason, only a map under which some mapped file name still
  starts with the physical working directory (where that rule would map
  it twice). Tested with a destination absent from the host, in the
  two-root and the `-S` fixtures, and with the refused case. Under `-S`, the `.s` carries the
  mapped names and directory it can carry; the DWARF version is an
  assembler option, and docs/DRIVER.md names the assembler invocation
  that reproduces `-c`'s object from the `.s`. The debug settings are
  recorded in the unit record and the AST records, and replay uses them
  (the printed assembly, whose digest the record keeps, has the `.file`
  and `.loc` directives). On this path the host `as` writes its own
  assembler-language compilation unit; D2e1 replaces it. Tests: `gdb`
  sets a breakpoint by line and `bt` names file and line through
  compiled frames, with and without `-O`; a `backtrace()` fixture through
  compiled frames; the `unwind` area with `-g`; the level and version
  combinations; the complete debug sections of one source compiled under
  a map from two roots, byte-identical and with no unmapped root, with
  overlapping and chained rules (`/old=/middle` and `/middle=/final`
  mapping `/old/a.c` once); `-S` then the documented assembly against
  `-c`. CI installs `gdb` for these.
- **D1b4. Statement positions.** Needs D1b3 and the frontend's statement
  positions (section 8). A bare `return`, `break` or `goto` gets its own
  line; a breakpoint on a standalone `break` stops there.
- **D2a. TRUSTED: the meaning of a variable location.** No dependency
  (pending Q11). The interpreter of section 3, for the active frame, and
  what a variable holds at a reachable state. Exact text to the
  coordinator.
- **D2b1. Variable identity through the middle end.** No dependency. The
  first slice's domain: parameters and block-scope objects of automatic
  storage duration that are not VLAs (a block-scope `static` is one
  persistent object with a symbol, not a slot, and is left to a later
  `DW_OP_addr` slice; a VLA waits for milestone 9). A debug map from
  each source variable instance (declaration, scope, and the instance a
  block's re-entry creates, C17 6.2.4p6; shadowing kept apart, 6.2.1p4),
  with its width and representation, to its `Lc` slot or temporary,
  carried by `linearise` and SSA renaming, with per-point availability;
  no effect on any semantics. Uninitialised values are unavailable.
  Tests at each pass boundary.
- **D2b2. Variable identity through the back end.** Needs D2b1. The map
  carried by selection, SSA destruction with its edge copies, and
  placement, to the locations of the final code, with a debug relation
  at every instruction boundary where a location is proposed (at a
  merge, before the edge moves the value is in the argument's home and
  after them in the parameter's). Tests at each pass boundary.
- **D2c. The validator.** Needs D2a and D2b2. Checks each proposed entry
  at every instruction boundary of its half-open range, for every state
  reaching it, splitting or omitting ranges where no debug relation
  holds. Tests: an overlong range covering an instruction where the
  location holds another value, rejected; a join where the candidate
  register holds a value other than that path's variable on one incoming
  edge, rejected; and, as a positive control, a join where one register
  holds the right value on each path (`x = 1` on one, `x = 2` on the
  other), accepted. Its time and peak memory are measured and reported
  per pass on the corpus; the whole-compiler measurement on
  `sqlite3.c` (PLAN.md's ceiling of 3× `gcc -O1`) comes with milestone
  12's SQLite build.
- **D2d. Its soundness proof, at `-O0`.** Needs D2c. `validate_sound`.
- **D2e1. The DWARF producer.** Needs D2d, D1b3 and the companion's
  debug sections on the printed path (section 8). At level 2: the C
  compilation unit (bound to the line table by `DW_AT_stmt_list`, so the
  host `as` writes no competing one), subprogram, scope, parameter and
  variable DIEs, and type DIEs for the C types of D2b1's domain: base
  types, pointers, arrays of known size, structures and unions (their
  members), enumerations and qualified and `typedef` names (C17 6.2.5);
  a variable of another type gets no entry and counts as unavailable, and the location lists, in the format of
  the version: DWARF 5 `.debug_loclists` under `-gdwarf-5` and the
  default, the DWARF 4 `.debug_loc` under `-gdwarf-4`, and line tables
  only (no locations, documented) under an older version. At level 1:
  functions and line tables, no variables or locations.
- **D2e2. TRUSTED: the object read-back, DWARF 5.** Needs D2e1. A
  read-back of the assembled object: its entries (types, scopes,
  expressions, piece sizes, half-open ranges) are the validated ones, and
  each range end, resolved from its relocation's symbol and addend (a
  section symbol included: GNU `as` 2.41 writes `f + 1` for a local `f`
  as `.text` plus an offset), is the validated function's section and
  offset. Tests: one CU per object, its `DW_AT_stmt_list` reference, a
  local function's ranges, and a mutated relocation addend rejected.
- **D2e3. TRUSTED: the object read-back, DWARF 4.** Needs D2e2. The same
  for `.debug_loc`.
- **D2e4. TRUSTED: the linked read-back.** Needs D2e2 and D2e3 (for the
  linked DWARF 4 lists). The linked
  program's DWARF read back against the linked image and compared with
  the validated entries of each surviving function: the decoded
  variables, types, scopes, expressions, piece sizes and ranges, as well
  as the presence of the debug sections, the resolution of the CU's
  `DW_AT_stmt_list` and location-list references, and each range at its
  function's linked address (with the load bias of a PIE taken as the
  image's).
  The claim covers the functions that survive the link and the programs
  the read-back accepts; none for a stripped program. Tests: a kept
  function whose debug section is missing, or whose reference is
  redirected, refused; and an entry whose references and range are
  valid but whose expression differs, refused.
- **D2f. The observation-point oracle.** Needs D2e2, D2e3 and D2e4. Fixtures with
  defined, stable values (none whose value depends on unspecified
  evaluation order, C17 6.5p3) and explicit expected values at each
  observation point at `-O0` (calls, volatile accesses, marked
  statements), checked through `gdb` in frame 0 (the active frame); the
  same fixtures at the optimisation levels; a caller-frame check (`up`)
  as a test outside the claim.
- **D2g. Locations under optimisation.** Needs D2f and milestone 8's
  passes. Every pass, whenever it is introduced or reordered, carries the
  debug map with a proof that it re-establishes the validator's
  preconditions (or drops entries), and `validate_sound` is extended
  over the composed optimised simulation; locations are emitted at an
  `-O` level only once its actual pass set has both, and before that the
  level gets line tables only. One PR per pass if needed.
- **D2h. Inline scopes.** Needs D2g and milestone 8's inliner, with the
  same rule for the inliner and for every pass after it: the validator
  runs on the composed output after inlining and the later passes, and
  `validate_sound` covers it before inline locations are emitted. The
  inline-instance encoding (`DW_TAG_inlined_subroutine` with its
  abstract origin and ranges, from the companion, whose producer change
  and repin come first) and the object and linked read-backs of it
  (TRUSTED changes of D2e2–D2e4's readers). A fixture with two inline
  instances of one declaration told apart, read back from the object
  and the linked program.

### R: reproducibility

- **R1. Reproducibility tests.** No dependency. A `repro` area in
  `tests/run.sh`: the same inputs compiled twice, and in parallel, give
  byte-identical assembly, objects, unit records, archives (`ar` in
  deterministic mode) and checked executables; working-directory
  independence for one absolute source. The translation-time macros
  (C17 6.10.8.1 gives their formats; that `SOURCE_DATE_EPOCH` gives
  their value, in UTC, is GCC's policy, which the frontend follows): a
  unit that prints its `__DATE__` and `__TIME__`, compiled under a fixed
  epoch, whose output is asserted to be that epoch's UTC date and time,
  through compile, checked link and `--check-image`; and under a second
  epoch, differing in both date and time of day, which must change both.
  `__TIMESTAMP__` is the modification time, in local time, of the file
  that contains its expansion, so the mtimes of the sources and headers
  that expand it and the time zone are inputs: a test fixes them, with
  an included header that expands the macro, and compares; the
  identical-inputs rule in docs/DRIVER.md lists them. Without
  `SOURCE_DATE_EPOCH`, `__DATE__` and `__TIME__` are the wall clock and
  no output that uses them is claimed reproducible. Expected differences
  until R2b, recorded as such: an ordinary source copied to two roots
  (different tag, so different labels, and different note paths), and
  relative source arguments from two working directories (the note
  records the directory). It extends, and does not repeat, the existing
  comparisons of section 2.
- **R2a. TRUSTED: the reader and the resolver.** Needs R1 (pending Q6).
  The replay and the AST record's check accept a record with logical
  paths and a logical tag, and find each logical root's physical root
  through a driver option given on both entry points (the checked link
  and standalone `--check-image`), refusing an ambiguous or missing
  mapping, never by inverting the maps (ambiguous when two roots map to
  one). The new format versions of the source note, the frozen note and
  the AST record are read alongside the current ones, which the writers
  still produce and the readers still accept. Tests: hand-made logical
  records replayed from two roots, and a standalone `--check-image`
  with the original source root made unavailable, which succeeds only
  through the supplied root, and refuses when no root is given.
- **R2b. TRUSTED: stable identity and the writer.** Needs R2a. The
  writers switch to the new versions and, in the same PR, the readers
  stop accepting the old ones: an old record is refused by the format
  dispatcher with a message naming the rebuild, distinct from the
  stale-recompile message (`CUnit.staleMessage`, for a record that
  decodes and recompiles to other assembly). Under a
  prefix map, an ordinary unit's tag comes from its logical (mapped)
  path, as a frozen unit's already does, and the AST record's check
  re-derives it the same way. Every path-bearing part of the records is
  written logically under one stated policy: the unit record's fields
  (source, canonical path, directory, `-I` and `-include` operands,
  include-path environment); in the AST record, the positions of both
  embedded ASTs (the elaborated and the pruned), which are then logical
  already: the replay of an AST record (`AstRecord.checkSource`
  compiling the embedded AST) applies no map to them again (the chained
  map fixture of D1b3 is run through `--check-ast-record` too); the
  system classification is kept by physical origin, independently of
  the display paths. The present sidecar records only a set of presumed
  system file names (`systemFiles`), not a per-declaration origin and
  system status, so R2b needs that origin data from the frontend's
  interface (a producer request, section 8, repinned first); until then
  a map under which a mapped user name would collide with a mapped
  system name is refused before the record is written. A test checks
  the original and mapped forms give the same intake; and the
  frozen intake data where it has paths. Program values are not
  rewritten (a `__FILE__` string keeps the name the program observes, as
  the macro maps make it, C17 6.10.8.1). Logical names are checked for
  duplicates independently of tag suffixing: two units with one logical
  name are refused, whether given in one invocation (`lean-cc a.c b.c`,
  where `uniqueTag` would otherwise suffix them) or built separately and
  linked, naming both units and the maps. Tests: those two refusals;
  one source in two roots giving the same tag, records and objects; the
  AST records of one source in two roots compared, and both replayed.
- **R3. TRUSTED: `-ffile-prefix-map=` and `-fmacro-prefix-map=` for C
  input.** Needs the frontend (section 8) and R2b. `-fmacro-prefix-map=`
  maps the expansions of `__FILE__` (the presumed name, `#line` names
  included, C17 6.10.4p4 and 6.10.8.1), `__FILE_NAME__` (the basename of
  the presumed name, taken first and then mapped, as gcc 14.2 does) and
  the GNU `__BASE_FILE__` (the primary input's spelling, which `#line`
  does not change), while the presumed location
  itself (for diagnostics and line tables) is unchanged;
  `-ffile-prefix-map=` is both that and `-fdebug-prefix-map=`. Several
  maps, overlapping maps, and uses in directives (`#include __FILE__`)
  follow gcc 11.5's behaviour, determined against it and documented;
  `__FILE_NAME__`, which GCC 11 does not have, follows gcc 14.2's
  (witnesses: with presumed name `/old/f.c`, the rule
  `/old/f.c=/new/g.c` leaves `"f.c"` and the rule `f.c=g.c` gives
  `"g.c"`). The records keep each rule as
  given when its match side is not under a mapped root (a lexical
  prefix such as `generated-=published-` needs no directory and is kept
  literally), and as a logical root through R2a's resolver when it is,
  with its replacement; replay reconstructs the physical match sides of
  the latter, in order, so two checkouts with rules `/checkout/a=/src` and
  `/checkout/b=/src` record the same rules and a replay in either
  checkout maps its own spelling. A `#line` that names a path under a
  mapped root keeps that literal name in both checkouts, so a rebased
  rule can match it in one and not the other; such a source is outside
  the cross-root claim (documented, and tested in compile and replay).
  The mapped `__FILE__` is a GCC-compatible, flag-conditioned change of
  the string a program observes, which C17 6.10.8.1 fixes as the
  presumed name: R3 documents it in docs/C-SEMANTICS.md (trusted) as
  distinct from the unflagged C17 rule. `__builtin_FILE()` is not implemented
  by the pinned frontend (a call of it is refused); R3 documents that,
  and section 8 lists it as a separate request.
- **R4. Testing item 8.** Needs milestone 12's SQLite build, D1b3, R2b
  and R3: SQLite built in two directories in one job and on two separate
  hosts (separate CI runs with the toolchain and inputs pinned, the
  artifacts compared), with `-g`, the prefix maps, a fixed
  `SOURCE_DATE_EPOCH`, fixed mtimes for every source and header and a
  fixed time zone, and archives, including an artifact that expands
  `__FILE__`, `__DATE__` and `__TIME__`.

### Prerequisites

| PR | Needs |
|---|---|
| S1a, P1, P2a, C1a, F0, F2a, D1a, D1b1, D2a, D2b1, R1 | nothing |
| S1b1 | S1a |
| S1b2 | S1b1 |
| S2a | milestone 9's VLA slice |
| S2b | S2a, S1b2 |
| P2b1 | P1, P2a |
| P2b2 | P2b1 |
| P2b3 | P2b2 |
| P3 | P2b3 |
| P4 | P3, milestone 9's VLA slice |
| C1b | C1a |
| C1c | C1b, the companion's independent CET bits (filed and repinned first) |
| C2a | C1c, the companion's SHSTK shapes (filed and repinned first) |
| C2b | C2a, function-pointer F3a/F3b |
| F1 | F0 |
| F2b | F2a, Q12 ruled |
| F2c | F1, F2b |
| F3 | F2c |
| F4 | F3, Q13 ruled |
| D1b2 | D1a, D1b1 |
| D1b3 | D1b2 |
| D1b4 | D1b3, the frontend's statement positions (filed and repinned first) |
| D2b2 | D2b1 |
| D2c | D2a, D2b2 |
| D2d | D2c |
| D2e1 | D2d, D1b3, the companion's debug sections on the printed path (filed and repinned first) |
| D2e2 | D2e1 |
| D2e3 | D2e2 |
| D2e4 | D2e2, D2e3 |
| D2f | D2e2, D2e3, D2e4 |
| D2g | D2f, milestone 8's passes |
| D2h | D2g, milestone 8's inliner, the companion's inline-instance DIEs (filed and repinned first) |
| R2a | R1 |
| R2b | R2a, the frontend's per-declaration origin (filed and repinned first) |
| R3 | R2b, the frontend's macro maps (filed and repinned first) |
| R4 | milestone 12's SQLite build, D1b3, R2b, R3 |

S1a is the first PR (no dependency, and it leads to the end of a dated
exception).

## 6. Driver changes, in one place

| Flag | Today | Then |
|---|---|---|
| `-fstack-clash-protection` | accepted, dated exception; no code change | S1b2: accepted, the guarantee; still no code change; a dynamic allocation refused under it until S2b |
| `-fstack-protector`, `-strong`, `-all` | refused | P3; a dynamic allocation refused under them until P4 |
| `-fno-stack-protector` | accepted, changes nothing | P3: turns protection off, last wins |
| `-fstack-protector-explicit` | refused | refused (no `stack_protect` attribute in the frontend) |
| `-fcf-protection=branch` | refused | C1c |
| `-fcf-protection`, `=full`, `=return` | refused | C2b |
| `-fcf-protection=none` | accepted, changes nothing | C1c: turns IBT off, last wins; C2b: also SHSTK |
| `-fcf-protection=check` | refused | refused (GCC's link-time consistency check under LTO, which has no meaning here) |
| `-mshstk` | refused | refused (`__SHSTK__` and the builtins are not supported) |
| `-g`, `-g1`, `-g2`, `-ggdb`, `-gdwarf`, `-g0` | refused (`-g0` accepted) | D1b3: levels and versions as independent settings |
| `-gdwarf-N` | refused | D1b3: the versions the host `as` writes on the printed path |
| `-g3` | refused | refused (no macro information) |
| `-fdebug-prefix-map=` | accepted, maps nothing | D1b3: the compiler maps every debug name, the compilation directory included (one owner, never passed to `as` as a list); R2b: also the records' paths |
| `-ffile-prefix-map=`, `-fmacro-prefix-map=` | refused when compiling or checking C; kept for `-E`, `-M`, `-MM` | R3 |
| `-D_FORTIFY_SOURCE=N` | a macro; glibc's gate stays off in the predefined environment (no `__OPTIMIZE__`); forced on, a wrapper's object-size nodes are refused at intake | F3; until a wrapper's F2c lands it stays refused under any macro setting |

Every acceptance comes with the setting carried out and the refusal
table in docs/DRIVER.md updated in the same PR. Each PR that accepts a
setting states, for each compile entry point, whether it accepts it and
how its formats encode it:

- an ordinary source compile: the unit note's record, replayed by the
  checked link;
- a compile with `-fvcc-ast-record=`: the AST record as well, which must
  name the same settings as the note;
- `-fsyntax-only` and `--check-image --c-unit` (which recompiles a
  supplied source without the image's record dispatcher): each PR states
  whether they honour a preprocessing setting (selecting the same
  headers as `-c`) or refuse it, with a fixture;
- a frozen compile, which starts from a preprocessed AST. A setting has
  two parts, kept apart: its preprocessing identity (the macros it
  defines: `__CET__`, `__SSP*__`, `__OPTIMIZE__` and the other
  optimisation macros, the prefix maps) and its code generation (the
  protector, IBT, SHSTK, `-g`). Every protector and CET option has both
  parts. A frozen compile accepts a setting only if the frozen record
  shows the AST was preprocessed with the same preprocessing identity,
  and records the code-generation part as the note does; if the frozen
  format cannot show that identity, the frozen compile refuses the
  setting. The preprocessing identity originates in lean-c-frontend's
  pinned manifest and record (which carry the ordered macro options and
  a predefined-macro digest, but no macro-prefix map), not in this
  repository's sidecar, written after elaboration; an attestation of a
  new setting is requested from the frontend, and frozen acceptance of
  that setting waits for its repin.

A record made before a field existed has an older format version and is
refused by the dispatcher once the writers produce the new one (R2b's
rule, no default values). Each such PR
adds cross-path fixtures: the same unit through each path that admits
the setting, each replayed; a negative fixture on each path that
refuses it; and a record whose settings differ from the object's,
refused.

## 7. Exit criteria

Each is a pass condition on the stated domain; the milestone does not
close while one fails or while a ruling it depends on is pending:

- **Stack clash:** S1b2 merged, the dated exception gone; if milestone 9
  admits dynamic allocations before the milestone closes, S2b too.
- **Stack protector:** P3 merged, with the no-spurious-failure theorem
  and the failure-edge theorem (arrival, the outcome under the progress
  premise, and the edge-specific prefix implication); the "stack-overwriting" part as ruled in Q2; if
  milestone 9 admits dynamic allocations before the milestone closes,
  P4 too.
- **CET:** C1c, C2a and C2b merged, every mode's bits checked on the
  assembled objects, for units with and without code.
- **`_FORTIFY_SOURCE`:** F3 merged; every checked entry of F2a's matrix (a
  wrapper, a call form and an effective level) with its check shown
  present and exercised as that entry's check is (a size check by an
  overflow, a format check by a writable `%n`), at the levels glibc
  fortifies it; level 3 as F4 delivers or Q13 rules; zero fallbacks: a
  wrapper outside the matrix, or a case Q12 does not admit, is an
  explicit refusal (Testing item 7's zero fallbacks, validator
  rejections and malformed certificates, applied to the suite); every
  row's expected result, including those with no check, which are not
  counted as fallbacks.
- **Debug information:** D1b3 and D1b4 (with milestone 14's `-g` exit),
  D2f, D2g for every accepted `-O` level, by its actual pass set (a level
  whose pass set has its proofs gets locations; a deferral of any
  accepted level needs a scope ruling from Kim), and D2h with its
  two-instance fixture (or, if milestone 8 has no inliner by then, a
  scope ruling); Testing item 5 with zero wrong values, a per-corpus
  availability target (pending Q11) that "everything optimised out"
  fails, and zero validator rejections (Testing item 7): the location
  generator proposes only entries the validator accepts, and an
  unavailable variable is one the generator gives no entry; every
  claimed format and path read back (D2e2 and D2e3 for the object
  formats, D2e4 for linked programs); the whole compiler with locations
  within PLAN.md's compile-time ceiling on `sqlite3.c` once milestone
  12's build exists, with the validator's time and peak memory reported
  per pass.
- **Reproducibility:** R1 to R4 merged, the `repro` area passing in CI
  (for a frozen package, the date, time and timestamp are the manifest's
  inputs, not recomputed),
  with the time inputs of R1 (the epoch, the mtimes of every file that
  expands `__TIMESTAMP__` and the time zone) fixed or normalised on
  every path that claims identical output, across roots and in replay.
- The mutants of every new trusted definition killed by named tests.

## 8. Cross-repository requests (not filed)

PLAN.md requires producer changes first and a separate repin. The
coordinator files and tracks each before the PR that needs it is
scheduled; the repin is that PR's predecessor (section 5,
*Prerequisites*):

- **lean-verified-asm, CET bits:** the property note's IBT and SHSTK
  bits chosen independently by the target (IBT only, SHSTK only, both),
  for units with and without code. Needed by C1c.
- **lean-verified-asm, SHSTK shapes:** SHSTK acceptance of the backend's
  shapes: an intra-function `lea r11, [rip + L]; jmp r11` (the
  unconditional block branch), the conditional one
  (`lea r11, [rip + L1]; lea r10, [rip + L2]; cmov r11, r10; jmp r11`),
  `call r10`, and the references to non-entry code labels those `lea`s
  make, which its label-reference rule rejects separately. Needed by
  C2a, whichever branch shape it uses.
- **lean-verified-asm, debug sections:** emission, on the printed path,
  of `.debug_info` and `.debug_abbrev` with a C compilation unit,
  subprograms, lexical scopes, parameters, variables and the type DIEs
  of D2e1 (base, pointer, array, structure, union, enumeration,
  qualified and `typedef` types), of
  DWARF 5 `.debug_loclists` and DWARF 4 `.debug_loc`, with
  `.debug_str_offsets`/`.debug_addr` as needed and the section-offset
  relocations between them (to `.debug_abbrev`, `.debug_line`,
  `.debug_str` and the location lists) and code-label relocations,
  local functions' included. Needed by D2e1; and, for D2h, `DW_TAG_inlined_subroutine` with its
  abstract origin and ranges. The direct object writer's
  parity is the companion's own, tracked separately.
- **lean-c-frontend, macro maps:** `-fmacro-prefix-map=` (and
  `-ffile-prefix-map=`'s macro part) applied to the expansions of
  `__FILE__`, `__FILE_NAME__` (by gcc 14.2's rule) and `__BASE_FILE__`,
  with R3's input spelling for each (`__FILE__` the presumed name,
  `#line` names included; `__FILE_NAME__` its basename, then mapped;
  `__BASE_FILE__` the primary input), keeping the presumed location.
  Needed by R3.
- **lean-c-frontend, declaration origins:** each declaration's physical
  origin and system-header status in the interface the sidecar records.
  Needed by R2b.
- **lean-c-frontend, statement positions:** positions for statements
  without an expression. Needed by D1b4.
- **lean-c-frontend, optional:** `__builtin_FILE()`.

## 9. Open questions (for the coordinator, and Kim where marked)

- **Q1 (Kim): what reaching the failure call is.** Options (a) and (b)
  change `Correctness.lean`'s `foreignSyms` (or a definition it names)
  so that a foreign component of a protected link must define
  `__stack_chk_fail`; (c) does not. (a) An external call of
  `__stack_chk_fail`, whose contract says the environment ends the process
  as `abort` does (abnormal termination), after an attempt to write its
  message whose delivered bytes may be none (standard error closed),
  which the existing `abort`
  event records; the contract assumes the supported C library and that
  the abort's specified outcome is preserved: no `SIGABRT` handler that
  does not return (C17 7.22.4.1p2: `abort` terminates unless the signal
  is caught and the handler does not return), stated as an environment
  assumption, with the progress and run-time resource premises of
  section 3. (b) A new
  terminal target behaviour in docs/TARGET-SEMANTICS.md. (c) No call: the
  failure block executes `ud2`, which the target semantics already gives
  `Beh.trap` (GCC-incompatible: no message). Recommendation: (a), which
  matches what a user sees and keeps the event type.
- **Q2 (Kim): "only after a stack-overwriting UB prefix".** What the
  failure-edge theorem gives is: if the target takes the mismatch
  branch, the source execution with the matching prefix reaches UB or an
  environment contract violation. Proving that the UB is a write outside
  an object into the frame needs a classification of UB the semantics
  does not have, and a link from the particular failure edge to that
  class. (a) State the theorem as above and document the informal
  reading "stack-overwriting"; (b) add a UB classification and prove the
  stronger statement. Recommendation: (a).
- **Q3: plain `-fstack-protector`.** (a) Protect the `-strong` set, a
  superset of GCC's (which, at its default `ssp-buffer-size` of 8,
  protects functions with character arrays of at least 8 bytes or
  `alloca`, counting only stack allocations), with GCC's `__SSP__=1`;
  (b) implement GCC's selection; (c) refuse. Recommendation: (a).
- **Q4 (Kim): the level of the CET guarantee.** (a) The structural
  predicates (`IbtOk`, `ShstkOk`, the latter over covered entries and
  activations) proved of every emitted object's model, the object's bits
  read back and checked against them, the foreign targets of callbacks
  stated as the foreign code's obligation, and no model of enforcement;
  (b) also an IBT tracker and a shadow stack in the target semantics,
  with a theorem that covered executions of our code never raise a
  control-protection fault. Recommendation: (a) for this milestone.
- **Q5: the protector in a freestanding link.** (a) Refuse (the driver's
  startup sets no `%fs`, so the canary read would fault); (b) have the
  startup set up a minimal thread control block with a canary.
  Recommendation: (a).
- **Q6 (Kim): unit identity and paths under prefix maps.** (a) Under a
  map, the tag and every recorded path are logical (mapped); two
  distinct units with one logical name are refused at the checked link;
  the replay finds the inputs through a driver option naming the
  physical root of each logical one, given to the checked link and to
  standalone `--check-image` alike, and refuses an ambiguous or missing
  one; (b) record real paths and rewrite them in the published
  executable after the check (objects stay root-dependent); (c) keep
  refusing the maps for C. Recommendation: (a), the only one that makes
  objects identical across roots, as PLAN.md's reproducibility item
  asks.
- **Q7: when the stack-clash exception ends.** (a) With S1b2's semantic
  statement (`StackFrontier`); (b) with S1a's syntactic criterion alone.
  Recommendation: (a): the criterion is not itself the guarantee, and
  the classifier it relies on is checked against Kraken only in S1b1.
- **Q8 (Kim): known object sizes.** (a) A trusted rule giving the known
  size where the object is known (F0), which changes the results of
  admitted programs from "unknown" to GCC's where GCC folds; (b) keep
  "unknown" everywhere, so `_FORTIFY_SOURCE` compiles but its size-based
  capacity comparisons never fire (arithmetic guards such as
  `__fread_chk`'s overflow check and the level-2 format checks still
  apply), documented.
  Recommendation: (a), since PLAN.md names fortify as working "through
  the object-size builtins".
- **Q9 (Kim): the predefined macros of an optimisation level.** glibc
  enables fortification only under `__OPTIMIZE__`, which the frontend
  does not define, and its extern-inline paths
  (`__USE_EXTERN_INLINES`) need `__OPTIMIZE__`, no `__NO_INLINE__`, no
  `__OPTIMIZE_SIZE__` and a definition of `__extern_inline`. (a) GCC's
  set for every unit: at `-O1` and above, `-Og` and `-Os`, `__OPTIMIZE__`
  defined and `__NO_INLINE__` not, and `__OPTIMIZE_SIZE__` at `-Os` (so
  `-Os` keeps the extern-inline paths off and selects other wrappers);
  recorded and replayed, accepting that headers then select their
  optimised inline paths, which the intake must handle (F2a builds the
  matrix for both paths); (b) define `__OPTIMIZE__` only when
  `_FORTIFY_SOURCE` is given, keeping `__NO_INLINE__`, a pair absent from
  GCC's default predefined sets (an explicit `-D` can still give it);
  (c) leave fortify off.
  Recommendation: (a), checked against the corpus first.
- **Q10: IBT and the indirect block branches.** (a) `endbr64` at every
  block label and trampoline (4 bytes each; what the companion's checker
  already accepts); (b) `notrack jmp` for the block branches, exempt from
  tracking only when the process enables `notrack`; (c) direct branches,
  which needs the object model to accept layout-dependent branch sizes.
  Recommendation: (a).
- **Q11 (Kim): the claimed DWARF subset and the availability target.**
  (a) Registers, `%rsp`-relative slots and pieces, for the active frame,
  validated at every instruction boundary of each range, with no
  CFA-relative forms, and an availability target per corpus program set
  when D2f has measured `-O0`; (b) also CFA-relative forms and caller
  frames, which would need the CFI rows verified first.
  Recommendation: (a).
- **Q12 (Kim): fortify checks that abort calls C17 defines.** glibc's
  checks abort some calls C17 defines (section 3's examples: `snprintf`
  or `vsnprintf` with a bound larger than the known size whose output
  fits, `fread` with a request larger than the known size though the
  stream holds less, and `%n` through a format glibc judges writable, at
  level 2); F2a lists them all, per wrapper, and the question is put with
  that list. (a) Admit them as decision-72 exceptions, each with its row
  in docs/C-SEMANTICS.md and the exact abort condition in its contract; (b) keep fortification
  off for the affected functions by not admitting their wrappers (the
  unit is refused when it calls one under `_FORTIFY_SOURCE`); (c) leave
  fortify off. Recommendation: (a), since a user who asks for
  `_FORTIFY_SOURCE` asks for glibc's checks, with each case listed.
- **Q13 (Kim): `_FORTIFY_SOURCE=3`.** Level 3 needs glibc's gate to see
  GCC 12 or later, which changes the header constructs the frontend
  receives, and its dynamic object sizes need run-time size information
  F0 does not give. (a) F4: raise the advertised version and give the
  dynamic form run-time sizes, with their own TRUSTED changes; (b)
  document level 3 as giving level 2 under the pinned frontend, with a
  diagnostic, and close the milestone on levels 1 and 2. Recommendation:
  (b) for this milestone, with (a) tracked.
