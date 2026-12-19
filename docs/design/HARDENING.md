# Milestone 11: hardening and debug information (plan)

Status: **plan for milestone 11** (PLAN.md, *Milestones* 11), written on
2026-12-19 before any of its code, against main at `33330ef68` and the
pinned companions (`lake-manifest.json`: lean-verified-asm `d905d0e3`,
Kraken `35c1bf14`, lean-c-frontend `92db4912`). It lists what the
milestone needs, what already exists, what will be trusted and what
proved, and a sequence of PRs, each about a day's review or less, with
their prerequisites.

**Pending rulings.** Section 9 lists open questions (Q1 to Q12). The
plan is written on the recommended option of each, and every place
that depends on one says so ("pending Qn"). A PR that does not depend on a pending question
can proceed. A PR whose guarantee depends on one is not merged, and its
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

Sources this plan relies on, with the edition read and what for (the
first PR that relies on each adds its row to `docs/SOURCES.md`, PLAN.md,
*Adding sources*; the psABI, the gABI, DWARF 5 and the SDM edition are
already recorded there):

| Source | Edition | Used for |
|---|---|---|
| System V AMD64 psABI | the pinned commit `e1ce0983` of `docs/SOURCES.md`, its program-property section | `GNU_PROPERTY_X86_FEATURE_1_AND` and its IBT and SHSTK bits (C1b, C2) |
| Intel SDM | order numbers 253668-093US and 325383-093US (September 2026), Vol. 1's *Control-flow Enforcement Technology* chapter and Vol. 2's `ENDBR64`, `CALL`, `RET`, `JMP` | what IBT tracks and what a shadow stack checks (section 3, CET) |
| DWARF 5 | as recorded | line programs, location lists, expressions, compilation units (D1b2, D1b3, D2) |
| GCC manual | 11.5, *Instrumentation Options*, *Debugging Options*, *x86 Options*, *Common Predefined Macros* | the options' meaning and the macros they define, compared with the host gcc 11.5 as a black box |
| GNU binutils | 2.41 (`as` and `ld` manuals: `-mx86-used-note`, `-z ibt`, `-z shstk`, `-z cet-report`) | how the assembler writes the property note and how the linker merges it |
| glibc | 2.34 (the host's), its manual's *Source Fortification* and the headers `features.h`, `sys/cdefs.h`, `bits/stdio2.h`, `bits/string_fortified.h` | when fortification is active and what each wrapper checks (F2a–F2c, F3) |
| Linux kernel | `Documentation/arch/x86/shstk.rst` | how user shadow stacks are enabled and reported (C2) |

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
assembler chooses their size.) Calls are direct (`call rel`) or, for
calls through function pointers, `call r10`. This shape matters for CET
and for the companion's hardening checkers (below).

**What the driver refuses today** (docs/DRIVER.md, *The rule*):
`-fstack-protector*`, `-fcf-protection` (other than `=none`) and
`-mshstk`, as "arrives in a later milestone"; `-g` at every level above
0, as a setting the verified backend does not honour
(`Build.verifiedUnhonoured`); and, when the driver compiles or checks C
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
presence of that note is a host observation, not an invariant. The
invariant is that no compiler-emitted directive sets a
`GNU_PROPERTY_X86_FEATURE_1_AND` bit, so no lean-cc object has an IBT or
SHSTK bit. Under the
linker's ordinary merge rule (the output has a `FEATURE_1_AND` bit only
when every input has it) a link with a lean-cc object is not marked for
IBT or SHSTK; `ld -z ibt` or `-z shstk` set the bit in the output
whatever the inputs say. The host gcc on the build machines (GCC 11.5,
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
  list, and at code addresses that no label names
  (`X86Asm/Interface.lean`, the `cet` branch of the checker), and the
  property note, which declares IBT, and SHSTK as
  well exactly when the shadow-stack checker passes, with no SHSTK-only
  mode; the shadow-stack checker `Hardening.shstkIssues`, which turns
  SHSTK off for every register-indirect jump and for indirect calls other
  than its recognised forms; under `Target.stackProtector`, a check that
  every `ret` of the whole program is preceded by the canary check in the
  epilogue shape it recognises (`Hardening.protectorIssues`). **The
  checkers have no correctness theorems** (tested only);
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
also records the source's path, canonical path and working directory and
the `-I` and `-include` operands (`UnitRecord`), which the checked link's
replay reads. `SOURCE_DATE_EPOCH` is read by the frontend's
preprocessor and by the replay (docs/DRIVER.md, the stale-record entry). `__TIMESTAMP__`
is the source's modification time in local time (`timestampOf`), which
the frontend's host records.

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
    `call` or `ret`; all at the 64-bit sizes and without `lock`. The
    probe's form is exact: its only access is a read at `%rsp`, so it
    cannot fault elsewhere first; a `call` pushes at `%rsp - 8`, so its
    own push is the access that reaches the guard. Proved: every code
    section `emit` produces is `StackProbed`.
  - *The guarantee, trusted:* `StackFrontier`, over the target semantics,
    for a placed and runnable image with the stack premises
    (`Open.Boundary.guard` and the modelled stack `[stackLo, stackTop]`,
    `stackTop < 2 ^ 47`). For a state at an instruction of our code with
    `stackLo ≤ %rsp ≤ stackTop`: if the step succeeds, either the new
    `%rsp` is at least `stackLo`, or it is in the guard
    (`[guardLo, stackLo)`) and the next instruction is ours and its
    step from the new state is a fault at an address in the guard; a
    step that faults is terminal and no `%rsp` is claimed for it. (With
    `%rsp ≤ stackTop < 2 ^ 47`, an `add` of a nonnegative 64-bit
    immediate cannot wrap.) The whole-execution form: on a covered
    execution, whose related states keep `%rsp` in the modelled stack,
    compiled code never moves `%rsp` below the guard without faulting in
    it. Proved: `StackProbed` code satisfies `StackFrontier` (with a
    proof that the register classifier `StackProbed` uses agrees with
    Kraken's semantics), hence so does all emitted code. It says nothing
    about ordinary accesses to memory below the guard that do not move
    `%rsp`, which are defined C accesses of other objects.
- **Stack protector** (pending Q1, Q2, Q5). Trusted:
  - the protection mode in `Compile.Opts` and its projection to the
    loaded image (which units of a link are protected);
  - a mode-conditioned premise of the loaded image and the environment:
    in a link with a protected unit, `%fs` holds a base whose 8 bytes at
    `+0x28` are mapped, readable and outside every region the simulation
    relates, and every environment transition (`Scribble`, a return from
    a call out, `extRet`, and a call in, `callIn`) preserves both that
    base and those bytes: the span is reserved, so no transition may
    change it, unmap it, or supply other machine data for `%fs`. An
    unprotected link keeps today's premises unchanged;
  - the meaning of reaching the failure call (Q1), and the synthesized
    external `__stack_chk_fail` in the link model (a definition, arity
    and contract for a name the source unit need not declare).

  Proved: the emission relation keeps "the canary slot holds the canary
  word" for every live activation of a protected function, from the
  prologue's store until its epilogue's check, including while the
  activation is suspended across a call out and a callback into compiled
  code; so the check falls through on every covered execution (no
  spurious failure; part of `Emit.correct` and so of the main theorems).
  (The frame, slot included, is emission's own memory, which the existing
  boundary keeps across calls out; P1 checks that this covers the slot,
  and extends the boundary if it does not.) And a failure-edge theorem,
  stated with the environment's contract hypotheses: if the target takes
  a check's mismatch branch, it reaches the failure call with the frame
  released, enough stack for the call and the ABI's alignment, so its
  outcome is the one Q1 fixes; and it takes that branch only in an
  execution whose source counterpart reaches UB (or an environment
  contract violation) after the matching prefix. `Beh.Improves` alone
  does not give this (it also admits an unmatched target behaviour after
  `envBad`, and does not identify which check failed), so the theorem is
  about the specific failure edge. That the UB is a *stack-overwriting*
  one is Q2.
- **CET** (pending Q4, Q10). Trusted:
  - `IbtOk`, over an object's model: every *defined code target*, namely
    the entry of every function the unit defines (an alias label of an
    entry, `aliasCode`, is at the same address and shares its
    `endbr64`), and every block label and trampoline that a `lea` of our
    code names for a `jmp r11`, starts with `endbr64`. Data labels are
    not code targets and need none (`int x; int *p = &x;` is an address
    constant, C17 6.6p9, of a data object). A reference to a function
    the unit does not define is classified foreign: the obligation that
    the target starts with `endbr64` is the defining object's;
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
    the mode's, and are set only when the predicates hold. A unit with no
    code satisfies `ShstkOk` vacuously, and may carry SHSTK in IBT mode
    (C1b).

  Proved: every object `emit` produces under the mode satisfies the
  predicates, over its model, and the main theorems are unchanged
  (`endbr64` is a no-operation in Kraken). The bits are read back from
  the assembled object's note, not only from the program, so a printer
  or assembler that writes other bits is caught. Not claimed: that
  anything is enforced at run time. Three separate things: the linker's
  merge rule (an output bit is set when every input has it, or under
  `ld -z ibt`/`-z shstk`); the loader's enablement policy (on Linux, user
  shadow stacks are enabled by the C library or by the program with
  `arch_prctl(ARCH_SHSTK_ENABLE)`; the kernel does not act on the ELF
  bit itself); and the thread's observed status (`ARCH_SHSTK_STATUS`). A
  marked binary can run unenforced, and an unmarked one can enable the
  feature.
- **`_FORTIFY_SOURCE`** (pending Q8, Q9, Q12). Today's `Red.objectSize`
  answers "unknown" for modes 0 and 1, so the size-based checks see the
  unknown-size sentinel and pass; the level-2 format checks (the flag of
  `__printf_chk` and its family: `%n` in a writable format) do not depend
  on sizes. A known-size rule is a TRUSTED change of the C semantics
  (F0). Activation (Q9) changes which header code is selected, so it is a
  documented driver setting replayed with the unit. The existing
  `Contract.chk` overapproximates the checking functions: where the check
  may fire it allows a late abort after work (`ChkLate`), even on a call
  C17 defines, such as a `strcpy` whose source and terminator fit. That
  contract is not the contract of an ISO C call. So F2c replaces it, for
  every admitted checking function, by its exact abort condition
  (TRUSTED), and proves that an admitted call C17 defines aborts only in
  the listed cases. The listed cases are the ones where glibc's check
  aborts a call C17 defines, among them `snprintf(buf, 8, "")` with a
  four-byte `buf` (defined, C17 7.21.6.5p2; `__snprintf_chk` with the
  known size aborts), its `vsnprintf` counterpart (C17 7.21.6.12p2), and
  `%n` through a writable format at level 2 (C17 7.21.6.1p8). Each is
  less defined than C17, so decision 72 applies: Q12 asks Kim to rule
  them, and none is admitted before the ruling.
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
  entry, and every reachable machine state at that PC that the
  simulation relates to a source state: the location holds the
  variable's value there. An entry's range therefore never spans an
  instruction where the location holds another value; a PC reached on
  several paths with different live instances is accepted only if the
  location is right on all of them; and no PC inside a multi-instruction
  sequence that the relation does not relate is claimed. Emitted bytes
  are bound to the validated entries by a read-back of the assembled
  object's DWARF and its relocations (D2e2), and, for a linked program,
  by the trusted handoff of D2e2.
- **Reproducibility.** Tests, plus the replay's handling of mapped paths
  (R2), which changes the inputs the driver's replay reconstructs for the
  linked-image check, a part of the driver docs/TRUST.md describes: R2c
  is TRUSTED in that sense.

## 4. Dependencies on other work

| Dependency | Needed by | State |
|---|---|---|
| milestone 9, VLAs and `alloca` | S2 (dynamic allocations probed, with their exhaustion proof); P3's selection for functions whose only arrays are dynamic | semantics in progress; compiler slice not started |
| milestone 4, the builtins slice (object sizes through the intake) | F1 | semantics merged (builtins2); intake refuses `slice.builtin`; no owner |
| glibc's fortify wrappers through the intake and lowering (`extern __inline … __attribute__((__always_inline__, __gnu_inline__, __artificial__))`, macro forms, redirected aliases, `__builtin_constant_p` paths; F2a's inventory) | F2 | the frontend elaborates them; the C semantics and the intake limit them |
| milestone 14's line-table deliverable (no issue yet) | D1b1–D1b3, and everything in D2 that needs a line or a compilation unit | not started |
| milestone 8, optimisation passes and inlining | D2g, D2h | in progress |
| lean-verified-asm: CET modes chosen independently (IBT only, SHSTK only, both), SHSTK acceptance of the backend's branch, conditional-branch and register-call shapes and of its references to non-entry code labels (section 8) | C2 (needed whichever branch shape C2 uses) | not requested |
| lean-verified-asm: debug-section emission on the printed path (section 8) | D2e1 | not requested |
| lean-c-frontend: `-fmacro-prefix-map=` applied to `__FILE__`, `__FILE_NAME__`, `__BASE_FILE__` and `#line` names; statement positions for statements without an expression | R3; D1b1's coverage of such statements | not requested |
| function-pointer F3a/F3b (#752 and its successor: calls through function pointers) | C2's indirect-call fixtures (the `call r10` path) | in review |
| milestone 12's SQLite build through `lean-cc` | R4 | not started |

C1a and C1b have no function-pointer dependency: it pads every function entry,
whether or not its address is taken.

## 5. The PRs

Each is about a day's review or less; a PR that would combine
independent review work is split below, with its end-to-end tests on the
last slice. **TRUSTED** marks a PR under the rule of section 3 (title
prefix TRUSTED, label `needs-human-review` where the trusted-base rule
asks for it). None changes the text of `VerifiedCCSpec/Correctness.lean`.
Tests that a mutant must be killed by are named declarations in test
modules (not bare `#guard`s), so the mutation harness can credit them.

### S: stack-clash protection

- **S1a. The criterion and its proof for emitted code.** No dependency;
  not TRUSTED. `StackProbed` (section 3) and its register classifier
  (every constructor of Kraken's `Operation` and `AvxOperation` listed),
  in `VerifiedCC`; `emit_stackProbed`: every code section of every
  object `emit` produces, under any assignment that keeps values out of
  `%rsp` (as `place`'s allocatable registers do), is `StackProbed`; then
  the same for `compileObj`. Tests: named negative cases (a
  `sub rsp, 4097`, a step without its probe, a probe at `[rsp + 8]`, a
  load from `[rsp]` or a `lock`ed `cmp` in the probe's place, a `pop`, a
  negative `add rsp`, a `mov`, `lea` or `push` writing `%rsp`) and the
  emitter's `grow` and `shrink` across several guard pages.
- **S1b. TRUSTED: the guarantee; the dated exception ends.** Needs S1a.
  `StackFrontier` (section 3, with its domain) in `VerifiedCCSpec`, with
  its statement about the compiler; the classifier's agreement with
  Kraken's semantics (an instruction whose classifier omits `%rsp` leaves
  it unchanged; the `sub`, `add`, `call` and `ret` forms move it as
  stated; the probe's only access is its read at `%rsp`); adjacency in
  the model's directives bound to adjacency of the placed instructions
  (`ObjSection.Models`); the proof for `compileObj`. Tests: a state at
  the top of the address space outside the domain; a `call` from
  `%rsp = stackLo` faulting on its push; a fitting frame ending exactly
  at `stackLo`. docs/TRUST.md (*The finite stack*) and docs/DRIVER.md:
  the exception's text becomes the guarantee, with its domain (the static
  frames of today's slice). The PLAN.md note is Kim's: the coordinator
  removes it through a PLAN PR when S1b merges. The flag stays recorded
  and changes no code (every frame is probed).
- **S2. Dynamic allocations.** Part of milestone 9's VLA and `alloca`
  slice: its allocation sequence probes every page, `StackProbed` gains
  that form (with the same exactness and its own negative witnesses), and
  the slice proves the dynamic outcome itself (size and alignment
  arithmetic, exact-page boundaries, an allocation that does not fit
  reaching the witnessed guard fault, and restoration on the scope exits
  it supports), which the companion's fitting-reservation theorem does
  not give. Until S2, the guarantee's domain is static frames.

### P: the stack protector

The backend checks its own protected code by proof, not with the
companion's `Target.stackProtector` check, which refuses its epilogues
and mixed units (section 2).

- **P1. TRUSTED: the mode, the canary premise and the failure call.** No
  dependency (pending Q1, Q5). The protection mode in `Compile.Opts` (no
  default value) and its projection to the loaded image; the
  mode-conditioned premise of section 3 in `Open.LinkLoaded`'s family,
  with the reserved span preserved by `Scribble`, `extRet` and `callIn`;
  the synthesized `__stack_chk_fail` (its definition in the image, its
  arity and contract, the boundary of the call, and what is refused when
  it is supplied by something other than the supported C library); and
  the freestanding refusal (Q5). Exact text to the coordinator. Named
  tests and mutants on each clause, among them an environment step that
  changes the span or `%fs`, which the premise excludes.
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
- **P2b. The store, the check and their simulation.** Needs P1 and P2a.
  The prologue copies `%fs:0x28` into the slot through a scratch register;
  every epilogue compares the slot with `%fs:0x28` before its restores,
  addressing the slot by the same large-offset forms as the other frame
  accesses (no signed-32-bit assumption), and takes the mismatch branch
  in the backend's own form (`lea`, `cmov`, `jmp r11`) to a failure block
  placed in the function, after its trampolines, so the `lea`'s
  RIP-relative displacement is within the function and covered by the
  same displacement check as the block jumps (a function that exceeds it
  is refused as one exceeding the block jumps' reach is). The failure
  block releases the frame (back to the entry's `%rsp`), aligns `%rsp` as
  the ABI requires at a call, and calls `__stack_chk_fail`; since a
  protected frame is at least 16 bytes, the call's push lands in the
  released frame even when the frame ended exactly at `stackLo`. Proofs:
  `Emit.correct` with the slot invariant of section 3; `Emit.total`; the
  failure-edge theorem (section 3), including headroom, alignment and
  the outcome Q1 fixes. Tests in the model: the exact-fit boundary.
- **P3. TRUSTED: the driver setting and the tests.** Needs P2b. Flag
  parsing into the mode, the unit record and replay. `-fstack-protector-strong`
  protects every function with an array or an address-taken object
  (after milestone 9 also `alloca` and VLAs), a superset of GCC's
  `-strong`; `-fstack-protector-all` protects every function;
  `-fstack-protector` protects the `-strong` set (pending Q3);
  `-fstack-protector-explicit` stays refused; `-fno-stack-protector`
  turns protection off, the last of these options winning, which today's
  driver does not do. The predefined macros follow GCC 11.5:
  `__SSP__=1` under `-fstack-protector`, `__SSP_STRONG__=3` under
  `-strong`, `__SSP_ALL__=2` under `-all`, none when protection is off;
  recorded and replayed. Tests: a source fixture that reads each macro;
  the structural differences (the slot, the store, the checks, the
  failure block and its import, the frame size and CFI) for each mode; a
  same-unit mix of protected and unprotected functions; separate links
  with mixed records; a controlled fixture in which a gcc-compiled callee
  overwrites the caller's canary slot through a pointer the caller
  passes, so the mismatch branch is known to be taken, stopped with
  glibc's message and abort status; a corpus with protection on giving
  the same output as without.

### C: control-flow protection

- **C1a. TRUSTED: `IbtOk` and the landing pads.** No dependency (pending
  Q4, Q10). `IbtOk` (section 3) and `emit_ibtOk` over the model. On the
  recommended Q10 option, emission puts `endbr64` at every function
  entry and at every block label and trampoline a `lea` names (every
  block label, since every jump between blocks is indirect).
  `Emit.correct` over the extra no-operation instructions; the larger
  code goes through the existing displacement check. Tests: a mutant
  without one block label's `endbr64` refused by `IbtOk`'s named test;
  data labels and foreign references outside the predicate.
- **C1b. TRUSTED: the note, the check path and the driver.** Needs C1a.
  Emission runs the companion's checker with `Target.cet`, whose
  landing-pad check must pass, and `Emit.total` is extended to that
  `X86Asm.check` path (its range, link and architecture checks as well
  as `Program.check`), or the extra error branches are documented. The
  property note: IBT only for a unit with code; for a unit with no
  function (declarations only, or data only) the companion's printer
  also adds SHSTK, which `ShstkOk` holds of vacuously, and C1b accepts
  that (it never grants SHSTK to a unit with code under today's branch
  shape). The driver reads the assembled object's note back and refuses
  the object if its bits are not those. Driver: `-fcf-protection=branch`
  accepted, `-fcf-protection=none` turning it off, the last winning;
  `__CET__` predefined as GCC does (bit 0 for branch); recorded and
  replayed (section 6). Tests: the note of our objects for `branch` and
  `none`, for a unit with functions and for a declarations-only and a
  data-only unit; the IBT bit of a link whose every input is IBT-marked
  (inputs inspected, gcc's built with `-fcf-protection=branch`), with an
  unmarked control that removes it; `ld -z cet-report=warning` reporting
  no missing IBT for our objects (IBT warnings told from SHSTK ones); a
  source fixture that reads `__CET__`.
- **C2. TRUSTED: shadow-stack compatibility.** Needs C1b and the
  companion's CET-mode and SHSTK changes (section 8), which it needs
  whichever branch shape it uses: with direct block branches the printer
  still cannot write SHSTK alone, and register calls still need
  acceptance. `ShstkOk` (section 3) and `emit_shstkOk`; the note's SHSTK
  bit for `return` and `full`; `-fcf-protection=return`, `=full` and
  bare `-fcf-protection` (`full`) accepted, with `__CET__` bit 1.
  `-mshstk` stays refused: GCC defines `__SHSTK__` under it, and the
  frontend has neither the macro nor the shadow-stack builtins. Tests:
  the exact bits for every mode; the unconditional and the `cmov`
  conditional block branches; indirect calls through function pointers
  (gated on function-pointer F3a/F3b's call paths); a callback and a
  return to a suspended caller. Run-time checks, each reported
  separately: the linker's merged bit on the executable; whether the
  host's loader or the program enabled the shadow stack (the fixture
  requests it with `arch_prctl(ARCH_SHSTK_ENABLE)` where the kernel
  supports it); the thread's status (`ARCH_SHSTK_STATUS`); a host that
  cannot is reported as skipped, with the reason.

### F: `_FORTIFY_SOURCE`

- **F0. TRUSTED: object sizes that are known.** No dependency (pending
  Q8). A rule for `__builtin_object_size` and
  `__builtin_dynamic_object_size` that keeps the unevaluated-operand rule
  (the argument is not evaluated, as today: `p++` does not increment `p`)
  and specifies the four modes: modes 0 and 2 the bytes from the pointer
  to the end of the whole object, modes 1 and 3 to the end of the closest
  enclosing subobject; where the pointer may point into one of several
  objects, the maximum (modes 0 and 1) or the minimum (modes 2 and 3);
  a pointer one past the end gives 0; where the object is not known, the
  sentinels `(size_t) -1` (modes 0 and 1) and `0` (modes 2 and 3). The
  dynamic form gives the static form's answers (no run-time size
  information) unless a ruling asks otherwise. Tests that distinguish
  each choice: whole object against subobject, maximum against minimum,
  one past the end against unknown, static against dynamic, and
  side-effecting and invalid pointer operands left unevaluated; and the
  boundary sizes (one less, equal, one more).
- **F1. TRUSTED: object sizes through the intake.** Needs F0 and
  milestone 4's builtins slice (which may be this PR, if it still has no
  owner). The intake's object-size refusal in `Frontend/Slice.lean`
  lifted (trusted); the lowering and its proofs for the builtin nodes,
  which can merge first as an untrusted PR.
- **F2a. The wrapper inventory.** Needs nothing. A document, against
  glibc 2.34 and the frontend's advertised GNU C 4.2.1: the expansion of
  every wrapper reached at levels 1 and 2 (functions, macros such as
  `snprintf` and `printf`, which use macros because `__va_arg_pack` is
  not defined for GCC 4.2.1, redirected aliases, `__builtin_constant_p`
  paths as in `fgets` and `fread`, and checking calls absent from
  `chkSpec?`), and how the expansions change if the advertised version is
  raised (level 3 needs GCC 12's gate). The frontend folds
  `__builtin_constant_p` during elaboration, before any inlining, so a
  wrapper's test of its parameter takes the non-constant path; the
  inventory says what that selects. It fixes the admitted wrapper matrix
  the rest of F uses.
- **F2b. TRUSTED: the wrappers through the intake.** Needs F1 and F2a.
  The intake's inline-only and variadic-definition refusals
  (`Frontend/Slice.lean`) lifted for the admitted wrappers, or a source
  transformation with its semantic justification; the `gnu_inline` and
  `always_inline` forms lowered in the caller's context.
- **F2c. TRUSTED: exact checking contracts.** Needs F2b (pending Q12).
  `Contract.chk` replaced, for every admitted checking function, by its
  exact abort condition; the proof that an admitted call C17 defines aborts only in
  the cases Q12 lists; those cases kept out until Q12 is ruled.
- **F3. TRUSTED: activation and the end-to-end tests.** Needs F2c
  (pending Q9). The predefined-macro policy of Q9 for every `-O` level,
  with GCC's precedence (the command line's `-D` and `-U` after the
  predefined macros, in order), recorded and replayed; level 3 only once
  the frontend advertises a GCC version glibc's level-3 gate accepts,
  else documented as giving level 2. Tests: the effective level and the
  header environment asserted before the corpus runs (`__USE_FORTIFY_LEVEL`,
  `__USE_EXTERN_INLINES` and the other `features.h` results compared with
  gcc's at the same options); for every wrapper of the matrix, a positive
  fixture showing its check present (the object calls the checking
  function) and exercised (a controlled overflow of that wrapper stopped
  with glibc's message), against gcc built with the same level (and a
  GCC 12 or later oracle for level 3 where available); defined cases at
  the size boundaries the source defines, zero lengths and
  `snprintf(NULL, 0, …)` (n zero allows a null `s`, C17 7.21.6.5p2), told
  apart from library precondition violations (C17 7.1.4p1, 7.24.1p2).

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
  the nearest enclosing one until the frontend supplies statement
  positions.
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
  PLAN.md gives line tables to milestone 14; D1b1–D1b3 implement that
  deliverable on its behalf and are gated by its exit criterion (the
  Meson `-g` build), and the work below depends on them. The driver
  accepts `-g`, `-g1`, `-g2`, `-ggdb`, `-gdwarf` and the `-gdwarf-N`
  versions the host `as` writes on the printed path (determined and
  documented here, each output checked with `readelf`), and refuses `-g3`
  (GCC's macro information, not emitted). The file table's names with
  `-fdebug-prefix-map=` applied, and the same maps passed to `as`
  (`--debug-prefix-map`), so the assembler's compilation directory
  (`DW_AT_comp_dir`) and names are mapped too. The debug settings are
  recorded in the unit record and the AST records, and replay uses them
  (the printed assembly, whose digest the record keeps, has the `.file`
  and `.loc` directives). On this path the host `as` writes its own
  assembler-language compilation unit; D2e1 replaces it. Tests: `gdb` sets
  a breakpoint by line and `bt` names file and line through compiled
  frames, with and without `-O`; a `backtrace()` fixture through compiled
  frames; the `unwind` area with `-g`; the complete debug sections of one
  source compiled under a map from two roots, byte-identical and with no
  unmapped root. CI installs `gdb` for these.
- **D2a. TRUSTED: the meaning of a variable location.** No dependency
  (pending Q11). The interpreter of section 3, for the active frame, and
  what a variable holds at a related source state. Exact text to the
  coordinator.
- **D2b. Variable identity through the passes.** No dependency. The
  first slice's domain: parameters and block-scope objects of automatic
  storage duration that are not VLAs (a block-scope `static` is one
  persistent object with a symbol, not a slot, and is left to a later
  `DW_OP_addr` slice; a VLA waits for milestone 9). A debug map from
  each source variable instance (declaration, scope, and the instance a
  block's re-entry creates, C17 6.2.4p6; shadowing kept apart, 6.2.1p7),
  with its width and representation, to its `Lc` slot or temporary,
  carried by `linearise`, SSA renaming, selection, SSA destruction with
  its edge copies, and placement, to the locations of the final code,
  with per-point availability (at a merge, before the edge moves the
  value is in the argument's home and after them in the parameter's); no
  effect on any semantics. Uninitialised values are unavailable.
- **D2c. The validator.** Needs D2a and D2b. Checks each proposed entry
  at every instruction boundary of its half-open range against the
  passes' relations, for every related state reaching it. Tests: an
  overlong range covering an instruction where the location holds
  another value, rejected; one PC reached with conflicting values on two
  paths, rejected.
- **D2d. Its soundness proof, at `-O0`.** Needs D2c. `validate_sound`.
- **D2e1. The DWARF producer.** Needs D2d, D1b3 and the companion's
  debug sections on the printed path (section 8). The C compilation unit
  (bound to the line table by `DW_AT_stmt_list`, so the host `as` writes
  no competing one), subprogram, scope, parameter, variable and
  base-type DIEs, and the location lists, in the format of each accepted
  flag: DWARF 5 `.debug_loclists` under `-gdwarf-5` and the default, the
  DWARF 4 `.debug_loc` under `-gdwarf-4`, and line tables only (no
  locations, documented) under an older version.
- **D2e2. TRUSTED: the read-back and the linked handoff.** Needs D2e1.
  A read-back of the assembled object: its entries (types, scopes,
  expressions, piece sizes, half-open ranges) are the validated ones,
  and each range's relocations name the validated function's label with
  the validated offsets as addends (an `ET_REL` range is unresolved until
  linked). For a linked program: the read-back definitions are TRUSTED,
  and the handoff is that the linker applies the relocations as the gABI
  says (the assumption the linked-image check already makes for code);
  the claim covers the functions that survive the link, and none for a
  stripped program. Tests: one CU per object, its `DW_AT_stmt_list`
  reference, the location lists for each format, and a mutated
  relocation addend rejected.
- **D2f. The observation-point oracle.** Needs D2e2. Fixtures with
  defined, stable values (none whose value depends on unspecified
  evaluation order, C17 6.5p3) and explicit expected values at each
  observation point at `-O0` (calls, volatile accesses, marked
  statements), checked through `gdb` in frame 0 (the active frame); the
  same fixtures at the optimisation levels; a caller-frame check (`up`)
  as a test outside the claim.
- **D2g. Locations under optimisation.** Needs D2f and milestone 8's
  passes. Each enabled pass re-establishes the validator's preconditions
  for the debug map it carries (or drops entries), and `validate_sound`
  is extended over the composed optimised simulation; locations are
  emitted at an optimisation level only once every pass that level
  enables has both, and before that the level gets line tables only. One
  PR per pass if needed.
- **D2h. Inline scopes.** Needs D2g and milestone 8's inliner, with the
  same rule for the inliner: its debug map and `validate_sound` across
  it before inline locations are emitted. A fixture with two inline
  instances of one declaration told apart.

### R: reproducibility

- **R1. Reproducibility tests.** No dependency. A `repro` area in
  `tests/run.sh`: the same inputs compiled twice, and in parallel, give
  byte-identical assembly, objects, unit records, archives (`ar` in
  deterministic mode) and checked executables; working-directory
  independence for one absolute source. The translation-time macros: a
  unit that prints its `__DATE__` and `__TIME__`, compiled under a fixed
  `SOURCE_DATE_EPOCH`, whose output is asserted to be the epoch's UTC
  date and time (C17 6.10.8.1), through compile, checked link and
  `--check-image`; and under a second epoch, which must change them.
  `__TIMESTAMP__` is the source's modification time in local time
  (the frontend's `timestampOf`), so the file's mtime and the time zone
  are inputs: a test fixes both and compares, and the identical-inputs
  rule in docs/DRIVER.md lists them; without `SOURCE_DATE_EPOCH`,
  `__DATE__` and `__TIME__` are the wall clock and no output that uses
  them is claimed reproducible. Expected differences until R2, recorded
  as such: an ordinary source copied to two roots (different tag, so
  different labels, and different note paths), and relative source
  arguments from two working directories (the note records the
  directory). It extends, and does not repeat, the existing comparisons
  of section 2.
- **R2a. Stable unit identity.** Needs R1 (pending Q6). Under a prefix
  map, an ordinary unit's tag comes from its logical (mapped) path, as a
  frozen unit's already does. Two distinct files with one logical name
  get the same tag; the checked link refuses them, naming both units and
  the maps, as it refuses duplicate tags today. Tests: two such units
  refused; one source in two roots giving the same tag.
- **R2b. TRUSTED: the record under maps.** Needs R2a. Every path-bearing
  field of the unit record and the AST records (source, canonical path,
  directory, `-I` and `-include` operands, include-path environment) is
  serialized logically under one stated policy; a record without the new
  fields is stale and refused with the stale-record message (no
  defaults).
- **R2c. TRUSTED: the replay's resolver.** Needs R2b. The replay finds
  each logical root's physical root through a driver option given on
  both entry points (the checked link and standalone `--check-image`),
  refusing an ambiguous or missing mapping, never by inverting the maps
  (ambiguous when two roots map to one). Tests: checked links and
  `--check-image` from both roots, and `--check-image` on an executable
  moved away from its objects' directory.
- **R3. TRUSTED: `-ffile-prefix-map=` and `-fmacro-prefix-map=` for C
  input.** Needs the frontend (section 8) and R2c. `-fmacro-prefix-map=`
  maps the expansions of `__FILE__`, `__FILE_NAME__` and `__BASE_FILE__`,
  `#line` names included, while the presumed location itself (for
  diagnostics and line tables) is unchanged; `-ffile-prefix-map=` is both
  that and `-fdebug-prefix-map=`. Several maps, overlapping maps, and
  uses in directives (`#include __FILE__`) follow gcc 11.5's behaviour,
  determined against it and documented. The ordered list of maps is
  recorded and replayed (TRUSTED). `__builtin_FILE()` is not implemented
  by the pinned frontend (a call of it is refused); R3 documents that,
  and section 8 lists it as a separate request.
- **R4. Testing item 8.** Needs milestone 12's SQLite build, D1b3, R2c
  and R3: SQLite built in two directories in one job and on two separate
  hosts (separate CI runs with the toolchain and inputs pinned, the
  artifacts compared), with `-g`, the prefix maps, a fixed
  `SOURCE_DATE_EPOCH`, fixed mtimes and time zone, and archives,
  including an artifact that expands `__FILE__`, `__DATE__` and
  `__TIME__`.

### Prerequisites

| PR | Needs |
|---|---|
| S1a, P1, P2a, C1a, F0, F2a, D1a, D1b1, D2a, D2b, R1 | nothing |
| S1b | S1a |
| S2 | milestone 9's VLA slice, S1b |
| P2b | P1, P2a |
| P3 | P2b |
| C1b | C1a |
| C2 | C1b, the companion's CET-mode and SHSTK changes |
| F1 | F0, milestone 4's builtins slice |
| F2b | F1, F2a |
| F2c | F2b |
| F3 | F2c |
| D1b2 | D1a, D1b1 |
| D1b3 | D1b2 |
| D2c | D2a, D2b |
| D2d | D2c |
| D2e1 | D2d, D1b3, the companion's debug sections on the printed path |
| D2e2 | D2e1 |
| D2f | D2e2 |
| D2g | D2f, milestone 8's passes |
| D2h | D2g, milestone 8's inliner |
| R2a | R1 |
| R2b | R2a |
| R2c | R2b |
| R3 | R2c, the frontend's macro maps |
| R4 | milestone 12's SQLite build, D1b3, R2c, R3 |

S1a is the first PR (no dependency, and it leads to the end of a dated
exception).

## 6. Driver changes, in one place

| Flag | Today | Then |
|---|---|---|
| `-fstack-clash-protection` | accepted, dated exception; no code change | S1b: accepted, the guarantee; still no code change |
| `-fstack-protector`, `-strong`, `-all` | refused | P3 |
| `-fno-stack-protector` | accepted, changes nothing | P3: turns protection off, last wins |
| `-fstack-protector-explicit` | refused | refused (no `stack_protect` attribute in the frontend) |
| `-fcf-protection=branch` | refused | C1b |
| `-fcf-protection`, `=full`, `=return` | refused | C2 |
| `-fcf-protection=none` | accepted, changes nothing | C1b: turns IBT off, last wins; C2: also SHSTK |
| `-fcf-protection=check` | refused | refused (GCC's link-time consistency check under LTO, which has no meaning here) |
| `-mshstk` | refused | refused (`__SHSTK__` and the builtins are not supported) |
| `-g`, `-g1`, `-g2`, `-ggdb`, `-gdwarf` | refused | D1b3 |
| `-gdwarf-N` | refused | D1b3: the versions the host `as` writes on the printed path |
| `-g3` | refused | refused (no macro information) |
| `-fdebug-prefix-map=` | accepted, maps nothing | D1b3: maps the line tables' file names and, through `as`, the compilation directory; R2b: also the records' paths |
| `-ffile-prefix-map=`, `-fmacro-prefix-map=` | refused when compiling or checking C; kept for `-E`, `-M`, `-MM` | R3 |
| `-D_FORTIFY_SOURCE=N` | a macro; glibc's gate stays off in the predefined environment (no `__OPTIMIZE__`); forced on, a wrapper's object-size nodes are refused at intake | F3 |

Every acceptance comes with the setting carried out and the refusal
table in docs/DRIVER.md updated in the same PR. Each PR that accepts a
setting states, for each compile entry point, whether it accepts it and
how its formats encode it:

- an ordinary source compile: the unit note's record, replayed by the
  checked link;
- a compile with `-fvcc-ast-record=`: the AST record as well, which must
  name the same settings as the note;
- a frozen compile, which starts from a preprocessed AST: a setting that
  changes predefined macros (`__CET__`, `__SSP*__`, `__OPTIMIZE__`, the
  prefix maps) cannot apply there, so the frozen compile refuses it
  unless the frozen record was made under the same setting, which the
  record encodes; a setting that changes only code (the protector, IBT,
  `-g`) is recorded in the frozen record as in the note.

A record made before a field existed is stale and refused with the
stale-record message (no default values). Each such PR adds a
cross-path fixture: the same unit through the ordinary, AST-record and
frozen paths, each replayed, and a record whose settings differ from the
object's refused.

## 7. Exit criteria

Each is a pass condition on the stated domain; the milestone does not
close while one fails or while a ruling it depends on is pending:

- **Stack clash:** S1b merged, the dated exception gone; if milestone 9
  admits dynamic allocations before the milestone closes, S2 too.
- **Stack protector:** P3 merged, with the no-spurious-failure theorem
  and the failure-edge theorem; the "stack-overwriting" part as ruled in
  Q2.
- **CET:** C1b and C2 merged, every mode's bits checked on the assembled
  objects.
- **`_FORTIFY_SOURCE`:** F3 merged, levels 1 and 2 effective (asserted)
  for every wrapper of F2a's matrix, each with its check shown present
  and exercised; level 3 effective or ruled otherwise; zero fallbacks:
  a wrapper outside the matrix, or a case Q12 does not admit, is an
  explicit refusal (Testing item 7's zero fallbacks, validator
  rejections and malformed certificates, applied to the suite).
- **Debug information:** D1b3 (with milestone 14's `-g` exit), D2f, D2g
  for the optimisation levels milestone 8 has delivered, and D2h with
  its two-instance fixture (or, if milestone 8 has no inliner by then, a
  scope ruling from Kim); Testing item 5 with zero wrong values, a
  per-corpus availability target (pending Q11) that "everything
  optimised out" fails, and zero validator rejections (Testing item 7):
  the location generator proposes only entries the validator accepts,
  and an unavailable variable is one the generator gives no entry.
- **Reproducibility:** R1 to R4 merged, the `repro` area passing in CI,
  with the time inputs of R1 (the epoch, the mtimes and the time zone)
  fixed or normalised on every path that claims identical output,
  across roots and in replay.
- The mutants of every new trusted definition killed by named tests.

## 8. Cross-repository requests (not filed)

PLAN.md requires producer changes first and a separate repin. The
coordinator files each when the PR that needs it starts:

- **lean-verified-asm, CET:** the property note's IBT and SHSTK bits
  chosen independently by the target (IBT only, SHSTK only, both), for
  units with and without code; and SHSTK acceptance of the backend's
  shapes: an intra-function `lea r11, [rip + L]; jmp r11` (the
  unconditional block branch), the conditional one
  (`lea r11, [rip + L1]; lea r10, [rip + L2]; cmov r11, r10; jmp r11`),
  `call r10`, and the references to non-entry code labels those `lea`s
  make, which its label-reference rule rejects separately. Needed by C2,
  whichever branch shape it uses.
- **lean-verified-asm, debug sections:** emission, on the printed path,
  of `.debug_info` and `.debug_abbrev` with a C compilation unit,
  subprograms, lexical scopes, parameters, variables and base types, of
  DWARF 5 `.debug_loclists` and DWARF 4 `.debug_loc`, with
  `.debug_str_offsets`/`.debug_addr` as needed and the section-offset
  relocations between them (to `.debug_abbrev`, `.debug_line`,
  `.debug_str` and the location lists) and code-label relocations.
  Needed by D2e1. The direct object writer's parity is the companion's
  own, tracked separately.
- **lean-c-frontend:** `-fmacro-prefix-map=` (and `-ffile-prefix-map=`'s
  macro part) applied to the expansions of `__FILE__`, `__FILE_NAME__`
  and `__BASE_FILE__`, `#line` names included, keeping the presumed
  location; and statement positions for statements without an
  expression. Needed by R3 and D1b1. Separately and optionally,
  `__builtin_FILE()`.

## 9. Open questions (for the coordinator, and Kim where marked)

- **Q1 (Kim): what reaching the failure call is.** (a) An external call of
  `__stack_chk_fail`, whose contract says the environment ends the process
  as `abort` does, after writing its message, which the existing `abort`
  event records; the contract assumes the supported C library and no
  `SIGABRT` handler that returns control to compiled code (C17 7.22.4.1p2
  allows a handler), stated as an environment assumption. (b) A new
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
- **Q7: when the stack-clash exception ends.** (a) With S1b's semantic
  statement (`StackFrontier`); (b) with S1a's syntactic criterion alone.
  Recommendation: (a): the criterion is not itself the guarantee, and
  the classifier it relies on is checked against Kraken only in S1b.
- **Q8 (Kim): known object sizes.** (a) A trusted rule giving the known
  size where the object is known (F0), which changes the results of
  admitted programs from "unknown" to GCC's where GCC folds; (b) keep
  "unknown" everywhere, so `_FORTIFY_SOURCE` compiles but its size-based
  checks never fire (the level-2 format checks still apply), documented.
  Recommendation: (a), since PLAN.md names fortify as working "through
  the object-size builtins".
- **Q9 (Kim): the predefined macros of an optimisation level.** glibc
  enables fortification only under `__OPTIMIZE__`, which the frontend
  does not define, and selects its extern-inline paths on
  `__NO_INLINE__`, which it does. (a) GCC's set for every unit: at
  `-O1` and above, `-Og` and `-Os`, `__OPTIMIZE__` defined and
  `__NO_INLINE__` not, and `__OPTIMIZE_SIZE__` at `-Os`; recorded and
  replayed, accepting that headers then select their optimised inline
  paths, which the intake must handle (F2); (b) define `__OPTIMIZE__`
  only when `_FORTIFY_SOURCE` is given, keeping `__NO_INLINE__`, a
  header environment no GCC configuration has; (c) leave fortify off.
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
  checks abort some calls C17 defines (section 3: `snprintf` or
  `vsnprintf` with a bound larger than the known size whose output
  fits, and `%n` through a writable format at level 2). (a) Admit them
  as decision-72 exceptions, each with its row in docs/C-SEMANTICS.md
  and the exact abort condition in its contract; (b) keep fortification
  off for the affected functions by not admitting their wrappers (the
  unit is refused when it calls one under `_FORTIFY_SOURCE`); (c) leave
  fortify off. Recommendation: (a), since a user who asks for
  `_FORTIFY_SOURCE` asks for glibc's checks, with each case listed.
