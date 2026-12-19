# Milestone 11: hardening and debug information (plan)

Status: **plan for milestone 11** (PLAN.md, *Milestones* 11), written on
2026-12-19 before any of its code, against main at `33330ef68` and the
pinned companions (`lake-manifest.json`: lean-verified-asm `d905d0e3`,
Kraken `35c1bf14`, lean-c-frontend `92db4912`). It lists what the
milestone needs, what already exists, what will be trusted and what
proved, and a sequence of PRs, each about a day's review or less, with
their prerequisites.

**Pending rulings.** Section 9 lists open questions. The plan is written
on the recommended option of each, and every place that depends on one
says so ("pending Qn"). A PR that does not depend on a pending question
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

Sources: the System V psABI and the ELF gABI (already recorded), the
Intel SDM's CET chapters, the DWARF 5 specification, and, for the
options and their observed behaviour, GCC 11's manual (*Instrumentation
Options*, *Debugging Options*, *x86 Options*), GNU ld's options (`-z ibt`,
`-z shstk`, `-z cet-report`), the x86-64 psABI's GNU property section,
glibc's *Source Fortification* section, and the Linux kernel's x86
shadow-stack documentation. Each PR that relies on one of these records
its edition and sections in `docs/SOURCES.md` (PLAN.md, *Adding
sources*). No other compiler, verified compiler or formal C semantics
was consulted.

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
code that might reach `2 ^ 31` bytes; ledger 97), at every `-g` level and
whatever the unwind-table flags say. The object model passes over CFI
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
jumps through `r11` (`Seq.lean`, `jumpTo`, `SCtx.term`); edges with
arguments go through trampolines. Even `int f(void) { return 0; }` jumps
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
`__NO_INLINE__` is, and the frontend advertises GNU C 4.2.1. So glibc's
`<features.h>` turns `_FORTIFY_SOURCE` off for every unit lean-cc
compiles, and no `__CET__` or `__SHSTK__` is defined.

**What the objects carry.** A lean-cc object has the sections its unit
needs among `.text`, `.rodata`, `.data` and `.bss`, the unit note
`.note.vcc.unit`, `.note.GNU-stack`, an `.eh_frame` when some function
gets CFI, and a `.note.gnu.property` that `as` adds itself, with only
the "x86 ISA used" and "x86 feature used" properties: no
`GNU_PROPERTY_X86_FEATURE_1_AND`, so no IBT or SHSTK bit. Under the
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
- the checkers: under `Target.cet`, the landing-pad check (every
  address-taken code label, found also through `lea`, must start with
  `endbr64`) and the property note, which declares IBT, and SHSTK as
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
that a `lea` names, its shadow-stack checker never grants SHSTK, and its
protector check refuses the backend's epilogue (callee-saved registers
reloaded by `mov` before the `add rsp`) and any unit that mixes
protected and unprotected functions.

**Object sizes and the checking functions.** docs/C-SEMANTICS.md gives
`__builtin_object_size` and `__builtin_dynamic_object_size` their rules
(`Red.objectSize`, builtins2): for modes 0 and 1 the result is always
the unknown-size answer `(size_t) -1`. The checking functions have their
contract shape (`Contract.chk`). The intake refuses the builtin nodes
(`slice.builtin`); a call of a checking function such as `__printf_chk`
is an ordinary external call.

**Reproducibility.** `tests/run.sh` (area `driver`) compiles one
absolute source to assembly from two working directories and compares
the bytes. Nothing compares objects, archives or checked executables,
and nothing compiles under the translation-time macros. The unit tag,
which is part of the emitted labels and section anchors, is the stem
and a hash of the source's canonical path (`CUnit.tagOf`), so one source
copied to two directories compiles to different assembly; the unit note
also records the source's path, canonical path and working directory and
the `-I` and `-include` operands (`UnitRecord`), which the checked link's
replay reads. `SOURCE_DATE_EPOCH` is read by the frontend's
preprocessor and by the replay (docs/DRIVER.md, the stale-record entry).

## 3. Trusted and proved, per item

The rule throughout: a guarantee PLAN.md calls *provable* is a theorem
about the compiled code, stated over trusted definitions kept as small
as possible and listed in docs/TRUST.md; metadata no execution rule reads
(unwind and line tables) stays outside the theorem, as CFI does (decision
63:a), trusted only in that the object model passes over it, and tested.
A PR is TRUSTED when it changes a trusted document or a definition one
of them describes (PLAN.md, *Changes that wait for the human*), wherever
the definition lives: `VerifiedCCSpec` (including `Compile.Opts` in
`Compile/Error.lean` and the premises of the statements, such as
`Open.LinkLoaded`), docs/TRUST.md, docs/TARGET-SEMANTICS.md,
docs/C-SEMANTICS.md, and the parts of the driver docs/TRUST.md describes
(the linked-image check and its replay).

- **Stack clash** (pending Q7). Two layers:
  - *A sufficient syntactic criterion, untrusted:* `StackProbed`, over a
    code section's directives: every instruction that may write `%rsp`
    is `sub rsp, k` with `0 ≤ k ≤ guardMin` immediately followed by an
    instruction that accesses `[rsp]` and writes no `%rsp`, or
    `add rsp, k` with `k ≥ 0`, or `call` or `ret`. Proved: every code
    section `emit` produces is `StackProbed`.
  - *The guarantee, trusted:* a statement over the target semantics,
    `StackFrontier`: for every step that the machine takes at an
    instruction of our code from a state whose `%rsp` is at least
    `stackLo`, either the new `%rsp` is at least `stackLo`, or it is in the
    guard (`[guardLo, stackLo)`) and the next instruction, also ours,
    accesses `[rsp]` (and so faults there, by `Image.perms`). So compiled
    code never moves `%rsp` from the stack to below the guard. Proved:
    `StackProbed` code satisfies `StackFrontier` (with a proof that the
    register classifier `StackProbed` uses agrees with Kraken's
    semantics), hence so does all emitted code. It says nothing about
    ordinary accesses to memory below the guard that do not move `%rsp`,
    which are defined C accesses of other objects.
- **Stack protector** (pending Q1, Q2, Q5). Trusted: a mode-conditioned
  premise of the loaded image and the environment: in a protected link,
  `%fs` holds a base whose 8 bytes at `+0x28` are mapped, readable,
  outside every region the simulation relates, and unchanged, with the
  base itself, by every environment step (calls out, callbacks and
  returns included); unprotected links keep their premises unchanged.
  Also trusted: the meaning of reaching the failure call (Q1), and the
  synthesized external `__stack_chk_fail` in the link model (a
  definition, arity and contract for a name the source unit need not
  declare). Proved: the emission relation keeps "the canary slot holds
  the canary word" in every related state, so the check falls through on
  every covered execution (no spurious failure; part of `Emit.correct`
  and so of the main theorems); and a failure-edge theorem, stated with
  the environment's contract hypotheses, that the target reaches the
  failure call only in an execution whose source counterpart reaches UB
  (or an environment contract violation) after the matching prefix.
  `Beh.Improves` alone does not give this (it also admits an unmatched
  target behaviour after `envBad`, and does not identify which check
  failed), so the theorem is about the specific failure edge. That the
  UB is a *stack-overwriting* one is Q2.
- **CET** (pending Q4, Q10). Trusted: `IbtOk`, over an object: every
  address our code can branch to indirectly, namely every function entry
  of external linkage or whose address is taken, every block label and
  trampoline a `lea` names for a `jmp r11`, and every label our data
  takes, starts with `endbr64`; `ShstkOk`: each function's `ret`
  executes with `%rsp` at the slot its entry's return address is in,
  which no instruction of ours writes, and our code makes no other
  transfer a shadow stack checks; and the rule that the object's
  serialized `GNU_PROPERTY_X86_FEATURE_1_AND` bits are exactly the mode's
  and are set only when the predicates hold. The bits are checked on the
  assembled object, not only on the program (the driver reads the
  object's note back), so a printer that writes other bits is caught.
  Proved: every object `emit` produces under the mode satisfies the
  predicates, and the main theorems are unchanged (`endbr64` is a
  no-operation in Kraken). For callbacks, the obligation on a foreign
  target (that it starts with `endbr64`) is the foreign code's, stated as
  such. Not claimed: that anything is enforced at run time, which needs
  every object of the link marked (or `ld -z ibt`/`-z shstk`), the kernel
  and the C library to turn the feature on, and a processor that has it.
- **`_FORTIFY_SOURCE`** (pending Q8, Q9). Today's `Red.objectSize`
  answers "unknown" for modes 0 and 1, so no size check could fire. A
  known-size rule is a TRUSTED change of the C semantics (F0). Activation
  (`__OPTIMIZE__`, Q9) changes which header code is selected, so it is a
  documented driver setting replayed with the unit. Where glibc's checks
  abort a program C17 defines (`snprintf(buf, 8, "")` with a four-byte
  `buf` is defined, C17 7.21.6.5p2, but `__snprintf_chk` with the known
  size aborts), the admitted case is less defined than C17, which needs
  its own row in docs/C-SEMANTICS.md and a tracked issue (decision 72).
- **Line tables.** Trusted: the object model passes over `.loc` items, as
  it does over CFI (`itemsModel`; the file table `Program.files` is a
  field of the program, not an item, and is not in the model). The line
  rows are unverified metadata.
- **Variable locations** (pending Q11). Trusted: the meaning of the DWARF
  subset claimed, an interpreter over a machine state of the location
  forms the validator accepts: a register (`DW_OP_reg*`), an
  `%rsp`-relative slot (`DW_OP_breg7`) and `DW_OP_piece` composites over
  PC ranges; and what a variable holds at a related source state.
  `DW_OP_call_frame_cfa` and `DW_OP_fbreg` through a CFA are excluded,
  since they read the unverified CFI rows. Proved: the validator's
  soundness, at every PC an accepted entry advertises: ranges are cut to
  the observation points where the simulation relation relates the
  machine state to a source state, so no PC inside a multi-instruction
  sequence is claimed. Emitted bytes are bound to the validated entries
  by a read-back check of the assembled object's DWARF.
- **Reproducibility.** Tests, plus the replay's handling of mapped paths
  (R2), which changes the inputs the driver's replay reconstructs for the
  linked-image check, a part of the driver docs/TRUST.md describes: R2 is
  TRUSTED in that sense.

## 4. Dependencies on other work

| Dependency | Needed by | State |
|---|---|---|
| milestone 9, VLAs and `alloca` | S2 (dynamic allocations probed, with their exhaustion proof); P3's selection for functions whose only arrays are dynamic | semantics in progress; compiler slice not started |
| milestone 4, the builtins slice (object sizes through the intake) | F1 | semantics merged (builtins2); intake refuses `slice.builtin`; no owner |
| glibc's fortify wrappers (`extern __inline … __attribute__((__always_inline__, __gnu_inline__, __artificial__))`, some using `__builtin_va_arg_pack`) through the intake and lowering | F2 | the frontend elaborates them; the C semantics and the intake limit them |
| milestone 14's line-table deliverable (no issue yet) | D1b, and everything in D2 that needs a line or a compilation unit | not started |
| milestone 8, optimisation passes and inlining | D2g, D2h | in progress |
| lean-verified-asm: CET modes chosen independently (IBT only, SHSTK only, both), and SHSTK and protector acceptance of the backend's branch and epilogue shapes (section 8) | C2; P2b only if it uses the companion's protector check (it does not, below) | not requested |
| lean-verified-asm: debug-section emission (section 8) | D2e | not requested |
| lean-c-frontend: `-fmacro-prefix-map=` applied to `__FILE__`, `__FILE_NAME__`, `__BASE_FILE__` and `__builtin_FILE()`; statement positions for statements without an expression | R3; D1b's coverage of such statements | not requested |
| fn-ptr F3a/F3b (#752 and its successor) | C1's address-taken functions; C2's indirect-call coverage | in review |
| milestone 12, SQLite through `lean-cc` | R4 | not started |

## 5. The PRs

Each is about a day's review or less. **TRUSTED** marks a PR under the
rule of section 3 (title prefix TRUSTED, label `needs-human-review` where
the trusted-base rule asks for it). None changes the text of
`VerifiedCCSpec/Correctness.lean`. Tests that a mutant must be killed by
are named declarations in test modules (not bare `#guard`s), so the
mutation harness can credit them.

### S: stack-clash protection

- **S1a. The criterion and its proof for emitted code.** No dependency;
  not TRUSTED. `StackProbed` (section 3) and its register classifier
  (every constructor of Kraken's `Operation` and `AvxOperation` listed),
  in `VerifiedCC`; `emit_stackProbed`: every code section of every
  object `emit` produces, under any assignment whose registers are the
  allocatable ones (as `place`'s are), is `StackProbed`; then the same
  for `compileObj`. Tests: named negative cases (a `sub rsp, 4097`, a
  step without its probe, a negative `add rsp`, a `mov rsp, …`, a `pop`)
  and emitted-code cases with a full-size step, with and without CFI.
- **S1b. TRUSTED: the guarantee; the dated exception ends.** Needs S1a.
  `StackFrontier` (section 3) in `VerifiedCCSpec`, with its statement
  about the compiler; the classifier's agreement with Kraken's semantics
  (an instruction whose classifier omits `%rsp` leaves it unchanged; the
  `sub`, `add`, `call` and `ret` forms move it as stated); the proof for
  `compileObj`. docs/TRUST.md (*The finite stack*) and docs/DRIVER.md:
  the exception's text becomes the guarantee, with its domain (the static
  frames of today's slice). The PLAN.md note is Kim's: the coordinator
  removes it through a PLAN PR when S1b merges. The flag stays recorded
  and changes no code (every frame is probed).
- **S2. Dynamic allocations.** Part of milestone 9's VLA and `alloca`
  slice: its allocation sequence probes every page, `StackProbed` gains
  that form, and the slice proves the dynamic outcome itself (size and
  alignment arithmetic, exact-page boundaries, an allocation that does
  not fit reaching the witnessed guard fault, and restoration on the
  scope exits it supports), which the companion's fitting-reservation
  theorem does not give. Until S2, the guarantee's domain is static
  frames.

### P: the stack protector

The backend checks its own protected code by proof, not with the
companion's `Target.stackProtector` check, which refuses its epilogues
and mixed units (section 2).

- **P1. TRUSTED: the canary premise and the failure call.** No dependency
  (pending Q1, Q5). The mode-conditioned premise of section 3 in
  `Open.LinkLoaded`'s family, the synthesized `__stack_chk_fail` (its
  definition in the image, its arity and contract, the boundary of the
  call, and what is refused when it is supplied by something other than
  the supported C library), and the freestanding refusal (Q5). Exact
  text to the coordinator. Named tests and mutants on each clause.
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
  accesses (no signed-32-bit assumption), and takes the failure edge in
  the backend's own branch form (`lea`, `cmov`, `jmp r11`), so no
  branch distance matters; the failure block calls `__stack_chk_fail`.
  Proofs: `Emit.correct` with the slot invariant; `Emit.total`; the
  failure-edge theorem (section 3).
- **P3. TRUSTED: the driver setting and the tests.** Needs P2b. The
  protection mode in `Codegen` and in `Compile.Opts` (a trusted
  structure), the unit record and replay. `-fstack-protector-strong`
  protects every function with an array or an address-taken object
  (after milestone 9 also `alloca` and VLAs), a superset of GCC's
  `-strong`; `-fstack-protector-all` protects every function;
  `-fstack-protector` protects the `-strong` set (pending Q3);
  `-fstack-protector-explicit` stays refused; `-fno-stack-protector`
  turns protection off, the last of these options winning, which today's
  driver does not do. Tests: the structural differences (the slot, the
  store, the checks, the failure block and its import, the frame size and
  CFI) for each mode; a same-unit mix of protected and unprotected
  functions; separate links with mixed records; a controlled fixture in
  which a gcc-compiled callee overwrites the caller's canary slot through
  a pointer the caller passes, so the failure edge is known to be taken,
  stopped with glibc's message and abort status; a corpus with protection
  on giving the same output as without.

### C: control-flow protection

- **C1. TRUSTED: IBT.** No dependency (pending Q4, Q10).
  - `IbtOk` (section 3) and `emit_ibtOk`. On the recommended Q10 option,
    emission puts `endbr64` at every function entry and at every block
    label and trampoline a `lea` names (every block label, since every
    jump between blocks is indirect), and runs the companion's checker
    with `Target.cet`, whose landing-pad check must pass (`Emit.total`).
    Address-taken static functions are covered by the entry rule
    whatever F3's state.
  - The property note: `IBT` only; the driver reads the assembled
    object's note back and refuses the object if its bits are not the
    mode's (the companion's printer adds SHSTK whenever its shadow-stack
    checker passes, which today's branch shape never allows; with that
    shape changed, C1 needs C2's companion change first).
  - `Emit.correct` over the extra no-operation instructions.
  - Driver: `-fcf-protection=branch` accepted, `-fcf-protection=none`
    turning it off, the last winning; `__CET__` predefined as GCC does
    (bit 0 for branch); recorded and replayed.
  - Tests: the note of our objects for `branch` and `none`; the IBT bit
    of a link whose every input is IBT-marked (inputs inspected, gcc's
    built with `-fcf-protection=branch`), with an unmarked control that
    removes it; `ld -z cet-report=warning` reporting no missing IBT for our
    objects (IBT warnings told from SHSTK ones); a source fixture that
    reads `__CET__`; a mutant without one block label's `endbr64` refused
    by the checker and by `IbtOk`'s named test.
- **C2. TRUSTED: shadow-stack compatibility.** Needs C1 and the
  companion's CET-mode and SHSTK changes (section 8), or a branch shape
  its checker accepts. `ShstkOk` and `emit_shstkOk`; the note's SHSTK bit
  for `return` and `full`; `-fcf-protection=return`, `=full` and bare
  `-fcf-protection` (`full`) accepted, with `__CET__` bit 1. `-mshstk`
  stays refused: GCC defines `__SHSTK__` under it, and the frontend has
  neither the macro nor the shadow-stack builtins. Tests: the exact bits
  for every mode; indirect calls (with F3); where the host's kernel,
  glibc and processor allow user shadow stacks, a program built only of
  SHSTK-marked objects run with them requested, checking that the
  thread's status (`ARCH_SHSTK_STATUS`) shows the feature on, and
  reporting a host that cannot as skipped, with the reason.

### F: `_FORTIFY_SOURCE`

- **F0. TRUSTED: object sizes that are known.** No dependency (pending
  Q8). A rule for `__builtin_object_size` and
  `__builtin_dynamic_object_size` that gives the known size where the
  object is known, in each of the four modes, with the unknown answers
  kept where it is not; tests at the boundary sizes (one less, equal, one
  more).
- **F1. Object sizes through the intake.** Needs F0 and milestone 4's
  builtins slice (which may be this PR, if it still has no owner):
  lowering and proofs for the builtin nodes.
- **F2. The fortify wrappers.** Needs F1. Calls of glibc's
  `__fortify_function` wrappers: the `gnu_inline` and `always_inline`
  forms in the caller's context, and a fallback for the wrappers built on
  `__builtin_va_arg_pack` (the call of the unchecked function, or a
  refusal of the unit, documented).
- **F3. TRUSTED: activation and the end-to-end tests.** Needs F2
  (pending Q9). The policy that makes glibc see an optimisation level
  (`__OPTIMIZE__`), recorded and replayed; level 3 only once the
  frontend advertises a GCC version glibc's level-3 gate accepts, else
  documented as giving level 2. The decision-72 rows for the defined
  cases glibc's checks abort. Tests: the effective level asserted before
  the corpus runs; each level against gcc built with the same level
  (and a GCC 12 or later oracle for level 3 where available); defined
  cases at the size boundaries, zero lengths, `snprintf(NULL, 0, …)`
  (C17 7.21.6.5p2), and a controlled overflow stopped with glibc's
  message. Partial delivery (a level or a wrapper that falls back) is
  allowed only as listed in section 7.

### D: debug information

- **D1a. TRUSTED: the object model passes over `.loc`.** No dependency.
  As #637 did for CFI: `itemsModel` skips `.loc` items, which move no
  offset; named tests that the model, the offsets and the placement are
  the same with and without them, and that a `Program.files` table
  changes neither; mutants as #637's.
- **D1b. Line tables (milestone 14's deliverable).** Needs D1a. PLAN.md
  gives line tables to milestone 14; this PR implements that deliverable
  on milestone 14's behalf and is gated by its exit criterion (the Meson
  `-g` build), and the work below depends on it. Positions: each
  expression's presumed file and line (`SrcPos`) carried through `Lc`,
  `Cfg` and `Mx` as annotations no semantics reads; statements without
  an expression (a bare `return`, `break`, `goto`) get the position of
  the nearest enclosing one until the frontend supplies statement
  positions. Rows: one `.loc` before the first instruction of each
  sequence that has one, coalesced, never left pending after a sequence
  that emits nothing; a line or file name the checker refuses (C17
  6.10.4p3 allows lines it does not) is omitted, never a refusal of the
  program. The file table from the presumed names, with
  `-fdebug-prefix-map=` applied. The driver accepts `-g`, `-g1`, `-g2`,
  `-ggdb`, `-gdwarf` and the `-gdwarf-N` versions the host `as` writes on
  the printed path (determined and documented in this PR, each output
  checked with `readelf`), and refuses `-g3` (GCC's macro information,
  not emitted). Tests: `gdb` sets a breakpoint by line and `bt` names
  file and line through compiled frames, with and without `-O`; a
  `backtrace()` fixture through compiled frames; the `unwind` area with
  `-g`. CI installs `gdb` for these.
- **D2a. TRUSTED: the meaning of a variable location.** No dependency
  (pending Q11). The interpreter of section 3 and what a variable holds
  at a related source state. Exact text to the coordinator.
- **D2b. Variable identity through the passes.** No dependency. A debug
  map from each source variable instance (declaration, scope, and the
  instance a block's re-entry creates, C17 6.2.4p6–7; shadowing kept
  apart), with its width and representation, to its `Lc` slot or
  temporary, carried by `linearise`, SSA renaming, selection and the
  allocator to `Assignment` locations, with per-point availability; no
  effect on any semantics. Uninitialised values are unavailable.
- **D2c. The validator.** Needs D2a and D2b. Checks each proposed entry
  at the observation points of its range against the passes' relations.
- **D2d. Its soundness proof, at `-O0`.** Needs D2c. `validate_sound`.
- **D2e. Emission and read-back.** Needs D2d, D1b and the companion's
  debug sections (section 8). The C compilation unit, subprogram, scope,
  parameter, variable and base-type DIEs, the location lists, and a
  read-back check that the assembled object's entries (types, scopes,
  expressions, piece sizes, half-open ranges) are the validated ones.
- **D2f. The observation-point oracle.** Needs D2e. Fixtures with defined,
  stable values (none whose value depends on unspecified evaluation
  order, C17 6.5p3) and explicit expected values at each observation
  point at `-O0` (calls, volatile accesses, marked statements), checked
  through `gdb`; the same fixtures at the optimisation levels.
- **D2g. Locations under optimisation.** Needs D2f and milestone 8's
  passes: each pass carries the debug map or drops entries; one PR per
  pass if needed.
- **D2h. Inline scopes.** Needs D2g and milestone 8's inliner.

### R: reproducibility

- **R1. Reproducibility tests.** No dependency. A `repro` area in
  `tests/run.sh`: the same inputs compiled twice, and in parallel, give
  byte-identical assembly, objects, unit records, archives (`ar` in
  deterministic mode) and checked executables; working-directory
  independence for one absolute source; under a fixed
  `SOURCE_DATE_EPOCH`, a unit that expands `__DATE__` and `__TIME__`,
  through compile, checked link and `--check-image`. Expected differences
  until R2, recorded as such: a source copied to two roots (different
  tag, so different labels, and different note paths), and relative
  source arguments from two working directories (the note records the
  directory).
- **R2. TRUSTED: stable unit identity and mapped paths.** Needs R1
  (pending Q6). Under a prefix map, the unit's tag comes from its
  logical (mapped) path, every path-bearing field of the record (source,
  canonical path, directory, `-I` and `-include` operands, include-path
  environment) is serialized under one stated policy, and the
  assembler's compilation directory is controlled; the replay resolves
  the record's inputs through an unambiguous per-unit resolver (not by
  inverting the maps, which is ambiguous when two roots map to one);
  the presumed names a program observes keep GCC's rules. Covered by
  checked links and `--check-image` from both roots.
- **R3. `-ffile-prefix-map=` and `-fmacro-prefix-map=` for C input.**
  Needs the frontend (section 8) and R2: the maps applied to every path
  macro the frontend expands (`__FILE__`, `__FILE_NAME__`,
  `__BASE_FILE__`, `__builtin_FILE()`), in compile and in replay, or the
  cases it does not cover kept refused with a stated boundary.
- **R4. Testing item 8.** Needs milestone 12's SQLite build, D1b, R2 and
  R3: SQLite built in two directories in one job and on two separate
  hosts (separate CI runs with the toolchain and inputs pinned, the
  artifacts compared), with `-g`, the prefix maps, a fixed
  `SOURCE_DATE_EPOCH` and archives, including an artifact that expands
  `__FILE__`, `__DATE__` and `__TIME__`.

### Prerequisites

| PR | Needs |
|---|---|
| S1a, P1, P2a, C1, F0, D1a, D2a, D2b, R1 | nothing |
| S1b | S1a |
| S2 | milestone 9's VLA slice, S1b |
| P2b | P1, P2a |
| P3 | P2b |
| C2 | C1, the companion's CET-mode and SHSTK changes |
| F1 | F0, milestone 4's builtins slice |
| F2 | F1 |
| F3 | F2 |
| D1b | D1a |
| D2c | D2a, D2b |
| D2d | D2c |
| D2e | D2d, D1b, the companion's debug sections |
| D2f | D2e |
| D2g | D2f, milestone 8's passes |
| D2h | D2g, milestone 8's inliner |
| R2 | R1 |
| R3 | R2, the frontend's macro maps |
| R4 | milestone 12, D1b, R2, R3 |

S1a is the first PR (no dependency, and it leads to the end of a dated
exception).

## 6. Driver changes, in one place

| Flag | Today | Then |
|---|---|---|
| `-fstack-clash-protection` | accepted, dated exception; no code change | S1b: accepted, the guarantee; still no code change |
| `-fstack-protector`, `-strong`, `-all` | refused | P3 |
| `-fno-stack-protector` | accepted, changes nothing | P3: turns protection off, last wins |
| `-fstack-protector-explicit` | refused | refused (no `stack_protect` attribute in the frontend) |
| `-fcf-protection=branch` | refused | C1 |
| `-fcf-protection`, `=full`, `=return` | refused | C2 |
| `-fcf-protection=none` | accepted, changes nothing | C1: turns IBT off, last wins; C2: also SHSTK |
| `-fcf-protection=check` | refused | refused (GCC's link-time consistency check under LTO, which has no meaning here) |
| `-mshstk` | refused | refused (`__SHSTK__` and the builtins are not supported) |
| `-g`, `-g1`, `-g2`, `-ggdb`, `-gdwarf` | refused | D1b |
| `-gdwarf-N` | refused | D1b: the versions the host `as` writes on the printed path |
| `-g3` | refused | refused (no macro information) |
| `-fdebug-prefix-map=` | accepted, maps nothing | D1b: maps the line tables' file names; R2: also the unit record's paths |
| `-ffile-prefix-map=`, `-fmacro-prefix-map=` | refused when compiling or checking C; kept for `-E`, `-M`, `-MM` | R3 |
| `-D_FORTIFY_SOURCE=N` | a macro; glibc's gate stays off (no `__OPTIMIZE__`); forced on, the object-size nodes are refused at intake | F3 |

Every acceptance comes with the setting carried out, recorded in the
unit record and honoured by replay, and the refusal table in
docs/DRIVER.md updated in the same PR.

## 7. Exit criteria

Each is a pass condition on the stated domain; the milestone does not
close while one fails or while a ruling it depends on is pending:

- **Stack clash:** S1b merged, the dated exception gone; if milestone 9
  admits dynamic allocations before the milestone closes, S2 too.
- **Stack protector:** P3 merged, with the no-spurious-failure theorem
  and the failure-edge theorem; the "stack-overwriting" part as ruled in
  Q2.
- **CET:** C1 and C2 merged, every mode's bits checked on the assembled
  objects.
- **`_FORTIFY_SOURCE`:** F3 merged, levels 1 and 2 effective (asserted)
  with every wrapper of the corpus working, level 3 effective or ruled
  otherwise; any fallback listed in docs/DRIVER.md with an issue.
- **Debug information:** D1b (with milestone 14's `-g` exit), D2f, and
  D2g for the optimisation levels milestone 8 has delivered; Testing
  item 5 with zero wrong values, a per-corpus availability target
  (pending Q11) that "everything optimised out" fails, and zero validator
  rejections (Testing item 7): the location generator proposes only
  entries the validator accepts, and an unavailable variable is one the
  generator gives no entry.
- **Reproducibility:** R1 to R4 merged, the `repro` area passing in CI.
- The mutants of every new trusted definition killed by named tests.

## 8. Cross-repository requests (not filed)

PLAN.md requires producer changes first and a separate repin. The
coordinator files each when the PR that needs it starts:

- **lean-verified-asm, CET:** the property note's IBT and SHSTK bits
  chosen independently by the target (IBT only, SHSTK only, both), and
  SHSTK acceptance of an intra-function `lea` of a local label followed
  by `jmp` through that register (the backend's block branch), and of
  `call` through a register; or, if the compiler changes its branch shape
  instead, nothing. Needed by C2.
- **lean-verified-asm, debug sections:** emission, on the printed path
  and the direct object path alike, of `.debug_info` and
  `.debug_abbrev` with a C compilation unit, subprograms, lexical scopes,
  parameters, variables and base types, of DWARF 5 `.debug_loclists`
  and `.debug_str_offsets`/`.debug_addr` as needed, with the
  section-offset relocations between them (to `.debug_abbrev`,
  `.debug_line`, `.debug_str` and the location lists) and code-label
  relocations. Needed by D2e.
- **lean-c-frontend:** `-fmacro-prefix-map=` (and `-ffile-prefix-map=`'s
  macro part) applied to `__FILE__`, `__FILE_NAME__`, `__BASE_FILE__`,
  `__builtin_FILE()` and `#line` names by GCC's rules; and statement
  positions for statements without an expression. Needed by R3 and D1b.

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
  failure-edge theorem gives is: if the target takes the failure edge,
  the source execution with the matching prefix reaches UB or an
  environment contract violation. Proving that the UB is a write outside
  an object into the frame needs a classification of UB the semantics
  does not have, and a link from the particular failure edge to that
  class. (a) State the theorem as above and document the informal
  reading "stack-overwriting"; (b) add a UB classification and prove the
  stronger statement. Recommendation: (a).
- **Q3: plain `-fstack-protector`.** (a) Protect the `-strong` set, a
  superset of GCC's (which, at its default `ssp-buffer-size` of 8,
  protects functions with character arrays of at least 8 bytes or
  `alloca`, counting only stack allocations); (b) implement GCC's
  selection; (c) refuse. Recommendation: (a).
- **Q4 (Kim): the level of the CET guarantee.** (a) The structural
  predicates (`IbtOk`, `ShstkOk`) proved of every emitted object, the
  object's bits checked against them, the foreign targets of callbacks
  stated as the foreign code's obligation, and no model of enforcement;
  (b) also an IBT tracker and a shadow stack in the target semantics,
  with a theorem that covered executions of our code never raise a
  control-protection fault. Recommendation: (a) for this milestone.
- **Q5: the protector in a freestanding link.** (a) Refuse (the driver's
  startup sets no `%fs`, so the canary read would fault); (b) have the
  startup set up a minimal thread control block with a canary.
  Recommendation: (a).
- **Q6 (Kim): unit identity and paths under prefix maps.** (a) Under a
  map, the tag and every recorded path are logical (mapped), and the
  replay finds the inputs through a per-unit resolver recorded beside
  the object outside the published image (a side file, or a driver
  option naming the physical root for each logical one), refusing when
  it is ambiguous; (b) record real paths and rewrite them in the
  published executable after the check (objects stay root-dependent);
  (c) keep refusing the maps for C. Recommendation: (a), the only one
  that makes objects identical across roots, as PLAN.md's
  reproducibility item asks.
- **Q7: when the stack-clash exception ends.** (a) With S1b's semantic
  statement (`StackFrontier`); (b) with S1a's syntactic criterion alone.
  Recommendation: (a): the criterion is not itself the guarantee, and
  the classifier it relies on is checked against Kraken only in S1b.
- **Q8 (Kim): known object sizes.** (a) A trusted rule giving the known
  size where the object is known (F0), which changes the results of
  admitted programs from "unknown" to GCC's where GCC folds; (b) keep
  "unknown" everywhere, so `_FORTIFY_SOURCE` compiles but checks
  nothing, documented. Recommendation: (a), since PLAN.md names fortify
  as working "through the object-size builtins".
- **Q9 (Kim): `__OPTIMIZE__`.** glibc enables fortification only under
  `__OPTIMIZE__`, which the frontend does not define. (a) Define it at
  `-O1` and above, as GCC does, for every unit, recorded and replayed,
  accepting that headers then select their optimised inline paths;
  (b) define it only when `_FORTIFY_SOURCE` is given; (c) leave fortify
  off. Recommendation: (a), checked against the corpus first.
- **Q10: IBT and the indirect block branches.** (a) `endbr64` at every
  block label and trampoline (4 bytes each; what the companion's checker
  already accepts); (b) `notrack jmp` for the block branches, exempt from
  tracking only when the process enables `notrack`; (c) direct branches,
  which needs the object model to accept layout-dependent branch sizes.
  Recommendation: (a).
- **Q11 (Kim): the claimed DWARF subset and the availability target.**
  (a) Registers, `%rsp`-relative slots and pieces, at observation points
  only, with no CFA-relative forms, and an availability target per corpus
  program set when D2f has measured `-O0`; (b) also CFA-relative forms,
  which would need the CFI rows verified first. Recommendation: (a).
