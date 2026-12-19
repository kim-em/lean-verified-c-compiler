# Milestone 11: hardening and debug information (plan)

Status: **plan for milestone 11** (PLAN.md, *Milestones* 11), written on
2026-12-19 before any of its code, against main at `33330ef68` and the
pinned companions (`lake-manifest.json`: lean-verified-asm `d905d0e3`,
Kraken `35c1bf14`, lean-c-frontend `92db4912`). It lists what the
milestone needs, what already exists, what will be trusted and what
proved, and a sequence of PRs, each about a day's review or less, with
their dependencies on other milestones. Open questions for Kim are in
section 9; until they are ruled, the PRs that depend on them follow the
recommendation given there.

Inputs: PLAN.md (*Ground rules*, *The compiler*: *Hardening options*,
*Debug information*, *Reproducibility*; *Driver*; *Testing* items 5 and
8; *Milestones* 9, 11 and 14; *Definition of done*), STATUS.md,
`docs/design/COMPILER-ARCH.md`, `docs/design/CODE-MODELS.md`,
`docs/TRUST.md` (*Call frame information*, *The finite stack*),
`docs/DRIVER.md` (*The rule*, *Code-generation settings*),
`docs/C-SEMANTICS.md` (*Object sizes, overflow predicates and the
checking functions*), issue #247 with its PRs #637 and #657 and the
follow-up issue #656, and the pinned lean-verified-asm's `PLAN.md` and
`STATUS.md` (its milestone 11, and `VerifiedAsm.Elf.Dwarf`). Sources:
the System V psABI, the ELF gABI and the x86 GNU property extension, the
Intel SDM (CET), the DWARF 5 specification, and GCC's documentation of
the options. No other compiler, verified compiler or formal C semantics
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
| `-g` line information | line tables; shared with milestone 14, which takes "the part of that work that `-g` needs, line tables" (PLAN.md, milestone 14, *unwind information*) |
| DWARF variable locations | location lists for parameters and locals, checked by a proved validator against the simulation relation; it covers DWARF expressions, pieces, PC ranges and inline scopes; only the subset the validator covers is claimed |
| Reproducibility | byte-identical output for identical inputs (same target, toolchain, sysroot, headers, date and time policy, paths and linker options); `-ffile-prefix-map` and `-fdebug-prefix-map` |
| Testing item 5 | `gdb bt` and `backtrace()` under `-g`; variable values at observation points equal to `-O0`'s; availability tracked as a coverage goal |
| Testing item 8 | SQLite built twice, in different directories and on different hosts, with debug information, `__FILE__`, date and time macros and archives, outputs compared |

The Driver section also lists "the hardening options above" among the
flags `lean-cc` must support, and `-g` with `-O0`…`-O2`.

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
#656 lists the open P3s: each function emitted twice, native stack
proportional to the frame in `withEpilogues`/`growCfi`, asynchronous rows
not observed, saved-register recovery without an end-to-end oracle, no
theorem tying `cfiFits` to `funcItems`, and the stale-object message.
CFI is the model for how this milestone treats other metadata: trusted
only in that the model passes over it, tested otherwise.

**Stack probes.** Every compiled prologue grows its frame in steps of at
most `guardSize` (4096 bytes), each `sub rsp, k` followed by the probe
`cmp byte [rsp], 0` (`Backend/X64/Frame.lean`, `grow`, `growStep`; the
CFI variant `growCfi` in `Emit.lean`). `grow_fault`
(`Proof/Emit/SimCallIn.lean`) proves that a frame that does not fit
faults in the guard by a stack access, so exhaustion stays a witnessed
fault. The only other writes of `%rsp` in emitted code are the
epilogue's `add rsp` (`shrink`, `shrinkCfi`), `call` and `ret`. There is
no dynamic stack allocation yet: VLAs and `alloca` are milestone 9 and
the intake refuses them. The driver accepts `-fstack-clash-protection`
under the dated exception (decision 62:b) and records it in
`Codegen.stackClashProtection`, which nothing reads.

**What the driver refuses today** (docs/DRIVER.md, *The rule*):
`-fstack-protector*`, `-fcf-protection` (other than `=none`) and
`-mshstk`, as "arrives in a later milestone"; `-g` at every level above
0, as a setting the verified backend does not honour
(`Build.verifiedUnhonoured`); `-ffile-prefix-map=` and
`-fmacro-prefix-map=` with C input (issue #19: the frontend's
preprocessor does not apply them to `__FILE__`). It accepts
`-fno-stack-protector`, `-fcf-protection=none` and
`-fdebug-prefix-map=` (no debug paths are emitted, so it maps nothing).

**What the objects carry.** A lean-cc object has `.text`, `.data`,
`.bss`, `.note.GNU-stack`, the unit note `.note.vcc.unit`, an
`.eh_frame`, and a `.note.gnu.property` that `as` writes itself with
only the "x86 ISA used" and "x86 feature used" properties: no
`GNU_PROPERTY_X86_FEATURE_1_AND`, so no IBT or SHSTK bit. Since the
linker ANDs that property over its inputs, a link with a lean-cc object
never marks the image CET-enabled, whatever the other objects say. The
host gcc on the build machines (GCC 11.5, Red Hat build) defaults to
`-fcf-protection=full`; lean-cc's predefined macros are the frontend's,
not the host gcc's, so `__CET__` is not defined for lean-cc's units.
The linked-image check already accepts read-only notes
(`.note.gnu.property`, docs/design/LINKING.md) and `endbr64`-prefixed
PLT entries (`-z ibtplt`, `Elf.lean`).

**Kraken** decodes and executes `endbr64` (as a no-operation;
`Target/X64/Machine.lean` lists it among the instructions with no
memory access) and models `%fs` and `%gs` bases (`fsBase`, `gsBase` in
the machine state, segment-override addressing). It has no model of
CET enforcement (no IBT tracker, no shadow stack).

**lean-verified-asm (pinned `d905d0e3`), its milestone 11** (its
STATUS.md, *Milestone 11: dynamic stack, CET and the stack protector*):
- the dynamic area `Frame.dynAlloc` (every page probed;
  `dynAllocProg_spec` proved), `Frame.alloca`, `Frame.mark`/`release`;
- the stack protector: a canary slot above every slot and below the
  saves, the store from `%fs:0x28`, the check before every `ret`, the
  `__stack_chk_fail` path; proved: `canaryStore_spec`,
  `canaryCheck_contract`, and `function_correct_dyn_sp` for a protected
  dynamic frame. The static-frame composition is deferred;
- CET: `endbr64` at function entry (`FnOptions.endbr`), the landing-pad
  check under `Target.cet` (`Program.checkLandingPads`), the shadow-stack
  checker `Hardening.shstkIssues`, and the property note with IBT, and
  SHSTK exactly when every function passes; under
  `Target.stackProtector` the checker requires the canary check before
  every `ret` (`Hardening.protectorIssues`). **The hardening checkers
  have no correctness theorems** (tested only);
- `.file`/`.loc` items, the `.debug_line` writer (DWARF 3) and a single
  compilation unit with no variables (`VerifiedAsm.Elf.Dwarf`). There is
  no `DW_TAG_variable`, no type information and no location list.

The compiler does not use the asm library's frames: its frames and calls
are its own (`Backend/X64/Frame.lean`, "lane E's own, until the asm
library's"), so the library's frame theorems do not apply to its code
directly. What the compiler can use as is: the checker's `Target.cet`
and `Target.stackProtector` checks, the property note in the printer, the
`.loc` items and the line writer, and, for milestone 9's VLAs, the
dynamic-area blocks.

**Object sizes and the checking functions.** docs/C-SEMANTICS.md gives
`__builtin_object_size` and `__builtin_dynamic_object_size` their rules
(`Red.objectSize`, builtins2) and the checking functions their contract
shape (`Contract.chk`). The intake still refuses the builtin nodes
(`slice.builtin`), so no compiled program reaches them; a call of a
checking function such as `__printf_chk` is an ordinary external call.

**Reproducibility.** Compiling one unit twice in one directory gives
byte-identical objects (checked by hand on main at `33330ef68`). The same
unit compiled in two directories does not: its unit note
(`.note.vcc.unit`) records the source's path, its canonical path and the
directory, which the checked link's replay reads (docs/DRIVER.md,
*Paths in executables*: "Rewriting them in the published executable
after the check is a follow-up"). No test checks reproducibility yet.

## 3. Trusted and proved, per item

The rule throughout: a guarantee that PLAN.md says is *provable* is a
theorem about the compiled code, stated over trusted definitions that
are as small as possible and listed in docs/TRUST.md; metadata that no
execution rule reads (unwind tables, line tables) stays outside the
theorem, as CFI does (decision 63:a), trusted only in that the object
model passes over it, and tested.

- **Stack clash.** Trusted: a predicate on a function's emitted
  directives, `StackProbed`, saying that every instruction that writes
  `%rsp` is one of: a `sub rsp, k` with `k ≤ guardSize` immediately
  followed by an access at `[rsp]`; an `add rsp`; `call`; `ret`; and
  that no other instruction writes `%rsp`. With the stack premise (the
  guard at least `guardSize` wide, unmapped, below the stack: `hguard`,
  `GuardBig`), a function that is `StackProbed` never moves `%rsp` more
  than `guardSize` below an address it has already accessed, so it cannot
  step over the guard. Proved: every function `emit` produces is
  `StackProbed` (`emit_stackProbed`), and, already, `grow_fault`.
- **Stack protector.** Trusted: the environment's canary word (a hosted
  link's thread control block, at `%fs:0x28`, readable, and unchanged by
  the environment across every boundary event, including calls out);
  the meaning of a call of `__stack_chk_fail` (section 9, Q1); the
  driver's selection of protected functions is not trusted (protecting
  more functions than GCC is always allowed). Proved: the emission
  relation extended so that the canary slot holds the canary word in
  every related state; from it, the check falls through on every covered
  execution (no spurious failure), as part of `Emit.correct` and so of
  the main theorems; and `Emit.total` under `Target.stackProtector` (the
  asm checker's shape check passes on our protected code). That a failed
  check occurs only after a UB prefix is then a consequence of
  `Beh.Improves`, which allows a behaviour the source lacks only after
  the source's UB (section 9, Q2 on "stack-overwriting").
- **CET.** Trusted: two small structural predicates over an object,
  `IbtOk` (every address our code or data takes of a code label, and every
  entry of a function with external linkage or whose address is taken,
  starts with `endbr64`; our code makes no indirect `jmp`) and
  `ShstkOk` (each function's `ret` executes with `%rsp` at the slot its
  entry's return address is in, which no instruction of ours writes, and
  our code makes no other transfer that a shadow stack would check), and
  the rule that the object's `GNU_PROPERTY_X86_FEATURE_1_AND` bits are
  set exactly as the mode asks and the predicates hold. Proved: every
  object `emit` produces under the mode satisfies the predicates
  (`emit_ibtOk`, `emit_shstkOk`), and the main theorems are unchanged
  (`endbr64` is a no-operation in Kraken). Not claimed: that the
  processor enforces anything; enforcement needs every object of the link
  to carry the bit, the kernel and the C library to turn it on, and (for
  IBT) a processor that has it. A model of enforcement (an IBT tracker
  and a shadow stack in the target semantics) is section 9, Q4.
- **`_FORTIFY_SOURCE`.** Nothing new is trusted here: the builtins'
  rules and the checking functions' contracts are milestone 4's
  (builtins slice). This milestone adds the end-to-end tests and the
  driver's handling of the macro levels.
- **Line tables.** Trusted: the object model passes over `.file` and
  `.loc` items, as it does over CFI (`itemsModel`; a TRUSTED change of
  the size of #637). The line rows are unverified metadata.
- **Variable locations.** Trusted: the meaning of the DWARF subset
  claimed (an interpreter of the location expressions the validator
  accepts, over a machine state: registers, frame-base-relative memory,
  pieces, PC ranges) and what "the variable's value" is at a related
  source state (a C object's value for an object that is a block; the
  value of the variable's temporary for one that is not). Proved: the
  validator's soundness, that every entry it accepts describes, at every
  machine state in its PC range related to a source state, a location
  holding the variable's value under the simulation relation. Locations
  the validator refuses are dropped (the variable is reported optimised
  out there), never emitted unchecked.
- **Reproducibility.** Nothing trusted; tests only. The prefix maps
  change what the unit note records, which the replay reads, so the
  replay's handling of mapped paths is in the checked-link proofs' scope
  only as far as the replay already is (it is in the driver, outside the
  theorems).

## 4. Dependencies on other work

| Dependency | Needed by | State |
|---|---|---|
| milestone 9, VLAs and `alloca` | the stack-clash guarantee for dynamic allocations (S2) and the protector for functions with them | semantics in progress; the compiler slice not started |
| milestone 4, the builtins slice (object sizes through the intake) | `_FORTIFY_SOURCE` (F1) | semantics merged (builtins2); intake refuses `slice.builtin`; unowned |
| lean-c-frontend: `__fortify_function` wrappers of glibc's headers (`extern __inline … __attribute__((__always_inline__, __gnu_inline__, __artificial__))`) through the intake | F1 | to be measured in F1 |
| fn-ptr F3a/F3b (#752 and its successor) | IBT's address-taken functions (C1) beyond external entries; C1 itself does not wait | in review |
| milestone 14, line tables (no issue yet) | D1; PLAN.md gives line tables to milestone 14 and variable locations to this milestone | not started |
| milestone 8, optimisation passes and inlining | D2e (locations under optimisation, inline scopes) | in progress |
| lean-verified-asm: emitting `.debug_info`, `.debug_abbrev` and `.debug_loclists` with variables, or raw non-allocated sections with relocations against code labels | D2d | not requested yet (section 8) |
| lean-c-frontend: `-fmacro-prefix-map=` applied to `__FILE__` and `__FILE_NAME__`, and `SOURCE_DATE_EPOCH` for `__DATE__`/`__TIME__` | R3 | not requested yet (section 8; issue #19 here) |
| milestone 12, SQLite through `lean-cc` | R4 (Testing item 8) | not started |

## 5. The PRs

Each is about a day's review or less. **TRUSTED** marks a PR that
changes `VerifiedCCSpec`, docs/TRUST.md, docs/TARGET-SEMANTICS.md or
docs/C-SEMANTICS.md (title prefix TRUSTED, label `needs-human-review`
where the trusted-base rule asks for it). None changes
`VerifiedCCSpec/Correctness.lean`'s statement text.

### S: stack-clash protection

- **S1. TRUSTED: the stack-clash guarantee for compiled frames; the dated
  exception ends.** No dependency.
  - `VerifiedCCSpec/Target/X64/StackClash.lean`: `StackProbed` over a
    function's directives (section 3), with `guardSize` the stack
    premise's.
  - `VerifiedCC/Proof/Emit/StackClash.lean`: `emit_stackProbed`, every
    function of every object `emit` produces (CFI items included) is
    `StackProbed`; from `grow`, `growStep`, `growCfi`, `shrink`,
    `shrinkCfi` and the instruction sequences, none of which writes
    `%rsp` otherwise.
  - Tests: `#guard`s that `StackProbed` refuses a `sub rsp, 4097`, a
    `sub rsp, 4096` without its probe, and a `mov rsp, …`; mutants on
    each clause.
  - docs/TRUST.md (*The finite stack*) and docs/DRIVER.md: the
    exception's text becomes the guarantee; `Codegen.stackClashProtection`
    stays recorded, the code the same with and without the flag (every
    frame is probed). PLAN.md's dated note ends with it: that note is
    Kim's (decision 45), so the PR asks the coordinator to have it
    removed, and changes nothing in PLAN.md itself.
- **S2. Dynamic allocations probed.** Part of milestone 9's VLA and
  `alloca` slice, not this milestone's: its allocation sequence probes
  every page (as the asm library's `Frame.dynAlloc`), and
  `StackProbed` gains that sequence's form (TRUSTED, small). Recorded here
  so that milestone 9's plan carries it.

### P: the stack protector

- **P1. TRUSTED: the canary word and the failure call in the target
  semantics.** No dependency.
  - The loaded-image premise for a hosted link: `%fs` holds the thread
    control block's base, and the 8 bytes at `fsBase + 0x28` are mapped,
    readable, outside every region the simulation relates, and unchanged
    by the environment's steps (docs/TRUST.md, a new premise reported to
    the coordinator with its text).
  - `__stack_chk_fail`: an external function whose call is the stated
    trap (section 9, Q1; the recommendation is the existing `abort`
    event, through an environment contract, so no new event).
  - A freestanding link (`-nostdlib`, the driver's own startup) sets up
    no thread control block, so the driver refuses a protected unit in
    one (section 9, Q5).
  - Tests: target-semantics `#guard`s for a `%fs`-relative load, mutants
    on the premise.
- **P2a. The canary slot in the frame layout.** No dependency. The frame
  of a protected function gets an 8-byte slot directly below the return
  address, above every slot (`[B - 16, B - 8)`), so that a write past
  the end of any slot reaches the canary before the return address. An
  unprotected function's frame is byte-identical to today's. Proofs:
  the frame lemmas (`frameOf`, offsets, alignment) and
  `Assignment.Valid` re-proved over the new layout; the slot is
  emission's own reserved bytes in the flat layout. Not yet stored or
  checked.
- **P2b. The canary store and check, and their simulation.** Needs P1
  and P2a. The prologue copies `%fs:0x28` into the slot (through a
  caller-saved scratch register, cleared afterwards); every epilogue
  compares the slot with `%fs:0x28` before its restores and `ret`, and
  jumps on mismatch to a per-function failure block that calls
  `__stack_chk_fail` (through the PLT, or the GOT where the code model
  asks). Proofs: `Emit.correct`'s relation carries "the canary slot
  holds the canary word"; the store establishes it, no instruction of
  ours writes the slot, calls out preserve it (P1's premise), and the
  check falls through; `Emit.total` under `Target.stackProtector`.
- **P3. The driver and the tests.** Needs P2b.
  - `-fstack-protector-strong` protects every function with a slot (an
    address-taken local or an array), a superset of GCC's `-strong` set;
    `-fstack-protector-all` protects every function;
    `-fstack-protector` protects the `-strong` set (section 9, Q3);
    `-fstack-protector-explicit` stays refused; `-fno-stack-protector`
    as today. The setting goes into `Codegen`, `Compile.Opts` and the
    unit record (replay compiles with it).
  - The image check accepts the `%fs`-relative reads and the
    `__stack_chk_fail` import.
  - A `hardening` area in `tests/run.sh`: protected and unprotected
    assembly differ exactly by the canary code; a program whose array
    write overruns (UB) is stopped with glibc's "stack smashing
    detected" and the abort status, as gcc's is; a corpus run with the
    protector on gives gcc's output; the separate-link replay with mixed
    settings.

### C: control-flow protection

- **C1. TRUSTED: IBT.** No dependency (C1 covers entries; the fn-ptr
  slice's address-taken static functions get the same entry when F3
  lands, or C1 covers them if F3 is already merged).
  - `IbtOk` (section 3) in `VerifiedCCSpec/Target/X64/Cet.lean`;
    `emit_ibtOk`.
  - Emission: `endbr64` at every function entry under the mode
    (every function, so that no address-taken function is missed; the
    cost is 4 bytes each); the asm checker run with `Target.cet`, so its
    landing-pad check must pass (`Emit.total`'s premise); the printer
    writes the property note with IBT.
  - Proofs of `Emit.correct` over the extra instruction (a no-operation
    step).
  - Driver: `-fcf-protection=branch` accepted; recorded and replayed.
  - Tests: `readelf -n` shows IBT on our objects; a link of only
    IBT-marked objects (ours and gcc's built with `-fcf-protection=branch`)
    has IBT in the image's note, and `ld -z cet-report=warning` names no
    object of ours as lacking it; a
    mutant without one entry's `endbr64` is refused by the checker and
    by `IbtOk`'s `#guard`.
- **C2. TRUSTED: shadow-stack compatibility.** Needs C1.
  - `ShstkOk` and `emit_shstkOk`; the asm library's SHSTK checker must
    accept our code under the mode, or the bit is not set and the driver
    refuses the request (never a silent drop).
  - Driver: `-fcf-protection=return` and `=full` (and `-fcf-protection`
    alone, which is `full`), `-mshstk` (it enables the shadow-stack
    builtins, which the frontend does not have: accepted only when it
    changes no code, otherwise refused).
  - Tests: the note's bits for each mode; where the build host's kernel
    and glibc can run a program with the user shadow stack on
    (`GLIBC_TUNABLES=glibc.cpu.x86_shstk=on`, kernel 6.6 or later, a
    processor with CET-SS), a program built only of SHSTK-marked objects
    runs with it on; otherwise the test says it was skipped and why.

### F: `_FORTIFY_SOURCE`

- **F1. `_FORTIFY_SOURCE` end to end.** Needs milestone 4's builtins
  slice (the object-size builtins through the intake) and the frontend's
  handling of glibc's fortify wrappers. The driver does nothing special
  with the macro, which glibc's headers read (with `__OPTIMIZE__`; levels
  1, 2 and 3, the last using `__builtin_dynamic_object_size`); this PR
  adds a `fortify` part of the `hardening` area: a corpus at each level,
  compared with gcc's output on runs without overflow, and overflowing
  runs (UB) stopped with glibc's "buffer overflow detected". If the
  measurement shows a frontend gap, the PR files it there and ships the
  levels that work.

### D: debug information

- **D1a. TRUSTED: the object model passes over `.file` and `.loc`.** No
  dependency. As #637 did for CFI: `itemsModel` skips the items, which
  move no offset; tests and mutants as #637's.
- **D1b. Line tables.** Needs D1a. This is the line-table work PLAN.md
  gives to milestone 14; it is listed here because the rest of this
  section needs it, and whichever milestone starts it first owns it.
  Source positions are carried from the AST (`Expr.loc`, and the
  statements' positions, mapped to file and line through the
  preprocessed text's line markers) through `Lc`, `Cfg` and `Mx` as
  annotations no semantics reads, and emitted as `.loc` before each
  instruction sequence; `.file` entries from the line markers, with
  `-fdebug-prefix-map=` applied. The driver accepts `-g`, `-g1`…`-g3`,
  `-ggdb`, `-gdwarf-N` (the asm writer's DWARF 3 line table; `-gdwarf-4`
  and `-gdwarf-5` ask for a version the writer does not emit, so they are
  refused until it does). Tests: `gdb` sets a breakpoint by line and
  `bt` names file and line through compiled frames, with and without
  `-O`; the `unwind` area with `-g`; the Meson default-build test
  requires its `-g` build to succeed (PLAN.md, milestone 14).
- **D2a. TRUSTED: the meaning of a variable location.** Needs D1b (the
  compilation unit and subprograms the entries hang off). A small DWARF
  subset with an interpreter over the machine state: `DW_OP_reg*`,
  `DW_OP_breg7` (an `%rsp`-relative slot) and `DW_OP_call_frame_cfa`
  offsets, `DW_OP_piece` composites, and PC ranges; and what a variable
  holds at a related source state. Exact text to the coordinator.
- **D2b. Variable identity through the passes.** A debug map from each
  source variable (parameter or local) to its `Lc` slot or temporary,
  carried by `linearise`, SSA renaming, selection and the allocator to an
  `Assignment` location, with no effect on any semantics.
- **D2c. The validator and its soundness proof, at `-O0`.** Needs D2a and
  D2b. For each variable and PC range the validator checks the location
  against the relations of the passes (`Lower.Rel`, `Linearise.Rel`,
  SSA's renaming certificate, the bridge's layout, `Emit`'s relation);
  `validate_sound` is proved; refused entries are dropped.
- **D2d. Emitting the entries.** Needs D2c and the asm library's support
  for the debug sections (section 8). `DW_TAG_subprogram`,
  `DW_TAG_formal_parameter`, `DW_TAG_variable`, the base and pointer
  types the slice has, and `.debug_loclists`. Tests: at observation
  points (calls, volatile accesses, marked statements) `gdb` prints each
  available variable with its `-O0` value (Testing item 5).
- **D2e. Locations under optimisation, and inline scopes.** Needs
  milestone 8's passes (each pass carries the debug map or drops entries)
  and its inliner (`DW_TAG_inlined_subroutine`). Testing item 5's
  availability goal is reported per corpus program; "everything
  optimised out" fails it. This PR may split per pass.

### R: reproducibility

- **R1. Reproducibility tests.** No dependency. A `repro` area in
  `tests/run.sh`: the same inputs compiled twice, also in parallel, give
  byte-identical assembly, objects, unit records, archives and checked
  executables; the same in two directories with every path relative
  and the same canonical paths through a bind mount or a symbolic link
  where the host allows it, else documented as not run; and, as an
  expected difference until R2, the two-directory case with absolute
  paths, which shows exactly the unit note's paths differing. Docs: a
  *Reproducibility* section in docs/DRIVER.md saying what is identical
  and what is not.
- **R2. Prefix maps and the unit note.** Needs R1 and a ruling (section
  9, Q6). With `-fdebug-prefix-map=` (and `-ffile-prefix-map=`'s debug
  part) the note records the mapped paths, and the checked link's replay
  finds the sources through the same maps given at link time; the
  published executable's notes carry only mapped paths.
- **R3. `-ffile-prefix-map=` and `-fmacro-prefix-map=` for C input, and
  `SOURCE_DATE_EPOCH`.** Needs the frontend's support (section 8; closes
  the open part of issue #19).
- **R4. Testing item 8.** Needs milestone 12's SQLite build, D1b, R2 and
  R3: SQLite built twice, in two directories and on two hosts, with `-g`,
  `__FILE__`, date and time macros under a fixed `SOURCE_DATE_EPOCH`, and
  archives (`ar` in deterministic mode), compared byte for byte.

### Order

```
S1   P1  P2a  C1  D1a  R1        (no dependency; S1 first: it ends a dated exception)
     └─P2b─P3  └─C2    └─D1b─D2a─D2b─D2c─D2d─D2e (milestone 8)
                                   R1─R2─R3 (frontend)─R4 (milestone 12)
F1 (milestone 4's builtins slice)     S2 (milestone 9's VLA slice)
```

S1, P1, P2a, C1, D1a and R1 can run in parallel. The first PR is S1.

## 6. Driver changes, in one place

| Flag | Until | Then |
|---|---|---|
| `-fstack-clash-protection` | accepted, dated exception | S1: accepted, guarantee |
| `-fstack-protector`, `-strong`, `-all` | refused | P3 |
| `-fstack-protector-explicit` | refused | refused (no `stack_protect` attribute in the frontend) |
| `-fcf-protection=branch` | refused | C1 |
| `-fcf-protection`, `=full`, `=return`, `-mshstk` | refused | C2 |
| `-fcf-protection=check` | refused | refused (a linker-side check mode with no code-generation meaning here) |
| `-g`, `-g1`…`-g3`, `-ggdb`, `-gdwarf` | refused | D1b |
| `-gdwarf-4`, `-gdwarf-5` | refused | when the asm writer emits that version |
| `-ffile-prefix-map=`, `-fmacro-prefix-map=` (C input) | refused | R3 |
| `-D_FORTIFY_SOURCE=N` | a macro; the fortified headers' builtins are refused at intake | F1 |

Every acceptance comes with the setting carried out, recorded in the
unit record and honoured by replay, and the refusal table in
docs/DRIVER.md updated in the same PR.

## 7. Exit criteria

- The four hardening options accepted with their guarantees (S1, P3, C2,
  F1), each guarantee's theorem or checked predicate named in
  docs/TRUST.md, and no dated exception left.
- `-g` accepted at every level the driver lists, with line tables, and
  variable locations for the validator's subset at `-O0` and at the
  optimisation levels milestone 8 has delivered (D2e).
- Testing item 5: `gdb bt` and `backtrace()` under `-g`; the observation
  point check with zero wrong values across the corpus; availability
  reported.
- Testing item 8 (R4) passes; the `repro` area passes in CI.
- The mutants of every new trusted definition killed by named tests.

## 8. Cross-repository requests (not filed)

To be filed by the coordinator when the PR that needs them starts, not
before:

- **lean-verified-asm:** emission of `.debug_info`/`.debug_abbrev` with
  subprograms, variables and base types, and of `.debug_loclists`
  (DWARF 5) or `.debug_loc` (DWARF 4), from items the printer and the
  object writer both handle, with relocations against code labels; or,
  as a minimum, a raw non-allocated section with label-relative
  relocations. Needed by D2d. A DWARF 4 or 5 line table would let D1b
  accept `-gdwarf-4`/`-gdwarf-5`.
- **lean-c-frontend:** apply `-fmacro-prefix-map=` to `__FILE__` and
  `__FILE_NAME__` (and `#line` names, by GCC's rules), and read
  `SOURCE_DATE_EPOCH` for `__DATE__` and `__TIME__`. Needed by R3.

## 9. Open questions (for the coordinator, and Kim where marked)

- **Q1 (Kim): what a failed canary check is.** (a) A call of
  `__stack_chk_fail` is the existing `abort` event, through an
  environment contract that says glibc's `__stack_chk_fail` behaves as
  `abort` (it writes a message to standard error and aborts); no new
  event. (b) A new terminal target behaviour, "stack-protector trap",
  in docs/TARGET-SEMANTICS.md. (c) No call: the failure block executes
  `ud2`, a fault (GCC-incompatible message). Recommendation: (a), which
  keeps the event type and matches what a user sees.
- **Q2 (Kim): "only after a stack-overwriting UB prefix".** What the
  proof gives is "only after a UB prefix" (from `Beh.Improves`).
  Proving that the UB is a write outside an object into the frame would
  need a classification of UB that the semantics does not have.
  (a) State "only after a UB prefix" and document the informal
  reading; (b) add a UB classification so that the stronger claim is a
  theorem. Recommendation: (a).
- **Q3: plain `-fstack-protector`.** (a) Protect the `-strong` set (a
  superset of GCC's, which protects only functions with character arrays
  of at least 8 bytes or `alloca`); (b) implement GCC's selection; (c)
  refuse. Recommendation: (a).
- **Q4 (Kim): the level of the CET guarantee.** (a) Structural
  predicates (`IbtOk`, `ShstkOk`) proved of every emitted object, with
  no model of enforcement; (b) also an IBT tracker and a shadow stack
  in the target semantics, with a theorem that covered executions of
  our code never raise a control-protection fault. Recommendation: (a)
  for this milestone; (b) as a later, separate PR if wanted.
- **Q5: the protector in a freestanding link.** (a) Refuse (the
  driver's startup sets no `%fs`, so the canary read would fault);
  (b) have the driver's startup set up a minimal thread control block
  with a random canary. Recommendation: (a).
- **Q6 (Kim): paths in the unit note.** (a) The note records mapped
  paths, and the checked link must be given the same maps (a link
  without them fails as stale, with a message naming the maps); (b) the
  note keeps real paths, and the driver rewrites them in the published
  executable after the check (objects stay directory-dependent);
  (c) both: mapped paths in objects, real paths only in a side file next
  to the object. Recommendation: (a), which makes objects reproducible
  across directories, as PLAN.md's reproducibility item asks, while the
  replay still finds its inputs.
- **Q7: the form of the stack-clash guarantee.** (a) The syntactic
  `StackProbed`, proved of every emitted function, with `grow_fault`'s
  runtime statement; (b) a semantic statement over every machine run
  (no access below the guard's bottom while `%rsp` is above it).
  Recommendation: (a): it is what a reviewer can check against GCC's
  documented guarantee, and (b) follows from it with the stack premise,
  so it can be added later without changing the trusted predicate.
