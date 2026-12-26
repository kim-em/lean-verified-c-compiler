# Milestone 11: hardening and debug information (plan)

Status: **plan for milestone 11, in progress** (PLAN.md, *Milestones*
11). It was written on 2026-12-19, before any of its code, against main
at `33330ef68` and the pinned companions (`lake-manifest.json`:
lean-verified-asm `d905d0e3`, Kraken `35c1bf14`, lean-c-frontend
`92db4912`). It lists what the milestone needs, what already exists,
what will be trusted and what proved, and a sequence of PRs, each about
a day's review or less, with their prerequisites. Section 2 still
describes main as it was on 19 Dec. The PRs below say where they have
landed.

**Landed** (as of main `6708021bd`, 25 Dec):
- stack clash: S1a (#792), S1b1 (#834), and S1b2 (#854: `StackFrontierStatement`, proved as `compile_stackFrontier`), with milestone 9's 7a (#879), the dynamic-allocation gate;
- the stack protector: P2a (#866);
- line information: D1a (#886), D1b1 (#902), D1b2 (#921), D1b3a (#939, `-g`), D1b3b-i (#983, the prefix maps) and D1b3b-ii (#995, the read-back).

Nothing of C, F, D2 or R has landed. PLAN.md still states decision 62:b's dated exception, which S1b2 ended in docs/TRUST.md and docs/DRIVER.md. Removing it is a PLAN.md change, Kim's. Section 8's requests not marked filed or landed (all but the frontend's #365 and #386) are drafted, not filed.

**Rulings so far** (section 9):
- Q3 (a), Q5 (a) and Q10 (b), by the coordinator, 25 Dec;
- Q7 (a), in effect: S1b2 ended the exception with the semantic statement;
- Q11 (a), by the coordinator, 20 Dec.

Q1, Q2, Q4, Q6, Q8, Q9, Q12 and Q13 wait for Kim. The C1a, C1b and C1c text follows the Q10 ruling.

**Pending rulings.** Section 9 lists open questions (Q1 to Q13). Where
a question is ruled, the plan follows the ruling. Where it is still
pending, the plan follows the recommended option, and every place that
depends on it says so ("pending Qn"). A PR that does not depend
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
| DWARF 5 | as recorded | line programs, location lists, expressions, compilation units (D1b2, D1b3a, D1b3b, D2) |
| DWARF 4 | DWARF Debugging Information Format, Version 4 (June 10, 2010) | `.debug_loc` location lists, for `-gdwarf-4` (D2e1) |
| GCC manual | 11.5, *Instrumentation Options*, *Debugging Options*, *x86 Options*, *Common Predefined Macros*, *Object Size Checking*; and 14.2 for `__FILE_NAME__` and `__builtin_dynamic_object_size` (both added in GCC 12) | the options' meaning and the macros they define, compared with the host gcc 11.5 (and the installed gcc 14.2.1, `gcc14-14.2.1-7.amzn2023.0.3`, for those two) as black boxes |
| GNU binutils | 2.41 (`as` and `ld` manuals: `-mx86-used-note`, `-z ibt`, `-z shstk`, `-z cet-report`) | how the assembler writes the property note and how the linker merges it |
| glibc | 2.34 (the host's), the GNU C Library manual for release 2.34 (*Feature Test Macros*, its `_FORTIFY_SOURCE` entry) and the headers `features.h`, `sys/cdefs.h`, `bits/stdio2.h`, `bits/string_fortified.h` | when fortification is active and what each wrapper checks (F2a–F2c, F3) |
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
| Reproducibility | byte-identical output for identical inputs (same target, toolchain, sysroot, headers, date and time policy, paths and linker options), on the deterministic link domain: a linker mode that varies its output by design, such as `-Wl,--build-id=uuid` (which the checked shared link allows; two GNU ld 2.41 runs give different IDs), is outside it, a fixed `--build-id=0x…` or a content hash being inside; `-ffile-prefix-map` and `-fdebug-prefix-map` |
| Testing item 5 | `gdb bt` and `backtrace()` under `-g`; variable values at observation points equal to `-O0`'s; availability tracked as a coverage goal |
| Testing item 8 | SQLite built twice, in different directories and on different hosts, with debug information, `__FILE__`, date and time macros and archives, outputs compared |
| Compile time | the whole compiler, with the location validator enabled, within PLAN.md's compile-time target (at most 3× `gcc -O1` on `sqlite3.c`, equivalent stages over repeated runs), with per-pass time and peak memory reported |

PLAN.md's Driver section also lists "the hardening options above" among
the flags `lean-cc` must support, and `-g` with `-O0`…`-O2`. Testing
item 7 (zero validator rejections) applies to the location validator.

## 2. What already exists

**Call frame information (#247: PR A #637, PR B #657; follow-ups #656).**
The verified backend emits absolute-form CFI for every function within
its limits (no CFI for a frame whose CFA offset reaches `2 ^ 31`, or for
code that might reach `2 ^ 31` bytes; ledger 97), independently of the
debug settings and of the unwind-table flags. (Before D1b3a the driver
compiled C only at debug level zero, `-g1` and above stopping before
emission; since D1b3a levels 1 and 2 compile, with line rows.) The object model passes over CFI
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
only other writes of `%rsp` in the code `compileObj` emits (whose
assignment keeps values out of `%rsp`; section 3) are the epilogue's
`add rsp, k` with `0 < k ≤ 2 ^ 30` (`shrink`, `shrinkCfi`), `call` and
`ret`. `grow_fault` (`Proof/Emit/SimCallIn.lean`) proves that, on an
entry to a compiled prologue that is placed and runnable, in a
well-formed executable (`ExeGood`, which lets `step_at` discard a
zero-size directive sharing the instruction's address and identify the
instruction that executes), with the
memory in the modelled shape, `%rsp` inside the modelled stack and the
guard unmapped and at least 4096 bytes wide, a frame that does not fit
faults in the guard by a stack access (docs/TRUST.md, *The finite
stack*). There is no dynamic stack allocation yet: VLAs and `alloca` are
milestone 9. In ordinary compilation a VLA is refused before the
intake: the driver's frontend profile (`Driver.frontendProfile`, which
also defines `__STDC_NO_VLA__`, C17 6.10.8.3p1) makes the frontend refuse
it while elaborating the bound (`int f(int n) { int a[n]; return sizeof
a; }` is refused there); the intake's `slice.vla` refuses VLA nodes in an
AST a caller supplies; glibc's `alloca` macro expands to `__builtin_alloca`,
which the frontend refuses in elaboration (`unsupported.builtin`) before
the intake (whose `slice.builtin` refusal applies only when an embedder
supplies the declaration), so milestone 9's handoff includes the
frontend's registration of the builtin. The driver accepts
`-fstack-clash-protection` under the dated exception (decision 62:b) and
records it in `Codegen.stackClashProtection`, to which compilation and
replay give no effect (only the driver-plan tests read it).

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
`-fstack-protector*`, bare `-fcf-protection`, `=full`, `=branch` and
`=return`, and `-mshstk`, as "arrives in a later milestone";
`-fcf-protection=check` (and any other `-fcf-protection=` spelling but
`=none`) reaches `classifyF`'s `cf-protection=` prefix case and gets the
same milestone 11 diagnostic (`whyHardening`); code generation at an
effective debug level above 0, as a setting the verified backend did
not honour (`Build.verifiedUnhonoured`; since D1b3a, only level 3, and
at a level above 0 the positive `-g` modifiers; D1b3a also refused
`-fdebug-prefix-map=` there, which D1b3b honours): the `-g` flags themselves are
parsed, `-fsyntax-only -g1` passes, and so does `-c -gdwarf-4 -g0`,
whose effective level is 0; and, when the driver compiles or checks C
(`-fsyntax-only`, `-c`, `-S`, linking), `-ffile-prefix-map=` and
`-fmacro-prefix-map=` (issue #19: the frontend's preprocessor does not
apply them), which `-E`, `-M` and `-MM` keep through the host
preprocessor. It accepts `-fno-stack-protector` and
`-fcf-protection=none`, neither of which changes verified C emission
(no protection is ever on), and `-fdebug-prefix-map=`, which before
D1b3a changed nothing (no debug paths were emitted) and which D1b3a
accepted for C code generation only at level 0; since D1b3b, at a debug
level above 0, it maps the names C code generation writes (D1b3b,
below). For
user assembly (`.S`, `.s`) the driver forwards these flags and the debug
modifiers to GCC, where they act (`-c -g -fdebug-prefix-map=OLD=NEW
main.S` can change the emitted paths).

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

**What the objects carry.** A lean-cc object's model has the sections
its unit needs among `.text`, `.rodata`, `.data` and `.bss` (the emitter
drops empty parts; GNU `as` 2.41 still writes empty `.text`, `.data` and
`.bss` section headers, so a unit without code is told by content, not
by the headers). The ELF object also carries metadata outside the
model's sections: the unit note `.note.vcc.unit`, `.note.GNU-stack`, and
an `.eh_frame` when some function gets CFI, and, for a unit with code at
a debug level above 0 (since D1b3a), the DWARF sections GNU `as` writes from the line rows
(`.debug_line`, `.debug_info`, `.debug_abbrev`, `.debug_aranges`, their
string sections and relocations). The compiler writes no property note. On the build hosts
(binutils 2.41), `as` adds a `.note.gnu.property` with only the "x86 ISA
used" and "x86 feature used" properties (it omits the note under
`-mx86-used-note=no`, and an assembler other than the host's, as for
user assembly or an external reassembly of `-S` output, may differ; the
C path itself refuses `-B`, tests/driver/flags.sh), so the presence of
that note is a host observation, not an invariant. What the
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
`endbr64` in an ordinary function); `-fcf-protection=full` makes it
generate `endbr64` and mark the object's property bits (code generation
and marking; whether a process runs with CET enabled is a separate
run-time fact, section 3). The
linked-image check accepts read-only notes as foreign loader metadata
without reading their bits (`Target/Elf.lean`), and `endbr64`-prefixed
PLT entries (`-z ibtplt`).

**Kraken** executes `endbr64` as a no-operation and models the `%fs`
and `%gs` bases (`fsBase`, `gsBase`, segment-override addressing). It
has no model of CET enforcement (no IBT tracker, no shadow stack).

**lean-verified-asm (pinned `d905d0e3`), its milestone 11** (its
STATUS.md, *Milestone 11: dynamic stack, CET and the stack protector*):
- the dynamic area: `Frame.dynAlloc`, for a nonzero distance, first
  reads the byte just below the old `%rsp` (`cmpb $0, -1(%rsp)`; a zero
  distance moves and probes nothing), then probes after each of its
  full-page steps; its final partial decrement has no probe at its new
  `%rsp`;
  `dynAllocProg_spec` (`Frame/Dynamic.lean`) proves the probe loop for a
  reservation that fits its contract (the `Reserve d C` its
  precondition owns), so it says nothing of a reservation that crosses
  into a guard, where the final partial step can land without a probe
  (a size that would wrap takes a `ud2` path the contract excludes
  rather than proves);
  `Frame.alloca`, `Frame.mark`/`release`;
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
  that no admitted label names (`unnamedCodeAddresses`: for example a
  nonzero addend from a code label outside its jump-table entry form, a
  literal RIP-relative operand such as `lea r11, [rip + 0]`, a tracked
  numeric absolute memory operand, and a PC-relative code word whose
  addend fails the table-anchor rule, a zero-addend word away from its
  anchor included); and the property note, which declares IBT, and SHSTK as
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
(frozen units already have a logical identity, independent of
checkout paths: the tag is of the namespace, the logical path and the
manifest's digest, so a manifest differing only in its `date` gives a
different tag, as the fixture checks; the system-header
classification, `systemFiles`, is of the search roles, the recorded
identities and the file digests, and with a fixed include record does
not change with the date, which is the existing fixture's case; a
source that includes by a date-dependent operand, `#include __DATE__`
under C17 6.10.2p4 and 6.10.8.1p1, can change its include record and
so its classification). Not covered: objects of
ordinary (non-frozen) sources across roots, archives, checked
executables, and compiles under the translation-time macros. The unit tag,
which is part of the emitted labels and section anchors, is the stem
and a hash of the source's canonical path (`CUnit.tagOf` gives the base,
which `uniqueTag` suffixes to tell apart a source given twice, or a
collision, within one invocation), so one source
copied to two directories compiles to different assembly; the unit note
also records the source's path, canonical path and working directory
(the sentinel `/` for an absolute source with no relative operands
and no relative entry in `CPATH` or `C_INCLUDE_PATH`, which is how the
driver avoids a directory dependency there; a relative environment
include path records the actual working directory, `recordOf`) and
the `-I` and `-include` operands (`UnitRecord`), which the checked link's
replay reads. `SOURCE_DATE_EPOCH` is read by the frontend's
preprocessor at the compile; the unit record keeps the expansions of
`__DATE__` and `__TIME__` when the unit may have used them (since
`vcc-unit-10`), and the replay expands the two macros with those. When
the record keeps neither, the replay's preprocessor reads
`SOURCE_DATE_EPOCH`, or the clock, as the compile did (the
initialization still looks the time up either way; docs/DRIVER.md, the
stale-record entry). `__TIMESTAMP__`
is the modification time, in local time, of the file that contains the
expansion (`timestampOf`; an included header's own time when the header
expands it). Ordinary compilation does not record that value: the
driver builds the preprocessor's host with no recorder (`ioHost` with
`record := none`), the unit record keeps the assembly's hash and the
replay inputs (`recordOf`), and the replay recomputes the expansion and
checks the regenerated assembly's hash. So a header whose mtime changed
after compilation makes the record stale, rather than replaying the
saved time, exactly when the formatted timestamp changes (it has
second resolution, `modified.sec`, so a change within the same second
does not) and the changed expansion reaches the printed assembly (an
expansion that is discarded leaves the record valid). A frozen package's
preprocessed AST instead carries the date, time and timestamp the
pinned manifest supplies (`Pinned.Manifest`, which may give a timestamp
unrelated to any mtime) for its file-backed package inputs (the
bundled frontend headers and an inline primary source get the unknown
timestamp), and compiling it elsewhere does not recompute the values
already expanded in the AST.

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
its `ObjSection`s), as the main theorems are, and ends there: no
printer or assembler premise appears in its statement. `Object.Models`
relates the model to the structured assembly, and the existing trust
assumption on the companion's printer and the host `as` (docs/TRUST.md)
relates that assembly to the bytes, outside the theorem; the
linked-image check separately checks the bytes of the links it covers.
A read-back of the assembled object, where one is listed, checks the
metadata that assumption does not cover.

- **Stack clash** (Q7 settled (a) by S1b2). Two layers:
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
    `%rsp`, no index, displacement 0, no segment), its only data-memory
    access is that read, so once fetched it cannot fault elsewhere first.
    A direct or register `call` makes no data-memory access before its push at `%rsp - 8`, so the push is the
    access that reaches the guard; a `call` through memory could fault on
    its operand first and is excluded. Proved: every code
    section `emit` produces from an assignment that keeps values out of
    `%rsp` is `StackProbed` (with a used value homed in `%rsp`,
    `emit` can succeed and emit a `mov rsp, …`), and so every code section
    `compileObj` produces, whose assignment is `place`'s. Its domain is
    today's static frames: from milestone 9's admission PR (7b, not yet
    landed; 7a has) until S2b, a successful dynamic emission restores
    `%rsp` from `%rbp` (`mov %rbp, %rsp`) or a saved mark, outside
    `StackProbed`, so these results, and the guarantee below, carry the
    no-dynamic-allocation premise (`¬ hasDynAlloc`) and their `emit`
    forms a no-dynamic-frame premise on the `Mx.Unit` (section 5, S2a).
  - *The guarantee, trusted:* `StackFrontier`, over the target semantics,
    for a placed and runnable image with the stack premises
    (`Open.Boundary.guard` and the modelled stack `[stackLo, top)`, with
    the loader's exclusive bound `top ≤ 2 ^ 47`, `X64.Canonical`). The
    guard's width (`Open.Boundary.guard`) is not enough, and
    `X64.Loaded.guard` speaks of the initial state: the statement
    requires the guard unmapped in the *current* state, either as a
    premise on it or by reachability from a loaded state with the
    mapping invariant derived. The landed state-local form
    (`Main.StackFrontierStatement`, `VerifiedCCSpec/Hardening.lean`,
    which lists its premises: the section's placement, `Open.CodeAt`,
    the guard width and the current-state premises) has no separate
    `ExeGood` premise.
    `ExeGood` is a premise of the prologue-fault result `grow_fault`
    (besides `PlacedAt`, `ORunnable` and the memory in the modelled
    shape, `MemShape`, which can hold of the placed fragment while a
    zero-size non-inert directive outside it shares its first
    instruction's address). For a state at an instruction of our code
    with `stackLo ≤ %rsp ≤ top` and the guard unmapped: if the step succeeds, either the new
    `%rsp` is at least `stackLo`, or it is in the guard
    (`[guardLo, stackLo)`) and the next instruction is ours and its
    step from the new state is a fault at an address in the guard; a
    step that faults is terminal and no `%rsp` is claimed for it. This
    state-local form is for the static forms and for S2b's protected
    dynamic sequences, whose dynamic reservations and releases are page
    steps; their other `%rsp` writes are the static prologue's and
    epilogue's forms (a partial step included), `push`/`pop %rbp`, calls
    and `ret` (section 5, S2b). The anchor's `push %rbp` and `pop %rbp`
    satisfy neither of today's `RspSafe` and `GrowStep` classes, so S2b
    extends `StackProbed`'s classifier, its agreement proof and its
    frontier proof to them. A default dynamic frame's restore reloads `%rsp` from a
    saved mark, which a state with `%rsp` in the stack and the guard
    unmapped can hold below the guard, so the state-local form does not
    cover it, and a unit using it under `-fstack-clash-protection` is
    refused (S2b). (With
    `%rsp ≤ top ≤ 2 ^ 47`, an `add` of a nonnegative 64-bit immediate
    cannot wrap, at equality too.) The whole-execution form: on every
    execution from the valid entry and stack premises, for every step at an instruction of a covered section (a unit compiled with the flag or without a dynamic allocation) from a state whose `%rsp` is below `2 ^ 62`, compiled code never moves `%rsp` below the
    guard without faulting in it, with no source premise, for a step whose incoming `%rsp` is
    at least `stackLo` (the state-local form's premise: a covered step that starts in the guard,
    reached from an uncovered section, can end below it while still satisfying S2b's clauses); an unprotected
    dynamic unit's saved-mark restore is outside that scope (section 5,
    S2b). S1b2 (#854) proves the state-local form (`StackFrontierStatement`,
    with CodeAt and the unmapped guard as premises). The whole-execution
    form, with those derived from LinkedFrom/LinkLoaded, is deferred to
    S2b's reachability work. Proved: `StackProbed` code satisfies `StackFrontier` (with a
    proof that the register classifier `StackProbed` uses agrees with
    Kraken's semantics), hence so does every code section `compileObj`
    produces, and every one `emit` produces under the placement premise. It makes no claim
    about accesses below the guard that do not move `%rsp`: the source
    simulation establishes that covered accesses are valid (an access
    through an invalid pointer is undefined, C17 6.5.3.2p4).
- **Stack protector** (pending Q1, Q2; Q5 ruled (a)). Trusted:
  - the protection mode in `Compile.Opts` and its projection to the
    loaded image (which units of a link are protected);
  - a mode-conditioned premise of the loaded image and the environment:
    in a link with a protected unit, `%fs` holds a base whose 8 bytes at
    `+0x28` are mapped, readable and outside every region the simulation
    relates, and the span is reserved in the premises every environment
    operation goes through: the common memory-operation premise
    (`EnvMem`, which `envStep`, the returns of calls out, callbacks into
    compiled code (`Open.Step.callIn`, whose foreign callee can deliver
    listed memory operations while the caller is suspended) and
    termination use, and which is an unlisted change (`Scribble`), the listed
    operations (`Ops`) and a second `Scribble`; the reservation covers
    all three), the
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
    the call-entry headroom the compiled code is proved to give. Two
    interfaces see the helper, and P1 states both. Totality
    (`TotalStatement`, through `ForeignFor`) quantifies over links whose
    foreign components define `foreignSyms`, the source's external symbol references
    (`Correctness.lean`), which include `__stack_chk_fail` only when the
    source itself keeps a reference to it as an undefined external
    symbol (`C.usedSyms`: a call, a read, an assignment destination or
    an address in a static initializer; `extern int __stack_chk_fail;`
    with only a store to it counts, a wrong-kind provider
    requirement; the name is reserved, C17 7.1.3p1, but today's
    admission predicate accepts it); so P1
    must add it, for a protected unit, to the definitions a foreign
    component owes when it is absent, and reconcile its arity, ABI and
    provider requirements with a source import of it when present. The
    name is not refusable inside `compileObj` alone: `TotalStatement`
    quantifies over every `Opts` for an accepted AST, `Accepted` takes
    no `Opts`, and `Frontend.Names` admits `__stack_chk_fail` today, so
    a unit declaring it with another type (`extern int
    __stack_chk_fail(int);`) or defining it with the expected type (a
    definition the link can select over the library's) is accepted.
    P1 therefore either states mode-conditioned admission and
    winning-provider premises explicitly (no conflicting source
    declaration or definition of the name; the prevailing definition
    is the supported library's) and re-establishes both totality
    formulations under them, or reserves the name in the trusted
    admission predicate and reproves totality on that smaller domain
    (Q1). Refinement (`RefinesAt`) instead goes through `LinkedFrom`
    and three separate facts, none of which a protected
    `int f(void) { return 0; }` gives for the helper: the loader's
    placement reads the interface's external function names
    (`Open.Iface.extNames`, names only, no signatures); the driver's
    image check takes foreign prototypes, for its arity check, from the
    source (`protosOfTagged`); and `Abi.AbiMatch` relates a machine
    call to a source `extCall` event, which the helper's call does not
    have. So, under a failure mechanism that calls the helper (Q1's (a)
    or (b)), P1 adds the helper's name to the interface the loader's
    placement reads (`ifaceOf`, and the checked link's unit interface in
    Driver/CUnit.lean), its prototype (`void __stack_chk_fail(void)`, no
    arguments, not returning) to the image check's foreign prototypes,
    and, for the failure-edge theorem, a contract premise of its own
    that states the call's ABI (no arguments; the machine state at the
    call) and its provider contract directly on the target side, since
    there is no source event for `AbiMatch` to relate it to. Either route
    changes the text of `VerifiedCCSpec/Correctness.lean` (or a
    definition it names) and so waits for Kim (Q1's option (c), a `ud2`
    failure block that the existing trap rule covers, references no
    helper, so it needs neither the `foreignSyms` change nor the
    interface entry).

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
  finite stack's ordinary outcome; `.fault`, not `.failHw`, needs the
  guard outside the image's read-only ranges, `Loaded.readOnly`, which
  a loaded image supplies and the arrival statement takes as a
  premise). Outcome: the call's only
  permitted responses are those Q1 fixes, and the process ends that way
  under the environment's progress premise (the environment answers the
  call; an environment that idles forever after it, `Open.Step.envIdle`,
  is a non-terminating execution outside this part). And the target
  takes that branch, in a run from related initial states, only after a
  matched prefix: the target's events and the source's differ in type
  (a target `callIn` carries machine data and a stack bound, a C one ABI
  arguments, and target memory events correspond to zero or several C
  events), so the relation is the one `HasPrefixBy` uses for whole
  behaviours: some prefix of the target's trace ending no later than the
  failure edge `Chop`s, under the ABI relation, to a trace `ts'` that a
  bad trace of the source (one ending at UB or `envBad`) is a prefix of
  (`tsBad <+: ts'`, as in `HasPrefixBy`), so the source's failure is
  witnessed no later than the edge (a target memory event may chop to
  `[a, forbidden]` with the source bad after `[a]`; the prefix through
  that event witnesses it, since `[a]` is a prefix of its chop). `Beh.Improves` alone
  does not give this (after a matched prefix ending in the source's
  `envBad`, it permits any target suffix, and it does not identify the
  failure edge or which check failed), so the theorem is about the
  specific failure edge. That the UB is a *stack-overwriting*
  one is Q2.
- **CET** (pending Q4; Q10 ruled (b)). Trusted:
  - `IbtOk`, over an object's model: every *defined code target*, namely
    the entry of every function the unit defines (an alias label of an
    entry, `aliasCode`, is at the same address and shares its
    `endbr64`), and every other destination in our code that a tracked
    transfer of ours can reach, starts with `endbr64`. Under Q10's
    ruling every register-indirect jump emission makes within a
    function is `notrack jmp r11` (`notrack jmp rdx` in an `aloop`'s
    `cmpxchg` loop), untracked when the run time enables `notrack`
    (Q10 (b)). That covers the
    prologue's jump to the entry block, the unconditional and
    conditional block jumps, a trampoline's exit, the protector's
    failure branch and the `cmpxchg` loop's back edge and exit. `IbtOk` requires each of them to carry `notrack`
    and asks no `endbr64` of their targets. Indirect calls (`call r10`)
    stay tracked. Their destinations are function entries, ours (padded
    here) or foreign ones (the linked and environment obligations
    below). Direct calls and jumps are not tracked and carry no prefix.
    The predicate quantifies over the emitted transfers, not over a
    list of label kinds. Data labels are
    not code targets and need none (`int x; int *p = &x;` is an address
    constant, C17 6.6p9, of a data object). `IbtOk` is object-local.
    The linked obligation is over the resolved destination of each
    reference, not over the input definition: the resolved address
    starts with `endbr64`, whether it is a function the unit does not
    define, a prevailing foreign definition of a name the unit defines
    weakly (the GNU weak-definition resolution docs/C-SEMANTICS.md
    already models for direct calls), or a canonical PLT entry or other
    linker-generated stub an indirect call may land at (`-z ibtplt`).
    That obligation is the linked program's, not only the defining
    object's, and a linked claim is made only with that evidence (the
    linked fixtures, hand-built objects in C1c and end-to-end C through
    function pointers in C2b after F3a/F3b, include the weak case with
    both competing definitions foreign and our unit referring to the
    resolved symbol:
    the intake refuses a `weak` attribute on a definition of ours, and
    `C.Linked.WF.noFunAttrs` excludes it). A tracked destination can
    also come from the environment at run time (a function pointer a
    foreign caller passes, which our code calls through `call r10`):
    that it starts with `endbr64` is a stated premise on
    environment-supplied pointers, the foreign code's obligation, and
    the indirect-call fixture exercises that route;
  - `ShstkOk`, over covered entries and activations: a legal entry is a
    call by our code of one of our functions, or a call in (`callIn`) at
    the entry of one of our functions (an entry elsewhere is outside the
    guarantee); the activation's slot is the 8 bytes at `%rsp` at the
    activation's entry (for a call by our code, the bytes its push
    wrote; for a `callIn`, the slot the environment supplies, which
    `Open.Step.callIn` checks holds an admissible return address),
    owned by the activation from its entry until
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

  Proved: every object `emit` produces under the mode satisfies
  `IbtOk`, over its model; `ShstkOk` is proved under the premises its
  proof needs (an assignment that keeps values out of `%rsp`, as for
  `StackProbed`: with a used value homed in `%rsp`, `emit` can succeed
  and move `%rsp` off the slot; a placed, runnable image; related
  states), with the corollary for `compileObj`, which discharges the
  compiler-side ones (`place`). The main theorems' simulation is
  unchanged (`endbr64` is a no-operation in Kraken). Admission can
  change: if C1a is the PR that installs the binding code-size bound and
  that bound refuses a unit the intake admits today, C1a narrows the
  trusted intake and re-establishes `Main.total_intake` on the smaller
  domain (section 3's admission rule). The bits are read back from
  the assembled object's note, not only from the program, so a printer
  or assembler that writes other bits is caught. Not claimed: that
  anything is enforced at run time. Three separate things: the linker's
  merge rule (an output bit is set when every relocatable input has it,
  archive members and startup objects included, or under
  `ld -z ibt`/`-z shstk`); the loader's enablement policy (on Linux, user
  shadow stacks are enabled by the C library or by the program with
  `arch_prctl(ARCH_SHSTK_ENABLE)`; the kernel does not act on the ELF
  bit itself); and the thread's observed shadow-stack status
  (`ARCH_SHSTK_STATUS`, SHSTK and WRSS only; there is no user IBT
  status). A
  marked binary can run unenforced, and an unmarked one can enable the
  feature.
- **`_FORTIFY_SOURCE`** (pending Q8, Q9, Q12, Q13; a sketch, section 5).
  The design facts so far:
  - today's `Red.objectSize` answers "unknown" for modes 0 and 1, so
    the byte-capacity comparisons pass, except where the unknown-size
    sentinel is converted into an element bound (F2a's inventory lists
    each such wrapper or checker: the wide wrappers below, which divide
    by `sizeof(wchar_t)` on the checked arm; `__poll_chk` and
    `__ppoll_chk`, which receive the byte sentinel from `bits/poll2.h`
    and divide it by eight in the library, comparing the full 64-bit
    `nfds_t`, so a count above that bound aborts where the unchecked
    call would not: POSIX XSH `poll()` specifies `EINVAL` for a count
    above `{OPEN_MAX}`, while the observed Linux x86-64 syscalls use the
    count's low 32 bits (with a valid `pollfd`, a zero timeout and a
    count of `1UL << 61`, both unchecked calls return 0 and both checked
    calls abort; with the low 32 bits `0xffffffff`, the unchecked calls
    give `EINVAL`), so these are on Q12's list under their extension
    contracts if the wrappers are admitted, or their count is restricted
    in the admitted extension domain; and `fgetws`, `fgetws_unlocked`,
    `fgets` and `fgets_unlocked`, whose checked entry points the divided
    sentinel's capacity comparison never fails for an `int` count, but
    whose checked route changes a defined result (with a nonempty
    stream and `n == 1`, `fgetws` returns the destination and stores a
    null, while `__fgetws_chk` returns `NULL` and leaves it unchanged,
    C17 7.29.3.2p2–3 and 7.21.7.2p2–3), so F2a and Q12 account for
    changed returns and writes as well as aborts), and a requested
    bound above the derived one aborts: at level 2 `swprintf` and `vswprintf`
    (C17 7.29.2.3, 7.29.2.7), and `mbsrtowcs`, `mbstowcs` and POSIX's
    `mbsnrtowcs`, whose checked arm the pinned frontend's
    `__builtin_constant_p` elaboration (below) selects at level 1 as
    well as 2 (a request above the derived bound with an empty source
    and room for the terminator aborts, though C17 7.29.6.4.1p2 and
    7.22.8.1p2 define the call for `mbsrtowcs` and `mbstowcs`; the same
    call of `mbsnrtowcs` is defined by POSIX (XSH `mbsnrtowcs`), not C17, so it is an
    inventory entry under its POSIX contract, approved by the same Q12
    rule as an extension the profile admits); these are the cases that
    matter for defined source behaviour, not the whole list: the
    `__glibc_fortify_n` wide-memory and bounded-copy wrappers (`wmemcpy`,
    `wmemmove`, `wmempcpy`, `wmemset`, `wcsncpy`, `wcpncpy`) divide the
    sentinel too, but a count above the derived bound is already outside
    their defined behaviour (C17 7.29.4.2.2p2–3 for `wcsncpy`,
    7.29.4.2.3p2 for `wmemcpy`, 7.29.4.2.4p2 for `wmemmove`,
    7.29.4.6.2p2 for `wmemset`; the extension contracts for POSIX
    `wcpncpy` and GNU `wmempcpy`), so they stay in F2a's inventory and
    off Q12's list, which keeps the otherwise-defined calls above if
    those wrappers are admitted; the level-2 format checks (`%n` in
    a writable format) do not depend on it, and an arithmetic guard
    that does not use the size (`__fread_chk`'s overflow check of
    `size * nmemb`) applies only where the wrapper reaches the checked
    entry point. Under GCC 11.5 at `-O2 -D_FORTIFY_SOURCE=2`, where
    the wrapper's unchecked branch needs `__builtin_constant_p(sz)` and
    `sz == (size_t)-1`, an unknown size routes `fread`'s wrapper to
    plain `fread` (it calls `fread` for an unbounded pointer parameter,
    and `__fread_chk` for a known local buffer with a run-time count;
    with a constant count that fits, `fread`). That observation is
    GCC's: the pinned frontend resolves `__builtin_constant_p` at
    elaboration and gives 0 for the wrapper's automatic `sz`
    (LeanCFrontend/Elab/Body.lean), so with that elaboration unchanged
    the unchecked branch is never taken, and a run-time unknown size
    reaches `__fread_chk`, keeping its `size * nmemb` guard. A
    known-size rule is a TRUSTED change of the C semantics;
  - the existing `Contract.chk` overapproximates the checking
    functions (a late abort after work, `ChkLate`, even on a call C17
    defines), so it is not the contract of an ISO C call; exact
    contracts are TRUSTED, and their provider (the pinned glibc's
    `libc.so.6`) is a premise of each verdict that uses them;
  - glibc's checks abort some calls C17 defines (`snprintf(buf, 8, "")`
    into a four-byte `buf`, C17 7.21.6.5p2; `fread` with a request
    larger than the known size from a stream holding less,
    7.21.8.1p2–3; `%n` through a format glibc judges writable, at level
    2, 7.21.6.1p8): each is less defined than C17, so decision 72
    applies (Q12), and none is admitted under the new exact contracts
    before the ruling. Today's forced route is separate: with
    `-D__OPTIMIZE__=1 -D_FORTIFY_SOURCE=2`, a `printf` call can expand to
    `__printf_chk`, an ordinary external call with no object-size node
    (section 6), so a writable `%n` format could reach glibc's abort
    (with the host's glibc 2.34 the intake refuses the fortified
    `<stdio.h>`'s inline wrappers first: `vprintf`'s `va_list`,
    `fgets`'s `__asm__`-label alias); the driver refuses that pair of
    `-D`s with C input
    (`Frontend.fortifyArg?`, 21 December 2026), and F2c's gate (a
    `__*_chk` call without an installed exact contract refused) is
    what lifts that refusal;
  - the `%n` verdict depends on glibc's own classification of the
    format's mapping (it asks the loader, `_dl_readonly_area`, and may
    fall back to `/proc/self/maps`), not on `Image.perms`, so the
    admitted domain is restricted: a `%n` through a string-literal
    format in our `.rodata` is admitted under the run-time premise that
    glibc classifies it read-only; any other format containing `%n` at
    level 2 (a named `static const` array, which may also be read-only,
    or a writable one) is, pending Q12, refused at admission unless the
    design note gives it a contract carrying glibc's classification as a
    stated premise; whatever Q12 rules, no format glibc accepts gets a
    contract that allows the writable-format check's abort (the other
    checks keep their own aborts, in glibc's order: `__snprintf_chk`'s
    bound against the object size aborts `snprintf(buf, 8, "%n", &n)`
    into `char buf[4]` before the format is read, C17 7.21.6.5p2,
    7.21.6.1p8). A `%n` glibc does abort on (a
    writable format with a valid `%n` destination, defined by C17
    7.21.6.1p8, which has no read-only-format requirement) is a case on
    Q12's list: refused under Q12's other options, or admitted under
    Q12(a) as an explicit exception whose contract states glibc's exact
    abort;
  - linked totality and refinement cover only programs with
    `C.Linked.WF`, whose `noInlineOnly` excludes live inline-only
    bodies (single-unit totality, `TotalStatement`'s first conjunct, has
    no `WF` premise, so F2c still owes it for every AST it newly
    admits), and the inline
    resolution model asks a used inline-only body's external definition
    to be in the C units, which a glibc wrapper's (`fread`'s) is not.
    The wrapper is inline-only by GNU inline semantics (`extern inline`
    with `__gnu_inline__`), not by C17's rule alone, under which
    6.7.4p7 and 6.9p5 let the external definition come from another
    translation unit; requiring it among the modelled C units is this
    repository's restriction. Admitting the wrappers therefore needs a trusted
    source-side change first (F2c's first slice), which waits for Kim
    if it changes `Correctness.lean`'s text.
- **Line tables.** Trusted: the object model passes over `.loc` items, as
  it does over CFI (`itemsModel`; the file table `Program.files` is a
  field of the program, not an item, and is not in the model). The line
  rows are unverified metadata.
- **Variable locations** (Q11 ruled (a), section 9). Trusted (D2a): the meaning of
  the DWARF subset claimed, an interpreter over a machine state of the
  location forms the validator accepts (a register, `DW_OP_reg*`; an
  `%rsp`-relative slot, `DW_OP_breg7`; `DW_OP_piece` composites over
  half-open PC ranges), for the *active* frame only (a suspended
  caller's frame is reached through the unverified CFI rows), and what
  a variable holds at a related source state. The specification states
  what licenses an available value. A location is claimed only for an
  object in its lifetime. It claims each of the object's bytes that is
  determinate at the related source state, under docs/C-SEMANTICS.md's
  indeterminate-value rules (C17 6.2.4p6 and 6.7.9p10). So an
  uninitialised automatic object's slot claims nothing about its bytes
  while they stay indeterminate, whatever they hold. A character read
  (`LoadChar.pick`), or a `memcpy` into the object, can make bytes
  determinate without an assignment. The related source state is one
  execution that the composed simulation pairs with the run, the same
  one for every variable at a stop. These two readings were confirmed
  by the coordinator, O4 in docs/design/DEBUG-LOCATIONS.md. Outside the
  lifetime, the entry says the variable is unavailable and gives no
  location. Proved, in the PRs
  sketched in section 5 (D2b1 onwards): a validator's soundness at every
  instruction boundary of every accepted range, for every reachable
  machine state there; the emitted bytes bound to the validated entries
  by read-backs of the object's and the linked program's DWARF.
- **Reproducibility.** R1 is tests. The mapped-path PRs (R2a, R2b, R3,
  sketched in section 5) change the inputs the driver's replay
  reconstructs for the linked-image check and the identity the AST
  record's check re-derives, parts of the driver docs/TRUST.md
  describes, so they are TRUSTED in that sense.

## 4. Dependencies on other work

| Dependency | Needed by | State |
|---|---|---|
| milestone 9, VLAs and `alloca`: their C semantics, the IR and the backend's allocation forms (`Mx`'s VLA and `alloca` allocations; S2a works on hand-built `Mx` and does not wait for the lowering, PRs 2, 3 and 7c-2) | S2a (which is part of milestone 9's compiler slice for them: its allocation sequence); S2b, through S2a and milestone 9's VLA admission (7b), whose driver refusal under `-fstack-clash-protection` (7a's gate) it lifts, adding the linked-execution guarantee of §5 S2b; 7b's intake refusals (`slice.vla-volatile` and the rest) stay, and the section-wide premises are relaxed from `¬ hasDynAlloc` to "protected, or no dynamic allocation"; P3, through 7a's AST predicate; P4 (the protector for functions with dynamic allocations, after P3 and milestone 9's VLA admission, 7b in docs/design/VLA.md, covering every dynamic form the back end has, the `alloca` ones included) | C semantics merged (#157: the VLA and `alloca` rules of docs/C-SEMANTICS.md and their tests); IR, lowering and the compiler slice designed in docs/design/VLA.md (its PR sequence, section 10): the IR and lowering not started; 7a (the setting, its replay and the gate, vacuous for every compiled body, #880's `sharedFunctions` case aside) landed (#879) |
| milestone 4, by-value structure and union returns through the intake (the ABI slice; `Slice.checkFunType` refuses them today) | P3's end-to-end aggregate-return fixture | not started |
| milestone 4, the builtins slice (object sizes through the intake) | F1 discharges its object-size part itself | semantics merged (builtins2); intake refuses `slice.builtin`; no owner |
| glibc's fortify wrappers through the intake and lowering (`extern __inline … __attribute__((__always_inline__, __gnu_inline__, __artificial__))`, macro forms, redirected aliases, `__builtin_constant_p` paths; F2a's inventory) | F2 | the frontend elaborates them; the C semantics and the intake limit them |
| milestone 14's line-table deliverable (no issue yet): owned by milestone 14, implemented here by D1b1–D1b4 on its behalf, its Meson `-g` exit attached to D1b3a | D2, which needs D1b3's lines and compilation unit | in progress: D1b1 (positions through the passes, #902) and D1b2 (the rows and the file table, #921) implemented; D1b3a (`-g` in the driver, records and replay) implemented; D1b3b-i (prefix maps, the compilation directory) implemented; D1b3b-ii (the read-back, `Driver.DebugRead`; compressed sections refused, #990) implemented; D1b4 (statement positions) not started |
| milestone 8, optimisation passes and inlining | D2g, D2h | in progress |
| lean-verified-asm: CET bits chosen independently (IBT only, SHSTK only, both), for units with and without code (section 8) | C1c | not requested |
| lean-verified-asm: SHSTK acceptance of the backend's branch, conditional-branch and register-call shapes and of its references to non-entry code labels (section 8) | C2a (needed whichever branch shape it uses) | not requested |
| lean-verified-asm: debug-section emission on the printed path (section 8) | D2e1 | not requested |
| lean-c-frontend: `-fmacro-prefix-map=` applied to `__FILE__` (with `#line` names), `__FILE_NAME__` and `__BASE_FILE__`, each from R3's input spelling | R3 | not requested |
| lean-c-frontend: statement positions for statements without an expression | D1b4 | not requested |
| lean-c-frontend: each declaration's physical origin path (section 8) | R2b | not requested |
| function-pointer F3a/F3b (#752 and its successor: calls through function pointers) | C2b's indirect-call fixtures (the `call r10` path) and the end-to-end foreign tracked-destination fixtures (C1c tests those on hand-built objects) | landed: F3a (#752) through Batch 8 (#1209), then F3b-i (#782), F3b-ii (#1232), F3c (#1326), F3d (#1379) and F3e (#1356) |
| milestone 12's SQLite build through `lean-cc` | R4; the debug compile-time criterion of section 7 | not started |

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

S, P, C1a, C1b, C2a, C2b and D1a–D2a are stated in full. C1c, F, R1,
D2b1 onwards and R2a onwards are **sketches**: each gives its goal, trust status,
dependencies and open questions, and the design facts the reviews of
this plan have found, and is marked *design pending: fixed in its own
design note before its first PR*.

### S: stack-clash protection

- **S1a. The criterion and its proof for emitted code.** Landed (#792,
  `5fef22da`); listed as the satisfied dependency of S1b1 and P2b2. No
  dependency; not TRUSTED. `StackProbed` (section 3, with its exact forms and
  widths) and its register classifier (every constructor of Kraken's
  `Operation` and `AvxOperation` listed), in `VerifiedCC`;
  `emit_stackProbed`: every code section of every object `emit`
  produces, under any assignment that keeps values out of `%rsp` (as
  `place`'s allocatable registers do), is `StackProbed`; then the same
  for `compileObj`. Tests: named negative cases (a `sub rsp, 4097`, a
  step without its probe or with a label before it, a probe at
  `[rsp + 8]`, a load from `[rsp]` or a `lock`ed `cmp` in the probe's
  place, a `pop`, a negative `add rsp`, a `mov`, `lea` or `push` writing
  `%rsp`, a `call` through memory, a `notrack` call), one-field
  witnesses for each accepted form and the classifier's footprints, and
  the exact steps of the emitter's `grow` and `shrink` across several
  guard pages.
- **S1b1. The classifier against Kraken.** Landed (#834, `92c88697`).
  Needs S1a; not TRUSTED. An
  instruction whose classifier omits `%rsp` leaves it unchanged; the
  `sub`, `add`, direct and register `call` and `ret` forms move it as
  stated; the probe's only access is its read at `%rsp`; tested on
  hand-built instruction witnesses.
- **S1b2. TRUSTED: the guarantee; the dated exception ends.** Landed
  (#854). Needs S1b1.
  `StackFrontier` (section 3, with its domain, the current state's
  guard unmapped included) in `VerifiedCCSpec`, with
  its statement about the compiler; adjacency in the model's directives
  bound to adjacency of the placed instructions (`ObjSection.Models`,
  with the placement and runnable hypotheses, `PlacedAt` and
  `ORunnable`, and `ExeGood`, as in `grow_fault`, to identify the
  instruction fetched after the step; these, the code-at premise and
  the unmapped guard are premises of the state-local form, and their
  derivation from `LinkedFrom`/`LinkLoaded` belongs to the
  whole-execution form, which S2b's reachability work proves, section 3);
  the proof for `compileObj`. Tests: a state at the top of the address
  space outside the domain; a successful in-domain step from
  `%rsp = top = 2 ^ 47` by a nonnegative `add` (the bound's equality); a `call` from `%rsp = stackLo` faulting on
  its push; a fitting frame ending exactly at `stackLo`. docs/TRUST.md
  (*The finite stack*) and docs/DRIVER.md: the exception's text becomes
  the guarantee, with its domain (the static frames of today's slice).
  The PLAN.md note is Kim's: the coordinator removes it through a PLAN
  PR when S1b2 merges. The flag stays recorded and changes no code
  (every frame is probed).
- **S2a. Dynamic allocations, the code.** (S1a's raw lemmas stay true:
  6a keeps the static raw builders they state, or adds their
  no-dynamic premise when a raw builder first emits a dynamic sequence;
  VLA.md section 7.) Part of milestone 9's VLA and
  `alloca` compiler slice (its allocation sequence), after their C
  semantics, the IR and the backend's allocation forms (VLA.md PRs 1,
  4a, 4b and 5; not the lowering, since S2a works on hand-built `Mx`);
  not TRUSTED. Its allocation sequence probes every page,
  and the slice proves the dynamic outcome itself (size and alignment
  arithmetic, exact-page boundaries, a request the source semantics
  allocates (`Step.vlaAllocV` and the `alloca` rule, whose fresh block
  must fit, `Block.Fits`; a hand-built request such as `UINT64_MAX`
  does not) whose reservation does not fit the machine stack reaching
  the witnessed guard fault, including one larger than `%rsp` itself,
  on which the companion's `dynHead` borrows and traps at `ud2` before
  any probe: S2a's sequence must reach the guard fault there too, or S2a
  revises the domain and justifies it, and its boundary tests include
  the case, and restoration on the scope exits
  it supports, under both lifetime rules: a VLA's storage ends when
  execution leaves its declaration's scope, C17 6.2.4p7, while `alloca`
  storage lives until the function returns, including storage
  allocated after a VLA's declaration (docs/C-SEMANTICS.md's model
  choice), so restoring a VLA's saved stack mark must not release a
  live `alloca` allocation; `alloca_survives_break` and the mixed
  VLA/`alloca` case, `alloca_after_vla_exit`, are the source
  semantics' witnesses), which the companion's fitting-reservation theorem does
  not give. The intake refuses the mixed case (`slice.vla-alloca`,
  docs/design/VLA.md section 3.2: no `alloca` the AST keeps runs while a
  VLA of the same activation is live; one in `__builtin_expect`'s hint
  is kept, in a statement expression the slice refuses, #358's route). S2a's emission theorem covers hand-built
  `Mx` too, so the rule that a VLA's release frees no `alloca` block
  comes from `Mx`'s own semantics, in which a release crossing a live
  `alloca` entry is undefined (VLA.md section 4.5); the compiler's
  checker `Cfg.DynOk` (VLA.md section 4.3), which states the refusal on
  the IR, is what lets selection prove the stronger fact that each
  compiled release names exactly the intended VLA segment. For the compiler the mixed
  case is a rejection fixture, and the positive witness is an `alloca`
  allocated before a VLA that survives the VLA's release (VLA.md
  section 7). S2a keeps to emission and proofs, and keeps its dynamic
  sequences behind an entry point `emit` does not call: S1a's landed
  `emit_stackProbed` quantifies over every successful `emit` on an
  `Mx.Unit` under an assignment satisfying `RegsOk`, below the C intake, so a dynamic restore reachable from
  `emit` would falsify it on hand-built
  `Mx` before any C source is admitted. S1b2's `compileObj_stackFrontier` (built from
  `compileObj_stackProbed`) becomes false only when the intake admits a
  dynamic form, since until then no compiled output has one. The two
  premises thus become necessary at different points, and 7b adds both
  together. Milestone 9's TRUSTED VLA admission PR (7b,
  docs/design/VLA.md sections 7 and 10), after S2a and S1b2, is the one
  that makes them reachable from `emit`, for every dynamic `Mx` form,
  the `alloca` ones included (`emit` takes any `Mx.Unit`), and it adds
  the premises once: the no-dynamic-allocation premise (`¬ hasDynAlloc`)
  to `compileObj_stackProbed` and S1b2's guarantee, and a no-dynamic-frame
  premise on the `Mx.Unit` to S1a's `emit_stackProbed` (the only
  landed theorem over every successful `emit`, which has no C AST to
  state `hasDynAlloc` of; S1b2 shipped the state-local
  `frontier_of_probed` and the C-level `compileObj_stackFrontier`, and
  no `emit` corollary), with the
  lowering fact that a unit without a dynamic allocation lowers to one
  without a dynamic frame. Source admission
  changes the trusted intake and is split: 7b admits VLAs (lifting the
  driver profile's VLA refusal and the intake's `slice.vla`), and the
  later TRUSTED 7c admits `alloca` (the frontend's `__builtin_alloca`
  node), with no further change to the emitter or the premises. The refusal of a unit with a dynamic allocation
  under `-fstack-clash-protection` landed before it in milestone 9's
  TRUSTED 7a (#879), vacuous for every compiled body (what it refuses
  today is an unchecked inline body in `sharedFunctions`, #880, which
  frozen compilation and a supplied AST record of either producer can
  carry, holding a VLA allocation or a `__builtin_alloca` call,
  lean-c-frontend#365's `Builtin.alloca none none`); it is what establishes the static
  premise below for every unit the flag covers. The refusal is a driver
  gate (`CUnit.dynAllocGate`: trusted driver code, re-run on replay from
  the recorded setting) of the AST predicate `VerifiedCC.C.hasDynAlloc`
  (`VerifiedCCSpec/C/Vla.lean`; 7c-1 retargets its `alloca` case to
  lean-c-frontend#365's node), not a refusal inside `compileObj`:
  both totality formulations use the AST-only `Accepted` predicate, and
  `TotalStatement` asks for compilation under every valid `Opts` once it
  holds, so an option-dependent refusal in the compiler would falsify
  them (as P1's helper-name refusal would, section 3), whereas the gate
  leaves them and `Correctness.lean`'s text unchanged. The stack
  guarantee is connected to the gate through its no-dynamic-allocation
  premise, which the gate establishes for every unit it lets through
  under the flag. 7a (landed, #879) records the effective setting in
  both notes (`UnitRecord.Record.stackClash`, format `vcc-unit-6`, since
  D1b3a `vcc-unit-7`, since D1b3b `vcc-unit-8`, and in every later
  format, `vcc-unit-10` today;
  `FrozenNote.stackClash`, `vcc-unit-frozen-3`) and in the AST record
  (`config.codegen.stackClashProtection`), and reconstructs it on replay
  (`replayDriverOptions`; `AstRecord.stackClashOf` for the AST records
  and the frozen replays, `CheckImage.replaySidecar`), so that the
  compile path, record replay, the checked link and a standalone image
  check from the image's notes or AST records all re-check the refusal
  from the recorded setting; a standalone check of explicit sources,
  `--check-image --c-unit`, accepts the flag and runs the gate under
  the flags given, which its caller supplies as the image was compiled
  (one setting for every C unit, `cUnitOptions`, so an image whose
  dynamic units differ in the setting is checked through its notes or
  AST records, documented as such in S2b)
  (a test, once 7b admits the source: a VLA unit checked there with the
  flag, refused by the gate). `-fno-builtin-alloca` is not in that
  path's allowlist (`CheckImage.frontendArg`), so 7c's setting runs
  there with its default (the builtin), documented in DRIVER.md, with a
  test that the flag gets the option-refusal diagnostic, distinct from
  the gate's. A note of an earlier format is refused by name on every
  path that decodes it for replay, and a current-format note lacking
  the field is malformed and refused, so no unit is replayed without
  the setting. The static theorems quantify over every
  `compileObj` code section, and a dynamic frame (which restores `%rsp`
  from a saved mark) is outside `StackProbed`, so from 7b
  on, S1a's `compileObj_stackProbed` and S1b2's section-wide guarantee carry
  the premise that the unit has no dynamic allocation (`¬ hasDynAlloc`),
  and S1a's `emit_stackProbed`, which quantifies over
  an `Mx.Unit`, the premise that it has no dynamic frame, connected to
  the first by lowering (S2b relaxes both to "protected, or no dynamic
  allocation", its page-step sequences, with `StackProbed`'s classifier and
  frontier proof extended to the anchor's `push %rbp` and `pop %rbp`,
  making protected dynamic code `StackProbed`, and adds its own linked-execution statement; the premise changes
  `StackFrontierStatement`'s dependencies, so 7b updates its golden
  file under `tests/statement-deps/` and runs the statement-dependency
  check, S2b's relaxation updates it again, and S2b adds its new statement to
  `scripts/main-statements.txt` with its golden file and its
  `main-proved.txt` row; more generally each trusted PR or repin of
  milestone 9 updates, in itself, the golden files of every statement
  whose tracked dependencies it changes and runs the check: pre-7b-5's
  constructor changes reach `StackFrontierStatement` through
  `Ast.Program` before 7b's premise; pre-7b-4 and the 7b and 7c intake
  changes reach `TotalWTStatement` through `Slice.check`; 7c-1's
  `Step.alloca` reaches `RefinesStatement`, `SafeStatement` and
  `NoStuckStatement`, and its `Slice` sequencing change reaches
  `TotalWTStatement`, `TotalIntakeStatement` and `NoStuckStatement`, in
  either merge order (the check's inventory, not this list, is
  authoritative); and
  likewise whichever dispositions of #319 and #320 change tracked
  definitions; VLA.md section 10): 7b
  adds it (it must, since the proof no longer holds without it), and,
  as it changes the text of S1b2's trusted statement, it is TRUSTED on
  that account too.
- **S2b. TRUSTED: the guarantee for dynamic allocations, a machine-only
  property.** *Sketch: the exact protected sequences, their arithmetic,
  the corrupted-mark analysis, the fixtures and the branch-encoding
  prerequisite are designed in #941 and settled in the S2b PR.* (Kim,
  ledger 173 E: a; coordinator rulings, 20 Dec.) Needs S2a, S1b2 and
  milestone 9's VLA admission PR (7b in docs/design/VLA.md). It covers
  every dynamic form, the `alloca` ones included, so it does not wait
  for the `alloca` admission (7c).

  **The property.** It is stated over linked executions from S1b2's
  valid entry and stack premises, with no source qualifier, for every
  step at an instruction of a covered section from a state whose
  `%rsp` is below `2 ^ 62`. A covered section is a unit compiled with
  `-fstack-clash-protection` or without a dynamic allocation. For each
  such step:
  1. every executed downward adjustment of `%rsp` is at most 4096
     bytes;
  2. each is followed by a touch of the new `%rsp` before any further
     downward adjustment;
  3. a restore of `%rsp` (a VLA's release, a dynamic epilogue) never
     moves it downward: upward, or unchanged.

  An upward overshoot from a corrupted mark is outside the claim. It is
  undefined behaviour at the source, the stack premise does not protect
  against it, and it cannot skip the guard. An upper bound is a P3
  follow-up (#937). The statement is S2b's own, a new linked-execution
  statement in `VerifiedCCSpec/Hardening.lean`, listed in
  `scripts/main-statements.txt` with its golden file. In a link with
  an unprotected dynamic unit, that unit's steps are outside the scope.

  **What stays refused until S2b is proved.** Every dynamic sequence of
  VLA.md section 5.3 restores `%rsp` from a saved mark or the `%rbp`
  anchor. A wild store can corrupt either, or a return address, so no
  restore of that form can be proved never downward. 7a's driver
  refusal (`CUnit.dynAllocGate`) therefore stays for every unit with a
  dynamic allocation (`hasDynAlloc`, VLA or `alloca`) compiled with the
  flag, and lifts once S2b is proved. Units without a dynamic
  allocation are covered by S1b2 as today. Without the flag nothing is
  refused: a dynamic unit's every downward allocation step is still
  probed (VLA.md section 5.3; its releases and epilogue restore `%rsp`
  from a mark or the anchor without a probe), but no guarantee is
  claimed for an unprotected dynamic unit; an
  unflagged unit without a dynamic allocation stays covered.

  **The protected sequences, in outline** (coordinator ruling, 20 Dec;
  exact design in #941). Under the flag, a dynamic reservation is
  rounded up to whole pages and made by `sub $4096, %rsp` steps, each
  followed by a probe. A release, and the dynamic part of an epilogue,
  is made by `add $4096, %rsp` steps. Every protected `%rsp` write of a
  dynamic reservation or release is then a state-local `StackProbed`
  form. The anchor's `push %rbp` and `pop %rbp` are not today's
  `RspSafe` or `GrowStep` forms, so S2b extends `StackProbed`'s
  classifier, its agreement proof and its frontier proof to them; the
  protected dynamic section is `StackProbed` only over that extended
  classifier.

  **The reservation policy is part of the semantics.** Page rounding is
  observable on successful traces: a VLA's address and the outgoing
  window reach the environment. So the policy, exact 16-byte rounding
  or whole pages under the flag, is a parameter of `FrameLayout`, and
  one shared calculation of the reservation, the new `sp`, the window
  and the object's base is used by the flat and `Mx` rules, selection
  and emission. The bridge and emission proofs are stated for both
  policies. The C semantics is unchanged. S2b also adds the flag to
  `Compile.Opts` (TRUSTED, in `VerifiedCCSpec/Compile/Error.lean`;
  the changed `Compile.Opts.mk` is in every `VerifiedCC.Main`
  statement's tracked dependencies, so S2b updates all their golden
  files, with no `Correctness.lean` text edit; the audited driver equations of
  `scripts/main-compiler.txt` and their statement shapes are updated
  with it, so the audit still checks that the recorded flag reaches the
  compiled object) and carries it through emission, every
  replay path and certificate reconstruction, so that a recorded flag
  selects the protected sequences.

  **The cost.** Under the flag, dynamic reservations become
  page-granular: each VLA or `alloca` reservation takes at least one
  4096-byte page. Without the flag they are unchanged. This is an
  estimate until S2b measures it on the VLA corpus once 7b runs, and
  records the result in docs/DRIVER.md.

### P: the stack protector

The backend checks its own protected code by proof, not with the
companion's `Target.stackProtector` check, which refuses its epilogues
and mixed units (section 2).

- **P1. TRUSTED: the mode, the canary premise and the failure call.** No
  dependency (pending Q1; Q5 ruled (a)). The protection mode in `Compile.Opts` (no
  default value) and its projection to the loaded image; the
  mode-conditioned premise of section 3 in `Open.LinkLoaded`'s family,
  the reserved span in the common memory-operation and allocation
  premises and in the machine data `extRet` and `callIn` supply; the
  mode set explicitly to `.off` at every existing construction of
  `Compile.Opts` (the frozen-image certificate's reconstruction
  included, section 6) until P3 records it; the
  synthesized `__stack_chk_fail` (its definition in the image, its arity
  and contract, the run-time resource premise, the boundary of the
  call, and what is refused when it is supplied by something other than
  the supported C library); the treatment of a source declaration or
  definition of `__stack_chk_fail` (explicit admission and
  winning-provider premises with both totality formulations
  re-established, or the name reserved in the trusted admission
  predicate with totality reproved, section 3); the helper's entry in
  the totality interface (`foreignSyms`) and, separately, in the
  placement and checked-link interfaces (`ifaceOf`'s external names,
  the unit interface), its prototype in the image check's foreign
  prototypes, and the target-side contract premise the failure-edge
  theorem uses for its zero-argument ABI and provider contract, the
  helper's clauses (these and the synthesized `__stack_chk_fail`'s
  above) only under a failure mechanism that calls it (Q1's (a) or
  (b); under (c) the failure block makes no reference); and
  the freestanding refusal (Q5). Exact
  text to the coordinator. Named tests and mutants on each clause, among
  them an environment memory operation on the span during a pending call
  and an allocation announced over it, both excluded by the premise.
- **P2a. The canary slot.** Landed (#866). No dependency. A protected function's frame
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
  Proofs: `Emit.correct` with the slot invariant of section 3, for the
  matching path; `Emit.total` for the whole emitted function.
- **P2b2. The failure block.** Needs P2b1 and S1a (whose `StackProbed`
  it checks the block against). The mismatch branch in the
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
  canary slot and the return-address slot are not released or written
  by our code. The failure call is a call out, so a protected function
  reserves the outgoing argument area (`outAreaOf` counts it, as
  `callsOut` does an IR call): otherwise, in a protected leaf (under
  `-fstack-protector-all`) with no area and a small frame (its slots
  within the 128-byte window), the pending call's `envBound` window
  would cover the canary and the return address (tested on such a small
  protected leaf; the area is reserved whatever the frame's size). Where the function has CFI rows
  (`cfiFits`, section 2), the body's rows apply in the block, and a
  debugger stopped in the helper recovers the protected function's
  caller (checked in the `unwind` area, with the `gdb` D1b3a added to
  the hosted workflow); `ShstkOk`'s slot rule holds;
  and the block makes no explicit frame adjustment (its `call` pushes
  the return address, moving `%rsp` down 8, an admitted `RspSafe` form
  whose push the proof obligation covers), so the block is `StackProbed`
  (checked in the model here; the end-to-end fixture with the
  protector, stack-clash protection and SHSTK together belongs to the
  last of P3, S1b2 and C2b to merge). At an exact fit the call's push
  faults in the guard, which is the finite stack's ordinary outcome
  (the fixture's state keeps the guard out of `Image.readOnly`, the
  `Loaded.readOnly` premise, as a hand-built state otherwise gets
  `.failHw`).
- **P2b3. The failure-edge theorem.** Needs P2b2. Section 3's three
  statements: arrival and the outcome under the progress premise, from a
  well-formed activation at the mismatch edge; and the edge-specific
  prefix implication, over a run from related initial states (the
  target's trace up to the edge has a prefix that `Chop`s, under the ABI
  relation, to a trace of which a source trace ending in UB or a
  contract violation is a prefix (`HasPrefixBy`'s relation, section 3;
  its UB class as Q2 rules). Tests in
  the model: the exact-fit boundary (the guard fault at the call).
- **P3. TRUSTED: the driver setting and the tests.** Needs P2b3, and milestone 9's 7a (docs/design/VLA.md), whose AST predicate its protector gate uses. Flag
  parsing into the mode, the records and replay (section 6), the
  frozen-image certificate's reconstruction of `Compile.Opts` included
  (replacing P1's explicit `.off` with the recorded mode, with its
  frozen-image fixture).
  `-fstack-protector-strong` protects every function with an array (or
  an object containing one at any depth of members) or an address-taken
  object, or a call of a function named `alloca` (an ordinary external
  declaration: GCC 11.5 in GNU17 protects such a function when the
  call survives optimisation, as the builtin or, under
  `-fno-builtin-alloca` or `-fno-builtin`, as an external `call
  alloca`; a builtin call whose result is unused is eliminated at `-O2`
  and gets no canary, so the GCC fixtures pass the allocation to an
  opaque consumer; the pinned frontend treats it as a normal call, C17
  6.5.2.2, and this rule selects at source level, by the name alone;
  after the #365 repin a GNU17 `extern void *alloca(unsigned long)`
  call becomes the builtin node, refused by the profile until 7c and
  under `-fno-builtin-alloca` after it, so P3's ordinary-call fixture
  uses a signature the frontend leaves as a call, `extern void
  *alloca(unsigned int)` with `-fno-builtin-alloca`, for which GCC 11.5
  emits `call alloca` and the strong protector's check; the builtin
  node's coverage is in the staged dynamic tests: the source `alloca`
  acceptance and replay case under a protector option goes to the
  later of P4 and 7c, and the diagnostic-specific interim refusal of
  an `alloca` under the retargeted predicate, with its unprotected
  control, goes to the later of P3 and 7c, provided P4 is still
  pending then (before P3 the option parser refuses the option, so the
  gate cannot run)), or a call of a function returning a structure or union in
  memory (the psABI's MEMORY class: GCC 11.5 protects
  `struct S { int a, b, c, d, e; }; struct S g(void); int f(void) {
  return g().a; }` at `-O0` and `-O2`, the aggregate return's lowering
  taking a frame address, though the source has no array, address-taken
  object or `alloca` call, C17 6.5.2.2 and 6.5.2.3p3; with
  `struct S { int a; }`, returned in a register, GCC protects nothing,
  and neither does this rule). This list is *the `-strong` selection*
  that Q3 and the plain flag refer to. It is stated as these cases, not
  proved a superset of GCC's `-strong` (GCC selects on its own lowered
  form, after inlining: with `static int h(void) { char a[8] = {0};
  return use(a); } int f(void) { return h(); }`, GCC 11.5 at `-O2`
  inlines `h` and protects `f`, whose source body has none of the
  listed triggers, under `-fstack-protector-strong` and plain
  `-fstack-protector` alike, C17 6.3.2.1p3, 6.5.2.2). The selection is
  made per function on the function as compiled: lean-cc does not
  inline today, so the comparison with GCC is made with inlining off
  (`-fno-inline`, or `-O0`), and when milestone 8's inliner lands, a
  function into which a selected body is inlined is itself selected
  (that fixture added then). Each case is tested against GCC 11.5's
  choice on the same source under those settings, and a case GCC
  protects there that the list misses is a finding against P3. The aggregate-return case's end-to-end fixture needs the
  intake to admit by-value structure returns (today `Slice.checkFunType`
  refuses them, through `checkTy`; milestone 4's ABI slice), so it lands
  with that slice, and until then the case is tested on the selection
  function alone;
  `-fstack-protector-all` protects every function; `-fstack-protector`
  protects the `-strong` set (Q3 ruled (a)); `-fstack-protector-explicit`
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
  the same output as without. The fixtures that exercise the pinned
  runtime (this one, and F3's wrapper matrix) run on the build hosts'
  AL2023 glibc 2.34 and binutils 2.41 (the local lane, which is the
  acceptance evidence); the hosted CI image (glibc 2.39, binutils 2.42)
  runs them as drift coverage only.
- **P4. TRUSTED: dynamic allocations under the protector.** Needs P3
  and milestone 9's VLA admission (7b in docs/design/VLA.md); it covers
  every dynamic form the back end has, the `alloca` ones included, so
  it does not wait for the `alloca` admission (7c). Functions with a VLA or
  `alloca` join the `-strong` set, with the slot, invariant and
  failure-edge proofs over dynamic frames (which can merge first as an
  untrusted PR); the admission change, lifting the refusal of a unit
  with a dynamic allocation under a protector option, is TRUSTED (the
  intake and replay boundary of section 3). Until P4, such a unit is
  refused, in either merge order: P3 installs that refusal, as a driver
  gate like S2a's (not a refusal inside `compileObj`, so the totality
  statements are unchanged), over the dynamic-allocation forms whether or not
  milestone 9 has admitted them yet (vacuous for every compiled body
  until then; #880's unchecked inline definition in `sharedFunctions`,
  frozen or in a supplied AST record, can reach it before 7b, as it
  reaches S2a's gate), recorded and
  replayed with the protector setting (section 6), and milestone 9's
  admission PR keeps it. The gate sees only the driver's path, so the
  compiler entry is made safe on its own: until P4, `compileObj` under a
  protection mode emits a function with a dynamic allocation
  unprotected (the canary invariant of `Emit.correct` is claimed for
  protected functions only), so `Emit.correct` and both totality
  formulations hold for every `Opts` without a new premise, and the
  gate is what keeps the driver from delivering that unprotected
  function under a protector option.

### C: control-flow protection

- **C1a. TRUSTED: `IbtOk` and the landing pads.** No dependency (pending
  Q4; Q10 ruled (b)). `IbtOk` (section 3) and `emit_ibtOk` over the model.
  Under IBT, every register-indirect jump emission makes within a
  function becomes `notrack` (`notrack jmp r11`, or `notrack jmp rdx` in
  the `cmpxchg` loop):
  - the prologue's jump to the entry block (`jumpTo`);
  - the unconditional block jump;
  - the conditional one, whose `cmov` selects the target;
  - a trampoline's exit;
  - the `cmpxchg` loop of an `aloop` (`loopCore`, ATOMICS.md A7), whose
    `cmov` selects its retry or exit label (`notrack jmp rdx`; under
    Q10 (b), with `notrack` enabled, neither label needs an `endbr64`);
  - the protector's failure branch, once P2b2 has added it. So, with
  `notrack` enabled at run time (Q10 (b)), no block label, trampoline,
  loop label or failure block is a tracked destination, and none gets an `endbr64`.
  Emission puts `endbr64` at every function entry, alias labels
  sharing it, and at every other label of ours that a tracked transfer
  (`call r10`, or an environment's call through an address we hand
  out) can reach. In today's emission those are function entries only.
  `IbtOk` quantifies over the emitted transfers. Every register-indirect
  jump of ours is `notrack`. Every destination in our object that an
  indirect call can reach (a function entry) starts with `endbr64`. A
  foreign destination of `call r10` is covered by C1c's linked evidence,
  or by the stated premise on environment-supplied pointers (section 3),
  not by this object-local result. Direct calls and jumps are untracked
  and carry no prefix.
  `Emit.correct` covers the `notrack` prefix, which changes no
  execution in Kraken's model, and the entry `endbr64`s, which are
  no-operations there. The longer code needs the code-size bound of
  P2b2; whichever of C1a and P2b2 lands first adds it.

  The policy is GCC's default one for its switch jump tables. On the
  build hosts, GCC 11.5 and 14.2.1 at `-O1` and `-O2 -fno-pic
  -fcf-protection=full` emit `notrack jmp *.L4(,%rdi,8)`, with no
  `endbr64` at the case labels, and under `-fPIE` a register-indirect
  `notrack jmp`. Under `-mcet-switch` GCC tracks the dispatch and pads
  the cases instead; lean-cc has no such mode. A `notrack` branch is
  exempt from tracking only when the process enables no-track. With
  IBT enforced and no-track disabled, the branch leaves the tracker
  expecting `endbr64`, and the control-protection fault is raised at
  the unpadded destination, as at GCC's switch cases. This is not
  modelled (Q4). Tests:
  - named mutants that drop `notrack` from each dispatch path in turn
    (the prologue's jump, the unconditional jump, each destination of
    the conditional one, a trampoline's exit), each refused by
    `IbtOk`'s named test;
  - a mutant without a function entry's `endbr64`, refused likewise;
  - a test that a register call (`call r10`) stays without `notrack`;
  - data labels and foreign references outside the predicate.

  The combined fixture, a unit with both the protector and IBT whose
  failure branches are `notrack`, lands with whichever of C1a and P2b2
  lands second. Direct block branches (Q10 (c)) remain the long-term
  improvement. They need the object model to accept layout-dependent
  branch sizes, and would remove the indirect block jumps (indirect
  calls through function pointers stay).
- **C1b. The companion's CET check, proved to pass.** Needs C1a. Emission
  runs the companion's CET-specific checks (`Target.cet`'s two checks,
  `checkLandingPads` and `unnamedCodeAddresses`, the latter refusing a
  recognised address expression into code that no admitted label
  names, the full predicate as section 2 lists it (a nonzero addend
  outside the jump-table entry form, a literal RIP-relative operand, a
  tracked numeric absolute memory operand, an unanchored PC-relative
  code word); `.quad f + 0` is accepted, and the SHSTK `entryRef` restriction of section 8 is a
  separate check) on the existing emitter's output, and `Emit.total` is extended
  to them, proved to pass on the admitted domain. Under Q10's ruling
  this needs the companion's exemption of labels reached only by
  `notrack` branches (section 8, *lean-verified-asm, `notrack`
  targets*): its `cetLandingPads` today requires `endbr64` at every
  address-taken code label, including one a `lea` names only for a
  `notrack` jump. Not the full
  `X86Asm.check`: its `checkLink` treats a default-visible undefined
  symbol as preemptible and rejects the bare `call g` and the
  RIP-relative data references the backend emits for admitted C (and
  the bare call of `__stack_chk_fail`); using it would first need those
  relocation forms reconciled, a separate prerequisite. The acceptance
  fixture covers external calls and external data (or a rejection decided upstream, in the
  admission domain, with totality proved on that domain: any such
  rejection of a source the intake admits today is a TRUSTED change of
  the intake with `Main.total_intake` re-established, as for P2b2's
  code-size bound).
- **C1c. TRUSTED: the note, the driver and the link fixtures.** *Design
  pending: fixed in its own design note before its first PR.* Needs C1b
  and the companion's independent CET bits (section 8). Goal: our
  objects' property note carries exactly the mode's bits (IBT only under
  `branch`), for units with and without code; `-fcf-protection=branch`
  accepted, `=none` turning it off, the last winning, `__CET__`
  predefined as GCC does, recorded and replayed (section 6); the checked
  link checks the notes of its inputs and of the final image, and the
  linked obligation of section 3 on resolved tracked destinations (each
  must start with `endbr64`, for every unit whose effective mode has the
  IBT bit). Open in the design note: which inputs and linkers get an
  exact merge verdict and which a conservative one (partial links, force
  options, lld, LTO partitions, linker scripts), the standalone
  `--check-image` verdict, and the fixture matrix.
- **C2a. TRUSTED: `ShstkOk`.** Needs C1c and the companion's SHSTK shapes
  (section 8), which it needs whichever branch shape it uses (with
  direct block branches, register calls still need acceptance).
  `ShstkOk` (section 3) and `emit_shstkOk` under section 3's premises
  (the placement premise, a placed and runnable image, related states),
  with its `compileObj` corollary; tests on the
  unconditional and the `cmov` conditional block branches, a callback,
  and a return to a suspended caller.
- **C2b. TRUSTED: shadow-stack modes in the driver, and the run-time
  harness.** Needs C2a and function-pointer F3a/F3b. The note's SHSTK
  bit for `return` and `full`; `-fcf-protection=return`, `=full` and
  bare `-fcf-protection` (`full`) accepted, with `__CET__` bit 1.
  `-mshstk` stays refused: GCC defines `__SHSTK__` under it, and the
  frontend has neither the macro nor the shadow-stack builtins. Tests:
  the exact bits for every mode; indirect calls through function
  pointers; the destination check's foreign-target negative control
  repeated under `full` (an IBT-marked foreign object's address-taken
  function without `endbr64`, refused). Run-time checks, each reported separately: the linker's
  merged bit on the executable; enablement, either by the loader where
  the host's C library does it, or by the fixture on a path that never
  returns through a frame entered before enablement (the
  `arch_prctl(ARCH_SHSTK_ENABLE)` system call made inline, then the
  measured code entered, and the process ended by `_exit`); the
  thread's shadow-stack status (`ARCH_SHSTK_STATUS`, which reports
  SHSTK and WRSS only, so the run-time report names SHSTK and claims
  nothing about IBT). A host without the feature is
  reported as skipped, with the reason; an enablement or return failure
  on a capable host is a failure.

### F: `_FORTIFY_SOURCE`

*Design pending: fixed in its own design note before its first PR.*
Goal: PLAN.md's `-D_FORTIFY_SOURCE=N` "through the object-size
builtins", with every admitted wrapper's check present, exercised and
exact. Open questions: Q8, Q9, Q12, Q13. The design facts of section 3
(`_FORTIFY_SOURCE`) bind the design note. The PRs, as currently
sketched:

| PR | Goal | Trust | Needs |
|---|---|---|---|
| F0 | known object sizes for `__builtin_object_size` and `__builtin_dynamic_object_size`, keeping the operand unevaluated | TRUSTED | nothing (Q8) |
| F1 | the object-size builtins through the intake (milestone 4's builtins slice) | TRUSTED | F0 |
| F2a | the wrapper inventory against glibc 2.34, per configuration Q9 allows (including `-fno-inline`, which defines `__NO_INLINE__`) and per call form, with the calls C17 defines whose outcome each checked route changes (Q12's list): those it aborts, and those it gives another return or writes, such as the `fgets`/`fgetws` routes at `n == 1` | not trusted (a document) | nothing |
| F2b | exact checking contracts replacing `Contract.chk` for the admitted functions, with the `%n` domain restriction as Q12 rules (section 3: a format glibc accepts never given an abort-permitting contract by the writable-format check, the other checks, such as `__snprintf_chk`'s bound against the object size, which aborts `snprintf(buf, 8, "%n", &n)` into `char buf[4]` before the format is read, deciding the outcome in their actual order, subject to Q12; a writable `%n` format glibc aborts on refused, or under Q12(a) admitted with that exact abort in its contract) and the provider premise | TRUSTED | F2a (Q12) |
| F2c | the wrappers through the intake; its first slice is the source-side change for inline-only bodies whose external definition is foreign (section 3), and a gate refusing any `__*_chk` call without an installed exact contract | TRUSTED; may change `Correctness.lean`'s text (Kim) | F1, F2b |
| F3 | activation (Q9's predefined macros, recorded and replayed, with the accepted flags that change them, such as `-fno-inline` giving `__NO_INLINE__`, in the preprocessing identity) and the end-to-end matrix tests, for `_FORTIFY_SOURCE=1` and `=2` only. One rule for level 3 from F3 until Q13 is ruled and F4 lands, checked on the macro state where `<features.h>` is processed (not the command line's: a source may `#undef` and redefine `_FORTIFY_SOURCE` or `__OPTIMIZE__` before including it: both names are reserved, so under ISO C this is undefined, C17 7.1.3p1–3, and the fixture exercises the GNU/glibc extension that gives it meaning): the effective level glibc selects (`__USE_FORTIFY_LEVEL` as `<features.h>` computes it) must be in F3's domain, 0 to 2, so a level 3 selected directly is refused (as with `-U__GNUC__ -D__GNUC__=12 -D__OPTIMIZE__=1 -D_FORTIFY_SOURCE=3`, where the pinned headers select level 3 with no warning; with `__GNUC__` at 12, `sys/cdefs.h` defines `__va_arg_pack`, so `bits/stdio2.h` selects its inline `printf` body, not the macro form of the frontend's usual GCC 4.2.1 advertisement, and the fixture asserts the level gate's refusal independently of the wrapper form a call takes); and, separately, glibc's downgrade of a request above 2 to level 2 is refused, however the gate was opened (F3's macros, or an explicit `-D__OPTIMIZE__=1`, as at `-O0 -D__OPTIMIZE__=1 -D_FORTIFY_SOURCE=3`): glibc signals exactly that downgrade with its own `#warning _FORTIFY_SOURCE > 2 is treated like 2 on this platform` (which `-w` suppresses), so F3 makes that diagnostic from a system header an error whatever `-w` says. Source-note replay re-runs the preprocessing and so re-derives both verdicts; the AST-based paths (`--check-ast-record`, frozen compiles) start after preprocessing, so the record carries the effective level and the downgrade verdict as part of the preprocessing identity, and an AST-based check without them refuses a `_FORTIFY_SOURCE` setting | TRUSTED | F2c (Q9) |
| F4 | level 3, or level 3 documented as giving level 2 where glibc selects level 2 (F4's own diagnostic, distinct from glibc's `#warning`, and docs/DRIVER.md stating the gate as glibc's `__OPTIMIZE__ > 0` test with its separate GCC/Clang version check); under (b), a macro state in which glibc selects level 3 directly (F3's `-D__GNUC__=12` example) stays refused by F3's effective-level rule | TRUSTED either way: (a) changes the advertised version and the contracts; (b) lifts F3's refusal of the downgrade only, so that the invocation succeeds with F4's diagnostic, which changes acceptance on the replayed path (docs/TRUST.md) | F3 (Q13) |

### D: debug information

- **D1a. TRUSTED: the object model passes over `.loc`.** Landed (#886).
  No dependency.
  As #637 did for CFI: `itemsModel` skips `.loc` items, which move no
  offset; named tests that the model, the offsets and the placement are
  the same with and without them, and that a `Program.files` table
  changes neither; mutants as #637's. This is the model only:
  `Emit.total`'s acceptance of rows and files is D1b2's.
- **D1b1. Positions through the passes.** Needs nothing. Each full
  expression's presumed file and line (`SrcPos`) carried through `Lc`,
  `Cfg` and `Mx` as annotations no semantics reads; statements without
  an expression (a bare `return`, `break`, `goto`) get the position of
  the nearest enclosing one (a `for` with no condition or step having
  its first clause's), or, with none (`void f(void) { return; }`),
  the function declaration's, until D1b4.
  *Status:* implemented (`VerifiedCC/IR/Pos.lean`). The positions are
  per full expression: all the code of a full expression has its
  line, but for the joins and back edges linearisation adds (as the
  jumps to the join of `x ? g() : h()`), which have none; sub-expression positions (a call on the second line of a
  multi-line expression) are #896, with D1b4, as are the cases where
  the frontend's normalisation keeps an inner expression's position
  (`_Generic`, `__builtin_expect`) or turns a GNU `return e;` in a
  `void` function into a bare return after `e`. The lowering's positions
  come from `Compile/LowerPos.lean` (`sitePos`, one per node of the
  lowered body), linearisation's from `Linearise.goP` (the same blocks
  as `go`, `goP_erase`), selection's from `selPosBlocks` (one per
  instruction of each tile), and register assignment and SSA
  destruction keep them (a parallel move and a block on an edge have
  none). The full rule, with its exceptions (an initialisation with no
  stored value, a string literal's, has its declarator's position; a
  `for` with no condition or step has its first clause's), is in
  `VerifiedCC/IR/Pos.lean`. The function declaration's position is the
  defining declaration's (the last `DeclLoc` with status `definition`),
  else, an AST with none recorded, `FunctionDecl.loc`; the prologue
  selection adds has none. `Mx.Func.posAligned` is the check D1b2 calls
  before writing rows.
- **D1b2. Line rows and the file table.** Needs D1a and D1b1. One `.loc`
  before the first instruction of each sequence that has one, coalesced,
  never left pending after a sequence that emits nothing. An
  instruction interval with no position (a function's prologue, before
  its first positioned statement) gets one: the enclosing function's
  declaration position (its declarator's line; GCC 11.5 at `-O0 -g`
  gives the first prologue row the opening brace's line instead, which
  can be a later line or, after a `#line`, in another presumed file), so no row's range runs
  on from one function into the next function's unpositioned code (GNU
  `as` 2.41, with two functions in one `.text` and no row between, gives
  the first function's last row the second's prologue; DWARF 5 §6.2);
  tested by asserting the decoded range at the start of a second
  function. The file table
  and the rows are built together so the companion's checker accepts
  both: a presumed name it refuses (C17 6.10.4p3–4 allows names it
  does not, such as `#line 1 ""`) is kept out of the table, and a line
  it refuses affects only that row, never the file's entry; neither
  refuses the program, and a refused row ends the previous row's
  range there (unless the previous row is itself the placeholder's,
  below: consecutive refused rows within a function are one), so the instructions are not
  attributed to the preceding location. On the pinned path a line-0 row cannot do this (the
  companion's checker refuses line 0, and `as` 2.41 drops a `.loc` with
  line 0), so the rejected row is replaced by a reserved, representable
  placeholder file and line (documented in docs/DRIVER.md), needing no
  producer change, while the file's valid rows keep their own entry
  (after `#line 2147483647 "a.c"`, the first row, line 2147483647, is
  valid and kept; the next, 2147483648, is out of range and takes the
  placeholder). The rule applies to the final, mapped spelling (D1b3b): a map
  can make a representable name empty or end it in `/`, and such a
  result takes the placeholder too. The fixture checks the decoded
  address ranges. `Emit.total`
  updated for rows and a nontrivial table. Tests: an unrepresentable
  presumed name, the largest valid `#line` operand (2147483647) followed
  by two emitting statements (both decoded ranges asserted), and a
  sequence with no instructions.
  *Status:* implemented (`VerifiedCC/Backend/X64/Lines.lean`, with
  `codePos`, `lineFiles` and `funcLines` in `Backend/X64/Emit.lean`).
  Emission writes the rows when the unit's options ask for them
  (`Compile.Opts.debugLines`, from D1b3a; D1b2 had a `Mx.Unit.lines`
  flag, which D1b3a replaced), which `lean-cc` does from D1b3a's `-g`; the test tool `vcc-line-rows`
  (tests/lean/LineRows.lean) asks, for tests/lines/run.sh (the `lines`
  area). A row is written just before an instruction whose position
  differs from the current row, and a function's first instruction
  always gets one, its own position's or, with none, the definition's
  (`Mx.Func.declPos`, else the placeholder's); code with no position
  continues the current row, and a function whose table is not the
  shape of its blocks (`Mx.Func.posAligned`) gets the definition's row
  only. A trampoline (a conditional branch's edge moves, after the
  blocks) has no position, so it continues the last block's row. The
  rows have column 0 (no column). The file table is the positions' names
  the asm library's checker accepts, each once, in order of first
  appearance in the functions in unit order, each function's
  definition's name first, then, if its table is the shape of its
  blocks (`posAligned`), its position table's in table order (not code
  order), then the
  placeholder (`<unknown>`, line 1; docs/DRIVER.md, *Line tables*) when
  a row is its; the placeholder's entry is its own even if a presumed
  name is `<unknown>` too. `Proof.Emit.Emit.total'` covers the rows and
  the table: `CheckOk` now admits `.loc` items in `.text` naming a file
  of the table at a line the checker accepts, each followed at once by
  an instruction, and file names the checker accepts
  (`Proof/Emit/TotalOk.lean`). The mapped spelling (prefix maps) is
  D1b3b's.
- **D1b3. TRUSTED: `-g` in the driver, records and replay.** Needs D1b2.
  Split in two PRs (coordinator ruling, 20 Dec): D1b3a accepts `-g` and
  carries the exit criterion; D1b3b adds the prefix maps, the
  compilation directory and the debug-section read-back. Until D1b3b,
  `-fdebug-prefix-map=` at a debug level above 0 was refused for C code
  generation (a name the compiler could not yet map would have reached
  the output unmapped; `-ffile-prefix-map=` is refused for C already,
  R3); until D1b3b-ii the DWARF version was not read back.
- **D1b3a. TRUSTED: levels, versions and modifiers, records and
  replay.** Needs D1b2.
  PLAN.md gives line tables to milestone 14, which owns the deliverable;
  D1b1–D1b4 implement it on its behalf, D1b3a (the slice that accepts
  `-g`) carries its exit criterion, and the work below depends on them.
  That criterion is PLAN.md's: the Meson default-build test of the toy
  project (`tests/build-systems/run.sh`), which before D1b3a accepted a
  successful build or a failure in which exactly `-g` was refused, was
  changed in D1b3a to require a successful build with `-g` in the
  recorded invocations. The `-g` build of pinned inih (configured with
  `-Ddebug=false` today) is not this exit; it is tracked separately,
  on its own prerequisites in PLAN.md's milestone 14 item. Levels and
  versions are independent settings, as GCC 11.5 has them (determined
  against it and documented): the level from `-g0`, `-g1`, `-g2`, `-g3`,
  `-g`, `-ggdb` and the numbered aliases `-ggdb0` to `-ggdb3`, each
  alias behaving as its `-gN` (`-ggdb3` meets `-g3`'s refusal) (the last numbered level wins, but a bare `-g` or `-ggdb`
  does not lower an earlier higher level: `-g3 -g` and `-g3 -ggdb` stay
  level 3, so refused; it does raise a lower one: `-g1 -g`, `-g1 -ggdb`
  and `-g1 -gdwarf-4` give level 2, GCC 11.5 emitting local-variable
  DIEs for each, which plain `-g1` omits; `-g0` turns debug information off; GCC's `-g1`
  is line tables, functions and external variables, without local
  variables, while D1b3a itself provides line tables at each accepted
  positive level (`-g0` being off and `-g3` refused),
  D2e1 adding the DIEs; level fixtures include those combinations), the version from
  `-gdwarf-N` (which selects version N, and also turns debug
  information on where GCC's does), while bare `-gdwarf` requests DWARF
  without replacing a version already selected (GCC 11.5 keeps 4 for
  `-gdwarf-4 -gdwarf`, as the driver does today); the versions accepted are those the host `as` writes on
  the printed path, each output checked with `readelf`; every modifier
  the driver accepts today as a no-op (`classifyG`, Driver/Flags.lean:
  `-gstrict-dwarf`, `-gcolumn-info`, `-grecord-gcc-switches`,
  `-gstatement-frontiers`, `-gvariable-location-views`,
  `-ginline-points`, `-gas-locview-support`, `-gz`, `-gz=zlib`; the
  negative forms `-gno-strict-dwarf`, `-gno-column-info`,
  `-gno-record-gcc-switches`, `-gno-statement-frontiers`,
  `-gno-variable-location-views`, `-gno-inline-points`,
  `-gno-as-locview-support`, `-gno-pubnames`, `-gno-gnu-pubnames`,
  `-gno-split-dwarf` (`-gno-as-locview-support` only makes GCC number
  views itself when views are requested, which D1b3a never does: it is
  not another spelling of `-gno-variable-location-views`); and
  `-gz=none`, the compression disabler, there
  being no `-gno-z`; other `-gz=` spellings are refused already) given
  a stated behaviour at a debug level above 0: a positive modifier is
  refused (carried out instead only by a later PR); a negative form
  that turns a feature off is accepted as carried out only where
  D1b3a's output has none of it (no column numbers, views, inline
  points, pubnames, split units, recorded switches or compression),
  each tested with `readelf` showing the absence, and refused
  otherwise; `-gno-statement-frontiers` is accepted on a stated
  behaviour instead, since statement frontiers are GCC-internal markers
  that guide the ordinary `is_stmt` flags and leave no DWARF field of
  their own (GNU `as` 2.41 marks the rows of plain `.loc` directives
  `is_stmt`): D1b3a has no such markers and writes the same rows with and
  without it, which is what is tested (identical output); and `-gno-strict-dwarf`, which
  permits extensions rather than removing a feature (so no absence
  test can show its effect), is accepted with the same output as
  without it, the acceptance and the documented equivalence tested; `-g3` refused
  (GCC's macro information, not emitted). The switch is `Compile.Opts.debugLines` (no default, so every entry
  point sets it: the compile, both replays, the frozen units and
  `ImageCert.check`'s reconstruction, the last two `false`), from which
  emission reads to write the rows (`Backend.X64.lineTbl`). The debug settings (the level and the version) are
  recorded in the unit record and the AST records, and replay uses them
  (the printed assembly, whose digest the record keeps, has the `.file`
  and `.loc` directives). Tests (D1b3a): `gdb` sets a breakpoint by line and `bt` names file and
  line through compiled frames, with and without `-O`; a `backtrace()`
  fixture through compiled frames; the `unwind` area with `-g`; the level
  and version combinations, each version's output checked with
  `readelf`; the modifiers' verdicts; replay of a `-g` unit and of a
  `-g0` one, each refused when its record's setting is switched between
  level 0 and a level above it (the only change the replayed assembly
  shows: levels 1 and 2, and the versions, print the same; the AST
  record's check compares the exact pair with the note). The
  `gdb` tests skip with a stated reason where `gdb` is absent and fail
  under `CI`; the hosted workflow installs it (it also serves P2b2).
  *Status:* implemented (`Driver/Flags.lean`, `classifyG`,
  `positiveModifiers`; `Driver/Build.lean`, `verifiedUnhonoured`,
  `debugAsmArgs`; introduced in the unit record's format `vcc-unit-7`
  and the AST record's version 5, D1b3b's `vcc-unit-8` and version 6
  adding the maps, and carried by every later format, `vcc-unit-10` and
  version 7 today; tests/debug/run.sh, the `debug` area, and the
  `unwind` area's `-g` case). `Compile.Opts.debugLines` is read by
  emission directly (`Backend.X64.lineTbl`); D1b2's `Mx.Unit.lines` is
  gone. The `gdb` tests and the Meson exit
  (tests/build-systems/run.sh) are first exercised by the hosted
  workflow after the merge (the host they were written on has neither
  `gdb` nor Meson).
- **D1b3b. TRUSTED: prefix maps, the compilation directory and the
  debug-section read-back.** Needs D1b3a. Prefix maps have one owner:
  the compiler maps every name it writes and never passes the user's
  list to `as`. Neither assembler route alone gives the compilation
  directory without touching other names (with `as` 2.41, `.file 0` sets
  `.debug_line`'s directory 0 but not the CU's `DW_AT_comp_dir`, and a
  `--debug-prefix-map` rule for the directory also remaps a `.file` name
  under it), so D1b3b passes `as` the single rule
  `--debug-prefix-map=<working directory>=<its mapped spelling>`, a
  recorded spelling that need not exist on the host, and, under DWARF 5
  only, also sets `.file 0` (with `as` 2.41 a `.file 0` makes the line
  table and the compilation unit version 5 even under `--gdwarf-4`, so
  DWARF 4 and older omit it and take the directory from the rule
  alone); when the working directory maps to itself, the rule is
  omitted. The single-mapping rule applies to every path `as` remaps,
  the `.file 0` directory included (with `as` 2.41, mapping
  `/var/tmp/x` to `/var/tmp/x/logical` gives
  `/var/tmp/x/logical/logical` in line-table directory 0, so a relative
  presumed file would have a wrong directory): a map whose result would
  be remapped is refused, and the fixture asserts both decoded
  directories (directory 0 and `DW_AT_comp_dir`). `as` takes the directory from `PWD` (with `as` 2.41,
  `PWD=$cwd/.` gives `/logical/.` and `PWD=/proc/self/cwd` an unmapped
  name), so the driver runs `as` with `PWD` set to the physical working
  directory the rule names, and docs/DRIVER.md's `-S` reproduction
  says the same; tested with an alternate spelling of the directory (a
  symlink, `$cwd/.`). It refuses, with a stated reason, a map under which the
  rule would change an already-mapped file name (one that still starts
  with the physical working directory), and a working directory
  containing `=` when it must appear on the left of the synthetic rule
  (which `as` splits at the first `=`; with no rule, as for a plain `-g`
  or an identity map, there is nothing to refuse). No assembler-generated
  fallback path reaches the output. GNU `as` 2.41 with `--gdwarf-5`
  generates its own compilation unit, naming the private scratch
  assembly file, for an input with instructions and no `.file`
  directive (a bare `ret`); an input with a `.file` directive (`.file 0`,
  or `.file 1 "a.c"`) and no usable row gets no compilation unit, nor
  does a declaration-only or data-only input. D1b2 writes the file
  table for every unit with instructions (under D1b3a's `-g`), so the first case does not
  arise. Those observations are assembler controls, on raw assembler
  input. On the C path no row is dropped without replacement: a unit
  whose every original position is refused gets D1b2's placeholder
  rows, so `as` writes a compilation unit and never names the scratch
  path. The rows do not determine the unit's name: GNU `as` 2.41 takes
  `DW_AT_name` from `.file 0` (with `.file 0 "/mapped" "original.c"` and
  rows only in a placeholder `.file 1`, the CU is named `original.c`),
  so D1b3b writes the unit's name as `.file 0`'s: as implemented, GCC
  11.5's name for the unit, the source path as given (checked on the
  host: GCC names the unit `a.c` after `#line 1 "other.c"` and after
  `#line 1 ""`), under the maps, with the placeholder only when the
  mapped path is refused (the status below). The checks assert `DW_AT_name` separately from the decoded rows
  (the debug sections of two independent invocations compared, and the
  `-S` round trip), with the raw-assembler controls kept as their own fixtures. Tested with a
  destination absent from the host, in the two-root and the `-S`
  fixtures, with both sections' versions asserted under each
  `-gdwarf-N`, and with the refused cases. Under `-S`, the `.s` carries the
  mapped names and directory it can carry; the DWARF version is an
  assembler option, and docs/DRIVER.md names the assembler invocation
  that reproduces `-c`'s object from the `.s`. Replay compares recorded settings and the
  regenerated assembly only, and the DWARF version is an assembler
  option outside the assembly (`-S -gdwarf-4` output assembled with
  `--gdwarf-3` gets DWARF 3 line tables from GNU `as` 2.41, its note
  still saying 4), so D1b3b also reads back each C unit's debug
  sections at the checked link and at `--check-image`: their presence
  against the effective level and whether the unit emits code (a
  `-S -gdwarf-5 -g0` unit's output reassembled with `as --gdwarf-5`
  gets version-5 `.debug_line` and `.debug_info` with no line directive
  in it, which a version comparison alone would pass), and, where the
  sections are expected, their version against the recorded one,
  refusing a mismatch of either. The checked link reads the versions in its relocatable C
  inputs, so a link that strips debug sections (`-Wl,--strip-debug`,
  which the driver allows on checked links and under which GNU ld 2.41
  removes `.debug_line` and `.debug_info`) is still checked there and
  reported as delivering no debug information; standalone
  `--check-image` on an image without those sections, where a kept unit
  expected them, reports "no debug information" and gives no version
  verdict, rather than refusing (the verdicts, with the one-record and
  pair-matching qualifications, are in docs/DRIVER.md, *The
  debug-section read-back*).
  Compressed debug sections, which the checked link's
  `--compress-debug-sections` allows, are recognised in its two zlib
  encodings (the 2.41 manual also lists zstd, which the installed
  linker rejects, lacking zstd support): `zlib-gnu` renames `.debug_line` to
  `.zdebug_line`, and `zlib-gabi` keeps the name and sets `SHF_COMPRESSED`, each
  only for a section that compression makes smaller. Compressed
  sections are refused for now (coordinator ruling Q8 (c), 20 Dec),
  with their own "its debug sections are compressed" verdict, distinct from
  stripped output, rather than decompressed: a trusted inflate would
  enlarge the trusted base before anything needs it, and the refusal is
  only a completeness limit (docs/COMPLETENESS.md; the inflate is
  #990). On this path the host `as` writes its own
  assembler-language compilation unit; D2e1 replaces it.
  Tests (D1b3b): an absolute source compiled under `-g` from directory A
  with absolute include paths, then linked and checked (separate link
  and standalone `--check-image`) from directory B, where the
  preprocessing record's sentinel is `/` but the debug compilation
  directory is A; the complete debug sections of one source (with no
  internal-linkage function, and code that does not depend on the root)
  compiled under
  a map from two roots, byte-identical and with no unmapped root, with
  overlapping and chained rules (`/old=/middle` and `/middle=/final`
  mapping `/old/a.c` once); `-S` then the documented assembly against
  `-c`.
  Split in two PRs (coordinator ruling, 20 Dec): D1b3b-i, the prefix
  maps and the compilation directory, and D1b3b-ii, the debug-section
  read-back. The map rules are GCC 11.5's, checked on this host: each
  `-fdebug-prefix-map=` argument is split at its last `=` (an argument
  without `=` is refused, as GCC refuses it), an empty OLD matches every
  name, the last given map that is a plain string prefix of a name
  wins, and it is applied once; GCC maps the compilation directory
  too. The maps are a field of the theorem options
  (`Compile.Opts.debugPrefixMap`, `[]` at level 0) and so part of the
  unit's identity, and the unit records (since `vcc-unit-8`; `vcc-unit-10`
  today) and AST records (since version 6; 7 today) carry them and the mapped compilation directory. Under
  DWARF 5 the driver writes `.file 0 "<directory>" "<unit name>"` (Q2
  (a)), before the printed program rather than after the note (with
  `as` 2.41 a `.file 0` after the numbered `.file` directives rewrites
  their directory entries, so `.file 1 "inc/h.h"` would become
  `sub/h.h` under a late `.file 0 "/L" "sub/a.c"`): it lies outside the
  printed program and so outside the assembly hash, and is a function of
  the recorded settings (`CUnit.file0Asm`), which the replay gives again
  (tested). One difference from GCC remains: for chained
  maps (`/old=/middle`, `/middle=/final`) GCC's line-table directory 0 is
  `/final`, because GCC also passes its maps to `as`, which maps the
  directory GCC gave it again; lean-cc's is `/middle`, the compilation
  directory, mapped once. For the same reason GCC's file entry 0 (the
  `.file 0` name) can be mapped twice where its `DW_AT_name` and file 1
  are mapped once (`/old/a.c` gives `.file 0 "/final" "/final/a.c"` and
  `.file 1 "/middle/a.c"`), so a consumer that attributes rows to entry 0
  sees another name than for lean-cc, whose entry 0 is `/middle/a.c`. The compilation unit's name (`.file 0`'s) is
  GCC's: the source path as given, under the maps, or the placeholder
  when the mapped name is refused (`CUnit.debugUnitName`), not a
  presumed name, so `#line 1 ""` before any code leaves it the path (the
  placeholder rule above applies to the rows); under DWARF 4 and older
  there is no `.file 0`, and `as` names the unit after the file table's
  first name (a header's, when the first function comes from one;
  accepted as documented, coordinator ruling 20 Dec; the trusted file
  table order change is #988). The
  maps cover the debug sections' paths only: a `static` function's
  symbol is named after the unit's tag, which is derived from the
  physical source path, and `as` copies the symbol's name into the debug
  information, so the sections of such a unit still differ by root until
  R2b's logical tags.
  *Status:* D1b3b-i implemented (`Target/PrefixMap.lean`, `mapName`; `Backend/X64/Lines.lean`, `mapPos`;
  `Driver/Flags.lean`, `Codegen.debugPrefixMap`; `Driver/Build.lean`,
  `debugAsmArgs`, `assembleEnv`, `compDirRefusal?`,
  `compDirFileRefusal?`; `Driver/CUnit.lean`, `debugCompDir`, `debugUnitName`, `file0Asm`;
  tests/debug/run.sh's maps cases, tests/driver/ast-record.sh). D1b3b-ii,
  the read-back, is implemented: `Driver.DebugRead`, called by the
  checked link on its C inputs and by `--check-image` on the image
  (tests/debug/run.sh's readback cases, DriverTests' `DebugVerdict`);
  compressed sections are refused (#990).
- **D1b4. Statement positions.** Needs D1b3a and the frontend's statement
  positions (section 8). A bare `return`, `break` or `goto` gets its own
  line; a breakpoint on a standalone `break` stops there.
- **D2a. TRUSTED: the meaning of a variable location.** No dependency
  (Q11 ruled (a), section 9). The interpreter of section 3, for the active frame, and
  what a variable holds at a reachable state, with section 3's
  availability rule (lifetime and a determinate source value). Exact text to the
  coordinator.
- **D2b1 onwards: variable locations.** *Designed in
  docs/design/DEBUG-LOCATIONS.md*, whose section 8 is the detailed
  series. It keeps D2d at `-O0`, and adds D2b3 (the parameter windows),
  D2s (static storage, after D2e1) and D2p (the compile-time
  measurement). Goal: PLAN.md's verified
  variable locations, in the subset D2a fixes (Q11), emitted in DWARF 5
  (and DWARF 4 under `-gdwarf-4`) and read back. The PRs, as currently
  sketched:

  | PR | Goal | Trust | Needs |
  |---|---|---|---|
  | D2b1 | variable identity through the middle end (automatic, non-VLA objects first) | not trusted | nothing |
  | D2b2 | variable identity through the back end, with a debug relation at every instruction boundary a location is proposed for | not trusted | D2b1 |
  | D2c | the validator, at every instruction boundary of a range, for every reachable state | not trusted | D2a, D2b2 |
  | D2d | its soundness proof at `-O0` (`validate_sound`) | not trusted | D2c |
  | D2e1 | the DWARF producer | not trusted | D2d, D1b3b, the companion's debug sections (section 8) |
  | D2e2, D2e3 | read-backs of the object's DWARF 5 and DWARF 4 against the validated entries | TRUSTED | D2e1 (D2e3 also D2e2) |
  | D2e4 | read-back of the linked program's DWARF | TRUSTED | D2e2, D2e3 |
  | D2f | the observation-point oracle through `gdb`, active frame | not trusted | D2e2, D2e3, D2e4 |
  | D2g | locations under optimisation, per pass | not trusted | D2f, milestone 8's passes |
  | D2h | inline scopes | TRUSTED (the read-backs' readers) | D2g, milestone 8's inliner, the companion's inline DIEs |

### R: reproducibility

- **R1. Reproducibility tests.** *Designed in
  docs/design/REPRODUCIBILITY.md*, which fixes the fixtures, the
  time-input controls and the stale-record controls. No dependency;
  not TRUSTED (tests only). Goal: a `repro` area in `tests/run.sh` showing that the same
  inputs, compiled twice and in parallel, give byte-identical outputs
  (assembly, objects, unit records, archives, checked executables),
  with the translation-time inputs (`SOURCE_DATE_EPOCH`, the mtimes of
  files that expand `__TIMESTAMP__`, the time zone) fixed, on the
  deterministic link domain (section 1: `--build-id=uuid` outside it,
  reported as such, never claimed identical), and that
  records the differences expected until R2b. It takes over the
  `driver` area's two-directory assembly comparison (`reproducible_s`
  and its stand-in compiler controls, #766) rather than repeating it.
- **R2a onwards: mapped paths.** *Design pending: fixed in its own
  design note before its first PR.* Goal: PLAN.md's reproducibility
  across roots under prefix maps (Q6), and testing item 8. The PRs, as
  currently sketched:

  | PR | Goal | Trust | Needs |
  |---|---|---|---|
  | R2a | the replay and the AST record's check read records with logical paths and a logical tag, resolving each logical root through a driver option on both entry points | TRUSTED | R1 (Q6) |
  | R2b | the writers switch to logical paths and tags under one stated policy, and the readers stop accepting the old formats | TRUSTED | R2a, the frontend's declaration origins (section 8) |
  | R3 | `-ffile-prefix-map=` and `-fmacro-prefix-map=` for C input, with the mapped `__FILE__` documented in docs/C-SEMANTICS.md as a flag-conditioned departure from C17 6.10.8.1 | TRUSTED | R2b, the frontend's macro maps (section 8) |
  | R4 | testing item 8: SQLite built in two directories and on two hosts, compared | not trusted | milestone 12's SQLite build, D1b3b, R2b, R3 |

### Prerequisites

| PR | Needs |
|---|---|
| S1a (landed, #792), P1, P2a, C1a, F0, F2a, D1a, D1b1, D2a, D2b1, R1 | nothing |
| S1b1 (landed, #834) | S1a |
| S1b2 (landed, #854) | S1b1 |
| S2a | milestone 9's PRs 1, 4a, 4b and 5 (the IR, the flat semantics and the bridge, the `Mx` forms and selection), not the lowering (PRs 2, 3, 7c-2): S2a works on hand-built `Mx` (S2a is the allocation sequence of milestone 9's compiler slice, emission and proofs only, behind an entry point `emit` does not call); milestone 9's TRUSTED VLA admission PR (7b in docs/design/VLA.md) needs S2a and S1b2, and makes the sequences reachable from `emit` with the no-dynamic-allocation premise (`¬ hasDynAlloc`) on `compileObj_stackProbed` and S1b2's guarantee and a no-dynamic-frame premise on `emit_stackProbed`; its earlier TRUSTED 7a (landed, #879) records the flag in the notes and installs the refusal under `-fstack-clash-protection` as a driver gate (re-run on replay; not a `compileObj` refusal, so totality is unchanged), vacuous for every compiled body (#880's `sharedFunctions` case aside) |
| S2b | S2a, S1b2, milestone 9's VLA admission PR (7b in docs/design/VLA.md), with its page-step sequences under the flag (coordinator ruling, 20 Dec); it covers every dynamic `Mx` form, the `alloca` ones included, so it does not wait for the `alloca` admission (7c, which needs the frontend's registration of `__builtin_alloca` and its repin, section 8) |
| P2b1 | P1, P2a |
| P2b2 | P2b1, S1a |
| P2b3 | P2b2 |
| P3 | P2b3 (its aggregate-return end-to-end fixture also milestone 4's by-value return slice); milestone 9's 7a (docs/design/VLA.md), whose AST predicate (`VerifiedCCSpec/C/Vla.lean`) the protector's gate uses. P3 installs and tests that refusal of dynamic allocations, on the ordinary and frozen paths, whichever of it and milestone 9's admission PR lands first: before 7b by isolated predicate and replay tests (the intake still refuses every VLA in a compiled body end to end, so an end-to-end refusal of one shows nothing), and by a frozen fixture with #880's `sharedFunctions` inline body, which reaches the predicate today and tells the protector gate from the intake by its diagnostic, with its unprotected control; the later of P3 and 7b adds the diagnostic-specific end-to-end interim refusal and its unprotected control, and P4 pins the protected acceptance and replay; for `alloca`, the later of P3 and 7c adds its interim refusal and control if P4 is pending then, and the later of P4 and 7c its protected acceptance and replay |
| P4 | P3, milestone 9's VLA admission PR (7b in docs/design/VLA.md), covering every dynamic form as S2b does; the `alloca` admission (7c) follows the frontend's `__builtin_alloca` registration and repin (section 8), whose compatibility handling (7c-0) already precedes 7b through the #386 marker repin (section 8) |
| C1b | C1a |
| C1c | C1b, the companion's independent CET bits (filed and repinned first) |
| C2a | C1c, the companion's SHSTK shapes (filed and repinned first) |
| C2b | C2a, function-pointer F3a/F3b |
| F1 | F0 |
| F2b | F2a, Q12 ruled |
| F2c | F1, F2b |
| F3 | F2c (levels 1 and 2; glibc's downgrade of a request above 2 refused, on the state where `<features.h>` is processed, until F4) |
| F4 | F3, Q13 ruled |
| D1b2 | D1a, D1b1 |
| D1b3a | D1b2 |
| D1b3b | D1b3a |
| D1b4 | D1b3a, the frontend's statement positions (filed and repinned first) |
| D2b2 | D2b1 |
| D2c | D2a, D2b2 |
| D2d | D2c |
| D2e1 | D2d, D1b3b, the companion's debug sections on the printed path (filed and repinned first) |
| D2e2 | D2e1 |
| D2e3 | D2e2 |
| D2e4 | D2e2, D2e3 |
| D2f | D2e2, D2e3, D2e4 |
| D2g | D2f, milestone 8's passes |
| D2h | D2g, milestone 8's inliner, the companion's inline-instance DIEs (filed and repinned first) |
| R2a | R1 |
| R2b | R2a, the frontend's per-declaration origin (filed and repinned first) |
| R3 | R2b, the frontend's macro maps (filed and repinned first) |
| R4 | milestone 12's SQLite build, D1b3b, R2b, R3 |

S1a is the first PR (no dependency, and it leads to the end of a dated
exception).

## 6. Driver changes, in one place

| Flag | Today | Then |
|---|---|---|
| `-fstack-clash-protection` | accepted, the guarantee (S1b2); no code change; recorded in both unit notes and the AST record and reconstructed on replay, and a unit with a dynamic allocation refused under it by a driver gate every path re-runs (milestone 9's 7a; vacuous for every compiled body, as the profile, the intake and the frontend refuse every dynamic allocation in them; #880's `sharedFunctions` case aside, frozen or in a supplied AST record) | From milestone 9's TRUSTED VLA admission (7b, after S2a and S1b2) to S2b: a dynamic allocation refused under it, `compileObj_stackProbed` and `Main.StackFrontierStatement` carry the no-dynamic-allocation premise (`¬ hasDynAlloc`), and `emit_stackProbed` a no-dynamic-frame premise on the `Mx.Unit`, connected through lowering; S2b, with its page-step sequences, the reservation policy and `StackProbed`'s classifier and frontier proof extended to the anchor's `push %rbp` and `pop %rbp`, relaxes both premises to "protected, or no dynamic allocation" and lifts the refusal once S2b is proved (an upward overshoot from a corrupted mark is outside the claim); its scope is every step at an instruction of a covered section (a unit compiled with the flag or without a dynamic allocation) from a state whose `%rsp` is below `2 ^ 62`, so in a link with an unprotected dynamic unit that unit's steps are outside it; until then every unit with a dynamic allocation stays refused under the flag; dynamic reservations under the flag become page-granular (an estimate until measured on the VLA corpus) |
| `-fstack-protector`, `-strong`, `-all` | refused | P3; a dynamic allocation refused under them until P4 (a driver gate P3 installs, re-run on replay) |
| `-fno-stack-protector` | accepted, changes nothing | P3: turns protection off, last wins |
| `-fstack-protector-explicit` | refused | refused (no `stack_protect` attribute in the frontend) |
| `-fcf-protection=branch` | refused | C1c |
| `-fcf-protection`, `=full`, `=return` | refused | C2b |
| `-fcf-protection=none` | accepted, changes nothing | C1c: turns IBT off, last wins; C2b: also SHSTK |
| `-fcf-protection=check` | refused | refused (GCC's link-time consistency check under LTO, which has no meaning here) |
| `-mshstk` | refused | refused (`__SHSTK__` and the builtins are not supported) |
| `-g`, `-g1`, `-g2`, `-g3`, `-ggdb`, `-ggdb0` to `-ggdb3`, `-gdwarf`, `-g0` | since D1b3a: GCC 11.5's levels; C code generation at levels 1 and 2 writes line rows (before it, refused at every level above 0) | D1b3a: levels and versions as independent settings, each `-ggdbN` as its `-gN` (`-g3` and `-ggdb3` refused) |
| `-gdwarf-N` | `-gdwarf-2` to `-gdwarf-5` accepted (since D1b3a, the unit assembled with `--gdwarf-N`; it raises the level where GCC's does); other `N` refused | D1b3a: the versions the host `as` writes on the printed path |
| `-g3` | parsed; C code generation refused | C code generation refused (no macro information) |
| the `classifyG` debug modifiers (`-gcolumn-info`, `-gstrict-dwarf`, `-grecord-gcc-switches`, `-gstatement-frontiers`, `-gvariable-location-views`, `-ginline-points`, `-gas-locview-support`, `-gz`, `-gz=zlib`; `-gno-column-info`, `-gno-strict-dwarf`, `-gno-record-gcc-switches`, `-gno-statement-frontiers`, `-gno-variable-location-views`, `-gno-inline-points`, `-gno-as-locview-support`, `-gno-pubnames`, `-gno-gnu-pubnames`, `-gno-split-dwarf`, `-gz=none`) | since D1b3a: at a debug level above 0 the positive ones refused for C code generation and the negative ones accepted; at level 0 all accepted, no effect (forwarded to GCC for user assembly; other `-gz=` spellings refused) | D1b3a: at a debug level above 0, the positive ones refused; a negative form accepted only where the output provably lacks the feature (tested), refused otherwise; `-gno-strict-dwarf` and `-gno-statement-frontiers` accepted with identical output (tested; the latter does not suppress statement rows, plain `.loc` rows still carrying `is_stmt`) |
| `-fdebug-prefix-map=` | since D1b3b: at a debug level above 0, the compiler maps every debug name it writes, the compilation directory included, as GCC 11.5 does; at level 0 accepted, maps nothing (forwarded to GCC for user assembly) | D1b3a: refused for C code generation at a debug level above 0; D1b3b: the compiler maps every debug name, the compilation directory included (one owner, never passed to `as` as a list); R2b: also the records' paths |
| `-ffile-prefix-map=`, `-fmacro-prefix-map=` | refused when compiling or checking C; kept for `-E`, `-M`, `-MM` | R3 |
| `-D_FORTIFY_SOURCE=N` | a macro; glibc's gate stays off in the predefined environment (no `__OPTIMIZE__`); forced on (`-D__OPTIMIZE__`), a wrapper's object-size nodes are refused at intake, while macro forms such as `printf` and `fprintf` expand to calls of `__printf_chk` and `__fprintf_chk`, ordinary external calls (section 2) | F2c: a call of a `__*_chk` function without an installed exact contract refused, under any macro setting; F3: activation of levels 1 and 2; glibc's downgrade of a request above 2 refused (its `#warning` made an error), on the macro state where `<features.h>` is processed; F4: level 3 as Q13 rules |

Every acceptance comes with the setting carried out and the refusal
table in docs/DRIVER.md updated in the same PR. Each PR that accepts a
setting states, for each compile entry point, whether it accepts it and
how its formats encode it:

- an ordinary source compile: the unit note's record, replayed by a
  later checked link of the object; and the same-invocation link
  (`lean-cc a.c -o app`), which hands the in-memory compiled unit to the
  image check; each with its own fixture;
- a compile with `-fvcc-ast-record=`: the AST record as well, which must
  name the same settings as the note;
- `-fsyntax-only`, `--emit-c-unit` (which prints the verified
  pipeline's assembly without a unit note) and `--check-image --c-unit`
  (which recompiles a supplied source without the image's record
  dispatcher): each PR states whether they honour a setting (selecting
  the same headers as `-c`, and for `--emit-c-unit` the same assembly)
  or refuse it, with a fixture asserting acceptance and the selected
  preprocessing environment (and `--emit-c-unit`'s assembly directly),
  since they produce no record to replay;
- a frozen compile, which starts from a preprocessed AST. A setting has
  two parts, kept apart: its preprocessing identity (the macros it
  defines: `__CET__`, `__SSP*__`, `__OPTIMIZE__` and the other
  optimisation macros; `-fmacro-prefix-map=` and the macro half of
  `-ffile-prefix-map=`) and its code generation and emission (the
  protector, IBT, SHSTK, `-g`, and `-fdebug-prefix-map=`, which changes
  no preprocessing and no `__FILE__`, as `macroPrefixMaps` already
  distinguishes, so needs no frontend attestation). Every protector and CET option has both
  parts. The new attestation gate applies only to settings that change
  preprocessing: a frozen compile accepts such a setting only if the
  frozen record shows the AST was preprocessed with the same
  preprocessing identity, and refuses it if the frozen format cannot
  show that identity. A setting with no preprocessing part (`-g`,
  `-fdebug-prefix-map=`) goes through the existing frozen-input
  validation only, and is recorded as emission identity as the note
  records it (a pre-#279 record with no predefined-macro digest could
  then still be compiled with `-g`; today, after D1b3a, `--compile-frozen`
  refuses `-g`: a frozen compile has no debug setting). The preprocessing identity originates in lean-c-frontend's
  pinned manifest and record (the manifest holds the ordered macro
  options; the record binds the manifest by digest and has an optional
  predefined-macro digest, absent in a pre-#279 record that still
  decodes, so any new frozen path relying on it requires it present;
  neither has a macro-prefix map), not in this
  repository's sidecar, written after elaboration; an attestation of a
  new setting is requested from the frontend, and frozen acceptance of
  that setting waits for its repin.

The frozen-image certificate path (`--check-image --ast-record=…
--certificate=…`) is a third consumer: `sidecarOf` builds an
`ImageCert.Replay` and `ImageCert.check` reconstructs `Compile.Opts`
for the `LinkedFrom` handoff on its own. The PR that adds a
code-generation field to `Compile.Opts` sets it explicitly at every
existing entry point, that reconstruction included (P1: the mode
`.off`, the only value before a record carries one); the PR that adds
the field to the records (P3 for the mode) carries the replayed value
into the reconstruction, never a default, with a frozen-image fixture
whose mode is observable in the resulting identity.

A unit note made before a field existed has an older format version and
is refused by the dispatcher once the writers produce the new one (R2b's
rule, no default values). An AST record's version changes when a new
member is a theorem input (in `Opts` or the proof identity); a member
that is not (as 7a's `config.codegen.stackClashProtection`, the gate's
setting) leaves the version and is required by the check, which refuses
a current record lacking it by the member's name (no default value
either); a genuine record of an older lean-cc fails an earlier check
first (a source record's executable digest, a frozen record's
`noteFormat`), and is refused there. Each such PR
adds cross-path fixtures: the same unit through each record-producing
path that admits the setting, each replayed (the record-free paths as
above); a negative fixture on each path that
refuses it; and a record whose settings differ from the object's,
refused where the setting is visible to the check (the replayed
assembly, or a read-back such as D1b3b's DWARF version).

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
  assembled objects, for units with and without code; a linked IBT
  claim made only with C1c's resolved-destination evidence (every resolved
  tracked destination of the references covered by an IBT claim, those
  of every unit whose effective mode has the IBT bit, `branch` and
  `full`, checked to start with `endbr64`), and the
  environment-supplied destinations named as a premise; a final IBT bit
  forced by `-z ibt` over a link with a unit whose effective mode lacks
  the IBT bit (`none` or `return`) is reported as
  forced and not backed by that evidence, and no IBT claim is made for
  it.
- **`_FORTIFY_SOURCE`:** F3 merged, Q13 ruled and F4 merged in the
  form the ruling selects (level 3 implemented, or documented as giving
  level 2 with its diagnostic where glibc selects level 2, a directly
  selected level 3 staying refused); every
  checked entry of F2a's matrix with its check shown present and
  exercised; zero fallbacks (Testing item 7): a wrapper outside the
  matrix, or a case Q12 does not admit, is an explicit refusal. The
  design note states the exact criteria.
- **Debug information:** D1b3a, D1b3b and D1b4 (with milestone 14's `-g`
  exit); D2f; D2g for every accepted `-O` level by its actual pass set
  (a deferral of any accepted level needs a scope ruling from Kim); D2h
  (or, if milestone 8 has no inliner by then, a scope ruling); Testing
  item 5 with zero wrong values, an availability target per corpus
  (Q11 ruled (a), section 9) and zero validator rejections (Testing item 7); every
  claimed format read back; PLAN.md's compile-time target measured on
  the whole compiler with `-g` and the location validator enabled (at
  most 3× `gcc -O1` on `sqlite3.c`, equivalent stages timed over
  repeated runs), with per-pass time and peak memory reported
  alongside, the validator's among them. The design note states the
  exact criteria.
- **Reproducibility:** R1 to R4 merged, the `repro` area passing in
  CI, with the time inputs of R1 (the epoch, the mtimes of every file
  that expands `__TIMESTAMP__`, and the time zone with the zone data it
  reads) fixed or normalised on
  every path that claims identical output, and links in the
  deterministic link domain of section 1 (no `--build-id=uuid`).
- The mutants of every new trusted definition within the mutation
  harness's scope killed by named tests; trusted driver changes
  (`Driver/`, outside the harness's allowlist, docs/design/MUTATIONS.md)
  covered by named regression tests instead.

## 8. Cross-repository requests (not yet filed unless marked filed or landed)

PLAN.md requires producer changes first and a separate repin. The
coordinator files and tracks each before the PR that needs it is
scheduled; the repin is that PR's predecessor (section 5,
*Prerequisites*):

- **lean-verified-asm, CET bits:** the property note's IBT and SHSTK
  bits chosen independently by the target (IBT only, SHSTK only, both),
  for units with and without code. Needed by C1c.
- **lean-verified-asm, `notrack` targets** (Q10 ruled (b)): an
  exemption, from `Target.cetLandingPads`' address-taken rule, for code
  labels reached only through `notrack` indirect branches. The
  exemption must cover every address use of the label: a label also
  referenced in another way keeps its obligation. Explicit
  (`Target.landingPads`) and exported pads stay required. The request's
  tests are an accepted dispatch-only label and a rejected mixed-use
  one. The exemption could be a caller-supplied list, stated as an
  assumption of the check, which `IbtOk` discharges on our side.
  Alternatively, a dispatch proof for our `lea`/`cmov`/`notrack jmp`
  shape, as `Jump.table_jumps` proves the library builder's dispatch.
  That is a different thing from the generic checker's recognition: the
  checker only recognises a table word's anchor form, and still counts
  the cases as address-taken.
  The checker already parses and encodes `notrack` (pin `4bd7a3c3`). Its
  module documentation notes that a `notrack` table's cases count as
  address-taken. The SHSTK shapes below are then needed with `notrack
  jmp r11` as well as `jmp r11`. Needed by C1b.
- **lean-verified-asm, SHSTK shapes:** SHSTK acceptance of the backend's
  shapes: an intra-function `lea r11, [rip + L]; jmp r11` (the
  unconditional block branch), the conditional one
  (`lea r11, [rip + L1]; lea r10, [rip + L2]; cmov r11, r10; jmp r11`),
  `call r10`, and the references to non-entry code labels those `lea`s
  make, which its label-reference rule rejects separately; a direct
  call to a same-address PIC entry alias (`.Lv…_a`, beside the real
  entry but not in `Program.symbols`, which `syntaxIssue` rejects
  today); the large-offset frame store `[rsp + r11]` (`stRsp`, used by
  frames beyond the signed 32-bit displacement, which `mayHit` treats
  as possibly hitting the return slot), or an alternative emission the
  checker can establish; and a function-pointer initializer's word
  `label + 0` for a known entry (`entryRef` accepts only the bare
  label), or the emitter canonicalising it. Needed by C2a (and C2b for
  the initializer), whichever branch shape it uses; C2a's fixtures
  include a PIC same-unit call and a large frame with the modes
  enabled, and C2b's a file-scope function-pointer initializer.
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
  `__FILE__`, `__FILE_NAME__` and `__BASE_FILE__` in their string
  expansions, with R3's input spelling for each (`__FILE__` the
  presumed name, `#line` names included; `__FILE_NAME__` its basename,
  then mapped; `__BASE_FILE__` the primary input), keeping the presumed
  location. The rule is by expansion context: GCC 14.2.1 maps
  `__FILE_NAME__` in a string expression, but resolves `#include
  __FILE_NAME__` with the unmapped name (with `#line 1
  "/usr/include/limits.h"` and a map of `limits.h` to a missing header,
  the include still finds `limits.h`), and GCC 11 and 14 already differ
  on `#include __FILE__` (docs/TOOLCHAIN.md); R3 follows GCC 14.2.1 for
  string expansions and leaves header operands unmapped (C17 6.10.2p4,
  6.10.8.1p1), with a fixture for each.
  Needed by R3.
- **lean-c-frontend, declaration origins:** each declaration's physical
  origin (the path of its expansion-site file) in the interface the
  sidecar records. The pin's `DeclLoc.provenance` already carries the
  system-header status and, optionally (`DeclProvenance.sha256`, given
  on the built-in preprocessor's route from a file and none for the
  external preprocessor or standard input), a digest of that file, but
  only on the companion paths that annotate declarations
  (`typePreprocessed` calls `annotateProvenanceTyped`); the ordinary
  driver, `-fvcc-ast-record=` included, calls `Elab.elaborate`
  directly, so its declarations carry no digest, and R2b's
  ordinary-record handoff includes calling, or consuming the output
  of, the producer's provenance annotation; R2b consumes the digest
  where present. Not the path, so two physical headers with identical bytes and
  one presumed name are not told apart. Needed by R2b.
- **lean-c-frontend, statement positions:** positions for statements
  without an expression. Needed by D1b4.
- **lean-c-frontend, `__builtin_alloca`:** the builtin's registration
  (glibc's `alloca` macro expands to it, and the pinned frontend
  refuses it in elaboration, section 2), and its repin. Milestone 9's
  request (lean-c-frontend#365, required for 7c; 7b's #219 prerequisite is
  already in the pin through #749's bump, cd0ea7c50, and pre-7b-3 runs
  its checks and trusted text on that pin without this repin), landed in the frontend as 0a61b58d
  (PR #377: `Builtin.alloca (align max)`, and a `--reject=alloca`
  profile class that the driver passes from the repin until 7c); the
  remaining wait is the first consumer pin containing it. #365's registration is a
  predecessor of the `alloca` source admission PR (7c in
  docs/design/VLA.md); the pin and its compatibility handling are
  predecessors of 7b, S2b and P4 as well, since 7b needs
  the #386 marker, whose commit descends from 0a61b58d: the first pin
  containing #365, at the latest pre-7b-5's, carries 7c-0's native-node
  compatibility and interim refusals (in the bodies the intake checks;
  #880's unchecked `sharedFunctions` bodies excepted) before 7b (and so before S2b and
  P4), #219 (95117f83) being already in the pin since #749's bump,
  whose checks pre-7b-3 runs without a repin (VLA admission and S2b can
  still precede the `alloca` source admission).
- **lean-c-frontend, an erased `sizeof` operand bound:** a marker that
  survives elaboration and serialisation, recording that a variably
  modified type name was erased from a `sizeof` operand whose own type
  is not a variable length array type (a pointer result such as
  `sizeof(int (*)[++n])` included; VLA.md section 3.4), and, by
  lean-c-frontend #403 (a second capability, so that a #386-only
  document is refused), from a folded array dimension, either by a
  serialised marker the slice refuses or by the producer refusing the
  construct before folding (#403's choice; the second capability is
  required in both cases); both producer
  changes are prerequisites of 7b, so the construct is kept out on the
  source path (by the slice's marker refusal, or by the producer's own
  diagnostic if #403 refuses before folding) and on the frozen path (by
  the marker refusal, or by the capability check for a #386-only
  document; frozen intake then refuses every input from an
  older, pre-marker producer, since one can erase the only VLA-related
  construct); the request includes a capability visible on every
  document, marked or not: an AST format version bump with the marker,
  or a mandatory document-level capability field (a further optional
  field at format version 1 would not tell a new unmarked document from
  an old one that erased the bound); with its consumer repin, a predecessor of
  milestone 9's 7b (docs/design/VLA.md section 3.4). This is
  lean-c-frontend #386 (merged; in lvcc's pin since `a467f1b8`, PR #978), which takes the second option: a
  mandatory document-level `"capabilities": [...]` field containing
  `"sizeof-erased-vm"`, with the AST format version unchanged, and the
  per-node marker on the `sizeof` and `_Alignof` nodes whose variably
  modified bound was erased (the frontend is also auditing `typeof`,
  `_Generic`, `__builtin_types_compatible_p`, `offsetof` and compound
  literals for the same erasure; it reports that GCC 11 and 14 never
  evaluate the erased bound). For `sizeof`, C17 6.7.6.2p5 makes the
  erased bound's evaluation optional, so the refusal is conservative;
  for `_Alignof`, 6.5.3.4p3 leaves the operand unevaluated, and
  `_Generic` (6.5.1.1p3) and the GNU operators have their own rules, so
  for them the refusal is conservative on its own terms, not by
  6.7.6.2p5.
- **lean-c-frontend, optional:** `__builtin_FILE()`.

## 9. Open questions (for the coordinator, and Kim where marked)

- **Q1 (Kim): what reaching the failure call is.** Options (a) and (b)
  change `Correctness.lean`'s `foreignSyms` (or a definition it names)
  so that a foreign component of a protected link must define
  `__stack_chk_fail` when the source does not already import it (and
  reconcile the two when it does), and each also fixes how a source
  declaration or definition of the name is treated without breaking
  the totality statements (explicit premises, or the name reserved in
  the admission predicate, section 3); (c) does not. (a) and (b) also
  add the helper's name to the placement and checked-link interfaces,
  its prototype to the image check, and a target-side contract premise
  with its zero-argument ABI and provider contract (section 3); (c) references no helper and adds neither. (a) An external call of
  `__stack_chk_fail`, whose contract says the environment ends the process
  as `abort` does (abnormal termination), after an attempt to write its
  message whose delivered bytes may be none (standard error closed);
  the attempt is a fact about the pinned glibc path, and the existing
  `abort` event records the abnormal termination and any output
  delivered (C17 7.22.4.1p2 gives `abort` no diagnostic-write event); the contract assumes the supported C library and that
  no signal handler runs during `__stack_chk_fail`: `SIGABRT` has its
  default disposition, and the diagnostic write delivers no caught
  signal (with standard error a pipe whose reader has closed, the
  installed glibc's write raises `SIGPIPE`: if it is delivered, it runs
  a handler if one is installed, with the default disposition ends the
  process by `SIGPIPE`, and if ignored (`SIG_IGN`, C17 7.14.1.1p2)
  leaves the write failing with `EPIPE` and the process ending by
  `SIGABRT`; if `SIGPIPE` is blocked, the write fails with `EPIPE` and
  the process ends by `SIGABRT`; POSIX `write` gives the failed write
  and `EPIPE`, while whether a blocked `SIGPIPE` stays pending (with an
  ignore disposition POSIX leaves it unspecified) is the observation on
  the pinned Linux host, where it stayed pending). Either signal is abnormal termination, so a harness that
  asserts the exact signal fixes both `SIGPIPE`'s disposition and the
  mask. C17 7.14.1.1p2–3 (a caught signal invokes its
  handler, and what follows if the handler returns) and 7.22.4.1p2 (for
  the `SIGABRT` handler that does not return): a caught signal runs
  a handler, which may call into compiled code before returning, or not
  return. Stated as an environment assumption that narrows the
  environment (a program that installs a handler for `SIGABRT` or for a
  signal the diagnostic path may raise is outside the failure-edge
  outcome); the outcome is abnormal termination, recorded by the
  existing `abort` event whichever default-disposition signal ends the
  process; with the progress and run-time
  resource premises of section 3. (b) A new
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
- **Q3: plain `-fstack-protector`.** (a) Protect the `-strong`
  selection, as P3 defines it (section 5; the one definition, its
  memory-class aggregate-return case included), which covers GCC's
  plain selection on the frontend's source domain when GCC is compared
  with inlining off, as P3 makes the comparison (with inlining, GCC also
  protects a caller into which it inlines a selected body, which P3
  selects once milestone 8's inliner exists). GCC 11.5's selection, at
  its default `ssp-buffer-size` of 8, protects functions with character
  arrays of at least 8 bytes, `alloca`, or a stack-allocated VLA of any
  element type (`int f(int n) { volatile int a[n]; ... }` gets a canary
  at `-O2`, C17 6.7.6.2p4–5; P4 covers VLA admission), counting stack allocations,
  with a recursive rule over aggregate members that also selects, at
  `-O0`, a volatile automatic `struct { int x; char a[]; }` (a flexible
  array member, C17 6.7.2.1p18), and honours a `stack_protect`
  attribute, which the frontend does not have. With GCC's `__SSP__=1`;
  (b) implement GCC's selection; (c) refuse. Recommendation: (a).
  *Ruled (a)* (coordinator, 25 Dec). P3's docs/DRIVER.md entry states
  the rule directly: plain `-fstack-protector` protects the `-strong`
  selection. It is a superset of GCC's plain selection for ordinary
  sources compared with inlining off. That comparison excludes
  attributes that change protection (`stack_protect`, which the
  frontend accepts and ignores with a warning) or force inlining
  (`always_inline`, which GCC honours under `-fno-inline` and `-O0`).
- **Q4 (Kim): the level of the CET guarantee.** (a) The structural
  predicates (`IbtOk`, `ShstkOk`, the latter over covered entries and
  activations) proved of every emitted object's model (`ShstkOk` under
  the premises of section 3, and for every object `compileObj`
  produces), the object's bits
  read back and checked against them, the foreign targets of callbacks
  stated as the foreign code's obligation, and no model of enforcement;
  (b) also an IBT tracker and a shadow stack in the target semantics,
  with a theorem that covered executions of our code never raise a
  control-protection fault. Recommendation: (a) for this milestone.
- **Q5: the protector in a freestanding link.** (a) Refuse (the driver's
  startup sets no `%fs`, so the canary read would fault); (b) have the
  startup set up a minimal thread control block with a canary.
  Recommendation: (a). *Ruled (a)* (coordinator, 25 Dec): the
  protector is refused in a freestanding link.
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
  *Settled (a)* by S1b2 (#854), which ended it with the semantic
  statement.
  Recommendation: (a): the criterion is not itself the guarantee, and
  the classifier it relies on is checked against Kraken only in S1b1.
- **Q8 (Kim): known object sizes.** (a) A trusted rule giving the known
  size where the object is known (F0), which changes the source model's
  result from "unknown" to GCC's where GCC folds; no admitted program
  changes, since a source call of the builtin is refused today
  (`slice.builtin`) until F1 admits it; (b) keep
  "unknown" everywhere, so `_FORTIFY_SOURCE` compiles but its size-based
  capacity comparisons do not fire (except in the wrappers that convert
  the sentinel into an element bound, F2a's inventory giving the
  complete list, `poll`, `ppoll` and `fgetws` included;
  those that change an otherwise-defined outcome are `swprintf`,
  `vswprintf`, `mbsrtowcs`, `mbstowcs`, `mbsnrtowcs`, `poll` and `ppoll`
  (under their extension contracts), and the changed returns of the
  `fgets` and `fgetws` routes; the level-2 format checks still
  apply; under GCC an unknown size routes `fread`'s wrapper to the
  unchecked function, losing its arithmetic guard, but under the
  pinned frontend's `__builtin_constant_p` elaboration the wrapper
  still reaches `__fread_chk` and keeps it, section 3), documented.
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
  (c) leave fortify off. (These are the defaults for bare `-O` levels:
  under (a), the accepted flags that change the set, such as
  `-O2 -fno-inline`, which GCC 11.5 gives `__NO_INLINE__`, are part of
  the preprocessing identity, recorded and replayed, or refused.)
  Recommendation: (a), checked against the corpus first.
- **Q10: IBT and the indirect block branches.** (a) `endbr64` at every
  block label and trampoline (4 bytes each; what the companion's checker
  already accepts); (b) `notrack jmp` for the block branches, exempt from
  tracking only when the process enables `notrack`; (c) direct branches,
  which needs the object model to accept layout-dependent branch sizes.
  Recommendation: (a). *Ruled (b)* (coordinator, 25 Dec). Under (a),
  every block entry would be a valid landing address for a tracked
  indirect branch, which weakens IBT within a function. Under (b) there
  is no `endbr64` inside a function body. This is GCC's default policy
  for its switch jump tables under `-fcf-protection` (checked with GCC
  11.5 and 14.2.1 on the build hosts; GCC's `-mcet-switch` instead
  tracks them). `endbr64` goes only at function entries and at the
  targets of tracked transfers (C1a). The companion's landing-pad check needs a change for
  it (section 8, *lean-verified-asm, `notrack` targets*). (c) stays the
  long-term improvement.
- **Q11 (Kim): the claimed DWARF subset and the availability target.**
  (a) Registers, `%rsp`-relative slots and pieces, for the active frame,
  validated at every instruction boundary of each range, with no
  CFA-relative forms, and an availability target per corpus program set
  when D2f has measured `-O0`; (b) also CFA-relative forms and caller
  frames, which would need the CFI rows verified first.
  Recommendation: (a). *Ruled (a)* (coordinator ruling, 20 Dec): D2
  claims registers, `%rsp`-relative slots and pieces for the active
  frame only, validated at every instruction boundary of each range,
  with no CFA-relative forms; the availability target per corpus program
  is set once D2f has measured `-O0`. CFA-relative forms and caller
  frames are a later extension, after the CFI rows are verified.
- **Q12 (Kim): fortify checks that abort calls C17 defines.** glibc's
  checks abort some calls C17 defines (section 3's examples: `snprintf`
  or `vsnprintf` with a bound larger than the known size whose output
  fits, `fread` with a request larger than the known size though the
  stream holds less, `swprintf` with a bound above
  `SIZE_MAX / sizeof(wchar_t)` into an unknown-size object, `mbsrtowcs`,
  `mbstowcs` (C17) and `mbsnrtowcs` (POSIX, XSH `mbsnrtowcs`, under its POSIX contract)
  with a request above the bound their checked arm derives the same
  way, `poll` with a count above the checker's bound (POSIX.1-2017 specifies
  `EINVAL` above `{OPEN_MAX}`) and `ppoll` likewise (not in POSIX.1-2017:
  its contract is Linux's, `EINVAL` above `RLIMIT_NOFILE`, docs/SOURCES.md);
  the observed Linux syscalls use the low 32 bits of the count, the checked `fgets` and `fgetws`
  routes, whose changed return and writes at `n == 1` replace a defined
  result rather than abort, and `%n`
  through a format glibc judges writable, at level 2); F2a lists them all, per wrapper, and the question is put with
  that list. (a) Admit them as decision-72 exceptions, each with its row
  in docs/C-SEMANTICS.md and the exact changed outcome in its contract
  (the abort condition for a case that aborts; the return value and
  writes for one that does not); (b) keep fortification
  off for the affected functions by not admitting their wrappers (the
  unit is refused when it calls one under `_FORTIFY_SOURCE`); (c) leave
  fortify off. Recommendation: (a), since a user who asks for
  `_FORTIFY_SOURCE` asks for glibc's checks, with each case listed.
- **Q13 (Kim): `_FORTIFY_SOURCE=3`.** Once glibc's outer fortification
  gate is open (`__OPTIMIZE__` defined with a positive value, the
  installed `features.h` testing `__OPTIMIZE__ > 0`: with the default
  predefined macros, `-O0` gives level 0; `-O0 -D__OPTIMIZE__=1` opens
  the gate; `-D__OPTIMIZE__=0` leaves it closed),
  level 3 needs its version check to see GCC 12 or later (or Clang 9);
  on the pinned frontend's route that means advertising GCC 12, which
  changes the header constructs the frontend receives, and its dynamic object sizes need run-time size information
  F0 does not give. (a) F4: raise the advertised version and give the
  dynamic form run-time sizes, with their own TRUSTED changes; (b)
  document level 3 as giving level 2 under the pinned frontend when the
  outer gate is open and glibc selects level 2 (and level 0 when the gate is not open), with a diagnostic, lifting F3's refusal of that downgrade only (a TRUSTED change of acceptance on the replayed path), keeping F3's refusal of an effective level 3 that glibc selects directly (as under `-D__GNUC__=12`), and close the milestone on levels 1 and 2. Recommendation:
  (b) for this milestone, with (a) tracked.
