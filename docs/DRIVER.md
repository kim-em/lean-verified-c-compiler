# The `lean-cc` driver

`lean-cc` is a GCC-compatible driver, meant to be used as `CC=lean-cc` in
ordinary Make, Autoconf, CMake and Meson builds (PLAN.md, *The compiler*,
*Driver*; milestone 5). This document lists what it accepts, what it
rejects and why, how each step of a build is carried out, and how it is
tested.

The driver is part of the trusted base (`docs/TRUST.md`).

## The rule

A flag that does not affect the semantics of the generated code is
accepted. A flag that would change semantics is rejected, with a
diagnostic that names it and gives the reason. One kind of accepted
flag qualifies this: the layout requests `-ffunction-sections` and
`-fdata-sections`, which change no C rule but can change, under GCC,
observations that depend on where objects are placed (C17 6.5.9p6), and
which this backend accepts and leaves its layout unchanged for
(*Code-generation settings*). `-fstack-clash-protection` is a hardening
option whose guarantee every compile gives (below). (A separate rule,
that an accepted setting is carried out, has two documented exceptions,
the layout requests and `-fno-unwind-tables` with
`-fno-asynchronous-unwind-tables`, which ask for less than the backend
gives: *Code-generation settings*.) Nothing is silently
dropped: an accepted flag is *recorded*, either in the code-generation
settings the backend reads (`Driver.Codegen`) or by forwarding it to the
host steps it concerns, and usually both.

Rejections have one of these reasons, each with its own message:

| Reason | Examples |
|---|---|
| changes the meaning of programs | `-fwrapv`, `-ftrapv`, `-fno-strict-overflow`, `-fno-delete-null-pointer-checks`, `-fgnu89-inline`, `-fms-extensions`, `-fopenmp`, `-fmerge-all-constants`, `-fkeep-inline-functions` (GCC would emit unused system-header inline functions that the intake prunes, whose calls could change a hidden symbol's binding: #245, `Driver.prunedEmittedRef`) |
| changes the floating-point profile (docs/design/FLOATS.md: IEEE 754 arithmetic with the default MXCSR control bits, the C library's `math_errhandling`; not Annex F conformance) | `-ffast-math` and the component flags that change the profile (`-funsafe-math-optimizations`, `-ffinite-math-only`, `-fno-signed-zeros`, `-fno-trapping-math`, `-fassociative-math`, `-freciprocal-math`, `-fcx-limited-range`, `-fno-math-errno`; `-fexcess-precision=fast` is accepted), `-Ofast` (its own message: it enables `-ffast-math`), `-frounding-math`, `-fsignaling-nans` |
| changes the ABI or type representation | `-funsigned-char`, `-fshort-enums`, `-fshort-wchar`, `-fpack-struct`, `-m32`, `-mx32`, `-mno-red-zone`, `-mabi=ms`, `-mcmodel=large`, `-mlong-double-64` |
| beyond the baseline x86-64 target (`docs/PROFILE.md`, *CPU features*) | `-march=` other than `x86-64`, `-mavx2`, `-msse4.2`, `-mpopcnt` |
| asked of the driver, not the linker | `-Wl,-shared`, `-Xlinker -shared` and the linker's other spellings of a shared request (a shared object is linked by the driver's own `-shared`, which adds its linker flags and checks the library, *Shared objects* below) |
| arrives in a later milestone | `-fstack-protector*`, `-fcf-protection`, `-mshstk` (milestone 11: accepting a hardening option now would silently drop the protection; `-fstack-clash-protection`, whose guarantee every compile gives, is accepted, below); `-ftls-model=` (milestone 9); `-gsplit-dwarf` |
| not modelled, and no milestone plans it | `-static-pie` (a hosted static PIE relocates itself before `main`, through the C library's startup, which nothing models; docs/design/CODE-MODELS.md section 6); `-symbolic` (the SVR4 driver spelling of symbolic binding, which GCC turns into a linker option only on some targets, none on GNU/Linux; libraries' checked local binding is a separate policy, 6b's GNU ld `-Bsymbolic-functions` link) |
| instrumentation not provided | `-fsanitize=`, `-fprofile-*`, `-fprofile-arcs`, `--coverage`, `-pg`, `-finstrument-functions` |
| dialect outside `lean-c-frontend`'s | `-ansi`, `-std=c89`, `-std=c++17`, `-traditional-cpp`, `-x c++`, `-x c-header`, C++/Fortran/… source suffixes |
| forwarded to the preprocessor, of an option the frontend reads (a completeness limit: lean-c-frontend would not see it, and GCC may or may not act on it, as its preprocessing is or is not part of its compile) | `-Wp,-fcommon`, `-Wp,-fno-common`, `-Xpreprocessor -fcommon`, `-Xpreprocessor -fno-common` (give the flag on the command line) |
| C23, with C input (*Dialect* below) | `-std=c2x`, `-std=c23`, `-std=gnu2x`, `-std=gnu23`, directly or forwarded (`-Wp,-std=c23`, `-Xpreprocessor -std=c23`) |
| unknown | any other option: *rejected because it may change semantics* |

The requests for what the compiler already does are accepted: for
example `-fno-common` (the default; `-fcommon` is accepted too, and
makes the eligible external tentative definitions common symbols (not
one an effective `nocommon` keeps ordinary, by the declaration-order rule
of docs/design/COMMONS.md, nor one of a `const` type, or an array of
`const` elements, which the intake refuses, `slice.const-common`), each admitted common definition emitted
as a `.comm` request: docs/C-SEMANTICS.md, *Common symbols*; docs/design/COMMONS.md;
the last of the two given wins, and the unit record keeps it with the
preprocessor arguments, so a replay from the records compiles each unit
under its own, and `--check-image … --c-unit` and `--emit-c-unit` take
it for the units they compile; forwarded to the preprocessor, `-Wp,` or
`-Xpreprocessor`, either is refused, in the table above),
`-fno-strict-aliasing` (the compiler never exploits
type-based aliasing), `-fno-stack-protector`, `-fcf-protection=none`,
`-fsigned-char`, `-ffp-contract=off`, `-mno-avx`, `-march=x86-64`.

**`-fstack-clash-protection`: the guarantee every compile gives
(milestone 11, S1b2, which ends the temporary exception of decision 62:b
of 2026-12-17; docs/TRUST.md, *The finite stack*).** `leanc` passes it
(`v4.37.0` and `v4.38.0-rc1` on x86-64 Linux; *Lean's Lake*, below), and
`lean-cc` accepts it and records it (`Codegen.stackClashProtection`). It
changes no code: every compiled prologue grows its frame in steps of at
most `guardSize` (4096 bytes, `Backend/X64/Frame.lean`), each probed at
once, so the assembly is the same with `-fstack-clash-protection`, with
`-fno-stack-clash-protection` and with neither, but for the unit note,
which records the setting (`tests/driver/flags.sh`).
The flag's guarantee, that the probes never skip the guard page the
stack premise assumes (PLAN.md, *Hardening options*), is a theorem about
every unit the verified backend compiles, whatever the setting:
`Main.StackFrontierStatement` (`VerifiedCCSpec/Hardening.lean`), proved
as `compile_stackFrontier` (`Main/Hardening.lean`). At every state at an
instruction of a compiled code section placed and runnable in the image,
with the memory canonical (nothing mapped at or above `2 ^ 47`, the
stack's `top` at most `2 ^ 47`), `%rsp` in `[stackLo, top]` and the
guard (at least 4096 bytes) unmapped in that state's memory, a step to a
running state that moves `%rsp` below `stackLo` leaves it in the guard,
where the next instruction, the probe, is ours, has a step to the
guard fault, and faults on every step (the full
list of premises is in `VerifiedCCSpec/Hardening.lean`). Its domain is the static frames of
today's slice (emission has no dynamic allocation); the dynamic ones
(variable-length arrays, `alloca`) come with milestone 11's S2.

**The dynamic-allocation gate under `-fstack-clash-protection`
(milestone 9, 7a; docs/design/HARDENING.md section 5, S2a).** The
guarantee's domain is static frames until milestone 11's S2b, so a unit
with a dynamic allocation compiled under the flag is refused by a driver
gate (`CUnit.dynAllocGate`; trusted driver code, not a refusal of
`compileObj`'s, so the totality statements and `Correctness.lean` are
unchanged): one with a variable length array's allocation
(`Stmt.vlaAlloc`) or a `__builtin_alloca` call in the form the semantics
recognises (`IsAlloca`: lean-c-frontend#365's own node,
`Builtin.alloca none none`), anywhere in it (`VerifiedCC.C.hasDynAlloc`,
`VerifiedCCSpec/C/Vla.lean`). The effective setting (the last
of `-f[no-]stack-clash-protection`) is recorded in both unit notes, the
source unit's (`UnitRecord.Record.stackClash`, field `stack-clash` of
`vcc-unit-10`) and the frozen one's (`FrozenNote.stackClash`, of
`vcc-unit-frozen-3`), and in the AST record
(`config.codegen.stackClashProtection`), so that every path re-runs the
gate from the setting it compiles or replays under: `-S` and `-c`
(`compileToAsm`), `--emit-c-unit` (`CUnit.compileC`, which takes the
flags), the frozen compile (`Frozen.compile`, `--compile-frozen` takes
the flags), the replay of a source unit's note (`CUnit.compileRecorded`,
under `replayDriverOptions`: the checked link and `--check-image`), the
check of explicit `--c-unit`s (`CUnit.compileCSrc`, under the
`--check-image` flags given), and the replay of an AST record
(`AstRecord.checkSource` and `checkFrozen`, under
`config.codegen.stackClashProtection`, which the object's note must
match: `--check-ast-record`, and the frozen units' replays of the checked
link, `-fvcc-frozen-record=`, and of `--check-image`, `--ast-record=`,
through `CheckImage.replaySidecar`). A note of an earlier format, which
has no field for the setting (`vcc-unit-5`, `vcc-unit-frozen-2`), is
refused by name on every path that decodes the note for replay, and a
current-format note lacking the field is malformed and refused as such,
so no unit is replayed without the gate's setting (an unchecked hosted
link only inventories the notes, and gives no guarantee). The gate is vacuous for every body compiled
today: the driver profile's VLA refusal (`Driver.frontendProfile`), the
intake's `slice.vla` and the frontend's refusal of `__builtin_alloca`
(`unsupported.builtin`) keep every dynamic allocation out of them. One
kind of unit reaches it (#880): a unit with a VLA in an inline
definition of `sharedFunctions` (an inline definition whose symbol
another identifier defines), which neither the frozen intake nor the
replay of a supplied AST record of either producer checks (the source
record's replay does not reapply the elaborator's profile), frozen
compilation being the route that writes one today (a
supplied frozen AST could carry a `Builtin.alloca none none` node there
too, which the profile refuses in an elaborated unit, `profile.alloca`); neither the semantics
nor the lowering reads that body, so nothing dynamic is compiled, and
the gate refuses such a unit under the flag all the same. Milestone 9's
admission PR (7b) lifts those refusals, keeps the gate and adds the
no-dynamic-allocation premise (`¬ hasDynAlloc`) to the C-level static
theorems (and a no-dynamic-frame premise, connected through lowering,
to `emit_stackProbed`, which has no C AST).

### The profile

Each unit is compiled under a profile: its edition of C, and the choices
the standard leaves to the implementation that GCC makes selectable by
flags (`C.Profile`, `Compile.Opts.profile`, set from `Codegen.profile`;
docs/C-SEMANTICS.md, *Linking*, *The profile of each unit*). The main
theorems relate each unit to its source semantics under that profile
(`Main.srcOf`). The edition (`std`) is, for a source compile, the one `-std=` selects
(a frozen unit's is its manifest dialect's, *Frozen units*; *Dialect* below): `c99` for the C99 modes, `c17` for the C11, C17 and
C18 modes and without `-std=`. The trailing-array level (`flexArrays`)
is the last `-fstrict-flex-arrays` spelling's, 0 with none (below), and
is the one field a checked link's units must share. Each of the five
choice fields has one value today, the most defined one the semantics supports, so a flag
either selects it or requests a less defined semantics, which the
compiler meets by refinement: the output is one of the behaviours the
requested semantics allows.

| Flags | Field | Requested | Compiled under |
|---|---|---|---|
| `-fno-strict-aliasing` | `aliasing` | effective types not enforced | the same (`unchecked`) |
| `-fstrict-aliasing` (GCC's default from `-O2`) | `aliasing` | 6.5p7 may be assumed | the stricter `unchecked`, sound by refinement |
| `-ffp-contract=off` | `fpContract` | no contraction | the same (`off`) |
| `-ffp-contract=on` | `fpContract` | contraction within an expression (6.5p8) from GCC 14; GCC 11 to 13, the baseline's 11.5 among them, treat `on` as `off` | `off`: the same as GCC 11 to 13, the stricter choice for GCC 14 on, sound by refinement |
| `-ffp-contract=fast` | `fpContract` | contraction also across statements (more than 6.5p8 allows) | the stricter `off`, sound by refinement |
| `-fno-finite-loops` | `loops` | loops kept | the same (`preserved`) |
| `-ffinite-loops` | `loops` | a loop with an exit may be assumed to take it, whatever its controlling expression (more than 6.8.5p6 allows) | the stricter `preserved`, sound by refinement |
| `-fno-wrapv`, `-fno-trapv`, `-fstrict-overflow` | `overflow` | signed overflow undefined | the same (`undefined`) |
| `-fwrapv` | `overflow` | signed `+`, `-`, `*` wrap | rejected: `overflow` has no `wraps` value yet |
| `-ftrapv` | `overflow` | signed `+`, `-`, `*` trap on overflow | rejected: no value of `overflow` traps |
| `-fwrapv-pointer` | none | pointer addition and subtraction wrap around the address space | rejected: no profile field covers it |
| `-fno-strict-overflow` | `overflow` and pointers | both `-fwrapv` and `-fwrapv-pointer` | rejected, as both are |
| `-fstrict-flex-arrays=0`, `=1`, `=2` or `=3` (these four spellings exactly), `-fstrict-flex-arrays` (3), `-fno-strict-flex-arrays` (0) | `flexArrays` | which trailing array members are flexible-like (GCC's levels; 0 without a flag) | the same level, which only the link's well-formedness reads yet, one level per link (the trailing-array rules come with S2a; docs/design/SUBOBJECT-PTR.md, section 3.8); the last spelling wins, any other spelling is refused, even one GCC reads as a level (`=03`, `=0x3`), and the flag is not passed to the host's GCC |

`-fno-wrapv-pointer` is accepted as a default: it keeps GCC's assumption
that pointer addition and subtraction do not wrap around the address
space, which holds in the semantics (an address past the address space
has no object); it selects no profile field.

`restrict` has no flag: GCC always exploits it, and the semantics
ignores it (`Restrict.ignored`), which is more defined. The replay of a
unit record, in a checked link and in the record-only standalone check,
compiles under the profile of the dialect the unit record carries, at
the trailing-array level it carries (`CUnit.replayDriverOptions`); the
standalone check's explicit sources (`--c-unit=`) compile under its
own command line's `-std=` and level, one setting for all of them (level
0 without the flag); the choice fields need no record, each having one
value. An AST record's profile names the edition and
the level too, and its check refuses one that is not the unit record's
(a frozen unit's level is 0, *Frozen units*).

The catalogue of single-word flags is `Driver/Flags.lean` (`classify`);
the rest of the command line is parsed in `Driver/Args.lean` (`parse`).

## Accepted flags

**Modes and outputs.** `-c`, `-S`, `-E` (precedence `-E` over `-S` over
`-c`, whatever the order), `-o FILE`/`-oFILE` (the last wins), `-x LANG`
(`c`, `cpp-output`, `assembler`, `assembler-with-cpp`, `none`; it applies
to later inputs), `-` for standard input (with `-E`, or with `-x`, as in
GCC), `-pipe` (no effect), `-save-temps`, `-save-temps=cwd|obj|object`
(the saved files are named as GCC 11 names them: `OUT` without its suffix
with `-c`/`-S`; when linking, `OUT-STEM`, where `OUT` is the output
without a final `.exe` (`a` without `-o`), except that a single input whose
stem is `OUT`'s file name gets `OUT` alone: `main.S -o sub/main` and `-o
sub/main.exe` save `sub/main.s`, but `x.S -o sub/x.o` saves
`sub/x.o-x.s`. An explicit `-save-temps=cwd` gives the same names in the
current directory (`-c -save-temps=cwd x.S -o sub/z.o` saves `z.s`), and
the host steps get the form given; a bare `-save-temps` does not override
an earlier `=cwd` or `=obj`, as in GCC).

**Inputs.** `.c`, `.i`, `.s`, `.S`, objects, archives and shared objects,
any number, in link order. An input that does not exist is an error
before the build's plan runs (the PIE probe and a link's record pre-scan
may come first; `-###` reads no input), and an output named by `-o`
that is also an input is refused (`input file 'X' is the same as output
file`; `Driver.checkOutputNotInput` has the comparison: by real path, a
name that does not resolve by its spelling, and never for `-o -` or `-o
/dev/null`, as GCC's). Beyond that a
build does what its command line says, as GCC does (but for the AST
record of `-fvcc-ast-record=`, whose destination has its own rules,
docs/LVCC-COMPILE.md: it replaces only a file that begins with the
record prefix, a record or a truncated one, and not one whose contents
the compile read): a write over another
of its inputs (`-c -save-temps a.S a.s`, which GCC carries out by
overwriting `a.s`), over a header an input includes, or over a file ld
reads is not refused, and for that the driver does not follow which
files a linker script makes ld read or write (an input a script brings
in is still subject to the record checks after the link, *Checking
separate links*, within their reach: a unit the pre-scan did not see,
whose note reaches the output, refuses the final link; a shared
library a script brings in is foreign whatever records it carries, as
a named one is, PIC PR 6c). One difference from GCC is deliberate: a link without `-o`
does not leave the name to ld, so a linker script's `OUTPUT(name)`,
which GCC's link would follow, does not move the output away from the
file the driver reads: an unstaged link is given `-o a.out` explicitly
(`Driver.defaultLinkOut`), a staged one the staging path (published as
`a.out`), and `-###` shows `-o a.out`. To a pure linker query
(`-Wl,--version`) `defaultLinkOut` adds no `-o a.out` (a user's `-o` is
kept): a query of foreign objects alone, such as Meson's probe, runs
gcc's own line. A second deliberate difference: a final link with
recorded units given an option after which ld writes no output (the
queries `--version` and `--help`, and `--target-help` and
`--print-sysroot`, either dash; `Driver.ldNoOutputNames`) that passes
the checks made before the link (a staged link's own, *Staging*, among
them), and whose link step then succeeds (ld can still fail on another
option, which is then the error), fails after ld has answered (`the
linker wrote no output`; `Driver.linkProduced`), where GCC exits 0: a
query is not a link, and nothing it would publish has been checked. It
publishes no image: a staged link leaves the file `-o` names as it was
(but for the other outputs the user names, as *Staging* says). This holds
whether or not the check takes the link (staged, or in place outside its
scope, `-Wl,-z,lazy` say), with one exception in place: when a
dependency file is the output (by its name, the user's `-MF` or the
default one, `-MD x.S -o app.d`, or as another name of it, a symbolic
link; not `/dev/null`) and is written there (not when it is also a kept
object, *Dependency files*), its rule as *Dependency files* says, that
write's changed stamp is taken for the link's output (not for an output
named `-`, #634), which is then read for records as a written output is (*Checking
separate links*; so is any other write there before the link, an
assembler listing `-Wa,-al=app` say); a partial link
(`-r`) is not affected, and under `-fvcc-require-image-check` a link
outside the scope is refused before ld runs. When `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` is set, compiling or checking C through
lean-c-frontend (`-c`, `-S`, linking, `-fsyntax-only`, `--emit-c-unit`,
`--check-image --c-unit`) is refused while either is set, to any value
(an empty one too, with which GCC fails to open the empty name; issue
#65), because the frontend's host preprocessor would write that file
outside any plan; the host-only modes (`-E`, `-M`, `-MM` on a `.c`
file) run gcc with them, as GCC does, and a recorded unit's replay
clears them.

**Preprocessor.** `-I`, `-D`, `-U` (joined or separate), `-include`,
`-imacros`, `-isystem`, `-iquote`, `-idirafter`, `-iprefix`,
`-iwithprefix`, `-iwithprefixbefore`, `-isysroot`, `-imultilib`,
`-nostdinc`, `-undef`, `-trigraphs`, `-Wp,…`, `-Xpreprocessor` (read as
described under *Forwarded options*); the output options `-dM`, `-dD`,
`-dN`, `-dI`, `-dU`, `-C`, `-CC`, `-P`, `-H`, with `-E`, and, as with GCC,
wherever the host gcc preprocesses the user's assembly (`gcc -S -P x.S`
writes no line markers, `gcc -c -H x.S` reports the include tree); for
compiled C, `-H` (and, for a saved `.i`, `-P`, `-C`, `-CC`) reach its host
side pass (*Dependency files*; the frontend's own preprocessing does not
read them), while the dumps (`-d…`) do not (GCC keeps them out of the
`-E` pass that writes its saved `.i`). When lean-c-frontend compiles or checks C (`-c`,
`-S`, linking, `-fsyntax-only`, `--check-image --c-unit`), an operand
of `-D` or `-U` with a newline or carriage return is refused: gcc's
preprocessor reads the operand as lines, and lean-c-frontend does not,
so the two can read it differently (the coordinator, on #187's
twenty-fourth review). The first such operand on the command line is
named. The refusal also applies when a checked link replays a unit's
recorded options, so an object or archive member that an older lean-cc
compiled with such an operand (in a `-D` comment, say) no longer links
checked: rebuild it with single-line operands. The host-only modes,
`-E`, `-M` and `-MM` on a `.c` file, pass the operand to gcc, which
reads it as it does. In the same modes, and with the same replay, an
operand of `-D` or `-U` that holds a delimited (`\u{...}`) or named
(`\N{...}`) universal character name anywhere, in the name or the value,
is refused (`delimitedUcnOperand?`): in a GNU dialect lean-c-frontend
reads a delimited one in a macro's name, while lean-cc's own reading of
the name knows only `\uXXXX` and `\UXXXXXXXX`, so a `-U` could leave the
`-D`'s macro defined; lean-c-frontend refuses a named one in an
identifier. The refusal is checked before the other macro-operand
checks.

**Dependency files.** `-M`, `-MM`, `-MD`, `-MMD`, `-MF`, `-MT`, `-MQ`,
`-MP`, `-MG`, with escaping as GCC's (spaces, `$`, `#`). Names follow
GCC 11: with `-MD`/`-MMD` the file is `OUT.d` for `-o OUT` (the suffix
from the last `.` of its file name replaced; when that is the output
itself, as in `-MD x.c -o .d`, the result is GCC's: a link keeps its
output (`Driver.depNamesLinkOutput` has the cases), `-c` the object and
`-S` the dependency file. In a staged
link, and an unstaged one that writes an output, the driver does not
write the dependency file there (`Driver.depNamesLinkOutput`), so a
staged link that fails leaves an earlier file of that name as it was, while an unstaged one, outside the
check's scope, is ld's, which may remove it, as with gcc), else `STEM.d`, or `a-STEM.d` when linking without `-o`; the
target is `OUT` (with `-c`, `-S` or linking), else `STEM.o`; with `-M` or
`-MM`, which select dependency output whatever else is asked
(`-MM -c -MD x.c -o all.d`), the target is `STEM.o`, as GCC's. When
linking without `-o` (also with `-M`/`-MM`, as GCC 11 and 13 name it:
`-M -MD t.c` writes `a-t.d`), a single input whose stem is `a` gets `a`
alone, as `a.out`'s auxiliary files do: `-MD a.c` writes `a.d` and
`-save-temps a.c` keeps `a.i`, while `-MD a.c b.c` writes `a-a.d`. All of
these read the options with their operands (`-MT -MFx` is the target
`-MFx`, not a file). A `-MF`,
`-MT` or `-MQ` given through `-Wp,` or `-Xpreprocessor` counts as the
user's own, so no default is added beside it. Under `-E`, standard
input's default target is `-`, as GCC's. For compiled C, the dependency file
is written from the files that lean-c-frontend's built-in preprocessor
read when it preprocessed the unit that is compiled (`Intake.reads`, a
file counted once its read gave its bytes; `Driver/DepFile.lean`), so it
names exactly the headers (and `#embed` and `__has_embed` resources) the
compiled unit read, in the order of its first read, each name as
written once (one written like the main file's name is left out; two
spellings of one file, `d/h.h` and `x/../d/h.h`, are two names, as they
are for Make) (issue #540); a header only asked about (`__has_include`) or in a skipped group
is not one. A host `gcc -E` pass would choose its own: it predefines
`__OPTIMIZE__` under `-O1` and above, GCC 11's version macros where the
frontend presents GNU C 4.2.1, and answers `__has_attribute` otherwise,
and it reads the host's `<stddef.h>`, `<stdarg.h>`, `<limits.h>`,
`<float.h>`, `<math.h>`, `<complex.h>` and `<tgmath.h>` and the implicit
`<stdc-predef.h>`, where the frontend reads its own copies
(`LeanCFrontend.Headers`, in `cfrontend/include-…` under
`$XDG_CACHE_HOME`, or under `$HOME/.cache`) and no implicit
`<stdc-predef.h>` (one a header includes, as glibc's `<features.h>` does,
is read, and listed, by `-MD` and `-MMD` alike). The rule is GCC 11's: the targets, in GCC's order
(the `-MT` ones as given and the `-MQ` ones quoted for Make, the first
quoted one moved to the end for each `-MT`, as `gcc -MT x -MQ p -MQ q`
writes `x q p`), or, when the user gives neither, the default target,
quoted; each without a leading `./`; then the main file and each file
read, quoted, each name but the first target starting a new line (after
` \`) when the column the line has reached plus the name's length in
bytes would pass 72 (the space before it not counted, as GCC counts, so
a line can end at column 73); with `-MP`, a rule of its own for each but
the main file. The quoting is GCC's, byte for byte, and so are its
limits: a name with `:`, `%`, `|`, `;`, or a backslash before `#`, is
written as GCC writes it, which Make reads as syntax (a `:` or `%` in a
prerequisite or target, say, as a pattern), not as a literal name. For compiled C, a `-MQ`
target that is empty without its leading `./` (`-MQ ''`, `-MQ ./`) is
refused, a restriction of the driver's: GCC 11's preprocessor fails on
some uses of one and accepts others (the host preprocessor's own
dependency output, of `-E`, `-M` or assembly, is gcc's, which takes it). lean-cc's -MMD also lists system headers; GCC omits them. A
deliberate departure from GCC: `-MMD` gives the rule `-MD` gives and
`-MM` the one `-M` gives (the driver reads them as `-MD` and `-M`,
`Driver.allDeps`, for compiled C and for the host preprocessor alike, in
`-Wp,` and `-Xpreprocessor` too), since a dependency file that lists more
is never stale, and the extra system-header dependencies cost a build
system nothing.
`-MD` names the frontend's own copies of those headers in its cache
directory, as gcc's rule names gcc's own `<stddef.h>`; if that directory
is removed, Make stops for the missing prerequisite unless the rule was
written with `-MP` (then the object is rebuilt, and the compilation
writes the headers again). Where gcc `-MD` and the frontend name the same
prerequisites in the same order, the two rules are byte for byte the same (`tests/driver/flags.sh`, its
gcc controls `-ffreestanding`, so with no implicit `<stdc-predef.h>`); gcc lists a header once for each way it is
found (`<h.h>` and `"inc/h.h"` of one file list it twice), the read set
once.
`-MG` with `-MD` or `-MMD` and no `-M` or `-MM` (a compilation's
dependency file) is refused, as GCC's preprocessor refuses it; with
`-M` or `-MM` it is the host preprocessor's (`-M -MD -MG` works).
Under `-save-temps` or `-H` a host `gcc -E` side pass runs beside the
compilation: it writes the `.i` that `-save-temps` keeps (as `AUX.i`, as
GCC keeps it) and prints `-H`'s include tree, and writes no dependency
file. That `.i` and that tree are the host preprocessor's, which can
differ from what the frontend compiled, as above, and the side pass runs
first: if it fails (a header only its own branches include is missing,
say), the invocation fails, even where the frontend alone would have
compiled the unit. The dependency file is written
privately and copied to its place only after the compilation and the
assembly succeeded, a guarantee of the driver's: GCC 11's preprocessor
writes the rule as it finishes preprocessing, so GCC can leave one after a
failed compilation or assembly. When compiling C, a dependency-output
option given through `-Wp,` or `-Xpreprocessor` (`-M`, `-MM`, `-MD`,
`-MMD`, `-MF`) is refused: the preprocessor reads those words after the
driver's own, so the write could not be kept private; given directly, the
same options work, `-MF`, `-MT`, `-MQ`, `-MP` and `-MG` only in a
dependency mode (`-M`, `-MM`, `-MD`, `-MMD`; `-MG` with `-M` or `-MM`), as
GCC's preprocessor requires when no dependency variable (refused above)
supplies a mode; `-MG` needs `-M` or `-MM` even then. A plan (`-###`) of
`-c`, `-S` or a link, which preprocesses nothing, is not refused, as
GCC's is not (a syntax check, `-fsyntax-only` without `-M` or `-MM`,
refuses these options and `-MD`/`-MMD`, a plan included). When the dependency file has
the name of the output, the result is GCC's: with `-c` the object, with
`-S` the dependency file; `-MF -` is standard output, never a file named
`-`. The names are compared lexically when
planning, `.` and empty components dropped (`./out.o` is `out.o`;
`Driver.normPath`), though a name of a directory (ending in `/`, `/.` or
`/..`) is no output's (`Driver.samePath`: `-MF out.o/` fails to be
written, as in GCC; #634), and with `-c` again as files when the dependency
file is published (after its unit's object, or the last sharing unit's,
is written): a dependency path that is another name of an object of the
invocation (`sub/../out.o`, a symbolic link to it; a `-c` object, or a
link's object kept by `-save-temps`) is not copied there, so the object
is kept, as GCC keeps its own unit's (#572; GCC's preprocessor of a later
unit does replace an earlier unit's object, `-c -MD -MF a.o a.c b.c`, a
departure). The same holds for a staged link's earlier output (#634:
`app.d` a symbolic link to `app`, with `-MD a.c -o app`): the
dependency file is not written through it, so a link or check that fails
leaves `app` as it was (GCC's preprocessor writes it), and one that
succeeds ends as GCC's, `app` the new executable (but for a hard link
made before the build, which keeps the old executable, where GCC's holds
the rule: a departure). A dangling symbolic link to the output not yet
made is taken for it too, one link deep (ack 123): `app.d -> app`, its
text read once and compared by directory (device and inode) and name. A
longer chain of links to an `app` not yet made (`app.d -> x -> app`) is
not followed, and the dependency file is written through it, so a link
that fails leaves it there: those are unprotected (#634; with `app`
existing, the chain is another name of it, and nothing is written). Only a
regular file is protected (ack 129; `Driver.stagedKeep`): a staged
output that is itself a symbolic link (`app -> app.d`, `app -> old-app`)
adds no protection of its own (a saved object it links to, `-save-temps`,
is still kept; and `/dev/null`, no link, stays kept, to no effect), and
the dependency file is written as GCC's preprocessor writes
it, through any link (with `app -> old-app` and `app.d -> app`, a link
that fails leaves `old-app` holding the rule, as GCC's does). A link
that succeeds replaces the link `app`, as GCC's does; one that fails
leaves the link `app` as it was, where GCC's ld removes it, as for any
staged link that fails. (The default dependency file named as the
output itself, `-MD x.c -o app.d`, is never written, whatever `app.d`
is: `depNamesLinkOutput`, planned before anything is looked up.) The
one-level comparison of a dangling link does not establish that the
kernel could create its target (a read-only directory, say), nor follow
the kernel's own limits on a lookup; those are outside the protection
(ack 123, #634). Assembly with
preprocessing is covered when a forwarded option only sets the mode
(`-Wp,-M`, `-Wp,-MM`), with `-MD` or with a direct `-MF` (which gcc's
preprocessor then writes); one that names a file (`-Wp,-MF,F`, `-Wp,-MD,F`)
leaves that file to gcc, and so does one that `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` selects for assembly (gcc's preprocessor writes it
directly, unprotected; #634). When compiling, assembling or linking (not `-E`, `-M` or
`-MM`, whose host preprocessor writes each unit's in turn), several units
with one dependency file (a link of several inputs with `-o`, each
unit's `OUT.d`, one `-MF` for several inputs, or two inputs with one
stem) get one file with every unit's rule, in the order of the inputs
(`Driver.shareDepFiles`; assembly with preprocessing among them, whose
rule is gcc's, and compiled C, whose rule is written in GCC's format from
the files the frontend read): a deliberate departure from GCC, which
writes each unit's rule there in turn, so that only the last survives,
and a change to a header only an earlier unit read rebuilds nothing when
the dependency file is the build's only record of it. A dependency file
forwarded to the preprocessor of assembly (`-Wp,-MF,F`, `-Xpreprocessor`,
which take precedence over a direct `-MF`) stays gcc's; with `-MD` or
`-MMD` given directly, gcc ignores `DEPENDENCIES_OUTPUT` and
`SUNPRO_DEPENDENCIES`, and so do the shared files. An assembler
dependency file (`-Wa,--MD=F`), or any other assembler output, at the
same path as a shared one is replaced by it, and so is one at the path of
a lone `.S` unit's dependency file when that file is published by a copy
(guarded: `-c`, which has objects to keep, a link that saves its objects,
or a staged link; `-MD -Wa,--MD=app.d solo.S rec.o -o app` ends with the
preprocessor's rule, where GCC's ends with the assembler's, a departure,
#654): a copy that publishes (not one skipped as a kept file's) replaces
what assembler steps before it wrote there,
while a later step (another input's assembly, `tail.s` with
`-Wa,-al=app.d`) can still write over it (the order is #663's). `-M -` and `-MM -` need `-E` or `-x`, as in GCC. `-S` on a
`.S` input writes the preprocessed text to standard output, as GCC does,
while `-o` still names the dependency file and its target (`-S -MD x.S -o
sub/e.s` writes `sub/e.d`, for `sub/e.s`).

**Link.** `-l`, `-L` (joined or separate), `-Wl,…`, `-Xlinker`, `-static`,
`-shared` (*Shared objects*), `-pie`, `-no-pie`, `-rdynamic`, `-s`, `-r`, `-nostdlib`, `-nostartfiles`,
`-nodefaultlibs`, `-nolibc`, `-static-libgcc`, `-shared-libgcc`, `-T`,
`-u`, `-z`, `-pthread` (also during preprocessing), `-flto…`,
`-fuse-ld=`, `-fuse-linker-plugin`. Inputs and these arguments keep their
relative order exactly. The tool selectors `--sysroot`, `-B` and
`-fuse-ld=` are recorded as options when parsed (an operand of another
option, as in `-include -Bx`, is never taken for one); `--sysroot` and
`-B` reach the preprocessor, every assembly (also of generated code) and
the link, and all three reach the `-print-…` queries. Each keeps its
words: `-B ''` (an empty prefix) stays two words, so that the host does
not take the next option for the prefix.
The linker's arguments are read as GCC passes them and with GNU ld's
operand boundaries. GCC passes the inputs, `-l`, the words of `-Wl,…` and
the operands of `-Xlinker` in command-line order, and its other link flags
(`-L`, `-u`, `-z`, `-T`, …) elsewhere; so in `-Wl,-Map,-shared` and in
`-Wl,-Map -L. -Wl,-shared` the word `-shared` is the map's file name, and
is accepted. A request to the linker for a shared object, in any
spelling GNU ld reads as one, is refused (the driver's own `-shared` is
how one is asked for): ld takes long options with one dash or two and any
unambiguous abbreviation, so every abbreviation of `--shared` from `-sh`
on (`--share`, …), of `-Bshareable` from `-Bsh` on, and `-G` without a
numeric small-data size (decimal or `0x` hexadecimal, as `strtoul`
reads it; `-G 0x10` is a size). As measured, ld takes a sign only in the
joined form: `-G+8` is a size, but `-G +8` is a shared request followed
by an input `+8`, so it is refused.

**Forwarded options.** The words given to the host preprocessor
(`-Wp,…`, `-Xpreprocessor`), assembler (`-Wa,…`, `-Xassembler`) and linker
(`-Wl,…`, `-Xlinker`) are read with one operand-aware model of each tool
(`Driver/ToolArgs.lean`): a table of the tool's options and their arity
(none, the next word, joined, after `=`), and one parser that consumes
an option's operand with it. The assembler's and linker's tables have every
option `as --help` and `ld --help` list for x86-64 ELF (GNU binutils
2.41), with the spellings each reads (one dash or two; GNU ld reads its
options beginning with `o` with two dashes only, `-omagic` being `-o
magic`, and a few others, such as `--library` and `--undefined-version`,
the same way, and `-format`, which ld 2.41 reads as `--format` but ld
2.42 as `-f ormat`, so only `--format` is accepted) and, for the assembler, the old spellings builds still pass
(`-gdwarf2`, `-Qy`). `tests/driver/tooltables.sh` runs every entry
through gcc against the host's tools. Not in the tables, and so refused:
the target switches and requests for shared objects (below); the options
of the PE emulations (`--kill-at`, `--subsystem`, …); options this linker
refuses in every executable link lean-cc allows (a checked shared object
does not need them), or ignores (`-EB`, a change of
target, which ld 2.42 ignores with a warning; `-f`/`--auxiliary`,
`-F`/`--filter` and `--no-define-common`, which need `-shared`;
`--architecture`, which ld 2.41 refuses as ambiguous, while `-A` works);
`-K`, which this assembler does not take; abbreviations of long
options, which both tools accept (`--noexec` for `--noexecstack`) but the
tables do not list (in a link, or its plan under `-###`, a one-dash abbreviation of a long option
ld takes with one dash, `-entr` for `-entry`, is refused: ld reads it
as that option (its operand the next word, as lean-cc's parse reads it
too), or refuses a prefix several options share, where the table alone
would read `-e ntr`; spell it `-entry`; a one-dash spelling of the long options
left out above, `-aux` or `-auxiliary` for `--auxiliary` (which the
table would read as `-a uxiliary`), `-fil` or `-filter`, is refused as
that option, which is not supported, and `-arch` or `-architecture`
as ambiguous, as ld 2.41 refuses it (`-A` is the spelling);
`Driver.ldAbbreviationRefusal`, `Driver.ldExcludedOneDash`); and, in every link, the forwarded linker words gcc's
collect2 removes before it runs ld (those starting `-flto` or `-fno-lto`,
`-fuse-ld=X`, and `-debug`), after which the words would reach ld
otherwise than they are read. The driver option `-fuse-ld=X` itself is
not forwarded and is not refused. A forwarded word the model cannot classify is
refused, not guessed; so is a forwarded response file (`-Wa,@file`,
`-Wl,@file`, `-Xpreprocessor @file`, …), which the tool would expand after
lean-cc's checks. Words forwarded to the preprocessor are also judged as on
the command line, so `-Xpreprocessor -m32` and `-Wp,-funsigned-char` are
refused like `-m32` and `-funsigned-char`. Each option is read with its
operand, so joined spellings (`-MFfile`, `--MD=file`, `-Map=file`)
count and operands that look like options do not (`-MT -MF` names the
target `-MF`).

**Assembler.** `-Wa,…` and `-Xassembler` are passed when assembling the
user's `.s` and `.S` inputs. Generated code is not assembled with user
assembler options (the asm library will produce objects itself); with C
input only the options that already hold of generated code are accepted
(`--noexecstack`), and any other is refused. Every word GNU `as` could read
as a target switch is refused, whatever the input, because the target is
fixed: `as` takes long options with one dash or two and any unambiguous
abbreviation, so any non-empty prefix of `32`, `x32` or `64` after one or
two dashes (`-32`, `-3`, `-x32`, `--x3`, `--x`, `-64`, and `--64` too)
is refused. The check is made where `as` reads an option, not in an
operand: `-Wa,-I,--32` names the include directory `--32` and is
accepted, as GCC assembles it (to ELF64).

**Code generation, recorded in `Codegen`.** `-O0`, `-O`/`-O1`, `-O2`,
`-O3`, `-Os`, `-Og` (`-O0` means no optional optimisations); `-g`,
`-g0`–`-g3`, `-ggdb`, `-ggdb0`–`-ggdb3`, `-gdwarf` and `-gdwarf-2` to
`-gdwarf-5`, which set the level and the version (`debugLevel`,
`dwarfVersion`, as GCC 11.5 does: the last numbered level wins, each
`-ggdbN` as its `-gN`; a bare `-g`, `-ggdb`, `-gdwarf` or `-gdwarf-N`
raises the level to 2 but never lowers it, so `-g3 -g` is level 3 and
`-g1 -g` level 2; `-gdwarf-N` selects version N, and bare `-gdwarf`
keeps a version already selected, else 5; `-g0` turns debug information
off, and `-g0 -gdwarf-4` turns it on again at level 2), and the
debug-tuning `-g` modifiers, recorded in order (`debugMods`;
`-gz=zlib` and `-grecord-gcc-switches`, say: those `Flags.gModifier?`
accepts, which are not all of GCC's, so `-gno-gnu-pubnames` is
accepted and `-ggnu-pubnames` refused; `-gsplit-dwarf` is refused);
the eight code-model flags `-f[no-]pie`, `-f[no-]PIE`, `-f[no-]pic`
and `-f[no-]PIC` (one family, the last winning); `-fvisibility=`;
`-ffunction-sections`, `-fdata-sections`; `-f[no-]stack-clash-protection`
(every frame is probed whatever the setting, *The rule*); `-f[no-]omit-frame-pointer`;
`-f[no-]asynchronous-unwind-tables` and `-f[no-]unwind-tables` (recorded
separately, as GCC keeps them: turning one off leaves the other),
`-f[no-]exceptions`; `-fno-builtin`, `-fno-builtin-NAME`,
`-ffreestanding` (implies `-fno-builtin`), `-fhosted` (as in GCC, it undoes
a global `-fno-builtin` but keeps `-fno-builtin-NAME`); `-f[no-]plt`;
`-f[no-]semantic-interposition`; `-ffile-prefix-map=`,
`-fdebug-prefix-map=`, `-fmacro-prefix-map=`; `-fno-ident`. What each field
asks of the backend:

| Field | The backend must |
|---|---|
| `optLevel` | run no optional pass at `O0` (the verified backend: `Opts.optLevel`; at `O0` instruction selection uses no optional rule, `X64.rulesFor`) |
| `debugLevel`, `dwarfVersion` | emit line information from level 1. The verified backend writes line rows and their file table at levels 1 and 2 (`Codegen.debugLines`, `Compile.Opts.debugLines`, *Line tables*) and assembles the unit with `--gdwarf-N` of the version (`Codegen.dwarfVersionOf`: 5 when none is given, GCC 11.5's default; `Build.debugAsmArgs`); level 3 (macro information) is refused; variable locations are later milestone 11 work; the backend emits CFI at every level |
| `debugMods` | carry out each modifier that turns a feature on (column numbers, views, inline points, recorded switches, statement frontiers, strict DWARF, compression), and omit each one a negative modifier turns off. The verified backend has none of these features: at a debug level above 0 it refuses a positive modifier (the last of its family, `Flags.positiveModifiers`) and honours every negative one, its output having none of the feature (`-gno-statement-frontiers` and `-gno-strict-dwarf` leave the output as it is without them: statement frontiers are GCC-internal markers with no DWARF field of their own, and `-gno-strict-dwarf` permits extensions rather than removing a feature; `-gno-as-locview-support` only makes GCC number views itself when views are requested, which the backend never needs); at level 0 every modifier is a no-op |
| `pie` | compile under the level's code model: the flag's level, `Codegen.pie` (`some 0` from `-fno-pie` (or `-fno-PIE`, `-fno-pic`, `-fno-PIC`), `some 1` from `-fpie`, `some 2` from `-fPIE`, `none` with no such flag; of several, the last wins). The effective level, `Options.pieLevel` (the flag's, else, when it is `none`, the host's default), has two uses: it seeds the predefined `__pie__`/`__PIE__`/`__pic__`/`__PIC__` macros, before the preprocessing options (`-U__PIE__`, say) apply, and, with the PIC level, it selects `Compile.Opts.codeModel` (`CUnit.codeModelOf pie pic`: `pie` at a PIE level above 0, else `pic` at a PIC level above 0, else `nonPic`). For one elaborated unit and tag `nonPic` and `pie` give the same code, since neither has aliases. `-fpic` and `-fPIC` give level `some 0` here, and their PIC level in `pic` |
| `pic` | compile under the `pic` code model at a PIC level above 0: 1 from `-fpic`, 2 from `-fPIC`, when one of them is the last of the eight code-model flags (`-fPIC -fpie` is PIE level 1, `-fPIE -fpic` PIC level 1, `-fPIC -fno-pie` neither, as in gcc), else 0 (`Options.picLevel`; the driver accepts only a non-PIC or a PIE compile default, refusing a PIC-only one when it probes). This is the PIC-only level: when it is nonzero it seeds `__pic__` and `__PIC__` as it, leaving `__pie__` and `__PIE__` undefined, and selects `pic` (`CUnit.codeModelOf`): each external function the unit defines gets a local alias, which the unit's own direct calls of it target (docs/design/CODE-MODELS.md, section 10, D1); a unit that defines no external function has none, and its code is `nonPic`'s. Such an object can go into an executable, PIE or not, and the link is checked under the same conditions as any other (eager binding; *Checking separate links* gives every outcome. Some hosted links succeed unchecked, with a note saying why, when the host link does: the documented hosted exceptions (`Driver.uncheckedReason`, such as `-Wl,-z,lazy`), a link whose lean-cc units have no code or data (declarations alone; a unit whose only definitions are common symbols is not one of these, and is checked: *Links with common symbols*), and one whose list of included lean-cc units is empty (an archive of recorded units the link took no member from, say). `-fvcc-require-image-check` refuses each of those. A freestanding link (`-nostdlib`) is refused instead unless its `main` is a checked unit's, as those rules require). A shared library is linked by the driver's checked `-shared` (PIC PR 6b, *Shared objects* below), which takes only `pic` units. The alias binds only the defining unit's own calls: one PIC object's calls of a function another defines stay ordinary calls in the object, and library-wide local binding is the `-shared` link's `-Bsymbolic-functions` (D1), not this compile side's |
| `visibility` | give external definitions without a `visibility` attribute that visibility: `default` or `hidden` (`Compile.Opts.hiddenDefault`, `Codegen.hidden`; issue #245); `protected` and `internal` are refused (they matter for shared objects, milestone 6) |
| `functionSections`, `dataSections` | nothing yet: object-layout requests. GCC splits under them (`.text.f`, `.data.x`), which lets the linker drop unused sections and can change which objects are adjacent (so, for example, whether a pointer one past one array equals the start of another, C17 6.5.9p6; docs/C-SEMANTICS.md). The verified backend does not split, by this project's choice (#243): it keeps its layout, at most one section of each kind per unit, as without them. The per-symbol split, with its placement in the checked object model, is #244's |
| `stackClashProtection` | nothing more in the code: every compiled frame is probed whatever the setting, and the flag's guarantee is proved of every compiled unit (`compile_stackFrontier`, *The rule*); recorded in the unit notes and the AST record, and the setting of the dynamic-allocation gate, which every path re-runs (`CUnit.dynAllocGate`, *The rule*) |
| `omitFramePointer`, `unwindTables`, `asyncUnwindTables`, `exceptions` | keep or omit the frame pointer; emit (asynchronous) unwind tables |
| `noBuiltin`, `noBuiltinFns`, `freestanding` | give the named library functions (all, for `noBuiltin`) only the generic external-call contract |
| `plt`, `semanticInterposition` | call through the GOT when `plt` is false; while `semanticInterposition` holds, never assume a non-interposable definition, except for the `pic` model's own-unit aliases, as follows. Under the `pic` model the unit's direct calls of the external-linkage functions it defines target their local aliases whatever `semanticInterposition` says (calls of its `static` functions use their unit-qualified labels, as in every model; this is lean-cc's rule, not a copy of GCC's code generation: GCC under `-fPIC -fsemantic-interposition` emits `call f@PLT` for an ordinary call of one default-visibility function from another, but binds some calls locally itself, such as a recursive call, `call g.localalias`): the final links are executables and the driver's checked shared objects (a partial link, `-r`, makes an object that carries its units' records forward to a final link, which is checked or not by the rules of the `pic` row above, *Checking separate links*). A definition in an executable comes first in the dynamic linker's lookup order, so nothing a shared library supplies could interpose on it; a shared object is linked with `-Bsymbolic-functions`, so its own calls of the functions it defines bind to them whatever another object defines (D1, *Shared objects* below); the image check refuses a link where another definition took its place (`--allow-multiple-definition`, say) |
| `prefixMaps` | apply the maps to paths in debug information and `__FILE__` |
| `ident` | omit the `.ident` note when false |
| `tuning` | nothing: GCC's optimiser-tuning flags (`-funroll-loops`, `-fno-tree-*`, `-finline-limit=`, `--param`, …) are recorded only so that nothing is dropped unseen, and the verified backend reads none of them, so they change nothing it emits. They are not meaning-neutral in GCC: one can change a predefined macro (`-fno-inline` defines `__NO_INLINE__`, so a program that tests it can return differently under `-O2` and `-O2 -fno-inline`) or the result of an optimisation-sensitive extension (`__builtin_constant_p`), and lean-cc's checked unit follows neither (the predefined-macro restriction, below) |

## Code-generation settings

The effective settings (`Driver.Codegen`) are passed to the backend with
every input it compiles (`build`'s `compile` function). A backend also
states which settings it cannot carry out yet (`build`'s `refusal`
function); a request for one of them is refused, naming the flag, before
anything runs, so that no setting is accepted without being carried out,
with two documented exceptions, accepted though the backend does
nothing for them: the layout requests `-ffunction-sections` and
`-fdata-sections` (the backend keeps its layout), and
`-fno-unwind-tables` with `-fno-asynchronous-unwind-tables` (the verified
backend emits its unwind tables all the same, as GCC users expect of most
code; the C and target execution rules do not consult them, though a
program that unwinds through its own frames can observe them).
The setting that no backend has to act on is `tuning`. The verified
backend receives `optLevel` in each unit's `Compile.Opts`
(`Opts.optLevel`): at `-O0` it runs no optional pass (no middle-end
pass, `Opt.run`, and no optional selection rule, `X64.rulesFor`); at
every other level it runs the middle end's schedule (`Opt.run`: slot
promotion, constant folding and compare-and-branch, docs/design/OPT.md
section 3.3, *M3*, *M1* and *B3*) and applies the optional
selection rules (`Rules.opt`). The correctness
theorems hold at every level, and for links of units compiled at
different levels.

The verified backend (`Compile.compileUnit`, which compiles every C
input) addresses code and data PC-relatively and calls directly, so its
code is PIE-compatible and also links without PIE; it keeps no frame
pointer (frames are addressed from `%rsp`); it places every definition
in `.text`, `.rodata`, `.data` or `.bss`, with default visibility, or
hidden under `-fvisibility=hidden` (every external definition without a
`visibility` attribute, `main` included, as GCC does; an internal one
stays local and default) or a `visibility("hidden")` attribute (also on
a declaration, whose undefined symbol is then hidden when the emitted
code or data refers to it; issue #245). A link outside the check's
scope (a hosted `-static`, or an effective `-z lazy`: the unchecked-link note) has no visibility
check either, and its symbols' final binding or visibility can differ
from GCC's (#569). A checked link of hidden code
needs every hidden definition `GLOBAL HIDDEN` in `.symtab`, or, in a
dynamically linked executable (a PIE or not), a local symbol of its name
the ELF reader keeps as a candidate (`Elf.File.localCandidate`: a
function or object of nonzero size in an allocated, non-thread-local
section its ordinary index names, whose name no other local symbol,
section and file symbols aside, no non-local symbol and no dynamic
symbol has), which the check compares at the definition's address (a localised definition;
docs/design/LINKING.md, *Symbol visibility*). It refuses a localised one
in a static executable, beside another symbol of its name, or in a
shared object, for now, by name, and in an executable a name our units
define with the default visibility that the image defines by a local
symbol the reader kept as a candidate (`defaultLocalized`). GNU ld 2.41 keeps one global, in the links
measured, in a static non-PIE executable, and in a dynamically linked
one when no `--export-dynamic`, no export selection and no
localisation rule naming it (`--export-dynamic-symbol`,
`--dynamic-list`, a version script's `local:`) applies and, in a PIE,
no `R_X86_64_PLT32` relocation (a call's or a tail call's branch)
refers to it; otherwise it makes it `LOCAL DEFAULT`. lld makes every
one `LOCAL HIDDEN`; Lake's link of a Lean executable is lld's, so its
hidden definitions are localised ones. It emits no debug
information but, at a debug level above 0, line rows and their file
table (*Line tables*); no `.ident` and no other path; and it gives no library
function its library semantics. It always emits CFI (every function
whose frame is below `2 ^ 31` bytes and whose code has `len` directives with `15 * len < 2 ^ 31`,
at most 143,165,576; docs/TRUST.md, *Call frame information*), from which the
assembler writes an `.eh_frame` FDE for each such function, precise at every
instruction (asynchronous unwind tables), so that unwinders
(`_Unwind_Backtrace`, a debugger's backtrace, C++ exceptions thrown
through C frames) can pass through its frames (in a link with the linker's
`.eh_frame_hdr`, which GCC's driver, and so lean-cc's link, asks `ld` for
with `--eh-frame-hdr` in every link but a plain `-static` one (including the
freestanding links to which lean-cc adds `-static`); a direct `ld` call
must pass it for header-based discovery, or register its frames). The CFI is not verified
(docs/TRUST.md, *Call frame information*), and a function whose frame or
code is past the backend's CFI limits (`cfiFits`) gets none. So:

| Honoured by the verified backend | Refused for C inputs |
|---|---|
| every `-O` level (`-O3` gives `-O2`'s code: both select the same optional rules, as no optional optimisation is specific to `-O3`, but each unit's record and AST record keep its own level, `O3` or `O2`); `-g0`, and `-g`, `-g1`, `-g2`, `-ggdb`, `-ggdb1`, `-ggdb2`, `-gdwarf`, `-gdwarf-2` to `-gdwarf-5` (line rows and their file table, *Line tables*); the negative `-g` modifiers, and the positive ones at level 0; the eight code-model flags `-f[no-]pie`, `-f[no-]PIE`, `-f[no-]pic`, `-f[no-]PIC`; `-fvisibility=default`, `-fvisibility=hidden`; `-ffunction-sections`, `-fdata-sections` (as no-ops); `-f[no-]stack-clash-protection` (every frame is probed whatever the setting); `-fomit-frame-pointer`; `-f[no-]unwind-tables`, `-f[no-]asynchronous-unwind-tables` (the tables are always emitted), `-f[no-]exceptions`; `-fno-builtin…`, `-fhosted`; `-fplt`; `-f[no-]semantic-interposition` (recorded; under `-fpic` or `-fPIC` the unit's direct calls of the external-linkage functions it defines target their local aliases with either form (a `static` function is called by its own unit-qualified label, as without PIC); the `semanticInterposition` row compares GCC and explains why the binding holds in an executable); `-fdebug-prefix-map=` (at a debug level above 0 the line table's names and the compilation directory are mapped, *Line tables*; at level 0 no debug information, and so no debug path, is emitted; the unit records' paths are not mapped, *Paths in executables*); `-f[no-]ident`; tuning flags | `-fmacro-prefix-map=` and `-ffile-prefix-map=` (issue #19; preprocessing alone still passes them to gcc); `-g3`, `-ggdb3` (macro information); at a debug level above 0, a positive `-g` modifier (`-gcolumn-info`, `-gz`, …; *Code generation*) in C code generation (`-fsyntax-only` takes it); a `-fdebug-prefix-map=` without `=`, as GCC refuses it; when a map renames the working directory (so the assembler needs the directory's rule), a working directory containing `=`, a map of it to a name under it, or a mapped file name or unit name still under it (*Line tables*); `-fvisibility=protected`, `-fvisibility=internal`; `-fno-omit-frame-pointer`; `-fno-plt` |

(`-ffreestanding` is refused with C input for another reason, below.)

**Unit tags.** `compileUnit` qualifies the labels of internal-linkage
symbols with a unit tag (`Opts.unitTag`), which must be a plain label
(`Opts.TagOk`, a premise of totality). For a C source, the driver
derives it from the file's stem, then `_` and the hash of the resolved path in hexadecimal
(`CUnit.tagOf`, `CUnit.canonical`; PR 21's third review), the whole
with every character but ASCII letters, digits and `_` replaced by `_`,
and `u_` in front of one that does not start with a letter or `_` or
that starts with the reserved `__vcc_` (`CUnit.sanitizeTag`: `d-x.c`
gives `d_x_…`, `9x.c` gives `u_9x_…`, `__vcc.c` gives `u___vcc_…`), so that
`a/io.c` and `b/io.c` get different tags, also when compiled by separate
invocations (`-c`). Within one invocation the tags are also made
distinct (`CUnit.uniqueTag`: the same file given twice gets `_2`). A
frozen unit's tag hashes logical names instead, its namespace, root and
path, so that another checkout gives the same tag (`Frozen.tagOf`,
*Frozen units*).

**Rejections.** A C input outside the slice gets the intake's
reasons (`file:line:col: error: … [slice.…]`) and `lean-cc: FILE:
outside the slice (N reasons above)`, or `(1 reason above)` for one
reason, and the driver exits with
status 1; so does a unit `compileUnit` rejects (`CompileError.rejected`,
such as `[bounds.params]`: more than 22 parameters of class INTEGER or
more than eight of class SSE). An internal error
of the compiler (`CompileError.internal`, unreachable on units in the
slice, docs/COMPLETENESS.md) is reported as a bug of lean-cc, with exit
status 1. No output file is written for a rejected unit.

**Stable ids.** The ids in brackets (`[slice.type]`, `[bounds.params]`,
`[names.symbol]`, ...) and the summary line `lean-cc: FILE: outside the
slice (N reasons above)`, singular for one (`(1 reason above)`; a script
matches both, as `reasons? above`), are an interface: scripts may match
them. An id
keeps its spelling, and its meaning, from one release to the next; a new
reason gets a new id rather than reusing one, and an id that goes away is
not reused.

**The link and the linked-image check.** A link that includes C
compiled in the same invocation is checked, and the check must pass,
otherwise `lean-cc` fails listing every problem:

* with `-nostdlib` (a freestanding link), the driver links a static
  non-PIE executable (`-static -no-pie -Wl,--emit-relocs`) with its own
  startup code first (`Driver.startupAsm`: `_start` calls `main` and
  exits with its result), and runs the linked-image check
  (`docs/design/LINKING.md`). The user supplies every other foreign
  function as an object (there is no C library); `-pie` is refused;
* otherwise the link is gcc's, with the host C library, dynamically
  linked, and the driver puts `-Wl,-z,now -Wl,--emit-relocs`
  (`Driver.hostLinkArgs`, `CheckImage.dynLinkFlags`) before the user's
  arguments, and no `-pie` or `-no-pie`. The code model is **the host
  gcc's default, so it depends on the host**: a position-independent
  executable where gcc links PIEs by default (`--enable-default-pie`,
  as on Debian and Ubuntu), else not (as on Amazon Linux and RHEL).
  The driver does not read it: the check starts from the ELF type of the
  image gcc produced (`ET_DYN` or `ET_EXEC`) and decides whether it is a
  PIE by its marker, `DF_1_PIE` (an `ET_DYN` image with `PT_INTERP`
  and without the marker is refused as a PIE missing it; one with
  neither `PT_INTERP` nor `DF_1_PIE` is a shared object, which this
  path makes only under the driver's `-shared` and then checks as one
  (*Shared objects* below; the linker's spellings of `-shared` are
  refused); the standalone `--check-image` reads an externally linked
  shared object by docs/design/CODE-MODELS.md, section 10, and
  docs/TRUST.md, *Shared objects*. A fixed-address `-pie` link, `ET_EXEC` with the marker, is
  refused, with a note to link it with `-no-pie`; `docs/design/CODE-MODELS.md`, section 6,
  #187's sixth and twenty-eighth reviews). The
  driver's post-link path supports an executable `ET_DYN` image only as GNU ld links a PIE (a
  shared object only under `-shared`, *Shared objects* below): with
  `DF_1_PIE` in `DT_FLAGS_1`, the psABI's program interpreter
  `/lib64/ld-linux-x86-64.so.2` (`PT_INTERP`), and its first loadable
  segment at 0 (CODE-MODELS.md, section 4). An `ET_DYN` image without
  them (a shared object outside `-shared`, a static PIE, one another
  linker made) is refused, even if it runs (#187's eleventh review). The image is
  eagerly bound, with its relocations, which the check reads (*Dynamically
  linked executables* in `docs/design/LINKING.md`; the environment's
  return label of an executable is `__vcc_env_ret` if the image defines it,
  else glibc's `_start`, `CheckImage.envRetFor`). The user's
  `-pie` or `-no-pie` selects an executable's kind, and that kind is checked too.
  A PIE linked at a fixed address (`-Wl,-Ttext-segment=`, which GNU ld
  then makes an `ET_EXEC` that still has `DF_1_PIE`) is refused with a
  note to link it with `-no-pie` (#187's eighth review). A PIE is checked
  under stricter rules than a non-PIE executable for symbolic
  relocations into our data (`docs/design/CODE-MODELS.md`, section 2):
  an address word naming an object that the C library defines weak,
  such as `char ***p = &environ;` in a unit that also reads `environ`,
  is refused in a PIE, where the loader would bind it at run time, and
  passes in a `-no-pie` link, where `ld` resolves it to the copy. On a
  PIE-default host such a program links checked with `-no-pie`.
* in either link, another object's thread-local storage is accepted
  (issue #290, item 2), under the reader's rules: see `Elf.File.tlsErrors`
  (*Foreign thread-local storage* in `VerifiedCC/Target/Elf.lean`;
  docs/TRUST.md). Each refusal names its program or section header, or
  its symbol. What lean-cc refuses in its own units: see
  `slice.global` (milestone 9). A known limit: the driver's
  freestanding startup (`-nostdlib`, `Driver.startupAsm`) leaves TLS
  unset, so a foreign object's access to its thread-local storage
  before anything sets it up can fault, and the image check, which does
  not model TLS set-up, can pass such a link.

Of an executable's links with checked bytes, only one the user asks to
be outside the check's scope is not checked (`Driver.uncheckedReason`;
under `-shared` each of these is refused, *Shared objects*; a link with
no checked bytes, below, gets a note): their hosted `-static` (a static glibc; it
also overrides `-pie`, as in GCC) or `-z lazy` (`-Wl,-z,lazy`,
`-Xlinker`), which win over the driver's flags. Each is decided on the
effective options, in link order: the last of the linker's `-z lazy` and
`-z now` (`-Wl,-z,lazy,-z,now` is checked; the driver's `-z lazy`
reaches the linker before every `-Wl,` word, so the driver's own
`-Wl,-z,now` wins over it). `-static` has no negation. A PIE and a
non-PIE (the last of `-pie` and `-no-pie`) are both checked. The driver says so on standard error
(`lean-cc: note: OUT: the linked-image check was not run: …`), and
`-fvcc-require-image-check` refuses such a link before any step of the
build runs, instead of noting it (under the compile default, after the
code-model probe, `gcc -E -dM`, which writes no output of the build: so
without a host gcc the probe's failure is reported instead; #187's seventeenth and
eighteenth reviews). That order applies once the invocation passes the
checks that precede the PIE probe: what C input refuses (an option
lean-c-frontend cannot take, such as `-Werror`, a macro prefix map, or
a dependency-output option forwarded with `-Wp,` or `-Xpreprocessor`)
is refused before them, and so is a refusal of the build's planning,
which comes first (`-c -o one.o a.c b.c`), so that the probe does not
run, and `-static
-fvcc-require-image-check -Werror a.c` reports `-Werror` even without a
host gcc. Under `-v`, the banner, which asks the host gcc for its
version, comes before that refusal. This is a temporary deviation from PLAN.md
(*Testing*, item 6), recorded in `docs/TRUST.md`. Such a link
is not only noted when it may hold a unit with a common symbol (settled
items 22, 23 and 25 of #1068). The units judged are those compiled in
the invocation and the records of the inputs the link included, as the
pre-scan found them, not the output's notes (a link to `/dev/null`, or
a script that discards `.note.vcc.unit`, keeps none): every object on
the command line and assembly it assembles, and an archive's member when
the link's map names it. For that map, a link whose pre-scan found
records in an archive's members gets the driver's private `-Map`, as a
checked link does, copied byte for byte to the user's `-Map` file after
the link; with `-M` or `--print-map`, `-Map=-`, a `%` in the user's map
name, a user's map named by a directory, `--no-print-map-discarded`, or
a private map that cannot be read, there is no map to read, and every
member carrying a record counts as possibly included (failing closed).
A unit, compiled here or a recorded one whose replay succeeds, with a
common-form definition refuses the link, naming the unit and the name.
A recorded unit whose replay fails (its note does not decode, a frozen
unit has no AST record whose replay gives its note, its source does not
compile or compiles to other assembly, or the replay throws: its scratch
directory cannot be made, say) refuses it (`commonUnchecked`) when one
of the included objects carrying its record has a `SHN_COMMON` or
`SHN_X86_64_LCOMMON` row, when one's symbol table cannot be read or is
absent (`objcopy --strip-all` keeps the note and drops `.symtab`), or
when its record is in assembly the link assembles or in no object at
all; otherwise the note is given, unchanged. Each refusal removes the
link's output. The pre-scan reads those symbol tables only for such a
link. A final link of an executable for which
the build plan compiles no C in the invocation (objects compiled earlier
by `lean-cc -c`, a partial link `lean-cc -r`, archives, `-l` libraries,
assembly made by `lean-cc -S`, or anything else; `Driver.uncheckedFinalLink`,
decided from the plan, not from the kinds of the inputs) is checked from
the unit records lean-cc's objects carry (*Checking separate links*,
below). With no record in its inputs it is not checked: it gets a note
(`lean-cc: note: OUT: the linked-image check was not run: a link of an
executable with no C compiled in this invocation and no lean-cc unit
record …`), and
`-fvcc-require-image-check` refuses it before anything runs (PR 21's
ninth and tenth reviews; `-r`, `-c`, `-S`, `-E` and the queries such as
`-print-*`, `--version` and `-dumpversion` link no executable and are
not affected). Nor are the pure linker queries (issue #39,
`Driver.linkerQuery`): a link whose linker words include GNU ld's
`--version` or `--help` (either dash; `-Wl,--version` is Meson's linker
probe), read with their operands (`-Wl,-Map,--version` names a map), on
which the linker prints its answer and exits before it reads an input or
writes an output; they get no note either. The exemption is for links
with no C compiled in the invocation and no recorded unit among the
inputs only: with a `.c` input the driver would compile it and then have
no image to check, so such a final link is refused before anything is
compiled or linked (`-v` still prints its banner), with or without the flag (PR #43's first review), and a final
link of recorded objects given any option after which ld writes no
output (this exemption's two and `--target-help`, `--print-sysroot`)
fails after ld has answered, having written no output, under the
conditions *Inputs* states. A partial link (`-r`) is not checked in any case (see
below), so `-r -Wl,--version` with a `.c` input is not refused: the
linker prints its version and writes no object (issue #65). The exempt set is kept
conservative: `-Wl,-v` and `-Wl,-V` print the version and then link
(gcc's startup files are inputs, so the output is written), and are
treated as links; so are `--target-help` and the other options that
print something; `lean-cc --check-image=FILE --c-unit=FILE.c...` checks it,
with the frontend options the units were compiled with (`-D`, `-U`,
`-I`, `-include`, `-std=`, `-w`, `-pthread`, and the code-model flags
(`-fpie`, `-fPIE`, `-fpic`, `-fPIC`, `-fno-pie`, ...), for elaboration,
and `-fvisibility=hidden` or `-fvisibility=default`, for emission: it
changes no elaborated unit; and `-fstack-clash-protection` or
`-fno-stack-clash-protection`, the last given, off with neither, the
setting under which the dynamic-allocation gate runs, *The rule*; the
trailing-array level, `-fstrict-flex-arrays=N` and its spellings,
*The profile*, the last given, 0 with none, which the link check
reads; and `-fcommon` or `-fno-common`, the last given, `-fno-common`
with neither, for elaboration), given to `--check-image`, which replays
them for every `--c-unit`, one common set for all of them (a check from
the unit records takes each unit's own from its note): a unit compiled with `-DVAL=2` is checked with
`-DVAL=2`. Units compiled with different options (one with `-fPIC`,
another with `-fPIE`, say) can still be given together under one
common set where it gives the image's code (a same-unit alias call and
an ordinary call can link alike), which checks the image's agreement
with that set (for visibility, except a default definition a shared
object has only as a local symbol, which is not compared: *Symbol
visibility* in docs/TRUST.md); replaying each unit with its own recorded options is
the record-only check (`--check-image=FILE` with no `--c-unit`), so
only it checks each unit at its recorded trailing-array level: the
explicit check compiles every `--c-unit` at its own command line's
level, which is not compared with the units' notes.
Without a code-model flag the units are elaborated with the
host gcc's default's PIE macros, as the driver compiles them (#187's
first and tenth reviews); with several, the last wins, as in a
compile. The optimisation level is not one of the common set: `-O`,
`-O0` … `-Og` applies to every `--c-unit` after it up to the next
level, so that the units of one image may be checked each at the level
it was compiled at, `-O0` when none is given; of consecutive levels
the last applies; only a level after the last `--c-unit`, or one with
no `--c-unit` at all, is refused. The foreign functions the units call are declared with
their prototypes' contracts, as the post-link check declares them
(`CUnit.foreignOf`; an explicit `--foreign=NAME:SIG` that disagrees
with the prototype is refused; PR 21's eleventh review), in a C-only or
record check: with a registered `--unit`, nothing is derived or
compared (`CheckImage.replayForeign`), and only the explicit contracts
are declared. A contract
`SIG` is `N` (`N` INTEGER arguments, an INTEGER or `void` result), `N+M`
(and `M` SSE arguments, `float` or `double`), either followed by `:sse`
for a `float` or `double` result, in `%xmm0`, or `:int`, the default
(`CheckImage.parseForeign`, `ImageCheck.ForeignFn`). The counts are of
the fixed parameters the prototype specifies: `printf` is `printf:1`, whatever a call passes.
`--emit-c-unit=FILE.c [-o OUT]` takes no frontend option but the
code-model flags, `-fvisibility=hidden` or `-fvisibility=default`,
`-f[no-]stack-clash-protection` (the gate's setting, the last given),
`-fcommon` or `-fno-common` (the last given; `-fno-common` with none), and
an optimisation level (`-O`, `-O0` … `-Og`, the last of them applying;
`-O0` with none), so that a unit compiled at another level gives its
assembly: its `-fpie`, `-fPIE` or `-fno-pie` (or `-fno-PIE`,
`-fno-pic`, `-fno-PIC`) overrides the host default, and `-fpic` or
`-fPIC` likewise, the last of them winning (`CheckImage.pieArgs`). It
elaborates the source afresh and prints its assembly, which is the text an
earlier compile wrote before its unit note whenever both compile the same
post-intake unit with the same `Compile.Opts` (its profile, code model,
optimisation level, visibility, line rows and unit tag; `--emit-c-unit`
takes no `-g`, so it reproduces only a compile without line rows; other units or models can happen to give the same text, such as an
alias-free unit under `pie` and `nonPic`). Inputs that can change the
unit, the profile or the tag include a `-D` or a
`-std=` the compile had (`--emit-c-unit` takes neither, and compiles
under C17's profile, `C.Profile.base`, at trailing-array level 0: it
takes no `-fstrict-flex-arrays` either, and its assembly carries no
unit note, which would name the level), other headers or include-path
variables (`CPATH`, `C_INCLUDE_PATH`), another spelling of the source
path (`__FILE__`, C17 6.10.8.1), any other translation-time input
(*Determinism*, docs/LVCC-COMPILE.md), or a suffixed tag (the second of a
file given twice, `lean-cc -fPIC -S f.c f.c`; `--emit-c-unit` gives the
file's own). The given `--c-unit`
units are refused when none of them has code, data or a common
definition (`CUnit.hasCheckedBytes`; declarations alone, say), since
nothing would be compared with the image (#447); one unit with code or
data, or with a common definition (checked through the link's evidence,
*Links with common symbols*), satisfies this guard, and, unless a `--unit` is also given, every
given C unit still takes part in the C link check. Like
`--emit-c-unit`, it refuses to run while `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` is set, to any value (the frontend's host preprocessor would
write the file named there).

The checked link is written to a staging path in a private directory,
checked there, and only then published at the output; when the link or
the check fails, nothing is published (an existing output is left as it
was, unless the user named another output of the build, a time report
say, at the same path), so no rejected image is ever at the output.

*Staging* (PR #43's third review). For a link that publishes a file (a
link to `/dev/null` is staged as `discarded.out` in the build's scratch
directory instead and discarded after the gate after the link, below), the staging is a directory
`.lean-cc-XXXXXX` made by `mktemp -d` in `TMPDIR`, or in `/tmp` if
`TMPDIR` is unset, empty, missing or no directory, itself or a
component of it (the driver's own
fallback, `/tmp` alone; GCC also passes over a missing `TMPDIR`, for
`TMP` and others; one that cannot be resolved is passed over too, as on
main, and one that cannot be written refuses the build) (a
fresh, unpredictable name, owner-only: mode 0700 less what the umask
removes, with a set-group-ID bit its parent passes on; the file `image`
created exclusively in it before the link; `Driver.stagingPath`,
`Driver.freshTempDir`); if it cannot be made, the build is refused.
Every check of the image happens in that directory; the staging's
cleanup removes only the file it made and the directory, by `unlink`
and `rmdir`, never recursively and never through a symbolic link. The path is short and independent of the output's name, so an
output name near the file system's length limit still fits (PR 21's
ninth and eleventh reviews).

*Publication* (`Driver.Staging.publish`; PR #43's fourth and fifth
reviews). Before anything is staged, the output's directory is resolved
once to its real path (`Driver.resolveOutput`; issue #65), and the
staging and the publication use that one resolved path; whether the
output is published or, for `/dev/null`, discarded is decided on that
path too (`Driver.outputTarget`; PR #74's first review). There is one path, whatever the file systems
of the staging and the output: a private directory is made in the
output's directory under a fresh name, `.lean-cc-` and 16 random digits
(`mkdir -m 0700`, which never follows or reuses an entry: a name taken by
anything, a symbolic link or a FIFO included, is passed over for
another); the checked bytes are written to a new file in it (`O_CREAT|O_EXCL`),
flushed (an error writing or flushing refuses the build), given the
mode GNU ld gives an output it writes there (`Driver.linkerMode`: the
file's as created there, under the umask or the directory's default
access control list, which the private directory inherits, with the
execute bits the umask allows for an executable; issue #65), and renamed
onto the
output; then the private directory is removed. As the directory is
private, no other user can open the copy before the rename, whatever the
umask or a default access control list; and as it is made in the
output's directory, a set-group-ID output directory gives it, and so the
output, its group, as a link by gcc there would. On a failure, a tool
that cannot be started included, the copy and the private directory are
removed and the build is refused.
The copy is not synced to disk (`fsync`), as a linker's output is not.

lean-cc must be run directly: started through the dynamic loader
(`ld-linux-x86-64.so.2 lean-cc …`), the process's executable is the
loader, and that launch is outside the threat model (an AST record would
then name the loader's digest).

*The threat model.* The guarantees are these: the bytes published are
the bytes the gate after the link passed (*The check after the link*
says when it publishes an image it did not check) (the staging directory and the publication's private
directory are the user's, made fresh and owner-only, so no other user
can open the staged file or the copy before the rename); the driver's
cleanup removes only the private staging directory and its image, the
build's scratch directories and the publication's private directory
(the scratch directories, of the build, of the freestanding startup
object, of the private linker map and of a recorded unit's replay
(`CUnit.withReplayCpp`), are made by `Driver.mkTempDir`, as the staging
is), and the one removal outside them is that of an unstaged link's own
output found to hold a unit the pre-scan did not see (*Checking separate
links*); a build refused before the staging stages and publishes
nothing, and one refused after it (a check or replay that fails)
publishes no image, its staged image removed (another output the user
names at the output's path, a time report say, is written as asked;
and auxiliary files earlier steps published stay, a dependency file
`app.d` of a unit compiled in the link, say) (the refusal comes before
the staging, not before every write: a freestanding link has already
assembled its startup object, and a requested time report is still
written). **Limit** (issue #324): the driver does not defend against
other users who can change a directory on the way to `TMPDIR` or the
output, or against a file system changed during the build; its private
directories are standard secure temporary directories (`mktemp -d`,
`mkdir -m 0700`), and nothing is layered on top. The same holds for the
AST record's publication (`-fvcc-ast-record=`, docs/LVCC-COMPILE.md).

The check also requires the compiled C units to link as C
(`C.Linked.WF`: one definition per symbol, compatible declarations
across units, …; `Driver/CLinkCheck.lean`), so `int a[4]` declared in
one unit against `int a[1]` defined in another is refused (decided on
the initialisers' item lengths, so a large tentative array costs no
memory; PR 21's fifth review). A partial
link (`-r`) of C produces an object: it gets neither the driver's
startup code or C library flags nor the check. A later link of that
object into an executable, or into a shared object under `-shared`, is checked, from the unit records the object
carries (*Checking separate links*). The link options are read with
their operands (`Driver.driverLinkArgs`, `Driver.ldArgs`, ld's
operand-aware table): `-Wl,-Map,-r` is a map named `-r`, not a partial
link, and is checked. A partial link asked of the linker (`-Wl,-r`,
`-Wl,-i`, `-Xlinker --relocatable`, `-Wl,-Ur`) is made the driver's
`-r` too, so that GCC links without its startup files and libraries
(PR 21's fifth review).

The time report (`--time-report=FILE`) is appended after the build,
once the options are validated (an AST record's refused combination,
`-fvcc-ast-record=` with `--time-report`, writes none),
whatever its outcome, for an invocation whose options are read (one
refused as its options are read, and a `-###`, write none), by one `dd`
block, which to a local regular file is one write when it transfers
the whole block, so that invocations
sharing a report do not split one another's lines (a pipe takes more
than `PIPE_BUF` bytes in pieces, which may interleave) (`Driver.writeTiming`). A record that
cannot be appended whole (the file cannot be opened, or the write fails
part way, at a quota say, which can leave part of the line) gets the
diagnostic `the time report is not written` (its wording is read by
scripts/codegen-baseline.sh) and does not fail the build, which has already succeeded or
failed on its own. The linker is run with the
staging name as its `-o`, so the auxiliary outputs it derives from that
name are refused for a checked link (`stagedLinkProblem`): the user's
last map (ld writes the last `-Map` alone, so an earlier one is not
judged) named by a directory (`-Wl,-Map=DIR`, which would be `DIR/` and the staging name's basename
with `.map`) or with
`%`, the linker's dependency file (`-Wl,--dependency-file=F`, whose rule
would name the staged file) and `--force-exe-suffix`. A map named by a
file (`-Wl,-Map=app.map`) is written where it names, but not by ld for a
checked link: the driver gives it its own map in a private directory,
last (ld writes the last `-Map`), reads it to see which inputs the link
included (*Checking separate links*), and copies it to the user's file
after every check has passed and before the output is published, so
that a map that cannot be written leaves an existing output as it was
(PR 61's fourth review). A map on standard output (`-Wl,-M`,
`--print-map`, `-Map=-`, which replaces the file) is refused for a
checked link; a link outside the check's scope (a user's `-z lazy`,
say) reads no map, so it gets the user's as asked. The link runs with
`LC_ALL=C`, and so does `gcc -print-search-dirs` for the pre-scan, as
the driver reads their output (ld's map, the `libraries:` line); no
other variable is changed. A link outside the check's
scope (`-static`, `-z lazy`, in an executable's link; `-shared` refuses them: noted, or refused under
`-fvcc-require-image-check`) is not staged (`Driver.stagedLink`), so
these restrictions do not apply to it (PR 21's eleventh review). A checked link to `/dev/null` is staged in the private scratch
directory, checked and discarded; one to another existing file that is
not a regular file (a device, a FIFO, a directory) is refused, as the
rename would replace it. A freestanding link calls `main` with no
arguments (`Driver.startupAsm`), so only a `main` without parameters
is accepted there: `int main(void) { ... }`, a definition whose merged
declaration has that prototype (`int main(void);` before or after
`int main() { ... }`), or a bare `int main() { ... }`, defined without a
prototype and with no parameters (`tests/intake/accept/main-empty.c`, as
*Checking separate links* says); the driver admits no C23 dialect, where
`int main()` would be a prototype.
It must be defined, with external
linkage, by a lean-cc C unit of the link: compiled in this invocation,
or recompiled from the record of an object compiled earlier
(`CLinkCheck.mainProblem`). A `main` only a foreign object defines (GCC's
`int main(int argc, char **argv)`, or a lean-cc object whose record was
removed) is refused, as its signature is not checked (PR 21's sixth
review), also when the link's lean-cc units are declarations alone or it
includes none of them, which are otherwise not checked (PR 61's third
review). After the image check, the startup
code at `_start` must be the driver's (`call main`, then the exit), with
`__vcc_env_ret` its return site, and its call must reach the compiled
`main` of the image's model (`CheckImage.startCallProblemOf`): a
`-Wl,--wrap=main` with a foreign `__wrap_main` is refused (PR 21's
seventh review; a `-Wl,--defsym=main=...` already fails the image
check); with the C
library, glibc passes the arguments, and no signature of `main` is
asked for. The main theorems (`compile_refines`, `compile_no_stuck`,
`compile_safe`) are results about the open semantics: they start with
the environment in control, neither require nor make a call of `main`,
and establish nothing about process startup and exit, whatever `main`'s
signature (`int main(void)` included). The `int main(void)` restriction
belongs to the freestanding startup check above and to the proposed
whole-program corollary's own premise: the closed target boots at the
address of the label `main` when that is a valid call in (`Open.CStep.boot`:
an address of our code, with the full premise of `Open.Step.callIn`,
such as the conditions on the incoming stack and return address, a
clear direction flag, and the environment-memory relation with no
operations at boot), and checks no C signature; the closed C
semantics, `C.closedLTS`, boots `int main(void)` and `int main(int argc,
char *argv[])` (`C.MainDef`); the
whole-program corollary, that the closed target refines the closed
source, is not proved yet (docs/design/COMPILER-ARCH.md, *Open points*;
PR 21's fifth and tenth reviews). `--check-image
--c-unit` replays the driver's unit tags (`CUnit.uniqueTag`, in the
order of the `--c-unit`s), so a link with one file given twice is
checked as it was linked.

**The loader** (MUSL-SH-3). `--check-image=FILE --loader=musl` checks
a dynamically linked image for musl 1.2.5's loader rather than glibc's,
the default (`--loader=glibc`): a dynamically linked executable must name
musl's interpreter `/lib/ld-musl-x86_64.so.1`, and an executable or a
shared object is refused with a version table or count, an
`R_X86_64_COPY`, no `DT_GNU_HASH` or `DT_HASH` table, a symbol name
that musl's lookup would find otherwise than the reader's walk, or a
name whose first entry is undefined with a nonzero value
(`Elf.Loader`, `Elf.File.dynamicErrors`; docs/TRUST.md, *musl's dynamic
loader*; docs/COMPLETENESS.md). The option, never the file, chooses which
loader's trusted facts apply; `--emit-unit` refuses it. `--check-image`
checks the image and exits. Running an admitted dynamically linked
executable by its interpreter, with its launch recorded
(`--record=FILE`), is a separate invocation of `scripts/musl_run_guard.py`, which
checks the executable and the interpreter against SHA-256 digests the
caller supplies (that they are the checked files' digests is the
caller's premise) and runs the program by its interpreter in a private
mount namespace.

**Shared objects** (milestone 6, PIC PR 6b; docs/design/CODE-MODELS.md,
section 10, D1). `-shared` links a shared object of C units compiled in
the same invocation or of objects lean-cc compiled earlier (their
records, *Checking separate links*), and checks it as one
(`--check-image`'s shared-object profile; docs/TRUST.md, *Shared
objects*). With `-c`, `-S` or `-E` it changes nothing. The driver adds
its linker flags: the dynamic link's `-z now` and `--emit-relocs`, then
`-shared -z relro -Bsymbolic-functions` (`Build.sharedLinkArgs`). What
the check establishes does not rest on the flags alone: it requires
eager binding and the `R_X86_64_JUMP_SLOT` fields wholly on the pages `PT_GNU_RELRO`
protects, and
refuses an `R_X86_64_JUMP_SLOT` for a name the library's `.dynsym`
defines, so a call of ours that `-Bsymbolic-functions` failed to bind
locally is refused (D1). Every unit must be compiled as PIC (`-fpic` or
`-fPIC`; a `-fPIE` or non-PIC unit is refused, as its code may assume an
executable's addresses). What the library is made of is checked from
the link map (`link.shared.foreign`):
* every file that gives the image an input section is a file with
  lean-cc unit records or one of GCC's own `crti.o`, `crtbeginS.o`,
  `crtendS.o` and `crtn.o`, as the host gcc names them with no option of
  the invocation and with `GCC_EXEC_PREFIX`, `COMPILER_PATH` and
  `LIBRARY_PATH` cleared (`Build.sharedCrtObjects`), compared by real
  path, not by name, each of the four once. Any other object that gives
  an input section, kept or discarded (gcc's, assembly, a member of
  `libgcc.a` or `libc_nonshared.a` the link takes), is refused;
* each nonempty input section that a file with records gives to an
  allocated output section is exactly the pieces of its units in the
  model, one after another from its first byte to its last
  (`CheckImage.sharedProvenanceProblems`; the pieces are the checked
  image's, found by address, which the image comparison attributes to
  their units). The exception is an input section `.eh_frame` or
  `.eh_frame_hdr` (call frame information) in the output section of
  its name, wholly within a section the image reader keeps and the
  loader maps neither writable nor executable: the image check reads
  those bytes as opaque foreign bytes, a unit's own included
  (docs/TRUST.md, *Call frame information*). So a link with
  `-z noseparate-code`, which maps `.eh_frame` with the code, is refused
  for its units' call frame information, and a note named
  `.eh_frame_hdr` is not exempt. Otherwise a partial link (`-r`) of a
  lean-cc unit with another object's bytes that the link places in the
  image, or with a common symbol's storage, is refused; one whose other
  bytes the link does not place (a unit of typedefs, a section
  `--gc-sections` discards) is not, as nothing of them reaches the
  image. A partial link of lean-cc's units alone, with no padding
  between them, passes this rule (the other rules of a partial link
  still apply: *Checking separate links*);
* the output `.init` and `.fini` are `crti.o`'s part then `crtn.o`'s
  right after it, alone and filling the section, with `DT_INIT` and
  `DT_FINI` at their start, and the target of each entry of
  `DT_INIT_ARRAY` and `DT_FINI_ARRAY` is in a CRT object's input
  sections in executable output sections;
* no output section's name, nor any section name of a file with
  records, has an ASCII space, a C0 control character or DEL (GNU ld prints names raw
  in the map, which is read by lines and columns: a line break in one
  can add a line of its own), and
  each kept nonempty row of a file with records is in an output section
  the image has;
* the output is a shared object (`ET_DYN` without `PT_INTERP`, and
  not `DF_1_PIE`).

The check has no start symbol, and the environment's return label is
`_fini` (`CheckImage.sharedEnvRet`, passed whatever the image defines;
the standalone `--check-image` takes `__vcc_env_ret` when the image
defines it).
Refused with `-shared`, each with no new image published (an earlier
output of the name is left as it was, though an auxiliary output the
user names, such as `--time-report=`, may still be written, as *Staging* says, at its own path,
which should differ from the output's: *Staging*, *The threat model*):
* what changes which CRT objects or linker gcc uses: `-nostdlib`,
  `-nostartfiles`, `-B`, `--sysroot`, a `-fuse-ld=` other than `bfd`
  (the checks read GNU ld's map), and `GCC_EXEC_PREFIX`,
  `COMPILER_PATH` or `LIBRARY_PATH` set (the first and last change
  which CRT objects gcc links, the second which programs it runs);
* a linker script of the user's: `-T`, and the linker's `-T`,
  `--script`, `-dT`/`--dT`/`--default-script`, `-c`/`--mri-script` and
  `--section-ordering-file`, and a linker input that is neither an ELF
  file nor an archive (GNU ld reads it as a script), given directly or
  named by `-l:FILE`, or found by `-lNAME` in a `-L` directory of the
  user's (`UnitRecord.prescan`), and, after the link, any script its
  map says it loaded (`LOAD`) that is not in one of gcc's or ld's own
  library directories, by real path, such as a copy of `libc.so` that
  gcc's own `-lc` finds in a `-L` directory of the user's. The
  toolchain's scripts there (as `-lc` finds the C library's `libc.so`)
  are read. A `--sysroot=` word anywhere among the link's arguments (an
  option's operand too) is refused, and so is a library search the
  pre-scan does not model (`-L=DIR`). (The scan is of words starting
  `--sysroot=`: a direct argument whole, a `-Wl,` list word by word.) Whatever a script adds to the output
  `.init` or `.fini` is refused in any case: each must be exactly
  `crti.o`'s and `crtn.o`'s parts (above);
* any linker option not in the driver's list (`Build.sharedLdOptions`:
  `-soname`, `-rpath`, `--as-needed`, `--gc-sections`, `--build-id`,
  `--version-script`, `-Map`, the library and group options, …) and any
  `-z` keyword not in `Build.sharedZKeywords`, as they can change which
  inputs or definitions the link uses (`--remap-inputs`, `--defsym`,
  `--allow-multiple-definition`, `-z muldefs`), and an input given to
  the linker itself (`-Wl,FILE`, `-Xlinker FILE`) rather than to the
  driver (one spelled as an input the driver is also given names that
  same file, and passes: the link reads it as the input; a direct `-u`
  can make the link extract any archive member that defines the
  symbol, recorded or not, and each member extracted goes through the
  record and owner checks of every input, so a foreign one is refused,
  `link.shared.foreign`);
* among those, with reasons of their own: the linker's
  `-Bsymbolic` (it also binds data references locally, which the model
  does not cover) and every other `-Bsymbolic` variant but
  `-Bsymbolic-functions`, `-Bno-symbolic`, the `--dynamic-list`
  options, `-init` and `-fini`;
* a partial link (`-r`), `-static`, `-s`, any `-z lazy` (even one a later
  `-z now` overrides, which an executable's link takes, *The link and
  the linked-image check*), `-z norelro`, `-pie` and `-no-pie` and the
  linker's `-pie`, `--pic-executable` and `-no-pie`;
* a link with no lean-cc unit, one that includes none of the units its
  inputs record (an archive of which it takes no member), and one whose
  units have no code or data (declarations alone): unlike an
  executable's, these get no note but a refusal. A unit whose only
  definitions are common symbols is not declarations alone; a link of
  it is refused for its commons instead;
* a link to which a unit of ours contributes a common symbol
  (`commonShared`: the common-aware check takes executables only,
  *Links with common symbols*).

GCC's default link passes the C library (`-lc`); whether the library
keeps a dependency on it is the linker's choice (with `--as-needed`, by
whether the library resolves a symbol the link still needs, its own
units' or another needed library's; `readelf -d` shows the `NEEDED`
entries). `-nolibc` drops gcc's own C library arguments and keeps its
libgcc ones (`-lgcc`, `-lgcc_s`), and `-nodefaultlibs` drops all of
gcc's default libraries; an explicit `-lc` still links the C library. Under `-###` the plan shown is the checked shared link;
for an invocation that compiles no C it is conditional on the inputs'
records, which `-###` does not read. A link against such a library (the
consumer side, PIC PR 6c, #722), an executable's or another shared
object's, treats it as foreign, as it treats any shared library: part of
the consumer's environment, its records neither replayed nor trusted
(*Checking separate links*). The consumer's guarantee does not rest on
the library's, and the library's comes from the check of its own
`-shared` link, which has the link map. `-fvisibility=hidden` and `hidden`
attributes are taken as for an executable (#245), but a hidden
definition the link localises is refused by the image check for a
shared object (`hiddenLocalized`, #245's second part).

**Diagnostics.** `-W…` (all warning options; an unknown `-Wfoo` is an
error from the host preprocessor, as in GCC, an unknown `-Wno-foo` is not),
`-w`, `-pedantic`, `-pedantic-errors` (and their `--` spellings, recorded
as these), and the diagnostic-format `-f` options (`-fdiagnostics-*`,
`-fmax-errors=`, `-fmessage-length=`, …), but the output selectors
`-fdiagnostics-format=…-file` (`json-file` and `sarif-file` write a file
named after the input, which the driver's plan does not name) and GCC
15's `-fdiagnostics-add-output=` and `-fdiagnostics-set-output=`, which
are refused as a family. With C input,
`-Werror`, `-Werror=…` and `-pedantic-errors` are refused
(`lean-c-frontend` cannot make warnings errors).

**C input and predefined macros.** C input is preprocessed by
`lean-c-frontend`, with its own predefined macros, which describe this
compiler, not the host gcc's under the same flags. `-ffreestanding`
changes a standard macro (`__STDC_HOSTED__`, C17 6.10.8.1) that the
frontend predefines as `1`, so it is refused with C input wherever the
slice is checked (`-fsyntax-only`, `-c`, `-S`, linking); `-E` and
assembly inputs keep it, through the host preprocessor. The frontend's
preprocessor does not apply `-fmacro-prefix-map=` (nor that part of
`-ffile-prefix-map=`) either, so C input that lean-cc compiles or checks
(`-fsyntax-only`, `-c`, `-S`, linking) is refused under either, before
any step runs, whatever the map: whether a map changes a name the unit
expands cannot be told reliably from the preprocessed text (`#include
__FILE__` leaves no name in the code, GCC maps `__FILE_NAME__`'s base
name on its own, and decodes a `#line` name by its own rules; issue
#19). `-E`, `-M` and `-MM` keep the maps, through the host preprocessor,
and `-fdebug-prefix-map=` is accepted (at a debug level above 0 a
compile of C input maps the debug names under it, *Line tables*). `-H` is refused under `-fsyntax-only`, which prints no
include tree. An assembler option that prints and exits without
assembling (`-Wa,--version`, `--help`, `--target-help`,
`--dump-config`) is refused when the build assembles (`-c`, linking),
not with `-S` or `-E`. The GCC-specific
macros that reflect the host compiler's own code-generation state
(`__OPTIMIZE__`, `__OPTIMIZE_SIZE__` and `__NO_INLINE__` under `-O…`,
`__EXCEPTIONS` under `-fexceptions`, the `__tune_…__` macros of
`-mtune=`) are, in the checked translation unit, the frontend's own
(`__NO_INLINE__` defined, the others not), the macros of what this
compiler compiles: a known restriction, kept so that common build flags
stay accepted. Since the frontend defines no `__OPTIMIZE__`, glibc's
fortification (`<features.h>`'s `__USE_FORTIFY_LEVEL`) is reached from the
command line only by a `-D` of `_FORTIFY_SOURCE` with a `-D` of
`__OPTIMIZE__`, and that pair is refused with C input
(`Frontend.fortifyArg?`): glibc's checking functions abort some calls C17
defines, such as a `%n` through a writable format at level 2
(docs/design/HARDENING.md, section 3). The code model's macros are GCC's (milestone 6,
`Frontend.pieMacros`): `__pic__`, `__PIC__`, `__pie__` and `__PIE__`
are 2 under `-fPIE`, 1 under `-fpie`; under `-fPIC` or `-fpic`,
`__pic__` and `__PIC__` are 2 or 1 and `__pie__` and `__PIE__`
undefined; all four are undefined under `-fno-pie`, `-fno-PIE`,
`-fno-pic` or `-fno-PIC`; the last of the eight flags wins. Without any
of them they are the host gcc's compile default: its preprocessor's own `__PIE__`
(`Options.hostPieLevel`), read with one probe, `gcc -Xpreprocessor
-nostdinc -E -Xpreprocessor -dM -x c /dev/null` (both to the
preprocessor, not the driver whose specs may select by them; #187's
eighteenth review), so that no header, not `stdc-predef.h` either, is
read with it, given only the target baseline, `-march=x86-64
-mtune=generic` (`Driver.pieDump?`, `Driver.hostPieLevel`). The four
macros must have the exact replacement `1` in all four, `2` in all
four, or no definition (`Driver.pieLevelIn`; a spelling such as `02` is
refused, as stringification would see it); any other dump (a default of `-fpic` without PIE: `__PIC__`
without `__PIE__`) is refused, and so is a failure of the probe.
**Known restriction: a `specs` file that selects the code model by any
other option of the invocation, or a header gcc's preprocessor alone
includes (its implicit `stdc-predef.h`) that defines, redefines or
`#undef`s one of the four macros, is not supported**: the probe sees neither, so lean-cc's macros follow the bare default while gcc's
preprocessor may not (the coordinator, on #187's twelfth review; #324).
The checks of a `-U` operand's line (an unterminated comment, a
forbidden universal character name) can read C23's digit separators
(`openComment`, `badUcn`), but no C23 mode reaches them: C23 is refused
with C input (*Dialect*). The
probe runs once per invocation whose frontend compiles or checks a C
input given directly without a code-model flag (`Driver.pieLevelOf`):
not for `-###`, `-E` or `-M`/`-MM` alone, which run no frontend (#187's
fourth and fifth reviews), and not for a recorded unit's replay (a link
of objects, `--check-image` from records), which takes the level from
the record (`CUnit.replayOptions`). The link's kind is not read: gcc's link default,
which a `specs` file may set apart from the compile default (#187's
third and sixth reviews), decides it, and the check reads the image's
ELF type. Our own code compiled at level 0 links into a PIE and is
checked under the PIE rules: the PIE level selects only the macros (it
seeds them, before the preprocessing options apply), the
code model, whose code for a fixed elaborated unit and tag is the same at PIE levels 0, 1 and 2 (`nonPic`
and `pie`; a nonzero PIC level selects `pic`, whose aliases differ), the levels the
unit record holds and, with `-fvcc-ast-record=`, the record's
`config.codegen.pie`, `config.codegen.pic`, `source.pie` and
`source.pic` (the levels themselves) and its proof identity (for a fixed
unit document, the levels contribute only the code model they select,
in the identity's `opts`; docs/LVCC-COMPILE.md). What
can prevent a PIE link is a foreign object's relocation a PIE cannot
hold (`R_X86_64_32S` from `gcc -fno-pie`, say), which fails the link,
or one that reaches the image, which fails the check
(`docs/design/CODE-MODELS.md`, section 6; #187's seventh review). The host preprocessing and assembly
steps get no code-model flag but the user's (`Driver.hostBaseline`), so
GCC's C preprocessing pass starts from the user's level when one is
given and otherwise from gcc's own default, the one the probe read: it
and the frontend have the same initial predefined PIE macros, but for the known
restriction above (a `specs` file keyed to another option, or a header
gcc alone includes, `stdc-predef.h` on `CPATH` say, that changes the
value or the definedness of one of the macros). What a unit does with
them afterwards can still differ between the passes through the other
predefined macros, which are not the same (*C input and predefined
macros*: `#ifdef __OPTIMIZE__` / `#undef __PIE__` under `-O2`, say). For a fixed elaborated unit and tag, `nonPic` and `pie` emit the same
assembly (every PIE level,
docs/design/CODE-MODELS.md, section 1; the `pic` model of `-fpic` and
`-fPIC` adds aliases when the unit defines an external function); a source that branches on these macros compiles the branch its level
selects.

`-pthread` with C input (milestone 5: Meson's `dependency('threads')`,
CMake's `Threads` and Autoconf's pthread checks pass it when compiling) is
what GCC makes of it when preprocessing, `-D_REENTRANT` (GCC 11's Linux
specs, `%{pthread:-D_REENTRANT}`), given to the frontend before every
`-D` and `-U` of the command line, as GCC's specs place it, whatever
`-pthread`'s own position: `-pthread -U_REENTRANT` and `-U_REENTRANT
-pthread` both leave `_REENTRANT` undefined, as in GCC
(`Driver.pthreadFirst`). It still reaches the link, where GCC adds
`-lpthread`. Code generation is unchanged by it (GCC's only other use of
it, `-fprofile-update=prefer-atomic`, needs profiling, which is refused).

**Machine.** `-m64`, `-mtune=` (any), `-march=x86-64`, `-mfpmath=sse`,
`-msse`, `-msse2`, `-mmmx`, `-mno-FEATURE` for features beyond the
baseline, `-mred-zone`, `-mcmodel=small`, `-mabi=sysv`, and a few other
defaults.

**Dialect.** `-std=` with the C99, C11, C17, C18 and C23 names, their
GNU forms, and `iso9899:1999`, `iso9899:2011`, `iso9899:2017` and
`iso9899:2018`. With C input (`.c`, `.i`, `-x c`,
`-x cpp-output`) the dialect is checked (`cEdition`), and when C source
is compiled it selects the unit's edition of C (`editionOf`). Preprocessed
input (`.i`) is checked in the preprocessing modes (`-E`, `-M`, `-MM`),
where lean-cc checks the dialect and delegates to the host's GCC, which
skips preprocessing of this input (its output is empty); compiling it is refused as not
supported yet, when the compile runs (a `-###` dry run prints its plan
without that refusal, as for any `.i`): `c99`, `gnu99` and `iso9899:1999` are C99;
`c11`, `c17`, `c18`, `gnu11`, `gnu17`, `gnu18` and `iso9899:2011`,
`:2017`, `:2018` are C17, and so is no `-std=` (the frontend's default,
`gnu17`, which the host's preprocessing of C is then given too when no
dialect is forwarded either, `defaultCStd`: GCC 11's default is GNU17, GCC 15's GNU23). The C23 modes (`c2x`, `c23`, `gnu2x`, `gnu23`) are refused
with C input, on every path that reads its dialect: compilation, the
replay of a unit record, `-E`, `-M` and `-MM`, and a dialect forwarded
through `-Wp,` or `-Xpreprocessor` (which `-E` and `-M` pass to the host's
preprocessor; a compile of C refuses forwarding). With assembly to
preprocess (`.S`, `-x assembler-with-cpp`) the dialect is the host
preprocessor's, and every accepted one is passed on.

**`<threads.h>` in a C99 unit** (decision 70(b)). A C99 unit (`c99`,
`gnu99`, `iso9899:1999`) whose preprocessing reads a file that is
`threads.h` in one of the host's system include directories (the probed
`#include <...>` search list, probed with `CPATH` and `C_INCLUDE_PATH`
cleared: their directories, which the later search still uses,
contribute no entries to it, but a directory the probe lists anyway,
such as `/usr/include` named in `CPATH` too, is still one), by resolved identity, is refused, by compilation, `-fsyntax-only` and every other
path that elaborates C (`threadsHeaderIn`, in `frontendSliceFull`):
`<threads.h>` is C11's thread support library (C11 7.26), which C99 does
not have, so C99 supplies no ISO contract of its functions
(docs/C-SEMANTICS.md, *Edition-indexed library clauses*). The question
is asked of the files whose contents the built-in preprocessor read
while preprocessing the primary input, not counting the initial load of
that input (with the header as the primary input, `-std=c99
-fsyntax-only -x c /usr/include/threads.h` does not trigger this check; adding
`-include /usr/include/threads.h` reads it again, and is), by identity (the resolved
path, as observed just before and just after the read, a path
retargeted between the two counting as either file; so through a symbolic link, `.` or
`..`, or a relative spelling too), however the built-in preprocessor reads it (for example `#include
<threads.h>`, through another header, `-include`, a path,
`#include_next`, `#import`; in a GNU dialect also `#embed`, and
`__has_embed`, whose query attempts the read when it finds the file and
accepts its parameters, a `limit(0)` included, and answers 0 without a
read of its own when it rejects a parameter, while a read in the
evaluation of its operands, a nested `__has_embed`, counts as any other;
only a read that returns the file's contents counts, so a found but
unreadable `threads.h` does not trigger this check, a failed `#include`
being the preprocessor's own error) and whatever
conditional inclusion keeps of it;
a header only named in a skipped group, or only looked up
(`__has_include`), is not read. A file whose identity is that of no
probed `threads.h` (a user's own `threads.h`, through `-I` or beside
the source) is not refused, whatever it says of itself (`#pragma GCC
system_header`, `#line`), and a file whose identity is that of a probed
one is refused wherever it was found (through `-I` too); compilation refuses
`-isystem` with C input. The host preprocessor (`--cpp=external`, for
frontend API callers; lean-cc uses the built-in one) leaves the intake
no record of the files whose contents it reads, so a C99 unit it would preprocess is refused
before it runs (`threadsUnknownRefusal`). The refusal comes before the
refusal of a GNU case range. `-E`, `-M` and `-MM` of C99 input make no
unit and are the host's, so they do not refuse it. This edition check
permits the header in a C11 or C17 unit. What the unit then does with it
is the slice's and the semantics': the driver predefines
`__STDC_NO_THREADS__` as 1 (C17 6.10.8.3), and an announced thread
start (`EnvOp.threadStart`, from a successful `thrd_create`) is the
environment's violation of its contract (`EnvBadOps.threadStart`);
docs/C-SEMANTICS.md, *Restrictions of the supported domain*,
restriction 16, gives which executions with another thread are outside
the supported model, and its exception for a helper thread with no
observable effect.

**Queries**, answered without compiling (as in GCC, inputs are then
ignored): `--version`, `-dumpversion`, `-dumpfullversion`, `-dumpmachine`,
`--help`, `-print-file-name=`, `-print-prog-name=`, `-print-search-dirs`,
`-print-libgcc-file-name`, `-print-multi-directory`, `-print-multi-lib`,
`-print-multi-os-directory`, `-print-multiarch`, `-print-sysroot`,
`-print-sysroot-headers-suffix`.

**Driver behaviour.** `-v` (alone: the version, exit 0; with inputs: the
version, each step before it runs, and `-v` for every host step, so that
the host reports its include search list and link line, which CMake
parses for implicit directories), `-###` (print the steps, quoted, and run
none, and writes no `--time-report` line; as with GCC, the inputs need not exist, and no scratch directory is
made: the plan shows `/tmp/lean-cc.XXXXXX` in its place; with
`-fsyntax-only` it shows the check, `lean-cc -cc1 -fsyntax-only FILE`,
without running the frontend), `@file` response files (quotes and backslashes as GCC; nested; a
cycle is an error; a missing file is an ordinary argument).
`--time-report=FILE` appends per-pass timings (docs/BENCHMARKS.md) and,
under `outcomes`, each compiled unit's middle-end outcome counts: per pass
its level ran, the functions it changed, left unchanged and refused
(docs/design/OPT.md, section 2.3, *Reporting*), with the compilation's
ordinal in the invocation (`compilation`, from 0 in compile order: two
compilations of one source can share a tag), the unit's source
(`unit`), the emitted object's tag (`tag`), and whether it was
recompiled for a checked link's image check (`replay`: a recorded
source unit, whether or not it matches its object, or a frozen unit's
AST record given with `-fvcc-frozen-record=` and replayed because the
image carries a frozen unit, whether or not the link uses it and whether
or not its replay is accepted: a record refused after its unit compiled,
because it names other assembly or lacks a code-generation setting, is
still reported, before the link fails). The top-level `compilations`
counts the invocation's completed compilations, those with no outcome
rows included. The rows are per compilation, at that compilation's own
level: a compilation at `-O0`, which runs no pass (OPT.md, section 8),
contributes none, and one at any other level a row for constant folding
(`fold`, OPT.md section 3.3, *M1*); a replay runs at the level its unit
was recorded with, whatever the link's own `-O`. So an invocation whose
compilations are all at `-O0` has `outcomes` `[]`, and there
`compilations` tells a run that compiled nothing from one that compiled
two units. A compilation's rows share its `compilation`,
one row per pass its level ran, in pass order; rows are grouped by
`compilation`, not by `(unit, tag)`.

### Line tables

At debug levels 1 and 2 (`-g`, `-g1`, `-g2`, `-ggdb`, …; *Code
generation*; `-g3` is refused) the verified backend writes line rows
(`.loc file line 0`) and their file table (`.file N "name"`), from each
function's presumed source positions (`Compile.Opts.debugLines`, set
from the level by every compile and replay; docs/design/HARDENING.md,
*D: debug information*), and the unit is assembled with `--gdwarf-N`
(`-Wa,--gdwarf-5` by default). For a unit with code, GNU `as` then
writes `.debug_line` and `.debug_info` (with `.debug_abbrev`,
`.debug_aranges` and string sections); the compilation unit's header
and the line program's carry that DWARF version (`.debug_aranges`
keeps its own, 2). A unit without code (declarations or data alone)
has no rows and no debug section. That is
enough for a debugger to set a breakpoint by line and for a backtrace
to name file and line through compiled frames (tests/debug/run.sh,
with `gdb`). The backend supplies no C variable locations, C types or
lexical blocks yet (GNU `as` writes its own compilation-unit and
subprogram DIEs), so `-g1` and `-g2` give the same assembly before the
unit note and the same line information (the note's debug field, and so
the object and AST record, differ; HARDENING, D2). The level and the version are recorded in
the unit note and the AST record, and a checked link or `--check-image`
that replays a separately compiled unit from its note does so with them
(a unit compiled in the linking invocation is checked from its
in-memory compilation, and `--check-image --c-unit` compiles without
`-g`, which it does not take; the replayed assembly differs only between
level 0 and a level above it; the AST record's check compares the
level and version with the note's).

**The debug-section read-back** (D1b3b-ii; `Driver/DebugRead.lean`).
The DWARF version is an assembler option, so it lies outside the printed
assembly and outside the record's hash. Each C unit's debug sections are
therefore read back from the bytes and compared with its record.

Where the comparison runs:
- The checked link reads each C input that has source unit records: an
  object, an `ld -r` object or an archive member. It reads the input's
  own bytes. Of its output it reads only the section headers, to report
  a link that removed the debug sections.
- `--check-image=FILE` in its record-based mode reads the image, for the
  source units the link kept (a unit `--gc-sections` discarded is not
  checked). The modes that take no records (`--c-unit=`, `--unit`,
  `--loader-only`) do not run it, and frozen units have no debug
  information to compare.

What is read: each compilation unit's root entry in `.debug_info`,
that is, its `DW_AT_name` and `DW_AT_comp_dir`, and, in two separate
headers, the unit's DWARF version and the version of the line program
that `DW_AT_stmt_list` names; and, for the units of a group expecting
one, their line programs (*The line rows*, below). The root entry must be a
`DW_TAG_compile_unit` with the forms GNU `as` 2.41 writes. A compilation
unit with another form in its root (some other compiler's) makes the
read fail, even where such a unit would be allowed. String and section
offsets are relocated in a relocatable object, with `R_X86_64_32` and
`R_X86_64_64` against the section they name, read where a field needs
them. In a relocatable object every such offset the reader reads (the
abbreviation offset, `DW_AT_stmt_list`, a `strp` or `line_strp` name or
directory) must be relocated, as GNU `as` writes it: a link leaves an
unrelocated one as it is while it moves the section the offset points
into, so the input's bytes would say nothing of the output's (issue
#1662). A file with two sections of one name that the reader reads (from
`ld -r --unique`) is refused, and so is one with a debug contribution
it does not read in their place: a GNU link-once section
(`.gnu.linkonce.wi.*` and the rest of `.gnu.linkonce.w*`, which `ld -r`
keeps apart and a final link merges into `.debug_info`), a GCC LTO copy
(`.gnu.debuglto_*`), or another section whose name begins `.debug_info`
or `.debug_line` (`.dwo` ones). Such a section whose bytes look like
the zlib-gnu envelope (`ZLIB`, a size, a zlib header), as GNU `as`
writes into link-once and LTO sections it does not rename, is refused
the same way, noting that it may be compressed. Section names are
classified by their bytes, compression first.

How units are matched: a compilation unit belongs to a C unit when it
has the C unit's pair (unit name, compilation directory). The unit name
under DWARF 5 is `.file 0`'s (`CUnit.debugUnitName`). Under DWARF 4 and
older it is the file table's first name. The compilation directory is
`Record.compDir`, as given: GNU `as` 2.41 keeps a trailing `/` in
`DW_AT_comp_dir` and drops it from the line table's directory 0, as it
does for GCC's output (a directory mapped to `/` stays `/` in both).

The verdicts, with the units grouped by pair (each record counted once
per occurrence):
- A group whose units differ in whether they expect a compilation unit,
  or, when they expect one, in its DWARF version, is refused as
  ambiguous. The debug level itself is not compared: levels 1 and 2 at
  one version expect the same.
- A group of units at a debug level above 0 with code needs as many
  compilation units of its pair as it has units. Each of them must have
  the recorded version in its header and in its line program's header.
- A unit at level 0, or one without code, must have no compilation
  unit of its pair.
- An input with exactly one unit record is read as holding only that
  unit's debug information. If the unit expects none, a `.debug_info` or
  `.debug_line` section is refused (other debug sections only go through
  the compression and duplicate-name checks): this catches a level-0 unit's `-S` output assembled with
  `--gdwarf-5`, in an input of its own. If it expects one, every
  compilation unit must be its own, so an `ld -r` object of one lean-cc
  unit and a foreign unit is refused.
  - An input with several records, and an image, may hold other units'
    compilation units, so those cases are refused only at the link.
- An input that should have debug sections, because a unit in it
  expects a compilation unit, and has none is refused, whatever its
  number of records. A partial link that removed a unit's compilation
  unit (`ld -r --gc-sections` may) is refused too: link its objects
  directly.
- What this establishes is a property of the compilation units with
  each group's pair: for a group expecting a compilation unit, there are
  at least as many as the group has units (exactly as many in an input
  of one record), and every one of them has the recorded versions; for
  one expecting none, there are none. The reader must be able to step
  over every attribute of every root entry, decode the three it reads,
  and read the version and a prologue length that fits in the unit at
  each line program offset a root names, but in an input with several
  records, and in an image, only the compilation units with a checked
  pair are compared with records. A unit's assembly assembled otherwise
  there, under another pair, therefore escapes only if enough other
  compilation units still satisfy its group; an input of its own
  refuses it.
- An image without them, though a unit expected them, gets no version
  verdict: `--check-image` notes "no .debug_info or .debug_line
  section", so no DWARF version is checked. The checked link of a link
  under `-Wl,--strip-debug` notes that the image has neither section and
  that its units were checked in the link's inputs, where the version
  verdict already ran.
- A compressed debug section (`SHF_COMPRESSED`, or a `.zdebug_` name)
  gets its own refusal, "its debug sections are compressed", whenever a
  file with source units is checked. Such sections are not decompressed
  (docs/COMPLETENESS.md, #990). A checked link under
  `-Wl,--compress-debug-sections` passes, because its inputs are
  uncompressed. `--check-image` of its output is refused when the
  linker actually compressed a debug section; GNU ld leaves a section
  uncompressed when compressing would not make it smaller.
- **The line rows** (D2e0). Where a group expects a compilation unit,
  each of its units' code must have exactly one line table holding
  exactly the unit's line rows (`VerifiedCCSpec/Target/X64/LineRows.lean`;
  docs/TRUST.md, *The line rows read back*). The code is placed by its
  `.text` start label's symbols, one per occurrence of the unit (a
  `.text` offset in an object, an address in an image), all distinct;
  a relocatable object with two sections named `.text` (`ld -r
  --unique`) is refused. Each line program of a compilation unit of the
  pair is first scanned for its sequences' address ranges, whatever its
  producer: the opcodes that set or advance the address are
  interpreted, the others stepped over by their operand counts and
  lengths, and a header or opcode that cannot be stepped over is
  refused. A sequence's range runs from the lowest of its addresses to
  past the highest at which it emits a row or is set by
  `DW_LNE_set_address`, or up to its end (exclusive); it meets the code
  when that range overlaps the code, conservatively, across any gap
  between its addresses too; a sequence of only its end has an empty
  range and meets nothing. In an
  object an address is the `.text` offset that an `R_X86_64_64`
  against a symbol defined in `.text` gives, the symbol's value plus the
  signed addend; any other operand is unresolved. In an image, by
  convention, an explicit address 0 is unresolved (GNU ld writes 0 for
  discarded code; the check does not establish that it was), unless our
  code is at 0; the line machine's initial address 0 is resolved. A
  table that meets none of the group's code is taken for another
  producer's (a misplaced table of ours would be too, leaving its code
  without one), refused in an input of one record and otherwise not
  compared. One that meets it is read in full, and only what GNU `as`
  2.41 writes for our units is read: any other opcode (`set_column`,
  as lean-cc writes column 0; `negate_stmt`, `set_discriminator`,
  `DW_LNE_define_file`, a vendor one), header value, file-table form or
  relocation is refused.
  It must have one sequence, from a placement no other table claims,
  whose rows are the `.loc` items' at their instructions' offsets with
  their files, lines and columns, ending at the code's end. Each file a
  row uses must be exactly the entry GNU `as` 2.41 writes for the
  model's `.file` name (`DebugRead.asFileEnt`: the name split after its
  last `/`, the directory part without that `/`, in directory 0 when it
  has no `/` or an empty directory part, and under DWARF 5 also when the
  directory part is the compilation directory without one trailing
  `/`), compared as strings, with nothing normalised; under DWARF 5 the
  table's directory 0 must be exactly what `as` writes for the
  compilation directory (`DebugRead.asDir0`: without one trailing `/`,
  `/` kept). tests/debug/run.sh checks both against `as` over a table of
  path shapes. A mismatch names, for example, the first row that
  differs (or, when only the count differs, the two counts), the end,
  the file, directory 0, the number of sequences, a sequence that meets
  the code away from its placement, a second table for one placement, a
  placement with no table, or a code label with the wrong number of
  symbols. The file entries no row uses, and the compilation units'
  address attributes, are not compared. As for the rest of the checked
  link, the verdict is on the input bytes read after the link: that they
  are the bytes the link read is the correspondence premise
  (docs/TRUST.md, *The correspondence premise*).

  Completeness limits: these are refused rather than read, whoever wrote
  them. A relocatable object with two sections named `.text`. A line
  program, of any compilation unit of a checked pair, whose header does
  not give exactly one operation per instruction, or a `DW_LNE_set_address`
  whose operand is not 8 bytes. A sequence with both resolved and
  unresolved addresses. A table of the pair, of any producer, that meets
  our code and is not in GNU `as` 2.41's encoding for our units, does
  not equal the model, or is a second claim on the code. In a
  relocatable object, for a table decoded in full, a relocation of a
  type not listed in `DebugRead.relWidth` in the 7 bytes before it: the
  check falls back to taking it to write 8 bytes, this reader's fallback
  width, not that type's.

**Prefix maps and the compilation directory** (D1b3b). At a debug
level above 0 the compiler maps every name it writes under the
`-fdebug-prefix-map=OLD=NEW` maps, in command-line order
(`Compile.Opts.debugPrefixMap`, `Codegen.debugPrefixMap`), as GCC 11.5
does (checked on the build host): an argument is split at its last `=`
(one without `=` is refused, as GCC refuses it); a name is rewritten by
the last map whose `OLD` is a prefix of it, as a string and not by path
components, to `NEW` followed by the rest of the name; at most one map
applies, so `/old=/middle` then `/middle=/final` maps `/old/a.c` to
`/middle/a.c`; an empty `OLD` matches every name. A mapped name the
file table cannot hold (empty, or ending in `/`) takes the placeholder
row. The user's maps are never passed to `as`. The compilation
directory is the physical working directory under the same maps
(`CUnit.debugCompDir`; a map can make it empty, which `as` writes as it
is): the assemble step runs with `PWD` set to the physical directory
(GNU `as` 2.41 writes `PWD` as given, so `$cwd/.`, a symbolic link or
`/proc/self/cwd` would escape a rule) and, when the directory maps to
another name, with the single rule `--debug-prefix-map=<working
directory>=<mapped directory>`, passed as one `-Xassembler` operand
(`-Wa,` would split it at a comma; `Build.debugAsmArgs`). Under DWARF 5
the driver also puts `.file 0 "<mapped directory>" "<unit name>"` before
the printed program, which sets the line table's directory 0 and the
compilation unit's name (`CUnit.file0Asm`): before it, because with
`as` 2.41 a `.file 0` after the numbered `.file` directives rewrites
their directory entries. With chained maps GCC's own directory 0 and
file entry 0 differ from lean-cc's, which maps each name once
(docs/design/HARDENING.md, D1b3b). GNU `as` 2.41 drops one trailing `/`, except from `/` itself, from
the directory in the line table's directory 0 and keeps it in
`DW_AT_comp_dir` (a map to `/logical/` gives `/logical` and
`/logical/`), for GCC's `.file 0` as for this one (tests/debug/run.sh).
As with GCC 11.5's output, GNU `addr2line` 2.41 attributes a DWARF 5
line program's first rows, before any change of file, to file entry 0
(the unit) rather than to file 1. That matters when a unit's first
function comes from a header; `readelf` and `llvm-symbolizer` read
file 1. The unit name is GCC's:
the source path as given, whatever `#line` makes the
presumed names, under the maps, or the placeholder when the mapped name
is one the file table cannot hold (`CUnit.debugUnitName`). There is no
`.file 0` under DWARF 4 and older, where `as` 2.41 would make the tables
version 5, nor for a unit without a file table; under DWARF 4 and older
`as` names the compilation unit after the file table's first name, which
for a unit whose first function comes from a header is the header's
(accepted as documented; a change of the trusted file table's order is
#988).
That line is outside the printed program and so outside the note's
assembly hash: it is a function of the
record (the DWARF version, the compilation directory, the source path
and the maps) and of the compiled unit, which the replay compiles again,
so the replay gives the same line (tests/debug/run.sh, through
`vcc-line-rows --replay-file0`). The compile is refused, with its
reason, when the rule is needed and the working directory contains `=`
(at which `as` splits it), when the directory's mapped name still starts
with it (`as` would map that name again), and when a mapped file name
still starts with the working directory (`Build.compDirRefusal?`,
`Build.compDirFileRefusal?`). The maps and the compilation directory are
recorded in the unit note and in the AST record, and the replay compiles
with the maps. The maps cover the debug sections' paths only: one source
compiled under a map of its root from two roots gets debug sections
whose paths name neither root, provided the maps give the compilation
directory and every source spelling that differs between the two
invocations (a source named through each root's own symbolic link, say)
the same name, and that name excludes the roots; and, for a unit without internal-linkage
functions whose code does not depend on the root (as through
`__FILE__`, which the maps leave as it is), byte-identical sections; a `static` function's symbol is
named after the unit's tag, which is derived from the physical source
path (`CUnit.tagOf`), and GNU `as` copies the symbol's name into the
debug information, so those sections still differ by root (logical tags
are R2b's, HARDENING). The note and the AST record keep the build paths
(*Paths in executables*). `-S` output carries the mapped names, the
`.file 0` line and the note; `-c`'s object is reproduced from it, in the
physical working directory of the compile (`as` takes the compilation
directory from `PWD` only when it names the process's directory), by
`(cd <working directory> && PWD=<working directory> gcc -c
-Wa,--gdwarf-N [-Xassembler --debug-prefix-map=<working
directory>=<mapped directory>] -x assembler FILE.s -o FILE.o)`, with
`FILE.s` and `FILE.o` as paths that resolve there.
The test tool `vcc-line-rows` (tests/lean/LineRows.lean,
tests/lines/run.sh) writes the rows of one unit without the driver. The
rules (`VerifiedCC/Backend/X64/Lines.lean`):

- one row per run of instructions with a new position, coalesced, with
  no column; code with no position continues the previous row; a
  function's first instruction always has a row, the definition's
  position when its code has none (the prologue), so no row runs on from
  one function into the next. That is the declarator's line, where GCC
  11.5 at `-O0 -g` gives a prologue the opening brace's.
- **The placeholder.** A position the line table cannot hold gets the
  reserved placeholder row: file `<unknown>`, line 1. The positions it
  replaces are a presumed name GNU `as` or the asm library's checker
  refuses (empty, ending in `/`, or with a NUL, as `#line 1 ""` gives;
  the name is kept out of the file table) and a line of 0 or from
  `2 ^ 31` (a `.loc` cannot take it: after `#line 2147483647`, the next
  line is 2147483648). A refused line affects only its row: its file's
  entry stays, for the file's other rows. The placeholder has its own
  entry, after the positions' files, only when a row is its, even if a
  presumed name is also spelled `<unknown>` (the two are then not told
  apart in the decoded table).

## Lean's Lake

`lean-cc` can be Lake's C compiler for the C files of an `extern_lib`
target, or of an object target that a `moreLinkObjs` field lists
(milestone 14, #243). The pinned Lake is the
one in the Lean `v4.37.0` toolchain (`Lake/Build/Common.lean`, `buildO`;
`Lake/Build/Actions.lean`, `compileO`; docs/SOURCES.md).

**Selected per target.** The lakefile names `lean-cc` in the `compiler`
argument of Lake's object-building function, which runs
`compiler -c -o OUT SRC weakArgs… traceArgs…`:

```lean
target fx.o pkg : System.FilePath := do
  let cc : System.FilePath := "/path/to/lean-cc"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "fx.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let traceArgs := #["-fstack-clash-protection", "-ffp-contract=off", "-fdata-sections",
    "-ffunction-sections", "-fPIC", "-O3", "-DNDEBUG"]
  buildO (pkg.buildDir / "c" / "fx.o") srcJob weakArgs traceArgs cc (computeTrace cc)

extern_lib libfx pkg := do
  let o ← fx.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "fx") #[o]
```

Lake then links the archive into the package's executables itself
(the toolchain's `clang` with `lld`); `lean-cc` does not take part in
that link, so the linked-image check does not run on it. `lean-cc
--check-image=FILE` checks an image from its records afterwards
(*Checking separate links*), GNU `ld`'s or `lld`'s, for a link of C
alone with eager binding (lazy binding is refused). A link to which a
unit of ours contributes a common symbol is checked only with GNU `ld`'s
map and inputs (*Links with common symbols*), so an `lld` image that
would otherwise be checked is then refused. A recorded unit
whose sections `--gc-sections` discards whole is no unit of the checked
link: the check lists it by its record and checks the units the link
kept; one it discards in part is refused (*Units the link discarded*).
`tests/link-image.sh` checks `lld` links of lean-cc's objects: host links (PIE and non-PIE, `-z now`), and links
with the repository's Lean toolchain's (`lean-toolchain`, found by
`lean --print-prefix`) `clang`, its sysroot and its `ld.lld` and
`--gc-sections`, the layout flags of Lake's link of plain C (not its
full link line: the toolchain's own `-l:ld.so` group and
`-lpthread_nonshared`, say, are not given), with `-z now` added: once with the
toolchain's default, a PIE (as Lake links), and once with `-no-pie`;
and a PIE of those links with a recorded unit `--gc-sections` discards
whole, listed.
Lake's link of a Lean executable is checked the same way, with
`moreLinkArgs := #["-Wl,-z,now"]` (Lake's default link is lazy, which
the check refuses): `tests/run.sh`'s `lake` area builds a Lean
executable whose `extern_lib` is lean-cc's and checks it with
`--check-image`, compiled with Lake's exact set, `-fPIC` and
`-fvisibility=hidden` together: lld makes its hidden definitions local
(`LOCAL HIDDEN`), which the check reads as localised definitions and
compares at their addresses (*Code-generation settings*, #245). The Lean runtime it links has objects in
`PT_GNU_RELRO` (lld puts `.data.rel.ro` there: C++ typeinfo and
vtables), which our units do not mention; the check
(`ImageCheck.dynamicProblemsWith`) refuses a nonempty, page-rounded
`PT_GNU_RELRO` range (`ImageCheck.relroRanges`: from the page holding
its start to the page holding its end, exclusive, as glibc protects)
as overlapping (`Problem.relro`) only where it meets our pieces, code,
or an object of the model's symbol table that our units mention (one
of modeled size 0, whose extent is unknown, when it starts below the
range's end). Its other RELRO refusals stand: a range page left
unmapped (`relroUnmapped`), more than one `PT_GNU_RELRO` header
(`relroMultiple`), and a range the model drops because one of our
pieces or a resolved writable extent of a unit meets it (`relroDropped`;
one ending exactly at the range's start does not). Why an object our units do
not mention may lie there is docs/TRUST.md, *The dynamic loader*.

**No global `LEAN_CC`.** Setting `LEAN_CC=lean-cc` is not supported: it
also replaces the compiler of the C that Lean emits for every module and
the compiler of Lake's link commands, which `lean-cc` is not.

**The trace.** `buildO` traces the source file, the platform and the
`traceArgs`; `computeTrace cc` adds the digest of the file `cc` names
(its hash, `extraDepTrace`; Lake keeps the path only as a caption), so
that the hash is part of the object's dependency key: in Lake's default
hash-based mode, a change of it (as when another `lean-cc` is installed
there or `cc` names a different one) means Lake builds the object
unless it already has an artifact for that key (with Lake's artifact
cache, switching back to an earlier compiler can reuse that compiler's
object; `lake --old` falls back to modification times when a hash
differs, `checkHashUpToDate'`). The key holds the source's contents, not
its path (`inputTextFile` hashes the text, `computeTextFileHash`), so with the artifact cache on, an object built in one checkout
can be reused for the same file in another: the path the object records
(`__FILE__`, and the source path in its unit record,
`.note.vcc.unit`) is then the first checkout's. A lakefile that needs
the object's recorded path to be its own adds the path to the
dependency key (an `extraDepTrace` of the path's text, and of its
resolved path, since `lean-cc` records the canonical path and derives
the unit tag from it: a symbolic link retargeted to a byte-identical
file keeps both the text and the spelled path), which holds
whatever the cache setting. Turning the cache off instead is weaker:
a package's own `enableArtifactCache := true` takes precedence over
`LAKE_ARTIFACT_CACHE=false`, and an object already restored into the
build directory stays up to date (its key unchanged) until it is
rebuilt. The `-I` path is a `weakArgs`, as Lake advises for
system-dependent paths: `weakArgs` contribute nothing to the trace, so
the pattern treats the include path as a place for equivalent inputs,
and pointing it at another directory with another header does not
rebuild the object. Lake's object build does not find the headers a
C file includes: editing only a header does not rebuild the object. A
lakefile that needs that tracks its known headers itself (an
`extraDepTrace` over them). Header availability is another matter: a
change in what a `__has_include` probe finds (a header that appears
later) is not caught by tracing the headers present, and `computeTrace`
of an absent path fails; tracking it is outside this pattern.

**The flags.** `leanc --print-cflags` gives, at `v4.37.0` (and the same
at `v4.38.0-rc1`): `-I <toolchain>/include -fstack-clash-protection
-ffp-contract=off -fdata-sections -ffunction-sections -fPIC
-fvisibility=hidden` (observed on the x86-64 Linux distributions). Lake's release build gives the C that Lean emits
`-O3 -DNDEBUG`, but not a `buildO` target's: a lakefile that wants them
passes them itself, as the example and the test do.

| Flag | `lean-cc` |
|---|---|
| `-I <toolchain>/include`, `-DNDEBUG` | accepted (preprocessing) |
| `-ffp-contract=off` | accepted: the profile's choice (*The profile*) |
| `-O3` | accepted; it selects `-O2`'s optional rules (the same code), and its unit records name `O3` |
| `-ffunction-sections`, `-fdata-sections` | accepted, as layout no-ops (*Code-generation settings*) |
| `-fstack-clash-protection` | accepted: its guarantee is proved of every compiled unit (*The rule*) |
| `-fPIC` | accepted (milestone 6's PIC compile side, PIC PR 6a): the object is compiled under the `pic` code model, for an executable. Lake links the archive into the package's executable with `clang` and `lld`, a link Lake does not have `lean-cc` check; `lean-cc --check-image` checks it afterwards in the eager configuration (`moreLinkArgs := #["-Wl,-z,now"]`, *Lean's Lake*). Lake's shared facets (`precompileModules`, shared `lean_lib`) are linked by Lake too, which does not have `lean-cc` check them (a shared object linked externally can still be checked by `--check-image`, PIC PR 4a's profile; this PR's Lake test is of the eager executable link): PIC PR 6b's check is of `lean-cc`'s own GNU `ld` `-shared` link, not of Lake's |
| `-fvisibility=hidden` | accepted: external definitions without a `visibility` attribute are hidden (#245; *Code-generation settings*) |

So the whole set is accepted: with it, the build, the link and the program's tests pass (`tests/run.sh`,
area `lake`). **The C file must not include `lean.h`** today:
`lean-cc` refuses it, for its atomic types (`[profile.atomics]`,
atomics being milestone 9). At `v4.37.0`, with GCC 11.5's headers on
x86-64 Linux,
the first error (after `[attr.ignored]` warnings in `lean/mimalloc.h`) is in `<stdatomic.h>`, which `lean.h` includes, on
`typedef _Atomic _Bool atomic_bool` (C17 7.17.6, 6.7.3); the first atomic declaration written in
`lean.h` itself is `lean_thunk_object`'s `_Atomic(lean_object *)
m_value` (6.7.2.4). The slice admits `noreturn` functions
(`LEAN_NORETURN`, GCC's `__attribute__((noreturn))`; the milestone-14
plan of #236; docs/design/SLICES.md, *`_Noreturn` functions*), so a call
of `lean_internal_panic` is no longer refused for that. The subset
tested is C that takes and returns scalars across the FFI (`UInt32` is
`uint32_t`), as the test's functions do; helpers of other C types the
intake takes are not excluded.

## Honest answers

- `--version` names `lean-cc`, then the host toolchain that preprocesses,
  assembles and links, with that toolchain's own version text (for GCC,
  including its *Free Software Foundation* copyright line, which is how
  Meson recognises a GCC-compatible driver).
- `-dumpversion` is `lean-cc`'s version, not GCC's.
- `-dumpmachine` is the target, `x86_64-pc-linux-gnu`.
- The `-print-…` queries concern files and programs of the installation
  that performs the link, which is the host gcc's, so the host gcc answers
  them (with the user's `-B`, `--sysroot` and `-fuse-ld=`, so that
  `-fuse-ld=gold -print-prog-name=ld` names `ld.gold`). Its diagnostics and its
  failure are passed on: a query it cannot answer (such as
  `-print-sysroot-headers-suffix` on a gcc configured without one) fails,
  rather than answering with nothing.
- `-E -dM` lists the macros of the preprocessor that the step uses (below).

## Checking separate links

Build systems compile with `-c` and link later. The driver checks such a
link itself (#57; PLAN.md, *Testing*, item 6), from records that lean-cc
leaves in the objects it writes; no harness is involved.

**The record** (`Driver/UnitRecord.lean`). Every unit lean-cc compiles
(`-c`, `-S`, and the temporary objects of a one-invocation build) gets
one ELF note in a section `.note.vcc.unit` (`SHT_NOTE`, not allocated, so
it is outside the loaded image and the check's model; no relocations),
appended to the assembly after the verified printer's output
(`UnitRecord.noteAsm`, `CUnit.recordOf`). The note's owner is `VCC`,
type 1; its descriptor is NUL-separated text (`Record.encode`,
`decode`). For a unit compiled from C, the source format below, it is
the `--c-unit` data of the unit (a frozen unit's note, `lean-cc
--compile-frozen`, has its own format, `vcc-unit-frozen-3`, with the
tag's logical inputs and no source fields: *Frozen units*):

* a format word (`vcc-unit-10`; a record of another format, such as an
  older lean-cc's `vcc-unit-9`, which has no date and time of
  translation, `vcc-unit-8`, which has no trailing-array level,
  `vcc-unit-7`, which has no compilation directory or
  debug prefix maps, `vcc-unit-6`, which has no debug setting,
  `vcc-unit-5`, which has no stack-clash setting, or
  `vcc-unit-4`, which has no level or no visibility
  (two layouts of that word were written), or `vcc-unit-3`, is refused
  by name wherever a checked link needs it, so an object given to that
  link, or an archive member the link takes, must be rebuilt; the driver
  scans every member's notes before the link (a member the link does not
  take still has its notes read), but only the members the link takes are
  replayed, so an old-format member the link does not take need not be
  rebuilt; there is no migration);
* the source path as given, its canonical path (`CUnit.canonical`), and
  the working directory of the compile (only when the source path, an
  `-I` directory, an `-include` file, or a directory of `CPATH` or
  `C_INCLUDE_PATH`, which the frontend passes to its preprocessor, is
  relative, `CUnit.relativeIn`, `CUnit.relativeSearchPath`; otherwise
  `/`, so that this field does not depend on the compile's directory;
  at a debug level above 0 the record's compilation directory and the
  object still do, through the compilation directory GNU `as` writes,
  unless a map gives it the same mapped name, *Line tables*);
* the unit tag (`ob.tag`, which the anchors carry);
* a 64-bit FNV-1a hash of the unit's printed assembly (`Obj.asm.print`);
* `-std=`, the trailing-array level (`0` to `3`, the profile's
  `flexArrays`, which the replay compiles at again), `-w`;
* the code model the compile predefined and compiled under: the PIE
  level (`Options.pieLevel`: 0, 1 or 2, from the last of the eight
  code-model flags, `-fpie` 1, `-fPIE` 2, the four `-fno-` forms 0, or,
  with none of them, the host gcc's default then), or `pic1` or `pic2`
  for the PIC level of a last `-fpic` or `-fPIC` (`Options.picLevel`;
  `UnitRecord.codeModelWord`), which seeds the predefined macros of the
  replay again, before the replay applies the recorded preprocessing
  options (a recorded `-U__PIE__` still undefines it), and whose code
  model it compiles under, whatever the host's default at the check
  (#187's first review; a `-fPIC` object's replay starts from
  `__pic__` and `__PIC__` at 2 and no `__PIE__`, before its recorded
  `-D` and `-U` apply, and compiles under `pic`, whose local aliases a
  unit has when it defines an external function);
* the optimisation level the unit was compiled at (`Codegen.optLevel`,
  spelled `O0` … `Og` by `Driver.optLevelName`), at which the replay
  recompiles it: a
  unit replayed at another level could compile to other code;
* `hidden` when the compile's effective visibility was hidden (the last
  `-fvisibility=` was `hidden`; empty otherwise),
  which the replay compiles under (`Opts.hiddenDefault`; issue #245);
* `stack-clash` when the compile was under `-fstack-clash-protection`
  (the last of `-f[no-]stack-clash-protection`; empty otherwise), under
  which the replay re-runs the dynamic-allocation gate
  (`CUnit.dynAllocGate`, *The rule*; milestone 9, 7a);
* the debug setting (`UnitRecord.debugWord`): empty at level 0, else
  `gL:V` for level L (1 or 2) and DWARF version V (2 to 5), at which the
  replay recompiles the unit, with line rows above level 0 (the printed
  assembly, whose hash the record keeps, has them; D1b3a);
* the compilation directory (`CUnit.debugCompDir`, the mapped physical
  working directory) at a debug level above 0 (empty when a map gives it
  that spelling), empty at level 0, from
  which the replay gives the `.file 0` line (*Line tables*; D1b3b);
* the values of `CPATH` and `C_INCLUDE_PATH` at the compile, empty when
  unset, which the frontend's preprocessing reads from the driver's
  environment: the replay sets them so, whatever the link's environment
  has, and restores them after (`CUnit.withRecordedSearchPaths`; PR 61's
  third review);
* the expansions of `__DATE__` and `__TIME__` at the compile, as the
  built-in preprocessor spells them, quotes included (`"Dec 22 2026"`,
  `"21:15:00"`: C17 6.10.8.1p1's forms), when a file it read (the
  source, a header, an `-include` file) or a `-D` operand (its bytes,
  name and value) names either macro, or when the preprocessed output
  holds the text of either expansion (`Intake.transTime`); both empty
  otherwise, so that the object of a unit that does neither does not
  depend on when it was compiled. Either scan can record the pair without
  an actual expansion, and that unit's note then depends on the time of
  the compile: a name in a skipped group or in a `-D` name
  (`-DAPP__DATE__=1`) for the byte scan, an ordinary literal that spells
  the compile's expansion (`"Jan  1 1970"` at epoch 0, say) for the
  output scan. The replay expands the two macros with them
  (`CUnit.compileRecorded`), so that it translates as the compile did,
  whatever the time and `SOURCE_DATE_EPOCH` at the link or the check. A
  unit that forms either name by token pasting (`__DA ## TE__`, C17
  6.10.3.3p3 and 6.10.3.4p1) is found by the output scan when the
  expansion's text survives in the output; one whose expansion leaves no
  text and that names neither macro records neither, and its replay
  expands its own (a refusal as stale when the assembly differs). A
  record with one of the two, or with one not of that form, is
  refused;
* the count of the preprocessor arguments (a decimal, NUL-terminated
  like every field; `0` with none), then the arguments in order (`-D`,
  `-U`, `-I`, `-include`, `-pthread`), as `frontendOptions` reads them;
* the count of the debug prefix maps (a decimal; `0` with none, and
  always at level 0), then each map's old and new prefixes, in
  command-line order, under which the replay compiles the unit (the file
  table's names are the printed assembly's; D1b3b). A record with a
  compilation directory or maps at level 0 is refused.

The check never trusts a record for soundness: it recompiles the unit
(a source unit from its source; a frozen unit from its AST record,
`-fvcc-frozen-record=` in a link, `--ast-record=` under `--check-image`:
*Frozen units*, docs/LVCC-COMPILE.md, *Checking an image of frozen
units*), and the image must match the recompiled model, as with `--c-unit`. A
unit that recompiles to assembly of another hash than the recorded one
is refused (PR 61's third review): the image holds the old object's
bytes, and what the recompiled unit no longer defines would otherwise be
taken for foreign code. The message names the source and says to
rebuild the object.

**The pre-scan** (`UnitRecord.prescan`). The check needs its link flags
(`-Wl,-z,now -Wl,--emit-relocs`, `hostLinkArgs`, or the freestanding
ones). So before a final link, the driver reads the records in
the link's inputs, in the linker's order: each explicit object, archive
(its members; thin archives too, including GNU `ar -T`'s references into
a regular archive, `/NAMEOFFSET:MEMBEROFFSET`) and shared library, each
`.s`/`.S` input (from its text, `notesOfAsm`, in linear time), and each
`-l` library resolved as ld resolves it. That means the `-L` directories
in the order gcc gives them to ld: the driver's `-L`, then gcc's library
path (`gcc -print-search-dirs`, with the user's `-B` and `--sysroot=`;
a `-B` directory is among them), then the linker's `-Wl,-L`, which gcc
passes where they appear, after its own (PR 61's third review), then the
`SEARCH_DIR`s of GNU ld's default script, which ld searches after every
`-L` (Codex round 6 on PR 61): the script of the linker gcc runs (with
`-B` and `-fuse-ld=`), read against the sysroot ld is given (the last
`-Wl,--sysroot=DIR`, which overrides the driver's `--sysroot=`; Codex
round 1 on PR #128) (`UnitRecord.ldDefaultDirs`: `/usr/local/lib64`,
say). A link with a linker script of its own (`-T`, `-Wl,-T`)
or the linker's `-Wl,-nostdlib` does not search the default script's
directories; the scan searches the `-L` directories alone. A `-l` not
found there refuses a link with records rather than guessing
(`ownLinkScript`; Codex round 1 on PR #128): with a script of the link's
own, ld would look for it in that script's `SEARCH_DIR`s, which the scan
does not model; under `-Wl,-nostdlib`, ld ignores the `SEARCH_DIR`s of
a script it reads after it, a `-T` one too, and searches the command
line's directories alone (Codex round 2), but keeps those of a script
read before it (`-Wl,-T,s.ld,-nostdlib`). Nor is the order modelled in
which ld adds a script's `SEARCH_DIR`s among the `-L` directories: a
script's directory can come before a later `-Wl,-L`, so that ld finds
another copy of a library than the scan does. Neither is a gap in the
check: a library the link loaded that the scan did not read is found in
the map, and a link with records in it is refused then (Codex round 5
on PR #128). What makes the search one the scan
does not model is refused for a link with records, not guessed at (Codex
rounds 2 to 4 on PR #128): the linker's `-Y` path; a sysroot forwarded
in another spelling than `--sysroot=DIR` (`-Wl,--sysroot,DIR`,
`-Wl,-sysroot=DIR`, which GNU ld does not honour as its sysroot), and a
`--sysroot=DIR` word that is another option's operand
(`-Wl,-u,--sysroot=DIR`), which GNU ld still takes for its sysroot; a
default script of the link's own (`-Wl,-dT`, with which ld still
searches its built-in directories); a `-T` script with an `INSERT AFTER`
or `INSERT BEFORE` command, which augments the default script instead of
replacing it (`scriptInserts`), or with an `INCLUDE`, which the scan
does not follow (commands are read outside parentheses:
`INPUT(INCLUDE)` and `INPUT(INSERT AFTER)` name files), or that is not a
file as named, which ld would look for in the `-L` directories, or not
a regular file (a FIFO, which the scan does not open, as reading it
would consume it; `scriptWhy`); a `-fuse-ld=X` for
which gcc names a linker other than `ld.X` (GCC 11's `-fuse-ld=lld`,
`linkerSelectionProblem`); an executable `real-ld` or `collect-ld`
where collect2 looks for its linker, which it runs in preference: gcc's
program prefixes (`-B`, `COMPILER_PATH` and its own, as `gcc
-print-search-dirs` gives them; not `PATH`, where collect2 looks for
`ld` alone; `linkerOverride`). The
search is in the
link's effective state: static from the start for a freestanding link
(the `-static` that `freestandingLink` adds) or the driver's `-static`,
then `-Bstatic` and `-Bdynamic` (and their other spellings) where they
appear, `--push-state` saving the state and `--pop-state` restoring it.
A candidate ld cannot link into an x86-64 link is skipped, as ld skips
it (`UnitRecord.compatible`): an ELF file of another class, byte order
or machine, or an archive whose ELF members all are (a thin archive's
member whose file is gone passed over, as when the archive is named, but
for its first member, which ld probes to judge the archive: a thin
archive whose first member is gone cannot be judged); a linker script (a
`libc.so` that is one) can be linked, unless one of its `OUTPUT_FORMAT`
directives selects a format other than `elf64-x86-64` (any other, known
to BFD or not, which ld skips as incompatible; under `-Wl,-EL` a
directive of three arguments selects its third, which the scan does not
model: such a script cannot be judged). The directives are read from the script's
tokens (`UnitRecord.scriptTokens`, `scriptFormats`): not inside a
`/* … */` or `#` comment, nor a quoted name (Codex round 6 on PR 61 and
round 1 on PR #128). What the scan cannot model (a
`--pop-state` without a `--push-state`, a `-L` read against the
sysroot, a candidate it cannot judge, such as an archive of both 32- and
64-bit members, a `-l` outside the `-L` directories with a script of the
link's own) refuses a link with records. A candidate it cannot judge is
read as far as judging it needs (a thin archive whose first member is
gone is judged no further); its unit records are not scanned (Codex
round 3 on PR #128). ELF files
with extended section numbering are read, the section header table
bounded by the file and the name table's index by the count before any
header is read (as `VerifiedCC.Target.Elf` reads them). An archive's
member that is no ELF file for the target (a 32-bit object in an
archive named on the command line) carries no records, as ld skips it,
and a thin archive's member whose file is gone is no error unless the
link includes it, which its map then shows (`memberNotes`; PR 61's fifth
review). Only a static input can carry records into a link. A shared
library's records (a checked library's, or those of recorded objects
that `gcc -shared` linked) stay in it and are not the link's, whether
the link names the library or a linker script loads it: the library is
foreign, part of the link's environment (PIC PR 6c, #722; *Shared
objects*). A link whose static inputs carry records is a link
of C units: it gets the check's flags and the check, and is held to the
check's scope (`linkRefusal o true`: in an executable's link a user's
`-static` or `-z lazy` gets the note, or the refusal under
`-fvcc-require-image-check`; under `-shared` both are refused, *Shared
objects*). A
link of purely foreign objects is linked as before, with gcc's defaults
(under `-shared` it is refused: *Shared objects*).

**The check after the link** (`Driver/Main.lean`). The linker
concatenates the notes of exactly the inputs it links, archive members
and `-r` partial links included, so the staged output itself lists its
lean-cc units. The driver reads them (`notesOfFile`) and requires each
one to be a unit compiled in the invocation or a record the pre-scan
found. A unit the pre-scan missed (an object named by a linker script's
`INPUT`, for example) fails the link, and its output is removed even for
a link that is otherwise not checked, so a missed unit never goes
unchecked. The link also writes a map (`-Map`, in a private directory;
the user's map file is a copy of it, made after every check), which names every input that gave the link
a section, kept or discarded (`UnitRecord.mapOwners`): every record of
every such input must be in the output (`ownersRecords`, which reads each
archive once), so a unit whose note a linker script discards while
keeping its code fails the link rather than passing as foreign code. The
map is read by the columns ld prints (`mapRowOwner`: a section's name,
its address at column 16, its size, then the file), never by how a file
name is spelled (`0x1.o` is a file), and a row that cannot be read so
fails the link. Without a map that can be read the link fails; a map on
standard output (`-Wl,-M`, `--print-map`, `-Map=-`) is refused for a
checked link. A map names an archive's member by its name alone, so an
archive with lean-cc's units and two members of one name (GNU `ar` keeps
the base names of `d1/common.o` and `d2/common.o`) fails a link that
includes one of them: which one is not known. This refuses some links
that are sound (a limitation: give the members distinct names). A row
`lib.a(debug).a(helper.o)` may be a member of `lib.a` or of
`lib.a(debug).a`: it is the member of the one archive that has a member
of that name (`pickSplit`, records or not), and it fails the link when
several do, or none does and the link has lean-cc units (PR 61's third
review), or when an object file of the row's name exists too (PR 61's
fourth review). The map's `LOAD` rows name every file the link loaded,
a shared library a linker script's `INPUT` named among them, which the
pre-scan did not see and whose notes are not copied into the image: such
a library is foreign whatever records it carries, as a named one is
(PIC PR 6c), and a `LOAD` row that names no file the driver can find
refuses the link (`mapLoads`; PR 61's fourth review), but for GCC's LTO partition
objects (`TMP/ccXXXXXX.ltransN.ltrans.o` in gcc's temporary directory,
`isLtransTemp`, `gccTempDir`: the first of `TMPDIR`, `TMP`, `TEMP`,
`/tmp`, `/var/tmp` and `/usr/tmp` that is a directory this process may
read, write and search, `tempDirUsable`; Codex round 6 on PR 61 and round
1 on PR #128), which gcc removes before it returns, in a
link with an input of GCC LTO bytecode (a `.gnu.lto_` section): their
code is foreign, as lean-cc's objects are never LTO bytecode (PR 61's
fifth review). A link
outside the check's scope (a user's `-static` or `-z lazy` in an
executable's link; `-shared` refuses them) replays nothing: it gets the note, and `-fvcc-require-image-check`
refused it before it ran. Each other source unit's record is replayed
(`CUnit.compileRecorded`; a frozen unit's from its AST record, *Frozen
units*): the frontend runs with the recorded options,
and the unit is compiled with the recorded tag rather than a fresh
`uniqueTag`, with the code model of the recorded PIE or PIC level, and
with the recorded visibility (`hidden`: `Opts.hiddenDefault`), whatever
the link invocation's `-fvisibility=` (a unit recorded hidden replays
hidden beside a default one, tests/visibility's mixed replay), and at
the recorded optimisation level (so a link at the default level still
checks a unit compiled at `-O1` as it was compiled). A unit compiled in the
invocation is taken from memory and not replayed. Then the same
checking runs as for C compiled in the invocation. For `-nostdlib`,
first `CLinkCheck.mainProblem`, over every unit the link carries: one of
them must define `main`, with external linkage, returning `int` and
taking no arguments. The check takes a definition whose empty list
declares no parameters (C17 6.7.6.3p14). Under `-std=c17` and earlier
the intake takes a definition without a prototype at any linkage
(docs/design/SLICES.md, *Functions without a prototype*), so a bare
`int main() { ... }` is taken there too (`tests/intake/accept/main-empty.c`,
also freestanding), and a K&R `main(argc, argv)` with the C library only
(`tests/intake/accept-libc/main-knr.c`). One with a prototype `int main(void);`
before it is taken (the definition's declarator then has the composite
type, with the prototype, 6.2.7p3-4). So is one with the prototype only
after it. There C17 does not change the definition's type: the
identifier at the later declaration has the composite type
(6.2.7p3-4), but the intake reads the frontend's merged entry for the
function, after elaboration, which has the prototype. `int main(void) { ... }` is taken; C23's
`int main()` is a prototype. That `main` has this type is the
driver's startup contract for a freestanding link (C17 5.1.2.1p1: there
the entry point is implementation-defined). Then two units with one tag are refused, and the
discards are read (*Units the link discarded*). Then, over the units the
link kept: `CLinkCheck.problem`, `ifaceProblems`, the image check, and
for `-nostdlib` the startup's call of `main`. A unit replayed but
discarded whole is listed, not compared, and its declarations are not
checked against the kept units. The output is published only
if the check passes. A link that included none of the recorded units (an
archive of which it took no member), or whose units have no code or data
(declarations alone, `CUnit.hasCheckedBytes`; a unit with a common
definition is a third case, checked, *Links with common symbols*),
checks nothing: in an
executable's link it gets a note (under `-shared` it is refused, *Shared
objects*), and `-fvcc-require-image-check` refuses it after the link,
publishing nothing. A link that is not checked (foreign objects only) writes its
output in place; its records are read only if this link wrote it (its
device, inode, size and time changed), so a linker query such as
`-Wl,--version` neither reads nor removes an existing output, with the
exception *Inputs* gives: when an earlier step writes the output, a
dependency file say (`-MD -MF app main.S -Wl,--version -o app`, the
default of `-MD main.S -Wl,--version -o app.d`, or another name of it),
that write's changed stamp is taken for the link's output (not for an
output named `-`, whose stamp is read as standard input's, #634), so the file
(now the dependency file) is read for records as a written output is. At
`/dev/null`, whose stamp a write does not change, the link counts as
written unless the linker is given an option after which GNU ld writes
nothing (`Driver.linkerNoOutput`: `--version`, `--help`, `--target-help`,
`--print-sysroot`; Codex round 6 on PR 61, rounds 1 and 2 on PR #128).

A record's options reach no subprocess unless the frontend takes them
(`CUnit.replayOptions`, the same allowlist as for a compile,
`frontendOptions`). They are checked when the unit is replayed, after
the staged link: a record whose options the frontend does not take
refuses the link, and its image and map are not published (*The threat
model*). The pre-scan reads the
records of the inputs it resolves and can read, archive members
included (with the exceptions of *The pre-scan*: a member not for the
target, a thin member whose file is gone, an input a linker script
brings in, which the checks after the link catch within the reach
*Inputs* states); only the units the
link included are replayed (and, in a checked link, every
`-fvcc-frozen-record=` given, when the image carries a frozen note:
*Frozen units*). The files the replay reads are not
protected from the build's own writes: a write before the replay that
clobbers one (a dependency file named over a recorded unit's header,
say) and so stops its recompilation or changes its assembly refuses the
link, so the worst case is a false failure, never a false pass; a write
after the replay (the copy of the user's map) does not affect it. Under `-###` the inputs are not
read, so the plan of a link of objects says it is conditional: with
records, it would get the check and its flags.

**The working directory of the replay.** The replay runs in the
recorded directory, with the source path and the arguments spelled as
they were, so `-include config.h` finds the header as it did (GCC's
`-include` looks in the working directory first, then along the
quoted-include search chain; but the frontend's own header cache is the
caller's, so an `-I` naming the compile's cache can select another header,
and the replay is then refused as stale if the assembly differs,
`CUnit.callerDirVars`) and `__FILE__` is the
same. `lean-c-frontend`'s options have no working directory, and its
built-in preprocessor, its default, which supplies the text the replay
elaborates, reads
against the process's own directory, so the driver enters the recorded
directory for the replay and returns afterwards (`CUnit.withRecordedCwd`;
a directory that cannot be entered is refused). The frontend's host
compiler, which it runs for its probe of the environment (and for its
external preprocessor, which a replay does not use), runs there too: it
is a script in a private directory
(`CUnit.replayCppScript`; the directory made by `Driver.mkTempDir`, as
every scratch directory) that inherits that directory,
clears `DEPENDENCIES_OUTPUT` and `SUNPRO_DEPENDENCIES` (so that the replay
writes no dependency file, in a link and under `--check-image=FILE`), and
runs gcc as the caller's `PATH` finds it from the caller's directory
(`CUnit.resolveHostCC`), with that `PATH`, its relative and empty entries
made absolute against the caller's directory (named through a link in the
private directory when it has a `:`; a private directory with a `:` too
is refused, and `TMPDIR` should then name one without), so that a
wrapper's companion on a relative entry is the caller's (#385, a1). An
entry beginning with `~` is kept as it is, for bash, which reads `~/bin`
as the home directory's from any directory. Not covered: an entry
beginning with `~` read any other way (literally, as `execvp` does, or
bash's `~+`), an absolute path whose meaning depends on the current
directory (`/proc/self/cwd`, or a link into it), a candidate that fails
with an error other than not being there (a symbolic-link loop), which
the launcher would stop at and the replay passes over (a file it may
not execute, `EACCES`, both pass over), a script whose interpreter is
missing, which the launcher passes over and the replay takes, and then
fails, a wrapper that
chooses its toolchain by the directory of its own `$0`, and a `PATH`
that grows past the system's limits once made absolute. A relative `XDG_CACHE_HOME` or `HOME` (where the frontend writes
its own headers) or `TZDIR` (the time zone database of `__DATE__`,
`__TIME__` and `__TIMESTAMP__`) is the caller's: it is read against the driver's directory
meanwhile. A record's working directory must be absolute
(`UnitRecord.decode`). The replays run one after the other. A limit: a
directory replaced or renamed during the build is outside what lean-cc
defends against. The frontend's guard against those two variables
(`frontendSlice`, which refuses a compile and `--check-image --c-unit`
while either is set) sees them unset in a replay (`CUnit.replayGetEnv`),
as its preprocessor does, so a replay is not refused for them.

**Units the link discarded (`--gc-sections`; issue #244).** A linker
that garbage-collects sections (GNU ld or lld with `--gc-sections`, which
Lake's default link passes) can drop a recorded unit nobody refers to.
Its record stays: the notes are not allocated, and unless a linker script
discards them (*The check after the link* refuses that for the driver's
own links: it reads each input section named `.note.vcc.unit` its map
lists (`UnitRecord.mapNoteRows`, one per row, so a file included twice,
directly and as a thin archive's member, counts twice). The reader
accepts only that shape: one among the map's discarded input sections (a
script's `/DISCARD/` of it) or placed in an output section other than
`.note.vcc.unit` (a script moving or renaming it, where it is not read)
is refused, whatever file it came from, as is a map line the reader
cannot parse (docs/COMPLETENESS.md); each one kept counts its file's
records once, and the image must carry each record at least as many
times; an input section of another name is foreign and not read,
the name read whole, trailing spaces included (`".note.vcc.unit "` is
another name); an object with records and more than one input section
`.note.vcc.unit` (a partial link that kept them apart) is refused, as
its rows cannot be told from copies of it (docs/COMPLETENESS.md);
`--no-print-map-discarded`, which would leave the discarded input
sections out of the map, is refused with a checked
link; the standalone check has only the image's notes and cannot tell),
the linker copies them whatever it discards. Before the
check, the image's symbol tables are read against each recorded unit
(`ImageCheck.discards`, `unitDiscarded`, `discardsOf`):

The symbols read are the symbol table's defined ones (`.symtab`, of any
binding, but for section, file and thread-local symbols and the
TLS boundary markers `Elf.File.tlsBound` recognizes (the linker's
markers at the start or end of a TLS section or of the `PT_TLS`
segment, which may lie inside the segment, at the end of `.tdata`
before `.tbss`), `Elf.File.definedSymbols`) and the dynamic symbol table's defined ones
(`.dynsym`); an undefined symbol (a weak reference, say) is a reference,
not evidence. The anchors and the local labels are looked for in the
symbol table alone, the names the unit defines in both.

* every label that places one of the unit's pieces (its anchors) is a
  symbol of the image's symbol table: the unit is kept, and checked. So
  is a unit with a piece that starts with no label (which the placement
  then refuses) and a unit with no pieces: declarations alone, which
  leaves the check nothing to compare if no other unit has code or data,
  or a unit whose only definitions are common symbols, which is a kept
  common-only unit, checked through the link's evidence (*Links with
  common symbols*);
* none of its anchors is, and nothing else of the unit is in the symbol
  tables either (no defined global or weak symbol, in `.symtab` or
  `.dynsym`, of a name the unit defines, and no defined local symbol in
  `.symtab` of one of its other local labels, such as its
  internal-linkage objects and functions and the labels the compiler
  generates, which its tag qualifies; a common definition of the unit is
  left out of this lookup, since a merged common can survive the unit,
  and its retention is decided by the allocation check instead): the
  link discarded the unit whole. If the unit has a common definition,
  the link is refused (`commonDiscardedUnit`: its request took part in
  GNU ld's resolution, before garbage collection, and may have set the
  allocation's size), before the classification's other diagnostics and
  its filter run. Otherwise it is no unit of the checked link: the check runs over the units the link kept (the
  theorems' `LinkedFrom` of those units), and the discarded unit is
  named on standard output, by its record, one line per occurrence of
  the record in the image (under `--certificate=`, a repeated frozen note
is refused before the discards are read, so nothing is listed then; two copies of one object give two lines, as
  does a partial link, `ld -r`, holding two; a line feed, carriage return or backslash
  in a field is written `\n`, `\r` or `\\`, so a line is one up to its
  line feed; other Unicode line separators, U+2028 say, are written as
  they are):
  `lean-cc: IMAGE: discarded unit PATH (canonical CANONICAL, tag TAG,
  hash HASH, compiled in CWD): ...` for a source unit (a frozen unit's,
  replayed from its AST record, in a link or under `--check-image`, is `lean-cc: IMAGE: discarded
  frozen unit ROOT/PATH (namespace NAMESPACE, tag TAG, hash HASH): ...`,
  its logical root and path), where `HASH` is the record's
  FNV-1a hash of the unit's assembly, as the object's `.note.vcc.unit`
  holds it. The fields help identify the discarded record; within one
  image the tag identifies it (two distinct records with one tag are refused,
  below), and identical records give identical lines. They do not
  identify an object across invocations: two compiles of one source
  whose options differ but change nothing in the assembly (an unused
  `-D`) have one path, tag, directory and hash. A consumer establishing
  that its object's record is the one listed compares the records
  themselves, its object's `.note.vcc.unit` descriptor with the image's. **A discarded unit's record certifies
  nothing**: no theorem is about that unit in this image, and nothing of
  it is compared with the image. A consumer of a record
  (docs/LVCC-COMPILE.md) must check that its unit is not among them;
* anything else is refused: some anchors in the image and others not
  (the link kept part of the unit, which `LinkedFrom`, placing every
  section of every object, cannot describe), a unit the image carries
  `n > 1` identical records of with an anchor there fewer than `n` times
  and not none (some copies, or parts of them, kept and others discarded,
  which cannot be told apart; `copiesProblem`), or no anchor but another of
  the unit's symbols (whether the unit was discarded cannot be told: an
  image whose local symbols were stripped, `ld -x`, is one). A unit
  classified as kept is still placed and compared: every copy kept with
  its anchors repeated (`copies2`) is refused at placement, which needs
  each anchor to name one symbol. The units
  established as discarded are still listed before the refusal.

Two distinct records with one tag (one source compiled twice, with
other `-D`s, say) are refused before the discards are read, by both
entry points: the classification tells units apart by their anchors'
names, which the tag qualifies (identical records, two copies of one
object, are counted instead). The discards are read only after every
record that needs it has been replayed (a unit compiled in the
driver's invocation is taken from memory): a record that cannot be
replayed, or replays stale, refuses the link first, and nothing is
listed (the classification needs each unit's pieces, which only its
compilation gives; *Failures*). The listing is written, and flushed,
before the diagnostics of the checks that follow it (a linker's own
messages, `--print-gc-sections`, come before it).

A discard is established only with a witness that the image's local
symbols were not stripped: a unit's local anchor retained in the image
(every C unit's `.text` anchor is local; a unit the link kept part of
counts, though it is refused; a local symbol of one of the unit's own
definitions does not, since `-x` keeps the hidden definitions the
linker made local, `ImageCheck.localWitness`). It shows the link did not strip every
local anchor (`-x`); a link that strips some local symbols and not
others (`-X` drops only temporary ones, which no anchor is) is not
told apart from one that strips none. Without one (`ld
-x` strips every local anchor), the check cannot establish that the
units that seem discarded were discarded, and
the link is refused, as is one whose units all seem discarded (nothing
would be compared with a model): by `--check-image=FILE`, and by the
driver's own link, which then publishes nothing, with or without
`-fvcc-require-image-check`. Such a refusal names the units on standard
error and lists none on standard output: none is established as
discarded. Under `-nostdlib` the driver first requires a checked
prototyped, external, zero-parameter `int main` definition among the
units the link carries (*The check after the
link*), before the discards are read. An image without a symbol table is refused by
the reader, as before. The reading assumes the symbol tables are the
linker's own: a link that edits them unit by unit (GNU ld's
`--retain-symbols-file` keeping one unit's anchors and not another's),
or an earlier link of its inputs that did (an `ld -r -x` that stripped
one recorded unit's anchors in an aggregate whose code the final link
keeps), is outside what the check defends against (*The threat model*); whatever
it makes the check call discarded is foreign code to the model, of which
no theorem says anything, as for an object whose note was removed
(*Foreign code*; in an executable's link: under `-shared` an input
section of an object without records, other than GCC's CRT objects', is
refused, *Shared objects*). Units given with `--unit` or `--c-unit` are not read
this way: every piece of each must be placed in the image (a unit of
declarations alone has none, and neither has a unit whose only
definitions are common symbols, whose commons are checked through the
link's evidence, *Links with common symbols*), and nothing is listed. Only the check from
the image's records lists discarded units.
The check writes no machine-readable output; the lines on standard output
are its listing of the discarded units.

**Foreign code.** An object without a record (gcc's, assembly, a
library) is foreign, as before: its code is the environment's. Removing
a lean-cc object's note (`objcopy --remove-section .note.vcc.unit`) makes
that object foreign too: it is then not verified, and nothing claims it
is.

**Failures.** The link fails, and nothing is published, when:

* a recorded unit cannot be replayed (its source is gone, or it is now
  outside the slice);
* its recompiled assembly hashes differently from its record (the
  source, a header or an option changed since it was compiled): rebuild
  the object. A known limit: `__TIMESTAMP__`
  depends on the modification time of the file it is expanded in (the
  source file or a header) and on the time zone when the replay runs
  (`SOURCE_DATE_EPOCH` does not fix it, and touching a header can change
  it; when the file's metadata or the local zone cannot be read it is
  the placeholder `"??? ??? ?? ??:??:?? ????"`, which touching the file
  leaves as it is), and a unit whose
  assembly then hashes differently from its record's fails this way (a refusal,
  never an unchecked image; #385). The standalone `--check-image` of a
  recorded image, when it replays the image's records (not under
  `--loader-only`, nor with the units given by `--unit` or `--c-unit`),
  has the same limit: a changed assembly hash is this stale-record
  refusal, and a matching one lets the other checks proceed.
  `__DATE__` and `__TIME__` are not this limit: the record keeps their
  expansions, which the replay uses (*Checking separate links*), except
  in a unit whose use the record misses (one both scans miss: a name
  formed by token pasting, or by a backslash-newline in translation
  phase 2, C17 5.1.1.2p1, whose expansion leaves no text in the output,
  as in a feature query), which records neither
  and so has the limit; and `SOURCE_DATE_EPOCH` does not fix
  `__TIMESTAMP__` (a rebuild can be stale again when the file's
  modification time or the applicable time zone rules change). A
  standalone `--check-image --c-unit` compiles the units it is given
  from their sources and options, not from the image's notes (even when
  the image carries records): its compile expands `__DATE__` and
  `__TIME__` with its own date and time, or those of the
  `SOURCE_DATE_EPOCH` in effect (plain decimal digits are the portable
  spelling, a Unix time GCC accepts; the two parsers differ elsewhere:
  GCC accepts a leading `+` on a supported nonnegative epoch, which the
  built-in preprocessor does not, and the built-in one reads `1_000` as
  1000, which GCC refuses, so such a spelling can itself make the two
  disagree), so one epoch in effect at the
  compilation and the check makes them reproducible there;
* two units carry one tag (the same file compiled twice, for example
  with different `-D`), so their anchors would be ambiguous: among every
  replayed record, before the discards are read;
* the link discarded part of a unit, or its discards cannot be
  established (*Units the link discarded*);
* the link put a unit into the output that the pre-scan did not find,
  or included a recorded input whose record is not in the output, or
  inputs that carry a record more times than the output does, or its map
  lists an input section named `.note.vcc.unit` among the discarded input
  sections or places one in another output section (a foreign one too),
  or the link leaves the discarded input
  sections out of its map (`--no-print-map-discarded`; all as in *Units
  the link discarded*), or a
  member of a name that two members of a recorded archive have, or a
  member the map names that several archives have, or no archive has,
  or one that is also an object file of that name; or loaded a shared
  library with records (from a linker script), or a file the driver
  cannot find;
* a row of the link's map cannot be read;
* an included unit's record has options the frontend does not take;
* the image does not match, compared with the units the link kept.

A final link of an executable with no record in its inputs and no C
compiled in the invocation is not checked. It gets a note, and
`-fvcc-require-image-check` refuses it before anything runs.
`lean-cc --check-image=FILE` with no `--c-unit` (and no `--unit` or
`--loader-only`) reads the records of `FILE` itself, replays them, and
checks the image against the units the link kept (*Units the link
discarded*), refusing a link whose kept units are all of declarations
alone, which leaves nothing to compare (a unit with a common definition
is not of declarations alone: *Links with common symbols*). Code that no record names is foreign there too. The
check reads `FILE` once and checks those bytes (its records, the image,
and the disassembly of a private copy); its result is about that
version of the file, so a consumer who ties it to a proof must keep
that version, not read `FILE` again afterwards, which may have been
replaced. A frozen unit's record (*Frozen units*) is replayed there from
its AST record, given with `--ast-record=REC`, never from source; with
`--certificate=CERT` every unit note the image carries must be a frozen
one (an object without a note is foreign code, *Foreign code*), in the image once
(without it, two copies of one object are judged by the copy and
placement checks above); the kept ones are compared with the
certificate's programs and profiles in the image's order
(docs/LVCC-COMPILE.md, *Checking an image of frozen units*).

**Links with common symbols** (issue #1068; docs/design/COMMON-EVIDENCE.md).
When a unit of ours contributes a common symbol to the link (its
common-form definitions, taken over every recorded unit, kept or
discarded whole, before the discards are filtered out), the image alone
does not show how the link resolved those names, and the check needs
evidence from the link itself: GNU ld's map and the selected static
inputs it names, each read from its own file. The driver's checked link
and `--check-image` then run the common-aware check
(`ImageCommons.checkFileCommons`) on that evidence (collected by
`Driver/CommonEvidence.lean`) and on each unit's replay, which is
printed and assembled with the driver's own assembler (`gcc -c -x
assembler`, as for the startup object) so that its symbol table can be
compared with the unit's input; without such a unit they run the check
as before. The driver's own link already writes and reads the map; it
reads the inputs right after the link. `--check-image=FILE` takes two
options for it:

* `--link-map=FILE`: the link's map, as GNU ld's `-Map` wrote it;
* `--link-dir=DIR`: the directory the link ran in, against which the
  map's relative input paths are read (default: the current directory).

A check whose units contribute a common is refused without
`--link-map` (`commonNoMap`), and with a registered `--unit`
(`commonRegistered`). The standalone check rests on the standalone
correspondence premise (docs/TRUST.md, *Links with common symbols of
ours*): the map is the one GNU ld wrote for this image, and each file it
names still holds the bytes the link read. A map is reusable only with
its inputs. The driver's own maps name its temporary objects and its
private `vcc-start.o`, which it deletes, so a standalone check of such a
link cannot read them and is refused (`commonInputUnknown`). A link to
be checked standalone needs every object of the link, its startup
included, to outlive it: the user's own objects (compiled with `-c`
first, then linked) with a hosted startup, or a freestanding startup
the user supplies and keeps. The evidence is GNU ld's map, so a link by
another linker (`lld`, say: *Lean's Lake*) whose units contribute a
common is refused. For a freestanding link, the check of the startup's
call of `main` reads the linked program the common-aware check accepted.
The refusals, including those of links GNU ld accepts, are listed in
docs/TRUST.md, *Links with common symbols of ours*.

**Paths in executables.** A source unit's record holds build paths (the source, its
canonical path, the directory, the `-I` arguments; a frozen unit's holds
only logical names, *Frozen units*), and the linked
executable keeps the notes, outside its loaded image. This is accepted.
No prefix map rewrites them: `-ffile-prefix-map=` is refused when
compiling or checking C (issue #19), and `-fdebug-prefix-map=` maps only
debug paths (the line table's names and the compilation directory,
*Line tables*; docs/design/HARDENING.md, D1b3b), and at level 0 none are
emitted; the replay needs the real ones. Rewriting them in the published
executable after the check is a follow-up.

**Tests.** `tests/run.sh`, *Separate links*: separate
compiles in another directory with a relative `-I`, then a link that is
checked, refused when the check cannot run, and runs. Also: an `-l`
archive, a `-r` object and `lean-cc -S` assembly linked alone; a gcc
object and a lean-cc object whose note was removed (both foreign);
a shared library that `gcc -shared` made of a recorded object, named
and loaded by a linker script (foreign, PIC PR 6c);
`--check-image=FILE` from records. Negative cases: a source changed after
`-c`, a unit brought in by a linker script, both alone and with foreign
code, one source compiled twice, and
`-fvcc-require-image-check` with no records. PR 61's first review adds:
an unused recorded archive under `-fvcc-require-image-check`; a linker
script discarding one unit's note; a map on standard output, and the
user's map file; a linker query next to an existing output; the
dependency-output variables;
`-include` and `__FILE__` in the replay; `-l` in a freestanding link and
with `--push-state`/`--pop-state`; a thin archive of a regular archive;
100,000 lines of foreign assembly; `-###`. PR 61's second review adds:
a record whose options the frontend does not take, in an object (refused,
nothing published) and in an unused archive member (its record never replayed, the program linked and run); a
discarded note of `0xb.o`; a relative `CPATH`; a 32-bit `-l`
candidate skipped, and an archive of 32- and 64-bit members refused; two
members of one name; a `-Wl,-z,lazy` link whose recorded source is gone; units
of declarations alone, linked and under `--check-image`; 3000 members of
one archive in the map; `--check-image=FILE` from records on the
fixtures linked by `ld`; and from PR 61's third review, a definition
removed from a source since its compile (the link and `--check-image`
refuse it), a member of `lib.a(debug).a` beside an `lib.a`, a
dependency file written over a recorded unit's header (the dependency
file is published over it, byte for byte, the check fails, and the
seeded output is left as it was), a foreign `main` beside a declaration-only unit under `-nostdlib`, `CPATH` and
`C_INCLUDE_PATH` set at the compile only, and `-B` against `-Wl,-L`
libraries; from its fifth, a lean-cc object with a
`gcc -flto` one, an explicit archive with an unused
32-bit member, a thin archive's gone and unneeded member, and the
number of `gcc -###` plans of a plain `-c` and of a checked link (none)
and of code-model probes (one and none);
and from its fourth, a recorded shared library a linker
script loads, an owner that is both an object and a member, checked
links under `LC_ALL=fr_BE.utf8` (when installed) and the link's
`LC_ALL=C`, a map that cannot be written
(the existing output kept), and `-Wl,-z,lazy -Wl,-M`. #447 adds
`--check-image --c-unit` of declarations alone (one and two units
refused, and with `--loader-only` the conflict reported), and beside a
unit with code, or with only `.data`, `.bss` or `.rodata`, given
first or second, the check run: in both orders, a changed `-D` is
rejected with a code mismatch, a changed `.data` or `.rodata`
initializer with a data mismatch, and a larger `.bss` object as not
fitting its section. The build-system harness
asserts that the build's own link of each program ran the check (a
`check-image` pass in its `--time-report`). In
`tests/lean/DriverTests.lean`, `unit_records` covers the record's
encoding and validation, `notesOfAsm`, and `linkRefusal` with records,
and `unit_record_readers` extended section numbering (and its bounds),
the nested thin member, `mapOwners` on a map ld wrote, `replayCppScript`,
`elfForTarget` and `archiveCompat`, `memberRecords`,
`relativeSearchPath`, `hasCheckedBytes`, the include-path fields and
`pickSplit`, `mapLoads` and `isLtransTemp`.

## Frozen units

`lean-cc --compile-frozen`, as the first argument after response-file
expansion, compiles a program the frontend elaborated in a pinned
environment without its source; that the AST is that elaboration's is
the inputs' account, which the command does not replay (it checks the
manifest against the pinned record, and the AST by the intake's checks
alone) (docs/LVCC-COMPILE.md, *Frozen units*;
docs/design/IMAGE-CHECK.md, section 5). It takes `--ast=FILE` (the
program, in the frontend's encoding), `--pinned-record=FILE` and
`--manifest=FILE` (the pinned record and its manifest, in the frontend's
formats; the AST document must declare every capability of the pinned
frontend's encoding, `sizeof-erased-vm` and `used-externals`, or it is
refused before anything is written: regenerate an AST from an older
frontend pin), `--package=NAME` (nonempty, without `@` or a NUL byte), `-o OBJ` (or `-oOBJ`; the
last `-o` given, as on the source path) and `-fvcc-ast-record=FILE`, all
required, each but `-o` given once (a repeat is refused before the input
documents are read, after response-file expansion, which has read any
response files given), the PIE level (`-fno-pie`,
`-fno-PIE`, `-fno-pic` or `-fno-PIC`, `-fpie`, `-fPIE`; the last given;
required, since there is no host compile whose default it would follow),
and optionally `-O0`, `-O`, `-O1`, `-O2`, `-O3`, `-Os` or `-Og` (no
other `-O` level; the last given, `-O0` with none: the level the unit is
compiled at, as with `-c`, which its record and its note name and the
check replays), `-f[no-]function-sections`, `-f[no-]data-sections`
(as the driver takes them: provenance), `-f[no-]stack-clash-protection`
(the last given: recorded in the note and the record, and the setting
of the dynamic-allocation gate, *The rule*) and
`-fvisibility=default`; any other argument is refused. The program
compiled is the one `--ast=` decodes to, and the pinned codec represents
every program it encodes (#480, lean-c-frontend#276): what a frozen compile refuses by the round trip
(`Frozen.roundTrip`) is a program or unit with a type-table entry of more than 4096
nodes as a tree, before anything is written (a frozen compile has no
form without a record, so the remedy is a type with a smaller expanded
tree). The library entry `Frozen.compile`, given the elaborated program
in memory, also refuses one its encoding does not read back as, which
the pinned codec gives none of (the remedy would be the frontend's
encoding carrying the field, #480). The destination
rules and the record's publication are those of `-fvcc-ast-record=`
with `-c` (*How each step is carried out*), though the host assembler
writes a private `unit.o`, which the command then writes to the
destination, synchronises and reads back itself; and neither may be one of the inputs or the
other output: the same regular file by device and inode, also through
a descriptor (`/dev/stdin`, `/dev/fd/N`, `/proc/self/fd/N`, of a file
since unlinked). Where a destination exists, an input that is a regular
file whose device and inode cannot be found is refused (the device and
inode of an existing destination and of each input are read with GNU
coreutils `stat -L -c %d:%i`, so a rebuild over a regular destination
needs `stat` on `PATH`, as a fresh compile does not; other spellings
of a descriptor than these are outside what the check follows); a stream (a
pipe) aliases no output, and neither output may be a response file the
arguments were read from (`@FILE`, nested ones included).
The object is assembled by the host `gcc` in a private directory, after
the compile succeeded, and must be an ELF64 x86-64 relocatable object
carrying exactly the unit's record; it is then written, synchronised
(`sync FILE`) and read back exactly, and only then is the record
published. If the object cannot be synchronised or does not read back,
the command fails (exit 1) and the record is not written: the object's
destination may have been overwritten, and can hold incomplete bytes or
bytes other than the compiled object's, so it is not to be taken for
the new object; an earlier record at the record's destination is left
as it was, and the
check accepts it with the new object only if the object's SHA-256 and
size are the ones it names, and the replay's assembly digest and the
object's note are the record's (that the object's bytes are that
assembly's rests on the host assembler, docs/LVCC-COMPILE.md); an
earlier compile of the same inputs, or with other provenance-only
settings, the section flags, can have written such a record. The
object's unit record is a frozen one (`vcc-unit-frozen-3`). A checked
link by lean-cc (*Checking separate links*), hosted or freestanding,
replays each frozen note the image carries from its AST record, given
with `-fvcc-frozen-record=FILE` (repeatable; only in a final link), never
from source: the record whose replay gives exactly the note (its tag,
assembly hash, PIE level, optimisation level, stack-clash setting, namespace, root and path), as `--check-image
--ast-record=` binds it. A frozen note with no such record (none given,
or a stale one, of a unit rebuilt since, or one of another PIE or
optimisation level)
refuses the link, by name, before the image and the linker map are
published. When the image carries a frozen note, every record given is
read and replayed first, so one that cannot be replayed (unreadable,
of an incompatible version, toolchain or pins, a C source's) refuses the link, and so does a record
given twice; a replayed record of a unit the link did not include (an
archive member it took nothing from, say) is then neither used nor
refused (unlike `--check-image`, which
refuses an `--ast-record=` of a unit the image does not have: there the
records are of one image's units, here of the link's inputs). The replayed frozen units are then checked with
the link's source units, as source units are: one tag per unit (two
distinct frozen notes of one tag are refused, identical ones following
the copy rules; two frozen units of one package name, manifest and path have one tag, so
two packages' units of one path link only under distinct package names
or manifests), the
discards (a frozen unit's line is the frozen form above), the C units'
link (`C.Linked.WF`) and the image's code and data. `--check-image` without explicit
units (`--unit=`, `--c-unit=`) and without `--loader-only` replays it
from its AST record (`--ast-record=`), and refuses it, by name, without
one (docs/LVCC-COMPILE.md, *Checking an image of frozen units*). A partial link (`-r`)
replays no note, and neither checks nor refuses it; an unchecked final
link replays none either, but its inventory of the output's notes
(*Checking separate links*: each must be a unit compiled in the
invocation or one the pre-scan found) refuses a frozen note in the
output it reads that the pre-scan did not find (an output that reads back empty, such as
`-o /dev/null`, has no notes to inventory; an output that cannot be read
fails the link at the inventory). `lean-cc --check-ast-record`
checks a frozen unit's object against its record.

## How each step is carried out

`Driver/Build.lean` turns the options into a plan of steps (`planPreprocess`,
`planBuild`, pure and unit-tested in `tests/lean/DriverPlanTests.lean`),
then runs it (`execute`), or prints it for `-###`.

| Step | Carried out by |
|---|---|
| compile a C input to assembly | the verified backend: the `compile` function passed to `build` (`compileToAsm` in `Driver/Main.lean`: lean-c-frontend, the first-slice intake, `Compile.compileUnit`, the asm library's printer), with the code-generation settings; shown by `-###` as `"lean-cc" "-cc1" IN "-o" OUT`, followed, for C with a dependency file, by the dependency options the step carries out (`-MD`, shown so for `-MMD` too, `-MF SCRATCH`, `-MP`, `-MT`/`-MQ` targets). The backend is given the user's C source, which lean-c-frontend preprocesses itself; the step writes the dependency file from the files that preprocessing read (*Dependency files* above; `Driver/DepFile.lean`) |
| publish a dependency file | the driver, for compiled C, and for every unit when several share the file (`shareDepFiles`, assembly with preprocessing among them, each writing a scratch file); shown by `-###` as `"lean-cc" "-copy" SCRATCH... FILE` |
| assemble generated assembly | `gcc -c -x assembler`, with the user's `-B` and `--sysroot`, and, for C compiled at a debug level above 0, `-Wa,--gdwarf-N`, the compilation directory's rule (`-Xassembler --debug-prefix-map=...`, when a map renames it) and `PWD` set to the physical working directory (`Build.debugAsmArgs`, `Build.assembleEnv`, *Line tables*, *Prefix maps and the compilation directory*) |
| preprocess C (`-E`, `-M`, `-MM`, and the side pass of compiled C under `-save-temps` or `-H`, which writes no dependency file) | the `CppCommand` passed to `preprocess` and `build`; by default `hostCpp`, the host `gcc -E` |
| preprocess or assemble the user's `.S`/`.s` | the host `gcc`, with the forwarded flags |
| assemble the startup code of a freestanding link | `gcc -c -x assembler`, in a private directory |
| link | the host `gcc` (and so the system linker), with the link items in order; for a freestanding link of C (`-nostdlib`), `-static -no-pie -Wl,--emit-relocs` and the startup object first; for any other link of C (compiled here, or recorded in its inputs), `-Wl,-z,now -Wl,--emit-relocs` first (`Driver.hostLinkArgs`), then, under `-shared`, `-shared -Wl,-z,relro -Wl,-Bsymbolic-functions` (`Driver.sharedLinkArgs`, *Shared objects*); for an executable no `-pie` or `-no-pie` but the user's: gcc's own default, from its specs and the link's options, decides the kind, which the check reads from the image |
| write an AST record (`-fvcc-ast-record=FILE`) | the driver, after `-c` of one C file has written its object (`writeAstRecord`, `Driver/Main.lean`; the format is `Driver/AstRecord.lean`'s): the unit's elaborated and post-intake ASTs, the intake's inputs, its `Opts` and settings, the object's digests, the toolchain and pins, and the `lean-cc` executable's digest. Both `FILE` and the object must be absent or regular files; an existing `FILE` must begin with the record prefix (`{"format":"vcc-ast-record"`), it may not be named as the object (`-o`, by real path), and is not replaced if lean-c-frontend's preprocessor read its contents (an `#include`, `#embed` or `__has_embed` of it); it may not be in the directory the frontend writes its own headers into. It is published through a private directory in `FILE`'s directory, synchronised and read back before the rename. A record is written only of a unit whose elaborated program and post-intake unit are exactly what their encodings decode to (`Frozen.roundTrip`, #480): a program the frontend's encoding does not read back as (the pinned codec gives none: it keeps a `bits` width since lean-c-frontend#276, and refuses at encoding the floating constants and depths it cannot keep), or one with a type-table entry of more than 4096 nodes as a tree (4096 levels of pointers, say), fails the compile after its object is written, publishing no new record (an earlier one at the destination is kept, beside the new object), where `-c` without `-fvcc-ast-record=` compiles it. When that refusal fires, compile the unit without `-fvcc-ast-record=` (it has no record a consumer could compare; a frozen compile, which always writes one, refuses the unit instead: *Frozen units*); for the first, should one arise, the frontend's encoding would have to carry the field (#480); for the second, make the type's expanded tree smaller (a typedef is a synonym, C17 6.7.8p3, so renaming one, or spelling it out, changes nothing: fewer levels of function types taking the last, or fewer parameters of it) (docs/COMPLETENESS.md, *Current behaviour*). `lean-cc --check-ast-record=FILE OBJ [--ast=AST]`, as the first argument after response-file expansion, checks a record. Format, invocation and guarantee: docs/LVCC-COMPILE.md |
| compile a frozen unit (`--compile-frozen`) | the driver (`frozenMain`, `Driver/Main.lean`; `Frozen.compile`, `Driver/Frozen.lean`), then `gcc -c -x assembler` in a private directory: *Frozen units* |
| check the linked image | the driver, after a successful link (not under `-###`): the post-link gate of `Driver/Main.lean` (the map, the records, their replay and the listing of discards, any of which may refuse first), then the image comparison, the `postLink` hook of `build`, `CheckImage.postLink` (`Driver/CheckImage.lean`, `docs/design/LINKING.md`), on every link of C compiled in the invocation or of objects with unit records (freestanding, with the C library, or `-shared`, with or without it), against those of them the link kept (the records replayed, then the units a `--gc-sections` link discarded whole listed and left out; *Checking separate links*); a note instead, in an executable's link (`-shared` refuses each: *Shared objects*), for a user's `-static` or `-z lazy` link with the host C library (above; refused instead when it may hold a unit with a common symbol, `commonUnchecked`), for a link that included none of its inputs' recorded units (an archive of which it took no member), and for one whose units have no code or data (declarations alone; a unit with a common definition is checked, through the evidence of *Links with common symbols*), each of which `-fvcc-require-image-check` refuses; a freestanding (`-nostdlib`) link is first refused without a checked `main` (above), whatever the option. `lean-cc --check-image=FILE`, as the first argument, runs the check on its own; `--emit-unit=NAME` prints a registered test unit as assembly |

Every host preprocessing step the driver plans (`-E`, `-M` and `-MM`,
and the host preprocessor of C and `.S`: `Driver.cppCommon`,
`Driver.hostCpp`), and the assembly of the user's `.s` and `.S` inputs,
gets `-march=x86-64 -mtune=generic` first (`hostBaseline`), so that
the predefined feature macros of the steps that preprocess (not a plain
`.s`, which has none) describe the baseline target whatever the host
gcc's own default `-march` is. The frontend's own host probe
(`gcc -dM -E`, with `Target.ccFlags`) is a separate invocation without
them, so with a gcc whose default is, say, x86-64-v3 it sees that
default's feature macros; the frontend's built-in preprocessor derives
its own macros from the frontend's target. The
assembly of the compiler's own output (`-c` of C, and
`--compile-frozen`) does not: that text names its instructions, and has
no macros.

**The backend.** The verified backend is the `compile` function; nothing
else in the driver depends on it. When C goes through `lean-c-frontend`,
its preprocessor command (which has its own predefined macros,
`docs/PREPROCESSING.md` there) should become the `CppCommand`, so that
`-E`, `-E -dM`, `-M`, `-MM`, `-save-temps`' `.i` and `-H` describe exactly
what is compiled. Until then `hostCpp` is used for those, and the
frontend preprocesses the C it compiles itself. The two can answer a
query differently: `__has_builtin(__builtin_alloca)` is 1 in the host
pass (GCC's) and 0 in the frontend's, which does not support that
builtin, so a unit that tests it can pass `-fsyntax-only` and fail
`-E`, or have a `-save-temps` `.i` or `-H` tree of another branch than
the one compiled. The dependency file of
compiled C already follows the frontend: it is written from the files its
preprocessing read (issue #540).

## Configure-time probes

These behaviours are what Autoconf, CMake and Meson rely on during
compiler detection, and each is tested:

- `--version`, `-v`, `-dumpversion`, `-dumpmachine`, and the rejection of
  other vendors' identification flags (`-V`, `-qversion`, `-Aa`,
  `--target=…`), all of which gcc rejects too;
- `-E` of test programs, failing for a missing header (`AC_PROG_CPP`);
- `-E -dM -` from standard input (Meson);
- `-Wl,--version` with no input (Meson's linker probe), which runs exactly
  gcc's link line;
- `-Werror` making a warning fatal under `-E`, which forwards it to the
  host preprocessor (with C input that is compiled or checked, as under
  `-fsyntax-only`, `-Werror` is refused before the frontend runs: see the
  refusals with C input above);
- `-c -o NAME` with names Automake probes (`conftest2.o`, odd characters,
  subdirectories, no suffix).

## Tests

- `tests/lean/DriverTests.lean` and `tests/lean/DriverPlanTests.lean`:
  build-time unit tests of the parser, the flag catalogue and the planner
  (names of outputs, `-save-temps` files and dependency files for compiled
  C, link order, step order).
- `tests/driver/flags.sh`, run by `tests/run.sh`: lean-cc against the host
  gcc, family by family. Wherever lean-cc hands a step to the host, both are
  run with the same arguments (gcc with `-M` and `-MD` for `-MM` and
  `-MMD`, as lean-cc reads them; and where units share a dependency file,
  lean-cc's compared with gcc's rule for each unit alone, with gcc's own
  last-unit file as a control where gcc's link succeeds, and the outputs'
  kinds compared where a dependency path names an object) in the same
  directory: both must succeed or both fail (`same_as_gcc` in
  `tests/driver/flags.sh` compares only zero against nonzero), and standard output and every file left behind must be
  identical (macros under
  each accepted flag, dependency files, `-save-temps` files, objects and
  linked executables). Each rejected flag must be rejected with a diagnostic
  naming it while gcc accepts it. A self-check makes sure that a wrapper which
  drops one flag is caught, for that reason only: the same wrapper without
  that flag must agree with gcc, and the outputs must differ exactly in the
  rules the flag adds. The wrapper is fixed text; the compiler's path reaches
  it in an environment variable.
- Each rejection in `tests/driver/flags.sh` is controlled by gcc at the
  stage the flag is for (an assembly for `-Wa`/`-Xassembler`, a link for
  `-Wl`/`-Xlinker` and `-static-pie`), and, where the flag
  selects an output kind (an ELF32 object, a shared object, a static PIE),
  gcc's output is checked to be of that kind.
- `tests/driver/tooltables.sh`, run by `tests/run.sh`: every entry of the
  assembler and linker tables, in each spelling and operand form it
  gives, through gcc on a real assembly or link: the option must be
  accepted, take exactly the operand the table says (the word after it
  must still be read as an input), write the file the table says it
  writes, and, spelled with one dash, do exactly what its two-dash
  spelling does (so `-undefined-version`, which ld reads as `-u
  ndefined-version`, is caught). Each entry needs a sample operand in the
  script, so a new entry cannot go unchecked. The links are made with
  `-no-pie`, so the result does not depend on the host gcc's default
  (Ubuntu's gcc links PIE by default, which refuses `-r` and
  `--omagic`); an entry the host's tool does not know at all (it reports
  the option's `--` spelling as unrecognized, as ld 2.42 does
  `--section-ordering-file`, new in 2.43) is reported as skipped.
- `tests/driver/probes.sh`, run by `tests/run.sh`: the compiler-detection
  phase of Autoconf (`AC_PROG_CC`, `AC_PROG_CPP`, `AC_PROG_CC_C_O`, a header
  check), CMake (`project(… C)`, `check_c_source_compiles`) and Meson
  (`project(…, 'c')`, `has_argument`), with `CC=lean-cc`, each skipped if
  the tool is not installed. A one-line C program (`int main(void) {
  return 0; }`) must first compile, link and run; if it does not, the
  suite fails at once and no tool is run. Detection must then succeed, or
  fail as an expected rejection: the check that decided the failure
  (Autoconf's last check before its error in `config.log`, CMake's
  "simple test program" output, Meson's sanity check) must show the
  slice's refusal of the tool's own test program (`check` in
  `tests/driver/probes.sh` gives the diagnostic it looks for). Where a tool runs
  `--version`, its log must contain lean-cc's version banner. The probe
  projects fail when their feature checks fail (the header check,
  `check_c_source_compiles`, `has_argument`), and each is first configured
  with gcc as a control. In both cases every option lean-cc refused
  during detection must be one gcc refuses too. CI installs the three
  tools.
- `tests/run.sh`, area `lake`: a Lake package pinned to Lean `v4.37.0`,
  written out under `$TMPDIR` (default `/var/tmp`; it must allow
  execution) from heredocs (the repository tracks no
  Lean file with the FFI attribute), whose `extern_lib` C file `lean-cc`
  compiles under an unmodified Lake (*Lean's Lake*). It checks that the
  pinned `leanc --print-cflags` is the expected set; that each of its
  flags and `-O3 -DNDEBUG` is accepted, `-fPIC` and
  `-fvisibility=hidden` included; that the package builds, links and
  passes its test (its output and exit status) with the exact set, with any global `LEAN_CC`
  cleared; that an unchanged package is up to date (`lake --no-build
  build`), and that a compiler file whose bytes change, with its size
  and modification time kept, changes the object's dependency key and so recompiles the C file (the
test runs Lake with its artifact cache off, `LAKE_ARTIFACT_CACHE=false`,
so no artifact for the new key exists; the test's lakefile
  names a launcher of `lean-cc`, whose bytes it changes; a lakefile
  naming `lean-cc` itself, as above, traces `lean-cc`'s); and that
  `--check-image` refuses Lake's default (lazy) link of the executable,
  and passes it linked with `moreLinkArgs := #["-Wl,-z,now"]`, with
  runtime objects in `PT_GNU_RELRO`, which then runs (issue #244),
  with the exact set, its hidden definitions `LOCAL HIDDEN` (lld
  localises them; the check reads them as localised definitions, #245). Skipped
  without `elan`; the pinned toolchain is fetched when missing.
- `tests/build-systems/run.sh`, run by `tests/run.sh`: real builds with
  `CC=lean-cc` (milestone 5): an Autoconf/Automake, a CMake and a Meson
  toy project configured, built and tested, with gcc's configuration
  header and test results, gcc's dependency information for the Autoconf
  and Meson projects (Automake's `.deps/*.Po` rules and Ninja's deps log,
  `ninja -t deps`, each compared as normalised lines without gcc's
  implicit `<stdc-predef.h>`: *Dependency files*; CMake passes no `-MD`
  to a compiler it does not
  identify, so its dependency tracking is not compared), and their
  programs checked with `--check-image`; and the pinned expat, zlib and
  inih, which must build or fail cleanly, judged per lean-cc invocation
  (docs/TESTING.md, *Build systems*).
