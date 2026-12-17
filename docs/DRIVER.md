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
diagnostic that names it and gives the reason. Nothing is silently
dropped: an accepted flag is *recorded*, either in the code-generation
settings the backend reads (`Driver.Codegen`) or by forwarding it to the
host steps it concerns, and usually both.

Rejections have one of these reasons, each with its own message:

| Reason | Examples |
|---|---|
| changes the meaning of programs | `-fwrapv`, `-ftrapv`, `-fno-strict-overflow`, `-fcommon`, `-fno-delete-null-pointer-checks`, `-fgnu89-inline`, `-fms-extensions`, `-fopenmp`, `-fmerge-all-constants` |
| changes floating-point semantics (Annex F, default MXCSR) | `-ffast-math` and its parts, `-Ofast`, `-fno-math-errno`, `-frounding-math`, `-fsignaling-nans` |
| changes the ABI or type representation | `-funsigned-char`, `-fshort-enums`, `-fshort-wchar`, `-fpack-struct`, `-m32`, `-mx32`, `-mno-red-zone`, `-mabi=ms`, `-mcmodel=large`, `-mlong-double-64` |
| beyond the baseline x86-64 target (`docs/PROFILE.md`, *CPU features*) | `-march=` other than `x86-64`, `-mavx2`, `-msse4.2`, `-mpopcnt` |
| arrives in a later milestone | `-fpic`, `-fPIC`, `-shared`, `-static-pie`, `-Wl,-shared`, `-Xlinker -shared` (milestone 6); `-fstack-protector*`, `-fstack-clash-protection`, `-fcf-protection`, `-mshstk` (milestone 11: accepting a hardening option now would silently drop the protection); `-ftls-model=` (milestone 9); `-gsplit-dwarf` |
| instrumentation not provided | `-fsanitize=`, `-fprofile-*`, `-fprofile-arcs`, `--coverage`, `-pg`, `-finstrument-functions` |
| dialect outside `lean-c-frontend`'s | `-ansi`, `-std=c89`, `-std=c++17`, `-traditional-cpp`, `-x c++`, `-x c-header`, C++/Fortran/… source suffixes |
| unknown | any other option: *rejected because it may change semantics* |

The requests for what the compiler already does are accepted: for
example `-fno-common`, `-fno-strict-aliasing` (the compiler never exploits
type-based aliasing), `-fno-stack-protector`, `-fcf-protection=none`,
`-fsigned-char`, `-ffp-contract=off`, `-mno-avx`, `-march=x86-64`.

### The profile

Each unit is compiled under a profile of the choices C17 leaves to the
implementation that GCC makes selectable by flags (`C.Profile`,
`Compile.Opts.profile`, set from `Codegen.profile`; docs/C-SEMANTICS.md,
*Linking*, *The profile of each unit*). The main theorems relate each unit to its
source semantics under that profile (`Main.srcOf`). Each field has one
value today, the most defined one the semantics supports, so a flag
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

`-fno-wrapv-pointer` is accepted as a default: it keeps GCC's assumption
that pointer addition and subtraction do not wrap around the address
space, which holds in the semantics (an address past the address space
has no object); it selects no profile field.

`restrict` has no flag: GCC always exploits it, and the semantics
ignores it (`Restrict.ignored`), which is more defined. The standalone
check and the replay of a unit record compile under `C.Profile.base`,
the one profile there is; the unit record will carry the profile once a
field has a second value.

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
any number, in link order. An input that does not exist is an error before
anything runs; an output that is also an input is refused, and so is a
build that would write any file over one of its inputs, as in `-c
-save-temps a.c a.s` or `-c -save-temps a.S a.s`, which GCC carries out by
overwriting `a.s`. Every file every step can write counts: the outputs the
plan names, and, for each step handed to the host gcc, every file gcc
itself plans to write, read from `gcc -###` with the step's arguments
(`-save-temps` files, default dependency files, dependency outputs
forwarded with `-Wp,`/`-Xpreprocessor`, assembler listings and `--MD`
files, linker maps), so in gcc's own effective order. Each command there
is read as the program gcc selected runs it: the programs are identified
by the names gcc gives for `cc1`, `as`, `collect2` and `ld` under the
step's own options (`-print-prog-name=`, which follows `-B` prefixes and
directories, `--sysroot` and `-fuse-ld=`), so an assembler selected as
`tools/customas` by `-B tools/custom` is read as the assembler; a command
of any other program is refused. Only effective destinations count: of
the options that set one destination (`-MD FILE`, `-MMD FILE` and `-MF
FILE` for `cc1`; `--MD`; a listing's `=FILE`; `-o`; ld's `-Map` and
`--dependency-file`), the last one wins, so `-M -MF t.c -Wp,-MF,dep.d t.c`
writes only `dep.d`, as in GCC. A link map goes where GNU ld 2.41 puts
it: inside a directory named by `-Map` (`DIR/OUTPUT.map`, after the
effective output's file name), with `%` replaced by the output; and
`--force-exe-suffix` also writes `OUTPUT.exe`. A file is an
input's if it has the same real path or the same device and inode (a hard
link). This is checked before any step runs, in every mode (`-c`, `-S`,
`-E`, `-M`, `-MM`, linking).

What a build *reads* is protected the same way, not only its positional
inputs: the files named by the words forwarded to the assembler and the
linker (an assembler source given with `-Xassembler`, a version script,
a linker script given with `-T`; only the operands of the options that
read a file, so the symbol of `-Wl,-e,main` is no file read, issue #19;
as named; the linker restrictions are below),
`-include` and `-imacros` files, and,
when some file the build writes exists already (as in a rebuild), the
files the host tools read for each input, found by running the reading
part of each step on its own in a private directory: a `-M` pass of the
host preprocessor (with the build's preprocessor arguments, without any
dependency output) lists the headers a C or `.S` input includes, and a
pass of the assembler with `--MD` lists what an assembly input reads with
`.include` and `.incbin`. So `-c -save-temps a.c`, where `a.c` includes
`a.i`, and `-c x.s -Wa,--MD=inc.s`, where `x.s` includes `inc.s`, are
refused before anything runs. The dependency output is read back as GCC
escapes it (`makeWords`, PR 61's fourth review: a space or tab after
2N+1 backslashes is N backslashes and the blank, after 2N it ends the
name with N; `\#` is `#`; `$$` is `$`). A listed file that does not
exist (a name the dependency syntax cannot spell back) refuses the
build, but a missing header that `-MG` accepts. Known restrictions: standard input can be
read only once, so the headers it includes are not listed. Of gcc's own
link inputs, the files its link plan names (`gcc -###`: the start files,
the plugin) are listed for a link that replaces an existing file
(`ldPlanReads`), the libraries its `-l` options find are not. The libraries
`-l` finds and the members of thin archives are listed for a link the
pre-scan reads (a final link: `UnitRecord.prescan`'s `files`, PR 61's
fifth review); in other builds they are not. `-` is standard output where the tool reads it
so (the preprocessor's `-o -` and `-MF -`, ld's `-Map -`), and a file
named `-` where it does not (as's `--MD -` and listings, ld's `-o -` and
`--dependency-file -`). When `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` is set, the dependency file it names counts as a
write of every host step that runs the preprocessor; the host
preprocessing of compiled C runs without them, and C input is refused
while either is set, to any value (an empty one too, with which GCC
fails to open the empty name; issue #65), because `lean-c-frontend`'s host preprocessor would
write that file outside any plan. An argument containing a newline is
refused: `gcc -###` prints it across lines, so the plan could not be read
back. A link map with `%` is read with GNU ld's (BFD's) substitution
only: with another linker (`-fuse-ld=gold`, which takes `%` literally,
or any program whose `--version` is not GNU ld's) such a map is refused.

**Linker scripts and ld's reads.** When the build links and replaces an existing file, every
linker script the user gives ld is refused, whatever it holds ("ld reads
the linker script 'X', whose reads lean-cc does not follow"): the
operand of `-T`, `-dT` or `--default-script`, a section-ordering file,
an MRI script (`-c`, `--mri-script`), and an input reaching ld that is
no ELF file, archive (ordinary or thin), x86-64 COFF object (classic or
BigObj) nor PE file (a C or assembly source reaches it as its object;
an input that is not a regular file, such as a FIFO, counts as a script
and is not opened by this guard; a final link's unit-record pre-scan,
which runs first, reads the inputs as ld does, and so waits on a FIFO
as ld would). A script's grammar names files in more ways than
lean-cc follows (`INCLUDE`, `INPUT`, `GROUP`, `SEARCH_DIR`, `INSERT`
with the default script, `OUTPUT`, a file name as an input-section
selector). This guard lets a first build with `-o`, which replaces
nothing, link with them as gcc does (the restrictions of *Checking
separate links* and the linked-image check still apply); a link without `-o` and with such a script is refused,
a first build too, as the script's `OUTPUT` may name the output, and
so is such a link whose ld words bind otherwise than lean-cc reads them,
or that remaps its inputs or names one relative to the sysroot. A
rebuild (a build that replaces an existing file) is also refused if ld would search its
directories (the `-L` ones, gcc's) for another file it reads that is
not readable as named (a relative name in the current directory, where
ld looks first; also an absolute one): the version, dynamic-list and
symbol-list files; if it chooses an input format (`-b`, `--format`);
and if gcc's plan for ld has a word collect2 removes (below) as an
option's separate operand, the operand of the driver's `-T` included (a
standalone driver flag gcc passes collect2, such as `-fuse-ld=bfd`, is
not refused), or a one-dash abbreviation of a long option (`-entr`,
which a first build with `-o` accepts, as the table reads it, but ld
reads as `-entry`). A link with an option
after which ld exits without linking (`-Wl,--version`, `--help`,
`--target-help`, `--print-sysroot`) is checked as any other: gcc's
`collect2` may drop a word of the plan (`-flto`), so which word ld reads
as the query, and so what it reads before it, cannot be told from the
plan. A file ld reads named relative to its sysroot (`=/x.ld`,
`$SYSROOT/x.ld`) is refused. Remapped inputs
(`--remap-inputs`, `--remap-inputs-file`) are refused, and a forwarded
operand is scanned even when it names a source the driver compiles,
and each word binds to the option ld binds it to over the whole link
line (in `-Wl,-e f.o`, `f.o` is the entry symbol, not an input). The
check that no output names a file the build reads counts every named
`--default-script`. Known gaps: a
library that `-l` finds and that is a linker script, and a
`-R`/`--just-symbols` operand that is no object (ld reads it as a
script), are not scanned.

**Preprocessor.** `-I`, `-D`, `-U` (joined or separate), `-include`,
`-imacros`, `-isystem`, `-iquote`, `-idirafter`, `-iprefix`,
`-iwithprefix`, `-iwithprefixbefore`, `-isysroot`, `-imultilib`,
`-nostdinc`, `-undef`, `-trigraphs`, `-Wp,…`, `-Xpreprocessor` (read as
described under *Forwarded options*); the output options `-dM`, `-dD`,
`-dN`, `-dI`, `-dU`, `-C`, `-CC`, `-P`, `-H`, with `-E`, and, as with GCC,
wherever the host gcc preprocesses the user's assembly (`gcc -S -P x.S`
writes no line markers, `gcc -c -H x.S` reports the include tree); for
compiled C, `-H` (and, for a saved `.i`, `-P`) reach its one
preprocessing pass (`-C` and `-CC` are refused there, *The backend*), while the dumps (`-d…`), which GCC ignores when
compiling, do not. When lean-c-frontend compiles or checks C (`-c`,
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
reads it as it does.

**Dependency files.** `-M`, `-MM`, `-MD`, `-MMD`, `-MF`, `-MT`, `-MQ`,
`-MP`, `-MG`, with escaping as GCC's (spaces, `$`, `#`). Names follow
GCC 11: with `-MD`/`-MMD` the file is `OUT.d` for `-o OUT` (the suffix
from the last `.` of its file name replaced; when that is the output
itself, as in `-MD x.c -o .d`, a checked link is refused, as GCC writes
the file and then links over it; as GCC does, `-c` keeps the object
and `-S` the dependency file), else `STEM.d`, or `a-STEM.d` when linking without `-o`; the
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
input's default target is `-`, as GCC's. For compiled C with a dependency
file or `-save-temps`, one preprocessing pass, with the frontend's own
preprocessing command (Dialect, below), writes the preprocessed source
(kept as `AUX.i` under `-save-temps`, as GCC keeps it) and, if asked for,
the dependency file; the frontend preprocesses the source with the same
command, so the dependencies are those of what is compiled. The dependency file is written
privately and copied to its place after a successful compilation only, as
GCC leaves none after a failure. When compiling C, a dependency-output
option given through `-Wp,` or `-Xpreprocessor` (`-M`, `-MM`, `-MD`,
`-MMD`, `-MF`) is refused: the preprocessor reads those words after the
driver's own, so the write could not be kept private; given directly, the
same options work. When the dependency file has
the name of the output, the result is GCC's: with `-c` the object, with
`-S` the dependency file. The names are compared as paths (`./out.o` is
`out.o`) when planning, and as files (device and inode) when the copy
would be made. `-M -` and `-MM -` need `-E` or `-x`, as in GCC. `-S` on a
`.S` input writes the preprocessed text to standard output, as GCC does,
while `-o` still names the dependency file and its target (`-S -MD x.S -o
sub/e.s` writes `sub/e.d`, for `sub/e.s`).

**Link.** `-l`, `-L` (joined or separate), `-Wl,…`, `-Xlinker`, `-static`,
`-pie`, `-no-pie`, `-rdynamic`, `-s`, `-r`, `-nostdlib`, `-nostartfiles`,
`-nodefaultlibs`, `-nolibc`, `-static-libgcc`, `-shared-libgcc`, `-T`,
`-u`, `-z`, `-pthread` (also during preprocessing), `-flto…`,
`-fuse-ld=`, `-fuse-linker-plugin`. Inputs and these arguments keep their
relative order exactly. The tool selectors `--sysroot`, `-B` and
`-fuse-ld=` are recorded as options when parsed (an operand of another
option, as in `-include -Bx`, is never taken for one); `--sysroot` and
`-B` reach the host's preprocessing (`-E`, `-M`, `-MM`, `.S` inputs),
every assembly (also of generated code) and the link, and all three reach
the `-print-…` queries. Compiled C is preprocessed by lean-c-frontend's
own command (below), which takes neither: its headers are those of the
host gcc as probed, whatever `-B` or `--sysroot` says, though `-###`
shows the host command with them in its place. Each keeps its
words: `-B ''` (an empty prefix) stays two words, so that the host does
not take the next option for the prefix.
The linker's arguments are read as GCC passes them and with GNU ld's
operand boundaries. GCC passes the inputs, `-l`, the words of `-Wl,…` and
the operands of `-Xlinker` in command-line order, and its other link flags
(`-L`, `-u`, `-z`, `-T`, …) elsewhere; so in `-Wl,-Map,-shared` and in
`-Wl,-Map -L. -Wl,-shared` the word `-shared` is the map's file name, and
is accepted. A request for a shared object in any spelling GNU ld reads as
one is refused: ld takes long options with one dash or two and any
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
refuses in every link lean-cc allows, or ignores (`-EB`, a change of
target, which ld 2.42 ignores with a warning; `-f`/`--auxiliary`,
`-F`/`--filter` and `--no-define-common`, which need `-shared`;
`--architecture`, which ld 2.41 refuses as ambiguous, while `-A` works);
`-K`, which this assembler does not take; abbreviations of long
options, which both tools accept (`--noexec` for `--noexecstack`) but the
tables do not list (a one-dash spelling the table reads as a short option
with a joined operand, `-entr`, is accepted, and refused only on a
rebuild or a link without `-o`: below); and, in every link, the forwarded linker words gcc's
collect2 removes before it runs ld (those starting `-flto` or `-fno-lto`,
`-fuse-ld=X`, and `-debug`), after which the words would reach ld
otherwise than they are read. The driver option `-fuse-ld=X` itself is
not forwarded and is not refused. A forwarded word the model cannot classify is
refused, not guessed; so is a forwarded response file (`-Wa,@file`,
`-Wl,@file`, `-Xpreprocessor @file`, …), which the tool would expand after
lean-cc's checks. Words forwarded to the preprocessor are also judged as on
the command line, so `-Xpreprocessor -m32` and `-Wp,-funsigned-char` are
refused like `-m32` and `-funsigned-char`. The same tables, with the
options gcc itself passes, read the command lines of `gcc -###` for the
overwrite check, so joined spellings (`-MFfile`, `--MD=file`,
`-Map=file`) count and operands that look like options do not.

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
`-g0`–`-g3`, `-ggdb…`, `-gdwarf[-N]` and the debug-tuning `-g` options;
`-fpie`/`-fPIE`/`-fno-pie`/`-fno-pic`; `-fvisibility=`;
`-ffunction-sections`, `-fdata-sections`; `-f[no-]omit-frame-pointer`;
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
| `optLevel` | run no optional pass at `O0` |
| `debugLevel`, `dwarfVersion` | emit line information and CFI from level 1 (milestone 11 for variable locations) |
| `pie` | nothing: the level (`some 0`, `1` or `2`, from `-fno-pie`, `-fpie`, `-fPIE`; `none` for the host's default, `Options.pieLevel`) selects only the predefined `__pie__`/`__PIE__`/`__pic__`/`__PIC__` macros, as the backend's code is position-independent at every level (milestone 6) |
| `visibility` | give definitions that default visibility (matters for shared objects, milestone 6) |
| `functionSections`, `dataSections` | place each function / object in its own section |
| `omitFramePointer`, `unwindTables`, `asyncUnwindTables`, `exceptions` | keep or omit the frame pointer; emit (asynchronous) unwind tables |
| `noBuiltin`, `noBuiltinFns`, `freestanding` | give the named library functions (all, for `noBuiltin`) only the generic external-call contract |
| `plt`, `semanticInterposition` | call through the GOT when `plt` is false; never assume a non-interposable definition while `semanticInterposition` holds |
| `prefixMaps` | apply the maps to paths in debug information and `__FILE__` |
| `ident` | omit the `.ident` note when false |
| `tuning` | nothing: GCC's optimiser-tuning flags (`-funroll-loops`, `-fno-tree-*`, `-finline-limit=`, `--param`, …) cannot change a program's meaning and are recorded only so that nothing is dropped unseen |

## Code-generation settings

The effective settings (`Driver.Codegen`) are passed to the backend with
every input it compiles (`build`'s `compile` function). A backend also
states which settings it cannot carry out yet (`build`'s `refusal`
function); a request for one of them is refused, naming the flag, before
anything runs, so that no setting is accepted without being carried out.
The settings that no backend has to act on are `optLevel` (no backend
runs an optional pass) and `tuning`.

The verified backend (`Compile.compileUnit`, which compiles every C
input) addresses code and data PC-relatively and calls directly, so its
code is PIE-compatible and also links without PIE; it keeps no frame
pointer (frames are addressed from `%rsp`); it gives every definition
default visibility in `.text`, `.data` or `.bss`; it emits no debug
information, no CFI, no `.ident` and no path; and it gives no library
function its library semantics. So:

| Honoured by the verified backend | Refused for C inputs |
|---|---|
| every `-O` level; `-g0`; `-fpie`, `-fno-pie`; `-fvisibility=default`; `-fomit-frame-pointer`; `-fno-unwind-tables`, `-fno-asynchronous-unwind-tables`, `-fno-exceptions`; `-fno-builtin…`, `-fhosted`; `-fplt`; `-f[no-]semantic-interposition`; `-fdebug-prefix-map=` (accepted with no effect: no debug information, and so no debug path, is emitted; the unit records' paths are not mapped, *Paths in executables*); `-f[no-]ident`; tuning flags | `-fmacro-prefix-map=` and `-ffile-prefix-map=` (issue #19; preprocessing alone still passes them to gcc); `-g` at any level above 0 (and the `-g` options implying it); `-fvisibility=` other than `default`; `-ffunction-sections`; `-fdata-sections`; `-fno-omit-frame-pointer`; `-funwind-tables`; `-fasynchronous-unwind-tables` (each refused whatever the other's setting); `-fexceptions`; `-fno-plt` |

(`-ffreestanding` is refused with C input for another reason, below.)

**Unit tags.** `compileUnit` qualifies the labels of internal-linkage
symbols with a unit tag (`Opts.unitTag`), which must be a plain label
(`Opts.TagOk`, a premise of totality). The driver derives it from the
file's stem, with every character but ASCII letters, digits and `_`
replaced by `_`, and `u_` in front of one that does not start with a
letter or `_` (`CUnit.sanitizeTag`: `d-x.c` gives `d_x`, `9x.c` gives
`u_9x`), then `_` and the hash of the resolved path in hexadecimal
(`CUnit.tagOf`, `CUnit.canonical`; PR 21's third review), so that
`a/io.c` and `b/io.c` get different tags, also when compiled by separate
invocations (`-c`). Within one invocation the tags are also made
distinct (`CUnit.uniqueTag`: the same file given twice gets `_2`).

**Rejections.** A C input outside the slice gets the intake's
reasons (`file:line:col: error: … [slice.…]`) and `lean-cc: FILE:
outside the slice (N reasons above)`, or `(1 reason above)` for one
reason, and the driver exits with
status 1; so does a unit `compileUnit` rejects (`CompileError.rejected`,
such as `[bounds.params]`: more than six parameters). An internal error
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
  PIE by its marker, `DF_1_PIE` (an `ET_DYN` image without one, a shared
  object, is refused, and so is a fixed-address `-pie` link, `ET_EXEC`
  with it, with a note to link it with `-no-pie`; `docs/design/CODE-MODELS.md`, section 6,
  #187's sixth and twenty-eighth reviews). The
  check supports an `ET_DYN` image only as GNU ld links a PIE: with
  `DF_1_PIE` in `DT_FLAGS_1`, the psABI's program interpreter
  `/lib64/ld-linux-x86-64.so.2` (`PT_INTERP`), and its first loadable
  segment at 0 (CODE-MODELS.md, section 4). An `ET_DYN` image without
  them (a shared object, a static PIE, one another linker made) is
  refused, even if it runs (#187's eleventh review). The image is
  eagerly bound, with its relocations, which the check reads (*Dynamically
  linked executables* in `docs/design/LINKING.md`; the environment's
  return label is glibc's `_start`, `CheckImage.envRetFor`). The user's
  `-pie` or `-no-pie` selects the kind, and that kind is checked too.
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

Only a link the user asks to be outside the check's scope is not
checked (`Driver.uncheckedReason`): their `-static` (a static glibc; it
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
code-model probes, `gcc -E -dM`, which write no output of the build
(only their dependency files, in the driver's scratch directory): so without a host
gcc the probe's failure is reported instead; #187's seventeenth and
eighteenth reviews). That order applies once the invocation passes the
checks that precede the probes: what C input refuses (an option
lean-c-frontend cannot take, such as `-Werror`, a macro prefix map, or
a dependency-output option forwarded with `-Wp,` or `-Xpreprocessor`)
is refused before them, and so is a refusal of the build's planning,
which comes first (`-c -o one.o a.c b.c`), so that the probes do not
run, and `-static
-fvcc-require-image-check -Werror a.c` reports `-Werror` even without a
host gcc. Under `-v`, the banner, which asks the host gcc for its
version, comes before that refusal. This is a temporary deviation from PLAN.md
(*Testing*, item 6), recorded in `docs/TRUST.md`. A final link of an executable for which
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
with no C compiled in the invocation only: with a `.c` input the driver
would compile it and then have no image to check, so such a final link
is refused before anything runs, with or without the flag (PR #43's
first review). A partial link (`-r`) is not checked in any case (see
below), so `-r -Wl,--version` with a `.c` input is not refused: the
linker prints its version and writes no object (issue #65). The exempt set is kept
conservative: `-Wl,-v` and `-Wl,-V` print the version and then link
(gcc's startup files are inputs, so the output is written), and are
treated as links; so are `--target-help` and the other options that
print something; `lean-cc --check-image=FILE --c-unit=FILE.c...` checks it,
with the frontend options the units were compiled with (`-D`, `-U`,
`-I`, `-include`, `-std=`, `-w`, `-pthread`, and `-fpie`, `-fPIE` or
`-fno-pie`, given to `--check-image`, which replays
them for every `--c-unit`: a unit compiled with `-DVAL=2` is checked with
`-DVAL=2`; without a code-model flag the units are elaborated with the
host gcc's default's PIE macros, as the driver compiles them, and
`--emit-c-unit=FILE.c [-o OUT]` too, whose `-fpie`, `-fPIE` or
`-fno-pie` (or `-fno-PIE`, `-fno-pic`, `-fno-PIC`) overrides the
default, so that a unit compiled at another PIE level gives its
assembly; #187's first and tenth reviews), and with the foreign functions the units call declared with
their prototypes' arities, as the post-link check declares them
(`CUnit.foreignOf`; an explicit `--foreign=NAME:ARITY` that disagrees
with the prototype is refused; PR 21's eleventh review). Like
`--emit-c-unit`, it refuses to run while `DEPENDENCIES_OUTPUT` or
`SUNPRO_DEPENDENCIES` is set, to any value (the frontend's host preprocessor would
write the file named there).

The checked link is written to a staging path in a private directory,
checked there, and only then published at the output; when the link or
the check fails, nothing is published (an existing output is left as it
was), so no rejected image is ever at the output.

*Staging* (PR #43's third review). No file operation of the driver is
relative to a directory descriptor, so the staging is made where the
build can keep it to itself: a directory `.lean-cc-XXXXXX` (made by
`mktemp -d`, mode 0700, the file `image` created exclusively in it
before the link; `Driver.stagingPath`) in a stable root
(`Driver.stagingRoot`): `TMPDIR` if every directory on its real path,
from `/`, is one no other user can rename or remove entries of, else
`/tmp` if it is, else the build is refused (`Driver.stableDir`,
`unstableReason`: a directory, examined with `lstat` numerically, so in
any locale, owned by the user or root and writable by neither its group
nor others, or sticky, as `/tmp` is; in a directory that is not sticky,
an access control list granting another user write shows as
group-writable, its mask, and is refused; a sticky directory of the user
or root is accepted whatever its group bits, and so whatever its access
control list, as the sticky bit keeps other users from renaming or
removing the entries they do not own).
Root is trusted. Every check of the image and every removal happen in
that directory, which no other user can change: the staging directory's
identity (`lstat`'s device, inode, owner and mode, the user's with
permission bits 0700, `Driver.privateStaging`) is recorded, and the
check, the publication and the cleanup go ahead only while the entry at
its path is still that directory (`Driver.Staging`, defence in depth);
the cleanup removes only the file it made and the directory, by
`unlink` and `rmdir`, never recursively and never through a symbolic
link. The path is short and independent of the output's name, so an
output name near the file system's length limit still fits (PR 21's
ninth and eleventh reviews).

*Publication* (`Driver.Staging.publish`; PR #43's fourth and fifth
reviews). A checked link is published only into an output directory no
other user can change: before anything is staged, the output's directory
is resolved once to its real path and must be stable by the same rule
(`Driver.stagingPath`, `stableDir`); otherwise the build is refused (a
directory writable by others or by its group, without the sticky bit,
whoever its group's members are). Every name used afterwards is in that
validated real directory, and `Driver.build` resolves it once, before
any check of the output: the checks that the output is no input and no
auxiliary output's name, the staging and the publication all use that
one resolved path (`Driver.resolveOutput`; issue #65), and whether the
output is published or, for `/dev/null`, discarded is decided on that
path too (`Driver.outputTarget`; PR #74's first review), so a symbolic
link on the way to the output that changes during the build cannot make
them name different files. The path is pinned and classified first, and
only an output that is published must be in a stable directory: a link
to `/dev/null` in a directory its group can write is discarded, not
refused, as nothing is written there (issue #82). The pinned path is
recorded for the time report's check before it is classified, so an
output the classification refuses (a FIFO) is still one the report may
not be (`Timing.output`). There is one path, whatever the file systems
of the staging and the output: a private directory is made in the
output's directory under a fresh name, `.lean-cc-` and 16 random digits
(`mkdir -m 0700`, which never follows or reuses an entry: a name taken by
anything, a symbolic link or a FIFO included, is passed over for
another), and checked to be the user's with permission bits 0700; the
checked bytes are written to a new file in it (`O_CREAT|O_EXCL`),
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
removed (only while the entry at the directory's path is still the
directory made, identified by `stat`; if `stat` cannot be run, the
private directory and the copy in it are left, and the diagnostic says
so, since no identity can be read in the process and a directory of the
same user's that replaced it is not the driver's to remove; PR #74's
first review, issue #82) and the build is refused.
The copy is not synced to disk (`fsync`), as a linker's output is not.

*The threat model.* The guarantees are these: the bytes published are
exactly the bytes checked (the staging directory and the publication's
private directory are the user's, mode 0700, in directories no other
user can change, so neither the staged file nor the copy can be opened,
changed or replaced by another user before the rename);
nothing outside the private staging directory, the build's scratch
directories and the publication's private directory is removed (the
scratch directories, of the build, of the freestanding startup object,
of the plan's read check, of the private linker map and of a recorded
unit's replay (`CUnit.withReplayCpp`), are made in the stable root by
`Driver.mkTempDir`, so their recursive removal is in a directory no other
user can change; no stable root refuses the build); and a refused build
stages and publishes nothing (the refusal comes before the staging and
the publication, not before every write: a freestanding link has
already assembled its startup object, and a requested time report is
still written, unless the refusal comes before the build has found the
files it reads, as below). Root is trusted; another user who can change a
directory above the output's is excluded by the rule.

The check also requires the compiled C units to link as C
(`C.Linked.WF`: one definition per symbol, compatible declarations
across units, …; `Driver/CLinkCheck.lean`), so `int a[4]` declared in
one unit against `int a[1]` defined in another is refused (decided on
the initialisers' item lengths, so a large tentative array costs no
memory; PR 21's fifth review). A partial
link (`-r`) of C produces an object: it gets neither the driver's
startup code or C library flags nor the check. A later link of that
object into an executable is checked, from the unit records the object
carries (*Checking separate links*). The link options are read with
their operands (`Driver.driverLinkArgs`, `Driver.ldArgs`, ld's
operand-aware table): `-Wl,-Map,-r` is a map named `-r`, not a partial
link, and is checked. A partial link asked of the linker (`-Wl,-r`,
`-Wl,-i`, `-Xlinker --relocatable`, `-Wl,-Ur`) is made the driver's
`-r` too, so that GCC links without its startup files and libraries
(PR 21's fifth review).

The output is a file the build writes, so it may not be an input, a
header an input includes among them (`-o defs.h` is refused when a
compiled source includes `defs.h`); nor may any other write of the
build be the output (`checkAuxNotFinal`, every step's planned writes:
a linker map `-Wl,-Map,OUT`, a dependency file `-MD -MF OUT`, a
`-save-temps` file, and the time report `--time-report=OUT`, which is
written after the build whatever its outcome, once the files the build
reads are known (not after a failure while it is still finding them,
`Timing.readsKnown`, below), though never where it
names the output as the build resolved it, `Driver.timeReportAllowed`,
PR #74's first review: an alias found only then, in the driver's
finaliser, suppresses the report, with a diagnostic, and does not fail
the build, which has already succeeded or failed on its own; the report
is appended through the file it opens, and not at all if that file is
the output or one the build reads, or if whether it is cannot be told,
as for a name of those files with a newline in it, `Driver.writeTiming`,
issue #82 and Codex rounds 1 and 2 on PR #143; each report line is
appended in one write, so that invocations sharing a report do not
split one another's lines), which would change it
outside the check: such a build is refused before anything runs, and an
existing output is left as it was (PR 21's sixth review). Two names are
compared with their symbolic links resolved (`samePath`): a dangling
link stands for the file a write through it would create, every link
of its chain followed (`readlink -m`), and a link whose chain loops is
refused; a link's own place counts too (PR 21's seventh review: a time
report `timing -> app` before `app` exists is refused). The linker is
run with the staging name as its `-o`, so the auxiliary outputs it
derives from that name are refused for a checked link
(`stagedLinkProblem`): a map named by a directory (`-Wl,-Map=DIR`, which
would be `DIR/image.map`) or with `%`, the linker's
dependency file (`-Wl,--dependency-file=F`, whose rule would name the
staged file) and `--force-exe-suffix`. A map named by a file
(`-Wl,-Map=app.map`) is written where it names, but not by ld for a
checked link: the driver gives it its own map in a private directory,
last (ld writes the last `-Map`), reads it to see which inputs the link
included (*Checking separate links*), and copies it to the user's file
after every check has passed and before the output is published, so
that a map that cannot be written leaves an existing output as it was
(PR 61's fourth review). The user's map is a write of the build like
the others (`build`'s `deferred`): it may not be the output or a file
the check reads, and a header that only the link shows the replay to
read cannot be overwritten before the check knows it (PR 61's third
review). A map on standard output (`-Wl,-M`, `--print-map`, `-Map=-`,
which replaces the file), or with `%` in its name, is refused for a
checked link; a link outside the check's scope (a user's `-z lazy`, say)
reads no map, so it gets the user's as asked. The time report is
checked against the files the check reads too, after the link as well
as before, and is not written when it is one of them, the build's
outcome aside, nor when the build fails while it is still finding which
files it reads (`Timing.readsKnown`: a probe of a later unit failing,
say; PR 61's fourth review), which for a link whose inputs have records
in archive members lasts until the probes of the members it included
have run, after the link (PR 61's fifth review). No write the build plans (a dependency
file) may be the user's map or the time report, nor may those two be
one file (`checkDeferredAliases`): such a build is refused before
anything runs, and writes no time report. Each host step's plan
(`gccWrites`, which runs gcc) is asked for once per invocation, however
many of these checks read it (`GccPlans`; PR 61's fifth review). The link runs with
`LC_ALL=C`, and so does `gcc -print-search-dirs` for the pre-scan, as
the driver reads their output (ld's map, the `libraries:` line); no
other variable is changed. A link outside the check's
scope (`-static`, `-z lazy`: noted, or refused under
`-fvcc-require-image-check`) is not staged (`Driver.stagedLink`), so
these restrictions do not apply to it (PR 21's eleventh review). A checked link to `/dev/null` is staged in the private scratch
directory, checked and discarded; one to another existing file that is
not a regular file (a device, a FIFO, a directory) is refused, as the
rename would replace it. A freestanding link calls `main` with no
arguments (`Driver.startupAsm`), so only `int main(void)` (or `int
main()`) is accepted there, and it must be defined, with external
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
belongs to the closed target semantics (`Open.mainEntry`; the closed C
semantics, `C.closedLTS`, also boots `int main(int argc, char *argv[])`,
`C.MainDef`) and to the freestanding startup check above; the
whole-program corollary, that the closed target refines the closed
source, is not proved yet (docs/design/COMPILER-ARCH.md, *Open points*;
PR 21's fifth and tenth reviews). `--check-image
--c-unit` replays the driver's unit tags (`CUnit.uniqueTag`, in the
order of the `--c-unit`s), so a link with one file given twice is
checked as it was linked.

**Diagnostics.** `-W…` (all warning options; an unknown `-Wfoo` is an
error from the host preprocessor, as in GCC, an unknown `-Wno-foo` is not),
`-w`, `-pedantic`, `-pedantic-errors` (and their `--` spellings, recorded
as these), and the diagnostic-format `-f` options (`-fdiagnostics-*`,
`-fmax-errors=`, `-fmessage-length=`, …), but the formats that write a
file named after the input (`-fdiagnostics-format=json-file`,
`=sarif-file`, any `=…-file`, and GCC 15's `-fdiagnostics-add-output=`
and `-fdiagnostics-set-output=`), which are refused: that file is not in
gcc's plan, so the overwrite check could not see it. With C input,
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
__FILE__` leaves no name in the code, GCC 12 and later map
`__FILE_NAME__`'s base name on their own, and decodes a `#line` name by its own rules; issue
#19). `-E`, `-M` and `-MM` keep the maps, through the host preprocessor,
and `-fdebug-prefix-map=` is accepted. `-H` is refused under `-fsyntax-only`, which prints no
include tree, and so is `--time-report`: the files the check reads,
which the report must not replace, would be known only from a second
preprocessing pass (which a source or header on a FIFO would not
survive). An assembler option that prints and exits without
assembling (`-Wa,--version`, `--help`, `--target-help`,
`--dump-config`) is refused when the build assembles (`-c`, linking),
not with `-S` or `-E`. The GCC-specific
macros that reflect the host compiler's own code-generation state
(`__OPTIMIZE__`, `__OPTIMIZE_SIZE__` and `__NO_INLINE__` under `-O…`,
`__EXCEPTIONS` under `-fexceptions`, the `__tune_…__` macros of
`-mtune=`) are, in the checked translation unit, the frontend's own
(`__NO_INLINE__` defined, the others not), the macros of what this
compiler compiles: a known restriction, kept so that common build flags
stay accepted. The code model's macros are GCC's (milestone 6,
`Frontend.pieMacros`): `__pic__`, `__PIC__`, `__pie__` and `__PIE__`
are 2 under `-fPIE`, 1 under `-fpie`, and undefined under `-fno-pie` or
`-fno-pic`, the last of these flags winning. Without any of them they
are the host gcc's compile default: its preprocessor's own `__PIE__`
(`Options.hostPieLevel`, read with `gcc -Xpreprocessor -nostdinc -E -Xpreprocessor -dM` (both to the preprocessor, not the driver whose specs may select by them; #187's eighteenth review), so that
no `stdc-predef.h` from `CPATH` or `C_INCLUDE_PATH` is read with it,
given only the target baseline, `-march=x86-64 -mtune=generic`).
**Known restriction: a `specs` file that selects the code model by any
other option is not supported** (the coordinator, on #187's twelfth
review). Two more probes (after the reference run below) give gcc the invocation's own preprocessing
options (`-pthread`, `-D` and `-U`, `-include`, the profile's macros),
one with the dependency options, the output options `-H`, `-P`,
`-C` and `-CC`, an `-o`, and `-v` under `-v`, as the host preprocessing
step gets them (#187's sixteenth, seventeenth and twenty-sixth reviews), one with the alias scan's
`-M` (and its `-MG`) instead (#187's thirteenth review),
but no file the user names for `-include` or `-imacros` (`/dev/null`
instead) and no dependency output of the user's (their own, private
dependency files list the headers they read, below); unlike the baseline
probe they read `stdc-predef.h` as the host passes do, so one on the
include path (`CPATH`, say) that redefines `__PIE__` or `__PIC__`
(function-like too, or only under some condition) is refused too, when
the default is probed (under an explicit `-fpie`, `-fPIE` or `-fno-pie`
nothing is probed, and such a header is not detected; #187's fourteenth
review). Each probe must give the four macros the frontend defines,
exactly as gcc prints them in a reference run (`Driver.dumpVal`; the
reference run gets the preprocessing step's `-C` or `-CC`, so that a
comment `-CC` keeps in a definition is printed in both alike; #187's
twenty-ninth review): gcc's preprocessor with
none of gcc's own predefined macros, so none of the four code-model
ones (`-undef`, which keeps only the standard ones, `__STDC__`,
`__STDC_VERSION__` and the like; #187's twenty-fifth review), and no
header (`-nostdinc`), given the
baseline's level and the user's `-D` and `-U` of them over it, in order,
as in the frontend (`Driver.pieRefArgs`, all through `-Xpreprocessor`;
#187's eighteenth to twentieth reviews), so a function-like and an
object-like definition differ, and so do two token sequences. The
reference run is gcc's reading of the user's `-D` and `-U`, not
lean-c-frontend's, which reads them itself; an operand with a newline or
carriage return, which the two would read differently, is refused
(*Preprocessor* above). A known restriction, and a follow-up: the checks
of a `-U` operand's line (an unterminated comment, a forbidden universal
character name) take C23's digit separators from the dialect, `-std=c23`
or `-std=gnu23`, not from the host gcc, though GCC 11 under `-std=c2x`
does not lex them, so a contrived operand such as `-U "X 1'a /*"` can
be judged otherwise than gcc judges it (#187's twenty-ninth review).
When an options probe's macros differ from its reference run's, the
invocation is refused ("the host gcc's compile default depends on this
invocation's options"); give `-fpie`, `-fPIE` or `-fno-pie`, which
skip the probes (not the checks of `-U` operands above). On a stock GCC none of those options
changes the level. The headers the probes read (listed by a dependency
file each one's preprocessor writes, in the driver's scratch directory)
are reads of the build: no output, time report or `--emit-c-unit -o`
may replace one (`Options.probeReads`; #187's nineteenth and twentieth
reviews).
If gcc refuses a code-generation, warning or machine flag that lean-cc
accepts as having no effect, `-mno-ibt` on GCC 11 say, an options probe
is run again without those, as an invocation with no host preprocessing
step gives gcc none of them
(`Driver.hostPieLevel`, `Driver.pieLevelArgs`, `Driver.pieLevelOf`), once per invocation
whose frontend compiles or checks C without a code-model flag: not for
`-###`, `-E` or `-M`/`-MM` alone, which run no frontend (#187's fourth
and fifth reviews). The link's kind is not read: gcc's link default,
which a `specs` file may set apart from the compile default (#187's
third and sixth reviews), decides it, and the check reads the image's
ELF type. Our own code compiled at level 0 links into a PIE and is
checked under the PIE rules: the level selects only the macros. What
can prevent a PIE link is a foreign object's relocation a PIE cannot
hold (`R_X86_64_32S` from `gcc -fno-pie`, say), which fails the link,
or one that reaches the image, which fails the check
(`docs/design/CODE-MODELS.md`, section 6; #187's seventh review). A default of
`-fpic` without PIE is refused. The host preprocessing and assembly
steps get no code-model flag but the user's (`Driver.hostBaseline`), so
they have gcc's own default, the one the probe read, and both passes
agree. For the same preprocessed translation unit the
code is the same under every level (docs/design/CODE-MODELS.md, section
1); a source that branches on these macros compiles the branch its level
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

**Dialect.** `-std=` with the C99, C11, C17 and C23 names and their GNU
forms. With C input checked or compiled, C99 and its GNU forms are
refused (lean-c-frontend takes them, lean-cc keeps to C11 and C17: C23 is
refused too, below),
and the frontend decides which others it accepts; preprocessing alone
(`-E`, `-M`) and assembly are the host's, under a spelling both the
driver's list above (`Args.knownStd`: not `c9x`, say) and the host gcc
take (GCC 11 takes `-std=c2x`, not `-std=c23`). C input is
preprocessed by the host gcc (lean-c-frontend's `--cpp=external`), so a
C23 dialect with C input is refused on every host: when the host
preprocessor's `__STDC_VERSION__` under it is below C23's `202311L`
(GCC 11's `-std=c2x` gives `202000L`, and its `#if true` takes the `#else`
arm; decision 43); when it defines `__STDC_EMBED_FOUND__` (it implements
`#embed`, whose result macros lean-c-frontend's command removes, so
`__has_embed(...) == __STDC_EMBED_FOUND__` would take the wrong arm); and
when it does not (nothing then defines the result macros of C23's
`#embed`, which a name formed by `##` can reach). C11 and C17 are the
dialects compiled. This
is checked before the frontend's headers are written; for a link of
lean-cc's units in scope for replay (an unchecked link, `-z lazy` say,
replays nothing and is not checked), before any is probed, for every
unit it names and every member of its archives, whether the link selects
it or not.
`__FILE_NAME__`, a GNU extension that lean-c-frontend's built-in
preprocessor defines, is the host gcc's too: GCC 11 does not define it,
so on the pinned host it is undeclared (a use is an error, `#ifdef
__FILE_NAME__` takes its other branch).
`__has_attribute` and `__has_c_attribute` are the host gcc's answers,
not lean-cc's, while `__has_builtin`, `__has_feature` and
`__has_extension` are lean-c-frontend's (its feature header, included
first). A branch taken for an attribute gcc has and the frontend lacks
either is refused, when the frontend rejects the attribute
(`vector_size`), or compiles with the attribute ignored and a warning
(`[attr.ignored]`, as for `nonstring`). The host gcc leaves a `_Pragma`
of a `u8`, `u` or `U` string literal undestringized (`_Pragma(u8"pack(1)")`
gives `#pragma 8"pack(1)`, C17 6.10.9p1 drops the prefix), which cannot
be told from a pragma written that way, so a pragma whose text starts
with a string literal (`"`, `8"`, `L"`, `u"`, `U"` or `u8"`) is refused, a valid unknown one too (C17 6.10.6p1 would
have it ignored): a documented restriction. Compiled C is preprocessed by
one command only, the frontend's own (lean-c-frontend's
`ExternalCpp.cppArgs`: `-undef -nostdinc`, its predefined macros, its
feature header): the frontend's run, the preprocessing pass that writes
the dependency file, `-save-temps`'s `.i` and `-H`'s list, and the
pre-pass that lists the files the build reads for the alias checks. So a
header included only under the frontend's answers (`#if
!__has_builtin(__builtin_apply)`) is in the dependency file and is
protected from the build's outputs. The preprocessor also reads the
frontend's own headers (from its cache directory), but the published
dependency file leaves them out, so a cleared cache does not break an
incremental build; the rule's targets are kept as written. When C is
compiled, `-C` and `-CC` are refused (`-E -C` and `-fsyntax-only -C`
are not). So is a file the unit reads (one its line markers enter, not a
`#line` name) that has the identifier `elifdef`, `elifndef`,
`__has_embed` or one starting `__STDC_EMBED_` anywhere (read as text
after line splices as GCC 11 makes them, `??/` and blanks before the
line end included, so in comments, strings and skipped lines too, and
however the `#` is spelled), but the frontend's own headers; a file it
cannot read again is refused too, as is one that is no regular file
(a FIFO), and a line marker written in the source that enters a file
(flag 1) must name one (an unflagged `# 42 "x.h"` is a presumed
location, as `#line` is); an identifier is read whole, `$`, extended
characters and complete universal character names in it too, so
`__STDC_EMBED_\u00e9` is refused and `élifdef` and `elifdef$aux` are
not: GCC
11 skips the first two outside C23, so `#if 0` … `#elifdef D` … `#else`
would take the `#else` arm, and lean-c-frontend's command removes
`#embed`'s result macros, which lean-c-frontend's own preprocessor
supplied. A name of those macros formed by `##`, which no scan of the
text sees, is not refused: C11 and C17 have no such macros, so the host's
reading of it (an identifier that is no macro, 0 in `#if`, C17 6.10.1p4)
is theirs, and C23 is refused. The `#embed` directive itself, outside
C23, is the host gcc's: GCC 11 rejects it as an unknown directive (a
newer gcc may take it under `-std=c17`), apart from the result-macro
policy above. A file the unit reads that has a NUL byte
is refused too (GCC 11 reads one between a backslash and a line end as
padding of a line splice, which the scan does not follow). After the
preprocessing pass of compiled C (a dependency file, `-save-temps`,
`-H`), a file the pass read that is no regular file, or that cannot be
found again by its name in the dependency rule (a carriage return in a
directory name, say; a missing header `-MG` lists is let through), is
refused before the frontend opens it again, so that a FIFO the pass consumed does not
block the build. The files are those of the pass's dependency file (the
user's, or a private one written for this check), so no `#line` name is
taken for one: under the user's `-MMD`, which
leaves system headers out, a FIFO among system headers is not detected
(a documented restriction: such a build can block, never miscompile).
Preprocessing alone (`-E`, `-M`, `-MM`) is the host gcc's, with the
user's options.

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
`--time-report=FILE` appends per-pass timings (docs/BENCHMARKS.md); with
`-fsyntax-only` it is refused (also under `-###`), as the files the
check reads are not listed then. An invocation with inputs writes no
report when it is refused before the build has found the files it reads
(an option or input C refuses, a planning refusal, a refused probe), as
the report could then replace one of them; a query (`--version`,
`-print-*`) ignores its operands and still writes one.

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
`decode`), the `--c-unit` data of the unit:

* a format word (`vcc-unit-3`; a record of another format, such as an
  older lean-cc's `vcc-unit-2`, is refused by name, and the objects and
  archives holding it must be rebuilt: there is no migration);
* the source path as given, its canonical path (`CUnit.canonical`), and
  the working directory of the compile (only when the source path, an
  `-I` directory, an `-include` file, or a directory of `CPATH` or
  `C_INCLUDE_PATH`, which the frontend passes to its preprocessor, is
  relative, `CUnit.relativeIn`, `CUnit.relativeSearchPath`; otherwise
  `/`, so that the output of a compile does not depend on its
  directory);
* the unit tag (`ob.tag`, which the anchors carry);
* a 64-bit FNV-1a hash of the unit's printed assembly (`Obj.asm.print`);
* `-std=`, `-w`;
* the PIE level the compile predefined (`Options.pieLevel`: 0, 1 or 2,
  from `-fpie`, `-fPIE` or `-fno-pie`, or else the host gcc's default
  then), which the replay predefines again, whatever the host's default
  at the check (#187's first review);
* the values of `CPATH` and `C_INCLUDE_PATH` at the compile, empty when
  unset, which the frontend's preprocessing reads from the driver's
  environment: the replay sets them so, whatever the link's environment
  has, and restores them after (`CUnit.withRecordedSearchPaths`; PR 61's
  third review);
* the preprocessor arguments in order (`-D`, `-U`, `-I`, `-include`,
  `-pthread`), as `frontendOptions` reads them.

A replay is refused while `XDG_CACHE_HOME` (or, without it, `HOME`) is
a relative path: lean-c-frontend's cache, which its preprocessor reads
for the frontend's own headers, is found under it, and the replay's
preprocessor runs in the recorded directory, not the link's.

The check never trusts a record for soundness: it recompiles the unit,
and the image must match the recompiled model, as with `--c-unit`. A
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
still read, it and its members, to judge it, and those are reads of the
build (an auxiliary output such as `--time-report` may not name them);
only its unit records are not scanned (Codex round 3 on PR #128). The pre-scan's reads are the build's from the start: a link the
scan itself refuses writes no time report (`recordScan`; Codex round 1
on PR #128). ELF files
with extended section numbering are read, the section header table
bounded by the file and the name table's index by the count before any
header is read (as `VerifiedCC.Target.Elf` reads them). An archive's
member that is no ELF file for the target (a 32-bit object in an
archive named on the command line) carries no records, as ld skips it,
and a thin archive's member whose file is gone is no error unless the
link includes it, which its map then shows (`memberNotes`; PR 61's fifth
review). Every file the scan reads (a library `-l` found, a
candidate it reads and skips, a thin archive's member: all through one
recording reader, `UnitRecord.Reader`; Codex round 2 on PR #128) is one
the build reads, so no write of the build
may be it, compared by device and inode (`Prescan.files`; PR 61's fifth
review: `-L. -lf -Wl,-Map=libf.a` is refused). Only a static input can carry records into a link. A shared library with a record is
refused: lean-cc makes no shared objects (milestone 6), so a link with
one is outside the profile. A link whose inputs carry records is a link
of C units: it gets the check's flags and the check, and is held to the
check's scope (`linkRefusal o true`: a user's `-static` or `-z lazy`
gets the note, or the refusal under `-fvcc-require-image-check`). A
link of purely foreign objects is linked as before, with gcc's defaults.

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
pre-scan did not see and whose notes are not copied into the image: one
with records is refused, as a named one is, and a `LOAD` row that names
no file the driver can find refuses the link (`mapLoads`,
`sharedWithRecords`; PR 61's fourth review), but for GCC's LTO partition
objects (`TMP/ccXXXXXX.ltransN.ltrans.o` in gcc's temporary directory,
`isLtransTemp`, `gccTempDir`: the first of `TMPDIR`, `TMP`, `TEMP`,
`/tmp`, `/var/tmp` and `/usr/tmp` that is a directory this process may
read, write and search, `tempDirUsable`; Codex round 6 on PR 61 and round
1 on PR #128), which gcc removes before it returns, in a
link with an input of GCC LTO bytecode (a `.gnu.lto_` section): their
code is foreign, as lean-cc's objects are never LTO bytecode (PR 61's
fifth review). The files the build writes before the link (a dependency file
of C compiled here, `-save-temps` files) cannot be checked against the
headers of the archive members the link includes, which only the link
shows: when its inputs have records in archive members, one that exists
already is refused before anything runs. A link
outside the check's scope (a user's `-static` or `-z lazy`)
replays nothing: it gets the note, and `-fvcc-require-image-check`
refused it before it ran. Each other record is replayed
(`CUnit.compileRecorded`): the frontend runs with the recorded options,
and the unit is compiled with the recorded tag rather than a fresh
`uniqueTag`. A unit compiled in the
invocation is taken from memory and not replayed. Then the same
`postLink` runs as for C compiled in the invocation: `CLinkCheck`
across all the C units, `ifaceProblems`, the image check, and for
`-nostdlib` the startup's call of `main`. The output is published only
if the check passes. A link that included none of the recorded units (an
archive of which it took no member), or whose units have no code or data
(declarations alone, `CUnit.hasCheckedBytes`), checks nothing: it gets a
note, and `-fvcc-require-image-check` refuses it after the link,
publishing nothing. A link that is not checked (foreign objects only) writes its
output in place; its records are read only if this link wrote it (its
device, inode, size and time changed), so a linker query such as
`-Wl,--version` neither reads nor removes an existing output. At
`/dev/null`, whose stamp a write does not change, the link counts as
written unless the linker is given an option after which GNU ld writes
nothing (`Driver.linkerNoOutput`: `--version`, `--help`, `--target-help`,
`--print-sysroot`; Codex round 6 on PR 61, rounds 1 and 2 on PR #128).

The sources and headers the replay reads (`recordedReads`) are inputs of
the link, so no write of it may be one of them (`checkWritesNotInputs`):
`main.o -o main.c`, or a map naming a header, is refused. Each must be a
file there is (PR 61's fourth review: a name the dependency output
cannot spell back refuses the link). They are listed
by the frontend's own preprocessing command for the unit
(`CUnit.replayDeps`: `ExternalCpp.cppArgs`, with the frontend's
predefined macros, `__has_feature` among them, its include search and
its `-include` files, run by the replay's preprocessor in the recorded
directory) with `-M` added. A record's options reach no subprocess
unless the frontend takes them (`CUnit.replayOptions`, the same
allowlist as for a compile, `frontendOptions`). For the objects the link
names, which it always includes, this is done before anything runs, and
a record whose options the frontend does not take refuses the link. For
archive members, which it may not include, nothing is run before the
link: their recorded sources are checked then, and the headers of the
members it included after it (`build`'s `postLink` gets the check,
`refuseOverwrites`), before anything is published. Under `-###` the inputs are not
read, so the plan of a link of objects says it is conditional: with
records, it would get the check and its flags.

**The working directory of the replay.** The replay's preprocessor runs
in the recorded directory, with the source path and the arguments
spelled as they were, so `-include config.h` finds the header as it did
(GCC looks in the working directory first, then the `-I` path) and
`__FILE__` is the same. `lean-c-frontend`'s options have no working
directory, so the program it runs is a script in a private directory
(`CUnit.replayCppScript`; the directory made in the stable root, as every
scratch directory, `Driver.mkTempDir`) that changes to the recorded
directory, clears `DEPENDENCIES_OUTPUT` and `SUNPRO_DEPENDENCIES` (so that
the replay writes no dependency file, in a link and under
`--check-image=FILE`), and runs gcc; the driver's own directory does not
change. The frontend's guard against those two variables
(`frontendSlice`, which refuses a compile and `--check-image --c-unit`
while either is set) sees them unset in a replay (`CUnit.replayGetEnv`),
as its preprocessor does, so a replay is not refused for them.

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
  the object;
* two units carry one tag (the same file compiled twice, for example
  with different `-D`), so their anchors would be ambiguous;
* the link put a unit into the output that the pre-scan did not find,
  or included a recorded input whose record is not in the output, or a
  member of a name that two members of a recorded archive have, or a
  member the map names that several archives have, or no archive has,
  or one that is also an object file of that name; or loaded a shared
  library with records (from a linker script), or a file the driver
  cannot find;
* a row of the link's map cannot be read;
* an included unit's record has options the frontend does not take;
* the image does not match.

A final link of an executable with no record in its inputs and no C
compiled in the invocation is not checked. It gets a note, and
`-fvcc-require-image-check` refuses it before anything runs.
`lean-cc --check-image=FILE` with no `--c-unit` (and no `--unit` or
`--loader-only`) reads the records of `FILE` itself and checks the image
against them (refusing units of declarations alone, which leave nothing
to compare). Code that no record names is foreign there too.

**Paths in executables.** A record holds build paths (the source, its
canonical path, the directory, the `-I` arguments), and the linked
executable keeps the notes, outside its loaded image. This is accepted.
No prefix map rewrites them: `-ffile-prefix-map=` is refused when
compiling or checking C (issue #19), and `-fdebug-prefix-map=` maps only
debug paths, of which none are emitted; the replay needs the real ones. Rewriting them in the published
executable after the check is a follow-up.

**Tests.** `tests/run.sh`, *Separate links*: separate
compiles in another directory with a relative `-I`, then a link that is
checked, refused when the check cannot run, and runs. Also: an `-l`
archive, a `-r` object and `lean-cc -S` assembly linked alone; a gcc
object and a lean-cc object whose note was removed (both foreign);
`--check-image=FILE` from records. Negative cases: a source changed after
`-c`, a unit brought in by a linker script, both alone and with foreign
code, a shared library with a record, one source compiled twice, and
`-fvcc-require-image-check` with no records. PR 61's first review adds:
an unused recorded archive under `-fvcc-require-image-check`; a linker
script discarding one unit's note; a map on standard output, and the
user's map file; a linker query next to an existing output; an output
naming a recorded source or header; the dependency-output variables;
`-include` and `__FILE__` in the replay; `-l` in a freestanding link and
with `--push-state`/`--pop-state`; a thin archive of a regular archive;
100,000 lines of foreign assembly; `-###`. PR 61's second review adds:
a record whose options the frontend does not take, in an object (refused,
nothing written) and in an unused archive member (nothing run); a
discarded note of `0xb.o`; an output naming a header read only under
the frontend's `__has_feature`; a relative `CPATH`; a 32-bit `-l`
candidate skipped, and an archive of 32- and 64-bit members refused; two
members of one name; a `-Wl,-z,lazy` link whose recorded source is gone; units
of declarations alone, linked and under `--check-image`; 3000 members of
one archive in the map; `--check-image=FILE` from records on the
fixtures linked by `ld`; and from PR 61's third review, a definition
removed from a source since its compile (the link and `--check-image`
refuse it), a member of `lib.a(debug).a` beside an `lib.a`, a `-Map`, a
`--time-report` and an existing dependency file naming a header of an
included member's replay, a `-Map` naming the output, a foreign `main`
beside a declaration-only unit under `-nostdlib`, `CPATH` and
`C_INCLUDE_PATH` set at the compile only, and `-B` against `-Wl,-L`
libraries; from its fifth, a map naming a library `-l` found or a thin
archive's member (refused, the input kept), a lean-cc object with a
`gcc -flto` one, a time report over a member's header when the link
fails before the members' probes, an explicit archive with an unused
32-bit member, a thin archive's gone and unneeded member, and the
number of `gcc -###` plans of a plain `-c` and of a checked link (one);
and from its fourth, a recorded shared library a linker
script loads, an owner that is both an object and a member, checked
links under `LC_ALL=fr_BE.utf8` (when installed) and the link's
`LC_ALL=C`, a time report after a failed probe, a dependency file that
is the time report, a header `a\ b.h`, a map that cannot be written
(the existing output kept), and `-Wl,-z,lazy -Wl,-M`. The build-system harness
asserts that the build's own link of each program ran the check (a
`check-image` pass in its `--time-report`). In
`tests/lean/DriverTests.lean`, `unit_records` covers the record's
encoding and validation, `notesOfAsm`, and `linkRefusal` with records,
and `unit_record_readers` extended section numbering (and its bounds),
the nested thin member, `mapOwners` on a map ld wrote, `replayCppScript`,
`elfForTarget` and `archiveCompat`, `memberRecords`,
`relativeSearchPath`, `hasCheckedBytes`, the include-path fields and
`pickSplit`, `mapLoads`, `makeWords`'s escaping and `isLtransTemp`.

## How each step is carried out

`Driver/Build.lean` turns the options into a plan of steps (`planPreprocess`,
`planBuild`, pure and unit-tested in `tests/lean/DriverPlanTests.lean`),
then runs it (`execute`), or prints it for `-###`.

| Step | Carried out by |
|---|---|
| compile a C input to assembly | the verified backend: the `compile` function passed to `build` (`compileToAsm` in `Driver/Main.lean`: lean-c-frontend, the first-slice intake, `Compile.compileUnit`, the asm library's printer), with the code-generation settings; shown by `-###` as `"lean-cc" "-cc1" IN "-o" OUT`. lean-c-frontend preprocesses the source itself, with its own command; a C input with a dependency file, `-save-temps` or `-H` also gets a preprocessing pass first (below), whose `.i` is a by-product |
| publish a dependency file of compiled C | the driver, without the prerequisites under lean-c-frontend's own header directory (a cache it regenerates, which a rule must not need: `Options.ownHeaders`); shown by `-###` as `"lean-cc" "-copy" SCRATCH FILE` |
| assemble generated assembly | `gcc -c -x assembler`, with the user's `-B` and `--sysroot` |
| preprocess C alone (`-E`, `-M`, `-MM`) | `hostCpp`, the host `gcc -E` with the user's options |
| the preprocessing pass of compiled C (its dependency file, `-save-temps`'s `.i`, `-H`) and the pre-pass that lists the files it reads | lean-c-frontend's own preprocessing command (`Driver.frontendCpp`: `ExternalCpp.cppArgs`, probed as the frontend probes it), the `CppCommand` passed to `build`; under `-###`, which probes nothing, `hostCpp` is shown in its place |
| preprocess or assemble the user's `.S`/`.s` | the host `gcc`, with the forwarded flags |
| assemble the startup code of a freestanding link | `gcc -c -x assembler`, in a private directory |
| link | the host `gcc` (and so the system linker), with the link items in order; for a freestanding link of C (`-nostdlib`), `-static -no-pie -Wl,--emit-relocs` and the startup object first; for any other link of C (compiled here, or recorded in its inputs), `-Wl,-z,now -Wl,--emit-relocs` first (`Driver.hostLinkArgs`), and no `-pie` or `-no-pie` but the user's: gcc's own default, from its specs and the link's options, decides the kind, which the check reads from the image |
| check the linked image | the driver, after a successful link (not under `-###`): the `postLink` hook of `build`, `CheckImage.postLink` (`Driver/CheckImage.lean`, `docs/design/LINKING.md`), on every link of C compiled in the invocation or of objects with unit records (freestanding or with the C library), against those units (*Checking separate links*); a note instead for a user's `-static` or `-z lazy` link (above), for a link that included none of its inputs' recorded units (an archive of which it took no member), and for one whose units have no code or data (declarations alone), each of which `-fvcc-require-image-check` refuses. `lean-cc --check-image=FILE` and `--emit-unit=NAME`, as the first argument, run the check on its own |

The host preprocessing of `hostCpp` (C alone, the user's `.S`) and every
assembly step get `-march=x86-64 -mtune=generic` first, so that the
predefined feature macros describe the baseline target whatever the host
gcc's own default `-march` is. Compiled C's preprocessing uses
lean-c-frontend's own command (`ExternalCpp.cppArgs`), unchanged.

**The backend.** The verified backend is the `compile` function; nothing
else in the driver depends on it. Compiled C is preprocessed by
lean-c-frontend's own command only (its own predefined macros and
feature header, `docs/PREPROCESSING.md` there): the frontend's run, which
produces the program compiled, and the driver's passes for its
dependency file, `.i`, `-H` list and reads, so that these have the
same macros and search paths as what is compiled. Each is its own run,
though, so `__TIME__` (and `__DATE__` at midnight) can expand differently
in the saved `.i`, the dependency file or the `-H` list than in the
frontend's run when the two straddle a second boundary (with
`#include __TIME__`, the files named can differ too). The reads pass
expands macros (a full `-E` run, its text discarded); with `-MG`, if
that run fails on a missing header, it falls back to `-M -MG`. For
preprocessing alone it adds `-M`'s reads, as GCC expands no macros in
the text under `-M`, `-MM` or `-dM`. A header whose name ends in a colon
(`last:`, which GCC writes unescaped) hides the frontend's own headers
before it in the first rule from the filter of the published dependency
file, which then lists them. `-C` and `-CC` are refused when compiling C (a
comment kept as a token can change which headers the pass reads).
Preprocessing alone (`-E`, `-E -dM`, `-M`) is the host gcc's.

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
- `-Werror` making a warning fatal;
- `-c -o NAME` with names Automake probes (`conftest2.o`, odd characters,
  subdirectories, no suffix).

## Tests

- `tests/lean/DriverTests.lean` and `tests/lean/DriverPlanTests.lean`:
  build-time unit tests of the parser, the flag catalogue and the planner
  (names of outputs, `-save-temps` files and dependency files for compiled
  C, link order, step order).
- `tests/driver/flags.sh`, run by `tests/run.sh`: lean-cc against the host
  gcc, family by family. Wherever lean-cc hands a step to the host, both are
  run with the same arguments in the same directory, and the exit status,
  standard output and every file left behind must be identical (macros under
  each accepted flag, dependency files, `-save-temps` files, objects and
  linked executables). Each rejected flag must be rejected with a diagnostic
  naming it while gcc accepts it. A self-check makes sure that a wrapper which
  drops one flag is caught, for that reason only: the same wrapper without
  that flag must agree with gcc, and the outputs must differ exactly in the
  rules the flag adds. The wrapper is fixed text; the compiler's path reaches
  it in an environment variable.
- Each rejection in `tests/driver/flags.sh` is controlled by gcc at the
  stage the flag is for (an assembly for `-Wa`/`-Xassembler`, a link for
  `-Wl`/`-Xlinker`, `-shared` and `-static-pie`), and, where the flag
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
  the tool is not installed. A one-line C program decides what is expected:
  if it builds, detection must succeed; if it fails with the diagnostic that
  C needs `lean-c-frontend`, detection must fail, and the check that decided
  the failure (Autoconf's last check before its error in `config.log`,
  CMake's "simple test program" output, Meson's sanity check) must show that
  same diagnostic; any other failure of the one-line program is a failure of
  the suite. Where a tool runs
  `--version`, its log must contain lean-cc's version banner. The probe
  projects fail when their feature checks fail (the header check,
  `check_c_source_compiles`, `has_argument`), and each is first configured
  with gcc as a control. In both cases every option lean-cc refused
  during detection must be one gcc refuses too. CI installs the three
  tools.
- `tests/build-systems/run.sh`, run by `tests/run.sh`: real builds with
  `CC=lean-cc` (milestone 5): an Autoconf/Automake, a CMake and a Meson
  toy project configured, built and tested, with gcc's configuration
  header and test results, gcc's dependency files for the Autoconf and
  Meson projects (CMake passes no `-MD` to a compiler it does not
  identify, so its dependency tracking is not compared), and their
  programs checked with `--check-image`; and the pinned expat, zlib and
  inih, which must build or fail cleanly, judged per lean-cc invocation
  (docs/TESTING.md, *Build systems*).
