# `lvcc-compile`: compiling one C unit with an AST record

verified_extern's `lvcc-compile` level compiles a bound C unit with
`lean-cc` instead of clang (issue #290, item 1). This document gives that
level three things:

- the invocation, which writes the object and a sidecar *AST record*:
  the writer's account of the AST it compiled the object from;
- the record's format, and how to check it;
- which theorems (`compile_refines`, `compile_no_stuck`, `compile_safe`)
  apply to such a unit, where they are stated, and the assumptions a
  consumer must meet.

The frozen-AST compile API (docs/design/IMAGE-CHECK.md, section 5, *The
frozen-AST compile API*; `lean-cc --compile-frozen`, *Frozen units* below)
emits the same record format, with `producer.input` `"frozen-ast"`.
verified_extern's `lvcc-compile` level is to switch to it; this CLI path
is not announced for removal (*Fields that depend on the producer*).

## The invocation

```sh
lean-cc -c UNIT.c -o UNIT.o -fvcc-ast-record=UNIT.o.vcc.json [-std=…] [-I… -D… -U… -include …] [-O…]
```

- `-c` of exactly one C file, with `-o` naming the object. The object is
  an ordinary `lean-cc -c` object: the verified pipeline's output
  (`Compile.compileUnit`), printed by the asm library, assembled by the
  host `gcc`, with its unit record note `.note.vcc.unit`
  (docs/DRIVER.md, *Checking separate links*).
- `-fvcc-ast-record=FILE` writes the record to `FILE` after the object.
  It is refused, before anything runs, without `-c`, with more than one
  input or one that is not a C file, without `-o`, with `-o -` or an
  empty `-o`, with an empty `FILE` or `FILE` `-` (a file named `-` is
  spelled `./-`), and
  together with `-###`, `-fsyntax-only`, a query, dependency output
  (`-M…`), the preprocessor-output options (`-H`, `-P`, `-C`, `-CC`,
  `-d…`), `-save-temps` or `--time-report` (`astRecordRefusal?`,
  `Driver/Main.lean`). The driver does not compare `FILE` with the
  build's other writes (docs/DRIVER.md, *Inputs*), but `FILE` and `-o`
  naming one file is refused before anything runs, even when the file
  exists (`writableFile`: each name whose last component is a regular
  file or absent, `ENOENT`, is compared as its existing directory's real
  path, resolved by the driver, and that component; whether the
  directory can be written is not checked). Other names are not
  compared, and get their own diagnostic later, writing no record: one
  ending with `/`, in a directory that does not exist or cannot be
  resolved (`README.md/../x`), or naming an existing directory, link or
  device. An accidental collision is the case covered, not every
  spelling of one file. Another existing object as `FILE` (no record) is
  refused by the prefix rule below;
  another name of the object (a hard link) is not followed. And both
  destinations, the object and `FILE`, must be absent or regular files,
  not symbolic links or devices (`-o /dev/null` is refused), and an
  existing `FILE` must be a file with the record prefix: it
  must begin with the bytes `{"format":"vcc-ast-record"` (a record
  re-serialized otherwise, which the check may accept, is not replaced)
  (`astRecordDestRefusal?`, checked before the compile and again before
  the record is written). And an existing `FILE` is not replaced if
  lean-c-frontend's preprocessor read its contents (`Intake.reads`: an
  `#include`, `#embed` or `__has_embed` of an earlier record, say; checked before the record is
  written, after the object). So the record replaces only a file with the
  record prefix (a truncated record too), never an earlier record whose contents lean-c-frontend's preprocessor
  read. (This CLI compiles with the built-in preprocessor; under host
  preprocessing, which only frontend API callers select, no existing
  record would be replaced.) `FILE` may not be in the
  directory where the frontend manages its own headers (under
  `$XDG_CACHE_HOME/cfrontend`, or `$HOME/.cache/cfrontend` when
  `XDG_CACHE_HOME` is unset or empty), which the frontend creates and writes
  headers into before the compile. Publication can fail after the object is
  written if a path needed for staging the record (in `FILE`'s directory)
  exceeds the host's `PATH_MAX`. As for a checked link's output, the
  driver does not defend against other users who can change a directory
  on the way to `FILE` (docs/DRIVER.md, *The threat model*). The record
  is written to a new file in a private
  directory made in that directory (by its real path), flushed, synchronised (the host's
  `sync FILE`, which must be on `PATH` and succeed) and read back exactly,
  then renamed over `FILE` (`publishAstRecord`; a failure of any step
  refuses the record after the object is written, the old record kept). The
  destination is checked again after the read-back
  (`astRecordDestRefusal?`), so a symbolic link at `FILE` then refuses
  the record; one put there after that check is replaced by the rename,
  not followed (a change during the build, outside the threat model). The record is a new file, as GNU ld's output is: its mode is
  that of a file created in that directory (the umask, or the directory's
  default access control list), not an existing `FILE`'s.
- Every other flag is as for any `lean-cc -c` (docs/DRIVER.md). An
  accepted invocation compiles the unit under `C.Profile.ofStd` of the
  edition its `-std=` selects (`C.Profile.base`, C17's, without one;
  docs/DRIVER.md, *Dialect*), at the trailing-array level of its last
  `-fstrict-flex-arrays` spelling (0 without one); the profile's other
  fields have one value each. Which profile flags are accepted (some, such as
  `-fstrict-aliasing`, by refinement) and which refused is the driver's
  flag table (docs/DRIVER.md, *The profile*). On Linux the record needs
  `/proc` (for the executable's digest); without it the invocation is
  refused before the compile. The supported preprocessing options
  (`-D`, `-U`, `-I`, `-include`, `-std=`, the PIE and PIC levels) can change the
  unit, and so the theorems' input: `-DWORD_MUL=7` and `-DWORD_MUL=8`
  give different units, each in its own record.

The record is written only if the compile succeeds, and the exit status
is non-zero if either the object or the record cannot be made. If the
compile fails, an existing `FILE` (and the object, if the compile failed
before writing it) is left as it was, so a failed rebuild can leave an
old object and record that still match each other. The check (below)
refuses a record whose object is not the one it names, a mismatched or
stale pair after a successful rebuild that changed the object. It does
not read the source, so whether the record agrees with the consumer's
current elaboration and theorem inputs is the consumer's question: compare its AST with the record (check 8)
and its theorem inputs with the record's `identity`.

**Determinism.** The same successful invocation, in the same directory, on the same
files, with the same `lean-cc` and the same preprocessing environment,
writes byte-identical objects and records (`tests/driver/ast-record.sh`
checks this). At a debug level above 0 the compilation directory
(`DW_AT_comp_dir`) of a unit with code is the physical directory, with
the `-fdebug-prefix-map=` rules applied (a data-only unit gets none):
lean-cc runs `as` with `PWD` set to the physical directory itself and,
when a rule renames it, with the rule `--debug-prefix-map=<physical
directory>=<mapped directory>`, so another spelling of the same
directory gives the same object, and maps that cover the
directories and every source spelling that differs between two builds,
to names that exclude them, keep the directories out of the debug
sections' paths (the
sections still differ by directory for a unit with a `static` function,
whose symbol is named after the unit's tag, which is derived from the
physical source path; and the unit record note still names the directory
where a replay needs one, `source.cwd`; docs/DRIVER.md, *Prefix maps and
the compilation directory*).
The preprocessing environment includes the environment
variables the preprocessor reads (`CPATH`, `C_INCLUDE_PATH`), the time
of translation and the local time zone rules (`TZ`, `TZDIR`) where the
unit uses `__DATE__` or `__TIME__` (C17 6.10.8.1), which
`SOURCE_DATE_EPOCH` can fix, and the zone rules for GNU `__TIMESTAMP__`
too, and the modification
time of the source file or of a header, where it uses the GNU extension
`__TIMESTAMP__` (touching a byte-identical file can change the unit). It includes the host
toolchain too: the same `lean-cc` executable runs the host `gcc` and
assembler, and another version of them can give other object bytes from
the same assembly. The record holds
host-dependent data: the resolved source path, the paths of files the
AST's locations refer to (its `files` table), the system headers the
intake prunes by (`intakeInputs`), and the source path as given. Neither
table is a list of every header read: a header that only defines macros
can change the unit and appear in neither. So the AST digest can change
with the spelling of the source path and with the host's headers. Compile from the same
directory with the same relative path to reproduce it.

## The record

The record is one line of JSON and a newline. Its members are in this
order, and its rendering is compact (`Driver/AstRecord.lean`,
`AstRecord.toJson`). Every digest is SHA-256, written as 64 lowercase
hexadecimal digits, of the bytes named. Any SHA-256 implementation,
`sha256sum` for instance, can recompute it.

| Member | Contents |
|---|---|
| `format`, `version` | `"vcc-ast-record"`, `7` (version 6 had no trailing-array level in the profile, `config.profile.flexArrays`, S2a; version 5 had no debug prefix maps, `config.codegen.debugPrefixMap`, in the record or the proof identity, and no `source.compDir`, D1b3b; version 4 had no debug settings, `config.codegen.debugLevel` and `dwarfVersion`, and no `debugLines` in the proof identity, D1b3a; version 3, as #469 wrote it, left the optimisation level out of the proof identity, #424; `2` before the visibility became a theorem input, #245; version 1's profile had no `std`). Until records are kept across lean-cc versions (greenfield development), the version is not a compatibility discriminator: two lean-cc builds that both write version 7 can require different members, and the check refuses any version but this lean-cc's. The numeric members (`version`, `object.size`, `ast.encodingVersion`, `source.pie`, `source.pic`, `config.codegen.pie`, `config.codegen.pic`, `config.codegen.debugLevel`, `config.codegen.dwarfVersion`, `config.profile.flexArrays`) are compared by value: `5`, `5.0` and `50e-1` are the same `version`, and `3` and `3.0` the same level. This lean-cc's version 7 requires the PIC fields, the debug settings, the debug prefix maps and the trailing-array level (`config.codegen.pic`, and in a `c-source` record `source.pic`; a `frozen-ast` record has no `source`; `config.profile.flexArrays`): a record without them is refused (this project keeps no compatibility path for its own earlier records). |
| `producer` | `tool` `"lean-cc"`; `version` (lean-cc's version string); `input` `"c-source"` (this path) or `"frozen-ast"` (`lean-cc --compile-frozen`, *Frozen units*); `executableSha256`, the digest of the `lean-cc` executable that wrote the record (the running file, through `/proc/self/exe`: on Linux the writer refuses before compiling where there is no `/proc`; lean-cc must be run directly (docs/DRIVER.md, the paragraph before *The threat model*); the shared lookup falls back to `IO.appPath`; hashed by the host's `sha256sum`). |
| `toolchain` | `pinned`, the contents of `lean-toolchain` without its trailing newline; `leanVersion` and `leanGithash`, those of the Lean runtime the executable was built with (`Lean.versionString`, `Lean.githash`). |
| `pins` | Every package of `lake-manifest.json` with its revision, in the manifest's order: `LeanCFrontend` (lean-c-frontend) among them. They are written out in `Driver/Pins.lean`, and `scripts/check-pins.sh` (run by `scripts/audit.sh`) checks that they match the manifest. |
| `ast` | `encoding` `"cfrontend/ast"` and `encodingVersion` `1`: the frontend's JSON encoding of `Ast.Program` (`LeanCFrontend.Ast.JsonCodec.encodeChecked`, `docs/AST.md` in lean-c-frontend). `sha256` is the digest of that encoding of the program before the intake (for `c-source`, the program the frontend elaborated; for `frozen-ast`, the program the `--ast=` input decodes to, which the writer does not otherwise tie to the pinned elaboration: *Frozen units*), and `document` that encoding itself, as a JSON string (the canonical JSON text, with its final newline; the digest is of that text's UTF-8 bytes). Both producers write a record only when the program, and the post-intake unit, are exactly what their encodings decode to, compared structurally (`Frozen.roundTrip`, the derived `BEq` of `Ast.Program`): a program with a type-table entry of more than 4096 nodes as a tree, for which that comparison can take time exponential in the size of the shared type graph, gets no record: `-c` fails after writing the object, and a frozen compile fails before writing anything; either way an earlier record at the destination is kept (docs/DRIVER.md says what to do then, for each producer). A program the encoding does not read back as would be refused too (#480); the pinned codec gives none (it keeps a `bits` width since lean-c-frontend#276, and `encodeChecked` refuses the floating constants and depths it cannot keep), so the comparison checks that claim. |
| `intakeInputs` | What the intake reads besides the AST. For `c-source`: `kind` `"system-files"`, with `systemFiles`, the sorted set of the presumed file names (which `#line` can change, C17 6.10.4p4) of the tokens with `sysFile = true` (`Syntax.parseTextFull`): tokens whose presumed file is a system header by its include context. This is not `sysHeader`, the token's own flag, which a system header's macro expanded in a user file also has, as do the tokens spelled in an ordinary quoted header after its `#pragma GCC system_header` (the replacement tokens of a user file's macro expanded there keep the user flag, so have neither), whose presumed file stays out of the list while the pragma's status change is the only one; but the lexer takes a line marker's flag 3 into `sysFile` only from a marker that enters a file (flag 1), returns to one (flag 2) or names another presumed file: in that header, the return marker after it actually enters and leaves a nested file (`2 3`, not after a guarded include that enters nothing), or a `#line` naming another file, carries the flag 3 and so sets it, its tokens after such a marker have `sysFile`, and the presumed name it gives is in the list once a token is recorded there (a marker followed by no token adds nothing: the list is built from tokens), while a `#line` with a line number alone (C17 6.10.4p3), whose marker names the same file, keeps the previous status; the list is of files, not of tokens, which the intake's `Slice.prune` takes. For `frozen-ast`: `kind` `"pinned-record"`, with `manifest`, the canonical text of the pinned environment's manifest (`Manifest.toJson.render`, whose SHA-256 is the pinned record's `manifest`), and `record`, the canonical text of the pinned record of the elaboration (`Pinned.Record.render`), from which the classification is computed (*Frozen units*). `"origins"` (per-definition origins, lean-c-frontend#200) is reserved for the frozen path. |
| `unit` | The post-intake unit, the one `compileUnit` compiled and the theorems are about (below): `sha256` of its encoding, and `document`, that encoding itself (a JSON string), so that a check can compare it exactly and replay its compilation. For `c-source`, `unit = Slice.prune (· ∈ systemFiles) ast`; for `frozen-ast`, `unit` is the frozen intake of `ast` (*Frozen units*). |
| `config` | `unitTag`: `{tag, namespace, root, path}`. `tag` is the `Opts.unitTag` of the compile; `path` is what it is derived from, for `-c` `source.canonical`: the resolved source path, or the path as given when it has none (`CUnit.canonical`, `CUnit.tagOf`); `namespace` and `root` are `null` for `c-source`; for `frozen-ast`, `namespace` is the package name with the manifest's digest (`NAME@DIGEST`), `root` the logical root of the primary file and `path` its path in that root, and `tag` is derived from those three (`Frozen.tagOf`). `profile`: the unit's `C.Profile`, field by field, its edition `std` (`"c99"` or `"c17"`) among them: for `c-source` the edition of the dialect, for `frozen-ast` that of the manifest's dialect (`Frozen.editionOf`), and its trailing-array level `flexArrays` (a number, 0 to 3: for `c-source` the last `-fstrict-flex-arrays` spelling's, which must be the object's unit record's; for `frozen-ast` 0, its manifest having no level yet; a profile without it is refused). `codegen`: the effective settings `optLevel` (one of `"O0"`, `"O1"`, `"O2"`, `"O3"`, `"Os"`, `"Og"`; `-O` is `"O1"`), `pie` and `pic` (the PIE and PIC levels; for `c-source`, they seed the GNU macros jointly: a PIE level above 0 defines all four of `__PIE__`, `__pie__`, `__PIC__` and `__pic__` as that level; else a PIC level above 0, from a last `-fpic` (1) or `-fPIC` (2), defines `__PIC__` and `__pic__` alone as it; with both 0 none is defined; a nonzero `pic` has `pie` 0; ordinary preprocessing, `-U__PIE__` say, can change the macros afterwards; a unit that tests them can elaborate to another AST, which `ast` and `unit` hold; for `frozen-ast`, `pic` is always 0, a frozen compile having no PIC setting, and `pie` selects the code model only, and is recorded in the note: the record holds the manifest's macro options and the canonical encoding of the AST supplied, which no frozen setting changes), `visibility` (`"default"` or `"hidden"`, the effective visibility, the last `-fvisibility=` given: lean-cc refuses to compile under `"internal"` or `"protected"`, and a record of either has no identity; a frozen compile has no visibility setting, its command line accepting only the spelling `-fvisibility=default`, and the check of a `frozen-ast` record accepts only `"default"`), the Booleans `functionSections` and `dataSections`, `debugLevel` (0, 1 or 2, the effective `-g` level) and `dwarfVersion` (0 at level 0, else the DWARF version the unit was assembled with, 2 to 5; a `frozen-ast` record has 0 and 0, a frozen compile having no debug setting), `debugPrefixMap` (the `-fdebug-prefix-map=OLD=NEW` rules in command-line order, each an array `[OLD, NEW]` split at the last `=`; `[]` at level 0, where no name is written, and in a `frozen-ast` record), and the Boolean `stackClashProtection` (the last of `-f[no-]stack-clash-protection`: it changes no code and is not in `Opts`, but the check re-runs the dynamic-allocation gate under it, `CUnit.dynAllocGate`, and compares it with the object's note; docs/DRIVER.md, *The rule*). `Opts` is the tag, the profile, the optimisation level `optLevel` (`Opts.optLevel`: at `"O0"` instruction selection uses no optional rule; for both producers the level the unit is compiled at and the check replays, which leaves the frontend's macros as they are), the code model of `pie` and `pic` (`CUnit.codeModelOf`: `pie` at a PIE level above 0, else `pic` at a PIC level above 0, which adds a local alias for each external function the unit defines and points the unit's own direct calls at it, so that its assembly differs from `nonPic`'s when the unit defines an external function (a unit that defines no external function prints the same: one of declarations, internal functions or data definitions alone, say), else `nonPic`, which emits the same code as `pie`), `hiddenDefault`, whether `visibility` is `"hidden"` (issue #245), `debugLines`, whether `debugLevel` is above 0 (line rows, docs/DRIVER.md, *Line tables*; the version is an assembler option, outside `Opts`), and `debugPrefixMap`, the maps the rows' file names are rewritten under; the other settings select nothing in the backend (docs/DRIVER.md, *Code-generation settings*). |
| `object` | `sha256` and `size` of the object file's bytes; `asmSha256`, the digest of the printed program (`obj.asm.print`): the assembly it was assembled from without the unit record note after it and, under DWARF 5, without the `.file 0` line before it. |
| `frozen` | `frozen-ast` only, in place of `source`: `noteFormat` `"vcc-unit-frozen-3"` (the object's frozen unit record), `manifest` (the manifest's digest) and `main` (the logical primary file, `Pinned.Record.main`). |
| `source` | `c-source` only: the provenance fields of the object's unit record note (the note's tag is `config.unitTag.tag` and its level `config.codegen.optLevel`; its FNV-1a 64-bit assembly hash is only in the note, distinct from `object.asmSha256`) (`noteFormat` `"vcc-unit-10"`, `path` as given, `canonical` (the source's real path, or the path as given when it has none, `CUnit.canonical`: `/dev/stdin` on a pipe, say), `cwd` (the directory a replay runs in, `/` when the invocation's directory is not needed: an absolute source path and no relative include inputs), `std`, `noWarnings`, `pie`, `pic`, `cppArgs`, `cpath`, `cIncludePath`, `compDir` (the compilation directory the debug sections name: the physical directory with the prefix maps applied, empty at level 0), `transDate` and `transTime` (the expansions of `__DATE__` and `__TIME__` at the compile, quotes included, when a file the unit read or a `-D` operand (name and value) names either or its preprocessed output holds an expansion's text, both empty otherwise); and, not in the note, `reads`: the files whose contents the frontend's built-in preprocessor read (headers, `#embed` resources and the resources of `__has_embed` queries whose parameters it supports, not the main file; `Intake.reads`, from which `-MD` writes its dependency file), as it named them, sorted, each once, or `null` with the host preprocessor, which does not report them. The check takes it as provenance and checks its form only (it does not preprocess). The tracker's committed sample-theorem check (`scripts/tracker/theorem-ast.py --check`, docs/TRACKER.md, *Theorems*) uses it to refuse a unit whose preprocessing read a file its row may not depend on (for a row of one unit, a fetched record's file; for a row of several, anything but this repository's files, its own record's (`cache/...`, for a fetched record's row) and the host's system headers, by the spellings docs/TRACKER.md, *Theorems*, gives); the headers it hashes and lists in the program module are another inventory, `intakeInputs.systemFiles` (the system files the unit's tokens come from), not these reads. And `lookups` (#1482): the lookups the built-in preprocessor made for `__has_include`, `__has_include_next` and `__has_embed` (`Intake.lookups`, from its `Host.onQuery` reports, one for each completed search, whether the host or the preprocessor's contents cache answered it; the body of a skipped group makes none, nor does an `#elif` after a taken arm or inside a skipped outer group, but an `#elif` after untaken arms is evaluated and makes its own), whose answer can select the unit's declarations whether or not a file is read (`__has_include` opens nothing; `__has_embed` makes its own read of a resource it found, which `reads` lists, only when it supports every parameter, and otherwise answers 0 without that read, though an operand, a nested query in `limit(...)`, can itself read): each an object `{op, name, quoted, dir, start, found}`, its members in that order (`op` `"__has_include"`, `"__has_include_next"` or `"__has_embed"`; `name` the header or resource name; `quoted` whether it was `"..."`; `dir` the directory of the including file searched first, with its final `/` (`""` for a quoted name in a main file named without a directory, `main.c`), or `null` for an angled name, `__has_include_next` and an absolute name; `start` the zero-based entry of the include search list the search went on from, which can be the list's length, after its last entry; `found` the path of the file found, as the preprocessor names it, or `null` when the search found no candidate the host reports as an existing regular file), each once, sorted by their JSON text (as `lookupJson` writes it, no white space), or `null` with the host preprocessor, as `reads`. The check takes it as provenance and checks its form only: an entry not in that form, entries out of order or repeated are refused. `theorem-ast.py` holds a found file to the rule of a read, for either kind of row, and accepts an absent lookup. The note's visibility field, empty for default and `hidden` for hidden, is not repeated here: `config.codegen.visibility` gives the same setting as `"default"` or `"hidden"`; nor is its stack-clash field, empty for off and `stack-clash` for on: `config.codegen.stackClashProtection` gives it as `false` or `true`; nor its debug field, empty at level 0 and `gL:V` above it: `config.codegen.debugLevel` and `dwarfVersion` give it; nor its prefix maps: `config.codegen.debugPrefixMap` gives them; nor its trailing-array level (field 7): `config.profile.flexArrays` gives it; docs/DRIVER.md, *Checking separate links*). |

**The proof identity** (`AstRecord.identity`, for #293's image check):
the compact rendering of `{unit: <unit.document>, opts: {unitTag:
<config.unitTag.tag>, profile: <config.profile>, codeModel: <the code
model of config.codegen.pie and config.codegen.pic>, hiddenDefault:
<whether config.codegen.visibility is "hidden">, optLevel:
<config.codegen.optLevel>, debugLines: <whether config.codegen.debugLevel
is above 0>, debugPrefixMap: <config.codegen.debugPrefixMap>}}`, the theorems' own inputs for the unit: the
post-intake unit and its `Compile.Opts` (the tag, the profile, the code
model, the visibility, the optimisation level, `Opts.optLevel`, and the
line rows, `Opts.debugLines`, and the prefix maps the rows' file names
are rewritten under, `Opts.debugPrefixMap`; levels 1 and 2 have one
identity, and the DWARF version none). The
record holds the PIE and PIC levels themselves (`config.codegen.pie`,
`config.codegen.pic`); the identity holds only the code model they
select (`CUnit.codeModelOf`), so the `-fpie` and `-fPIE` records of one
unit document, tag, profile, effective visibility, level, line rows and
prefix maps have one identity, as do its `-fpic` and `-fPIC` records (`"pic"`). The
profile is rendered in its canonical form whatever the order of the
record's members: today one profile per edition and trailing-array level,
`{"aliasing":"unchecked","restrict":"ignored","fpContract":"off","loops":"preserved","overflow":"undefined","std":"c17","flexArrays":0}`
and the same with `"std":"c99"` or another level from 0 to 3.
`unit.document` is compared as the string it is, so a caller compares
canonical documents only: those of records the check accepted (check 4
makes it canonical), or its own unit encoded by `Frozen.roundTrip` (the
canonical encoding, refused unless it decodes to the unit itself), not
by `LeanCFrontend.Ast.JsonCodec.encodeChecked` alone: the encoding does
not represent every program exactly, so a consumer's program that it
represented lossily (as an enumeration whose compatible type is a
bit-field's was before lean-c-frontend#276; the pinned codec keeps it)
would have the identity of another. Equivalently, a
consumer can decode the record's `unit.document` and compare it with its
own program structurally. For example, a unit tagged `t`
at PIE and PIC levels 0 under C17 at trailing-array level 0, compiled
with the default visibility at `O0` without `-g`, whose document is `D`
has the identity
`{"unit":"D","opts":{"unitTag":"t","profile":{"aliasing":"unchecked","restrict":"ignored","fpContract":"off","loops":"preserved","overflow":"undefined","std":"c17","flexArrays":0},"codeModel":"nonPic","hiddenDefault":false,"optLevel":"O0","debugLines":false,"debugPrefixMap":[]}}`
(with `D` escaped as a JSON string), and the same unit compiled under
`-std=c99` has `"std":"c99"` in its place, and under
`-fstrict-flex-arrays=3` `"flexArrays":3`.
Provenance is left out: the pre-intake AST and `intakeInputs`, which the
check replays the pruning of (check 5), what the tag is derived from, the
PIE and PIC levels beyond their code model (PIC levels 1 and 2 contribute the same code model, `pic`), the `codegen` settings other than `pie`, `pic`, `visibility` (as `hiddenDefault`), `optLevel`, `debugLevel` (as `debugLines`) and `debugPrefixMap`, how the record was produced (`producer`,
`toolchain`, `pins`), and the object. Two records name the same theorem
input exactly when their identities are equal strings (`sameIdentity`).
The comparison is of the encodings, not of their digests. Equal
encodings are equal programs because both producers record a unit only
when its encoding decodes to the unit itself, compared structurally (the
`ast` row; #480): the identity does not rest on the codec's claim to represent every program it encodes. A link's
identity is the ordered list of its units' identities. The version names
the record's members as this lean-cc writes them (see `format`, `version`), not the identity's rendering: identities are
compared as one lean-cc computes them, not persisted across lean-cc
versions. `identity` reads only a record of this lean-cc's format and
version (another version's members have another meaning: #469's version 3's
`optLevel` was provenance, and its `-O0` unit selected the optional
rules; version 4 had no debug settings, version 5 no prefix maps, and version 6 no trailing-array level), so a record of version 6 or earlier has no identity to compare; the encoding
of theorem inputs a caller supplies directly, with no version, is
`identityOfInputs`.

**Fields that depend on the producer.** `producer.input`, the `kind` of
`intakeInputs` and its other members, `config.unitTag`'s `namespace`,
`root` and `path`, and `source`. A frozen record carries `frozen`
(`noteFormat`, `manifest`, `main`) instead of `source`. The other members
mean the same in both producers, and both write version 7 (version 1
reserved `"frozen-ast"` and the tag's `namespace` and `root`; version 2
added the profile's edition, `config.profile.std`; version 3, #245, made
the visibility a theorem input; version 4, #424, puts the optimisation
level in the proof identity, the level both producers compile at and
the check replays; version 5, D1b3a, adds the debug settings and puts
`debugLines` in it; version 6, D1b3b, adds the debug prefix maps, in
the settings and the identity, and the compilation directory,
`source.compDir`; version 7, S2a, adds the profile's trailing-array
level, `config.profile.flexArrays`), and a checker of either producer
refuses a `producer.input` or an intake kind it does not know.

## Checking a record

```sh
lean-cc --check-ast-record=UNIT.o.vcc.json UNIT.o [--ast=AST.json]
```

This mode is selected by the first argument, after response-file
expansion (as `--check-image` is). It
first reads the record, the object and, if given, the `--ast` file (and,
for a `c-source` record only, hashes the running executable: a
`frozen-ast` record's digest is provenance, check 2, so its replay needs
no `sha256sum`, and nor does a record refused by its JSON, format,
version or producer `tool` and `input`, which are decided first); a file that cannot be read is reported then, before any
check. It exits 0 and
prints the unit's digest if every check passes; otherwise it exits 1,
naming the first check that failed (`AstRecord.checkWith`):

1. the record is of this format and version, and no object in it repeats
   a member name (JSON readers differ on which of two they take);
2. its producer is `tool` `"lean-cc"` with `input` `"c-source"` or
   `"frozen-ast"` (a frozen record's checks 4 to 7 are *Frozen units*'),
   and its producer metadata is
   this `lean-cc`'s: the same `producer.version`, `executableSha256`,
   `toolchain` and `pins` (a comparison of values, not an authentication
   of who wrote the record). For a frozen record `executableSha256` is
   provenance (docs/design/IMAGE-CHECK.md, section 5): it must be a
   digest but need not be this executable's, so a `lean-cc` built independently from
   the same sources and pins replays it;
3. the object's bytes, read once, have the record's `object.sha256` and
   `size`, and are an ELF64 little-endian x86-64 relocatable object
   (`EM_X86_64`, `ET_REL`, not an archive), whose unit record notes can
   be read (an unreadable note section is reported here; their number
   and contents are check 7's);
4. `unit.document` has the digest `unit.sha256`. It decodes, it is the
   canonical encoding of the AST it decodes to, that AST passes the
   frontend's `WellTyped` checker and the intake's decision
   (`Compile.sourceCheck`), and `intakeInputs` is of the kind `system-files`,
   with `systemFiles` a list of strings, and no other member: a frozen
   record's (`frozen`, or the intake inputs `manifest` and `record`) is
   refused as the other producer's, any other intake input as unexpected;
5. the pruning, replayed: `ast.encoding` and `ast.encodingVersion` are the
   frontend's (`cfrontend/ast`, 1), `ast.document` has the digest
   `ast.sha256`, is canonical, passes the frontend's `WellTyped` checker
   (as the driver checks the elaborated program before pruning it), and
   pruned by `intakeInputs.systemFiles` (`Slice.prune`) gives exactly
   `unit.document`. The driver's source-level refusals
   (`frontendSliceFull`) read the preprocessed text, its syntax tree,
   the preprocessor's evaluated feature queries or its file reads, which
   the record does not hold, so none of them is replayed. Among them are
   GNU case ranges, member alignment specifiers, the placement
   attributes and their feature queries, a C99 unit's read of the
   system `<threads.h>`, the visibility attributes the elaborated unit
   cannot show (`Driver.VisAttr`: the merged AST keeps only each
   symbol's last visibility and not where an attribute was written), and
   the visibility guards that compare the unit with the program before
   the pruning or read declarations' attributes (`prunedHiddenRef`,
   `prunedEmittedRef`, `hiddenCallTarget`; #245). This list is not the rule: the authoritative
   text is docs/DRIVER.md (the `<threads.h>` read, decision 70(b)) and
   docs/C-SEMANTICS.md (the placement attributes and their queries,
   under *Refusals kept for agreement with GCC*, and the other
   refusals with the rules they protect), and the implementation is
   `frontendSliceFull` in `Driver.Frontend`, with `Driver.PlacementAttr`;
6. compiling the unit with `config.unitTag.tag`, `config.profile` (its
   trailing-array level `flexArrays` a member it must have, 0 to 3 by
   value, else the record is refused), the code model of `config.codegen.pie` and `config.codegen.pic`, and the
   visibility of `config.codegen.visibility` (`CUnit.compileProgram`,
   the driver's compile function, given `CUnit.codeModelOf` of the two
   levels and `Opts.hiddenDefault`; each level must be an integer from
   0 through 2, and a nonzero PIC level needs PIE level 0, and the
   visibility must be `default` or `hidden`, else the record is refused
   here, before its assembly is compared), at `config.codegen.optLevel`,
   prints
   assembly whose digest is `object.asmSha256`; before it compiles, the
   dynamic-allocation gate (`CUnit.dynAllocGate`) runs under
   `config.codegen.stackClashProtection`, which must be a Boolean
   (`stackClashOf`: a record without it is refused here), and with line
   rows when `config.codegen.debugLevel` is above 0 (`debugOf`: the
   level 0, 1 or 2 and `dwarfVersion` 0 at level 0, else 2 to 5, or the
   record is refused here) and the recorded prefix maps
   (`debugMapsOf`: a list of `[OLD, NEW]` string pairs, empty at level
   0, or the record is refused here);
7. the object's bytes (the same bytes as check 3) carry exactly one
   lean-cc unit record. Its tag is the record's, its optimisation level
   is `config.codegen.optLevel` (the note's level is compared with it
   directly; `source` has no level), its assembly hash (`fnv1a64`) is
   that of the replayed assembly, and its provenance is the record's
   `source`: the source path, `canonical` (also
   `config.unitTag.path`) and directory, `-std=`, `-w`, the PIE level
   (also `config.codegen.pie`), the PIC level (also
   `config.codegen.pic`; `source.pie` and `source.pic` are each compared
   with the note's), the visibility (also
   `config.codegen.visibility`), the preprocessor arguments, the
   include-path variables, and the date and time of translation
   (`source.transDate` and `source.transTime`, each compared with the
   note's); and `config.profile`'s `std` is the edition
   that dialect selects (`editionOf`), and its `flexArrays` the note's
   trailing-array level (field 7). The tag is the one lean-cc derives from the
   resolved path (`CUnit.tagOf`), and `config.unitTag.namespace` and
   `root` are null. `config.codegen.stackClashProtection` is compared
   with the note's stack-clash setting, and `config.codegen.debugLevel`
   and `dwarfVersion` with its debug setting, `config.codegen.debugPrefixMap`
   with its prefix maps, and `source.compDir` with its compilation
   directory. The
   other `codegen` settings (the section flags)
   are informational: they change no compiled code, and the note does
   not record them, so the check requires only that they are present, of
   their types (`visibility` and `optLevel` are not informational: they
   are replayed and compared with the note, above);
8. with `--ast=FILE` (an AST in the frontend's encoding, for instance
   the consumer's own elaboration of the unit): its canonical encoding
   is exactly `ast.document`.

What this does and does not establish:

- Checks 3, 6 and 7 tie the object to `unit.document`: the object is the
  file named, and the unit the record embeds *compiles to* the assembly
  whose hash the object's own note carries. They do not show that this
  unit, rather than another that compiles to the same assembly, is the
  one the writer compiled: two units that differ only in their source
  locations (a blank line added before a function) print the same
  assembly, and the object matches either record. Which unit was
  compiled is the writer's account; the consumer's own comparison of its
  theorem inputs with `identity` is what ties its proof to the record. Check 7 compares 64-bit FNV
  hashes, as the linked-image check's stale-object test does. That the
  object's bytes are those of the assembly rests on the host assembler,
  as for every `lean-cc -c` object (docs/TRUST.md). The linked-image
  check (`--check-image`, docs/DRIVER.md) compares the checked units'
  linked code, data and placement with the compiled model directly
  (foreign code is opaque to it).
- The record is not trusted for soundness: the check recomputes what
  the object and the record's ASTs determine (the pruning by the
  recorded system files, the compilation, the object's digest and
  note). It takes the system-file list itself from the record, without
  recovering the preprocessor's classification, and it accepts the
  informational code-generation settings by their types and, for
  the section flags, their types (check 7); `visibility` and
  `optLevel` are theorem inputs, replayed by the compilation (check 6)
  and compared with the note (check 7). (A frozen
  record's intake is replayed from its manifest and pinned record, and
  its visibility must be `default`: *Frozen units*.) A consumer that wants the guarantee about its
  own AST must compare the theorems' inputs it uses with the record's
  `identity`: the post-intake unit (`unit.document`) and the options
  (`config.unitTag.tag`, `config.profile`, the code model of
  `config.codegen.pie` and `config.codegen.pic`, whether
  `config.codegen.visibility` is `hidden`,
  `config.codegen.optLevel`, and whether `config.codegen.debugLevel` is
  above 0). Check 8 alone shows only
  that its elaborated AST equals the record's `ast.document`. The check
  recomputes the relations it can (the pruning, the compilation, the
  object); it does not authenticate that lean-cc elaborated that AST,
  and other elaborated ASTs could prune to the same unit. A consumer
  that prunes that AST itself with other system files and so gets
  another `unit.document`, or states its theorem with other options,
  proves something about another unit. It
  should not rely on the record's digests alone.

## Frozen units

A frozen unit is a program the frontend elaborated in a pinned
environment (`include_c`'s `Embed.Included`: its program and its
`Pinned.Record`, lean-c-frontend's `docs/INTERFACE.md`, *Embedding C in
Lean*), compiled without its source (docs/design/IMAGE-CHECK.md,
section 5; `Driver/Frozen.lean`). The library entry is `Frozen.compile`:
given the program, the pinned record, the manifest the record names and
the package's name, with the settings, it runs the frozen intake, then
`CUnit.compileProgram`, and returns the post-intake unit, the object, its
printed assembly, its unit record note, the canonical encodings of the
program and the unit, the AST's hash (`astSha256`, the record's
`ast.sha256`), the theorem options (`opts`, the `Compile.Opts` the unit
was compiled with: with `unit`, the pair the theorems take) and the
inputs and settings it was given. The command is

```sh
lean-cc --compile-frozen --ast=AST.json --pinned-record=RECORD.json --manifest=MANIFEST.json \
  --package=NAME -fPIE -o UNIT.o -fvcc-ast-record=UNIT.o.vcc.json
```

with the PIE level `-fPIE`, `-fpie` or `-fno-pie` (or its spellings
`-fno-PIE`, `-fno-pic`, `-fno-PIC`; one is required, the last given
wins), and optionally `-O0`, `-O`, `-O1`, `-O2`, `-O3`, `-Os` or `-Og`
(the level the unit is compiled at, as with `-c`: the last given, `-O0`
with none), `-f[no-]function-sections`, `-f[no-]data-sections`
(provenance, as for `-c`), `-f[no-]stack-clash-protection` (recorded,
and the dynamic-allocation gate's setting) and
`-fvisibility=default` (docs/DRIVER.md, *Frozen units*, has the full
list);

with the program in the frontend's encoding (the program compiled is the
one `AST.json` decodes to; the document must declare the pinned
encoding's capabilities, `sizeof-erased-vm` and `used-externals`, so a
document from an encoder without those guarantees is refused and must be
regenerated. The capabilities bound the encoding, not the producer:
nothing in the document, the pinned record or the manifest names the
frontend revision that elaborated the program, and a document from
another pin that declares them, earlier or later, is accepted (#1134).
A frozen unit's source-level meaning is therefore its producer's: the
compile and its theorem are about the AST as given (docs/TRUST.md),
including any fold a since-fixed producer got wrong), the pinned record and the manifest in the
frontend's own formats (`cfrontend/record`, `cfrontend/manifest`),
the record's text published as for `-c` (docs/DRIVER.md, *Frozen units*).

**The tag.** `config.unitTag` is `{tag, namespace, root, path}`:
`namespace` is `NAME@DIGEST`, the package name with the manifest's
digest (`Manifest.digest`); `root` and `path` are the logical primary
file's root (the manifest's source root) and its path in it. The tag is
the path's stem, then `_` and the hash of the three, sanitized as for
`-c` as a whole, so that it never starts with the reserved `__vcc_`
(`Frozen.tagOf`). It names no disk path, so another checkout of
the package gives the same tag. It gives the same record and object too
when the frozen inputs, the settings, the `lean-cc` executable and the
host toolchain are the same: the `gcc` driver and its configuration, so
the effective assembler invocation (its options, `-mx86-used-note` say),
as well as the assembler (as *Determinism* says for `-c`). Two units of
packages with the same name, identical manifests and the same path get
the same tag; a link refuses such duplicates once it recognises frozen
units (IMAGE-CHECK.md section 9, PR 6).

**The unit record note.** The object carries one `.note.vcc.unit` note
of the format `vcc-unit-frozen-3` (`UnitRecord.FrozenNote`): its tag, the
FNV-1a hash of its printed assembly, its PIE level, its optimisation level, its
stack-clash setting (`stack-clash` or empty), the namespace, the
root and the path. `--check-image` without explicit units (`--unit=`,
`--c-unit=`, which take the place of the notes) and without
`--loader-only` replays it from its AST record (`--ast-record=`,
*Checking an image of frozen units*) and refuses it by name without one;
a checked link by lean-cc (one that runs the linked-image check)
replays it from its AST record too, given with `-fvcc-frozen-record=`
(docs/DRIVER.md, *Frozen units*), and refuses it by name without one. A partial link (`-r`) replays no note, so it
neither checks nor refuses it; an unchecked final link replays none
either, but its inventory of the output's notes (each must be a unit
compiled in the invocation or one the pre-scan found in its inputs; a
note the pre-scan found need not reach the output, an archive member
the link leaves out, say) reads every note of the output, and refuses a
frozen one there that the pre-scan did not find (one brought in through
a linker script, say). An output that reads back empty (a link to `-o /dev/null`)
has no notes, so a frozen note that went only there is not refused; an
output that cannot be read fails the link.

**The intake.** As the source path's, as far as the AST suffices
(IMAGE-CHECK.md section 5, *Checks*): the target is `x86_64-linux` (the
program's and the manifest's); the frontend's `WellTyped` checker
accepts the program; `Slice.prune` removes the system-header
definitions its reference scan finds unused, by the classification
below (the scan reads typed static initializers too, so `_Bool b =
&hidden;` keeps a system header's `static int hidden;`, #922; a unit
the checker refuses after pruning is refused as a bug of the intake),
and, whatever the
classification, the other names of the symbols it removes and the
string literal objects no kept definition designates (`unit.strings`:
`sizeof "abc"`'s literal, an unevaluated operand, C17 6.5.3.4p2, is
removed even from a unit with no system header); the checks of the
definitions the pruning removed, which compare the program with the
pruned unit and read the AST only, refuse as on the source path
(`prunedHiddenRef`, `prunedEmittedRef`, through
`FrozenIntake.prunedRefs`; #1133); the checker accepts the
pruned unit; and the intake's decision (`Compile.sourceCheck`) accepts
it. The driver's source-level refusals (*Checking a record*, check 5,
which cross-references their rules) read the preprocessed text, its
syntax tree, the preprocessor's evaluated feature queries or its file
reads, and the frozen intake does not run them: it has the AST they
leave (a `noinit` object as an ordinary one, say) and the pinned
record's observations, which are not the evidence those checks need
(a recorded read of a header named `threads.h`, say, but not whether
it is one of the host probe's system headers by resolved identity), so a frozen compile can accept
a unit the source path refuses (IMAGE-CHECK.md section 5). Nor is the source path's elaboration-time profile: the
driver elaborates with a frontend profile without atomics
(`frontendProfile`), under which elaboration reports an error for every
atomic builtin, before it folds one, and the driver rejects that
elaboration, while a frozen program comes, by the inputs' account, from
an elaboration under its pinned environment's profile (the command
checks the manifest against the pinned record, but does not replay the
elaboration, so it takes the AST given whatever produced it, even one
folding a builtin the manifest's profile would refuse), which may have
folded a builtin into its result
(`__atomic_is_lock_free` on a plain `int`, into a constant), leaving the
AST checks nothing to refuse, or left one as an ordinary call that
survives the intake (GNU17 `__atomic_load(p, out, order)` with a
runtime `order`, which the frontend emits as a call of
`__atomic_load`, no atomic node): such a surviving call is an
ordinary call of that symbol. Where it resolves to a compiled
definition (one of the units', by an asm label say) it is an internal
call; where it resolves to a foreign one (`libatomic`'s) it is a
foreign call, under the ordinary call, ABI and memory rules (callee
compatibility, the environment's memory permissions), with the
environment's contract, `Contract.any` by default, the only source of
any `libatomic`-specific behaviour, which does not supply the C
library's requirements (C17 7.17.5.1's for a
`atomic_is_lock_free` query, say) (docs/C-SEMANTICS.md, on the folded
builtins; IMAGE-CHECK.md section 5; the theorems are about the AST
given). The settings are the frozen invocation's flags (above), not
every code-generation flag the driver accepts (`-fomit-frame-pointer`,
say, is refused): the PIE level, which is required, since there is no
host compile whose default it would follow; the optimisation level,
which the unit is compiled at and its record (`config.codegen.optLevel`)
and note name, so that the check replays it; the section flags, as
provenance; the stack-clash setting, which the record and the note name
and under which the check re-runs the dynamic-allocation gate; and
`-fvisibility=default` only.

**The classification** (the interim classification, the trusted
`VerifiedCC.Frontend.SystemFiles.systemFiles`, which the frozen path,
`Driver.FrozenIntake`, runs as it is; docs/TRUST.md),
a function of the manifest and the pinned record only, so that a check
replays it exactly. A location's file is the lookup path the
preprocessor used (`sys/./h.h` for `<./h.h>` found in the root `sys`),
with a frontend header's lookup path under the frontend's root named in
the frontend's presumed directory (`frontend/math.h` is
`<cfrontend-include>/math.h`, lean-c-frontend#290; the classification
names its system files so, `SystemFiles.presumedName`, and a name that
a user included path also has, under a root named `<cfrontend-include>`,
is user), or the presumed name a `#line` (C17 6.10.4p4) or a GNU linemarker
(`# 42 "generated/header.h" 3`, a GNU extension) gives (the limitation
below). The classification reads the record's lookup roles only, so a
linemarker's system flag (`3`) is no system evidence: a name no recorded
lookup gives is a user file's.
The *included files* are the primary file (`Pinned.Record.main`) and
the paths the record shows found by an inclusion directive's search
(`FileQuery.find` of `#include`, `#include_next` or `#import`, a hit
whose body an include guard then skipped included; the resource and
existence queries, `#embed`, `__has_embed`, `__has_include`,
`__has_include_next` and `#pragma GCC dependency`, are no evidence of a
header's inclusion role). Both rules below range over the included
files only. An included file is a system file when:

- every inclusion of it is a system one: found through a search entry
  of a root with `system` (whatever file included it), or beside its
  includer (a quoted include resolved from the includer's directory,
  `"sub/b.h"` or `"../other/b.h"` included, whose result can be in
  another directory) with a system includer. The record names each hit but not its includer, so the
  includer of a beside hit in a directory may be any included file of
  that directory (the hit itself when its lookup path is in that
  directory, as for a header that includes itself, but not
  `sys/sub/b.h`, found as `"sub/b.h"` from `sys/`). The files that may be user
  files are the least fixed point seeded with each file that has an
  inclusion through a user root's entry, as the primary file, through no
  search entry the record's search can place, or beside an includer in a
  directory with no included file, and closed under: a file found beside
  a file that may be a user file. Of the rest, a file is a system file
  when a chain of beside hits reaches it from a file with an inclusion
  through a system entry (that file included). So quoted siblings of a
  system header that include one another, and a header found through a
  system entry that includes itself inside its include guard, are system
  files when the lookup and identity rules admit them: no inclusion of
  them is a user one, and no included file of their identity is a user
  file. (From `src/m.c`, `"../sys/h.h"` is a beside hit of the primary
  file, `src/../sys/h.h`, so that spelling is a user file even when the
  guard skips its body, and its identity, shared with `sys/h.h`, vetoes
  the system spelling.) A beside hit no system entry leads to is not (a guarded user
  header that includes itself stays a user file). The rule takes the record's lookup
  history as complete, as a pinned run records it: every included file's
  first inclusion is a recorded lookup, so a file with no recorded way in
  (a self-hit alone) does not occur. In a record missing lookups, such a
  file is neither seeded as a possible user file nor reached, and so is
  not taken as a possible includer of the files beside it, which can
  then be system;
- and no included file with its canonical identity (the record's
  `identity` observations; a path with no identity observation is its
  own identity) is a user file, the primary file
  included; and, where the record lacks the canonical identity of the
  file or of the primary file, its bytes are not the primary file's (the
  record keeps their digests): this byte fallback vetoes only when both
  read digests are present and equal, so a missing digest vetoes
  nothing. The classification treats two known,
  distinct recorded identities as two files even when their bytes are
  equal (two hard links of one file have distinct real paths, and so
  distinct identities: the record's identity is the evidence it uses),
  and equal bytes as the evidence only where an identity is absent. A file this rule makes a user
  file may be the includer of the files beside it: the fixed point is
  recomputed with it a user file, until no file changes.

A header of a user root that `#pragma GCC system_header` makes a system
header, and the files it includes beside itself (which the pinned
preprocessor enters as system headers when the include comes after the
pragma), are user files by their lookup
roles: their definitions are kept (an unused `long double` helper there
can make the intake refuse the unit), the conservative side.

Every other location's file is a user file: a file found through a user
root's entry, the primary file, a file with conflicting roles, a found
path no search entry and no includer's directory gives, and a name no
search found (a `#line` or linemarker name). **Where the classification cannot tell,
the definition is kept**: `Slice.prune` decides by the location of each
prunable entry of the AST (a definition without external linkage and
without symbol attributes, an internal function or object or a
block-scope `static` object, `Slice.funPrunable`, `globalPrunable`,
removed when the pruning's reference scan finds no kept entry reaching
it), so an entry whose representative
location is a user file's is never pruned, and the uncertain cases only
prune less, never more. That protects the location the predicate is
applied to, not every location of an entry: `Slice.prune` reads one
location of an entry, its representative `loc.file` (the frontend keeps
the others in `declLocs`), so a declaration in a user file that shares
its entry with a system-located representative goes with it: an object with
internal linkage declared in a system header and again in a user file
(`static int x;` in both, C17 6.2.2p3, 6.9.2p2) is one entry whose
`loc` is the header's, and the other C names of
a symbol (`__asm__` labels, `sharedGlobals`, `sharedFunctions`) go with
their symbol's entry, an inline body in a user file included. A `#line`
or linemarker in a user file that names a system file's lookup path makes its definitions that
file's: IMAGE-CHECK.md section 5 states that limitation, which
per-definition origins (lean-c-frontend#200) remove. A linemarker can
also change a file's system status without renaming another file: in a
system header, `# 1 "sys/wrapper.h"` without the flag `3` makes the
pinned preprocessor treat the header, and the files it then includes
beside itself, as user code until another directive (a
`#pragma GCC system_header`, another marker) changes the status, while the linemarker leaves
the lookup roles unchanged: the classification still reaches those
children from the header's system lookup, and, unless its other rules
make a child user, can prune their unused definitions. One such rule is
the identity veto: the primary file's `#include "../sys/child.h"` gives
the user lookup path `src/../sys/child.h`, another spelling of the
child's identity than the system `sys/child.h`, and the recorded shared
identity makes `sys/child.h` user too, so its definitions are kept. A child
no such rule makes user can lose its unused definitions (an unused `long double` helper the
source path would keep, and refuse). That is
the same limitation, on the side of pruning more: the theorems are
about the unit as pruned, and per-definition origins remove it too.

**Checking a frozen record.** `lean-cc --check-ast-record` takes a frozen
record too, replaying it from the record's AST and intake inputs, never
from source: a record without `ast` is refused. Checks 1 to 3 are as
above and run first, then the frozen checks 4 to 7 below, then check 8
as above (the AST given, last):

4. `unit.document` is checked as above, and `intakeInputs` is of the kind
   `pinned-record`: its `manifest` is a manifest in its canonical text,
   its `record` a pinned record in its canonical text, naming that
   manifest's digest, and `frozen` names the note format, that digest and
   the record's primary file; the record has no `source`, and its intake
   inputs no other member (a C source record, likewise, has no `frozen`
   and no intake inputs but `kind` and `systemFiles`);
5. `ast.document` is checked as above, and its frozen intake gives
   exactly `unit.document`: the target and the checks before pruning
   (*The intake*), then the classification from `intakeInputs`, the
   pruning, and the checks of the definitions it removed
   (`FrozenIntake.prunedRefs`, whatever the pruned unit). When the pruned
   unit's document is `unit.document`, that is the whole check (check 4 has checked that unit); when it differs, the
   checks after pruning run on the pruned unit first, so an intake
   refusal is reported before the mismatch;
6. the unit tag's `root` and `path` are the primary file's (a
   normalized path without a NUL byte), its `namespace` is a package
   name (nonempty, without `@` or a NUL byte) with the manifest's
   digest, and `tag`
   is `Frozen.tagOf` of the three; `config.profile` is
   `C.Profile.ofStd` of the edition of the manifest's dialect
   (`Frozen.editionOf`: a C23 manifest has none, and is refused by the
   compile too), at trailing-array level 0 (`flexArrays`: the manifest
   has no level, so a record naming another is refused); `config.codegen.pie` and `config.codegen.pic` are
   levels as in check 6 above, `config.codegen.pic` is 0 (a frozen
   compile has no PIC setting, so its code model is the PIE level's),
   `visibility` is `"default"`, `debugLevel` and `dwarfVersion` are
   0 and `debugPrefixMap` is `[]` (a frozen compile has no debug
   setting, so no line rows); and compiling
   the unit as above, at `config.codegen.optLevel`, after the
   dynamic-allocation gate under `config.codegen.stackClashProtection`
   (a Boolean, as in check 6 above), prints assembly whose
   digest is `object.asmSha256`;
7. the object carries exactly one unit record note, a frozen one, whose
   tag, assembly hash, PIE level, optimisation level, stack-clash
   setting (`config.codegen.stackClashProtection`), namespace, root and
   path are the replay's; then the informational settings are present and of their
   types, as check 7 above requires.

## Checking an image of frozen units

`lean-cc --check-image=IMG --ast-record=REC... [--certificate=CERT]`
(`Driver/CheckImage.lean`, `Driver/ImageCert.lean`;
docs/design/IMAGE-CHECK.md section 6) checks a linked image whose
`lean-cc` units include frozen ones, from the image's own unit record
notes, read with the image's bytes once (one snapshot for the records,
the discards and the check).

**The records.** Each `--ast-record=` names a frozen unit's AST record
(a `c-source` record is refused: a source unit's note is replayed from
its source, `CUnit.compileRecorded`). Each is replayed as `lean-cc
--check-ast-record` replays it (*Checking a frozen record*), without the
object: `AstRecord.checkParsed` with no object skips check 3 and, in
check 7, instead of reading the object's note, gives the note the object
must carry, with the compiled object and the profile; the other checks,
1, 2 and 4 to 7, run as they are. So the frozen units need neither
their objects nor their sources, only the image and their records; a
source unit's note in the same image (without `--certificate=`) is
replayed from its source, which needs that unit's source and the other
inputs its note names, as for any image (docs/DRIVER.md, *Checking
separate links*). Each frozen note in the image is bound to the record whose
replay gives exactly that note (its tag, assembly hash, PIE level,
optimisation level, stack-clash setting, namespace, root and path); a frozen note that no record gives is
refused, naming the unit (a frozen unit is replayed from its AST record,
never from source, and is not taken as foreign code; a record of the
unit rebuilt since, with other assembly or another tag, or compiled at
another `-O` or another `-f[no-]stack-clash-protection`, gives another note). A record given twice, or one whose unit is not in the image, is
refused. The bound replays are the units the image check then compares
with the image, as a source note's replay is (`CUnit.unitOfObj`): the
discards, the one-tag-per-unit rule (two distinct notes of one tag are
refused: two frozen units of one package name, manifest and path have
one tag; two copies of one object's note are copies of one unit, which
the certificate's mode refuses at the inventory, its unit list holding
one tag twice, and which without `--certificate=` the copy and placement
checks then judge: a unit with an object of internal linkage, `static
int counter = 5;`, linked twice is refused by placement, its local anchor
repeated, while two copies of a declaration-only unit are permitted by the copy rule, and accepted beside a kept unit with code or data), the C units'
link (`C.Linked.WF`, `CLinkCheck`: `int g(int)` against `int
g(unsigned)` is refused when a unit uses or defines `g`; declarations of
a symbol no unit uses or defines are not compared, docs/C-SEMANTICS.md), and the comparison of the image's code and data
with the model. Without `--certificate=`, source notes beside frozen
ones keep their source replay.

**The certificate** (`--certificate=`; the format of
`ImageCert.parse`):

```
{"format":"vcc-image-certificate","version":2,
 "units":[{"program":TEXT,"profile":PROFILE}, ...]}
```

(version 2 since a profile names its trailing-array level,
`flexArrays`, which version 1's did not; a certificate of another
version is refused after its JSON is parsed and checked for repeated
members, before its units' programs and profiles are decoded), its members exactly
these, in this order, each unit's `program` a
program in the frontend's canonical encoding (a JSON string: the text of
`Ast.JsonCodec.encodeChecked`, decoding to a program that reads back as
itself, `Frozen.roundTrip`), for the target `x86_64-linux`, and
`profile` a profile in the record's spelling (`config.profile`) that
this `lean-cc` compiles under. It is what a consumer's reader extracts
from its C proof: the ordered post-intake programs and their profiles.
It carries no C-level target: the program names its target, which must
be `Target.x86_64_linux`'s, and the C target is the one the handoff
fixes, compared in full by the consumer's reader (IMAGE-CHECK.md
section 6, *The C target*). With a certificate, every `lean-cc` unit note
the image carries must be a frozen one (a source unit's note is refused,
without its source replay), each once (a frozen object linked twice is
refused: the unit list would hold one tag twice); an object without a
note, a lean-cc object whose note was removed among them, is foreign
code, as without a certificate (docs/DRIVER.md, *Foreign code*), and is
neither a unit nor compared with the certificate. The units the link kept, in
the image's note order (the image's, not the certificate's), must be the
certificate's units, in order (`ImageCert.check`): as many, each the
certificate's program, compared structurally (the derived `BEq` of
`Ast.Program`; the canonical texts' digests are a lookup key, whose
mismatch refuses and whose match decides nothing), under the
certificate's profile. A unit the link discarded whole is listed, as
without a certificate (once the inventory has passed: a repeated frozen
note is refused first, so nothing is listed then), and is not one of the compared units. The check
then runs the image check on exactly that list. `ImageCert.check` gives
the list as `LinkedFrom` takes it, each program with its record's tag
and code model (the PIE level's: `.nonPic` at 0, `.pie` at 1 and 2), its
optimisation level (the note's, which the replay compiled at), the
default visibility of a frozen compile (`hiddenDefault := false`), no
line rows and no prefix maps (`debugLines := false`, `debugPrefixMap
:= []`, a frozen compile having no debug setting) and its profile (`Compile.Opts`): the interface a consumer's handoff uses.
`--certificate=` and `--ast-record=` check an image's own units: with
`--unit`, `--c-unit`, `--loader-only` or `--emit-unit` they are refused.

**What is compared, and what is provenance.** The certificate's
programs and profiles are compared with the replays; the tags and code
models are the records', checked by the replay to be the accepted
configuration and bound to the image's notes, and the image's placement
checks the tags where a unit has code or data. The optimisation level
is the records' too: the replay compiles at it (a level-sensitive unit's
assembly can differ between levels, `p[i]`'s between `-O0` and `-O1`) and
the image's note binds it (so a record and note whose assemblies agree,
at `-O1` and `-O2` say, still differ in the level), so a
record naming another level than its unit's compile does not replay or
bind; the certificate itself supplies only the programs and profiles.
The section flags (Booleans) are provenance, only checked to be accepted
spellings: they change no compiled code (docs/DRIVER.md,
*Code-generation settings*). Matching
version, toolchain and pin strings do not establish that a record and
image come from the same effective build as the checker (a locally
modified or overridden build can keep all three): the replay and the
placement can still refuse such a build's units (other assembly, say),
but a modified build whose units replay the same can pass. The build's
correspondence with the consumer's definitions is the trusted premise
of *What a consumer trusts at `lvcc-compile`* below, not something this
check tests.

## What the theorems give for the unit

This section does not restate the theorems. Their text in Lean is the
specification: `VerifiedCCSpec/Correctness.lean`, whose comments
(*Reading the refinement statement*, *What the traces cover*, *What
linking asks of the foreign components*) explain each premise and the
excusals. The C semantics they are stated in, `C.openLTS` of
`VerifiedCCSpec/C/Step.lean`, is described in docs/C-SEMANTICS.md
(*The environment (open semantics)*, *Restrictions of the supported
domain*). What follows is how a record's unit enters them.

**The unit in the statements.** `Compile.compileObj o p` is
`(compileUnit o p).map X64.Obj.toObject`, and the driver's compile
returns `compileUnit`'s object unchanged (`Driver.CUnit.compileProgram_eq`,
checked by `scripts/check-axioms.sh`; docs/TRUST.md, *The compiler the
theorems are about*). The pair the statements quantify over is
`(({ unitTag := tag, profile := prof, codeModel := CUnit.codeModelOf pie pic,
hiddenDefault := hidden, optLevel := lvl, debugLines := dl,
debugPrefixMap := maps } : Opts), q)`, where `q` is
the AST that `unit.document` encodes, `tag` is `config.unitTag.tag`,
`prof` is the profile `config.profile` names (`C.Profile.ofStd` of its
`std` at the trailing-array level of its `flexArrays`, both read: the
level is not always 0 in a `c-source` record, and is 0 in a
`frozen-ast` one), `pie` is `config.codegen.pie`, `pic` is `config.codegen.pic`,
`hidden` is whether `config.codegen.visibility` is `"hidden"`, `lvl`
is the level `config.codegen.optLevel` names (the identity's), and `dl`
is whether `config.codegen.debugLevel` is above 0, and `maps` is
`config.codegen.debugPrefixMap`.

### The guarantees

Each is proved for `Compile.compileObj` in `Main/Theorems.lean` and is
stated in `VerifiedCCSpec/Correctness.lean`.

| Theorem | Statement | Plain reading |
|---|---|---|
| `compile_refines` | `RefinesStatement` (`RefinesAt`) | Every behaviour of the loaded image, read through the trusted relation between machine and C events (`abiRel`, `Abi.EvMatch`; `Sem.RefinesBy`, `Sem.Beh.ImprovesBy`), is a behaviour of the linked C units in `E`, or extends a prefix after which the source reaches undefined behaviour or `E` breaks its contract, or is a stack-exhaustion fault after a source prefix. |
| `compile_no_stuck` | `NoStuckStatement` | The same, with a source behaviour that is not stuck. |
| `compile_safe` | `SafeStatement` (`SafeAt`) | If no source execution from any matching start reaches undefined behaviour, undefined behaviour is no longer an excuse. Environment violations and stack faults still are. |

All three hold for every environment `E : C.EnvSpec`.
They are proved for any optimisation schedule whose passes meet the
pass contract. Totality (Theorem 1; its single-unit conjunct: every
accepted unit compiles under options satisfying `Opts.TagOk`) is proved for any schedule whose passes meet the contract and
x86-64's `Opt.X64Keeps` (docs/design/OPT.md, section 2.4).

### The assumptions a consumer must meet

For a unit compiled with a record, these are what the user must
establish. Each item names the premise it discharges or leaves to the
user.

1. **The invocation.** The unit was compiled as in *The invocation*
   above, or as a frozen unit (*Frozen units*). The profile is
   `C.Profile.ofStd` of the edition the invocation's `-std=` selects,
   at the trailing-array level of its last `-fstrict-flex-arrays`
   spelling (`config.profile`, which the check ties to the note's
   dialect and level), or, for a frozen unit, of the edition of its
   manifest's dialect, at level 0.
2. **The record check and the identity, both.** `lean-cc
   --check-ast-record=R O` passes, which ties the object `O` to the
   record's unit; and the consumer compares the post-intake unit and
   options its proof is about with the record's `identity`, which ties
   the record's unit to the proof. For an image of frozen units, `lean-cc
   --check-image=IMAGE --ast-record=R... --certificate=CERT` is the
   alternative, needing no object: it ties each kept frozen unit's note
   in the image to its record's replay, and that replay to the
   certificate's program and profile, which the consumer's handoff ties
   to the proof (*Checking an image of frozen units*). `--ast` is optional provenance: an
   elaborated AST can equal `ast.document` while the proof is about
   another unit (*Checking a record*).
3. **The link** (`LinkedFrom`). Every unit of the link compiles under
   `compileObj`; there is one base list per object, with one base per
   section, each aligned; every foreign component is marked foreign; and
   the objects and foreign components link into `L` by the link model
   (`LinkedFrom` in `Correctness.lean` is the full predicate). That the real linker's output is `L` is
   shown by `lean-cc --check-image` where it applies (for the checked
   units' code, data and placement; foreign code bytes are opaque to the
   model. With the image's records, no `--c-unit`, the check reads the
   file once and what it shows is about those bytes, so the consumer
   keeps that version of the file rather than reading it again; with
   `--c-unit`, `objdump` reads the file again, so the consumer keeps the
   file unchanged while the check runs), provided that the
   check's units (its `--c-unit` sources or the unit notes it replays)
   are the consumer's theorem inputs, in the same order: with `--c-unit`,
   the order of those arguments; with the image's records, the order of
   their first occurrence among the image's notes, identical records
   counted once, then the discarded units removed (with the image's
   records, no `--c-unit`, the units a `--gc-sections` link discarded
   whole are not among them: the check lists each by its record on
   standard output, and such a record certifies nothing, so the
   consumer's unit must not be listed; the line names the record's path,
   canonical path, tag, assembly hash and directory (a frozen unit's,
   its logical root and path, namespace, tag and assembly hash:
   docs/DRIVER.md, *Units the link discarded*), which help identify
   the discarded record (within a checked image the tag identifies it,
   two distinct records with one tag being refused), but do not identify
   the consumer's object: two compiles from one path and directory whose
   options change nothing in the assembly share them all, so in the
   object-record workflow the consumer compares its object's
   `.note.vcc.unit` descriptor with the image's records (which names the
   note; item 2 ties the proof to the saved AST record, not to the AST
   the image check's replay builds, so the consumer establishes that the
   replayed AST and options are its theorem inputs, or `LinkedFrom` for
   its original inputs directly), while in the certificate workflow,
   with no object, the check ties the kept replays to the certificate
   and the consumer's handoff ties the certificate to the proof (item 2),
   so what remains is the reconstructed link model, below; with `--c-unit`, every piece of
   each given unit must be placed in the image, and nothing is listed;
   docs/DRIVER.md, *Units the link discarded*), and the
   consumer instantiates `L`, the bases, the foreign component and
   `envRet` with the model the check reconstructs (`checkFile_nil`), or
   shows its own agree; with source records and explicit units the image
   check does not read the JSON AST records (a frozen unit's it reads,
   given with `--ast-record=`, and with `--certificate=` it establishes
   the kept replays' identity with the certificate's programs, which the
   handoff ties to the proof's: *Checking an image of frozen units*). It is a premise for a link outside that
   check, including a Lake link outside its checked configurations
   (*What they do not give*, below; docs/TRUST.md,
   *Linked programs*, *The linked-image check in the driver*).
4. **The source units link** (`(srcOf … units).WF`, `C.Linked.WF` in
   `VerifiedCCSpec/C/Program.lean`). The driver checks it only for the
   links whose image it checks. What the model asks of foreign
   definitions is in the fit predicates of `Open.LinkLoaded` (item 5);
   that their C types are compatible with the units' declarations (C17
   6.2.7p2) is the user's responsibility (`Correctness.lean`, *What
   linking asks of the foreign components*).
5. **The loader** (`Open.LinkLoaded`, with `Open.Boundary`, `objsFit`,
   `declsFit` and `volsFit` in `VerifiedCCSpec/Target/X64/Open.lean`).
   This is trusted (docs/TRUST.md, the loader assumption).
6. **Footprint coverage** (`∀ x, Open.footprint … x → E.imageArea x`).
   This is a premise about `E`; no file check establishes it.
7. **Intake** (`compile_no_stuck` only). For the record's unit this
   follows from its compile (`Main.intake_of_compileObj`,
   `Main/Total.lean`). Every other unit of the link needs it too.
8. **Source safety** (`compile_safe` only). No source execution from any
   matching start reaches undefined behaviour in the chosen `E`
   (`SafeAt`'s premise, `∀ c₀, ImageStart … c₀ → Safe …`). This is about
   all the units and every behaviour `E` allows, not something a file
   check establishes.

### What they do not give

These points are set out in `Correctness.lean` and
docs/C-SEMANTICS.md, *Restrictions of the supported domain*.

- **No per-call statement.** The theorems are about whole executions.
  Carrying a `C.CImplements` proof (#239) to the image is
  `CImplements.toImage` (#293, section 4), which is not yet available.
- **No claim about the C text.** The theorems are about the AST `q`.
  That `q` is what the C source means rests on the frontend's
  elaboration, which is trusted (docs/TRUST.md, *Trusted base*).
- **Lake links: the checked configurations only.** `lean-cc
  --check-image=FILE` checks an `lld` link with the layout flags of
  Lake's link (a PIE, `--gc-sections`) with eager binding added,
  `-z now` (lld's layout: `SecKind.rank`, `Elf.File.relroPadding`):
  of C alone, by the repository's Lean toolchain's (`lean-toolchain`)
  `clang` with `lld`, not Lake's full link line (tests/link-image.sh);
  and Lake's own link of a Lean executable whose `extern_lib` is
  lean-cc's (`moreLinkArgs := #["-Wl,-z,now"]`), tested under the Lean
  v4.37.0 toolchain the `lake` area pins (tests/run.sh, `lake`); over the units the link kept (a recorded unit
  it discards whole is listed by its record, and certifies nothing; one
  it discards in part is refused; docs/DRIVER.md, *Lean's Lake*, *Units
  the link discarded*). It refuses lazy binding, which Lake's
  default link uses. The Lean runtime's objects in `PT_GNU_RELRO`, which
  our units do not mention, pass. The check refuses an object of the
  model that our units mention when its extent meets the nonempty
  page-rounded range glibc protects (not the header's span: a trailing
  partial page keeps its existing protection), or, of modeled size 0 (unknown extent),
  when it starts below that range's end (`ImageCheck.dynamicProblemsWith`;
  docs/DRIVER.md, *Lean's Lake*; docs/TRUST.md, *The dynamic loader*).

### What a consumer trusts at `lvcc-compile`

The trusted base listed for every `lean-cc -c` object (docs/TRUST.md) is
trusted here too, including the record writer and its check, with one
scope. Its source-only parts, the frontend's elaboration of the C text,
the applicable preprocessor, and the private header cache on disk where
the elaboration uses it (a `lean-cc` compile does; a pinned elaboration,
`include_c` through `Pinned.host`, serves its bundled headers from
memory, and rests on the pinned elaboration and its header inputs
instead), are premises only of a source-to-AST claim, one that relates a unit's AST to C text,
whichever the producer. A replay of either producer reads the recorded
AST (and, for `c-source`, its system-file list), neither opening that
cache nor running a preprocessor, so for a claim about the object and
its recorded AST alone they are not premises (an absent or stale header
cache, or a deleted checkout, is not one); the driver's I/O, the host
assembler and the effective definitions below remain premises for
it. The record's check compares the object's digest with the record, and the
note's FNV-1a hash with the replayed assembly. It does not compare the
object's code with the assembly. That rests on the asm library's
printer and the host assembler, and `--check-image` compares the checked units' code
and data in the linked ELF file with the model where it applies (not
foreign code).

The consumer's proof and the `lean-cc` that checks the record must use
the same effective compiler and specification definitions
(`VerifiedCCSpec`, and the compiler the replay runs, `compileObj` and
what it calls, which lie outside it) and the same resolved
dependencies: the replay is evidence about the checker's compiler, so a
locally modified checker whose version, toolchain and pin strings still
match can pass and then says nothing about the proof's. For a
`frozen-ast` record the writer's compiler is not a premise of the replay
(a writer with an unrelated backend change can emit the same assembly
and object, and an independently built checker replays its record),
though the consumer's identity comparison and the host assembler
premise still apply; a `c-source` record's replay compares the
executable digest, so the same scenario is refused when the binaries
differ. The supported setup is one unmodified `lean-verified-c-compiler`
revision for all three. Checking the record
does not establish this: for `c-source` the executable digest compares
the checking binary with the record, not the consumer's definitions with
the producer's; for `frozen-ast` the digest is provenance, and the
check compares the version, the toolchain and the pins, so the same
effective definitions and resolved pins remain the consumer's premise
(docs/design/IMAGE-CHECK.md, section 6).
