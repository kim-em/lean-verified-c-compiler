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

The frozen-AST compile API of #293 (section 5, *The frozen-AST compile
API*) will emit the same record format, with `producer.input`
`"frozen-ast"`. Once it lands, verified_extern's `lvcc-compile` level is
to switch to it; this CLI path is not announced for removal (*Fields
that depend on the producer*).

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
  docs/DRIVER.md, *Dialect*); the profile's other fields have one value
  each. Which profile flags are accepted (some, such as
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
checks this). The preprocessing environment includes the environment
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
| `format`, `version` | `"vcc-ast-record"`, `3` (`2` before the visibility became a theorem input, #245; version 1's profile had no `std`). Until records are kept across lean-cc versions (greenfield development), the version is not a compatibility discriminator: two lean-cc builds that both write version 3 can require different members, and the check refuses any version but this lean-cc's. The numeric members (`version`, `object.size`, `ast.encodingVersion`, `source.pie`, `source.pic`, `config.codegen.pie`, `config.codegen.pic`) are compared by value: `3`, `3.0` and `30e-1` are the same `version`. This lean-cc's version 3 requires the PIC fields (`config.codegen.pic`, `source.pic`): a record without them is refused (this project keeps no compatibility path for its own earlier records). |
| `producer` | `tool` `"lean-cc"`; `version` (lean-cc's version string); `input` `"c-source"` (this path) or `"frozen-ast"` (#293); `executableSha256`, the digest of the `lean-cc` executable that wrote the record (the running file, through `/proc/self/exe`: on Linux the writer refuses before compiling where there is no `/proc`; lean-cc must be run directly (docs/DRIVER.md, the paragraph before *The threat model*); the shared lookup falls back to `IO.appPath`; hashed by the host's `sha256sum`). |
| `toolchain` | `pinned`, the contents of `lean-toolchain` without its trailing newline; `leanVersion` and `leanGithash`, those of the Lean runtime the executable was built with (`Lean.versionString`, `Lean.githash`). |
| `pins` | Every package of `lake-manifest.json` with its revision, in the manifest's order: `LeanCFrontend` (lean-c-frontend) among them. They are written out in `Driver/Pins.lean`, and `scripts/check-pins.sh` (run by `scripts/audit.sh`) checks that they match the manifest. |
| `ast` | `encoding` `"cfrontend/ast"` and `encodingVersion` `1`: the frontend's JSON encoding of `Ast.Program` (`LeanCFrontend.Ast.JsonCodec.encodeChecked`, `docs/AST.md` in lean-c-frontend). `sha256` is the digest of that encoding of the program the frontend elaborated, before the intake, and `document` that encoding itself, as a JSON string (the canonical JSON text, with its final newline; the digest is of that text's UTF-8 bytes). |
| `intakeInputs` | What the intake reads besides the AST. For `c-source`: `kind` `"system-files"`, with `systemFiles`, the sorted set of the presumed file names (which `#line` can change, C17 6.10.4p4) of the tokens with `sysFile = true` (`Syntax.parseTextFull`): tokens whose presumed file is a system header by its include context. This is not `sysHeader`, the token's own flag, which a system header's macro expanded in a user file also has, as does an ordinary quoted header with `#pragma GCC system_header`, whose presumed file stays out of the list; the list is of files, not of tokens, which the intake's `Slice.prune` takes. `"pinned-record"` (the interim classification of #293) and `"origins"` (per-definition origins, lean-c-frontend#200) are reserved for the frozen path. |
| `unit` | The post-intake unit, the one `compileUnit` compiled and the theorems are about (below): `sha256` of its encoding, and `document`, that encoding itself (a JSON string), so that a check can compare it exactly and replay its compilation. Here `unit = Slice.prune (· ∈ systemFiles) ast`. |
| `config` | `unitTag`: `{tag, namespace, root, path}`. `tag` is the `Opts.unitTag` of the compile; `path` is what it is derived from, for `-c` `source.canonical`: the resolved source path, or the path as given when it has none (`CUnit.canonical`, `CUnit.tagOf`); `namespace` and `root` are `null` for `c-source` (#293's frozen path uses the package name with the manifest's digest, and the logical root). `profile`: the unit's `C.Profile`, field by field, its edition `std` (`"c99"` or `"c17"`) among them. `codegen`: the effective settings `optLevel` (one of `"O0"`, `"O1"`, `"O2"`, `"O3"`, `"Os"`, `"Og"`; `-O` is `"O1"`), `pie` and `pic` (the PIE and PIC levels, which seed the GNU macros jointly: a PIE level above 0 defines all four of `__PIE__`, `__pie__`, `__PIC__` and `__pic__` as that level; else a PIC level above 0, from a last `-fpic` (1) or `-fPIC` (2), defines `__PIC__` and `__pic__` alone as it; with both 0 none is defined; a nonzero `pic` has `pie` 0; ordinary preprocessing, `-U__PIE__` say, can change the macros afterwards), `visibility` (`"default"` or `"hidden"`: lean-cc refuses to compile under `"internal"` or `"protected"`, and a record of either has no identity), and the Booleans `functionSections` and `dataSections`. `Opts` is the tag, the profile, the code model of `pie` and `pic` (`CUnit.codeModelOf`: `pie` at a PIE level above 0, else `pic` at a PIC level above 0, which adds a local alias for each external function the unit defines and points the unit's own direct calls at it, so that its assembly differs from `nonPic`'s when the unit defines an external function (a unit that defines no external function prints the same: one of declarations, internal functions or data definitions alone, say), else `nonPic`, which emits the same code as `pie`) and `hiddenDefault`, whether `visibility` is `"hidden"` (issue #245); the other settings select nothing in the backend (docs/DRIVER.md, *Code-generation settings*). Either level sets predefined macros (above), so a unit that tests them can elaborate to another AST: that change is in `ast` and `unit`, which the record holds. |
| `object` | `sha256` and `size` of the object file's bytes; `asmSha256`, the digest of the printed assembly it was assembled from, without the unit record note. |
| `source` | `c-source` only: the provenance fields of the object's unit record note (the note's tag is `config.unitTag.tag`; its FNV-1a 64-bit assembly hash is only in the note, distinct from `object.asmSha256`) (`noteFormat` `"vcc-unit-4"`, `path` as given, `canonical` (the source's real path, or the path as given when it has none, `CUnit.canonical`: `/dev/stdin` on a pipe, say), `cwd` (the directory a replay runs in, `/` when the invocation's directory is not needed: an absolute source path and no relative include inputs), `std`, `noWarnings`, `pie`, `pic`, `cppArgs`, `cpath`, `cIncludePath`; the note's visibility field, empty for default and `hidden` for hidden, is not repeated here: `config.codegen.visibility` gives the same setting as `"default"` or `"hidden"`; docs/DRIVER.md, *Checking separate links*). |

**The proof identity** (`AstRecord.identity`, for #293's image check):
the compact rendering of `{unit: <unit.document>, opts: {unitTag:
<config.unitTag.tag>, profile: <config.profile>, codeModel: <the code
model of config.codegen.pie and config.codegen.pic>, hiddenDefault:
<whether config.codegen.visibility is "hidden">}}`, the theorems' own
inputs for the unit: the post-intake unit and its `Compile.Opts`. The
record holds the PIE and PIC levels themselves (`config.codegen.pie`,
`config.codegen.pic`); the identity holds only the code model they
select (`CUnit.codeModelOf`), so the `-fpie` and `-fPIE` records of one
unit document, tag, profile and effective visibility have one identity,
as do its `-fpic` and `-fPIC` records (`"pic"`). The
profile is rendered in its canonical form whatever the order of the
record's members: today one profile per edition,
`{"aliasing":"unchecked","restrict":"ignored","fpContract":"off","loops":"preserved","overflow":"undefined","std":"c17"}`
and the same with `"std":"c99"`.
`unit.document` is compared as the string it is, so a caller compares
canonical documents only: those of records the check accepted (check 4
makes it canonical), or its own unit encoded by
`LeanCFrontend.Ast.JsonCodec.encodeChecked`. For example, a unit tagged `t`
at PIE and PIC levels 0 under C17, compiled with the default
visibility, whose document is `D` has the identity
`{"unit":"D","opts":{"unitTag":"t","profile":{"aliasing":"unchecked","restrict":"ignored","fpContract":"off","loops":"preserved","overflow":"undefined","std":"c17"},"codeModel":"nonPic","hiddenDefault":false}}`
(with `D` escaped as a JSON string), and the same unit compiled under
`-std=c99` has `"std":"c99"` in its place.
Provenance is left out: the pre-intake AST and `intakeInputs`, which the
check replays the pruning of (check 5), what the tag is derived from, the
PIE and PIC levels beyond their code model (PIC levels 1 and 2 contribute the same code model, `pic`), the other `codegen` settings, how the record was produced (`producer`,
`toolchain`, `pins`), and the object. Two records name the same theorem
input exactly when their identities are equal strings (`sameIdentity`).
The comparison is of the encodings, not of their digests. A link's
identity is the ordered list of its units' identities. The version names
the record's members as this lean-cc writes them (see `format`, `version`), not the identity's rendering: identities are
compared as one lean-cc computes them, not persisted across lean-cc
versions.

**Fields that depend on the producer.** `producer.input`, the `kind` of
`intakeInputs` and its other members, `config.unitTag`'s `namespace`
and `root`, and `source`. A frozen record carries `{manifestSha256,
main}` (the logical primary file) instead of `source`. The other members
mean the same in both producers.

## Checking a record

```sh
lean-cc --check-ast-record=UNIT.o.vcc.json UNIT.o [--ast=AST.json]
```

This mode is selected by the first argument, after response-file
expansion (as `--check-image` is). It
first reads the record, the object and, if given, the `--ast` file (and hashes the running executable); a file
that cannot be read is reported then, before any check. It exits 0 and
prints the unit's digest if every check passes; otherwise it exits 1,
naming the first check that failed (`AstRecord.checkWith`):

1. the record is of this format and version, and no object in it repeats
   a member name (JSON readers differ on which of two they take);
2. its producer is `tool` `"lean-cc"` with `input` `"c-source"` (this
   command checks no frozen-AST record), and its producer metadata is
   this `lean-cc`'s: the same `producer.version`, `executableSha256`,
   `toolchain` and `pins` (a comparison of values, not an authentication
   of who wrote the record);
3. the object's bytes, read once, have the record's `object.sha256` and
   `size`, and are an ELF64 little-endian x86-64 relocatable object
   (`EM_X86_64`, `ET_REL`, not an archive), whose unit record notes can
   be read (an unreadable note section is reported here; their number
   and contents are check 7's);
4. `unit.document` has the digest `unit.sha256`. It decodes, it is the
   canonical encoding of the AST it decodes to, that AST passes the
   frontend's `WellTyped` checker and the intake's decision
   (`Compile.sourceCheck`), and `intakeInputs` is of the kind `system-files`,
   with `systemFiles` a list of strings;
5. the pruning, replayed: `ast.encoding` and `ast.encodingVersion` are the
   frontend's (`cfrontend/ast`, 1), `ast.document` has the digest
   `ast.sha256`, is canonical, passes the frontend's `WellTyped` checker
   (as the driver checks the elaborated program before pruning it), and
   pruned by `intakeInputs.systemFiles` (`Slice.prune`) gives exactly
   `unit.document`. The driver's source-level refusals read the
   preprocessed text or its syntax tree, which the record does not hold,
   so they are not replayed: GNU case ranges, function declarations in a
   `for` initialiser (C17 6.8.5p3, which elaboration can erase), member
   alignment specifiers (`_Alignas`) and GNU `aligned` attributes on
   members, in the unit's own declarations and in system headers, except
   the exact allowlisted declaration of GCC's `max_align_t` in a system
   file (an `_Alignas` equal to the natural alignment leaves no trace in the
   AST, though C17 6.2.7p1 compares member alignment specifiers, the
   syntax of 6.7.5p1, across units; the GNU `aligned` attribute is not
   an ISO specifier, and the driver refuses it too, conservatively, as
   the same kind of declared alignment), with the guard on braces in
   attribute arguments, overflowing constant
   expressions, folded or discarded remainder operators (`sizeof (a % b)`), initialisers of static storage that
   could hide a folded pointer-to-`_Bool` conversion (through casts and
   aggregate initialisers too), designators in initialisers of automatic objects with a volatile
   part, and visibility attributes the elaborated unit cannot show
   (more than one explicit visibility in the unit, one other than
   default or hidden, one whose argument is not one string, and one
   outside the positions `Driver.VisAttr` admits: in a parenthesis,
   after a `*`, on a tag or a typedef, in a block, nested in another
   attribute, a C23 one not at a declaration's start, a GNU and a C23
   specifier adjacent, a specifier holding a pragma the parser keeps,
   and an explicit hidden in a unit with an assembler label; the full
   list is docs/COMPLETENESS.md's; the merged AST keeps only the last visibility of
   each symbol, and does not say where an attribute was written, so a
   record cannot show which spelling the source used: a parenthesised
   `int (__attribute__((visibility("hidden"))) x);` and a leading one
   give `x` the same stored visibility, and the AST keeps no trace of the
   attribute's position (only source columns differ))
   (`frontendSliceFull`, docs/DRIVER.md);
6. compiling the unit with `config.unitTag.tag`, `config.profile`, the
   code model of `config.codegen.pie` and `config.codegen.pic`, and the
   visibility of `config.codegen.visibility` (`CUnit.compileProgram`,
   the driver's compile function, given `CUnit.codeModelOf` of the two
   levels and `Opts.hiddenDefault`; each level must be an integer from
   0 through 2, and a nonzero PIC level needs PIE level 0, and the
   visibility must be `default` or `hidden`, else the record is refused
   here, before its assembly is compared)
   prints
   assembly whose digest is `object.asmSha256`;
7. the object's bytes (the same bytes as check 3) carry exactly one
   lean-cc unit record. Its tag is the record's, its assembly hash
   (`fnv1a64`) is that of the replayed assembly, and its provenance is
   the record's: the source path, `canonical` (also
   `config.unitTag.path`) and directory, `-std=`, `-w`, the PIE level
   (also `config.codegen.pie`), the PIC level (also
   `config.codegen.pic`; `source.pie` and `source.pic` are each compared
   with the note's), the visibility (also
   `config.codegen.visibility`), the preprocessor arguments and the
   include-path variables; and `config.profile`'s `std` is the edition
   that dialect selects (`editionOf`). The tag is the one lean-cc derives from the
   resolved path (`CUnit.tagOf`), and `config.unitTag.namespace` and
   `root` are null. The other `codegen` settings (`optLevel`, the
   section flags) are informational: they change no compiled code, and
   the note does not record them, so the check requires only that they
   are present, of their types, with `optLevel` among the spellings the
   format table lists (`visibility` is not informational: it is replayed
   and compared with the note, above);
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
  `optLevel`, its spellings (check 7); `visibility` is a theorem input,
  replayed by the compilation (check 6) and compared with the note
  (check 7). A consumer that wants the guarantee about its
  own AST must compare the theorems' inputs it uses with the record's
  `identity`: the post-intake unit (`unit.document`) and the options
  (`config.unitTag.tag`, `config.profile`, the code model of
  `config.codegen.pie` and `config.codegen.pic`, and whether
  `config.codegen.visibility` is `hidden`). Check 8 alone shows only
  that its elaborated AST equals the record's `ast.document`. The check
  recomputes the relations it can (the pruning, the compilation, the
  object); it does not authenticate that lean-cc elaborated that AST,
  and other elaborated ASTs could prune to the same unit. A consumer
  that prunes that AST itself with other system files and so gets
  another `unit.document`, or states its theorem with other options,
  proves something about another unit. It
  should not rely on the record's digests alone.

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
hiddenDefault := hidden } : Opts), q)`, where `q` is the AST that
`unit.document` encodes, `tag` is `config.unitTag.tag`, `prof` is the
profile `config.profile` names (`C.Profile.ofStd` of its `std`), `pie`
is `config.codegen.pie`, `pic` is `config.codegen.pic`, and `hidden` is
whether `config.codegen.visibility` is `"hidden"`.

### The guarantees

Each is proved for `Compile.compileObj` in `Main/Theorems.lean` and is
stated in `VerifiedCCSpec/Correctness.lean`.

| Theorem | Statement | Plain reading |
|---|---|---|
| `compile_refines` | `RefinesStatement` (`RefinesAt`) | Every behaviour of the loaded image is a behaviour of the linked C units in `E`, or extends a prefix after which the source reaches undefined behaviour or `E` breaks its contract, or is a stack-exhaustion fault after a source prefix (`Sem.Beh.Improves`). |
| `compile_no_stuck` | `NoStuckStatement` | The same, with a source behaviour that is not stuck. |
| `compile_safe` | `SafeStatement` (`SafeAt`) | If no source execution from any matching start reaches undefined behaviour, undefined behaviour is no longer an excuse. Environment violations and stack faults still are. |

All three hold for every environment `E : C.EnvSpec`.

### The assumptions a consumer must meet

For a unit compiled with a record, these are what the user must
establish. Each item names the premise it discharges or leaves to the
user.

1. **The invocation.** The unit was compiled as in *The invocation*
   above. The profile is `C.Profile.ofStd` of the edition the
   invocation's `-std=` selects (`config.profile`, which the check ties
   to the note's dialect).
2. **The record check and the identity, both.** `lean-cc
   --check-ast-record=R O` passes, which ties the object `O` to the
   record's unit; and the consumer compares the post-intake unit and
   options its proof is about with the record's `identity`, which ties
   the record's unit to the proof. `--ast` is optional provenance: an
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
   canonical path, tag, assembly hash and directory, which help identify
   the discarded record (within a checked image the tag identifies it,
   two distinct records with one tag being refused), but do not identify
   the consumer's object: two compiles from one path and directory whose
   options change nothing in the assembly share them all, so the consumer compares its object's
   `.note.vcc.unit` descriptor with the image's records (which names the
   note; item 2 ties the proof to the saved AST record, not to the AST
   the image check's replay builds, so the consumer establishes that the
   replayed AST and options are its theorem inputs, or `LinkedFrom` for
   its original inputs directly); with `--c-unit`, every piece of
   each given unit must be placed in the image, and nothing is listed;
   docs/DRIVER.md, *Units the link discarded*), and the
   consumer instantiates `L`, the bases, the foreign component and
   `envRet` with the model the check reconstructs (`checkFile_nil`), or
   shows its own agree; the image check does not read the JSON AST records. It is a premise for a link outside that
   check, including Lake's link of a Lean executable, which the check
   does not yet accept (docs/TRUST.md,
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
- **No Lake link guarantee yet.** `lean-cc --check-image=FILE` checks
  an `lld` link of C alone with the layout flags of Lake's link (the
  repository's Lean toolchain's `clang` with `lld`, a PIE,
  `--gc-sections`; not its full link line) with eager binding added,
  `-z now` (lld's layout: `SecKind.rank`, `Elf.File.relroPadding`;
  tests/link-image.sh), over the units the link kept (a recorded unit
  it discards whole is listed by its record, and certifies nothing; one
  it discards in part is refused; docs/DRIVER.md, *Lean's Lake*, *Units
  the link discarded*). It refuses lazy binding, which Lake's default link
  uses. It also refuses Lake's link of a Lean executable, even with
  `moreLinkArgs := #["-Wl,-z,now"]`: the Lean runtime has objects in
  `PT_GNU_RELRO`, and the check (`ImageCheck.dynamicProblemsWith`)
  refuses a nonempty, page-rounded `PT_GNU_RELRO` range (`ImageCheck.relroRanges`: from the page holding its start to the page holding its end, exclusive, as glibc protects) that meets the extent of an object of the model's symbol table, foreign ones included (an object of size 0 when its address is in the range, and one of size 0 that our units reference, whose extent is unknown, when it starts below the range's end; only an 8-byte `__dso_handle` of a PIE that the checked units do not reference is exempt) ("the candidate range [0x3fa000, 0x413000) a header describes
  (PT_GNU_RELRO) meets our pieces, code or an object"; #244).

### What a consumer trusts at `lvcc-compile`

The trusted base listed for every `lean-cc -c` object (docs/TRUST.md) is
trusted here too, including the record writer and its check. The
record's check compares the object's digest with the record, and the
note's FNV-1a hash with the replayed assembly. It does not compare the
object's code with the assembly. That rests on the asm library's
printer and the host assembler, and `--check-image` compares the checked units' code
and data in the linked ELF file with the model where it applies (not
foreign code).

The consumer's proof and the compiler must use the same definitions of
`VerifiedCCSpec`. Use one `lean-verified-c-compiler` revision for both
the proof and the `lean-cc` that wrote the record. Checking the record
does not establish this: the executable digest compares the checking
binary with the record, not the consumer's definitions with the
producer's.
