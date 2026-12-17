# `lvcc-compile`: compiling one C unit with an AST record

verified_extern's `lvcc-compile` level compiles a bound C unit with
`lean-cc` instead of clang (issue #290, item 1). This document gives that
level three things:

- the invocation, which writes the object and a sidecar *AST record*:
  the writer's account of the AST it compiled the object from;
- the record's format, and how to check it;
- exactly what the main theorems, `compile_refines` and
  `compile_no_stuck`, give for such a unit, in the C semantics that
  `C.CImplements` (#239) is to be stated in, with every hypothesis.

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
  empty `-o`, and
  together with `-###`, `-fsyntax-only`, a query, dependency output
  (`-M…`), the preprocessor-output options (`-H`, `-P`, `-C`, `-CC`,
  `-d…`), `-save-temps` or `--time-report` (`astRecordRefusal?`,
  `Driver/Main.lean`). `FILE` may not be a file the build writes (the
  object; `build`'s `deferredUnread` writes, checked against the build's
  writes, not its reads, so that an earlier record does not make the
  host's dependency scan a condition of the build). And both
  destinations, the object and `FILE`, must be absent or regular files,
  not symbolic links or devices (`-o /dev/null` is refused), and an
  existing `FILE` must already be an AST record as lean-cc writes one: it
  must begin with the bytes `{"format":"vcc-ast-record"` (a record
  re-serialized otherwise, which the check may accept, is not replaced)
  (`astRecordDestRefusal?`, checked before the compile and again before
  the record is written). And an existing `FILE` is not replaced if
  lean-c-frontend's preprocessor read it (`Intake.reads`: an `#include`
  or an `#embed` of an earlier record, say; checked before the record is
  written, after the object). So the record never replaces another file,
  nor an earlier record the compile read. `FILE`'s directory must be one no other user can
  change (`stableDir`: every directory on its real path owned by the
  user or root, and not writable by others unless sticky), as for a
  checked link's output; else the record is refused, after the object
  is written. The record is written to a new file in a private
  directory made in that directory, flushed, and renamed over `FILE`
  (`publishAstRecord`), so no other user can open or replace it before
  the rename, and a symbolic link put at `FILE` meanwhile is replaced, not
  followed. The record is a new file, as GNU ld's output is: its mode is
  that of a file created in that directory (the umask, or the directory's
  default access control list), not an existing `FILE`'s.
- Every other flag is as for any `lean-cc -c` (docs/DRIVER.md). The flags
  that would select another semantic profile are refused there: the unit
  is compiled under `C.Profile.base`, the one profile there is
  (docs/DRIVER.md, *The profile*). The supported preprocessing options
  (`-D`, `-U`, `-I`, `-include`, `-std=`, the PIE level) can change the
  unit, and so the theorems' input: `-DWORD_MUL=7` and `-DWORD_MUL=8`
  give different units, each in its own record.

The record is written only if the compile succeeds, and the exit status
is non-zero if either the object or the record cannot be made. If the
compile fails, an existing `FILE` (and the object, if the compile failed
before writing it) is left as it was, so a failed rebuild can leave an
old object and record that still match each other. The check (below)
refuses a record whose object is not the one it names, a mismatched or
stale pair after a successful rebuild that changed the object. It does
not read the source, so whether the record is that of the current source
is the consumer's question: compare its AST with the record (check 8)
and its theorem inputs with the record's `identity`.

**Determinism.** The same invocation, in the same directory, on the same
files, with the same `lean-cc` and the same preprocessing environment,
writes byte-identical objects and records (`tests/driver/ast-record.sh`
checks this). The preprocessing environment includes the environment
variables the preprocessor reads (`CPATH`, `C_INCLUDE_PATH`), the time
of translation where the unit uses `__DATE__` or `__TIME__` (C17
6.10.8.1), which `SOURCE_DATE_EPOCH` can fix, and the modification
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
| `format`, `version` | `"vcc-ast-record"`, `1`. A change of meaning bumps the version, and the check refuses any other version. The numeric members (`version`, `object.size`, `ast.encodingVersion`, `source.pie`, `config.codegen.pie`) are compared by value: `1`, `1.0` and `10e-1` are the same. |
| `producer` | `tool` `"lean-cc"`; `version` (lean-cc's version string); `input` `"c-source"` (this path) or `"frozen-ast"` (#293); `executableSha256`, the digest of the `lean-cc` executable that wrote the record (the running file, `/proc/PID/exe`, or `IO.appPath` where there is no `/proc`; hashed by the host's `sha256sum`). |
| `toolchain` | `pinned`, the contents of `lean-toolchain`; `leanVersion` and `leanGithash`, those of the Lean runtime the executable was built with (`Lean.versionString`, `Lean.githash`). |
| `pins` | Every package of `lake-manifest.json` with its revision, in the manifest's order: `CFrontend` (lean-c-frontend) among them. They are written out in `Driver/Pins.lean`, and `scripts/check-pins.sh` (run by `scripts/audit.sh`) checks that they match the manifest. |
| `ast` | `encoding` `"cfrontend/ast"` and `encodingVersion` `1`: the frontend's JSON encoding of `Ast.Program` (`CFrontend.Ast.JsonCodec.encodeChecked`, `docs/AST.md` in lean-c-frontend). `sha256` is the digest of that encoding of the program the frontend elaborated, before the intake, and `document` that encoding itself. |
| `intakeInputs` | What the intake reads besides the AST. For `c-source`: `kind` `"system-files"`, with `systemFiles`, the sorted list of files the preprocessor flagged as system headers, which the intake's `Slice.prune` takes. `"pinned-record"` (the interim classification of #293) and `"origins"` (per-definition origins, lean-c-frontend#200) are reserved for the frozen path. |
| `unit` | The post-intake unit, the one `compileUnit` compiled and the theorems are about (below): `sha256` of its encoding, and `document`, that encoding itself (a JSON string), so that a check can compare it exactly and replay its compilation. Here `unit = Slice.prune (· ∈ systemFiles) ast`. |
| `config` | `unitTag`: `{tag, namespace, root, path}`. `tag` is the `Opts.unitTag` of the compile; `path` is what it is derived from, for `-c` the resolved source path (`CUnit.tagOf`); `namespace` and `root` are `null` for `c-source` (#293's frozen path uses the package name with the manifest's digest, and the logical root). `profile`: the unit's `C.Profile`, field by field. `codegen`: the effective settings `optLevel`, `pie` (the PIE level of the predefined macros), `visibility`, `functionSections`, `dataSections`. Today `Opts` is the tag and the profile, and these settings select no other code model in the backend (docs/DRIVER.md, *Code-generation settings*). The PIE level also sets the predefined macros `__PIE__`, `__pie__`, `__PIC__` and `__pic__`, so a unit that tests them can elaborate to another AST: that change is in `ast` and `unit`, which the record holds. |
| `object` | `sha256` and `size` of the object file's bytes; `asmSha256`, the digest of the printed assembly it was assembled from, without the unit record note. |
| `source` | `c-source` only: the provenance fields of the object's unit record note (the note's tag is `config.unitTag.tag`, and its assembly hash is only in the note) (`noteFormat` `"vcc-unit-3"`, `path` as given, `canonical`, `cwd` (the directory a replay runs in, `/` when the invocation's directory is not needed: an absolute source path and no relative include inputs), `std`, `noWarnings`, `pie`, `cppArgs`, `cpath`, `cIncludePath`; docs/DRIVER.md, *Checking separate links*). |

**The proof identity** (`AstRecord.identity`, for #293's image check):
the compact rendering of `{unit: <unit.document>, opts: {unitTag:
<config.unitTag.tag>, profile: <config.profile>}}`, the theorems' own
inputs for the unit: the post-intake unit and its `Compile.Opts`. The
profile is rendered in its canonical form whatever the order of the
record's members: today the one profile,
`{"aliasing":"unchecked","restrict":"ignored","fpContract":"off","loops":"preserved","overflow":"undefined"}`.
`unit.document` is compared as the string it is, so a caller compares
canonical documents only: those of records the check accepted (check 4
makes it canonical), or its own unit encoded by
`CFrontend.Ast.JsonCodec.encodeChecked`. For example, a unit tagged `t`
whose document is `D` has the identity
`{"unit":"D","opts":{"unitTag":"t","profile":{"aliasing":"unchecked","restrict":"ignored","fpContract":"off","loops":"preserved","overflow":"undefined"}}}`
(with `D` escaped as a JSON string).
Provenance is left out: the pre-intake AST and `intakeInputs`, which the
check replays the pruning of (check 5), what the tag is derived from, the other
`codegen` settings, how the record was produced (`producer`,
`toolchain`, `pins`), and the object. Two records name the same theorem
input exactly when their identities are equal strings (`sameIdentity`).
The comparison is of the encodings, not of their digests. A link's
identity is the ordered list of its units' identities.

**Fields that depend on the producer.** `producer.input`, the `kind` of
`intakeInputs` and its other members, `config.unitTag`'s `namespace`
and `root`, and `source`. A frozen record carries `{manifestSha256,
main}` (the logical primary file) instead of `source`. The other members
mean the same in both producers.

## Checking a record

```sh
lean-cc --check-ast-record=UNIT.o.vcc.json UNIT.o [--ast=AST.json]
```

This mode is selected by the first argument (as `--check-image` is). It
first reads the three files (and hashes the running executable); a file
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
   (`Compile.sourceCheck`), and `intakeInputs` is of the kind `system-files`;
5. the pruning, replayed: `ast.encoding` and `ast.encodingVersion` are the
   frontend's (`cfrontend/ast`, 1), `ast.document` has the digest
   `ast.sha256`, is canonical, passes the frontend's `WellTyped` checker
   (as the driver checks the elaborated program before pruning it), and
   pruned by `intakeInputs.systemFiles` (`Slice.prune`) gives exactly
   `unit.document`. The driver's source-level refusals read the
   preprocessed text or its syntax tree, which the record does not hold,
   so they are not replayed: GNU case ranges, function declarations in a
   `for` initialiser (C17 6.8.5p3, which elaboration can erase), member
   alignment specifiers in the unit's own declarations and in system
   headers but GCC's `max_align_t` (an `_Alignas` equal to the natural
   alignment leaves no trace in the AST, though C17 6.2.7p1 compares
   member specifiers across units), with the guard on braces in
   attribute arguments, overflowing constant
   expressions, folded remainders, `_Bool` initialisers that could
   convert a pointer, and designators of volatile automatic objects
   (`frontendSliceFull`, docs/DRIVER.md);
6. compiling the unit with `config.unitTag.tag` and `config.profile`
   (`CUnit.compileProgram`, the driver's compile function) prints
   assembly whose digest is `object.asmSha256`;
7. the object's bytes (the same bytes as check 3) carry exactly one
   lean-cc unit record. Its tag is the record's, its assembly hash
   (`fnv1a64`) is that of the replayed assembly, and its provenance is
   the record's: the source path, resolved path (also
   `config.unitTag.path`) and directory, `-std=`, `-w`, the PIE level
   (also `config.codegen.pie`), the preprocessor arguments and the
   include-path variables. The tag is the one lean-cc derives from the
   resolved path (`CUnit.tagOf`), and `config.unitTag.namespace` and
   `root` are null. The other `codegen` settings (`optLevel`,
   `visibility`, the section flags) are informational: they change no
   compiled code, and the note does not record them, so the check
   requires only that they are present, of their types;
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
  check (`--check-image`, docs/DRIVER.md) compares the linked bytes with
  the compiled model directly.
- The record is not trusted for soundness: the check recomputes what
  the object and the record's ASTs determine (the pruning by the
  recorded system files, the compilation, the object's digest and
  note). It takes the system-file list itself from the record, without
  recovering the preprocessor's classification, and it accepts the
  informational code-generation settings by their types only. A consumer that wants the guarantee about its
  own AST must compare the theorems' inputs it uses with the record's
  `identity`: the post-intake unit (`unit.document`) and the options
  (`config.unitTag.tag`, `config.profile`). Check 8 alone shows only
  that its elaborated AST equals the record's `ast.document`. The check
  recomputes the relations it can (the pruning, the compilation, the
  object); it does not authenticate that lean-cc elaborated that AST,
  and other elaborated ASTs could prune to the same unit. A consumer
  that prunes that AST itself (with other system files), or states its
  theorem with other options, proves something about another unit. It
  should not rely on the record's digests alone.

## What the theorems give for the unit

The theorems are in `VerifiedCCSpec/Correctness.lean` and are proved in
`Main/Theorems.lean` for the compiler `Compile.compileObj`:

```lean
theorem compile_refines : RefinesStatement Compile.compileObj
theorem compile_no_stuck : NoStuckStatement Compile.compileObj
```

`Compile.compileObj o p` is `(compileUnit o p).map X64.Obj.toObject`, and
the driver's compile function returns `compileUnit`'s object unchanged
(`Driver.CUnit.compileProgram_eq`, checked by `scripts/check-axioms.sh`;
docs/TRUST.md, *The compiler the theorems are about*). So for the unit
of a record, the pair the statements quantify over is

```lean
(⟨tag, C.Profile.base⟩ : Opts, q)  -- q: the AST that `unit.document` encodes; tag: `config.unitTag.tag`
```

and `compileObj ⟨tag, C.Profile.base⟩ q = .ok obj` holds for the object
model `obj` the driver printed and assembled.

### The statements, quoted

```lean
def RefinesAt (T : Target) (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf T units).WF → Open.LinkLoaded L st (ifaceOf T units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    ∃ c₀, ImageStart T units L s₀ c₀ ∧
      Refines (Open.lts (Open.image L st (ifaceOf T units))) (Open.init s₀) (C.openLTS (srcOf T units) E) c₀

def RefinesStatement (compile : Compiler) : Prop := RefinesAt Target.x86_64_linux compile

def NoStuckStatement (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf Target.x86_64_linux units).WF →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux units) x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, ImageStart Target.x86_64_linux units L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr
```

Their conclusions use `Sem.Refines` and `Sem.Beh.Improves`
(`VerifiedCCSpec/Sem/Behaviour.lean`):

```lean
def Beh.Improves (bt bs : Beh ε) : Prop :=
  bt = bs ∨ (∃ tr, (bs = .ub tr ∨ bs = .envBad tr) ∧ bt.HasPrefix tr) ∨
  -- A target fault is permitted after a trace the source can also produce.
  (∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

def Refines (T : LTS τ ε) (t : τ) (S : LTS σ ε) (s : σ) : Prop :=
  ∀ bt, Behaves T t bt → ∃ bs, Behaves S s bs ∧ bt.Improves bs
```

### The C semantics they are stated in

The source side of both statements is `C.openLTS (srcOf T units) E` from
`c₀` (`VerifiedCCSpec/C/Step.lean`): the open small-step semantics
`C.Step` of the linked C units `srcOf T units`, in the environment
`E : C.EnvSpec`. Its states are a `C.State` and the trace so far, which
the contracts see. Undefined behaviour is the state `.wrong`, reported
as `Beh.ub`. A contract violation by the environment is the state
`.envWrong`, reported as `Beh.envBad`. A process end is `.halted`, and a
modelled trap is `.trapped`.

```lean
def srcOf (T : Target) (units : List (Opts × Ast.Program)) : C.Linked :=
  { target := T, units := units.map (·.2),
    profile := fun u => (units[u]?.map (·.1.profile)).getD C.Profile.base }
```

`C.CImplements units E sym spec` (#239, milestone 14's first exit; not
yet in this repository) is planned in the same `VerifiedCCSpec`, about
the same `C.Step`/`C.openLTS` of the same `C.Linked` and the same
`C.EnvSpec` (#293, section 3). A proof about the unit `q` above, in that
semantics, is about the source side of these statements, provided that
it is about the post-intake `q` (`unit.document`), at the profile
`C.Profile.base`, linked with the same other units.

### The hypotheses, one by one

For a link `L` whose `units` include the record's pair:

1. **The link of the compiled units**: `LinkedFrom compileObj units bases
   foreign envRet L`. All of its conjuncts: every unit compiles (for
   this unit, by the compile the record names), giving the objects
   `objs`; there is one base list per object (`bases.length =
   objs.length`), with one base per section of the object, each a
   multiple of that section's alignment (`ObjSection.align`); every
   component of `foreign` is marked foreign (`c.foreign = true`); and the
   objects, placed at `bases`, then the foreign components, link into
   `L` by the link model (`Link.link … envRet = .ok L`). That the real linker's output is this `L` is not
   proved. The linked-image check (`lean-cc --check-image`, or the
   driver's own check of the links it makes) compares the image with
   the model, and the Lake link used by verified_extern is outside it
   until #293's AST-only image check (docs/TRUST.md, *Linked programs*,
   *The linked-image check in the driver*).
2. **The source units link**: `(srcOf Target.x86_64_linux units).WF`
   (`C.Linked.WF`, `VerifiedCCSpec/C/Program.lean`). Among its fields:
   each unit's target name is the link's (`target`, a comparison of
   names), and, for the symbols the units define or use
   (`Linked.syms`), a symbol has at most one definition, is an object or
   a function, not both, and has declarations of compatible types
   across units (the model's compatibility, `Linked.CompatTy`). It is
   the model's well-formedness check, not a complete C17 link check:
   declarations of a symbol no unit defines or uses are not compared
   (`extern int x;` and `extern long x;` in two units, `x` unused, pass,
   though C17 6.2.2p2 and 6.2.7p2 ask compatible types), and alignments
   are compared by divisibility (`alignDef`), not the equivalent
   specifiers C17 6.7.5p8 asks (docs/TRUST.md, *Known weakness of the
   statements*). Divisibility is stricter than C17 in one case a
   consumer can meet with valid records: `_Alignas(4) int g[6] = {0};` in
   one unit and `extern int g[6];` in another. C17 allows the plain
   declaration, but the model gives it the ABI alignment of 16, the
   definition is less aligned, and `WF` fails, so the premise cannot be
   established though each unit passes its intake (docs/C-SEMANTICS.md,
   restrictions that make programs unlinkable; `def_align_unlinkable`). That a unit's sizes and layouts really are x86-64 Linux's is
   not a field: for this unit the frontend elaborated it for that target;
   for the consumer's other units it is the consumer's to establish.
   The driver checks it (`CLinkCheck.wfCheck`) only of the links whose
   image it checks; for every other link (a partial link `-r`, a link
   outside the check's scope, a Lake link) it is the consumer's premise.
   `WF` is about the modelled C units only. Of a definition supplied by
   `foreign` (a GCC object, the Lean runtime), the link model asks the
   name, the binding, a function's arity and an object's section, not
   its C type: that it has a type compatible with the units'
   declarations (C17 6.2.7p2) is the consumer's responsibility, and
   matching names and ABI slots does not establish it
   (`VerifiedCCSpec/Correctness.lean`, on `LinkedFrom`).
3. **The loader**: `Open.LinkLoaded L st (ifaceOf … units) s₀`. The
   initial machine state `s₀` is `L`'s image loaded, with the boundary's
   addresses and a guard of at least a page below the stack `st`
   (`Link.LinkLoaded`), and `Open.Boundary`: every foreign function of
   the interface (`ifaceOf … .ext`: those the units use, with a
   signature the boundary covers; an unused `extern int unused(void);`
   needs no definition, C17 6.9p5) has an address, at a stub with no
   instruction of ours, in the foreign code, and no two of them share an
   address (`extInj`);
   every signature, foreign and of the entries, fits the argument
   registers (`fitsRegs`); every entry's label is fetchable
   (`entryFetch`); the foreign code lies in the code range. And the
   foreign definitions fit the units' declarations: objects at least as
   large (`objsFit`); placed as declared (`declsFit`): each declared
   foreign object an object symbol at an address that is a multiple of
   its alignment, inside one foreign non-text piece, disjoint from the
   other declared foreign objects, an object declared without a size at
   an address aligned as declared, and each foreign function in foreign
   code; and the volatile extents covered by their symbols (`volsFit`: an
   incomplete foreign array whose symbol covers only part of an element
   does not). These are ABI and image requirements of the model; C17
   6.2.7p2 and 6.7.5p8 make a mismatched program undefined, which is why
   refusing it is sound. This is trusted
   (the loader assumption, docs/TRUST.md, section 3).
4. **Footprint coverage**: `∀ x, Open.footprint L st (ifaceOf … units) x →
   E.imageArea x`. `Open.footprint` (`VerifiedCCSpec/Target/X64/Open.lean`)
   is `[st.stackLo - 16, st.top)` (the stack and the 16 bytes below
   it), the `.text` hull, the units' pieces and the symbol table's
   objects. The premise puts them in `E.imageArea`; it does not stop the
   environment from allocating there. The source semantics classifies
   such an allocation (`EnvOp.alloc` meeting `E.imageArea`, a foreign
   callback announcing one of its stack objects, say) as the
   environment's violation (`Mem.EnvBadOps.allocBad`, `Beh.envBad`),
   and the theorems excuse what follows it (*The excusals*). A file
   check cannot establish the premise for an arbitrary `E`, so it stays a
   premise about `E`.
5. **Intake** (`compile_no_stuck` only): `∀ u ∈ units, Intake u.2`, where

   ```lean
   def Intake (p : Ast.Program) : Prop :=
     Frontend.Slice.InSlice p ∧ Frontend.Typed p ∧ Proof.Progress.Scoped p
   ```

   For the record's unit this follows from its compile:
   `Main.intake_of_compileObj` (`Main/Total.lean`) proves
   `compileObj o p = .ok obj → Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p`,
   because `compileObj` lowers first and the lowering refuses what
   `sourceCheck` does not accept. A consumer that holds `q` as a Lean
   term can also discharge it through `Main.sourceCheck_ok_iff`, or from
   the frontend's `WellTyped` with `InSlice` (`Proof.WellTyped.typed_of`,
   `Proof.WellTyped.scoped_of_wt`). Every other unit of `units` needs it
   too.

`E` is universally quantified. The statements hold for every environment
`E : C.EnvSpec`: its external-call contracts (`E.contract`), its
assembly contracts (`E.asm`), its top-level caller's contract
(`E.topLevel`) and its `imageArea`.

### What they conclude

There is a source start `c₀` with `ImageStart Target.x86_64_linux units
L s₀ c₀`: an initial state of `C.openInit` (the linked units, the empty
trace, the environment in control with a startup memory `C.InitMem`, or
`.wrong` if a static initialiser is undefined, `C.StartupOK`) whose
startup memory matches the loaded image (`ImageMem`). The match has two
limits, with consequences for both theorems and `compile_safe`
(`VerifiedCCSpec/Correctness.lean`, on `ImageMem`; docs/C-SEMANTICS.md,
*Restrictions of the supported domain*, item 7). A foreign object's
startup bytes are integers there, and the foreign component's private
static storage has no block: a foreign `static int x; int *p = &x;`
dereferenced in our units is defined C (C17 6.2.4p3, 6.6p9, 6.5.3.2p4)
but undefined in the source the theorems compare with, so the guarantee
ends there. And only revealed blocks are placed at the image's
addresses: the placement of an unrevealed internal static can differ
from the linked image, so a comparison such as `&a + 1 == &b` (C17
6.5.9p6) can go another way in the source than in the image. From `c₀`:

- **`compile_refines`**: every behaviour `bt` of the machine
  (`Open.lts` of the loaded image, from `Open.init s₀`) is permitted by a
  behaviour `bs` of `C.openLTS (srcOf … units) E` from `c₀`
  (`bt.Improves bs`). Either `bt = bs`, or `bs` reaches undefined
  behaviour (`Beh.ub tr`) or an environment contract violation
  (`Beh.envBad tr`) after a prefix `tr` of `bt`'s trace, and any `bt`
  extending `tr` is then allowed, or `bt` is a stack-exhaustion fault
  (`Beh.fault tr`) after a trace `tr` that `bs` also produces.
- **`compile_no_stuck`**, with hypothesis 5: the same, with a `bs` that
  is not stuck (`∀ tr, bs ≠ .stuck tr`). A stuck machine is then
  possible only after a prefix at which the source reaches undefined
  behaviour or the environment breaks its contract.

**The excusals, explicitly.** Neither theorem says anything about the
machine after a trace prefix at which some source execution reaches
`Beh.ub` or `Beh.envBad`, that is, the semantics' `.wrong` or
`.envWrong`. `Beh.envBad` is the environment's violation, by event
(`EnvViolation` and `AsmViolation`, `VerifiedCCSpec/C/Step.lean`). In
each, a guard on the event comes first: a return (`extRet`) or a call in
(`callIn`) whose values have the ABI shapes of the pending result or the
callee's parameters (`RetShape`, `CallInShape`), a `callInUncovered`
whose target is a definition outside the ABI relation's domain, an
`asmRet` with no `unread` output. An event that fails its guard is no
violation, whatever its operations: `extRet none` for a pending `int`
call is impossible, even with a double free among its operations. Then
the operations: operations it may not make
(`Mem.EnvBadOps`: a read or write outside live shared memory, a write
to a read-only object, an allocation of zero bytes (a restriction of the
model: C17 7.22.3p1 makes a zero-size request implementation-defined),
one that meets `E.imageArea` or has no valid address, a free of what is
not a live object it allocated, a second free included; a thread start
and the end of the main thread are too, but see *Nothing outside the
traces*) are a violation
whatever the response; then, with permitted operations, the response:
- a return (`extRet`): no pending call, a contract that forbids it
  (`Contract.allowed`), or a value of the result's ABI shape that is no
  value of its type (a `_Bool` of 2);
- a call in (`callIn`): a contract that forbids it (`E.topLevel`, or the
  pending call's), no function it may call there, or arguments of the
  parameters' ABI shapes that are no values of their types (a `_Bool`
  of 2, an argument it did not pass, `AbiVal.unread`). A call in to a
  definition outside the ABI relation's domain is its own event,
  `callInUncovered`, a violation once its operations are permitted;
- `exit`, `abort` or an `envStep` its contract forbids (an `envStep`
  with no pending call too);
- an assembly block's end (`asmRet`) or step (`asmStep`): its operations
  are checked against the block's permissions (`Mem.AsmOps`,
  `Mem.AsmBadOps`, GNU extended-asm rules beyond C17): a read or write
  outside its operands' memory without a `"memory"` clobber, or an
  allocation or free without one, is a violation even where the
  environment's own rules would permit it. Then a response its contract
  forbids, an end that continues at a label, or outputs that are no
  values of the outputs' types (the wrong number or width, a `_Bool`
  other than 0 or 1). A callback, `exit` or `abort` while a block is
  pending is checked as the environment's, with the block's contract and
  permissions (`ContractOK`, `asmRespOK`). An `asmRet` or `asmStep` with
  no block pending (at a top-level wait) is a violation once its
  operations are the environment's permitted ones. A trap its contract
  forbids has no step at all (`asmTrap` needs the contract's `trap`),
  so it gives no `envBad` prefix.

So a response that fails its guard is no violation but impossible, and
so is one in which a read disagrees with memory before any violation: such a read never establishes `envBad`, whatever the
response's contract says. Each excusing prefix is that of an execution
from the same matching start `c₀`. A stack-exhaustion `fault` is allowed after any
source trace prefix. If some source execution reaches undefined
behaviour with the empty trace (at startup, say), the guarantee is
vacuous for that environment (PLAN.md).

### What they do not give

- **No per-call statement.** Both theorems are about whole executions of
  the loaded image from `ImageStart`. They do not say that a call into
  `sym`, made at some point in an execution, behaves as the source call
  does, separately from the rest of the execution. And a
  `C.CImplements` proof about `sym` is not by itself a premise of
  either theorem. Carrying a call-level proof to the image is
  `CImplements.toImage` (#293, section 4), which is not yet available.
  Its premises keep three things apart: that `E`'s contract permits a
  call (`Contract.allowed`, `E.topLevel`), that the call meets the
  entry precondition the `CImplements` proof assumes, and that the
  source admits it: a permitted call whose arguments decode can still
  fail to bind its parameters (`callInUB`, `.wrong`). It needs startup
  safety, and admission of every permitted call attempt in every
  reachable source waiting state (nested ones too), with a
  contract-valid prefix.
- **No absence of undefined behaviour.** `compile_safe` (the safe-program
  corollary, `SafeStatement`, `SafeAt`) takes as a premise that no
  source execution from any matching start reaches undefined behaviour:
  `∀ c₀, ImageStart … c₀ → Safe (C.openLTS … E) c₀`. That premise is
  about all of `units` and every behaviour of `E`, not about one
  function. Its conclusion removes undefined behaviour as an excuse, not
  the others: every machine behaviour `bt` is a source behaviour `bs`,
  or extends a prefix after which `bs` is `Beh.envBad`, or is a
  stack-exhaustion fault after a source prefix (`bt = bs ∨ (∃ tr, bs =
  .envBad tr ∧ bt.HasPrefix tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix
  tr`). So a source-safe unit can still have a stuck machine behaviour
  after a forbidden environment response.
- **No claim about the C text.** The theorems are about the AST `q`.
  That `q` is what the C source means is the frontend's elaboration,
  which is trusted (docs/TRUST.md, *Trusted base*). The record ties the
  object to `q`; it does not tie `q` to the consumer's theorem inputs
  unless the consumer compares them with the record's `identity` (check
  8 alone compares the elaborated AST, not the
  post-intake unit or the options).
- **Nothing outside the traces.** A thread start (`thrd_create`,
  `pthread_create`) and the end of the main thread before the process
  (`thrd_exit` on the sole thread, which still runs the termination
  handlers, C17 7.26.5.5p5) are violations in the source, but the
  machine (`Open.Ops`) has no event for them, so no machine trace has
  the prefix that would excuse what follows: a real execution leaves
  the guarantee at either (docs/C-SEMANTICS.md, *Restrictions of the
  supported domain*, item 16). Top-level environment activity with no
  later `callIn`, `exit` or `abort`, a foreign function handing out the
  address of an undeclared foreign global, execution past the first
  access below the initial stack mapping, and allocation in an unmapped
  gap of the read-only hull are not covered
  (`VerifiedCCSpec/Correctness.lean`, *What the traces cover*;
  docs/C-SEMANTICS.md, *Restrictions of the supported domain*). Two
  ordinary foreign interactions end the guarantee too (ibid., items 6
  and 8): a foreign function handing a callback the address of its own
  live automatic object (C17 6.2.4p6), whose announcement meets the
  stack in `E.imageArea` and is a violation; and a foreign function
  returning a pointer into read-only storage that has no block in the
  source, a private string literal say (C17 6.4.5p6–7), which no
  announcement can describe (an announced block is writable). Where the
  contract allows the return unannounced, the pointer is in the trace as
  an integer with no provenance: comparing it with a null pointer is
  defined in the source too (C17 6.3.2.3p3, 6.5.9p5–6), and the
  guarantee ends at a dereference (or any operation that needs its
  provenance). Read-only foreign storage that the units declare and use
  (`extern const char name[4];`, with a use a linked unit keeps, so that
  `name` is in `Linked.syms`) has a block from startup and needs no
  announcement; a declaration with no use kept gives it no block.
- **No position-independent shared-object or Lake PIE link guarantee.**
  Lake's links are PIE (#266, milestone 6), and the Lean runtime brings
  a `PT_TLS` segment that the image check's reader does not yet accept
  (#290, item 2). The theorems apply to such an image only once its
  link is shown to be `L` and its loading `Open.LinkLoaded`.

### What a consumer trusts at `lvcc-compile`

With the record checked and the consumer's AST compared with it
(`identity`, with check 8 comparing its elaborated AST), the object is the compiled model of the AST
the consumer's proof is about, except for what the trusted base lists
for every `lean-cc -c` object (docs/TRUST.md): Lean and the semantics as
stated, the driver (including the record writer and this check), the
asm library's printer and its encoder's instruction sizes (that the
text printed assembles to the model's code and data,
`VerifiedAsm.Program.print`, `dirSize?`), the host assembler, and, for
a link, the link and loader premises 1–4 above. The record's check does
not compare the object's bytes with the assembly: it checks the
object's digest against the record, and the FNV-1a hash in the object's
note against the replayed assembly. That the object's code is the
assembly's rests on the host assembler (an object whose code differs,
with the same note, would pass), and a printer that printed a wrong
instruction of the same size would pass too; the
linked-image check (`--check-image`) compares the loaded instructions
and data with the model, so it can catch that, where it applies.

The proof's C semantics and the compiler's are the same definitions,
`C.openLTS` of `VerifiedCCSpec`, when the consumer's proof is checked
against definitions identical to those the `lean-cc` that wrote the
record was built from. The way to establish that is the same revision
of `VerifiedCCSpec` (two revisions that differ only in documentation
would do too). Checking the record does
not establish that: the executable digest compares the checking binary
with the record, not the consumer's definitions with the producer's.
Matching definitions are the consumer's obligation, met by using that
one revision (the `lean-verified-c-compiler` revision the consumer
pins, from which it also builds the `lean-cc` it runs).
