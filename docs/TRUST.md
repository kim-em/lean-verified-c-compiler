# Trusted base

Status: **draft from the milestone-2 spike; waits for human review.**
Changes to this file go through a `needs-human-review` PR (PLAN.md,
*Ground rules*).

This file lists what a reader must trust to believe the compiler's
theorems (PLAN.md, *The correctness theorems*, *Finite stack*). The main
theorems are milestone 3's, stated in `VerifiedCCSpec/Correctness.lean`
and proved in `Main/Theorems.lean` for the compiler `Compile.compileObj`
(`compile_refines`, `compile_no_stuck`, `compile_safe`, `compile_total`,
`compile_total_wt`; `scripts/main-proved.txt`). The hardening guarantees
are milestone 11's, stated in `VerifiedCCSpec/Hardening.lean` and proved
in `Main/Hardening.lean` (`compile_stackFrontier`, section 5). The image
guarantee of a function specification (#240, *The image guarantee of a
function specification* below) is stated in
`VerifiedCCSpec/ImageGuarantee.lean` (`ToImageStatement`,
`ToImageFromStatement`), and proved for `Compile.compileObj` in
`Main/ToImage.lean` (`compile_toImage`) and `Main/ToImageFrom.lean`
(`compile_toImageFrom`; `scripts/main-proved.txt`). `TotalStatement` is the
totality schema, a property of a compiler over an acceptance predicate
`Accepted`, not a claim for every `Accepted` (`fun _ => True` would take
in the units outside the slice the compiler refuses): it is listed in
`scripts/main-unproved.txt` so that its dependencies are tracked, and
its instances `TotalIntakeStatement` and `TotalWTStatement` are what is
proved. The milestone-2
spike's end-to-end theorems (`spike_correct`, `spike_no_stuck`,
`tiny_spike_correct`, `VerifiedCC/Spike/EndToEnd.lean`) are kept and
checked too (`scripts/main-theorems.txt`), as the exceptions the older
entries below still describe: where an entry speaks of the spike, it is
about those theorems, not about the milestone-3 ones. The proof-hygiene
checks (section 1) run on both lists. Each entry
says what is trusted, where it is stated, and whether the proof checks
it or something outside the proof (the loader, the OS, the environment)
must establish it. Line numbers are those of the commit that last
changed this file.

**The specification library.** Every definition a main theorem's
statement mentions lives in the library `VerifiedCCSpec`
(`VerifiedCCSpec/`, PLAN.md, *Components*): the behaviours
(`Sem/Behaviour.lean`), the C semantics (`C/`, with its pointer values,
abstract bytes and placement constraints in `C/Ptr.lean`, data only,
copied from the spike, with a pointer's bound, designation and identity
evidence, `Bound`, `Des` and `Ev`; and the shared constructors of that
metadata in `C/PtrSub.lean`, which no main statement mentions yet: `PCtx`, `Des.resolve`, `Des.boundOf`,
`Des.extentOf`, `Des.flexEnd`, `Ev.agrees`, `PtrSub.root`,
`PtrSub.member`, `PtrSub.bfDes`, `PtrSub.decay`, `PtrSub.complexPart`,
`PtrSub.conv` and `PtrSub.reload`, docs/design/SUBOBJECT-PTR.md,
sections 2.1 and 3; every block and ambiguous pointer the semantics
makes has `PtrSub.whole` (an address has no sub) because no rule calls them yet and the startup and ABI
inputs, `EnvBytes`, `InitMem.fragsWhole` (the startup slots an `asm`
contract sees), `Mem.IntToPtr` and `Mem.IntToFunPtr`, supply only
whole pointers), the milestone-2 spike's memory and language
(`Spike/Mem.lean` and `Spike/Lang.lean`, whose `Event` and `Access` are
the events of the milestone-2 machine, `Machine.lean`'s `lts`, and of
`Link.lean`), the x86-64 target model
(`Target/X64/`: `Kraken.lean`, `Machine.lean`, `Link.lean`, `Open.lean`,
`StackFrontier.lean`, the first target instance, over the target-neutral
lifting `Target/Lift.lean` and its Kraken import `Target/Kraken.lean`), the intake's acceptance
predicates (`Frontend/`: `Slice`, `Typed`, `Bounds`, `Names`,
`Scoped`), the object interface (`Target/X64/Obj.lean`: `Object`,
`ObjSection`, `Object.component`, and `Object.Models`, which relates an
object's model to its asm program; `Compile/Error.lean`: `Opts`,
`CompileError`) and the statements (`Correctness.lean`,
`Hardening.lean` for the hardening guarantees, and `ImageGuarantee.lean`
for the image guarantee). The library
also owns definitions no main statement mentions. One of them is the
classification of a frozen unit's system files
(`Frontend/SystemFiles.lean`: `SystemFiles.systemFiles`, `isSystem`, and
`intake`, `Slice.intake` with them; *The classification of a frozen
unit's files* below). Another is the classifier of pairs of accesses
(`Frontend/UnionAdmit.lean`: the designations of a full expression's
accesses and their syntactic referents, the candidate pairs of accesses
the semantics may compare, and `classify`; ledger 188 H), which the
intake does not use yet. Its soundness (`classify_sound`, under a
valuation satisfying `DVal.Wf`, for touches matching the designations,
`Desig.At`, whose referents resolve) and the enumeration's coverage are
proved in `VerifiedCC/Frontend/`: for a
covered full expression, two touches of positive size, one a write,
that the unsequenced-operand checks compare were made at positions the
enumeration pairs (`CoversSib`), and an operand's write that a node's
own-access check compares was made at a position the enumeration pairs
with that node (`CoversOwn`), over the history of `ExprReachH`. The library imports nothing from the compiler, the proofs, the driver or the tests:
`scripts/spec-imports.sh` (run by `scripts/audit.sh` and `tests/run.sh`)
checks that every module of its elaborated import closure is owned by the specification or by a declared
dependency (an allowlist: the packages of `lake-manifest.json` and the
toolchain; *The external dependencies of the statements* below), and
that the root `VerifiedCCSpec.lean` imports all of it, with a self-test
on planted bad imports (direct, transitive, and a module of an unknown
local root) built in a private scratch directory. The
module paths moved; the namespaces did not (`VerifiedCC.C.*`,
`VerifiedCC.Target.*`, `VerifiedCC.Main.RefinesStatement`, …).

**The proof tools are not trusted.** The library `VerifiedCCLogic`
(`VerifiedCCLogic/`, milestone 14, #241: the execution judgment
`Exec`, the symbolic executor `c_exec` over `C.Step`, and function
specifications) proves things *about* C units against the
specification; nothing a statement mentions is in it, and its theorems
are checked by the kernel like any other. `scripts/logic-imports.sh`
(run by `scripts/audit.sh`) checks that it imports only itself, the
specification and the declared dependencies, and that no module of
`VerifiedCCSpec`, `VerifiedCC`, `Main` or `Driver` imports it, with a
self-test on planted imports.

**The compiler the theorems are about.** The statements quantify over a
compiler, `compile : Compiler` (`Opts → Ast.Program → Except
CompileError Object`), so its body is not part of what they depend on.
The proved theorems are about `Compile.compileObj`
(`compile_refines : RefinesStatement Compile.compileObj`, and so on;
`scripts/main-compiler.txt`), which is `Compile.compileUnit`, the driver's
entry point, with the compiler-side fields of its output (`Obj.frames`,
`Obj.tag`, `Obj.passes`) forgotten (`Obj.toObject`).
`scripts/check-axioms.sh` checks the link from the theorems to the
executable (`scripts/CheckStatementType.lean`, self-tested, PR #96's
first review):
- each proved theorem's type is exactly its statement applied to
  `compileObj`, and `compileObj`'s definition is exactly `fun o p =>
  Except.map Obj.toObject (compileUnit o p)`;
- the driver's compile function returns `compileUnit`'s object
  unchanged: `Driver.CUnit.compileProgram_eq`, whose type must be
  exactly the statement committed in `main-compiler.txt`
  (`compileProgram path tag prof cm hidden lvl lines maps p = Except.mapError (errorMessage path)
  (compileUnit { unitTag := tag, profile := prof, codeModel := cm, hiddenDefault := hidden, optLevel := lvl, debugLines := lines, debugPrefixMap := maps } p)`:
  the profile, the code model, the effective visibility (`hidden`:
  `-fvisibility=hidden`, #245), the optimisation level and the line
  rows (`lines`, *The line rows* below) it is given reach the `Opts` of
  the statements; that the driver gives the profile
  its flags, its `-std=` or a record select (`Codegen.profile`,
  `Options.withStd`, a record's dialect), the code model of the PIE and
  PIC levels they select (`CUnit.codeModelOf` of `Options.pieLevel` and
  `Options.picLevel`, or of a record's levels, a mapping
  `tests/lean/DriverTests.lean` checks), the visibility its flags or a
  record select (`Codegen.hidden`, a record's visibility), and the
  optimisation level its flags or a record select (`Codegen.optLevel`, a
  record's level), is trusted driver behaviour outside this check, *The
  optimisation level* below), with the standard axioms only,
  and of the committed shape (no hypotheses, no `let`, the arguments
  forwarded; PR #96's second review);
- the driver's emission is one pure function, `Driver.CUnit.emitText`:
  `compileProgram`'s object with the asm library's printing of its
  `asm` (`emitText_eq`, pinned and checked the same way), and
  `compileToAsm`, the normal path of a C input, calls it and both
  writes that text and records that object for the image check
  (`Frozen.compile`, the frozen path, calls it too; of the two checks
  below, the walk from `main` covers every path, the frozen one
  included, while the assertion that the emission reaches `emitText`
  names `compileToAsm` only);
- the executable's code reaches the compiler only through
  `compileProgram`: from `lean-cc`'s `main`, following the definitions
  its code uses (with their `implemented_by` and `partial`
  implementations), no constant of the compiler's code modules
  (`VerifiedCC.Compile`, `.IR`, `.Bridge`, `.Backend`, except the object's
  data, `Backend.X64.Obj`) is reached other than through `compileProgram`
  or the intake's check `Compile.sourceCheck` (`-fsyntax-only`, and
  before the compile; it returns no object), `compileProgram` is
  reached, and `compileToAsm` reaches `emitText`;
- the executable is the lakefile's `lean-cc`, whose root module
  (`Driver.Main`) is read from `lakefile.toml` (a `lakefile.lean`
  beside it, which Lake would read instead, is refused), and the `main`
  checked is Lean's unqualified `main` of that module.

The equations committed in `main-compiler.txt` are checked mechanically
for the theorem's exact type (the committed text, elaborated), its
committed shape and its axioms; that their right sides say what is meant (the error map
`errorMessage path`, that the options are forwarded, that the object is
paired with its own print) is reviewed by hand, like the statements
(issue #110: kept so, as the two equations are one line each). They are
also replayed by the independent kernels (`kernel-check.sh`, with the
main theorems). The reachability check follows the Lean definitions'
values from `main` up to `compileProgram` or an allowed check, and on that
walk counts a use of `compileUnit` or `compileObj` as forbidden wherever
they are defined, not only in the pipeline's modules (issue #110). It does not follow module initialisers, native
implementations (the runtime's primitives, compiled code) or `@[csimp]`
replacements: issue #326 tracks the initialisers and the binary's provenance
(another executable writing `lean-cc`).
The untrusted modules `VerifiedCC/C/SymsFast.lean` (imported by
`Driver/CLinkCheck.lean`) and `VerifiedCC/Target/OpenFast.lean` (imported
by `Driver/CUnit.lean`) supply proved `@[csimp]` replacements of
`C.unitSyms`, `C.Linked.syms`, `C.Linked.blockOf`, `C.Linked.strBlock`,
`C.Linked.resolve` and `Target.Open.ifaceOf`, which the driver's compiled
code runs; their bodies call only one another, the modules' own helpers,
spec functions and Std.

**What applying the milestone-3 theorems to `lean-cc` trusts today**
(PLAN.md, *The correctness theorems*, its list of the trusted base). The theorems are about `compileObj` on the elaborated
units; to conclude that an executable `lean-cc` produced behaves as its
C source, one trusts:
- the frontend's elaboration of the C text into `Ast.Program`
  (lean-c-frontend), and the external preprocessor when it is used.
  Known wrong values in it (GCC's, compared with GCC 11 and 14), all in
  GNU extensions, refused by the driver on the source path, #980
  (`Driver/GnuFold.lean`, a scan of the preprocessed tokens, since the
  folded constant names nothing in the elaborated program;
  `--compile-frozen` has no tokens to scan, and a frozen unit's theorem
  is about the AST as given), each at the current pin `d4fe3bf7`. GNU
  `__alignof__` of a function declared `aligned(N)`, which `9d5795b4`
  and `a467f1b8` folded to 1 (`__alignof__(g)`, GCC gives N), is N for
  the usual placement, but the pin also applies an `aligned` attribute
  inside a parenthesised declarator, which GCC ignores (`void
  (__attribute__((aligned(32))) g)(void);` then `__alignof__(g)` is
  32, GCC 14 and 11 give 1; #1417, lean-c-frontend#543): refused
  (`driver.alignof-function`). GNU `__alignof__` of the pointee of a
  pointer assignment's result, which those pins folded to the outer
  type's alignment (`__alignof__(*(char *)(p = q))` with `long *p, *q`
  was 1, GCC gives 8), is GCC's value there, but a compound assignment
  whose offset has a side effect folds to the assigned pointer's
  target's alignment (`__alignof__(*(char *)(p += (i = 0)))` with `long
  *p` is 8, GCC 14 gives 1; also for `-=`; #1417,
  lean-c-frontend#541): refused, with the other indirections through
  what may be a cast of an assignment's result that the scan finds
  (`driver.alignof-assign`). A third, a statement
  expression whose body ends in a declaration GCC skips
  (`sizeof (({ 1L; typedef int T; }))`, which the frontend typed `void`
  at `a467f1b8`), is folded as GCC does at the current pin `d4fe3bf7`
  (probed against gcc 14 and 11, #1135), and its refusal
  (`driver.stmt-expr-decl`) is lifted (#1135). These scans are guards
  outside the verified specification, not a check the theorems rely on:
  for a unit they admit, this bullet's trust in the frontend's
  elaboration stands as before (and the driver's trusted data flow,
  below, is unchanged); the module's docstring gives the shapes they
  refuse. Reported to lean-c-frontend (PR #978's review,
  round 1); each refusal is lifted, with its bullet here, when the
  frontend's fix is pinned. A fourth, new at `a467f1b8` (PR #978): GNU
  `__alignof__` of a comma expression, which that pin folded from its
  right operand only (`__alignof__(*(char *)(tick(), p))` was 8, GCC
  gives 1). The current pin gives 1 there, but still 8 where GCC 14
  gives 1 with a compound literal on the left (`__alignof__(*(char
  *)((int){0}, p))`, lean-c-frontend#542) and for a comma in a compound
  assignment's offset, whose effects that fold skips (`p += (i++, 0)`,
  lean-c-frontend#541; #1417). It is refused on the source path
  (`driver.alignof-comma`, `Driver/AlignofComma.lean`). A fifth, issue
  #997, a statement expression that ends in a `fallthrough` attribute statement
  after an expression statement, which `a467f1b8` typed as the
  expression (`sizeof (({ 1L; __attribute__((fallthrough)); }))` was 8,
  GCC 14 gives 1), is typed `void` as GCC 14 does at the current pin
  `d4fe3bf7` (probed against gcc 14 and 11, #1135; for `assume(1)` gcc 11,
  which ignores the attribute, gives 8), and its refusal
  (`driver.stmt-expr-attr`) is lifted. And on
  `--compile-frozen` only, from a producer that runs the pinned frontend
  without its VLA refusal: a statement expression the frontend folds
  away drops a marked (`erasedVM`) `sizeof` or alignof in it, so the
  document has no marked node for the intake to refuse
  (`(void)({ (sizeof(int (*)[++n]), x); });` keeps no `sizeofType`),
  though it declares the capability `sizeof-erased-vm`; a frozen unit's
  theorem is about the AST as given (PR #978's review, round 3; reported
  to lean-c-frontend);
- the frontend's private header cache (`LeanCFrontend.Headers.directory`,
  under `XDG_CACHE_HOME` or `HOME`'s `.cache`; with neither set, the
  frontend's probe fails, `cpp.probe`). At lean-c-frontend `92db4912`,
  in both preprocessor modes, the probe writes the directory: it
  rewrites each bundled header whose text differs
  (`Headers.materialiseIn`) and refuses the run if any other entry is
  there, naming it (`strangers`; an extra `site-length.h` is an error,
  not an include). The built-in preprocessor, the default, then answers a
  lookup by the directory's own name from its bundled headers in memory,
  and reads no header or resource in the directory from the disk under
  any spelling whose real path is the directory's: its own, a symbolic
  link, `./` or `..` (`Env.frontendPath?`,
  `Env.onDiskIO`; the intake's host is `intakeCppHost`, tested by
  `intake_host_disk_guard`; the primary file is read as given, `readMain`). So the
  bytes it reads from the directory are the bundled ones, whatever the
  directory holds. A `CPATH` or `C_INCLUDE_PATH` entry whose real path is
  the directory's (a symbolic link to it, `./`, `..`) is dropped from the
  search (`dropOwnDir`, through `CppEnv.forRunWith`, in both modes), so it
  does not displace the directory's own spelling, and the host's headers
  do not stand in for the bundled ones (#559, whose repro at
  lean-c-frontend `d52be3b9` names the cache's `float.h` under its own
  spelling). An entry of another real path that shows the same directory
  (a bind mount) is kept, as another directory (`dropOwnDir` and
  `Env.onDiskIO` compare real paths only): if it comes first, the built-in
  preprocessor reads the bundled headers' files from the disk through it,
  as a host directory's; the external one passes it to the host compiler,
  whose own rules for a directory named twice then decide where it finds
  them (lean-c-frontend's docs/PREPROCESSING.md). Which cache is selected (`XDG_CACHE_HOME`) can still
  change the include search, as `Driver/CUnit.lean` (`callerDirVars`)
  describes: a path that names one cache is outside the guard of another.
  The external one searches the directory as a system directory and checks
  it before the host compiler runs and, when the run returns a captured
  result, again before that result is used (`Headers.validate`,
  `ExternalCpp.run`; an I/O error of the run is `cpp.failed` at once).
  What is trusted, for the external preprocessor only, is that nothing
  changes the directory between those checks and the host compiler's
  reads. `lean-cc` never selects the external preprocessor
  (`frontendOptions` keeps the frontend's default, the built-in one), at
  a compile and at the linked-image check's replay
  (`CUnit.replayOptions`) alike, so for `lean-cc` the probe and the
  built-in guard apply;
- that the host compiler, the files and directories it reads and the
  files on `PATH` do not change within one `lean-cc` run, and that its
  answers to the frontend's probe do not depend on the driver's outputs,
  intermediates and scratch files: a successful probe of the host compiler
  is reused for a later probe with the same inputs in a `--check-image`
  run or a checked link's replays (`Driver.probeCheckedMemo`, keyed on the compiler's name, the target,
  the dialect, the working directory and the variables of
  `probeMemoEnvVars`). The probe's own write of the header cache
  (`Headers.materialise`, which creates its directories and rewrites a
  bundled header that is missing, not a regular file or of other bytes;
  an extra entry it refuses) is not trusted to leave the answers alone: a
  probe is reused only if the cache was already as that write leaves it,
  and only while it still is. A checked link's or `--check-image`'s loop
  of replays, for its replays that start with the cache so, resolves the
  host compiler once per name, `PATH` and caller's directory and shares a
  replay script per name and text (`CUnit.ReplayScripts`; a replay that
  starts with the cache not so, or from a caller's directory with a `:`
  and a relative `PATH` entry, has its own resolution and script), so
  that their probes have one compiler;
- the specification: the C semantics, the target lifting and Kraken
  (above), and its known weaknesses (below);
- the asm library's printer (`VerifiedAsm.Program.print`: that the text
  `emitText` returns assembles to `Object.asm`'s code and data) and its
  encoder's sizes: `Object.Models` makes the model the theorems see
  (`Object.sections`, `Object.defs`) the program's, item by item (CFI
  directives and `.loc` line entries aside: they have no model
  directive), with
  each instruction's size the encoder's near form (`dirSize?`), so what is
  trusted is that the printer and the host assembler encode each Kraken
  directive of `Object.asm` as that directive, in that size;
- the driver's IO: that `compileToAsm` writes the text `emitText`
  returns (a reference check sees no data flow: an emission path that
  ran `emitText` aside and wrote other text would pass it, and
  `check-axioms.sh`'s self-test pins that gap), the unit records, and
  the staging and publication of outputs (section 4, *The linked-image
  check in the driver*: the link is staged privately, checked, and only
  then published);
- the host assembler, the linker, the C library and the startup code
  (`Driver.startupAsm`, or the C library's), with the linked-image check
  as a check of the links in its scope (below);
- the Lean kernel, Lean's native compiler and runtime, and the inventory
  of native primitives (*Native code*, below);
- every external-function contract: foreign code keeps the boundary's
  conventions (the open semantics' assumptions).

**Known frontend defects.** The frontend's elaboration is trusted
(above). Its known miscompiles of defined programs at the pinned
lean-c-frontend (docs/TOOLCHAIN.md), units whose elaborated program
behaves differently from the source, are those GNU folds the driver
refuses on the source path for agreement with GCC (#980 and PR #978's
`driver.alignof-comma`, above; the current ones are #1417's,
lean-c-frontend#541 to lean-c-frontend#543); there are no others. The theorems would still hold of the
elaborated program; what would fail is applying them to the source
text. A new one is refused by the driver with a scan of the preprocessed
unit's tokens until the fix that lifts it is pinned (ledger 173 F); such
a scan reads source text, so a frozen unit (docs/LVCC-COMPILE.md,
*Frozen units*), whose intake runs no check that needs tokens
(`Driver/FrozenIntake.lean`), is not covered by it.

The earlier miscompiles of #837, #829 and #844 (items 1 to 4, v1, v2,
v4, v11 and v12) are fixed in the frontend pinned by #887, and #899's
first form (`__alignof__` of an object declared with another alignment,
`__alignof__(a)` and `__alignof__(*&a)`, #844's v10) by
lean-c-frontend#356 at the pin of #978, `a467f1b8`
(tests/intake/accept/alignof-expr-aligned.c). #899's second form
(lean-c-frontend#462: GNU `__alignof__` of an indirection through a
pointer cast of a cast pointer offset gave the cast type's alignment,
`__alignof__(*(char *)(long *)((char *)p + 8))` with `long *p` 1, GCC 8;
also with `- 8`, `&((char *)p)[8]`, a subscript and a `short *` outer
cast), which the driver refused with every expression operand that may
convert a pointer (`driver.alignof-expr`), is fixed by
lean-c-frontend#481 at the current pin, which gives GCC 14's value or
refuses the operand (`unsupported.alignof-expr`;
tests/intake/accept/alignof-cast-offset.c and alignof-cast.c,
tests/lean/DriverTests.lean `alignof_cast_gcc`). They need no
refusal: their reproducers give GCC's values, or are refused by the
slice (#829's volatile compound literals now reach it, `slice.type`).
This was checked against GCC 11 on 21 Dec, again at the pin of #978,
and against GCC 11 and 14 at the current pin.
The other differences these issues record are not miscompiles: #829's
override of a non-volatile literal's member keeps a value C17 allows
(DR 413), and #844's item 5 (a GNU enumerator wider than `int`) follows
GCC 14: after the closing brace such an enumeration's constants all
have the enumerated type (inside the list each keeps its provisional
type), so `sizeof LOW` is 8 for `enum W { LOW = 0, HIGH = 1ULL << 40 }`
where GCC 11 gives 4. The slice admits these enumerations, those whose
compatible type is a kind of the slice, since docs/design/ENUMS.md E3b,
so compiled programs meet that choice
(docs/C-SEMANTICS.md, *Enumerated types*; tests/gcc14/enum-wide-typing.c,
checked against GCC 14.2).

**Future work, not trusted yet because not done yet.** Inline assembly
(`asm` statements, `slice.asm`) and the C the cumulative intake does not
yet admit (docs/design/SLICES.md) are not accepted, so they have no
contracts yet; the data flow of
the driver's IO and the native edges (#110) are trusted rather than
checked.

**The milestone-2 spike is not in this list.** The entries below that
speak of the milestone-2 spike (its code generator `Codegen.compile`,
its Lean-only end-to-end theorem, the absences it records) are about the
spike's theorems (`scripts/main-theorems.txt`), which the executable
does not run.

**The unit tag.** The executable also reads `Obj.tag`, which is not in
the statements: the unit's tag, which the unit's local labels carry
(`Open.localLabel`), and which the driver makes unique per invocation
(`CUnit.uniqueTag`), refuses when two linked units share it, and passes
to the image check with each unit's source. That an object's tag is
the `unitTag` it was compiled with is proved (`Proof.Emit.emit_tag`,
used by `Main/Start.lean`), so the driver's tag and the label prefix of
the object it links agree.

**The optimisation level.** The statements quantify over the `Opts` of
each unit, its optimisation level (`Opts.optLevel`) included, so they
hold for units compiled at any level and for links of units compiled
at different levels. What the driver is trusted for, and not proved, is
which level reaches `compileProgram`:
- that `compileToAsm` passes the level the command line selects
  (`Codegen.optLevel`), and likewise a frozen compile (`frozenArgs`,
  `Frozen.compile`, which passes `Settings.optLevel` to `CUnit.emitText`
  and writes it into the frozen note); the equations of `main-compiler.txt` cover
  compiler calls after the level is chosen, as with the tag;
- the unit records' level: that the record writer (`CUnit.recordOf`)
  stores the level the unit was compiled at, that the replay reader
  (`UnitRecord.decode`, `CUnit.compileRecorded`) recompiles at the level
  it reads, and that the explicit-source image check (`--check-image
  … -O<level> --c-unit=FILE.c`) associates each source with the level
  given before it. The audit equations do not cover the level a record
  writer stores;
- the AST record (`Driver/AstRecord.lean`, docs/LVCC-COMPILE.md): that
  its proof identity's level is the one passed to `Compile.Opts`, that
  its checker recompiles at the identity's level and checks that level
  against the object's unit note (a source unit's or a frozen one's) (a consumer's premise names the
  identity's `Compile.Opts`). It keeps the asm library's printer and
  host-assembler assumptions, and the record writer's association of
  the unit note with the assembler's output, for the object's bytes.
The linked-image check (section 4) compares the checked units' linked
code and data with their verified compilation: for a unit compiled in
the same invocation (`lean-cc -O1 main.c -o app`), the in-memory
compilation itself, at the level the command line chose, with nothing
recompiled, so that check says nothing about the level the unit's note
records for a later replay (the record writer's obligation above); for
a replayed unit, its recompilation at the level the record names; for
an explicit source (`--c-unit`), its compilation at the level given
before it. Each establishes agreement with that compilation, not that the level is the one the command line chose
(a unit whose code is the same at two levels passes at either, and a
driver that chooses and records the same unintended level passes its
own check); those remain the obligations above. It covers the checked
units' linked code and data, not the C library's, and record contents
stay untrusted.

**The line rows.** At a debug level above 0 (`-g`, `-g1`, `-g2`) a unit
is compiled with `Compile.Opts.debugLines`, under which emission writes
`.loc` line rows and their `.file` table (docs/DRIVER.md, *Line
tables*). The statements quantify over each unit's `Opts`, this field
included, and no execution rule reads the rows (`itemsModel` passes over
them, above), so they hold for either value and for links that mix
them. As with the level, what the driver is trusted for is which value
reaches `compileProgram`: that `compileToAsm` passes
`Codegen.debugLines` (the `driver-eq` and `emit-eq` equations of
`main-compiler.txt` take it as a parameter, as they take the level);
that the record writer (`CUnit.recordOf`, `UnitRecord.debugWord`)
stores the level and DWARF version the unit was compiled at, and the
replay (`UnitRecord.decode`, `CUnit.replayDriverOptions`,
`CUnit.compileRecorded`) recompiles with them; that the AST record's
identity names the value its unit was compiled with; that the checker
of a record written for a compiled unit (`AstRecord.checkSource`)
compares the recorded level and version with the unit note's, while the
checker of a frozen record (`AstRecord.checkFrozen`) requires level 0
and version 0; and that
a frozen compile and `ImageCert.check`'s reconstruction use `false`, the
only value a frozen unit is compiled with. The same holds of the debug
prefix maps (`Compile.Opts.debugPrefixMap`, D1b3b), which rewrite the
file table's names: the statements cover every value; the driver is
trusted for passing `Codegen.debugPrefixMap` (the `driver-eq` and
`emit-eq` equations take it as a parameter too), for recording it in the
unit note (`UnitRecord.Record.debugMaps`) and the AST record
(`config.codegen.debugPrefixMap`, which the identity names), for the
replay's compiling with the recorded maps and the AST record's check
comparing them with the note's, and for `[]` in a frozen compile, in
`ImageCert.check`'s reconstruction and in `AstRecord.checkFrozen`'s
requirement. A unit's DWARF version and its compilation directory are
assembler inputs (`Build.debugAsmArgs`: `--gdwarf-N` and the
compilation directory's `--debug-prefix-map` rule; `Build.assembleEnv`'s
`PWD`), outside the printed assembly and so outside the record's hash,
and so is the `.file 0` line the driver puts before the printed program
under DWARF 5 (`CUnit.file0Asm`), a function of the record (the version, the
directory, the source path and the maps) and of the compiled unit, which
the replay regenerates. Two things are read back from the debug
sections and compared with the record (`Driver.DebugRead`, D1b3b-ii):
the DWARF version, and whether the sections are present, which follows
from the recorded level and whether the unit has code. The checked link
reads them in its C inputs that carry source records, not in its
output, so in a relocatable input every offset a root entry gives into
another debug section (the abbreviation offset, `DW_AT_stmt_list`, a
`strp` or `line_strp` string) must be relocated, as GNU `as` writes it:
the link would leave an unrelocated one as it is while moving its target
section (issue #1662). `--check-image`
reads them in the image, in its record-based mode, for the source units
the link kept. Each compilation unit is matched to a C unit by its name
and directory, which are read from its root entry. The two versions are
read from separate headers: the unit's header and its line program's
header. Beyond those, the line programs of the compilation units with a
checked unit's name and directory are read in two ways (*The line rows
read back*, below): each, of any producer, is scanned for the address
ranges of its sequences, and those that meet our code are decoded in
full. When a unit being checked
expects a compilation unit, an image without debug sections gets a note,
not a verdict, and an input of the checked link without them is refused.
The reader must be able to step over every root entry's attributes
and read each named line program's version and bounded prologue length. Only the compilation units that carry a checked unit's name
and directory are compared with records; in an input with several
records, or in an image, others are not compared. Compressed sections are refused, not read
(#990). This reader is trusted (docs/DRIVER.md, *The debug-section
read-back*).
The sections GNU `as` writes from the rows (`.debug_line`,
`.debug_info` and their companions) are not loaded and not in the
model; the line table must hold exactly the unit's model rows (*The
line rows read back*, next).

**The line rows read back (milestone 11, D2e0).** The source position
a unit's line table gives an address of its code is trusted
(`VerifiedCCSpec/Target/X64/LineRows.lean`): the unit's line rows are
its one `.text` section's `.loc` items, each at the offset of the
instruction directly after it, under the object model's sizes
(`rowsOf`, `textRows`); an offset at or after the first row's and
below the code's size has the row whose range holds it, up to the next
row's offset or the code's end, and an offset before the first row's
has none (`rowAt`, the DWARF row lookup); a row gives its file's name in the
program's file table, its line and its column (`Row.pos`). Which address
a debugger looks up for a frame, and how a tool names a file when the
table's entries 0 and 1 differ, are the tool's own. None of the
correctness or guarantee statements uses it yet (only its tests and the
driver's check do): the claim that will (D2a2) waits for ledger 230.
The driver checks that the debug sections carry these rows
(`Driver.DebugRead`: `lineRanges`, `lineProg` and `linesProblem`, in
`verdict`), and is trusted for that check. At the checked link the check
reads the inputs after the link, so its verdict is about them under the
correspondence premise (*The correspondence premise*, below), as for the
unit records:
- **Which compilation units are ours.** Of the compilation units with a
  checked group's pair (as above), each line program is first scanned,
  whatever its producer, for its sequences' address ranges
  (`lineRanges`: for each sequence the half-open range from the lowest
  of its addresses to past the highest at which it emits a row or is set
  by an explicit `DW_LNE_set_address`, or up to its end, which is
  exclusive; a sequence whose range overlaps our code's, across a gap
  between its addresses too, meets it (one of only its end, whose range
  is empty, meets nothing), so a table that sets an address
  in our code is ours even if it emits no row there; the opcodes that set or advance the address are interpreted,
  the other standard opcodes stepped over by the header's operand counts
  and the other extended ones by their length, and a header whose
  fields overrun its `header_length`, a header that does not give
  exactly one operation per instruction, or an opcode that overruns the program, is
  refused; the address register starts at 0, the address 0
  in a linked file and no section's in an object). The scan assumes of
  addresses only what any producer's relocations give (`scanAddr`): in
  an object, the `.text` offset of an `R_X86_64_64` against any symbol
  defined in `.text` plus its signed addend, any other operand
  addressing no code of ours; in a linked file, the operand, except
  that, by convention, an explicit 0 is unresolved unless a placement of
  ours is at 0 (GNU ld writes 0 for discarded code; the check does not
  establish provenance). A sequence with both resolved and unresolved
  addresses is refused. A relocatable object with two sections
  named `.text` is refused, as which one an offset names is not known.
  One whose sequences meet no placement of the group's units' code is
  taken for another producer's (a frozen unit's, say): refused in an
  input of one record, not decoded elsewhere. Disjointness is the
  ownership decision, not evidence of the producer: a misplaced table of
  ours is taken for another's too, and its placement is then refused
  for having no table. One that meets a placement is decoded in full
  and must hold that unit's rows exactly.
- **What is decoded.** GNU `as` 2.41's line program, and nothing else
  (`lineProg`): its header, DWARF 2 to 5, in the 32- and 64-bit formats,
  with minimum instruction length 1, one operation per instruction, an
  8-byte address and no segment selector, `default_is_stmt` 1, line
  base -5 and line range 14, opcode base 10 under DWARF 2 and 13 under 3
  to 5, and the standard operand counts; its file table (under DWARF 5
  the directory format `DW_LNCT_path` alone, with a directory 0, and the
  file format `DW_LNCT_path` then `DW_LNCT_directory_index`, a path as
  `string`, `strp` or `line_strp` and an index as `udata`, `data1` or
  `data2`; under DWARF 2 to 4 each file's time and size 0); and its rows,
  by the DWARF state machine, each sequence beginning with its one
  `DW_LNE_set_address` (after at most one `DW_LNS_set_file`, which `as`
  writes first when the first row's file is not 1, and nothing else) and ending
  with `DW_LNE_end_sequence`, the last one ending the unit. Only the opcodes `as` writes for lean-cc's
  `.loc` lines are read; the others (`set_column`, since every row is at
  column 0, `negate_stmt`, `set_basic_block`, `set_prologue_end`,
  `set_epilogue_begin`, `set_isa`, `DW_LNE_define_file`,
  `set_discriminator`, vendor ones) are refused, so a decoded row is
  exactly an address, a file, a line and a column. In a relocatable
  object every `DW_LNE_set_address` must be relocated against `.text`'s
  section symbol, every string offset against its string section, and
  every relocation that writes any of the program's bytes (one
  starting before the program and reaching into it among them) must be
  one of these, at the field it relocates. A relocation type of unknown
  width is taken to write 8 bytes (`relWidth`), so one in the 7 bytes
  before the program refuses it, a completeness limit.
- **What is compared.** For each unit expecting a compilation unit: its
  code's start label (`ObjSection.start`) has as many symbols in the
  file as the unit has occurrences, at `.text` offsets in an object and
  at addresses in an image, no two placements of a group (a unit name
  and directory) at one address; each
  placement is claimed by exactly one of
  our compilation units, whose line program has exactly one sequence,
  from the placement, whose rows are the model rows moved there, which
  ends at the code's end; whose file table holds, for each file a row
  uses, exactly the entry GNU `as` 2.41 writes for the model's `.file`
  name (`asFileEnt`: split after its last `/`, the directory part
  without that `/`; in directory 0 when there is no `/` or the directory
  part is empty, and under DWARF 5 also when it is the compilation
  directory without one trailing `/`), compared as strings with nothing
  normalised; and, under DWARF 5, whose directory 0 is exactly what `as`
  writes for the compilation directory (`asDir0`: without one trailing
  `/`, `/` kept), a check of its own. tests/debug/run.sh checks both
  functions against `as` over a table of path shapes (an empty
  compilation directory, `.`, `/w//`, `sub//a.c`, `./a.c`,
  `sub/../x.h`, absolute names inside and outside the directory, among
  others). A sequence of ours that meets the code but starts at no
  placement, a second claim on a placement, and a second sequence are
  refused.
- **Not compared.** The compilation units' address attributes
  (`DW_AT_low_pc`, `DW_AT_high_pc`, `DW_AT_ranges`), by which a consumer
  may choose a compilation unit for an address: the check is of the
  line table that the matched compilation unit's `DW_AT_stmt_list`
  names.

Tests: tests/lean/DriverTests.lean (*DebugVerdict*: `lineprog_versions`,
`lineprog_refusals`, `lineprog_relocs`, `lineprog_header`,
`lineprog_relocs_span`, `as_file_ent`, `linerows_verdict`,
`linerows_first_file`, `linerows_paths`, `linerows_copies`,
`linerows_ownership`),
VerifiedCC/Target/LineRowsTests.lean (the section selection among them:
`text_one`, `text_none`, `text_two`), and tests/debug/run.sh's line
rows cases, which change one byte of an object's and an image's line
program each, refuse a real `ld -r --unique=.text` object, pass a unit
whose first row is in file 2 (`DW_LNS_set_file` before
`DW_LNE_set_address`), count each
object's rows against its `.loc` lines at `-O0` and `-O2`, DWARF 5 to
2 (the objects' checked link and the image's
`--check-image` passing with no missing-debug note), and compare the
file entries with `as`'s.

**The interpreter of variable locations (milestone 11, D2a1).** What a
DWARF variable location denotes is trusted
(`VerifiedCCSpec/Target/X64/VarLoc.lean`), in the subset
docs/design/DEBUG-LOCATIONS.md section 1 claims (HARDENING.md Q11, ruled
(a)). None of the correctness or guarantee statements uses it yet
(only its tests do): the claim that will (D2a2) waits for ledger 230,
and until then this is a definition only.
- **The subset.** `Dwarf.VarLoc` has three forms:
  - `DW_OP_reg0`…`15` and `DW_OP_regx 17`…`32`, under the System V
    AMD64 psABI's DWARF register numbers (`gprOfDwarf`: 0 to 15 are
    `rax`, `rdx`, `rcx`, `rbx`, `rsi`, `rdi`, `rbp`, `rsp`, `r8` to
    `r15`; `xmmOfDwarf`: 17 to 32 are `xmm0` to `xmm15`). 16, the
    return-address column, and every other number denote nothing.
  - `DW_OP_breg7 k`, the memory at `%rsp + k`.
  - `DW_OP_piece` composites, from the object's lowest byte.
- **The interpreter.** `VarLoc.read d n` gives the `n` bytes a debugger
  reads for an object of `n` bytes at the machine data `d`, or none.
  - A general-purpose register gives its low `n` bytes when `n ≤ 8`.
    An `xmm` register gives the low `n` bytes of its 128 bits when
    `n ≤ 16`.
  - A slot's base is `%rsp + k` modulo `2 ^ 64`. Its `n` bytes must each
    be mapped, at addresses below `2 ^ 64`: a span past the end of the
    address space does not wrap, and is undefined.
  - A composite is defined only when its pieces' sizes add up to
    exactly `n` and every piece reads.
- **Tests.** `VerifiedCC/Target/VarLocTests.lean` kills the registered
  mutants (`scripts/mutation_check.py`, D2a1).

**The middle end's outcome counts.** `X64.Obj.passes` holds, for each
middle-end pass a unit's level ran, how many of its functions the pass
changed, left unchanged and refused (docs/design/OPT.md, section 2.3,
*Reporting*), and `--time-report` prints them under `outcomes`. They are
test instrumentation, trusted and not proved: no theorem says they tally
the outcomes of the runs that produced the bodies (`Opt.Pass.apply`
computes both from one run), and `Obj.toObject` forgets them, so no
statement reads them. The audit equations tie them to the object
`compileProgram` returns, not to the report: that the driver writes each
unit's counts, compiled or replayed (a frozen replay even when its
record is refused after the compilation, `CheckImage.replaySidecar`),
with that unit's source, tag and compilation ordinal, and counts the
compilations (`Driver.recordOutcomes`, `Timing.outcomes`,
`Timing.compilations`), is
trusted driver behaviour, like writing the assembly. `opt-timer` (`lake
exe opt-timer`), which times the pipeline's stages one by one, is a
measurement tool outside the driver; it resolves `lean-cc`'s options as
`lean-cc` does and checks that its assembly is `compileUnit`'s.

**The external dependencies of the statements.** The statements, and
the definitions they depend on (`tests/statement-deps/`), use these
pinned packages (lakefile.toml, lake-manifest.json), which are trusted
as part of the specification:
- lean-c-frontend (`LeanCFrontend`): the source language, `Ast.Program`,
  `Ast.Expr` and `Ast.Types`, its `Target` (the data model), its
  `Diagnostic` (in `CompileError`), and the typing judgement
  `LeanCFrontend.Check.WellTyped`, which `TotalWTStatement` quantifies over;
- lean-verified-asm (`VerifiedAsm.Program`, the checked assembly program
  of `Object.asm` and its checker; `X86Asm.Program`, `X86Asm.Encode`,
  `X86Asm.Link`, the x86-64 instance);
- Kraken (`Kraken.X64` and `Kraken.Mem`, `Kraken.Effects`,
  `Kraken.Layout`, `Kraken.BitVec`, `Kraken.ToBytes`): the instruction
  semantics, the directives of `Object.sections` and the machine state;
- hardwarefloat (`IEEEFloat`, `X86Float`), in two roles: through Kraken's
  floating-point instructions, and directly in the C semantics, whose
  floating operations and conversions are its C view
  (`X86Float.C.Single`/`Double`, `IEEEFloat.C.BinOp.ref`,
  `BinPermitted`, `ConvertPermitted`, `ToDoublePermitted`:
  `VerifiedCCSpec/C/Float.lean`), so a change to those predicates can
  change the permitted C behaviour without changing Kraken.
The specification also depends on lean-c-frontend's pinned-record types
(`Pinned.Manifest`, `Record`, `Event`, `InternalCpp.FileQuery`) through the
classification of a frozen unit's files, which no statement mentions
(below).
`scripts/spec-imports.sh` checks that the specification imports only
itself, these packages and the toolchain (an allowlist of owners).

**The classification of a frozen unit's files.** No main statement
mentions `VerifiedCC.Frontend.SystemFiles` (`Frontend/SystemFiles.lean`,
#731). It is trusted as the definition of a frozen unit's intake: the
files whose unused definitions `Slice.prune` may remove, a function of
the pinned manifest and record alone (the interim classification,
docs/LVCC-COMPILE.md, *The classification*, and the module's docstring,
which state its rules).

Two things rely on it. A consumer can state a property of a frozen
unit's intake (lean-ffi-proofs' `LeanCImplements`). And the driver's
frozen path runs this definition as it is (`Driver.FrozenIntake.pruned`),
so the two prune by the same files, given the same manifest, record and
AST. The driver accepts only a valid manifest, parsed with
`Manifest.parse`, which runs `Manifest.validate`, whose digest is the one
the record names (`Frozen.compile`). A consumer pairs them the same way:
it parses the manifest, or validates a value it constructs, and then
checks the digest, as tests/lean/FrozenKernelTests.lean does. The digest
alone does not suffice. The canonical encoding omits the frontend root's
`system` flag, so a constructed manifest with a user frontend root has
the right digest but classifies the frontend's headers as user. A frozen unit's AST record stores
the manifest and the pinned record (`intakeInputs.kind` is
`pinned-record`), not the list, and its replay computes the
classification again. `FrozenIntake.systemFiles` is only the sorted view
of the computed list, which tests/lean/FrozenTests.lean checks.

Its inputs are lean-c-frontend's pinned records, so
`LeanCFrontend.Pinned.Manifest`, `Root`, `Record`, `Event` and
`InternalCpp.FileQuery` are frontend types the specification now depends
on, and it uses the frontend's `InternalCpp.joinPath`, `Pinned.frontendRoot`
and `Headers.presumedDir` (`presumedName`: a pinned run's locations name
a frontend header found under `frontend/` in `<cfrontend-include>/`,
#290, and the classification names the system files as locations do).
`Manifest`, `Root`,
`Record` and `Event` are defined in `LeanCFrontend.Pinned`, the only
module that defines them. `FileQuery` is a type that `Event` refers to,
defined in `LeanCFrontend.Preprocess.Internal.State`. The module imports
`LeanCFrontend.Pinned`, whose import closure includes the elaborator and
its dependencies. The
definitions reached are those types, the types of their fields and
`joinPath`, not the elaborator. A later repin can narrow the import to a
light module of the record types, once lean-c-frontend has one
(lean-c-frontend#355). Its own `dirOf` is the frontend's
`InternalCpp.dirOf` by characters: `tests/lean/FrozenTests.lean` compares
the two on a list of paths.

The classifier (`systemFiles` and its helpers) is written over lists, and
its own definitions use structural recursion only, which
tests/lean/FrozenKernelTests.lean checks. The string operations it calls
(`String.startsWith`, and the frontend's `joinPath`, through `endsWith`)
are core Lean's, and some are defined by well-founded recursion. The
kernel reduces them on the tested unit's paths.
`intake` wraps `Slice.intake`, whose pruning uses well-founded recursion
(`Slice.reachable`). The kernel still reduces it on a small unit, which
`decide +kernel` shows: `tests/lean/FrozenKernelTests.lean` checks the
classification, the pruned unit and the slice's rejections on an
`include_c` literal.

The classification decides only which definitions are prunable.
`Slice.prune` removes those with internal (or no) linkage and no symbol
attribute that its reference scan finds no kept definition referring to.
So a file wrongly taken as system loses unused internal definitions, and
the unit compiled, the one the theorems are about, is the pruned one. The
scan reads typed static initializers too (`Slice.globalRefs`, #922; it
missed a reference only one keeps, #503). Should it miss one, the
driver's intake refuses the pruned unit, because it runs the frontend's
checker on it again (`FrozenIntake.checkPruned`).
`SystemFiles.intake` is the slice intake alone, without that check, so a
consumer that needs the pruned unit to be well typed checks it. The driver
shares only the classification and the pruning with it. The driver's
decision on a frozen unit is the whole of `Driver.FrozenIntake` (its
target and typing gates, the check of the pruned unit) followed by the
compiler's `Compile.sourceCheck`, which also checks bounds, names, typing
and scoping.

**Trusted tooling outside the specification.** The linked-image check
(`VerifiedCC/Target/LinkCheck.lean`, `Elf.lean`, `Disasm.lean`,
`ImageCheck.lean`, `ImageUnits.lean`; *The linked-image check in the
driver* below) is trusted executable code that the driver runs on the
links of executables with C compiled by lean-cc that are in its scope
(*Which links get the check*, below: not, for example, a static glibc, and under
`-fvcc-require-image-check` the others are refused), not a definition
the statements mention, so it is not in `VerifiedCCSpec`. It imports
nothing from the compiler either. Trusted with it are the driver's
adapters that choose its input (PR #96's fourth review):
`CUnit.unitOfObj`, which makes the check's compiled unit of an object
(its sections, symbols, writable objects, hidden symbols and its table of
volatile accesses, which the check carries unchecked), and `CheckImage.postLink`
and its callers in `Driver/Main.lean`, which choose the units, the
foreign functions and the file the check reads. An adapter that passed
the check other units than those linked, or another file than the one
published, would weaken the check without failing it. For a link to
which a unit of ours contributes a common symbol the check is
`ImageCommons.checkFileCommons` (`VerifiedCC/Target/ImageCommons.lean`),
which reads an input witness whose types are
`VerifiedCC/Target/CommonEvidence.lean`, collected by
`Driver/CommonEvidence.lean`; all three are trusted in the same way,
and *Links with common symbols of ours* below says what they rest on.

The linked-image check carries each unit's table of volatile accesses
(`CompiledUnit.vols`, set by `CUnit.unitOfObj` from `Obj.vols`, and put
into the placed component by `ImageCheck.place`) but does not verify it:
nothing compares the table with the image's bytes. The table's
correctness rests instead on the compiler's proofs
(`Proof/Emit/LinkFacts.lean`): `emit_vols_eq` (an emitted object's table
is `Emit.unitVols`, every volatile access of every block in code order),
and `emit_vols` (every entry present is a label of its `.text` section
immediately followed by the access's instruction, a read or a write of
the entry's width as the entry says). A wrong table from a producer
other than the compiler (a hand-made `CompiledUnit`, or an adapter that
passed another table) would not be caught by the check, and can give the
link model wrong metadata about which instructions make volatile
accesses: the link keeps only entries at an instruction of the unit that
are no symbol of it (`Link.Component.ownVols`), so an entry at an absent
label is dropped, but a wrong entry at one of its instructions, or a
missing one, reaches `Linked.vols`. No theorem's event relation
reads that metadata today: a step's machine accesses are recorded by
`Open.memLabel`, `Abi.AccsMatch` matches them against the source's block
of events, and the volatile ranges (`Open.volRangesOf`, of the source's
objects at the linked image's addresses) decide only whether an access
that matches no event may be skipped; none of these consults the
table.

**Known weakness of the statements** (PR #96's second review; a
follow-up issue). It predates the specification library (a second,
that totality asked only for an object and not that the objects link,
is gone: *Totality's link conjunct*, below):
- an `Object`'s `asm` (what the asm library prints and the driver
  assembles) and its model (`sections` and `defs`, what the target
  semantics and the theorems see) are stated to be the same code, data
  and symbols (`Object.Models`, `VerifiedCCSpec/Target/X64/Obj.lean`,
  decision 53):
  - the program names each section once (the assembler would
    concatenate two of one name), and each of its common symbols
    (`.comm`, which the model's sections do not hold: the linker
    allocates their storage) is global and names no label in a section
    (`noCommonLabel`); a common symbol's model definition is a common
    request of its size and alignment (`SymDef.form = .common align`,
    an object, not weak; `SymDef.FormModels`), and a symbol defined at a
    label corresponds to a regular one (docs/design/COMMONS.md, section
    4). A `.comm` item placed in a section occupies no bytes there
    (`itemsModel` passes over it). A local common is
    refused by `noLocalCommon`, and a weak one because its definition
    would have to be both weak (`SymDef.Models.binding`) and not
    (`ObjModelsTests.weakCommon_rejected`). Our compiler's objects carry
    the proof of their model (`Obj.models`, `Emit.emitUnit_models`):
    each common symbol is a common global's (`Emit.emitUnit_common`),
    global, and labelled in no section (`commLabelFree`, which `emit`
    checks);
  - each model section is the program section of the same index and
    kind, opened by its start label, which is a defined local symbol
    (so the assembler keeps it), and its alignment is the largest of its
    alignment items;
  - each item other than a CFI directive, a `.loc` line entry or a
    `.comm` item has its model directive, in order: a Kraken directive is itself, in
    its size (`dirSize?`: an instruction's is the asm library's
    encoder's, `X86Asm.Encode.encode`, near form, the encoding the
    linked-image check compares with), and zero fill and alignment
    padding are `Link.blank`. A CFI directive (`.cfi_startproc`,
    `.cfi_def_cfa_offset`, ...) has no model directive and moves no
    offset (`itemsModel` passes over it): the statements take it to put
    no bytes in its section, which is what GNU `as` does (it writes the
    call frame information into `.eh_frame`, a section the model does
    not describe: the execution and link models do not interpret the
    unwind rows, though `Object.checked` still asks that the asm
    library's checker accept them). Likewise a `.loc` line entry
    (`.loc file line column`) has no model directive and moves no offset:
    it sets the source position of the instructions that follow, and any
    line row GNU `as` writes for it goes into `.debug_line` (a `.loc`
    with no instruction after it in its section gives none), which the
    model does not describe, and the file table it numbers into
    (`Program.files`, the `.file` entries) is a field of the program,
    not an item, so not in the model either. The line rows themselves
    are unverified metadata. A branch whose encoding depends on the
    layout (`layoutBranch`: a `jcc` or a `jmp` to a displacement, which
    the assembler relaxes, and a `jrcxz`, which has only a short form),
    an instruction at the 32-bit address size (`addr64`: the printer
    writes an `addr32` prefix the encoder omits on some, and `as` uses
    the `moffs32` form for an accumulator `mov` to an absolute address;
    the emitter produces none), a data word other than
    a constant or `label + addend` of at least one byte (`wordOk`: the
    assembler may fold a difference of labels, or a word relative to its
    own address, before the link) and any other item refuse the object;
  - each symbol definition is a symbol of the program with the same
    name, binding, type and size (for a function, the size between its
    label and its end label, `0` if the end label is its own); the definitions are named once each, and
    every defined symbol of non-local binding is one.

  What remains is not in the statements: that the printer and the
  assembler turn each directive into bytes that decode to it, in that
  size, and give each symbol its table entry. The linked-image check
  checks the bytes on the links it covers, except the values of the
  alignment padding and zero fill (`.zero`) in `.text`: it checks that
  those bytes are there. The model leaves them undescribed
  (`Link.blank` holds no instruction), so a run of the model that
  reaches them is stuck and the theorems say nothing about what they
  hold. That GNU `as` accepts the program is not in the statements
  either (for example a `call` to `label + k` whose resolved 32-bit
  displacement overflows passes the asm library's checker): a program
  it refuses makes the driver fail with no object, which the totality
  statement, about the compiler's object and not the driver's, does
  not see. Of the symbol table it checks
  only the entries of the winning global and weak definitions
  (`LinkCheck.symErrorsWith`) and, in the driver, the section anchors.
  A local object's or function's size or type is not checked. Symbol
  visibility (the default, or hidden on a global symbol,
  `TotalOk.SymbolOk`; #245) and the program's `.file` table are not
  related to the model; the linked-image check compares, in the image, the visibility of
  the names our units define strongly and of those they make hidden with
  the one our units give them, except, in a shared object, a default
  definition of ours that the image has only as a local symbol, which has
  no global entry to compare (*Symbol visibility* below).

  **Known imprecision of the sizes.** For some instructions GNU `as`
  emits another length than the asm library's encoder
  (`X86Asm.Elf.asLengthDiffers`):
  - an `xchg` of `%ax` or `%rax` with itself, which `as` writes as a `nop`;
  - at the 64-bit address size, a memory operand whose displacement
    field `as` sizes from the value as written, differently from the
    encoder (the forms at the 32-bit address size `addr64` refuses).

  `Object.Models` does not refuse these yet, so on such a program the
  model's offsets after the instruction would be wrong. The emitter
  produces none of them. This is checked on emitted units and on the
  general lowering of large frame offsets (`noAsMismatch`,
  `VerifiedCC/Proof/Emit/Tests.lean`), and the linked-image check would
  refuse such an image. Refusing them in `dirSize?`, with the proof that
  emitted instructions are none of them, is queued as a follow-up PR.

**Target genericity** (PLAN.md, milestone 13: AArch64 is "a back end,
not a redesign"). The target-specific part of the specification is one
instance per target: x86-64's is `VerifiedCCSpec/Target/X64/` (the
machine and its SysV boundary, the link model, the open semantics with
its ABI uses, the object interface); an AArch64 instance would be
`VerifiedCCSpec/Target/AArch64/` with the same roles. The C semantics
takes the frontend's `Target` as a parameter, and so do the statements
(`Correctness.lean`, decision 53): `srcOf`, `srcJ` and `srcAt` take
the C-level target `T` (the units must already be elaborated for it,
as `C.Linked.WF` asks by the target's name; `srcOf` does not retarget
them), `ImageMem`, `ImageStart`, `pins` and `pin` take the linked
source they read (`srcAt T units foreign` in the statements), and the
interface is `Open.ifaceOf` of that source, and the refinement
statements are stated for it (`RefinesAt`, `SafeAt`), meant at one of
the frontend's profiles (`Target.all`, whose names are distinct, so
that the name a unit records names one profile): they are only ever
instantiated, at `Target.x86_64_linux` for the main theorems, so no
premise restricts `T`. That a
unit's recorded values (`sizeof`, the layouts) are that profile's is
not a premise: the statements are about the ASTs as given, and the
values agree when the frontend elaborated the unit at the profile
itself, as the driver does (an AST elaborated with another layout under
the same name, by a modified frontend configuration or by hand, is read
with the values it records). The main theorems are about the x86-64
instance: `RefinesStatement` and `SafeStatement` are those at
`Target.x86_64_linux`, and the proved theorems' types are checked to be
exactly them (`scripts/CheckStatementType.lean`). Nothing else is
generalised yet; these places hard-code x86-64 where a target parameter
would fit:
- the statements whose premises include the first slice,
  `NoStuckStatement` and `TotalIntakeStatement` (through `Intake`) and
  `TotalWTStatement` (`WellTyped Target.x86_64_linux`): `InSlice` asks
  x86-64 Linux
  (`Slice.targetName`), so at a target of another name their premises
  would contradict for every unit (Theorem 2' would speak only of
  foreign-only links, with no unit of ours, and `TotalIntakeStatement`
  says nothing of a unit elaborated for another profile); they get a target
  parameter with the acceptance predicates (below);
- the statements' machine side (`Correctness.lean`): they name the
  x86-64 instance directly whatever `T` is (`Open.lts`, `Open.image`, `Open.LinkLoaded`, `Open.footprint`,
  `Open.ifaceOf`, `Link.Linked`, `Link.Component`, `MachineState`,
  `Label`, and `Object`, whose `asm` is a `VerifiedAsm.Program
  X86Asm.x86_64` and whose sections are Kraken directives);
- the C memory: `C.Mem.addrBound := 2 ^ 47`, x86-64's lower canonical
  half (an AArch64 user address space is usually `2 ^ 48`), the
  pointer representation in `C/Ptr.lean` (`Ptr.addr` a 64-bit address,
  a stored pointer eight little-endian `AByte.frag` bytes), and the
  System V layouts assumed in `C/Layout.lean`'s documentation;
- the C semantics' System V rules, which take `T` but follow x86-64
  whatever it is: `C.localAlign` gives an automatic array of 16 bytes or
  more 16-byte alignment (the SysV x86-64 rule, GCC's behaviour there);
  and a call to a variadic function one of our units defines
  (`CallStep.internalVa`, in the same unit or another) asks the target's `va_list` to be System V's
  (`Target.vaList = .sysvX86_64`, which both x86-64 profiles have), so
  on a target with another layout (AAPCS64's) such a call, which C17
  6.5.2.2 and 7.16.1.1 define, is outside the domain (no rule,
  `C.VaCallOut`); calls to foreign functions (`CallStep.external`) do
  not ask it; and `C.fltFmt` gives AArch64's binary128 `long double`
  no format, so `C.scalarSize` none, and a unit that defines a `long
  double` global object, or declares and uses one (only its address,
  say, which C17 6.5.3.2 allows), fails the link premise
  (`C.Linked.WF.objTypes` and `defTypes`, which ask it of the linked
  global objects only, a block-scope `static` included, which the
  frontend makes a global), as x86-64 Linux's x87 one does. The link
  premise covers global objects only: on these targets (x86-64 Linux's
  x87 format, AArch64's binary128; not `x86_64_linux_ldbl64`, whose
  `long double` has a size), an automatic `long double` object
  (`int f(void) { long double x; return &x != 0; }`) never enters
  `C.Linked.WF.objTypes`. It is excluded by the source semantics
  instead: entering its block has no step, since allocating it needs a
  known size (`AllocLocals`) and `Step.blockUB` applies only when every
  object's size is known, so the program is outside the semantics'
  domain there; and it is outside the compiler's intake (`Slice`, which
  refuses the type). A statement instantiated at
  `Target.aarch64_linux` is not a claim of AArch64 conformance of the
  source semantics;
- the acceptance predicates: `Slice` (sizes from
  `x86_64_linux.intLayout`, `objSize`, `objAlign` and `subobject` at
  `x86_64_linux`, `targetName`), `Typed` (`T := x86_64_linux`, the
  integer conversions), `Bounds` (`objSize` at `x86_64_linux`; the
  `2 ^ 47` rationale);
- the spike's `Spike/Lang.lean` and `Spike/Mem.lean`, still in the
  specification for the milestone-2 machine's `Event` and `Access`
  (`Machine.lean`'s `lts`, `Link.lean`); the main theorems' machine,
  `Open.lts`, has its own events (`Abi.X64Event`).
The register-level ABI (`argRegs`, six integer arguments, the
callee-saved registers) is in the x86-64 instance, where it belongs.

**The linked source the refinement statements read**
(docs/design/COMMONS.md, section 3). `RefinesAt`, `NoStuckStatement`
and `SafeAt` read the units as the link resolves them, `srcAt T units
foreign`: `srcJ`, with each common definition of a name a foreign
regular definition provides (`overriddenCommons`) made a retained
declaration (`C.Linked.overrideCommons`), so that a foreign `int *p =
&x;` our code dereferences reads the environment's `x` (C17 6.6p9,
6.5.3.2p4). `SrcAtTests.g_returns_seven` shows that read at source
level, from a pointer the startup state already holds with its
provenance (a `.frag` of the retained `x`'s block); rebuilding such a
pointer from the loaded address's `.int` bytes is the startup path
through `ImageMem`, which that test does not exercise. Their premise is `(srcAt T
units foreign).WF`, with no lemma that the rewrite preserves the units'
own well-formedness: it need not, as when another unit's used hidden
declaration names the object that is now the environment's
(`C.Linked.WF.visDef`; `SrcAtTests.hidden_srcAt_not_WF`). A retained
declaration (`C.Linked.retained`, set only by the two rewrites) keeps
its symbol (`C.unitSyms`) though no unit uses it. When the environment
owns its object (the `srcAt` rewrite) and the declaration is sized, the
object stays in the interface (`Open.objsOf`, `Iface.objs`); one that
another unit's definition shadows (the `srcJ` rewrite) has no
`Iface.objs` entry, since that unit defines the object. A retained
declaration with a volatile part (`C.hasVolatile`) is selected for a
volatile range (`Open.volsOf`), which has a row only when `C.objSize`
gives its type a size; an ordinary `int` has none. The link premise `LinkedFrom`
names the common bases (`Link.linkWith commons`) and the foreign
components that `srcAt` reads. For the compiler's units, which have no
common definition, `srcAt` is `srcOf` (`srcAt_eq_srcOf`); the proofs
read the link with commons directly, for any foreign components, their
commons included (`Proof.Emit.LinkOut`).

**No unexpected stuck states.** `Refines` alone would let a stuck machine
state be matched by a stuck source state. `spike_no_stuck`
(`VerifiedCC/Spike/EndToEnd.lean:177`), under exactly the hypotheses of
`spike_correct`, says that every machine behaviour is permitted by a
source behaviour that is not `.stuck`, so a machine behaviour `.stuck tr`
is possible only after a prefix of `tr` after which the source reaches UB
or the environment breaks its contract. It rests on source progress
(`Spike.no_stuck`, `VerifiedCC/Spike/Progress.lean:836`): from a
well-formed initial memory (`Mem.WF`, implied by `InitRel`) the source
semantics never gets stuck. Nothing new is trusted: the statement is about
the same semantics.

**Totality's domain.** (Totality is proved for any schedule whose
passes meet the contract and x86-64's `Opt.X64Keeps`:
docs/design/OPT.md, section 2.4.) `TotalStatement compile Accepted`
(`VerifiedCCSpec/Correctness.lean`) says that `compile` succeeds on every
unit satisfying `Accepted`, under options satisfying `Opts.TagOk`, and
that the objects of linked such units link (*Totality's link conjunct*,
below). The
proved form is `TotalIntakeStatement compileObj`, with
`TotalIntakeStatement compile := TotalStatement compile (fun p => Intake p
∧ Bounds p ∧ Names p)`: the frontend intake, plus two decidable source predicates
that are implementation limits, stated without the compiler
(`docs/C-SEMANTICS.md`, *Implementation limits of totality*):
`Frontend.Bounds` (22 INTEGER and eight SSE parameters, counted apart,
`Slice.sseTy`, per defined function, per declaration
the unit uses and per call's function type, a variadic call's arguments being bounded by the trusted
slice check instead, `Slice.checkVaArgs`, at most 22 INTEGER ones, six in
registers and 16 on the stack, `Slice.maxCallArgs`, and eight SSE ones,
`Slice.maxSseArgs`; objects below
`2 ^ 62` bytes, every global's alignment a positive power of two) and `Frontend.Names` (symbols, other than the unit's string
literals' `.str.owner.N`, which `Slice.stringsOk` checks, are ASCII identifiers,
neither `_GLOBAL_OFFSET_TABLE_` nor `__vcc_…`, C17 7.1.3, or a
block-scope static object's `name.owner.N`, its identifier taken by
`Names.nameOk` and not `str`, the owner an identifier and `N` decimal
(`Slice.ownedTail`; the frontend numbers its generated symbols within
their owner, lean-c-frontend#405); no two
entities of a unit share a symbol). The `str` exclusion is a limit of
the labels, not of C: a static `str.f.N` of a unit whose tag is `t.`
would have the label `t..str.f.N` of a string literal of the unit tagged
`t`, and `Opts.TagOk` allows both tags. Both are trusted: a weaker
predicate would make the theorem stronger, a stronger one would leave
programs out unnoticed, so they are written to be read, tested
(`tests/lean/IntakeTests.lean`, `names_*`, `bounds_*`) and
mutation-checked. `lower` rejects a unit failing either, with their
reasons (`Compile/Lower.lean`, `sourceRejections`), through the intake's
one decision `Compile.sourceCheck`, which the driver's `-fsyntax-only`
calls too and which accepts exactly the units of
`TotalIntakeStatement` (`Main.sourceCheck_ok_iff`).

**Totality's link conjunct** (decision 53, item 2; with commons,
docs/design/COMMONS.md, section 3, ledger 186). `TotalStatement`'s
second conjunct says that units each satisfying `Accepted`, with unit
tags satisfying `Opts.TagOk` and distinct from each other, that link as
C units under the common rule (`(srcJ Target.x86_64_linux units).WF`,
at the x86-64 Linux target the statement fixes: `srcOf`, with each
common definition of a name another unit defines strongly made a
retained declaration, `C.Linked.dropShadowedCommons`), compile together
(`units.mapM compile = .ok objs`) to objects such that:
- each object contributes to symbol resolution exactly what its source
  unit does (`o.contributions.Perm (sourceContributions units i)`, as a
  multiset: a strong contribution per external function or object
  definition, a common request of the source's size and alignment per
  common definition, `GlobalVar.isCommonDef`, and nothing per
  declaration; C17 6.9.1 for function definitions and 6.9.2p1-2 for the
  classification of object definitions, J.5.11 for common definitions
  as an extension, and the GNU/ELF common model for the request's size,
  alignment and binding), so a compiler that dropped an
  unreferenced `int counter;`, or marked a function as an object, fails
  it (PR #234's sixth review);
- they link with the model's link with commons, for either link profile
  `prof` (`Link.Profile`, an executable or a shared object:
  `Link.linkWith commons (placedComps objs bases ++ foreign) envRet prof
  = .ok L`), with any foreign components fit for them (`ForeignFor
  units foreign commons envRet prof`), at any placement apart from them
  with any common bases (`Placed objs bases commons foreign`), and the
  link exports exactly the functions of external linkage the units
  define (`∀ n, n ∈ L.exported ↔ n ∈ definedFuns units`; PR #234's
  fourth review, the coordinator's ruling (B)): a compiler that marked
  its functions as objects would still link, but export none;
- the objects of distinct interface names lie apart (`ObjectsApart L
  (need units) (interfaceNames units)`): their need extents, at the
  addresses the link gives the names, are disjoint;
- every interface name (`interfaceNames`: a symbol of external linkage
  a unit defines, or declares and uses) has a need (`need`: code, or
  storage of the largest complete declared size, the largest declared
  alignment, and whether some unit may modify it), resolves in the link
  (`L.resolution`) as static linking resolves it among the inputs
  (`expectedResolution` of `inputContributions`: the unique strong
  definition, else the merged storage of the commons, else the first
  weak definition), and the link realises that resolution, meeting the
  need (`RealizesStorageOrCode`: a regular provider's own input
  definition fits the need, `ProviderFits`, at a label of the name in a
  piece its component placed; common storage is the linker's `.bss`
  allocation at its base, labelled by the name only, of the largest
  requested size), at the symbol's value (`SymbolValue`: exactly one
  label directive of the name, at that address).
Its premises are statement text, trusted the way `Accepted`
is: a stronger premise makes the conjunct weaker. `ForeignFor` is stated
of the source units and of the link model, never of the compiled
objects, so that no compiler can make it unsatisfiable by its choice of
labels. `Placed` reads the compiled objects' sections (their number and
sizes), and the theorem does not say that a placement exists (*Known
weakness of the link conjunct*, below). The conjunct is about the
model's resolution by name: it asks of a foreign definition its name,
binding and form, a function's arity, a writable object's section and,
for an interface name it provides, the kind, extent, alignment and
writability of its input definition (`ProviderFits`), not a type
compatible with the units' declarations (C17 6.2.7p2; a foreign
definition `int f(float *)` satisfies a unit's call through its
declaration `int f(int *)` here). No model
input carries a foreign definition's C type: the refinement theorem's
boundary (`Open.Iface`) models the ABI slots and object layout of the
units' own declarations, not C17 compatibility (`int f(int *)` and
`int f(float *)` have the same slots). And the symbols it asks
foreign definitions of are those the frontend's elaborated program uses
(`C.usedSyms`): an operand that constant folding drops (`b` in
`1 ? &a : &b`) asks none, though C17 6.9p5 asks the program for one.
Both make the conjunct stronger, not weaker. The same folding hides an
internal reference from the units' own linking check: for `static int
missing(void); int x = 1 ? 0 : missing();` the flattened initializer
does not mention `missing`, so `C.Linked.WF.localDef` does not ask its
definition, though C17 6.9p3 does (a constraint, which GCC diagnoses in
pedantic C17): such a unit is inside the totality domain. The units' own linking
conditions, a premise, are the model's well-formedness check
(`C.Linked.WF`), not a complete C17 link check. It compares the
types of a name's declarations only among the symbols the units define
or use (`Linked.syms`), so `extern int x;` in one unit and `extern long
x;` in another, with `x` unused, pass, though C17 6.2.2p2 and 6.2.7p2 ask
compatible types. Its name guard (`Linked.WF.noreturnNames`) compares
every function declaration with external linkage, used or not: an unused `_Noreturn int f(void);`
in one unit and an unused `int r(void) __asm__("f");` in another fail
it. And it compares alignments by divisibility
(`Linked.WF.alignDef`), not the specifiers C17 6.7.5p8 asks to be
equivalent, so `_Alignas(16) int g[6] = {1};` with `extern
_Alignas(4) int g[6];` in another unit passes the intake and the link
check: inside the totality domain (docs/C-SEMANTICS.md, the note on
alignment specifiers across units). The premises:
- `Placed`: one base per object and per section, each a multiple of
  its section's alignment (as the refinement statements' `LinkedFrom`
  asks; the driver's `LinkCheck.alignErrors` checks it, `Link.linkWith`
  does not); exactly one base for each name the components resolve to
  common storage (`Link.commonResolved`), a multiple of the allocation's
  alignment (the largest requested), and none for any other name
  (`LinkError.commonBase`); and every two pieces of the link (the
  objects' sections, the foreign pieces and the common allocations'
  pieces, `commonPiecesOf`, in `Link.linkWith`'s order) apart and in
  section order, all below `2 ^ 47` (`Link.Linked.wfErrors`' `layout`
  and `tooHigh`). `Apart p q` reads `p` as the piece earlier in the
  link's list, which the linker's stable sort places first at equal
  bases (so input order breaks ties between equal bases), so it implies
  what the `layout` check asks (which compares the section ranks of
  adjacent pieces of one loaded object, equal `Piece.image`; that each
  object's pieces form one run is `Linked.imageErrors`, in `LinkLoaded`).
- `ForeignFor`, one field per check of `Link.linkWith` on foreign code
  (or several for one, as for `duplicateLabel`), each named in its
  docstring, and two (`providerFits`, `providersApart`) for what the
  conclusion's provider fit and disjointness ask. Where a check reads
  the link after resolution, so does its field: it reads the combined
  resolution of the units' contributions and the foreign components'
  (`inputContributions`, `expectedResolution`, `keepsLabel`,
  `foreignWinner`), which is the link's, the units' objects contributing
  what their source does. The fields: the foreign components are
  foreign; they define, by a strong, weak or common definition, every
  symbol of external linkage the units declare and use and do not
  define (`defines`, over `foreignSyms`: `undefinedRef`); at most one
  strong definition of each name among the units' contributions and the
  foreign components' together (`oneStrong`: `multiplyDefined`); every
  foreign common definition, preempted and merged ones included, valid
  (`commonValid`, `SymDef.commonValid`: an object, strong, of positive
  size and a positive power-of-two alignment, naming no label of its
  component: `badCommon`); every regular foreign definition, losers
  included, names a label of its component (`defLabels`:
  `defNotLabel`); a foreign component has at most one label of each
  name it defines (`oneLabel`), and a foreign label that is a name the
  units define is the label of a regular definition of its component, so
  the combined resolution decides whether it survives (`definedLabels`);
  the surviving foreign labels (`keptLabels`) and the common
  allocations' labels are distinct (`labelsNodup`), and neither a
  surviving label nor the name of any foreign definition, a common one
  included, is in the compiler's namespace (`labelsApart`, `defsApart`:
  `Reserved`; a foreign `.comm u1.slot,4,4` makes a label of that name
  when common storage wins it) (all `duplicateLabel`); for an
  executable, the environment's return label, no name the units define,
  a surviving label of a foreign `.text` piece (`envRetLabel`:
  `envRet`); opaque pieces of labels and `Link.blank` bytes only
  (`opaqueDirs`: `notOpaque`, and so `content` and `modifier`);
  surviving labels of objects the units may modify (`writableNames`) in
  `.data` or `.bss` (`writable`: `readOnlyObject`); the provider of each
  interface name fits the source's need (`providerFits`, `ProviderFor`:
  a foreign regular provider's input definition, on its own size and
  not the output symbol's, at a label of the name in one of its
  component's pieces, `ProviderFits`; for common storage, a storage need
  of no more bytes than the largest request and an alignment dividing
  the largest requested); the need extents of distinct interface names
  with foreign regular providers are disjoint (`providersApart`, at the
  providers' labels, `ForeignAt`); and two of the link model's own
  checks, `arity` (a foreign function that wins the combined resolution
  has, if it has arity metadata, `SymDef.arity`, at most six; one
  without metadata is unconstrained here. For a checked image
  `ImageCheck.modelWith` sets that metadata to the declared contract's
  INTEGER count, `ImageCheck.ForeignFn`, of a variadic prototype its
  fixed parameters', those the prototype specifies) and `hasArity` (a
  foreign function that wins the combined resolution of a name the units
  refer to and do not define gives its arity: `noArity`). The
  conjunct over `Link.link` that this replaces asked only weak foreign
  definitions of a name the units define (`weakOfDefined`): `oneStrong`
  now counts the units' strong contributions with the foreign ones, so
  it refuses a strong foreign definition of a name a unit also defines
  strongly, as `weakOfDefined` did, and admits a weak or common one. A
  unit's common request is not a strong contribution, so a strong
  foreign definition beside it is admitted: that is the override case
  that `srcAt` resolves (`C.Linked.overrideCommons`). Compiled units may
  have common definitions (the intake's one refusal specific to them is
  of a `const` type, `slice.const-common`): the refusal covers every
  name they define strongly. A strong foreign definition of a name they
  leave common passes `oneStrong` when it is the one strong
  contribution; `ProviderFor`, a premise of totality, may still exclude
  the link from totality's domain (a winner too small for the source's
  object, though `Link.linkWith` succeeds), and when it wins it is the
  override case, which the linked-image check refuses
  (`ImageCommons.overrideProblems`, a completeness limit,
  docs/COMPLETENESS.md). A function's arity is metadata: the count of its
  prototype's INTEGER-class parameters (pointers among them; SSE ones are
  counted apart), for a variadic one (`printf`) of its fixed parameters
  only, not the arguments a call passes (since issue #687, `Abi.AbiMatch` relates those;
  a call of `printf` may pass 22). The open boundary (`Open.Boundary`) no longer reads
  arities since PR C2c (decision 50: calls are matched through
  `Abi.AbiMatch`). The loader assumption still does, through
  `Open.LinkLoaded.link`'s `X64.Loaded`: `X64.Boundary`'s `arity` (at most
  six, which the link's `arity` check gives) and its legacy `extInj` (two
  externs with arity metadata at one address are one, which the image
  check's `boundaryProblems` verifies), until their removal from the
  open path (#552). The link's two arity gates and Theorem 1's fields
  that mirror them are removed together in PR C3, with their own
  statement change (the coordinator's ruling Q2:a). Four fields are stricter than their
  checks: `defsApart` keeps every foreign definition, a common one
  included, out of the namespace (`Reserved`) whether or not a label of
  that name survives, where the check refuses only an actual duplicate
  label (a foreign-only `.comm .Lvslot,4,4` with a valid base and no
  duplicate label links, even with no compiled unit, but `defsApart`
  refuses it); `labelsApart` keeps every surviving foreign label out of the
  whole namespace (`Reserved`), where the check refuses only an actual
  duplicate (a foreign `.Lvunused` that no unit emits links), so the
  namespace stays the compiler's whatever it emits; `opaqueDirs` asks labels of size zero (the check takes any
  size; a restriction of the representation, `Link.opaquePiece`, that
  the proof relies on), and `writable` asks `.data` or `.bss` of a
  writable foreign object's section, where the check asks only that
  its whole extent lie outside every loaded object's `.rodata` range
  (`Linked.readOnlyObjects`; so it takes, say, such an object in a
  `.text` piece outside those ranges, and skips the check in a link
  with no `.rodata`). And `defines` and `hasArity` read the source's
  uses (`foreignSyms`), not the objects' references, which the checks
  read: for `extern void g(void); int f(void) { return 0; g(); }` the
  object refers to no `g`, and the model links without one, but
  `defines` asks a definition of `g` (and `hasArity` its arity, if it is
  a function).
- `Reserved units l`: `l` starts with `.Lv`, with one of
  `__vcc_text.Lv`, `__vcc_rodata.Lv`, `__vcc_data.Lv`, `__vcc_bss.Lv`,
  or with a unit's tag and a dot. No C identifier is in it, since
  each of its labels holds a dot (C17 7.1.3's reservation of the double
  underscore would not by itself keep `__vcc_…` from having external
  linkage), but avoiding it is a requirement on the foreign
  components, not a consequence of C17: `.L` is only the GNU
  assembler's local-label convention (`as -L` keeps such labels, and
  `.globl` can export one), and another compiler's
  local symbols (GCC's `u1.0` for a block-scope `static int u1`) may
  fall in it, and the components must leave them out. The rest of `__vcc_` is not
  reserved, so the driver's own startup code may define
  `__vcc_env_ret`: this refines the coordinator's ruling, which
  reserved all of `__vcc_` (PR #234's first review). `Main.Links.Setting.label_in` proves that every
  label the compiled units emit is `Reserved` or a name the units
  define.

`Main/Links.lean` proves the conjunct from the first one
(`Links.total_of_compiles`): the compiled units satisfy what
`Main/LinkOk.lean`'s `link_ok`, the combinatorics of `Link.linkWith`'s
checks for any foreign components (their commons included), asks of
our components (`Links.Setting.oursOk`); the resolution, realiser and
`SymbolValue` clauses are `LinkOk.realise`, `ObjectsApart` is
`LinkOk.objects_apart`, and the contribution clause is
`Links.Setting.contribs_perm`. The compiler admits common definitions
that meet the slice's checks of a global (its one refusal specific to
them is of a `const` type, `slice.const-common`):
the proof takes the units under the common rule (`Links.Setting.wf`,
`(srcJ Target.x86_64_linux units).WF`), and each unit's common
definition contributes a common request, one for one
(`Links.Setting.contribs_perm`), which is valid (`OursOk.commonOk`) and
of no fewer bytes than the source's storage need (`OursOk.commonNeed`);
`ProviderFor` asks the merged allocation's alignment (the largest of the
requests') to be a multiple of the source's need, the model checks the
common base given against that merged alignment, and the image check checks the placement in the image
(and an admissible PIE bias). The proof reads `Link.linkWith` directly, not through its
agreement with `Link.link`. What it leaves
out: the conjunct is about the model's linker, not the system linker
(`ld`) or the loader, which stay trusted as before; it asks nothing of
the foreign components' code beyond the link model's checks (their
behaviour is the environment's, `C.EnvSpec`); and units with two equal
tags, or that do not link as C units, are outside it.

**Known weakness of the link conjunct** (PR #234's first review).
`Placed` is a premise about the compiled objects' own sections: their
number per object (one base each) and their sizes (every piece ends at
or below `2 ^ 47`). A compiler whose objects had sections too large to
place below `2 ^ 47` would satisfy the conclusions `Placed` guards
vacuously; it would still have to compile every accepted unit and give
objects whose contributions are their source units' (the conjunct's
first two parts). The units'
own limits (`Frontend.Bounds`: objects below `2 ^ 62` bytes) do not
bound the sections below `2 ^ 47`, so the statement has no placement
independent of the compiler to offer instead: a unit with an object
larger than the address space links at no placement, whatever the
compiler. The conjunct says the objects link at every placement that
fits them; that the compiler's sections are no larger than the units'
code and data need is not stated. Nor does the conjunct say that the
linked image is usable: `Link.linkWith` accepts an object whose functions
are all opaque bytes, and still exports them, though such an image
fails the refinement theorem's loader assumption (`X64.Boundary.entryFetch`,
through `Link.LinkLoaded`'s `loaded`: every exported label at a
fetchable instruction). That the compiled units' exported functions are
fetchable is established by neither theorem: Theorem 1 does not state
it, and the refinement theorem assumes it of the link's exported labels
(the open semantics' own entry list, `Iface.entries` with
`Open.Boundary.entryFetch`, is gone since PR C2c: a call in is by
address), so a Theorem 1 link of opaque bodies may fail
Theorem 2's premises (the coordinator's ruling on PR #234's third and
fourth reviews leaves it out of Theorem 1). For each interface name
the conjunct now states what realises it (docs/design/COMMONS.md,
section 3; `RealizesStorageOrCode`, `ProviderFits`), in one of three
ways. Regular storage: the input definition the name resolves to, ours
included, is an object row whose recorded size (`SymDef.size`) is at
least the source's size, and whose whole recorded extent, from its
label's address, lies inside the piece holding the label, at an address
aligned to the source's alignment, in a `.data` or `.bss` piece (or
`.rodata` when no unit may modify it); a row of size eight with only
four bytes of its piece past the label does not fit even a four-byte
need. Common storage:
the linker's generated `.bss` allocation at its aligned base, labelled
by the name only, whose first piece meets the storage need (when our
units contribute the common, that piece is our source extent and the
rest the foreign tail). Code: a function's input definition whose label
is inside a `.text` piece, below the piece's exclusive end; no function
byte extent is asked. The need extents of distinct interface names are
disjoint (`ObjectsApart`). It still does
not say that such an extent holds the object's contents, nor anything
of an object of internal linkage or a string literal (no interface
name), and the refinement theorem does not assume it either: `ImageMem`
compares a source block's bytes with the loaded image only for the
environment's blocks, and `Open.LinkLoaded` checks the loader's state
against the pieces there are. Those extents and contents are an
outstanding obligation that no statement asks yet: issue #255 (PR
#234's fifth and sixth reviews; findings about other extents or
contents of the compiled image go there). What Theorem 1 also says is
that the objects contribute exactly what the source units do, so the
link resolves each name as static linking resolves the source's
definitions.

**The floats slice's flag** (floats PR 3b-1; pinned on by #692's S3b).
The intake's checks take a flag: `Slice.checkAt (floats : Bool)` and
`Typed.checkAt (floats : Bool)`, with `Slice.InSliceAt` and
`Frontend.TypedAt` (beside `Frontend.Typed`). With it they also admit
floating scalars (docs/design/FLOATS.md, *Status (floats PR 3b-1)*).
The names every statement uses, `Slice.check`, `Typed.check`, `InSlice`
and `Typed`, are the language the compiler accepts, defined as the `true`
instances: the pin lives in the two definitions `Slice.check := checkAt
true` and `Typed.check := checkAt true`, which are what to read to know
whether floats are in the accepted language. They are: `float` and
`double` objects, parameters and results, with the slice's qualifiers
in the elaborated AST (`const` or `restrict`, never `volatile`, since
#870; a `volatile double` object is `slice.type`), with their
arithmetic, comparisons, conversions, truth values, compound assignments
and increments, and calls passing them, at most 22 arguments of class
INTEGER and 8 of class SSE, counted apart (`Bounds.tooMany`,
`Slice.checkVaArgs`), a variadic call's trailing `double` arguments
among them since #868 (`Slice.checkVaArgTy`). Outside it even so: `long double` values and
standalone objects (a member that only occupies storage, used through
`sizeof`, stays in), `volatile` floating types (#1004; since #870
`const` and `restrict` ones are in, with the slice's qualifiers,
`Slice.sliceQuals`), the run-time floating
builtin nodes (`__builtin_fabs`, `__builtin_sqrt`; the library's `fabs`
and `sqrt` from `<math.h>` are ordinary external calls), and, of a unit the frontend
elaborates, a file-scope `#pragma STDC FENV_ACCESS` (`slice.fenv`) and
any pragma in a function body (`slice.pragma`). Inside it: since #869,
arrays of `float` and `double`, to any depth, and pointers
to them (`Slice.Ty.flt`, only a pointer's target or an array's element:
`QualType.object?`, `QualType.elem?`), with their element accesses, and
a structure's or a union's floating array member, defined, initialised
and subscripted (`struct S { double a[2]; } s = {{1.0, 2.0}};`, then
`s.a[0]`; an automatic initialisation whose path meets an array of
arrays is refused, `slice.init`, as for any element type,
`Slice.rowsOnPath`). These types are flag-independent, so the integer
slice (`checkAt false`) admits them too, as storage and addresses
only: every floating value needs the flag (`Typed.nodeF`), and so does
every floating element's designator, even under `&` (`Slice.checkExpr`
checks it with `checkObjTy`): `&a[1]` and `&*p` are refused there, `a + 1`
and `p` admitted. And, when
the frontend elaborates it,
a file-scope `#pragma STDC FENV_ROUND` with `FE_TONEAREST` or
`FE_DYNAMIC`, both leaving the default rounding. The frontend itself
rejects the other directions, and `FE_TONEAREST` while `FENV_ACCESS ON`
is in effect, in either order (`unsupported.pragma`); `FE_DYNAMIC` with
`FENV_ACCESS ON` elaborates, and the slice then refuses the
`FENV_ACCESS` directive (`slice.fenv`). The two pins
are not redundant: `Slice.check` alone would admit floating objects that
no typing fact sees, such as an unused `float g = 1.0f;` (`Typed` checks
a global's size, not its type, and `Lower.unit` copies its flattened
bytes), and `Typed.check` alone would leave every unit that needs the
floats slice refused by `Slice.check`; `Compile.sourceCheck` runs both, and the compiler
lowers at the same flag (`lower` is `Lower.unit … true`,
`Proof.Lower.lowerAt_true`). The mutation `fl3b-slice-pin` sets
`Slice.check` back to `checkAt false`, killed by
`IntakeTests.float_unit_rejected`, and `fl3b-typed-pin` does so for
`Typed.check`, killed by `LowerTests.typed_check_pin`. The `false` arms
stay in the statements' dependencies (through `checkAt`), but the pinned
checks never take them; they are the integer slice the tests compare
against.

**Definitions the ABI relation covers** (decision 50, PR C1; a trusted
narrowing of `InSlice`). `Slice.checkAt` rejects every function
definition whose named-parameter type (`Slice.namedType`, its own type
for a definition that is not variadic) `C.DefCovered` (with
`Target.x86_64_linux` and the unit's composite and enum tables) does
not cover, with the id `slice.abi` (`Slice.checkCovered`). The
predicate is `DefCovered` itself, not an approximation of it, so the
two cannot drift apart. The environment may call a shared definition
that `CallInTarget` selects, and the C semantics makes a call in to an
uncovered one the environment's violation
(`callInUncovered`), so the compiled code's behaviour there would be
unconstrained. Most of what `DefCovered` excludes the slice already
rejects; what it adds in practice is a `va_list` parameter. A
variadic definition, which the slice admits since varargs-defs PR 1a,
is checked at its named-parameter type (`Slice.namedType`: the type
without its `...`), so its named parameters and result must be covered
as any definition's; `DefCovered` itself (`C/AbiDomain.lean`, which the
statements reach) is unchanged and excludes every variadic type. The
two differ only on variadic definitions, which no call in can enter
(*Foreign calls into variadic definitions*, below). The
correctness proofs read `DefCovered` from `InSlice` for the definitions
that are not variadic (`defCovered`, `DefOKAt.covered_src` take
`d.type.variadic = false`); for a variadic one `InSlice` gives `DefCovered`
of its named-parameter type. Mutants
`c1-slice-abi` and `c1-slice-abi-unchecked`, killed by
`IntakeTests.valist_param_rejected` and `valist_param_check`.

**Totality against the frontend's `WellTyped`** (PLAN.md, *Totality*;
PR 21's fourth review). `TotalWTStatement compile := TotalStatement compile (fun p =>
WellTyped x86_64_linux p ∧ InSlice p ∧ Bounds p ∧ Names p)` states it
for the pinned frontend's judgement (`LeanCFrontend.Check.WellTyped`), and
`Main.compile_total_wt` proves it (issue #28; as all of totality, for
any schedule whose passes meet the contract and `Opt.X64Keeps`,
docs/design/OPT.md, section 2.4): it follows from
`TotalIntakeStatement` with `WellTyped ∧ InSlice → Typed ∧ Scoped`
(`Proof.WellTyped.typed_of`, `scoped_of_wt`, below), which needs
neither `Bounds` nor `Names`. The one conjunct of `Typed` the judgement
cannot give, every global's power-of-two alignment (`WellTyped` says
nothing of alignments), is now `Bounds`'s (`bounds.align`). The parts
(issue #28): `WellTyped ∧ InSlice → Typed`
(`Proof.WellTyped.typed_of`). The conjuncts of `Typed` about the unit as
a whole (`typed_of_funcs`: distinct symbols, positive sizes of the
objects it defines or uses, the prototypes, or for `T f();` the absence
of a parameter list and an ellipsis, and slice signatures of the
declarations it uses) come from `WellTyped` and `InSlice`; the facts of
each function definition (`Typed.func`, `func_of`) from its
`FunctionBodyWT` and the slice's checks of it: the objects' types, sizes
and alignments from `Slice.checkLocal` and `Slice.checkCompObj`
(`local_ok`), each parameter's `sliceV?` and floating types, its
prototype's, from the judgement's `ParamsOK` (`param_ok`), or, for a definition
without a prototype (of any linkage), its parameters' declared types (`Slice.defType`;
the slice refuses a parameter whose passed type, the promoted one, is
another), the body's
statements (`stmt_of`), the objects they name being in scope
(`scoped_of`), `break` and `continue` inside their loops and `switch`es
(`jumps_of`), and the labels and `goto`s (`labelsOk_of`). The facts of an
expression (`ExprWT`) of a function of the unit that passes the slice's
checks and refers only to the unit's used symbols (`Proof.WellTyped.SOk`)
are `Typed.expr` of a value, `Typed.lvalue` of a designator
(`Proof.WellTyped.res_expr`), and `Typed.expr` of one whose value is
discarded (`res_disc`; `__builtin_memcpy` is admitted only there). A
call's direct callee, which is not an expression the slice checks on its
own (`Slice.checkCallee`), is a case of the call's: it is compatible
with the unit's declaration, `C.funCompat`, from the judgement's
`Compatible` when the declaration and the call's type both have a
prototype, and otherwise, for a direct call without a prototype of a
definition of the unit, or one with no argument of a declaration without
a prototype (`Slice.unprotoDeclOk`), from `Slice.unprotoCallOk`
(`Slice.unprotoCall_compat`; `res_call`). An initialisation step's subobject
(`C.subobject`) is the one the judgement types (`pathType`), and has no
volatile part, as no structure or union of the slice has one at any
depth (`initStep_of`). A string step (`InitStep.string path units
count`, an array initialised from a literal, PR #226) widens the
predicates under `NoStuckStatement`, `TotalIntakeStatement` and
`TotalWTStatement` (`InSlice`, `Typed.initStep`; their golden files in
`tests/statement-deps` were regenerated). Three parts, separately.
The frontend elaborates the literal and the destination type: it
chooses `units` (the literal's code units with its terminating null
last, C17 6.4.5p6, or fewer under its permissive truncation of an
overlong literal) and `count` (`char s[2] = "ab"` gives `units = [97,
98, 0]`, `count = 2`, no null copied); for its check of the literal's
prefix against the element type see `LeanCFrontend.Elab.stringInitFor?`.
The AST carries no prefix, so that the prefix suits the element type
(6.7.9p14, p15) is an obligation of the elaboration,
relating the C source to the AST the theorems are about. For the judgement's check on the AST see
`StringStepOK`; for what the slice adds see `Slice.strArrOk` and
`Slice.compInitStep`; for the rule see `C.Step.initString`; for the
facts the proofs take see `Typed.initStep` and `Typed.strStep_facts`. `Scoped` follows from `Typed` and `InSlice`
(`Proof.WellTyped.scoped_of_typed`, so `scoped_of_wt` from `WellTyped`):
its scoping is `Typed.func`'s `stmtScoped`, and the slice admits an
integer conversion kind only between integer types (`Slice.checkConv`),
so none converts a pointer (`convOk_of`). `scN` also checks the operands
of the atomic operations (A5-3), which the slice refuses
(`slice.atomic`, `Slice.ExprNode.forbidden?`), so `scoped_of_typed` does
not reach them; `Typed` at `atom := true` types them, and its proofs
take their operands' scoping from `scN`. On the notion of "used" (part 2 of
the issue), the coverage is one way: `Slice` checks the declarations its
own references reach, and those references include `C.usedSyms`, the
notion `Typed` and the lowering use (`SliceRefs.used_refs`, an
inclusion, for a unit in the slice: on a refused unit the slice's walk
may stop at an unsupported expression before reaching its operands).
The converse fails and need not hold: in `extern int g; _Bool b = &g;`
the slice sees `g` in the typed initializer, but the flattened
initializer is the byte `1`, so the lowered unit has no reference to
`g` and `g` is not in `C.usedSyms` (C still uses `g`, and C17 6.9p5
still asks for its definition somewhere in the program); the slice
then checks a declaration the lowering does not reference, which only
refuses more. The judgement admits an lvalue whose value is
discarded without its lvalue conversion (an expression statement, a
`for` loop's first or third clause, a comma's left operand), which `Typed` has
no rule for; the slice refuses it (`[slice.discarded-lvalue]`), and three
more forms that `Typed` does not cover (a compound assignment's
conversion kinds and a byte swap's result type, which the judgement
admits, and, defensively, `return e;` with a `void` `e`, which the
judgement refuses too, `StmtWT.retSome`, and the frontend does not give
from source; docs/C-SEMANTICS.md, *Restrictions of the supported
domain*; lean-c-frontend#138).

**Callers of the AST API check `WellTyped` first** (PR #69, Codex round
1). The theorems are about the semantics of the AST they are given, but
that AST stands for a C program only if it satisfies the constraints the
frontend checks: for `switch`, that the controlling expression is
promoted (6.8.4.2p5), that `case` and `default` labels are only inside a
`switch` (6.8.1p2), and that no two `case` values of one `switch` are
equal and there is at most one `default` (6.8.4.2p3). `Typed` checks only
that every `case` value is a value of the controlling type; a hand-built
AST with a stray `case`, duplicate labels or an unpromoted `unsigned
char` controller passes `Compile.sourceCheck` and `Compile.compileUnit`,
and is compiled correctly with respect to the semantics' rules
(`selectCase` takes the first match), but those rules then describe no C
program. The driver runs the frontend's checker
(`LeanCFrontend.Check.checkWellTyped`) on every unit before the intake
(`Driver.frontendSlice`); any other caller of `sourceCheck` or
`compileUnit` must do the same. (TODO, issue #72: check these
constraints in `Typed` itself, so the API boundary enforces them.)

## 1. Lean

- **The Lean kernel**, at the toolchain in `lean-toolchain`
  (`docs/TOOLCHAIN.md`). Lean's own kernel checks every proof as it is
  elaborated.
- **Independent kernels.** `scripts/kernel-check.sh` (nightly) exports
  the full declaration closure of the main theorems (definitions,
  inductives, axioms and the statements themselves) with the toolchain's
  `leanexport`, and checks the export with con-leche (an independent
  checker in Lean), con-ron (con-leche's checker ported to Rust) and Lean's
  own kernel replaying it into a fresh environment. (Through `v4.37.0` it
  used nanoda and lean4lean, which `v4.38.0-rc1` no longer bundles; PLAN.md,
  *Proofs*.) So a proof is trusted if *any one*
  of these kernels is sound and the exporter is faithful; a bug in the
  elaborator-side kernel alone cannot admit a false theorem. The exporter
  itself is trusted (a faithful export is what is checked); the script
  reads the export and checks that each main theorem is a theorem of it. The pinned versions are in `docs/TOOLCHAIN.md`, *Proof
  checkers*; design in `docs/design/HYGIENE.md`.
- **Axioms.** Only the standard three: `propext`, `Classical.choice`
  and `Quot.sound`. `#print axioms VerifiedCC.Spike.EndToEnd.spike_correct`
  lists exactly these. `scripts/audit.sh` checks every tracked module:
  no `sorry`, no declared axiom, transitive axioms only the standard
  three, so no axiom from `native_decide` (one generated per use, which
  from `v4.38.0-rc1` also needs the option `trustEvalAsAxioms`), and no native
  implementation attributes. `scripts/check-axioms.sh` (CI) checks the
  main theorems listed in `scripts/main-theorems.txt` and
  `scripts/main-proved.txt`, and `scripts/kernel-check.sh` refuses any
  other axiom in their exported closure (its own scan of the export
  enforces the three-axiom allowlist; con-leche and con-ron also decline
  non-standard axioms, with exceptions such as an unused `sorryAx`
  declaration).
- **Which list each check reads.** `scripts/main-theorems.txt` (the
  spike's theorems) is read by `check-axioms.sh`, `kernel-check.sh` and
  `statement-deps.sh`. `scripts/main-proved.txt` (the proved milestone-3
  theorems `compile_refines`, `compile_no_stuck`, `compile_safe`, each
  with its statement definition) is read by `check-axioms.sh` and
  `kernel-check.sh` only; `check-axioms.sh` also checks that each one's
  type is, syntactically, its statement constant applied to the compiler
  of `scripts/main-compiler.txt` (`scripts/CheckStatementType.lean`;
  `compile_refines : RefinesStatement Compile.compileObj`), or, for a
  statement that is a `Prop`, the statement constant alone, so that a
  weaker type, or another compiler, cannot be swapped in, and the
  compiler's link to the driver (*The compiler the theorems are about*
  above). With the compiler, as `check-axioms.sh` always runs it, a
  `Prop` statement is taken only if the module that defines it (by the
  environment's module index, not the list's text) is under
  `TrackerTheorems` (the rule is the defining module, not registration
  as a tracker general row);
  every other statement must be a predicate of the compiler, applied to
  it, as before (self-tested both ways). `scripts/main-compiler.txt` is read by `check-axioms.sh`, and
  by `kernel-check.sh` too, which imports the modules of `driver` and
  `exe` and adds the two equations (`driver-eq`, `emit-eq`) to the
  export's declaration roots by name (#110); the equations' text is
  `check-axioms.sh`'s. `scripts/main-statements.txt`
  (the statement definitions, `RefinesStatement` and the others) is read
  by `statement-deps.sh`, which tracks what the statements mean, and by
  `check-axioms.sh`, which cross-checks the lists (PR 21's second review):
  the proved list is not empty, every proved row's statement is in
  `main-statements.txt` (so the statement proved is the one tracked), and
  every statement there is proved or listed in `scripts/main-unproved.txt`
  (intentionally unproved: the schema `TotalStatement`), and then not
  proved, or listed in `scripts/main-external.txt` (a theorem of it in
  another repository, at a pinned commit of this one;
  docs/design/EXTERNAL-PROOFS.md); self-tested. It also lists the
  tracker's general statements, each about the inputs of a program its
  proposition says (a reader reviews which)
  (`scripts/tracker/theorems.toml` rows with `kind = "general"`,
  docs/TRACKER.md, *Theorems*). `scripts/tracker/theorem-proofs.py`
  requires each to be a definition of type `Prop` with no universe
  parameters, declared in the row's `file`, whose value names the row's
  units constant `NAMESPACE.General.units` and its place's generic
  statement (`Common.CSpecOf` first, `Common.MachineSpecOf` second), and
  listed exactly once in `main-statements.txt` with that module (the
  list's grammar is `scripts/list_grammar.py`, which every reader of the
  list runs). The
  units constant is a definition with no universe parameters in the same
  file whose value is, as written, the units of the checked program
  module in link order. The listing is checked on every host; the Lean
  checks are skipped for a row whose program module's check was a SKIP
  there. Being listed, the statement must have a golden file
  (`statement-deps.sh` requires one) and is in the cross-check above; a
  closed `Prop` statement's proof here is a theorem of exactly it, beside
  the compiler's statements in `main-proved.txt`, which check-axioms
  takes only for a statement defined under `TrackerTheorems`. The checker does not
  check where the units occur in the statement, nor any fact form: the
  statement's text is what is trusted. A statement registered in
  `main-external.txt` is
  *checked externally by the tracker* when
  `scripts/tracker/external-check.py`'s record of it is current (the
  theorem's type is exactly the statement, the kernel accepts again its
  declarations outside lvcc and the toolchain, its axioms are within the
  standard three, and the statement's listing in that build is the
  published revision's committed golden file); otherwise (stale, failed or unchecked) it counts as unproved,
  and it is never counted with this repository's own proofs. The check
  builds the other repository, which runs its code: it catches honest
  mistakes and drift, but a hostile external build could forge the
  results it checks (the artifacts, the axioms, the listing), so an
  external theorem is only as trustworthy as the repository that proves
  it.
- **What the statements mean.** Each main theorem's statement is
  committed in `tests/statement-deps/<theorem>.txt` as a fingerprint of
  the theorem's own type (never its proof), followed by the
  constants the statement depends on (its type's transitive closure
  through definitions and inductive types; proofs are not followed), with
  a fingerprint of each one's type and body. A fingerprint is the SHA-256
  digest of a canonical structural encoding (constants by name, universe
  levels, binder info, literals in full; docs/design/HYGIENE.md), not
  Lean's 32-bit `hash Expr`, which collides (PR 10's third review).
  `scripts/statement-deps.sh` (CI) fails when the statement's fingerprint,
  the set or any constant's fingerprint changes (its self-test checks that
  an added hypothesis over the same constants is caught), so a change to what
  a main theorem means cannot land unnoticed: it needs human review, a
  matching change to this file or to `docs/TARGET-SEMANTICS.md` (and
  `docs/C-SEMANTICS.md` once a main theorem mentions the C semantics), and regenerated golden files.
  For `spike_correct` and `spike_no_stuck`, the code generator's entry
  point `Codegen.compile`, which they mention only in the hypothesis
  `compile ... = .ok out`, is listed by name and type only
  (`tests/statement-deps/elided.txt`): they hold of whatever it computes.
  The listing fails if any listed definition uses an elided constant.
  That list is itself under review, since eliding a semantic definition
  would hide it from the check.
- **Native code.** The theorem is about Lean definitions, which the
  kernel evaluates (`decide +kernel`). The compiler executable does not
  run the spike's code generator: since milestone 3 the driver compiles
  every C input with the milestone-3 pipeline `Compile.compileUnit`
  (`Driver/Main.lean`, `compileToAsm`; the milestone-1 placeholder back
  end is removed), compiled natively by Lean. The inventory of native
  primitives reachable from the executable (PLAN.md, *Proofs*) is not
  needed for `spike_correct`; it is owed for the milestone-3 theorems and
  not written yet (see section 6).
- **The embedded AST documents** (`ast_document%`,
  `VerifiedCCSpec/Frontend/Embed.lean`). The contract libraries' header
  units (`VerifiedCCSpec/C/Libc/Glibc/Headers.lean`, #238) and the
  tracker's program modules (`TrackerTheorems/*/Program.lean`) are terms
  that this elaborator builds from an AST document at elaboration time,
  using the frontend's decoder (`Ast.JsonCodec.decodeString`) and freezer
  (`LeanCFrontend.Embed.freezeLit`, `ToExpr`). The kernel checks that each
  term is a well-typed program, not that it is the document's decoding.
  So the decoder and freezer are trusted, and since the header units are
  part of `VerifiedCCSpec`, they are in the specification's trusted
  closure. That each document is the one `lean-cc` records for its source
  on the listed headers is checked by `scripts/libc/headers.py --check`
  (the `libc` area of `tests/run.sh`) and `scripts/tracker/theorem-ast.py
  --check` (the `theorems` area). The files a unit may depend on are
  taken from lean-cc's AST record: `source.reads`, the files its
  preprocessing read, and `source.lookups`, every `__has_include`,
  `__has_include_next` and `__has_embed` lookup with the file it found
  or none (#1482; a `__has_embed` that finds a resource with a parameter
  it does not support makes no read of its own, and its lookup records
  the resource, though an operand of it, a nested query in `limit(...)`,
  may have read one). A found file is held to the rule a read is,
  for both kinds of row: a row of one unit may not read or find a
  fetched record's file, and a unit of a row of several may read or find
  only this repository's files, its row's record's and the host's system
  headers (`units_reads_ok`). An absent lookup is accepted, the record
  keeping it. Both lists are lean-cc's own report of its built-in
  preprocessor (`frontendSliceFull` in `Driver/Frontend.lean`): `reads`
  the successful content reads (`Host.readFile`), `lookups` the distinct
  completed searches of the three operators (`Host.onQuery`, made once
  for each search, whether the host or the contents cache answered it;
  not the individual candidates asked of the host), and they are trusted
  to be complete. The compilers, probes and verifiers the script runs are the
  ones the host's `PATH` selects (`lean-cc`'s host preprocessor `gcc`,
  and `bash` for `bench/fetch.sh`): each child gets only an allowlisted
  environment (`scripts/tracker/childenv.py`: `PATH`, `HOME`,
  `LC_ALL=C` and the few variables that program needs), and
  `fetch.sh` is accepted only with its success output for the record,
  but which programs `PATH` names is a premise about the host, not
  checked.

## 2. Semantics

These definitions give the theorem its meaning, so they are trusted. They
are written to be read.

- **The source semantics (spike).** `VerifiedCCSpec/Spike/Lang.lean` and
  `VerifiedCCSpec/Spike/Mem.lean` (design: `docs/design/MEMORY-SPIKE.md`).
  `Spike.lts fm P genv` is the right-hand side of `spike_correct`. The
  floating-point model `fm : FloatModel` (`Lang.lean:61`) is a parameter,
  so the theorem holds for every model. The source semantics also states
  the environment contracts. An environment step that breaks one is
  `envBad`, and after that any target behaviour is permitted
  (`VerifiedCCSpec/Sem/Behaviour.lean:131`).
- **Behaviours and refinement.** `VerifiedCCSpec/Sem/Behaviour.lean`:
  `Behaves`, `Beh.Improves` (`:131`) and `Refines` (`:138`). A target
  behaviour is permitted if it equals a source behaviour (so a target
  trap, `Beh.trap tr`, needs a source trap after the same trace; a source
  trap need not be matched, as the target may stop earlier by a permitted
  fault such as stack exhaustion), or if it
  extends a trace after which the source reaches UB or `envBad`, or if
  it is a permitted fault after a trace the source can also produce.
  `Beh.Improves` alone also permits a stuck target behaviour
  (`LTS.Stuck`, `:91`) equal to a stuck source behaviour; for the spike,
  `spike_no_stuck` (above) shows that the source never gets stuck, so
  under the hypotheses of `spike_correct` a stuck target behaviour is
  possible only after a prefix of its trace after which the source
  reaches UB or `envBad`.
- **Kraken's x86-64 model**, at the commit pinned in `lakefile.toml`
  and `docs/TOOLCHAIN.md:37`. `Executable.step` is the meaning of every
  instruction of the unit. PLAN.md (*Components*) treats Kraken as
  trusted and differentially fuzzed against Intel SDE. The spike runs no
  such fuzzing of its own. From Kraken `e250fa0b` (PR #66), the packed
  `addps`/`subps` use per-lane `X86Float.F32` arithmetic instead of Lean's
  `Float32`, which changes those semantic fingerprints. Kraken does not
  model MXCSR: SSE results assume round-to-nearest-even, masked exceptions,
  and no DAZ or FTZ, matching the MXCSR premise in PLAN.md (stated for
  the open semantics in *The floating-point environment* below).
- **The target lifting**, documented in `docs/TARGET-SEMANTICS.md`:
  - `VerifiedCCSpec/Target/Lift.lean`, which imports only Kraken's
    target-neutral modules (`Target/Kraken.lean`), not an instruction set.
    `Out` (`:74`) turns Kraken's effect
    trees into outcomes. Every `undefined` choice is a separate outcome
    (`:89`). Access requests are checked against the image's permissions.
    Faults are kept apart from unimplemented instructions.
  - `VerifiedCCSpec/Target/X64/Machine.lean`. The open process: `Image`, the
    permissions `Image.perms` (`:181`: a read or write is permitted
    exactly when every byte of its span is mapped in the memory at the
    start of the step, `SpanMapped` `:170`, and, for a write, none is
    read-only, `Image.SpanWritable`: the `.rodata` hull and the kept
    `PT_GNU_RELRO` ranges; execute permission is
    `Image.canExec` `:164`), the fetch rule (`Fetch`, `:234`), the guard
    rule (`FirstUnmappedInGuard` `:458`, `GuardFault` `:473`, `OnStack`
    `:482`, `StackOp` `:554`, `StackAddr` `:645`, `StackInstrAt` `:676`,
    `ImplicitStackFault` `:711`, `StackFaultAt` `:725`), and the steps
    `Step` (`:741`). A fault outcome that the guard rule does not permit
    steps to the failed state `failHw` (`hwFault`, `:755`), an
    unimplemented outcome to `unsupported` (`unimpl`, `:761`); the failed
    states (`XState.Failed`, `:438`) have no step and are not final, so an
    execution reaching one is `stuck`, which `spike_no_stuck` rules out,
    and is never the permitted `fault` (seventeenth review: both used to
    leave the machine without a step, with no reason recorded). Since the fourteenth review the read and write
    permissions consult the mapping (before, every read and write was
    granted and an unmapped access surfaced only as Kraken's own
    unmapped-access fault). Since the fifteenth review `StackOp` treats
    every operation alike: it is a stack access when it accesses memory
    and every memory operand is on the stack, with the memory operands of
    each of Kraken's operations listed by `Operation.memOperands`
    (`:515`), which must be checked against Kraken's `Operation.interp`
    (an operation that accesses memory away from its operands, `movs`,
    `stos`, has none). Since the sixteenth review a stack
    operation at a narrower address size is a stack access when each
    memory operand's address, as Kraken computes and truncates it
    (`opAddr` `:613`, with the registers of `Operation.accessRegs`
    `:653`), is its 64-bit address; this ties the rule to Kraken's
    `AddrExpr.interp`. Since the seventeenth review the condition is on
    the address alone (`StackAddr` `:645`): a memory operand based on
    `rsp`, with or without an index, is a stack access when the address
    Kraken computes for it is `rsp + disp` at the 64-bit address size,
    so neither the index nor the truncation moves it; the base must still
    be `rsp`. Since the eighteenth review a bit test with a register
    bit index (`bt`, `bts`, `btr` or `btc [m], r`), which accesses the
    word holding bit `r` counted from `m`, has its operand `m` and a
    word offset (`Operation.offsetReg` `:578`, `Operation.wordOffset`
    `:589`, read off Kraken's `wordOff` and `effAddr` in
    `Operation.interp`): it is a stack access when the operand's address
    displaced by the word offset (`opAddrOff` `:622`) is `rsp + disp`,
    so `btc qword [rsp - 8], rcx` with `0 ≤ rcx < 64` is one and with
    `rcx = 64` is not, and likewise for `bt`, `bts` and `btr`; a bit
    test with an immediate bit index has word offset 0
    (`Operation.offsetReg` is `none` for it).
- **The memory invariant `C.MInv`** (`VerifiedCCSpec/C/MInv.lean`;
  moved unchanged from `VerifiedCC/Proof/CStep/Mem.lean`): every block
  is below `next`, live blocks have not died, and some placement is
  consistent (`Mem.Consistent`). It is trusted only as a premise of
  `C.CImplementsFrom` (the entry memory of an admitted call),
  a uniform premise under which a return's snapshot always exists; the proofs that the semantics keeps it
  (`Proof/CStep`) are untrusted. A stronger `MInv` would narrow the
  configurations the function specifications cover, so changing it is
  a trusted change.
- **Function specifications** (milestone 14, #239;
  `VerifiedCCSpec/C/CallSpec.lean`, with the memory invariant `C.MInv`
  in `VerifiedCCSpec/C/MInv.lean` and the environment-progress
  premise `Sem.InfExec.Progress` in `VerifiedCCSpec/Sem/Progress.lean`;
  docs/design/IMAGE-CHECK.md, section 3). The C-level statements a user
  proves about the units: `C.CallInTotal` (total correctness of one call
  in from a waiting configuration: no undefined behaviour but the
  environment's placement fallback, which it excuses, and no stuck
  state inside the call, its return meets `post`, an `exit` or `abort`
  meets `ends`, a trap meets `trap`, and, under the progress premise, no
  divergence), `C.CImplementsFrom` (every admitted call in to a symbol,
  from any waiting configuration every outcome of whose call
  operations satisfies an invariant `Inv`, is `CallInTotal` and
  re-establishes `Inv` where it yields with a callback admissible and at
  its return, `KeepsInv`), `C.CImplements` (the same with the baseline
  invariant `Mem.EnvClosed` only) and `C.StartupEstablishes`. No main
  theorem uses them yet; the image-level statement that will
  (`CImplements.toImage`) is #240. What a reader must check:
  - the invocation is delimited on the trace by the nesting of `callIn`
    and `retOut` (`invDepth`, `InCall`): a call in pushes no frame;
  - the call is the symbol's: `SymAddr` asks that the symbol have one
    definition, that it be a call-in target at the address
    (`CallInTarget`) in every outcome of the call's operations (the
    `callIn` steps judge the target after them, #487), and that it be
    the only
    definition eligible there
    (in an arbitrary memory another function's callable block may be at
    the address too); it is a premise of `CImplementsFrom`, not a
    step's check (`CallInTarget` selects the candidates, and
    `Step.callIn` starts one when its entry premises hold; its entry
    checks and their precedence are `Step.callIn`'s and
    `EnvViolation`'s);
  - the specification sees memory as the shared view
    (`Mem.sharedView`, #237, #239): the live shared blocks with a
    revealed address, their defined integer bytes and their `va_list`
    records, by address, with no private block,
    of the waiting memory before the entry's operations (`CallEntry.mem`)
    and of the waiting memory the matching `retOut` reaches (`post`),
    and the view at the last handoff before the call (`CallEntry.last`,
    `Mem.lastView` of the waiting memory).
    It is the view the response checks (`Contract.allowed`,
    `EnvSpec.topLevel`) receive; an external precondition
    (`Contract.pre`) also receives it, but taken after the call shares
    its arguments' blocks, with the arguments presented with their
    provenance (`Mem.argView`), where a specification has the ABI
    arguments of the `callIn`. The views have no private block
    descriptor or byte, but they and the trace can still carry facts
    about private storage, which a specification may use: a shared
    pointer fragment to a private pointee with a revealed address has a
    value, one byte of the pointer's numeric representation; and an
    access to a private `volatile` object is an event with its value.
    The `retOut` snapshots it sees are projected (`Mem.histView`, *The
    projected history* below): no byte at an address their return did
    not share, though a shared byte may be a pointer fragment as above. Facts that need the
    raw memory (an unobserved private `static`'s contents) are the
    invariant `Inv`'s. A specification is a
    predicate over the source projection: carrying it to an image needs
    a proved correspondence for what it observes (a byte the source
    masks may hold any value in the image;
    docs/design/IMAGE-CHECK.md, section 4);
  - the configurations are any waiting ones whose top frame is no
    internal one (`CallerStack`), whose memory is well formed (`MInv`:
    blocks below `next`, live blocks not dead, a consistent placement;
    a uniform premise under which a return's snapshot always exists, `Mem.SnapOK`, checked of
    the memory after the return frees its scopes and shares the
    closure of what the environment and the result reach: with two live shared objects at one address
    holding different defined integer bytes there (`intByte`) none
    exists and `Step.retOut` cannot fire, though another return rule,
    such as `Step.retNoreturnUB`, still can; every `MInv` memory has one,
    `snapOK_snapOf`; it holds of every state reachable from startup in
    a program whose units meet `UnitsAt`, `SInvAt.star`), and every outcome of whose call
    operations (every memory `EnvOps` permits after them) satisfies
    `Inv`, not only reachable ones. So a proof needs the memory facts
    the function relies on, from the precondition (which sees the
    memory before the call's operations), from `Inv` (of shared or
    private blocks), or from both: with only `Mem.EnvClosed` and no
    precondition, the state it reads may hold anything.
    `KeepsInv` asks for `Inv` at each `Yields` event inside the
    invocation (an external call, or an `asm` block with `asmMemory`;
    permission, not actual access, decides: a memory operand alone does
    not make one, an `asm` block permitted to access only its operands
    is none; nested callbacks' included,
    even where the contract forbids
    callbacks) and at the invocation's own return (a nested callback's
    return is its own specification's); the environment's operations
    after a handoff may change memory, and a callback's `Inv` premise is
    on the outcomes of its own operations. `CImplements` still needs
    `Mem.EnvClosed`: a return converts its result (`ToAbiRet`, which
    exposes the block a pointer result points to, if any), frees the
    callee's scopes, then shares the live blocks the environment and the
    result reach, transitively, that are still private
    (`Step.retOut`'s `ExposeClosure`), which needs a placement for each
    block it shares, and an arbitrary memory need not allow one; where
    the environment reaches only shared blocks in the memory the closure
    starts from, nothing is left to share for a result that is no
    pointer. The semantics establishes it at startup and keeps it at
    every waiting state reachable from startup where a callback is
    admissible, so it costs a user nothing (proved:
    `Proof.CallSpec.keepsInv_envClosed`, `good_star`,
    `startupEstablishes_envClosed`); `CImplementsFrom` is for
    invariants of the user's (the contents of an unobserved private
    `static` the function reads, which the precondition cannot read from
    memory, since its view has no private bytes);
  - the call's response is permitted by the environment's contract at
    some outcome of its operations (`ContractOK` on the shared view of
    that outcome, the same check the `callIn` steps make on the outcome
    they take; an execution through an outcome it does not permit is the
    environment's violation, #237); the
    precondition and the admission condition `CallAdmits` (for every
    covered eligible target, in every outcome of the operations over
    `E.imageArea`, every successful decoding of the arguments binds the
    parameter list, so
    the entry is no `callInUB`; it says nothing of a call whose
    arguments do not decode) are hypotheses of
    their own, which the contract need not enforce; their check by the
    image (#241) is not part of this statement;
  - `safe` is stated per step and excuses one undefined step only: the
    environment's placement fallback (`EnvPlaceStep`, `Step.envPlaceUB`:
    a response at a waiting state whose operations need a placement and
    have no outcome), explicit restriction 1 (b), caused by the
    environment and excused as `envWrong` is; `.wrong` has no step, so
    nothing after it is excused. The units' own fallbacks
    (`Step.asmPlaceUB`, `Step.asmS0PlaceUB`) stay undefined behaviour the
    function must rule out; a return the units cannot share for want of a placement is
    refused (`Step.retOutRefused`, #1132), a fault `safe` admits;
  - the safety fields need no progress premise; `total` assumes it: an
    infinite execution in which a pending operation of the environment
    never ends (taking turns for ever, or calling back for ever with each
    callback returning), or in which a callback waits for ever in a
    deeper foreign operation taking infinitely many turns, is excused,
    and a callback that computes for ever in the units, or an unbounded
    nesting of foreign operations each calling back once, is the units'
    divergence. The premise is
    stated over any LTS, with the depth of a state and its turns, so the
    target can state it the same way;
  - there is no separate visibility configuration parameter (the
    per-unit profile is part of `Linked`): the statements are
    about a supplied `Linked` under `openLTS`, with no `Linked.WF`
    premise; the plain link `srcOf` takes no configuration (it copies
    the units' ASTs and the profiles their options select), and a plain
    start is one whose `Linked` meets the plain-link conditions
    (`Linked.WF`, with the attribute guards `noFunAttrs` and
    `noObjAttrs`); a start through `openInitA` carries one of the
    resolutions `Linked.Resolves` permits, and an application to such
    starts needs the statements of the `Linked` each carries.

  Tests: `VerifiedCC/C/SemTestsCallSpec.lean` (a correct `int h() {
  return 7; }` is proved; a wrong specification, a `_Noreturn` return,
  a trap, a process end, a return that cannot share, a stuck body, a
  broken invariant and a
  diverging loop are rejected; the invariant is taken after the call's
  operations, and the precondition and the admission condition
  assumed; a call that binds a parameter is admitted; another
  function's block at the address is not the symbol's; a call whose
  entry to an `asm` block breaks an invariant as it yields does not
  keep it; the startup checks are assumed),
  `VerifiedCC/C/SemTestsCallSpecCb.lean` (a call with a callback is
  totally correct: a nested callback's return is not the invocation's,
  a process end and a trap are checked with the entry and trace, and a
  block idling for ever is excused; an invariant is asked at the
  yields while the invocation is open and at its matching return, not
  at a later call's; undefined behaviour at entry and inside a
  callback is rejected; the environment's placement failure in a call in
  during an external call is excused; fresh operations at a reused depth and a
  callback looping in the units are not excused, an operation idling or
  calling back for ever, and a callback whose deeper operation idles for ever, are),
  `VerifiedCC/C/SemTestsCallSpecObs.lean` (a postcondition of the entry's
  trace, operations and memory, the memory after the return and the
  invocation's trace), and
  `VerifiedCC/C/SemTestsCallSpecInv.lean` (the proofs on `h` and on a
  real startup); mutants: docs/design/MUTATIONS.md,
  *Milestone 14: function specifications*.

- **The boundary relation** (decision 50, docs/design/ABI-MATCH.md;
  the statements use it from PR C2c on). `VerifiedCCSpec/Sem/Match.lean`:
  `Chop`, `Beh.SameBy`, `Beh.HasPrefixBy`, `Beh.ImprovesBy` and
  `RefinesBy`, refinement through a relation from a target event to a
  block of source events. `VerifiedCCSpec/Target/X64/Event.lean`: the
  open target semantics' machine events (`X64Event`) and the
  reconstruction of an instruction's accesses with their bytes
  (`liftAccesses`). `VerifiedCCSpec/Target/X64/Abi.lean`: `EvMatch`,
  `AbiMatch` and `AccsMatch`, how the C events appear on the machine.
  `VerifiedCCSpec/C/AbiDomain.lean`: the domain it covers (`SigCovered`,
  `DefCovered`) and the shapes the C side reads (`AbiShape`). `AbiMatch`
  places arguments and results with lean-verified-asm's shared
  classifier (`X86Asm.Call.classify`, `retLocOf`), which is trusted with
  it from PR C2c on: a classifier that misplaced an argument would make
  the guarantee about the wrong registers. Before C2c the open semantics
  placed them by its own rule, and the agreement with the classifier was
  proved outside the trusted base (`Target/ClassifyAgree.lean`, deleted
  in C2c).

### What the target semantics assumes of the environment

The code around the unit is not modelled instruction by instruction. The
rules of `X64.Step` (`X64.lean:785–848`) say what it may do. That makes
them assumptions that the other code in the process follows the System V
calling convention (psABI §3.2, `docs/SOURCES.md`):

- **Returns** (`extRet`, `:779`). The environment returns only to the
  return address the unit pushed: `extCall` saves the eight bytes at
  `rsp` in the pending `ext` frame, and `extRet` resumes there, whatever
  the return slot holds by then: a SysV callee may pop the return address,
  reuse the slot and jump to the saved address (twenty-second review;
  before, the slot had to still hold the address after the environment's
  accesses, and a response that rewrote it had no step, an extra
  restriction on the environment that the convention does not impose).
  Returning elsewhere, or to the saved address with another `rsp`, is
  outside the convention and has no step. It preserves
  `rbx, rbp, r12–r15`, and sets `rsp` to the call's `rsp + 8`. It
  leaves the direction flag clear and the result in `rax`. Every other
  register and flag is arbitrary.
- **Memory** (`EnvMem`, `:387`; `Accesses`, `:378`). The environment may
  overwrite anything in the free stack below the end of the pending
  call's return slot, `rsp + 8` (`bound`, `:451`), and, when it returns, the popped return slot too
  (`extRet` bounds the free stack at the call's `rsp + 8`: after the
  return the slot is below `rsp`, dead; twenty-second review). The bound
  of a call in from inside an external call includes the slot too: the
  callee may pop the return address and then call in, pushing the
  callback's return address into the vacated slot (twenty-third review;
  before, the bound was the call's `rsp`, and such a call in had no
  step). Beyond that it makes only the reads and writes it
  reports, and they hit mapped bytes. It never maps or unmaps a byte
  (`Step.sameDom`, `Target/Loaded.lean:370`). It never writes the code:
  the code is not data memory (below).
- **Calls in** (`callIn`, `:790`). The environment calls only exported
  functions, with at most six integer arguments in registers. It gives
  an `rsp` with `rsp + 8 ≡ 0 (mod 16)` inside the stack, its return slot
  `[rsp, rsp + 8)` below the bound (inside an external call, at most the
  call's own, popped, return slot), with the return address `envRet` on
  top and the direction flag clear.
- **Calls out** (`extCall`, `:765`). The unit's side of the convention is
  not assumed. Its stack alignment, direction flag and return slot (mapped,
  and inside the stack `[stackLo, top)`) are premises of the step, so the
  proof checks them for the compiled code. Because the slot is inside the
  stack, the free stack the environment may overwrite (below the pending
  call's `rsp`, or below `top`) never reaches memory above `top`, such as
  globals.
- **Not modelled:** concurrency, signals, MMIO, memory-mapping changes,
  and control transfers outside these rules (for example `longjmp`).
- **Environment-owned memory is outside the supported domain**
  (twenty-second review; PLAN.md, *Undefined behaviour must be
  justified*: an explicit restriction of the supported source domain).
  The source memory holds only the unit's objects (initially its globals,
  `InitRel.onlyGlobals`; then its locals). If the environment passes the
  integer address of memory it owns, such as a live static buffer, to a
  callback (`callIn`) or returns it (`extRet`), the target can
  dereference it, but the source has no block there, so the source access
  is undefined and `spike_correct` permits any target behaviour from then
  on: the guarantee is vacuous for that use. The docstrings of
  `spike_correct` and `spike_no_stuck` state the restriction.
- **Silent divergence of an external function is outside the spike.** An
  external function that runs forever without calling back into the unit
  (after `extCall`) has no execution: the pending `wait` state has no
  silent step, only the `extRet` and `callIn` events, so neither semantics
  has a behaviour `.diverge (tr ++ [extCall …])`, and `spike_correct` says
  nothing about such environments. The same holds of an external function
  that never returns in any other way (`exit`, `abort`). Covering them
  waits for the external-contract format, whose contracts can state
  non-return (PLAN.md, *External functions*, lines 361–369; milestone 3,
  lines 969–971).

### What the open target semantics assumes of the environment (milestone 3, `Target/X64/Open.lean`)

The milestone-3 theorems use `Open.lts` (docs/TARGET-SEMANTICS.md, *The
open semantics, labelled by machine events*). Its machine rules are
`X64.Step`'s. Since PR C2c (decision 50) its labels are machine events,
which the statements relate to the C semantics' events through the
trusted `Abi.EvMatch` (*The boundary relation*, above). Its boundary
assumes of the other code in the process:

- **Calls out and returns** as above (the saved return address, the
  callee-saved registers, `rsp`, the direction flag clear at a return).
  A call out is control reaching an address outside our code that is not
  the innermost call in's return address (`Open.Step.callOut`), and its
  event carries the address, the whole machine data and the stack's end.
  Whether it is the source's `extCall f vs sp` is `Abi.AbiMatch`'s: the
  address is the one the link gives `f`; the arguments are where the
  shared classifier places them (counted per class, `%rdi … %r9` for
  INTEGER and `%xmm0 … %xmm7` for SSE, then stack slots above the return
  address, within `[rsp + 8, top)`; psABI §3.2.3); `%al` bounds the
  vector registers used, at most 8 (§3.5.7, on every call out: decision
  50, Q2); the direction flag is clear; `rsp + 8` is a multiple of 16;
  and the layout witness `sp` is the end of the argument window
  (`Abi.outWitness`; *The layout witness* below).
  A return's result is in the registers the classifier's `retLocOf`
  names (`%rax`, then `%rdx` for an `__int128`, or `%xmm0`), at the
  value's width; the other bits are any value. Every `%xmm` register
  is caller-saved (§3.2.1), so the environment may return or call in
  with any values in them. The C semantics gives a `float` or `double`
  its bit pattern as an `AbiVal.sse` (`C.ToAbi`, `C.OfAbi`); a `long
  double` has no ABI value, and a call or return passing one is outside
  the domain.
- **Calls in** by address: the environment may transfer to any address
  of our code (`Open.Step.callIn`), with the stack as above (`rsp + 8` a
  multiple of 16, the return slot in `[stackLo, bound)`, the geometric
  interval, not checked against the live recorded allocations), the direction flag
  clear, and a return address in foreign code (`ForeignRet`), which may
  differ for every call in: a callback returns into its caller's code.
  Foreign code is the image's foreign `.text` or, in a dynamically
  linked program, the environment's code outside the image (`EnvCode`:
  canonical, outside the code range, the guard, the stack and the units'
  objects), where the dynamic loader maps the shared libraries: `main`
  returns into `libc.so.6`'s `__libc_start_call_main` (lane D). The
  single `envRet` of the milestone-2 lifting is not used. Which
  addresses are functions the environment may call, and with which
  argument shapes, is the C semantics' (`C.CallInTarget`,
  `C.CallInShape`); where the arguments are is `AbiMatch`'s
  (`ArgsInAt`).
- **A result returned in memory (psABI §3.2.3; Quake Q5 PR C1a-i).**
  Sketch; the definitions are normative: `C.retInMem` in
  `VerifiedCCSpec/C/AbiDomain.lean`; `C.InArgs`, `C.InArgsDecode`,
  `C.inShapes`, `C.Step.retOutMem`, `C.Step.retOutMemMissing` and
  `C.Step.retOutMemGone` in `VerifiedCCSpec/C/Step.lean`. A call in to a
  covered definition whose result `C.retInMem` puts in memory passes the
  address of the space for the result as its first, INTEGER, argument,
  and a return with a value stores the result there and returns the
  address as an INTEGER result. The relation is unchanged
  (`Abi.AbiMatch`, `RetAt`). The environment must provide the object
  `C.InArgs.mem` describes, for the whole call. A call in of the right
  shapes (`C.CallInShape`) whose operations take place and that provides
  none is its violation (`EnvViolation`; for operations that fail at
  placement, see `C.EnvRespOK`). So is a return with a value after the
  object is gone (`C.Step.retOutMemGone`; the space is the caller's, for
  the result alone); a return with no value does not check the object
  (`C.Step.retOutMemMissing`). The premise also has what the semantics does not
  check:
  - None of the result's bytes may be volatile where the semantics
    records no volatility (an announced object, or foreign storage no
    unit declares). This is a restriction of the model on the foreign
    caller: GCC may pass `&r` itself for `volatile struct S r = f();`,
    where a complying caller passes a temporary and copies it.
  - The space must not overlap any data the callee can reach by another
    name (psABI §3.2.3), so a caller lowering `g = f()` must not pass
    `&g` when `f` can read `g`; the semantics stores the result where it
    is given.
  - **Covered result buffers.** A result buffer is covered when it is on
    the heap, in an object the environment announced, or a live object
    of the units whose address they gave the environment, and it meets
    `C.InArgs.mem` (the address decodes and resolves, at the result's
    size and alignment, to writable bytes with no volatile bits). On an
    executable's executions the executable's footprint reserves the
    whole modelled stack (`Open.footprint`, below), so a foreign caller's
    stack-local result buffer (the address of a buffer in its own frame,
    as GCC passes for `struct S r = f();`) is the environment's violation
    and outside the guarantee; #1324 tracks covering it.

  In the source model, the address is call metadata of the callee's
  activation (`C.Act.resDest`), which only the return reads
  (docs/C-SEMANTICS.md, [the result pointer](C-SEMANTICS.md#c17-1504-1)).
  No automatic object holds it, so it costs no address space and adds no
  placement case to `C.Step.callInUB`. An internal call of such a
  definition records the result object it allocates for the callee in
  the same way (`C.CallStep.internalMem`; docs/C-SEMANTICS.md,
  [c17-1544-1](C-SEMANTICS.md#c17-1544-1)), an object of the caller that
  lives until the end of the containing full expression (or, if a jump
  abandons that full expression, until the caller returns). The return
  into the caller is chosen by the returning function's result type,
  as the call is: `C.Step.retInternalMem` stores a result returned in
  memory into that object (`C.Step.retInternalMemMissing`, for a
  definition that reached its closing brace without a value, stores
  nothing), and `C.Step.retInternal` returns any other directly. The intake admits the supported
  memory-result structure definitions for calls in from the environment
  only (docs/C-SEMANTICS.md, [c17-1526-1](C-SEMANTICS.md#c17-1526-1)). The
  slice refuses every call with a structure or union result in the
  units, direct or through a pointer, so the units' own callers of one
  (Quake's `trace_t` callers among them) need PR C2.

  A return with a value into a writable destination would have no
  aggregate-store rule if the result type had no padding layout
  (`C.LaidOut`, #972); an unwritable destination takes
  `C.Step.retOutMemGone` either way, whose premises ask no layout. The
  admission asks `Slice.copyOk` of the result, from which
  `Proof.Progress.MemResOK` gives the layout, size and alignment, so
  `padStore_exists` gives the store a `C.PadStore` outcome and the
  progress theorem covers every such return of the admitted units
  (`Proof.Progress.UnitsAt.memRes`). On AArch64, AAPCS64
  passes the address of an indirect result in `x8`, no argument
  register: a later branch (docs/design/AARCH64.md).
- **A call out whose result is returned in memory (psABI §3.2.3; Quake
  Q5 PRs C1a-ii and C2-ext).** Sketch; the definitions are normative:
  `C.CallStep.externalMem`, `C.ExtRetVal`, `C.RetShape`,
  `C.Step.extRet` and `C.Step.tmpsEnd` in `VerifiedCCSpec/C/Step.lean`;
  `C.SigCovered` in `VerifiedCCSpec/C/AbiDomain.lean`. A call to the
  environment whose result `C.retInMem` puts in memory allocates a
  buffer of the caller's after the arguments are shared, storage with no
  declared type that the callee may write in full, a `const` or
  `volatile` member's bytes too. It places the buffer, shares it, and
  passes its address as the first, INTEGER, argument; the pending
  activation keeps it (`Act.outDest`). The buffer is shared but not
  exposed, so no integer the program or the environment converts to a
  pointer gets its provenance (docs/C-SEMANTICS.md, c17-1568-1). The
  return is INTEGER 64 bits, and `C.Step.extRet` reads the result from
  the buffer, as bytes, and clears `Act.outDest`; it does not free the
  buffer.
  - **The buffer outlives the return.** It stays allocated and shared
    until the end of the full expression that made the call
    (`C.ExprCont.tmps`, `C.Step.tmpsEnd`; C17 6.2.4p8). Each bound of a
    variable length array declarator ends one such full expression; a
    bound in a type name belongs to the enclosing one. If a jump out of
    a GNU statement expression abandons the full expression, the buffer
    stays allocated and shared until the calling function returns.
  - **What the premise lets the environment do with it.** Until the
    call returns, the environment may read and write the buffer's bytes
    with its operations (`Mem.EnvOps`), as any live shared storage of the
    units. After the return, in a later call out or in a callback, it may
    still read them but may not write them: `C.Step.extRet` marks the
    buffer (`Block.envNoWrite`; no startup block is marked,
    `C.InitMem.noEnvMark`), and a write operation that reaches one
    of its bytes fails `Block.EnvWritable`. Two judgments follow, in
    order. First, the operations: those before the write are permitted
    or not as before, and if they are, the write makes the operations
    not permitted (`Mem.EnvBadOps.writeBad`). Second, the response:
    `C.EnvViolation`'s arm for operations that are not permitted checks
    no contract and only the event's own conditions (a result's shape
    for a return; argument shapes, before the operations, for a call in;
    for a call in to a definition outside the ABI relation's domain, its
    target after a permitted prefix of the operations), and where they
    hold the response is the environment's violation. Such a write never
    makes a response the placement fallback (`C.Step.envPlaceUB` asks
    whether the operations could complete with the marks erased,
    `Mem.eraseEnvMarks`). The mark leaves the buffer shared and in the
    current shared view (a view saved earlier keeps what it had), no
    contract's memory carries it (`C.Mem.envView` erases it), and no
    store of the units' reads it.
    An `asm` block's own access is checked by `Mem.AsmAccess`, not by
    `Block.EnvWritable`, so a `"memory"` block may still write the live
    buffer. Raw byte access does not make
    the buffer an object: a callback given its address as the
    callback's own result destination finds no object there, so that
    call in fails `C.InArgs.mem` and is the environment's violation
    (`C.EnvViolation`). An `asm` block may access the buffer only with a
    `"memory"` clobber, as shared storage (`Mem.AsmAccess`); no memory
    operand designates it, since no lvalue does.
  - **What the contracts see.** A later call out's precondition is
    judged on the shared view prepared for that call, after its
    arguments are shared, which includes the buffer. Its responses are
    judged on the current shared view: for an ordinary return or an
    `envStep`, the memory before the response's operations; for a
    callback, the memory after them. Beside it they see `Mem.lastView`,
    the view when control last passed to the environment during the
    call. A callback is judged by the pending call's contract in the same
    way. An `asm` block's precondition sees `Mem.envView`, which keeps
    dead blocks' records; its responses are judged on no memory, only on
    the projected history, what the block received, what has happened
    during it and the response. A call's handoff view is popped at its
    return, and a callback's return can replace the enclosing call's;
    the projected history (`Mem.histView`) keeps each past return's
    snapshot restricted to the addresses that return shared. So a view
    recorded while the buffer was live can show it after it is freed,
    for as long as that view is kept.
  - **After it is freed.** An environment access is judged by the blocks
    live at the time of the operation: at the buffer's former addresses
    it is a violation of the premise, unless another live shared block
    has since been placed there, which it then reaches. While the buffer
    is live, an environment allocation (`Mem.EnvOps.alloc`) that would
    overlap it is not admissible, even where others still fit. Before PR
    C2-ext the buffer was freed at the return, and every later access at
    its addresses was judged in the same way.
  - The relation is unchanged (`Abi.AbiMatch`). The environment cannot
    free the buffer (`Mem.EnvOps.free` frees only its own blocks). The
    premise also has what the semantics does not check: the callee
    returns the buffer's address (psABI §3.2.3), and the semantics reads
    the buffer whatever bits it returns, so a caller may use either.
    Where the buffer cannot be placed, the call is refused
    (`C.CallStep.placeMemRefused`, to `State.refused`, a fault, as PR
    C2b's `C.CallStep.placeRefused`), after its precondition is judged.
    The slice admits no call with such a result yet, so the premise
    constrains no execution of the current units.
- **The shape of a call in or a return (decision 50).** A call in whose
  argument count or shapes (`AbiShape`: an integer width, an SSE width,
  an aggregate size) differ from the definition's incoming list (its
  parameters, after a result returned in memory's address, `C.inShapes`),
  and a return from the environment (`extRet`) whose shape differs from the
  pending call's result type,
  cannot happen (`CallInShape`, `RetShape`, `tyShape`): the register
  file always holds some value of the right shape, so such an event is
  not an environment violation, it is no event at all. A call in where
  no function may be called (`CallInTarget` fails: the middle of a
  function, or a static function's address the environment never saw)
  is the environment's violation with any arguments, if its operations
  are admissible (a violation or permitted: a read that disagrees with
  memory before any violation makes the response impossible instead, as
  for every response; for the memory the target is judged in, see
  `EnvViolation`'s arms, issue #487). **This is
  by design** (the coordinator's ruling Q3:a during PR C2's planning;
  docs/design/ABI-MATCH.md, *Open for PR C*): the environment cannot
  have obtained such an address from our units by name (C17 6.2.2p2–3),
  and a static function whose address escaped to it, and whose
  definition is not variadic, is `CallInTarget`, so a call in to it has
  the guarantee. The guarantee therefore ends at a call in to an address
  `CallInTarget` refuses, whatever the environment passes. Since
  `CallInShape` admits any argument list there (its first disjunct), the
  machine's call in at such an address, with admissible operations, is
  matched by a violation; the
  emission proof uses the canonical `callIn fa [] ops stackLo (Abi.inWitness d)`, which matches
  every machine call in there when emission finds no function at the
  address; at a known variadic function's address (`emitSim_callIn`'s
  `some` branch) it builds the arguments from the function's named
  parameters instead (`inArgs`), and `CallInShape` admits that payload
  too, as any at an address `CallInTarget` refuses. The matching C event is not unique at
  such an address: another argument list whose layout the machine data
  satisfies matches too. Narrowing it to the canonical payload is
  follow-up #518.
  Mutants `c1-callinshape-no-target` and `c1-callinshape-any`. A call in to a
  definition outside the covered domain (`DefCovered` false, e.g. a
  `long double`, aggregate or enum parameter) at an address
  `CallInTarget` accepts is the event `callInUncovered`, which carries no
  arguments and is an environment violation unless a read in its
  operations disagrees with memory before any violation (then, as for
  every response, it is impossible; a mismatch after an earlier violation,
  such as a zero-length allocation, is excused with the rest). A definition `CallInTarget` refuses (a variadic one, or a
  static one the environment never saw) is a no-target `callIn`
  violation instead. <a id="variadic-call-in"></a>**Foreign calls into variadic
  definitions** (varargs-defs PR 1a, which admits variadic definitions to
  the intake) are environment violations: `CallInTarget`'s conjunct
  `d.type.variadic = false` (`VerifiedCCSpec/C/Step.lean`) makes a call in
  to one, at any address and with any arguments, once the environment's
  operations before it are admissible, the no-target case of
  `EnvViolation`'s `callIn` arm (`¬ ∃ u d body, CallInTarget L m₁ f u d
  body`; a first impermissible operation is the bad-operation arm
  instead), so the theorems promise nothing of the compiled code from such a
  call on (code compiled by GCC calling a variadic function of ours, a
  callback through a pointer to one; since fn-ptr F3d the units can form
  such a pointer, `int (*)(int, ...)`, and pass it out, and a call in
  through it is this violation too). Only the units' own calls enter a
  variadic definition (`CallStep.internalVa`), whose layout the
  compiled callee follows. `AbiVal.unread` is a covered callback's stack argument whose
  slot is not readable (unmapped, or outside the window the callee may
  read), with the slot's shape; register slots are always readable. No
  conversion to an ABI value produces one (`ToAbi`, `VolAbi`), so the
  units never pass, return or access one: only a call in's arguments,
  which the environment chooses, may carry one, and that call in is then
  a violation's label. `OfAbi` reads none, so a call in that passes one
  is the environment's violation, whether or not the callee uses the
  parameter; a return or an `asm` block's end carrying one is impossible,
  and `AccsMatch.vol` matches no volatile event of an `unread` value
  (mutant `c1-accs-unread`).
  `Event.forbidden` is produced by no C step on a trace from startup
  (`openLTS_abiEvents`; for one step, from a state whose pending events
  are the units', `State.EmitsOK`, `Step.abiEvents`). `AbiVal.unread`,
  `Event.callInUncovered` and `Event.forbidden` are C-side vocabulary
  for the trusted `Abi.EvMatch` relation (`AccsMatch` for a machine
  memory event, an instruction's accesses; `AbiMatch` for every other
  machine event), so they are trusted text. The
  relation has cases for all three since PR C2a: `ArgsInAt` matches an
  `unread` argument exactly to a stack slot that is not readable (a
  slot is readable when every value byte, not counting the slot's
  padding, is mapped and inside the geometric stack window below
  `Open.bound`, which does not consult the live recorded allocations), the
  `callInUncovered` case a machine call in at the same address with the
  same operations, and `AccsMatch.forbidden` an unmatched access that
  touches a range of `Ctx.volRanges` (the static volatile ranges
  `Open.volRangesOf` selects: those of objects our units define, or
  declare and use),
  ending its block. The statements use
  the relation since PR C2c.
- **The layout witness (#645, PR B).** A call out and a call in carry a
  layout witness, the stack layout of the boundary
  (docs/design/CODE-MODELS.md, section 10, *The caller's objects on the
  same stack*): `C.Event.extCall f args sp`, with `sp` the end of the
  call's argument window, and `C.Event.callIn fa args ops lo top`, with
  `lo` the low end of the stack the call runs on and `top` the call's
  stack top, the caller's `%rsp` before the call.
  `Abi.AbiMatch` fixes both to the machine's. For a call out
  `X64Event.callOut pc d imageTop`, `sp = Abi.outWitness d imageTop`,
  that is `min (rsp + 8 + Open.argWindow) imageTop` at the callee's entry, the
  bound `Open.envBound` gives the environment's unlisted changes while
  the call is the innermost pending one; and for a call in
  `X64Event.callIn pc d stackLo bound ops`, `lo = stackLo`, the image's
  bottom of the stack (since #645's PR C1), and `top = Abi.inWitness d`,
  the callee's `rsp + 8` at its entry. The closed machine's return from `main`
  (`X64Event.mainExit`) carries no stack pointer, and leaves the witness
  of its `exit` call free. The source does not know the stack: its call
  steps admit any witness (a call in's, since #645's PR C2a, only one
  that no live announcement meets, below; `C.CallStep.external`, `C.Step.callIn`,
  `callInVol` and `callInUB`, `C.EnvViolation`, and `C.CStep.mainRet`),
  and the refinement fixes it to the machine's, as it fixes other
  compiler-chosen addresses. No contract sees it: every rule that
  consults one (`Contract.pre`, `allowed`, the `asm` contracts' clauses,
  `EnvSpec.topLevel`) gives it the trace, the history and the response
  with the witnesses erased (`C.Event.erase`, `C.Event.eraseLog`;
  `C.ContractOK`). `CImplementsFrom` quantifies over the entry's
  witness. Nor does a function specification: `CallEntry.log` and the
  invocation's trace that `CallSpec`'s `post`, `ends` and `trap` receive
  (`C.invView`) are erased too (#789). Since #645's PR C2a the source reads
  the witnesses too: the environment's area is `EnvSpec.imageArea` and
  the stack the calls in progress hold (`C.activeCalls`,
  `C.EnvSpec.area`), and a call in after whose operations a live
  announcement meets its `[lo, top)` (`C.Mem.EnvMeets`), or a call out's
  return after whose operations one meets `[lo, sp)`, from the
  innermost call's `lo` to the call out's witness `sp`, when the
  innermost call `C.activeCalls` records (one entered by a call in, not
  the closed startup call of `main`) waits on that call out
  (`C.RetBreach`),
  is the environment's violation (`envBad`, `C.EnvViolation`: for a
  response of an admissible shape, `C.CallInShape` and `C.RetShape`,
  whose operations have an outcome; docs/design/CODE-MODELS.md,
  section 10). An announcement below `lo`, a heap buffer say, may stay
  live, and a response's own `.free` ends an announcement before the
  check. So in a source
  execution of its own, say under `EnvSpec.any`, a different witness can
  change whether a response is a violation; the contracts still see the
  erased events. Summary of the footprint's stack; the exact rule is
  `Open.footprint`'s docstring: an executable's footprint reserves the
  whole stack, so on its executions the ABI relation matches these rules
  refuse nothing more; a shared object's (`Link.Linked.profile`, #645's
  PR C2b) keeps only the 16 bytes below it, so its caller may announce
  its own stack's objects, and these rules keep them off the parts of
  the frames our calls in progress hold. Why the held range starts at a pending call
  out's witness: the argument window below it (`Abi.outWitness`: up to
  128 bytes, clipped at the stack's top) is the environment's while the call waits, and the compiler keeps no live data there across the call
  (the frame's homes, save slots and return address lie above it,
  `FrameLayout.WF.out` for the units' slots, `Frame.ofFunc` for the
  back end's save slots and outgoing area); the resumed call may reuse
  that storage once the announcement ends, and a return that leaves one
  meeting `[lo, sp)` is a violation (`RetBreach`, as above). `Event.callInUncovered` carries no
  witness: a step that admits it ends in `envWrong` (the environment's
  violation, when its operations are admissible), and no later event
  follows it.
- **The projected history (#699, per-return snapshot masks).** A
  `retOut`'s snapshot is constrained by the source only at the bytes of
  live shared objects (`Mem.SnapOK`), and the boundary relation equates
  it with the target's data memory, so the trace holds, at private
  addresses, bytes the source leaves open. No contract or specification
  sees them. `C.Step.retOut` records the addresses its return shares
  (`Mem.sharedMask`, appended to the ghost field `Mem.retMasks` by
  `Mem.recordRet`). The event in the trace keeps the full snapshot, which
  `Abi.AbiMatch` relates; the copy the step records in the innermost
  pending frame's history (`recordEv`'s argument) is restricted to the
  mask. Every rule that gives a check the global trace gives it
  `Event.eraseLog (m.histView log)`: each past snapshot restricted to
  its own return's mask (`Mem.histView`, `histViewOf`). A pending
  call's or block's own history (the frame's `hist`) is given as
  `Event.eraseLog hist`: its returns were restricted when recorded. The
  checks are `Contract.pre` (`C.CallStep.external`, `C.Step.callPreUB`,
  `C.ExtPreOK`, which reads the view at each resolution and, under its
  own guards, at the completions of the view and of the arguments
  (`C.Mem.viewCompletion`, `C.Mem.argViewsFill`), and at those
  completions alone, `C.ExtPreSome`, for `C.CallStep.placeRefused` and
  `C.Step.callPreCompUB`) and `allowed` (`C.ContractOK`), the `asm` contracts'
  `pre`, `allowed` and `trap` (`C.Step.asmS`, `asmS0` and their `UB`
  rules, `C.ContractOK`, `AsmContract.trap`, `C.Step.asmTrap`),
  `EnvSpec.topLevel` (`C.ContractOK`'s empty stack), the `exit`
  precondition, at the view of `C.CStep.mainRet` and `mainRetUB` and at
  the completions of `C.ExitPreSome` for `mainRetCompUB` and for
  `C.CStep.step`'s guard on a refused return, and the function
  specifications (`CallEntry.log`, `C.invView`). `Lc` and `Cfg` record
  and project the same way; the backend has no masks. What a reader
  must check:
  - **The premise `C.InitMem.retMasks`** (`VerifiedCCSpec/C/Program.lean`):
    `m.retMasks = []`, no return yet, so no mask. The loaded-image
    path's startup witness (`Main.startMem`) has none, and
    `startMem_spec` proves the premise of it. The premise is what makes
    the masks line up with the trace's returns from the start.
  - **`C.CStep.mainRet` and `mainRetUB`** (`VerifiedCCSpec/C/Closed.lean`)
    consult the `retOut` step of `main`'s final return, to
    `.wait [] m.recordRet`, and judge the `exit` precondition at `m`.
    `mainRet` replaces the return with the call of `exit` and continues
    from `m` with its `retMasks`, the memory before the mask is recorded
    (its `handoffViews` updated as *The view at the last handoff* says),
    so the mask is dropped with the event and the closed trace keeps one mask per
    `retOut`. `mainRetUB`, where the precondition fails, steps silently
    to `.wrong`. Where the return is refused for want of a placement
    (`Step.retOutRefused`, and its `retOutMem` forms in the closing
    relation as such: `MainDef` boots an `int` result, so no initial
    `main` returns in memory) and the return has
    a placement-free shape (`C.ExitShape`, at addresses that could be a
    placement but for the bound, `C.Mem.ShapeAddrs`), `mainRetCompUB` steps
    silently to `.wrong` if the precondition fails at every completion
    of the view (`C.ExitPreSome` fails, #1132), and `C.CStep.step`
    forwards the refusal only where it holds; a refused return without
    a shape is forwarded as it is (`SemTestsCompletion.main_noshape_refused`,
    a direct test of the closing relation at a return state whose
    `long double` result has no shape).
  - **One mask per `retOut`** (`RetAligned`,
    `VerifiedCC/Proof/CStep/RetAligned.lean`): in every state reachable
    from startup that has a memory, its `retMasks` has as many entries
    as the trace has `retOut`s (`retAligned_reachable` for the open
    semantics, `cRetAligned_reachable` for the closed one; every rule
    but `Step.retOut`, `Step.retOutMem` and `Step.retOutMemMissing` keeps
    the masks, `retAligned_step`). A terminated
    state has no memory and no masks, which is why `CallInTotal`'s
    `halt` and `trap` project the trace with the masks of the state
    before the last step. `C.CallInTotal` and `C.CImplementsFrom`
    quantify over arbitrary waiting configurations, so they include
    ones whose masks and log disagree (a log with a `retOut` and no
    mask, where that snapshot is seen as `none` everywhere, or a spare
    mask). Those configurations are unreachable, and a specification
    proved for them is about states no run has.
  - **What is no longer observable.** A contract or specification can no
    longer read a past return's snapshot at an address that return did
    not share; the source left those bytes arbitrary, and an
    environment never sees private memory, so no real contract relies
    on them. What it sees of a past snapshot is the bytes at addresses
    that return shared. Those can still carry facts about private
    storage (a shared fragment of a pointer to a private object has one
    byte of its address), and a shared byte with no integer value stays
    as unconstrained as `SnapOK` leaves it, so an image-side proof still
    needs its correspondence for those bytes.
  - **`AsmContract.pre`** now receives the projected history as its
    `allowed` and `trap` do; with the raw log, a block's precondition
    could read past private bytes its own `allowed` cannot.
- **The view at the last handoff (#699, the second view).**
  `Contract.allowed` and `EnvSpec.topLevel` receive two shared views:
  `V₀`, the view when control last passed to the environment in the
  context they judge (`Mem.lastView`, the head of
  the ghost field `Mem.handoffViews`), and `V`, the view now. `C.ContractOK`
  passes `m.lastView m.sharedView`. `C.CallStep.external`,
  `C.Step.asmEnter` and `C.Step.asmS0` push the memory's view
  (`Mem.pushView`), and `Mem.envView`, which `AsmContract.pre` receives,
  erases the views and the per-return masks as it erases `extCalls` (an
  `asm` precondition sees past returns only through the projected
  history); `C.Step.extRet` and `C.Step.asmRet` pop it
  (`Mem.popView`); `C.Step.retOut` replaces the innermost one with the
  memory's (`Mem.recordRet`). `Contract.pre` is unchanged. The `asm` contracts keep their
  signatures, but the memory `AsmContract.pre` receives now has the
  views and the masks erased, so erasure can change the verdict of a
  precondition that read them: `m.retMasks ≠ []` after a return no
  longer holds, and the block takes `asmUB` or `asmS0UB`. `C.CallEntry` gains the field `last`, the entry memory's
  `lastView`, which `C.CallInTotal` and the other specification
  judgments fill. `Lc` and `Cfg` push and pop as C does (their
  `ContractOK` checks only `topLevel`); the backend has none. What a
  reader must check:
  - **The premise `C.InitMem.handoffViews`**
    (`VerifiedCCSpec/C/Program.lean`): `m.handoffViews = [m.sharedView]`,
    the one top-level context, whose last handoff is the start. The
    loaded-image path's startup witness (`Main.startMem`) sets the field
    from its own view, and `startMem_spec` proves the premise of it. The premise is what
    lines the views up with the waiting contexts from the start.
  - **`C.CStep.mainRet`** (`VerifiedCCSpec/C/Closed.lean`) continues from
    `{ m with handoffViews := m.sharedView :: m.sharedView ::
    m.handoffViews.tail }`: the views as after `main`'s return
    (`Mem.recordRet`'s replacement of the top-level view) and the call
    of `exit` (`Mem.pushView`), so `exit`'s pending call has its own
    view. Continuing from `m` unchanged would leave one view for two
    waiting contexts, and `exit`'s responses would be judged against the
    top-level view before `main`'s return (the startup view, on a run
    with no earlier return), not against the memory at the call.
  - **One view per waiting context** (`HandoffAligned`,
    `VerifiedCC/Proof/CStep/HandoffAligned.lean`): in every state
    reachable from startup that has a memory, `handoffViews` has one
    more entry than the stack has pending calls and `asm` blocks
    (`handoffAligned_reachable` for the open semantics,
    `cHandoffAligned_reachable` for the closed one). So `lastView` is
    never the fallback `SharedView.empty` there (`handoffViews_ne_nil`,
    `lastView_eq_head`). As with the masks, `C.CallInTotal` and
    `C.CImplementsFrom` quantify over arbitrary waiting configurations,
    including unreachable ones whose views and stack disagree.
  - **What a contract can now state.** A response may be judged against
    the memory at the call (a call that lowers a count by exactly one),
    and a top-level call in against the memory at the units' last
    return, or, before the first, the startup memory. A stronger contract is a stronger assumption on the
    environment, so a reader must check each contract the theorem is
    instantiated with, as before.
- **Volatile accesses.** Every instruction of ours that makes data
  accesses is one `.mem xchg accs` event, holding its accesses in order
  with their addresses, widths and, when determined, bytes
  (`Abi.liftAccesses`). `AccsMatch` matches them to the source's
  volatile events in order, of the same kind, address and bytes; a
  memory `xchg` (the event's `xchg` tag) may instead match its read and
  write together to one source volatile write (`AccsMatch.xchg`), and
  any instruction's read and then write of one span may match together
  one source volatile read-modify-write, `C.Event.volRMW addr old new`,
  of the bytes read and written (`AccsMatch.rmw`: a volatile atomic
  exchange, read-modify-write or compare-exchange, a failed
  compare-exchange's with the value read as both, as a locked `cmpxchg`
  writes it back; a separate load and store cannot match one `volRMW`,
  though they match two `vol` events). Any
  other access matches nothing if it touches no range of
  `Ctx.volRanges`; one that touches a range unmatched matches only
  `forbidden`, which ends the block (no C step on a trace from startup
  produces it, `openLTS_abiEvents`). The guarantee is about our
  instructions' accesses on the matched part of the trace: the
  environment's operations (an `EnvOp.read` of a volatile range, say)
  are matched with its events by `AbiMatch`, not by `AccsMatch`. The
  ranges are addresses, and since #29 (ledger decision 49:d) they are
  the objects' too: `ImageStart`'s memory pins the block of every
  static object whose label the link places, revealed or not, to that
  address (`Main.pin`, `Main.pins`), so the source cannot place an
  unshared `static volatile` object at another such object's linked
  address, and a target accessing the wrong object does not match. Each
  range is its object's C size (`volRangesOf`): the semantics has no
  object of incomplete array type (`C.DeclTypeOK`, #1107), so every
  volatile object the units define, or declare and use, has one.
  (Before #29, `Main.ImageMem` fixed only the revealed blocks, and the
  guarantee for an unshared static volatile object was per address, not
  per object: the coordinator's ruling Q1:a during PR C2's planning.)
  The slice admits volatile objects and accesses within the profile
  (docs/PROFILE.md, *Volatile*; `tests/intake/accept/volatile-objects.c`)
  and refuses volatile members (`Slice.memberOk`), atomic types
  (`slice.type`, and `profile.atomics` before them) and atomic operations
  (`slice.atomic`), so a compiled unit's modelled storage has
  volatile bytes only in its admitted volatile objects, and no compiled
  atomic access hits one (`C.AtomicAcc.VolHit`).
- **Memory.** Unlisted, the environment changes only the free stack and a
  pending call out's argument window outside the live recorded
  allocations (`Open.FreeStack`, over the heap before the operations for
  the first `Scribble` and after them for the second; the window is the
  stack bytes above its return slot up to `Open.envBound`, at most `Open.argWindow` = 128 of them and
  never past the top of the stack: the callee owns its stack
  arguments, psABI §3.2.3, and the target, which has no signatures,
  gives every call out the same window; a function of ours that may
  call out keeps its outgoing argument area there and nothing else,
  docs/design/ABI-MATCH.md §4), and
  bytes private to it (`Private`: below `2 ^ 47`, outside the code, the
  guard, the stack, our units' pieces, the extent of every object symbol
  our units declare, define nowhere and use in some unit, `C.usedSyms`,
  and its live allocations); it may map and unmap private bytes. A
  foreign object no unit declares and uses under any of its names (a GCC unit's
  own `count`, which its `next()` increments) has private bytes where
  they satisfy `Private` (outside the `.text` hull and the other
  ranges above, and no live allocation of the environment covers
  them), so the environment changes them unlisted (PR 21's sixth review). Where the
  linked model keeps its symbol, its modelled extent is in the loaded
  image's footprint (`Open.footprint`, `Open.objRanges`: half-open, so
  a symbol of modelled size 0 reserves no byte; the kept symbols and
  their sizes come from the ELF reader, `ImageCheck.modelWith`,
  `Elf.File.dsoHandleSize`), and under the theorems' premise that
  `E.imageArea` covers the footprint, an allocation over that extent
  is a bad operation (`EnvBadOps.allocBad`), even where the target's
  `Open.Ops.alloc` would take it, so the environment cannot announce
  the object to the units where the announcement's span meets it. A foreign function returning its address then hands
  out a pointer rebuilt from the candidate blocks at the return
  (`C.OfAbi.ptr`, `C.Mem.IntToPtr`), which can lack the object's
  provenance, so a later use that needs it can fail, where the
  guarantee ends (a return with no announcement can continue, its
  pointer with empty provenance, where the contract allows it); a
  response that fails is classified by `C.EnvViolation` (of which
  `C.Mem.EnvBadOps` is one premise) or `C.Step.envPlaceUB` under
  `C.Mem.EnvPlaceFail`'s guards (PR 21's seventh review; docs/C-SEMANTICS.md, *Restrictions*,
  8 (d); declaring and using it, or another name for it, in a unit
  avoids this). Every other change is
  a listed operation, so in particular its writes to memory our units can
  see (their objects, the objects it allocated with `alloc` and has not
  freed, the foreign objects they declare). Allocations are of mapped
  bytes; freeing one removes the first record at its address, if there
  is one, and the
  later unlisted changes classify each of its bytes by the resulting heap,
  the image and the current bound: private (`Open.Private`), free stack
  (`Open.FreeStack`), or neither and so kept (a stack byte above the
  bound, for one). Its observable I/O
  (`EnvOp.output`, `EnvOp.input`) is listed too, and touches no memory:
  the bytes the process writes to and reads from files are in the trace,
  where the source's contracts constrain them. The target does not check
  that the listed I/O is what the C library really did: that the
  environment's listed operations are its real ones is assumed, as for
  its memory operations.
- **The library contracts** the tracker's sample theorems install
  (docs/design/TRACKER-THEOREMS.md, section 4): each contract's premises
  on the library and the process are stated in its own docstring, in
  `VerifiedCCSpec/C/Libc.lean` (`putchar`, `getcharFrom`, and the
  top-level callers `hostedTop`, `hostedTopAt` and `noEntryAlloc`),
  `VerifiedCCSpec/C/Libc/Stdio.lean` (`printf`, `puts`, `fputs`,
  `putcharS` and the caller `hostedTopS`) and
  `VerifiedCCSpec/C/Libc/Alloc.lean` (`malloc` and `free`), and are not
  repeated here.
- **Termination, operations during a call, and divergence**: `exit` and
  `abort` at any time it has control, after operations (`EnvMem`); during
  an external call, operations with the call still pending (`envStep`)
  and silent steps (`envIdle`). With the external-contract format these
  are now in both semantics, which closes the spike's gap above (*Silent
  divergence of an external function*). The target checks no contract,
  so it carries no trace in its states; the C semantics' contracts see
  the whole trace so far. **Not covered: the environment's activity at
  the top level** (nothing pending; PR 21's seventh review). There is no
  `envStep` then, and the state is final: the environment's operations
  and output with nothing pending reach the trace only as the operations
  of the next call in, `exit` or `abort`. An environment that acts at
  the top level and then never calls in or ends the process (reading the
  units' exported state, or writing output, for ever after the last
  return) has those operations in no trace, so the theorems say nothing
  about them; the behaviour they relate ends at that return
  (docs/C-SEMANTICS.md, *Restrictions*, 10). The memory those reads
  start from is constrained, though: the return carries the data memory
  at the return (`Open.Step.retOut`'s snapshot, `byte data.dmem`), and
  a return the source witness actually matches (one before the source's
  trace is cut off, by undefined behaviour or by an environment
  violation) has a source return whose snapshot
  satisfies `C.Mem.SnapOK`: every byte of a live shared object is
  mapped, even one with no value in the source, and agrees with the
  source's byte wherever `intByte` defines one (#36's snapshot part,
  decision 61:a). That fixes
  the bytes at the boundary; later environment activity is in a trace
  only as the operations of a later event that carries them, and
  top-level activity that no such event follows is in none.
- **Startup** (`closedLTS`): the startup code calls `int main(void)`,
  at the label `main`, with no arguments and an `int` result (the
  driver's freestanding startup contract; the closed target boots at
  the address of the label `main`, subject to the call-in conditions,
  and reads no function symbol or signature there, `Open.CStep.boot`, so
  the form is a premise of the proposed whole-program corollary, not of
  boot; the closed C semantics boots that form and `int
  main(int argc, char *argv[])`, `C.MainDef`, whose target side, the
  System V entry stack, is not modelled yet). The no-argument form is
  an assumption of the driver's freestanding startup and of the
  proposed corollary only, not of either closed semantics: the
  main theorems (`compile_refines`, `compile_no_stuck`, `compile_safe`)
  are about the open semantics, which start with the environment in
  control and neither require nor make a call of `main`, so they
  establish nothing about process startup and exit, for `int main(void)`
  either; the whole-program corollary over `closedLTS` is not proved
  (docs/design/COMPILER-ARCH.md, *Open points*; PR 21's tenth review).
- **Foreign definitions of the declarations** (`LinkLoaded.objsFit`,
  `LinkLoaded.declsFit`, integration round 3): every object our units
  declare with a size and use or retain (`F.objs`: a symbol no unit
  uses or retains, `C.Linked.retained`, is not listed, and a listed one
  contributes every unit's sized declaration of it, used there or not,
  so `declsFit` checks each one's alignment) and
  no unit defines is defined by a
  foreign object symbol at
  least as large (`objsFit`), at an address that is a multiple of the
  declarations' alignment, with its declared extent inside one foreign
  non-`.text` piece, disjoint from the declared extents of the other
  `F.objs` objects. `F.objAligns`
  has an entry for each unit whose merged declaration of such a used,
  undefined symbol (its `GlobalVar`: `extern int a[]; extern int a[4];`
  in one unit is one sized declaration) has no size there (`C.objSize`
  is `none`: for example an array of unknown length, or an object of a
  structure or union type incomplete in that unit, C17 6.2.5p22, or a
  complete type the model gives no size; a complete enumerated type has its compatible integer type's size since docs/design/ENUMS.md E1b), whether or not that unit uses it and
  whether or not another unit's declaration gives the symbol a size,
  and `declsFit` (d) checks each one's alignment. Such an entry's
  declaration is unused in its unit: a used declaration has a size
  (`C.Linked.WF.objTypes`, `C.DeclTypeOK`), so every object our units
  declare and use is in `F.objs`, and its block's size
  (`C.InitBlock.objEnv`) is that size. **The semantics has no object of
  incomplete array type** (#1107): the environment's block of an
  `extern int a[];` that no declaration completes would have no bound,
  since `Main.ImageMem` ties a block's bytes and address to the image
  but not its size, and a startup memory with a block shorter than the
  foreign definition would be an `ImageStart` the statements may choose,
  from which a defined `a[1]` is undefined. Admitting such objects first
  requires tying that block's size to the image's symbol size in
  `ImageMem`, a change to VerifiedCCSpec/Correctness.lean, with the
  matching fit in `Open.LinkLoaded`. Every
  declared foreign function (`F.extNames`) and every external has an
  address inside a foreign `.text` piece whose labels include it, and its
  link symbol is marked as a function (`declsFit`). An `F.extNames`
  function only dead code names must have an address too: the image
  check's contract rule already refuses an image without one, so this
  missing-address strengthening makes the driver accept no fewer images.
  (The image check's object-kind rule does add a refusal: a declared
  foreign function whose selected ELF symbol is not an `STT_FUNC` is
  made a function by its contract only if it is an `STT_NOTYPE`
  (`RawSym.notype`); an `STT_OBJECT` or an allocated `STT_COMMON` (the
  ELF gABI's *Symbol Table* has it keep the type `STT_COMMON`, which the
  reader classifies as an object; #1068), global, weak
  or a shared object's localised definition, `RawSym.obj`, is not, even
  in an executable section, nor is a symbol of any other type. An
  `STT_GNU_IFUNC` symbol never reaches this rule: the reader refuses a
  file with a selected global or weak `.symtab` definition of one or any
  `.dynsym` entry of one, and keeps no local one.)
  That makes its
  address a foreign function symbol's, which `ForeignRet` excludes as a
  return address: a call in's return address can equal the start of a
  function when a `noreturn` call ends the previous function, and our
  indirect call there would otherwise be a return out. Every label our
  pieces mention has an address (`declsFit` (e)), as a link resolving
  every reference of the sections it keeps gives; the pieces are those
  the link placed, so a section `--gc-sections` discarded is not one.
  When the link has a split common tail (`Link.Linked.commonTails`: the
  foreign suffix past our units' part of a common allocation, the
  environment's storage outside the interface), `declsFit` (f) asks two
  range checks and one placement rule. Each range `[lo, hi)` checked
  must end at or before each tail `[tlo, thi)` starts or start at or
  past its end (`hi ≤ tlo` or `thi ≤ lo`): the source extent
  `[a, a + n)` of every `F.objs` entry, and the recorded range of every
  object symbol the interface declares (`objRanges`, from the symbol
  table's size), so a symbol whose recorded size reaches into a tail
  is refused even when its source extent ends before it. A range may
  meet a tail exactly at either boundary; an empty range strictly inside
  a tail fails both inequalities and is refused. And an
  `F.objAligns` label with no `F.objs` entry has an address at or past
  the end of every tail, since its block, of positive size
  (`C.InitBlock.objEnv`), has no checked extent. A link with no common
  allocation has no tail, and (f) holds at once.
  Both are
  decidable checks of the linked program (as is `LinkLoaded.volsFit`,
  milestone 4, `Open.volsFit`: each volatile object's extent must keep
  apart from the declared extents of the objects of `F.objs`; it
  holds when the units have no volatile object, as every unit the
  compiler accepts until volatile part (c), and the linked-image check
  does not check it). Rejecting an image that fails these checks is
  sound, since the theorems assume them. The checks are the loader
  model's own restrictions, stated on symbol kinds, sizes and addresses
  rather than on C types, so a rejection is not by itself evidence of
  undefined C. Many rejected images are undefined (a definition of the
  other kind, or of a type incompatible with a declaration, C17 6.2.7p2;
  declarations with inequivalent alignment specifiers, C17 6.7.5p8), but
  not all: a matching modelled object symbol of size zero, as a
  hand-written definition with no recorded size gives, fails `objsFit`
  when `F.objs` asks a positive size of it (below); an
  address less aligned than a declaration's alignment does
  not show which alignment specifiers the definition was written with;
  and the link's arity gate refuses an assembler-defined foreign
  function with no arity metadata that our pieces reference
  (`LinkError.noArity`; an unreferenced one stays in the link) although nothing
  in its C is undefined. The
  placement `declsFit` also asks (a declared object in a foreign piece
  that is not `.text`, a declared function in a foreign `.text` piece)
  is not C17's: it is a restriction of the loader model, so an image
  that places a compatible object elsewhere (a read-only object in an
  executable section by a linker script, say) is rejected though its C
  is defined, which is sound but incomplete (Codex's seventh review of
  PR #142). `objsFit` does not distinguish a symbol whose size is missing
  (an ELF symbol with no recorded size, as for a hand-written
  definition) from one that is too small, so a failure of it is a
  failure to establish an object's extent from the symbol table, not
  evidence of undefined C: the loader rejects such an image, which is
  sound but incomplete (Codex's sixth review of PR #142). The
  linked-image check establishes `objsFit` and `declsFit` (not
  `volsFit`) for C units (`lean-cc --check-image
  --c-unit`, which carries their source interface, `CUnit.ifaceOfTagged`
  with the driver's unit tags replayed (`CUnit.uniqueTag`), to
  `ImageCheck.ifaceProblems`; `checkFile_nil`; PR 21's second review;
  and the driver's own check after a link of C it compiled,
  `CUnit.ifaceOfTagged` with the invocation's unit tags);
  with a registry unit (`--unit`, no source) they are assumed.
- **The foreign functions our units call** (`Open.extNamesOf`,
  `Iface.extNames`; PR C2c, replacing integration round 3's
  `Open.extOf`): the names of the functions declared with external
  linkage that no unit defines, in a unit that uses them (`C.usedSyms`),
  whatever their type. They carry no signature: a call's arguments are
  matched by `AbiMatch` at the call, so the open boundary
  (`Open.Boundary`) has no arity bound and an unused header declaration
  with seven parameters asks nothing (the loader assumption's
  `X64.Boundary.arity` still bounds the link's externs with arity
  metadata, until #552). The loader assumption places each in foreign
  `.text`, at an address of its own among `Iface.extNames` (`declsFit`
  (c), `Open.Boundary.extInj`), so that our call to it
  is a call out and its address is no return address.
- **The source's initial state** (`Main.ImageStart`, `Main.ImageMem`;
  PR 21's second review): the statements choose the source's startup
  memory among those matching the loaded image (the static objects'
  blocks only, `C.Linked.statics`: the symbols', then the string
  literals', each placed at its label's link address, revealed or not,
  by the placement facts the initial memory records, `Main.pin`, ledger
  decision 49:d; a foreign object's bytes the loaded bytes as integers),
  and the safe-program corollary asks safety
  of these only. Excluded from the guarantee: **the uses of a pointer
  that a foreign component stores in its data at startup that need
  provenance its load does not rebuild** (a relocated `int *p = &x;` of a foreign
  `static int x`). Such a pointer is integer bytes in the initial
  memory, and a unit's load of it (an object or `void *` pointer)
  rebuilds it from the candidate blocks live
  and exposed at the load (`C.Mem.Decode.ptrInts`, `C.Mem.IntToPtr`;
  docs/C-SEMANTICS.md, *Restrictions*, 7, gives the cases), which need
  not include the original object, so a later use that needs its
  provenance can fail where C17 defines it, and the guarantee ends
  there. This is the same exclusion as the foreign thread-local
  premise's (*What the concurrent semantics assumes of the
  environment*, below), for foreign data: an execution in which a unit's
  use of the rebuilt pointer, or of a pointer, integer or byte derived
  from it, has a source outcome other than the one C17 gives the
  original pointer is outside the guarantee. Examples, not a complete
  list, are those docs/C-SEMANTICS.md, `c17-154`, gives (blocking on
  #818): once the block the pointer normalises to at the use
  (`C.Mem.norm`) has died, an equality comparison, a test against null
  or for truth, a conversion to an integer, and passing or returning it
  (a read of a byte copied from it is `C.Mem.intByte`'s, docs/C-SEMANTICS.md
  `c17-143`). A foreign object that the linked units declare and one of
  them uses has its block from startup (`C.Linked.syms`, `C.usedSyms`,
  `C.InitBlock.objEnv`, under the conditions given there), so it is
  among the candidates for an address inside or one past that modelled
  block: a foreign `int a[2] = {0, 7}; int *p = a + 1;`,
  declared and used in our units, gives `*p` the current value of
  `a[1]` where the load of `p` still reads the startup address. The
  block's size is the one the declarations give: with only
  `extern int a[];` in the units `objEnv` asks only a positive multiple
  of `sizeof(int)`, the sizes available being left to the startup
  memory and placement (`Main.ImageMem` under the main statements), so for a
  foreign `int a[4]` it may be one `int`,
  and then the address that `p = a + 2` holds at startup lies beyond
  that block's one-past bound (C17 6.5.6p8).
  The placement of unrevealed blocks (internal statics) is the image's
  (PR 21's fourth review, issue #29): the source cannot choose an outcome
  of `&a + 1 == &b`, or an address, that the image cannot have, and
  whether its static initialisers are defined (`C.StartupOK`) is decided
  under the image's placement (docs/C-SEMANTICS.md, *Restrictions*, 9). A
  foreign function that hands out a pointer to its own storage with no
  block (no linked unit declares and uses it under any name, and no
  earlier announcement gave it a block still live) must announce the
  storage by an allocation (`EnvOp.alloc`, in that response or an
  earlier one) for the units to recover its provenance, with writes of
  its bytes (`EnvOp.write`) where a later read needs their values (the
  return's contract sees the shared view from before the response's
  operations, `C.Step.extRet`, so it checks a write of the same
  response through the event's operation list): the returned pointer is rebuilt from the candidate
  blocks live and exposed after the response's operations
  (`C.Step.extRet`, `C.OfAbi.ptr`, `C.Mem.IntToPtr`), so it recovers the
  storage only where the storage's block is among them, and otherwise
  a later use that needs that provenance can fail, where the guarantee
  ends. Whether the contract requires the announcement is the
  contract's own choice (in VerifiedCC/Target/ForeignStaticTests.lean,
  `unannounced_envBad`, `announce_allowed` and `second_get_unannounced`:
  a first `get` without the announcement is not allowed, one with it
  is, and a later one is without it). A permitted return that decodes continues (`C.Step.extRet`,
  `announce_step`); among the other responses, `C.EnvViolation` gives
  an `envBad` step (`C.Mem.EnvBadOps` is one of its premises) and
  `C.Step.envPlaceUB` a `wrong` one under `C.Mem.EnvPlaceFail`'s
  guards (`env_ret_place_ub`); the exact cases are those definitions'.
  Read-only foreign storage cannot be announced (docs/C-SEMANTICS.md,
  *External contracts*; *Restrictions*, 8; PR 21's third review).
  A pointer from the environment is not checked for alignment
  (`C.OfAbi.ptr`); converting it to a pointer that only adds qualifiers
  is defined (C17 6.3.2.3p2, `C.addsQuals`); any other pointer conversion
  by `C.Conv.ptrToPtr` not from `void *` asks `C.ptrAlign` in the
  unit's program (6.3.2.3p7; a structure's or union's alignment from its
  composite table).
  In a program the driver's frontend profile accepts, an implicit
  `pointerToPointer` conversion that removes a qualifier between pointees
  of the same type and GNU alignment (`C.qualsOnly`), which
  `C.Red.convQualImplicit` keeps unchecked, arises only from a
  comparison's operand conversion (LeanCFrontend Elab/Expr.lean:889);
  assignment, argument and return discards are frontend errors
  (`conv.discards-qualifiers`, tests/lean/VoidPtrTests.lean), and the
  atomic builtins that make one are refused (`profile.atomics`;
  tests/intake/reject/atomic-store-discards-const.c).
  **The environment's announcements are of storage the process can
  write** (milestone 6; the coordinator's ruling on #169's eighteenth
  to twentieth reviews): an `EnvOp.alloc` announces only storage the
  process can write. This is a premise of this project's contracts, not
  a C17 guarantee: C17 7.22.3p1 says so of the standard
  memory-management functions only (`malloc`, `calloc`, `realloc`,
  `aligned_alloc`), and nothing in C17 rules out a foreign API that
  returns a pointer to read-only storage; a contract that announces
  one is outside this premise (#169's twenty-first review). The pages of `PT_GNU_RELRO` after relocation never
  qualify: the loader has made them read-only (`mprotect`), and no
  allocator hands them out. The model refuses an announcement whose
  span holds a byte of them itself (docs/design/CODE-MODELS.md, D5). An
  announcement of no byte, `.alloc a 0`, spans none, so `Open.Ops.alloc`
  admits it wherever `a` is (`ImageTests.relro_page_alloc`); in the
  source, a zero-length announcement is a contract violation
  (`C.Mem.EnvBadOps.allocBad`), a rule of this project's contracts, as
  C17 7.22.3p1 leaves the result of a zero-size request
  implementation-defined. The check gives the
  foreign component the nonempty candidate ranges of its
  `PT_GNU_RELRO` headers (`Component.relro`, the ranges
  `ImageCheck.relroRanges` reads, their ends rounded down to pages as
  glibc rounds them). In an image the check
  accepts, every nonempty candidate is in `Linked.relro`,
  and `Linked.toImage` makes it read-only besides the `.rodata` hull,
  so `Open.Ops.alloc` refuses an announcement touching it, as it
  refuses one in `.rodata`. That covers the foreign storage there
  outside the footprint (typically the GOT, `.dynamic`, a foreign
  unit's local `.data.rel.ro.local` objects). What replaces the former
  premise that the environment never announces those pages is a chain
  of three steps. First, the loader fact below: the loader protects
  exactly that range, from at most one header, as the check requires
  (`ImageCheck.relroCountProblems`; with none, there is no range),
  rounded as described. Second, `Link.link` keeps a component's range
  only if it meets no other component's piece and no object our units
  may modify (`Linked.relroKept`): no kept range holds a byte of another
  component's piece or of a nonempty extent of an object our units may
  modify. The link with commons (`Link.linkWith`, docs/design/COMMONS.md;
  the link the main correctness statements read, `LinkedFrom`, while
  `Link.link` stays the opaque checker's model) filters the
  candidates first by the placed owner (`Linked.relroCandidatesWith`): a
  nonempty candidate is dropped when it meets a nonempty piece of
  another component that is not foreign, or a nonforeign common piece
  (our part of a common allocation); a range meeting only other foreign
  components' pieces or the foreign tail of a common allocation survives
  the candidate filter; `relroKept` then drops, as for `Link.link`, a
  range that meets an object our units may modify, even when every piece
  it meets is foreign. Our units' components carry no ranges (`relro := []`), so
  every range is a foreign component's, and no range makes our data
  read-only, whatever the foreign components Theorem 1 quantifies over. Third, the linked-image check refuses every image whose
  model dropped a range: `ImageCheck.modelWith` compares the file's
  nonempty ranges with the link's `Linked.relro`
  (`Problem.relroDropped`), in every full linked-image check (`--unit`,
  `--c-unit`, a standalone `--check-image=FILE` replaying the file's
  unit records, and the driver's), whatever the foreign symbols' recorded
  sizes; `--loader-only` builds no model, so has no kept ranges to
  compare. Two other checks can refuse such images too, but neither
  covers every dropped range alone:
  `ImageCheck.dynamicProblems` (the `relro` problem; its predicate is
  in *The dynamic loader* below), and
  `Open.objsFit` checks that each object symbol named by an object the
  interface declares (`F.objs`) records at least our declaration's size,
  and `Open.declsFit` that a matching object symbol exists and that the
  declared span, aligned as declared, lies in one foreign data piece
  (the declared bytes, not the symbol's recorded ones). What `modelWith` alone catches is an object our
  units may modify, outside `F.objs` (or with no interface), whose
  symbol records fewer bytes than we declare, with the range meeting
  only the declared tail beyond the recorded extent, and no other
  dynamic check applying (`ImageTests.model_relro_only`). So a
  checked image drops no range, and the model and the process agree on
  the checked file's `PT_GNU_RELRO` pages (the coordinator's ruling on
  PIC PR 2), in a run that keeps them protected. The model fixes them
  read-only for the whole run, so the agreement assumes the pages stay
  read-only: a later foreign `mprotect` that makes one writable is
  outside it (a platform assumption C17 does not
  give; a repeated `PROT_READ` changes nothing). The private contents
  and the presence of a mapping there are another matter: the model lets
  the environment change them unlisted (`Open.Private`, `Open.Scribble`)
  as it does elsewhere in private memory, so the agreement is about the permissions of the actual
  run, not a constraint the model puts on the environment. It holds for
  the operations the model checks against read-only data: our units'
  stores (`X64.Image.perms`) and the environment's allocations
  (`Open.Ops.alloc`). An environment write (`Open.Ops.write`) needs only
  a mapped byte there, as in `.rodata`: the model does not enforce the
  loader's `mprotect` on foreign writes. That is all they agree on: the
  model reads no shared library's headers (`libc.so.6`'s own RELRO is
  outside it, as are its pieces), and it models `.rodata` as the byte
  hull of its pieces rather than as the pages the loader maps.
- **The top-level caller** (`C.EnvSpec.topLevel`, PR 21's third review):
  the environment's calls into the units with nothing pending, and its
  `exit` and `abort` then, are checked against the top-level caller's
  contract, part of the trusted environment specification like every
  `Contract`; a forbidden one is the environment's violation. The
  safe-program corollary is so about safety in that environment, not
  for every ABI-valid top-level call.
- **Address space**: the environment's private bytes are below `2 ^ 47`,
  the canonical lower half (`X64.Canonical`), which is the C semantics'
  `Mem.addrBound` too.
- **Objects that cannot all be placed below the bound** (issue #309,
  docs/design/RESOURCE-FAULT.md; `VerifiedCCSpec/C/Mem.lean`,
  `Env.lean`, `Args.lean`, `Step.lean`): see `Block.Fits`,
  `Mem.Consistent`, `Mem.Placement`, `Mem.KeepsBound`, `EnvOps.alloc`,
  `EnvBadOps.allocBad` and `ArgsMem.mk` (and the proved lemma
  `Proof.CStep.alloc_consistent`). The trust is that these rules are the
  model's, not C17's: C17
  sets no limit on the number of objects (5.2.4.1 gives minimum
  capabilities, and 6.5.2.2p11 requires recursive calls). For the target's exhaustion, see
  `Open.Step.guard`; for when the theorems allow it, `Beh.Improves`. For
  the rules of restriction 1, see `SemTestsRestriction1.table` (issue
  #313; the legacy per-placement rules, #375). For the target's
  addresses, see `Bridge.MemInv.placement` and `MemInv.keepsBound`. The
  statement text of `Correctness.lean` is unchanged (its dependency fingerprints
  change). Proof-level interfaces, such as the bridge's placement
  witness, did change.
- **Volatile accesses at the target** (milestone 4, volatile part (b);
  docs/TARGET-SEMANTICS.md, *Volatile accesses*): since PR C2c every
  instruction of ours that makes data accesses is one machine event
  listing them, from the accesses Kraken's step asks for
  (`Target.OutA`, `Open.memLabel`, the label of every `Open.Step` rule
  that fetches one of our instructions, one that ends in a fault
  included: it lists the step's granted accesses, and an empty list
  gives a silent step). The trusted matcher `AccsMatch`
  (*Volatile accesses* above, under the ABI matching) decides which of
  them are the source's volatile events. A volatile event matches an
  access of its kind, address and bytes (`AccsMatch.vol`), with no test
  of the ranges, and a memory `xchg`'s read and write of one span match
  one source volatile write (`AccsMatch.xchg`), the read needing no event
  of its own, and an instruction's read and then write of one span match
  one source `volRMW` (`AccsMatch.rmw`). The static volatile ranges, which come from the source
  and the link, not the compiler, decide the accesses that match no
  event: one that touches no volatile range is skipped (`skip`), and one
  that touches a range ends the block with `forbidden`. The open semantics does not read the compiled program's
  table of volatile accesses (`Link.VolAcc`, `Object.vols`), which the
  link still carries and the linked-image check carries unchecked (until
  volatile part (c)'s c-2 every object compiled from C has an empty one:
  the lowering emits no volatile access). The trust is that the
  hardware makes exactly the data accesses Kraken's semantics asks for,
  each once and as one access (an event does not say whether the bus
  splits a misaligned access). Automatic volatile objects have no range
  (*Known gaps* there).
- **Distinct foreign definitions** (`C.LinkEnv`,
  `VerifiedCCSpec/C/LinkAttrs.lean`, and the semantics without
  attributes, which gives each symbol the environment defines its own
  block): the environment's definitions of distinct external symbols the
  units refer to are distinct objects and functions. A foreign component
  that defines two of them at one address (an alias in a foreign unit,
  glibc's `environ` and `__environ`, or a foreign strong alias of `v`
  overriding a weak `w` of the units) makes `&w == &v` true in the
  executable and false in the semantics. For objects of a nonzero
  declared size the linked-image check enforces it among the objects of
  its interface: `Open.declsFit` (`LinkLoaded.declsFit`) puts the objects
  of `Iface.objs` at disjoint addresses. That interface is built from the
  units (`Open.objsOf` leaves out every symbol a unit defines), so it
  does not see the case above, a foreign definition overriding a weak
  `w` that a unit defines: a check of an image of units with attributes
  must build the interface from the resolved units
  (`Linked.Resolves`), where `w` is the environment's, before it can
  rely on this. No such check exists yet. The compiler's intake refuses
  an attributed definition (it skips only declarations its unit does not
  refer to, docs/C-SEMANTICS.md), so a unit-defined weak `w` never
  reaches the compiler, and no compiled program reaches this. For
  functions it does not yet (`declsFit` asks only that a
  declared foreign function lie in foreign `.text`), so **a program that
  compares the addresses of two foreign functions that are one function
  gets no guarantee about the result**; a queued trusted-target
  follow-up adds function distinctness to `declsFit`, with a reject test
  of the image check.
- **Volatile objects** (milestone 4, `C.VolStep`; docs/C-SEMANTICS.md,
  *Volatile accesses*): every volatile access is an event, and a
  volatile read decodes the object's current bytes in the modelled
  memory, each the last one written there, by the units or by the
  environment's modelled byte writes (`EnvOp.write` to a shared object during an external
  call, or in the operations of a top-level call in, `exit` or `abort`;
  and, during an `asm` block, a write in the block's own `asmStep` or
  `asmRet` to memory the block may write, which includes its memory
  output operands, shared or not, `C.Mem.AsmOps`: the block's callbacks,
  `exit` and `abort` carry input and output only); bytes an `asm`
  block's start made indeterminate stay so until written (`C.asmKill`: bytes of a
  write-only memory output that no memory input or read-write memory
  output covers). Changes outside the modelled steps (N1570 6.7.3p7: a
  memory-mapped device updated asynchronously, another thread, a signal
  handler) are not modelled, so **a program that relies on a volatile
  object changing outside the modelled steps gets no guarantee about the
  values it reads**. The initialisation of a static volatile object is
  not in the trace (its bytes are in the startup memory). An access
  through a non-volatile lvalue to an object defined `volatile` is
  undefined (C17 6.7.3p7 (N1570's p6), `C.RedUB.volObj`), so a program that makes one,
  `*(int *)&v` say, gets no guarantee; an atomic access through a
  non-volatile `_Atomic` lvalue is the exception, a volatile access with
  its event, more defined than C17 (`C.AtomicAcc.VolHit`, docs/C-SEMANTICS.md,
  *Atomics*, *Hits*). The check covers the storage the
  semantics tracks: the units' objects, automatic and static (those with
  a startup block), and an object foreign code defines that a unit
  declares and names, whose linked symbol carries the volatile bytes the
  unit's declarations give it (`InitBlock.objEnv`). The environment's own static
  storage (`EnvStatic`: the private statics of foreign code, and an
  object a unit declares but reaches only through a pointer foreign code
  passes, so that it has no symbol in the link) has no volatile bytes,
  though such an object may be defined `volatile`: an access to one
  through a non-volatile lvalue is not undefined here, as C17 6.7.3p7 (N1570's p6) makes
  it (docs/C-SEMANTICS.md, *Volatile accesses*). The environment's
  allocations (`EnvOp.alloc`) have no volatile bytes for another reason,
  which loses nothing for a genuine allocation: allocated storage has no
  declared type (6.5p6), so it holds no object defined `volatile`. An
  `EnvOp.alloc` that announces an existing foreign static
  (docs/C-SEMANTICS.md, *Foreign static storage exposed through a call*) gets no volatile
  bytes either, so an access to one defined `volatile` through a
  non-volatile lvalue is not undefined here, as for `EnvStatic`. A lvalue that names its object
  (`u.i`, `(&u)->i`) is judged by the member it designates, so `u.i = 1`
  is defined beside a volatile `u.v`; one through any other pointer is
  judged by the bytes it touches, so `int *p = &u.i; *p = 1;` is
  undefined here, though C17 defines it (`C.VolTouch`;
  docs/C-SEMANTICS.md, *Volatile accesses*).
- **The floating-point environment** (the floats slice, the ABI;
  docs/design/FLOATS.md, section 3, ledger decision 16; docs/PROFILE.md,
  *MXCSR* and *Floating point at external calls*). Kraken has no MXCSR
  and no x87 control word: its SSE operations are `lean-hardware-float`'s
  default-environment functions (round to nearest, ties to even, all
  exceptions masked, no FTZ or DAZ). Two premises on concrete
  executions, not contracts the model can check, so an execution that
  violates one is outside the theorems, not `envBad`:
  - **Control bits**: at every transfer of control into compiled code
    (process entry, a return from foreign code, a callback from it), the
    MXCSR control bits are `0x1F80`'s and the x87 control word is
    `0x037F`. At entry the psABI gives these (§3.4.1); across calls they
    are callee-saved (§3.2.1), so foreign code may change them while it
    runs if it restores them before every transfer into compiled code,
    and such executions are covered. Compiled code never writes them: the selection subset
    has no `ldmxcsr`, `fldcw`, `fxrstor` or `xrstor` (and Kraken has none
    of them). So they hold whenever compiled code has control, and
    Kraken's SSE semantics is the hardware's there. A callback entered
    with a changed rounding mode violates the premise.
  - **Status flags**: in a covered execution, no foreign component's
    observable behaviour (its results, its memory effects, its events
    and its I/O) depends on the MXCSR status flags or the x87 status
    word as they are when compiled code transfers control to it. Neither
    semantics has the flags. A unit's own test of them is undefined when
    the code was translated with `FENV_ACCESS` off (C17 7.6.1p2, the
    default state being implementation-defined; GCC does not implement
    the pragma and treats it as off). The
    statement checker rejects every function-body pragma it reaches
    (`slice.pragma`) and, with the floats flag, every file-scope
    `FENV_ACCESS` pragma (`slice.fenv`). A direct call to a linked
    function that reads the flags (`fetestexcept`; `fegetexceptflag`
    stores them) is an external call
    in the source model whose results and effects may not depend on the
    flags as compiled code left them, by this premise: an execution where it does is outside what
    the theorems cover (a restriction of the model, as for a foreign
    component whose behaviour depends on flags the unit raised).
    These premises are about the hardware only. They do not make the
    unit's calls of the `<fenv.h>` functions defined C: under
    `FENV_ACCESS` off, setting a control mode (`fesetround`, even to the
    mode already in force) or testing a flag is undefined (C17 7.6.1p2),
    and the unit-side checks that would refuse such calls
    (docs/design/FLOATS.md, section 3) are deferred. The intake and the
    C semantics treat them as ordinary calls of external functions.
- **Not modelled:** a call in at an address that is not an entry, a
  jump into foreign code other than at an external's label or the
  innermost return address, concurrency, signals, `longjmp`.

### What the concurrent semantics assumes of the environment (milestone 10, planned)

docs/design/CONCURRENCY.md specifies these; they enter the trusted base
with the concurrency statements. **Handing over covers every form of the address**: where a premise below makes a foreign component's handing a unit a pointer to an object or function `envBad` (by a response, through memory a unit reads, or as an argument of a call into a unit), it also covers a pointer just past that object and the address's integer or byte representation that the unit converts back and uses, or that a contract it calls converts back and uses for the program (an access, validation or call of origin `prog`, CONCURRENCY.md 2.6) (6.5.6p8, 7.20.1.4, 6.3.2.3p5-p7: a `uintptr_t` token of a private `&local`, of `strerror`'s buffer, of `&__libc_single_threaded`, of `thrd_sleep`, of `putchar` or of `stdout`'s `FILE`), with an integer-return regression for each class (C4c and C6, CONCURRENCY.md 8).

- **Foreign atomic operations follow the target mapping** (CONCURRENCY.md 5.2, 6.2, 7.2): an atomic operation a foreign component performs on a shared object that the model replays as an atomic history action, and a fence it replays (`EnvOp.afence`, a `seq_cst` one at its barrier in the target's total order), inside `libatomic` or not, has the effects and ordering on the hardware of the target mapping (a `libatomic` helper a foreign component calls itself is that component's contract's effect, 5.2, and a non-word one, the 24-byte generic path's lock and `memcpy`, is covered only by that contract): 7.1's for an inline operation, 5.2's per-helper mapping for a call to a pinned `libatomic` helper (a locked operation, or a plain `mov` for `__atomic_load_N`), and 7.1's or a stronger one for an opaque component's own atomics (GCC's code is one implementation that does; a non-temporal store is outside the premise).
- **Platform premises of the store-buffer model** (CONCURRENCY.md, 2.2, 5.2, 5.4). Thread creation drains the creating thread's buffer before the child runs, and a thread's end drains its buffer before its `threadEnd` release; unmapping a page happens only after every pending store to it has reached memory, and the unmapping call drains the unmapping thread's whole store buffer; a thread stopped on one processor and resumed on another has its earlier stores visible to every processor before it runs again, and no store buffer is shared by two threads; and glibc's lock elision is disabled (`glibc.elision.enable` unset, the default), since a transactional critical section is outside the TSO model. These are platform facts, not derived from the SDM.
- **Mappings change only by whole pages, and permissions are fixed after
  loading** (CONCURRENCY.md 2.4, 5.2): the environment maps and unmaps
  whole pages, checked at start by `Tso.PageMapped`, and changes no
  mapped page's protection (`mprotect` is outside the model); a `PROT_NONE` page counts as unmapped throughout, so the pinned allocator's `mprotect` of part of a `PROT_NONE` arena reservation to read-write, in any thread that allocates, is a whole-page mapping. Both directions of a `PROT_NONE` transition follow one rule: to `PROT_NONE` is an unmapping, which the unmapping premise's conditions bind (no live modelled allocation or reservation on the page, no other thread's pending store to it); a foreign `mprotect` to `PROT_NONE` of a page a modelled access still reaches is the reprotection the permissions premise excludes. A new
  thread's stack and guard, which the pinned glibc maps and protects
  before the thread exists, enter the model at `spawn` as 2.4's
  completed layout, the inaccessible guard as unmapped; the premise
  binds the modelled mappings from then on.

- **Foreign code shares no thread-library state with the units**
  (CONCURRENCY.md, 2; the 2026-12-17 narrowing ruling), other than
  through the C11 `<threads.h>` calls the units make. Thread-library
  state is the TSS keys and their values, the `atexit` and
  `at_quick_exit` handler lists, condition-variable waiters, mutex
  ownership, once flags, the thread-handle map, glibc's
  `__libc_single_threaded` byte (a foreign component that hands a unit
  a pointer to it is `envBad`, CONCURRENCY.md 2.2) and the like, together
  with the synchronisation and attribute objects that carry them. If a
  unit and foreign code touch the same such state anyway (a foreign
  `tss_set` of a key a unit created, a foreign `atexit` or `at_quick_exit` registration in a process
  whose units register handlers, a
  foreign wait on or signal of a condition variable a unit waits on, a
  foreign lock of a unit's mutex, a unit's call on a mutex, condition
  variable or attribute object that a foreign component set up, a
  foreign join or detach of a thread a unit created, a foreign component handing a unit a thread handle it created other than through the unit's `thrd_current`, or a pointer to a C11 or `pthread_*` function whose direct use intake restricts or refuses (`mtx_init`, `call_once`, `mtx_timedlock`, `cnd_timedwait`, `thrd_sleep`, `thrd_detach`, `tss_delete`), or a thread-ending
  operation that foreign code issues from inside a unit's TSS destructor, or a unit's `tss_create` that, while some thread is in its destructor passes (between the start of 2.1's phase 1 and its `threadEnd`), reuses a key slot that a foreign `pthread_key_delete` freed during those passes: the pinned glibc clears a value, then reads the key's generation and its destructor separately, so the unit's destructor can be called with the deleted key's old value, against 7.26.6.1p3 and 7.26.5.5p2), that is
  `envBad`: it excuses the guarantee from that point, and is never the
  program's undefined behaviour. **Process-level steps are not such
  sharing** (the coordinator's process-level ruling): a foreign `main`
  returning, a foreign `exit` or `quick_exit`, foreign-created threads in
  the thread count, and the runtime calling a unit's registered start
  routine, destructor or exit handler are modelled (CONCURRENCY.md, 2.1);
  only foreign registration into the units' handler lists stays `envBad`.
- **The named library contracts describe the pinned glibc** (CONCURRENCY.md 6.2): a unit's call to a function that has a C4c contract (the `<threads.h>` calls, the allocator, `__errno_location`, the exit functions) binds to the pinned glibc's definition, not to an interposed one (for `atexit` and `at_quick_exit`, which `libc.so.6` does not export, to the matching `glibc-devel`'s `libc_nonshared.a` shims, which tail-call `__cxa_atexit` and `__cxa_at_quick_exit`; `docs/SOURCES.md`), and so does every call the pinned glibc makes internally on those paths to a symbol glibc supplies (`calloc`, `malloc`, `free` through its PLT); the process has **one instance of it**: foreign thread creation and termination, foreign `exit` and `quick_exit`, every thread's TSS teardown and every allocation a foreign component registers use the instance the units bind to, whose thread count, key table, handler lists and heap the contracts model. A foreign interposition on any such symbol, or foreign use of a second copy (one loaded by `dlmopen(LM_ID_NEWLM, ...)` keeps its own count, keys, lists and heap), is outside the premise, while the runtime dependencies those paths load (the system `libgcc_s.so.1` that `pthread_exit` loads for `_Unwind_ForcedUnwind`) meet the runtime-initialisation premise below, as the `libatomic` link premise binds the helpers; the statements do not check it, and 7.2 uses it where it maps a real execution.
- **Foreign components register an allocation before granting its
  deallocation** (CONCURRENCY.md 2.2; the round-129 ruling): a foreign
  component whose contract lets a unit free or reallocate a
  block from `malloc`, `calloc`, `realloc` or `aligned_alloc` registers it first (`EnvOp.mallocBlock`; the round-118 ruling: a `posix_memalign` block is lent, not registered); a
  block it only lends stays unregistered, and a unit's `free` or
  `realloc` of it is `wrong`; a foreign response that grants
  deallocation of an unregistered block is `envBad`.
- **Foreign code hands units no pointer into or just past private
  thread-local storage** (CONCURRENCY.md, 2.3): a foreign operation that gives a unit a
  pointer into or just past a thread-local object no unit declares (a foreign `tls_end()` returning `local + 2` for its `_Thread_local int local[2]`), in any form (above), by a response, by
  publishing it in memory a unit reads, or as an argument of a call into a unit (a callback's or a start routine's), is `envBad`; separately, a foreign thread-local object's initial pointer to or just past a foreign private object (`static int payload = 7; _Thread_local int *p = &payload;`, or `&payload + 1`, in a foreign unit, a `.tdata` initialiser) is integer bytes in the source, at startup and at each `spawn`, as a pointer in foreign data is (*The source's initial state* above). The original object has no block at startup, so a unit's load rebuilds it from the candidate blocks live and exposed at the load (`C.Mem.IntToPtr`): empty provenance, one candidate's block (an exposed neighbour's, an announced mapping's, or the object's own where restriction 8 of docs/C-SEMANTICS.md lets an announcement before the load give it one), or an ambiguity between a block that ends at the address and one that begins there. The rebuilt pointer behaves as its provenance does, not as the original pointer's, so a use that C17 defines for the original can be `wrong` in the source, or give another result. For example, with empty provenance: an access through it, `Mem.Resolve`; pointer arithmetic, `Mem.PtrAdd`, `p + n`, `p++`, `&p[i]` and `&p->m` included; a pointer subtraction or relational comparison, `Mem.SameObj`; a zero-length `__builtin_memcpy`, `Mem.ZeroArg`, 7.24.1p2 (6.6p7, p9, 6.7.9p4, 6.2.4p4, 6.5.6p7-p9, 6.5.8p5). With a block's provenance: such an operation outside that block, as `p - 1` from its start, and, once the block the value normalises to at the use (`C.Mem.norm`) has died, every use that needs the pointer live (`C.Mem.LivePtr`: an equality comparison, both operands normalised, a test against null or for truth, a conversion to an integer, passing or returning it, a volatile access of a pointer object holding it); a byte copied from its representation reads, after that block has died too, as the byte of its address (`C.Mem.intByte`, `C.Mem.fragAddr`) ([docs/C-SEMANTICS.md, `c17-154`](C-SEMANTICS.md#c17-154)). The premise is that **no unit's execution depends on the original pointer's provenance**: an execution in which a unit, on the initial value of a foreign thread-local `p` whose initialiser points into or just past foreign private storage (in the initial thread's instance or in one created at a `spawn`), or on a pointer, integer or byte derived from it, evaluates an operation whose source outcome for the rebuilt pointer is not the one C17 gives the original (the uses above are examples, not a complete list; [docs/C-SEMANTICS.md, `c17-154`](C-SEMANTICS.md#c17-154), blocking on [#818](https://github.com/kim-em/lean-verified-c-compiler/issues/818)), or in which such a pointer, or its integer or byte representation (`(uintptr_t)(void *)p`, 7.20.1.4, 6.3.2.3p1), reaches, as an argument or through memory, a contract whose rule validates it or accesses through it for the program (a named library contract or a foreign function's own, CONCURRENCY.md 2.6) and whose check or access then fails, or gives another result, where C17's would succeed (`strlen(p)`, whose program-origin read fails `SharedAt` when no block shared at the read covers the address; a zero-length `memcpy`'s validation, 7.24.1p2), is outside the theorem. An execution in which every use of such a pointer has the outcome C17 gives the original stays in; a non-volatile copy of the whole pointer (`C.Mem.Decode.ptrWhole`) always does. This is a hypothesis on the execution, not a condition the loader can check (foreign bytes are integers and the link model has no foreign relocations), and the implementing PR (C6, CONCURRENCY.md 6.2, which lists them) states it for the startup state and for each `spawn`, with regressions, at startup and at a `spawn`, that evaluate `p + 1` without a dereference and, for an initialiser `&payload + 1`, `p - 1`, each with no candidate at the load (empty provenance), one at each that loads `p` while an exposed neighbour that begins at its address lives, saves it, and tests the saved copy against null after the neighbour has died, and one in which a foreign `tls_end()` returns `local + 2` and the unit evaluates `tls_end() - 1`, `envBad` at the return, with its integer-return variant (CONCURRENCY.md 6.2; docs/C-SEMANTICS.md, *Restrictions*, 7). The `envBad` premise holds
  except `errno`'s slot, shared through `tlsShare`, which its owning thread registers before any foreign operation, on any thread, exposes it or before another thread accesses it, even when the address stays in foreign code (exposing an unregistered slot, or another thread's access to one, is `envBad`). This is apart from
  the premise on foreign C++ thread-local destructors.
- **Later threads are laid out as the target's `spawn` step requires** (CONCURRENCY.md, 2.4): the premise is 2.4's whole layout predicate, with its owner-only rule for the library's part of a TLS area (a thread-library contract's access to another thread's descriptor at and above `fsBase`, a joiner's futex wait, is that contract's, and a foreign POSIX call's on any thread whose ID foreign code holds, `pthread_getschedparam`, or on every thread for a process-wide call, the `setuid` family's `__nptl_setxid`, the foreign contract's and not sharing (above), as is the loader's copy of a module's initial-exec TLS initialiser into every thread's static TLS on a foreign `dlopen`, except a foreign join or detach of a thread a unit created, which stays `envBad` above). Among its conditions, each new thread's TLS instances are mapped and aligned at `fsBase + offset`, its stack, guard page and TLS area lie below `2^47` and above the null page, the guard page is unmapped and adjacent, the area is disjoint from the image and live environment allocations, no thread's buffer holds a store to it, and it misses every region still reserved for a live thread or for the last thread through exit processing. A layout that breaks them has no target `spawn` transition, so the execution is outside the theorem from that point, before any source `envBad`; the initial thread's TLS is instead checked at startup (`Tso.MainTls`). Likewise no later foreign object announcement (`EnvOp.alloc`, a POSIX-created worker's `&local` passed to a callback) overlaps a region reserved for a thread's stack or TLS area: such an announcement has no target transition and is outside the concurrent target's coverage.
- **The thread pointer's self-word holds the thread pointer** (CONCURRENCY.md, 2.4): the word at each thread's `fsBase`, which TLS address sequences load from `%fs:0`, equals `fsBase` at startup and from `spawn` on, and no environment step changes it.
- **The allocator hands off quiet memory** (CONCURRENCY.md, 2.4): when an allocation takes a byte, no other thread's store buffer holds a store to it and no other thread writes it before the allocation returns. An allocation that breaks this has no target transition, so the execution is outside the theorem from that point, as for the spawn layout.
- **The process-wide default thread attributes are glibc's initial ones.** `thrd_create` uses the defaults that
  `pthread_setattr_default_np` installs (CONCURRENCY.md, 2.2). `Intake`
  refuses a unit that references it (as every `pthread_*` name), and the separate-link driver a
  foreign object that does; the premise covers a call reached through
  `dlsym` or a pointer built at run time.
- **Foreign code respects the C11 and POSIX contracts, and
  runtime-internal behaviour is a premise, not modelled**
  (CONCURRENCY.md, 2.1, 2.6; the 2026-12-17 scope ruling). Part B
  specifies threads, TLS and termination for C17 programs whose foreign
  code respects those contracts. Assumed, not modelled:
  - **stdio at exit**: units make no stream call (CONCURRENCY.md 2.6;
    the stream model is docs/design/CONCURRENCY-STDIO.md's), and foreign code hands a unit no pointer to a stream function (a `putchar` supplied as a callback) or into a stream's storage (a `const void *` into a `FILE`): doing so is `envBad`;
    exit-time flushing and closing attempts to write out each stream's pending
    bytes, the output being what the host accepts, and removes the files that `tmpfile` created (7.22.4.4p4; a runtime that unlinks such a file when creating it meets this); and this runtime-only stream work, with `__assert_fail`'s diagnostic write to `stderr` (7.2.1.1p2) and any stream work `abort` or `_Exit` does (7.22.4.1p2, 7.22.4.5p2), calls no unit function, directly or from a foreign callback, and every foreign callback it reaches returns to it (none ends the process, by `_Exit`, `quick_exit`, `exit`, `abort` or a signal, nor otherwise fails to return): an execution that breaks this (a foreign `fopencookie` stream, buffered at `exit` or installed as `stderr`, whose callback is or calls a unit function, or calls `_Exit(23)`) is outside the theorem; in every other execution the process ends as 2.1's exit rule, or for a failed assertion 2.1's `abort` rule, gives; and a returning callback's effects that a unit can observe (a store that a compiled worker reads before the process ends) are ordinary environment operations of the thread doing that stream work (the exiting thread, or the thread whose `__assert_fail` writes the diagnostic; CONCURRENCY.md 2.1, 2.6), replayed under the C17 corollary as a foreign call's are;
  - **C++ runtimes**: foreign C++ code makes no callback into the units
    outside the modelled calls, and the cleanups (destructors and
    `catch` blocks) that `pthread_exit`'s forced unwind runs touch no
    object the units use and have no observable effect except through ordinary environment operations;
  - **runtime initialisation and resource limits**: the scope is the thread-library state at `e_entry` and the `RLIMIT_*` limits' effect on the pinned glibc's start-up and thread creation. The process reaches `e_entry`, where `Tso.init` takes over, with the runtime's initial thread-library state as far as the units can meet it: exactly the initial thread and no creation outstanding, no handler on either exit list that is a unit's function, and no TSS or `pthread_key_create` key with a non-null destructor (no unit function runs before `e_entry`, so no unit-created key, value or synchronisation object survives into it; a library constructor, run by `ld.so` before `e_entry`, that leaves a worker live, or that, itself or through a unit, registers a unit's function with `atexit` or `at_quick_exit` or creates a key with a destructor, is outside the premise; its registration of a foreign handler, a C++ static object's `__cxa_atexit` included, and its null-destructor key are not, and a foreign key's destructor is the foreign thread-local destructors premise's, below; a later `pthread_create` is an ordinary `spawn`; 7.26.5.5p2–5, 7.22.4.4p3, 7.22.4.7p3 make these decisive), and starts with a soft `RLIMIT_STACK` that is `RLIM_INFINITY` or below `2^47`, and the runtime pieces thread creation and termination load (the system `libgcc_s.so.1` for `pthread_exit`'s `_Unwind_ForcedUnwind`) load and initialise whenever first needed, so glibc's default-stack size calculation does not overflow and `thrd_exit` reaches its destructor passes (CONCURRENCY.md 2.1, 2.2). **Resources suffice wherever the C model has no failure result**: a genuine resource limit reached by a runtime call whose C contract has no failure outcome (including one met after `thrd_create` has returned success) is not reached: an execution that reaches one is outside the theorem, as with the `RLIMIT_STACK` and `libgcc_s` cases; this does not cover a call whose contract has a failure result, which stays modelled (`thrd_create`'s `thrd_error`, `tss_set`'s `thrd_nomem`, an allocation's null result with `ENOMEM`); exit-time stream output stays what the host accepts, as the stdio premise above says;
  - **the kernel serves the runtime's system calls**, in two parts. (1) **No interference**: no `seccomp` filter, security-module policy or other mechanism inherited from the launcher denies, alters or fakes the result of a system call that the program's runtime (the pinned glibc and the compiled units) makes, other than a denial that the pinned glibc answers with a fallback whose path the contracts follow (`clone3` denied with `ENOSYS`, after which glibc restores `errno` and calls `clone`; CONCURRENCY.md 12, round 80). (2) **Kernel behaviour**: under (1), each such call behaves as the kernel documents it. The process-wide termination call ends the process with the status passed (a parent's `wait` or `waitpid` sees its low eight bits, `status & 0377`, POSIX `_exit`; C17 7.22.4.4p5 leaves the host form implementation-defined). The calls made at start-up, in a thread's start and end, and on the paths of the named library contracts (the named library contracts above: the `<threads.h>` calls, the allocator, `__errno_location` and the exit functions; and `abort`) take effect as requested, or fail only by a genuine resource limit; a documented outcome that the runtime handles by retrying, by a fallback, or by ignoring it and continuing is neither, and stays inside the premise (a futex wait's `EAGAIN` when the word changed before the kernel compared it, which glibc retries; `EINTR` where the runtime retries it; `start_thread`'s `madvise(MADV_DONTNEED)` returning `EINVAL` on a stack locked by `mlockall`, which teardown ignores). This concerns the kernel's documented outcomes only: a denied or altered call is (1)'s, however the runtime handles it. Where the contract has a failure result, that result covers a resource-limit failure, which stays modelled (`thrd_create`'s `thrd_error`, `tss_set`'s `thrd_nomem`, an allocation's null result with `ENOMEM`; stream output is what the host accepts, as the stdio premise above says). Where it has none, the runtime-initialisation premise above (resources suffice) covers it; section 5's rule, under which a compiled frame's stack exhaustion is a witnessed guard fault, is unchanged. Named instances: where glibc has enabled `rseq` at start-up, each new thread's `rseq` registration in `start_thread` succeeds, so a thread whose creation succeeded does not abort in registration; whether it then reaches its start routine is left to scheduling, with no fairness assumed, and to the process not ending first (CONCURRENCY.md 2.1, 3.3; C17 7.26.5.1p2, 7.22.4.5p2); a futex wait returns only outcomes the runtime's waiting paths handle without a fatal error, so a valid `thrd_join`, `cnd_wait` or contending `call_once` waits and completes as 2.2's contracts say (C17 7.26.5.6p2, 7.26.3.6p2, 7.26.2.1p2); and `exit_group` from `_exit` ends the process with the status passed (its host form as above), so `exit`, `quick_exit`, `_Exit`, a hosted `main`'s return and the last thread's implicit `exit` end the process as 2.1 says (C17 7.22.4.4p5, 7.22.4.5p2, 7.22.4.7p4, 5.1.2.2.3p1, 7.26.5.5p5). Observed with the call denied: "Fatal glibc error: rseq registration failed", "The futex facility returned an unexpected error code" (status 134), and `_exit` ending in `SIGSEGV` (status 139). An execution in which a call's outcome breaks (1) or (2) is outside the theorem;
  - **thread-owned runtime results**: foreign code hands a unit no pointer to `strerror`, `strerror_l`, `strsignal` or `dlerror`, which intake refuses (CONCURRENCY.md 2.3), and no pointer into any storage that the pinned runtime owns for a thread and frees when that thread ends (`strerror(1234567)`'s or `strerror_l`'s unknown-error message, `strsignal(SIGRTMIN)`'s buffer, a formatted `dlerror` message, through a foreign wrapper such as a `message()` returning one), by any route (a callback's argument, a factory's or wrapper's result, or memory a unit reads); doing so is `envBad`, as for a stream function, and a wrapper that returns a copy in storage outliving the thread is the positive control;
  - **foreign thread-local destructors**: no foreign component registers
    a C++ thread-local destructor (`__cxa_thread_atexit_impl`,
    `__cxa_thread_atexit`), a cleanup handler or a destructor for a
    POSIX TSS key it creates, and none cancels a thread.
  The separate-link driver refuses foreign objects that reference the
  cancellation and cleanup symbols (`-fexceptions` cleanup builds'
  `__gcc_personality_v0` and `__pthread_cleanup_routine` included, and
  glibc's legacy `_pthread_cleanup_push` family) and the C++
  thread-local destructor registration, a cheap enforcement of the
  premise; a registration reached through `dlsym` or a pointer built at
  run time, and hand-written assembly with its own unwind tables, are
  covered by the premise alone.
- **Runtime result departures the library contracts follow**
  (CONCURRENCY.md, 1.2.32-1.2.36): a `tss_create` that fails on key
  exhaustion leaves `*key` unwritten (C17 7.26.6.1p6 makes it
  indeterminate); a `tss_set` whose allocation fails returns
  `thrd_nomem`, not 7.26.6.4p4's `thrd_error`; a `thrd_create` that
  fails for lack of memory, before or in the clone, returns `thrd_error`, not 7.26.5.1p4's
  `thrd_nomem`; an `aligned_alloc` with an alignment of zero or one that is not a
  power of two, up to `SIZE_MAX / 2 + 1`, is not refused (one up to 16 is served by `malloc`, whose storage is 16-byte aligned; a larger one is rounded up to the next power of two) and attempts the
  allocation (which may fail with `ENOMEM`) instead of returning null
  (7.22.3.1p2), and above that bound returns null with `EINVAL`; an
  `atexit` registration can fail for lack of memory before 32 have
  succeeded (7.22.4.2p3; the `at_quick_exit` list starts empty before loader constructors run and
  takes 32, earlier foreign registrations included, without allocating), and once either exit processing has
  closed registration, a registration with the other API fails (C17 leaves unspecified only one that does not happen before that API's own call).
  The pinned glibc behaves so (observed). The predicate is 6.2's: the
  `tss_create` path changes a call's accesses, so an execution that
  takes it is outside the C17 corollary; the `tss_set`, `thrd_create`
  and `atexit` paths change only a result (their `errno` writes are
  ordinary accesses, under 6.2's hypotheses whatever the status), so an
  execution that takes one is covered only as a memory-model execution,
  not as evidence the result conforms. A successful `aligned_alloc` on
  that path is not result-only: it also creates a live block and, when
  it reuses freed storage, consumes the channel generations of its
  bytes' pending deallocations, so an execution in which it succeeds is
  outside the corollary (CONCURRENCY.md 6.2). The
  once-flag reset is a semantic departure, recorded in
  `docs/C-SEMANTICS.md` (`c17-125`).
- **Thread-termination and exit-handler detail follows the pinned glibc
  (decision 43)** (CONCURRENCY.md 2.1; the round-124 ruling): the TSS
  destructor passes (their order, their `TSS_DTOR_ITERATIONS` budget
  and the TSS state an exit handler then sees) and the capacity of the
  `atexit` and `at_quick_exit` handler lists are the pinned runtime's,
  with the departures it takes from C17 recorded as 1.2.30 (a
  destructor's `thrd_exit` restarts or truncates the passes), 1.2.31 (a
  pass clears a null-destructor key's value) and 1.2.36 (an `atexit`
  registration can fail for memory before 32 have succeeded).
- **A byte copy of a mutex or condition variable is the pinned
  glibc's to define (decision 43)** (CONCURRENCY.md 2.2; the round-129 ruling):
  `Intake` refuses every by-value use of an `mtx_t` or `cnd_t`; a write
  into a live one's bytes that intake cannot see retires it in the model
  (CONCURRENCY.md 2.2 states the rule), and whatever the pinned runtime
  does there is a permitted target behaviour; the contracts check no
  representation.
- **`libatomic` helper calls** are one atomic step each for their
  C-observable effects; the next subsection states that premise (the
  2026-12-17 scope ruling for #281).

### What the concurrent target model assumes of `libatomic` (milestone 10, planned)

docs/design/CONCURRENCY.md, 5.2, specifies these; they bind once the
concurrency PRs land.
- **Each `libatomic` helper call is one atomic step for its
  C-observable effects**, whether the call is direct or through an
  environment-supplied pointer under the generic foreign-call contract
  (the premise is about the helper, not the call form): its applicable
  effects take effect together (for an object-access helper, its access
  to the atomic object and its copies to and from the caller's buffers,
  `*val`, `*ret`, `*out`, `*expected`, `*desired`; for a fence, its
  fence; for a lock-free query, its answer), in one environment
  step of the calling thread, while the call is pending, for a call that crosses the unit boundary (a helper called within foreign code is that component's contract's effect), keeping the
  origins CONCURRENCY.md 6.2 assigns (under the generic contract, the access to the atomic object has origin `env` and the copies to and from the caller's buffers origin `prog`, so a race between two such calls' object accesses is `envWrong`), and keeping the
  store order below and the buffering it permits. The helpers'
  instruction sequences (their half-word copies, retry loops and
  internal samples) are not modelled. **A process-wide termination by
  another thread (`_Exit`, `abort`, a trap, or the final `exit` that
  stops every thread) inside a helper call, cutting its grouped effects, is outside
  the model.** The store orders the
  design relies on are stated with it, one per helper: the 1-, 2-,
  4- and 8-byte store, exchange, RMW and compare-exchange are locked
  whatever the order; the generic exact-width exchange writes `*ret`
  after its locked operation, whatever the C order; a failed generic or
  sized compare-exchange reads `*expected` before its locked comparison
  and writes it back after, so the write-back can still be buffered at
  return. For a named call, intake and dispatch refuse a statically
  misaligned or wrongly sized operand, and an operand found misaligned
  at execution goes `wrong` at a check at the call's entry (1.4, N5, 6.3.2.3p5 and p7, 6.5.3.2p4)
  before any helper effect or buffer access, so the premise covers only helper effects
  that execute after that check; a call through an
  environment-supplied pointer has no recorded site for that check, and
  the same width and alignment are an execution premise of it. Both
  conditions are on the atomic object, at the width the helper accesses
  (one byte for `__atomic_test_and_set_N`), not the caller's buffers, whose
  copies are ordinary accesses under their own requirements, and on
  object-access helpers only: a lock-free query (whose
  argument may be null, 7.17.5.1p3, footnote 260) and a fence access no object and
  take only the one-step premise, in either call form.
- **Single-copy atomicity and fast strings are abstracted**
  (CONCURRENCY.md 5.4, D7): the model performs every access, and every
  store of a fast-string instruction, once and indivisibly. Of SDM
  11.1.1's guarantees the model uses only those for naturally aligned
  accesses of up to 8 bytes, unaligned 16-, 32- and 64-bit ones within a cache line and
  locked instructions (not the AVX 16-byte moves), and SDM
  11.2.4.1 lets a fast-string store be repeated or reordered within the
  instruction. The difference is observable only to a concurrent
  conflicting access, which is a source race charged by the two
  accesses' origins (3.3), so the theorem's guarantee does not depend on
  it.
- **Named entry points bind to the pinned runtime**: every direct call
  that gets a named entry point's contract (the sized helpers, the
  lock-free query, the flag functions and the fences) resolves, in the
  linked image, to that entry point's definition in the pinned
  `libatomic` below. For the four generic helpers' generated calls only the address is
  checked (Part B's `HelperRefsOK`, over the sites #228's flag marks: site and relocation against the recorded
  binding); that the recorded address is the pinned runtime's definition is this premise. A call through an environment-supplied
  pointer keeps the generic foreign-call contract.
- **An unmapping finds no other thread's pending store to the page**
  (CONCURRENCY.md 5.5, a premise outside `libatomic` that the same
  target model uses): when the pinned allocator or the kernel removes a
  page's mapping, no live allocation or reservation remains on it and
  no other thread's store buffer holds a store to it,
  the allocator's silent writes after a `free` included. The source
  sees no such store, so it has no verdict to give. The unmapping call
  also drains the unmapping thread's whole store buffer, not only its
  stores to the page (CONCURRENCY.md 5.2).
- **A mapped page has the image's permissions while it stays mapped**, on every byte a modelled access reaches (a page's other bytes, alignment padding or `.eh_frame` past a `.rodata` hull, may differ), one present at startup included, which no foreign component reprotects (`mprotect` to `PROT_READ` or `PROT_NONE`)
  (CONCURRENCY.md 5.2): write permission comes from the fixed image, so
  a page a foreign component maps later and exposes to compiled code
  (a `PROT_READ` buffer passed to a callback) is writable exactly where
  the image's permissions say; and no two virtual bytes the model sees alias the same writable storage (a page mapped twice with `MAP_SHARED` is outside the model: TSO drains a store to one virtual address; CONCURRENCY.md 5.2, 5.5).
- **The pinned runtime**: `libatomic.so.1.2.0` from the package
  `libatomic-14.2.1-7.amzn2023.0.3.x86_64`, SHA-256
  `02fef229ee9bee4d3373d21857c92da7b90b054af70dcd3a87620031975f4ae8`,
  checked by the hardware tests before they run. On the AMD host the
  guaranteed atomic operations and locked-operation atomicity of SDM
  11.1.1–11.1.2 and the x86-TSO properties of SDM 11.2.2–11.2.4 that
  5.2 and 5.4 rely on are a
  hardware premise too.
- **Not a `libatomic` premise: the lock-free-query fold.** When the
  frontend folds `__atomic_is_lock_free` or `atomic_is_lock_free` to a
  constant, it does not evaluate the argument (CONCURRENCY.md 1.2.15)
  and no helper call occurs; a query that does not fold is an emitted
  helper call under the named query contract and the named-entry-point
  binding premise above. The driver's pre-fold gate admits only a null
  pointer constant or `&` of an identifier naming a static or automatic
  object as the pointer argument (CONCURRENCY.md 1.2.15, 1.4), whose
  evaluation reads, writes and commits nothing and is never undefined,
  and refuses a size or null-pointer argument whose constant fold
  overflows (1.4), so the fold erases nothing observable.


## 3. The loader assumption `Loaded` (`X64.lean:390`)

`compile_correct` and `spike_correct` take `Loaded I s₀` as a hypothesis.
The loader and the OS must establish it of the initial machine state.
The proof does not check it.

| Field | Statement | Used by the proof | Why it is assumed |
|---|---|---|---|
| `Loaded.code` | no byte of any code range `[lo, hi)` of `Image.code` is mapped as data | no | Kraken fetches instructions from `exe`, not from memory. A store that could change code bytes would make the model unfaithful. With `Step.sameDom` this keeps code and data apart in every reachable state (`Loaded.code_star`, `Target/Loaded.lean:421`), so every read or write of the code is refused (`Image.perms` grants only mapped bytes; `loaded_code_refused`, `codeRead_denied` in `Spike/TargetTests.lean`) |
| `Loaded.codeHi` | every code range ends below `2^64` | yes (`compile_correct`'s call of `setup_of_compile`, `CodegenProof.lean:647`) | execute permission compares unsigned addresses |
| `Loaded.guard` | `[guardLo, stackLo)` is unmapped | yes (its call of `refines_of_setup`, `:649`) | exhaustion must fault, not overwrite memory below the stack |
| `Loaded.stack` | `[stackLo, top)` is mapped | yes (its call of `refines_of_setup`, `:649`) | the frames the compiled code uses exist |
| `Loaded.top` | `top < 2^64` | yes (its call of `setup_of_compile`, `:647`) | no stack address wraps |
| `Loaded.last` | the byte at `2^64 − 1` is unmapped | yes (its call of `refines_of_setup`, `:649`) | no access wraps past the end of the address space onto mapped bytes: the first span Kraken checks for a wrapping access, `[a, 2^64)`, is refused |
| `Loaded.codeDisjoint` | of every two code ranges, one's upper endpoint is at or below the other's lower endpoint (an empty range included) | no | each loaded object's code is its own range, and the ranges describe a mapping of the address space |
| `Loaded.codeSep` | for every code range `[lo, hi)`, `hi ≤ guardLo` or `top ≤ lo` (endpoint order: an empty range inside `[guardLo, top)` fails it too) | no | no instruction is fetched from the guard or the stack, and no fault is excused at an address mapped as code |
| `Loaded.order` | `guardLo ≤ stackLo ≤ top` | no | without it an inverted range could satisfy `codeSep` with code inside the declared guard (fourth spike review) |
| `Loaded.boundary` | `Boundary I` (`X64/Machine.lean`): no instruction directive at an intercepted address (an external's or `envRet`'s, `Intercepted`); an intercepted address lies inside a code range (`inCode`, `Image.InCode`; with `codeSep`, so outside the guard and the stack, `Loaded.offStack`); every external has at most six arguments (`arity`); two externals at one address are the same; no external at `envRet`'s address; no exported function at an intercepted address; every external has an address (`extAddr`); `envRet` has one if a function is exported (`envAddr`); every exported function's label is at an address whose directives may be fetched (`entryFetch`) | no; for an image of a compiled unit it is a theorem (`boundary_of_compile`, `Spike/CodegenProof/Compile.lean`, from the layout's code range) | the `Image` invariant that externals have stubs of their own, holding no code of the unit. Without it an image could mark an exported function as external, and the environment's `callIn f` would be followed at once by `extCall f` without one instruction of the unit; `tinyMis_not_loaded` (`Spike/CodegenProof/Example.lean`) checks that such an image is not `Loaded` (twentieth review). The boundary's labels must also resolve (twenty-first review): otherwise an external with no label, an exported function with no `envRet` (no `callIn` step), or an exported label at no instruction (stuck right after `callIn`) was loaded; `extNoAddr_not_boundary`, `envNoAddr_not_boundary`, `entryNoInstr_not_boundary` (`Spike/TargetTests.lean`). Twenty-second review: an external (or `envRet`) at an address in the guard or the stack, where no instruction is, was loaded, and `extCall` (`retOut`) would intercept a jump there with no guard check; and an external of seven or more arguments was loaded, at whose address the machine has no step (`extCall` passes six registers); `extGuard_not_boundary`, `extSeven_not_boundary`. For a compiled unit both are part of `boundary_of_compile`, which uses `externs_le` (code generation rejects calls with more than six arguments). Twenty-third review: requiring only `offStack` still let an image put `envRet` (or an external) in mapped non-executable data outside the guard and the stack, where `retOut` (`extCall`) would intercept a jump with no fetch check; now `inCode` (`envData_not_boundary`). The stubs are in the code, so `boundary_of_compile` no longer takes `codeSep` |
| `Loaded.extent` | the executable's start address plus the sum of its directives' sizes is at most `2^47` | no; for an image of a compiled unit it is a theorem (`extent_of_compile`, `Spike/CodegenProof/Compile.lean:433`, from the layout's code range `hcode` and every code range ending at most at `2^47`) | no directive's address wraps round the address space. The executable may run past the code range on either side: a linked program's executable is its pieces in address order (`Link.Linked.exe`), and of its data sections' labels and data directives none does work when fetched: only an instruction does (`Fetch` asks, of the group of directives at `pc`, for an instruction of positive size, every instruction of positive size, every other directive inert, and every directive's extent inside the code range). Issue #244: the premise is now only this no-wrap bound. Until then it also asked that the start address be at least `codeLo`. lld places `.rodata` below `.text`, so a linked program's executable starts at its `.rodata` piece, below `codeLo`, and `LinkLoaded` was vacuous for every lld link in that layout (its lowest piece, read-only data, below `codeLo`; lld's default). Nothing relied on that conjunct: `Fetch` and `Boundary` bound what may be fetched by the code range itself. It was produced by the helpers `extent_of_compile` (`Spike/CodegenProof/Compile.lean:433`) and `fix_extent` (`Spike/CodegenProof/Fixtures.lean`) and decided directly in the fixture proofs `Target/LinkTests.lean` `fixture_loaded` and `CompiledLoadedTests.cc_link_loaded`. `fixture_loaded` (`Target/LinkLowTests.lean`) is a `LinkLoaded` witness with `.rodata` below the code; the mutant `x64-extent-code-start` restores the conjunct and is killed by it. PR 10's first review: the bound was `codeHi`, which no linked program with data meets, so `LinkLoaded` was vacuous for them; `fixture_loaded` (`Target/LinkTests.lean`). Twenty-fourth review: an oversized directive could wrap a later instruction onto an external's stub, where `Boundary.stub` cannot see it (Kraken's `directivesAtAddress` returns only the first group of directives at an address); `wrapStub_not_loaded` (`Spike/TargetTests.lean`) |
| `Loaded.labels` | `LabelsResolve I` (`X64/Machine.lean`): every label any directive of the executable references (Kraken's `Directive.usedLabels`: a `jcc`/`jrcxz` target, a label in a relative `jmp`/`call` target, an immediate, a displacement or a data `word`) has an address | no; for an image of a compiled unit it is a theorem (`labels_of_compile`, `Spike/CodegenProof/Compile.lean`: every label the code references is an `ite`/`loop` label of the same statement, a function of the unit or an external with a stub, `compiles_labels`, `labels_mem_of_compile`) | Kraken evaluates an unresolved label to its opaque `unresolvedLabel`, so without this a taken `jcc` to a missing internal label passed `Fetch` and `Step.exec` continued at an address the model does not determine. Twenty-fifth review: `Boundary` required only the boundary's labels to resolve; `missJcc_not_loaded` (`Spike/TargetTests.lean`) |
| `Loaded.canonical` | `Canonical I s₀.data.dmem` (`X64/Machine.lean`): every code range ends at most at `2^47`, `top ≤ 2^47` (so the guard too) and no byte at or above `2^47` is mapped | no; for the compiled fixtures it is checked directly (their addresses are below `0x20000`) | x86-64 in 48-bit mode faults on a non-canonical address, which Kraken's flat 64-bit address space does not model: an instruction fetch or a data reference raises the fault of the segment it uses: `#SS` through SS (by default an `rsp`- or `rbp`-based address, unless a segment override selects another segment), `#GP` otherwise; the model treats each as an address fault. User space is the lower canonical half `[0, 2^47)`. With it (and no step mapping a byte, `Loaded.canonical_star`, `Target/Loaded.lean`) every access touching a non-canonical byte is refused, so it faults (`failHw`, or the permitted `fault` only if its first unmapped byte is in the guard) and never completes, and a `pc` at or above `2^47` fails `Fetch` and is stuck: the model never continues where the hardware faults. Twenty-fifth review; `highCode_not_loaded` (`Spike/TargetTests.lean`). The model remains a flat address space below `2^47`: it does not distinguish the `#GP` or `#SS` the hardware raises from the other failures (`failHw`, stuck), all of which the compiler must rule out |
| `Loaded.readOnly` | every range of `Image.readOnly` ends at most at `2^47` (as `canonical` asks of every mapped byte; `2^64` until PR 10's first review, `roHigh_not_loaded`) and lies outside `[guardLo, top)` | no (every image of the spike has `readOnly = []`, a hypothesis `hro` of `compile_correct` and `spike_correct`) | the loader maps a linked program's `.rodata` without write permission, and `Image.perms` refuses a write of it (`rodata_write_refused`, `Target/LinkTests.lean`); read-only data on the stack would make the frames unwritable (`roStack_not_loaded`). Added in milestone 3 |
| `Loaded.stackAlign` | `stackLo % 16 = 0` and `top % 16 = 0` | yes (milestone 3: `Bridge.FlatLayout.WF` asks it of the stack, `Proof.Emit.layout_wf_of_gaps`) | the psABI (§3.3.3, *Page Size*) allows only power-of-two pages of 4KB to 64KB, so the stack's lowest mapped byte above the guard and the end of its mapping are page boundaries; and `%rsp` is 16-byte aligned at process entry (§3.4.1). Integration round 3; `unaligned_stack_not_loaded`, `unaligned_stackLo_not_loaded` (`Spike/TargetTests.lean`); the loaded fixtures' stacks are page aligned |

The fields marked "no" are not needed by the current proof (`boundary`,
`extent`, `labels` and `canonical` are not used by it, and the first three hold of every image of a compiled unit whose
externals, exported functions and `envRet` are the unit's, which
`compile_correct` already requires). They are
still hypotheses, because they make the target semantics describe a real
process. The theorem then cannot rest on an image no loader produces.

## 4. The other hypotheses of `spike_correct` (`EndToEnd.lean:130`)

**Facts about the compiler's own output.** The theorem is about that
output, so these are not trust assumptions:

- `hc`: `compile (ConstProp.transfProg fm P) globalAddr = .ok out`.
- `hov`, `hsl`, `hga` fix the flat layout `L` used inside the proof. `L`
  has only these three fields (`Flat.lean:46`), so `L := ⟨I.stackLo,
  globalAddr, out.frame⟩` always satisfies them.
- `hmem`: `f₀` is the byte view of `s₀`'s memory, so
  `f₀ := byte s₀.data.dmem` satisfies it.

**Facts about how the output is placed and linked.** The linker, the
loader and the link configuration must establish these. The proof does
not check them. Milestone 3's linked-image check is to check the first
three against the bytes loaded.

- `[l : WellFormedLayout out.code]`: the start address and the size of
  each instruction. Its fields `no_overflow` and `unique_labels` are
  checked, but it is trusted that the assembler encodes each instruction
  in that size at that address.
- `hexe : I.exe = out.code.toExecutable`: the loaded code is the
  compiler's output, laid out by `l`.
- `hcode`: the code lies inside one executable range of `Image.code`.
- `hext`: the image's external functions and their arities are those
  the output declares (`out.externs`). Each is a label with a stub of its
  own (checked inside the proof from `out.code`).
- `hexp`: the functions the environment may call are exactly the
  source's exported functions.
- `henv`: the environment's return address is the label
  `Codegen.envRet`.
- `globalAddr`, an input of the compiler: every global is at a fixed
  address, chosen before compilation (absolute addressing, no
  relocations in the spike). `InitRel.globals` (below) requires the
  loader to put each global there.

**The guard width** (`hguard : I.guardLo + guardSize ≤ I.stackLo`, with
`guardSize = 4096`, `Codegen.lean:49`). The loader and the OS must
provide a guard of at least 4 KiB below the stack. The code generator
rejects frames and objects larger than the guard, and probes each new
stack extent (`Codegen.lean:30–43`). So with this guard no stack access
skips it, and exhaustion is witnessed in the guard.

**The guard is fixed; Linux's main stack grows** (milestone 3; PR 21's
eighth review). The model's guard stays unmapped, and a stack access
into it ends the behaviour (`Open.Step.guard`, `fault`). Linux gives the
main stack no fixed guard: an access below its mapping extends it (up to
`RLIMIT_STACK`) and succeeds. The guarantee is narrowed accordingly: with
`stackLo` the bottom of the initial mapping, a real execution is covered
up to its first access below that mapping (there the model says
`fault`, which the theorems allow after any source trace prefix), not
beyond. A program whose stack stays within the initial mapping is
covered in full (docs/C-SEMANTICS.md, *Restrictions*, 11; FOLLOWUP-2: a
fixed stack with a mapped-out guard in the startup, or a model of
growth).

**Gaps inside the `.rodata` hull are reserved** (milestone 3; PR 21's eighth review).
The image's `.rodata` is one read-only range when it has `.rodata`
pieces, their hull (`Link.Linked.toImage`; the kept `PT_GNU_RELRO` ranges,
`Linked.relro`, are read-only besides it), and `Open.Ops.alloc` refuses
an environment allocation touching it. For an image whose `.rodata`
pieces lie in two loadable segments with unmapped pages between them (a far
read-only section), the environment is trusted to keep those pages free:
an allocation there is outside the target's traces, and the execution is
not covered from it on (docs/C-SEMANTICS.md, *Restrictions*, 12;
FOLLOWUP-3).

**The initial memory** (`hinit : Bridge.InitRel … m₀ f₀ I.top ta`,
`Bridge.lean:54–149`). This relates the source's initial memory `m₀` to
the machine's `f₀`. Its fields fall into two groups.

- *What the loader must establish of the machine memory:*
  - `placed` (`:62`): each object's target address `ta b` is
    8-aligned, nonzero, and does not wrap.
  - `disjoint` (`:68`): distinct objects do not overlap.
  - `contents` (`:75`): each object's bytes are mapped and hold its
    initial value.
  - `globals` (`:83`): each global is at `globalAddr`.
  - `stackMapped` (`:115`): the stack below `top` is mapped.
  - `stackAligned` (`:116`): `top` and `stackLo` are 8-aligned.
  - `stackPos` (`:117`): `0 < stackLo ≤ top < 2^64`.
  - `stackFree` (`:118`): no object lies in the stack or in the 16
    bytes below `stackLo`.
- *What makes `m₀` the program's initial source memory.* These are
  conditions on the source state, not on the environment: `fresh`,
  `allocated`, `alive`, `revealed`, `exposed`, `globalsAllocated`,
  `declared` (each global's block holds its initializer, and an exported
  global is shared and exposed at its address), `positive`,
  `onlyDeclared`, `injective`, `onlyGlobals`, `closed`, `sharedExposed`,
  `least`, `unobserved` and `ambFresh`. `overheadAligned` (`:121`)
  follows from `hc` and `hov` (`frame_aligned`, `EndToEnd.lean:82`).

**Satisfiable.** `tiny_spike_correct` (`EndToEnd.lean:225`) discharges
every hypothesis for a small program and image (`tiny_loaded`,
`CodegenProof.lean:705`), and `share_spike_correct`
(`Spike/CodegenProof/Fixtures.lean`) does so for an image with globals:
an exported global initialised with a pointer to a private one, which
`InitRel.closed` shares. So the hypotheses are not contradictory.
`spin_spike_correct` (`Spike/CodegenProof/Diverge.lean`) does so for an
exported `main` that loops forever, and the same file proves that the
compiled machine's behaviour is `.diverge [callIn main]`
(`spin_diverges`) and that the source's is the same
(`spin_source_diverges`), so the divergence case of `spike_correct` has a
compiled witness (`Behaves.diverge_of_cycle`, `Sem/Behaviour.lean`, builds
the infinite silent run from a state predicate that recurs after each
nonempty silent run). `react_spike_correct`
(`Spike/CodegenProof/React.lean`) does so for an exported `main` that
calls an external `f` forever, and the same file proves that, with an
environment that always returns `0` from `f` with no accesses, the
compiled machine's behaviour is `.react reactStream`, the stream `callIn
main`, then `extCall f []`, `extRet 0 []` forever (`react_machine`), and
that the source's is the same (`react_source`), so the infinite-trace
case has a compiled witness too (`Behaves.react_of_cycle`,
`Sem/Behaviour.lean`, builds the infinite run from a state predicate that
recurs after each run with the cycle's events).

### Linked programs (milestone 3, `Target/X64/Link.lean`)

A linked program is again one `Image` (`Linked.toImage`): the code range
is the hull of `.text`, the read-only data the hull of `.rodata` and the
`PT_GNU_RELRO` ranges the link keeps (`Linked.relro`; for a checked
image, all the nonempty ranges of the header a dynamic loader applies, *What the open target semantics assumes of the
environment* above), the stack the loader's
(`Linked.Stack`). Its loader assumption `LinkLoaded`
adds to `Loaded` that the link is well formed (`Linked.wfErrors = []`),
that its loaded objects do not interleave (`images`, `Linked.imageErrors
= []`: in address order the pieces of each object, `Piece.image`, form
one run; `Link.link` does not check it, as its components' pieces may
carry any objects. A link all of whose pieces are of object `0`, every
static link of our fixtures, meets it, `ImageRuns.imageErrors_of_image0`
in `Target/ImageRuns.lean`; the linked-image check refuses an image that
fails it, `ImageCheck.imageRunProblems`, `imageErrors_of_imageProblems`)
and that the initial data memory is the linked program's (`InitMem`:
every byte of a piece outside `.text` mapped, our units' `.rodata` and
`.data` holding their resolved directives' bytes, our `.bss` zero;
foreign data left open), and that every piece lies above address 0 and
outside the guard and the stack (`pieces`, integration round 3: the
loader maps the segments apart from the stack and nothing at 0, psABI
§3.3.2 and §3.3.4; assumed, the linked-image check could verify the
static half). `InitMem` and `Loaded.code` are discharged for
a produced image by the linked-image check (`LinkCheck.check_initMem`,
`check_code_unmapped`), *given* that the loader maps the image's
non-executable sections as they are in the file (`RawImage.dataByte`):
that, and that the image the check reads is the one the OS loads, stay
trusted. The ELF reader that builds a `RawImage` from a file
(`Target/Elf.lean`) is trusted to give the loader's view of it (bytes
from the segments' file offsets, permissions from the segments, which
must grant what the section flags ask for; docs/design/LINKING.md); `tests/link-image.sh` checks it on
`ld`'s output and on corrupted files, and `Target/ElfTests.lean` on
hand-built files. The encoder's bytes are what the check compares with
the image; they are read back twice more, each reading compared with the
model's instruction: by the asm library's decoder (`Disasm.decodeErrors`)
and by GNU `objdump`, the independent disassembler
(`Disasm.disasmErrors`, through the asm library's reader of `objdump`'s
text, `Encoding.checkText`), so a bug in the encoder passes only if the
decoder and `objdump` share it. `objdump` and that reader are trusted
not to accept a wrong instruction in the same way as the encoder.
`checkFile_nil` (`Target/ImageCheck.lean`) gives, for a file passing the
check, that its linked program is the `model` of the units, the
well-formedness and `InitMem` parts of `LinkLoaded` (and, from its
`imageProblems`, the `images` part, `imageErrors_of_imageProblems`), the unmapped code
(by sections and by segments), the boundary's address facts
(`Boundary.extAddr`, `extInj`, `extRet`), in an executable the entry
point (a shared object's is not validated; its exports pass
`sharedExportProblems` instead), the static
half of `Link.LinkLoaded.pieces` (no piece at address 0,
`zeroPieceProblems`), and, with the prototypes it is given (`protos`,
`ImageCheck.protosOf` of the C units; whether or not it is also given
their interface), that every declared foreign function with a
prototype of its name in `protos` is declared
(`--foreign=NAME:N[+M][:sse|:int]`) with that prototype's contract: the
numbers of INTEGER and SSE arguments of its fixed parameters, those the prototype specifies (all of
them, unless it is variadic, `printf`), and its result's class
(`ImageCheck.ForeignFn`, `protoOf`, `arityProblems`; PR 21's third
review; PR C3, which removes the link model's arity gates, does not
remove it, docs/design/ABI-MATCH.md, section 10). The
link model's arity of a foreign function is its INTEGER count, which
`LinkError.arity` bounds by six; the check refuses a contract with more
than eight SSE arguments (`sseProblems`; not part of `checkFile_nil`,
which needs no bound on them). With the interface `F` it is given, that
`Open.objsFit` and `Open.declsFit` hold (`ifaceProblems`, through the
one-pass `declsFitFast`). The driver runs one-pass versions of four of these checks (the
image check, the read-back, the relocations and our branches' targets:
`checkFast`, `readBackProblemsFast`, `relocProblemsFast` and
`callTargetProblemsFast`; `Target/ImageFast.lean`, issues #70, #94 and
#109), and builds the model and runs the boundary, export and dynamic
checks with a merge sort of the foreign labels and the labels' map
(`modelFast`, `imageProblemsFast`; issue #116), each proved equal to
what `checkFile_nil` names, so they add nothing to trust; the other
checks run as specified.
The statements' link premise
places each of our sections at a multiple of its alignment
(`LinkedFrom`, integration round 3); it is decidable and checked on a
produced image by `LinkCheck.alignErrors` (`basesAligned_of_alignErrors`; for the check's placements, `PieTransfer.model_alignErrors`). The whole premise follows
from a passing check (`Main.Handoff.linkedFrom_of_check`): for the
objects `compileObj` gives, the components the check places are theirs
(`place_component`; the check carries each object's table of volatile
accesses into its component unchanged). The checker's model `L` is a
`Link.link` result; the witness is `L'`, the `Link.linkWith []` link of
the same components at the default `.exe` profile (as `L` is, for a
checked shared object too, so it does not discharge a premise at the
`.lib` profile; *Shared objects*), equal to `L` in its pieces, boundary, symbols,
volatile table, RELRO ranges, profile and return label, with no common
piece, and with `L`'s image facts (`ImageOpaque.checkFile_nil_linkWith`).
`L'` is a `LinkedFrom compileObj` link at the placed bases, with no
common bases, and, for an `ET_DYN` image (a PIE or a supported shared object), at every bias `BiasOk` admits
`L'` moved by it is one at the bases moved by it (also in `linkedFrom_of_check`; `linkedFrom_rebase` is the general form, from fit and alignment hypotheses); that the bases are
where the image places the sections is what the code, data and symbol
checks compare. Foreign code is opaque: the
model never executes it, and intercepts every call to it at its labels
(`Boundary`), so its bytes are trusted to follow the SysV contract of
`docs/TARGET-SEMANTICS.md`. The model enforces the opacity: a foreign
piece holding an instruction (or any directive but a label or opaque
bytes) does not satisfy `Linked.wfErrors` (`notOpaque`; PR 10's first
review, `foreign_instr`), so no foreign instruction, which the check does
not compare with the image, is fetched. `LinkLoaded` is satisfiable for a
linked program with data (`fixture_loaded`), and the whole open loader
assumption `Open.LinkLoaded`, with a call/return trace of the open
process from it, for one with an entry (`Compile.OpenLoadedTests.id_loaded`,
`id_call_return`; PR 21's fifth review), and for a compiled unit with a resolved
import that also meets `Main.LinkedFrom compileObj`, with a trace that
calls out and returns (`tests/lean/CompiledLoadedTests.lean`,
`cc_premises`, `cc_call_return`; PR 21's seventh review). The compiler's
output there is checked by evaluation when the file is elaborated
(`cc_compiled`), not in the kernel: `compileUnit` does not reduce in the
kernel.

### Symbol visibility (issue #245)

`-fvisibility=hidden` (`Opts.hiddenDefault`) and the `default` and
`hidden` visibility attributes are honoured; `protected` and `internal`
are refused, as flag and as attribute (the attribute wherever it is
written, `Driver.VisAttr`, below). What is trusted:

* **The source side.** `C.Linked.WF` admits a visibility alone, default
  or hidden (`SymbolAttrs.visOnly`), and requires a C unit of the link
  to define every external symbol a unit declares hidden and refers to
  (`WF.visDef`: a hidden reference binds only within the static link, so
  a foreign or shared-library definition the semantics does not see is
  refused). Visibility thus decides whether a link is admitted (through
  `Linked.WF`, a premise of `openInit`); the steps and `ExportReach` do
  not read it. `WF.visDef` reads the references the elaborated AST
  retains (`usedSyms`: the global references of function bodies and the
  addresses of flattened initialisers; an operand the frontend does not
  keep, as `_Generic`'s controlling expression, is none of them):
  a discarded address (`(void)&x;`) still needs a definition, a
  restriction, though the compiler, as GCC, emits no relocation and no
  hidden symbol for it (`Emit.undefVis`). Resolution's `visDef` also
  reads typed initialisers, so a reference only there (`_Bool b = s;`)
  to a hidden `s` that no unit defines is admitted by `Linked.WF` and
  has no resolution. Sketch; the docstrings are normative
  (`Driver.BoolInit.boolInitPtrs`, `Driver.BoolInit.compInitBad`): the
  driver's source path refuses some such initialisers in the unit it
  checks, with two gates: `Driver.BoolInit` (a `_Bool`'s `s`, and the
  integer objects' and members' initialisers it scans) and the slice
  check, which refuses some forms `Driver.BoolInit` passes
  (`slice.builtin` for an overflow predicate in a pointer member). Not
  all: a pointer condition stays in the typed initialiser
  (lean-c-frontend#367), so a pointer object's or pointer member's
  `(a + 1) ? &b : 0` keeps `a` there only and passes both gates
  (tests/run.sh's `ri-922-cond`; issue #922). Resolving units whose
  only attributes are visibilities, on their primary entries (`globals`,
  `functions`; the shared-name entries' are not erased), with no
  inline-only definition, merged zero runs, not `Linked.plain`, in an
  environment where `Linked.nullSym` is false of every name, referenced
  or not (as `LinkEnv.plain`), gives, for every choice, those units with
  those attributes erased (`resolveWith_visOnly`,
  `VerifiedCC/C/VisErase.lean`). They are resolutions exactly when
  `ResolveOK` holds, whose own obligations (`symSpell`, `ldAssign`,
  `ldRefs`) `Linked.WF` does not state (`resolves_visOnly_iff`); a
  statement about resolution, beside which the closed start states have
  premises of their own (`closedInitA`). A plain link resolves to itself in `LinkEnv.plain` (`resolves_plain`; in another environment `resolveWith` still returns it, but a resolution also needs `ResolveOK`, which reads the environment). The theorems' `srcOf` does not take `Opts.hiddenDefault`,
  which changes only unannotated external definitions' visibility: in
  an executable, visibility changes no binding (`Link.lean` models
  none), so it has no C meaning until the shared-library slice
  (docs/design/LINKING.md, *Symbol visibility*). That an admitted
  executable's static link binds each reference as `Link.lean` does,
  whatever the visibilities of its definitions, is the trusted premise
  (a hidden reference no unit defines is refused, not bound); the image check below checks its
  result.
* **The linked-image check.** `visProblems` (`Target/ImageCheck.lean`)
  requires the image's first global definition of each name our units
  define strongly to have the visibility our units give it (`STV_HIDDEN`
  for a name a unit makes hidden, `CompiledUnit.hidden`, read from the
  symbol list of the verified compilation's assembly, or the replay's,
  `CUnit.unitOfObj`, not from an object file; `STV_DEFAULT` otherwise), and every name a
  unit makes hidden to have a strong definition in the image: a
  `STB_GLOBAL` one, or, in a dynamically linked executable, a localised
  one (below). It does
  not compare our weak definitions (none in the slice), or the foreign
  symbols our units refer to with the default visibility (an ordinary
  import), and a default definition of ours missing from the image is
  `LinkCheck.symErrors`'s to refuse. In a shared object, a default
  definition of ours that the image has only as a local symbol (a
  version script's `local:`, or a foreign object's hidden reference,
  which the linker merges and localises) has no global entry to compare,
  and `visProblems` does not refuse it (round 12 of PR #469). In an executable, the dynamic
  check already refuses every definition of ours in `.dynsym`
  (`dynExport`; a shared object's exports are `sharedExportProblems`'). The ELF reader's visibility
  (`Symbol.vis`, the low two bits of `st_other`) is trusted, and checked
  by `ElfTests.elf_sym_vis`. A hidden definition the linker made local
  in `.symtab` (lld always; GNU ld, in a dynamically linked
  executable, under an export selection or a localisation rule naming
  it, as `--export-dynamic-symbol`,
  `--dynamic-list` or a version script's `local:`, and under `--export-dynamic` in a dynamically linked
  executable (a static non-PIE link keeps them global), and in a
  PIE for a symbol an `R_X86_64_PLT32` relocation refers to, a call's or a
  tail call's branch; measured with the executables of tests/visibility)
  is checked, in a dynamically linked executable (a PIE or not), as a
  localised definition: the ELF reader keeps a local symbol the
  candidate rule below admits (`Elf.File.rawSymbols`, the rule PIC PR
  4a and 4b gave shared objects, extended to dynamically linked
  executables), and
  the model compares it at our definition's address, with its size and
  type (`LinkCheck.symErrors`), so a local symbol elsewhere is refused.
  (The candidate rule: a local function or object of nonzero size whose
  ordinary section index names an allocated, non-thread-local section
  holding it, whose name no
  other local symbol, section and file symbols aside, no non-local symbol
  of `.symtab`, defined or not, and no entry of `.dynsym` has,
  `Elf.File.localCandidate`.) A localised definition must stand for a
  hidden one, and have the visibility `STV_HIDDEN` (lld) or
  `STV_DEFAULT` (GNU ld): a protected or internal one is refused
  (`visibility`). In an executable, one the reader keeps for a name our units
  define with the default visibility is refused (`defaultLocalized`: the
  image binds the name locally, which the default visibility does not;
  the units checked may not be the ones linked, as with `--c-unit`
  without the original `-fvisibility=hidden`, or the linker made a
  default definition local, as a foreign object's hidden reference to
  it does in a PIE). Any other local-only hidden definition is refused
  (`hiddenLocalUnwitnessed`: a static executable, whose locals the
  reader does not read, a second local or a dynamic symbol of the
  name, as a foreign file-scope `static` of it, or a local symbol the
  candidate rule does not admit, a thread-local one aside, which is not
  read, `hiddenUndefined`), and in a shared object
  every one, for now (`hiddenLocalized`). A localised definition stands
  only for a hidden definition of ours: in an executable the model takes
  no foreign definition from one (`ImageCheck.modelWith`), so a reference
  of ours never binds to a foreign file-scope `static` that happens to
  have a unique name (tests/visibility's refstatic.c with sfoo.c, linked
  with the unresolved reference ignored, is refused). A hidden definition
  that stays global is checked, PIE or not.
* **References a compiler may drop or add (refused by the image check
  and the intake, conservatively).** A
  hidden declaration's undefined symbol makes the linked definition
  hidden (the linker takes the most constraining visibility), and
  whether a compiler emits it depends on the references its code keeps:
  GCC drops one in code it discards (`(void)x`, `0 && f()`, an unused
  `static inline` body) where this compiler may keep it, and keeps one
  this compiler's intake prunes. So the image
  check refuses a name our units make hidden that no unit of ours
  defines hidden itself (`hiddenByReference`; tests/visibility's
  dref.c with ddef.c): in an admitted image, the definition of every
  name our units make hidden is one a unit of ours makes hidden itself,
  whatever references are kept (a foreign definition of another name may
  be hidden on its own). That covers a reference this compiler keeps
  and GCC drops. The reverse direction, and the calls GCC adds, are
  refused by name: a hidden reference in an unused definition of a
  system header, which the intake prunes and GCC at `-O0` may emit
  (`Driver.prunedHiddenRef`, whatever the kept code refers to); hidden
  visibility on a library or reserved name, one GCC may call on its own
  (a C17 library function such as `memset`, `memcpy` or `fopen`, a math
  function, a POSIX or glibc name, or a name only GCC's builtins call
  (`puts_unlocked`, `printf_unlocked`: no glibc symbol), a
  name C17 7.1.3p1 reserves for every use, `__` or `_` and an uppercase letter: `ImageCheck.libraryName`, a conservative
  list; refused at the compile too, `CUnit.hiddenLibrarySymbol`), whose undefined
  symbol GCC emits default for a call it makes itself, and whose hidden
  definition GNU ld makes local in a PIE when such a call refers to it
  (`Driver.hiddenCallTarget` at intake, `hiddenCallTarget` in the
  image); and an unused system-header
  definition GCC at `-O0` may emit (the driver's root set, a
  conservative approximation of GCC's: a static function that is not
  inline, or whose inline declaration may follow its definition, a
  file-scope static object, and every removed definition these reach
  through internal references, a `static inline` helper one calls and a
  block-scope static of an emitted function included)
  that refers to an external name, which lean-cc prunes and whose call
  GCC may make through `R_X86_64_PLT32` (`Driver.prunedEmittedRef`; the
  driver refuses `-fkeep-inline-functions`, under which GCC emits the
  unused inline functions too; `-fkeep-static-functions` keeps only the
  roots, which the check counts at every optimisation level; and an
  emitted pruned body with assembly is refused whatever it names, since
  `stmtRefs` reads an `asm`'s operands only).
* **The frontend's merge (closed by a driver check).** lean-c-frontend
  keeps one visibility per symbol, the last written
  (`Elab.mergeSymbolAttrs`, and the attribute list's accumulation), where
  GCC keeps the first or refuses the conflict. `Driver.VisAttr` refuses,
  from the unit's tokens, any visibility attribute (in a GNU
  `__attribute__` or a C23 `[[...]]`, read from the tokens the parser
  sees, the pragmas it lifts taken out) whose argument is not one
  string, whose value is not default or hidden (wherever it is
  written, an unused declaration's too), or whose value is not the
  unit's first: a unit gives at most one visibility explicitly, so no
  symbol has two. It is an allowlist of positions: it admits a GNU
  attribute at file scope outside every parenthesis, not after a `*`,
  not on a tag and not in a `typedef` (and, for a future C23 dialect:
  lean-cc refuses `-std=c2x` today, a C23 one at file scope at the
  start of a declaration), and refuses every other (where GCC takes the
  attribute as a type's and ignores it, while the frontend could give
  it to the entity, and some where GCC honours it; nested in another
  attribute; a GNU and a C23 specifier side by side). It counts only
  entries of an attribute list (in C23, of the `gnu` namespace). It
  also refuses an explicit hidden in a unit with an assembler label,
  since GCC 11 emits an asm-named declaration's undefined symbol default
  whatever its attribute, where the backend hides it. What the checks
  establish: no symbol has two explicit values, none comes from a
  position where GCC ignores the attribute, and no asm-named
  declaration is hidden; the PR's gcc differentials (tests/visibility)
  test that the emitted symbols then agree with GCC 11's. A restriction (two declarators with different visibilities, and the
  positions outside the allowlist, are refused; docs/COMPLETENESS.md
  lists them with GCC's meaning); Lean's generated C passes, with
  `LEAN_EXPORT`'s default only. The check is the driver's, not the
  theorems'.
* **The driver.** `Driver/Build.lean` (`verifiedUnhonoured`) refuses
  the visibilities the backend does not carry out; the unit record
  (`vcc-unit-10`) and the AST record carry the visibility, and the
  record's proof identity includes `hiddenDefault`.

**A foreign component's external names** (`Component.extSyms`). A
foreign component's pieces are opaque (labels and `Link.blank` bytes),
so its `Component.mentions` and `Component.refs` are empty after a
successful link and say nothing about the names its object refers to.
The field `extSyms` (default `[]`) keeps non-local names (global, weak
or GNU-unique) its objects name and do not define, by the rule of the
reader that built the component (below). The link reads it nowhere, and
no current correctness statement uses a foreign component's value (for
our units it is `[]`, which `Main.Handoff.place_unitOf` records); it is
for the planned joint statement of an executable with `libc.so` (which
foreign objects name the loader's data objects, and which name a
section's `__start_`/`__stop_` bounds). The linked-image check fills it,
as trusted tooling:

* in the legacy check (`ImageCheck.modelWith`) the one foreign component
  stands for every foreign object at once, so its names come from the
  image (`ImageCheck.imageExtSyms`): the non-local `.symtab` symbols
  that a retained relocation (`--emit-relocs`) of an allocated section
  names outside our pieces, less the component's own definitions. A
  reference between two foreign objects to a name one of them defines
  is no external name of the merged component, a symbol whose binding
  the link made `STB_LOCAL` is not listed, and an image without
  retained relocations lists none: the component is not tied to any
  input object, so the check has nothing to compare it with;
* in the check of a link with commons (`ImageCommons.modelCommons`),
  each evidence component is built from one selected input of the
  witness, and gets that input's non-local undefined `.symtab` rows
  (`ImageCommons.inputExtSyms`; every non-local relocation target the
  input does not define is one, and a row may be named by no
  relocation); the check refuses a component
  whose names are not its input's (`Problem.foreignExtSyms`,
  `ImageCommons.extSymsProblems`, a model-stage problem). The opaque
  component gets the image's, as in the legacy check, outside our
  pieces, the evidence pieces and the common allocations.

What is trusted is that the readers select exactly these rows: the
input reader the input's non-local undefined rows, the image reader the
non-local names of the retained relocations it keeps; the input witness
itself is the standalone correspondence premise's, as for the rest of
the common evidence. The legacy merged component's `extSyms` is lossy (the cases above), so the planned joint theorem will read `extSyms` only of per-object foreign components, each tied to one input object as the evidence components are (for `libc.so`, by the MUSL-SH-5 check).

**A foreign component's GOT slots** (`Component.gotSlots`,
`Component.fixedLoad`; #859, docs/design/CODE-MODELS.md section 11). These
are candidate metadata. The link keeps in `Linked.got` the candidates
that pass the slot rules (`gotKept`, `Component.gotSlotBad`) and drops
the rest. Two candidates that reach `gotKept` and clash are both
dropped, so the kept ones of a successful link are for distinct names
and pairwise apart (`LinkWithFacts.gotKept_pairwise`). In the joint
link every candidate reaches it, a raw `$` spelling listed twice. The
link reads the component fields only to fill the two output fields:
`Linked.got` (the kept candidates) and `Linked.fixedLoad`
(`cs.any (·.fixedLoad)`). Neither `Linked.got` nor `Linked.fixedLoad`
is read by the link's checks, by the model (`Linked.exe`,
`Linked.model`), by the loader's checks or by any current correctness
statement. `Linked.wfErrors` still refuses every `.got` operand
(`modifier`) when the link reaches it. The slot metadata adds no premise
about any byte: a dropped candidate's bytes keep only the ordinary
mapping, initialisation and permission facts of whatever piece holds
them. The joint link renames slot names with the image's other names
and lists a candidate whose name as written holds a `$` twice, so that
the clash rule drops it while its range still counts
(`Link.renameComp`). No reader fills the fields yet. Our units' fields
are `[]` and `false` (`Main.Handoff.place_unitOf`). With empty candidate
lists the GOT is empty, and with no component's `fixedLoad` set the flag
is `false` (`LinkWithFacts.gotKept_eq_nil`,
`LinkWithFacts.linkWith_got_free`).

### The dynamic loader (lane D, dynamically linked executables)

A non-PIE executable linked against shared libraries with eager binding
(`gcc -no-pie -Wl,-z,now`; docs/design/LINKING.md, *Dynamically linked
executables*) passes the linked-image check when the reader
(`Elf.File.dynamicErrors`, `pltSymbols`, `dynDefSymbols`) and
`ImageCheck.dynamicProblems` accept it. Trusted, beyond the static case:

- **The kernel** loads the `ET_EXEC` file's segments as for a static
  image, and maps the interpreter `PT_INTERP` names (the reader requires
  the psABI's `/lib64/ld-linux-x86-64.so.2`, and the same bytes mapped,
  readable, at `PT_INTERP`'s `p_vaddr`, where the loader records the
  name; PR 21's ninth review) elsewhere.
- **The dynamic loader** (that interpreter, glibc's `ld.so`):
  - maps the shared libraries outside the executable's pages (their code
    and data are the environment's private memory, `Open.Private`, and
    their code is where its return addresses lie, `Open.EnvCode`);
  - runs with loader profiling off: `LD_PROFILE` unset, as with it
    glibc (2.34) relocates lazily whatever `DT_BIND_NOW` says
    (`dl_main` asks `_dl_relocate_object` for lazy relocation), and no
    `LD_AUDIT` module, whose binding hooks the loader may route PLT
    calls through. These are premises on the run's environment, not
    properties of the file: an image the reader accepts with eager
    binding flags can be bound lazily when profiling is on, or have its
    PLT calls routed through an audit module's hooks, so the
    eager-relocation guarantee below assumes both are off (#169's
    twelfth and thirteenth reviews). The PIE case below inherits them;
  - before transferring control to `e_entry`, applies every relocation
    (the reader refuses two whose fields overlap, so each byte is written
    at most once, in any order; PR 21's fifth review)
    of `DT_RELA` and `DT_JMPREL` (eager binding, `DT_BIND_NOW`/
    `DF_BIND_NOW`/`DF_1_NOW`, which the reader requires; `DT_PLTREL`,
    `DT_JMPREL` and `DT_PLTRELSZ` all present or all absent, and the two
    ranges disjoint, with no empty range strictly inside or at the end
    of the other, the layouts glibc's range merging applies whole,
    `Elf.File.relaLayoutOk`; PR 21's ninth review; `DT_JMPREL` as the
    tail of `DT_RELA` is refused, as GNU ld never emits it, PR 21's
    tenth review): a
    `R_X86_64_JUMP_SLOT` or `R_X86_64_GLOB_DAT` field gets the address of
    the named (versioned) symbol's definition in the global scope; a
    `R_X86_64_COPY` copies the definition's initial bytes into the
    executable, and every reference to the object, the libraries'
    included, binds to the copy; an `R_X86_64_64` writes `S + A`;
  - writes no other byte of the image, except the `DT_DEBUG` entry of
    `.dynamic` (foreign data: the check refuses a `.dynamic` that meets
    our pieces, `ImageCheck.dynamicProblems`, PR 21's fourth review; with
    `DT_DEBUG` the reader requires `.dynamic` to be in a writable
    loadable segment, so the write succeeds, PR 21's eighth review);
  - reads the dynamic section, the dynamic symbol and string tables and
    the relocation tables at the addresses the dynamic section gives,
    which the reader requires to be loaded from the file bytes it decodes
    (`Elf.File.loadBacked`), and, in a non-PIE, applies no relative
    relocations (`DT_RELACOUNT` is absent or 0; a PIE's are below). No
    relocation field meets any of
    the metadata the loader reads while it relocates (`Elf.File.loaderMeta`:
    the dynamic section and `PT_DYNAMIC`, `.interp`, the hash, dynamic
    symbol, string and version tables, the relocation tables and the
    ranges `DT_RELA`, `DT_JMPREL` and `DT_STRTAB` name; PR 21's sixth
    review; the ranges `DT_HASH`, `DT_GNU_HASH`, `DT_VERSYM`, `DT_VERNEED`
    and `DT_VERDEF` name, and the program-header table at `AT_PHDR`; PR
    21's seventh review), so no relocation changes an entry the loader has
    yet to consume, and its writes are the fields the reader decodes
    (`dynTargets`);
  - reads the hash and version tables at the addresses `DT_HASH`,
    `DT_GNU_HASH`, `DT_VERSYM`, `DT_VERNEED` and `DT_VERDEF` give, which
    the reader requires to be its one section of the table's type, loaded
    from its file bytes, and walks them by their own counts and links,
    which the reader requires to stay inside the table
    (`Elf.File.lookupTableErrors`: each hash entry a symbol index, every
    `DT_HASH` chain a bucket reaches ending at index 0, with no cycle, PR
    21's ninth review, every GNU hash chain ending inside the table, one version index per dynamic
    symbol, read without its hidden bit (`0x8000`), and each above 1
    defined by `DT_VERNEED` or by a `DT_VERDEF` entry not flagged
    `VER_FLG_BASE`, which glibc skips (#169's sixth review); 0 and 1,
    `VER_NDX_LOCAL` and `VER_NDX_GLOBAL`, are reserved and need no
    entry (#169's sixteenth review),
    with some entry naming an index above 0, so that glibc allocates the
    version array its relocation loop indexes (#169's seventh and eighth
    reviews), a
    `DT_VERSYM` present exactly when one of those is, as glibc's
    `_dl_check_map_versions` reads it then, PR 21's tenth review, the version
    chains exactly `DT_VERNEEDNUM`/`DT_VERDEFNUM` long; PR 21's seventh
    review; the GNU hash Bloom word count a power of two, as glibc's
    `_dl_setup_hash` asserts; PR 21's eighth review; the file each
    `DT_VERNEED` entry names, `vn_file`, one of the `DT_NEEDED` entries,
    by name, as `_dl_check_map_versions` stops before `e_entry` when it
    finds no such loaded dependency; PR 21's eleventh review);
  - reads the names of the needed libraries and the search paths
    (`DT_NEEDED`, `DT_RPATH`, `DT_RUNPATH`) at their offsets in the
    dynamic string table, which the reader requires to be NUL-terminated
    strings of it (PR 21's eighth review);
  - reads the program headers at `AT_PHDR`, which the kernel gives as
    `e_phoff` in the mapping of the last loadable segment whose file
    range contains it (Linux 5.18 on; earlier kernels used the first
    loadable segment's mapping): the reader requires the first loadable
    segment to be readable and to map the whole table from the file, no
    other loadable segment's file range to contain `e_phoff` (so both
    rules give that address; PR 21's tenth review), and a `PT_PHDR`
    (from which glibc computes the load bias, 0 for `ET_EXEC`) to be that
    table at that address (PR 21's seventh review);
  - (the checker's ELF reader, not glibc's loader, `Elf.File.rawSymbols`)
    gives `__dso_handle`, whose symbol records size 0, an extent of 8
    where it is a defined global or weak `.symtab` symbol whose 8 bytes
    lie in an allocated section that is not thread-local: see
    `Elf.File.dsoHandleSize` (trusted, as the symbol table's other
    extents are; #169's nineteenth review). A shared object's local
    `__dso_handle` of size 0 gets none: the reader keeps a local symbol
    only of nonzero size (`Elf.File.localCandidate`), so it has no
    model extent;
  - makes `PT_GNU_RELRO` read-only after relocation, from the page
    holding its start to the page holding its end, exclusive (glibc's
    `_dl_protect_relro` rounds both ends down, so a trailing partial page
    stays writable; PR 21's fifth review). The model adds it
    to its read-only ranges (`Image.readOnly`, `Linked.relro`, above), and the check keeps our pieces,
    every object of the model's symbol table that our units mention
    (`L.symbols`, ours or foreign, whose name an instruction or data
    word of our pieces refers to; the check treats one whose modeled
    size is 0, after the reader's symbol processing
    (`Elf.File.dsoHandleSize`), as of unknown extent, its size being
    unavailable for an assembly definition without `.size`, say (the
    rule reads the resolved symbol's modeled size, not a C
    declaration's bound: an array declared with unknown size may
    resolve to a definition of known size), and
    `dynamicProblems` refuses the range when it starts below the
    range's end, wherever it starts) (an object our units do not
    mention may lie there, as a foreign unit's local objects may (a
    `static const char *const tab[]` of pointers to string literals,
    say, which the GCC profile's gcc, 11.5 with `-O2 -fPIE`, was observed
    to emit in the input section `.data.rel.ro.local`), *What the open target
    semantics assumes of the environment*: foreign `.data.rel.ro`, the
    Lean runtime's C++ typeinfo and vtables, a PIE's `__dso_handle`.
    What must not happen is a write our code may make, by the source
    semantics, to a protected byte: one needs a pointer with provenance
    for a writable block whose in-bounds bytes include it, however the
    pointer was obtained (from foreign memory, from the environment, or
    rebuilt by our code). No such block has its bytes there at the
    addresses the image gives its blocks (a source placement the image
    cannot have, as when an internal block's address is revealed
    elsewhere than its link address, is outside the guarantee:
    docs/C-SEMANTICS.md, *Restrictions*, 9). Our objects are in our
    pieces, which the range may not meet (above); automatic storage is
    on the stack, apart from the image. A block of a declaration a unit
    keeps (`C.unitSyms`: an unused declaration contributes none; a unit
    may keep one without naming the object in code, `(void)&tab;`; and
    under any name the object has, an alias's too) that covers a
    protected byte is read-only if the declaration is `const`
    (`C.InitBlock.objEnv`, C17 6.7.3p7 (N1570's p6)); if not, its resolved writable
    extent (`Component.writable`) meets the range, and, when the link
    otherwise succeeds (a writable extent in `.rodata` is refused first,
    `LinkError.readOnlyObject`), the link drops the range
    (`Linked.relroKept`), which the check refuses
    (`Problem.relroDropped`). An object no unit keeps a declaration of
    has no block of its own: the image theorems' startup-memory premise
    (`Main.ImageStart`, `Main.ImageMem`; docs/C-SEMANTICS.md,
    *Restrictions*, 7) gives foreign startup memory no block and no
    pointer to one (its nonempty modeled extent is in the
    footprint, `Open.footprint`, so announcing it is a contract
    violation, docs/C-SEMANTICS.md, *Restrictions*, 8 (d)), and an
    environment allocation of a kept range's byte is refused at the
    target (`Open.Ops.alloc`, 8 (a); a fact about the matched target
    operations, the source's own `Mem.EnvOps.alloc` not being
    constrained by it); `Image.perms` refuses our write there in any
    case. This replaces #169's `__dso_handle`
    exemption, which it subsumes; issue #244) and
    all code (any `.text` piece, ours or foreign, and
    any nonempty executable segment: `PROT_READ` removes execute
    permission; an empty one maps nothing, PR 21's tenth review) out
    of those pages, and requires every one of those pages to be mapped by a
    loadable segment (its pages, `p_vaddr` to `p_vaddr + p_memsz` rounded
    out to pages; a segment with `p_memsz = 0` maps nothing and covers
    nothing, PR 21's seventh review; `ImageCheck.relroCovered`): glibc's `mprotect` of the
    range fails on an unmapped page, and the loader aborts before
    `e_entry` (PR 21's sixth review). The page coverage, and that no
    executable segment meets those pages, depend on the file alone, so
    `--loader-only` checks them too (`ImageCheck.relroMapProblems`,
    `relroExecProblems`; PR 21's eighth and ninth reviews); a range whose two ends
    round down to one page protects nothing (glibc calls no `mprotect`)
    and meets nothing (PR 21's eighth review).
    It protects only one range: glibc 2.34 keeps one address and size,
    overwriting them as it walks the program headers (`dl-load.c` for a
    shared object, `rtld.c` for the main executable), so only the last
    `PT_GNU_RELRO` takes effect. The check refuses more than one in a
    file whose RELRO the dynamic loader processes (`ImageCheck.relroCountProblems`),
    rather than mark read-only pages the loader leaves writable.
    `ld.so` applies it to the executable it starts (a `PT_INTERP`) and
    to every shared object it loads (an `ET_DYN` file, with a
    `PT_INTERP` or, usually, without one; the RELRO helpers treat an
    `ET_DYN` file without one as dynamically loaded; the reader refuses
    a static PIE and reads a shared object by the rules of *Shared
    objects* below, PIC PR 4a). Without a program
    interpreter, an executable's startup code is trusted not to apply
    it (a static glibc's, which does, is outside the check, refused for
    its `R_X86_64_IRELATIVE` relocations), so the check ignores
    `PT_GNU_RELRO` there;
  - finds the executable's definitions through its hash tables, whose
    contents (which bucket holds which symbol, the Bloom filter's bits)
    are trusted to be what `ld` wrote; the reader checks only that every
    walk stays inside the tables (above).
- **Initializers and finalizers** (PR 21's fifth review). The executable's
  preinitializers (`DT_PREINIT_ARRAY`), which `ld.so` runs before
  `e_entry` and so after the file bytes the check reads, are refused by
  the reader. The shared libraries' constructors (run by `ld.so` before
  `e_entry`), the executable's `DT_INIT` and `DT_INIT_ARRAY` (run by
  `__libc_start_main` after `e_entry`, before `main`) and every
  finalizer (`DT_FINI`, `DT_FINI_ARRAY`, the libraries' destructors, run
  during `exit`) are foreign code: the environment's startup and exit
  code. Every host link has some (`crti.o`'s `_init`, `crtbegin.o`'s
  `frame_dummy`). The model gives them no listed memory operation before
  `main`: the closed boot (`Open.CStep.boot`) is a call in with no
  operations, and its unlisted changes (`Open.Scribble`) are to the free
  stack and private bytes only. `C.closedLTS` boots from `C.InitMem`.
  So they are **trusted to change no byte our units can see** (our
  objects, the foreign objects our units declare) before `main`; during
  `exit` they are the environment of the pending `exit` call, whose
  writes are listed like any foreign function's. This is a known
  restriction, not a checked fact: **a foreign constructor that writes one
  of our globals before `main` (a static library's
  `__attribute__((constructor))` storing to an external-linkage object of
  ours, or a library constructor storing to a copy-relocated object)
  voids the guarantee.** Modelling them as environment steps before
  `main` (a boot with listed operations, applied to the source's initial
  memory too) is a follow-up.
- Hence a jump to a PLT entry (`jmp *G(%rip)` through `f`'s
  `R_X86_64_JUMP_SLOT` field `G`, checked by the reader), with the call's
  registers and stack, is a call of `f`: the boundary intercepting
  `extCall f` at the entry is faithful. Interposition (`LD_PRELOAD`,
  library order) changes which definition that is, not its name, and the
  contracts are by name. The GOT's initial contents are overwritten; the
  reader checks them against `ld`'s lazy stubs only as a consistency
  check.
- The environment's return label `envRet` of `Link.link` and
  `X64.Loaded` is the startup symbol when the image has no
  `__vcc_env_ret` (`Driver.CheckImage.envRetFor`): sound because the
  milestone-3 semantics (`Open.lts`, `Open.closedLTS`) never uses
  `Image.envRet` (its returns go to `ForeignRet` addresses); the label
  only discharges `X64.Boundary`'s requirements of it, which the check
  verifies.
- **A premise of the future musl joint theorem, not of the glibc lane
  above: the loader's writes to the units' objects** (ledger 195 T a;
  docs/C-SEMANTICS.md, *Linking*, *The loader's writes*). The acceptance
  this section describes does not use it. When the units are a C library
  the loader runs before the program (musl 1.2.5's `libc.so`),
  `C.Linked.loaderObjs` lists the objects the loader may write: the ones
  `libc.so` does not export among its inventory's `loader_data_objects`,
  a conservative list of candidates (`loader_data_objects_hidden`,
  docs/design/MUSL-SHARED.md), of which the pinned `ldso/dynlink.c`
  writes `__malloc_replaced` only when lookup binds a replacement
  `malloc` and only reads `__libc_version`, which is `const`. An
  exported candidate is not listed: `__environ`, which `libc.so` exports
  (also as `environ`) and `dlsym` returns, is shared from startup
  (`C.ExportReach.sym`), so the loader's store to it, in every run that
  reaches the store, is an ordinary environment write of a shared
  object. The premise on the loader is that each byte it stores into one
  of the listed objects is one
  listed environment operation `C.EnvOp.loaderWrite` of an integer byte
  (a multi-byte store is one operation per byte), and that in a run that
  reaches the executable's entry it performs `C.EnvOp.handoff` exactly
  once, before that transfer (`CRTJMP`), and no `loaderWrite` after it.
  Before the handoff, checked libc runs while the loader has not yet
  applied every relocation (musl relocates the executable after
  `load_deps`, during which the bootstrap `calloc` runs). The contract
  trusts that at each call into checked code before the handoff, and at
  each loader operation, the real process agrees with the modelled
  loaded state (`Open.LinkLoaded`, every relocation applied) on every
  byte and register that checked code reads before the handoff; apart
  from the listed operations, the loader writes no storage that checked
  code reads. A
  run in which the loader exits first (`_exit(127)` at dynlink.c:2048)
  never reaches the entry. In the source a loader write after the
  handoff, a second handoff, a handoff in a link with no list
  (`C.Mem.loaderOn`, which `C.InitMem.loaderOn` sets exactly when the
  list is nonempty), and a write to an object not listed are the
  environment's violation (`C.Mem.EnvBadOps`). A link with no list (every
  link so far) so permits the executions it did, and its target traces
  are unchanged; a source step whose environment response carries a
  loader operation is there the environment's violation
  (`C.Step.envBad`). The target's `Open.Ops` has one entry for each of
  the two operations (`Open.Ops.loaderWrite`, and `Open.Ops.handoff` when
  `Open.Image.loaderObjs` is nonempty); the handoff is a marker that
  changes no memory or heap, so corresponding source and target
  responses can carry the same marker. That they do for a nonempty list,
  at the time the premise gives the handoff, is the joint theorem's
  obligation. `C.ExportReach.sym` no longer makes a loader data object a
  startup root (#1304; `SemTestsLoader.listed_private_at_startup`), so a
  listed object is private at startup unless a block the environment
  reaches at startup holds a pointer to it (`C.ExportReach.word`) or the
  environment owns it (`.env`); the joint theorem's premise that no
  foreign component but the loader names a listed object (OnlyLoaderNames)
  rules out a foreign block holding such a pointer, and a checked unit's
  pointer leaves the object shared, as C17 requires. The environment
  writes a private listed object only by the loader's writes before the
  handoff, until a boundary crossing finds it reachable and shares it
  (`C.Mem.ExposeClosure`). OnlyLoaderNames is checked on the
  `lean-cc`-built `libc.so` (MUSL-SH-6), pending until it exists: the musl
  inventory's fail-closed `pre_handoff.loader_data_foreign_refs` must be
  empty there, with every selected input scanned; on the pinned gcc build
  all 47 of its entries are foreign (docs/design/MUSL-SHARED.md). The
  theorems so far take images that list no object
  (`Open.Image.loaderObjs = []`, `Emit.EnvAgree.noLoader`), so their
  loader cases are empty; the bridge for a nonempty list is the joint
  theorem's, not yet proved.
- **Restrictions** (refused by the check, not assumed): a dynamic
  relocation whose field meets our pieces (for instance a function
  pointer to a shared library's function in our data); a definition of
  ours in the executable's dynamic symbol table (a shared library could
  bind to it, say calling our `malloc` before `main`; `-rdynamic` is
  refused); overlapping dynamic relocation fields; a preinitializer
  (`DT_PREINIT_ARRAY`). Lazy binding is not covered; PIEs are, below.
  **Known restriction, assumed, not refused:** a foreign initializer
  that writes memory our units can see before `main` (*Initializers and
  finalizers* above) voids the guarantee.

### Position-independent executables (milestone 6)

A PIE (`gcc -pie -Wl,-z,now,--emit-relocs`: an `ET_DYN` file with
`DF_1_PIE` and the psABI's interpreter; docs/design/CODE-MODELS.md)
passes the check when the reader and the check accept it as above, read
at its link addresses, together with the reader's PIE rules
(`Elf.File.dynamicErrors`, `dynRelocErrors`) and the check's four
(`ImageCheck.pieProblems`). Trusted, beyond the non-PIE case:

- **The kernel** loads it at a bias `β`: it takes a base in the
  `ELF_ET_DYN_BASE` region, randomised, rounds it down to the largest
  power-of-two `p_align` of the loadable segments and at least the page
  (`load_elf_binary`, `maximum_alignment`, Linux 5.10 on), and subtracts
  the first loadable segment's `p_vaddr`, which the reader requires to
  be 0. It maps every loadable segment at `p_vaddr + β`, below `2 ^ 47`,
  apart from the stack. `Elf.File.BiasOk` states what the model assumes
  of `β`: a multiple of `Elf.File.loadAlign`, with every segment's pages
  ending by `2 ^ 47` after the shift. The reader keeps `loadAlign` at
  most `2 ^ 30` (`Elf.File.pieAlignMax`), so the rounded base is never 0,
  and makes the second part hold for every base the kernel may choose:
  every segment ends by
  `2 ^ 44` (`Elf.File.pieSpan`), and the base is at most
  `ELF_ET_DYN_BASE` plus a random offset below `2 ^ 44` (`arch_mmap_rnd`,
  at most 32 bits of pages on x86-64).
- **The dynamic loader** computes the bias from `PT_PHDR`, which the
  reader requires to be the first program header, before it reads any
  address from a later one; adds the bias in place to the pointer
  entries of `.dynamic` that `elf_get_dynamic_info` adjusts (`DT_HASH`,
  `DT_PLTGOT`, `DT_STRTAB`, `DT_SYMTAB`, `DT_RELA`, `DT_JMPREL`,
  `DT_VERSYM`, `DT_GNU_HASH` among those the reader allows) when
  `PT_DYNAMIC` is `PF_W`, and on each read otherwise
  (`rtld_setup_main_map`, in glibc versions that support a read-only
  dynamic section), and adds it when it uses the others (`DT_INIT`,
  `DT_INIT_ARRAY` and the like keep their link-time values). The reader
  requires `PT_DYNAMIC` to be `PF_W` and the section to be in a writable
  loadable segment, so only the in-place case is trusted. It also refuses
  a 0 in any of the table pointers `DT_STRTAB`, `DT_SYMTAB`, `DT_RELA`,
  `DT_HASH`, `DT_JMPREL`, `DT_VERSYM`, `DT_VERNEED`, `DT_VERDEF`,
  `DT_GNU_HASH` and `DT_PLTGOT` (`dynamicErrors`). That is a
  conservative restriction of the reader: glibc adjusts most of them
  whatever their value, and special-cases only a 0 `DT_RELA`, which it
  reads as absent (2.36 on). The other address tags (`DT_INIT`,
  `DT_FINI` and their arrays) are not constrained this way. These writes
  are to `.dynamic`, outside our pieces.
  Before `e_entry`, it writes `β + v`, 8 bytes little-endian, into the field of every **bias
  relocation** `(o, v)` at `o + β` (`Elf.File.biasRelocs`): every
  `R_X86_64_RELATIVE` (`v = r_addend`, whatever the file holds there,
  including the leading `DT_RELACOUNT` entries, which glibc applies
  without reading their types: the reader requires them to be relative,
  and `DT_RELACOUNT` to occur once), and every `R_X86_64_64` whose symbol
  is a global (not weak) `STT_OBJECT` the executable defines in one of
  its sections, with a nonzero `st_value` and a version, if any, whose
  hash is nonzero (`Elf.File.zeroHashVersions`: glibc looks a symbol of
  a zero-hash version up unversioned), that glibc's lookup by name
  finds there (`Elf.File.lookupFinds`: the walk glibc's `do_lookup_x`
  makes, by `DT_GNU_HASH`'s Bloom filter and chain if there is one, else
  by `DT_HASH`'s chain; trusted: that the walk is glibc's, and that
  `check_match`, comparing the definition's version entry with itself,
  accepts it) (`v = st_value + r_addend`; `Elf.File.selfObjectIn`, read once per symbol through `selfObjects`:
  the executable comes first in the lookup scope, so the loader binds to
  its definition, a shared library's object copied into it; a weak one,
  which `LD_DYNAMIC_WEAK` may pass over, and an `SHN_ABS` one, which
  gets no bias, are not bias relocations). The other relocations are as
  in the non-PIE case, at `r_offset + β`. (The lookups read each
  symbol's name once per symbol, so on crafted files whose symbols share
  a long name the check's time is of the order of their number times the
  name's length; that is running time, not trust: docs/design/CODE-MODELS.md,
  section 4.)
- **The memory at `β`** is therefore, for every byte of our pieces,
  `Elf.dataByteAt R (f.biasRelocs) β` and `Elf.codeByteAt R β` of the
  reader's view `R` (`toRawImage`, which for a PIE is its memory at bias
  0: every bias relocation's field holds `v`, `RawSection.withBias`; a
  field in a `@nobits` section is refused). These two definitions are
  trusted, as `toRawImage` is. The bias-zero view normalizes the bias
  relocations only. The foreign bytes the loader writes (the `COPY`,
  `GLOB_DAT` and `JUMP_SLOT` fields, the `R_X86_64_64` fields that are
  not bias relocations, which may lie only outside our pieces and which
  `dataByteAt` does not apply, and `.dynamic`) keep the non-PIE
  assumptions: mapped, with the environment's contents (#169's
  seventeenth review). Trusted premise (as for a shared object, *Shared
  objects*; not a hypothesis of the theorems): our pieces, the filled
  slots and PLT bytes of the modelled calls, the loader metadata that
  pending relocations read, and the relocation records the loader has
  yet to apply are preserved until the modelled start, apart from the
  loader's own relocation writes and `.dynamic` adjustments,
  with the mappings and permissions the loader set up still in place
  then (a dependency's IFUNC resolver runs during the executable's
  relocation, and could change them).
- **What is proved, not trusted**: given those facts, a passing check
  gives the facts `PieTransfer.AtBias` lists at every `β` that `BiasOk`
  admits (`PieTransfer.checkFile_nil_at`), for the linked program placed
  at its run-time addresses (`Linked.rebase β`): the facts `checkFile_nil`
  gives about the program at its link addresses, moved by `β`. That
  includes the model's `PT_GNU_RELRO` ranges, moved with the pieces
  (`AtBias.link`, the link of the moved components); `AtBias.segRo`
  is about the `.rodata` hull only, and that glibc protects the moved
  ranges at `β` (its `mprotect` after relocation) is the trusted loader
  fact (*The dynamic loader*), not a conclusion of `AtBias`. A premise
  of the correctness statements that the check does not establish for an
  `ET_EXEC` file either (such as `Open.LinkLoaded.volsFit`, over the
  placed objects' extents) stays an assumption, at `β` as at the link
  addresses (#169's ninth review). The statements of
  `VerifiedCCSpec/Correctness.lean` are unchanged: they quantify over
  the placement.
- **Restrictions** (refused, not assumed): a static PIE (no
  interpreter, with `DF_1_PIE`), an `ET_DYN` with an interpreter and
  without `DF_1_PIE` (an executable without the PIE marker GNU ld
  gives; one without an interpreter is a shared object, *Shared
  objects* below), text
  relocations (`DT_TEXTREL`), `DT_RELR`, a first loadable segment at a
  nonzero address, and any dynamic relocation of our pieces that is not
  a bias relocation at one of our 8-byte address words with its
  link-time value (`ImageCheck.relativeProblems`; a symbolic relocation
  is a bias relocation only if its symbol qualifies as above, a global
  `STT_OBJECT` the executable defines in a section other than `SHN_ABS`,
  with a nonzero `st_value` and no zero-hash version, that the lookup
  finds, so one naming a
  shared library's function, a weak object or an `SHN_ABS` one is
  refused there).

### Shared objects (milestone 6, PIC PRs 4a, 4b, 5 and 6b)

The reader and the check of a shared object (`gcc -shared
-Wl,-z,now`; docs/design/CODE-MODELS.md, section 10): a file of which
`Elf.File.isShared` holds (`ET_DYN` without `PT_INTERP`, a syntactic
test) and which the reader then accepts, with its dynamic linking
information and without `DF_1_PIE` (with `DF_1_PIE` it is a static PIE,
refused). The statements cover a shared object as the profile `lib`
(`Link.Profile`, PIC PR 5, D4; `VerifiedCCSpec/Correctness.lean`,
*Executables and shared objects*); since #645's PR C2b a shared
object's caller may announce its own stack's objects (summary; the
exact rule is `Open.footprint`'s docstring, and *The layout witness*,
above).
The driver links one with `-shared` (PR 6b; docs/DRIVER.md, *Shared
objects*), and checks it with this reader and check (the checker's
shared-object profile) and with the checks on its link below;
`--check-image` checks one linked elsewhere. Two profiles meet here:
the check models the image with `Link.link` under its default `exe`
profile and the placeholder return label `_fini`
(`CheckImage.sharedEnvRet`), and the statements' `lib` profile asks for
no return label; `LibLink.link_lib_of_ok` turns the check's successful
link into the `lib` link, with the same pieces and a fresh label. What
the checks establish of one, and the facts the statement trusts, are
recorded here.

- **What is read.** The file is read as a PIE is, at bias 0, with the
  PIE's bias relocations but for an `R_X86_64_64` naming the file's own
  object, which is symbolic in a shared object (`Elf.File.selfObjects`,
  below; `Elf.File.isPie` holds of it), and with these
  differences: no program interpreter, no requirement of a `PT_PHDR`
  first (`ld.so` takes a shared object's bias from its own mapping; a
  `PT_PHDR`, when present, is validated as for a PIE), `e_entry`
  (decoded with the header) not validated as a startup address
  (`toRawImage`, `ImageCheck.entryProblemsOf`: `ld.so` does not
  start a shared object, and a library with an `e_entry` outside every
  loadable segment passes), no startup symbol
  (`ImageCheck.sharedStartProblems`; without `--start` the driver asks
  none, and any startup symbol asked, `_start` included, is refused, by
  `--loader-only` too), `DT_SONAME` accepted (once, a NUL-terminated
  UTF-8 string of `DT_STRTAB`: UTF-8, as for every name the reader
  reads, is the checker's restriction, not ELF's), and each loadable
  segment's `p_align` a positive multiple of the page
  (`Elf.File.sharedLayoutErrors`, as glibc 2.34's
  `_dl_map_object_from_fd` requires of a shared object in upstream
  glibc 2.34; 0, with which upstream requires `p_vaddr` and `p_offset`
  equal, is the checker's own refusal. A distribution build may differ:
  this host's `glibc-2.34-231.amzn2023`, for one, checks page
  congruence without reading `p_align`, so the rule is conservative
  there). The bias rule asks every alignment of our pieces, and, when
  an interface is supplied, of the objects our units declare, to
  divide the page (`Elf.File.biasAlign`), not `loadAlign`.
- **Exports** (`ImageCheck.sharedExportProblems`), over every entry of
  `.dynsym` but entry 0:
  - an undefined one has value 0 (glibc's lookup for `dlsym` can return
    an undefined symbol of nonzero value; the checker's profile refuses
    one);
  - an absolute (`SHN_ABS`) one, global, weak or GNU unique and of a
    type glibc's lookup returns, is refused whatever its value,
    visibility or place in the hash table, whether or not a lookup
    would find it (glibc does not add the load bias to one; GNU ld's
    version node of a named version script is one);
  - a defined, non-absolute one outside our pieces whose name is one of
    our units' definitions, global, weak or GNU unique and of a type
    glibc's lookup returns, is at the address the model gives that name
    (a `.dynsym` entry disagreeing with `.symtab`, which the reader
    reads, could otherwise send `dlsym` elsewhere);
  - any other defined, non-absolute one whose value is in our pieces,
    whatever its binding or type, is an export (an absolute one is the
    previous rule's alone; glibc's lookup does not take a local one): `STT_FUNC` (an object of ours there, or any
    other symbol, is refused), an external function definition of our
    units (since PR C2c without the interface's entry list, which the
    open semantics no longer has: a call in is by address), under its
    own name, at the address the model checked for it, that address in
    our `.text` (its section index is an ordinary one, as the reader
    requires of every symbol, but which section it names is not
    checked: the address is), `STB_GLOBAL`, with default visibility,
    version index 1 (the raw half-word, so the hidden bit clear) in the
    table `DT_VERSYM` names (glibc's) when the tag is present (without
    it the library is unversioned, and index 1 is implied), and found by glibc's lookup through the hash table
    (`Elf.File.lookupFinds`); anything else there is refused, a dynamic
    alias included.
  Other defined names, outside our pieces (the CRT's and those GNU ld
  adds), carry no promise: they are the environment's.
- **Relocations, protection and initialisers** (PIC PR 4b):
  - **The relocations** (`Elf.File.dynRelocErrors`): no
    `R_X86_64_COPY`, and an `R_X86_64_JUMP_SLOT` only for a name with
    no definition in the library's `.dynsym` (D1), whatever PLT entry uses it;
    `R_X86_64_GLOB_DAT` fields, like every symbolic one, meet none of
    our pieces (`ImageCheck.dynamicProblems`).
  - **Protected slots and loader metadata**
    (`ImageCheck.sharedLoadProblems`): every `R_X86_64_JUMP_SLOT`
    field lies wholly on the pages the one `PT_GNU_RELRO` range
    protects, so the page is read-only once relocation ends (the
    `mprotect` fact below; what must hold afterwards is the ongoing
    premise below) (every slot, not only those of modelled calls: a
    restriction of the checker's profile, which `-z relro -z now` with
    GNU ld's default script meets (a custom script can still leave a
    slot outside `PT_GNU_RELRO`) and a layout leaving a slot unprotected, as `-z norelro` does, does
    not, docs/COMPLETENESS.md). What the slot holds when protection
    starts is the loader's binding only if nothing wrote it after the
    loader filled it and before protection. Two conditions of
    docs/design/CODE-MODELS.md, section 10 (premises of the library
    statement, *Premises of the library statement* below) cover
    that: no call into our units before relocation ends and the
    `PT_GNU_RELRO` range is protected (`_dl_protect_relro` runs after
    the last relocation write), and the checked
    pieces, filled slots, metadata, PLT bytes and the relocation records
    the loader has yet to apply are preserved until the modelled start
    (apart from the loader's own relocation and `.dynamic` writes),
    with the mappings and permissions the loader set up still in place
    then (a dependency's IFUNC resolver runs during relocation without
    calling us, and could change any of them). `.dynsym`, its string table,
    the hash tables, the version tables, the dynamic section and
    `PT_DYNAMIC` (whose `DT_SYMTAB` and `DT_STRTAB` glibc's lookups
    read), and the nonempty `DT_INIT_ARRAY` and `DT_FINI_ARRAY` tables
    each meet no writable loadable segment's pages, or lie wholly on the
    protected pages (that a range is backed by a load is not checked
    here; for the arrays the full check requires one section with file
    contents, and the reader that the section is backed by a load). Two
    more layers: the reader requires the dynamic
    section in a writable loadable segment and `PT_DYNAMIC` `PF_W`
    (`Elf.File.dynamicErrors`), and the full check (not `--loader-only`)
    requires each nonempty array entry's relative relocation
    (`initFiniProblems`), whose field the reader requires in a writable
    section (`dynRelocErrors`). So for an image the full check accepts,
    `.dynamic` and the nonempty arrays are on the protected pages, and
    only the lookup tables can be in an initially read-only segment.
  - **Initialisers and finalisers** (`ImageCheck.initFiniProblems`, in
    the full check only: `--loader-only` checks neither the targets nor
    the table and size pairing; both modes check that each tag occurs at
    most once and the nonempty arrays' protection, above):
    the targets of `DT_INIT`, `DT_FINI` and each entry of
    `DT_INIT_ARRAY` and `DT_FINI_ARRAY` (an entry's target the addend of
    the one `R_X86_64_RELATIVE` at it) are in allocated executable
    sections with file contents, outside our pieces (the checker checks
    every declared entry): `ld.so` dispatches them as loader callbacks, not calls
    in, so the checker requires their entries to be foreign code. Each of those tags and the two size tags occurs at most
    once (`Elf.File.initFiniTags`; glibc reads the last), and a table
    comes with its size. A table of size 0 has no entry and passes; a
    nonempty one has a size that is a multiple of 8, lies inside one
    allocated section with file contents and meets none of our pieces.
    Not checked here: that they are GCC's CRT code, the
    authenticated objects the driver links. The driver's `-shared` link
    checks that each target is in a CRT object's code, with the link
    map (`link.shared.foreign`, PIC PR 6b, below); the standalone check
    of a library linked elsewhere trusts the foreign code those tags
    name as the environment's.
- **Trusted, beyond the PIE case:**
  - **glibc 2.34 protects the `PT_GNU_RELRO` range of a shared object**
    (`mprotect(PROT_READ)`, `_dl_protect_relro`) after relocating it and
    before running its initialisers, as for an executable, so the slots
    and metadata `sharedLoadProblems` places there are on pages glibc
    makes read-only when relocation finishes. That they keep their bytes, mappings and
    the access the loader's use needs afterwards is the ongoing premise
    below, not this fact.
  - **`ld.so` maps a shared object** at one bias of its choosing, a
    multiple of the page, every `PT_LOAD` at `p_vaddr` plus the bias
    (the relative layout kept), below `2 ^ 47`; upstream glibc 2.34
    guarantees no larger alignment for a shared object
    (`_dl_map_segments`'s first `mmap` reserves the whole span at a page
    boundary the kernel chooses, which fixes the bias, and maps the
    later segments at fixed offsets inside it), so the check does not rely on
    `p_align` beyond the page. `Elf.File.BiasOk` states this fact: a
    bias is a multiple of `Elf.File.biasAlign`, the page for a shared
    object (docs/design/CODE-MODELS.md, section 10), and
    `PieTransfer.checkFile_nil_at` gives, for an `isPie` file that
    passes the full check (`checkFile ... = []`), at every such bias, the facts
    `PieTransfer.AtBias` lists for the rebased model (its link,
    well-formedness and initial data, code bytes, segment permissions
    over the code and `.rodata` hull, the boundary's addresses, the
    exports' fetches, the pieces' placement and alignment, the foreign
    definitions' fit, and the entry point's facts only for an
    executable). It does not restate the checker's own results at the
    bias: lookup, slot protection and the initialisers are the checks'
    at the link addresses, and that a library loads at all (its imports
    resolve) is the loader's. `ld.so` writes each `R_X86_64_RELATIVE` field as for a PIE, the bias plus
    its addend. An `R_X86_64_64` naming the file's own object is not a
    bias relocation in a shared object (`Elf.File.selfObjects` has
    none there): a default-visible object a library defines can be
    preempted by the executable's, so the loader may resolve it
    elsewhere, and our address words must be `R_X86_64_RELATIVE` alone.
  - **GNU ld 2.41 localises a hidden definition**: an external
    definition made hidden by its visibility or a version script is an
    `STB_LOCAL` symbol of `.symtab` at its address and is left out of
    `.dynsym`. The check reads such a local definition
    (`Elf.File.rawSymbols`, `Elf.File.localCandidate`): a function or
    object of nonzero size inside the allocated section its index names,
    whose name no other local of `.symtab` has (whatever its type or
    size, but for section and file symbols, `STT_SECTION` and
    `STT_FILE`, which are not counted), and no non-local symbol of either table nor any entry of
    `.dynsym` has (a file's `static` function is not an imported
    external one of its name, C17 6.2.2p2-3). So a model symbol of ours
    that is not exported is still checked at its address; a stripped
    library is refused (`noSymtab`).
  - **glibc's named lookup** (`dlsym` on the library's handle, its
    default version) finds an export where the hash walk the check
    models finds it, `STB_GLOBAL` and of a type glibc looks up, as for
    a PIE's own objects (*The dynamic loader*).
  - **The environment's return label** of the standalone check
    (`--env-ret`'s label if given, else `__vcc_env_ret` if the image
    defines it, else `_fini`, `CheckImage.sharedEnvRet`; the driver's
    `-shared` passes `_fini` whatever the image defines) is a placeholder for the
    guarantee: the check uses it as it does an executable's (`Link.link`
    places it, `BoundaryAddrs.extRet` checks it, so a label at a declared
    foreign function's address fails), but no guarantee about a shared
    object reads it: a `lib` link asks for no return label (`Link.link`,
    `ForeignFor.envRetLabel`) and takes a fresh one that resolves
    nowhere in place of the one it is given (`Link.freshLabel`,
    `Link.link_lib_envRet`), so the load's boundary asks nothing of it,
    and a `lib` image has no exported function, so the milestone-2
    call-in protocol does not apply (`Link.Linked.toImageAs`).
- **Premises of the library statement** (PR 5; docs/design/CODE-MODELS.md,
  section 10), trusted facts about the real load and its environment,
  not hypotheses of the theorems:
  - the return addresses: each call in returns to its own return
    address, in the environment's code outside the image or in foreign
    code inside it (`Open.ForeignRet`, which admits any address of the
    model's foreign executable ranges, the linker's own bytes and
    padding among them), in place of an
    executable's return label; the environment enters our units only by
    such a call (in a library the driver's `-shared` linked, the only
    foreign code inside the image that calls in is the authenticated
    CRT's, below: the rest of it, the linker's bytes, calls nothing; in
    one linked elsewhere, any foreign code the standalone check
    accepted may), never by a tail jump that keeps a return address of
    ours (docs/design/CODE-MODELS.md, *Callbacks by tail jump*);
  - the start: the statement's initial state is the library's after
    `ld.so` has relocated it and applied its `PT_GNU_RELRO` protection,
    before `ld.so` dispatches any initialiser of this load (a newly
    loaded dependency's included; a constructor already running, one
    that called `dlopen`, is the environment's), and no call into our
    units happens before then (an IFUNC resolver run during relocation,
    say). Our pieces then hold the checked view at the load's bias, not
    the file's bytes: instructions `Elf.codeByteAt`, data `Elf.dataByteAt`
    of the bias relocations (a relocated pointer word holds the bias plus
    its addend; `PieTransfer.AtBias.init`). Foreign ranges are not in that
    equality: the filled import slots hold the loader's bindings and the
    loader metadata its own contents, under the binding and preservation
    premises of *Relocations, protection and initialisers* and below;
  - one loaded instance, from that start until a `dlclose` unloads it
    (a later load is a fresh start), and one caller stack: every call
    into our units, those from initialisers and finalisers included,
    runs on the stack `st` the statement fixes (`Open.Step.callIn`);
  - the loader environment: `LD_PROFILE` unset, and no active auditing
    however the auditor was loaded (`LD_AUDIT`, the host's `DT_AUDIT`, a
    `DT_DEPAUDIT`);
  - the ongoing premise: from the modelled post-relocation state, each
    range the check relies on (the checked `JUMP_SLOT` slots, the lookup
    metadata, `.dynamic` and the initialiser and finaliser tables and
    tags, the PLT entries a modelled call goes through, and the foreign
    initialiser and finaliser code those tags name) keeps its bytes, its
    mapping and the access its use needs (read for the slots, tables
    and tags, execute for the PLT entries and that code) through its
    last use; those ranges join what `Open.Private` and
    `Open.Scribble` preserve, and the environment announces none of
    them, a premise of its own (the allocation guards are
    `C.Mem.EnvOps.alloc` over `C.EnvSpec.area` and `Open.Ops.alloc`;
    the reservation is not one of them); our pieces and the whole
    modelled stack keep their mappings and permissions throughout the
    run;
  - the import destinations: each modelled import's slot resolves to
    callable environment code outside our pieces (not one of our
    exports, as a dependency's IFUNC resolver could return), which stays
    mapped and executable at each use (docs/design/CODE-MODELS.md,
    section 10).
- **Checked by the driver's `-shared` link** (PIC PR 6b; docs/DRIVER.md,
  *Shared objects*), not by the standalone check, from the link map
  (`link.shared.foreign`, `Driver/Main.lean`,
  `CheckImage.sharedProvenanceProblems`):
  - every file the map shows giving an input section is a file with
    lean-cc unit records or one of GCC's `crti.o`, `crtbeginS.o`,
    `crtendS.o` and `crtn.o`, compared by real path with the files the
    host gcc names with no option of the invocation and with
    `GCC_EXEC_PREFIX`, `COMPILER_PATH` and `LIBRARY_PATH` cleared
    (`Build.sharedCrtObjects`); `-B`, `--sysroot`, `-nostartfiles`,
    `-nostdlib`, a linker script of the user's (by option, as an input
    that is neither ELF nor an archive, or named by `-l:FILE` or found
    by `-lNAME` in a `-L` directory of the user's, and any script the
    map says the link loaded outside gcc's and ld's own library
    directories), and those variables set,
    are refused, so the link selects its CRT objects as that lookup does;
  - each nonempty input section a file with records gives to an
    allocated output section is exactly pieces of the checked image's
    units in the model (found by address), one after another, but for
    an input section `.eh_frame` or `.eh_frame_hdr` in the output
    section of its name, wholly within a section the image reader keeps
    and the loader maps neither writable nor executable, which is
    opaque foreign bytes as in *Call frame information*: the link places
    no other bytes of such a file in the image (a partial link with a
    foreign object's bytes outside that exception, a common symbol
    alone, are refused), though the file may hold more in
    sections the image does not load (debug information, say);
  - each of GCC's four CRT objects gives the link input sections and is
    in it once (by real path); the output `.init` and `.fini` are
    `crti.o`'s part then `crtn.o`'s right after it, alone and filling
    the section, and `DT_INIT` and `DT_FINI` name their start; the
    target of each entry of `DT_INIT_ARRAY` and `DT_FINI_ARRAY` lies in
    a CRT object's input sections in executable output sections. The link takes only the
    linker options the driver lists (`Build.sharedLdOptions`,
    `Build.sharedZKeywords`; `--defsym`, `--allow-multiple-definition`,
    `-z muldefs`, `--remap-inputs`, `-init` and `-fini` are not among
    them), so the tables are the CRT's input sections (the files with
    records hold none, by the rule above), whose entries the CRT's
    relocations fix;
  - the image is a shared object.
  Trusted: that GNU ld's map lists every input section the link placed,
  with its file, address and size, consistent with the image's sections
  (no separate check reconciles the two; as for an executable's link,
  *Checking separate links* in docs/DRIVER.md); that the files the host
  gcc names are its genuine CRT objects (compared by path, not by
  contents); that a file with records adds no symbol that matters
  beyond its pieces (the rule above reads sections, not symbol tables;
  the export check reads the image's `.dynsym`); and that bytes the link adds
  of its own, beyond the import stubs and slots the reader models and
  the checks above establish (a PLT entry our call reaches, its GOT
  slot, *Relocations, protection and initialisers*), and the data
  statements of a toolchain linker script the link loads from gcc's or
  ld's own library directories (the C library's `libc.so`), are reached by nothing the check accepts but the loader's
  and the CRT's own uses. Every unit is compiled as PIC, and the link has
  `-z now`, `-z relro` and `-Bsymbolic-functions` (D1), the last
  binding the library's calls of its own functions; options that would
  undo the binding (`-Bno-symbolic`, `--dynamic-list`, the other
  `-Bsymbolic` variants) are refused. The outcome needs no trust in the
  flags: the shared-object check itself requires eager binding, the
  `R_X86_64_JUMP_SLOT` fields wholly on the pages `PT_GNU_RELRO` protects, and no `R_X86_64_JUMP_SLOT`
  for a name the library's `.dynsym` defines (D1, above), and the byte
  comparison checks where each modelled call of ours goes. The CRT's
  own references (`crti.o`'s `__gmon_start__`) are the exception D1
  states.
- **Not proved**: `tests/link-image.sh` loads
  checked libraries with `dlopen(RTLD_LAZY)` and runs them (an import
  from a separate dependency, our relocated `R_X86_64_RELATIVE` word,
  a library with `e_entry` outside every loadable segment), and checks
  that a checked library with an unresolved import fails at `dlopen`
  (with a `-z lazy` control that loads). This tests these facts on this
  host and proves nothing.

### musl's dynamic loader (milestone 12, shared `libc.so`; MUSL-SH-3)

**Status: facts about the real loader that an application of Theorem 2D
to a real process relies on.** Theorem 2D (`VerifiedCC.Main.RefinesDynStatement`,
`VerifiedCCSpec/Correctness.lean`, *Theorem 2D*; PR #1447) is stated and
not proved. Its Lean statement quantifies over a loaded state
(`Open.LinkLoaded`, the footprint in the environment's image area) and has
no hypothesis about `execve`, the interpreter's file or musl's startup.
The facts below are what the bridge from an ordinary launch of the real
executable to that statement's hypotheses needs, along with the premise
on the loader's writes in *The dynamic loader* above (*A premise of the
future musl joint theorem*). They also cover the musl profile's dynamic
runs (docs/design/MUSL-SHARED.md, T-L1 and I11). Some of them are checked
already: the reader's checks of `PT_INTERP`, `PT_PHDR` and `DT_DEBUG`
(*The dynamic loader* above) and the musl inventory's pre-handoff binding
check (MUSL-SH-2). MUSL-SH-3 adds the reader's musl mode (the
interpreter path and four refusals, below) and the run
harness's identity guard (`scripts/musl_run_guard.py`). Each other check
named below is named with the later step that owns it. Until those land,
no image's full musl profile is checked.

The driver chooses the reader's loader by its mode (`lean-cc
--check-image=FILE --loader=musl`, `Elf.Loader`), never by the file. The
lane belongs to the invocation, not to the file: the same unversioned
shared object can be checked under either loader, and each dynamic
verdict relies on the facts of the loader it was checked for, this
section's or the glibc lane's above (*The dynamic loader*,
*Position-independent executables*, *Shared objects*), never on both. A
static executable relies on neither. What the mode selects, as of
MUSL-SH-3:
- the interpreter a dynamically linked executable must name
  (`Elf.Loader.interp`), in both of the reader's comparisons of
  `PT_INTERP`;
- under musl's loader, four refusals in `Elf.File.dynamicErrors`:
  - version tables and counts (musl reads only the hidden bit);
  - `R_X86_64_COPY` (the profile has no copy relocations, *Lookup*;
    musl copies from a provider the reader does not check, I14);
  - a file with neither `DT_GNU_HASH` nor `DT_HASH` (musl's lookup reads
    the SysV table unconditionally when there is no GNU one, `:255`,
    `:320–325`, and looks names up before the handoff);
  - any file in which musl's lookup and the reader's walk differ, or in
    which a name's first entry is undefined with a nonzero value
    (`Elf.File.muslLookupDiffers`).

A static file has no interpreter, and the mode changes nothing for it.

The reader's candidate walk of a file's own lookup table (`lookupWalk`)
follows glibc's `do_lookup_x` in that file as far as its type-and-value
filter (`lookupCandidate`) goes; binding, visibility and versions are
left to the reader's other checks and to premises. It classifies a PIE's self-relocations
(`selfObjects`) and a shared object's exports
(`ImageCheck.sharedExportProblems`). glibc passes over an entry its
`check_match` skips and goes on in the same chain. musl's `gnu_lookup`
and `sysv_lookup` stop at the name's first entry (`:255`, `:270`), and
`find_sym2` moves to the next object when that entry is ineligible
(`:312`, `:326–335`). Under musl's loader the reader refuses every file
in which, for some dynamic symbol's name, the two walks find different
entries of the file. Examples, each the name's first entry in its chain:
an ineligible entry with an eligible one after it, and an entry the
reader's filter takes and musl does not (an absolute entry of value 0, a
nonzero indirect function, a nonzero local entry). musl can return an
undefined first entry of nonzero value, when it is otherwise eligible,
only where `need_def` is 0 (non-PLT relocations, `dlsym`); the reader refuses every undefined first entry of nonzero
value, a broader refusal. So in every file with a lookup table that is
accepted under musl's loader, `find_sym2`'s result in that file is the
one the reader's verdict uses. Modelling musl's lookup instead, and
lifting the refusal, is I3 and MUSL-SH-5.

Every other check is the same under both loaders, and each one either
refuses or agrees with musl:
- `-z now` (`DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW`) is required.
  musl binds eagerly regardless (*Success*), so this is a refusal of
  links the profile does not make.
- The relocation-range layout rule is a refusal. musl applies `DT_RELA`
  and `DT_JMPREL` as two separate ranges (`:1410`), and the layouts the
  reader accepts are disjoint.
- An absolute global export of a shared object is refused by the full
  check for both loaders (`ImageCheck.sharedExportProblems`), whose
  diagnostic gives glibc's reason; musl adds the object's base to it
  (`laddr`). `--loader-only` makes no export-address check and so gives
  no export verdict.
- A writable dynamic section is required in every `ET_DYN` file (a PIE
  or a shared object: a writable loadable segment and `PF_W` on
  `PT_DYNAMIC`) and, with `DT_DEBUG`, in an `ET_EXEC` (a writable
  loadable segment). musl writes only `DT_DEBUG` there (*Writes*).
- Foreign TLS is passive: dynamic TLS symbols and the TLS relocation
  types are refused, and no checked piece relies on the TLS template's
  contents. The template (`.tdata`) is read into the raw image as
  foreign data, and an ordinary `R_X86_64_RELATIVE` can relocate a
  pointer in it before musl copies it.
- RELRO's range agrees. Both loaders round both ends of the range down
  to a page and use the last `PT_GNU_RELRO`, and the reader admits at
  most one. That the `mprotect` succeeds is a premise: musl goes on when
  it fails with `ENOSYS` (*Protection*).
- The `DT_HASH` and `DT_GNU_HASH` reading agrees. Both prefer the GNU
  table. In it both compare the hash's top 31 bits and read the Bloom
  word `(h / 64) mod n` for a power-of-two `n`, which the reader
  requires. In the SysV table both follow the chain from the name's
  bucket, comparing names: musl returns at the first entry of that name,
  and index 0 ends a miss (the reader walks each chain once for all its
  names, which gives the same first entries).

The reader does not model which object an import binds to in either
loader. Its verdict treats an imported function or object as the
environment's, and the startup bindings to `libc.so` are a premise:
I12, checked by MUSL-SH-7, together with the musl inventory's
pre-handoff binding check (MUSL-SH-2). The image check's verdict
theorems (`ImageCheck.checkFile_nil`, `ImageCommons.checkFileCommons_nil`)
hold for either loader: they are facts about the checker and its model
under the selected loader, not about musl's process.

The loader is musl 1.2.5's (`ldso/dlstart.c` and `ldso/dynlink.c` of the
pinned sources; a line number `:N` below is `dynlink.c`'s). In musl the
loader and the C library are one file: `libc.so` is the program
interpreter. Under the design's option (A) (ledger 195, SQ1 a), gcc
compiles the loader's two units, so everything below is a fact about that
compilation, which is foreign code outside the guarantee. Under option
(B), not ruled, it would be about `lean-cc`'s compilation.

The facts are stated only for the admitted runs:
- an executable and `libc.so`, launched in the ordinary way (*The
  kernel*);
- the executable's `DT_NEEDED` list names `libc.so` and nothing that
  musl does not resolve to itself (*Identity*), and its startup bindings
  go to `libc.so` (I12, MUSL-SH-7);
- no further image is loaded after the entry. Theorem 2D's environment
  never satisfies `dlopen` (its settled rulings), and no foreign code
  loads an image on its own; four of the five reference tests do load
  one, so they are outside this scope.

The test DSOs of MUSL-SH-7/8 widen the profile's test scope later, and
they extend this section when they do. Theorem 2D keeps its two images.

- **The kernel** maps the executable's loadable segments, then the
  interpreter that `PT_INTERP` names, and starts the interpreter at its
  `e_entry` (`_dlstart`) with the auxiliary vector (`AT_PHDR`,
  `AT_ENTRY`, `AT_BASE` and the rest). In an ordinary launch `AT_PHDR`
  is the executable's table (`:1833`). musl takes the executable's bias
  from `AT_PHDR` less `PT_PHDR`'s `p_vaddr` (`:1842–1843`), and its own
  name from the `PT_INTERP` string at that bias plus its `p_vaddr`, when
  that `p_vaddr` is nonzero (`:1844–1845`, `:1855`). With no such header
  its name stays `"libc.so"`. The reader already checks what this needs
  (*The dynamic loader* above): one `PT_INTERP`, holding a NUL-terminated
  name, with the same bytes mapped, readable, at its `p_vaddr`; and
  `PT_PHDR` being the program-header table at the address `AT_PHDR`
  gives.
  - The name must be the musl profile's fixed path
    `/lib/ld-musl-x86_64.so.1` (`Elf.Loader.interp`), which the reader
    requires under `--loader=musl`. That is musl's `LDSO_PATHNAME` (`Makefile`,
    `syslibdir = /lib`), the name `musl-gcc.specs` writes, and the one
    the profile passes to the linker (`-Wl,-dynamic-linker`).
  - It is not the psABI's interpreter: the x86-64 psABI, section 5.2.1,
    names `/lib64/ld-linux-x86-64.so.2`. The musl profile relies on musl's
    own convention.
  - The gABI says that `PT_INTERP`, when present, precedes every loadable
    segment entry. The reader does not check that, for either loader,
    and it is not a premise here: Linux's `execve` reads the
    interpreter's name from the header wherever it is in the table, and
    both loaders find it by walking the table.
- **Identity.** The file the kernel maps at the `PT_INTERP` path is the
  checked `libc.so`, and its bytes do not change while the run uses them.
  - The run harness's guard (`scripts/musl_run_guard.py`, I11)
    establishes the path's contents. It runs the executable in an
    unprivileged user and mount namespace of its own, in which an overlay
    places the checked `libc.so` at `/lib/ld-musl-x86_64.so.1`. It hashes
    `libc.so`, its private copy and the file visible at that path inside
    the namespace before the launch, and never modifies the host's `/lib`
    (`tests/musl_run_guard_test.py`), given that no other mount exposes
    that tree under the record or scratch paths (a premise below).
    - It admits only the checked executable: the bytes it reads must have
      the SHA-256 the caller gives for the image `lean-cc
      --check-image=FILE --loader=musl` accepted (`--exe-sha256`), as `libc.so`'s must
      (`--sha256`). It opens the executable by the pathname given, as
      `execve` resolves it, reads it once through that open file, and
      runs a private snapshot of those bytes. It reads `PT_INTERP`'s name
      at its file offset, as the kernel does, and compares it with the
      string at its `p_vaddr` when that is nonzero, as musl reads it; it
      reads `PT_DYNAMIC` and the `DT_NEEDED` names as musl reads the
      loaded image, at their virtual addresses through the loadable
      segments' file contents.
    - A run counts as launched when the helper in the namespace reports
      that its checks passed and its `execve` did not return. A run whose
      process ends by a signal is recorded as unconfirmed, because the
      signal may have come before the `execve`.
    - The guard refuses on a host whose machine is not `x86_64`
      (`os.uname`), where an emulator could run the image and resolve
      its interpreter elsewhere. It writes nothing in the host's `/lib`:
      the overlay is private to the namespace, and it refuses a record
      or scratch directory whose resolved path is inside the directory
      `/lib` resolves to (`--record=/lib` included); a bind alias of that
      tree it cannot see, which a premise below excludes.
    - The launch contract is six premises, which the guard does not
      establish: a procfs of the guard's own PID namespace is mounted
      at `/proc`; the run is not cancelled;
      the program leaves no descendant running when its own process
      ends; the host's resolution of `/lib` does not change during the
      run (the overlay is mounted on the directory `/lib` resolved to
      when the helper hashed the interpreter, and the kernel resolves
      the path again at the `execve`), and no other mount (a bind
      mount, say) exposes the `/lib` tree under the record or scratch
      paths; the caller makes one attempt at
      a time per record destination, whose directory's resolution does
      not change during the run; and no `binfmt_misc` handler intercepts
      x86-64 ELF files on the x86-64 host (the kernel then runs the
      image itself). A run that breaks one is outside
      this section. The guard refuses to run without procfs. It is the
      subreaper of the run's process tree: when the program's process
      ends, it kills each process left running and reaps each left
      exited, and it passes `SIGTERM`, `SIGINT`, `SIGHUP` and `SIGQUIT`
      to the program. It records a run in whose tree it found any such
      process (an exited one included, conservatively), and a cancelled
      one, as no evidence.
  - What is trusted is that no process writes the overlay's backing file
    between the hash and the end of the run, an in-place rewrite
    included. The guard gives the run a backing file of its own, outside
    any shared build tree.
  - The environment pins:
    - `LD_PRELOAD` is unset. musl reads it unless the process is secure
      (`:1823–1826`), and a successfully loaded preload enters the lookup
      order beside `libc.so`, before or after it (`load_preload`,
      `:1962`). Either way it can change which definition a lookup finds.
    - `LD_LIBRARY_PATH` is unset or set only to the profile's directories.
  - In the admitted scope no other file is opened as a library. musl
    resolves to itself, without opening a file (`load_library`,
    `:1072–1105`), a `DT_NEEDED` name that is either:
    - `lib` followed by one of `c.`, `pthread.`, `rt.`, `m.`, `dl.`,
      `util.` or `xnet.` and any suffix (a prefix match: `libc.so` and
      `libm.so.6` both match);
    - exactly its own name, which in an ordinary launch is the full
      `PT_INTERP` string read at its `p_vaddr` (`libc.so` when that is 0).

    So the search paths select nothing. These are `DT_RPATH`,
    `DT_RUNPATH`, `$ORIGIN`, `LD_LIBRARY_PATH`, and the path file
    `<prefix>/etc/ld-musl-x86_64.path`, which musl locates relative to
    its own name (`:1127–1156`). The guard requires the `DT_NEEDED` list to
    name `libc.so`, and each other name to match a reserved prefix or be
    musl's exact own name, as above.
  - A run that starts the loader as a command (`ld-musl-x86_64.so.1
    ./t.exe`, the reference runs of MUSL-SHARED.md section 2) is outside
    this section. In that branch (`:1862–1912`):
    - the loader, not the kernel, maps the executable;
    - the loader's name comes from the original `argv[0]`, or, in `ldd`
      or `--list` mode, from the executable's `PT_INTERP`;
    - the loader accepts `--preload` and `--library-path` whatever the
      environment says.

    Such a run is recorded with its mode, its loader arguments and the
    hash of the file it invoked. It is not evidence for Theorem 2D.
- **Mapping.** The kernel maps the executable and `libc.so` at disjoint
  addresses, and in the admitted scope the loader maps no other object
  (`load_deps` opens nothing, *Identity*). When `AT_SYSINFO_EHDR` gives a
  nonzero address, musl attaches the kernel's vDSO to its object list
  after the global symbol order is built (`:1966–1988`). So the vDSO is
  in neither the startup relocations' lookup nor `dlsym(RTLD_DEFAULT,
  …)`'s. `RTLD_NEXT`, which can reach it through an object's `next`
  pointer (`:2275–2278`), is outside Theorem 2D's `dlsym` contract. The
  vDSO's pages are outside the executable's and `libc.so`'s pieces, and
  no checked declaration binds to a vDSO definition in the admitted runs.
- **Success.** In a run that reaches the executable's entry, every
  dynamic relocation of the executable and of `libc.so` has been applied
  before the transfer (`CRTJMP`, `:2075`). musl applies them in three
  stages:
  1. `_dlstart_c` applies `libc.so`'s relative relocations
     (`dlstart.c`);
  2. `__dls2` applies its symbolic relocations against `libc.so` alone
     (`:1757–1758`);
  3. `__dls3` applies them again in the final scope, the relative ones
     skipped (`:399–404`), and then the executable's (`reloc_all`,
     `:2028–2029`).

  Startup relocation is always eager. Lazy relocation exists only for a
  run-time `dlopen` with `RTLD_LAZY` (`prepare_lazy`, `:2079–2095`, used
  at `:2182`), and Theorem 2D's environment never satisfies `dlopen`.
  The profile still links with `-z now` (MUSL-SHARED.md, section 3), but
  musl's startup does not depend on it: under `--loader=musl` the reader's
  refusal of a link without it gives the profile as the reason.

  Failures before the transfer:
  - Until stage 3 installs `error_impl` (`:1828`), `error` is
    `error_noop` (`:40`).
  - After that, a reported startup error sets `ldso_fail` and execution
    goes on (`error_impl`, `:2424–2433`). This covers a missing symbol
    (`:445–447`) and a failed RELRO `mprotect` (`:1428–1432`). The loader
    then calls `_exit(127)` before the transfer (`:2048`).
  - A failure to allocate the initial TLS exits at once with 127
    (`:2017–2021`), and a failed thread-pointer setup can crash.

  In each of these runs the executable's entry is never reached, so the
  run is not a successful startup and is not evidence for the theorem.
  The guard's record does not show whether the executable's entry was
  reached: its `evidence` says that the checked executable was launched
  by the checked interpreter, not that startup succeeded, and a run
  that exits with 127 can have `evidence` true. Its `status` alone does
  not tell an exit from a signal (an exit with 143 and `SIGTERM` both
  give 143): a run that ends by a signal is recorded with `launched:
  null` and `evidence` false. Theorem 2D's other premises need their own evidence.
  It can still have run checked `libc.so` code before failing: the
  bootstrap calls, and the diagnostic's own `vdprintf`.
- **Lookup.** This covers the relocations of the final pass (stage 3)
  that name a symbol through a global or weak symbol table entry, and
  `dlsym` with `RTLD_DEFAULT`. A relocation with symbol index 0 makes no
  lookup. A reference GNU ld already bound within its image has no
  dynamic relocation. Stage 2's bootstrap lookups search `libc.so` alone.
  - The global symbol order is the executable, then the preloads (none,
    *Identity*), then the `DT_NEEDED` closure in breadth-first order
    (`load_deps`, `add_syms`, `:1960–1966`). A relocation through a local
    symbol binds to its own object without a search (`:432–434`).
  - A copy relocation's search starts after the executable
    (`head->syms_next`, `:431`). This is background only: the profile
    refuses `R_X86_64_COPY`, in a PIE too (MUSL-SHARED.md, the PIE
    ruling).
  - The search visits each object in order. In each one it uses the GNU
    hash table if there is one, else the SysV table, with no retry in the
    other table on a miss (`:320–325`). The hash walk returns the first
    entry of the name whose version index is not hidden: there is no
    `DT_VERSYM`, or the entry's sign bit is clear (`:262`, `:281`).
  - `find_sym2` then tests that one candidate. If it fails, the search
    moves on to the next object. The candidate passes when all of these
    hold (`:326–338`):
    - It is defined, with two exceptions. An undefined entry is accepted
      when the caller does not need a definition (`need_def`, which the
      relocation pass sets for `JUMP_SLOT`, `:434`), unless it is
      `STT_TLS`. On x86-64 such an entry passes the remaining tests when
      its value is nonzero, as a canonical PLT address is.
    - Its value is nonzero, unless it is `STT_TLS`: a thread-local
      definition at offset 0 is accepted. The reader refuses dynamic TLS
      symbols today, so no admitted image has one.
    - Its type is one of `NOTYPE`, `OBJECT`, `FUNC`, `COMMON` or `TLS`
      (`OK_TYPES`, `:302`).
    - Its binding is `GLOBAL`, `WEAK` or `GNU_UNIQUE` (`OK_BINDS`,
      `:303`). A weak definition is as eligible as a strong one.

    So the first image in order whose candidate passes wins. Under
    `C.Linked.ImagesOK` this is the rule the source resolution follows
    (`C.Linked.demoteLosers`, *Theorem 2D*). That the machine's dynamic
    bindings agree with it is a separate obligation of the joint image
    check: no losing image binds its own references to the name inside
    itself.
  - Version names play no part. musl reads the version table only for
    the hidden bit, so the reader refuses version tables in an image it
    checks for musl rather than model that lookup (`Elf.File.dynamicErrors`).
    That is a completeness restriction, recorded in `docs/COMPLETENESS.md`,
    *Current behaviour*. The admitted images are
    therefore unversioned, and every entry passes the version test.
  - A lookup that finds nothing tries musl's fixed large-file alias list
    next (`get_lfs64`, `:348–380`, tried at `:435`), which maps a `…64` spelling
    such as `readdir64_r` to its unsuffixed definition in `libc.so`. If
    that misses as well:
    - an undefined weak reference contributes `S = 0`, so the relocation
      still writes `S + A` (`:456`);
    - any other reference is reported as an error (`:436–447`; *Success*).
  - The image checks (MUSL-SH-5, MUSL-SH-7) are to refuse these shapes,
    so that an admitted image has none of them:
    - an unresolved weak reference;
    - a canonical undefined entry used as a definition;
    - a reference that only the large-file fallback resolves.

    The same checks are to establish that each admitted export is the
    definition this real lookup finds: a matching `.dynsym` entry alone
    does not show that.
  - `dlsym` with `RTLD_DEFAULT` searches the same global order
    (`do_dlsym`, `:2269–2279`, with `use_deps` 0). It applies no
    local-symbol binding, no `JUMP_SLOT` requirement and no fallback.
    Theorem 2D promises nothing about a `dlsym` result.
- **Writes.** Before the transfer, the loader writes these bytes of the
  executable and of `libc.so`, and no others:
  - the relocated fields. Copy targets would be too, but the profile
    refuses copy relocations (*Lookup*).
  - the `DT_DEBUG` entry of the executable's `.dynamic` (`:1991–2000`).
    The reader requires `.dynamic` to be writable when it has `DT_DEBUG`
    (*The dynamic loader* above).
  - its stores to libc's own objects. The stages are those of
    MUSL-SHARED.md section 2; the conditions are listed with each store.
    - Stage 2: `__default_stacksize`, raised to `libc.so`'s
      `PT_GNU_STACK` `p_memsz` when that is larger, capped at
      `DEFAULT_STACK_MAX` (`kernel_mapped_dso`, `:1449–1452`, called at
      `:1736`). The stock `libc.so` has 0 there, so it makes no store.
    - Stage 2b: `__hwcap`, `libc.auxv`, `libc.tls_size` and
      `libc.tls_align`.
    - Stage 3, unconditionally: `__environ`, the current thread
      descriptor's `sysinfo` (`:1817`), `libc.page_size` and `libc.secure`.
    - Stage 3, conditionally:
      - `__sysinfo`, when `AT_SYSINFO` is present (`:1816`);
      - `__default_stacksize`, from the executable's `PT_GNU_STACK` as
        above (`:1861`);
      - `libc.tls_head`, when the executable has a nonempty TLS
        template (`:1926`);
      - `libc.tls_cnt`, `libc.tls_align` and `libc.tls_size`, through
        `update_tls_size` (`:1637–1646`), with `tls_size` set
        temporarily again when the builtin block is reused
        (`:2040–2045`);
      - `__malloc_replaced` and `__aligned_alloc_replaced`, when lookup
        finds a replacement outside `libc.so` (`:2054–2057`).
    - Stage 3, last: `errno` set to 0 (`:2073`). `errno` is a field of
      the initial thread's descriptor. That descriptor is in the
      loader's `builtin_tls` unless the TLS layout needed a larger or
      more aligned block, which `calloc` then allocates (`:2014–2023`),
      and it is part of the live TLS block that T-S3 (ii) models. The
      store gives the zero `errno` C17 7.5p3 asks for at program startup.

    Which of these are `C.EnvOp.loaderWrite` operations depends on the
    theorem's filter (`Main.dynLoaderObjs`). An object is listed only if
    a checked `libc.so` unit defines it and `libc.so` does not export it,
    so a hidden candidate defined only by a foreign object is not
    listed, even when the loader writes it. For a listed object, each
    byte the loader stores is a pre-handoff, in-bounds integer-byte store
    to a writable byte, which is that premise's operation. The `libc.*`
    fields are members of the listed `__libc`. `__environ` is exported,
    and the loader's store to it is an ordinary environment write of a
    shared object. `PreHandoffFree` (the executable defines no name the
    loader reaches before the handoff) is what makes its pre-handoff
    slot and its final binding the same `libc.so` object.
  - the loader's own state in `libc.so`'s data. Examples are the `error`
    handler pointer, the `debug` record, the module list, `gencnt` and
    the saved addends. No checked unit declares these objects, so
    checked code reaches none of them except through a pointer the
    environment gives it.
  - the bytes written by libc code that the loader calls. The calls
    named in MUSL-SHARED.md section 2 are examples: `__copy_tls`,
    `__init_tp`, the bootstrap `calloc`, and `__malloc_donate` over the
    donated gaps (`reclaim_gaps`, `:614`, `:1958–1959`). A failing run
    adds the diagnostic's `vdprintf`. Each callee is the implementation
    the link selects, checked or foreign:
    - A checked callee's steps are checked steps. The premise's agreement
      clause asks the real process to match the modelled state, the
      stage-wise stores so far included, at each such call (the first
      `__copy_tls` reads `libc.tls_size` after stage 2b's store).
    - A foreign callee's effects are environment steps, made while the
      environment has control.

    After donation, the gaps belong to the allocator and are outside the
    footprint (T-S3 (iv), I8).

  A change to loader state while checked code runs, inside a call the
  loader made, is not an environment step: checked code does not yield
  to the environment there. Loader effects appear only at the open
  boundaries, when the environment has control.
- **Protection.** After the final pass relocates an object, the loader
  makes its `PT_GNU_RELRO` range read-only (`:1425–1432`). Stage 2 skips
  this, while the object list holds `libc.so` alone. The range is the
  half-open interval from the start's page to the end's page, both
  rounded down (`kernel_mapped_dso`, `:1446–1448`, the path of both
  admitted images). When the range is empty no `mprotect` is made. When
  it fails, except with `ENOSYS`, the loader reports a startup error
  (*Success*). Only the last such header counts.

  Theorem 2D does not use the modelled RELRO (round 3 of its review,
  P2.1 (a)). The image check (MUSL-SH-5) is to refuse a checked object's
  writable extent that overlaps the range at its provider's address,
  including one that only straddles the range's first page. So
  protection never meets a byte a checked store may modify. A checked
  `const` object can lie in the range: the const rule (C17 6.7.3p6)
  already forbids a store to it.
- **Construction and finalization.** The loader runs no constructor
  before the transfer. It only builds the startup constructor queue
  (`queue_ctors(&app)`, `:2010`, `:1510–1578`), depth-first with
  dependencies first, using marks so that a dependency cycle is broken
  when the queue is built.
  - After the entry, the executable's startup calls `__libc_start_main`
    (`src/env/__libc_start_main.c`). That calls `__init_libc`, then the
    second stage, which calls `__libc_start_init` (the loader's,
    `:1619–1625`) and then `main`.
  - `__libc_start_init` runs the queue (`do_init_fini`, `:1579–1618`):
    each object's `DT_INIT` before its `DT_INIT_ARRAY`. It skips an
    object already constructed, or one this thread is constructing (a
    reentry), and waits while another thread constructs one.
  - At `exit` (`src/exit/exit.c`), `__funcs_on_exit` runs first. Then
    `__libc_exit_fini` (`:1469–1497`) runs the finalizers of the objects
    that finished construction, in the reverse order: `DT_FINI_ARRAY`,
    last entry first, before `DT_FINI`. Then `__stdio_exit` runs.

  The chronology is T-S3 (iii)'s. I6 checks the `DT_INIT` and `DT_FINI`
  targets and their calling convention, not this order. These loader
  functions are gcc-built (`dynlink.lo`), and they call each tag or
  array entry directly. Such a call is a call in to the program only
  when its target is an admitted checked entry. An approved foreign CRT
  target, such as the executable's `DT_INIT`, is foreign code run by
  foreign code. Unlike the glibc lane's *Initializers and finalizers*, in
  the startup scope no constructor runs before the program's entry.
- **Unloading.** The startup images stay loaded for the whole run.
  `dlclose` only validates the handle (`src/ldso/dlclose.c`), and the
  rollback of a failed run-time load, which can unmap that load's
  partial objects (`:2134–2160`), is outside the admitted runs. So the
  static storage of both images exists for the whole execution, which
  C17 6.2.4p3 requires of objects with static storage duration.

What C17 asks of these paths includes, among others:
- objects with static storage duration are initialized before program
  startup (5.1.2p1, 6.7.9p10). The mapped file data and the zero-filled
  storage supply the values, and the completed relocation (*Success*)
  supplies the address-valued representations;
- `main` is called at program startup (5.1.2.2.1p1), and `errno` is 0
  there (7.5p3);
- static storage lives for the whole execution (6.2.4p3);
- returning from `main` and calling `exit` behave as 5.1.2.2.3p1 and
  7.22.4.4 say: functions registered with `atexit` run in the reverse
  order of their registration, and the streams are flushed.

The interpreter mechanics, the ELF constructor and finalizer tags and
the lookup order are implementation details, fixed by the gABI, the
x86-64 psABI and the pinned musl source.

### Foreign thread-local storage (issue #290, item 2)

Our units have no thread-local storage: see `slice.global` and
`Slice.prune` for what lean-cc refuses at intake (milestone 9). Another
object of the link may have it, and a Lake executable always does (the
Lean runtime's), so the image has a `PT_TLS` segment and thread-local
sections. The reader's rules for them: see `Elf.parse`,
`Elf.File.tlsErrors`, `Elf.File.tlsBound`, `Elf.File.definedSymbols`,
`Elf.File.dynDefSymbols`, `Elf.File.readAddr` and
`Elf.File.dsoHandleSize` (*Foreign thread-local storage* in
`Target/Elf.lean`). Meeting them removes only the TLS-specific refusal;
the image's other checks still decide whether it passes. With them, and
`ImageCheck.place`'s refusal of an anchor in a thread-local section
(`.anchorTls`), no byte the check relies on is a byte of the
initialization image, and no proof reads its contents. Trusted, beyond
the cases above:

- **The kernel** ignores `PT_TLS`: it maps the loadable segments only.
- **The dynamic loader** reads `PT_TLS` to lay out the static TLS of
  the main thread, which it allocates outside the image (as it allocates
  the thread control block of every dynamically linked executable,
  `PT_TLS` or not; a static glibc's startup sets up its own, the
  driver's freestanding startup neither, docs/DRIVER.md), the block
  placed congruent to `p_vaddr` modulo `p_align` (`l_tls_firstbyte_offset`),
  so a thread-local section's alignment, met at its link address, is met
  in every copy; before
  `e_entry` it applies the dynamic relocations, among them any in
  `.tdata`, and
  then copies the initialization image from the image's memory into the
  main thread's block, zero-filling the tail. Threads: see
  docs/C-SEMANTICS.md, *Restrictions*, 16 (`EnvOp.threadStart`,
  `EnvOp.threadExit`, which the target's `Open.Ops` has no rule for). `%fs` and the TLS blocks are the
  environment's: our units have no thread-local symbol reference and
  no compiler-generated TLS access; an access of ours through a pointer
  foreign code supplies (`&x` of its own `_Thread_local int x`, which
  C17 6.2.4p4 lets the same thread use) follows the ordinary rules of
  the foreign-code contract, as for any foreign storage.
- **Restrictions** (refused, not assumed): a thread-local dynamic symbol
  (`Elf.File.dynamicErrors`) and the TLS dynamic relocations
  (`R_X86_64_DTPMOD64`, `DTPOFF64`, `TPOFF64`: `Elf.File.dynRelocErrors`
  accepts none), so a TLS block a shared library defines or binds to is
  not covered; a static glibc, which sets TLS up itself, stays outside
  the check's scope as before.

### lld's `.relro_padding` (issue #244)

lld appends a zero-filled, writable `SHT_NOBITS` section,
`.relro_padding`, to the RELRO region, so that `PT_GNU_RELRO` ends on a
boundary of lld's effective common page size (`-z common-page-size`,
bounded by the maximum page size). `rawSections` loads and
puts in the section view only nonempty allocated sections (other than
`.tbss`), so an empty `.relro_padding` (lld emits one when the RELRO
region already ends on that boundary) is never in the section view, as
no empty section is (its header and name are still decoded). A nonempty one it
leaves out of the
section view (`RawImage.sections`), as it leaves out the read-only notes
and `dynMeta`, only under all the conditions of `Elf.File.relroPadding`
(`Target/Elf.lean`): its name, `SHT_NOBITS` and `SHF_WRITE` in its own
header, no symbol of the symbol table or the dynamic symbol table in it
(by an ordinary section index naming it, or by a raw `st_value` in its
half-open range, whatever the symbol's section, absolute constants
included, but for a thread-local symbol, whose value is an offset in the
TLS block), and its end where a `PT_GNU_RELRO` segment ends. A
nonempty one is first read as any section: its segment must load it and grant its flags
(`rawSection`), it may not overlap another nonempty allocated section in
image memory (`sectionOverlapErrors`, which leaves out `.tbss`), and it
is kept when its segment is executable, so that an image the rest of
the reader accepts is refused by the writable-and-executable check
(which `--loader-only` reports; the full check may refuse it earlier,
while building the model: by its layout, where it is a `.text` piece,
or for a missing environment return label).

Left out, it is no piece of the model: nothing of ours is placed there.
Its bytes are still mapped writable memory until something makes the
pages of `PT_GNU_RELRO` read-only. With a dynamic loader, that is the
pages its rounding to the system page covers, which can be none of the
padding (with `-z common-page-size` below the system page). A supported
static `ET_EXEC` (no `PT_INTERP`) relies on the premise of *The dynamic
loader* above: its startup code is trusted not to apply RELRO
(`relroRanges` gives none for it). An `ET_DYN` file without
`PT_INTERP` is refused by `toRawImage` when it has `DF_1_PIE` (a static
PIE, or any PIE linked without a program interpreter, with or without
`DT_NEEDED`) or no dynamic linking information; any other is read as a
shared object, to which `ld.so` applies RELRO when it loads it, so
`relroRanges` gives its ranges. What is trusted is that the section is
lld's padding: no part of the program, which no code of the link
addresses. A section failing any condition is left to the reader's
ordinary rules; as lld writes it, a writable, non-executable
`SHT_NOBITS` section (a `.bss` piece), the model's layout then refuses
it when a nonempty writable file-backed section (`.data`) follows it (a
writable and executable one is refused too: by the
writable-and-executable check, once the rest of the reader accepts the
image, or earlier, while the full check builds the model, by the layout
or for a missing environment return label). A symbol that is not
thread-local and whose raw `st_value` lands in the padding keeps it
whatever it names (the index rule holds for every symbol type, a
thread-local one too): with `--emit-relocs`, the local `STT_SECTION`
symbol of a `.tbss` that starts where the padding starts keeps the
padding, and the layout then refuses the image when a nonempty writable
file-backed section (`.data`) follows it. `Target/ElfTests.lean` tests the section
reader (`rawSections`) on constructed files: which keep the padding in
the section view and which the reader refuses (`relro_padding_out`,
`relro_padding_kept`, `relro_padding_read_first`). It also tests
`toRawImage` on modified parsed records of one executable (the added
section and headers are not encoded in its bytes): the padding omitted
and kept, ending with `PT_GNU_RELRO` off a page boundary, in a segment
running past it, and in lld's order between `.got` and `.data`
(`relro_padding_whole`). Decoding the section and segment headers from
bytes is the parser's, tested elsewhere in the file. docs/design/MUTATIONS.md lists mutants that
drop each condition and each of its separate checks: the name, the type,
writability, the address check, the index check, the dynamic symbol
table, and the RELRO end and segment type, plus the thread-local
exception, the ordinary-index rule (`SHN_ABS` names no section) and
the executable-segment rule.

### The linked-image check in the driver: a temporary deviation from PLAN.md

**Which links get the check** (a summary of the rest of this section):
every link of an executable that includes C units compiled by lean-cc,
compiled in the same invocation or recompiled from the unit records in
its inputs (a frozen unit's replayed from its AST record,
`-fvcc-frozen-record=`, and a checked final link refused when a
frozen note the image carries has no matching record): freestanding (`-nostdlib`) or with the host C library, a PIE
or not (the host gcc's default, or `-pie`/`-no-pie`), eager binding; and
every `-shared` link, which is refused instead of linked unchecked
(docs/DRIVER.md, *Shared objects*). A partial link (`-r`)
makes an object, not an executable, and is checked when it is linked
into one or, by the driver's `-shared`, into a shared object. Not checked, and said so on standard error, never silently, in
an executable's link (under `-shared` each is refused): a
static glibc (`-static`), lazy binding (`-z lazy`); a final link with no C
compiled in the invocation and no record in its inputs; a link that
includes none of the recorded units, or units with no code or data
(declarations alone; a kept unit with a common definition and no code
or data is a third case, which is checked, through the evidence of
*Links with common symbols of ours* below).
`-fvcc-require-image-check` refuses each of these (before the link
where it can be decided from the options, `Driver.linkRefusal`; after it,
from the units the image carries, `Driver/Main.lean`), so with it every
executable `lean-cc` produces from C is checked, or the build fails.

A link outside the check's scope gets no comparison of the image with
the units, so a disagreement only the image check finds would go
unreported there. Two cases need refusals of their own: the first only
the image comparison would find, and the second it accepts, so a
separate guard of the link refuses it. The first is refused at compile
time instead (issue #984). It is a definition, not local, of a name GNU ld may assign or
make itself (`C.ldAssigned`). The default scripts assign `__bss_start`,
`_edata` and `_end` over any definition. ld makes `_DYNAMIC`,
`_GLOBAL_OFFSET_TABLE_` and `__GNU_EH_FRAME_HDR` in some links, and there
the outcome depends on the link. In a plain link the source semantics
gives `int x __asm__("_edata") = 5;` its own block
(`C.Linked.ResolveOK.ldAssign` applies only to links that are not plain),
so `return x;` is 5 there. In a hosted dynamically linked executable,
ld's assignment wins and the program returns 0. A checked link refuses
that image (a decoder displacement mismatch). Before the refusal, a link
with effective `-z lazy` made the executable with only the "not checked"
note. The driver refuses an object that defines such a name
(`CUnit.ldAssignedSymbol`) on every path that compiles fresh C or a
frozen AST to code: `compileToAsm`, `Frozen.compile`, and `compileC` and
`compileCSrc`, the latter two for `--emit-c-unit` and the standalone
check. So no object or assembly that lean-cc makes now has such a
definition. An object made before the refusal, or by another compiler,
is not covered. The fix in the source semantics is #984's (`Linked.WF`
refusing the definition for every link).

The second is the address of a function a lean-cc unit only declares,
taken in a dynamically linked non-PIE executable (`-no-pie`) where a
shared library defines the function (#859). Our reference in a body
resolves to a PLT entry of the executable's, which is the function's
address only if the link makes it canonical, so the library's own GOT
can give the same function another address, and the two compare unequal
(C17 6.5.9p6); an address word in our data the link can instead leave
to the loader, which resolves it to the library's own address, where the
model, whose block for the function is at the PLT entry, has none. A
compile cannot know what its link defines, and a `-fno-pie` compile
emits, for the same elaborated unit, the code a `-fPIE` one does, so
neither refuses it (a PIC compile
refuses every such address, `[driver.fn-addr-pic]`).
The link refuses it, for the address of a function no kept lean-cc unit
of the link defines with external linkage (`FnAddr.linkNoPieRefusal`):
the checked link, `--check-image`, and the driver's own `-z lazy` link,
which skips the linked-image comparison, though the common-symbol gate
still runs. In a checked link the comparison establishes that the
reference reaches the lean-cc body. In the `-z lazy` link, the address
sites are those of the units compiled in the invocation and of every
recorded unit replayed: the occurrences the link included, by its map,
or, where no map the driver can read settles an occurrence, every one it
may have included. Its definitions are only those of units known to be
in the image: the units compiled in the invocation, an object named on
the command line, and a unit whose note the output holds. A definition
counts only if the image binds the name in the executable: its dynamic
symbol table does not hold the name, or the name `--wrap` sends the
reference to, undefined (a source or a note alone does not show this: a
partial link can keep a unit's note and drop its code). So the guard is
conservative: where no readable map settles an occurrence (or a linker
script dropped a note), where the only unit defining the function is a
recorded one whose replay fails, or where the image's dynamic symbol
table cannot be read, it may refuse a link that would otherwise pass;
its refusal says so. An image with neither a program interpreter nor a
dynamic segment (a static link) is not judged. Not covered: a lean-cc object, compiled `-fPIE` or
`-fno-pie`, that another driver links `-no-pie`, with no `--check-image`
of the result; and, in the driver's `-z lazy` link, a recorded unit
whose replay fails, which is not scanned.

A recorded unit a `--gc-sections` link discarded whole is no unit of the
checked program: once the discard is established (with a retained local
anchor as the witness that the image's local anchors were not all
stripped, `-x`, a local symbol of the unit's own definitions not
counting, since `-x` keeps the linker's localised ones; a link that strips only some local symbols is not
excluded by it, docs/DRIVER.md), it is named on standard
output, its record certifies nothing, and the others are checked (`ImageCheck.discards`;
docs/DRIVER.md, *Units the link discarded*). A unit the link kept part
of is refused (the units established as discarded are still listed). A
link whose recorded units all seem discarded, or some with no witness,
is refused too (whatever `-fvcc-require-image-check` says), and that
refusal names the units on standard error and none on standard
output. The classification is not a
premise of any theorem: a unit it calls discarded has no claim made
about it, and any of its bytes still in the image would be foreign: code
the model never runs, or data whose contents the model leaves open
(foreign data, which our units read only as the interface's premises
allow).

PLAN.md (*Testing*, item 6) asks the linked-image check for every
compiled program, with `lean-cc` failing if the image does not match.
The driver (`Driver/Main.lean`, `Driver/Build.lean`) runs it, mandatory,
after every link of C compiled in the same invocation (the post-link
gate in `Driver/Main.lean`, which reads the map and the records, replays
them, lists the discards and may refuse first, then the image comparison
`CheckImage.postLink`,
against the units compiled for the link that it kept (a unit a
`--gc-sections` link discarded whole is listed instead; docs/DRIVER.md,
*Units the link discarded*), the foreign functions their
prototyped declarations name, `CUnit.foreignOf`, and their source
interface, `CUnit.ifaceOfTagged`): a **freestanding link** (`-nostdlib`),
which the driver links static and non-PIE with its own startup code
(`Driver.startupAsm`: `_start` calls `main`, whose return site is
`__vcc_env_ret`, and exits with its result), and a **link with the host
C library** (the default), which the driver links against the shared C
library with eager binding and the relocations kept, a PIE or not as
gcc links by default or as the user's `-pie` or `-no-pie` asks
(`Driver.hostLinkArgs`: `CheckImage.dynLinkFlags`, `-Wl,-z,now
-Wl,--emit-relocs`, and no `-pie` or `-no-pie` of the driver's; the
check reads the kind from the image's ELF type, either checked; the environment's
return label is then `__vcc_env_ret` if the image defines it, else
`_start`, `CheckImage.envRetFor`; *The dynamic
loader* and *Position-independent executables* above). Under `-shared`
the link (with the host C library, or without it under `-nolibc` or
`-nodefaultlibs`) makes a shared object, with
`-shared -Wl,-z,relro -Wl,-Bsymbolic-functions` added, checked as one
(*Shared objects* above; docs/DRIVER.md, *Shared objects*).

The check is on the delivery path in time, too (PR 21's fourth review):
the driver links to a staging path in a private (owner-only) directory
in `TMPDIR` or else `/tmp` (`Driver.stagingPath`,
`Driver.freshTempDir`; PR 21's eleventh review and PR #43's third: so the
bytes published are the bytes the gate after the link passed, and every check of the image is in
that directory; its cleanup removes the staged image and the directory,
by `unlink` and `rmdir` only, PR #43's first review; a staged link to
`/dev/null`: docs/DRIVER.md, *Staging*), runs the gate after the link on it (docs/DRIVER.md, *The check after
the link*, says when that publishes an image it did not check), and only then publishes its bytes at the output (copied
into a private (owner-only) directory made in the output's directory,
and renamed from there onto it, by the output directory's real path;
docs/DRIVER.md, *The threat model*); a link or check that fails removes the staged file, so a
rejected image is never published (and an existing output is left as
it was, when the outputs the user asks for have distinct names). The post-link gate also checks that the compiled C units link
as C (`C.Linked.WF` of the units under the common rule,
`CLinkCheck.linkedOf`, `srcJ`'s source: with no common overridden,
which the image check asks, it is the refinement theorem's premise,
`srcAt`'s; `C.Linked.WF` reads no unit's profile, so the gate's
`Profile.base` does not change it), with a decision
procedure proved sound (`Driver.CLinkCheck.wfCheck_sound`; the gate's
`problem` is `none` exactly when `wfCheck` holds, `problem_eq_none`), so that
`int a[4]` declared in one unit and `int a[1]` defined in another, which
`ld` links, is refused. Each unit is checked at the profile it was
compiled or replayed under (the invocation's options for a unit compiled
in the link, its unit record's or AST record's for a replayed one; in
the explicit-source image check, `--c-unit=`, the command line's one
level for every unit, docs/DRIVER.md), so a checked link or image whose
kept C units the check uses at different trailing-array levels
(`-fstrict-flex-arrays`, `Linked.WF.flexLevel`) is refused too. `C.Linked.WF` compares structures member by
member but not by a member's alignment specifier, which C17 6.2.7p1
also compares: the frontend records it (`Member.alignas`, apart from
the effective `Member.align`), but `C.memberMatch` reads neither. The
driver refuses such specifiers, and `aligned`
attributes, on members before elaboration (`Driver.alignedMemberAt`, a
scan of the printed syntax tree in `Driver/Frontend.lean`, trusted), in
system headers too, but for GCC's `max_align_t` exactly as printed
(`Driver.alignedAllowed`: no tag and members of reserved names, so no
program's own type is compatible with it), and refuses any brace inside
an attribute's arguments (`__attribute__((...))` or `[[...]]`), which
could define a structure the scan would not see, with a message saying
so (`Driver.AlignHit`, issue #91). `C.Linked.WF` compares enumerated
types (with each other and with their compatible integer types,
6.7.2.2p4), and atomic and complex types, as C17 6.2.7p1 does, short of
the restriction that two complete enumerated types of different units
also share their compatible integer type (docs/C-SEMANTICS.md,
*Type compatibility*, third departure), and the semantics has
accesses of complex and atomic scalar types (`C.chunkOf`) and ABI values
of complete enumerated types (`C.ToAbi.enum`), so neither the comparison
nor those values is what this keeps out: as a restriction of the slice,
which admits no complex or atomic members, and of enumerated members
only those of its multi-byte enumerated types (`Slice.memberEnumOk`:
not one-byte, bit-precise, 128-bit or incomplete ones, enumerated
bit-fields, or enumerated types inside function types), the gate
refuses any declaration of a linked symbol, used or not, whose type
reaches a structure or union with a member it does not admit (`Driver.CLinkCheck.enumUnitsOK`,
one walk of each unit's table; `enumOK` names the symbol at fault; the
intake refuses those of the symbols a unit defines or uses). As a
restriction of the slice too (decision 72, `slice.fnptr-twin`), the gate
refuses a link in which a unit has a site of the intake's twin refusal
(`Slice.twinHits`) whose type holds a function type naming a structure
or union with a twin in another unit (`Slice.compTwin`) that the gate
does not find compatible with it (`Driver.CLinkCheck.twinUnitsOK`, the
units' used declarations recomputed by `Slice.defsCheck`; docs/C-SEMANTICS.md,
*The decision-72 refusals*). Likewise for enumerated types
(docs/design/ENUMS.md E3-ii), it refuses two units whose tables, used
or not, have enumerated twins: complete, of one tag and the same
constants, of different compatible integer types
(`Driver.CLinkCheck.enumTwinUnitsOK`, `Slice.enumTwin`); and a used
declaration, whose type holds an enumerated type (or, in a unit with
one, declared at block scope), of a function no unit of the link defines (`Driver.CLinkCheck.enumOutOK`,
`Slice.enumOutDecls`), whose definition the environment's tables may
give a type no unit's relate (docs/C-SEMANTICS.md, the home of an
external definition). Of an object's alignment, `C.Linked.WF`
and the gate ask only that each declaration's divide the definition's,
which is what the program needs. They do not check C17 6.7.5p8, that
the `_Alignas` specifiers of an object's declarations are equivalent
and that the definition has one if another declaration does (issue
#91). The pinned frontend records, for each declaration, the effective
nonzero alignment of each kind, its `_Alignas` specifiers' largest apart
from its GNU `aligned` attributes' (`DeclLoc.alignas`,
`DeclLoc.gnuAligned`; `_Alignas(4) _Alignas(8)` gives `some 8`,
`_Alignas(0)` alone `none`; `aligned` is a minimum, which GCC links with
a larger one on the definition), but the checks read only the effective
alignment per object, merged over its declarations, and compare no
specifiers. So an admitted `_Alignas(4)` declaration of `int g[6]`
against an `_Alignas(16)` definition links (the C link predicate's
divisibility; a scalar `int` of alignment 8 the intake refuses,
`slice.align`), although C17 makes it undefined. A check that saw only
the merged effective alignment could not refuse it without also refusing
valid GNU C (`aligned(4)` against `aligned(16)`); one comparing the
recorded `DeclLoc.alignas` could, leaving `DeclLoc.gnuAligned` to its own
rule. A partial link (`-r`, `Driver.isPartialLink`, decided on
the link options read with their operands, so that `-Wl,-Map,-r` is not
one; PR 21's fifth review)
produces an object, not an executable: it gets no startup code and no
check, which runs when the object is linked into an executable. A
checked link is staged in a private file and published only once the
check has passed (or found nothing to check, with a note, as above), so
the output holds the image that passed or is left as it was (a separately requested output of the same name, a map say, is
the user's to avoid; docs/DRIVER.md, *Inputs*); a link to `/dev/null`
is as docs/DRIVER.md, *Staging*, says (PR 21's fifth review).

The deviation is limited to the executable links the user explicitly asks to be
outside the check's scope (`Driver.uncheckedReason`; under `-shared`
each is refused instead): a **static
glibc** (`-static`: IRELATIVE relocations, which the
reader refuses; its own `PT_TLS`, which it sets up itself, is not why) and **lazy binding** (the user's `-z lazy`, as
`-Wl,-z,lazy` or `-Xlinker -z -Xlinker lazy`), each decided on the
effective options of the link the driver runs, in link order
(`Driver.effectiveLazy`): the last of the linker's `-z lazy` and `-z now`
(GCC passes the driver's own `-z KEYWORD` before every `-Wl,` word, so
the driver's `-Wl,-z,now` overrides a `-z lazy`, and the image is eager
and checked); `-static` has no negation in GCC. For those the check is **not run**; the driver says so on standard
error (`Driver.uncheckedNote`), never silently, and
`-fvcc-require-image-check` refuses such a link before any step of the
build runs (docs/DRIVER.md has the order).
Neither is only noted when it may hold a unit with a common symbol
(#1068, settled items 22, 23 and 25): a unit compiled in the invocation
or a recorded unit whose replay succeeds, with a common-form definition,
is refused by name; a recorded unit whose replay fails, or throws, is
refused (`commonUnchecked`) unless every included object of the inputs
carrying its record has a symbol table, readable, with no `SHN_COMMON`
or `SHN_X86_64_LCOMMON` row (a record in assembly the link assembles, or
in no object, refuses). The records judged are the pre-scan's, of the
inputs the link included, not the output's notes: every object on the
command line, and an archive's member when the link's map names it (the
driver's private map, copied byte for byte to a user's `-Map`). A narrow
exception (settled item 25 (d)) fails closed: with no map the driver can
read, every member carrying the record counts as possibly included, so
such a link with a failing replay and a possibly included common is
refused though GNU ld would not have taken that member. Its cases:
`-M` or `--print-map`, `-Map=-`, a `%` in the user's map name, a user's
map named by a directory, `--no-print-map-discarded`, and a private map
that cannot be read. The trusted parts are the pre-scan's walk
(`UnitRecord.scanCommons`), the selection (`UnitRecord.selectedOwners`,
by the map's names, `UnitRecord.mapOwners`), the verdict
(`CheckImage.uncheckedVerdict`) and the symbol-table reader it uses
(`Driver.CommonEvidence.readRelObj`, through `CheckImage.commonRowsOf`).
(Were one of them missed, the check itself refuses the image: lazy
binding and a static glibc's relocations are reader errors, so the
build fails, it does not pass unchecked. A PIE is not missed: the
reader and the check accept a supported PIE, and the driver's post-link
check reads one, from an explicit `-pie` or the host's default, before
it publishes the image.)

Objects compiled by `lean-cc -c` (or a partial link `lean-cc -r`, an
archive of them, assembly made by `lean-cc -S`) and linked in a later
invocation are checked there from the unit records they carry (a note
`.note.vcc.unit`; docs/DRIVER.md, *Checking separate links*): the driver
reads the records in the link's inputs before the link (so that it links
with the check's flags), recompiles each recorded unit from its source
(after the link, once for each distinct record the output carries
that the invocation did not compile, `CheckImage.recordCounts`; a
frozen unit's is replayed from its AST record instead,
`-fvcc-frozen-record=`: once the output carries a frozen note, every
record given so is replayed, and a failing one refuses the link, and a
checked final link is refused unless each frozen note the output
carries has an AST record whose replay gives that note; docs/DRIVER.md,
*Frozen units*),
and checks the image against those of them the link kept (a unit a
`--gc-sections` link discarded whole is listed and not compared; *Units
the link discarded* in docs/DRIVER.md). The records are never trusted
for soundness: a unit is recompiled, and the image must match each one
the link kept, and a
record that the link put into the image but the pre-scan did not find
fails the link, as does an input the link included (by its map) whose
record is not in the image (the map read by the columns GNU ld prints;
a row that cannot be read fails the link). A link that includes none of
the recorded units, or whose units have no code or data, checks nothing,
which `-fvcc-require-image-check` refuses, as `-shared` always does. A
kept unit whose only definitions are common symbols is not such a unit:
its commons are checked (*Links with common symbols of ours* below). A record's options reach no
subprocess unless the frontend takes them. What stays trusted is that an object without a record
(gcc's, or a lean-cc object whose note was removed) is foreign (in an
executable's link; under `-shared` such an object's input sections,
other than GCC's CRT objects', are refused, docs/DRIVER.md, *Shared
objects*), as
before. A shared library is foreign whatever records it carries, a
checked library included (PIC PR 6c, #722): its records are neither
replayed nor trusted. A final link for
which the build plan compiles no C in the invocation and whose inputs
carry no record is not checked: the driver notes it
(`Driver.uncheckedFinalNote`), and `-fvcc-require-image-check` refuses
it (`Driver.uncheckedFinalLink`, decided from the plan, not from the
kinds of the inputs; PR 21's ninth and tenth reviews).
`lean-cc --check-image=FILE --c-unit=FILE.c...` checks an image against
given sources, and `lean-cc --check-image=FILE` alone against its records
(tests/run.sh does, for the fixtures linked by `ld`). Its frozen units
are replayed from their AST records (`--ast-record=`), every visible
frozen note's, and with `--certificate=` the kept ones (a unit the link
discarded whole is not) compared, in the image's order, with a
certificate's programs and profiles (`Driver.ImageCert`; docs/LVCC-COMPILE.md,
*Checking an image of frozen units*): an executed check, trusted as the
run of every image check is, whose reader and comparison are trusted
tooling, not kernel facts (docs/design/IMAGE-CHECK.md section 6, *Trust
boundary*). The startup code of
a link is foreign (the environment's) and trusted to call `main` and end
the process as the open semantics' environment does. For a freestanding
link the driver checks that much of its own startup in the linked image
(PR 21's seventh review, `CheckImage.startCallProblemOf`): the code at
`_start` is `Driver.startupAsm`'s, `__vcc_env_ret` is its return site,
and its call reaches the compiled `main` of the checked model, so a
`-Wl,--wrap=main` cannot make it call a foreign wrapper. glibc's startup
(a link with the C library) is not checked this way.


### Links with common symbols of ours (issue #1068)

When a unit of ours contributes a common request to a link
(`ImageCommons.ourCommonNames`: the names of the units' common-form
definitions, taken over every recorded unit, kept or discarded whole),
the image alone does not show how the link resolved those names. The
check that applies is then the common-aware one,
`ImageCommons.checkFileCommons` (docs/design/COMMON-EVIDENCE.md), and the
driver dispatches to it on `ourCommonNames`. The legacy entry
`ImageCheck.checkFile` refuses any unit with a common-form definition
(`commonEntry`), so no common passes it as a regular definition. With
no common of ours the check is the one above, unchanged: nothing it
accepts is newly refused, and its `Link.linkWith []` witness is proved,
not checked (`ImageOpaque.checkFile_nil_linkWith`).

**What it reads and who reads it.** Beside the image, the listing and
the replayed units, the common-aware check reads an input witness
(`CommonEvidence.InputWitness`): the link's selected static inputs, by
occurrence, with their own section and symbol tables, and GNU ld's map
records about them (the input-section rows with the statement that
selected each, the symbol rows, the active script assignments and the
common table), and, for each unit, the replayed object's tables
(`ImageCommons.UnitObj`), from the replay assembled with the driver's
own assembler. The trusted tooling is:

* `VerifiedCC/Target/CommonEvidence.lean`: the witness's types, and no
  code;
* `Driver/CommonEvidence.lean`: the collection. `readRelObj` reads an
  input's section headers and `.symtab` (x86-64 `ET_REL` only),
  `parseLinkMap` the map's records, by the columns GNU ld prints, and
  `collectWitness` selects the inputs from the map's `LOAD` rows and
  archive table, reads them from their files (against the directory the
  link ran in), and adds the image's `DT_NEEDED` names. It collects and
  does not judge: it fails only on a map line that fits none of its
  records (`commonMapUnreadable`) and on an input it cannot read or
  identify (`commonInputUnknown`). Like the adapters above, a collector
  that read other inputs or rows than the link's would weaken the check
  without failing it;
* `VerifiedCC/Target/ImageCommons.lean`'s check: `checkFileCommons` and
  the functions it runs (the intake, the association, the image row,
  the placements and allocations, the model, the per-name comparisons
  and the checks after the model), executed, as `ImageCheck.lean`'s
  are.

Untrusted, with proofs, adding nothing to trust:

* `ImageCommons.checkFileCommons_nil`, what an accepted verdict
  establishes: the image parses, `ours` is our units placed on it,
  `Link.linkWith commons (ours ++ foreign) envRet = .ok L` with the
  model-stage problems empty, `ImageFacts` of `L` (the facts
  `checkFile_nil` states), the common evidence (`CommonEvidence`: for
  each name of ours, the model's contributions are the witness's
  through the association the checker derives, and the image's storage
  and final row are the model's), the dynamic refusals' facts and the
  witness's internal consistency (`WitnessValid`);
  `checkFileCommons_unassoc_perm`, that the verdict is the same for any
  order of the witness's inputs;
* `VerifiedCC/Target/LinkWithFast.lean`: the check links with
  `linkWithFast`, one resolution pass, and `linkWithFast_eq :
  @linkWithFast = @Link.linkWith` proves it equal to the trusted
  `Link.linkWith` on every input, errors included;
* `VerifiedCC/Target/ImageOpaque.lean` (the opaque path's `linkWith []`
  witness) and the transfer theorems of `LinkWithFacts.lean` it uses
  (`linkWith_nil_of_link`, and `linkWith_nil_of_link_relro` for the RELRO
  ranges).

**The correspondence premise.** The verdict is about the witness it is
given. That the witness is the real link's is a premise, stated here.
On the driver's path the driver ran the link, so the map is the link's,
and it reads the inputs right after the link: the premise is that they
did not change in between, the premise that already covers the unit
records. A standalone check (`lean-cc --check-image=FILE
--link-map=MAP [--link-dir=DIR]`, docs/DRIVER.md, *Checking separate
links*) rests on the **standalone correspondence premise**, in two
halves:

* **authenticity**: the map is the one GNU ld wrote for this image;
* **retention**: each file it names still holds the bytes the link
  read.

Completeness of the map is checked, not assumed: an authentic map can
omit rows (`--no-print-map-discarded` leaves out the discarded list), so
each section the evidence reads, and each winning allocation's `COMMON`
row, must have a row, else the image is refused (`commonMapIncomplete`).

**What the interface assumes.** Two premises of the commons interface
(docs/design/COMMONS.md, section 6) are trusted here:

* **A shared object's other routes to our storage.** No shared object
  binds an evidenced common name (a name of `ourCommonNames`, one to
  which a unit of ours contributes a common request): the check refuses
  a shared-object image with our commons (`commonShared`), any such name
  in the image's `.dynsym` (`commonDynamic`), and an `R_X86_64_COPY`
  naming one or copying into a common allocation (`commonCopy`). A library can still reach our
  storage by another route, a pointer it is handed. Until entry to
  `main` that is the premise of *Initializers and finalizers* (*The
  dynamic loader* above): startup and initialisers preserve the visible
  initial bytes. After it, it is the existing environment model, in
  which a foreign access through an escaped pointer is an environment
  step.
* **A foreign object's static references resolve where the model's
  resolution says.** The check establishes the resolution of our names
  from the inputs' own tables and compares our references with the
  image, but it does not follow each foreign reference. Ordinary ELF
  precedence does not establish this premise: a `--wrap=x` link, for
  example, redirects a foreign object's undefined reference to `x` to
  `__wrap_x`, while our unit, which defines `x`, still matches the model.

**Completeness limits.** These refuse links GNU ld accepts; each applies
only to a link with a common of ours (docs/design/COMMON-EVIDENCE.md,
section 8). They are refusals of the check, not departures of the
source semantics (decision 72, PLAN.md, is about those):

* **a foreign override of a common of ours** (`overrideProblems`,
  reported as `commonProvider`): a name of ours that the model resolves
  to a regular definition of a foreign component is refused. The
  statements read the resolved source, `srcAt`, in which such a common
  is a retained declaration, while the interface the driver passes is
  `Open.ifaceOf` of the units under the common rule
  (`CUnit.ifaceOfTagged`). With no override the two sources agree:
  the refused names are the compiled units' common requests, which
  correspond to the source's common definitions
  (`Links.Setting.contribs_perm`, `Links.Setting.unit_contribs`), and
  the model's resolution of a name is `expectedResolution` of those
  contributions with the foreign ones, by component (`LinkOk.res_eq`,
  `LinkWithFacts.linkWith_resolution`), so `CommonEvidence.notOverridden`
  leaves `overriddenCommons` empty; and `Open.ifaceOf` reads no unit's
  profile;
* **sorted input-section statements** (`commonOrderUnknown`): the input
  order is read from every `SORT`-free input-section statement that
  lists every relevant occurrence (a covering statement); each must
  list them once, and all must agree. A link whose covering statements
  are all sorted, by its script's `SORT…` or by `--sort-section`, which
  GNU ld 2.41 prints in the map as the effective `SORT_BY_…` selector
  (probe P21), is refused, on the driver's path and the standalone one
  alike; so is one whose covering statement has a row of a relevant
  input's `SHF_LINK_ORDER` section, which GNU ld orders by its linked
  section, not the input order (P22), lists a relevant input twice (an
  evidence object built with `-ffunction-sections`, its `.text` and
  `.text.f` under one statement), has a relevant row none of its
  patterns names (an orphan GNU ld appends after an output section's
  last statement, P24), or is not a plain `*(…)` selector;
* **split foreign pieces** (`declsFit`): an evidence piece is cut out of
  the opaque foreign piece that holds it, so a foreign declare-only
  object whose declared source extent (the size its declaration gives,
  `Open.Iface.objs`, not the image's recorded `st_size`) runs across an
  evidence piece's boundary spans two foreign pieces, which
  `Open.declsFit` refuses;
* **input forms** (`commonInputForm`): a non-local row of one of our
  names that is `STB_GNU_UNIQUE`, `STT_TLS` or `STT_GNU_IFUNC`, a common
  of type `STT_FUNC`, a weak common, absolute or at another reserved
  index, in a section that is not allocated or is `SHF_MERGE`,
  `SHF_STRINGS`, `SHF_COMPRESSED` or `SHF_GROUP`, or past its section's
  end;
* **visibility** (`visibility`): a default-visible common of ours whose
  image row is `GLOBAL HIDDEN`, as GNU ld 2.41 writes it beside a foreign
  hidden weak loser, a hidden strong override or a hidden undefined
  reference (COMMONS.md, section 6);
* **inputs the evidence cannot identify** (`commonInputUnknown`,
  `commonInputAmbiguous`): a `--just-symbols` input, an LTO input, an
  input that is not an x86-64 `ET_REL` object, an archive spelling that
  names no member, several, or both a member and a direct object, and two
  occurrences of one spelling (an object given twice) where ownership is
  read;
* **our unit's input** (`commonUnitInput`): an input carrying our unit's
  note whose note, allocated sections or symbol rows differ from the
  replayed object's, such as `ld -r -d` of the unit or a partial link of
  two units;
* **placement and allocation** (`commonInputSection`, `commonAllocation`,
  `commonDiscarded`, `commonDiscardedUnit`): a regular row of our name in
  two places of one input, or in a section the map resizes or lists twice;
  an allocation in a `LARGE_COMMON` row; a kept allocation with no final
  symbol (`--retain-symbols-file`, a stripped output); a common of ours,
  or a section holding a regular row of our name, that `--gc-sections`
  discards; and a unit discarded whole that has a common definition;
* **the winner** (`commonProviderUnsized`, `commonProviderKind`): a
  foreign regular winner whose input `st_size` is 0, and a function
  winning over our object common;
* **script assignments** (`commonAssigned`): an active assignment to our
  name, an active `PROVIDE` included (GNU ld marks an inactive one
  `[!provide]`, which is not an assignment);
* **the final row** (`commonRow`): a final row of one of our names whose
  address, size, binding or kind differs from the model's (the kind by
  #1102's rule: an `STT_COMMON` row is an object's);
* **dynamic binding** (`commonShared`, `commonDynamic`, `commonCopy`):
  above;
* **the check's inputs** (`commonNoMap`, `commonRegistered`): a
  standalone check without `--link-map`, and a check with a registered
  `--unit`.

**"Nothing to check."** A kept unit whose only definitions are common
symbols has no code or data in its pieces, but it is not "declarations
alone": its common definitions are checked through the evidence above
(`CUnit.hasCheckedBytes` counts a common definition), in the driver's
checked link and in `--check-image`, on its explicit and recorded paths.
So a link of such units is checked, not noted as unchecked, and
`-fvcc-require-image-check` does not refuse it.

### Call frame information (issue #247, ledger 63:a)

The verified backend writes CFI directives (`.cfi_startproc`,
`.cfi_def_cfa_offset`, `.cfi_offset`, `.cfi_restore`,
`.cfi_remember_state`, `.cfi_restore_state`, `.cfi_endproc`; absolute
forms only) into each function's `.text` items
(`Backend/X64/Emit.lean`, *Call frame information*, `funcItems`), and
GNU `as` builds the unit's `.eh_frame` from them: one FDE for each
function with CFI, referring to a CIE it may share with the others, with
relocations against `.text`. These unwind tables are
**emitted but not verified**:

- **What the proofs say.** Nothing about the rows. The object model
  passes over CFI directives (`itemsModel`, *Object.Models* above), so
  every statement about the compiled code is the same with or without
  them. `Emit.total` covers them only as far as the asm library's checker
  goes, and a little further (`CheckOk`'s `CfiOk` and `cfiNested`,
  `Proof/Emit/TotalOk.lean`): the operands are in range, every procedure
  is closed, no `.cfi_restore_state` lacks its `.cfi_remember_state`,
  and (stricter than the checker, which does not ask it) each
  procedure's remembered states are all restored before its
  `.cfi_endproc`. The CFA and register-recovery rules the rows state
  are unverified. That the rows describe the frames (the CFA is the
  frame base, at offset 8 at the entry and `size` after the prologue's
  last `sub rsp`; each saved register is at its save slot from its store
  until its reload in an epilogue; the body's rows hold again after each
  epilogue's `ret`) is not proved; tests/run.sh's `unwind` area checks it
  against gcc's backtrace on one program at each optimisation level, at
  call sites (the rows an unwinder reads in a caller's frame), one of
  them after an epilogue in address order: that each step of the walk
  reaches the caller's function (the FDE region each recovered return
  address lies in), so the CFA rules at those calls; it does not compare
  the exact return addresses, nor check the recovered values of the
  saved registers, nor the rows between a prologue's or an epilogue's
  instructions.
- **What trusts them.** Only unwinders, at run time, in a link that
  lets them find the FDEs (the linker's `.eh_frame_hdr` and its
  `PT_GNU_EH_FRAME`, which `ld` makes when asked with `--eh-frame-hdr`:
  GCC's driver, and so lean-cc's link through it, asks for every link
  but a plain `-static` one (including the freestanding links to which
  lean-cc adds `-static`); a direct `ld` call must ask itself for
  header-based discovery; without the
  header and without frame registration libgcc finds no FDE, though a
  debugger may still read `.eh_frame` from the file): `_Unwind_Backtrace`
  and other backtraces (a debugger's, a profiler's), C++ exceptions and
  `pthread_exit`'s forced unwind passing through compiled frames to the
  foreign frames below them, and `-fexceptions` code generally. None of
  these is a behaviour of the C or target model. A C++ exception thrown
  through compiled frames leaves them without their epilogues, a
  control transfer outside the modelled calls and returns (*Not
  modelled* above, as `longjmp`), so a program that does it is outside
  the theorem; the tables only make it go where gcc's would. The C and
  target execution rules do not consult the rows, but a program that
  unwinds can observe them (the `unwind` area's prints different output
  without them).
- **In the loaded image.** The contents of `.eh_frame` (and of the
  linker's `.eh_frame_hdr`) are not modelled. The linked-image check
  reads these sections as it reads any allocated section of foreign
  bytes: their address ranges are opaque foreign pieces
  (`ImageCheck.foreignPieces`), placed, mapped and laid out by the same
  rules (a read-only one counts in the `.rodata` hull), whoever
  contributed them, our own objects included (whose `.eh_frame` the
  assembler wrote with input relocations against `.text`, which the link
  applies, and may retain), in non-PIE, PIE and Lake links alike. Those
  relocations are 32-bit PC-relative (`R_X86_64_PC32`, whose value
  `S + A - P` must lie in `[-2^31, 2^31)`), so a link that places a
  function more than about 2 GiB from the `.eh_frame` field that refers
  to it (a custom linker script) fails in `ld` with a relocation
  overflow, as it does for gcc's objects. It does not
  interpret the FDEs, and no compiled code reads them; their consumers
  are unwinders (and tools that inspect the ELF).
- **Not every function gets CFI.** A function whose frame's CFA offset
  would be `2 ^ 31` or more (the asm library checker's `badCfiOffset`
  limit), or whose code might be `2 ^ 31` bytes or more (15 bytes per
  directive; a bound of this backend's own, so that the FDE's signed
  32-bit address range covers the function), gets none, so an unwinder
  is no longer guaranteed to pass its frame (libgcc's stops there, as the
  `unwind` area's control without CFI shows; a debugger may still
  analyse the prologue). This is an approved narrowing (decisions ledger 97); the `unwind` area covers a frame on each side of the
  frame bound, and `cfiFitsN`'s guards in `VerifiedCC/Proof/Emit/Tests.lean`
  both exact cutoffs.
- **Separate links.** An object lean-cc compiled from source before CFI
  was emitted, whose unit record has this lean-cc's format, records the
  hash of its assembly then. When a checked link or `--check-image`
  replays its unit with the inputs it records, and the replay's assembly
  hashes differently (the unit's assembly differs when it has a function
  that now gets CFI), record-based verification fails as stale: a checked link
  publishes no image, a standalone `--check-image` fails, and the
  message asks for the object to be rebuilt. For a unit with no such
  function (data only, or only functions past the limits) the CFI change
  itself leaves the printed assembly unchanged; replay's other
  requirements still apply (a unit whose output depends on something
  the record does not hold, such as `__TIMESTAMP__`, or `__TIME__` in a
  unit whose record does not keep the date and time of translation, can
  be stale anyway). An object
  whose record has an older format never reaches that comparison: it
  is refused by its format, CFI or not. A frozen unit's object
  (`--compile-frozen`) is not replayed from source
  (`UnitRecord.frozenRefusal`): the checked link replays it from the
  AST record given with `-fvcc-frozen-record=` (`--check-image`, with
  `--ast-record=`). An AST record is refused unless it names this
  lean-cc's version (`AstRecord.checkParsed`); one that passes is
  replayed, and the replay must print the assembly whose SHA-256 the
  record names (`object.asmSha256`, `AstRecord.checkFrozen`); the object
  is then accepted only if the replay gives exactly the note it carries
  (its tag, assembly hash, PIE level, namespace, logical root and path;
  `Driver/Main.lean`; docs/DRIVER.md, *Frozen units*). A frozen object
  and its AST record from before CFI that still get that far fail at the
  record's own assembly digest when the unit has a function within the
  limits: its replay now prints CFI, and the check fails with the
  record's message that its unit compiles to other assembly than the
  record names. A new record given with the old object passes its own
  assembly-digest check, and when its replay's assembly hashes
  differently from the old note's it binds no note, so the link is
  refused all the same. Either way the unit must be compiled frozen
  again, its object and its AST record together. A unit with no such
  function prints the same assembly and gives the same note.
- **Always on**, for every function within the bounds above. The driver
  accepts `-funwind-tables`, `-fasynchronous-unwind-tables` and
  `-fexceptions` (carried out), and `-fno-unwind-tables` with
  `-fno-asynchronous-unwind-tables`, under which the tables are emitted
  all the same (docs/DRIVER.md).

### The image guarantee of a function specification (#240)

`VerifiedCCSpec/ImageGuarantee.lean` states what a proof `C.CImplements`
(or `C.CImplementsFrom`) of a C function, about the units in the C
semantics, gives for the linked, loaded image: `ImageGuarantee`, under the
premises of `ToImageStatement` (or `ToImageFromStatement`). The
statement is trusted, as `Correctness.lean`'s are; it leaves
`Correctness.lean` unchanged. Of its premises, the link premises are the
safe-program corollary's (above), and the intake (`Intake` of each
unit, as Theorem 2' asks) is the compiler's: for the shipped compiler a
successful compile gives it (`intake_of_compileObj`, `Main/Total.lean`).
The following are the consumer's obligations, which nothing in the
compiler or its checks establishes:

- **The proofs and the environment's admission.** The specifications'
  proofs, that static initialisers are defined under the image's
  placement, and that the environment calls in only as the
  specifications allow: at every call in its contract permits in some
  outcome of its operations (whether or not its arguments then decode),
  the precondition of each specified symbol the call names, which reads
  the waiting configuration's views from before those operations, and
  its scalar admission condition hold, and every permitted call in from
  the top level names a symbol with a specification (`Admits`). A callback to a function with
  no specification is allowed. The invariant-relative form also asks
  that the invariant holds of the startup memory and that the
  environment keeps it (`EnvKeeps`: on its labelled steps from a waiting
  configuration to a waiting configuration, and in every outcome of the
  operations of a call in permitted in at least one outcome), and it requires every entry to be specified: every call
  in the contract permits, a callback included, names a symbol with a
  specification (`EntriesSpecified`). A proof keeps the invariant at
  every yield inside its invocation, nested callbacks' yields included,
  and at its own matching return, but not at the return of a callback
  into an unproved function, which could break it.
- **The environment never takes the placement fallback** (`NoEnvPlaceUB`).
  When a response of an admissible shape (the response checks
  `C.EnvRespOK` asks, a call in's target, coverage, shapes and argument
  decoding among them) that the environment's contract permits, both
  judged in the memory before the operations, since there is no memory
  after them, has operations with no outcome in
  memory (no `C.Mem.EnvOps` outcome, but a placement failure,
  `C.Mem.EnvPlaceFail`: the exposure a read asks for, or the sharing
  closure after it, has no consistent placement; a read that only asks
  for a byte disagreeing with memory is no placement failure), the C
  semantics makes that
  step undefined behaviour (`C.Step.envPlaceUB`; restriction 1 (b),
  docs/C-SEMANTICS.md). A function specification excuses it, as
  the environment's fault, but the safe-program corollary does not. So
  the consumer must show that no execution of the source, from a start
  that matches the image, reaches such a response. In plain words: the
  environment only does things that fit in memory alongside the
  program's own objects.

One limit of coverage, not a premise: **nothing is claimed about the
environment's activity after its last return** (restriction 10,
docs/C-SEMANTICS.md; *What the traces cover*, `Correctness.lean`). With no call pending, a trace event
  records the environment's successful memory operations only when it
next calls in, exits or aborts. What the environment successfully
reads or writes with no call pending, after the units last return to
it, with no later call in, `exit` or `abort`, appears in no trace (an
attempt the semantics classifies as a violation is recorded on the
violation's trace), and the guarantee says nothing about it; it still
covers the earlier returns and their snapshots. In plain words: a
consumer that relies on what foreign code does with shared memory after
the final return must establish it separately, outside this guarantee.

The guarantee itself (`ImageGuarantee`, its module documentation) says
nothing once the environment has broken its contract (case (A)),
including where a response is permitted in one outcome of its
operations and forbidden in another. A machine call in whose source
entry names no symbol with a specification gets no `C.CallInTotal` of
its own, though the whole-run permission still covers it, and so does
the total correctness of an enclosing specified call. In case (B), a
call in from the top level always names one (premise (c)), but a
callback entry, made while a call is pending, gets `C.CallInTotal` only
for the symbols `C.SymAddr` names there.

## 5. The finite stack (PLAN.md, *Finite stack*)

- **Exhaustion is a behaviour only when witnessed.** The only permitted
  fault is a read or write refused by the mapping (`Image.perms`) whose
  first unmapped byte is in the guard (`GuardFault`), made by a stack
  access (`StackFaultAt`); a refused write qualifies only when no byte of
  its span is read-only (`Image.SpanWritable`), so a write that straddles
  mapped read-only bytes and the guard is not one and reaches `failHw`.
  The rule is in
  `docs/TARGET-SEMANTICS.md`, and its checks are in
  `Spike/CodegenProof/Guard.lean` and `Spike/TargetTests.lean`. In the
  open semantics, a `ud2` in our code is a fault at the lifting layer
  (`OutA` gives `.fault .invalidOpcode`) and a trap at the behaviour
  layer: `Open.Step.trap` takes that outcome to the `.trap` state, the
  trap of `__builtin_trap()` (`Sem.Beh.trap`), not to `failHw`
  (`ud2_traps`, `ud2_not_failHw` in `Target/OpenTests.lean`). The
  spike's `X64.Step`, which `spike_no_stuck` below is about, has no
  trap branch: there the same invalid-opcode fault reaches `failHw` like
  any other. Any other fault reaches the failed state `failHw`, an unimplemented
  outcome `unsupported` (both stuck, with the reason recorded; a refused
  fetch is not such a fault, since `hwFault` requires `Fetch`, under which
  execute permission grants every fetch at `pc`); a
  directive at `pc` outside the code, an instruction
  there without a size, or no sized instruction there (`Fetch`), and an
  unmapped return slot, or one outside the stack, at an external call,
  leave the machine stuck where it is. Every stuck execution counts against the compiler:
  `Beh.Improves` alone accepts a stuck target run when the source run is
  equally stuck or reaches UB or `envBad` after a prefix of its trace, so
  the guarantee is `spike_no_stuck` (above): under the hypotheses of
  `spike_correct`, a machine behaviour `.stuck tr` is possible only when
  the source reaches UB or an environment contract violation after a
  prefix of `tr`.
- **Only after a matching prefix.** `Beh.Improves` allows a target
  fault only after a trace the source can also produce
  (`Behaviour.lean:121`). `spill_exhaustion_end_to_end`
  (`Spike/CodegenProof/Exhaustion.lean`) checks one such run from a
  loaded state: the environment calls a compiled function with too little
  stack for its frame, its probe faults, the behaviour is
  `fault [callIn main [5] []]`, and the source has an execution with that
  trace.
- **`-fstack-clash-protection`: the stack frontier (milestone 11, S1b2;
  `compile_stackFrontier` ends the temporary exception of decision 62:b
  of 2026-12-17; emission, unchanged, probes every frame it emits).**
  The driver accepts the flag, which `leanc` passes (`v4.37.0` and
  `v4.38.0-rc1`, x86-64 Linux), and records it
  (`Driver.Codegen.stackClashProtection`, docs/DRIVER.md); it changes no
  code, as every compiled frame is probed whatever its setting: a
  prologue grows its frame in steps of at most `guardSize` (4096 bytes,
  `Backend/X64/Frame.lean`), each `sub rsp, k` followed at once by its
  probe `cmp byte [rsp], 0`. The guarantee is a theorem about the
  compiler: `Main.StackFrontierStatement` (`VerifiedCCSpec/Hardening.lean`),
  proved as `compile_stackFrontier` (`Main/Hardening.lean`;
  `scripts/main-proved.txt`). For every object `compileObj` produces,
  every code section of it placed and runnable in an open image
  (`Open.CodeAt`, `VerifiedCCSpec/Target/X64/StackFrontier.lean`: the
  section's directives are the executable's at consecutive indices, the
  executable ends at or below `2 ^ 47` (as `X64.Loaded.extent` asks), and
  each instruction of the section has a positive size, may be fetched at
  its address (`Fetch`), is in our code (`Open.OurCode`) and is not the
  return address of `ctl`'s head when that is a pending call in's frame,
  `Open.InnerRet`), whose guard is at least
  `Open.guardMin` (4096) bytes wide (`Open.Boundary.guard`), and every
  running state at an instruction of the section with the memory
  canonical (`X64.Canonical`: the code and `top` at most `2 ^ 47`,
  nothing mapped at or above it), the guard unmapped in that state's own
  memory (the guard's width alone is not enough, and `X64.Loaded.guard`
  is of the initial state) and `%rsp` in `[stackLo, top]`, the frontier
  holds there (`Open.StackFrontier`): every step to a running state
  leaves `%rsp` at or above `stackLo`, or in the guard at an address of
  our code (the probe that follows the step) from which a step exists
  and every step is the permitted guard fault (`Open.Step.guard`). A
  step that faults is terminal and no `%rsp` is claimed for it; from
  `%rsp = top` an `add` of a nonnegative immediate cannot wrap
  (`top ≤ 2 ^ 47`). The domain is the static frames of today's slice:
  emission has no dynamic allocation, so every frame `compileObj` emits
  has the size `Frame.ofFunc` fixes when the function is compiled; the
  dynamic allocations (variable-length arrays, `alloca`) are milestone
  11's S2, with milestone 9's slice for them. Until S2b a unit with a
  dynamic allocation compiled under the flag is refused by a trusted
  driver gate (`CUnit.dynAllocGate`, of `VerifiedCC.C.hasDynAlloc` in
  `VerifiedCCSpec/C/Vla.lean`: a `Stmt.vlaAlloc` or a recognised
  `__builtin_alloca` call anywhere in the unit), not by `compileObj`, so
  the totality statements and `Correctness.lean` are unchanged. The
  setting is recorded in both unit notes (`UnitRecord.Record.stackClash`,
  `vcc-unit-10`; `FrozenNote.stackClash`, `vcc-unit-frozen-3`) and the AST
  record (`config.codegen.stackClashProtection`), and every path that
  compiles or replays a unit re-runs the gate from the setting it
  compiles or replays under (the compile, the frozen compile, a note's
  replay by the checked link and `--check-image`, explicit `--c-unit`s,
  an AST record's check; docs/DRIVER.md, *The rule*); a note of an
  earlier format, with no field for it, is refused by every path that
  decodes the note for replay (not by an explicit `--c-unit` check,
  which compiles under the flags given and reads no note, nor by an
  unchecked hosted link, which gives no guarantee). The gate is vacuous
  for every compiled body until milestone 9's admission PR (7b): the
  driver profile, the intake (`slice.vla`) and the frontend
  (`unsupported.builtin`) keep every dynamic allocation out of them (a
  frozen unit, or a supplied AST record of either producer, can still
  carry one in an inline definition of `sharedFunctions`, which neither
  the frozen intake nor the record's replay checks, #880, and which
  neither the semantics nor the lowering reads; the gate refuses it under
  the flag); 7b keeps it and adds the no-dynamic-allocation premise
  (`¬ hasDynAlloc`) to `compileObj_stackProbed` and
  `Main.StackFrontierStatement`, and a no-dynamic-frame premise on the
  `Mx.Unit`, connected through lowering, to `emit_stackProbed` and S1b2's
  `emit` corollary. The gate and the
  records are trusted (unproved driver code, regression-tested in
  `tests/lean/DriverTests.lean`, `FrozenTests.lean` and
  `tests/driver/flags.sh`, `frozen-ast.sh`); `hasDynAlloc` is
  trusted specification, mutation-checked (`vla-dynalloc-vla`,
  `VerifiedCC/C/SemTestsVla.lean`). The guarantee proved is
  this state-local frontier: `Open.CodeAt` and the unmapped guard are
  premises of the statement, not derived from linking (`LinkedFrom`,
  `LinkLoaded`), and whether the states of an execution meet its
  premises (`%rsp` in the stack, the guard still unmapped) is not part
  of it. The whole-execution form, in which every reachable state of a
  linked and loaded program keeps the frontier, is milestone 11's S2b,
  with its reachability work. It makes no claim about an access below
  the guard that does not move `%rsp` (under the main theorems'
  premises the accesses of a related, defined source execution are
  valid: an evaluated indirection through an invalid pointer is
  undefined, C17 6.5.3.2p4, and `&*p` evaluates none, 6.5.3.2p3; a
  prefix ending in undefined behaviour certifies no access). The proof is S1a's syntactic criterion
  (`StackProbed`, `compileObj_stackProbed`, `Proof/Emit/StackClash.lean`),
  S1b1's classifier against Kraken (`step_keeps` and how the criterion's
  forms move `%rsp`, `Proof/Emit/RegWrites.lean`) and
  `frontier_of_probed` (`Proof/Emit/StackFrontier.lean`). Besides, on a
  covered entry to a compiled prologue whose frame does not fit, the
  probes fault in the guard (`grow_fault`, `Proof/Emit/SimCallIn.lean`,
  under the memory in the modelled shape, `MemShape`), so exhaustion
  stays a witnessed fault under the main theorems. Foreign code's
  frames, and Linux growing the main thread's stack past the modelled
  mapping, are limits of the premises, not of the flag, which governs
  only the compiled code's allocations.
- **Stack-bound certificate.** None yet. The spike's theorem permits
  exhaustion at any depth.
- **Address-space exhaustion, heap failure, alignment.** In the spike,
  the address space is bounded by `Loaded.top` and `Loaded.last`. There
  is no heap allocation, so no heap failure. Stack alignment at entry is
  the environment's (`callIn`) and the loader's (`InitRel.stackAligned`).
  The unit's own alignment at calls out is checked.

## 6. Not yet in the trusted base

These come with later milestones (PLAN.md, *The correctness theorems*).
None of them is used by `spike_correct`:

- the frontend's elaboration and the external preprocessor;
  of a static initialiser, the flattened items (`GlobalInit.flat`)
  supply the startup bytes (the lowering, emission and the C semantics'
  startup memory read them); its typed form (`GlobalInit.typed`) is
  read by the slice check and by the frontend's checker, whose `WellTyped`
  requires the two to agree (`InitAgrees`, checked); for the semantics'
  startup check see `C.InitExprsOK` (in `C.StartupOK`);
  that they are faithful to the source is the elaboration's
  obligation;
- the asm library's printer;
- the linker, the C library and the startup objects (including the
  driver's startup code for freestanding links, `Driver.startupAsm`);
- the driver;
- the native compiler and runtime, with the inventory of native
  primitives;
- the remaining linker and loader facts: TLS (but another object's
  `PT_TLS`, *Foreign thread-local storage* above), position-independent code,
  and lazy binding (the library statement, PIC PR 5, with its caller's
  announcements of its own stack's objects since #645's PR C2b, and the
  checked `-shared` delivery, PIC PR 6b, are in use: their trusted facts
  are under *Shared objects* above) (milestone 3 models static non-PIC
  linking with relocations, `.rodata` permissions and preemption,
  `Target/X64/Link.lean`, and lane D eagerly bound non-PIE dynamic linking,
  *The dynamic loader* above);
- external-function contracts beyond the spike's;
- inline-assembly contracts.
