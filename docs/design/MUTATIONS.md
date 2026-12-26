# Mutation checks of the trusted code

PLAN.md (*Testing*, item 10) asks for mutation testing of the semantics and the
target lifting: deliberate bugs, injected one at a time, that the
regression tests must catch. `scripts/mutation-check.sh` does this.

## Scope

The mutations change trusted code only (`trusted` in
`scripts/mutation_check.py`): the specification (`VerifiedCCSpec/`: the C
semantics, the intake's checks, the x86-64 model, linking and the open
loader assumption), the pinned frontend it includes (`LeanCFrontend`), the driver (`Driver/`), and the
linked-image check (`VerifiedCC/Target/ImageCheck.lean`, `ImageUnits.lean`,
`LinkCheck.lean`, `Elf.lean`, `Disasm.lean`; docs/TRUST.md, *Trusted tooling outside the
specification*). For that code the regression tests are the only check
that the models say what C17 and x86-64 say: no proof can tell a wrong
definition from a right one, so a test that no bug fails would leave a
wrong model unnoticed. The compiler (the IRs, the lowering, the backend,
the bridge) is covered by the proofs against those models, and by its
regression tests, which stay as ordinary tests. The driver (`Driver/`)
is in the scope (issue #1171): its trusted parts (docs/TRUST.md: its
source refusals, its IO, the unit records, the staging and publication
of outputs, and the adapters that choose the image check's input,
`CUnit.unitOfObj` and `CheckImage.postLink`) are mostly not proved, so,
as for the models, a regression test that no bug fails would leave a
wrong refusal unnoticed. The mutations registered so far are of its
source scans, in *The driver's refusals*; the rest of the driver keeps
its existing checks (its proofs, such as `CLinkCheck`'s soundness and
`CUnit`'s equations, and its regression tests:
tests/lean/DriverTests.lean, `tests/link-image.sh`, `tests/run.sh`).
The mutations of everything outside the scope were removed (1090
mutations before, 712 after), the driver's among them, before the
driver was added to it.
`scripts/mutation_trim.py` removes any mutation of another file, with its
rows and sections here, and `tests/mutation_check_test.py` fails if one is
listed.

## How it runs

For each mutation the script copies the repository (tracked files,
untracked files that are not ignored, and `.lake`) to a scratch directory
(each file reflinked where the filesystem has reflinks, as XFS and Btrfs
do: instant, and no space taken until the mutant's build writes it; a
reflink needs the scratch directory on the same filesystem as the
checkout, so set `TMPDIR` to a directory there, e.g.
`TMPDIR=/var/tmp` for a checkout under `/var/tmp`, when `/tmp` is a
tmpfs; elsewhere each file is copied),
replaces a short distinctive piece of text in one definition, runs
`lake build` of the module holding the named regression test, and reports:

* `KILLED`: the build fails with an error inside the named test (the only
  passing result);
* `ELSEWHERE`: the build fails, but not in the named test (something
  upstream, typically a proof, rejects the mutant first, so the test is
  never reached);
* `SURVIVED`: the build succeeds;
* `NOPATCH`: the text to replace does not occur exactly once (the
  definition changed; update the mutation; a mutation's file holding a
  CR is refused too, since hunks are written with LF and `apply` keeps
  every byte outside them; normally refused as a setup
  error, `hunk_errors`: before the baseline build for the repository's
  files, after it for a package's, which the build checks out at the
  manifest's pin; and caught on the merge path by
  `tests/mutation_check_test.py`, which checks every mutation's hunks,
  the repository's against the checkout and a package's against its
  Git blob at the manifest's pin, so without a build and without
  fetching (`GIT_NO_LAZY_FETCH`, Git 2.45 or later; with Git 2.25 to
  2.44 no package file is read, but each package's metadata is still
  checked without reading an object: its `.git`, its object format, the
  pin as a full object ID of that format, and a fatal error in looking
  up the refs that could collide with it, such as a malformed
  `packed-refs` (a warning is no failure); Git 2.24 or older cannot run the check, and every package
  fails); a package with no checkout, as in a fresh
  clone, is skipped and named on the PASS line (merge CI builds first,
  so it has one); any other failure to read the pinned file (a missing
  object, a checkout that is no Git repository) fails, with Git's
  message, and so does a package the manifest does not pin, a target
  that is no regular file or no UTF-8 text, and a symbolic link in a
  package's pinned tree (the repository's links are followed, as the
  scratch copy follows them); the post-build
  check reads the package's working tree, which Lake leaves as it is
  when it is at the pin with local edits, so the two can disagree on a
  locally edited package);
* `ENVCHANGED`: the build fails inside the named test, but a module
  between the mutated one and the test adds something different to the
  parser or elaborator than in the baseline (an entry or constant added
  or removed, an import's flags changed), or its code reaches something
  different, or code it already reached has changed (its hash;
  `env_recheck`, below);
* `ENVFAIL`: that check could not be run on the mutant's build;
* `COPYFAIL`: the mutant's scratch copy could not be made of private
  files (see below).

The copies share no file with the working tree or with each other: the
baseline copy and every mutant's copy of it are made with every symlink
copied through, as the real files and directories it points to. A
symlinked `.lake` or `.lake/build` (e.g. pointing at a shared build
cache) therefore becomes a private writable build directory, and a
mutant's `lake build` cannot write its outputs into the shared target,
the baseline or another mutant (twenty-first review). A dangling or
cyclic symlink is refused with a clear error (exit 2 for the baseline),
and each copy is checked to contain no symlink. Every `lake` command
of the run (the baseline's build and each mutant's) runs with
`LAKE_ARTIFACT_CACHE=false` (`run_env`), so its outputs stay in the
scratch copy and are removed with it, instead of filling the shared
artifact cache (`~/.cache/lake`) with outputs no other build reuses.

"Inside the named test" means inside its range as Lean records it
(#417): building a module writes its `.ilean` under
`.lake/build/lib/lean/`, whose `decls` map gives the range of each
declaration Lean records (from its doc comment, attributes and
modifiers to the end of its last token, a `deriving` clause,
`termination_by` and structure fields included; most declarations,
not all: a literal-only `def` may have none) in 0-based lines and
UTF-16 columns, and its name's position. The baseline build rebuilds
the named tests' modules (their ilean and trace are removed from the
private copy first, `drop_test_metadata`), so their ileans are the
current text's, and after it the script reads each named test's range
from its module's ilean (`decl_range`), and a mutant is a candidate
kill if Lake reports an error in the test's file that starts inside that range, compared by line and
code-point column, as Lean's messages count them; the range is
half-open, so an error at its end (a command written right after the
test's last token) is not the test's. A candidate kill is `KILLED` if
the environment recheck (below) finds the baseline's records,
`ENVCHANGED` if it finds others, and `ENVFAIL` if it cannot be made. Only an error in the test's own
file counts: a failed build with no error inside the named test is
`ELSEWHERE`, wherever its errors are, as before. The baseline's
ranges are used for every mutant's build, whose test module may not
elaborate far enough to write an ilean of its own. They hold for a
mutant that passes the checks below, within those checks' scope (the
mutated module and the repository's modules between it and the test; a
pinned package's modules between them are not compared, so a package
parser changed by a mutant of an earlier package module is not seen)
and up to the limits recorded after them (code of the mutated module
run at elaboration time, #507; a change in which scoped syntax is
active, #497): a mutation whose
named test is in the file it changes is a setup error before the build (name a test in another
file). Any edit there, even a line-preserving one on earlier lines (an
unclosed string, say) or one after the test (an indented tactic), could
move the test's extent away from the baseline's range, and Lean writes
no ilean for the mutant's file, which fails, to read the mutant's own.
For the same reason, code that runs while the test is parsed and
elaborated may not depend on the mutated module. A test's module is
parsed with the syntax its imports declare and elaborated with their
macros and elaborators. Their compiled code runs during the test's
build, so a mutant that changes what it does could move the test's
extent away from the baseline's range. For example, a tactic's keyword
respelt can end the test early, and an error in what was its last
tactic then lies inside the baseline's range though it is now a command
of its own.

`scripts/mutation_env.lean`, run with `lake env lean --run` (`env_report`),
imports the built modules without running their initializers or
attribute handlers, once per named test's module (`env_reports`; each
mutation is checked against its own test's report: two tests that do
not import each other may declare the same name, which one environment
importing both refuses, and a module's record can differ between two
tests' reports: for a constant two modules declare alike, the import
order decides which declaration is kept and which module it is
attributed to). It imports a test's whole
closure, as Lean does for a file that is not a `module` file, and so
refuses a test module that is one (a setup error; none of the
repository's is): Lean elaborates such a file over only what its
imports export, which could hide a module the full import would load.
For every module in the closure it reads:

- its direct imports, with their flags (public or private, `all`,
  `meta`), which decide what syntax an importer that is a `module` file
  receives (a plain file, as every named test is, sees the whole
  closure whatever they say; they are compared all the same);
- what it adds to the parser extension (tokens, kinds, categories with
  their leading-identifier behaviour, parsers with their first tokens),
  to the macro and elaborator attributes (`macro`, `term_elab`,
  `command_elab`, `tactic`, `doElem_elab`, `doElem_control_info`,
  `quot_precheck`, `inductive_elab`, `try_tactic`, `grind_tactic` and the
  `sym` simproc, dsimproc and discharger elaborators), and to the
  `initialize` registrations;
- its constants whose type is one of those handlers' (a `local`
  handler's registration leaves no exported entry, though the syntax
  kind a `local syntax` declares is still recorded as one), and which of them are compiled parser code
  (type `Parser` or `TrailingParser`, not a `ParserDescr`);
- for each of those constants, each handler an entry names, and each
  initializer (the roots), the modules its code can reach, and a hash of
  every reached constant's name, type and value. Reach follows the
  value's constants transitively, plus a `partial` definition's
  `_unsafe_rec` and an `implemented_by` target, and stops at `Init`,
  `Std`, `Lean` and `Lake`;
- its entries that add or expand a command (`commands`, below).

A mutation of module M is refused (`env_errors`, a setup error after the
baseline build) if a root reaches M from M itself or from a module of
the repository in the test's import closure that imports M. A mutation
whose module the test does not import is refused too. So is any mutation
whose named test's own module declares syntax (an entry or a syntax
constant): that module fails in a `KILLED` mutant, so its parse cannot be
checked there. So is any mutation whose test's closure holds compiled
parser code outside Lean's own modules: it runs while the test is
parsed and can read the environment by a name it holds as data
(`ctx.env.contains `M.x`), which reach does not follow; `syntax` and
`macro` declare a `ParserDescr`, which Lean's own code interprets. No
module in a registered named test's closure holds such code (a package's
other modules may: Kraken.Parser's `asmIdentToken` is one). So is any
mutation whose test's closure adds or expands a command outside Lean's
own modules (`command_syntax`): a parser of the `command` category, a
command elaborator, or a macro whose syntax kind is a command's, or one
no parser is registered for at all, Lean's built-in parsers and the
atomic kinds of literals and identifiers (`num`, `str` and the like)
included, unless a parser constant of that name exists (a helper's
`local syntax`, whose registration stayed in its module, so no parser
makes such a node where the test is parsed) (a `macro_rules` for `#check` is one; one for the term
`show ... from`, or for a numeral, is not). The report classifies them (`commands`). A declaration such a command emits shares
the invocation's range with every other command it emits, a `#guard` or
an `example`, and a macro can start with `theorem ` itself, which the
declaration-head check below cannot tell from a theorem. No module in a
registered named test's closure adds or expands a command (a package's
other modules may: Kraken.SyntaxAffixed and LeanCFrontendEmbed.Freeze
do). The compiled-parser check
is by type, of a module's constants: a parser an initializer builds
inline and registers itself (`Lean.Parser.registerAlias`, then named
from a `syntax` declaration) has no such constant and is not seen; no
module of the repository or its packages does this. The repository's test-only macros therefore live in
helper modules the tests import (`VerifiedCC/C/SemTestsVolatileTactics.lean`
and seven others). A root that only quotes syntax
(`macro "vdecide" : tactic => ...`) reaches its own module, so a
mutation of that module is refused, and a mutation of another module is
not.

A `KILLED` mutant counts only if the same report on the mutant's build
(`env_recheck`, importing the test's imports in its header's order: the
test failed, so it has no `.olean`) gives the modules between M and the
test the baseline's records: imports and their flags, entries,
constants, commands, roots, reach and hashes. Any difference counts, an addition,
a removal or a changed flag alike, but the order of the constant lists
(syntax constants, parsers, roots), which is the `.olean` constant
table's hash order and which an unrelated declaration can change.
The hashes catch a root whose value changes with no reference to M (a
parser chosen by a tactic reading M's definition). They detect changes,
with a hash's collision limit: Lean's `Expr` hashes are mixed, so
two values with equal hashes (the repository's statement-deps collision
fixture, 116525 and 190205, is one pair) are not told apart. Otherwise the mutant
is `ENVCHANGED`, or `ENVFAIL` if the report cannot be made.

On the merge path, `tests/mutation_check_test.py` asserts that every
registered mutation passes `env_errors`. It needs the build, and it
restores the test modules' `.olean` files into `.lake/build`
(`LAKE_RESTORE_ARTIFACTS`). It refuses none of the 2997 registered at this revision; 46
constants of the repository are roots, all the parser descriptors and
macro handlers that its quoting macros generate.

The static reach cannot see code that evaluates a mutated definition by
name or by reduction at elaboration time and adds declarations. So, as a
checked restriction, `eval_errors` (on the merge path) refuses every line
of a root-package `.lean` file that holds one of the raw substrings
`run_cmd`, `run_elab`, `run_meta` or `#eval`, comments and strings
included, except the lines `EVAL_EXEMPT` lists, each with its reason.
An entry names its file and the line's exact text, not its number, and
must match exactly one line of that file holding one of those
substrings: one that matches none, or two or more (none of which is
then exempt), is an error.
Today it lists five `#eval`s and one `run_meta` (#351's table check),
all of which only check and throw. A new one fails the merge path until
it is listed or moved. `run_tac`, which also
evaluates a term while its proof elaborates, is outside this invariant:
it is used throughout the tests, and the guard above already covers
syntax registered in the test's own module, which is how a tactic block
could change the test's parse. Other elaboration-time changes to the
environment or the parser state are a recorded limit, issue #507: code
of the mutated module run while the test file is elaborated, by a
tactic block (one that evaluates a mutated definition and then opens a
namespace with scoped syntax, say; a command elaborator would do the
same, but a test whose closure holds one is refused, above) or a hook
like these, can change how a later command parses without
any change the recheck sees. The way out is a check of the mutant's own
command boundaries (#497). So, too, is a change in which scoped syntax
or notation is active, through what an `open`, `open scoped`, `hiding`
or `export` resolves to (a namespace a mutation adds, a homonym, a
renamed declaration an `open ... hiding` names), even one caused by
declarations alone. The report records no namespaces: a namespace a
declaration's auxiliaries create (`foo.match_1` makes `foo` one) comes
and goes with a body change, so a record of them would turn real kills
into `ENVCHANGED`, while no record catches every resolution. The only
exposure today is Kraken.X64.Sha256's scoped notation (`Σ₀`,
`Σ₁`), the one non-core scoped syntax in any named test's closure; no
`.lean` file of the repository uses `open scoped`, and no registered
mutation adds or removes a namespace.

A named test's file may not hold a dynamic quotation ``` `(p| ...) ```
(`quotation_errors`, a setup error before the build; comments and
strings count, and so do comments inside the quotation's head and an
escaped name, `«foo bar»`). Lean resolves `p` as a global name at the quotation,
through the file's own `namespace`, `open` and `export` commands, and
falls back to a parser alias, or to none, when a nearer declaration that
is no parser stops it. A mutation that changes no syntax can so change
where the quotation ends: a declaration added nearer it, made
unprotected, or with an alias's spelling, or one deleted that an `open
Outer (num gone)` or `export` names, which then fails and installs none
of its names. No record of the imported modules catches every such
resolution, and no named test's file holds one, so they are
refused. A category's quotation, ``` `(term| ...) ```, is refused too, though
Lean resolves a category by its exact name first.

Recorded restrictions (P3, over-refusal): a mutation whose module such
code does reach is refused even if the code would not change, a test
module may not declare its own syntax, and a comment or string holding
one of those words needs an exemption. The way out of all of these and
the same-file rule is to read the mutant's own ranges (#497).

The recorded ranges are exact for the forms Lean accepts (which names
a mutation may give, and which test modules the environment check
accepts, are restricted as described here and above): strings,
interpolations, escaped identifiers, comments, raw strings, syntax
quotations, a file's own syntax and two commands on one line (a
column-precise range separates them). Before #417 a line-based scan
guessed the spans and refused the forms it could not read (#409, #410,
#411); it is gone. A named test is matched by its name's last
components (a namespace or private prefix before them is allowed), as
Lean prints it, or, spelled `_root_.X`, as exactly X (a private prefix
aside), which picks `A.t` beside a `B.A.t` that `A.t` alone would also
match (a name spelled with `«` or `»` is refused; names that need `«»` are
not supported; components are compared whole, so `t` does not match
`«A.t»`; the source from the range's start to the name must be a
declaration's head: an optional doc comment, attributes `@[...]`,
modifiers (`private`, `noncomputable` and the like), then a declaration
keyword, `theorem`, `def`, `class inductive` and the like, with an
`instance`'s priority allowed, so not a macro's name or an earlier
command's text before the keyword): a declaration a command macro emits has the
whole invocation's range, which every other command it emits, a
`#guard` or an `example`, shares, so it is refused as a named test),
against every declaration the
module defines (the ilean's `references`, so a duplicate whose other
declaration has no recorded range is still found); a declaration whose
range lies strictly inside another's (a `where` or `let rec` helper)
is no candidate (one sharing its range with a generated declaration,
as `Lean.Level` does with `Lean.Level.data`, or `register_option` with
its initializer, is), nor is one defined in this module whose
`references` definition lies inside the declaration it names as its
parent: inside that parent's range when it has one, and always when it
has none (a constructor, a structure field; a `mutual` block's later
declarations name the first as their parent, outside its range, and
stay candidates). A malformed `references` entry (a tag other than 0 or
1, no `definition` member, a location that is not four naturals with
an optional parent, or does not fit the source, a key recorded twice;
for a definition in this module, a parent it does not define) is
refused, as is an ilean repeating a JSON member (which would hide the
others). The test's range may not cross another declaration's, and its
name's range must lie inside it (another declaration's need not: a
`macro_rules` command's auxiliaries have the whole command as theirs).
Every record must fit the source, and the source at the test's recorded
name position must spell the name, component by component (a `«»`
component whole, so `«N.t»` is not `N.t`; a spelling `_root_.X` must
be exactly the name, a private prefix aside; the name may span lines
inside a `«»` component), and the characters either side must end it
(an identifier character continues it, except that `«` after it or `»`
before it starts another token, as does anything but `.` beside a `«»`
edge), which also catches some ileans left from an older text.
The ilean format is pinned (`ILEAN_VERSION`, 6): an ilean of another
version stops the run, so a toolchain that changes the format fails
loudly instead of being misread. After a baseline build that passes, a
named test with no recorded range or more than one candidate, a test
file that cannot be read or is not UTF-8 (already refused before the
build, when the quotation check reads it, unless it has gone since), or
an ilean that is missing,
not JSON (`NaN` and `Infinity` included), of another module, without `decls`, `references` or a
`directImports` list of `[module, isPrivate, isAll, isMeta]` entries,
with a malformed record (eight natural numbers, each range non-empty)
or not matching the source is a setup error (exit 2), before any
mutant is built. A named-test file that Lean cannot parse (an
unterminated string, say) makes the baseline build itself fail
(`BASELINE FAIL`, exit 1) if setup reaches the build. Before the
build, setup errors (exit 2) are a mutation's file or test file that
is not a path in normal form (relative, with no empty, `.` or `..`
component, as `trusted` requires; the same-file rule compares them as
strings), a named-test file that is not an existing `.lean` file with
no other `.` in its path (so it is the source of the module built for
it: `Spike.SemTests.lean` would name `Spike/SemTests`'s module), or
whose module has another source (`X.lean` beside `tests/lean/X.lean`,
both module `X`), or that is in no library of `lakefile.toml` (a root
of the library whose source directory holds it must be a prefix of its
module, whose components must be plain ASCII identifiers, letters,
digits, `_` and `'`, not starting with a digit: `Smoke-Test.lean` would
need `«»`, and `Check!.lean`, which Lake would accept, is refused too; a
library that sets `globs` is refused, none of the repository's does;
only the source directories `.` and `tests/lean` are supported, and a
file under another library's source directory is refused), or whose
module's first component is also a package's (`lean --run` finds a
module's `.olean` by the search-path directory holding its first
component, so the report could look in the package's; the check
inspects each package's Lean output directory,
`.lake/packages/<p>/.lake/build/lib/lean`, for `<top>` or `<top>.olean`,
before the baseline build and again after it, when a package built
by it could have gained one; only the named test's own module is
checked: another module of its closure whose first component a
package's output also has can make the report miss its `.olean`, which
fails the report, a setup error or `ENVFAIL`, not a wrong verdict; or,
when the package's output already holds a module of that name and the
root package also has its source, the report can read the package's
`.olean` while the build uses the root's, an unsupported layout; no
registered test's closure has either), a mutated file whose module's
components are not all plain identifiers (`Pointer-Rules.lean`, or a
dotted basename: Lean escapes such a name, `«Pointer-Rules»`, which the
environment check would not match to the file), a mutation of
its named test's own file, and a stale
hunk in a repository file: one whose text occurs other than exactly
once, overlapping occurrences counted, or that replaces the empty text
(exit 2), and so does a named test's earlier ilean or trace that cannot
be removed from the private copy; a package's hunks are checked after
the baseline build, as under `NOPATCH`.

`tests/mutation_check_test.py`, run by `tests/run.sh`, tests the range
reader on synthetic ileans (private and namespaced names, a duplicate,
a nested helper, UTF-16 columns, Lean's lines and a lone CR's column,
each refused ilean and name), the same-file refusal, the classifier by
position (the range's ends, the same line before and after it,
another file, errors in both), the driver (its selection of the baseline range that matches each
mutant's test),
and, end to end, ranges Lean writes (`lean -R ... -i`, no build) for
fixtures holding the forms the scan misread (fields and `deriving`
clauses, indented `termination_by`, two commands on a line, a command
right after a range's end, a string closed before a command, a `'"'`
in an interpolation, `--` in an escaped identifier, a raw string, an
astral character, a command quotation holding a `deriving` command, a
declared token holding a quote, a raw string in an interpolation, and
#410's declaration heads: `public`, `meta`, `class inductive`, `class
abbrev`, `coinductive`, a doc comment on the line, `decreasing_by`),
with Lean's messages for a copy with errors placed after another
declaration's end on the same line; the environment check
(`env_errors`, `env_recheck` and `env_report` on synthetic reports, and,
end to end, `scripts/mutation_env.lean` on fixtures built with
`lean -o`: a mutation of a module that a tactic elaborator reads, r9's
case, is refused, as is one of a quoting macro's own module; a direct
`env_recheck` of a parser chosen by a tactic (setup refuses its test as
compiled parser code, so no mutant of it runs): rebuilt unchanged, no
difference; rebuilt for the mutant, `ENVCHANGED`; a test whose closure
adds or expands a command is refused, and one with a built-in term's
`macro_rules` is not) and `eval_errors`, `quotation_errors`; and the
private copies (a symlinked `.lake/build`, a dangling symlink). The
end-to-end checks need
`lean` on PATH, and it must be lean-toolchain's version (through elan;
no build): otherwise they FAIL, with a message saying so, rather than
being skipped.

The ranges can also be read outside a run, in the checkout itself:
`mc.test_ranges(".", mc.MUTATIONS)` from `scripts/` on the path (the
one-off sweep of #468, which gave every named test one range and no
setup error). Build the test modules first (`lake build` of them): the
checkout's ileans are whatever its last build left, and the sweep's
ranges are only as fresh as they are. The stale checks (a record that
does not fit, or a name position that does not spell the name) catch
some ileans older than their source, not all: an edit that keeps the
name's position and the file's extent (a test's body shortened, its
namespace renamed) passes them. A run itself needs no such step, since
it rebuilds the named tests' modules in its private copy.

Before the mutations, the unmutated copy must build every test module
(`BASELINE`). The working tree is never modified. `--full` also runs a
full `lake build` of each mutant and lists the other files with errors;
`--list` lists the mutations; `-j N` sets the number of mutants built in
parallel (default 4); `--keep` keeps the scratch directory and build logs;
`--shard I/N` keeps the mutations whose index in the list is I-1 modulo N
(so shards 1/N to N/N run the list once; with `--list`, lists them);
mutation identifiers as arguments select a subset (of the shard, if one
is given). SIGTERM, SIGHUP and SIGINT (`timeout`, a closed terminal,
Ctrl-C; not one the run was started to ignore; a second one is ignored) stop the run, once its
handlers are installed at start-up: the process
group of each running `lake` (started in a session of its own) is sent
SIGTERM, and what is left of it SIGKILL 10 s later; no further mutant
starts; the scratch directory is removed (unless `--keep`); the
script's exit status is 128 plus the signal's number (`timeout` itself
reports 124 unless given `--preserve-status`) (#779;
`tests/mutation_check_test.py` stops a run, and itself, to check it).
SIGKILL cannot be handled, and leaves the scratch directory.

It is not part of `tests/run.sh`. The whole list, about 3,000 mutations at
about 40 s per mutant per core for its build, takes about 8.3 hours of
four cores for the builds alone, and about 9.1 hours with each `KILLED`
mutant's `env_recheck` (about 4 s; nearly every mutant is `KILLED`), on
top of the harness's own baseline build, so
locally one runs the mutations of the definitions one changed (by
identifier) or a shard.

CI runs it weekly, off the critical path (no pull request or push runs
it): `.github/workflows/mutation-weekly.yml` (hosted `ubuntu-latest`, on
`schedule` and `workflow_dispatch` only, with read-only permissions) runs on
the runner itself, not in `ci.yml`'s container, so it keeps its own
cache of elan and `.lake` (key `lean-<os>-<toolchain>-...`, without
`ci.yml`'s image digest); a hosted CI run does not warm it. It runs
`lake build`, then
`scripts/mutation-check.sh -j 4 --shard I/8` in eight parallel jobs, each
with a 60-minute timeout. At about 40 s per mutant per core, a shard of
about 375 of the about 3,000 mutations takes about 62 minutes of mutant
builds on a hosted runner's four cores, about 68 with the rechecks, after
a `lake build` of about 15 minutes with a warm cache and the harness's
own baseline build: more than the timeout, so at that rate a shard does not
finish (the shard count was sized for about 710 mutations; #476).

## Where the tests live

The bridge proofs (`Spike/Bridge/*`) reject nearly every change to the
source definitions, so a test behind them (`Spike/Examples.lean` imports
`Bridge.Proof`) is never reached by a source mutant: in a first run every
source mutation named against `Examples.lean` was `ELSEWHERE`. The
Spike source mutations therefore name tests in `Spike/SemTests.lean`,
which imports only `VerifiedCCSpec.Spike.Lang`, and checks the
definitions directly, except `lang-no-retout-ub`, which names
`progress` in `Spike/Progress.lean`; these were the first examples, and later
mutations name tests the same way beside their definitions' own tests
(the C semantics' in `C/SemTests*.lean`, for example `se-void-value`
in `C/SemTestsCompLit.lean`). Likewise `Spike/TargetTests.lean`
imports only `VerifiedCCSpec.Target.X64.Machine`. The machine-level
guard checks of `CodegenProof/Guard.lean` sit behind the codegen proofs,
which survive the X64 mutations named against them.

A mutation must keep the mutated file itself compiling (its named test
is never in that file: the harness refuses that): `Spike/Mem.lean`
proves `reveal_of_consistent` from `Consistent` and `ValidAddr`, so a
change to one of their clauses that this proof does not survive (for
example making overlapping live blocks need not be disjoint) is rejected
by Mem.lean itself, and is replaced here by a change the proof survives
(`mem-lifetime`), or by the same change to both definitions (`mem-nowrap`,
`mem-nonzero`).

## Mutations and results

Run of 2026-12-12 (`scripts/mutation-check.sh -j 4`): 22/22 killed by
their named test, in 50 s. The last column comes from `--full` runs (210 s
for the first 19; the three review-7 mutations were run with `--full`
separately). The
last column is what else rejects the mutant in a full build: "none" means
only the named test (and the tests in the same file) catches it, so the
test is the only thing standing between that bug and the semantics.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-align` | Mem | `blockAlign` 8 → 1: blocks need no alignment | SemTests `one_byte_no_alias` | Bridge/Invariant, CodegenProof/Bnd |
| `mem-nowrap` | Mem | `Consistent`, `ValidAddr`: a block may run past `2 ^ 64` | SemTests `huge_unplaceable` | Bridge/Ops |
| `mem-nonzero` | Mem | `Consistent`, `ValidAddr`: a block may be at address 0 | SemTests `no_block_at_zero` | Bridge/Ops |
| `mem-lifetime` | Mem | `lifetimesOverlap`: a dead block overlaps nothing | SemTests `dead_block_constrains` | Bridge/Ops |
| `mem-constraints` | Mem | `Consistent`: recorded comparisons do not constrain it | SemTests `observed_eq_constrains` | Bridge/Ops |
| `mem-observe` | Mem | `observe` records nothing | SemTests `observed_eq_constrains` | Bridge/Proof |
| `lang-scope` | Lang | `Step.scope`: placement premise weakened to `… ∨ True` | SemTests `huge_scope_only_ub` | Bridge/Proof |
| `lang-readok` | Lang | `ReadOK`: read need not see the source's byte (`… ∨ True`) | SemTests `env_read_sees_byte` | Bridge/Access |
| `mem-commit` | Mem | `commit` records no pick (review 7) | SemTests `amb_copy_sub_only_ub` | none |
| `mem-bumpamb` | Mem | `bumpAmb`: casts get no fresh ambiguity identifier (review 7) | SemTests `amb_recast_sub` | none |
| `lang-ret-order` | Lang | `Step.retTop`: objects die before the value is converted (review 7) | SemTests `ret_local_top` | Bridge/Proof, ConstPropProof |
| `x64-stackop` | X64 | `StackOp`: an operation that accesses memory away from its operands (`movs`, `stos`; until review 18 also `btc [m], r`) is a stack access (until review 15: every operation other than the listed ones, killed by `add_not_stackInstr`) | TargetTests `nonOperand_not_stackInstr` | none |
| `x64-onstack` | X64 | `OnStack`: any base register | Guard `load_guard_stuck` | TargetTests |
| `x64-call-explicit` | X64 | `ImplicitStackFault`: any fault of `call` | Guard `callMem_load_stuck` | none |
| `x64-ret-implicit` | X64 | `ImplicitStackFault`: no `ret` case (review 6) | Guard `ret32_load_guard` | none |
| `x64-pop-addr` | X64 | `ImplicitStackFault`: any fault of `pop` | TargetTests `popMem_store_not_stack` | none |
| `x64-push-addr` | X64 | `ImplicitStackFault`: any fault of `push` | TargetTests `pushMem_load_not_stack` | none |
| `x64-first-unmapped` | X64 | `FirstUnmappedInGuard`: earlier bytes need not be mapped | Guard `load_below_guard_stuck` | TargetTests |
| `x64-guard-lo` | X64 | `FirstUnmappedInGuard`: no lower bound `guardLo` | TargetTests `unmapped_below_guard` | CodegenProof/Steps |
| `x64-fault-kind` | X64 | `GuardFault`: every fault kind | TargetTests `only_unmapped_faults` | none |
| `x64-exec-hi` | X64 | `Image.canExec` (`Image.perms` until review 14): exec upper bound (the code range's end, `codeHi` before multi-image code) dropped | TargetTests `exec_refuses_past_codeHi` | CodegenProof/Compile |
| `x64-exec-wrap` | X64 | `Image.canExec` (`Image.perms` until review 14): exec span may wrap (`lower ≤ upper` dropped) | TargetTests `exec_refuses_wrap` | CodegenProof/Compile |

Seventh review, target side (`scripts/mutation-check.sh -j 4 --full` on
these four: 4/4 killed, 86 s; the whole list without `--full`: 23/23
killed, 80 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-callmem-stack` | X64 | `StackOp`: no memory forms of `call` and `jmp` (since review 15 in `Operation.memOperands`: `call` with a memory target has `none`, `jmp` no operand) | Guard `callRsp_load_guard` | TargetTests |
| `x64-jmpmem-stack` | X64 | `StackOp`: no memory form of `jmp` (since review 15: `Operation.memOperands` gives `jmp` no operand) | TargetTests `jmpRsp_stackInstr` | none |
| `x64-extcall-slot` | X64 | `Step.extCall`: no mapped return slot needed (the premise saving the return address becomes `True`, so the address is also unconstrained; since review 12 the constructor keeps its arity) | TargetTests `extCall_needs_return_slot` | CodegenProof |
| `lift-one-choice` | Lift | `Out.undefined`: only the choice `from_hash 0` (with `Out.exists` and `Out.all_of` adjusted so `Lift.lean` builds) | TargetTests `undefined_all_choices` | CodegenProof/Wp, Target/Loaded |

Eighth review, source side (`scripts/mutation-check.sh -j 4 --full
mem-ptrwhole`: 1/1 killed, 53 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-ptrwhole` | Mem | `Decode`: the premise `wholePtr bs = none` of `ptrInts` weakened to `… ∨ True`, so a whole pointer may also be reloaded as a fresh integer-to-pointer cast (until review 12: `ptrWhole` removed, which changed the constructors) | SemTests `held_reload_sub_only_ub` | Bridge/Access |

Eighth review, target side (`scripts/mutation-check.sh -j 4 --full
x64-extret-reload x64-extcall-slot`: 2/2 killed, 33 s; the whole list
without `--full`: 27/27 killed, 75 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extret-reload` | X64 | `Step.extRet`: resume at the address the slot holds after the environment's accesses, not the one saved at the call (the semantics before review 8; since review 22, which dropped the slot premise, the mutant resumes at `(load64 m' sv.rsp).getD ra`) | TargetTests `extRet_resumes_saved` (until review 22 `extRet_slot_rewritten`) | CodegenProof |

Ninth review, source side (`scripts/mutation-check.sh -j 4 --full
lang-call-indet lang-ret-indet`: 2/2 killed, 37 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lang-call-indet` | Lang | `Step.call`: the premise `∀ v ∈ vs, ¬ v.Indet` weakened to `∀ v ∈ vs, True` (an uninitialised argument may be passed into the unit; until review 12 the premise was deleted, changing the arity) | SemTests `call_undef_arg_only_ub` | Bridge/Proof, Progress |
| `lang-ret-indet` | Lang | `Step.ret`: the premise `¬ v.Indet` weakened to `True` (an indeterminate result may be returned into the unit; until review 12 the premise was deleted, changing the arity) | SemTests `ret_mixed_only_ub` | Bridge/Proof, Progress |

Ninth review, target side (`scripts/mutation-check.sh --full
x64-extcall-above-top`: killed, 33 s; the whole list without `--full`:
29/29 killed, 76 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extcall-above-top` | X64 | `Step.extCall`: `rsp + 8 ≤ top` becomes `True` (arity kept since review 12), so a return slot above the stack over mapped data (a global) is accepted, and the free stack of the environment's return reaches above `top` (the semantics before review 9) | TargetTests `extCall_needs_stack_slot` | CodegenProof |

Tenth review, target side (`scripts/mutation-check.sh -j 4 --full
lift-read-unchecked lift-write-unchecked`: 2/2 killed, 10 s; the whole list
without `--full`: 33/33 killed, 81 s). The spike's
`Image.perms` grants every read and write, so before these tests nothing
checked that `Out` consults the read and write permissions; the tests use
permissions that refuse them. The "also rejected" files only fail to match
the changed arity of the mutated constructor in their proofs (as
`Lift.lean`'s own proofs would, adjusted by the mutation); no other proof
or test rejects the change of meaning. Since review 12 the premise is
replaced by `True` instead of removed, so the arity is kept, `Out.exists`
passes `trivial` and `Out.all_of` is unchanged; a `--full` run then finds
no other file that rejects these mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lift-read-unchecked` | Lift | `Out.readOk`: the `P.read span` premise becomes `True`, so a refused read may also continue (`Out.exists` passes `trivial`) | TargetTests `read_refused` | none (before review 12, when the premise was removed: CodegenProof/Wp, Target/Loaded, on arity only) |
| `lift-write-unchecked` | Lift | `Out.writeOk`: the `P.write span` premise becomes `True`, so a refused write may also continue (`Out.exists` passes `trivial`) | TargetTests `write_refused` | none (before review 12, when the premise was removed: CodegenProof/Wp, Target/Loaded, on arity only) |
Tenth review, source side (`scripts/mutation-check.sh -j 4 --full
lang-ptrcond-ub lang-ptrcond-dangling lang-ptrcond-null lang-scope-zero
lang-no-retout-ub`: 5/5 killed, about 40 s each). `lang-no-retout-ub` is
named against the source progress theorem (`Spike/Progress.lean`
`progress`, which imports only `Spike.Lang` and the memory part of the
bridge, not `Bridge.Proof`): a missing UB rule leaves a stuck source state,
which progress rejects.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lang-ptrcond-ub` | Lang | `Mem.ptrTruth`: a pointer with provenance has no truth value, so `if (p)` on a live pointer is UB (the semantics before review 10) | SemTests `ite_live_ptr_only_true` | Bridge/Proof, Progress |
| `lang-ptrcond-dangling` | Lang | `Mem.ptrTruth`: a pointer to a dead object is true instead of UB | SemTests `loop_dangling_ptr_only_ub` | Bridge/Proof, Progress |
| `lang-ptrcond-null` | Lang | `Mem.ptrTruth`: the null pointer is true | SemTests `ite_null_only_false` | Bridge/Proof, Progress |
| `lang-scope-zero` | Lang | `MemOpUndefined` for `scope`: the disjunct `n = 0` becomes `n = 0 ∧ False`, so a zero-size scope has no step (stuck, the semantics before review 10; until review 12 the mutation restored `0 < n ∧ ...`, changing the shape of the definition) | SemTests `scope_zero_only_ub` | Bridge/Proof, Progress |
| `lang-no-retout-ub` | Lang | `Step.retOutUB` disabled (its premise becomes `… ∧ False`): a value that cannot be converted for the environment is stuck, not UB (until review 12 the constructor was removed) | Progress `progress` | Bridge/Proof |

Not mutated: `null + 0` in `PtrAdd` (the rule was removed in review 6; `addr_add_no_result` covers it).

Eleventh review, target side (`scripts/mutation-check.sh -j 2 --full
tgt-fetch-wrapped lift-exec-unchecked`: 2/2 killed, 11 s; the whole list
without `--full`: 40/40 killed, 82 s). `tgt-fetch-wrapped` puts back the
bug the review found: Kraken computes the end of a fetch span modulo
`2^64`, so a directive of size `2^64` has an empty span that execute
permission grants, and its step returns to the same state. `Exec.lean`
rejects it only because `fetch_at` proves the unwrapped bound from the
layout (the proof no longer matches the mutated statement); no other
proof or test rejects the change of meaning. `lift-exec-unchecked`
completes the tenth review's read and write pair for execute permission.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-wrapped` | X64 | `Fetch`: the directive's end computed modulo `2^64` (`(pc + size).toNat ≤ codeHi`) instead of on naturals, so the wrapped NOP at `0x1000` is fetched and `Step.exec` takes Kraken's self-loop (the semantics before review 11, in effect) | TargetTests `wrapNop_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |
| `lift-exec-unchecked` | Lift | `Out.execOk`: the `P.exec span` premise becomes `True`, so a refused fetch may also continue (`Out.exists` passes `trivial`) | TargetTests `exec_refused` | none (before review 12, when the premise was removed: CodegenProof/Wp, Target/Loaded, on arity only) |

Twelfth review, source side. The review found that `lang-call-indet` and
`lang-ret-indet` deleted a constructor argument, so their named tests
failed on the arity ("too many variable names provided", unknown `hdet`),
not on the meaning. A mutation must change the meaning while keeping
every constructor and its arity, so that the named test fails because the
semantics changed. Every source-side mutation was run with `--keep`, and
the first error in its named test inspected (`scripts/mutation-check.sh
-j 4 --keep` on the 19 `mem-*` and `lang-*` mutations). Three more did not
keep the shape: `mem-ptrwhole` removed the constructor `ptrWhole`
("unknown constant", "invalid alternative name"), `lang-scope-zero`
turned a disjunction into a conjunction (`.inl` unknown), and
`lang-no-retout-ub` removed `Step.retOutUB` ("unknown constant"). All
five now weaken or disable a premise in place (rows above). After the
change: 19/19 killed, 34 s; `--full` on the five changed ones: 5/5, 53 s.

The kinds of failure are:

* *unsolved goal*: a case the test closed by computation or contradiction
  is now open, because the mutated definition admits it;
* *tactic failure*: `omega` or `decide` cannot prove the fact the test
  needs (the arithmetic of the placement changed);
* *mismatch*: the evidence the test supplies no longer has the type the
  mutated rule asks for. It can no longer prove a premise the mutation made
  stronger (`∧ False`, a changed memory). Or a hypothesis the mutation
  made weaker (`True`, `… ∨ True`) no longer yields the contradiction or
  equality the test drew from it. In every such case the types differ in
  the mutated proposition, not in the number or names of arguments.

| Mutation | Failure in the named test |
|---|---|
| `mem-align` | tactic failure: `omega` cannot rule out a 1-aligned placement |
| `mem-nowrap` | tactic failure: `omega` finds a placement past `2 ^ 64` |
| `mem-nonzero` | tactic failure: `omega` (and `decide` on `¬ 0 ≤ 0`) cannot exclude address 0 |
| `mem-lifetime` | unsolved goal `False` from a valid address overlapping the dead block |
| `mem-constraints` | mismatch: the recorded constraint is now `… ∨ True`, which yields no equality |
| `mem-observe` | unsolved goal: the comparison is not among the constraints |
| `lang-scope` | mismatch: unplaceability no longer refutes the weakened premise `… ∨ True` |
| `lang-readok` | unsolved goal: the read of 6 from a byte holding 5 is accepted (`True`) |
| `mem-commit` | unsolved goal: the copy's `norm` is still ambiguous, so `q - 1` steps into `A` |
| `mem-bumpamb` | mismatch: the second cast gets identifier 0, not a fresh 1 |
| `lang-ret-order` | mismatch: the conversion now needs the object dead, the test's proof has it alive |
| `mem-ptrwhole` | unsolved goal: the `ptrInts` case (a fresh cast of a whole pointer) is open |
| `lang-call-indet` | mismatch: `hdet` gives `True`, not the contradiction `¬ True` |
| `lang-ret-indet` | mismatch: `hdet` gives `True`, not the contradiction `¬ True` |
| `lang-ptrcond-ub` | mismatch: `evalCond` on a live pointer is no longer `some true` |
| `lang-ptrcond-dangling` | mismatch: `evalCond` on a dangling pointer is no longer `none` |
| `lang-ptrcond-null` | mismatch: `evalCond` on null is no longer `some false` |
| `lang-scope-zero` | mismatch: the UB disjunct is `0 = 0 ∧ False`, which `rfl` cannot prove |
| `lang-no-retout-ub` | mismatch (in `progress`): `Step.retOutUB` now asks for `… ∧ False` |

There is no mutation for the twelfth review's source decision
(environment accesses resolve no ambiguity, docs/design/MEMORY-SPIKE.md):
committing at an environment access is not a small textual change of
`EnvAccesses`. `env_write_upper_keeps_amb` pins it.

Twelfth review, target side (`scripts/mutation-check.sh -j 3 --full
x64-extcall-slot x64-extcall-above-top lift-read-unchecked
lift-write-unchecked lift-exec-unchecked tgt-fetch-instr-unsized`: 6/6
killed, 91 s; the whole list without `--full`: 41/41 killed, 81 s).
`tgt-fetch-instr-unsized` puts back the bug the review
found: Kraken runs every directive at `pc` in order, each on its span
`[pc, pc + size)`, so a zero-size relative jump by `0` placed before a
one-byte NOP at the same address executes on the empty span (which
execute permission grants) and returns to `pc`, while a `Fetch` that only
asks for *some* sized directive at `pc` accepts the address. `Exec.lean`
rejects it only because `fetch_at` proves the instruction bound from the
layout (the proof no longer matches the mutated statement).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-instr-unsized` | X64 | `Fetch`: an instruction at `pc` need not be sized (`… → 0 < d.size` becomes `… → True`), so the zero-size jump before the NOP at `0x1000` is fetched and `Step.exec` takes Kraken's self-loop (the semantics before review 12) | TargetTests `jmp0_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |

The review also asked that the named test reject each target-side mutant
on its meaning, not on the shape of a constructor: a mutation that removes
a premise of a constructor changes its arity, and a test that names the
constructor's arguments (`cases h with | extCall _ _ _ _ _ _ _ hhi`) then
fails with "Too many variable names provided" whatever the semantics. Such
mutations now replace the premise by `True` (`x64-extcall-slot`,
`x64-extcall-above-top`, `lift-read-unchecked`, `lift-write-unchecked`,
`lift-exec-unchecked`); `x64-extret-reload` adds only an implicit binder
(since review 22 none: it changes only the resumed address),
and `lift-one-choice` keeps the binder `a` of `Out.undefined`. The
failure of the named test in each mutant, from
`scripts/mutation-check.sh -j 4 --keep` on the 22 target-side mutations
(22/22 killed, 70 s; no log contains an arity error):

| Mutation | Failure of the named test |
|---|---|
| `x64-stackop` | `add_not_stackInstr`: unsolved goal `False` (the `add` is now a stack access) |
| `x64-onstack` | `load_guard_stuck`: unsolved goals (the `mov` fault through `rbx` now has a guard step) |
| `x64-call-explicit` | `callMem_load_stuck`: unsolved goals (the load fault of `call [rax]` now counts) |
| `x64-ret-implicit` | `ret32_load_guard`: `rfl` fails, the `ret` fault is no longer a stack fault |
| `x64-pop-addr` | `popMem_store_not_stack`: type mismatch at `rfl` and unsolved goals (the store fault now counts) |
| `x64-push-addr` | `pushMem_load_not_stack`: type mismatch at `rfl` and unsolved goals (the load fault now counts) |
| `x64-first-unmapped` | `load_below_guard_stuck`: `omega` fails (a later unmapped byte now faults) |
| `x64-guard-lo` | `unmapped_below_guard`: `omega` fails (no lower bound left to contradict) |
| `x64-fault-kind` | `only_unmapped_faults`: unsolved goal `False` |
| `x64-exec-hi` | `exec_refuses_past_codeHi`: `decide` evaluates the statement to false |
| `x64-exec-wrap` | `exec_refuses_wrap`: `decide` evaluates the statement to false |
| `x64-callmem-stack` | `callRsp_load_guard`: unsolved goals (`call [rsp - 8]` no longer a stack access) |
| `x64-jmpmem-stack` | `jmpRsp_stackInstr`: unsolved goal `False` |
| `x64-extcall-slot` | `extCall_needs_return_slot`: `rw [hslot]` finds no slot premise (the premise is `True`) |
| `lift-one-choice` | `undefined_all_choices`: type mismatch, the outcome for `true` needs the choice `from_hash 0` |
| `x64-extret-reload` | `extRet_resumes_saved`: `rfl` fails, the resumed `pc` is the slot's value, not `ra` (until review 22 `extRet_slot_rewritten`: type mismatch, the slot's value was a fresh `ra'`) |
| `x64-extcall-above-top` | `extCall_needs_stack_slot`: `omega` fails (no `rsp + 8 ≤ top` left to contradict) |
| `lift-read-unchecked` | `read_refused`: unsolved goal `o = .fault (.noRead span)` in the `readOk` case |
| `lift-write-unchecked` | `write_refused`: unsolved goal `o = .fault (.noWrite span)` in the `writeOk` case |
| `tgt-fetch-wrapped` | `wrapNop_no_step`: unsolved goals (the wrapped extent now fits) |
| `lift-exec-unchecked` | `exec_refused`: unsolved goal `o = .fault (.noExec span)` in the `execOk` case |
| `tgt-fetch-instr-unsized` | `jmp0_no_step`: `simp` makes no progress (the instruction-size premise is `True`) |

Thirteenth review, target side (`scripts/mutation-check.sh -j 3 --full
tgt-fetch-any-sized`: 1/1 killed; the whole list without `--full`: 42/42
killed, 79 s). `tgt-fetch-any-sized` puts back the bug the review found:
`Fetch` asked for *some* sized directive at `pc`, not a sized
instruction, so a one-byte label at `0x1000` before a NOP at `0x1001`
was fetched, and Kraken, which runs a label by moving on to `pc + size`,
stepped silently from the label to the NOP. `Exec.lean` rejects it only
because `fetch_at` proves the instruction conjunct from the layout (the
proof no longer matches the mutated statement). In the `--keep` log the
named test fails on its meaning: `simp` makes no progress on the
hypothesis `True` that replaced "the sized directive is an instruction",
so the goal `False` is left; there is no arity error.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-any-sized` | X64 | `Fetch`: the sized directive at `pc` need not be an instruction (`(∃ i, d.directive = .instr i) ∧ 0 < d.size` becomes `True ∧ 0 < d.size`), so the one-byte label at `0x1000` is fetched and `Step.exec` steps to the NOP at `0x1001` (the semantics before review 13) | TargetTests `sizedLabel_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |

Fourteenth review, target side (`scripts/mutation-check.sh -j 3 --full
--keep` on the three new mutations and the seven whose hunks changed:
10/10 killed, 153 s; the whole list without `--full`: 45/45 killed,
81 s). The review found that `Image.perms` granted every
read and write, so a load or store outside the mapping reached Kraken's
unmapped-memory faults, which no rule classified, and the guard was told
apart only after Kraken's own check. Read and write permission is now the
mapping's (`SpanMapped`: every byte of the span is mapped), so every
access outside the mapping, the code included (the loader leaves it
unmapped, `Loaded.code`), is a refused read or write, and `GuardFault`
classifies refused spans by their first unmapped byte. The mutations put
back the unconditional grants, keeping the structure's fields. In the
`--keep` logs each named test fails on its meaning: the test refutes the
`readOk`/`writeOk` case with the mapping (`hp`/`h` applied to a byte), and
a granted permission `True` is not a function, so the case stays; there
is no arity error. The full build also rejects them in
`CodegenProof/Instr.lean` (the proofs of the access lemmas `wp_read` and
`wp_write` only).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-read-granted` | X64 | `Image.perms`: `read := SpanMapped m` becomes `read _ := True`, so a load from the guard by a non-stack instruction passes the permission check (the semantics before review 14) | TargetTests `guardRead_denied` | CodegenProof/Instr |
| `tgt-read-granted-code` | X64 | the same change, named against the read of the code | TargetTests `codeRead_denied` | CodegenProof/Instr |
| `tgt-write-granted` | X64 | `Image.perms`: `write := SpanMapped m` becomes `write _ := True`, so `push` into the guard is no longer a refused write and has no guard step | TargetTests `pushGuard_faults` | CodegenProof/Instr |

The seven earlier mutations whose hunks were rewritten for the
span-based rules (`x64-call-explicit`, `x64-ret-implicit`,
`x64-pop-addr`, `x64-push-addr`, `x64-first-unmapped`, `x64-guard-lo`,
`x64-fault-kind`) are still killed by the same tests, with the same
"also rejected by" columns as in the first table.

Fifteenth review, target side (`scripts/mutation-check.sh -j 4 --full`
on these five and the three changed rows above, `x64-stackop`,
`x64-callmem-stack`, `x64-jmpmem-stack`: 8/8 killed, 118 s; the whole list
without `--full`: 50/50 killed, 86 s). `StackOp`
listed `mov`, `cmp` and `test` among the operations with memory operands,
so `movzx rax, byte [rsp - 8]` with `rsp` at `stackLo` was stuck instead
of a witnessed exhaustion. It now treats every operation alike, through
`Operation.memOperands`, which lists the memory operands of every one of
Kraken's operations (or `none` for one that accesses memory elsewhere).
Each mutation keeps every constructor and the arity of every match arm,
and its named test fails on the meaning: the guard fault is no longer a
stack access (an unsolved `False` in the `StackFaultAt` premise), or a
classification the test computes comes out the other way.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-movzx-stack` | X64 | `Operation.memOperands`: `movzx` accesses memory away from its operands (`none`), so `movzx rax, byte [rsp - 8]` into the guard is stuck (the semantics before review 15) | TargetTests `movzxGuard_faults` | none |
| `tgt-arith-stack` | X64 | `Operation.memOperands`: `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor` have `none`, so `add [rsp - 8], rax` into the guard is stuck (the semantics before review 15) | TargetTests `addGuard_faults` | none |
| `tgt-onstack-movzx` | X64 | `OnStack`: any base register (as `x64-onstack`), so `movzx rax, byte [rbx]` with `rbx` in the guard faults | TargetTests `movzxRbx_stuck` | Guard |
| `tgt-btc-stack` | X64 | `btc [m], r` counts as accessing its operand `m` itself, though it accesses the word holding bit `r` counted from `m`. Until review 18: `Operation.memOperands` lists `m` (it had `none`); since review 18: `Operation.offsetReg` gives `btc` no word-offset register (`none`), so `StackInstr` holds of `btc [rsp], rax` whatever `rax` (same test, same expectation) | TargetTests `nonOperand_not_stackInstr` | none |
| `tgt-lea-stack` | X64 | `Operation.memOperands`: `lea` and `prefetch` access the memory at their address, so `lea rax, [rsp]` is a stack access | TargetTests `nonOperand_not_stackInstr` | none |

Sixteenth review, target side (`scripts/mutation-check.sh -j 4 --full`
on these four: 4/4 killed, 67 s; the whole list without `--full`: 54/54
killed, 103 s). `StackInstr` refused every explicit operand at an address
size below 64 bits, so `movzx rax, byte [esp - 8]` with `rsp` at `stackLo`,
which reads the same stack byte as the `rsp` form, was stuck. A stack
operation is now a stack access at any address size when each memory
operand's address as Kraken computes it (`opAddr`: `AddrExpr.interp` at
the address size, truncated and zero-extended) is its 64-bit address
(`FullAddr`), with the registers Kraken addresses it with
(`Operation.accessRegs`: `pop` after incrementing `rsp`). And
`undefined_all_choices` checked `Out` on a synthetic tree only; `shl_af_both`
checks that `Step.exec` from a loaded `shl rax, 1` reaches both values of
the adjust flag Kraken leaves undefined. Each mutation keeps every
constructor and the arity of every definition, and its named test fails on
the meaning: a `decide` on the computed addresses comes out the other way,
or the reachable state has `af = from_hash 0` instead of the other value.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-narrow-stack` | X64 | `FullAddr` (`StackAddr` since review 17): also requires the 64-bit address size, so `movzx rax, byte [esp - 8]` with `rsp` at `stackLo` is stuck (the semantics before review 16) | TargetTests `movzxEspGuard_faults` | none |
| `tgt-narrow-trunc` | X64 | `FullAddr` (`StackAddr` since review 17): the truncation is ignored (`aw = aw`), so `movzx rax, byte [esp - 8]` with `rsp = 0x1_0001_1000`, whose truncated address is in the guard but is not `rsp - 8`, faults | TargetTests `movzxEspMoved_stuck` | none |
| `tgt-pop-regs` | X64 | `Operation.accessRegs`: `pop` addresses its destination with `rsp` before the increment, so `pop [esp]` with `rsp = 0xFFFF_FFF8` counts as a stack access | TargetTests `popEsp_accessRegs` | none |
| `tgt-shl-onechoice` | Lift | `Out.undefined`: only the choice `from_hash 0` (the hunks of `lift-one-choice`), so `Step.exec` from `shl rax, 1` reaches one value of the adjust flag | TargetTests `shl_af_both` | CodegenProof/Wp, Target/Loaded |

Seventeenth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 60/60 killed, 132 s). `OnStack` refused every indexed operand,
so `movzx rax, byte [rsp + rcx*8 - 8]` with `rcx = 0`, which reads the
byte of `[rsp - 8]`, was stuck at the guard. A memory operand based on
`rsp` is now a stack access when the address Kraken computes for it is
`rsp + disp` at the 64-bit address size (`StackAddr`, replacing
`FullAddr`). And a hardware fault that is no permitted exhaustion, or an
unimplemented outcome, used to leave the machine without a step, so the
two were the same `stuck` with no reason recorded; they now step silently
to the failed states `failHw` and `unsupported` (`Step.hwFault`,
`Step.unimpl`), which are stuck and are not `fault`. The OnStack
mutations `x64-onstack` and `tgt-onstack-movzx` now replace
`a.base = some (.reg .rsp)` by `a.base ≠ none`, and the tests they name
(`load_guard_stuck`, `movzxRbx_stuck`, ...) now state that the only step
is to `failHw`, not that there is none. Each mutation keeps every
constructor and the arity of every definition and match arm.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-idx-syntactic` | X64 | `OnStack`: an indexed operand is never on the stack (the rule before review 17), so `movzx rax, byte [rsp + rcx*8 - 8]` with `rcx = 0` into the guard is stuck | TargetTests `movzxIdxGuard_faults` | not run with `--full` |
| `tgt-idx-ignored` | X64 | `StackAddr`: compares with the 64-bit address with the index (`{ a with idx := a.idx }`; since review 18 the left side is `opAddrOff I aw a r p off`), so the same load with `rcx = -1`, whose address is in the guard but is not `rsp - 8`, faults | TargetTests `movzxIdxMoved_fails` | not run with `--full` |
| `tgt-hw-as-fault` | X64 | `Step.hwFault`: steps to `fault`, so a divide error counts as stack exhaustion | TargetTests `divZero_failHw` | not run with `--full` |
| `tgt-hw-any` | X64 | `Step.hwFault`: no side condition (`True`), so a permitted guard fault may also be recorded as a failure | TargetTests `movzxIdxGuard_faults` | not run with `--full` |
| `tgt-unimpl-as-hw` | X64 | `Step.unimpl`: steps to `failHw s .divide`, not apart from hardware faults | TargetTests `unimpl_unsupported` | not run with `--full` |
| `tgt-failed-final` | X64 | `lts.final`: `failHw` is final, so a divide error terminates normally | TargetTests `failed_stuck` | not run with `--full` |

Eighteenth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 63/63 killed, 183 s). With `rsp` at `stackLo` and `rcx = 0`,
`btc qword [rsp - 8], rcx` accesses the same eight guard bytes as
`btc qword [rsp - 8], 0`, but went to `failHw`, because
`Operation.memOperands` gave the register form of `btc` no operand
(`none`). It now lists the operand `m`, and the word offset Kraken adds to
its address (`Operation.offsetReg`, `Operation.wordOffset`: the bit index,
signed, divided by the width in bits rounded down, times the width in
bytes) is part of the address `StackAddr` checks (`opAddrOff`). `StackInstr`,
a stack access whatever the registers, requires no word-offset register,
so `tgt-btc-stack` now drops that register (`Operation.offsetReg` gives
`none` for `btc`) and is still killed by `nonOperand_not_stackInstr`;
`tgt-idx-ignored`, `tgt-narrow-stack` and `tgt-narrow-trunc` patch the
new `StackAddr` body (`opAddrOff I aw a r p off = ...`) with the same
expectations. (Kraken also has the bit tests `bt`, `bts` and `btr`,
whose forms with a memory destination and a register bit index take the
same word offset, `Operation.offsetReg`; this review covered `btc`.) Each mutation keeps every constructor and the arity of every
definition and match arm, and its named test fails on the meaning: the
guard fault is no longer a stack access, or a `decide` on the computed
addresses comes out the other way.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-btc-none` | X64 | `Operation.memOperands`: `btc [m], r` has `none` (the semantics before review 18), so `btc qword [rsp - 8], rcx` with `rcx = 0` into the guard goes to `failHw` | TargetTests `btcGuard_faults` | not run with `--full` |
| `tgt-btc-wordoff` | X64 | `StackAddr`: the displacement is ignored (`opAddrOff I aw a r p 0`), so the same instruction with `rsp = 0x10FF8` and `rcx = 64`, which reads the next word, in the guard, not `rsp - 8`, faults | TargetTests `btcMoved_fails` | not run with `--full` |
| `tgt-btc-bitoff` | X64 | `Operation.wordOffset`: the bit index itself is the byte offset, so with `rsp` at `stackLo` and `rcx = 63`, whose bit is in the word at `rsp - 8`, the access is no stack access and goes to `failHw` | TargetTests `btcGuard_faults` | not run with `--full` |

Nineteenth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 64/64 killed, 123 s). The `btc` tests used the bit indices `0`,
`63` and `64` only, none negative, so dividing the bit index by truncation
toward zero (`Int.tdiv`) instead of rounding down survived. Kraken rounds
down (`b.toInt.fdiv w.bits * w.bytes` in `Operation.interp` of `btc`):
with `rcx = -1` (or `-64`) the bit lies in the word below, so
`btc qword [rsp - 8], rcx` with `rsp` at `stackLo` reads the guard bytes at
`rsp - 16`, not the slot `rsp - 8`, and the step goes to `failHw`
(`btcNeg_fails`). The mutation keeps the arity; the test fails on the
meaning: `decide` on the computed address comes out the other way.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-btc-trunc` | X64 | `Operation.wordOffset`: the bit index is divided by truncation toward zero (`Int.tdiv`), so with `rsp` at `stackLo` and `rcx = -1`, whose bit is in the word at `rsp - 16`, the word offset is `0` and the refused read counts as stack exhaustion | TargetTests `btcNeg_fails` | not run with `--full` |

Twentieth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 66/66 killed, 113 s). Neither direction-flag check of the
boundary had a test: `retOut` with DF set, and `extCall` with DF set
(every `extCall` test assumed DF clear). Each mutation replaces the
premise `s.data.df = false` by `True`, keeping the arity; the test then
fails on the meaning: with DF set the `retOut` (`extCall`) case of the
step is no longer refuted.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-retout-df` | X64 | `Step.retOut`: the direction flag need not be clear, so the unit returns to the environment with DF set | TargetTests `retOut_needs_df_clear` | not run with `--full` |
| `tgt-extcall-df` | X64 | `Step.extCall`: the direction flag need not be clear, so the unit calls out with DF set | TargetTests `extCall_needs_df_clear` | not run with `--full` |

Twentieth review, source side (`scripts/mutation-check.sh -j 4`, the
whole list: 65/65 killed, 120 s; `--full` on the new one: 1/1, 43 s). The review found that
a pointer-typed load of bytes that are not one pointer's fragments in order
exposed the fragments' blocks before its integer-to-pointer conversion, so
overwriting one byte of a stored pointer to an unexposed object, without
reading it, and reloading it gave a usable pointer into the object. The
load now only reveals them (`Mem.RevealPtr`, `Mem.RevealFrags`;
docs/design/MEMORY-SPIKE.md, *Twentieth review*). `mem-ptrload-exposes`
puts the exposure back by making `RevealPtr` expose (`Reveal` becomes
`Expose`, same arguments). In the `--keep` log the named test fails on its
meaning: its invariant that no block is exposed does not survive the
load's step, whose result now has the block's `exposed` flag set
(`assumption` finds no fact that the block is unexposed); there is no
arity error. `mem-ptrwhole`'s pattern now names `RevealFrags` (the
premise it weakens is unchanged; still an unsolved goal in the `ptrInts`
case).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-ptrload-exposes` | Mem | `RevealPtr`: the `blk` and `amb` rules take `Expose` instead of `Reveal`, so a pointer-typed load of non-whole bytes exposes the fragments' blocks and the reload of a partly overwritten `&X` (`X` unexposed) is `&X[4]` (the semantics before review 20) | SemTests `overwrite_reload_no_access` | Bridge/Ops |

Twenty-first review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 72/72 killed, 126 s; `--full` on the new ones: 5/5, 44 s).
The review found that `Fetch` did not look at the directives Kraken runs
before the instruction at `pc` (a nonempty `byteArray` declared with size
zero passed, and Kraken's step returned `unimplemented`); that `Boundary`
constrained only the labels that resolve (an external with no address, an
exported function with no `envRet`, an exported label at no instruction
were loaded); and that `IntToPtr.two` admitted the same block as both
candidates (a zero-size exposed block). Each mutation replaces the new
condition by `True`, keeping the arity. In the `--keep` logs the named
test fails where it uses the condition: `zData_no_step` and
`entryNoInstr_not_boundary` can no longer refute `Fetch` (the conjunct
they apply is `True`; until review 22 this showed as "Function
expected", since they applied the conjunct to arguments, and since
review 22 they rewrite with the refuting fact, `zData_not_inert` and
`hf`, so the goal `False` stays open: an unsolved goal on the meaning),
`extNoAddr_not_boundary` and
`envNoAddr_not_boundary` derive only `True` from `Boundary` and the goal
`False` stays open, and `zero_block_cast_one` can no longer refute the
ambiguity of the block with itself.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-inert` | X64 | `Fetch`: a non-instruction directive at `pc` need not be `Inert`, so a one-byte `byteArray` declared with size zero before a NOP is fetched and the step goes to `unsupported` (the semantics before review 21) | TargetTests `zData_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |
| `tgt-bnd-extaddr` | X64 | `Boundary.extAddr`: an external need not have an address | TargetTests `extNoAddr_not_boundary` | CodegenProof/Compile |
| `tgt-bnd-envaddr` | X64 | `Boundary.envAddr`: `envRet` need not have an address when a function is exported, so `callIn` may have no step | TargetTests `envNoAddr_not_boundary` | CodegenProof/Compile |
| `tgt-bnd-entryfetch` | X64 | `Boundary.entryFetch`: an exported function's address need not be fetchable, so the state right after `callIn` may be stuck | TargetTests `entryNoInstr_not_boundary` | CodegenProof/Compile |
| `mem-inttoptr-distinct` | Mem | `IntToPtr.two`: the candidates need not be distinct, so casting the address of the one exposed zero-size block is also `.amb b b` (the semantics before review 21) | SemTests `zero_block_cast_one` | Bridge/Ptr, Progress |

Twenty-second review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 75/75 killed, about 135 s; `--full` on the new ones and the
two reworked ones: 5/5, 46 s). The review found that `Boundary` accepted
an intercepted address in the guard or the stack and externals of more
than six arguments, and that `extRet` required the return slot to still
hold the return address. Each mutation keeps the arity: the two
`Boundary` fields become `True`, and `extRet`'s free stack stops below the
slot again (`sv.rsp + 8` becomes `sv.rsp`). In the `--keep` logs each
named test fails on its meaning: `extGuard_not_boundary` and
`extSeven_not_boundary` are left with the goal `False` (what they obtain
from `Boundary` is `True`, which `simp` cannot refute), and
`extRet_slot_reused` cannot show that the rewritten slot byte, now outside
the free stack, is unchanged (`omega` fails on `sv.rsp < sv.rsp`). The
review also asked that `tgt-fetch-inert` and `tgt-bnd-entryfetch`, killed
until now only by "Function expected", fail on meaning: their tests now
`revert` the fact from `Fetch` (`Boundary`) and close the goal with `simp`
and the refuting lemma, so under the mutants the goal `False` stays open
(unsolved goals in `zData_no_step` and `entryNoInstr_not_boundary`).
`x64-extret-reload` (eighth review) no longer applied (the slot premise it
edited is gone); it now resumes at the slot's value when mapped
(`(load64 m' sv.rsp).getD ra`) and is killed by `extRet_resumes_saved`,
whose `rfl` fails on the resumed address.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-bnd-offstack` | X64 | `Boundary.offStack` (`inCode` since review 23): an intercepted address may lie in the guard or the stack, so an external at `0x10800`, in the guard, is loaded and `extCall` intercepts a jump into the guard (the semantics before review 22) | TargetTests `extGuard_not_boundary` | CodegenProof/Compile, Target/Loaded (`Loaded.offStack`) |
| `tgt-bnd-arity` | X64 | `Boundary.arity`: an external may take more than six arguments, so an image whose external of arity 7 is stuck at its address is loaded (the semantics before review 22) | TargetTests `extSeven_not_boundary` | CodegenProof/Compile |
| `tgt-extret-slot` | X64 | `Step.extRet`: the free stack of the return stops below the return slot, so a callee that pops the return address and reuses the slot has no return | TargetTests `extRet_slot_reused` | CodegenProof (`step_extRet`) |

Twenty-third review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 77/77 killed, about 215 s; `--full` on the new ones and the
reworked one: 3/3, 42 s). The review found that `callIn` still required a
callback's whole return slot below the pending call's `rsp`, although
`extRet` lets the callee pop the return address and reuse the slot, and
that `Boundary.offStack` let `envRet` (or an external) sit in mapped
non-executable data outside the guard and the stack. Each mutation keeps
the arity: `tgt-callin-slot` restores the old `bound` (`sv.rsp.toNat`),
and `tgt-bnd-incode` weakens `Boundary.inCode` back to review 22's
`offStack` condition. In the `--keep` logs each named test fails on its
meaning: `callIn_vacated_slot` cannot show that the callback's slot byte
is outside the free stack, nor that the slot ends at the bound (`omega`
fails twice), and `envData_not_boundary` is left with the goal `False`
(what it obtains from `Boundary` at `0x30000`, outside the guard and the
stack, is true). `tgt-bnd-offstack` no longer applied (the field is now
`inCode`); it now makes `inCode`'s conclusion `True` and is still killed
by `extGuard_not_boundary`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-callin-slot` | X64 | `bound`: inside an external call the environment's stack stops below the call's return slot, so a callback whose return address is pushed into the slot the callee popped has no `callIn` step (the semantics before review 23) | TargetTests `callIn_vacated_slot` | CodegenProof (`step_callIn`) |
| `tgt-bnd-incode` | X64 | `Boundary.inCode`: an intercepted address need only lie outside the guard and the stack, so an image whose `envRet` is at `0x30000`, in data outside the code, is loaded and `retOut` returns from data (the semantics before review 23) | TargetTests `envData_not_boundary` | CodegenProof/Compile |

Twenty-fourth review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 80/80 killed, about 150 s; `--full` on the new ones: 3/3, 52 s). The
review found that `Loaded` did not require the executable's directives
to fit inside the code without wrapping, so a later instruction could
wrap onto an external's stub unseen by `Boundary.stub`, and that
`EnvViolation` ignored the call stack, so an unsolicited `extRet` with a
bad access stepped to `envWrong` from the quiescent state. Each mutation
keeps the arity: `tgt-loaded-extent` weakens `Loaded.extent` to the start
address alone (`start < codeHi`), and `src-envbad-extret` and
`src-envbad-callin` make the new prerequisite `True`. In the `--keep`
logs each named test fails on its meaning: `wrapStub_not_loaded` (and
`wrapNop_not_loaded`) is left with the goal `False` (what it obtains from
`Loaded` is true), `unsolicited_extRet_no_step` with `¬
oneByte.EnvBadAccess [.read 100 0]` (the access is bad, so the
violation now holds), and `callIn_internal_no_step` with the violation
`True ∧ (…)` unrefuted.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-loaded-extent` | X64 | `Loaded.extent`: only the executable's start address is bounded (no sum of its directives' sizes), so an image whose oversized directive wraps a later instruction onto an external's stub is loaded (restoring the wrapped-directive failure review 24 addressed; before review 24 not even the start address was bounded) | TargetTests `wrapStub_not_loaded` | CodegenProof |
| `src-envbad-extret` | Lang | `EnvViolation`: a return with a bad access is a violation with no external call pending, so an unsolicited return from the quiescent state steps to `envWrong` (the semantics before review 24) | SemTests `unsolicited_extRet_no_step` | Bridge/Proof, ConstPropProof |
| `src-envbad-callin` | Lang | `EnvViolation`: a call in with a bad access is a violation inside an internal call, where `Step.callIn` has no step (the semantics before review 24) | SemTests `callIn_internal_no_step` | Bridge/Proof, ConstPropProof, Progress |

Twenty-fifth review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 82/82 killed, about 160 s; `--full` on the new ones: 2/2, 71 s). The review found that `Loaded` required only the
boundary's labels to resolve, so a taken `jcc` to a missing internal label
passed `Fetch` and continued at Kraken's opaque `unresolvedLabel`, and
that nothing kept the image's addresses canonical. Each mutation keeps
the arity: `tgt-loaded-labels` restricts `LabelsResolve` to references
to external functions (the boundary's labels, as `Boundary.extAddr`
required before), and `tgt-loaded-canonical` replaces `2 ^ 47` by `2 ^
64` throughout `Canonical` (the bounds `Loaded` had before). In the
`--keep` logs each named test fails on its meaning:
`missJcc_not_loaded` is left with the goal `False` given
`missImage.extArity "missing" = none` (the weakened premise holds of the
image), and `highCode_not_loaded` with the goal `False` (the code bound
`2 ^ 47 + 0x1000 ≤ 2 ^ 64` holds).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-loaded-labels` | X64 | `LabelsResolve`: only labels of external functions need resolve, so an image whose `jcc` targets a missing internal label is loaded and a taken jump continues at Kraken's opaque `unresolvedLabel` (the semantics before review 25) | TargetTests `missJcc_not_loaded` | CodegenProof/Compile (`labels_of_compile`) |
| `tgt-loaded-canonical` | X64 | `Canonical`: the code, the stack and the mapped bytes need only lie below `2 ^ 64`, so an image whose code is at the non-canonical `2 ^ 47` is loaded (the semantics before review 25) | TargetTests `highCode_not_loaded` | Target/Loaded (`Loaded.canonical_star`) |

### Kraken `b20d114`

Moving Kraken to `b20d114` changed the text, not the meaning, of eleven
target mutations: `Instr.regular` has a `lock` flag and `call`/`jmp` a
`notrack` flag (extra `_` in the patterns), `OnStack` also requires no
segment override (`a.seg = none`), and the bit tests `bt`, `bts` and
`btr` share `btc`'s entries in `Operation.memOperands` and
`Operation.offsetReg`. The hunks of `x64-onstack`, `tgt-onstack-movzx`,
`tgt-idx-syntactic`, `x64-call-explicit`, `x64-ret-implicit`,
`x64-pop-addr`, `x64-push-addr`, `x64-callmem-stack`, `x64-jmpmem-stack`,
`tgt-btc-stack` and `tgt-btc-none` follow the new text; `tgt-btc-stack`
and `tgt-btc-none` still change `btc` alone.

Two mutations cover what the move added to the target semantics:

| id | file | mutation | caught by | also |
|---|---|---|---|---|
| `tgt-onstack-seg` | X64 | `OnStack`: the segment override is ignored, so `add fs:[rsp], rax` counts as a stack access | TargetTests `b20d114_stackInstr` | |
| `tgt-bt-offset` | X64 | `Operation.offsetReg`: `bt [m], r` has no word offset, so `bt [rsp], rax` counts as a stack access whatever `rax` | TargetTests `b20d114_stackInstr` | |

### Milestone 3, linking

The linked-program model (`Target/X64/Link.lean`), the linked-image check
(`Target/LinkCheck.lean`) and read-only data in the target semantics
(`Image.readOnly`, `Loaded.readOnly`) are checked by
`Target/LinkTests.lean`. It imports `Target/LinkCheck.lean`,
`Target/ImageRuns.lean` and the joint link's renaming
(`Target/X64/DynLink.lean`, for the GOT slots' renaming test, #859)
directly, and reaches `Target/X64/Link.lean` through them.
`tgt-write-granted` follows the new text of `Image.perms`' `write`
(mapped and not read-only) and still makes every write granted.
Mutations of `dataDirOk`, `bssOk` and `pieceMapped` are not listed: the
soundness theorem `check_initMem` in the mutated file rejects them.

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
97/97 killed, 216 s; the 18 new ones with `--keep`: 18/18, 39 s). In the
`--keep` logs each named test fails on its meaning: the `decide +kernel`
tests evaluate to `false` ("proved that the proposition … is false"; for
`chk-code-bytes` and `chk-symbol-value` the kernel evaluates the check to
`[]`, and Lean's report, which re-evaluates outside the kernel, prints
"failed to reduce"); `rodata_write_refused` is left with the goal
`¬True` (what it obtains from `write` is `True`), and
`roStack_not_loaded`'s `omega` fails (read-only data on the stack is
loaded).

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `link-weak-wins` | Link | `winner`: the first definition wins, weak or strong | LinkTests `weak_preempted` |
| `link-no-erase` | Link | `erase`: a preempted definition keeps its label | LinkTests `weak_preempted` |
| `link-multi-def` | Link | two strong definitions are no error | LinkTests `strong_twice` |
| `link-undef` | Link | an undefined reference is no error | LinkTests `undefined_ref` |
| `link-overlap` | Link | `wfErrors`: pieces may overlap (bases ordered only) | LinkTests `pieces_overlap` |
| `link-rank` | Link | `wfErrors`: no section order | LinkTests `data_before_text` |
| `link-dup-local` | Link | `wfErrors`: a label may be defined twice | LinkTests `dup_local` |
| `link-instr-data` | Link | `wfErrors`: an instruction may sit outside `.text` | LinkTests `instr_in_data` |
| `link-env-ret` | Link | `envRet` need not be in foreign code | LinkTests `env_not_foreign` |
| `link-no-gap` | Link | `layoutFrom`: gaps between pieces dropped | LinkTests `fixture_addrs` |
| `link-ro-none` | Link | `toImage`: no read-only data | LinkTests `fixture_image` |
| `tgt-ro-ignored` | X64 | `Image.perms`: a mapped read-only span is writable | LinkTests `rodata_write_refused` |
| `tgt-ro-onstack` | X64 | `Loaded.readOnly`: read-only data may lie on the stack | LinkTests `roStack_not_loaded` |
| `chk-code-bytes` | LinkCheck | `instrOk`: code bytes not compared with the encoding | LinkTests `check_wrong_code` |
| `chk-reloc-range` | LinkCheck | `instrOk`: a relocation overflow is ignored | LinkTests `reloc_out_of_range` |
| `chk-symbol-value` | LinkCheck | `symOk`: a symbol's value not compared | LinkTests `check_wrong_symbol` |
| `chk-wx` | LinkCheck | a writable executable section passes | LinkTests `check_text_writable` |
| `chk-outside` | LinkCheck | a section may lie outside the model's range of its kind | LinkTests `check_rodata_writable` |

The link profile (PIC PR 5, 2026-12-18, not in the run above; each run
once with `scripts/mutation_check.py -j 4`, 4/4 killed):

| Mutation | File | Change | Named test |
|---|---|---|---|
| `link-env-ret-lib` | Link | a `lib` link asks for the return label | LinkTests `lib_env_not_checked` |
| `link-env-ret-any` | Link | no profile asks for the return label | LinkTests `env_not_foreign` |
| `link-lib-exports` | Link | `toImageAs`: a `lib` image exports the link's functions (`Boundary.envAddr` then requires a resolvable return label) | LinkTests `lib_exports_none` |
| `link-exe-exports` | Link | `toImageAs`: no image exports anything | LinkTests `exe_exports` |

Code as one range per loaded object (#1291, 2026-12-22, not in the runs
above; each run once with `scripts/mutation_check.py -j 4`, 2/2 killed):

| Mutation | File | Change | Named test |
|---|---|---|---|
| `link-image-runs` | Link | `imageErrors`: no run check, so a loaded object's pieces may resume after another object's | LinkTests `images_interleaved` |
| `link-image-hull` | Link | `toImage`: one `.text` hull over every loaded object (the single code range before multi-image code), so data between two objects' code is in the code range | LinkTests `two_image_code` |

### PR 10, first review: linking

The fixes of PR 10's first review to the linking model have their own
block at the end of the list as it then was (`# --- PR 10 review 1, linking ---`). Two
existing mutations follow the new text: `tgt-loaded-extent` now weakens
the bound `2 ^ 47` of `Loaded.extent` (it was `codeHi`) to the start
address alone, and `tgt-ro-onstack` keeps the new bound `2 ^ 47` of
`Loaded.readOnly` while dropping the stack condition; both are still
killed by the same tests. In the `--keep` logs each new mutant fails on
its meaning: `tgt-extent-codehi` (the bound before the review) makes the
kernel evaluate the extent of `fixture_loaded` to false (the data
directives run past `.text`), so the fixture is not loaded; the two
`decide +kernel` link tests evaluate to false; `roHigh_not_loaded`'s
`omega` fails (read-only data ending above `2 ^ 47` is loaded).

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `tgt-extent-codehi` | X64 | `Loaded.extent`: the whole executable must end by `codeHi` (the semantics before the review), so a linked program whose executable runs past `codeHi` is not loaded | LinkTests `fixture_loaded` |
| `tgt-ro-noncanonical` | X64 | `Loaded.readOnly`: read-only data need only end below `2 ^ 64` | LinkTests `roHigh_not_loaded` |
| `link-foreign-instr` | Link | `wfErrors`: a foreign piece may hold any directive, an instruction included | LinkTests `foreign_instr` |
| `link-too-high` | Link | `wfErrors`: the image need only end below `2 ^ 64` | LinkTests `piece_too_high` |
| `link-r3-plt` | Link | `ConstExpr.symMods`: a `sym@MOD` is not collected, so `call helper@PLT` links (PR 10's third review; block `PR 10 review 3, linking`) | LinkTests `plt_call_rejected` |
| `link-r3-mods-unchecked` | Link | `wfErrors`: the relocation-modifier errors are not reported | LinkTests `tpoff_word_rejected` |

### Milestone 3, C semantics

The first-slice C source semantics (`VerifiedCC/C/`, docs/C-SEMANTICS.md)
has its own block at the end of the list as it then was. Each mutation breaks one rule
the document states, with the clause it follows, and is killed by a
definitions-only test in `VerifiedCC/C/SemTests.lean`; no proof uses the
C semantics yet, so nothing else rejects them. In the `--keep` logs each
named test fails on its meaning (a `decide` evaluating to `false`, a
case analysis left with an open goal, or a constructor whose premise no
longer holds), not on a name or a type. The full run (`-j 4`) kills all
101 mutants in their named tests. (`c-writeclash` was once reported
ELSEWHERE in an earlier run because Lean was killed, exit 143, under
load; it is killed by `assign_clash_ub` alone and in the full run.)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-signed-overflow` | C/Value | intArith: signed + does not overflow (INT_MAX + 1 is defined) | C/SemTests `signed_add_overflow_ub` | none |
| `c-unsigned-wrap` | C/Value | intArith: unsigned + is not reduced modulo 2^w | C/SemTests `unsigned_add_wraps` | none |
| `c-div-intmin` | C/Value | intArith: a signed quotient that is not representable (INT_MIN / -1) is defined | C/SemTests `int_min_div_ub` | none |
| `c-shift-width` | C/Value | intArith: a left shift by the width is defined | C/SemTests `shift_width_ub` | none |
| `c-shr-logical` | C/Value | intArith: the right shift of a negative signed value is logical, not arithmetic | C/SemTests `shr_negative_arith` | none |
| `c-conv-signed` | C/Value | convInt: an out-of-range value converted to a signed type is kept, not reduced | C/SemTests `conv_signed_wraps` | none |
| `c-truth-indet` | C/Value | truth: an indeterminate value is false, so branching on it is defined | C/SemTests `branch_mixed_ub` | none |
| `c-ptrtoint-range` | C/Value | Conv.ptrToInt: a pointer whose address does not fit the integer type converts | C/SemTests `ptrToInt_out_of_range_ub` | none |
| `c-conflict-rw` | C/Expr | Conflict: a write and a read of one object, unsequenced, do not conflict (only two writes do) | C/SemTests `unseq_write_read_ub` | none |
| `c-conflict-reads` | C/Expr | Conflict: two unsequenced reads of one object conflict | C/SemTests `unseq_reads_step` | none |
| `c-writeclash` | C/Expr | WriteClash: a store unsequenced with an operand's side effect on the same object is defined (i = i++) | C/SemTests `assign_clash_ub` | none |
| `c-align-none` | C/Mem | Mem.Aligned: accesses need no alignment | C/SemTests `misaligned_int_ub` | none |
| `c-align-word` | C/Mem | Mem.Aligned: every access must be 8-aligned, so a byte access at offset 1 is undefined | C/SemTests `byte_access_unaligned_ok` | none |
| `c-store-readonly` | C/Mem | Mem.Store: a read-only (const) object may be written | C/SemTests `store_readonly_ub` | none |
| `c-bool-range` | C/Mem | Mem.Decode.bool: a _Bool holding 2 can be read | C/SemTests `bool_two_ub` | none |
| `c-relcmp-objects` | C/Mem | Mem.SameObj: pointers into different objects compare relationally | C/SemTests `relcmp_distinct_ub` | none |
| `c-env-alloc-unshared` | C/Env | EnvOps.alloc: an object the environment allocates is not shared with it | C/SemTests `env_alloc_shared` | none |
| `c-env-free-owner` | C/Env | EnvOps.free: the environment may free the units' objects | C/SemTests `env_free_unit_rejected` | none |
| `c-contract-extret` | C/Step | Step.extRet: the pending call's contract does not restrict its return | C/SemTests `contract_rejects_ret` | none |
| `c-callin-shared` | C/Step | CallInTarget: the environment may call functions not shared with it | C/SemTests `callIn_unshared_rejected` | none |
| `c-callext-defined` | C/Step | CallStep.external: a call to a function another unit defines is an external call (linking does not make it internal) | C/SemTests `call_add_silent` | none |
| `c-symof-linkage` | C/Program | symOf: every symbol is global, so two units' static objects are one | C/SemTests `resolve_static_distinct` | none |
| `c-fnunit-kind` | C/Program | InitBlock.fnUnit: a function the units define is a function of the environment | C/SemTests `add_block_internal` | none |
| `c-subobject-offset` | C/Subobject | subobject: array element i is at byte offset i, not i * sizeof(element) | C/SemTests `table_layout` | none |

With the milestone-3 branches together on `main`'s semantics (Kraken
`b20d114`, reviews 24 and 25, linking, C semantics), `scripts/mutation-check.sh
-j 4` on the whole list kills 126/126 mutants by their named tests (about
230 s). The span rules needed `truth`, `subobject`, `check`, `c` and `m`
in `CONT_WORDS` (identifiers that begin continuation lines of the new
tests; none is a command).

#### The signed left shift (#451)

Added with GCC's two's-complement signed `<<` (docs/C-SEMANTICS.md,
c17-137), after the compiler's proofs came to use `intArith`. Each is
killed by `shift_signed_gcc` in `VerifiedCC/C/SemTestsInts.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-shl-signed-checked` | C/Value | intArith: a signed left shift whose product is not representable is undefined (checkS, not GCC's two's complement) | C/SemTestsInts `shift_signed_gcc` | not measured |
| `c-shl-signed-negative` | C/Value | intArith: a signed left shift of a negative value is undefined | C/SemTestsInts `shift_signed_gcc` | not measured |
| `c-shl-signed-unreduced` | C/Value | intArith: a signed left shift is not reduced into the type's range | C/SemTestsInts `shift_signed_gcc` | not measured |
| `c-shl-negative-count` | C/Value | intArith: a left shift by a negative amount is defined | C/SemTestsInts `shift_signed_gcc` | not measured |

### PR 10 review 1, C semantics

The fixes of the first review of the C semantics (PR 10, "Codex review of
408934b") have their own block at the end of the list as it then was, each killed
by a definitions-only test in `VerifiedCC/C/SemTestsR1.lean` on its
meaning: a `decide` evaluating to `false`, or a step or proof whose
premise no longer holds. The span rules needed `stk` and `h` in
`CONT_WORDS`. Two older tests (`unseq_write_read_ub`, `assign_clash_ub`)
now prove their conflicts by `decide` rather than by spelling out the
witness, so that `c-r1-conflict-settled` and `c-r1-writeclash-settled`,
which change the shape of `Conflict` and `WriteClash`, reach their named
tests. The hunks of `c-writeclash` and `c-callext-defined` follow the
new text of `WriteClash` and `CallStep.external`. `scripts/mutation-check.sh
-j 4` on the whole list kills 150/150 mutants by their named tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r1-comma-settle` | C/Expr | Red.commaL: the comma's sequence point does not settle its first operand's accesses | C/SemTestsR1 `seq_point_settles` | none |
| `c-r1-writeclash-settled` | C/Expr | WriteClash: a settled side effect clashes with the store (i = (i++, i) is undefined) | C/SemTestsR1 `assign_after_seq_ok` | none |
| `c-r1-conflict-settled` | C/Expr | Conflict: a settled side effect in one operand does not conflict with an unsettled access in another ((i++, 0) + i is defined) | C/SemTestsR1 `seq_sibling_conflict_ub` | none |
| `c-r1-call-settle` | C/Step | Step.retInternal: the call's sequence point does not settle its operands' accesses (i = f(i++) is undefined) | C/SemTestsR1 `call_return_settles` | none |
| `c-r1-incdec-clash` | C/Expr | Red.incDec: the update is not checked against side effects in the operand (a[a[0]++]++ is defined) | C/SemTestsR1 `incdec_clash_ub` | none |
| `c-r1-ptrincdec-clash` | C/Expr | Red.ptrIncDec: the update is not checked against side effects in the operand | C/SemTestsR1 `ptr_incdec_clash_ub` | none |
| `c-r1-compat-quals` | C/Value | qtCompat: qualifiers are ignored (const int is compatible with int) | C/SemTestsR1 `compat_semantic` | none |
| `c-r1-compat-written` | C/Value | qtCompat: the typedef name a type was written with takes part (int and I differ) | C/SemTestsR1 `compat_semantic` | none |
| `c-r1-call-identical` | C/Step | CallStep.internal: the call's function type must be identical to the definition's (typedef spellings included), not compatible | C/SemTestsR1 `call_add_enters` | none |
| `c-r1-call-frame` | C/Step | CallStep.internal: the callee runs without the caller's internal frame | C/SemTestsR1 `call_add_enters` | none |
| `c-r1-unused-decl` | C/Program | unitSyms: unused declarations are symbols of the program (extern double unused; blocks linking) | C/SemTestsR1 `unused_decl_ignored` | none |
| `c-r1-openinit-wf` | C/Step | openInit: the units need not link (Linked.WF) | C/SemTestsR1 `openInit_requires_WF` | none |
| `c-r1-ext-type` | C/Step | CallStep.external: the call's type is not checked against the declarations of the environment's function | C/SemTestsR1 `ext_call_type_ub` | none |
| `c-r1-ofabi-funptr` | C/Value | OfAbi.funPtr: a function pointer from the environment gets its provenance from the exposed objects only, so it never designates a function | C/SemTestsR1 `abi_fun_ptr_roundtrip` | none |
| `c-r1-static-addr` | C/Program | InitAddrsOK: a static address may lie a word past the end of its object (&x + 2 for int x) | C/SemTestsR1 `static_addr_out_of_bounds_ub` | none |
| `c-r1-ptradd-input` | C/Mem | Mem.PtrAdd: the operand need not be within its object, only the result | C/SemTestsR1 `ptradd_input_bound` | none |
| `c-r1-ptradd-element` | C/Mem | Mem.PtrAdd: arithmetic is bounded by one element (the alignment stands for it), so a character view of a[0] cannot reach a[1] | C/SemTestsR1 `char_view_whole_array` | none |
| `c-r1-conv-align` | C/Value | Conv.ptrToPtr: a conversion to a misaligned pointer is defined (only accesses check alignment) | C/SemTestsR1 `ptr_conv_misaligned_ub` | none |
| `c-r1-fallthrough` | C/Step | Step.nullStop: falling off a non-void function returns an indeterminate value, so returning into the caller is undefined even if the value is discarded | C/SemTestsR1 `fallthrough_unused_ok` | none |
| `c-r1-dangling-arg` | C/Step | CallStep.internal: a pointer to a dead object may be passed (only indeterminate values are checked) | C/SemTestsR1 `dangling_arg_ub` | none |
| `c-r1-init-order` | C/Step | Step.initStore: the last pending step is taken, not the first (6.7.9p19) | C/SemTestsR1 `init_list_order` | none |
| `c-r1-env-static` | C/Program | InitMem: no block beyond the units' symbols, so the environment's own static storage cannot exist at startup | C/SemTestsR1 `env_static_startup` | none |
| `c-r1-main-exit` | C/Closed | CStep.mainRet: returning from main terminates at once, with no exit processing | C/SemTestsR1 `main_return_calls_exit` | none |
| `c-r1-exit-returns` | C/Closed | CStep.step: the closing environment may return from exit | C/SemTestsR1 `exit_never_returns` | none |

### PR 10 review 2, target side

`GuardFault` now admits a refused
write only if no byte of its span is read-only, so the hunk of
`x64-fault-kind` follows its new text. `scripts/mutation-check.sh -j 4` on
the 61 blocks of `X64`, `TargetTests` and `Guard` kills 61/61.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-r2-guard-readonly` | X64 | `GuardFault`: a refused write touching read-only data counts as stack exhaustion when its first unmapped byte is in the guard | TargetTests `readOnly_write_not_guard` | none |

### PR 10 review 2, C semantics

The fixes of the second review of the C semantics (PR 10, round 2) have
their own block at the end of the list as it then was, each killed by a
definitions-only test in `VerifiedCC/C/SemTestsR2.lean`. Three earlier
hunks follow the new text: `c-callext-defined` (`CallStep.external` now
checks `ExtCallOK`), `c-r1-openinit-wf` (`openInit` checks `StartupOK`)
and `c-r1-ext-type`, which now drops the check of the declarations
against the definition's type in `ExtCallOK` (the call is checked against
that type, not against each declaration). `scripts/mutation-check.sh -j 4`
on the whole list kills 171/171 mutants by their named tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r2-and-settle` | C/Expr | Red.logAndL: a short-circuited && does not settle its left operand's accesses (x = (x++ && 1) is undefined) | C/SemTestsR2 `and_short_circuit_settles` | none |
| `c-r2-or-settle` | C/Expr | Red.logOrL: a short-circuited \|\| does not settle its left operand's accesses | C/SemTestsR2 `or_short_circuit_settles` | none |
| `c-r2-compound-read` | C/Expr | Red.compound: the read of the left operand is not in the conflict check (x += (x = 3, 4) is defined) | C/SemTestsR2 `compound_read_conflict_ub` | none |
| `c-r2-ptrcompound-read` | C/Expr | Red.ptrCompound: the read of the left operand is not in the conflict check | C/SemTestsCompoundCall `ptr_comma_compound_ub` (on a valid pointer, which `ptr_call_compound_ok` advances) | none |
| `c-r2-callin-ub-event` | C/Step | Step.callInUB: a callback whose parameters cannot be placed is undefined before its event | C/SemTestsR2 `callIn_ub_has_event` | none |
| `c-r2-static-typed` | C/Expr | InitExprsOK: the typed static initialisers are not evaluated, so (a + 3) - 2 for int a[2] is defined | C/SemTestsR2 `static_init_ops_ub` | none |
| `c-r2-decay-check` | C/Expr | Red.arrayDecay: the designator is not checked, so the decay of *p for a null p is defined | C/SemTestsR2 `null_array_decay_ub` | none |
| `c-r2-knr-entry` | C/Step | BindParams: a K&R parameter holds its promoted argument unconverted (_Bool b holds 2) | C/SemTestsR2 `knr_bool_entry` | none |
| `c-r2-knr-proto` | C/Program | Linked.WF.knrProto: a prototype need not agree with a K&R definition's parameters | C/SemTestsR2 `knr_proto_unlinkable` | none |
| `c-r2-ext-def-type` | C/Step | ExtCallOK: the call is checked against every declaration too, so a call compatible with the definition but not with a declaration is undefined | C/SemTestsR2 `ext_call_def_type_ok` | none |
| `c-r2-callin-knr` | C/Step | CallInTarget: the environment may call only prototyped definitions, not K&R ones | C/SemTestsR2 `callIn_knr_ok` | none |
| `c-r2-ptrtoint-placement` | C/Expr | RedUB.ptrToIntRange: a placement putting the address out of range is not undefined when another placement fits ((int)&x for an unrevealed x) | C/SemTestsR2 `ptrToInt_high_placement_ub` | none |
| `c-r2-local-def` | C/Program | Linked.WF.localDef: a used internal-linkage function need not be defined in its unit | C/SemTestsR2 `static_fn_undefined_unlinkable` | none |
| `c-r2-impossible-read` | C/Step | EnvViolation: a return the contract forbids is a violation even if a read in it disagrees with memory | C/SemTestsR2 `impossible_read_not_envbad` | none |
| `c-r2-idle-contract` | C/Step | Step.envIdle needs the contract's `diverge` (reverted rule; PR 21 round 2: idling is unconditional) | C/SemTestsR2 `exit_idle_stays` | none |
| `c-r2-io-output` | C/Env | EnvOps.output: an output operation is not a valid environment operation, so no I/O can be observed | C/SemTestsR2 `putchar_output_checked` | none |

### PR 10 review 3, C semantics

The fixes of the third review of the C semantics (PR 10, round 3) have
their own block at the end of the list as it then was, each killed by a
definitions-only test in `VerifiedCC/C/SemTestsR3.lean`. Six earlier
hunks follow the new text: `c-contract-extret` and `c-r2-idle-contract`
(the contracts now see the trace, `allowed log ...`, `diverge log ...`),
`c-r1-openinit-wf` (`openInit` is over a state and its trace),
`c-r1-main-exit` (`CState.run` carries the trace), `c-r2-knr-entry`
(parameters were allocated with `localKind`, removed by c17-profile PR 3c) and `c-r2-ext-def-type`
(`ExtTypeOK` takes whether the definition is old-style). The `const`
parameter test `const_param_readonly` guarded the same definition as
`c-r3-const-local` (`localKind`, removed by c17-profile PR 3c, which
retargets `c-r3-const-local` at the block's type `AllocLocals` gives).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r3-contract-log` | C/Step | ContractOK: the contracts do not see the trace before the call, so exit cannot see the handlers atexit registered | C/SemTestsR3 `exit_sees_atexit` | none |
| `c-r3-open-log` | C/Step | openLTS: a step does not extend the trace the contracts see | C/SemTestsR3 `open_step_logs` | none |
| `c-r3-closed-log` | C/Closed | CStep.step: a step of the closed program does not extend the trace the contracts see | C/SemTestsR3 `closed_step_logs` | none |
| `c-r3-addr-bound` | C/Mem | Mem.addrBound: blocks may be placed anywhere below 2^64, so (long)&x may be undefined | C/SemTestsR3 `long_ptrToInt_defined` | none |
| `c-r3-early-conflict` | C/Expr | KidsConflict: unsequenced conflicting accesses are undefined only when the node reduces, after the later calls | C/SemTestsR3 `conflict_before_calls_ub` | none |
| `c-r3-env-step` | C/Step | Step.envStep: the environment cannot make operations while a call stays pending, so the output of a function that then diverges is lost | C/SemTestsR3 `output_then_diverge` | none |
| `c-r3-env-step-bad` | C/Step | EnvViolation: an envStep the contract forbids is no violation | C/SemTestsR3 `envStep_contract_checked` | none |
| `c-r3-ext-knr` | C/Step | ExtTypeOK: a call without a prototype to an old-style definition of the environment has no exceptions of 6.5.2.2p6 (f(1u) for int f(x) int x; is undefined) | C/SemTestsR3 `ext_knr_arg_exception` | none |
| `c-r3-empty-oldstyle` | C/Program | Linked.WF.knrProto: an empty old-style definition int f() { ... } is not checked against prototypes | C/SemTestsR3 `empty_oldstyle_proto_unlinkable` | none |
| `c-r3-const-local` | C/Step | AllocLocals: an automatic object's block is untyped, so *(int *)&x = 2 for const int x is defined | C/SemTestsR3 `const_local_readonly` | none |
| `c-r3-const-init` | C/Step | Step.initV: an initialiser is a store, so a const automatic object cannot be initialised | C/SemTestsR3 `const_local_init_ok` | none |
| `c-r3-main-type` | C/Closed | MainDef: main's return type is not checked, so int *main(void) boots | C/SemTestsR3 `ptr_main_not_booted` | none |
| `c-r3-placed-ub` | C/Expr | RedUB.placed: a step that picks a placement and then computes is defined if some placement gives it a result (x += 4 overflowing for one placement of the exposed block is defined) | C/SemTestsR3 `compound_placement_ub` | none |

### Milestone 3, lane G

The open target semantics with the C events (`VerifiedCCSpec/Target/X64/Open.lean`,
docs/TARGET-SEMANTICS.md, *The open semantics with the C events*) has the
last block of the list as it then was. Each mutation breaks one rule of the boundary and
is killed by a definitions-only test in `VerifiedCC/Target/OpenTests.lean`
(on meaning: an equation evaluating to `false`, a case analysis left
open, or a step whose premise no longer holds). The run `-j 4` of the
block kills 27/27 in their named tests (lane G2, after the C semantics'
second and third reviews: the operations of `exit` and `abort`,
`envStep`, the I/O operations, and the boot of `int main(void)`; the
hunks of `open-exit-toplevel` and `open-boot-name` follow the new text). The span rules needed `byte` in
`CONT_WORDS`.

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `open-arg-width` | Target/X64/Open | abiOf: an ABI value is not the register's low bits | OpenTests `argVals_low_bits` |
| `open-extcall-width` | Target/X64/Open | Step.extCall: every argument is passed as 64 bits | OpenTests `extCall_widths` |
| `open-ret-width` | Target/X64/Open | Step.extRet: the result is all of `rax`, also for `void` | OpenTests `extRet_void` |
| `open-retout-anywhere` | Target/X64/Open | Step.retOut: return to the environment at any address | OpenTests `retOut_only_at_ra` |
| `open-callin-ra` | Target/X64/Open | Step.callIn: the return address need not be in foreign code | OpenTests `callIn_foreign_ra` |
| `open-intercept-ra` | Target/X64/Open | Intercepted: the unit may execute at the innermost return address | OpenTests `ra_intercepted` |
| `open-alloc-unmapped` | Target/X64/Open | Ops.alloc: unmapped bytes may be allocated | OpenTests `alloc_needs_mapped` |
| `open-alloc-unrecorded` | Target/X64/Open | Ops.alloc: the allocation is not recorded | OpenTests `alloc_needs_mapped` |
| `open-unrecord` | Target/X64/Open | unrecord: a free does not end the allocation | OpenTests `free_unrecords` |
| `open-private-visible` | Target/X64/Open | Private: the units' bytes are private to the environment | OpenTests `scribble_keeps_visible` |
| `open-private-heap` | Target/X64/Open | Private: live allocations are private to the environment | OpenTests `scribble_keeps_heap` |
| `open-scribble-none` | Target/X64/Open | Scribble: private bytes may not change unlisted | OpenTests `scribble_changes_private` |
| `open-exit-toplevel` | Target/X64/Open | Step.exit: only with nothing pending | OpenTests `exit_pending` |
| `open-idle-any` | Target/X64/Open | Step.envIdle: also with nothing pending | OpenTests `idle_needs_pending` |
| `open-boot-name` | Target/X64/Open | CStep.boot: the startup call's event is at address 0, not `main`'s | OpenTests `boot_of_open` (#645 PR C1; was `boot_calls_main`) |
| `open-mainret` | Target/X64/Open | CStep.mainRet: the return of `main` is not a call of `exit` | OpenTests `mainRet_exits` |
| `open-exit-returns` | Target/X64/Open | CStep.step: a call of `exit` may return | OpenTests `exit_never_returns` |
| `open-foreign-code` | Target/X64/Open | image: every text piece is foreign code | OpenTests `fixture_open_image` |
| `open-local-label` | Target/X64/Open | entriesOf: a static function's entry at its bare name | OpenTests `iface_two_units` |
| `open-ext-defined` | Target/X64/Open | extOf: a function another unit defines is foreign | OpenTests `iface_two_units` |
| `open-output-writes` | Target/X64/Open | Ops.output: an output writes its byte into memory | OpenTests `output_no_memory` |
| `open-exit-ops` | Target/X64/Open | Step.exit: the operations of `exit` are not checked against memory | OpenTests `exit_ops_checked` |
| `open-abort-ops` | Target/X64/Open | Step.abort: the operations of `abort` are not checked against memory | OpenTests `exit_ops_checked` |
| `open-envstep-any` | Target/X64/Open | Step.envStep: also with no external call pending | OpenTests `envStep_needs_pending` |
| `open-envstep-pops` | Target/X64/Open | Step.envStep: the operations end the pending call | OpenTests `envStep_stays_pending` |
| `open-boot-addr` | Target/X64/Open | CStep.boot: any entry named `main` may be booted, not the label `main` | OpenTests `boot_calls_main` |
| `open-boot-int` | Target/X64/Open | mainEntry: the booted `main` returns 64 bits, not an `int` | OpenTests `boot_calls_main` |

### PR 10 review 4, C semantics and linking

The fixes of the fourth review (PR 10, round 4), and the requests of the
bridge lanes (forbidden silent divergence, call-ins by address,
environment allocations over the units' objects), have their own block at
the end of the list as it then was, each killed by a definitions-only test in
`VerifiedCC/C/SemTestsR4.lean` (or, for linking, `Target/LinkTests.lean`).
Four earlier hunks follow the new text: `c-callin-shared` (`CallInTarget`
identifies the callee by its address), `c-r1-ext-type` (the declarations
are checked in `ExtDefOK`), `c-r1-conv-align` (a conversion from `void *`
is not checked) and `c-r2-ext-def-type` (`ExtCallOK` also asks
`ExtDefAgrees`); `exit_contract_no_idle` now shows that the only silent
step during `exit` is the violation `envIdleBad` (PR 21's second round:
now the step that keeps the call pending), and a few earlier tests
take the mutated premise either way (`first | ... | trivial`) so that
the new mutants are rejected by their own test, not before it.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r4-env-ptr-init` | C/Program | EnvBytes: a foreign static initialiser holds only integer bytes, so int (*p)(void) = f; in a foreign unit gives no callable pointer | C/SemTestsR4 `foreign_fnptr_bytes` | none |
| `c-r4-fn-ints` | C/Mem | Decode.fnInts: integer bytes read as a function pointer find objects only (as IntToPtr), so a callback the environment stored cannot be called | C/SemTestsR4 `env_callback_bytes` | none |
| `c-r4-fn-chunk` | C/Value | chunkOf: a function pointer is accessed with the object-pointer chunk | C/SemTestsR4 `env_callback_bytes` | none |
| `c-r4-ext-def-agree` | C/Step | ExtDefAgrees: the recorded calls constrain nothing, so f() and f(1) both complete | C/SemTestsR4 `ext_def_fixed` | none |
| `c-r4-ext-def-bind` | C/Step | CallStep.external: the call is not recorded for later calls | C/SemTestsR4 `ext_call_recorded` | none |
| `c-r4-pre-log` | C/Step | CallStep.external: the precondition does not see the trace, so a second exit is defined | C/SemTestsR4 `second_call_pre_ub` | none |
| `c-r4-mainret-pre` | C/Closed | CStep.mainRet: returning from main calls exit without checking its precondition | C/SemTestsR4 `main_ret_pre_checked` | none |
| `c-r4-mainret-ub` | C/Closed | CStep.mainRetUB: a failed precondition of the implicit exit is not undefined | C/SemTestsR4 `main_ret_pre_ub` | none |
| `c-r4-conflict-red` | C/Step | Step.exprStep: redexes still step in a conflicting expression | C/SemTestsR4 `conflict_only_ub` | none |
| `c-r4-conflict-call` | C/Step | Step.call: calls are still made in a conflicting expression, so a later exit ends normally | C/SemTestsR4 `conflict_only_ub` | none |
| `c-r4-char-alias` | C/Expr | Touch.Same: a byte access to a scalar is another object, so (x = 1) + (*(unsigned char *)&x = 2) is defined | C/SemTestsR4 `char_alias_conflicts` | none |
| `c-r4-char-alias-span` | C/Expr | Touch.Same: any two accesses to one block are to one scalar, so distinct array elements conflict | C/SemTestsR4 `elements_independent` | none |
| `c-r4-tentative-const` | C/Program | InitBlock.objUnit: a unit's object is untyped, so a tentative const int x; is writable | C/SemTestsR4 `tentative_const_readonly` | none |
| `c-r4-extern-const` | C/Program | InitBlock.objEnv: an object no unit defines is writable, so extern const int y; is writable | C/SemTestsWritable `objEnv_all_const` (PR 3c; `SemTestsR2`'s `objEnv_two` rejects it first otherwise) | C/SemTestsR4 `extern_const_readonly` |
| `c-r4-void-round-trip` | C/Value | Conv.ptrToPtr: a conversion from void * is checked for alignment, so a void * round trip of a misaligned int * is undefined | C/SemTestsR4 `void_ptr_round_trip` | none |
| `c-r4-env-align` | C/Program | InitBlock.objEnv: the alignment is the witness declaration's, so _Alignas(32) on another declaration is ignored | C/SemTestsR4 `env_obj_align_all_decls` | none |
| `c-r4-def-align` | C/Program | Linked.WF.alignDef: a definition less aligned than another unit's declaration links | C/SemTestsR4 `def_align_unlinkable` | none |
| `c-r4-idle-bad` | C/Step | Step.envIdleBad restored: a forbidden silent divergence is a finite violation, excusing a later return (PR 21 round 2) | C/SemTestsR2 `exit_contract_no_idle` | C/SemTestsR4 `pending_silent_step` |
| `c-r4-callin-addr` | C/Step | CallInTarget: the callee is not identified by its address, so a call-in at one static f's address may run another unit's f | C/SemTestsR4 `callIn_by_address` | none |
| `c-r4-env-alloc-overlap` | C/Mem | ValidAddr: an allocation of the environment may overlap a live revealed block of the units | C/SemTestsR4 `env_alloc_over_unit_bad` | none |
| `link-r4-no-arity` | Link | link: a foreign function our units call may have no ABI arity (it is then no external, and the call gets stuck) | C/LinkTests `no_arity_rejected` | none |

### Milestone 3, lane G3

The open target semantics after PR 10's fourth review (call-ins by
address) and lane E's findings (the environment's return addresses, the
guard size, the fit of foreign objects, old-style declarations) has the
last block of the list as it then was, each killed by a definitions-only test in
`VerifiedCC/Target/OpenTests.lean`. The hunk of `open-boot-name` follows
the new boot event (the address of `main`).

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `open-callin-addr` | Target/X64/Open | Step.callIn: the event carries address 0, not the entry's address | OpenTests `callIn_by_address` |
| `open-ra-ext` | Target/X64/Open | ForeignRet: the environment's return address may be a foreign function's address | OpenTests `callIn_ra_not_ext` |
| `open-guard-min` | Target/X64/Open | guardMin: no guard below the stack is required | OpenTests `boundary_guard` |
| `open-objs-fit` | Target/X64/Open | objsFit: a foreign object smaller than the declaration fits | OpenTests `objs_too_small` |
| `open-loaded-objs` | Target/X64/Open | LinkLoaded: the fit of the declared objects is not assumed | OpenTests `linkLoaded_objsFit` |
| `open-ext-proto` | Target/X64/Open | extOf: an old-style declaration gives a signature with no arguments | OpenTests `iface_old_decl` |
| `open-objs-none` | Target/X64/Open | ifaceOf: the declared objects are not listed | OpenTests `iface_used_decl` (since PR 21: `iface_old_decl`'s object is unused) |

### Milestone 3, lane C4: the image's area

The environment never allocates over the loaded program
(`EnvSpec.imageArea`: its stack and static storage, fixed at link time):
an allocation meeting the area is a contract violation, also over a block
of the units whose address the semantics has not revealed, and over the
stack, which the semantics does not know (docs/C-SEMANTICS.md, *The
environment*). The hunks of `c-env-alloc-unshared`, `c-contract-extret`,
`c-r2-impossible-read` and `c-r2-io-output` follow
the new argument of `Mem.EnvOps` and `Mem.EnvBadOps`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-c4-area-allocbad` | C/Env | EnvBadOps.allocBad: an allocation meeting the image's area is no contract violation | C/SemTestsR4 `env_alloc_over_unrevealed_bad` | not measured |
| `c-c4-area-envops` | C/Env | EnvOps.alloc: the environment may allocate over the image's area | C/SemTestsR4 `env_alloc_over_stack_bad` | not measured |
| `c-c4-area-step` | C/Step | EnvViolation: the environment's operations are checked without the image's area | C/SemTestsR4 `env_alloc_area_violation` | not measured |

### Milestone 3, lane A7: contracts do not see `Mem.extCalls`; milestone 14, the shared view (#237)

The precondition of a contract was first given the memory with the
record of the execution's external calls erased (`Mem.envView`). Since
#237, every external and top-level contract is given the shared view
(`Mem.sharedView`), which has no `extCalls` field, so a contract cannot
read the bookkeeping directly. A change to `Mem.sharedView` could still
make its blocks or bytes depend on the record, and then
`Mem.sharedView_extCalls` would fail to elaborate; a change to
`Mem.argView` (or `Mem.ptrView`) that did so would break
`Mem.argView_extCalls`; and
`SemTestsR4.env_view_ignores_extCalls` uses them. The A7 mutation of
`CStep.mainRet` is removed, and the one of `CallStep.external` now checks
that the precondition sees the memory after the call has shared its
arguments' blocks (docs/C-SEMANTICS.md, *External contracts*, *The shared
view*). The hunks of `c-r4-pre-log`, `c-r4-mainret-pre` and
`c-r4-mainret-ub` follow the new arguments.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-237-pre-after-share` | C/Step | CallStep.external: the precondition sees the memory before the call shares its arguments' blocks | C/SemTestsEnvMem `pre_sees_shared_buffer` | not measured |
| `c-237-callin-postop` | C/Step | EnvViolation: a call in's contract sees the memory before the event's operations | C/SemTestsEnvMem `toplevel_freed_envBad` | not measured |
| `c-237-view-private` | C/Env | Mem.shBlock?: the view has every live block with an address, private ones too | C/SemTestsEnvMem `view_hides_private` | not measured |
| `c-237-view-mask` | C/Env | Mem.sharedView: a byte with no integer value reads as 0 instead of being masked | C/SemTestsEnvMem `view_masks_undef` | not measured |
| `c-237-ptr-addr` | C/Env | Mem.ptrView: a pointer into a private block discloses its address | C/SemTestsEnvMem `view_frag_private_addr` | not measured |
| `c-237-va-bounds` | C/Env | Mem.sharedView: a variadic slot record outside its shared object is in the view | C/SemTestsEnvMem `view_va_outside` | not measured |
| `c-1072-fn-name` | C/Env | Block.shKind: a function block's name is erased from the view | C/SemTestsEnvMem `toplevel_admitted_ok` | not measured |
| `c-1072-fn-unit` | C/Env | Block.shKind: a function block's defining unit is erased from the view | C/SemTestsEnvMem `toplevel_static_unit` | not measured |
| `c-1072-va-slot-fn` | C/Env | Mem.sharedView: a variadic slot record in a function block is in the view | C/SemTestsEnvMem `view_va_function` | not measured |
| `c-1072-va-live-fn` | C/Env | Mem.sharedView: a live va_list mark in a function block is in the view | C/SemTestsEnvMem `view_va_function` | not measured |

### Milestone 3, the linked file

The ELF reader (`Target/Elf.lean`), the model of a linked file
(`Target/ImageCheck.lean`) and the read-back of our code by the asm
library's decoder and by `objdump` (`Target/Disasm.lean`) have their own
block at the end of the list as it then was, killed by `Target/ElfTests.lean` and
`Target/ImageTests.lean`. Most of those tests compare strings or parse
bytes with functions the kernel does not reduce, so they are proofs of
`True` whose `run_tac expectEq a b` fails the elaboration unless `a == b`;
`run_tac` (a tactic; the command is `run_cmd`) was in `CONT_WORDS`, the
scanner's list then (the ranges are now Lean's own, #417).
`img-subtract` changes two hunks: with only one, the mutant is
equivalent (the guard `b ≤ cur` makes `max cur b` equal to `b`).

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
224/224 killed, 405 s).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-seg-write` | Elf | File.rawSection: a section is writable only by its own flags, not its segment's PF_W | ElfTests `elf_seg_write` | none |
| `elf-seg-exec` | Elf | File.rawSection: a section is executable only by its own flags, not its segment's PF_X | ElfTests `elf_seg_exec` | none |
| `elf-pages` | Elf | Segment.pages: segments are compared by bytes, not pages, so two sharing a page load | ElfTests `elf_page_overlap` | none |
| `elf-offset` | Elf | File.rawSection: a section's file offset is not checked against its segment's mapping | ElfTests `elf_offset` | none |
| `elf-nobits` | Elf | File.rawSection: a SHT_NOBITS section may lie in its segment's file part | ElfTests `elf_nobits_in_file` | none |
| `elf-interp` | Elf | File.isDynamic: a program interpreter alone does not make the file dynamic, so it is read as static (lane D; before it, File.staticErrors refused every interpreter) | ElfTests `elf_interp` | none |
| `elf-locals` | Elf | File.rawSymbols: local symbols are taken as the image's global symbols | ElfTests `elf_ok_syms` | none |
| `img-reloc-got` | ImageCheck | staticRelocTypes: R_X86_64_GOTPCREL is taken as a static relocation | ImageTests `reloc_gotpcrel` | none |
| `img-subtract` | ImageCheck | subtract: a piece inside an earlier one moves the cursor back, so foreign pieces overlap ours | ImageTests `subtract_nested` | none |
| `img-place-ambiguous` | ImageCheck | place: an anchor naming several symbols of the image is placed at the first | ImageTests `place_ambiguous` | none |
| `dis-decode-cmp` | Disasm | decodeErrors: the decoder's instruction is not compared with the model's | ImageTests `decode_wrong_reg` | none |
| `dis-decode-len` | Disasm | decodeErrors: the decoder's length is not compared with the layout's | ImageTests `decode_short` | none |
| `dis-objdump-missing` | Disasm | disasmErrors: an instruction objdump does not start is accepted | ImageTests `disasm_missing` | none |
| `dis-objdump-text` | Disasm | disasmErrors: objdump's text is not compared with the model's instruction | ImageTests `disasm_wrong_mnem` | none |

PR 18's first review adds the blocks below (a second list at the very
end) and updates five hunks of the block above to the changed code:
`elf-seg-write` and `elf-seg-exec` now replace the segment's permission
by the section's (the view is the segment's), and `dis-objdump-missing`
and `dis-objdump-text` follow the rows that keep their bytes and section.
`dis-objdump-len` is removed: comparing the row's bytes with the image's
`n` bytes compares its length too, so a separate length check is
redundant and its mutant equivalent (`disasm_long` is now killed by the
bytes comparison, `dis-objdump-bytes`). Mutants of `boundaryProblems`,
`segmentProblems` and `entryProblems` are not listed: the theorems
`boundaryProblems_nil`, `segmentProblems_nil` and `entryProblems_nil` in
the same file reject each of them (a dropped condition makes the stated
fact false), before the regression tests `boundary_*`,
`segment_in_code` and `entry_*` run.

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
237/237 killed, about 460 s). `chk-cover` drops the coverage of the interval form of
`pieceOk`; the coverage and per-section conditions of `pieceMapped` and
`bssOk` are not listed, as `check_initMem` (through `pieceMapped_spec`
and `bssOk_spec`) rejects their mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-perm-exec` | Elf | File.rawSection: an SHF_EXECINSTR section may lie in a segment without PF_X | ElfTests `elf_seg_perm` | none |
| `elf-perm-write` | Elf | File.rawSection: an SHF_WRITE section may lie in a segment without PF_W | ElfTests `elf_seg_perm` | none |
| `elf-perm-read` | Elf | File.rawSection: a section may lie in a segment without PF_R | ElfTests `elf_seg_perm` | none |
| `elf-entry` | Elf | File.toRawImage: the entry point need not be in an executable section | ElfTests `elf_entry` | none |
| `elf-page` | Elf | parseSegment: p_vaddr and p_offset need be congruent only modulo p_align, not the page | ElfTests `seg_page` | none |
| `elf-align-pow2` | Elf | parseSegment: p_align need not be a power of two | ElfTests `seg_align_pow2` | none |
| `elf-shndx` | Elf | parseSymbols: a symbol's ordinary section index may be past the section table | ElfTests `elf_shndx` | none |
| `elf-reloc-section` | Elf | parseRelocs: a relocation's address need not be in the section sh_info names | ElfTests `reloc_in_section` | none |
| `chk-cover` | LinkCheck | pieceOk: a piece need not be covered by sections, only every section meeting it of its kind | LinkTests `check_uncovered_code` | none |
| `img-anchor-weak` | ImageCheck | place: a weak symbol of the unit may be an anchor | ImageTests `place_weak_anchor` | none |
| `img-anchor-binding` | ImageCheck | place: a local anchor may match a global symbol of its name | ImageTests `place_local` | none |
| `img-symtype-object` | ImageCheck | symTypeProblems: an object of ours may have any ELF type (STT_NOTYPE) | ImageTests `symtype_object` | none |
| `dis-objdump-section` | Disasm | disasmErrors: objdump's rows of every section at the address are read, not the image's section's | ImageTests `disasm_other_section` | none |
| `dis-objdump-bytes` | Disasm | disasmErrors: objdump's bytes are not compared with the image's | ImageTests `disasm_wrong_bytes` | none |

PR 18's second review adds the blocks below, and `img-anchor-binding`
follows the exact binding test (`s.bind == bind`). Mutants of
`exportProblems`, `fetchOk` and of the writable-segment condition of
`segmentProblems` are not listed: `exportProblems_nil`, `fetchOk_spec`
and `segmentProblems_nil` reject them (the regression tests
`export_fetch` and `segment_wx_in_code` stay). The driver's `LC_ALL=C`
for `objdump` is checked by `tests/link-image.sh` only (a French locale).

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
247/247 killed, about 470 s).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-ro-tail` | Elf | File.staticErrors: a segment that is not writable may have a zero-filled tail | ElfTests `elf_ro_tail` | none |
| `elf-canonical` | Elf | parseSegment: a loadable segment may end above 2^47 | ElfTests `seg_canonical` | none |
| `elf-dup-section` | Elf | File.rawSections: a checked section may share its name with another section | ElfTests `elf_dup_section` | none |
| `elf-str-end` | Elf | str: a string may run past the end of its table | ElfTests `str_unterminated` | none |
| `elf-reloc-compressed` | Elf | parseRelocs: a relocation of a section that is not allocated (compressed, or at an address) is checked against the section's address range (third review's hunk) | ElfTests `reloc_compressed` | none |
| `img-anchor-section` | ImageCheck | place: an anchor's piece need not be inside the allocated section its symbol indexes | ImageTests `place_section_binding` | none |
| `img-anchor-bind-exact` | ImageCheck | place: a local anchor may match any binding but STB_GLOBAL (weak, GNU unique) | ImageTests `place_section_binding` | none |
| `img-foreign-conflict` | ImageCheck | foreignConflicts: two arities for one foreign function are accepted | ImageTests `foreign_conflict` | none |
| `img-contract` | ImageCheck | contractProblems: our units may refer to a foreign code label without a contract | ImageTests `contract_needed` | none |
| `dis-dashdash` | Disasm | listingArgs: no -- before the file, so a name starting with - is an option | ImageTests `listing_dashdash` | none |

PR 18's third review adds the blocks below. `elf-reloc-compressed`
follows the changed relocation check (a section that is not allocated is
not checked at all), and `dis-objdump-text` the read-back that now also
reads `objdump`'s prefixes. Mutants of `roSegmentProblems`, like those of
`segmentProblems`, are not listed: `roSegmentProblems_nil` (part of
`checkFile_nil`) rejects them before the regression test
`segment_in_rodata` runs; likewise `fetchOk_spec` for the erased-label
case of `fetchOk`, except the mutant `img-fetch-erased`, which keeps the
proof valid (a stricter `fetchOk`) and fails the test.

Run of 2026-12-13 (`scripts/mutation_check.py -j 4`, the whole list:
258/258 killed, about 460 s). The page-granularity case of the read-only
range moved to `ElfTests.ro_segment_page`, so that `elf-pages` still
fails in `ElfTests` (`elf_page_overlap`) and not first in `ImageTests`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `link-r5-mentions` | Link | link: noArity looks only at the names a unit leaves undefined, not a call of its own weak function | LinkTests `weak_self_call_no_arity` | none |
| `img-contract-mentions` | ImageCheck | contractProblems: only the names a unit leaves undefined need a contract | ImageTests `contract_weak_self` | none |
| `elf-phnum-cap` | Elf | File.staticErrors: a program-header table of up to 64 KiB (more than the page Linux loads) is accepted | ElfTests `elf_phnum` | none |
| `elf-phnum-zero` | Elf | File.staticErrors: an executable with no program headers is accepted | ElfTests `elf_phnum` | none |
| `img-reloc-by-address` | ImageCheck | relocProblems: only relocations whose section is allocated are read, so one naming another is lost | ImageTests `reloc_by_address` | none |
| `elf-bss-offset` | Elf | parseSegment: a segment with no file contents must have its offset inside the file | ElfTests `seg_bss_offset` | none |
| `elf-section-overlap` | Elf | File.sectionOverlapErrors: overlapping allocated sections are copied before the overlap is found | ElfTests `elf_section_overlap` | none |
| `dis-prefixes` | Disasm | prefixesOk: objdump may print a prefix the model's instruction does not have | ImageTests `disasm_prefix` | none |
| `dis-prefixes-twice` | Disasm | prefixesOk: objdump may print an allowed prefix twice | ImageTests `prefixes_flags` | none |
| `img-fetch-erased` | ImageCheck | fetchOk: the empty data of an erased weak label at an export's address makes it unfetchable | ImageTests `export_erased_alias` | none |
| `img-loader-start` | ImageCheck | loaderProblems: the loader-only check does not check the startup symbol | ElfTests `loader_only` | none |

PR 18's fourth review adds the blocks below, and `dis-dashdash` follows
the changed argument (the `./` for a name starting with `@`). The
string-table name cache of `parseSymbols` has no block: it changes no
result, only the memory used. The weak-tie and callee checks inside
`model` (the calls of `weakTies` and `foreignCodeLabels`) are covered by
`tests/link-image.sh` only (`wfn-weak.s` linked first, `wfn-data.s`),
since no Lean test builds a model from a file.

Run of 2026-12-13 (`scripts/mutation_check.py -j 4`, the whole list:
269/269 killed, about 530 s).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `img-call-target` | ImageCheck | callTargetProblems: a branch to any address with a value passes, a foreign data object's included | ImageTests `call_target` | none |
| `img-call-target-ext` | ImageCheck | callTargetProblems: a branch to a declared foreign function is refused | ImageTests `call_target` | none |
| `img-branch-targets` | ImageCheck | branchTargets: a call's or jmp's .rel operand is not a branch target | ImageTests `call_target` | none |
| `img-callee-contract` | ImageCheck | foreignCodeLabels: a foreign callee outside code needs no contract | ImageTests `contract_callee_data` | none |
| `img-weak-tie` | ImageCheck | weakTies: a weak definition of ours losing to a weak foreign one passes | ImageTests `weak_tie` | none |
| `img-weak-tie-strong` | ImageCheck | weakTies: a weak definition of ours losing to a strong foreign one is refused too | ImageTests `weak_tie` | none |
| `elf-xnum` | Elf | File.staticErrors: e_phnum = PN_XNUM, with the count in section 0, is accepted | ElfTests `elf_xnum` | none |
| `elf-xnum-flag` | Elf | parseHeader: PN_XNUM is not recorded once the count is read from section 0 | ElfTests `elf_xnum` | none |
| `dis-nop-xchg` | Disasm | nopXchgOk: objdump's xchg of two different registers passes as the model's two-byte nop | ImageTests `nop_xchg` | none |
| `img-symtype-winner` | ImageCheck | symTypeProblems: the first definition of a name is compared, not the link model's winner | ImageTests `symtype_shared_addr` | none |
| `dis-at-path` | Disasm | listingArgs: an image name starting with @ is passed as is (objdump reads a response file) | ImageTests `listing_at` | none |

PR 18's fifth review adds the blocks below. `img-call-target`,
`img-call-target-ext`, `dis-nop-xchg` and `img-reloc-by-address` follow the changed definitions
(the resolved destinations; the one `xchg %ax,%ax` rendering), and
`img-symtype-winner` now replaces the link model's winner by the first
definition of the name, killed by `symtype_shared_addr`. The call of
`relocOverlapErrors` in `Elf.parse` has no block: it is covered by
`tests/link-image.sh` only (`reldup`, also with `--loader-only`), since
no Lean test builds a file with relocation tables.

Run of 2026-12-13 (`scripts/mutation_check.py -j 4`, the whole list:
285/285 killed, about 580 s; `img-reloc-by-address`, which first did not apply, was updated and rerun alone, killed).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `img-call-dest-label` | ImageCheck | branchDests: a call's or jmp's destination is its operand's label's address, not the operand's value | ImageTests `call_dest` | none |
| `img-const-add` | ImageCheck | constValue: the right operand of an addition (helper+1's addend) is dropped | ImageTests `call_dest` | none |
| `img-call-dest-none` | ImageCheck | callTargetProblems: a branch whose destination has no value passes | ImageTests `call_dest` | none |
| `img-jcc-dest` | ImageCheck | branchDests: a jcc's or jrcxz's destination is not checked | ImageTests `call_dest` | none |
| `dis-nop-xchg-self` | Disasm | nopXchgOk: any self-exchange (xchg %ecx,%ecx, no nop) passes as the model's two-byte nop | ImageTests `nop_xchg_self` | none |
| `dis-nop-xchg-len` | Disasm | nopXchgOk: xchg %ax,%ax passes for a nop of any length | ImageTests `nop_xchg_self` | none |
| `elf-reloc-overlap` | Elf | relocOverlapErrors: overlapping relocation tables are accepted | ElfTests `reloc_overlap` | none |
| `elf-reloc-overlap-empty` | Elf | relocOverlapErrors: an empty relocation table inside another is refused | ElfTests `reloc_overlap` | none |
| `img-unloaded-relocs` | ImageCheck | relocProblems: a debug section's relocations at our addresses are read as ours | ImageTests `reloc_unloaded` | none |
| `img-unloaded-name` | ImageCheck | unloadedRelocs: a relocation section of another name naming a debug section is left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-alloc` | ImageCheck | unloadedRelocs: the relocations of an allocated section of the right name are left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-null` | ImageCheck | unloadedRelocs: a relocation section naming an SHT_NULL section is left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-range` | ImageCheck | unloadedRelocs: a relocation outside its debug section's addresses is left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-compressed` | ImageCheck | unloadedRelocs: a compressed debug section's relocations are checked against its compressed size | ImageTests `reloc_unloaded` | none |
| `img-symtype-foreign-winner` | ImageCheck | symTypeProblems: a name a foreign definition wins is checked against our losing declaration | ImageTests `symtype_object` | none |
| `elf-dup-seen` | Elf | File.rawSymbols: the names seen are not recorded, so a duplicate global symbol passes | ElfTests `elf_dup_global` | none |

### PR 15 review 1, first-slice intake

The first mutations of the intake (`VerifiedCCSpec/Frontend/Slice.lean`),
killed by kernel-checked tests on hand-built programs in
`tests/lean/IntakeTests.lean` (module `IntakeTests` of the `Tests`
library: `module_of` names the modules under `tests/lean/` from there).
The `#guard` tests of the same file, which elaborate C text, repeat the
cases through the frontend.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-r1-range` | Frontend/Slice | Slice.checkLocal: a GNU range temporary __range.N is in the slice, so a read of it may precede its assignment | IntakeTests `range_temp_rejected` | none |
| `s1-r1-range-source` | Frontend/Slice | Slice.isRangeTemp: a user's shadowed __range (renamed __range.N) is taken for a temporary | IntakeTests `user_range_name_accepted` | none |
| `s1-r1-fun-align` | Frontend/Slice | Slice.checkFunction: GNU aligned(N) is rejected on a declaration only, not on a defined function | IntakeTests `fun_align_rejected` | none |
| `s1-r1-prune-none` | Frontend/Slice | Slice.prune: nothing is removed, so an unused <math.h> helper rejects the unit | IntakeTests `unused_helper_pruned` | none |
| `s1-r1-prune-used` | Frontend/Slice | Slice.prune: a used header helper is removed too, so its use is not checked | IntakeTests `used_helper_kept` | none |
| `s1-r1-prune-transitive` | Frontend/Slice | Slice.reachable: only the helpers the unit's own definitions name are kept, not those they reach through other helpers | IntakeTests `helper_via_helper_kept` | none |
| `s1-r1-prune-provenance` | Frontend/Slice | Slice.funPrunable: any unused static definition is removed, the user's own included | IntakeTests `user_static_checked` | none |
| `s1-r1-prune-linkage` | Frontend/Slice | Slice.funPrunable: an unused header definition with external linkage is removed | IntakeTests `external_header_def_checked` | none |

The driver's refusal of `-D`/`-U` of the frontend's feature macros
(`Driver.reservedMacroArg?`) is not a trusted definition and its string
functions do not reduce in the kernel; it is tested by `#guard`s in
`tests/lean/DriverTests.lean` and by `tests/run.sh`.

### Integration round 2, the loaded image's footprint

The footprint the main statements ask the environment's image area to
cover (decision 12, `Target/X64/Open.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `open-footprint-red` | Target/X64/Open | Open.footprint: the 16 bytes below the stack are not in the footprint | OpenTests `footprint_below_stack` | not measured |
| `open-footprint-code` | Target/X64/Open | Open.footprint: the `.text` hull is not in the footprint | OpenTests `footprint_code` | not measured |

### #645 PR C2b-ii, a shared object's footprint

The stack part of the footprint: an executable's is `[stackLo - 16,
top)`, the stack and the 16 bytes below it; a shared object's
`[stackLo - 16, stackLo)`, those 16 bytes alone (`Link.Linked.profile`,
`Target/X64/Open.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c2b-footprint-lib-stack` | Target/X64/Open | Open.footprint: the shared object's footprint keeps its whole stack | OpenTests `footprint_lib_stack` | not measured |
| `c2b-footprint-exe-stack` | Target/X64/Open | Open.footprint: the executable's footprint drops its stack | OpenTests `footprint_exe_stack` | not measured |
| `c2b-link-profile` | Target/X64/Link | link: a shared object's link records `.exe` | LinkTests `link_records_profile` | not measured |
| `c2b-single-profile` | Target/X64/Link | Linked.single: the single-unit link records `.lib` | LinkTests `single_records_exe` | not measured |

## Milestone 3, lane A15: the facts of the first slice

Every object of the startup memory has a positive size
(C17 6.2.6.1p2): the environment's own static storage (`EnvStatic`) and
its external objects (`InitBlock.objEnv`), and, by `Typed`, the units'
objects (C17 6.7.6.2p1: `int a[0]` is a constraint violation).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-env-static-size` | C/Program | EnvStatic: the environment's own static storage may have size 0 | C/SemTestsR1 `env_static_zero_size` | Proof/Lower/SliceFacts |
| `typed1-global-size` | Frontend/Typed | Typed.check: a global needs only a size, so `int a[0]` is accepted | IR/Lc/LowerTests `typed_global_size` | Proof/Lower/SliceFacts |

## Milestone 3, integration J: prototyped declarations and calls

`Lc.CallStep.external` checks a call's signature against every
declaration of the callee in the units (`Lc.ExtSigOK`, lane E6). C's
check of the call (`C.ExtCallOK`) implies it for prototyped types only
(`Proof.Common.extSigOK_of_extCallOK`), so `Typed` asks every function
type of the slice to be prototyped (`funTypeOk`, also a call's type) and
every declaration the unit uses (`check`), as `Slice.checkFunType` does;
`Proof.Lower.decls_proto` gives the lowered declarations' premise.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-decl-proto` | Frontend/Typed | check: a used declaration need not be prototyped or without a parameter list | IR/Lc/LowerTests `typed_decl_proto` | Proof/Lower/Syms |
| `typed1-funtype-proto` | Frontend/Typed | funTypeOk: a function type need not be prototyped | IR/Lc/LowerTests `typed_funType_proto` | Proof/Lower/SimCall (after the E6 thread) |

### Integration round 3, the foreign definitions of the declarations

The link-time check of the open loader assumption (`Open.declsFit`,
`Target/X64/Open.lean`), killed by `decide` tests on a hand-built linked
program (`declsL`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `decls-align` | Target/X64/Open | declsFit: a declared object's address need not be a multiple of its alignment | OpenTests `decls_misaligned` | not measured |
| `decls-size` | Target/X64/Open | declsFit: a declared object need only start inside a foreign piece | OpenTests `decls_too_large` | not measured |
| `decls-kind` | Target/X64/Open | declsFit: a declared object may lie in foreign code | OpenTests `decls_in_text` | not measured |
| `decls-func` | Target/X64/Open | declsFit: a declared object's symbol may be a function | OpenTests `decls_func_symbol` | not measured |
| `decls-disjoint` | Target/X64/Open | declsFit: two declared objects may overlap | OpenTests `decls_overlap` | not measured |
| `decls-extern` | Target/X64/Open | declsFit: an external may lie outside foreign code | OpenTests `decls_extern_not_text` | not measured |
| `decls-ext` | Target/X64/Open | declsFit: only the externals, not the interface's declared foreign functions, must lie in foreign code | OpenTests `decls_ext_not_text` | not measured |
| `decls-loaded` | Target/X64/Open | LinkLoaded: the placement of the declarations' foreign definitions is not assumed | OpenTests `linkLoaded_declsFit` | not measured |

### Integration round 3, the pieces apart from the stack

The loader assumption of a linked program (`Link.LinkLoaded.pieces`,
`Target/X64/Link.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `link-pieces-zero` | Target/X64/Link | LinkLoaded.pieces: a piece may lie at address 0 | LinkTests `atZero_not_loaded` | not measured |
| `link-pieces-stack` | Target/X64/Link | LinkLoaded.pieces: a piece may overlap the stack | LinkTests `onStack_not_loaded` | not measured |

### Integration round 3, the stack's alignment

The loader assumption's stack alignment (`X64.Loaded.stackAlign`,
`Target/X64/Machine.lean`: the psABI's page size and process-entry `%rsp`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `loaded-top-align8` | Target/X64/Machine | Loaded.stackAlign: `top` need only be 8-byte aligned | Spike/TargetTests `unaligned_stack_not_loaded` | not measured |
| `loaded-lo-align8` | Target/X64/Machine | Loaded.stackAlign: `stackLo` need only be 8-byte aligned | Spike/TargetTests `unaligned_stackLo_not_loaded` | not measured |

### Integration round 3: aligned sections in the link premise

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `main-bases-aligned` | VerifiedCCSpec/Correctness | LinkedFrom: a section may be placed off its alignment | Main/Compose `linkedFromObj_of` | not measured |
| `linkcheck-align-unchecked` | Target/LinkCheck | alignErrors: a misaligned section passes | Target/LinkTests `misaligned_section_rejected` | not measured |

### Integration round 3: the interface intercepts only used, callable functions

The interface's foreign functions (`Open.extOf`, `Target/X64/Open.lean`):
only used declarations with at most six parameters, so the loader
assumption `Boundary.arity` is not vacuous for an unused header
declaration.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `extof-unused` | Target/X64/Open | extOf: an unused declaration is intercepted | Target/OpenTests `iface_two_units` | not measured |
| `extof-arity` | Target/X64/Open | extOf: a declaration with more than six parameters is intercepted | Target/OpenTests `iface_seven_params` | not measured |

The first-slice intake's rule that a function with internal linkage is
defined in its unit (`Slice.checkStaticDecl`, C17 6.9p3; integration
round 3).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-static-decl` | Frontend/Slice | Slice.checkStaticDecl: a static function declared and never defined is accepted | IntakeTests `static_undefined_rejected` | tests/intake `reject/staticdecl.c` (not measured) |

Lane E7: `Emit.symName` names a symbol of internal linkage only if its
unit defines the label (5fc22a0).

## Milestone 3, integration J: the linked-image check passes `writable`

`ImageCheck.place` (and `CompiledUnit.toProgram`) give each of our units'
components its `writable` objects (`CompiledUnit.writable`), so the link
model's `LinkError.readOnlyObject` (lane E6, mutation
`link-e6-readonly-object`) applies to a checked file. That plumbing has
no block: it is covered by `tests/link-image.sh` only (`roMain` against a
foreign `.rodata` `y` passes, `rwMain` is rejected with
`readOnlyObject "y"`), since no Lean test builds a linked file. The
compiled unit's side (`Obj.component`'s writable list) has a block
since PR 21's first review (below).

Lane E6 per loaded object (B(iv)a): mutation `link-roobj-one-hull`
(VerifiedCCSpec/Target/X64/Link.lean, `Linked.readOnlyObjects` against
one `.rodata` hull over all loaded objects) is killed by LinkTests
`two_object_writable_links`.

## Milestone 3, lane A22: a call's type is its callee's declaration's

`Typed` asks a call's function type to be compatible with the unit's
declaration of the callee (`Typed.calleeCompat`; C17 6.5.2.2p2, p9 and
6.7.6.3p15), so that the signature the lowering gives a direct call
(`sigOf?` of `Slice.callType` of the call's type) is that of the callee's
lowered declaration, or extends its parameters for a variadic one (emission's `callDeclared`, `IfaceMx.callDecl`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-callee-compat` | Frontend/Typed | calleeCompat: any declaration of the callee is accepted | IR/Lc/LowerTests `typed_callee_compat` | not measured |

The lowered unit's globals are the objects it defines, or declares and
uses (`Lower.unit`, as `unitRefs` and `decls`): an unused declaration is
no symbol of the linked program, so `C.Linked.WF` (its compatible types,
its definition in its unit for internal linkage) says nothing of it, and
`IfaceMx.sameSize` and `objLocalDef` would not hold of it.

Emission checks that a direct call of an external function the unit does
not define has a declaration of the call's widths, or, for a variadic
declaration, whose parameters' widths start the call's, with the
call's result width (`callDeclared` in
`unitChecks`, internal error otherwise, owed by `Emit.total`; true of
the lowering since `Typed.calleeCompat`), which `IfaceMx.callDecl`
takes.

### Milestone 3, StartBlocksPiece: used declarations are of the slice

`Typed.usedDeclsOk` (an intake rule) asks every function declaration a
unit uses (`C.usedSyms`) and does not define to have a function type of
a signature of the slice (`Typed.sliceSig`), so that `Lower.unit` keeps it in `decls`
and the startup block of a function the environment defines is a
declaration of the lowered units (`Bridge.StartBlock.size`, `func`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-used-decl-slice` | Frontend/Typed | usedDeclsOk: a used declaration may have any type | IR/Lc/LowerTests `typed_usedDecl_slice` | |

`Bounds` asks every global of a unit, declarations included and used or
not, to have a positive power-of-two alignment (`Bounds.alignPow2`,
`bounds.align`; C17 6.2.8p4, so no valid program is rejected; moved from
`Typed` in PR 21's fourth review, as the frontend's `WellTyped` does not
state it): the startup block of an object
the units only declare has an alignment every declaration's divides
(`C.InitBlock.objEnv`), the largest of them.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-align-pow2` | Frontend/Bounds | checkAlign: any alignment passes | IR/Lc/LowerTests `typed_align_pow2` | not measured |
## PR 21, round 1: `Typed`'s sizes are those of the kept objects

`Typed.check` asks a type of positive size only of the objects a unit
defines, or declares and uses (`C.usedSyms`, as `Lower.unit` keeps
them): an unused declaration is not lowered, and gets no startup block
when no other verified unit contributes its symbol, so
`extern long double unused;` (`extern double unused;` before the floats slice gave
`double` a size) or `extern int unused[];` declared and never used does not stop
compilation (`tests/intake/accept/unused-ldouble.c`,
`unused-incomplete.c`, compiled by `Compile.PipelineTests`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-size-all-globals` | Frontend/Typed | Typed.check: every global needs a positive size | IR/Lc/LowerTests `typed_unused_decl_unsized` | Compile/PipelineTests (the `unused-*.c` sources; not measured) |

## PR 21, round 1: the environment's objects are the live symbols'

`Open.objsOf` lists the declarations (external linkage, no definition)
of a symbol of the linked program (`C.Linked.syms`: some unit declares
it and uses it), every declaration of it, used in its own unit or not,
as `C.InitBlock.objEnv` asks of the environment's block; an object only
declared, used by no unit, is not listed, so a normal link does not
fail `declsFit` on it (as `extOf` intercepts used declarations only).
The declarations of such an object that have no size (unused ones, as
of an incomplete structure type) give their alignments (`Iface.objAligns`,
`Open.objAlignsOf`), which `declsFit` checks against the object's
address: `objEnv` aligns the block to every declaration's alignment.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `objsof-unused-decl` | Target/X64/Open | objsOf: an unused declaration is listed | Target/OpenTests `iface_old_decl` | not measured |
| `declsfit-objaligns` | Target/X64/Open | declsFit: `objAligns` is not checked against the address | Target/OpenTests `decls_incomplete_misaligned` | not measured |
| `ifaceof-objaligns` | Target/X64/Open | ifaceOf: `objAligns := []` | Target/OpenTests `iface_incomplete_align` | not measured |

## PR 21, round 1: the compiled unit's writable objects reach the link

`tests/link-image/rw-main.c` compiled by `compileUnit` lists `y` in
`Obj.writable`, and its `Obj.component` linked with a foreign `.rodata`
`y` fails with `readOnlyObject "y"`, with a foreign `.data` `y` links
(`Compile/LinkPipelineTests.lean`); `tests/link-image.sh` runs the same
source end to end (`lean-cc --emit-c-unit`, `--check-image --c-unit`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `obj-component-writable` | Backend/X64/Obj | Obj.component: `writable := []` | Compile/LinkPipelineTests `rw_main_writable_link` | tests/link-image.sh (not measured) |

## PR 21, round 1: our pieces' alignment on the delivery path

`ImageCheck.model` runs `LinkCheck.alignErrors` on `placements`, which
checks that the base the image places each of our units' pieces at is a
multiple of the piece's alignment (`UnitPiece.align`). `tests/link-image.sh` refuses `alignedData` (a piece
needing 64, printed without an alignment, after `odd.s`'s byte) with
`ImageError.misaligned`, and passes the compiled `aligned-data.c` there.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagecheck-no-align` | Target/ImageCheck | model: no `alignErrors` of `placements` | Target/ImageTests `model_piece_align` | tests/link-image.sh (not measured) |

## Lane T: large frame offsets through `ldImm`

`ldRsp`, `stRsp` and `leaRsp` load an offset that does not fit 32 bits
with `ldImm`, whose second form (`mov R, ~v; not R`) prints `2 ^ 63`
(`Int64.minValue`, which the asm library cannot print). Frames of any
size, `2 ^ 64` and above included (offsets modulo `2 ^ 64`), so emit
code the checker accepts, and `NamesOk` bounds no frame and no immediate.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `frame-ldrsp-movimm` | Backend/X64/Frame | retired (PR #66): lean-verified-asm 076f3f98 prints `2^63`, so one `movImm` is valid | — | — |
| `frame-strsp-movimm` | Backend/X64/Frame | retired (PR #66): as above | — | — |

## Lane T: the source limits of totality (`Names`, `Bounds`, static functions)

`Main.TotalIntakeStatement` asks that every unit of the intake that is
within the first slice's symbol names (`Frontend.Names`) and bounds
(`Frontend.Bounds`) compiles. `Names` rejects a symbol of the unit (an
object or function it defines, or declares and uses, or a symbol an
initialiser takes the address of other than the unit's string literals'
`.str.owner.N`, which `Slice.stringsOk` checks) that is not
an ASCII identifier (or a block-scope static's `name.owner.N`, `name` an
ASCII identifier `Names.nameOk` takes, not `str`), `_GLOBAL_OFFSET_TABLE_` or `__vcc_…` (C17 7.1.3
reserves both; an `__asm__` label is outside C17), and two entities of
the unit with one symbol. `Bounds` rejects an object of the unit of
`2 ^ 62` bytes or more, by type or by initialiser. Unused declarations
are no symbols or objects of the unit and are not checked. The slice
rejects every used static function without a body (one in `C.usedSyms`
of the checked unit), whatever its `definition` field says.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-static-bodyless` | Frontend/Slice | checkStaticDecl: only a static function with `definition = .none` and no body is rejected | IntakeTests `static_bodyless_rejected` | not measured |
| `names1-reserved` | Frontend/Names | nameOk: `_GLOBAL_OFFSET_TABLE_` accepted | IntakeTests `names_got_rejected` | not measured |
| `names1-ident` | Frontend/Names | nameOk: any label accepted | IntakeTests `names_label_rejected` | not measured |
| `names1-prefix` | Frontend/Names | nameOk: `__vcc_…` accepted | IntakeTests `names_vcc_rejected` | not measured |
| `names1-distinct` | Frontend/Names | check: no distinctness rejection | IntakeTests `names_distinct_rejected` | not measured |
| `names1-init` | Frontend/Names | names: initialisers' address symbols not checked | IntakeTests `names_init_rejected` | not measured |
| `names1-kept` | Frontend/Names | keptFunctions: every function checked | IntakeTests `names_unused_decl_accepted` | not measured |
| `names2-str` | Frontend/Names | blockStatic: `str` taken | IntakeTests `names_block_static_rejected` | not measured |
| `names2-linkage` | Frontend/Names | blockStatic: any linkage | IntakeTests `names_block_static_rejected` | not measured |
| `names2-status` | Frontend/Names | blockStatic: any status | IntakeTests `names_block_static_rejected` | not measured |
| `names2-decl` | Frontend/Names | blockStatic: any declarations | IntakeTests `names_block_static_rejected` | not measured |
| `names2-number` | Frontend/Names | numbered: any suffix, not an owner, a dot and a number | IntakeTests `names_block_static_rejected` | not measured |
| `names2-prefix` | Frontend/Names | numbered: any prefix | IntakeTests `names_block_static_rejected` | not measured |
| `names2-symok` | Frontend/Names | symOk: statics refused | IntakeTests `names_block_static_accepted` | not measured |
| `bounds1-size` | Frontend/Bounds | maxObjSize: `2 ^ 62 + 1` | IntakeTests `bounds_size_rejected` | not measured |
| `bounds1-init` | Frontend/Bounds | checkGlobal: initialiser length not bounded | IntakeTests `bounds_init_rejected` | not measured |
| `bounds1-kept` | Frontend/Bounds | checkGlobal: unused declarations bounded | IntakeTests `bounds_unused_decl_accepted` | not measured |
| `bounds1-used-decl` | Frontend/Bounds | check: a used declaration never called is not bounded | IntakeTests `bounds_used_decl_rejected` | not measured |
| `bounds-params-up` | Frontend/Bounds | maxParams: `Slice.maxCallArgs + 1` (23 parameters accepted) | IntakeTests `bounds_used_decl_rejected` | not measured |
| `bounds-params-down` | Frontend/Bounds | maxParams: `Slice.maxCallArgs - 1` (22 parameters refused) | IntakeTests `bounds_used_decl22_accepted` | not measured |
| `s1-nolink-bodyless` | Frontend/Slice | checkStaticDecl: only internal linkage, not no linkage (C17 6.2.2) | IntakeTests `nolink_bodyless_rejected` | not measured |

## PR 21, round 2: idling during an external call is unconditional

`C.Step.envIdle` needs no permission of the
call's contract, and `envIdleBad` is gone: a finite step to `envWrong`
at a pending call let the source excuse every continuation of the trace,
a return the environment then makes included. A forbidden infinite idle
is the source's silent divergence, which permits only a silently
diverging target (`SemTestsR4.forbidden_idle_immediate_return`). The
earlier blocks `c-r2-idle-contract` (now: idling needs `diverge`) and
`c-r4-idle-bad` (now: `envIdleBad` restored) are rewritten in place.

## PR 21, round 2: the statements' initial states match the loaded image

The statements choose the source's initial state among `Main.ImageStart`
(`C.openInit` with a startup memory matching the image, `Main.ImageMem`),
and the safe-program corollary asks safety of those only. The startup
memory `SemTestsR1.mE`, with a block of the environment's own static
storage, is a `C.InitMem` but no `ImageMem` (`tests/lean/ImageStartTests.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagemem-envstatic` | VerifiedCCSpec/Correctness | ImageMem: `m.next = statics.length` dropped | tests/lean/ImageStartTests `env_static_not_image` | statement-deps (golden) |

## Ledger decision 49:d: the static objects, all of them placed at their labels

The source's static objects (`C.Linked.statics`: the symbols, then the
units' string literals) are the startup memory's blocks (`Main.ImageMem`),
each at its label's address, revealed or not: the statements' initial
memory records the image's placement (`Main.pins`, `Main.pin`,
`Main.ImageStart`; issue #29). `tests/lean/ImageStartTests.lean` has a unit
with a literal, `"hi"` at `u..str.0`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagestart-unpinned` | VerifiedCCSpec/Correctness | ImageStart: the initial memory is `m`, not `pin units S L m` | tests/lean/ImageStartTests `image_start_pinned` | statement-deps (golden) |
| `imagestart-startup-unpinned` | VerifiedCCSpec/Correctness | ImageStart: `C.StartupOK S` of `m`, not of `pin units S L m`, for the defined start | tests/lean/ImageStartTests `image_start_startup_pinned` | statement-deps (golden) |
| `pins-syms-only` | VerifiedCCSpec/Correctness | pins: over `syms`, not `statics` | tests/lean/ImageStartTests `pins_Str` | statement-deps (golden) |
| `imagemem-next-syms` | VerifiedCCSpec/Correctness | ImageMem: `m.next = syms.length` | tests/lean/ImageStartTests `str_image_next` | statement-deps (golden) |
| `imagemem-revealed-syms` | VerifiedCCSpec/Correctness | ImageMem: the revealed-address clause over `syms`, not `statics` | tests/lean/ImageStartTests `str_image_revealed` | statement-deps (golden) |
| `statics-str-unit` | C/Program | Linked.statics: a literal named `⟨none, .str.N⟩`, not after its unit | tests/lean/ImageStartTests `statics_Str` | statement-deps (golden) |

## PR 21, round 2: the linked-image check of C units checks the fit of the foreign definitions

`lean-cc --check-image --c-unit` carries the C units' source interface
(`CUnit.ifaceOfC`, `Open.ifaceOf`) to `ImageCheck.checkFile`, which reports
`ifaceProblems` (`Open.objsFit`, `Open.declsFit`; `checkFile_nil` gives
both). Disabling the decision in `ifaceProblems` breaks `ifaceProblems_nil`
(a proof), so the blocks below mutate what it decides and what it is
given. `tests/link-image.sh` refuses the compiled `rw-main.c` against a
1-byte (`ysmall.s`) and a misaligned (`ymis.s`) foreign `y`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `objsfit-size-image` | Target/X64/Open | objsFit: any size fits | Target/ImageTests `iface_fit_checked` | Target/OpenTests (as `objsfit-size`), tests/link-image.sh (not measured) |
| `declsfit-align-image` | Target/X64/Open | declsFit: no alignment | Target/ImageTests `iface_fit_checked` | Target/OpenTests (as the declsFit block), tests/link-image.sh (not measured) |

## PR 21, round 2: the statements' premises are satisfiable

`Compile/LinkPipelineTests.lean` `id_unit_premises`: `int f(int x) {
return x; }` compiled by `compileUnit`, placed and linked before a
foreign startup component, satisfies the computable parts of the
premises (`LinkedFrom`'s clauses, `wfErrors`, `Open.objsFit`,
`Open.declsFit`, the entry `f` at the address of its label), checked by
the interpreter (the kernel does not evaluate the asm library's checker,
so `compileUnit`). `tests/lean/ImageStartTests.lean`
`image_start_witness`: an initial state of the statements
(`Main.ImageStart`) against the loaded fixture `LinkTests.fixtureL`, with
a defined start (`StartupOK`), from which `main` is called in and
returns 0 (a nonempty call/return trace).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagelabel-external-none` | VerifiedCCSpec/Correctness | imageLabel: no label for external linkage | tests/lean/ImageStartTests `mU_image` | statement-deps (golden) |
| `entries-external-local` | Target/X64/Open | entriesOf: external functions at the unit-qualified label | Compile/LinkPipelineTests `id_unit_premises` | not measured |

## PR 21, round 3

The top-level caller's contract (`C.EnvSpec.topLevel`, checked by
`ContractOK` with nothing pending); foreign static storage exposed through
a call, announced by the response's operations (`Step.extRet` decodes the
result after them; `Target/ForeignStaticTests.lean`); the linked-image
check's refusal of pieces at address 0 (`ImageCheck.zeroPieceProblems`)
and of declared arities that disagree with the units' prototypes
(`ImageCheck.arityProblems`); unused static prototypes (`Slice.checkStaticDecl`); the
foreign objects' loaded bytes (`Main.ImageMem`). The checker's decisions
`zeroPieceProblems` and `arityProblems` have soundness proofs
(`zeroPieceProblems_nil`, `arityProblems_nil`, carried by
`checkFile_nil`), so a mutation that weakens them breaks a proof; the
blocks below mutate them in the other direction (refusing good images)
and what they are given. `tests/link-image.sh` refuses `get-main.c`
linked with `ld -Ttext=0`, and checked with `--foreign=get:1`, and
passes `a/io.c` with `b/io.c`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `toplevel-contract` | C/Step | ContractOK: no top-level caller's contract | C/SemTestsR5 `toplevel_zero_envBad` | not measured |
| `extret-decode-before-ops` | C/Step | Step.extRet: the result decoded before the operations | Target/ForeignStaticTests `announce_step` | not measured |
| `img-zero-piece` | Target/ImageCheck | zeroPieceProblems: low pieces refused too | Target/ImageTests `zero_piece_checked` | tests/link-image.sh (not measured) |
| `img-arity-zero` | Target/ImageCheck | arityProblems: arity 0 refused | Target/ImageTests `arity_checked` | tests/link-image.sh (not measured) |
| `img-arity-ignored` | Target/ImageCheck | ifaceProblems: arities not compared | Target/ImageTests `arity_checked` | tests/link-image.sh (not measured) |
| `s1-static-unused` | Frontend/Slice | checkStaticDecl: unused static prototypes rejected | tests/lean/IntakeTests `static_unused_accepted` | tests/intake `accept/static-unused.c` (not measured) |
| `imagemem-foreign-bytes` | VerifiedCCSpec/Correctness | ImageMem: foreign objects need not hold the loaded bytes | tests/lean/ImageStartTests `foreign_bytes_checked` | statement-deps (golden) |

## Lane D: dynamically linked executables

The reader's dynamic checks (`Elf.File.dynamicErrors`, `dynRelocErrors`,
`pltSlot`, `pltSymbols`, `dynMeta`, `versionedDynName`), the loader's
writes in the image (`ImageCheck.dynamicProblems`) and the open
semantics' return addresses outside the image (`Open.EnvCode` in
`Open.ForeignRet`; docs/design/LINKING.md, *Dynamically linked
executables*). `open-ra-ext`'s, `elf-locals`' and `elf-dup-seen`'s hunks follow the
changed code (`ForeignRet`'s new first conjunct; `rawSymbols` leaves out
versioned dynamic names and records the dynamic and PLT names too). Run
of 2026-12-13 (`-j 4`, the whole list): 550/550 killed (the two updated
`elf-` hunks rerun after the first pass reported them `NOPATCH`). `tests/link-image.sh` also rejects the corresponding
corrupted gcc-linked images (not measured as mutation kills).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `open-ra-envcode` | Target/X64/Open | ForeignRet: return addresses only in the image's foreign code | OpenTests `fixture_libc_ret` | not measured |
| `open-envcode-code` | Target/X64/Open | EnvCode: may lie in the code range | OpenTests `fixture_libc_ret` | not measured |
| `elf-dyn-bindnow` | Elf | dynamicErrors: lazy binding accepted | ElfTests `dyn_lazy` | tests/link-image.sh (not measured) |
| `elf-dyn-interp` | Elf | dynamicErrors: any interpreter | ElfTests `dyn_interp` | tests/link-image.sh (not measured) |
| `elf-dyn-symtab` | Elf | dynamicErrors: DT_SYMTAB unchecked | ElfTests `dyn_tables` | not measured |
| `elf-dyn-jmprel` | Elf | dynamicErrors: DT_RELA/DT_JMPREL need name no section | ElfTests `dyn_tables` | not measured |
| `elf-dyn-tags` | Elf | dynamicErrors: unknown tags accepted | ElfTests `dyn_tables` | not measured |
| `elf-dynreloc-type` | Elf | retired (milestone 6, PR 2): R_X86_64_RELATIVE is accepted in a PIE; `m6-relative-nonpie` mutates the non-PIE rule | — | — |
| `elf-dynreloc-field` | Elf | dynRelocErrors: a field in a section that is not writable | ElfTests `dyn_relocs` | not measured |
| `elf-plt-disp` | Elf | pltSlot: displacement from the jmp's start | ElfTests `plt_symbols` | tests/link-image.sh (not measured) |
| `elf-plt-gotcheck` | Elf | pltSymbols: GOT slot not checked against the lazy stub | ElfTests `plt_got` | tests/link-image.sh (not measured) |
| `elf-dyn-meta` | Elf | dynMeta: `.dynsym` part of the program | ElfTests `dyn_meta` | not measured |
| `elf-dyn-versioned` | Elf | versionedDynName: at any address | ElfTests `dyn_meta` | not measured |
| `img-dyn-reloc` | ImageCheck | dynamicProblems: a relocation field in our pieces | ElfTests `dyn_problems` | tests/link-image.sh (not measured) |
| `img-dyn-export` | ImageCheck | dynamicProblems: a dynamic symbol in our pieces | ImageTests `shared_dyn_export` | ElfTests `dyn_problems`, tests/link-image.sh (not measured) |
| `img-dyn-relro` | ImageCheck | dynamicProblems: RELRO over our pieces | ElfTests `dyn_problems` | tests/link-image.sh (not measured) |

## PR 21, round 6

A foreign object no unit declares is private to the environment
(`Open.image`'s visible ranges are our pieces and the objects the
interface declares; `Open.footprint` still reserves every object symbol;
`Target/ForeignPrivateTests.lean`); the synthetic `exit` frame records the
entry stack pointer of the call (`Open.exitCtl`); the full open loader
assumption with a resolved import and a call out
(`Compile/OpenLoadedTests.lean`, `tc_loaded`, `tc_call_out`); no dynamic
relocation into the loader's metadata (`Elf.File.loaderMeta`); every
page of `PT_GNU_RELRO` mapped (`ImageCheck.relroCovered`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r6-visible-all-objects` | Target/X64/Open | image: every object symbol visible | Target/ForeignPrivateTests `count_private` | not measured |
| `r6-visible-no-decls` | Target/X64/Open | image: the declared foreign objects not visible | Target/ForeignPrivateTests `count_declared_visible` | Proof/Emit/Gaps (not measured) |
| `r6-footprint-decls-only` | Target/X64/Open | footprint: only the visible objects reserved | Target/ForeignPrivateTests `count_footprint` | statement-deps (golden) |
| `r6-exit-frame-rsp` | Target/X64/Open | exitCtl: the post-`main` rsp recorded | Target/OpenTests `exit_bound` | not measured |
| `r6-boundary-unsat-import` | Target/X64/Open | Boundary: unsatisfiable with an import | Compile/OpenLoadedTests `tc_loaded` | not measured |
| `r6-extcall-no-slot` | Target/X64/Open | Step.extCall: 16 bytes above rsp needed | Compile/OpenLoadedTests `tc_call_out` | not measured |
| `r6-dyn-meta-reloc` | Target/Elf | dynRelocErrors: a field may meet the loader's metadata | Target/ElfTests `dyn_reloc_meta` | not measured |
| `r6-dyn-meta-tags` | Target/Elf | loaderMeta: the DT_STRTAB range left out | Target/ElfTests `dyn_reloc_meta` | not measured |
| `r6-relro-unmapped` | Target/ImageCheck | dynamicProblems: RELRO pages need not be mapped | Target/ElfTests `dyn_relro_unmapped` | not measured |
| `r6-relro-gap` | Target/ImageCheck | relroCovered: gaps skipped | Target/ElfTests `dyn_relro_unmapped` | not measured |

## PR 21, round 7

The hash and version tags must name the allocated tables of their types
inside loaded memory, whose walks stay in their tables and in the dynamic
symbol table, and their ranges are loader metadata
(`Elf.lookupTableErrors`, `Elf.File.loaderMeta`); the program-header
table is mapped by the first loadable segment, and a `PT_PHDR` gives its
address (`Elf.dynamicErrors`); an empty loadable segment covers no RELRO
page (`ImageCheck.relroCovered`); and one compiled unit with a resolved import meets `Main.LinkedFrom` and
`Open.LinkLoaded` and takes a call/return trace with a call out
(`tests/lean/CompiledLoadedTests.lean`). A mutation of `Open.Step.extRet`'s
stack pointer (16 above the saved one) is rejected first by
`Proof/Emit/SimEnv`, so it is not listed; the trace's other steps are
fixed by the same proofs.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r7-dyn-tag-section` | Target/Elf | dynamicErrors: a lookup tag may name another address than its table | Target/ElfTests `dyn_lookup_tags` | tests/link-image.sh (not measured) |
| `r7-dyn-meta-lookup` | Target/Elf | loaderMeta: the hash and version tables left out | Target/ElfTests `dyn_lookup_meta` | not measured |
| `r7-dyn-hash-entry` | Target/Elf | lookupTableErrors: a DT_HASH entry may name no dynamic symbol | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-gnu-chain-end` | Target/Elf | lookupTableErrors: the GNU hash chain need not end in the table | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-versym-ndx` | Target/Elf | lookupTableErrors: a DT_VERSYM index may name no version | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-verneed-len` | Target/Elf | lookupTableErrors: the verneed chain may run past DT_VERNEEDNUM | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-phdr-mapped` | Target/Elf | dynamicErrors: the program headers need not be mapped | Target/ElfTests `dyn_phdr_mapped` | not measured |
| `r7-dyn-pt-phdr` | Target/Elf | dynamicErrors: a PT_PHDR may give another address than AT_PHDR | Target/ElfTests `dyn_phdr_mapped` | tests/link-image.sh (not measured) |
| `r7-relro-empty` | Target/ImageCheck | relroCovered: an empty segment covers its page | Target/ElfTests `dyn_relro_empty` | not measured |
| `r7-cc-foreign-in-code` | Target/X64/Open | Boundary.foreignInCode: the foreign code ends before the code's end | tests/lean/CompiledLoadedTests `cc_loaded'` | Compile/OpenLoadedTests (not measured) |
| `r7-cc-iface-ext` | Target/X64/Open | ifaceOf: no import listed | tests/lean/CompiledLoadedTests `cc_compiled` | not measured |
| `r7-cc-linked-foreign` | VerifiedCCSpec/Correctness | LinkedFrom: the foreign components must be marked ours | tests/lean/CompiledLoadedTests `cc_linkedFrom` | not measured |

## PR 21, round 8

The image check's model links our units before the foreign component,
the order of `Main.LinkedFrom` (`ImageCheck.model`, `model_link`,
`checkFile_nil`); the reader checks that
`DT_NEEDED`, `DT_RPATH` and `DT_RUNPATH` name strings of the dynamic
string table, bounds `DT_VERNEEDNUM`/`DT_VERDEFNUM` by their tables
before walking them, asks a writable `.dynamic` with `DT_DEBUG`, and a
power-of-two GNU hash Bloom word count (`Elf.dynamicErrors`,
`Elf.lookupTableErrors`); an empty rounded RELRO range meets nothing, and
`--loader-only` checks RELRO's page coverage (`ImageCheck.dynamicProblems`,
`relroMapProblems`, `loaderFileProblems`). The existing mutations
`imagecheck-no-align`, `r6-relro-unmapped` and `img-loader-start` were
updated for the moved text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r8-model-order` | Target/ImageCheck | model: the foreign component linked before our units (`fc :: ours`) | Target/ImageTests `model_linkedFrom_order` | Target/ImageTests `model_link_order` (not measured) |
| `r8-elf-name-offsets` | Target/Elf | dynamicErrors: DT_NEEDED/DT_RPATH/DT_RUNPATH offsets unchecked | Target/ElfTests `dyn_name_offsets` | tests/link-image.sh (not measured) |
| `r8-elf-vernum-bound` | Target/Elf | lookupTableErrors: version counts not bounded by the table | Target/ElfTests `dyn_version_count` | not measured |
| `r8-elf-debug-write` | Target/Elf | dynamicErrors: DT_DEBUG with a read-only `.dynamic` | Target/ElfTests `dyn_debug_writable` | not measured |
| `r8-elf-bloom-pow2` | Target/Elf | lookupTableErrors: any positive Bloom word count | Target/ElfTests `dyn_gnu_bloom` | not measured |
| `r8-relro-empty-range` | Target/ImageCheck | dynamicProblems: an empty rounded RELRO range checked for collisions | Target/ElfTests `dyn_relro_empty_range` | not measured |
| `r8-loader-relro` | Target/ImageCheck | loaderFileProblems: RELRO page coverage not checked | Target/ElfTests `loader_relro_unmapped` | tests/link-image.sh (not measured) |

## PR 21, round 9

The reader accepts only `DT_RELA`/`DT_JMPREL` layouts glibc's range
merging applies whole (`Elf.File.relaLayoutOk`: an empty `DT_RELA` at
the end of `DT_JMPREL` is refused), requires `DT_PLTREL`, `DT_JMPREL` and
`DT_PLTRELSZ` together, the interpreter's name mapped and readable at
`PT_INTERP`'s `p_vaddr`, and every `DT_HASH` chain a bucket reaches to
end at index 0 (`Elf.dynamicErrors`, `Elf.lookupTableErrors`);
`--loader-only` refuses `PT_GNU_RELRO` over an executable segment with
the test the full check applies (`ImageCheck.relroMeetsExec`,
`relroExecProblems`, `loaderFileProblems`). The existing mutations `r5-relro-seg-code` and `r8-loader-relro` were
updated for the moved text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r9-elf-rela-layout` | Target/Elf | dynamicErrors: any DT_RELA/DT_JMPREL layout | Target/ElfTests `dyn_rela_layout` | tests/link-image.sh (not measured) |
| `r9-elf-rela-empty-end` | Target/Elf | relaLayoutOk: an empty range at the end of the other accepted | Target/ElfTests `dyn_rela_layout` | tests/link-image.sh (not measured) |
| `r9-elf-pltrel-alone` | Target/Elf | dynamicErrors: DT_PLTREL without DT_JMPREL and DT_PLTRELSZ | Target/ElfTests `dyn_pltrel_tags` | tests/link-image.sh (not measured) |
| `r9-elf-interp-vaddr` | Target/Elf | dynamicErrors: PT_INTERP's p_vaddr unchecked | Target/ElfTests `dyn_interp_mapped` | tests/link-image.sh (not measured) |
| `r9-elf-interp-read` | Target/Elf | dynamicErrors: the name at p_vaddr in an unreadable segment | Target/ElfTests `dyn_interp_mapped` | not measured |
| `r9-elf-hash-cycle` | Target/Elf | lookupTableErrors: a DT_HASH chain may cycle | Target/ElfTests `dyn_hash_chains` | tests/link-image.sh (not measured) |
| `r9-loader-relro-exec` | Target/ImageCheck | loaderFileProblems: RELRO over an executable segment not checked | Target/ElfTests `loader_relro_exec` | tests/link-image.sh (not measured) |

## PR 21, round 10

The reader asks that no loadable segment but the
first map `e_phoff` from the file (`Elf.File.phdrLoads`, `phdrAddr`:
Linux passes the last such mapping as `AT_PHDR`), and a `DT_VERSYM`
whenever `DT_VERNEED` or `DT_VERDEF` is present (`Elf.File.lookupTableErrors`;
the converse was already checked), and refuses `DT_JMPREL` as the tail
of `DT_RELA` (`Elf.File.relaLayoutOk`; GNU ld never emits it). The
`DT_HASH` chain walk is a structural recursion with no list of `nc`
steps per bucket (`Elf.File.hashWalk`, `hashBuckets`,
`hashUnendedBucket`); the existing mutation `r9-elf-hash-cycle` was
updated for the moved text. An empty executable segment meets no
`PT_GNU_RELRO` range (`ImageCheck.relroMeetsExec`); the existing
mutation `r5-relro-seg-code` was updated for the changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r10-elf-phdr-unique` | Target/Elf | dynamicErrors: a second loadable segment may map e_phoff | Target/ElfTests `dyn_phdr_unique` | not measured |
| `r10-elf-phdr-addr` | Target/Elf | phdrAddr: the first loadable segment's mapping, whatever else maps e_phoff | Target/ElfTests `dyn_phdr_unique` | not measured |
| `r10-elf-versym-needed` | Target/Elf | lookupTableErrors: DT_VERNEED/DT_VERDEF without DT_VERSYM accepted | Target/ElfTests `dyn_versym_needed` | not measured |
| `r10-elf-verdef-versym` | Target/Elf | lookupTableErrors: DT_VERDEF alone does not ask for DT_VERSYM | Target/ElfTests `dyn_versym_needed` | not measured |
| `r10-elf-rela-tail` | Target/Elf | relaLayoutOk: DT_JMPREL as DT_RELA's tail accepted | Target/ElfTests `dyn_rela_tail` | not measured |
| `r10-elf-hash-known-end` | Target/Elf | hashBuckets: a walk stopping at a known end taken for a cycle | Target/ElfTests `dyn_hash_many` | not measured |
| `r10-elf-hash-last-bucket` | Target/Elf | hashUnendedBucket: the last bucket not walked | Target/ElfTests `dyn_hash_many` | not measured |
| `r10-elf-hash-walk-bound` | Target/Elf | hashBuckets: a chain walked for fewer steps than its length | Target/ElfTests `dyn_hash_many` | not measured |
| `r10-relro-empty-exec` | Target/ImageCheck | relroMeetsExec: an empty executable segment meets RELRO | Target/ElfTests `loader_relro_empty_exec` | not measured |

## Repin to Kraken `46dc5a28c` (the new `AvxOperation` constructors)

Kraken's scalar SSE (`addss` … `cvttsd2si`), SSE bitwise (`andps` …
`pxor`) and FMA3 (`vfmadd132ss` … `vfnmsub231sd`) operations are listed
explicitly in `AvxOperation.addrs` (the guard rule's memory operands) and
`AvxOperation.symMods` (the link's relocation-modifier check), with their
memory operands.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-repin-sse-scalar` | Target/X64/Machine | AvxOperation.addrs: a scalar SSE operation's memory source is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `x64-repin-sse-bitwise` | Target/X64/Machine | AvxOperation.addrs: an SSE bitwise operation's memory source is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `x64-repin-cvtsi2s` | Target/X64/Machine | AvxOperation.addrs: cvtsi2ss/cvtsi2sd's integer memory source is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `x64-repin-fma` | Target/X64/Machine | AvxOperation.addrs: an FMA3 operation's memory src3 is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `link-repin-sse-scalar` | Target/X64/Link | AvxOperation.symMods: a scalar SSE operation's memory source is not checked | Target/LinkTests `sse_got_rejected` | not measured |
| `link-repin-sse-bitwise` | Target/X64/Link | AvxOperation.symMods: an SSE bitwise operation's memory source is not checked | Target/LinkTests `sse_got_rejected` | not measured |
| `link-repin-cvtsi2s` | Target/X64/Link | AvxOperation.symMods: cvtsi2ss/cvtsi2sd's integer memory source is not checked | Target/LinkTests `sse_got_rejected` | not measured |
| `link-repin-fma` | Target/X64/Link | AvxOperation.symMods: an FMA3 operation's memory src3 is not checked | Target/LinkTests `sse_got_rejected` | not measured |

## Milestone 4, lane A: the integer-types slice of the intake

The intake admits every integer type but `_Bool`, `__int128` and
`unsigned __int128` (docs/design/SLICES.md). The mutations widen or
weaken each new intake rule; the named tests are the kernel-checked
`decide` theorems of `tests/lean/IntsTests.lean`. The existing mutation
`typed1-compound-conv` was updated for the changed text of the compound
assignment clause.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4a-bool-in` | Frontend/Slice | intKindOk: `_Bool` out of the slice (since lane A2, which made `_Bool` an intake type) | tests/lean/IntsTests `bool_in_int128_outside` | not measured |
| `m4a-int128-in` | Frontend/Slice | intKindOk: `__int128` in the slice | tests/lean/IntsTests `bool_in_int128_outside` | not measured |
| `m4a-ptrconv-ints` | Frontend/Slice | checkConv: pointerToPointer between integer types (anchored on `ptrToPtrConv` since void *) | tests/lean/IntsTests `int_conversions` | not measured |
| `m4a-data-16` | Frontend/Slice | DataItem.inSlice: 16-byte integer items | tests/lean/IntsTests `data_items` | not measured |
| `m4a-const-range` | Frontend/Typed | a constant need not be in its type's range | tests/lean/IntsTests `const_in_range` | the Lower proofs (not measured) |
| `m4a-arith-kind` | Frontend/Typed | arithOk: any arithmetic kind | tests/lean/IntsTests `arith_kind` | the Lower proofs (not measured) |
| `m4a-right-operand` | Frontend/Typed | rightOk: a non-shift right operand of another integer type | tests/lean/IntsTests `right_operand` | the Lower proofs (not measured) |
| `m4a-cmp-int` | Frontend/Typed | a comparison of any integer type | tests/lean/IntsTests `cmp_is_int` | the Lower proofs (not measured) |
| `m4a-ptradd-size` | Frontend/Typed | pointer arithmetic at element size 0 | tests/lean/IntsTests `ptr_add_index` | the Lower proofs (not measured) |

## Milestone 4, `switch` and `goto`

The C semantics' jumps (`VerifiedCCSpec/C/Step.lean`; docs/C-SEMANTICS.md,
*`switch`, labels and `goto`*), killed by the definitions-only tests of
`VerifiedCC/C/SemTestsJump.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-break-switch` | C/Step | Cont.breakOut: break passes over the end of a switch | C/SemTestsJump `break_leaves_switch` | not measured |
| `m4-continue-switch` | C/Step | Cont.continueAt: continue stops at the end of a switch | C/SemTestsJump `continue_skips_switch` | `continue_no_loop` |
| `m4-nested-case` | C/Step | seek: a nested switch's case labels count for the enclosing one | C/SemTestsJump `nested_case_hidden` | not measured |
| `m4-default-first` | C/Step | selectCase: default wins over a matching case | C/SemTestsJump `case_before_default` | not measured |
| `m4-range-hi` | C/Step | JumpTo.hits: a case range has no upper end | C/SemTestsJump `case_range` | not measured |
| `m4-kept-dead` | C/Step | keptOf: a dead instance of a block's object keeps the block | C/SemTestsJump `goto_dead_instance_not_kept` | not measured |
| `m4-seq-rest` | C/Step | seekList: the rest of the compound statement after the target is lost | C/SemTestsJump `duff_case_in_loop` | not measured |
| `m4-loop-frame` | C/Step | seek: a jump into a do loop's body does not run the loop on | C/SemTestsJump `duff_case_in_loop` | not measured |
| `m4-switch-indet` | C/Step | Step.switchUB: a switch on an indeterminate value is not undefined | C/SemTestsJump `switch_indet_ub` | not measured |
| `m4-goto-nofree` | C/Step | Step.gotoLeave: leaving a block by goto keeps its objects | C/SemTestsJump `goto_out_frees` | not measured |
| `m4-goto-keep-all` | C/Step | Step.gotoS: every block of the path is entered anew | C/SemTestsJump `goto_back_keeps` | not measured |
| `vol-goto-seek-body` | C/Step | Step.gotoS: a goto in a function with a volatile parameter seeks in the body, dropping volEntry's block frame | C/SemTestsVolGoto `vol_goto_back` | not measured |

The linearisation of the jumps (`VerifiedCC/Compile/Linearise.lean`: the
compare chain of a `switch`, the frees and allocations of a `goto`) and
`Lc.Func.check`'s `goto` paths (`VerifiedCC/IR/Lc.lean`), killed by the
exact-output tests of `VerifiedCC/Compile/LineariseTests.lean`; each also
breaks `Linearise.correct`.

## PR 49, Codex round 1 (`switch`, `goto`)

A `switch` on a missing value, the blocks `switchV` enters, the
frontend's conversion of `case` values and its duplicate check (mutated
in the scratch copy's LeanCFrontend package, which the check does not
change).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-switch-void` | C/Step | Step.switchUB: a switch on the missing value of a call is not undefined | C/SemTestsJump `switch_void_ub` | not measured |
| `m4-switchv-path` | C/Step | Step.switchV: the jump enters none of the blocks on its path | C/SemTestsJump `switch_enters_scope` | not measured |
| `m4-fe-case-noconv` | LeanCFrontend Elab/Body | addCase: case values not converted to the promoted controlling type | C/SemTestsJumpFrontend `frontend_case_converted` | not measured |
| `m4-fe-case-nodup` | LeanCFrontend Elab/Body | addCase: duplicate case values accepted | C/SemTestsJumpFrontend `frontend_case_duplicate` | not measured |

## Issue 55 (`switch` from its statement, placed jumps)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-switchS-discard` | C/Step | Step.switchS: the controlling expression's value is discarded | C/SemTestsJump `switch_entry_skip` | not measured |
| `m4-switch-enterub-always` | C/Step | Step.switchEnterUB: a jump whose blocks can be placed may be undefined too | C/SemTestsJump `switch_placed_defined` | not measured |

## Milestone 4, lane B2a (`do`, `for`, `break`, `continue` in the intake)

The typing of the loops' conditions, steps and bodies, their scoping (by
`Typed.stmtScoped` and by `Scoped`), `Slice`'s checks of their parts,
and `Typed.jumps`, which keeps every `break` and `continue` inside a
loop (C17 6.8.6.2p1, 6.8.6.3p1).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-jumps-anywhere` | Frontend/Typed | Typed.jumps: break may be outside every loop and switch | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-jumps-loop-context` | Frontend/Typed | Typed.jumps: a loop's body has the context of the loop, not inside it | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-func-jumps` | Frontend/Typed | Typed.func: a function body's break and continue need not be inside a loop | IR/Lc/LowerTests `typed_func_jumps` | not measured |
| `m4-dowhile-scalar` | Frontend/Typed | Typed.stmt: the condition of a do statement need not be scalar | IR/Lc/LowerTests `typed_loop_conds` | not measured |
| `m4-dowhile-body` | Frontend/Typed | Typed.stmt: the body of a do statement is not typed | IR/Lc/LowerTests `typed_loop_parts` | not measured |
| `m4-for-scalar` | Frontend/Typed | Typed.stmt: the condition of a for statement need not be scalar | IR/Lc/LowerTests `typed_loop_conds` | not measured |
| `m4-for-step` | Frontend/Typed | Typed.stmt: the step of a for statement is not typed | IR/Lc/LowerTests `typed_loop_parts` | not measured |
| `m4-dowhile-scalar-flt` | Frontend/Typed | Typed.stmt with floats: the condition of a do statement need not be scalar or floating | IR/Lc/LowerTests `typed_loop_conds_flt` | not measured |
| `m4-dowhile-body-flt` | Frontend/Typed | Typed.stmt with floats: the body of a do statement is not typed | IR/Lc/LowerTests `typed_loop_parts_flt` | not measured |
| `m4-for-scalar-flt` | Frontend/Typed | Typed.stmt with floats: the condition of a for statement need not be scalar or floating | IR/Lc/LowerTests `typed_loop_conds_flt` | not measured |
| `m4-for-step-flt` | Frontend/Typed | Typed.stmt with floats: the step of a for statement is not typed | IR/Lc/LowerTests `typed_loop_parts_flt` | not measured |
| `m4-for-body-flt` | Frontend/Typed | Typed.stmt with floats: the body of a for statement is not typed | IR/Lc/LowerTests `typed_loop_parts_flt` | not measured |
| `m4-for-scoped` | Frontend/Typed | Typed.stmtScoped: the condition of a for statement is not scoped | IR/Lc/LowerTests `typed_loop_scoped` | not measured |
| `m4-dowhile-scoped` | Frontend/Typed | Typed.stmtScoped: the condition of a do statement is not scoped | IR/Lc/LowerTests `typed_loop_scoped` | not measured |
| `m4-slice1-dowhile-cond` | Frontend/Slice | Slice.checkStmt: the condition of a do statement is not checked | tests/lean/IntakeTests `doWhile_parts_checked` | not measured |
| `m4-slice1-for-step` | Frontend/Slice | Slice.checkStmt: the step of a for statement is not checked | tests/lean/IntakeTests `for_parts_checked` | not measured |
| `m4-slice1-for-body` | Frontend/Slice | Slice.checkStmt: the body of a for statement is not checked | tests/lean/IntakeTests `for_parts_checked` | not measured |
| `m4-scoped1-for-cond` | Frontend/Scoped | Scoped (scS): the condition of a for statement is not scoped | Proof/Progress/ScopeTests `scS_loops` | not measured |
| `m4-scoped1-dowhile-cond` | Frontend/Scoped | Scoped (scS): the condition of a do statement is not scoped | Proof/Progress/ScopeTests `scS_loops` | not measured |

Review round 1 of B2a: `continue` in a `do` loop and
in a `for` loop that has a step but no condition, and each loop body
scoped on its own.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-do-continue-body` | C/Step | nullDo: the end of a do loop's body (and continue) runs the body again without the condition | C/SemTestsJump `continue_do_cond` | not measured |
| `m4-for-continue-no-step` | C/Step | nullForStep: the end of a for loop's body (and continue) skips the step | C/SemTestsJump `for_no_cond_step` | not measured |
| `m4-dowhile-scoped-body` | Frontend/Typed | Typed.stmtScoped: the body of a do statement is not scoped | IR/Lc/LowerTests `typed_loop_scoped` | not measured |
| `m4-scoped1-dowhile-body` | Frontend/Scoped | Scoped (scS): the body of a do statement is not scoped | Proof/Progress/ScopeTests `scS_loops` | not measured |

## Milestone 4, lane A2: the integer slice's follow-ups (issue #48) and `_Bool`

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4b-tobool-any` | Frontend/Slice | toBoolConv: a `toBool` conversion to a type other than `_Bool` | tests/lean/BoolTests `bool_intake` | not measured |
| `m4b-intconv-bool` | Frontend/Slice | intToIntConv: an integer conversion to `_Bool` | tests/lean/BoolTests `bool_intake` | the Lower proofs (not measured) |
| `m4b-compound-bool` | Frontend/Slice | a compound assignment to a `_Bool` | tests/lean/BoolTests `bool_intake` | tests/intake/reject/bool.c (not measured) |
| `m4b-incdec-bool` | Frontend/Slice | `++`/`--` of a `_Bool` | tests/lean/BoolTests `bool_intake` | tests/intake/reject/boolinc.c (not measured) |
| `m4b-boolparam` | Frontend/Slice | checkFunction: a definition with a `_Bool` parameter | tests/lean/BoolTests `bool_intake` | tests/intake/reject/boolparam.c (not measured) |
| `m4b-typed-tobool` | Frontend/Typed | a `toBool` conversion of any type is typed | tests/lean/BoolTests `bool_typed` | the Lower proofs (not measured) |
| `m4b-arith-bool` | Frontend/Typed | arithOk: arithmetic typed in `_Bool` | tests/lean/BoolTests `bool_typed` | the Lower proofs (not measured) |

Issue #62 (PR #53, Codex round 5): a cast to `typeof(true)` converts to
`_Bool` in C23 with no `_Bool` keyword. The other fixes of the issue are
in the harness (`check_slice.py`'s `int ((f))(void)` and
`int *(f)(void)`, checked by `tests/difftest/quick.sh`'s `fdecl2.c` and
`ptrcast5.c`; `tests/intake/accept/toBool.c` reads its static `_Bool`
first) and the docs.

## PR 21, round 11 (issue #40), and issue #39

A `DT_VERNEED` entry's `vn_file` must name one of the `DT_NEEDED`
entries (`Elf.File.lookupTableErrors`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r11-elf-verneed-file` | Target/Elf | lookupTableErrors: vn_file need not be a DT_NEEDED entry | Target/ElfTests `dyn_verneed_file` | not measured |

## PR #43, Codex round 1

`vn_file` is compared with the `DT_NEEDED` names, now tested with one
name at two offsets.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43-elf-verneed-offset` | Target/Elf | lookupTableErrors: vn_file compared by offset | Target/ElfTests `dyn_verneed_file` | not measured |

## PR #43, Codex round 2

A `vn_file` with a dynamic string token (`$`) is refused
(`Elf.File.lookupTableErrors`). The existing mutations
`r11-elf-verneed-file` and `p43-elf-verneed-offset` were updated for the
changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43r2-elf-verneed-token` | Target/Elf | lookupTableErrors: a tokenised vn_file matched as written | Target/ElfTests `dyn_verneed_file` | not measured |

## PR #43, Codex round 4

A `vn_file` is refused only for a glibc dynamic string token
(`Elf.hasDst`: `$ORIGIN`, `$LIB`, `$PLATFORM`, braced or not), not for a
literal `$`. `p43r2-elf-verneed-token` was updated for the changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43r4-dst-any-dollar` | Target/Elf | hasDst: every `$` a token | Target/ElfTests `dst_tokens` | `dyn_verneed_file` (not measured) |
| `p43r4-dst-boundary` | Target/Elf | hasDst: `$ORIGINAL` a token | Target/ElfTests `dst_tokens` | not measured |
| `p43r4-dst-braced` | Target/Elf | hasDst: `${ORIGIN}` not a token | Target/ElfTests `dst_tokens` | not measured |

## Milestone 4, lane S: structures and unions, step 1 (layout and member access)

The semantics reads structure layouts from the unit's composite table
(`compSize`, `objSize`, `memberOf`), initialiser steps reach members
(`subobject`), and `Red.member` designates a member by pointer arithmetic
within the object (docs/C-SEMANTICS.md, *Structures and unions*); the
intake admits complete, unpacked structures without flexible array
members, and members below `2 ^ 62` (docs/design/SLICES.md). The named
tests are `VerifiedCC/C/SemTestsStructs.lean` (semantics) and
`tests/lean/StructsTests.lean` (intake). Existing mutations were
updated for the changed texts (`c-subobject-offset`,
`c-r3-incomplete-decay`, removed by #783 as a duplicate of
`vla-extent-zero-rows`, `typed1-global-size`, `objsof-unused-decl`:
`sizeOf` became `objSize` with the unit's table).
The link check's agreement of sizes (`symOK`, `Linked.WF.sameSize`) has
the regression test `link_sizes_agree` but no mutation: weakening it
breaks `wfCore_sound` (`wfCheck_sound` before issue #91), which the mutant's build of the test module
already compiles.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-compsize-complete` | C/Layout | compSize: an incomplete structure has a size | C/SemTestsStructs `incomplete_no_size` | not measured |
| `m4s-objsize-array` | C/Layout | objSize: an array of structures has one element's size | C/SemTestsStructs `struct_layout` | not measured |
| `m4s-elemsize-comp` | C/Layout | objSize: no size for a structure | C/SemTestsStructs `struct_layout` | not measured |
| `m4s-memberof-index` | C/Layout | memberOf: member `i` is entry `i + 1` | C/SemTestsStructs `struct_layout` | not measured |
| `m4s-subobject-member-offset` | C/Subobject | subobject: a member at its structure's offset | C/SemTestsStructs `struct_subobject` | not measured |
| `m4s-subobject-elem-rest` | C/Subobject | subobject: a subobject of an element at the element's offset | C/SemTestsStructs `struct_subobject` | not measured |
| `m4s-subobject-bitfield` | C/Subobject | subobject: a bit-field is a subobject | C/SemTestsStructs `bitfield_no_subobject` | not measured |
| `m4s-red-member-offset` | C/Expr | Red.member: the member at offset 0 | C/SemTestsStructs `member_offset` | not measured |
| `m4s-red-member-bounds` | C/Expr | Red.member: the member need not lie in the object | C/SemTestsStructs `member_beyond_ub` | not measured |
| `m4s-member-lvalue` | C/Expr | NodeInSlice: a member of a non-lvalue | C/SemTestsStructs `member_needs_lvalue` | not measured |
| `m4s-store-padding` | C/Mem | setBytes: a store clobbers the bytes after it | C/SemTestsStructs `member_store_keeps_padding` | not measured |
| `m4s-compok-packed` | Frontend/Slice | compOk: packed structures | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-incomplete-members` | Frontend/Slice | checkIncomplete: an incomplete table entry that lists members is admitted | tests/lean/StructsTests `incomplete_with_members` | not measured |
| `m4s-linked-forward` | Frontend/Slice | checkIncomplete: an entry that lists completions of other units (linkedForward) is admitted | tests/lean/StructsTests `linked_forward_refused` | not measured |
| `m4s-linked-compatible` | Frontend/Slice | checkIncomplete: an entry that lists compatible definitions of other units (linkedCompatible) is admitted | tests/lean/StructsTests `linked_compatible_refused` | not measured |
| `m4s-may-alias-composite` | Frontend/Slice | checkMayAlias: a structure or union defined with may_alias is admitted | tests/lean/IntakeTests `may_alias_composite_rejected` | not measured |
| `m4s-may-alias-member` | Frontend/Slice | checkMayAlias: a member of the table with a may_alias type is admitted | tests/lean/IntakeTests `may_alias_member_fn_rejected` | not measured |
| `m4s-may-alias-global` | Frontend/Slice | checkMayAlias: an object with a may_alias type gets no slice.may-alias | tests/lean/IntakeTests `may_alias_rejected` | not measured |
| `m4s-may-alias-function` | Frontend/Slice | checkMayAlias: a function with a may_alias type in its type, parameters or locals gets no slice.may-alias | tests/lean/IntakeTests `may_alias_member_fn_rejected` | not measured |
| `m4s-may-alias-held` | Frontend/Slice | QualType.mayAliasHeld: a may_alias qualifier is not seen | tests/lean/IntakeTests `may_alias_rejected` | not measured |
| `m4s-may-alias-quals` | Frontend/Slice | Slice.sliceQuals: a may_alias type is a slice type | tests/lean/IntakeTests `may_alias_rejected` | not measured |
| `m4s-compok-fam` | Frontend/Slice | compOk: flexible array members | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-compok-empty` | Frontend/Slice | compOk: empty structures | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-member-offset-bound` | Frontend/Slice | checkMember: any member offset | tests/lean/StructsTests `member_ok` | not measured |
| `m4s-typed1-member` | Frontend/Typed | memberOk: any member offset | tests/lean/StructsTests `typed_member_ok` | the Lower proofs (not measured) |
| `m4s-compobj-array16` | Frontend/Slice | checkCompObj: a single structure aligned to 16 | tests/lean/StructsTests `comp_obj_align` | not measured |
| `m4s-align-le-16` | Frontend/Slice | checkAlign: any alignment of a structure object | tests/lean/StructsTests `comp_align_le_16` | not measured |

**Codex round 1 on PR #51.** The fixes have these mutations, and four
existing ones were updated for the changed texts (`c-r2-knr-proto`,
`c-r3-ext-knr`: compatibility across units became `Linked.CompatBy`;
`m4s-compobj-array16`: the array exception is by type, not by element
count). `m4s-compobj-align16` is retired: `checkCompObj` no longer
checks that the alignment divides 16 itself, as `compOk` makes the
entry's alignment divide 16 (`m4s-r1-comp-align16`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r1-member-const` | Frontend/Slice | memberOk: a `const` member | tests/lean/StructsTests `comp_const_member` | not measured |
| `m4s-r1-member-align` | Frontend/Slice | memberOk: a member misaligned for its type | tests/lean/StructsTests `comp_member_misaligned` | not measured |
| `m4s-r1-comp-deep` | Frontend/Slice | deepAll: the held structures unchecked | tests/lean/StructsTests `comp_deep` | not measured |
| `m4s-r1-comp-align16` | Frontend/Slice | compShallowOk: an alignment above 16 | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-r1-ptr-comp` | Frontend/Slice | checkPtrComp: arithmetic on a pointer to any structure | tests/lean/StructsTests `ptr_comp` | not measured |
| `m4s-r1-union-init` | Frontend/Slice | checkCompInit: a structure or union local without an initialiser | tests/lean/StructsTests `comp_init` | not measured |
| `m4s-r1-compobj-arr1` | Frontend/Slice | checkCompObj: an array of one structure has no exception | tests/lean/StructsTests `comp_arr1_align` | not measured |
| `m4s-r1-local-align` | C/Step | localAlign: a local array keeps its element's alignment | C/SemTestsStructs `local_array_align` | not measured |
| `m4s-r1-member-fit` | C/Expr | Red.member: the structure need not fit from the pointer | C/SemTestsStructs `member_one_past_ub` | not measured |
| `m4s-r1-init-agg-zero` | C/Step | initAgg: the object's bytes indeterminate, not zero | C/SemTestsStructs `union_init_zeroes` | not measured |
| `m4s-r1-init-s-comp` | C/Step | initS: a union initialised without zeroing | C/SemTestsStructs `union_init_zeroes` | not measured |
| `m4s-r1-compmatch-name` | C/Value | compMatch: member names not compared | tests/lean/StructsTests `link_structural` | not measured |
| `m4s-r1-compmatch-offset` | C/Value | compMatch: member offsets not compared | tests/lean/StructsTests `link_structural` | not measured |
| `m4s-r1-compmatch-type` | C/Value | compMatch: member types not compared | C/SemTestsStructs `compat_members_deep` | not measured |
| `m4s-r1-compatby-diag` | C/Program | CompatBy: two entries of one unit related | C/SemTestsStructs `compat_same_unit_by_entry` | not measured |

**Codex round 2 on PR #51.** The fixes have these mutations, and three
round-1 ones were updated for the changed texts (`m4s-r1-member-const`,
`m4s-r1-member-align`: `memberOk` also refuses enumerated and explicitly
aligned members; `m4s-r1-comp-deep`: `deepAll` became the walk
`deepAllGo`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r2-member-enum` | Frontend/Slice | memberOk: a member of an enumerated type outside the slice (`memberEnumOk` dropped; before docs/design/ENUMS.md E3-i, any enumerated member) | tests/lean/StructsTests `comp_member_align_enum` | not measured |
| `m4s-r2-member-explicit-align` | Frontend/Slice | memberOk: a member aligned beyond its type | tests/lean/StructsTests `comp_member_align_enum` | not measured |
| `m4s-r2-deep-seen` | Frontend/Slice | deepAllGo: an entry visited once per path to it | tests/lean/StructsTests `comp_shared_linear` | not measured |
| `m4s-r2-init-dest` | Frontend/Slice | compInitStep: a store into a `volatile` subobject | tests/lean/StructsTests `init_dest` | not measured |
| `m4s-r2-init-dest-obj` | Frontend/Slice | compInitStep: the initialisers of an object outside the slice refused too | tests/lean/StructsTests `init_dest_bad_object` | not measured |

**Codex round 3 on PR #51.** The fixes have these mutations. Three
earlier ones were updated for the changed texts: `m4s-r1-union-init`
(`checkUnionInit` became `checkCompInit`, killed by `comp_init`),
`m4s-r1-member-const` and `m4s-r2-member-enum` (`memberOk` also refuses
`volatile` members).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r3-member-volatile` | Frontend/Slice | memberOk: a `volatile` member | tests/lean/StructsTests `comp_volatile_member` | not measured |
| `m4s-r3-enum-reach-ptr` | Frontend/Slice | reachAllGo: pointer members not followed | tests/lean/StructsTests `enum_reach` | not measured |
| `m4s-r3-enum-reach-seen` | Frontend/Slice | reachAllGo: an entry visited once per path to it | tests/lean/StructsTests `comp_shared_linear` | not measured |
| `m4s-r3-enum-reach-unit` | Frontend/Slice | checkLinkReach: no walk | tests/lean/StructsTests `enum_reach_unit` | not measured |
| `m4s-r3-enum-reach-roots` | Frontend/Slice | checkLinkReach: the globals are no roots | tests/lean/StructsTests `enum_reach_unit` | not measured |
| `m4s-r3-comp-init-struct` | Frontend/Slice | checkCompInit: a structure local without an initialiser (since the aggregates unblocker's PR A, the reverse: a local of entry 0, a structure holding no union, refused) | tests/lean/StructsTests `comp_init` | not measured |

**Rebased onto PR #56.** The structure and union checks of statements
(`Slice.compStmt`) reach the bodies of the new `do` and `for` loops.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-rb-comp-do` | Frontend/Slice | compStmt: a `do` body unchecked | tests/lean/StructsTests `comp_stmt_loops` | not measured |
| `m4s-rb-comp-for` | Frontend/Slice | compStmt: a `for` body unchecked | tests/lean/StructsTests `comp_stmt_loops` | not measured |

**Rebased onto PR #53.** `_Bool` members are refused for now.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-rb53-bool-member` | Frontend/Slice | memberOk: a `_Bool` member | tests/lean/StructsTests `comp_bool_member` | tests/run.sh `struct-bool-member.c` (not measured) |
| `m4s-rb53-bool-member-array` | Frontend/Slice | boolHeld: an array of `_Bool` not seen | tests/lean/StructsTests `comp_bool_member` | not measured |

Milestone 4, lane B2b: `switch`, `case` and `default` in the first
slice. The intake refuses a `switch` one of whose labels is past an
initialisation in whose scope it is (`slice.jump-init`), types the
controlling expression as an integer and the `case` values as its
values, lets `break` leave a `switch`, and scopes the parts; the
semantics' `switchUB` covers a pointer.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-slice1-switch-init` | Frontend/Slice | Slice.checkStmt: a switch label past an initialisation is not refused (slice.jump-init) | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-seq` | Frontend/Slice | casePastInitList: the initialisations earlier in a block are forgotten | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-block` | Frontend/Slice | casePastInit: a nested block forgets the initialisations of the blocks around it | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-loop` | Frontend/Slice | casePastInit: the labels inside a loop of the switch body are not looked at | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-nested` | Frontend/Slice | casePastInit: the labels of a nested switch count for the outer one | tests/lean/IntakeTests `switch_accepted` | not measured |
| `m4-slice1-switch-body` | Frontend/Slice | Slice.checkStmt: the body of a switch is not checked | tests/lean/IntakeTests `switch_parts_checked` | not measured |
| `m4-typed1-switch-int` | Frontend/Typed | Typed.stmt: the controlling expression of a switch need not have an integer type | IR/Lc/LowerTests `typed_switch` | not measured |
| `m4-typed1-case-fits` | Frontend/Typed | Typed.stmt: a case value need not be a value of the controlling expression's type | IR/Lc/LowerTests `typed_switch` | not measured |
| `m4-typed1-switch-body` | Frontend/Typed | Typed.stmt: the statement of a default label is not typed | IR/Lc/LowerTests `typed_switch` | not measured |
| `m4-typed1-jumps-switch-cont` | Frontend/Typed | Typed.jumps: a continue inside a switch needs no loop | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-typed1-jumps-switch-brk` | Frontend/Typed | Typed.jumps: a break inside a switch needs a loop | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-scoped1-switch-cond` | Frontend/Scoped | Scoped (scS): the controlling expression of a switch is not scoped | Proof/Progress/ScopeTests `scS_switch` | not measured |
| `m4-scoped1-case-body` | Frontend/Scoped | Scoped (scS): the statement of a case label is not scoped | Proof/Progress/ScopeTests `scS_switch` | not measured |
| `m4-switch-ptr-ub` | C/Step | switchUB: a switch on a pointer has no rule | C/SemTestsJump `switch_ptr_ub` | not measured |
| `m4-continue-anywhere` | Frontend/Typed | Typed.jumps: continue may be outside every loop | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-switch-continue` | Frontend/Typed | Typed.jumps: a switch is a target for continue, as a loop is | IR/Lc/LowerTests `typed_jumps` | not measured |

## Milestone 4, builtins (byte swaps, bit counts, `__builtin_unreachable`)

GCC's byte swaps and bit counts (`C.bitBuiltin`, `Red.builtin`) and
`__builtin_unreachable()` (in `NodeInSlice` with no rule, so reaching it
is undefined) and their intake (`Slice`, `Typed.bitBuiltinOk`, `Scoped`),
each killed by a definitions-only test (`VerifiedCC/C/SemTests.lean`,
*Byte swaps and bit counts*; `IR/Lc/LowerTests` `typed_bit_builtins`;
tests/lean/IntakeTests; `Proof/Progress/ScopeTests`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-bi-clz-zero` | C/Value | bitBuiltin: clz of zero is defined | C/SemTests `clz_ctz_zero_ub` | not measured |
| `m4-bi-ctz-as-clz` | C/Value | bitBuiltin: ctz counts the leading zeros | C/SemTests `bit_counts` | not measured |
| `m4-bi-byteswap-order` | C/Value | byteSwap: the bytes keep their order | C/SemTests `byte_swaps` | not measured |
| `m4-bi-bswap-width` | C/Value | bitBuiltin: a byte swap of width 8 is defined | C/SemTests `bit_widths` | not measured |
| `m4-bi-red-builtin-operand` | C/Expr | Red.builtin: the value is the operand | C/SemTests `popcount_step` | not measured |
| `m4-bi-builtin-settle` | C/Expr | Red.builtin: the operand's accesses stay unsettled | C/SemTestsR1 `builtin_return_settles` | not measured |
| `m4-bi-kids-unsupported` | C/Expr | builtinKids (`kidsOf`): every builtin of any width evaluates its operands | C/SemTests `unsupported_builtin_stuck` | not measured |
| `m4-bi-width-128` | C/Value | bitWidthOk: a 128-bit byte swap is in the width set | C/SemTests `bswap128_stuck` | not measured |
| `m4-bi-width-clz16` | C/Value | bitWidthOk: a 16-bit bit count is in the width set | C/SemTests `clz16_stuck` | not measured |
| `m4-bi-nis-width` | C/Expr | NodeInSlice: a builtin of any width is in the slice | C/SemTests `bswap128_stuck` | not measured |
| `m4-bi-ctz-zero` | C/Value | bitBuiltin: ctz of zero is defined | C/SemTests `ctz32_high_ub` | not measured |
| `m4-bi-unreachable-outside` | C/Expr | NodeInSlice: `__builtin_unreachable` is outside the slice | C/SemTests `unreachable_inSlice` | not measured |
| `m4-bi-slice1-args` | Frontend/Slice | checkNode: a builtin's operands are not checked | tests/lean/IntakeTests `bit_builtin_operand_checked` | not measured |
| `m4-bi-typed1-width` | Frontend/Typed | bitOperandOk: an operand of any width | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-typed1-signed` | Frontend/Typed | bitOperandOk: a signed operand | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-typed1-count-res` | Frontend/Typed | bitBuiltinOk: a count of any result type | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-typed1-bswap-res` | Frontend/Typed | bitBuiltinOk: a byte swap of any result type | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-scoped1-builtin` | Proof/Progress/Scope | scN: a builtin's operands are not scoped | Proof/Progress/ScopeTests `scN_builtin` | not measured |

## Milestone 4, `__builtin_trap` (B-2)

`__builtin_trap()` ends the program abnormally (GCC's manual, *Other
Builtins*): a new terminal state `trapped` at every level, the LTS's
`trap`, and the behaviour `Beh.trap tr`, which a target matches only with
a trap after the same trace. The open target traps at the invalid-opcode
exception that `ud2` raises (`Open.Step.trap`, never `hwFault`). Each
mutation sends a trap elsewhere (to `halted`, a return, `hlt`, the
permitted fault) or drops it, and is killed by a definitions-only test
(`C/SemTestsR1` *`__builtin_trap()`*, `Target/OpenTests` *The trap*,
`IR/Lc/LowerTests`, tests/lean/IntakeTests); end to end,
tests/intake/accept/trap.c.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-trap-c-step` | C/Step | Step.trap: to `halted` | C/SemTestsR1 `trap_steps` | not measured |
| `m4-trap-c-kids` | C/Expr | builtinKids: `__builtin_trap()` does not unfold | C/SemTestsR1 `trap_unfolds` | not measured |
| `m4-trap-c-lts` | C/Step | openLTS: `trapped` is no trap | C/SemTestsR1 `trapped_traps` | not measured |
| `m4-trap-c-closed` | C/Closed | closedLTS: `trapped` is no trap | C/SemTestsR1 `trapped_traps` | not measured |
| `m4-trap-open-step` | Target/Open | Step.trap: to the permitted fault | Target/OpenTests `ud2_traps` | not measured |
| `m4-trap-open-hw` | Target/Open | Step.hwFault: also at the invalid-opcode exception | Target/OpenTests `ud2_not_failHw` | not measured |
| `m4-trap-open-lts` | Target/Open | lts: `trap` is no trap | Target/OpenTests `ud2_traps` | not measured |
| `m4-trap-typed1` | Frontend/Typed | node': `__builtin_trap()` is not typed | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-trap-slice1` | Frontend/Slice | forbidden?: `__builtin_trap` is refused | tests/lean/IntakeTests `trap_accepted` | not measured |

## PR 74, Codex round 1 (issue #75)

Milestone 4, lane B2b: labels and `goto` in the first slice. The intake
refuses a `goto` with no label and a label defined twice
(`slice.goto`), a `goto` into an object's scope past its initialisation
(`slice.jump-init`), and a `goto` back inside a block with an object
declared without an initialiser (`slice.goto-back`) or over the
initialisation of a structure, union or array in a block it stays in
(`slice.goto-reinit`); `Typed.labelsOk`
asks distinct labels and a label for every `goto`, and the labelled
statement is typed and scoped.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-slice1-goto-missing` | Frontend/Slice | Slice.gotoProblems: a goto with no label in its function is not refused (slice.goto) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-label-twice` | Frontend/Slice | Slice.checkGotos: a label defined twice in a function is not refused (slice.goto) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-init` | Frontend/Slice | Slice.gotoProblems: a goto into an object's scope past its initialisation is not refused (slice.jump-init) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-init-seq` | Frontend/Slice | Slice.sitesList: the initialisations earlier in a block are forgotten | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-loop` | Frontend/Slice | Slice.sites: the labels inside a loop or switch are not found | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-uninit-seq` | Frontend/Slice | Slice.sitesList: the declarations without an initialiser earlier in a block are forgotten | tests/lean/IntakeTests `goto_back_to_decl_rejected` | not measured |
| `m4-slice1-goto-back` | Frontend/Slice | Slice.gotoProblems: a goto back to before a declaration without an initialiser in a block it stays in is not refused (slice.goto-back) | tests/lean/IntakeTests `goto_back_to_decl_rejected` | not measured |
| `m4-slice1-goto-back-uninit` | Frontend/Slice | Slice.sites: no block counts as having an object with no declaration among its items | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-back-decls` | Frontend/Slice | Slice.uninitNames: no item counts as declaring an object without an initialiser | tests/lean/IntakeTests `goto_back_to_decl_rejected` | not measured |
| `m4-slice1-goto-back-past` | Frontend/Slice | Slice.gotoProblems: a goto back to a label past a declaration without an initialiser is refused as reaching it again | tests/lean/IntakeTests `goto_back_past_decl_accepted` | not measured |
| `m4-slice1-goto-back-leaves` | Frontend/Slice | Slice.gotoProblems: a goto back out of the block of a declaration without an initialiser is refused as reaching it again | tests/lean/IntakeTests `goto_back_past_decl_accepted` | not measured |
| `m4-slice1-goto-back-forward` | Frontend/Slice | Slice.gotoProblems: a forward goto inside a block with an object that has no declaration among its items is refused as going back | tests/lean/IntakeTests `goto_accepted` | not measured |
| `m4-slice1-goto-reinit` | Frontend/Slice | Slice.gotoProblems: a goto back over the initialisation of an aggregate in a block it stays in is not refused (slice.goto-reinit) | tests/lean/IntakeTests `goto_reinit_rejected` | IR/Lc/LowerTests rejections, tests/run.sh (not measured) |
| `m4-slice1-goto-reinit-agg` | Frontend/Slice | Slice.checkFunction: no local counts as an aggregate | tests/lean/IntakeTests `goto_reinit_rejected` | IR/Lc/LowerTests rejections, tests/run.sh (not measured) |
| `m4-slice1-goto-reinit-scope` | Frontend/Slice | Slice.sites: a block's objects are not in scope inside it | tests/lean/IntakeTests `goto_reinit_rejected` | not measured |
| `m4-typed1-labels-nodup` | Frontend/Typed | Typed.labelsOk: the labels of a function body need not be distinct | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-typed1-labels-goto` | Frontend/Typed | Typed.labelsOk: a goto need not name a label of the function body | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-typed1-labelnames-loop` | Frontend/Typed | Typed.labelNames: the labels inside a loop or switch are not found | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-typed1-label-body` | Frontend/Typed | Typed.stmt: the statement of a label is not typed | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-scoped1-label-body` | Frontend/Scoped | Scoped (scS): the statement of a label is not scoped | Proof/Progress/ScopeTests `scS_label` | not measured |

## Issue 78 (the goto follow-ups of PR 76's second review)

`Slice.checkGotos` skips a function body with no label and no `goto`
(`hasJumps`): its jump sites cost time quadratic in the initialised
objects. `checkGotos_skip` proves the skip for every such body (so the
skip's removal fails to build it, with no timing), and
`checkGotos_many_inits` applies it to 3000 initialised objects. Also:
the generator's sibling-block jump with locals on both sides and in the
shared outer block (`GENERATOR_VERSION` 5), the scalar counterpart of
`goto-reinit.c` as an accept fixture compared with gcc (42), and the
docs.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i78-goto-skip-off` | Frontend/Slice | checkGotos: no skip | tests/lean/IntakeTests `checkGotos_skip` | not measured |
| `i78-hasjumps-switch` | Frontend/Slice | hasJumps: a switch skipped | tests/lean/IntakeTests `hasJumps_found` | not measured |
| `i78-hasjumps-case` | Frontend/Slice | hasJumps: under case or default not found | tests/lean/IntakeTests `hasJumps_found` | not measured |

## Milestone 4, the overflow-checking builtins: the semantics

`__builtin_add_overflow`, `sub` and `mul` (`C.ovfOp`, `Red.overflow`,
`ovfTarget`, `NodeInSlice`), each killed by a definitions-only test in
`VerifiedCC/C/SemTestsOverflow.lean`. Not mutated: the conversion of the
stored value (`convInt`), since the store's encoding wraps it to the
chunk's width anyway, so a test cannot tell it apart.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-ovf-sub-op` | C/Value | ovfOp: sub adds | C/SemTestsOverflow `ovf_values` | not measured |
| `m4-ovf-flag` | C/Expr | Red.overflow: the value is whether the result fit | C/SemTestsOverflow `ovf_add_step` | not measured |
| `m4-ovf-range-kind` | C/Expr | Red.overflow: the result is checked against `long`, not the type of `*p` | C/SemTestsOverflow `ovf_add_step` | not measured |
| `m4-ovf-settle` | C/Expr | Red.overflow: the operands' accesses stay unsettled | C/SemTestsOverflow `ovf_add_step` | not measured |
| `m4-ovf-store-in-footprint` | C/Expr | Red.overflow: the store is in the value's footprint, unsettled | C/SemTestsOverflow `ovf_assign_same_ok` | not measured |
| `m4-ovf-initialise` | C/Expr | Red.overflow: the store may write a read-only object | C/SemTestsOverflow `ovf_readonly_ub` | not measured |
| `m4-ovf-noconflict` | C/Expr | Red.overflow: the operands may conflict | C/SemTestsOverflow `ovf_operands_conflict_ub` | not measured |
| `m4-ovf-noconflict-dest` | C/Expr | Red.overflow: the destination may conflict with the operands | C/SemTestsOverflow `ovf_dest_conflict_ub` | not measured |
| `m4-ovf-nis-volatile` | C/Expr | NodeInSlice: an overflow builtin storing to a volatile object is in the slice | C/SemTestsOverflow `ovf_volatile_stuck` | not measured |
| `m4-ovf-kids` | C/Expr | builtinKids: the overflow builtins do not unfold | C/SemTestsOverflow `ovf_unfolds` | not measured |

## Milestone 4, the overflow-checking builtins, lowered: the intake

The intake of `__builtin_add_overflow`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` (`Slice`, `Typed`). The lowering
(`Compile.Overflow`) is untrusted and has no mutations (*Scope*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-ovf-slice-mul-refused` | Frontend/Slice | `__builtin_mul_overflow` is refused | tests/lean/IntakeTests `overflow_builtins` | not measured |
| `m4-ovf-typed-mul-untyped` | Frontend/Typed | an overflow-checking multiplication is not typed | IR/Lc/LowerTests `typed_overflow_builtins` | not measured |
| `m4-ovf-typed-target` | Frontend/Typed | the object need not be of a slice type | Proof/Lower/Rvalue `node_overflow` | not measured |

## Milestone 4, `__builtin_memcpy`: the semantics (B-4a)

`Red.memcpy` and `Red.memcpyZero` (`C/Expr.lean`), `Mem.ZeroArg`, `Mem.ZeroDst` and `Mem.ZeroPick` (`C/Mem.lean`), `builtinKids` and `NodeInSlice`, checked
by `C/SemTestsMemcpy.lean`. The compiler's slice accepts the builtin
since B-4b (*`__builtin_memcpy`, lowered: the intake*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-mc-overlap` | C/Expr | Red.memcpy: overlapping ranges are copied | C/SemTestsMemcpy `memcpy_overlap_ub` | not measured |
| `m4-mc-adjacent` | C/Expr | Red.memcpy: ranges that only touch count as overlapping | C/SemTestsMemcpy `memcpy_adjacent_ok` | not measured |
| `m4-mc-writable` | C/Expr | Red.memcpy: the destination may be read-only | C/SemTestsMemcpy `memcpy_readonly_ub` | not measured |
| `m4-mc-bytes` | C/Expr | Red.memcpy: the bytes are copied as their integer values | C/SemTestsMemcpy `memcpy_copies` | not measured |
| `m4-mc-value` | C/Expr | Red.memcpy: the value is the source pointer | C/SemTestsMemcpy `memcpy_copies` | not measured |
| `m4-mc-noconflict` | C/Expr | Red.memcpy: the operands may conflict | C/SemTestsMemcpy `memcpy_conflict_ub` | not measured |
| `m4-mc-dst-bound` | C/Expr | Red.memcpy: only the first byte of the destination need be in bounds (1 byte resolved) | C/SemTestsMemcpy `memcpy_oob_ub` | not measured |
| `m4-mc-nis` | C/Expr | NodeInSlice: the builtin is outside the slice | C/SemTestsMemcpy `memcpy_inSlice` | not measured |
| `m4-mc-kids` | C/Expr | builtinKids: the builtin does not unfold | C/SemTestsMemcpy `memcpy_unfolds` | not measured |
| `m4-mc-noconflict-count` | C/Expr | Red.memcpy: the count may conflict with the pointer operands | C/SemTestsMemcpy `memcpy_count_conflict_ub` | not measured |
| `m4-mc-settle` | C/Expr | Red.memcpy: the operands' accesses are not settled on return | C/SemTestsMemcpy `memcpy_count_settled` | not measured |
| `m4-mc-offsets` | C/Expr | Red.memcpy: the source's and the destination's offsets are swapped | C/SemTestsMemcpy `memcpy_partial` | not measured |
| `m4-mc-src-bound` | C/Expr | Red.memcpy: only the first byte of the source need be in bounds (1 byte resolved) | C/SemTestsMemcpy `memcpy_src_oob_ub` | not measured |
| `m4-mc-zero-commit` | C/Expr | Red.memcpyZero: an extra commit of the raw destination after the checks forces the upper choice when its class is still unchosen (killed on a destination valid under both candidates) | C/SemTestsMemcpy `memcpy_zero_keeps_amb` | not measured |
| `m4-mc-zero-guard` | C/Expr | Red.memcpy: also for 0 bytes, so an empty copy may commit | C/SemTestsMemcpy `memcpy_zero_keeps_amb` | not measured |
| `m4-mc-zero-null` | C/Expr | Red.memcpyZero: the destination need not be a valid pointer | C/SemTestsMemcpy `memcpy_zero_null_ub` | not measured |
| `m4-mc-zero-writable` | C/Expr | Red.memcpyZero: an empty copy into a read-only object is defined (the destination is checked as a source, `ZeroArg`, not `ZeroDst`) | C/SemTestsMemcpy `memcpy_zero_readonly_ub` | not measured |
| `m4-mc-zero-null-src` | C/Expr | Red.memcpyZero: the source need not be a valid pointer | C/SemTestsMemcpy `memcpy_zero_null_src_ub` | not measured |
| `m4-mc-zero-value` | C/Expr | Red.memcpyZero: the value is the source pointer | C/SemTestsMemcpy `memcpy_zero_result` | not measured |
| `m4-mc-zero-settle` | C/Expr | Red.memcpyZero: the operands' accesses are not settled on return | C/SemTestsMemcpy `memcpy_zero_result` | not measured |
| `m4-mc-zero-amb-lo` | C/Mem | Mem.ZeroArg: an ambiguous pointer cannot be taken as just past its lower block | C/SemTestsMemcpy `memcpy_zero_amb_lo_ok` | not measured |
| `m4-mc-zero-bound` | C/Mem | Mem.ZeroArg: a pointer beyond just past its object is valid | C/SemTestsMemcpy `memcpy_zero_beyond_ub` | not measured |
| `mz-lo-wrong-side` | C/Mem | Mem.ZeroPick.lo: a pointer valid only as just past its lower block records the upper choice | C/SemTestsMemcpy `memcpy_zero_amb_lo_ok` | not measured |
| `mz-hi-wrong-side` | C/Mem | Mem.ZeroPick.hi: a pointer valid only at the start of its upper block records the lower choice | C/SemTestsMemcpy `memcpy_zero_amb_hi_commits` | not measured |
| `mz-both-one-premise` | C/Mem | Mem.ZeroPick.both: a pointer valid under its lower candidate only may also keep both, leaving the choice unrecorded | C/SemTestsMemcpy `memcpy_zero_amb_lo_ok` | not measured |
| `mz-no-pick` | C/Expr | Red.memcpyZero: the memory after the copy is the memory before it, so a pick is not recorded | C/SemTestsMemcpy `memcpy_zero_amb_hi_commits` | not measured |
| `mz-src-writable` | C/Expr | Red.memcpyZero: the source must be writable too (ZeroDst), so a source with one read-only candidate is picked and one with two is rejected | C/SemTestsMemcpy `memcpy_zero_src_keeps_amb` | not measured |
| `m4-mc-adjacent-up` | C/Expr | Red.memcpy: a destination just below the source counts as overlapping | C/SemTestsMemcpy `memcpy_adjacent_ok` | not measured |
| `m4-mc-adjacent-down` | C/Expr | Red.memcpy: a destination just above the source counts as overlapping | C/SemTestsMemcpy `memcpy_adjacent_ok` | not measured |
| `m4-mc-commit-d` | C/Expr | Red.memcpy: the destination's use does not pick its block | C/SemTestsMemcpy `memcpy_commits_amb` | not measured |
| `m4-mc-commit-s` | C/Expr | Red.memcpy: the source's use does not pick its block | C/SemTestsMemcpy `memcpy_commits_amb` | not measured |

Two changes to the empty copy's picks have no mutation. Giving the
source's pick, still run in `m₁` after the destination's, the pointer
`m.norm s` rather than `m₁.norm s` is equivalent: a destination pick is
valid for the source too (`ZeroDst` implies `ZeroArg`; a source linked
to the destination has the same ordered pair of candidates, since a link
joins only ambiguities at the same boundary, `SameObj.ambLink`), and
`Mem.commit` keeps an existing choice, so both record the same choices
and have the same steps (`memcpy_zero_same_amb` checks the result). Running the
source's pick itself in `m` drops the destination's pick; on reachable
inputs a source's pick records nothing (after `Mem.norm` an unresolved
ambiguity's candidates are both live objects, so `ZeroArg` holds for
both and the pick is `both`), so it returns the memory `mz-no-pick` does, so it is not a separate
mutation, and `memcpy_zero_pick_result` is a further regression of
`mz-no-pick`. And `InstrStep.copyZero`
(`IR/Instr/Sem.lean`) is not trusted code: that it takes the same picks
as `Red.memcpyZero` is what the lowering proof
(`Proof/Lower/ExprMemcpy.lean`) uses in both directions, and
`IR/Lc/SemTests.lean` `lc_copyZero_pick` checks it on a fixture. A
commit keyed on the identifier rather than its representative is
`c440-commit-key-self` (#440 PR 2); `memcpy_zero_linked_alias` fails
under that edit too, and is a regression of it for the empty copy
rather than a second mutation.

## Milestone 4, `__builtin_memcpy`, lowered: the intake (B-4b)

The intake of `__builtin_memcpy` of a constant size (`Slice.memcpyLen?`,
`Slice.checkMemcpyPtr`, `Typed.memcpyPtrOk`, the `void *` result of
`Typed`'s `pointerToPointer` rule, and `Slice.checkExpr`'s `discarded`,
which admits the builtin only where its value is discarded). `forbidden?` no longer refuses the
builtin, so `m4-bi-slice1-memcpy` is gone, and `m4-trap-slice1` and
`m4-ovf-slice-mul-refused` add their refusal after the floating builtins'
instead. The lowering (`Compile.Lower`) is untrusted and has no
mutations (*Scope*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-mc-slice-len` | Frontend/Slice | memcpyLen?: a size of 4097 bytes is admitted | tests/lean/IntakeTests `memcpy_sizes` | not measured |
| `m4-mc-slice-used` | Frontend/Slice | checkExpr: a `__builtin_memcpy` whose value is used is admitted | tests/lean/IntakeTests `memcpy_value_discarded` | not measured |

## builtins2: object sizes, overflow predicates, the checking functions, fabs and sqrt

`__builtin_object_size` and `__builtin_dynamic_object_size`
(`objSizeUnknown`, `Red.objectSize`), the overflow predicates
(`FitsBits`, `Red.overflowP`, `builtinKids`, `NodeInSlice`), the
contract shape of the checking functions (`ChkSpec`, `chkSpec?`,
`Contract.chk`), and `__builtin_fabs` and `__builtin_sqrt`
(`fltBuiltinOp`, `Red.fltBuiltin`), each killed by a test in
`VerifiedCC/C/SemTestsBuiltins2.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `b2-os-max` | C/Builtins | objSizeUnknown: types 0 and 1 answer 0 | C/SemTestsBuiltins2 `objsize_step` | not measured |
| `b2-os-min` | C/Builtins | objSizeUnknown: types 2 and 3 answer (size_t)-1 | C/SemTestsBuiltins2 `objsize_values` | not measured |
| `b2-os-type1` | C/Builtins | objSizeUnknown: type 1 is a lower bound | C/SemTestsBuiltins2 `objsize_only_step` | not measured |
| `b2-os-type-kind` | C/Expr | Red.objectSize: (size_t)-1 is computed in long, not the type of the node | C/SemTestsBuiltins2 `objsize_step` | not measured |
| `b2-os-unfold` | C/Expr | builtinKids: the operand of an object size is evaluated | C/SemTestsBuiltins2 `objsize_only_step` | not measured |
| `b2-ovfp-flag` | C/Expr | Red.overflowP: the value is whether the result fit | C/SemTestsBuiltins2 `ovfp_step` | not measured |
| `b2-ovfp-settle` | C/Expr | Red.overflowP: the operands' accesses stay unsettled | C/SemTestsBuiltins2 `ovfp_step` | not measured |
| `b2-ovfp-noconflict` | C/Expr | Red.overflowP: the operands may conflict | C/SemTestsBuiltins2 `ovfp_conflict_ub` | not measured |
| `b2-ovfp-eval-c` | C/Expr | builtinKids: an effect-free c of an overflow predicate is evaluated | C/SemTestsBuiltins2 `ovfp_kids` | not measured |
| `b2-ovfp-effect-c` | C/Expr | builtinKids: a c with a side effect is dropped, not stuck | C/SemTestsBuiltins2 `ovfp_kids` | not measured |
| `b2-ovfp-nis` | C/Expr | NodeInSlice: an overflow predicate is not in the slice | C/SemTestsBuiltins2 `ovfp_conflict_ub` | not measured |
| `b2-fits-unsigned` | C/Builtins | FitsBits: a negative result fits an unsigned range | C/SemTestsBuiltins2 `ovfp_values` | not measured |
| `b2-fits-signed` | C/Builtins | FitsBits: the signed range has one bit more | C/SemTestsBuiltins2 `ovfp_values` | not measured |
| `b2-chk-fires-le` | C/Builtins | ChkSpec.Fires: the check fires when the copy just fits | C/SemTestsBuiltins2 `chk_fits_no_abort` | not measured |
| `b2-chk-firesv` | C/Builtins | ChkSpec.FiresV: a call whose check fires is not credited | C/SemTestsBuiltins2 `chk_fires_aborts` | not measured |
| `b2-chk-abort-ops` | C/Builtins | ChkAbort: the abort may write memory | C/SemTestsBuiltins2 `chk_fires_aborts` | not measured |
| `b2-chk-content-unknown` | C/Builtins | ChkSpec.MayFire: a content check may fire with the unknown size | C/SemTestsBuiltins2 `chk_unknown_never_fires` | not measured |
| `b2-chk-flag` | C/Builtins | ChkSpec.MayFire: a zero flag may abort | C/SemTestsBuiltins2 `chk_flag` | not measured |
| `b2-chk-fired-only-abort` | C/Builtins | Contract.chk: a check that fired may respond as the unchecked function | C/SemTestsBuiltins2 `chk_fires_aborts` | not measured |
| `b2-chk-diverge` | C/Builtins | Contract.chk: a check that fired may diverge | C/SemTestsBuiltins2 `chk_fires_aborts` | not measured |
| `b2-chk-pre` | C/Builtins | Contract.chk: the precondition is the unchecked function's on all the arguments | C/SemTestsBuiltins2 `chk_unknown_never_fires` | not measured |
| `b2-chk-type` | C/Builtins | Contract.chk: no prototype | C/SemTestsBuiltins2 `chk_flag` | not measured |
| `b2-chk-baseargs` | C/Builtins | ChkSpec.baseArgs: os and flag are kept | C/SemTestsBuiltins2 `chk_baseArgs` | not measured |
| `b2-chk-extra-flag` | C/Builtins | ChkSpec.extra: the flag is kept | C/SemTestsBuiltins2 `chk_baseArgs` | not measured |
| `b2-chk-table-memcpy` | C/Builtins | chkSpec?: __memcpy_chk checks its os against d | C/SemTestsBuiltins2 `chk_table` | not measured |
| `b2-chk-table-snprintf` | C/Builtins | chkSpec?: __snprintf_chk has no flag | C/SemTestsBuiltins2 `chk_table` | not measured |
| `b2-flt-fabs-op` | C/Builtins | fltBuiltinOp: __builtin_fabs negates | C/SemTestsBuiltins2 `fltb_kids` | not measured |
| `b2-flt-sqrt-op` | C/Builtins | fltBuiltinOp: __builtin_sqrt is fabs | C/SemTestsBuiltins2 `sqrt_step` | not measured |
| `b2-flt-settle` | C/Expr | Red.fltBuiltin: the operand's accesses stay unsettled | C/SemTestsBuiltins2 `fabs_step` | not measured |
| `b2-flt-kids` | C/Expr | builtinKids: __builtin_fabs and __builtin_sqrt do not unfold | C/SemTestsBuiltins2 `fltb_kids` | not measured |
| `b2-flt-nis` | C/Expr | NodeInSlice: __builtin_fabs is not in the slice | C/SemTestsBuiltins2 `fltb_indet_ub` | not measured |
| `b2-flt-domain` | C/Expr | Red.fltBuiltin: a sqrt with a domain error steps (errno ignored) | C/SemTestsBuiltins2 `sqrt_step` | not measured |
| `b2-flt-domain-zero` | C/Builtins | sqrtDomainError: -0.0 is a domain error | C/SemTestsBuiltins2 `sqrt_domain` | not measured |
| `b2-chk-strcpy-early` | C/Builtins | ChkSpec.FiresV: a string function refuses an os of 0 before it reads the source | C/SemTestsBuiltins2 `chk_content_zero` | not measured |
| `b2-chk-table-strncat` | C/Builtins | chkSpec?: __strncat_chk reads its strings before it refuses an os of 0 | C/SemTestsBuiltins2 `chk_strcat_zero` | not measured |
| `b2-chk-content-zero` | C/Builtins | ChkSpec.Fires: an os of 0 does not fire a check decided by the formatted output | C/SemTestsBuiltins2 `chk_content_zero` | not measured |
| `b2-chk-content-zero-v` | C/Builtins | ChkSpec.FiresV: an os of 0 does not make a check decided by the formatted output defined | C/SemTestsBuiltins2 `chk_content_zero` | not measured |
| `b2-ovfp-order` | C/Expr | builtinKids: an overflow predicate evaluates its first two operands swapped | C/SemTestsBuiltins2 `ovfp_kids_order` | not measured |
| `b2-sqrt-indet` | C/Expr | RedUB.sqrtOperand: sqrt on an indeterminate operand is not undefined (stuck) | C/SemTestsBuiltins2 `sqrt_indet_ub` | not measured |
| `b2-sqrt-indet-all` | C/Expr | RedUB.sqrtOperand: every sqrt redex is undefined, a domain error included | C/SemTestsBuiltins2 `sqrt_step` | not measured |
| `b2-chk-late-envstep` | C/Builtins | ChkLate: a late check may make operations (envStep) before it aborts, which the call does not remember | C/SemTestsBuiltins2 `chk_content_known` | not measured |
| `b2-chk-proj-ev` | C/Builtins | chkProjEv: the call of a checking function is kept as it is | C/SemTestsBuiltins2 `chk_proj` | not measured |
| `b2-chk-proj-log` | C/Builtins | Contract.chk: the unchecked function's contract sees the trace unprojected | C/SemTestsBuiltins2 `chk_unknown_never_fires` | not measured |

## `int main(int argc, char *argv[])`: the semantics (semantics first)

The program's arguments (`ProgArgs`, `ArgStrs`, `ArgsMem`, `Mem.allocArg`,
`argStrBytes`, `argvBytes`, `ArgvParams` in `C/Args.lean`) and the boot of
`main` with them (`MainDef`, `mainArgs`, `CStep.boot`, `CStep.bootParamsUB`,
`closedInit` in `C/Closed.lean`), checked by `C/SemTestsMainArgv.lean`.
The intake is unchanged (closing is not in the main theorems).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ma-mainargs-argc` | C/Closed | mainArgs: argc is one more than the number of arguments | C/SemTestsMainArgv `boot_argv` | not measured |
| `ma-mainargs-argv` | C/Closed | mainArgs: argv points to argv[1], not argv[0] | C/SemTestsMainArgv `boot_argv` | not measured |
| `ma-maindef-argv` | C/Closed | MainDef: int main(int argc, char *argv[]) is not booted | C/SemTestsMainArgv `argv_main_booted` | not measured |
| `ma-boot-params-ub` | C/Closed | CStep.bootParamsUB: startup is undefined even when the parameters of main can be placed | C/SemTestsMainArgv `void_main_boot_defined` | not measured |
| `ma-boot-params-ub-fires` | C/Closed | CStep.bootParamsUB: startup is never undefined, even when the parameters of main cannot be placed | C/SemTestsMainArgv `params_unfit_ub` (designated) | not measured |
| `ma-boot-ub` | C/Closed | CStep.bootUB: undefined static initialisers never make the startup undefined | C/SemTestsMainArgv `static_init_ub_at_boot` | not measured |
| `ma-init-ok` | C/Closed | closedInit: the arguments need not be strings a host can supply | C/SemTestsMainArgv `nul_arg_not_initial` | not measured |
| `ma-init-fit` | C/Closed | closedInit: the arguments need not fit in memory | C/SemTestsMainArgv `huge_arg_not_initial` | not measured |
| `ma-args-consistent` | C/Args | ArgsMem: the arguments' objects need no consistent placement | C/SemTestsMainArgv `huge_arg_not_initial` | not measured |
| `ma-args-nul` | C/Args | ProgArgs.OK: a string may contain a null character | C/SemTestsMainArgv `args_nul_not_ok` | not measured |
| `ma-args-argc` | C/Args | ProgArgs.OK: argc need not be representable in int | C/SemTestsMainArgv `args_argc_range` | not measured |
| `ma-str-null` | C/Args | ArgStrs: a string's object has no terminating null character | C/SemTestsMainArgv `args2_mem` | not measured |
| `ma-str-bytes` | C/Args | argStrBytes: the strings hold zeros, not their characters | C/SemTestsMainArgv `argv_reads` | not measured |
| `ma-argv-null` | C/Args | argvBytes: argv[argc] is not a null pointer | C/SemTestsMainArgv `argv_null_end` | not measured |
| `ma-argv-size` | C/Args | ArgsMem: the array argv has no element argv[argc] | C/SemTestsMainArgv `args2_mem` | not measured |
| `ma-alloc-writable` | C/Args | Mem.allocArg: the arguments' objects are read-only | C/SemTestsMainArgv `argv_str_writable` | not measured |
| `ma-alloc-shared` | C/Args | Mem.allocArg: the arguments' objects are not shared with the environment | C/SemTestsMainArgv `argStrs_shared` | not measured |
| `ma-alloc-owner` | C/Args | Mem.allocArg: the arguments' objects are the units' | C/SemTestsMainArgv `argStrs_shared` | not measured |
| `ma-alloc-exposed` | C/Args | Mem.allocArg: the arguments' objects are not exposed | C/SemTestsMainArgv `argStrs_shared` | not measured |
| `ma-alloc-addr` | C/Args | Mem.allocArg: the arguments' objects are not at the addresses the environment chose | C/SemTestsMainArgv `argStrs_shared` | not measured |
| `ma-alloc-ty` | C/Args | Mem.allocArg: the arguments' objects have an unknown declared type | C/SemTestsMainArgv `args_untyped` | not measured |
| `ma-params-int` | C/Args | ArgvParams: argc may have any type | C/SemTestsMainArgv `long_argc_not_booted` | not measured |
| `ma-boot-vol` | C/Closed | CStep.boot: volatile parameters of main are not initialised by volatile writes | C/SemTestsMainArgv `vol_argc_booted` | not measured |
| `ma-params-const` | C/Args | ArgvParams: the characters may be qualified (const char **argv) | C/SemTestsMainArgv `const_argv_not_booted` | not measured |
| `ma-params-envp` | C/Args | ArgvParams: further parameters (char **envp) are allowed | C/SemTestsMainArgv `envp_main_not_booted` | not measured |

## Milestone 4, volatile, part (a): the semantics of volatile accesses

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4v-read-stored` | C/Step | VolStep.load: the read's value is not tied to the value stored | C/SemTestsVolatile `vol_read_only_stored` | not measured |
| `m4v-read-silent` | C/Expr | Red.load: a volatile lvalue is read silently | C/SemTestsVolatile `vol_read_not_silent` | not measured |
| `m4v-read-addr` | C/Step | VolStep.load: the event has the block's address, not the accessed byte's | C/SemTestsVolatile `vol_read_stored_value` | not measured |
| `m4v-store-value` | C/Step | VolStep.store: the event's value is not tied to the stored value | C/SemTestsVolatile `vol_store_value_is_event` | not measured |
| `m4v-store-clash` | C/Step | VolStep.store: no `WriteClash` check, so `v = (v = 1)` is defined | C/SemTestsVolatile `vol_store_clash_ub` | not measured |
| `m4v-comma-settle` | C/Expr | Red.commaL: the sequence point does not settle (the change of `c-r1-comma-settle`), so `v = (v = 1, 2)` is undefined | C/SemTestsVolatile `vol_comma_order` | C/SemTestsR1 `seq_point_settles` (not measured) |
| `m4v-ub-none` | C/Step | VolRedex: a volatile read is never a volatile redex, so one with no step is stuck, not undefined | C/SemTestsVolatile `vol_misaligned_ub` | C/SemTestsVolatile `vol_misaligned_step_ub` (not measured) |
| `m4v-not-recorded` | C/Step | Step.vol: the event is not recorded for the pending external call | C/SemTestsVolatile `vol_step_event` | not measured |
| `m4v-record-internal` | C/Step | recordEv: an event under an internal call's frame is not recorded for the pending call below it | C/SemTestsVolatile `vol_step_event_internal` | not measured |
| `m4v-init-silent` | C/Step | Step.initV: initialising a volatile object is silent | C/SemTestsVolatile `vol_init_not_silent` | not measured |
| `m4v-init-noevent` | C/Step | Step.initVol: the initialisation makes no event | C/SemTestsVolatile `vol_init_event` | not measured |
| `m4v-zero-silent` | C/Step | Step.initZero: zeroing an element of a volatile array is silent | C/SemTestsVolatile `vol_zero_not_silent` | not measured |
| `m4v-zero-array` | C/Subobject | hasVolatile: an array of volatile elements has no volatile part, so it is zeroed silently in one step | C/SemTestsVolatile `vol_zero_all_split` | not measured |
| `m4v-param-entry` | C/Step | CallStep.internalVol: the call enters the body without writing the volatile parameters | C/SemTestsVolatile `call_vol_param_entry` | not measured |
| `m4v-callin-entry` | C/Step | Step.callInVol: the callback enters the body without writing the volatile parameters | C/SemTestsVolatile `callIn_vol_param_entry` | not measured |
| `m4v-param-all` | C/Step | volEntry: every parameter is written, not only the volatile ones | C/SemTestsVolatile `vol_param_entry` | not measured |
| `m4v-param-read-vol` | C/Step | paramRead: the bound value is read through a volatile lvalue (an extra read event) | C/SemTestsVolatile `vol_param_entry` | not measured |
| `m4v-fe-discard` | LeanCFrontend Elab/Body (scratch copy) | an expression statement without lvalue conversion, so `v;` does not read `v` | C/SemTestsVolatileFrontend `frontend_discarded_volatile_read` | not measured |
| `m4v-ptr-expose-init` | C/Step | Step.initVol: the event's value is `ToAbi`'s, which exposes a pointer's pointee | C/SemTestsVolatile `vol_ptr_init_private` | not measured |
| `m4v-ptr-expose-load` | C/Step | VolStep.load: the event's value is `ToAbi`'s, which exposes a pointer's pointee | C/SemTestsVolatile `vol_ptr_load_private` | not measured |
| `m4v-ptr-expose-store` | C/Step | VolStep.store: the event's value is `ToAbi`'s, which exposes a pointer's pointee | C/SemTestsVolatile `vol_ptr_store_private` | not measured |
| `m4v-placed` | C/Step | Step.volUB: no `Mem.RevealMore`, so an access undefined for some placements only is defined | C/SemTestsVolatile `vol_bool_placement_ub` | not measured |
| `m4v-zero-order` | C/Step | Step.initZeroVol: the last pending step is taken, so a volatile element may be zeroed before an earlier one | C/SemTestsVolatile `vol_zero_all_in_order` | not measured |
| `m4v-zero-split` | C/Step | Step.initZeroSplit: never applies to a volatile array, so `volatile int a[2] = {};` is stuck | C/SemTestsVolatile `vol_zero_all_split` | not measured |
| `m4v-record-all` | C/Step | recordEv: the event is recorded for every pending external call, not only the nearest | C/SemTestsVolatile `vol_step_event_nearest` | not measured |
| `m4v-param-unrevealed` | C/Step | Step.initVol: the block must already be revealed, so a fresh volatile parameter is never written | C/SemTestsVolatile `vol_param_entry_trace` | not measured |

## Structures and unions after PR #69 (`switch`)

`Slice.compStmt` had no case for `switch`,
`case`, `default` (or `label`), so a structure or union operation in a
`switch` went unchecked; it now reaches them.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-rb69-comp-switch` | Frontend/Slice | compStmt: a `switch` body unchecked | tests/lean/StructsTests `comp_stmt_switch` | not measured |
| `m4s-rb69-comp-case` | Frontend/Slice | compStmt: a `case` or `default` statement unchecked (labels still checked) | tests/lean/StructsTests `comp_switch_source` | not measured |
| `m4s-rb69-comp-switch-ctl` | Frontend/Slice | compStmt: a `switch`'s controlling expression unchecked | tests/lean/StructsTests `comp_switch_source` | not measured |
| `m4s-rb69-comp-label` | Frontend/Slice | compStmt: a labelled statement unchecked | tests/lean/StructsTests `comp_stmt_switch` | not measured |

## Issue 70 (the one-pass branch check)

`imageProblems` checks our direct branches with `callTargetProblemsFast`:
the program laid out once, its labels and the directives at each address
in hash maps (the first of each), and each piece's directives numbered
in one pass. `callTargetProblemsFast_eq` proves it equal to
`callTargetProblems`, the specification, which is now
`callTargetProblemsWith` given `Linked.addr`, `fetchOk` and
`Piece.withAddrs`. `img-call-target`, `-call-target-ext`,
`-call-dest-label`, `-const-add` and `-jcc-dest` were updated for the
generalized text (`callTargetProblemsWith`, `constValueWith`,
`branchDestsWith`); they now mutate both versions. A change to the fast
version's meaning (its hash maps, `addrsFrom`, its fetch test) breaks
`callTargetProblemsFast_eq` in ImageCheck itself, so it is rejected by
the proof and listed here as no mutation (a mutation must keep the
mutated file compiling; `i70-fast-fetch-any`, which did not, is dropped
for issue #95).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i70-image-slow-calltarget` | Target/ImageCheck | imageProblemsFast (the driver's, since issue 116): the quadratic callTargetProblems | VerifiedCC/Target/ImageTests `call_target_fast` (the constants `imageProblems` and `imageProblemsFast` use) | not measured |

## Issue 95 (Codex on PR #93)

`startsAt` indexes each run of directives at one address once, by
`runsAt` (one entry per run) computed without stack growth
(`startsAtGo`), not once per directive, which cost the square of a run's
length (many labels at one address). `callTargetProblemsFast` builds no
index when our pieces have no direct branch (`hasBranches`;
`callTargetProblems_of_not_hasBranches`: the specification then reports
nothing). The per-run index is pinned by `call_target_index` (two
entries for 20000 aliased labels); a change to it that keeps its meaning
is not one the proofs (`startsAt_find`) survive, so it has no mutation.
`manyCallsWant 0` expects `f0+1` to have no address (no `f0`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i95-index-eager` | Target/ImageCheck | callTargetProblemsFast: the index built without a direct branch | VerifiedCC/Target/ImageTests `call_target_index` (the constants `callTargetProblemsFast` uses) | not measured |
| `i95-has-branches-any` | Target/ImageCheck | hasBranches: a label of ours counts as a direct branch | VerifiedCC/Target/ImageTests `call_target_index` | not measured |

## Issue 94 (the image check in one pass)

`checkFile` runs `checkFast`, `relocProblemsFast` and
`readBackProblemsFast` (`Target/ImageFast.lean`, `Target/ImageCheck.lean`).
These build the labels' hash map once (`labelMap`, passed to
`modelOfMap`), number each piece's directives in one pass (`addrsOf`),
and compute our pieces' ranges once. `checkFast_eq`,
`relocProblemsFast_eq` and `readBackProblemsFast_eq` prove them equal to
`LinkCheck.check`, `relocProblems` and `readBackProblems`, the
specifications `checkFile_nil` is stated with. The fast checks run the
specifications' own text: `LinkCheck.contentErrors`, `Disasm.decodeErrors`
and `Disasm.disasmErrors` are `contentErrorsWith`, `decodeErrorsWith` and
`disasmErrorsWith` at the model's values and `Piece.withAddrs`, and the
fast checks call the same definitions with `labelMap`'s model and
`addrsOf`. So the `chk-*` and `dis-*` mutations change both, and their
tests still kill them. The mutations below change only the cost. (Until
issue #109, each of `checkFast`, `decodeErrorsFast` and
`disasmErrorsFast` built its own map, and the symbols' check,
`LinkCheck.symOk`, still searched the image's symbols and laid the
program out for each symbol: see *Issue 109*.)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i94-check-slow` | Target/ImageCheck | checkFile: `LinkCheck.check` | VerifiedCC/Target/ImageTests `check_fast` (the constants `checkFile` uses) | not measured |
| `i94-reloc-slow` | Target/ImageCheck | checkFile: `relocProblems` | VerifiedCC/Target/ImageTests `check_fast` | not measured |
| `i94-readback-slow` | Target/ImageCheck | checkFile: `readBackProblems` | VerifiedCC/Target/ImageTests `check_fast` | not measured |

## Issue 109 (the one-pass image check: Codex round 1 on PR #106)

`labelMap` and `callTargetProblemsFast` lay the program out by
`addressed` (`Target/ImageFast.lean`), which builds `Linked.exe`'s
`withAddresses` by accumulation (`layoutRev`, `addressedRev`;
`addressed_eq`), not by Kraken's `withAddresses`, which recurs once for
each directive. `checkFile` builds the labels' map once and passes it to
`checkFast` and `readBackProblemsFast` (so to `decodeErrorsFast` and
`disasmErrorsFast`), which are their specifications at `labelMap L`.
The symbols' check is `LinkCheck.symErrorsWith`, which `symErrors` is an
instance of; `checkFast` runs it with the image's symbols and the
external functions in hash maps and the labels' map (`symErrorsFast`,
`symErrorsFast_eq`). Changes to what these compute break their equality
proofs in ImageFast and ImageCheck, so they have no mutation here; the
relocation cases of ImageTests (`reloc_static`, `reloc_gotpcrel`,
`reloc_by_address`, `reloc_unloaded`) run through both
`relocProblems` and `relocProblemsFast`, and `layout_tail` checks a
relocation at either end of each of our pieces by both. The mutations
below change only the cost.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i109-calltarget-relayout` | Target/ImageCheck | callTargetProblemsFast: `Linked.exe.withAddresses` | VerifiedCC/Target/ImageTests `layout_tail` | not measured |
| `i109-readback-own-map` | Target/ImageCheck | checkFile: the read-back with its own `labelMap` | VerifiedCC/Target/ImageTests `check_fast` (one `labelMap` in `checkFile`) | not measured |

## Issue 116 (the foreign pieces' sort and the labels' addresses)

`checkFile` builds the model by `modelFast` and runs the boundary,
export and dynamic checks by `imageProblemsFast`. `modelFast` is `model`
(`modelWith`) with `foreignPiecesFast`, which orders each foreign
piece's labels (all the foreign labels in one interval of a section
outside our pieces, which may be thousands of definitions) by
`sortByFast`, a merge sort (`List.mergeSort`),
not by `Link.sortBy`, an insertion sort; `sortByFast_eq`
(`Target/ImageFast.lean`) proves them equal, so `foreignPiecesFast_eq`
and `modelFast_eq` hold. `imageProblemsFast` runs
`boundaryProblemsWith`, `exportProblemsWith` and `dynamicProblemsWith`,
which the specifications are at `Linked.addr`, at the labels' map that
`checkFile` already builds (`labelMap_get`), so `imageProblemsFast_eq`
holds. The equality proofs catch a disagreement between a fast path and
its specification; a change to what both compute alike, in a body they
share (`modelWith`, or the `...With` checks: dropping the relocation
check from `dynamicProblemsWith`, say), changes both sides and leaves the
proofs valid, so the regression tests of the checks (the `dyn_*`,
`model_*` and boundary tests) protect the behaviour they share. The
mutations below change only the cost; `image_fast_sort` checks the
constants `checkFile`, `modelFast`, `foreignPiecesFast` and
`imageProblemsFast` use, that `checkFile` builds one `labelMap`, and
that the shared bodies use only their callbacks (no `foreignPieces`,
`Link.sortBy` or `Linked.addr`, and no `labelMap` built again), which no
equality proof can see, and that `sortByFast` is `List.mergeSort`; it
sorts 20,000 labels in ascending order, the insertion sort's worst case,
and in descending order.
`i70-image-slow-calltarget` now changes `imageProblemsFast`, the path
the driver runs; `imageProblemsFast_eq` rewrites both sides by
`callTargetProblemsFast_eq`, so the mutant reaches `call_target_fast`
(Codex round 1 on PR #137).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i116-model-slow` | Target/ImageCheck | checkFile: `model`, not `modelFast` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |
| `i116-image-slow` | Target/ImageCheck | checkFile: `imageProblems`, not `imageProblemsFast` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |
| `i116-sort-insertion` | Target/ImageCheck | foreignPiecesFast: `Link.sortBy` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |
| `i116-boundary-addr` | Target/ImageCheck | imageProblemsFast: the boundary check at `Linked.addr` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |

**Issue #59 (Codex round 4 on PR #51).** The follow-up fixes have these
mutations; `m4s-r3-enum-reach-roots` was updated for the roots of
`checkLinkReach`, now the defined or used globals and functions only.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r4-member-nested-array` | Frontend/Slice | memberAlign: one level of arrays only | tests/lean/StructsTests `comp_member_nested_array` | not measured |
| `m4s-r4-enum-unused` | Frontend/Slice | checkLinkReach: unused declarations' types checked too | tests/lean/StructsTests `enum_reach_unit` | not measured |
| `m4s-r4-enum-unused-fun` | Frontend/Slice | checkLinkReach: unused function declarations' types checked too | tests/lean/DriverTests `enum_reach_unused_fun` | not measured |
| `m4s-r4-enum-used-fun` | Frontend/Slice | checkLinkReach: a declared and called function left to the link check | tests/lean/DriverTests `enum_reach_unused_fun` | not measured |

## Issue 79 (volatile follow-ups of PR #71's third review)

The pinned frontend emits the initialisation steps of a designated
initialiser in layout order, not the list's (C17 6.7.9p19).
`vol_store_not_silent`
shows that no redex rule stores to a volatile lvalue without its event.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i79-store-silent` | C/Expr | Red.assign: no non-volatile premise | VerifiedCC/C/SemTestsVolatile `vol_store_not_silent` | not measured |

## Issue 123 (items 1 and 2: volatile designated initialisers)

`vol_mixed_first` and `vol_mixed_zero_first` (VerifiedCC/C/SemTestsVolatile)
check the order of the explicit and implicit volatile writes of
`volatile int a[3] = { [0] = 1, [2] = 2 };`, whose steps the frontend
emits in layout order (`frontend_mixed_designators`); docs/C-SEMANTICS.md,
*Volatile accesses*, says where the step order differs from C17's list
order, and that `lean-cc` refuses those initialisers (issue #79).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|

### Milestone 4, the floats slice: the C semantics

Floating point in the C semantics (`VerifiedCCSpec/C/Float.lean` and the
floating rules of `Mem.lean`, `Value.lean`, `Program.lean` and
`Expr.lean`; docs/C-SEMANTICS.md, *Floating point*). One mutation per
rule or premise, each killed by a definitions-only test in
`VerifiedCC/C/SemTestsFloat.lean`; the C view's arithmetic is over
`Rat`, so the tests evaluate it with `decide +kernel`. The runs measured
only the named definitions-only test; the compiler's proofs were not
run against the mutants, so whether they also reject them is not
measured (some do use these rules: `Bridge/Access.lean` builds
`Decode.flt` and so depends on its result, and the progress proofs build
`Step.callUB`, `Step.retOutUB` and `CallStep.external`). Run once each
(`-j 8`, the last four with `-j 4`): all 56 killed in their named tests (`flt-decode-sign` survived
the first run, when `nan_bytes` read back only a NaN with the sign bit
clear; it now reads a negative NaN too). The thirty-seven after Codex rounds
1 to 8 on PR #146 cover the restored width premise of `Conv.fltToInt`,
the decoding rule itself (a NaN's store and load round trip), the volatile event value and the width of a
volatile zero write, the calls and returns outside the domain
(`isFltTy`, each part of `FltCallOut`, its use in `Step.callUB`, the
result premise of `CallStep.external`, `Step.retOutUB` and its indeterminate
case, the floating exception of `EnvViolation.callIn`, `ArgsReadable` and
`Step.callInFltUB` with its layout premise `ParamsLaidOut`), the default
argument promotion of a `float`, a volatile `double` read's event, and binary32
arithmetic (addition and multiplication), comparison and unary minus,
in the node's format, through the expression rules. The calls and returns outside the domain are tested by
behaviour, not only by the rules' statements: `fltCallOut_no_ub`,
`external_flt_no_call`, `retOut_flt_no_ub`, `callIn_flt_no_ub`,
`callIn_unreadable_no_ub` and `callIn_ldouble_no_ub` show that such a state has
no step to undefined behaviour, or no call, so a mutant that admits one
falsifies them. Two
premises have no mutation: `Step.callInFltUB`'s floating parameter (without
it, the rule adds only callbacks with no floating parameter whose
parameters cannot be placed for any arguments; for those `ArgsReadable`
is `OfAbiList`, and `callInUB` already makes them undefined for the
arguments read, up to the ambiguity counter `OfAbi.ptr` advances, so the
mutant has no definitions-only witness) and `Decode.flt`'s byte premises (shared with `Decode.int`, whose
mutations cover them).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `flt-toint-range` | C/Float | fltToInt: the range of `(int)` admits INT_MAX + 1 | C/SemTestsFloat `toInt_boundaries` | not measured |
| `flt-toint-bool` | C/Value | Conv.fltToInt: to `_Bool` by truncation | C/SemTestsFloat `conv_toBool_not_trunc` | not measured |
| `flt-toint-kind` | C/Value | Conv.fltToInt: the usual arithmetic conversions may convert to an integer | C/SemTestsFloat `usualArith_not_toInt` | not measured |
| `flt-slice-tobool` | C/Value | ConvInSlice: a truncating conversion to `_Bool` is in the slice | C/SemTestsFloat `slice_toBool_not_trunc` | not measured |
| `flt-fromint-width` | C/Value | Conv.intToFlt: a `__int128` converts through its low 64 bits | C/SemTestsFloat `int128_toFlt_not_low64` | not measured |
| `flt-fromint-signed` | C/Float | intToFlt: an unsigned operand converts as signed | C/SemTestsFloat `fromInt` | not measured |
| `flt-cmp-nan` | C/Float | fltCmp: `a < b` is `!(a >= b)` | C/SemTestsFloat `compare` | not measured |
| `flt-truth-bits` | C/Float | fltTruth: the bits' truth (`-0.0` true) | C/SemTestsFloat `truth_float` | not measured |
| `flt-neg-sub` | C/Float | fltNeg: `-x` is `0 - x` | C/SemTestsFloat `neg_not_sub` | not measured |
| `flt-arith-ref` | C/Float | FltArith: only the reference result | C/SemTestsFloat `zero_div_zero` | not measured |
| `flt-narrow-ub` | C/Float | FltConv: double to float has no result | C/SemTestsFloat `convert` | not measured |
| `flt-copy-any` | C/Float | FltConv: double to double need not keep the bits | C/SemTestsFloat `convert` | not measured |
| `flt-decode-sign` | C/Mem | fltOfBytes: the sign bit dropped | C/SemTestsFloat `nan_bytes` | not measured |
| `flt-encode-width` | C/Mem | encode: a double stored as 4 bytes | C/SemTestsFloat `nan_bytes` | not measured |
| `flt-init-width` | C/Program | initItemBytes: a double initialiser of 4 bytes | C/SemTestsFloat `init_double_bytes` | not measured |
| `flt-const-fmt` | C/Expr | Red.floatConst: the format need not be the type's | C/SemTestsFloat `floatConst_double` | not measured |
| `flt-arith-conflict` | C/Expr | Red.farith: conflicting unsequenced operands defined | C/SemTestsFloat `farith_conflict_ub` | not measured |
| `flt-cmp-conflict` | C/Expr | Red.cmpFlt: conflicting unsequenced operands defined | C/SemTestsFloat `cmpFlt_conflict_ub` | not measured |
| `flt-slice-rem` | C/Expr | NodeInSlice: a floating `%` is in the slice | C/SemTestsFloat `slice_no_fmod` | not measured |
| `flt-decode-canon` | C/Mem | Decode.flt: a NaN read back canonical | C/SemTestsFloat `decode_nan` | not measured |
| `flt-vol-bits` | C/Value | VolAbi.f64: the event value is not the bits | C/SemTestsFloat `vol_double_bits` | not measured |
| `flt-isflt-double` | C/Float | noAbiTy: a `double` has no ABI value | C/SemTestsFloat `noAbiTy_cases` | not measured |
| `flt-f32-arith-ref` | C/Float | FltArith.f32: the reference result only | C/SemTestsFloat `zero_div_zero_float` | not measured |
| `flt-cmp-eq` | C/Float | fltCmp: float `==` never true | C/SemTestsFloat `cmpFlt_float_eq` | not measured |
| `flt-fltout-args` | C/Step | FltCallOut: a `long double` argument to the environment is undefined | C/SemTestsFloat `fltCallOut_ext_arg` | not measured |
| `flt-fltout-ret` | C/Step | FltCallOut: a `long double` result from the environment is undefined | C/SemTestsFloat `fltCallOut_ext_ret` | not measured |
| `flt-fltout-ext` | C/Step | FltCallOut: drops the external-block check, so a `long double` call to a unit's function (compatible, its precondition met) is out too | C/SemTestsFloat `not_fltCallOut_unit` | not measured |
| `flt-fltout-extok` | C/Step | FltCallOut: an incompatible call to the environment is out | C/SemTestsFloat `not_fltCallOut_ext_incompat` | not measured |
| `flt-fltout-pre` | C/Step | FltCallOut: a failed precondition is out | C/SemTestsFloat `not_fltCallOut_ext_pre` | not measured |
| `flt-fltout-pass` | C/Step | FltCallOut: an indeterminate argument is out | C/SemTestsFloat `not_fltCallOut_indet` | not measured |
| `flt-fltout-nc` | C/Step | FltCallOut: conflicting operands are out | C/SemTestsFloat `not_fltCallOut_conflict` | not measured |
| `flt-fneg-fmt` | C/Expr | Red.fneg: always binary64 | C/SemTestsFloat `fneg_zero` | not measured |
| `flt-fltout-void` | C/Step | FltCallOut: a missing return value as an argument is out | C/SemTestsFloat `not_fltCallOut_void` | not measured |
| `flt-decode-off` | C/Mem | Decode.flt: no decoding | C/SemTestsFloat `nan_round_trip` | not measured |
| `flt-retoutub-indet` | C/Step | Step.retOutUB: an indeterminate `long double` return is out | C/SemTestsFloat `retOutUB_indet` | not measured |
| `flt-mul-add` | C/Float | fltBinOp: `*` is addition | C/SemTestsFloat `farith_float_mul` | not measured |
| `flt-callub-out` | C/Step | Step.callUB: a call outside the domain is undefined | C/SemTestsFloat `fltCallOut_no_ub` | not measured |
| `flt-ext-ret` | C/Step | CallStep.external: a `long double` result is called | C/SemTestsFloat `external_flt_no_call` | not measured |
| `flt-initzero-width` | C/Step | Step.initZeroVol: `abiWidth`, none for a `double` | C/SemTestsFloat `initZeroVol_double` | not measured |
| `flt-retoutub` | C/Step | Step.retOutUB: a `long double` return is undefined | C/SemTestsFloat `retOut_flt_no_ub` | not measured |
| `flt-fneg-kind` | C/Expr | Red.fneg: negates in the operand's format, not the node's | C/SemTestsFloat `fneg_mismatch` | not measured |
| `flt-promote-tag` | C/Value | Conv.fltToFlt: no default argument promotion | C/SemTestsFloat `promote_float` | not measured |
| `flt-vol-f64-off` | C/Value | VolAbi.f64: no ABI value for a volatile `double` | C/SemTestsVolatile `vol_read_double` | not measured |

### Milestone 4, the complex types: the C semantics

`float _Complex` and `double _Complex` in the C semantics
(`VerifiedCCSpec/C/Complex.lean` and the complex rules of `Mem.lean`,
`Layout.lean`, `Value.lean`, `Expr.lean`, `Step.lean` and `Float.lean`;
docs/C-SEMANTICS.md, *Complex types*). One mutation per rule or premise,
each killed by a definitions-only test in
`VerifiedCC/C/SemTestsComplex.lean`. A mutation of GCC's multiplication
and division algorithms is killed by `muldiv` (concrete products and
quotients, each computed with the x86 result of every operation and so a
result the semantics permits, `runX86_results`) or by `differential`
(the same runs against the frontend's interpreter on every combination of
special parts, the ends of the range and pseudo-random operands). The
runs measured only the named test; whether the compiler's proofs also
reject a mutant is not measured. Run once each (`-j 8`): 58 of the 62
killed in their named tests on the first run; the other four were
rejected elsewhere and were changed and rerun once (`-j 4`), all killed
in their named tests: `cx-recover-inf` names `differential` (no example
of `muldiv` reaches that recovery), `cx-arith-parts` names
`carith_add_only` (the mutant first breaks the helper `cplxArith_run`),
`cx-part-whole` checks an offset of 0 instead of dropping the premise
(which left a variable of the rule unused), and `cx-carith-kind` keeps
the format complex (with any format, `Red.carith` applied to integer
kinds and broke `SemTests`). The four after Codex round 1 on PR #167
(`cx-volub-load`, `cx-volub-store`, `cx-part-commit`, `cx-same-overlap`)
cover the undefined invalid volatile accesses, the commit of an
ambiguous pointer by `__real__`, and the conflict between a whole
complex object and a part (`Touch.Same`); all killed in their named
tests. The three after Codex round 2
(`cx-scale-nan`, `cx-part-align`, `cx-volub-valid`) cover the scaling's
kept NaN, the alignment of a complex operand of `__real__` and
`__imag__`, and a valid volatile complex read staying stuck; all killed
in their named tests (`-j 3`). The hunks that the complex rules had
moved were retargeted, each to the same change of its rule, and rerun
once, all killed in their named tests: `c-truth-indet` (the fallback of
`truth`, now after the complex case), `m4v-ub-none` (`VolRedex`'s read
case, now on two lines), `flt-isflt-double` (`isFltTy`, now with a
complex case), and `cx-div64-halve` and `cx-div64-up` (the scaling, now
`cscale`). After Codex round 3, `double _Complex` division follows GCC
where lean-c-frontend's profile entry does not (`gcc_boundaries`). The
three new mutants (`cx-div64-larger`, `cx-div64-tiny`,
`cx-div64-min-eq`) each restore one of the entry's conditions. The hunks
of `cx-div64-halve`, `cx-div64-up` and `cx-div64-alt` were moved to the
new conditions. All six were run once (`-j 6`), and each was killed in
its named test. After Codex round 4, `Touch.Same` has the
rule it had before this PR (the same bytes, or a byte access within the
other), plus overlap when either access is of a whole complex object
(`Touch.cplx`), so overlapping union members of other types stay
different objects. `cx-same-overlap` now drops the complex case,
`cx-same-any` ignores the flag (killed by `union_members_defined`),
`cx-touch-flag` makes no load of a complex chunk flagged, and
`cx-div64-min-eq2` covers the second Smith branch; `c-r4-char-alias` and
`c-r4-char-alias-span` are again main's changes, on the rule's new
lines. The hunks naming a footprint entry (`c-r1-incdec-clash`,
`c-r1-ptrincdec-clash`, `c-r2-compound-read`, `c-r2-ptrcompound-read`,
`m4v-store-clash`, `me-rmw-ptrcompound-value`, `cx-volub-store`) now
carry the new field. All thirteen were run once, each killed in its
named test. After Codex round 5 the field is `Touch.kind` (`plain`,
`whole`, `part`; `touchKind`), and a whole access conflicts only with
an overlapping part access, so a complex union member and another
member are different objects. `cx-same-overlap` and `cx-same-any` moved
to the new case; `cx-touch-part` makes an access through `__real__`
plain; `cx-volub-indet` and `cx-volub-indet-store` drop the new
determinate-value premises of `RedUB.volCplxLoad` and `volCplxStore`.
These, the footprint hunks again, `cx-volub-load`, `cx-volub-store`
and `cx-volub-valid` (fifteen) were run once, each killed in its named
test.
After Codex round 6 a whole access conflicts only with a part access
at one of its own parts' places (half its size, at its start or
middle), so a part of a narrower complex union member is a different
object; `cx-same-part-place` restores the overlap condition, and
`cx-same-overlap` and `cx-same-any` moved to the new lines.
`cx-results-narrow` lets a narrowing give any result, and
`cx-initvol-indet` disables the new `Step.initVolCplxUB`. These five,
and `cx-initvolub` (whose test changed), were run once, each killed in
its named test.
After Codex round 7 a whole access and a part access of the same bytes
are no longer the same location (`cx-same-bytes-kind` restores it), and
`cx-store-touch` makes `Red.assign` record a plain access; both were
run once, each killed in its named test.
After merging the floats' ABI on the C side (#177), the boundary's
exclusion is `noAbiTy`, so `cx-fltty` moved to its complex case (test
`noAbiTy_complex`), and `cx-part-commit`'s hunk names its rule, since
`Red.member` now commits by the size too (#181); both were rerun once,
each killed in its named test.
After Codex round 8 a whole complex access and a plain access of the
same bytes are different objects (`cx-same-bytes-plain` restores the
round 7 rule, `cx-same-bytes-kind` moved to the new condition), and
`cplxFmt` excludes `long double _Complex` on every target
(`cx-cplxfmt-ldbl`); the three, with `cx-same-overlap`, `cx-same-any`,
`cx-same-part-place`, `c-r4-char-alias` and `c-r4-char-alias-span`,
were run once, each killed in its named test.
After merging #180, `Touch` has both `byCall` and `kind`, so every
hunk naming a footprint entry carries both (main's `cc-*` read hunks
with `touchKind c l`). These, with this PR's footprint and
`Touch.Same` mutants (twenty-four), were run once, each killed in its
named test.
After Codex round 9, `cx-fcompound-touch` and `cx-fincdec-touch` make
the floating compound assignment and `++`/`--` record plain accesses;
both were run once, each killed in `cplx_part_update_touches`.
After merging #173, `cx-scalar`'s hunk follows `IsScalar` to the
definition now after it (`arrayBase`); rerun once, killed in
`slice_convs`.
After PR #441 (issue #418) removed `arrayBase`, the hunk follows
`IsScalar` to `runtimeArray`, now after it.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cx-neg-im` | C/Complex | cplxNeg: the imaginary part of a double _Complex is not negated | C/SemTestsComplex `neg` | not measured |
| `cx-truth-and` | C/Complex | cplxTruth: a double _Complex is true only when both parts are nonzero | C/SemTestsComplex `truth_values` | not measured |
| `cx-eq-or` | C/Complex | cplxEq: two complex values are equal when either part is | C/SemTestsComplex `eq_values` | not measured |
| `cx-im-part` | C/Complex | cplxIm: __imag__ of a double _Complex is its real part | C/SemTestsComplex `parts` | not measured |
| `cx-ofparts-order` | C/Complex | cplxOfParts: __builtin_complex(x, y) of doubles is y + xi | C/SemTestsComplex `ofParts` | not measured |
| `cx-const-im` | C/Complex | cplxConst: a complex constant's imaginary part is its real part | C/SemTestsComplex `constant` | not measured |
| `cx-mul-box` | C/Complex | cmul: the recovery does not box an infinite first factor | C/SemTestsComplex `muldiv` | not measured |
| `cx-mul-r3` | C/Complex | cmul: no recovery of an overflowed product | C/SemTestsComplex `muldiv` | not measured |
| `cx-mul-sub` | C/Complex | cmul: the real part is ac + bd | C/SemTestsComplex `muldiv` | not measured |
| `cx-recover-zero-sign` | C/Complex | cdivRecover: a nonzero over zero is +inf times the dividend, whatever the sign of the zero | C/SemTestsComplex `differential` | not measured |
| `cx-recover-inf` | C/Complex | cdivRecover: an infinite dividend's real part is inf (ac - bd) | C/SemTestsComplex `differential` | not measured |
| `cx-recover-fin` | C/Complex | cdivRecover: a finite dividend over an infinite divisor has real part 1 (ac + bd) | C/SemTestsComplex `differential` | not measured |
| `cx-div32-den` | C/Complex | cdiv32: the denominator is c^2 - d^2 | C/SemTestsComplex `muldiv` | not measured |
| `cx-div64-halve` | C/Complex | cdiv64: no halving of a divisor at the top of the range | C/SemTestsComplex `muldiv` | not measured |
| `cx-div64-up` | C/Complex | cdiv64: no scaling up of small operands | C/SemTestsComplex `differential` | not measured |
| `cx-div64-alt` | C/Complex | cdiv64: no alternative formula when the ratio is below DBL_MIN (\|c\| < \|d\|) | C/SemTestsComplex `differential` | not measured |
| `cx-cc-sub-re` | C/Complex | cplxArithComp: (a + bi) - (c + di) adds the real parts | C/SemTestsComplex `sub_copy_table` | not measured |
| `cx-cc-sub-im` | C/Complex | cplxArithComp: (a + bi) - (c + di) adds the imaginary parts | C/SemTestsComplex `sub_copy_table` | not measured |
| `cx-mixed-sub-im` | C/Complex | cplxArithComp: x - (a + bi) for a real x has imaginary part b | C/SemTestsComplex `mixed_table` | not measured |
| `cx-mixed-add-im` | C/Complex | cplxArithComp: x + (a + bi) for a real x adds +0 to the imaginary part (x as x + 0i) | C/SemTestsComplex `mixed_table` | not measured |
| `cx-mixed-rdiv` | C/Complex | cplxArithComp: x / (c + di) for a real x is x/c + (x/d)i | C/SemTestsComplex `mixed_table` | not measured |
| `cx-operand-real` | C/Complex | COperand.of: a real operand takes part as a complex value with a zero imaginary part | C/SemTestsComplex `mixed_table` | not measured |
| `cx-results-bin` | C/Complex | FComp.Results: an operation may give any result | C/SemTestsComplex `results_nan` | not measured |
| `cx-results-widen` | C/Complex | FComp.Results: a widening may give any result | C/SemTestsComplex `results_widen` | not measured |
| `cx-results-narrow` | C/Complex | FComp.Results: a narrowing may give any result | C/SemTestsComplex `results_narrow` | not measured |
| `cx-arith-parts` | C/Complex | CplxArith: the result's parts are the computation's in reverse order | C/SemTestsComplex `carith_add_only` | not measured |
| `cx-encode-order` | C/Mem | Mem.encode: a double _Complex is stored imaginary part first | C/SemTestsComplex `encode_parts` | not measured |
| `cx-decode-order` | C/Mem | cplxOfBytes: a double _Complex is read imaginary part first | C/SemTestsComplex `decode_parts` | not measured |
| `cx-decode-rule` | C/Mem | Decode.cplx: the bytes of a complex value read as an indeterminate value | C/SemTestsComplex `decode_parts` | not measured |
| `cx-chunk-size` | C/Mem | Chunk.size: a complex chunk has the size of one part | C/SemTestsComplex `layout` | not measured |
| `cx-size` | C/Layout | scalarSize: a complex type has the size of its real type | C/SemTestsComplex `layout` | not measured |
| `cx-align` | C/Layout | scalarAlign: a complex type has twice its real type's alignment | C/SemTestsComplex `layout` | not measured |
| `cx-chunkof` | C/Value | chunkOf: a complex type is accessed as one real part | C/SemTestsComplex `layout` | not measured |
| `cx-compat` | C/Value | tyCompat: all complex types are compatible | C/SemTestsComplex `compat` | not measured |
| `cx-builtin-settle` | C/Expr | Red.builtinComplex: the operands' accesses are not settled when the builtin returns | C/SemTestsComplex `builtinComplex_args_settled` | not measured |
| `cx-litstore-whole` | C/Expr | Red.litStore: a complex subobject's initialisation is a plain write, not one of a whole complex object | C/SemTestsComplex `lit_cplx_store_whole` | not measured |
| `cx-part-member` | C/Expr | Red.complexPartLoc: a packed (misaligned) complex member's part designation is undefined | C/SemTestsComplex `complexPart_packed_member` | not measured |
| `cx-zero-whole` | C/Expr | zeroWrites: a complex subobject's zero step is written byte by byte | C/SemTestsComplex `lit_cplx_zero_whole` | not measured |
| `cx-member-base` | C/Expr | isMemberLv: a member designator is not a member operand | C/SemTestsComplex `complexPart_packed_member` | not measured |
| `cx-through-stmtexpr` | C/Expr | lvThrough: an lvalue statement expression is not followed to its value | C/SemTestsComplex `stmtExpr_part_touch` | not measured |
| `cx-through-stmtexpr-ptr` | C/Expr | lvThrough: a pointer-valued statement expression is not followed to its value | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-decay` | C/Expr | lvThrough: an element of a decayed array is not followed to the array | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-deref` | C/Expr | lvThrough: `*p` is not followed to the pointer | C/SemTestsComplex `derefAddr_part_touch` | not measured |
| `cx-through-addrof` | C/Expr | lvThrough: `&e` is not followed to its operand | C/SemTestsComplex `derefAddr_part_touch` | not measured |
| `cx-through-add0` | C/Expr | lvThrough: `p + 0` is not followed to `p` | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-qualconv` | C/Expr | lvThrough: a qualifier-only pointer conversion is not followed | C/SemTestsComplex `qualcast_part_conflict` | not measured |
| `cx-through-anyconv` | C/Expr | lvThrough: a pointer conversion to another pointed-to type is followed | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-cast` | C/Expr | lvThrough: an identity cast of a pointer is not followed | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-comma` | C/Expr | lvThrough: a comma expression is not followed to its right operand | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-cond` | C/Expr | lvThrough: a conditional is not followed to its arms | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-through-cond-one` | C/Expr | lvThrough: a conditional with one arm a part is a part | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-zero-nested` | C/Expr | cplxElemSize: an array of complex objects is zeroed byte by byte | C/SemTestsComplex `lit_cplx_zero_nested` | not measured |
| `cx-div-target` | C/Complex | CplxOpOk: a double _Complex quotient is in the slice on every target | C/SemTestsComplex `cplx_div_target` | not measured |
| `cx-div-real` | C/Complex | CplxOpOk: a double _Complex quotient by a real value is outside the slice off x86-64 | C/SemTestsComplex `cplx_div_target` | not measured |
| `cx-bf-from-cplx` | C/BitField | bfFromFloat: an implicit complex-to-bit-field conversion reduces the real part modulo 2 ^ width | C/SemTestsComplex `bf_from_cplx` | not measured |
| `cx-carith-target` | C/Expr | Red.carith: a double _Complex quotient by a complex value reduces off x86-64 | C/SemTestsComplex `carith_div_aarch64` | not measured |
| `cx-truth` | C/Value | truth: a complex value has no truth value | C/SemTestsComplex `truth_values` | not measured |
| `cx-int-imag` | C/Value | Conv.intToCplx: the imaginary part is the real part | C/SemTestsComplex `int_to_cplx` | not measured |
| `cx-int-width` | C/Value | Conv.intToCplx: an __int128 converts through its low 64 bits | C/SemTestsComplex `int128_toCplx_not_low64` | not measured |
| `cx-flt-imag` | C/Value | Conv.fltToCplx: the imaginary part is the real part | C/SemTestsComplex `flt_to_cplx` | not measured |
| `cx-cplx-parts` | C/Value | Conv.cplxToCplx: the imaginary part is the converted real part | C/SemTestsComplex `cplx_to_cplx` | not measured |
| `cx-toflt-kind` | C/Value | Conv.cplxToFlt: the usual arithmetic conversions may convert a complex operand to a real type | C/SemTestsComplex `usualArith_keeps_domain` | not measured |
| `cx-toflt-part` | C/Value | Conv.cplxToFlt: the imaginary part is kept | C/SemTestsComplex `cplx_to_real` | not measured |
| `cx-toint-bool` | C/Value | Conv.cplxToInt: a complex value converts to _Bool by truncating its real part | C/SemTestsComplex `cplx_to_bool` | not measured |
| `cx-slice-promote` | C/Value | CplxConvInSlice: a complex value is promoted as a variadic argument | C/SemTestsComplex `slice_convs` | not measured |
| `cx-slice-wide-src` | C/Value | CplxConvInSlice: an integer of more than 64 bits has no conversion to a complex type | C/SemTestsComplex `wide_cplx_inSlice` | not measured |
| `cx-slice-wide-dst` | C/Value | CplxConvInSlice: a complex value has no conversion to an integer of more than 64 bits | C/SemTestsComplex `wide_cplx_inSlice` | not measured |
| `cx-wide-imag` | C/Value | Conv.wideToCplx: the imaginary part is the real part, not +0 | C/SemTestsComplex `wide_to_cplx` | not measured |
| `cx-towide-part` | C/Value | Conv.cplxToWide: the imaginary part is converted, not the real part | C/SemTestsComplex `cplx_to_wide` | not measured |
| `cx-slice-bool` | C/Value | CplxConvInSlice: a truncating complex to _Bool conversion is in the slice | C/SemTestsComplex `slice_convs` | not measured |
| `cx-scalar` | C/Value | IsScalar: a complex type is not a scalar type (no toBool conversion in the slice) | C/SemTestsComplex `slice_convs` | not measured |
| `cx-const-fmt` | C/Expr | Red.complexConst: the constant's patterns may be of either format | C/SemTestsComplex `complexConst_double` | not measured |
| `cx-part-offset` | C/Expr | Red.complexPartLoc: the parts' offsets are swapped (the imaginary part at 0, the real at `f.bytes`) | C/SemTestsComplex `complexPart_lvalue` | not measured |
| `cx-part-offset8` | C/Expr | Red.complexPartLoc: the imaginary part is at offset 8 whatever the format | C/SemTestsComplex `complexPart_lvalue_f32` | not measured |
| `cx-part-whole` | C/Expr | Red.complexPartLoc: the operand need not designate a whole complex object | C/SemTestsComplex `complexPart_small_ub` | not measured |
| `cx-partval` | C/Expr | Red.complexPartVal: __imag__ of an rvalue is its real part | C/SemTestsComplex `complexPart_rvalue` | not measured |
| `cx-builtin-conflict` | C/Expr | Red.builtinComplex: the operands may conflict | C/SemTestsComplex `builtinComplex_conflict_ub` | not measured |
| `cx-carith-kind` | C/Expr | Red.carith: the format is any complex one, not the node's kind's | C/SemTestsComplex `carith_mismatch` | not measured |
| `cx-carith-conflict` | C/Expr | Red.carith: the operands may conflict | C/SemTestsComplex `carith_conflict_ub` | not measured |
| `cx-cneg-kind` | C/Expr | Red.cneg: unary minus negates a value of the other format | C/SemTestsComplex `cneg_mismatch` | not measured |
| `cx-cmp-sense` | C/Expr | Red.cmpCplx: != is == | C/SemTestsComplex `cmpCplx_nan` | not measured |
| `cx-nis-part` | C/Expr | NodeInSlice: __real__ and __imag__ are outside the slice | C/SemTestsComplex `slice_nodes` | not measured |
| `cx-nis-builtin` | C/Expr | NodeInSlice: __builtin_complex is outside the slice | C/SemTestsComplex `slice_nodes` | not measured |
| `cx-nis-cmp` | C/Expr | NodeInSlice: the ordered comparisons of complex values are in the slice | C/SemTestsComplex `slice_nodes` | not measured |
| `cx-nis-arith` | C/Expr | NodeInSlice: a complex % is in the slice | C/SemTestsComplex `slice_nodes` | not measured |
| `cx-nis-neg` | C/Expr | NodeInSlice: a complex ~ is in the slice | C/SemTestsComplex `slice_nodes` | not measured |
| `cx-kids-part` | C/Expr | kidsOf: the operand of __real__ and __imag__ is not evaluated | C/SemTestsComplex `kids` | not measured |
| `cx-kids-builtin` | C/Expr | builtinKids: the operands of __builtin_complex are not evaluated | C/SemTestsComplex `kids` | not measured |
| `cx-vol-redex` | C/Step | VolRedex: a volatile complex read is a volatile access (so undefined, having no event) | C/SemTestsComplex `vol_cplx_outside` | not measured |
| `cx-initvolub` | C/Step | Step.initVolUB: the initialisation of a volatile complex object is undefined | C/SemTestsComplex `initVol_cplx_not_ub` | not measured |
| `cx-initvol-indet` | C/Step | Step.initVolCplxUB: initialising a volatile complex object with an indeterminate value is not undefined | C/SemTestsComplex `vol_cplx_init_indet_ub` | not measured |
| `cx-initzerovol` | C/Step | Step.initZeroVol: the implicit zero of a volatile complex object is a volatile write | C/SemTestsComplex `initZeroVol_cplx_none` | not measured |
| `cx-volub-load` | C/Expr | RedUB.volCplxLoad: an invalid volatile complex read is not undefined (stuck) | C/SemTestsComplex `vol_cplx_null_ub` | not measured |
| `cx-volub-store` | C/Expr | RedUB.volCplxStore: an invalid volatile complex store is not undefined (stuck) | C/SemTestsComplex `vol_cplx_null_ub` | not measured |
| `cx-part-commit` | C/Expr | Red.complexPartLoc: __real__ of an ambiguous pointer commits nothing | C/SemTestsComplex `complexPart_amb_commits` | not measured |
| `cx-same-overlap` | C/Expr | Touch.Same: an access of a whole complex object is not to the same location as one of its parts | C/SemTestsComplex `part_conflicts` | not measured |
| `cx-same-any` | C/Expr | Touch.Same: an access of a whole complex object and any overlapping one are to the same location, so a complex union member conflicts with another member | C/SemTestsComplex `union_members_defined` | not measured |
| `cx-same-part-place` | C/Expr | Touch.Same: an access of a whole complex object and any overlapping part access are to the same location, so a part of a narrower complex union member conflicts with a wider one | C/SemTestsComplex `union_cplx_members_defined` | not measured |
| `cx-same-bytes-kind` | C/Expr | Touch.Same: a whole complex access and a part access of the same bytes are to the same location, so a float _Complex union member conflicts with a part of a double _Complex one | C/SemTestsComplex `union_cplx_members_defined` | not measured |
| `cx-same-bytes-plain` | C/Expr | Touch.Same: a whole complex access and a plain access of the same bytes are to the same location, so a float _Complex union member conflicts with an unsigned long one | C/SemTestsComplex `union_cplx_members_defined` | not measured |
| `cx-cplxfmt-ldbl` | C/Layout | cplxFmt: long double _Complex has values where long double has the format of a double | C/SemTestsComplex `layout_ldbl64` | not measured |
| `cx-store-touch` | C/Expr | Red.assign: a store records a plain access, not of a whole complex object or a part | C/SemTestsComplex `cplx_store_touches` | not measured |
| `cx-fcompound-touch` | C/Expr | Red.fcompound: the read and write of a complex part are plain accesses | C/SemTestsComplex `cplx_part_update_touches` | not measured |
| `cx-fincdec-touch` | C/Expr | Red.fincDec: the read and write of a complex part are plain accesses | C/SemTestsComplex `cplx_part_update_touches` | not measured |
| `cx-touch-part` | C/Expr | isPartLv: an access through __real__ or __imag__ is not of a part | C/SemTestsComplex `cplx_part_touch` | not measured |
| `cx-volub-indet` | C/Expr | RedUB.volCplxLoad: a volatile complex read of an indeterminate value is not undefined (stuck) | C/SemTestsComplex `vol_cplx_indet_ub` | not measured |
| `cx-volub-indet-store` | C/Expr | RedUB.volCplxStore: a volatile complex store of an indeterminate value is not undefined (stuck) | C/SemTestsComplex `vol_cplx_indet_ub` | not measured |
| `cx-touch-flag` | C/Mem | Chunk.isCplx: a load of a complex chunk records an access of no whole complex object | C/SemTestsComplex `cplx_load_touch` | not measured |
| `cx-fltty` | C/Float | noAbiTy: a complex type is not outside the domain at the environment boundary | C/SemTestsComplex `noAbiTy_complex` | not measured |
| `cx-callub-atomic-param` | C/Step | CallUBGuard: a ready call into a definition with an atomic complex parameter is undefined | C/SemTestsComplex `atomic_cplx_call_not_ub` | not measured |
| `cx-through-assign` | C/Expr | lvThrough: a pointer assignment's value is not followed | C/SemTestsComplex `frontend_member_part_forms` | not measured |
| `cx-lift-part` | C/EvalOrder | liftThrough: a pending store is not lifted past `__real__`/`__imag__` | C/SemTestsComplex `pend_lift_part` | not measured |
| `cx-early-const` | C/EvalOrder | nodeEarlyOk: a complex constant holds back an early compound read | C/SemTestsComplex `early_ok_cplx_const` | not measured |
| `cx-early-part` | C/EvalOrder | nodeEarlyOk: a complex part holds back an early compound read | C/SemTestsComplex `early_ok_cplx_const` | not measured |
| `cx-scale-nan` | C/Complex | cscale: the scaling of double _Complex division multiplies a NaN part too (its sign left to the NaN choice rule) | C/SemTestsComplex `nan_sign_scaled` | not measured |
| `cx-part-align` | C/Expr | Red.complexPartLoc: the operand need not be aligned for the complex type | C/SemTestsComplex `complexPart_misaligned_ub` | not measured |
| `cx-volload-clash` | C/Expr | RedUB.volCplxLoad: a volatile complex read against an unsettled write in its designator is not undefined | C/SemTestsComplex `vol_cplx_load_clash_ub` | not measured |
| `cx-volub-valid` | C/Expr | RedUB.volCplxLoad: every volatile complex read is undefined, a valid one too | C/SemTestsComplex `vol_cplx_valid_stuck` | not measured |
| `cx-div64-larger` | C/Complex | cdiv64: the scaling is by max(\|c\|, \|d\|), ignoring a NaN c, not by the branch's larger part | C/SemTestsComplex `gcc_boundaries` | not measured |
| `cx-div64-tiny` | C/Complex | cdiv64: small operands are scaled up without a dividend part below DBL_MIN | C/SemTestsComplex `gcc_boundaries` | not measured |
| `cx-div64-min-eq` | C/Complex | cdiv64: a ratio of magnitude exactly DBL_MIN takes Smith's ordinary formula (\|c\| < \|d\|) | C/SemTestsComplex `gcc_boundaries` | not measured |
| `cx-div64-min-eq2` | C/Complex | cdiv64: a ratio of magnitude exactly DBL_MIN takes Smith's ordinary formula (\|c\| >= \|d\|) | C/SemTestsComplex `gcc_boundaries` | not measured |

## The CFrontend repin, before 521a0a90 (lean-c-frontend's AST then)

The repin binds the frontend's new fields in every rule and refuses its
new nodes at intake. The new premises of the semantics, and the intake's
new refusals that a node or flag of the slice could otherwise pass, each
have a mutation. The other new nodes (variable length arrays, complex and
atomic operations, `asm`, `#pragma` in a body) are refused by their
constructor alone; `tests/lean/IntakeTests.lean` checks each refusal on
source text, and the variable length array expressions each alone on an
AST (`vla_nodes_rejected`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cfr-sizeof-value` | C/Expr | Red.sizeofType: the value is 0 | VerifiedCC/C/SemTests `sizeof_alignof_value` | not measured |
| `cfr-alignof-value` | C/Expr | Red.alignofType: the value is 0 | VerifiedCC/C/SemTests `sizeof_alignof_value` | not measured |
| `cfr-ofabi-bits` | C/Value | OfAbi.int: no premise that the kind is no bit-field width type | VerifiedCC/C/SemTestsR2 `ofAbi_bits_none` | not measured |
| `cfr-bitop-bits` | Frontend/Typed | bitOperandOk: a bit-field width type is an operand | IR/Lc/LowerTests `typed_bit_operand_bits` | not measured |
| `cfr-labels-vlaexit` | Frontend/Typed | labelNames: the labels inside a vlaExit are found | IR/Lc/LowerTests `typed_labels_vlaExit` | not measured |
| `cfr-slice-const-common` | Frontend/Slice | checkGlobal: a common definition of a const type is accepted | tests/lean/IntakeTests `const_common_rejected` | not measured |
| `cfr-slice-freefloat` | Frontend/Slice | checkGlobal: an initialiser with a free floating result is accepted | tests/lean/IntakeTests `freeFloat_rejected` | not measured |
| `cfr-slice-fenv` | Frontend/Slice | forbidden?: a node flagged fenvAccess is accepted | tests/lean/IntakeTests `fenv_rejected` | not measured |
| `cfr-slice-quals-align` | Frontend/Slice | plainQuals: a type with an alignment is plain | tests/lean/IntakeTests `aligned_type_rejected` | not measured |
| `cfr-slice-identity-cast` | Frontend/Slice | checkConv: a cast of a pointer to its own type is refused | tests/lean/IntakeTests `identity_cast_accepted` | not measured |
| `cfr-slice-identity-cast-kind` | Frontend/Slice | identityPtrCast: an integer conversion kind other than cast between identical pointer types is accepted | tests/lean/IntakeTests `identity_cast_accepted` | not measured |
| `cfr-slice-identity-cast-ptr` | Frontend/Slice | identityPtrCast: a cast of an integer to its own type is taken as an identity pointer cast | tests/lean/IntakeTests `identity_cast_int` | not measured |
| `cfr-slice-identity-cast-compat` | Frontend/Slice | identityPtrCast: a cast between incompatible pointer types of one slice type is accepted | tests/lean/IntakeTests `identity_cast_compat` | not measured |
| `cfr-slice-identity-cast-same` | Frontend/Slice | identityPtrCast: a cast to a compatible pointer type outside the slice is accepted | tests/lean/IntakeTests `identity_cast_compat` | not measured |
| `cfr-slice-unmodelled-member` | Frontend/Slice | memberOk: a complex or atomic member is accepted | tests/lean/StructsTests `comp_unmodelled_member` | not measured |
| `cfr-link-unmodelled-reach` | Frontend/Slice | linkFree: a complex or atomic member reached through a pointer member is accepted | tests/lean/StructsTests `unmodelled_reach` | not measured |

## Milestone 4, volatile, part (b) (the target's volatile accesses)

The open process (`Open.Step`) has a table of volatile accesses
(`Image.vol`, from the units' objects through `Link.Linked.vols`) and the
volatile ranges of the image (`Image.volRanges`, the objects of
`Iface.vols` at their addresses). An instruction of the table steps to a
running state only by `Step.vol`, whose event is its one data access
(`OutA`), matching the entry's kind and width, with the bytes before (a
read) or after (a write) the step; it may still fault before any data
access (a `ud2`, by `Step.trap`). An instruction outside the table that touches a volatile range,
on any outcome, has no step (`Ordinary` on `exec`), and so has any
instruction whose outcome is a fault after a touching access
(`FaultOk` on the fault rules), as has an instruction of the table whose
outcome is a fault after any access. A component's entries at its symbols'
labels, which resolution erases when preempted, at labels of no
instruction of its own, and at labels of nonzero size, are dropped (`Component.ownVols`). The tests are in VerifiedCC/Target/OpenVolTests.lean; each
mutant was run once while writing its rule. `Bounds.checkGlobal` refuses
an object with a volatile part, so that lowering, which lowers none yet
(volatile part (c)), stays total. `OutA` is `Out` with the accesses
listed, so the mutations of `Out`'s permission premises and of its
choice of `undefined` (`lift-read-unchecked`, `lift-write-unchecked`,
`lift-exec-unchecked`, `lift-one-choice`, `tgt-shl-onechoice`) mutate
`OutA` alike, keeping `Out.outA` and `OutA.out` elaborating (Codex's
sixth review of PR #142).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4vb-ordinary-touch` | Target/X64/Open | Ordinary: the overlap side condition dropped | VerifiedCC/Target/OpenVolTests `unlisted_touch_no_step` | not measured |
| `m4vb-ordinary-table` | Target/X64/Open | Ordinary: an instruction of the table may step silently | OpenVolTests `table_no_silent_step` | not measured |
| `m4vb-fault-touch` | Target/X64/Open | fault rules: FaultOk dropped | OpenVolTests `tagged_fault_after_access_no_step` | not measured |
| `m4vb-faultok-tagged` | Target/X64/Open | FaultOk: a tagged instruction may fault after an access | OpenVolTests `tagged_fault_after_any_access_no_step` | not measured |
| `m4vb-touches-edge` | Target/X64/Open | Touches: abutting counts as touching | OpenVolTests `touches_bytes` | not measured |
| `m4vb-touches-empty` | Target/X64/Open | Touches: an empty range touches | OpenVolTests `touches_bytes` | not measured |
| `m4vb-loadle-order` | Target/X64/Open | loadLE: big-endian | OpenVolTests `loadLE_bytes` | not measured |
| `m4vb-vol-entry` | Target/X64/Open | Step.vol: no entry of the table needed | OpenVolTests `vol_needs_entry` | not measured |
| `m4vb-vol-match` | Target/X64/Open | Step.vol: VolMatch dropped | OpenVolTests `vol_kind_mismatch_no_step` | not measured |
| `m4vb-volmatch-kind` | Target/X64/Open | VolMatch: a read matches a write's entry | OpenVolTests `vol_kind_mismatch_no_step` | not measured |
| `m4vb-volmatch-width` | Target/X64/Open | VolMatch: a write of any width matches | OpenVolTests `vol_width_mismatch_no_step` | not measured |
| `m4vb-vol-single` | Target/X64/Open | Step.vol: further accesses allowed | OpenVolTests `vol_two_accesses_no_step` | not measured |
| `m4vb-vol-value` | Target/X64/Open | Step.vol: a write's value read before the step | OpenVolTests `vol_write_event` | not measured |
| `m4vb-image-vol` | Target/X64/Open | image: an empty table | OpenVolTests `image_vol` | not measured |
| `m4vb-volsfit-disjoint` | Target/X64/Open | volsFit: a volatile extent overlapping a declared foreign object allowed | OpenVolTests `vols_fit_placed` | not measured |
| `m4vb-volsof-volatile` | Target/X64/Open | volsOf: every object volatile | OpenVolTests `iface_vols` | not measured |
| `m4vb-volsof-unused` | Target/X64/Open | volsOf: unused declarations kept | OpenVolTests `iface_vols` | not measured |
| `m4vb-link-foreign` | Target/X64/Link | link: foreign components' entries kept | OpenVolTests `link_vols_ours` | not measured |
| `m4vb-ownvols-symbol` | Target/X64/Link | ownVols: entries at symbols' labels kept | OpenVolTests `own_vols` | not measured |
| `m4vb-ownvols-label` | Target/X64/Link | ownVols: entries at labels of no instruction kept | OpenVolTests `own_vols` | not measured |
| `m4vb-instrlabels-size` | Target/X64/Link | instrLabels: a sized label before an instruction kept | OpenVolTests `own_vols` | not measured |
| `m4vb-component-vols` | Target/X64/Obj | component: the object's table dropped | OpenVolTests `component_vols` | not measured |
| `m4vb-outa-read` | Target/Lift | OutA.readOk: a granted read not recorded | OpenVolTests `outA_records_read` | not measured |
| `m4vb-bounds-volatile` | Frontend/Bounds | checkGlobal: a volatile object outside `volShape` not refused | tests/lean/IntakeTests `bounds_volatile_shapes` | KILLED (2026-12-22) |
| `c2c-bounds-volshape-int` | Frontend/Bounds | volShape: a volatile integer scalar not a lowered shape | tests/lean/IntakeTests `bounds_volatile_shapes` | KILLED (2026-12-22) |
| `c2c-bounds-volshape-other` | Frontend/Bounds | volShape: any other scalar a lowered shape | tests/lean/IntakeTests `bounds_volatile_shapes` | KILLED (2026-12-22) |
| `c2c-typed-ptrptr-src` | Frontend/Typed | Typed: a pointerToPointer conversion of a pointer to a volatile object outside `Slice.volPtrTy` is typed | tests/lean/VolFlipTests `vol_nonvolptr_refused` | KILLED (2026-12-23) |
| `c2c-typed-ptrptr-dst` | Frontend/Typed | Typed: a pointerToPointer conversion to a pointer to a volatile object outside `Slice.volPtrTy` is typed | tests/lean/VolFlipTests `vol_nonvolptr_refused` | KILLED (2026-12-23) |
| `c2c-typed-ptrptr-vo` | Frontend/Typed | Typed: a pointerToPointer conversion to a pointer to volatile (`Slice.volPtrTy`) is typed with `vol` off | tests/lean/VolFlipTests `vol_ptr_limits_refused` | not measured |
| `c2c-typed-ptrptr-vla-void` | Frontend/Typed | Typed: under `vla`, a pointerToPointer conversion to a pointer to qualified volatile `void` is typed | tests/lean/VolFlipTests `vol_ptr_limits_refused` | not measured |
| `c2c-slice-access-size-vol` | Frontend/Slice | Slice: `accessSize` takes the value view (`sliceP?`), so a volatile scalar has no width, and the width test no longer excludes an otherwise possible alias | tests/lean/VolFlipTests `vol_ptr_size_init_admitted` | not measured |
| `c2c-slice-voidarith-strict` | Frontend/Slice | `Slice.checkNoVoidArith`: takes the strict `slice?` view, so arithmetic on `volatile void *` is not refused | tests/lean/VolFlipTests `vol_void_arith_refused` | not measured |
| `c2c-typed-ptrint` | Frontend/Typed | Typed: a pointerToInt conversion of a pointer to a volatile object is typed | tests/lean/VolFlipTests `vol_decay_conv_refused` | KILLED (2026-12-23) |
| `c2c-typed-addrof` | Frontend/Typed | Typed: the address of an object with a volatile part outside `Slice.volObjTy` is typed | tests/lean/VolFlipTests `vol_nonvolptr_refused` | KILLED (2026-12-23) |
| `c2c-slice-volforbidden-rmw` | Frontend/Slice | Slice: a read-modify-write of a volatile lvalue is not refused as a form | tests/lean/VolFlipTests `vol_rmw_refused` | KILLED (2026-12-22) |
| `c2c-slice-volforbidden-addrof` | Frontend/Slice | Slice: the address of an object with a volatile part outside `volObjTy` is not refused as an address | tests/lean/VolFlipTests `vol_nonvolptr_refused` | KILLED (2026-12-23) |
| `c2c-slice-volforbidden-conv` | Frontend/Slice | Slice: `volFreeOperand` drops its `volPointee` conjunct, so the operand checks that use it (`volOperands`' default arm, assignment's right operand, pointer arithmetic's integer operand) admit a pointer to a volatile object outside `volPtrTy` | tests/lean/VolFlipTests `vol_nonvolptr_refused` | KILLED (2026-12-23) |
| `c2c-slice-volforbidden-read` | Frontend/Slice | Slice: `volForbidden?`'s default arm no longer checks its operands (the read-modify-write, address-of and other explicit arms still do) | tests/lean/VolFlipTests `vol_nonvolptr_refused` | KILLED (2026-12-23) |
| `c2c-slice-voldecay` | Frontend/Slice | retired (#1190 (a)-2): `volDecay`'s nodes' types are pointers to volatile, admitted by `checkExpr`'s `sliceP?` disjunct, so the redundant `volDecay` disjuncts and then `volDecay` itself are deleted (`vol_decay_sliceP_admitted`) | — | — |
| `c2c-slice-volobjty-int` | Frontend/Slice | Slice: a volatile integer is not a volatile object of the slice | tests/lean/VolFlipTests `vol_objects_admitted` | KILLED (2026-12-22) |
| `c2c-slice-volobjty-bool` | Frontend/Slice | Slice: a volatile _Bool is a volatile object of the slice | tests/lean/VolFlipTests `vol_bool_objects_refused` | KILLED (2026-12-22) |
| `c2c-slice-volobjty-ptr` | Frontend/Slice | Slice: a volatile pointer to an object of the slice is a volatile object of the slice | tests/lean/VolFlipTests `vol_ptr_objects_refused` | KILLED (2026-12-22) |
| `c2c-slice-volrest-global` | Frontend/Slice | Slice: a refused volatile global or designator has no diagnostic of its type without the volatile qualifiers | tests/lean/VolFlipTests `vol_rest_reported` | KILLED (2026-12-22) |
| `c2c-slice-volrest-local` | Frontend/Slice | Slice: a refused volatile local has no diagnostic of its type without the volatile qualifiers | tests/lean/VolFlipTests `vol_rest_reported` | KILLED (2026-12-22) |
| `c2c-slice-volrest-init` | Frontend/Slice | Slice: a refused volatile local's initialiser has no diagnostic of its step without the volatile qualifiers | tests/lean/VolFlipTests `vol_rest_reported` | KILLED (2026-12-22) |
| `c2c-slice-align-unvol` | Frontend/Slice | Slice: checkAlign checks a volatile object as given (any alignment up to 16) | tests/lean/VolFlipTests `vol_align_refused` | KILLED (2026-12-22) |
| `c2c-slice-volmembers` | Frontend/Slice | Slice: a member access rooted at a global with a volatile part is not refused | tests/lean/VolFlipTests `vol_member_root_refused` | KILLED (2026-12-22) |
| `c2c-slice-checkobjtyv` | Frontend/Slice | Slice: an object type with a volatile part is checked as an ordinary one | tests/lean/VolFlipTests `vol_objects_admitted` | KILLED (2026-12-22) |
| `c2c-slice-checklocal` | Frontend/Slice | Slice: an automatic object or parameter with a volatile part is checked as an ordinary one | tests/lean/VolFlipTests `vol_locals_refused` | KILLED (2026-12-22) |
| `c2c-slice-compinit` | Frontend/Slice | Slice: an initialiser of an automatic object with a volatile part is not refused | tests/lean/VolFlipTests `vol_locals_refused` | KILLED (2026-12-22) |
| `c2c-slice-memcpy` | Frontend/Slice | Slice: a __builtin_memcpy operand that is, or is converted to, a pointer to volatile is admitted | tests/lean/VolFlipTests `vol_ptr_memcpy` | KILLED (2026-12-23) |
| `c2c-slice-align-volptr` | Frontend/Slice | checkAlign: a pointer to volatile or to a function of `sliceP?` alone may have any alignment | tests/lean/VolFlipTests `vol_ptr_align` | KILLED (2026-12-23) |
| `c2c-slice-ovf-volptr` | Frontend/Slice | checkBuiltinTy: an overflow builtin may store its result through a pointer to volatile | tests/lean/VolFlipTests `vol_ptr_limits_refused` | KILLED (2026-12-23) |
| `c2c-slice-arraydecay` | Frontend/Slice | Slice: a volatile array's decay is checked as an ordinary one | tests/lean/VolFlipTests `vol_objects_admitted` | KILLED (2026-12-22) |

## Linkage attributes and inline-only definitions: symbol resolution (semantics first)

`Linked.Resolves` and what it requires (`Linked.ResolveOK`), in
`C/LinkAttrs.lean`, checked by `C/SemTestsLinkAttrs.lean`. When these
mutations were added (semantics first), the compiler's slice refused
every inline-only definition, and every attribute on a definition or on
a declaration that a definition refers to (it does not look at other
declarations). It still refuses those it checks (`Slice.checkAt`
checks `Program.functions`; an inline definition in `sharedFunctions`
is not checked, `FrozenTests.sharedVlaSrc`), and of the attributes it
now admits a `default` or `hidden` visibility alone (`Slice.checkAttrs`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `la-weak-strong` | C/LinkAttrs | Linked.overridden: a strong definition in another unit does not override a weak one | C/SemTestsLinkAttrs `weak_overridden` | not measured |
| `la-weak-env` | C/LinkAttrs | Linked.overridden: the environment's definition does not override a weak one | C/SemTestsLinkAttrs `weak_env_overrides` | not measured |
| `la-weak-first` | C/LinkAttrs | Linked.overridden: every weak definition is kept, not only the first | C/SemTestsLinkAttrs `weak_first_kept` | not measured |
| `la-weak-dropped` | C/LinkAttrs | Linked.resolveFun: a strong definition may be dropped too | C/SemTestsLinkAttrs `weak_overridden` | not measured |
| `la-null-unitdef` | C/LinkAttrs | Linked.nullSym: a weak reference is null even when a unit defines the symbol | C/SemTestsLinkAttrs `weak_unit_defines` | not measured |
| `la-null-ref` | C/LinkAttrs | mapExpr: a reference to an undefined weak symbol is kept | C/SemTestsLinkAttrs `weak_undef_null` | not measured |
| `la-null-desig` | C/LinkAttrs | nullDesig: the replacement is *(T *)1, not a null pointer | C/SemTestsLinkAttrs `weak_undef_null` | not measured |
| `la-null-item` | C/LinkAttrs | mapItem: the address of an undefined weak symbol stays a relocation | C/SemTestsLinkAttrs `weak_flat_null` | not measured |
| `la-weak-refs` | C/LinkAttrs | ResolveOK.weakRefs: an undefined strong reference may stay undefined | C/SemTestsLinkAttrs `strong_undef_refused` | not measured |
| `la-env` | C/LinkAttrs | ResolveOK.env: the environment may both define and leave undefined a symbol | C/SemTestsLinkAttrs `env_conflict_refused` | not measured |
| `la-env-strong` | C/LinkAttrs | ResolveOK.envStrong: the environment's definition may meet a strong one of the units | C/SemTestsLinkAttrs `env_strong_refused` | not measured |
| `la-alias-ren` | C/LinkAttrs | Linked.refMap: references to an alias are not renamed to its target | C/SemTestsLinkAttrs `alias_shared` | not measured |
| `la-alias-decl` | C/LinkAttrs | Linked.resolveGlobal: an object alias stays a definition | C/SemTestsLinkAttrs `alias_shared` | not measured |
| `la-alias-order` | C/LinkAttrs | Linked.resolveUnit: the renamed entries come before the target's own | C/SemTestsLinkAttrs `alias_fun_order` | not measured |
| `la-alias-ext` | C/LinkAttrs | Linked.AliasOK: an alias may have internal linkage | C/SemTestsLinkAttrs `alias_fun_internal_refused` | not measured |
| `la-alias-target-ext` | C/LinkAttrs | Linked.AliasOK: an alias's target may have internal linkage | C/SemTestsLinkAttrs `alias_internal_refused` | not measured |
| `la-alias-target-def` | C/LinkAttrs | Linked.AliasOK: an alias's target need not be defined in its unit | C/SemTestsLinkAttrs `alias_undefined_target_refused` | not measured |
| `la-alias-target-kept` | C/LinkAttrs | Linked.aliasable: an alias's object target may be a dropped weak definition | C/SemTestsLinkAttrs `alias_overridden_target_refused` | not measured |
| `la-alias-local-obj` | C/LinkAttrs | ResolveOK.aliasLocal: a dropped object alias need not have a target its unit defines | C/SemTestsLinkAttrs `alias_undefined_dropped_refused` | not measured |
| `la-alias-local-fun` | C/LinkAttrs | ResolveOK.aliasLocal: a dropped function alias may name an object | C/SemTestsLinkAttrs `alias_cross_kind_refused` | not measured |
| `la-used-ext` | C/LinkAttrs | Linked.usedExt: a call of a unit's static counts as a reference to the external symbol | C/SemTestsLinkAttrs `static_ref_not_ext` | not measured |
| `la-typed-ref-ext` | C/LinkAttrs | Linked.typedRefExt: a typed reference to a unit's static counts as one to the external symbol | C/SemTestsLinkAttrs `static_typed_ref_not_ext` | not measured |
| `la-bounds-ident` | C/LinkAttrs | boundSyms: the linker makes bounds for every section name | C/SemTestsLinkAttrs `bound_syms_ident` | not measured |
| `la-closed-carry` | C/LinkAttrs | closedLTSA: a step may change the resolution | C/SemTestsLinkAttrs `mix_resolution_kept` | not measured |
| `la-open-carry` | C/LinkAttrs | openLTSA: a step may change the resolution | C/SemTestsLinkAttrs `mix_resolution_kept` | not measured |
| `la-closed-step` | C/LinkAttrs | closedLTSA: no step | C/SemTestsLinkAttrs `mix_closed_steps` | not measured |
| `la-inline-noreturn-any` | C/LinkAttrs | ResolveOK.inlineNoreturn: another unit may declare the inline-only function _Noreturn | C/SemTestsLinkAttrs `inline_noreturn_other_refused` | not measured |
| `la-noreturn-names-any` | C/Program | Linked.noreturnNamesOK: a _Noreturn symbol may have two C names in the link | C/SemTestsLinkAttrs `noreturn_two_names_refused` | not measured |
| `la-noreturn-names-shared` | C/Program | Linked.noreturnNamesOK: the other C names of a symbol (sharedFunctions) are not seen | C/SemTestsLinkAttrs `noreturn_two_names_shared_refused` | not measured |
| `la-alias-name` | C/LinkAttrs | Linked.resolveFun: a redirected alias keeps its own C name | C/SemTestsLinkAttrs `noreturn_alias_resolved` | not measured |
| `la-alias-decls` | C/LinkAttrs | Linked.resolvedName: only an alias's own entry takes the target's C name | C/SemTestsLinkAttrs `noreturn_alias_decls_resolved` | not measured |
| `la-alias-identifier` | C/LinkAttrs | Linked.resolvedName: a declaration whose C name is its symbol is taken for the alias | C/SemTestsLinkAttrs `noreturn_alias_identifier` | not measured |
| `la-alias-defname` | C/LinkAttrs | Linked.resolvedName: a redirected alias takes the target's symbol, not its C name | C/SemTestsLinkAttrs `noreturn_alias_decls_resolved` | not measured |
| `la-alias-shared` | C/LinkAttrs | Linked.resolveUnit: the other C names of a symbol keep the alias's symbol | C/SemTestsLinkAttrs `noreturn_alias_shared` | not measured |
| `la-weak-inline` | C/LinkAttrs | ResolveOK.weakInline: an inline definition may be weak | C/SemTestsLinkAttrs `weak_inline_refused` | not measured |
| `la-bound-ext` | C/LinkAttrs | Linked.boundRef: a static spelled like a section bound is the bound | C/SemTestsLinkAttrs `bound_static_not_ref` | not measured |
| `la-ro-nested` | C/LinkAttrs | roObj: const only one array level down counts | C/SemTestsLinkAttrs `section_2d_const_refused` | not measured |
| `la-bound-digit` | C/LinkAttrs | cIdent: the linker makes no bounds for a section name with a leading digit | C/SemTestsLinkAttrs `bound_syms_ident` | not measured |
| `la-inline-ext` | C/LinkAttrs | ResolveOK.inlineExt: a called inline-only definition may have a foreign external definition | C/SemTestsLinkAttrs `inline_foreign_refused` | not measured |
| `la-weak-refs-none` | C/LinkAttrs | ResolveOK.weakRefs: no undefined weak reference resolves | C/SemTestsLinkAttrs `weak_p_ok` | not measured |
| `la-direct-called` | C/LinkAttrs | callsIn: any reference in a body counts as a direct call | C/SemTestsLinkAttrs `addr_only_not_called` | not measured |
| `la-item-ren` | C/LinkAttrs | mapItem: a flattened address of an alias is not renamed to its target | C/SemTestsLinkAttrs `alias_static_init_renamed` | not measured |
| `la-copy-map` | C/LinkAttrs | inlineCopy: the copy's body keeps its references unresolved | C/SemTestsLinkAttrs `copy_refs_mapped` | not measured |
| `la-weak-inline-decl` | C/LinkAttrs | ResolveOK.weakInline: a referenced weak inline declaration is not checked | C/SemTestsLinkAttrs `weak_inline_decl_refused` | not measured |
| `la-direct-dropped` | C/LinkAttrs | Linked.directlyCalled: a call in a dropped weak body counts | C/SemTestsLinkAttrs `dropped_caller_not_called` | not measured |
| `la-section-reserved` | C/LinkAttrs | sectionOK: COMMON and LARGE_COMMON are user sections | C/SemTestsLinkAttrs `section_names` | not measured |
| `la-alias-dup` | C/LinkAttrs | Linked.AliasOK: an alias may meet another strong definition of its symbol | C/SemTestsLinkAttrs `alias_dup_refused` | not measured |
| `la-inline-decl` | C/LinkAttrs | Linked.resolveFun: an inline-only definition stays a definition | C/SemTestsLinkAttrs `inline_copy_called` | not measured |
| `la-inline-choice` | C/LinkAttrs | Linked.refMap: every call uses the inline definition, whatever the choice | C/SemTestsLinkAttrs `inline_external_called` | not measured |
| `la-inline-variadic` | C/LinkAttrs | inlineUsable: an inline-only definition using __builtin_va_arg_pack may be called | C/SemTestsLinkAttrs `inline_variadic_never` | not measured |
| `la-inline-internal` | C/LinkAttrs | inlineCopy: the copy has external linkage | C/SemTestsLinkAttrs `inline_copy_called` | not measured |
| `la-inline-static-ref` | C/LinkAttrs | InlineRefsOK: an inline definition may refer to an identifier with internal linkage | C/SemTestsLinkAttrs `inline_static_ref_refused` | not measured |
| `la-inline-static-mod` | C/LinkAttrs | InlineRefsOK: an inline definition may define a modifiable static object | C/SemTestsLinkAttrs `inline_static_modifiable_refused` | not measured |
| `la-inline-attrs` | C/LinkAttrs | ResolveOK.inlineAttrs: an inline-only definition may have symbol attributes | C/SemTestsLinkAttrs `inline_attrs_refused` | not measured |
| `la-inline-fresh` | C/LinkAttrs | ResolveOK.fresh: a copy may take the name of a function | C/SemTestsLinkAttrs `inline_fresh_refused` | not measured |
| `la-inline-inj` | C/LinkAttrs | ResolveOK.copyInj: two inline-only definitions may share a copy | C/SemTestsLinkAttrs `inline_copy_inj_refused` | not measured |
| `c-common-keep-all` | C/Program | Linked.objDefs: every common definition of a name is a definition, not only the first | C/SemTestsCommon `common_one_def` | not measured |
| `c-common-align` | C/Program | Linked.WF.commons: the common definitions of a name may have different alignments | C/SemTestsCommon `common_align_refused` | not measured |
| `c-common-vol` | C/Program | Linked.WF.commons: the common definitions of a name may give it different volatile bytes | C/SemTestsCommon `common_vol_refused` | not measured |
| `c-common-init` | C/Program | Linked.WF.commons: a common definition may have an initialiser | C/SemTestsCommon `common_init_refused` | not measured |
| `c-common-ld-name` | C/Program | Linked.WF.commons: a common definition may have a symbol GNU ld's script assigns | C/SemTestsCommon `common_wf_ld_name_refused` | not measured |
| `c-common-weak-alt` | C/Program | Linked.WF.commons: a common definition may have a weak alternate name in its unit | C/SemTestsCommon `common_wf_weak_alt_refused` | not measured |
| `la-common-weak` | C/LinkAttrs | ResolveOK.commonWeak: a common symbol may be weak | C/SemTestsCommon `common_weak_refused` | not measured |
| `la-common-weak-shared` | C/LinkAttrs | ResolveOK.commonWeak: a common symbol may have a weak alternate name | C/SemTestsCommon `common_weak_shared_refused` | not measured |
| `la-common-weak-merged` | C/LinkAttrs | ResolveOK.commonWeak: a definition of a common's name may be weak only by another name's weak | C/SemTestsCommon `common_weak_merged_refused` | not measured |
| `la-asm-goto` | C/LinkAttrs | asmTemplates: the target of a computed goto is not scanned | C/SemTestsCommon `common_goto_asm_refused` | not measured |
| `la-asm-shared` | C/LinkAttrs | asmTemplates: the bodies of sharedFunctions are not scanned | C/SemTestsCommon `common_shared_asm_refused` | not measured |
| `la-obj-section` | C/LinkAttrs | ResolveOK.objSection: an object may be in any section | C/SemTestsLinkAttrs `obj_section_refused` | not measured |
| `la-section-tls` | C/LinkAttrs | ResolveOK.objSection: a thread-local object may have a section | C/SemTestsLinkAttrs `section_tls_refused` | not measured |
| `la-gone-tls` | C/LinkAttrs | ResolveOK.goneDecls: a removed symbol's declarations may disagree on _Thread_local | C/SemTestsLinkAttrs `gone_tls_refused` | not measured |
| `la-zeros-merge` | C/LinkAttrs | mapInit: the null relocation's zeros are not merged with the zeros beside them | C/SemTestsLinkAttrs `weak_null_zeros_merged` | not measured |
| `la-body-dead-uncalled` | C/LinkAttrs | bodyDead: an inline-only definition nothing refers to is emitted | C/SemTestsLinkAttrs `uncalled_inline_static_dead` | not measured |
| `la-body-dead-called` | C/LinkAttrs | bodyDead: an inline-only definition a call refers to is not emitted | C/SemTestsLinkAttrs `uncalled_inline_static_dead` | not measured |
| `la-live-fns-owner` | C/LinkAttrs | liveFns: a static of a function GCC does not emit is a root | C/SemTestsLinkAttrs `owner_static_dead` | not measured |
| `la-live-fns-root` | C/LinkAttrs | liveFns: a static or inline-only body GCC does not emit is a root | C/SemTestsLinkAttrs `inline_chain_dead` | not measured |
| `la-live-fns-addr` | C/LinkAttrs | liveFns: an address-only use keeps no inline body | C/SemTestsLinkAttrs `address_use_inline_live` | not measured |
| `la-lit-string-addr` | C/LinkAttrs | litInit: a string literal's address is not accepted | C/SemTestsLinkAttrsFrontend `frontend_dead_string_init` | not measured |
| `la-emitted-fn` | C/LinkAttrs | emittedFn: an inline-only body a call refers to is not emitted | C/SemTestsLinkAttrs `variadic_inline_not_caller` | not measured |
| `la-compiler-spelling` | C/LinkAttrs | compilerCalls: an identifier without an underscore is not one the compiler may call | C/SemTestsLinkAttrs `compiler_call_names` | not measured |
| `la-section-lib` | C/LinkAttrs | ResolveOK.sectionLib: a section may be named after a function the compiler calls | C/SemTestsLinkAttrs `section_puts_refused` | not measured |
| `la-compiler-reserved` | C/LinkAttrs | compilerCalls: a reserved identifier is not one the compiler may call | C/SemTestsLinkAttrs `compiler_call_names` | not measured |
| `la-gone-cvr` | C/LinkAttrs | ResolveOK.goneDecls: an aligned typedef's alignment counts as a qualifier | C/SemTestsLinkAttrs `null_aligned_resolves` | not measured |
| `la-lit-string` | C/LinkAttrs | litInit: a string literal's decay is not accepted | C/SemTestsLinkAttrsFrontend `frontend_dead_string_init` | not measured |
| `la-tls-live` | C/LinkAttrs | Linked.liveExtRef: a reference in an inline-only body no call uses counts | C/SemTestsLinkAttrs `pack_tls_not_live` | not measured |
| `la-alias-seen` | C/LinkAttrs | Linked.aliasSeen: a unit may name an alias and its target without the attribute | C/SemTestsLinkAttrs `alias_unseen_refused` | not measured |
| `la-alias-seen-target` | C/LinkAttrs | Linked.aliasSeen: an alias attribute naming another target counts | C/SemTestsLinkAttrs `alias_seen_other_refused` | not measured |
| `la-alias-tls` | C/LinkAttrs | ResolveOK.aliasTls: an object alias may disagree with its target on _Thread_local | C/SemTestsLinkAttrs `alias_tls_refused` | not measured |
| `la-fun-section` | C/LinkAttrs | ResolveOK.funSection: a function may be in any section | C/SemTestsLinkAttrs `fun_section_refused` | not measured |
| `la-section-text` | C/LinkAttrs | sectionOK: a function may be in any section | C/SemTestsLinkAttrs `section_names` | not measured |
| `la-section-rodata` | C/LinkAttrs | sectionOK: a modifiable object may be in .rodata | C/SemTestsLinkAttrs `section_names` | not measured |
| `la-section-relro` | C/LinkAttrs | sectionOK: a modifiable object may be in .data.rel.ro | C/SemTestsLinkAttrs `section_names` | not measured |
| `la-null-decay` | C/LinkAttrs | mapNode: an undefined weak array decays to its (absent) block | C/SemTestsLinkAttrs `weak_array_null` | not measured |
| `la-alias-main` | C/LinkAttrs | Linked.AliasOK: main may be an alias | C/SemTestsLinkAttrs `alias_main_refused` | not measured |
| `la-alias-clash` | C/LinkAttrs | Linked.AliasOK: the target may be internal in another unit declaring the alias | C/SemTestsLinkAttrs `alias_static_clash_refused` | not measured |
| `la-inline-owned` | C/LinkAttrs | InlineRefsOK: an inline definition may define an unused modifiable static | C/SemTestsLinkAttrs `inline_unused_static_refused` | not measured |
| `la-inline-owned-init` | C/LinkAttrs | InlineRefsOK: an inline definition's static may be initialised with an internal address | C/SemTestsLinkAttrs `inline_owned_init_refused` | not measured |
| `la-inline-proto` | C/LinkAttrs | ResolveOK.inlineProto: an inline-only definition may have no prototype | C/SemTestsLinkAttrs `inline_knr_refused` | not measured |
| `la-inline-owned-typed` | C/LinkAttrs | InlineRefsOK: an inline definition's static may refer to an internal identifier in its typed initialiser | C/SemTestsLinkAttrs `inline_owned_typed_refused` | not measured |
| `la-no-bounds` | C/LinkAttrs | ResolveOK.noBounds: the units may refer to their sections' __start_/__stop_ bounds | C/SemTestsLinkAttrs `section_bounds_refused` | not measured |
| `la-vis-def` | C/LinkAttrs | Linked.visOK: a hidden reference may be to a symbol no unit defines | C/SemTestsLinkAttrs `hidden_undefined_refused` | not measured |
| `la-inline-knr` | C/LinkAttrs | ResolveOK.inlineProto: an inline-only definition may have a K&R body | C/SemTestsLinkAttrs `inline_knr_refused` | not measured |
| `la-typed-refs` | C/LinkAttrs | retired (issue #922): `C.usedSyms` counts typed initialisers' references, so `liveTypedRefs P` adds nothing to `liveUsedSyms P` in `ResolveOK.weakRefs` and removing it is an equivalent mutant; `prog-used-typed` reverts the append itself | — | — |
| `la-typed-bounds` | C/LinkAttrs | retired (issue #922): as `la-typed-refs`, for `Linked.boundsFree` | — | — |
| `prog-used-typed` | C/Program | C.usedSyms: a name only a typed static initialiser keeps is not used (no block) | C/SemTestsR2 `typed_only_ref_block` | not measured |
| `slice-prune-typed` | Frontend/Slice | Slice.globalRefs: the pruning removes a system object only a typed initialiser names | DriverTests `prune_keeps_typed_only` | not measured |
| `la-vis-ext` | C/LinkAttrs | Linked.visOK: a hidden internal definition needs an external definition | C/SemTestsLinkAttrs `hidden_static_used_ok` | not measured |
| `la-section-kinds` | C/LinkAttrs | ResolveOK.sectionKinds: one section of a unit may hold code and data | C/SemTestsLinkAttrs `section_conflict_refused` | not measured |
| `la-inline-main` | C/LinkAttrs | Linked.noInlineMain: main may be inline | C/SemTestsLinkAttrs `inline_main_refused` | not measured |
| `la-null-deref-addr` | C/LinkAttrs | nullArr: *&xs of an undefined weak array decays to its (absent) block | C/SemTestsLinkAttrs `weak_array_deref_addr_null` | not measured |
| `la-fresh-strings` | C/LinkAttrs | ResolveOK.fresh: a copy may take a string literal's symbol | C/SemTestsLinkAttrs `inline_fresh_string_refused` | not measured |
| `la-section-dead` | C/LinkAttrs | sectionUses: a block-scope static GCC does not emit counts as a section's contents | C/SemTestsLinkAttrs `section_dead_static` | not measured |
| `la-section-volatile` | C/LinkAttrs | roObj: a const volatile object is read-only data | C/SemTestsLinkAttrs `section_uses_defs` | not measured |
| `la-alias-section` | C/LinkAttrs | Linked.AliasOK: an alias may have its own section | C/SemTestsLinkAttrs `alias_section_refused` | not measured |
| `la-alias-strings` | C/LinkAttrs | ResolveOK.aliasStrings: an alias's target may be the symbol of a string literal | C/SemTestsLinkAttrs `alias_string_refused` | not measured |
| `la-main-override` | C/LinkAttrs | closedInitA: the environment may override main | C/SemTestsLinkAttrs `main_overridden_no_closed_start` | not measured |
| `la-main-defined` | C/LinkAttrs | Linked.mainDefined: units none of which defines main may start | C/SemTestsLinkAttrs `foreign_main_no_closed_start` | not measured |
| `la-null-tls` | C/LinkAttrs | ResolveOK.nullTls: an undefined weak thread-local reference may be null | C/SemTestsLinkAttrs `weak_tls_refused` | not measured |
| `la-null-cast` | C/LinkAttrs | nullAddr: a pointer conversion of &xs is not the address of xs | C/SemTestsLinkAttrs `weak_array_cast_null` | not measured |
| `la-env-bounds` | C/LinkAttrs | ResolveOK.envBounds: the environment may refer to the bounds of the units' sections | C/SemTestsLinkAttrs `env_bounds_refused` | not measured |
| `la-weak-proto` | C/LinkAttrs | ResolveOK.weakProto: a dropped weak definition may be old-style | C/SemTestsLinkAttrs `weak_knr_dropped_refused` | not measured |
| `la-null-items` | C/LinkAttrs | ResolveOK.nullItems: a null symbol may be in a static initialiser with a nonzero offset | C/SemTestsLinkAttrs `weak_null_offset_refused` | not measured |
| `la-noreturn-main` | C/LinkAttrs | Linked.noInlineMain: main may be _Noreturn | C/SemTestsLinkAttrs `noreturn_main_refused` | not measured |
| `la-inert-syms` | C/LinkAttrs | Linked.inertObj/inertFun: a declaration of a symbol of the link is inert | C/SemTestsLinkAttrs `live_decl_attrs_stripped` | not measured |
| `la-typed-kept` | C/LinkAttrs | retired (issue #922): `C.usedSyms` counts typed initialisers' references, so the links `typed_kept_refused` and `typed_dropped_refused` refused now keep the reference's block (`typed_kept_resolves`, `typed_dropped_resolves`) and no known link breaks `ResolveOK.typedKept`; proving it redundant, and removing it, is a follow-up | — | — |
| `la-gone-decls` | C/LinkAttrs | ResolveOK.goneDecls: the declarations of a symbol resolution removes may have incompatible types | C/SemTestsLinkAttrs `null_decls_refused` | not measured |
| `la-inline-asm` | C/LinkAttrs | ResolveOK.inlineAsm: an inline-only definition may have an assembler name | C/SemTestsLinkAttrs `inline_asm_refused` | not measured |
| `la-gone-kind` | C/LinkAttrs | ResolveOK.goneKind: a symbol resolution removes may be declared an object and a function | C/SemTestsLinkAttrs `null_kind_refused` | not measured |
| `la-weak-ext` | C/LinkAttrs | ResolveOK.weakExt: a weak object may have no linkage | C/SemTestsLinkAttrs `weak_static_refused` | not measured |
| `la-local-kept` | C/LinkAttrs | ResolveOK.localKept: resolution may remove an internal symbol | C/SemTestsLinkAttrs `local_kept_refused` | not measured |
| `la-ext-kept` | C/LinkAttrs | ResolveOK.extKept: resolution may remove an external symbol that is not null or an alias | C/SemTestsLinkAttrs `foreign_kept_refused` | not measured |
| `la-alias-gone` | C/LinkAttrs | Linked.funAliasDef: a function alias definition is not counted | C/SemTestsLinkAttrs `alias_gone_decls_refused` | not measured |
| `la-null-same-cast` | C/LinkAttrs | nullAddr: a cast to the same pointer type loses the null address | C/SemTestsLinkAttrs `weak_array_same_cast_null` | not measured |
| `la-main-ext` | C/LinkAttrs | Linked.noInlineMain: an internal function with the symbol main counts | C/SemTestsLinkAttrs `static_main_helper_allowed` | not measured |
| `la-null-typed` | C/LinkAttrs | ResolveOK.nullTyped: a typed initialiser may refer to a null symbol other than as &w | C/SemTestsLinkAttrs `null_typed_refused` | not measured |
| `la-ext-alias` | C/LinkAttrs | ResolveOK.extKept: an unreferenced function alias the environment overrides is not checked | C/SemTestsLinkAttrs `env_alias_kept_refused` | not measured |
| `la-main-asm` | C/LinkAttrs | Linked.noInlineMain: main may have another C name (an assembler name) | C/SemTestsLinkAttrs `main_asm_refused` | not measured |
| `la-section-chars` | C/LinkAttrs | sectionOK: a section name may hold any character | C/SemTestsLinkAttrs `section_names` | not measured |
| `la-null-arr-type` | C/LinkAttrs | nullArr: a weak scalar's cast address decays to a null pointer | C/SemTestsLinkAttrs `weak_scalar_cast_not_null` | not measured |
| `la-null-tls-any` | C/LinkAttrs | ResolveOK.nullTls: only a unit's own used thread-local declaration counts | C/SemTestsLinkAttrs `null_tls_other_refused` | not measured |
| `la-main-cname` | C/LinkAttrs | Linked.noInlineMain: only the external symbol main counts for the specifiers | C/SemTestsLinkAttrs `static_inline_main_refused` | not measured |
| `la-null-fun-decay` | C/LinkAttrs | nullInitOK: a weak function's decay is refused in a typed initialiser | C/SemTestsLinkAttrs `weak_fun_decay_typed_ok` | not measured |
| `la-inline-noreturn` | C/LinkAttrs | ResolveOK.inlineNoreturn: an inline-only definition may be _Noreturn | C/SemTestsLinkAttrs `inline_noreturn_refused` | not measured |
| `la-inline-noreturn-alias` | C/LinkAttrs | ResolveOK.inlineNoreturn: the alias target of an inline-only definition's function may be _Noreturn | C/SemTestsLinkAttrs `inline_noreturn_alias_refused` | not measured |
| `la-inline-noreturn-sibling` | C/LinkAttrs | ResolveOK.inlineNoreturn: another alias of an inline-only definition's alias target may be _Noreturn | C/SemTestsLinkAttrs `inline_noreturn_sibling_refused` | not measured |
| `la-inline-noreturn-static` | C/LinkAttrs | ResolveOK.inlineNoreturn: a static namesake of the resolved function counts | C/SemTestsLinkAttrs `inline_noreturn_static_namesake` | not measured |
| `la-bound-env` | C/LinkAttrs | Linked.boundRef: a bound name that the environment defines is the linker's bound | C/SemTestsLinkAttrs `bound_defined_not_ref` | not measured |
| `la-alias-noreturn` | C/LinkAttrs | ResolveOK.aliasNoreturn: a _Noreturn alias may have a target not declared _Noreturn | C/SemTestsLinkAttrs `alias_noreturn_refused` | not measured |
| `la-asm-plain` | C/LinkAttrs | ResolveOK.asmPlain: a non-empty asm template is allowed with something to resolve | C/SemTestsLinkAttrs `asm_bound_refused` | not measured |
| `la-asm-file` | C/LinkAttrs | asmTemplates: file-scope asm templates are not collected | C/SemTestsLinkAttrs `asm_weak_refused` | not measured |
| `la-asm-templates` | C/LinkAttrs | stmtAsms: an asm statement's template is not collected | C/SemTestsLinkAttrs `asm_bound_refused` | not measured |
| `la-block-obj` | C/LinkAttrs | ResolveOK.blockAttrs: an object with a block-scope declaration may have a section | C/SemTestsLinkAttrs `block_attrs_refused` | not measured |
| `la-block-fun` | C/LinkAttrs | ResolveOK.blockAttrs: a function with a block-scope declaration may be an alias | C/SemTestsLinkAttrs `block_attrs_refused` | not measured |
| `la-section-syms` | C/LinkAttrs | ResolveOK.sectionSyms: an object of a unit may have the name of one of its sections | C/SemTestsLinkAttrs `section_sym_refused` | not measured |
| `la-called-variadic` | C/LinkAttrs | Linked.directlyCalled: the calls of an inline-only body GCC emits nothing for (bodyDead) count | C/SemTestsLinkAttrs `variadic_inline_not_caller` | not measured |
| `la-null-ptr-int` | C/LinkAttrs | nullInitOK: a conversion of &w to an integer is refused in a typed initialiser | C/SemTestsLinkAttrs `weak_conv_typed_ok` | not measured |
| `la-null-fun-deref` | C/LinkAttrs | nullInitOK: the decay of *f is refused in a typed initialiser | C/SemTestsLinkAttrs `weak_conv_typed_ok` | not measured |
| `la-bound-defined` | C/LinkAttrs | Linked.boundRef: a bound name that a unit defines is the linker's bound | C/SemTestsLinkAttrs `bound_defined_not_ref` | not measured |
| `la-null-addr-deref` | C/LinkAttrs | nullInitOK: &* of &w is refused in a typed initialiser | C/SemTestsLinkAttrs `weak_conv_typed_ok` | not measured |
| `la-null-conv-ptr` | C/LinkAttrs | nullInitOK: a pointer-to-pointer conversion of &w is refused in a typed initialiser | C/SemTestsLinkAttrs `weak_conv_typed_ok` | not measured |
| `la-null-conv-cast` | C/LinkAttrs | nullInitOK: a same-type cast of &w is refused in a typed initialiser | C/SemTestsLinkAttrs `weak_conv_typed_ok` | not measured |
| `la-section-merge` | C/LinkAttrs | sectionOK: an object may be placed in a mergeable .rodata.str or .rodata.cst section | C/SemTestsLinkAttrs `section_names` | not measured |
| `la-pack-len` | C/LinkAttrs | nodePacks: __builtin_va_arg_pack_len() is not a use of the pack | C/SemTestsLinkAttrs `inline_variadic_never` | not measured |
| `la-pack-variadic` | C/LinkAttrs | inlineUsable: every variadic inline-only definition counts as using the pack | C/SemTestsLinkAttrs `inline_variadic_never` | not measured |
| `la-dot-syms` | C/LinkAttrs | symSpellOK: a symbol may begin with '.' | C/SemTestsLinkAttrs `sym_spell_cases` | not measured |
| `la-ld-assign` | C/Program | ldAssigned: _end is not among the symbols GNU ld assigns | C/SemTestsLinkAttrs `ld_assign_refused` | not measured |
| `la-ld-env` | C/LinkAttrs | ResolveOK.ldEnv: the environment may leave a PROVIDE symbol undefined | C/SemTestsLinkAttrs `ld_env_refused` | not measured |
| `la-ld-dynamic` | C/Program | ldAssigned: _DYNAMIC is not among the symbols GNU ld makes | C/SemTestsLinkAttrs `ld_dynamic_refused` | not measured |
| `la-quote-syms` | C/LinkAttrs | symSpellOK: a symbol may have any character | C/SemTestsLinkAttrs `space_sym_refused` | not measured |
| `la-digit-syms` | C/LinkAttrs | symStart: a symbol may begin with a digit | C/SemTestsLinkAttrs `digit_sym_refused` | not measured |
| `la-ld-eh-frame` | C/Program | ldAssigned: __GNU_EH_FRAME_HDR is not among the symbols GNU ld makes | C/SemTestsLinkAttrs `ld_eh_frame_refused` | not measured |
| `la-ld-refs` | C/LinkAttrs | ResolveOK.ldRefs: a function may declare a symbol only GNU ld defines | C/SemTestsLinkAttrs `ld_ref_refused` | not measured |
| `la-ld-ref-provided` | C/LinkAttrs | Linked.ldRefOK: a PROVIDE name the environment strongly defines may not be referred to | C/SemTestsLinkAttrs `ld_ref_foreign_def` | not measured |
| `la-ld-ref-bound` | C/LinkAttrs | Linked.ldRefOK: a section bound of no unit's section may be referred to | C/SemTestsLinkAttrs `bound_foreign_refused` | not measured |
| `la-sym-link-dot` | C/LinkAttrs | symLinkOK: an entity with linkage may have a '.' in its symbol | C/SemTestsLinkAttrs `dot_link_refused` | not measured |
| `la-ld-env-declared` | C/LinkAttrs | ResolveOK.ldEnv: the environment may not leave an unreferenced PROVIDE name undefined | C/SemTestsLinkAttrs `ld_env_refused` | not measured |
| `la-ld-env-used` | C/LinkAttrs | ResolveOK.ldEnv: a declaration alone makes GNU ld provide the symbol | C/SemTestsLinkAttrs `ld_env_refused` | not measured |
| `la-open-envbad` | C/LinkAttrs | openLTSA: environment violations are not forwarded | C/SemTestsLinkAttrs `open_env_bad` | not measured |
| `la-dropped-init` | C/LinkAttrs | ResolveOK.droppedInit: a dropped weak definition's initialiser is not checked | C/SemTestsLinkAttrs `dropped_init_refused` | not measured |
| `la-lit-init` | C/LinkAttrs | litInit: every initialiser expression counts as one that cannot be undefined | C/SemTestsLinkAttrs `dropped_init_refused` | not measured |
| `la-live-used` | C/LinkAttrs | liveUsedSyms: the uses of a pack-using inline-only body count | C/SemTestsLinkAttrs `pack_refs_not_live` | not measured |
| `la-dead-static-live` | C/LinkAttrs | liveProg: a block-scope static of an unused inline-only body counts as emitted | C/SemTestsLinkAttrs `pack_static_dead` | not measured |
| `la-dead-static-owned` | C/LinkAttrs | deadStatic: every object of a unit with an unused inline-only body counts as its static | C/SemTestsLinkAttrs `pack_static_dead` | not measured |
| `la-live-typed` | C/LinkAttrs | liveTypedRefs: a typed initialiser of a static GCC does not emit counts | C/SemTestsLinkAttrs `pack_static_dead` | not measured |
| `la-dead-static-drop` | C/LinkAttrs | resolveUnit: a block-scope static of an unused inline-only body is kept | C/SemTestsLinkAttrs `pack_static_dead` | not measured |
| `la-dead-sym` | C/LinkAttrs | Linked.deadSym: resolution may not drop a block-scope static of an unused inline-only body | C/SemTestsLinkAttrs `pack_static_resolves` | not measured |
| `la-main-body` | C/LinkAttrs | Linked.mainDefined: a function alias named main counts as a definition | C/SemTestsLinkAttrs `main_alias_not_defined` | not measured |
| `la-emitted-obj` | C/LinkAttrs | emittedObj: a block-scope static GCC does not emit counts as emitted | C/SemTestsLinkAttrs `dead_matrix_resolves` | not measured |
| `la-obj-section-emitted` | C/LinkAttrs | ResolveOK.objSection: a block-scope static GCC does not emit is checked | C/SemTestsLinkAttrs `dead_matrix_resolves` | not measured |
| `la-section-syms-emitted` | C/LinkAttrs | ResolveOK.sectionSyms: a block-scope static GCC does not emit is checked | C/SemTestsLinkAttrs `dead_matrix_resolves` | not measured |
| `la-sym-spell-emitted` | C/LinkAttrs | ResolveOK.symSpell: a block-scope static GCC does not emit is checked | C/SemTestsLinkAttrs `dead_matrix_resolves` | not measured |
| `la-ld-assign-emitted` | C/LinkAttrs | ResolveOK.ldAssign: a block-scope static GCC does not emit is checked | C/SemTestsLinkAttrs `dead_matrix_resolves` | not measured |
| `la-alias-target-emitted` | C/LinkAttrs | aliasDefIn: a block-scope static GCC does not emit is an alias target | C/SemTestsLinkAttrs `dead_matrix_triggers` | not measured |
| `la-dead-init` | C/LinkAttrs | ResolveOK.deadInit: the initialiser of a block-scope static GCC does not emit is not checked | C/SemTestsLinkAttrs `dead_init_refused` | not measured |
| `la-copy-pack` | C/LinkAttrs | Linked.resolveUnit: an inline-only definition GCC never emits (bodyDead) gets a copy | C/SemTestsLinkAttrs `pack_refs_not_live` | not measured |
| `la-copy-pack-called` | C/LinkAttrs | Linked.resolveUnit: a called inline-only definition using the pack gets a copy | C/SemTestsLinkAttrsFrontend `frontend_called_pack_static` | not measured |
| `la-root-static` | C/LinkAttrs | rootFn: an unreferenced ordinary static function is not emitted | C/SemTestsLinkAttrsFrontend `frontend_static_caller_section` | not measured |
| `la-live-fns-pack` | C/LinkAttrs | liveFns: a called inline-only definition using the pack emits nothing | C/SemTestsLinkAttrsFrontend `frontend_called_pack_static` | not measured |
| `la-root-static-inline` | C/LinkAttrs | rootFn: a static definition recorded inline is not emitted | C/SemTestsLinkAttrsFrontend `frontend_static_roots` | not measured |
| `la-live-loop` | C/LinkAttrs | liveLoop: the rounds stop after the first | C/SemTestsLinkAttrs `inline_chain_dead` | not measured |
| `la-lit-ptr` | C/LinkAttrs | litConst: a literal converted to a pointer type counts as an initialiser that cannot be undefined | C/SemTestsLinkAttrs `dropped_init_refused` | not measured |
| `la-lit-null` | C/LinkAttrs | litConst: a null pointer constant in a dropped initialiser is refused | C/SemTestsLinkAttrs `dropped_init_refused` | not measured |
| `la-bounds-live` | C/LinkAttrs | Linked.boundsFree: a section bound read only by an unused inline-only body is a reference | C/SemTestsLinkAttrs `pack_bounds_not_live` | not measured |
| `la-vis-used` | C/LinkAttrs | Linked.visOK: an unused hidden declaration binds another unit's reference | C/SemTestsLinkAttrs `hidden_unused_ok` | not measured |
| `la-lit-conv` | C/LinkAttrs | litInit: a converted address counts as an initialiser that cannot be undefined | C/SemTestsLinkAttrs `dropped_init_refused` | not measured |
| `la-ld-env-anydef` | C/LinkAttrs | ResolveOK.ldEnv: a PROVIDE name a unit defines may not be left undefined | C/SemTestsLinkAttrs `ld_env_refused` | not measured |
| `la-used-ext-live` | C/LinkAttrs | Linked.usedExt: the uses of a pack-using inline-only body count | C/SemTestsLinkAttrs `pack_refs_not_live` | not measured |
| `la-space-syms` | C/LinkAttrs | symChar: a space is kept in a symbol | C/SemTestsLinkAttrs `space_sym_refused` | not measured |
| `la-sym-spell-glob` | C/LinkAttrs | ResolveOK.symSpell: an object's symbol need not be spelt as GNU as names it | C/SemTestsLinkAttrs `quote_sym_refused` | not measured |

Removed, same-file: `la-section-decls` (sectionUses: a declaration counts
as a section's contents). Its only kill was `resolveOK_plain`, in the
file it changes, and the harness now refuses a mutation of its named
test's own file (#468). `section_uses_defs` imports that file, so it is
not built once that proof fails. #478 restores the coverage with a test
in another module.

## Issue 132 (the volatile-designator check: pruning and `_Generic`)

`vol_designators_pruned` (tests/lean/DriverTests) runs the intake on a
unit including a header marked as a system header whose `static inline`
helper has a designated volatile initialiser: unused, the unit is
accepted (the check is made of the pruned unit); called, it is refused;
unused with `__attribute__((used))`, which GCC emits, or with a
`section`, through which it may be reached, it is kept by `Slice.prune`
(a definition with any symbol attribute is: `used_attr_helper_kept`,
`used_attr_object_kept` in IntakeTests) and refused; so is an unused
`used` object of a system header (`vol_header_used_object`). `vol_designators` has a `_Generic` association `T: 1` and a
conditional whose middle operand is a comma expression ending in `x :`,
which are not designators (the pinned frontend does not accept GNU's
`name:` form, `frontend_gnu_colon_designator`), a designator after the
selection and one inside an inner list, which are.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i132-prune-used-fun` | Frontend/Slice | funPrunable: a header function with symbol attributes (`used`) is removed | tests/lean/IntakeTests `used_attr_helper_kept` | DriverTests `vol_designators_pruned` |
| `i132-prune-used-object` | Frontend/Slice | globalPrunable: a header object with symbol attributes (`used`, `section`) is removed | tests/lean/IntakeTests `used_attr_object_kept` | |

## Compound literals and statement expressions (the C semantics)

Compound literals (`Red.litStart` to `Red.litDone`, C17 6.5.2.5) and GNU
statement expressions (`Step.stmtExprS` to `Step.gotoInUB`, and their
cases of `Cont.scopes`, `Cont.breakOut`, `Cont.continueAt`, `Cont.base`
and `Cont.seekIn`); docs/C-SEMANTICS.md, *Compound literals and statement
expressions*. One mutation per rule, each killed by a definitions-only
test in `VerifiedCC/C/SemTestsCompLit.lean`. The frontend's
representation is checked by `SemTestsCompLitFrontend.lean`; the intake
still refuses both. The bit-field rules of literals (`Red.litPickBF` to
`Red.litZeroBF`) are killed by tests in `SemTestsCompLitBF.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cl-start-comp` | C/Expr | Red.litStart: a structure literal starts without its zeroing | VerifiedCC/C/SemTestsCompLit `lit_agg_zeroes` | not measured |
| `cl-start-agg-zero` | C/Expr | Red.litStartAgg: a structure literal's members are zeroed too, before their initialisers read them | VerifiedCC/C/SemTestsCompLit `lit_agg_zeroes` | not measured |
| `cl-start-volpart` | C/Expr | Red.litStartAgg: a structure literal with a volatile member starts (silently) | VerifiedCC/C/SemTestsCompLit `lit_volatile_member_stuck` | not measured |
| `cl-zero-bytes` | C/Expr | byteWrites: a zeroing is one write of the whole range, which a smaller scalar access does not meet | VerifiedCC/C/SemTestsCompLit `lit_zero_array_alias` | not measured |
| `cl-pick-aligned` | C/Expr | Red.litPick: a misaligned (packed) member's store is picked, so its failed store is undefined | VerifiedCC/C/SemTestsCompLit `lit_packed_stuck` | not measured |
| `cl-pick-volatile` | C/Expr | Red.litPick: a store into a volatile subobject is picked | VerifiedCC/C/SemTestsCompLit `lit_volatile_stuck` | not measured |
| `cl-pick-order` | C/Expr | Red.litPick: only the first pending store may be evaluated, not any (6.7.9p23) | VerifiedCC/C/SemTestsCompLit `lit_both_picks` | not measured |
| `cl-pick-settle` | C/Expr | Red.litPick: the effects of the steps taken are not sequenced before the next one | VerifiedCC/C/SemTestsCompLit `lit_any_order` | not measured |
| `cl-pick-access` | C/Expr | Red.litPick: a store with no access (a structure value, an atomic) is picked, so its failed store is undefined | VerifiedCC/C/SemTestsCompLit `lit_no_access_stuck` | not measured |
| `cl-store-write` | C/Expr | Red.litStore: the initialisation's write is not in the footprint | VerifiedCC/C/SemTestsCompLit `lit_int_runs` | not measured |
| `cl-store-settled` | C/Expr | Red.litStore: the initialisation's write is not sequenced before the literal's value computation | VerifiedCC/C/SemTestsCompLit `lit_incr_defined` | not measured |
| `cl-zero-offset` | C/Expr | Red.litZero: a zero step zeroes the start of the object, not its subobject | VerifiedCC/C/SemTestsCompLit `lit_zero_step` | not measured |
| `cl-done-footprint` | C/Expr | Red.litDone: the literal designates its object without the initialisation's footprint | VerifiedCC/C/SemTestsCompLit `lit_int_runs` | not measured |
| `cl-bf-pick-order` | C/Expr | Red.litPickBF: only the first pending store may be a bit-field's, not any (6.7.9p23) | VerifiedCC/C/SemTestsCompLitBF `lit_bf_any_order` | not measured |
| `cl-bf-store-write` | C/Expr | Red.litStoreBF: the bit-field initialisation's write is not in the footprint | VerifiedCC/C/SemTestsCompLitBF `lit_bf_store_runs` | not measured |
| `cl-bf-indet` | C/Expr | Red.litBFIndet: no indeterminate value is copied into a literal's bit-field | VerifiedCC/C/SemTestsCompLitBF `lit_bf_indet_copied` | not measured |
| `cl-bf-zero` | C/Expr | Red.litZeroBF: the zero step of a literal's bit-field stores 1 | VerifiedCC/C/SemTestsCompLitBF `lit_bf_zero_runs` | not measured |
| `cl-bf-cover-full` | C/Subobject | stepsCover: a byte a bit-field holds only some bits of is covered by its step, so the start does not zero it | VerifiedCC/C/SemTestsCompLitBF `lit_bf_cover` | not measured |
| `se-enter-hole` | C/Step | Step.stmtExprS: the enclosing expression keeps the statement expression instead of a hole | VerifiedCC/C/SemTestsCompLit `stmt_expr_enters` | not measured |
| `se-alloc-ub` | C/Step | Step.stmtExprUB: undefined only when no object at all can be placed | VerifiedCC/C/SemTestsCompLit `stmt_expr_alloc_ub` | not measured |
| `se-end-objects` | C/Step | Step.stmtExprEnd: the statement expression's objects are forgotten, never ended | VerifiedCC/C/SemTestsCompLit `stmt_expr_value` | not measured |
| `se-end-value` | C/Step | Step.stmtExprEnd: the value is dropped from the continuation while it is evaluated | VerifiedCC/C/SemTestsCompLit `stmt_expr_value` | not measured |
| `se-val-footprint` | C/Step | Step.stmtExprVal: the value's footprint leaks into the enclosing expression | VerifiedCC/C/SemTestsCompLit `stmt_expr_no_leak` | not measured |
| `se-loc-free` | C/Step | Step.stmtExprLoc: an lvalue result does not end the objects | VerifiedCC/C/SemTestsCompLit `stmt_expr_lvalue` | not measured |
| `se-loc-own` | C/Step | Step.stmtExprLoc: an lvalue result may designate the statement expression's own (ended) object | VerifiedCC/C/SemTestsCompLit `stmt_expr_own_lvalue_stuck` | not measured |
| `se-void-value` | C/Step | Step.stmtExprVoid: a statement expression without a value gives 0, not void | VerifiedCC/C/SemTestsCompLit `stmt_expr_void_comma` | not measured |
| `se-goto-in-leave` | C/Step | Step.gotoInLeave: the blocks left are not ended | VerifiedCC/C/SemTestsCompLit `stmt_expr_goto_inside_leave` | not measured |
| `se-goto-in-frame` | C/Step | Step.gotoInS: the jump continues after the function body, not the statement expression | VerifiedCC/C/SemTestsCompLit `stmt_expr_goto_inside` | not measured |
| `se-goto-in-ub` | C/Step | Step.gotoInUB: undefined only when the path's first frames cannot be entered | VerifiedCC/C/SemTestsCompLit `stmt_expr_goto_inside_ub` | not measured |
| `se-scopes` | C/Step | Cont.scopes: a statement expression's objects are not ended by a return | VerifiedCC/C/SemTestsCompLit `stmt_expr_return_frees` | not measured |
| `se-break-out` | C/Step | Cont.breakOut: a break does not end the statement expression's objects | VerifiedCC/C/SemTestsCompLit `stmt_expr_break_outer` | not measured |
| `se-continue-at` | C/Step | Cont.continueAt: a continue does not end the statement expression's objects | VerifiedCC/C/SemTestsCompLit `stmt_expr_continue_outer` | not measured |
| `se-base` | C/Step | Cont.base: a jump out of a statement expression keeps its continuation | VerifiedCC/C/SemTestsCompLit `stmt_expr_goto_out` | not measured |
| `se-seek-in` | C/Step | Cont.seekIn: a label inside continues after the outer frames, not the statement expression | VerifiedCC/C/SemTestsCompLit `stmt_expr_goto_inside` | not measured |
| `cl-zero-split` | C/Expr | Red.litZeroAgg: the zero step of a structure or union leaves its bytes unchanged | VerifiedCC/C/SemTestsCompLit `lit_zero_split` | not measured |
| `cl-string-writes` | C/Expr | Red.litString: a string step's writes are not in the footprint | VerifiedCC/C/SemTestsCompLit `lit_string_runs` | not measured |
| `cl-agg-const` | C/Expr | Red.litStartAgg: a writable literal with a const member starts | VerifiedCC/C/SemTestsCompLit `lit_const_member_stuck` | not measured |
| `cl-zero-aligned` | C/Expr | litZero: a zero step need not be aligned for its subobject's type (a misaligned packed member is zeroed) | VerifiedCC/C/SemTestsCompLit `lit_packed_zero_stuck` | not measured |
| `cl-string-aligned` | C/Expr | litString: a string step need not be aligned for its array's element type (a wide string into a misaligned packed member) | VerifiedCC/C/SemTestsCompLit `lit_packed_wstring_stuck` | not measured |
| `cl-agg-misaligned` | C/Subobject | MisalignedPart: a structure or union's alignment below its member's is not a misplacement (a packed union's int member) | VerifiedCC/C/SemTestsCompLit `lit_packed_union_stuck` | not measured |
| `cl-start-range-temp` | C/Subobject | RangeTemp: a store assigning a GNU range temporary (`__range.N`) is not refused | VerifiedCC/C/SemTestsCompLit `lit_range_temp_stuck` | not measured |
| `se-loc-volatile` | C/Step | stmtExprLoc: a volatile lvalue result, which GCC rejects, is passed on | VerifiedCC/C/SemTestsCompLit `stmt_expr_volatile_lvalue_stuck` | not measured |
| `cl-agg-flex` | C/Subobject | FlexPart: a structure with a flexible array member is not refused | VerifiedCC/C/SemTestsCompLit `lit_flex_stuck` | not measured |
| `cl-string-offset` | C/Expr | litString: the string's bytes are written at the start of the literal, not at the member's offset | VerifiedCC/C/SemTestsCompLit `lit_wstring_member_runs` | not measured |
| `se-loc-norm` | C/Step | Step.stmtExprLoc: a result already resolved to an outer object is checked as its ambiguous pointer | VerifiedCC/C/SemTestsCompLit `stmt_expr_lvalue_resolved` | not measured |

## Varargs in the C semantics

One mutation per new rule of docs/C-SEMANTICS.md, *Variadic functions*
(and for the `variadic = false` premise the rule adds to
`CallStep.internal` and `internalVol`). `va_arg_reads_slot` is the test,
on the fixtures' shape (`ap` at block 0, the areas at blocks 1 and 2,
whole pointers), that every INTEGER `va_arg` step from an area the units own reads a
slot holding an argument of an agreeing type, and
`va_arg_sse_reads_slot` its SSE counterpart (an environment-owned area
is read as bytes, `VaEnvArea`); the tests of the undefined cases (`va_arg_past_last_no_step`,
`va_arg_int_as_long_no_step`, ...) are built on it. `va-inexact-union`, `va-inexact-atomic`, `va-inexact-complex`
and `va-inexact-vla` were retired by #183, which makes `tyCompatIn`
compare unions, atomic, complex and variable length array types as C17
6.2.7p1 asks and drops those cases of `VaInexact`: `ok_union_ptr`,
`ok_atomic_ptr`, `ok_complex_ptr` and `ok_vla_fn_ptr` now hold by
`Linked.CompatTy`, the first case of `VaArgOK`, and `not_ok_union_ptr` and
`not_ok_atomic_int_long` check that incompatible ones are not read.
`VaInexact` reached through an atomic type to the cases it kept
(`va-inexact-atomic-base`). Those cases, and `VaInexact` with them, were
retired by the PR that makes `tyCompatIn` relate an enumerated type to
its compatible integer type, ignore an aligned typedef's alignment and
the flexible-array flag (*The last gaps of type compatibility*):
`va-arg-enum`, `va-inexact-aligned`, `va-inexact-member-aligned`,
`va-inexact-flexible` and `va-inexact-atomic-base` are gone (and #165's
`atom-vainexact-atomic`, of the same constructor, with them), and
`ok_enum_ptr`, `ok_aligned_ptr`, `ok_struct_enum_ptr`,
`ok_struct_aligned_member_ptr`, `ok_flexible_ptr` and
`ok_atomic_flexible_ptr` hold by `Linked.CompatTy`. #1378 retargeted
`va-end-poison` (formerly `va-end-noop`) and `va-end-unlive` to
`va_end_step` and `va_end_live` (`scripts/mutation_check.py
va-end-poison va-end-unlive`: 2/2 killed by their named test; the
*Also rejected by* column, not measured, is whether other tests also
reject them). #1491 added `va-arg-read-one-decoding` and
`va-arg-sse-read-one-decoding` (`scripts/mutation_check.py
va-arg-read-one-decoding va-arg-sse-read-one-decoding`: 2/2 killed by
their named test).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `va-words-int128` | C/Varargs | vaWords: a 16-byte integer takes one eightbyte | C/SemTestsVarargs `layout_int128_regs` | not measured |
| `va-next-regs-left` | C/Varargs | vaNext: an argument passed in memory uses up the registers | C/SemTestsVarargs `layout_int128_then_long` | not measured |
| `va-next-round` | C/Varargs | vaNext: a 16-byte argument in the overflow area is not aligned to 16 | C/SemTestsVarargs `layout_int128_rounded` | not measured |
| `va-install-slots` | C/Varargs | Mem.vaInstall: the slots are not recorded | C/SemTestsVarargs `install_slots` | not measured |
| `va-start-gp` | C/Varargs | vaListBytes: `gp_offset` starts at 0 | C/SemTestsVarargs `vaListBytes_frame` | not measured |
| `va-exc-range` | C/Varargs | VaArgOK: the signed/unsigned exception does not ask the value representable in the signed type | C/SemTestsVarargs `not_ok_neg_as_uint` | not measured |
| `va-exc-qual` | C/Varargs | isCharPtr: a pointer to a qualified character type counts (C23) | C/SemTestsVarargs `not_ok_cchar_void` | not measured |
| `va-exc-align` | C/Varargs | isCharPtr, isVoidPtr: an aligned typedef's alignment counts as a qualifier | C/SemTestsVarargs `ok_aligned_char_void` | not measured |
| `va-start-frame` | C/Expr | Red.vaStart: steps outside a variadic function | C/SemTestsVarargs `va_start_nonvariadic_no_step` | not measured |
| `va-end-poison` | C/Expr | Red.vaEnd: the `va_list`'s bytes become indeterminate instead of kept (c17-1378-1) | C/SemTestsVarargs `va_end_step` | not measured |
| `va-copy-bytes` | C/Expr | Red.vaCopy: `dest` becomes indeterminate instead of a copy | C/SemTestsVarargs `va_copy_same` | not measured |
| `va-arg-reg-slot` | C/Expr | Red.vaArgReg: a register slot holding no argument may be read | C/SemTestsVarargs `va_arg_reads_slot` | not measured |
| `va-arg-reg-type` | C/Expr | Red.vaArgReg: no type check | C/SemTestsVarargs `va_arg_reads_slot` | not measured |
| `va-arg-reg-advance` | C/Expr | Red.vaArgReg: `gp_offset` does not advance | C/SemTestsVarargs `va_arg_first` | not measured |
| `va-arg-ovf-slot` | C/Expr | Red.vaArgOvf: an overflow slot holding no argument may be read | C/SemTestsVarargs `va_arg_reads_slot` | not measured |
| `va-arg-ovf-round` | C/Expr | Red.vaArgOvf: a 16-byte read is not rounded up to 16 | C/SemTestsVarargs `va_arg_overflow_int128` | not measured |
| `va-arg-ovf-advance` | C/Expr | Red.vaArgOvf: `overflow_arg_area` does not advance | C/SemTestsVarargs `va_arg_overflow` | not measured |
| `va-next-sse-bank` | C/Varargs | vaNext: an SSE argument in a vector register takes a general-purpose register too | C/SemTestsVarargs `layout_double_reg` | not measured |
| `va-next-sse-ovf` | C/Varargs | vaNext: an SSE argument in the overflow area takes 16 bytes, not 8 | C/SemTestsVarargs `layout_double_stack` | not measured |
| `va-class-double` | C/Varargs | vaClass: a floating type has no class, so a `double` has no layout | C/SemTestsVarargs `layout_double_reg` | not measured |
| `va-entry-fp` | C/Step | CallStep.internalVa: `fp_offset` starts at 0, not past the general-purpose registers | C/SemTestsVarargs `call_va_frame` | not measured |
| `va-arg-sse-advance` | C/Expr | Red.vaArgSse: `fp_offset` advances by 8, not 16 | C/SemTestsVarargs `va_arg_double_reg` | not measured |
| `va-arg-sse-needs-gp` | C/Expr | Red.vaArgSse: the list must also read as `VaListGet`, so an indeterminate `gp_offset` blocks an SSE read | C/SemTestsVarargs `va_arg_double_no_gp` | not measured |
| `va-get-fp-field` | C/Varargs | VaListGetFp: decodes `gp_offset` in place of `fp_offset` | C/SemTestsVarargs `getFp_fields` | not measured |
| `va-arg-sse-cursor` | C/Expr | Red.vaArgSse: the register slot's record is not matched on `overflow_arg_area` | C/SemTestsVarargs `va_arg_sse_reads_slot` | not measured |
| `va-arg-sse-type` | C/Expr | Red.vaArgSse: no type check against the slot's argument | C/SemTestsVarargs `va_arg_sse_reads_slot` | not measured |
| `va-arg-sse-ovf-type` | C/Expr | Red.vaArgSseOvf: no type check against the slot's argument | C/SemTestsVarargs `va_arg_sse_reads_slot` | not measured |
| `va-arg-sse-ovf-advance` | C/Expr | Red.vaArgSseOvf: `overflow_arg_area` advances by 16 past a `double`, not 8 | C/SemTestsVarargs `va_arg_double_ovf` | not measured |
| `va-inslice` | C/Expr | NodeInSlice: `va_arg` is not of the slice (stuck, not undefined) | C/SemTestsVarargs `va_inSlice` | not measured |
| `va-internal-variadic` | C/Step | CallStep.internal: may enter a variadic definition, without its frame | C/SemTestsVarargs `call_va_frame` | not measured |
| `va-internalvol-variadic` | C/Step | CallStep.internalVol: the same | C/SemTestsVarargs `call_va_frame` | not measured |
| `va-entry-gp` | C/Step | CallStep.internalVa: `gp_offset` ignores the named parameters | C/SemTestsVarargs `call_va_frame` | not measured |
| `va-arg-order` | C/Expr | Red.vaArgReg: the slot read need not be the next argument | C/SemTestsVarargs `va_arg_reads_slot` | not measured |
| `va-start-ovfoff` | C/Varargs | vaListBytes: `overflow_arg_area` ignores the named stack parameters | C/SemTestsVarargs `vaListBytes_frame` | not measured |
| `va-callub-out` | C/Step | Step.callUB: a variadic call outside the domain (`VaCallOut`, such as one passing a `long double`) is undefined | C/SemTestsVarargs `vaCallOut_no_ub` | not measured |
| `va-entry-areas` | C/Step | CallStep.internalVa: the areas do not end when the function returns | C/SemTestsVarargs `call_va_frame` | not measured |
| `va-cursor-amb` | C/Varargs | VaCursor: an ambiguous overflow pointer is not read as one past the overflow area's end | C/SemTestsVarargs `va_arg_after_ambiguous_ovf` | not measured |
| `va-callout-void` | C/Step | VaCallOut: a missing value of floating type puts the call outside the domain | C/SemTestsVarargs `call_va_missing_not_out` | not measured |
| `va-osz-min` | C/Step | CallStep.internalVa: an empty overflow area is a zero-sized block (allocated and placed) | C/SemTestsVarargs `call_va_enters` | not measured |
| `va-get-reg-prov` | C/Varargs | VaRegOK: a null pointer counts as having provenance | C/SemTestsVarargs `va_end_null_no_step` | not measured |
| `va-end-started` | C/Expr | Red.vaEnd: a never-started list (two null pointers) may be ended | C/SemTestsVarargs `va_end_null_no_step` | not measured |
| `va-field-unwritten` | C/Varargs | VaPtrField: an unwritten pointer member leaves no reading | C/SemTestsVarargs `va_arg_env_no_reg` | not measured |
| `va-end-live` | C/Expr | Red.vaEnd: an initialised va_list whose bytes no longer read as one cannot be ended | C/SemTestsVarargs `va_end_live` | not measured |
| `va-end-unlive` | C/Expr | Red.vaEnd: the va_list stays recorded as initialised | C/SemTestsVarargs `va_end_live` | not measured |
| `va-start-live` | C/Expr | Red.vaStart: the va_list is not recorded as initialised | C/SemTestsVarargs `va_start_sets` | not measured |
| `va-copy-live` | C/Expr | Red.vaCopy: dest is not recorded as initialised | C/SemTestsVarargs `va_copy_same` | not measured |
| `va-arg-ovf-commit` | C/Expr | Red.vaArgOvf: a read through an ambiguous overflow_arg_area does not commit it | C/SemTestsVarargs `va_arg_ovf_commits` | not measured |
| `va-arg-env-cursor` | C/Expr | Red.vaArgReg: an environment's register read needs a resolvable `overflow_arg_area` | C/SemTestsVarargs `va_arg_env_no_cursor` | not measured |
| `va-ovf-addr-round` | C/Varargs | vaOvfOff: a placed overflow area's offset is rounded, not its address | C/SemTestsVarargs `va_arg_env_ovf_rounds` | not measured |
| `va-ovf-next-end` | C/Varargs | VaOvfNext.inBlock: a cursor one past the overflow area's end is not a pointer into it | C/SemTestsVarargs `va_arg_overflow_int128` | not measured |
| `va-ovf-next-past-ptr` | C/Varargs | VaOvfNext.past: a cursor past the area's end stays a pointer into it | C/SemTestsVarargs `va_arg_ovf_past_end` | not measured |
| `va-ovf-next-past-addr` | C/Varargs | VaOvfNext.past: the address-only cursor is the offset, not the area's address plus it | C/SemTestsVarargs `va_arg_ovf_past_end` | not measured |
| `va-ovf-addr-placed` | C/Expr | Red.vaArgOvf: a 16-byte read needs an area aligned to 16, even a placed one | C/SemTestsVarargs `va_arg_env_ovf_rounds` | not measured |
| `va-callout-bind` | C/Step | VaCallOut: no placement of the named parameters asked | C/SemTestsVarargs `vaCallOut_binds` | not measured |
| `va-init-live` | C/Program | InitMem: a va_list may be initialised at startup | C/SemTestsVarargs `init_no_va` | not measured |
| `va-init-slots` | C/Program | InitMem: variadic slots may exist at startup | C/SemTestsVarargs `init_no_va` | not measured |
| `va-env-area` | C/Varargs | VaEnvArea: no area is the environment's | C/SemTestsVarargs `va_arg_env_area` | not measured |
| `va-entry-ret` | C/Step | CallStep.internalVa: a structure result's hidden pointer ignored | C/SemTestsVarargs `call_va_no_struct_ret` | not measured |
| `va-callout-ret` | C/Step | VaCallOut: a structure result makes the call undefined | C/SemTestsVarargs `call_va_struct_ret_out` | not measured |
| `va-copy-decodes` | C/Expr | Red.vaCopy: a source needs every byte determinate | C/SemTestsVarargs `va_copy_uninit` | not measured |
| `va-callout-layout` | C/Step | VaCallOut: a variadic argument with no layout makes the call undefined | C/SemTestsVarargs `call_va_nullptr_out` | not measured |
| `va-callout-types-only` | C/Step | VaCallOut: every variadic call with a trailing argument is outside the domain, whatever its type | C/SemTestsVarargs `call_va_scalars_not_out` | not measured |
| `va-callout-value-layout` | C/Step | VaCallOut: a trailing value that does not encode at its type's chunk puts the call outside the domain | C/SemTestsVarargs `call_va_value_mismatch_not_out` | not measured |
| `va-def-unproto-slice` | Frontend/Slice | Slice.checkFunction: a variadic definition without a prototype is admitted | C/SemTestsVarargsFrontend `intake_refuses_variadic_unproto` | not measured |
| `va-main-slice` | Frontend/Slice | Slice.checkFunction: a variadic main is admitted | C/SemTestsVarargsFrontend `intake_refuses_variadic_main` | not measured |
| `va-def-unproto-typed` | Frontend/Typed | Typed.func: a variadic definition without a prototype is typed | C/SemTestsVarargsFrontend `intake_refuses_variadic_unproto` | not measured |
| `va-callout-fixed` | C/Step | VaCallOut: a named parameter with no psABI class leaves the call inside the domain | C/SemTestsStructAbi `call_va_named_agg_out` | not measured |
| `va-target-entry` | C/Step | CallStep.internalVa: the System V layout on any target | C/SemTestsVarargs `call_va_sysv` | not measured |
| `va-target-callout` | C/Step | VaCallOut: a call on a non-System V target is not outside the domain | C/SemTestsVarargs `call_va_aapcs64_out` | not measured |
| `va-target-start` | C/Expr | Red.vaStart: writes the System V layout on any target | C/SemTestsVarargs `va_start_sysv` | not measured |
| `va-target-end` | C/Expr | Red.vaEnd: steps on any target's va_list | C/SemTestsVarargs `va_end_sysv` | not measured |
| `va-target-copy` | C/Expr | Red.vaCopy: steps on any target's va_list | C/SemTestsVarargs `va_copy_sysv` | not measured |
| `va-target-arg-reg` | C/Expr | Red.vaArgReg: the System V register save area on any target | C/SemTestsVarargs `va_arg_sysv` | not measured |
| `va-target-arg-ovf` | C/Expr | Red.vaArgOvf: the System V overflow area on any target | C/SemTestsVarargs `va_arg_sysv` | not measured |
| `va-target-slice` | C/Expr | NodeInSlice: the va builtins of the slice on any target | C/SemTestsVarargs `va_out_of_slice_aapcs64` | not measured |
| `va-target-slice-arg` | C/Expr | NodeInSlice: va_arg of the slice on any target | C/SemTestsVarargs `va_out_of_slice_aapcs64` | not measured |
| `va-arg-read-one-decoding` | C/Expr | VaArgRead.reg: the slot's record is matched only through the reading's own decoding of overflow_arg_area | C/SemTestsVarargs `vaArg_amb_any_decoding` | not measured |
| `va-arg-sse-read-one-decoding` | C/Expr | VaArgRead.sse: the slot's record is matched only through the reading's own decoding of overflow_arg_area | C/SemTestsVarargs `vaArg_sse_amb_any_decoding` | not measured |

## GNU extended inline assembly (the C semantics)

One mutation per new trusted rule of *Inline assembly* in
docs/C-SEMANTICS.md: the steps of an `asm` block (`Step.asmS` to
`Step.asmTrap`), its violations (`AsmViolation`), its history and
contract (`recordEv`, `ContractOK`), its memory permissions
(`Mem.AsmAccess`, `Mem.AsmOps`, `asmRespOK`, `asmMemory`), what it
receives (`AsmArgs`, `AsmItemsOK`, `AsmShare`), its operands' footprints
(`asmFootprints`) and the disjointness of its outputs (`AsmDisjoint`).
`Mem.AllPlaced` has one mutation per rule (`asm-s0ub-placed`,
`asm-s0-placed`, `asm-ub-placed`, `asm-enter-placed`), the last two
with a block whose operand names no object (`asm ("" :: "i"(0))`).
Each was run once with
`scripts/mutation_check.py`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `asm-start-first` | C/Step | Step.asmS: only the first operand may be evaluated first | VerifiedCC/C/SemTestsAsm `asm_start_any` | not measured |
| `asm-next-drop` | C/Step | Step.asmNext: an evaluated operand's result is dropped | VerifiedCC/C/SemTestsAsm `asm_next` | not measured |
| `asm-enter-args` | C/Step | Step.asmEnter: the event does not carry what the block receives | VerifiedCC/C/SemTestsAsm `asm_rw_enter` | not measured |
| `asm-enter-overlap` | C/Step | Step.asmEnter: two register outputs of one object are accepted | VerifiedCC/C/SemTestsAsm `asm_overlap_stuck` | not measured |
| `asm-s0-silent` | C/Step | Step.asmS0: a block without operands is silent | VerifiedCC/C/SemTestsAsm `asm_s0_event` | not measured |
| `asm-conflict-defined` | C/Step | Step.asmConflictUB: conflicting operands are not undefined | VerifiedCC/C/SemTestsAsm `asm_conflict_ub` | not measured |
| `asm-ub-none` | C/Step | Step.asmUB: a block that cannot start is stuck, not undefined | VerifiedCC/C/SemTestsAsm `asm_dead_output_ub` | not measured |
| `asm-ub-disjoint` | C/Step | Step.asmUB: overlapping register outputs are undefined when the precondition fails | VerifiedCC/C/SemTestsAsm `asm_overlap_indet_not_ub` | not measured |
| `asm-ub-pre` | C/Step | Step.asmUB: a failed precondition is not undefined | VerifiedCC/C/SemTestsAsm `asm_pre_ub` | not measured |
| `asm-s0-ub` | C/Step | Step.asmS0UB: a block without operands whose precondition fails is not undefined | VerifiedCC/C/SemTestsAsm `asm_s0_pre_ub` | not measured |
| `asm-ret-nostore` | C/Step | Step.asmRet: the register outputs are not stored | VerifiedCC/C/SemTestsAsm `asm_ret_stores` | not measured |
| `asm-store-ub` | C/Step | Step.asmStoreUB: a store to an object that died during the block is not undefined | VerifiedCC/C/SemTestsAsm `asm_store_ub` | not measured |
| `asm-step-hist` | C/Step | Step.asmStep: the operations are not in the block's history | VerifiedCC/C/SemTestsAsm `asm_step_ops` | not measured |
| `asm-idle-bad` | C/Step | Step.asmIdle: a block's silent step is a violation | VerifiedCC/C/SemTestsAsm `asm_idle` | not measured |
| `asm-bad-ofabi` | C/Step | AsmViolation: output values not of their types are no violation | VerifiedCC/C/SemTestsAsm `asm_bool_out_bad` | not measured |
| `asm-bad-label` | C/Step | AsmViolation: an end at a label is no violation | VerifiedCC/C/SemTestsAsm `asm_label_bad` | not measured |
| `asm-respok-callin` | C/Asm | asmRespOK: a block without "memory" may make a callback | VerifiedCC/C/SemTestsAsm `asm_nomem_callIn_bad` | not measured |
| `asm-respok-ops` | C/Asm | asmRespOK: a callback during a block may carry memory operations | VerifiedCC/C/SemTestsAsm `asm_callIn_mem_ops_bad` | not measured |
| `asm-contract-respok` | C/Step | ContractOK: the responses during a block are not checked against its permissions | VerifiedCC/C/SemTestsAsm `asm_nomem_callIn_bad` | not measured |
| `asm-basic-memory` | C/Asm | asmMemory: a basic asm may not access shared memory | VerifiedCC/C/SemTestsAsm `asm_basic_memory` | not measured |
| `asm-basic-empty` | C/Asm | asmMemory: an empty basic asm may access shared memory | VerifiedCC/C/SemTestsAsm `asm_basic_empty_no_memory` | not measured |
| `asm-items-abi` | C/Asm | AsmItemsOK: a register output of any scalar type has a meaning | VerifiedCC/C/SemTestsAsm `asm_bits_out_refused` | not measured |
| `asm-volrmw-nowrite` | C/Step | Step.volRMW: a read that conflicts with an earlier asm operand may still be followed by the write | VerifiedCC/C/SemTestsAsm `asm_vol_rmw_read_conflict_ub` | not measured |
| `asm-volrmw-conflict` | C/Step | Step.asmVolRMWConflictUB: a conflicting read-modify-write in an operand makes its write too | VerifiedCC/C/SemTestsAsm `asm_vol_rmw_read_conflict_ub` | not measured |
| `asm-ret-pairing` | C/Step | Step.asmRet: register outputs are stored to the destinations in reverse order | VerifiedCC/C/SemTestsAsm `asm_two_outputs` | not measured |
| `asm-alloc-none` | C/Asm | Mem.AsmOps.alloc: no block may allocate | VerifiedCC/C/SemTestsAsm `asm_memory_alloc_ok` | not measured |
| `asm-respok-exit` | C/Asm | asmRespOK: an exit or abort during a block may carry memory operations | VerifiedCC/C/SemTestsAsm `asm_exit_abort_io_only` | not measured |
| `asm-items-volatile` | C/Asm | AsmItemsOK: a volatile register output has a meaning | VerifiedCC/C/SemTestsAsm `asm_volatile_out_stuck` | not measured |
| `asm-enter-comps` | C/Step | Step.asmEnter: the operands are checked without the unit's composite table | VerifiedCC/C/SemTestsAsm `asm_struct_mem_in` | not measured |
| `asm-out-float` | C/Asm | asmOutType: a float register output has no meaning | VerifiedCC/C/SemTestsAsm `asm_float_out_ok` | not measured |
| `asm-abi-float` | C/Asm | asmAbiType: a floating register input has no meaning | VerifiedCC/C/SemTestsAsm `asm_float_in_ok` | not measured |
| `asm-enter-itemsok` | C/Step | Step.asmEnter: a block whose operands have no meaning starts | VerifiedCC/C/SemTestsAsm `asm_bits_out_stuck` | not measured |
| `asm-disjoint-bytes` | C/Asm | AsmDisjoint: outputs at different offsets never overlap, whatever their widths | VerifiedCC/C/SemTestsAsm `asm_disjoint_widths` | not measured |
| `asm-next-conflict` | C/Step | Step.asmNext: the next operand starts after a conflict | VerifiedCC/C/SemTestsAsm `asm_conflict_no_next` | not measured |
| `asm-mem-expose` | C/Asm | AsmArgs.inMem: a memory input's object is revealed, not exposed | VerifiedCC/C/SemTestsAsm `asm_mem_in_enter` | not measured |
| `asm-share-memory` | C/Asm | AsmShare.memory: a "memory" block shares nothing | VerifiedCC/C/SemTestsAsm `asm_memory_shares_input` | not measured |
| `asm-outmem-dead` | C/Step | Step.asmEnter: a write-only memory output keeps its previous value | VerifiedCC/C/SemTestsAsm `asm_mem_out_dead` | not measured |
| `asm-kill-after-share` | C/Step | Step.asmEnter: dead output values are killed after sharing, so what they reach is shared | VerifiedCC/C/SemTestsAsm `asm_dead_out_not_shared` | not measured |
| `asm-outmem-rw-dead` | C/Asm | AsmArgs.outMem: a read-write memory output's previous value is dead | VerifiedCC/C/SemTestsAsm `asm_mem_rw_keeps` | not measured |
| `asm-read-share-drop` | C/Asm | Mem.AsmOps.read: a "memory" block's read shares nothing | VerifiedCC/C/SemTestsAsm `asm_frag_read_shares` | not measured |
| `asm-read-share` | C/Asm | Mem.AsmOps.read: a read shares what is reachable, without "memory" too | VerifiedCC/C/SemTestsAsm `asm_frag_read_exposes` | not measured |
| `asm-kill-inputs` | C/Asm | asmKill: a write-only memory output's bytes are dead even where a memory input covers them | VerifiedCC/C/SemTestsAsm `asm_kill_spares_inputs` | not measured |
| `asm-s0-reveal` | C/Step | Step.asmS0UB: the precondition is checked in the current placement only | VerifiedCC/C/SemTestsAsm `asm_pre_placement` | not measured |
| `asm-s0-enter-reveal` | C/Step | Step.asmS0: a block starts in the current placement only | VerifiedCC/C/SemTestsAsm `asm_pre_placement_enter` | not measured |
| `asm-s0ub-placed` | C/Step | Step.asmS0UB: a precondition is undefined where an address is not fixed yet | VerifiedCC/C/SemTestsAsm `asm_unplaced_not_ub` | not measured |
| `asm-trap` | C/Step | Step.asmTrap: a block may not trap | VerifiedCC/C/SemTestsAsm `asm_trap` | not measured |
| `asm-trap-contract` | C/Step | Step.asmTrap: a block may trap whatever its contract | VerifiedCC/C/SemTestsAsm `asm_trap_forbidden` | not measured |
| `asm-free` | C/Asm | Mem.AsmOps.free: a "memory" block may not free | VerifiedCC/C/SemTestsAsm `asm_free_output_ub` | not measured |
| `asm-s0-placed` | C/Step | Step.asmS0: a block starts with addresses not fixed yet | VerifiedCC/C/SemTestsAsm `asm_s0_needs_placement` | not measured |
| `asm-inmem-commit` | C/Asm | AsmArgs.inMem: an ambiguous memory input is not resolved | VerifiedCC/C/SemTestsAsm `asm_amb_in_commits` | not measured |
| `asm-outw-commit` | C/Asm | AsmArgs.outW: an ambiguous register output is not resolved | VerifiedCC/C/SemTestsAsm `asm_amb_out_commits` | not measured |
| `asm-outmem-commit` | C/Asm | AsmArgs.outMem: an ambiguous memory output is not resolved | VerifiedCC/C/SemTestsAsm `asm_amb_mem_out_commits` | not measured |
| `asm-enter-reveal` | C/Step | Step.asmEnter: a block with operands starts in the current placement only | VerifiedCC/C/SemTestsAsm `asm_pre_placement_operand_enter` | not measured |
| `asm-ub-reveal` | C/Step | Step.asmUB: a precondition on an operand's placement is checked in the current placement only | VerifiedCC/C/SemTestsAsm `asm_pre_placement_operand_ub` | not measured |
| `asm-items-zero` | C/Asm | AsmItemsOK: a memory operand of size 0 has a meaning | VerifiedCC/C/SemTestsAsm `asm_mem_zero_refused` | not measured |
| `asm-ub-placed` | C/Step | Step.asmUB: a precondition is undefined where an unrelated address is not fixed yet | VerifiedCC/C/SemTestsAsm `asm_unplaced_operand_not_ub` | not measured |
| `asm-enter-placed` | C/Step | Step.asmEnter: a block with operands starts with unrelated addresses not fixed yet | VerifiedCC/C/SemTestsAsm `asm_operand_entry_places` | not measured |
| `asm-out-bits` | C/Asm | asmOutType: a register output of a bits type has a meaning | VerifiedCC/C/SemTestsAsm `asm_bits_out_refused` | not measured |
| `asm-violation-noblock` | C/Step | AsmViolation: with no block pending, an asmRet with an impossible read is a violation | VerifiedCC/C/SemTestsAsm `asm_noblock_impossible_read` | not measured |
| `asm-record` | C/Step | recordEv: an event during a block is not in its history | VerifiedCC/C/SemTestsAsm `asm_record` | not measured |
| `asm-contract` | C/Step | ContractOK: the responses during a block are not checked against its contract | VerifiedCC/C/SemTestsAsm `asm_contract_exit` | not measured |
| `asm-memory-clobber` | C/Asm | asmMemory: no block has the "memory" clobber | VerifiedCC/C/SemTestsAsm `asm_memory_write_shared_ok` | not measured |
| `asm-memory-percent` | C/Asm | asmMemory: a "%memory" clobber gives the permissions of "memory" | VerifiedCC/C/SemTestsAsm `asm_percent_memory_not_memory` | not measured |
| `asm-access-writable` | C/Asm | Mem.AsmAccess: a block may write a memory input | VerifiedCC/C/SemTestsAsm `asm_mem_in_write_bad` | not measured |
| `asm-access-memory` | C/Asm | Mem.AsmAccess: a block without "memory" may access shared memory | VerifiedCC/C/SemTestsAsm `asm_nomem_write_shared_bad` | not measured |
| `asm-alloc-memory` | C/Asm | Mem.AsmOps.alloc: a block without "memory" may allocate | VerifiedCC/C/SemTestsAsm `asm_nomem_alloc_bad` | not measured |
| `asm-output-io` | C/Asm | Mem.AsmOps.output: a block may not write to a file | VerifiedCC/C/SemTestsAsm `asm_output_io_ok` | not measured |
| `asm-outw-eager` | C/Asm | AsmArgs.outW: a register output's object must be writable storage (its kind) when the block starts | VerifiedCC/C/SemTestsAsm `asm_readonly_reg_output_late` | not measured |
| `asm-outrw-ins` | C/Asm | AsmArgs.outRW: a read-write output's current value is not received | VerifiedCC/C/SemTestsAsm `asm_rw_enter` | not measured |
| `asm-outmem-writable` | C/Asm | AsmArgs.outMem: a memory output may be read-only | VerifiedCC/C/SemTestsAsm `asm_readonly_output_ub` | not measured |
| `asm-inmem-region` | C/Asm | AsmArgs.inMem: a memory input's object is not the block's to read | VerifiedCC/C/SemTestsAsm `asm_mem_in_enter` | not measured |
| `asm-footprint-extra` | C/Asm | asmFootprints: the read of a read-write output is not one of its operand's accesses | VerifiedCC/C/SemTestsAsm `asm_rw_read_conflict_ub` | not measured |

### Milestone 4, the floats slice: the ABI at the target

The register classes at the open-world boundary (`VerifiedCCSpec/Target/X64/Open.lean`:
`AbiSlot`, `AbiSig.fitsRegs`, `argVals`, `retVal`, `abiSlot`, and the
`fitsRegs` premises of `Step.extCall` and `Step.callIn`;
docs/TARGET-SEMANTICS.md, *Register classes*). One mutation per rule or
premise, each killed by a definitions-only test in
`VerifiedCC/Target/OpenFloatTests.lean`. The runs measured only the named
test; the compiler's proofs were not run against the mutants. Run once
(`-j 8`, together with the five older Open mutations whose hunks this PR
rewrote: `open-extcall-width`, `open-ret-width`, `open-callin-addr`,
`extof-arity` and `open-boot-int`): all 19 killed in their named tests.
Codex's first review of PR #151 added the last six, all killed in their
named tests (with `open-ext-defined`, `open-ext-proto` and
`typed1-decl-proto`, whose hunks the variadic filters rewrote; a first
`fabi-callin-total` that added a premise shifted `callIn`'s arguments,
which OpenTests' patterns name, and was rewritten as a conjunction). Its
second review added `fabi-entries-fit` and `fabi-agree-xmm-order`, both
killed: the second is `fabi-xmm-order`'s change, which the agreement
proof now rejects too, since it reads the registers by name
(`xmmReg_read`), not through `xmmArgs`. The third review added
`fabi-retval-xmm1`, `fabi-entries-declared` and `fabi-callin-ret-int`,
and the fourth five more (the SSE widths of `AbiSlot.ok`, a binary64
`long double`, the boundary's per-class bound through the satisfiable
loader assumption `full_loaded`, and the `float` slot through the
interface, `fabi-slot-f32-widen`, later dropped as `fabi-slot-width`'s
change again), all killed; with the `AbiSlot.ok` and `long double` rewrites
`fabi-fits-width` and `fabi-slot-ldouble` got new hunks and were run
again, killed. The fifth added `fabi-entries-total` (an eight-argument
total cap on entries, through `iface_entries_mixed`), killed. `retVal`'s choice of `%xmm0` has two mutations,
`fabi-ret-rax` (the result read from `rax`) and `fabi-retval-xmm1` (from
`%xmm1`). The caller-saved xmm registers have none: they are the absence
of any premise on `zmms` across `extRet`, which a mutation would have to
add.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fabi-sse-from-gpr` | Target/X64/Open | argValsIn: an SSE argument is read from the next INTEGER register | Target/OpenFloatTests `argVals_classes` | not measured |
| `fabi-shared-count` | Target/X64/Open | argValsIn: an SSE argument also uses up an INTEGER register (one count for both classes) | Target/OpenFloatTests `argVals_classes` | not measured |
| `fabi-sse-class` | Target/X64/Open | sseOf: an SSE value is an INTEGER-class ABI value | Target/OpenFloatTests `argVals_classes` | not measured |
| `fabi-sse-high` | Target/X64/Open | sseOf: an SSE value is not the register's low bits (it is taken from bit 64 on) | Target/OpenFloatTests `argVals_sse_low_bits` | not measured |
| `fabi-xmm-order` | Target/X64/Open | xmmArgs: %xmm1 before %xmm0 | Target/OpenFloatTests `argVals_classes` | not measured |
| `fabi-ret-rax` | Target/X64/Open | retVal: an SSE result is read from rax | Target/OpenFloatTests `retVal_sse` | not measured |
| `fabi-fits-total` | Target/X64/Open | AbiSig.fitsRegs: at most six arguments in all, not six INTEGER ones | Target/OpenFloatTests `fitsRegs_counts` | not measured |
| `fabi-fits-sse` | Target/X64/Open | AbiSig.fitsRegs: no bound on the SSE arguments | Target/OpenFloatTests `fitsRegs_counts` | not measured |
| `fabi-fits-width` | Target/X64/Open | AbiSig.fitsRegs: an argument or result wider than 64 bits fits | Target/OpenFloatTests `fitsRegs_counts` | not measured |
| `fabi-extcall-fits` | Target/X64/Open | Step.extCall: a signature that does not fit the registers is called | Target/OpenFloatTests `extCall_needs_fit` | not measured |
| `fabi-callin-fits` | Target/X64/Open | Step.callIn: an entry whose signature does not fit the registers is called | Target/OpenFloatTests `callIn_needs_fit` | not measured |
| `fabi-slot-float` | Target/X64/Open | abiSlot: a floating type is an INTEGER slot | Target/OpenFloatTests `abiSlot_types` | not measured |
| `fabi-slot-width` | Target/X64/Open | abiSlot: a float is passed as 64 bits | Target/OpenFloatTests `abiSlot_types` | not measured |
| `fabi-slot-ldouble` | Target/X64/Open | abiSlot: long double is an SSE slot | Target/OpenFloatTests `abiSlot_types` | not measured |
| `fabi-xmm-alias` | Target/X64/Open | xmmArgs: the eighth SSE argument is read from %xmm6 | Target/OpenFloatTests `argVals_full` | not measured |
| `fabi-extcall-total` | Target/X64/Open | Step.extCall: at most six arguments in all | Target/OpenFloatTests `extCall_full_banks_steps` | not measured |
| `fabi-callin-total` | Target/X64/Open | Step.callIn: at most six arguments in all | Target/OpenFloatTests `callIn_full_banks_steps` | not measured |
| `fabi-extof-variadic` | Target/X64/Open | extOf: a variadic declaration is intercepted | Target/OpenFloatTests `iface_variadic` | not measured |
| `fabi-entries-variadic` | Target/X64/Open | entriesOf: a variadic definition is an entry | Target/OpenFloatTests `iface_variadic` | not measured |
| `fabi-typed-variadic` | Frontend/Typed | retired (issue #687): a used declaration may now be variadic, its calls typed at `Slice.callType` | — | — |
| `fabi-entries-fit` | Target/X64/Open | entriesOf: an entry whose signature does not fit the registers is listed | Target/OpenFloatTests `iface_entries_fit` | not measured |
| `fabi-entries-declared` | Target/X64/Open | entriesOf: slots of the declared parameter types, not the types passed | Target/OpenFloatTests `iface_knr_float` | not measured |
| `fabi-callin-ret-int` | Target/X64/Open | Step.callIn: the frame records an INTEGER result slot | Target/OpenFloatTests `callIn_sse_ret` | not measured |
| `fabi-sse-ok-width` | Target/X64/Open | AbiSlot.ok: an SSE slot of any width up to 64 bits | Target/OpenFloatTests `fitsRegs_sse_widths` | not measured |
| `fabi-slot-ldbl64` | C/Float | abiFmt: a binary64 `long double` has an ABI format (so an SSE slot) | Target/OpenFloatTests `abiSlot_ldouble_ldbl64` | not measured |
| `fabi-arity-total` | Target/X64/Open | Boundary.arity: at most six arguments in all | Compile/OpenLoadedTests `full_loaded` | not measured |
| `fabi-entryarity-total` | Target/X64/Open | Boundary.entryArity: at most six arguments in all | Compile/OpenLoadedTests `full_loaded` | not measured |
| `fabi-entries-total` | Target/X64/Open | entriesOf: an entry has at most eight arguments in all | Target/OpenFloatTests `iface_entries_mixed` | not measured |

### Milestone 4, the floats slice: the ABI on the C side

`float` and `double` values at the boundary (`VerifiedCCSpec/C/Value.lean`:
`ToAbi.f32`, `ToAbi.f64`, `OfAbi.f32`, `OfAbi.f64`; `Step.lean`:
`ToAbiRet.missingFlt`, the K&R `float` premise of `Step.callInUB`;
docs/C-SEMANTICS.md, *Floating point*). PR 1's interim rules for
floating values at the boundary now concern `long double` only
(`noAbiTy`), so the mutations `flt-isflt-double`, `flt-fltout-args`,
`flt-fltout-ret`, `flt-readable-flt`, `flt-ext-ret`, `flt-retoutub` and
`flt-retoutub-indet` above mutate the narrowed rules and their tests use
`long double`; the four `flt-callinflt-*` mutations went with
`Step.callInFltUB`, and the test `callIn_unreadable_no_ub` with them
(see `callIn_flt_no_ub`). Each new mutation is killed by a definitions-only
test in `VerifiedCC/C/SemTestsFloat.lean`; run once (`-j 8`, with the
ten older ones whose hunks or tests changed, and `flt-callin-bad`,
`flt-readable-len`, `flt-callub-out`): all killed in their named tests
(`fcabi-missingflt` first removed only the constructor, leaving its
docstring dangling, and was rewritten to remove both). Codex's first
review of PR #177 moved `long double`'s exclusion into the shared
`abiFmt` (`VerifiedCCSpec/C/Float.lean`), used by `ToAbi`, `OfAbi`,
`ToAbiRet.missingFlt`, `noAbiTy` and the target's `abiSlot`, so
`fabi-slot-ldbl64` now mutates `abiFmt` and the `abiSlot` mutations
and `flt-isflt-double`, `fcabi-ofabi-f32-fmt` and `fcabi-missingflt`
got new hunks; it narrowed the K&R premise of `Step.callInUB` to
callbacks whose parameters some values can be placed in, and added
`fcabi-callinub-knr-place`. All were run again: killed. The second
review added `fcabi-readable-flt` and `fcabi-missingflt-f64`, killed
(with `fcabi-missingflt`, `fcabi-callinub-knr` and `flt-readable-flt`,
whose tests changed). The third added `fcabi-toabi-f32-fmt`, killed.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fcabi-toabi-f64-int` | C/Value | ToAbi.f64: a `double` crosses as an INTEGER value | C/SemTestsFloat `toAbi_flt` | not measured |
| `fcabi-toabi-f32-bits` | C/Value | ToAbi.f32: the sign bit dropped | C/SemTestsFloat `toAbi_flt` | not measured |
| `fcabi-ofabi-f64-int` | C/Value | OfAbi.f64: a `double` read from an INTEGER value | C/SemTestsFloat `ofAbi_flt` | not measured |
| `fcabi-ofabi-f32-fmt` | C/Value | OfAbi.f32: any floating type reads 32 SSE bits | C/SemTestsFloat `ofAbi_class_mismatch` | not measured |
| `fcabi-missingflt` | C/Step | ToAbiRet: no value for a `double` function that fell off its end | C/SemTestsFloat `toAbiRet_missing_dbl` | not measured |
| `fcabi-missingflt-f64` | C/Step | ToAbiRet.missingFlt: only a `double` function returns SSE bits after falling off its end | C/SemTestsFloat `toAbiRet_missing_dbl` | not measured |
| `fcabi-toabi-f32-fmt` | C/Value | ToAbi.f32: a `float` value passed as a value of any floating type | C/SemTestsFloat `toAbi_flt_width` | not measured |

## Multi-event steps and volatile read-modify-write: the semantics

`State.emit`, `Step.emitCons`, `Step.emitNil`, `Step.volRMW` and
`Step.volRMWUB` (`C/Step.lean`), and `VolRMW` and `VolRMWReadEvs`
(`C/VolRMW.lean`), checked by `C/SemTestsVolRMW.lean`. The compiler's
slice does not accept volatile objects yet.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `me-emitcons-silent` | C/Step | Step.emitCons: a pending event is dropped (the drain step is silent) | C/SemTestsVolRMW `emit_cons_only` | not measured |
| `me-emitnil-resume` | C/Step | Step.emitNil: the drain does not resume the state the step reached | C/SemTestsVolRMW `emit_nil_only` | not measured |
| `me-volrmw-order` | C/Step | Step.volRMW: the pending events are in reverse order (the write before the read) | C/SemTestsVolRMW `vol_add_step_trace` | not measured |
| `me-volrmwub-noread` | C/Step | Step.volRMWUB: undefined before the read's event | C/SemTestsVolRMW `vol_add_overflow_step` | not measured |
| `me-readevs-empty` | C/VolRMW | VolRMWReadEvs: an undefined read-modify-write may make no event although its read can be made | C/SemTestsVolRMW `vol_add_overflow_has_read` | not measured |
| `me-rmw-compound-order` | C/VolRMW | VolRMW.compound: the write's event before the read's | C/SemTestsVolRMW `vol_add_events` | not measured |
| `me-rmw-incdec-post` | C/VolRMW | VolRMW.incDec: a postfix operator's value is the new value | C/SemTestsVolRMW `vol_postinc_events` | not measured |
| `me-rmw-ptrincdec-post` | C/VolRMW | VolRMW.ptrIncDec: a postfix operator's value is the new pointer | C/SemTestsVolRMW `vol_ptr_postinc_events` | not measured |
| `me-rmw-ptrcompound-value` | C/VolRMW | VolRMW.ptrCompound: the value is the pointer read, not the one stored | C/SemTestsVolRMW `vol_ptr_add_events` | not measured |
| `me-redex-int-rhs` | C/VolRMW | VolRMWRedex: only an integer right operand (an indeterminate one is stuck, not undefined) | C/SemTestsVolRMW `vol_add_indet_ub` | not measured |
| `me-volrmw-readconflict` | C/Step | Step.volRMW: the write is made although the read conflicts | C/SemTestsVolRMW `vol_rmw_read_conflict_no_write` | not measured |
| `me-readconflict-write` | C/Step | Step.volRMWReadConflictUB: the write's event is made too | C/SemTestsVolRMW `vol_rmw_read_conflict_ub` | not measured |
| `me-plug2-position` | C/VolRMW | Plug2.kid: the second replacement is not made at the position of the first | C/SemTestsVolRMW `vol_rmw_conflict_at_position` | not measured |

## Milestone 4, floating compound assignment and `++`/`--` (the C semantics)

`Red.fcompound`, `Red.fincDec`, `RedUB.fcompoundBack`, `fltOne` and the slice's floating nodes
(`NodeInSlice`, `FltCompoundInSlice`; docs/C-SEMANTICS.md, *Floating
compound assignment and `++`/`--`*). One mutation per premise, each
killed by a definitions-only test in `VerifiedCC/C/SemTestsFltCompound.lean`.
Run once each (`-j 8`): all 22 killed in their named tests
(`fc-back-ub` and `fc-back-slice` after Codex round 1 on PR #172,
`fc-bool-back` and `fc-op` after round 2, when `fc-slice-back`,
`fc-slice-to` and `fc-back-slice` moved to tests whose other conversion
is of the slice, and were run again). Only the named
tests were measured, not the compiler's proofs. The premises without a
mutation are `accessOf` (shared with the integer rules, whose mutations
cover it) and `FltIncDecInSlice`'s parts (one mutation removes the whole
disjunct; the frontend gives a floating `++`/`--` its operand's type and
kind, `SemTestsFltCompoundFrontend`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fc-read` | C/Expr | Red.fcompound: the read of `l` not in the conflict check | C/SemTestsFltCompound `fcompound_read_conflict_ub` | not measured |
| `fc-clash` | C/Expr | Red.fcompound: no check of the store against unsettled writes | C/SemTestsFltCompound `fcompound_clash_ub` | not measured |
| `fc-back` | C/Expr | Red.fcompound: no conversion back to `l`'s type | C/SemTestsFltCompound `fcompound_int_trunc` | not measured |
| `fc-tocomp` | C/Expr | Red.fcompound: no conversion to the computation type | C/SemTestsFltCompound `fcompound_int_trunc` | not measured |
| `fc-value` | C/Expr | Red.fcompound: the value before the conversion back | C/SemTestsFltCompound `fcompound_int_trunc` | not measured |
| `fc-kind` | C/Expr | Red.fcompound: the format not the node's kind | C/SemTestsFltCompound `fcompound_kind_mismatch` | not measured |
| `fc-volatile` | C/Expr | Red.fcompound: a volatile `l` updated as an ordinary object | C/SemTestsFltCompound `fcompound_volatile_stuck` | not measured |
| `fi-one64` | C/FltCompound | fltOne: the `double` `1.0` is `2.0` | C/SemTestsFltCompound `fincDec_post` | not measured |
| `fi-one32` | C/FltCompound | fltOne: the `float` `1.0f` is `2.0f` | C/SemTestsFltCompound `fincDec_float` | not measured |
| `fi-post` | C/Expr | Red.fincDec: postfix `++` has the new value | C/SemTestsFltCompound `fincDec_post` | not measured |
| `fi-dir` | C/Expr | Red.fincDec: `--` adds `1.0` | C/SemTestsFltCompound `fincDec_pre_dec` | not measured |
| `fi-clash` | C/Expr | Red.fincDec: no check of the update against unsettled writes | C/SemTestsFltCompound `fincDec_clash_ub` | not measured |
| `fi-volatile` | C/Expr | Red.fincDec: a volatile operand updated as an ordinary object | C/SemTestsFltCompound `fcompound_volatile_stuck` | not measured |
| `fc-slice` | C/Expr | NodeInSlice: no floating compound assignment | C/SemTestsFltCompound `fcompound_inSlice` | not measured |
| `fi-slice` | C/Expr | NodeInSlice: no floating `++`/`--` | C/SemTestsFltCompound `fincDec_inSlice` | not measured |
| `fc-slice-back` | C/FltCompound | FltCompoundInSlice: any conversion back | C/SemTestsFltCompound `fcompound_back_out` | not measured |
| `fc-slice-to` | C/FltCompound | FltCompoundInSlice: any conversion to the computation type | C/SemTestsFltCompound `fcompound_tc_out` | not measured |
| `fc-slice-op` | C/FltCompound | FltCompoundInSlice: a floating `%=` | C/SemTestsFltCompound `fcompound_rem_out` | not measured |
| `fc-back-ub` | C/Expr | RedUB.fcompoundBack: no undefined choice of the result | C/SemTestsFltCompound `fcompound_snan_ub` | not measured |
| `fc-back-slice` | C/Expr | RedUB.fcompoundBack: also outside the slice | C/SemTestsFltCompound `fcompound_back_out_no_ub` | not measured |
| `fc-bool-back` | C/FltCompound | fltBack: the frontend's tag to `_Bool` | C/SemTestsFltCompound `fcompound_bool_step` | not measured |
| `fc-op` | C/Expr | Red.fcompound: every operator adds | C/SemTestsFltCompound `fcompound_div` | not measured |

## The strings slice (string literals in the C semantics)

One mutation per rule of docs/C-SEMANTICS.md, *String literals*, each
killed by a test of `VerifiedCC/C/SemTestsStrings.lean` (the intake's
conditions on a literal, `Slice.stringsOk`, by the kernel-checked
`string_unit_checked`, `string_unit_names` and `string_unit_decl` of
tests/lean/IntakeTests, and the name and size conditions by the emission
proofs that use them, below).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `str-lit-offset` | C/Expr | Red.stringLit: a literal designates the second element of its array | `str_lit_designates` | |
| `str-resolve-fallback` | C/Program | Linked.resolve: a static initialiser's address of a literal resolves to no block | `str_ptr_init` | `str_resolves`, `str_links` |
| `str-block-symbol` | C/Program | Linked.strBlock: every literal of a unit is its first literal's block | `distinct_blocks` | `str_resolves` |
| `str-block-writable` | C/Strings | StrBlock.kind: a literal's block is writable | `str_startup_block` | `str_modify_ub` |
| `str-block-nonull` | C/Strings | StrBlock.size: no room for the terminating null | `str_startup_block` | `wide_block`, `char16_block` |
| `str-block-reversed` | C/Strings | StrBlock.contents: the code units in reverse order | `str_startup_block` | `wide_block` |
| `str-block-align` | C/Strings | StrBlock.align: a wide literal is byte-aligned | `wide_block` | `char16_block` |
| `str-envstatic-bound` | C/Program | InitMem.envStatic: the environment's static storage starts over the literals' blocks | `str_startup_witness` | |
| `str-init-count` | C/Strings | strInitBytes: the last unit copied is a zero | `init_string_drop_null` | |
| `str-init-room` | C/Step | Step.initString: a literal longer than the array (beyond its null) initialises it, truncated | `init_string_too_long_stuck` | |
| `str-init-volatile` | C/Step | Step.initString: an array with a volatile part is initialised in one silent step | `init_string_volatile_stuck` | |
| `str-slice-refusal` | Frontend/Slice | checkStrings: a literal not as the compiler emits it is refused under another id (`slice.expr`) | tests/lean/IntakeTests `string_unit_checked` | |
| `strx-decl` | Frontend/Slice | strOk: a literal's symbol may be a name the unit declares | tests/lean/IntakeTests `string_unit_decl` | |
| `strx-dup` | Frontend/Slice | strOk: two literals may have one symbol | tests/lean/IntakeTests `string_unit_checked` | |
| `strx-empty` | Frontend/Slice | strOk: a literal may have no code unit | tests/lean/IntakeTests `string_unit_checked` | |
| `strx-width` | Frontend/Slice | strOk: a code unit may be 8 bytes wide | tests/lean/IntakeTests `string_unit_names` | |
| `strx-range` | Frontend/Slice | strOk: a code unit may be out of its width's range | tests/lean/IntakeTests `string_unit_checked` | |
| `strx-name-digits` | Frontend/Slice | ownedTail (litName, Names.numbered): the number after the owner may hold any characters | tests/lean/IntakeTests `string_unit_names` | |
| `strx-name-empty` | Frontend/Slice | ownedTail (litName, Names.numbered): no digit after the owner | tests/lean/IntakeTests `string_unit_names` | |
| `strx-owner-empty` | Frontend/Slice | ownedTail: an empty owner is taken | tests/lean/IntakeTests `string_unit_owned_names` | not measured |
| `strx-owner-start` | Frontend/Slice | ownedTail: the owner may start with a digit | tests/lean/IntakeTests `string_unit_owned_names` | not measured |
| `strx-name-asked` | Frontend/Slice | litOk: the literal's name is not asked | Proof/Emit/TotalUnit `litName_of_stringsOk` | `plain_of` (the emitted label is no other symbol's); not measured |
| `strx-size` | Frontend/Slice | litOk: a literal may have `2 ^ 32` code units or more | Proof/Emit/TotalUnit `lit_align` (the object's size below `2 ^ 63`) | not measured |
| `str-block-unit` | C/Program | Linked.strBlock: the unit is not compared (another unit's `.str.0`) | `str_per_unit` | |
| `str-init-vol-above` | C/Step | Step.initString: a member of a volatile structure is initialised silently | `init_string_volatile_member_stuck` | |
| `str-prune-keep` | Frontend/Slice | prune: the removed definitions' literals are kept | tests/lean/IntakeTests `unused_helper_string_pruned` | the `#guard`s on `intake?` |
| `str-prune-drop` | Frontend/Slice | prune: every literal is removed | tests/lean/IntakeTests `used_helper_string_kept` | |
| `str-init-drop-siblings` | C/Step | Step.initString: the other pending steps are dropped | `init_string_keeps_siblings` | |

The `strx-` mutations come from the PR that compiles literal
expressions: each is a condition of `Slice.stringsOk`. The emission
proofs use the name (a literal's label is no other symbol's:
`TotalUnit.litName_of_stringsOk`, used by `plain_of`), the size bound
(its object within `NamesOk.align`: `lit_align`), the width and the
declaration and earlier-literal conditions; the startup proofs use the
nonempty one (a positive block size). The range condition is the
intake's own (the emitted bytes and the startup bytes both take a code
unit's low bytes). No test can hold a literal of `2 ^ 32` code units, so
`strx-size` and `strx-name-asked` are killed by those proofs.

`str-block-unit` to `str-prune-drop` come from Codex's first review of the PR: string symbols
are per unit (each unit numbers its own `.str.N`), the volatility of an
enclosing object, and the literals of pruned header definitions;
`str-volstep-string` from its second (a later volatile store must not
pass a pending volatile string step, C11 6.7.9p19); and
`str-init-drop-siblings` from its seventh. The image's placement of
literals (`Main.ImageMem`, `Main.pins`) has its own mutations (*Ledger
decision 49:d*, above).

Removing the refusal outright is rejected first by the proof
`InSlice.strings` (Frontend/Slice), which the compiler's proofs use, so
the mutation renames the rejection instead.

### Arrays initialised from string literals in the intake (decision 46, first part)

The mutations of the intake's rules for an array initialised from a
literal (docs/design/SLICES.md, *Arrays initialised from string
literals*), each killed by a test of tests/lean/IntakeTests
(Frontend/Slice) or `IR/Lc/LowerTests` (Frontend/Typed).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `stri-slice-step` | Frontend/Slice | checkInitStep: an automatic string initialiser is refused | `string_init_accepted` | |
| `stri-slice-static` | Frontend/Slice | checkStaticInit: a static string initialiser is refused | `static_string_init_accepted` | |
| `stri-slice-arrok` | Frontend/Slice | compInitStep: `strArrOk` not asked | `string_init_counts` | |
| `stri-slice-rows` | Frontend/Slice | compInitStep: a string step into a row of an array of arrays is admitted | `string_init_rows` | |
| `stri-arrok-count` | Frontend/Slice | strArrOk: `count ≤ n` for `count = min n units.size` | `string_init_counts` | |
| `stri-arrok-room` | Frontend/Slice | strArrOk: `units.size ≤ n + 1` not asked | `string_init_counts` | |
| `stri-arrok-volatile` | Frontend/Slice | strArrOk: an array with a volatile part is admitted | `string_arr_volatile` | |
| `stri-arrok-vol-above` | Frontend/Slice | strArrOk: an array inside a volatile object is admitted | `string_arr_volatile` | |
| `stri-arrok-kind` | Frontend/Slice | strArrOk: any integer kind (`__int128`) is admitted | `string_arr_kind` | |
| `stri-typed-arrok` | Frontend/Typed | initStep: a string step without `strArrOk` | IR/Lc/LowerTests `typed_string_step` | `Typed.strStep_facts` (Frontend/TypedFacts), then the Lower and Progress proofs |

`str-slice-refusal` above still applies: the step of an array initialised
from a literal has no `StringData`, so `InSlice.strings` is unchanged.

## Member access commits an ambiguous pointer

`Red.member` (`C/Expr.lean`) commits an ambiguous base pointer by the
size of the structure or union, as the member's object is the one after
it (C17 6.5.2.3p4), checked by `C/SemTestsStructs.lean`. The compiler's
member `ptrAdd` commits the same way (`Instr.ptrAdd`'s `whole`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mc-red-member-commit` | C/Expr | Red.member: an ambiguous base committed by the member's offset (nothing at offset 0) | C/SemTestsStructs `member_amb_sub_ub` | the Lower proofs (not measured) |
| `mc-red-member-within` | C/Expr | Red.member: a member need not lie within its structure | C/SemTestsStructs `member_outside_struct_ub` | not measured |

### Milestone 4, the floats slice: K&R `float` parameters

The relational entry conversion of an old-style `float` parameter
(`VerifiedCCSpec/C/Step.lean`: `BindParams.consFlt`; docs/C-SEMANTICS.md,
*Floating point*). With it, `FltCallOut`'s second case and the K&R
premise of `Step.callInUB` are gone, and with them the mutations
`flt-fltout-knr`, `flt-fltout-proto`, `flt-fltout-compat`,
`flt-fltout-argsok`, `flt-fltout-place`, `fcabi-callinub-knr` and
`fcabi-callinub-knr-place`. `flt-fltout-ext`, `flt-fltout-extok` and
`flt-fltout-pre` got new hunks (`flt-fltout-ext` a new test,
`not_fltCallOut_unit`). Run once (`-j 8`, with those three and the ten
older mutations whose tests changed: `c-r2-knr-entry`, `flt-fltout-args`,
`flt-fltout-ret`, `flt-fltout-pass`, `flt-fltout-void`, `flt-fltout-nc`,
`flt-readable-flt`, `flt-readable-len`, `flt-callub-out`,
`fcabi-readable-flt`): all killed in their named tests. Codex's first
review of PR #185 added `fknr-consflt-never`, killed by the
constructive binding `knr_float_param_bind` (now through its
general form `knr_float_bind_of`, which the fourth review added for the
overflow and NaN entries); its third added
`fknr-callinub-always`, killed by the linked callback with no step to
undefined behaviour, `knr_float_callIn_linked_no_ub`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fknr-consflt-unconverted` | C/Step | BindParams.consFlt: the promoted `double` argument stored unconverted | C/SemTestsFloat `bindParams_knr_float` | not measured |
| `fknr-consflt-any` | C/Step | BindParams.consFlt: the parameter holds any value, not a permitted rounding | C/SemTestsFloat `bindParams_knr_float` | not measured |
| `fknr-consflt-never` | C/Step | BindParams.consFlt: only between equal floating types, so never for a K&R `float` parameter | C/SemTestsVolatile `knr_float_bind_of` | not measured |
| `fknr-callinub-always` | C/Step | Step.callInUB: every callback undefined, a placeable one included | C/SemTestsVolatile `knr_float_callIn_linked_no_ub` | not measured |

## Compound assignment after a call

`Touch.byCall`, `Footprint.settleCall` and `CompoundNoConflict`
(`C/Expr.lean`): `Footprint.settleCall` is applied to a call's operands
by `Step.retInternal`, `Step.extRet` (`C/Step.lean`), and to a builtin's
own operands by `Red.builtin`, `Red.overflow`, `Red.memcpy` and
`Red.memcpyZero`; `PlugRet` (`C/Expr.lean`), which also settles the
sequenced operators' first operands on the path to the hole, is used by
`Step.retInternal` and `Step.extRet`, and by `Step.exprStep` for a
builtin's value (`PlugRed`, `RExpr.isBuiltin`). The markers are
used by `Red.compound`, `Red.ptrCompound`, `Red.fcompound`,
`VolRMW.compound` and `VolRMW.ptrCompound`; checked by
`C/SemTestsCompoundCall.lean`, `C/SemTestsVolRMW.lean`,
`C/SemTestsFltCompound.lean` and the builtins' tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cc-compound-call-read` | C/Expr | Red.compound: the read of the left operand conflicts with a write a call settled (x += f(x = 4) is undefined) | C/SemTestsCompoundCall `assign_call_compound_ok` | not measured |
| `cc-ptrcompound-call-read` | C/Expr | Red.ptrCompound: the read of the left operand conflicts with a write a call settled | C/SemTestsCompoundCall `ptr_call_compound_ok` | not measured |
| `cc-volrmw-compound-call-read` | C/VolRMW | VolRMW.compound: the read of the volatile left operand conflicts with a write a call settled | C/SemTestsVolRMW `vol_add_after_call_ok` | not measured |
| `cc-volrmw-ptrcompound-call-read` | C/VolRMW | VolRMW.ptrCompound: the read of the volatile left operand conflicts with a write a call settled | C/SemTestsVolRMW `vol_ptr_add_after_call_ok` | not measured |
| `cc-fcompound-call-read` | C/Expr | Red.fcompound: the read of the left operand conflicts with a write a call settled | C/SemTestsFltCompound `fcompound_after_call_ok` | not measured |
| `cc-volrmw-compound-read` | C/VolRMW | VolRMW.compound: the read of the volatile left operand is not in the conflict check | C/SemTestsVolRMW `vol_add_comma_ub` | not measured |
| `cc-volrmw-ptrcompound-read` | C/VolRMW | VolRMW.ptrCompound: the read of the volatile left operand is not in the conflict check | C/SemTestsVolRMW `vol_ptr_add_comma_ub` | not measured |
| `cc-nc-filter` | C/Expr | CompoundNoConflict: the read is checked against the accesses a call settled too | C/SemTestsCompoundCall `incr_call_compound_ok` | not measured |
| `cc-nc-any-call` | C/Expr | CompoundNoConflict: a call in the right operand exempts all of its accesses | C/SemTestsCompoundCall `write_after_call_ub` | not measured |
| `cc-nc-by-object` | C/Expr | CompoundNoConflict: a write a call settled exempts every access to its object | C/SemTestsCompoundCall `same_object_write_after_call_ub` | not measured |
| `cc-call-entry-hole` | C/Step | CallStep.internal: the caller's hole does not keep the call's operands' accesses | C/SemTestsR2 `call_entry_saves_arg_fp` | not measured |
| `cc-nc-operands` | C/Expr | CompoundNoConflict: the operands' own accesses are not checked (a[i] += f(i++) is defined) | C/SemTestsCompoundCall `lhs_read_call_write_ub` | not measured |
| `cc-settle-clears-bycall` | C/Expr | Footprint.settle: a sequence point after a call drops the call's marker | C/SemTestsCompoundCall `comma_after_call_compound_ok` | not measured |
| `cc-settlecall-unmarked` | C/Expr | Footprint.settleCall: the accesses are settled but not marked as the call's | C/SemTestsCompoundCall `incr_call_compound_ok` | not measured |
| `cc-retinternal-bycall` | C/Step | Step.retInternal: the return settles the operands as a sequence point, not as the call's | C/SemTestsCompoundCall `incr_call_compound_ok` | not measured |
| `cc-extret-bycall` | C/Step | Step.extRet: the return settles the operands as a sequence point, not as the call's | C/SemTestsCompoundCall `ext_call_settles_by_call` | not measured |
| `cc-plugret-seqd` | C/Expr | PlugRet: a call's return does not settle the first operand of a sequenced operator on the path to it (x += (x = 3, f()) is undefined) | C/SemTestsCompoundCall `comma_before_call_compound_ok` | not measured |
| `cc-retinternal-plugret` | C/Step | Step.retInternal: the value fills the hole by Plug, settling no sequenced operator's first operand | C/SemTestsCompoundCall `and_before_call_compound_ok` | not measured |
| `cc-extret-plugret` | C/Step | Step.extRet: the value fills the hole by Plug, settling no sequenced operator's first operand | C/SemTestsCompoundCall `ext_comma_before_call_ok` | not measured |
| `cc-isbuiltin` | C/Expr | RExpr.isBuiltin: no redex is a builtin's, so a builtin's value fills its position by Plug (x += (x = 3, __builtin_popcount(15u)) is undefined) | C/SemTestsCompoundCall `popcount_after_seq_compound_ok` | not measured |
| `cc-plugred-ret` | C/Expr | PlugRed: a builtin's value fills its position by Plug, settling no sequenced operator's first operand | C/SemTestsCompoundCall `memcpy_after_seq_compound_ok` | not measured |
| `cc-exprstep-plugred` | C/Step | Step.exprStep: every redex's result fills its position by PlugRet, settling the sequenced operators' first operands on the path to it (x += (x = 3, 4) is defined) | C/SemTestsCompoundCall `const_after_seq_ub` | not measured |
| `cc-builtin-bycall` | C/Expr | Red.builtin: the return settles the operand as a sequence point, not as a call's | C/SemTestsCompoundCall `builtin_call_compound_ok` | not measured |
| `cc-ovf-bycall` | C/Expr | Red.overflow: the return settles the operands as a sequence point, not as a call's | C/SemTestsOverflow `ovf_add_step` | not measured |
| `cc-mc-bycall` | C/Expr | Red.memcpy: the return settles the operands as a sequence point, not as a call's | C/SemTestsMemcpy `memcpy_count_settled` | not measured |
| `cc-mczero-bycall` | C/Expr | Red.memcpyZero: the return settles the operands as a sequence point, not as a call's | C/SemTestsMemcpy `memcpy_zero_result` | not measured |

## Arrays of arrays in the C semantics (semantics first)

`objSize`, `objAlign` (`C/Layout.lean`), `rowAlign` (`ptrAlign`) (`C/Value.lean`), `arrayExtent` (`C/Expr.lean`),
`subobject`, `holdsComp` (`C/Subobject.lean`) and `constObj`
(`C/Program.lean`) through arrays of arrays at any depth, checked by
`C/SemTestsMultidim.lean`. The intake admits arrays of arrays of
the integer and pointer types of the slice since aggregates PR C (*Arrays of arrays and pointers to arrays
in the intake*, below), and still refuses an automatic initialiser
through one, the object's own or a member's (`Slice.rowsOnPath`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `md-objsize-depth` | C/Layout | objSize: an array of arrays has no size | C/SemTestsMultidim `block_enters` | |
| `md-objalign-depth` | C/Layout | objAlign: an array of arrays has no alignment | C/SemTestsMultidim `layout` | |
| `md-extent-row` | C/Expr | arrayExtent: an array of rows of unknown length asks a scalar element's size | C/SemTestsMultidim `extent` | |
| `md-subobject-elem` | C/Subobject | subobject: no path into an array of arrays | C/SemTestsMultidim `paths` | |
| `md-constobj-depth` | C/Layout | constObj: only one level of arrays | C/SemTestsMultidim `const_any_depth` | |
| `md-slice-rows` | Frontend/Slice | rowsOnPath: an initialiser through a member array of arrays is in the intake | tests/lean/StructsTests `comp_init_rows` | |
| `md-ptralign-depth` | C/Value | rowAlign (for ptrAlign and arrayExtent): an array of arrays skips its element alignment (1, beside the pointee's own Quals.align), at a conversion to a pointer to one (`int (*)[2][3]`) and at the decay of an array whose element is one (`int[2][2][3]`; `arrayExtent` of `int[2][3]` asks `rowAlign` of `int[3]`, unchanged) | C/SemTestsMultidim `cast_mat_ptr_align` | |
| `md-slice-rows-elem` | Frontend/Slice | rowsOnPath: a path through an element of an array of structures is not followed | tests/lean/StructsTests `comp_init_rows` | |
| `md-holdscomp-depth` | C/Subobject | holdsComp: only one level of arrays | C/SemTestsMultidim `holdsComp_any_depth` | |

## Arrays of arrays and pointers to arrays in the intake (aggregates PR C)

`Slice.QualType.elem?`, `Slice.Ty.arr`, and the
changes to `Slice.QualType.object?`, `Slice.CType.slice?` and the decay
case of `Slice.checkConv` (docs/design/SLICES.md, *Arrays of arrays and
pointers to arrays*), checked by tests/lean/MultidimTests.lean.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mdc-elem-zero` | Frontend/Slice | elem?: an array of length 0 is a pointer's target | MultidimTests `ptr_to_array_types` | |
| `mdc-elem-quals` | Frontend/Slice | elem?: an array level's qualifiers are not checked | MultidimTests `ptr_to_array_types` | |
| `mdc-object-count` | Frontend/Slice | object?: an array of arrays counts its outer elements only | MultidimTests `object_multidim` | |
| `mdc-object-depth` | Frontend/Slice | object?: only one-dimensional arrays are objects | MultidimTests `object_multidim` | |
| `mdc-decay-any` | Frontend/Slice | checkConv: an array decays to a pointer to any slice type | MultidimTests `decay_row` | |
| `mdc-ptr-target` | Frontend/Slice | CType.slice?: a pointer's target is a slice type only, not an array | MultidimTests `ptr_to_array_types` | |

The arrays-of-structures unblocker's PR 1 (docs/design/SLICES.md, *Arrays of structures*): the built-in `va_list` entry, its diagnostic, and the row structure's check.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `aos-va-entry` | Frontend/Slice | vaEntry: no entry is the built-in va_list structure, so `&ap` has a slice type | MultidimTests `ptr_to_array_types` | |
| `aos-va-code` | Frontend/Slice | typeReject: a pointer to a va_list object gets slice.type, not slice.va-list-ptr | MultidimTests `multidim_outside` | |
| `aos-va-tag` | Frontend/Slice | checkVaTag: the built-in va_list structure at another entry is not refused | MultidimTests `multidim_outside` | |
| `aos-va-shape` | Frontend/Slice | vaShaped: any structure of the tag `__va_list_tag` is shaped as the built-in | MultidimTests `multidim_outside` | |
| `aos-elem-len` | Frontend/Slice | elemV?: an array of structures of length 0 is a row type at vol := true | MultidimTests `ptr_to_array_types` | |
| `aos-elem-qual` | Frontend/Slice | elem?: a row structure's qualifiers are not checked (volatile structures in rows) | MultidimTests `ptr_to_array_types` | |
| `aos-ptrcomp-rows` | Frontend/Slice | checkPtrComp: a row pointer's structure is not checked (packed rows pass) | MultidimTests `multidim_outside` | |

The arrays-of-structures unblocker's PR 2 (docs/design/SLICES.md, *Arrays of structures*): arrays of arrays of structures and unions as objects, and their decay.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `aos2-comp-count` | Frontend/Slice | compObject?: an array of arrays of structures counts its rows, not its structures | MultidimTests `comp_rows` | |
| `aos2-comp-quals` | Frontend/Slice | compObject?: an array of structures' own qualifiers are not checked | MultidimTests `comp_rows` | |
| `aos2-decay-flat` | Frontend/Slice | checkConv: `struct S [2][3]` decays to `struct S *` | MultidimTests `comp_rows` | |
| `aos2-decay-row` | Frontend/Slice | checkConv: the decay of an array of arrays of structures does not check its destination's pointee (any pointer type of the slice) | MultidimTests `comp_rows` | |

## Small constructs, C semantics

One mutation per new rule of docs/C-SEMANTICS.md, *Small constructs*,
each killed by a definitions-only test of
`VerifiedCC/C/SemTestsSmallGaps.lean` (`sg-noreturn-cross` to
`sg-pragma-fenv` after Codex round 1 on PR #176, `sg-noreturn-ext` to
`sg-slice-null-nullptr` after round 2, `sg-nullptr-placed` and
`sg-noreturn-ext-abi` after round 3, `sg-pragma-word` and
`sg-intptradd-read` after round 4, `sg-slice-intptradd-fun` after round
5, `sg-enum-names`, `sg-intptradd-funptr` and `sg-cast-ptr-same` (retired
by #183, which drops `Conv.castPtr`'s `CType.same` alternative: `tyCompat`
now relates pointers to atomic and complex types to themselves) after
round 6 (with `sg-cast-ptr` and `sg-intptradd-noconv` retargeted and run
again, killed), `sg-nullptr-zero-vol` after round 7 (first written as
`True`, which other tests' proofs of the premise reject; it now weakens
the premise and is killed), when `sg-pragma-fenv` and `sg-pragma-word` moved to `pragmaWords`;
round 2 also moved `sg-nullptr-load-dead` and `sg-nullptr-rep`
to the load that `Red.loadNullptr` now takes). With `Conv.fltToWide`, the
floats slice's `flt-toint-width` (`Conv.fltToInt` admitting `__int128`)
became equivalent (the same result on the same domain) and is removed;
`flt-fromint-width` is now killed by `int128_toFlt_not_low64`. Run once
each (`-j 8`): all 37 killed in their named tests (`sg-intptradd-call`
after round 11, when `Red.intPtrAdd` took #180's `CompoundNoConflict`;
`sg-intptradd-read` and `sg-intptradd-noconv` were retargeted to it and to six-field touches and run again, killed). `sg-noreturn-ext-abi`
was first written as dropping the `OfAbiRet` premise, which left the
constructor's binders unused and failed in `C/Step.lean`; it now weakens
the premise and is killed. Round 2 also
retargeted three earlier mutations whose hunks the enumerated types'
relation or `Conv.fltToWide` had made stale (`c-r2-knr-proto`,
`m4s-r1-compmatch-type`, `flt-toint-kind`); each was run once again and
is killed in its named test. Round 4 scoped `c-contract-extret`'s hunk to
`Step.extRet` (`Step.extRetNoreturnUB` has the same premise) and ran it
again, and ran the floating compound assignment's `fc-slice`,
`fc-slice-back` and `fc-slice-to` again, whose tests the wider
`ConvInSlice` changed: all killed. `sg-range-order` and
`sg-noreturn` were first written as dropping their premise, which other
tests' proofs supply (`init_any_order`, `retOut_flt_no_ub`), so they
failed elsewhere; they now weaken the premise instead and are killed.
The compiler's proofs were not run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `sg-enum-index` | C/Program | Linked.enumRel: enumerated types of two units compared by table index | C/SemTestsSmallGaps `enumRel_units` | not measured |
| `sg-enum-values` | C/SmallGaps | enumMatch: the constants' values not compared | C/SemTestsSmallGaps `enum_match` | not measured |
| `sg-cast-ptr` | C/Value | Conv.castPtr: no result | C/SemTestsSmallGaps `cast_ptr_identity` | not measured |
| `sg-slice-cast` | C/Value | ConvInSlice: an identity cast outside the slice | C/SemTestsSmallGaps `cast_identity_inSlice` | not measured |
| `sg-wide-tof-round` | C/SmallGaps | wideIntToFlt: to `float` rounds toward zero | C/SemTestsSmallGaps `wide_toFlt` | not measured |
| `sg-flt-towide-range` | C/Value | Conv.fltToWide: `long`'s range | C/SemTestsSmallGaps `flt_toWide` | not measured |
| `sg-nullptr-load-dead` | C/Expr | Red.loadNullptr: the object may be read without a load | C/SemTestsSmallGaps `nullptr_load_dead_ub` | not measured |
| `sg-nullptr-redex` | C/Expr | NullptrRedex: a stuck `nullptr_t` read not undefined | C/SemTestsSmallGaps `nullptr_load_dead_ub` | not measured |
| `sg-nullptr-assign` | C/Expr | Red.assignNullptr: only the constant stored | C/SemTestsSmallGaps `nullptr_assign` | not measured |
| `sg-nullptr-cmp` | C/Expr | Red.cmpNullptr: `nullptr == nullptr` is 0 | C/SemTestsSmallGaps `nullptr_cmp` | not measured |
| `sg-nullptr-init` | C/Step | Step.initNullptr: stores the integer 0 | C/SemTestsSmallGaps `nullptr_init` | not measured |
| `sg-intptradd-noconv` | C/Expr | Red.intPtrAdd: the pointer stored unconverted | C/SemTestsSmallGaps `intPtrAdd_step` | not measured |
| `sg-slice-intptradd` | C/Expr | NodeInSlice: `i += p` into a `_Bool` outside the slice | C/SemTestsSmallGaps `intPtrAdd_dead_ub` | not measured |
| `sg-pragma` | C/Step | Step.pragmaS: a pragma is a `break` | C/SemTestsSmallGaps `pragma_noop` | not measured |
| `sg-init-indet` | C/Step | Step.initIndet: zeroes the object | C/SemTestsSmallGaps `init_indet` | not measured |
| `sg-range-name` | C/SmallGaps | isRangeTempVar: the frontend's `__range.N` not recognised | C/SemTestsSmallGaps `rVar_temp` | not measured |
| `sg-noreturn` | C/Step | Linked.NoreturnFn: the function's own declarations do not count | C/SemTestsSmallGaps `noreturn_ret_ub` | not measured |
| `sg-noreturn-cross` | C/Step | Linked.NoreturnFn: another unit's `_Noreturn` declaration does not count | C/SemTestsSmallGaps `noreturn_cross_unit` | not measured |
| `sg-nullptr-rep` | C/Expr | Red.loadNullptr: any value read represents `nullptr` | C/SemTestsSmallGaps `nullptr_load_bad_rep_ub` | not measured |
| `sg-nullptr-init-ub` | C/Step | Step.initNullptrUB: a missing value not undefined | C/SemTestsSmallGaps `nullptr_init_void_ub` | not measured |
| `sg-pragma-fenv` | C/SmallGaps | pragmaNoop: `STDC FENV_ACCESS` not among the directives | C/SemTestsSmallGaps `pragma_fenv_stuck` | not measured |
| `sg-noreturn-ext` | C/Step | Step.extRetNoreturnUB: an external `_Noreturn` function's return not undefined | C/SemTestsSmallGaps `noreturn_ext_ret_ub` | not measured |
| `sg-slice-tobool-nullptr` | C/Value | ConvInSlice: `nullptr_t` to `_Bool` outside the slice | C/SemTestsSmallGaps `nullptr_conv` | not measured |
| `sg-slice-null-nullptr` | C/Value | ConvInSlice: a null pointer constant to `nullptr_t` outside the slice | C/SemTestsSmallGaps `nullptr_conv` | not measured |
| `sg-nullptr-placed` | C/Expr | RedUB.nullptrAccess: only the current placement (angelic) | C/SemTestsSmallGaps `nullptr_load_placement_ub` | not measured |
| `sg-noreturn-ext-abi` | C/Step | Step.extRetNoreturnUB: a malformed return undefined, not the environment's violation | C/SemTestsSmallGaps `noreturn_ext_bad_ret` | not measured |
| `sg-pragma-word` | C/SmallGaps | pragmaWords: only a space separates words (a tab hides `FENV_ACCESS`) | C/SemTestsSmallGaps `pragma_fenv_stuck` | not measured |
| `sg-enum-names` | C/SmallGaps | enumMatch: the constants' names not compared | C/SemTestsSmallGaps `enum_match` | not measured |
| `sg-intptradd-funptr` | C/Expr | Red.intPtrAdd: a function-pointer operand with an object's provenance steps | C/SemTestsSmallGaps `intPtrAdd_funPtr_no_step` | not measured |
| `sg-nullptr-zero-vol` | C/Step | Step.initZeroVol: a volatile `nullptr_t` subobject's zero a volatile write | C/SemTestsSmallGaps `nullptr_zero_vol_none` | not measured |
| `sg-slice-intptradd-fun` | C/Expr | NodeInSlice: `i += p` with a function pointer `p` in the slice | C/SemTestsSmallGaps `intPtrAdd_funPtr_out` | not measured |
| `sg-intptradd-read` | C/Expr | Red.intPtrAdd: the read of `i` not in the conflict check | C/SemTestsSmallGaps `intPtrAdd_read_conflict_ub` | not measured |
| `sg-intptradd-call` | C/Expr | Red.intPtrAdd: the read of `i` conflicts with a write a call settled | C/SemTestsSmallGaps `intPtrAdd_after_call` | not measured |
| `sg-intptradd-part-kind` | C/Expr | Red.intPtrAdd: the result footprint's read and write of a part lvalue are plain touches, not part ones | C/SemTestsSmallGaps `intPtrAdd_part_conflict_ub` | not measured |

## Loads against pending writes, C semantics

One mutation per load rule given the check of its read against the
unsettled writes in its designator's footprint (docs/C-SEMANTICS.md,
*Unsequenced accesses*; `WriteClash`, C17 6.5p2), each killed by a
definitions-only test of `VerifiedCC/C/SemTestsLoadClash.lean`. Each was
run once and is killed in its named test. Splitting `VerifiedCCSpec/C/Step.lean`'s
`VolStep.load` premises re-anchored `m4v-read-stored` (Codex round 1
on PR #197); it was run again and is killed by `vol_read_only_stored`.
The compiler's proofs were not run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lc-load-clash` | C/Expr | Red.load: the read not checked against the designator's side effects (`a[a[0]++]` defined) | C/SemTestsLoadClash `load_clash_ub` | not measured |
| `lc-nullptr-load-clash` | C/Expr | Red.loadNullptr: the read not checked against the designator's side effects | C/SemTestsLoadClash `nullptr_load_clash_ub` | not measured |
| `lc-vol-load-clash` | C/Step | VolStep.load: the read not checked against the designator's side effects | C/SemTestsLoadClash `vol_load_clash_ub` | not measured |

## Bit-fields in the C semantics

One mutation per new rule of docs/C-SEMANTICS.md, *Bit-fields*
(`VerifiedCCSpec/C/BitField.lean`, the bit-field rules of `Red`,
`BFRedex`, `RedUB.bitField`, `bfSubobject`, `BFInit` and the bit-field
initialisation steps), each killed by a test of
`VerifiedCC/C/SemTestsBitfields.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `bf-value-sign` | C/BitField | bfValue: a signed bit-field reads as unsigned | VerifiedCC/C/SemTestsBitfields `bf_values` | not measured |
| `bf-cover-off` | C/BitField | bfCoverOff: the bytes read start at the unit, not at the byte of the field's first bit | VerifiedCC/C/SemTestsBitfields `bf_load_straddle` | not measured |
| `bf-cover-len` | C/BitField | bfCoverLen: rounded down, losing the field's last byte | VerifiedCC/C/SemTestsBitfields `bf_load_value` | not measured |
| `bf-merge-keep` | C/BitField | bfMerge: a store clears the other bits of the bytes it writes | VerifiedCC/C/SemTestsBitfields `bf_merge_keeps` | not measured |
| `bf-wrap-signed` | C/BitField | bfWrap: a signed field's value is reduced into the unsigned range | VerifiedCC/C/SemTestsBitfields `bf_assign_wraps` | not measured |
| `bf-read-indet` | C/BitField | bfVal: a field with an indeterminate byte reads as 0 | VerifiedCC/C/SemTestsBitfields `bf_indet_read` | not measured |
| `bf-fill` | C/BitField | fillIndet: an indeterminate byte's other bits become 0 whatever the fill | VerifiedCC/C/SemTestsBitfields `bf_store_indet_fill` | not measured |
| `bf-at-size` | C/Expr | BFAt: the object need hold one byte, not the whole structure | VerifiedCC/C/SemTestsBitfields `bf_too_short_ub` | not measured |
| `bf-touch-unit` | C/Expr | bfTouch: the footprint is the field's first byte, so neighbouring bit-fields conflict | VerifiedCC/C/SemTestsBitfields `bf_conflicts` | not measured |
| `bf-load-volatile` | C/Expr | Red.bfLoad: a volatile bit-field is read silently | VerifiedCC/C/SemTestsBitfields `bf_volatile_stuck` | not measured |
| `bf-load-clash` | C/Expr | Red.bfLoad: a load ignores unsettled writes in its designator's footprint | VerifiedCC/C/SemTestsBitfields `bf_load_clash` | not measured |
| `bf-incdec-dec` | C/Expr | Red.bfIncDec: -- adds one | VerifiedCC/C/SemTestsBitfields `bf_postdec` | not measured |
| `bf-fcompound-fit` | C/Expr | Red.bfFCompound: a floating result that does not fit the field is stored reduced | VerifiedCC/C/SemTestsBitfields `bf_fcompound_range_no_step` | not measured |
| `bf-fcompound-redex` | C/Expr | BFRedex.fcompound: no floating compound assignment to a bit-field is a bit-field redex | VerifiedCC/C/SemTestsBitfields `bf_fcompound_redex` | not measured |
| `bf-fcompound-back` | C/Expr | RedUB.bfFcompoundBack: a result that converts back but does not fit is not undefined | VerifiedCC/C/SemTestsBitfields `bf_fcompound_range_ub` | not measured |
| `bf-sub-member-offset` | C/Subobject | bfSubobject: a member's offset is not added | VerifiedCC/C/SemTestsBitfields `bf_init_nested` | not measured |
| `bf-fcompound-bool` | C/Expr | Red.bfFCompound: the result converts back by the node's kind, not fltBack | VerifiedCC/C/SemTestsBitfields `bf_fcompound_bool` | not measured |
| `bf-assign-writable` | C/Expr | Red.bfAssign: a read-only object may be stored to | VerifiedCC/C/SemTestsBitfields `bf_readonly_ub` | not measured |
| `bf-assign-value` | C/Expr | Red.bfAssign: the value is the one before the reduction to the field's width | VerifiedCC/C/SemTestsBitfields `bf_assign_wraps` | not measured |
| `bf-assign-clash` | C/Expr | Red.bfAssign: no `BFClash` check, so `s.a = s.a++` is defined | VerifiedCC/C/SemTestsBitfields `bf_assign_clash_ub` | not measured |
| `bf-compound-value` | C/Expr | Red.bfCompound: the value is the result before the reduction to the field's width | VerifiedCC/C/SemTestsBitfields `bf_compound_wraps` | not measured |
| `bf-incdec-post` | C/Expr | Red.bfIncDec: a postfix operator yields the new value | VerifiedCC/C/SemTestsBitfields `bf_postinc` | not measured |
| `bf-redex-ub` | C/Expr | RedUB.bitField: applies only to a redex every result is a step of, so a bit-field access of a null pointer is stuck | VerifiedCC/C/SemTestsBitfields `bf_null_ub` | not measured |
| `bf-redex-enum` | C/Expr | BFRedex.load: a bit-field of an enumerated type is a bit-field redex | VerifiedCC/C/SemTestsBitfields `bf_enum_not_redex` | not measured |
| `bf-sub-offset` | C/Subobject | bfSubobject: an element's offset is not added | VerifiedCC/C/SemTestsBitfields `bf_subobject` | not measured |
| `bf-sub-volatile` | C/Subobject | bfSubobject: a volatile bit-field member is found | VerifiedCC/C/SemTestsBitfields `bf_subobject` | not measured |
| `bf-init-store` | C/Step | Step.initStoreBF: the initialisation's other steps are dropped | VerifiedCC/C/SemTestsBitfields `bf_init_store` | not measured |
| `bf-init-zero` | C/Step | Step.initZeroBF: the zero step stores 1 | VerifiedCC/C/SemTestsBitfields `bf_init_zero` | not measured |
| `bf-init-value` | C/Step | Step.initBFV: the value stored is not the initialiser's | VerifiedCC/C/SemTestsBitfields `bf_init_store` | not measured |
| `bf-init-ub` | C/Step | Step.initBFUB: undefined only if no integer could be stored, so the missing value of a call is stuck | VerifiedCC/C/SemTestsBitfields `bf_init_indet` | not measured |
| `bf-assign-indet` | C/Expr | Red.bfAssignIndet: no indeterminate value is copied into a bit-field | VerifiedCC/C/SemTestsBitfields `bf_store_indet_copy` | not measured |
| `bf-init-indet` | C/Step | Step.initBFIndet: no indeterminate initialiser is copied into a bit-field | VerifiedCC/C/SemTestsBitfields `bf_init_indet` | not measured |
| `bf-init-bounds` | C/BitField | BFInit: the unit need not lie within the object | VerifiedCC/C/SemTestsBitfields `bf_init_bounds` | not measured |
| `bf-float-source` | C/BitField | bfFromFloat: no conversion is from a floating value | VerifiedCC/C/SemTestsBitfields `frontend_float_sources` | not measured |
| `bf-assign-float` | C/Expr | Red.bfAssign: a floating value that does not fit the field is stored reduced | VerifiedCC/C/SemTestsBitfields `bf_assign_float` | not measured |
| `bf-init-float` | C/Step | Step.initBFV: a floating initialiser that does not fit the field is stored reduced | VerifiedCC/C/SemTestsBitfields `bf_init_float` | not measured |
| `bf-sub-volatile-object` | C/Subobject | bfSubobject: a bit-field of a volatile structure is found | VerifiedCC/C/SemTestsBitfields `bf_subobject` | not measured |
| `bf-compound-read` | C/Expr | BFCompoundNoConflict: the read of the left operand is not in the conflict check | VerifiedCC/C/SemTestsBitfields `bf_compound_read_conflict_ub` | not measured |
| `bf-compound-call-read` | C/Expr | BFCompoundNoConflict: the read of the left operand conflicts with a write a call settled | VerifiedCC/C/SemTestsBitfields `bf_compound_call_ok` | not measured |
| `bf-kept-all` | C/BitField | bfKept: a store reads every byte holding the field, exposing a pointer whose byte it overwrites | VerifiedCC/C/SemTestsBitfields `bf_write_full_no_expose` | not measured |
| `bf-kept-index` | C/BitField | bfKept: each byte is judged by the next byte's mask, so a filled byte is read | VerifiedCC/C/SemTestsBitfields `bf_write_mixed_no_expose` | not measured |
| `bf-desig-ub` | C/Expr | RedUB.bitFieldAt: a null designator is not undefined | VerifiedCC/C/SemTestsBitfields `bf_null_designator_ub` | not measured |

## Variable length arrays and `alloca`

The rules of `Step.lean` and `Expr.lean` for variably modified types and
`__builtin_alloca`, and their helpers in `Vla.lean` (docs/C-SEMANTICS.md,
*Variable length arrays and `alloca`*). Each mutation's designated check
is its named test, which kills it; the compiler's proofs were not
measured ("not measured" below). The intake refusing these constructs
does not keep a proof from rejecting a mutant: a proof that cases on a
rule still uses its premises (`vla-alloca-plugret` changes the
`PlugRet` premise of `Step.alloca` that
VerifiedCC/Proof/Progress/Pres.lean passes to `plugRet_GR`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `vla-bound-block` | C/Step | Step.vlaBoundS: the size is stored in another block than the bound's | VerifiedCC/C/SemTestsVla `vla_bound_eval` | not measured |
| `vla-bound-pos` | C/Step | Step.vlaBoundV: a size of 0 is stored | VerifiedCC/C/SemTestsVla `vla_bound_zero_no_store` | not measured |
| `vla-bound-range` | C/Step | Step.vlaBoundV: a size that size_t cannot hold is stored, converted | VerifiedCC/C/SemTestsVla `vla_bound_too_large_no_store` | not measured |
| `vla-bound-ub-range` | C/Step | Step.vlaBoundUB: a size that size_t cannot hold is not undefined | VerifiedCC/C/SemTestsVla `vla_bound_too_large_ub` | not measured |
| `vla-bound-ub` | C/Step | Step.vlaBoundUB: a size of 0 is not undefined (C17 6.7.6.2p5) | VerifiedCC/C/SemTestsVla `vla_bound_zero_ub` | not measured |
| `vla-alloc-eval` | C/Step | Step.vlaAllocS: the allocation forgets the element alignment | VerifiedCC/C/SemTestsVla `vla_alloc_eval` | not measured |
| `vla-alloc-bind` | C/Step | Step.vlaAllocV: the new block is not given to the array | VerifiedCC/C/SemTestsVla `vla_alloc_block` | not measured |
| `vla-alloc-kind` | C/Step | Step.vlaAllocV: the array's block is untyped, so a VLA of const elements is writable | VerifiedCC/C/SemTestsVla `vla_alloc_const_readonly` | not measured |
| `vla-align` | C/Vla | vlaAlign: a VLA is aligned to its element only, not to 16 (psABI 3.1.2) | VerifiedCC/C/SemTestsVla `vla_alloc_block` | not measured |
| `vla-dynalloc-vla` | C/Vla | hasDynAlloc: a VLA's allocation is not a dynamic allocation (the stack-clash gate, `CUnit.dynAllocGate`, lets it through) | VerifiedCC/C/SemTestsVla `dyn_vla_nested` | not measured |
| `vla-alloc-ub` | C/Step | Step.vlaAllocUB: a VLA that no placement holds is not undefined | VerifiedCC/C/SemTestsVla `vla_alloc_unplaceable_ub` | not measured |
| `vla-alloc-ub-placeable` | C/Step | Step.vlaAllocUB: a VLA that a placement holds may also be undefined | VerifiedCC/C/SemTestsVla `vla_alloc_keeps_cont` | not measured |
| `vla-free` | C/Step | Step.vlaFreeS: the end of a VLA's block does not free it | VerifiedCC/C/SemTestsVla `vla_free_ends` | not measured |
| `vla-exit` | C/Step | Step.vlaExitS: a jump out of a VLA's scope does not leave its block | VerifiedCC/C/SemTestsVla `vla_exit_cont` | not measured |
| `vla-vmdecl` | C/Step | Step.vmDeclS: the declaration of a pointer to a VLA is not a no-op | VerifiedCC/C/SemTestsVla `vm_decl_noop` | not measured |
| `vla-vmstatic` | C/Step | Step.vmStaticS: a block-scope static of VM type is not a no-op | VerifiedCC/C/SemTestsVla `vm_decl_noop` | not measured |
| `vla-sizeof` | C/Expr | Red.vlaSizeof: sizeof of a VLA is 0 | VerifiedCC/C/SemTestsVla `vla_sizeof_value` | not measured |
| `vla-vmkids` | C/Vla | vmKids: sizeof of a VLA does not evaluate its size | VerifiedCC/C/SemTestsVla `vla_sizeof_unfolds` | not measured |
| `vla-vmkids-stride` | C/Vla | vmKids: the element size of vmPtrAdd/vmPtrDiff is an unsequenced operand, not evaluated after the two | VerifiedCC/C/SemTestsVla `vm_ptr_add_unfolds` | not measured |
| `vla-vmstride` | C/Vla | vmStride: the element size of vmPtrDiff is never started | VerifiedCC/C/SemTestsVla `vm_ptr_diff_unfolds` | not measured |
| `vla-ptradd-stride-conflict` | C/Expr | Red.vmPtrAdd: the element size's reads conflict with the operands' accesses | VerifiedCC/C/SemTestsVla `vm_ptr_add_stride_after_operand` | not measured |
| `vla-ptrdiff-stride-conflict` | C/Expr | Red.vmPtrDiff: the element size's reads conflict with the operands' accesses | VerifiedCC/C/SemTestsVla `vm_ptr_add_stride_after_operand` | not measured |
| `vla-vmkids-order` | C/Vla | vmKids: the pointer and index operands of vmPtrAdd are swapped | VerifiedCC/C/SemTestsVla `vm_ptr_add_unfolds` | not measured |
| `vla-ptradd-scale` | C/Expr | Red.vmPtrAdd: the index is not scaled by the run-time element size | VerifiedCC/C/SemTestsVla `vm_ptr_add_scaled` | not measured |
| `vla-ptradd-sub` | C/Expr | Red.vmPtrAdd: p - i adds i | VerifiedCC/C/SemTestsVla `vm_ptr_sub_scaled` | not measured |
| `vla-ptradd-conflict` | C/Expr | Red.vmPtrAdd: conflicting operands are not undefined | VerifiedCC/C/SemTestsVla `vm_ptr_add_conflict_ub` | not measured |
| `vla-ptrdiff-exact` | C/Expr | Red.vmPtrDiff: pointers not a whole number of elements apart may be subtracted | VerifiedCC/C/SemTestsVla `vm_ptr_diff_inexact_ub` | not measured |
| `vla-ptrdiff-value` | C/Expr | Red.vmPtrDiff: the difference is in bytes, not elements | VerifiedCC/C/SemTestsVla `vm_ptr_diff_value` | not measured |
| `vla-inslice` | C/Expr | NodeInSlice: a vlaSizeof, vmPtrAdd or vmPtrDiff node with no step is stuck, not undefined | VerifiedCC/C/SemTestsVla `vm_nodes_inSlice` | not measured |
| `vla-lenruntime` | C/Vla | lenRuntime: an unspecified length [*] does not make an array variably modified | VerifiedCC/C/SemTestsVla `vla_runtime_array` | not measured |
| `vla-alloca-base` | C/Step | Step.alloca: the allocation is freed at the end of the innermost block, not at return | VerifiedCC/C/SemTestsVla `alloca_allocates` | not measured |
| `vla-alloca-settle` | C/Step | Step.alloca: the operand's accesses are not settled by the call | VerifiedCC/C/SemTestsVla `alloca_allocates` | not measured |
| `vla-alloca-align` | C/Vla | allocaAlign: alloca's block is not aligned to 16 | VerifiedCC/C/SemTestsVla `alloca_allocates` | not measured |
| `vla-alloca-ub` | C/Step | Step.allocaUB: an alloca that no placement holds is not undefined | VerifiedCC/C/SemTestsVla `alloca_huge_ub` | not measured |
| `vla-alloca-ub-placeable` | C/Step | Step.allocaUB: an alloca that a placement holds may also be undefined | VerifiedCC/C/SemTestsVla `alloca_placeable_not_ub` | not measured |
| `vla-alloca-unfold` | C/Expr | Red.allocaUnfold: alloca's operand is dropped | VerifiedCC/C/SemTestsVla `alloca_unfolds` | not measured |
| `vla-isalloca-embedder` | C/Vla | IsAlloca: an embedder builtin (one named __builtin_alloca, say) is alloca | VerifiedCC/C/SemTestsVla `alloca_boundary` | not measured |
| `vla-isalloca-aligned` | C/Vla | IsAlloca: __builtin_alloca_with_align is alloca, its alignment ignored | VerifiedCC/C/SemTestsVla `alloca_boundary` | not measured |
| `vla-dyn-alloca-node` | C/Vla | allocaNode: the plain alloca node is no dynamic allocation (the gate's predicate misses it) | VerifiedCC/C/SemTestsVla `dyn_alloca_node` | not measured |
| `vla-extent-rows` | C/Expr | arrayExtent: a fixed-length array of VLA rows asks nothing, so a one-past designator decays | VerifiedCC/C/SemTestsVla `vla_rows_extent` | not measured |
| `vla-bytes-min` | C/Vla | vlaBytes: a request of no bytes is a block of no bytes | VerifiedCC/C/SemTestsVla `alloca_zero_unique` | not measured |
| `vla-extent-align` | C/Expr | arrayExtent: a fixed-length array of VLA rows asks no alignment | VerifiedCC/C/SemTestsVla `vla_rows_extent` | not measured |
| `vla-extent-valign` | C/Expr | arrayExtent: an array of variable or unknown length asks only its element's own alignment | VerifiedCC/C/SemTestsVla `vla_ld_rows_extent` | not measured |
| `vla-rowsize` | C/Expr | rowSize: an array of fixed rows has no static size, so it asks one byte | VerifiedCC/C/SemTestsVla `fixed_rows_extent` | not measured |
| `vla-extent-fixalign` | C/Expr | arrayExtent: an array of statically sized rows asks only the row's own alignment | VerifiedCC/C/SemTestsVla `fixed_rows_extent` | not measured |
| `vla-runtimearray` | C/Value | runtimeArray: only the outermost length counts | VerifiedCC/C/SemTestsVla `vla_decay_incomplete_rows` | not measured |
| `vla-rowalign-outer` | C/Value | rowAlign: the immediate element's scalarAlign, 1 without one (no recursion, no frontend layout) | VerifiedCC/C/SemTestsVla `vm_ptr_align` | not measured |
| `vla-alloc-sizeok` | C/Step | Step.vlaAllocV: a wrapped or too large size is allocated | VerifiedCC/C/SemTestsVla `vla_alloc_wrapped_no_alloc` | not measured |
| `vla-alloc-ub-size` | C/Step | Step.vlaAllocUB: a wrapped size is not undefined | VerifiedCC/C/SemTestsVla `vla_alloc_wrapped_ub` | not measured |
| `vla-sizeok-exact` | C/Step | VlaSizeOk: the computed size need not be the exact size | VerifiedCC/C/SemTestsVla `vla_size_exact` | not measured |
| `vla-sizeok-max` | C/Step | VlaSizeOk: a size above PTRDIFF_MAX is accepted | VerifiedCC/C/SemTestsVla `vla_alloc_too_large_ub` | not measured |
| `vla-exact-bound` | C/Expr | vlaExact: a variable length does not multiply the size | VerifiedCC/C/SemTestsVla `vla_size_exact` | not measured |
| `vla-exact-fixed` | C/Expr | vlaExact: a constant length does not multiply the size | VerifiedCC/C/SemTestsVla `vla_alloc_wrapped_ub` | not measured |
| `vla-boundval` | C/Expr | boundVal: only the low four bytes of the bound are read | VerifiedCC/C/SemTestsVla `vla_alloc_wrapped_ub` | not measured |
| `vla-decay-min` | C/Expr | decayExtent: an exact size of 0 asks no byte, so a one-past designator decays | VerifiedCC/C/SemTestsVla `vla_decay_zero_size_one_byte` | not measured |
| `vla-decay-exact` | C/Expr | decayExtent: a VLA designator asks only one row, not its exact size | VerifiedCC/C/SemTestsVla `vla_decay_short_no_step` | not measured |
| `vla-rowalign-quals` | C/Value | rowAlign: an aligned typedef of a nested element type is not asked | VerifiedCC/C/SemTestsVla `vm_ptr_align_typedef` | not measured |
| `vla-extent-quals` | C/Expr | arrayExtent: an aligned typedef of the element type is not asked | VerifiedCC/C/SemTestsVla `vm_ptr_align_typedef` | not measured |
| `vla-ptralign-quals` | C/Value | ptrAlign: an aligned typedef of the pointee type itself is not asked (also of a VLA type) | VerifiedCC/C/SemTestsVla `vm_ptr_align_typedef` | not measured |
| `vla-ret-stmtexpr-refused` | Frontend/Slice | Slice: a `return` with a statement expression in a VLA's scope is not refused for itself | tests/lean/IntakeTests `vla_ret_stmt_expr_rejected` | not measured |
| `vla-anynode-complit` | Frontend/Slice | Slice.Expr.anyNode: a compound literal's initialiser is not searched | tests/lean/IntakeTests `vla_ret_stmt_expr_rejected` | not measured |
| `vla-ptrdiff-fixed-refused` | Frontend/Slice | Slice: a fixed-stride pointer subtraction with a variably modified pointee is not refused as `slice.vla` | tests/lean/IntakeTests `vm_ptr_diff_fixed_rejected` | not measured |
| `vla-vmtype-pointer` | Frontend/Slice | Slice.vmType: a pointer to a variably modified type is not variably modified | tests/lean/IntakeTests `vm_ptr_diff_fixed_rejected` | not measured |
| `vla-lift-vm-ptr-add` | C/EvalOrder | liftThrough: a pending store is not lifted out of pointer addition on a pointer to a VLA | VerifiedCC/C/SemTestsVla `vm_ptr_add_lifts_pend` | not measured |
| `vla-lift-vm-ptr-diff` | C/EvalOrder | liftThrough: a pending store is not lifted out of pointer subtraction on pointers to a VLA | VerifiedCC/C/SemTestsVla `vm_ptr_add_lifts_pend` | not measured |
| `vla-early-sizeof-src` | C/EvalOrder | nodeEarlyOk: an unevaluated vlaSizeof fails the early-read check | VerifiedCC/C/SemTestsVla `compound_early_past_vla` | not measured |
| `vla-early-vm-ptr-src` | C/EvalOrder | nodeEarlyOk: unevaluated VLA pointer arithmetic fails the early-read check | VerifiedCC/C/SemTestsVla `compound_early_past_vla` | not measured |
| `vla-early-vm-op` | C/Expr | RExpr.earlyOk: an unfolded vlaSizeof fails the early-read check | VerifiedCC/C/SemTestsVla `compound_early_past_vla` | not measured |
| `vla-early-stride` | C/Expr | RExpr.earlyOk: the element size of VLA pointer arithmetic is not checked before it is started | VerifiedCC/C/SemTestsVla `compound_early_past_vla` | not measured |
| `vla-early-stride-held` | C/Expr | RExpr.earlyOk: a VLA compound assignment's element-size source is not checked while a read is held | VerifiedCC/C/SemTestsVla `vm_compound_held_early_stride` | not measured |
| `vla-decay-packed-refused` | C/Expr | decayExtent: a member asks the alignment its structure's layout gives it (packed layouts modelled, not refused) | VerifiedCC/C/SemTestsVla `packed_member_decay_natural` | not measured |
| `vla-decay-quals` | C/Expr | decayExtent: an aligned typedef of the designator's type is not asked | VerifiedCC/C/SemTestsVla `vm_ptr_align_typedef` | not measured |
| `vla-alloca-plugret` | C/Step | Step.alloca: the sequenced operands before the call are not settled by it | VerifiedCC/C/SemTestsVla `alloca_settles_comma` | not measured |
| `vla-decay-fallback-align` | C/Expr | decayExtent: an aligned typedef of a fixed array designator's type is not asked | VerifiedCC/C/SemTestsVla `vm_ptr_align_typedef` | not measured |
| `vla-ptrdiff-samesize` | C/Expr | SameShape: the evaluated lengths of a dimension need not agree | VerifiedCC/C/SemTestsVla `vm_ptr_diff_bounds_mismatch_ub` | not measured |
| `vla-shape-depth` | C/Expr | SameShape: only the outermost lengths are compared | VerifiedCC/C/SemTestsVla `vla_shape_inner_mismatch` | not measured |
| `vla-addbase-stmtexpr` | C/Step | Cont.addBase: an alloca inside a statement expression ends with it | VerifiedCC/C/SemTestsVla `alloca_in_stmt_expr_base` | not measured |
| `vla-vaarg-reg-shape` | C/Expr | Red.vaArgReg: the slot's recorded type need not agree with the va_arg type's saved lengths | VerifiedCC/C/SemTestsVarargs `va_arg_reads_slot_shape` | not measured |
| `vla-vaarg-ovf-shape` | C/Expr | Red.vaArgOvf: the slot's recorded type need not agree with the va_arg type's saved lengths | VerifiedCC/C/SemTestsVarargs `va_arg_reads_slot_shape` | not measured |
| `vla-unseqkids` | C/Step | unseqKids: the stride of vmPtrAdd/vmPtrDiff counts as an unsequenced operand in ExprConflict | VerifiedCC/C/SemTestsVla `vm_ptr_add_stride_no_conflict` | not measured |
| `vla-snaplens` | C/Expr | snapLens: a variadic argument's variable length is recorded unevaluated | VerifiedCC/C/SemTestsVla `vla_snap_lens` | not measured |
| `vla-snaplens-call` | C/Step | CallStep.internalVa: a variadic argument's type is recorded with its lengths as written | VerifiedCC/C/SemTestsVla `internalVa_records_snapped` | not measured |
| `vla-snaplens-ret` | C/Expr | snapLens: lengths behind a function return type are recorded unevaluated | VerifiedCC/C/SemTestsVla `vla_snap_lens` | not measured |
| `vla-vashape` | C/Expr | VaShape: a va_arg type's saved length is not compared with the argument's | VerifiedCC/C/SemTestsVla `va_shape_vla` | not measured |
| `vla-shape-pointer` | C/Expr | SameShape: lengths behind pointers are not compared | VerifiedCC/C/SemTestsVla `vla_shape_pointer_mismatch` | not measured |
| `vla-shape-atomic` | C/Expr | SameShape: lengths behind atomic types are not compared | VerifiedCC/C/SemTestsVla `vla_shape_atomic_function_mismatch` | not measured |
| `vla-shape-function` | C/Expr | SameShape: lengths behind function return types are not compared | VerifiedCC/C/SemTestsVla `vla_shape_atomic_function_mismatch` | not measured |
| `vla-lenval-bound` | C/Expr | lenVal: a variable length is never known | VerifiedCC/C/SemTestsVla `vm_ptr_diff_bounds_mismatch_ub` | not measured |
| `vla-decay-flex` | C/Expr | decayExtent: an array type with no run-time length asks arrayExtent's size, the fallback an ordinary designator had before #783, so an incomplete array's one-past designator (where an empty flexible array member's as-if element may be) does not decay | C/SemTestsR3 `one_past_incomplete_decay_ok` | not measured |
| `vla-decay-rows` | C/Expr | decayExtent: an array of unknown length of VLA rows asks one byte, not one row | VerifiedCC/C/SemTestsVla `vla_decay_incomplete_rows` | not measured |
| `vla-extent-zero-rows` | C/Expr | arrayExtent: an array of unknown length of rows of size 0 asks no byte, so where a decay of a type with a run-time length falls back on it (`int[n][0]` with no saved bound) a one-past designator decays | VerifiedCC/C/SemTestsVla `incomplete_zero_rows_extent` | not measured |
| `vla-ptrdiff-stride` | C/Expr | Red.vmPtrDiff: a stride of 0 is not undefined | VerifiedCC/C/SemTestsVla `vm_ptr_diff_zero_stride_ub` | not measured |
| `vla-rowsize-enum` | C/Expr | rowSize: without the unit's enumeration table (in objSize and in the frontend's layout) | VerifiedCC/C/SemTestsVla `vla_enum_rows_extent` | not measured |
| `vla-rowsize-layout` | C/Expr | rowSize: an element the slice has no values of has no size, so its rows ask one byte | VerifiedCC/C/SemTestsVla `vla_ld_rows_extent` | not measured |
| `vla-rowalign-layout` | C/Value | rowAlign: an element the slice has no values of asks no alignment | VerifiedCC/C/SemTestsVla `vla_ld_rows_extent` | not measured |
| `vla-sizeknown` | C/Step | Step.vlaAllocUB: an allocation whose exact size nothing computes is undefined, not stuck | VerifiedCC/C/SemTestsVla `vla_alloc_unknown_stuck` | not measured |
| `vla-exact-layout` | C/Expr | vlaExact: the innermost element is sized by the slice's scalars only, not the frontend's layout | VerifiedCC/C/SemTestsVla `vla_alloc_long_double_wrapped_ub` | not measured |
| `vla-const-depth` | C/Expr | snapLens: an array's scalar element type loses its qualifiers (PR 3c: `vlaConst` is gone, the block's declared type says it) | VerifiedCC/C/SemTestsVla `vla_alloc_const_2d` | not measured |
| `vla-alloca-rmw` | C/Step | Step.alloca: alloca starts while a read-modify-write has made its read and not its store | VerifiedCC/C/SemTestsVla `alloca_waits_rmw` | not measured |
| `vla-allocaub-rmw` | C/Step | Step.allocaUB: an unplaceable alloca is undefined while a read-modify-write has made its read and not its store | VerifiedCC/C/SemTestsVla `alloca_ub_after_rmw` | not measured |
| `vla-callready-alloca` | C/Expr | CallReadyIn: a ready alloca is no call ready, so a held read is not given up for it | VerifiedCC/C/SemTestsVla `alloca_ready` | not measured |
| `vla-earlyok-alloca-src` | C/EvalOrder | nodeEarlyOk: an alloca not yet reached forbids an early read, as a builtin does | VerifiedCC/C/SemTestsVla `alloca_arm_early_read` | not measured |
| `vla-earlyok-alloca-op` | C/Expr | RExpr.earlyOk: an unfolded alloca forbids an early read, as a builtin does | VerifiedCC/C/SemTestsVla `alloca_arm_early_read` | not measured |
| `vla-alloca-bycall` | C/Step | Step.alloca: the return settles the operand as a sequence point, not as a call's | VerifiedCC/C/SemTestsVla `alloca_allocates` | not measured |
| `vla-addbase` | C/Step | Cont.addBase: the block is not added to the function's outermost block | VerifiedCC/C/SemTestsVla `alloca_survives_break` | not measured |
| `vla-boundexpr-settle` | C/Expr | Red.vlaBoundL: the size's accesses are dropped once the bound is stored | VerifiedCC/C/SemTestsVla `vla_bound_expr_stores` | not measured |
| `vla-boundexpr-val-fp` | C/Expr | Red.vlaBoundR: the node's value drops the size's accesses | VerifiedCC/C/SemTestsVla `vla_bound_expr_value` | not measured |
| `vla-compound-stride` | C/Expr | Red.vmCompoundStride: the index is started as the element size | VerifiedCC/C/SemTestsVolRMW `vm_rmw_stride` | not measured |
| `vla-incdec-stride` | C/Expr | Red.vmIncDecStride: the lvalue is started as the element size | VerifiedCC/C/SemTestsVolRMW `vm_rmw_stride` | not measured |
| `vla-vm-ptr-compound-value` | C/Expr | Red.vmPtrCompound: the value of p += n is the pointer read, not the one stored | VerifiedCC/C/SemTestsVolRMW `vm_ptr_add` | not measured |
| `vla-vm-ptr-incdec-post` | C/Expr | Red.vmPtrIncDec: prefix and postfix values swapped | VerifiedCC/C/SemTestsVolRMW `vm_ptr_inc` | not measured |
| `vla-vol-vm-ptr-compound-order` | C/VolRMW | VolRMW.vmPtrCompound: the write's event before the read's | VerifiedCC/C/SemTestsVolRMW `vol_vm_ptr_add_events` | not measured |
| `vla-vol-vm-ptr-incdec-post` | C/VolRMW | VolRMW.vmPtrIncDec: a postfix operator's value is the new pointer | VerifiedCC/C/SemTestsVolRMW `vol_vm_ptr_postinc_events` | not measured |
| `s1-range-hoisted` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `vla-vm-ptr-compound-nc` | C/Expr | Red.vmPtrCompound: the read of the pointer need not be unsequenced-conflict-free with the index | VerifiedCC/C/SemTestsVolRMW `vm_ptr_add_conflict` | not measured |
| `vla-accessed-vm-compound` | C/Expr | accessed: a completed += on a pointer to a VLA accesses nothing | VerifiedCC/C/SemTestsVolCases `vm_ptr_compound_vol_obj_ub` | not measured |
| `vla-accessed-vm-held` | C/Expr | accessed: a completed += on a pointer to a VLA with its read held accesses nothing | VerifiedCC/C/SemTestsVolCases `vm_ptr_compound_held_vol_obj_ub` | not measured |
| `vla-accessed-vm-incdec` | C/Expr | accessed: a completed ++ of a pointer to a VLA accesses nothing | VerifiedCC/C/SemTestsVolCases `vm_ptr_incdec_vol_obj_ub` | not measured |
| `vla-compoundlhs-vm` | C/EvalOrder | compoundLhs: += on a pointer to a VLA has no early read | VerifiedCC/C/SemTestsVolRMW `vm_rmw_early_read` | not measured |
| `vla-compound-stride-held` | C/Expr | Red.vmCompoundStrideHeld: the index is started as the element size | VerifiedCC/C/SemTestsVolRMW `vm_rmw_held_stride` | not measured |
| `vla-compound-held-mem` | C/Expr | Red.vmCompoundHeld: the update reads the memory as it is now, not the held bytes | VerifiedCC/C/SemTestsVolRMW `vm_ptr_sub_held` | not measured |
| `vla-compound-drop-keeps` | C/Expr | Red.vmCompoundDrop: the held read is kept when the element size has a call ready | VerifiedCC/C/SemTestsVolRMW `vm_rmw_held_drop` | not measured |
| `vla-compound-drop-native` | C/Expr | Red.vmCompoundDrop: only an ordinary call ready in the element size gives the held read up, not a ready alloca | VerifiedCC/C/SemTestsVolRMW `vm_rmw_held_drop_alloca` | not measured |
| `vla-heldread-stride` | C/Expr | heldRead: a held read with the element size started is not a read-modify-write in progress | VerifiedCC/C/SemTestsVolRMW `vm_rmw_held_open` | not measured |
| `vla-typed-bound-obj-align` | Frontend/Typed | boundObjOk: the alignment conjunct dropped, so a `size_t` bound object at a noncanonical alignment is typed | tests/lean/IntakeTests `vla_bound_obj_misaligned_refused` | KILLED (2026-12-24) |
| `vla-typed-bound-expr-obj` | Frontend/Typed | Typed: `vlaBoundExpr` checks its object's type only (`varTy`), not `boundObjOk` | tests/lean/IntakeTests `vla_bound_expr_obj_misaligned_refused` | KILLED (2026-12-24) |
| `atom-volstep-exchange-event` | C/Step | AtomicVolStep.exchange: the event's read and written values swapped | VerifiedCC/C/SemTestsAtomics `tas_void_steps` | not measured |
| `atom-volredex-exchange` | C/Atomic | AtomicVolRedex: a volatile exchange is not a volatile atomic redex (a silent step) | VerifiedCC/C/SemTestsAtomics `tas_vol_redex` | not measured |
| `atom-exchange-nv` | C/Atomic | AtomicStep.exchange: a volatile object has no exchange | VerifiedCC/C/SemTestsAtomics `tas_void_steps` | not measured |
| `atom-nodein-exchange-nv` | C/Atomic | AtomicNodeIn: a volatile exchange is not an atomic redex; a valid one still steps (`Step.atomicVol`, `tas_void_steps`), and one with no volatile step (through a null object pointer, say) loses `Step.atomicVolUB` and is stuck, not undefined | VerifiedCC/C/SemTestsAtomics `tas_vol_redex` | not measured |
| `s1-user-initv` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |

## Pointer subtraction in the intake (#706)

The intake's checks of `p - q` in `Slice.lean` and `Typed.lean`
(docs/C-SEMANTICS.md, *Subtraction in the intake*). Each mutation is
registered with its designated test, which by inspection falsifies one
of its assertions; the mutations have not been run ("not run" below),
and the compiler's proofs were not measured.

| Mutation | File | Change | Designated test | Status |
|---|---|---|---|---|
| `ptrdiff-void-refused` | Frontend/Slice | Slice: a pointer subtraction of `void *` operands is not refused | tests/lean/IntakeTests `ptr_diff_intake` | not run |
| `ptrdiff-scale-bound` | Frontend/Slice | Slice.ptrDiffScaleOk: an element size of exactly 2^63 is admitted | tests/lean/IntakeTests `ptr_diff_intake` | not run |
| `typed-ptrdiff-result` | Frontend/Typed | Typed: a pointer subtraction of any slice integer result type is typed, not only `ptrdiff_t` | tests/lean/IntakeTests `ptr_diff_typed` | not run |
| `typed-ptrdiff-positive` | Frontend/Typed | Typed: a pointer subtraction of element size 0 is typed | tests/lean/IntakeTests `ptr_diff_typed` | not run |

## Milestone 6, PR 2 (PIEs)

The rules that let the check read a position-independent executable
(`docs/design/CODE-MODELS.md`, sections 3 to 5): the reader's PIE rules,
the bias relocations and the loader's view at bias 0 in `Target/Elf`,
and the check's four PIE rules (`absCode`, `relative`, `biasAlign`,
`beyondLoads`) and the RELRO rule for objects of size 0 in
`Target/ImageCheck`. `m6-rel-width` is also rejected by the proof of
the transfer (`Target/PieTransfer/Data`), which needs every address word
to be 8 bytes wide. tests/link-image.sh links PIEs with GCC's toolchain
and checks their corruptions too. `m6-relro-unknown` and `m6-dyn-pfw`
came with #169's first review, and `m6-tag-zero` and `m6-self-lookup`
with its second, `m6-pie-span` with its third, and `m6-lookup-bloom`,
`m6-lookup-gnu-hash`, `m6-lookup-sysv`, `m6-self-value`, `m6-pie-align`
and `m6-bias-align-decl` with its fourth, which also moved
`m6-self-lookup` to the lookup walk, and `m6-versym-gap`,
`m6-vernaux-hash`, `m6-verdef-hash` and `m6-gnu-shift` with its fifth,
which also moved `r7-dyn-versym-ndx` to the defined-index rule, and
`m6-verdef-base`, `m6-load-order` and `m6-lookup-sysv-bucket` with its
sixth, and `m6-versym-array` with its seventh, which also moved
`m6-bias-nobits` to the array-taking test, and `m6-lookup-candidate`
with its ninth, which also moved `m6-versym-gap`'s replacement to the
highest index, and `m6-lookup-abs` with its tenth, which also moved
`m6-verdef-hash` into the non-base branch, and `m6-nobits-empty` and
`m6-sweep-fit` with its eleventh, and `m6-walk-cache` with its twelfth,
which also moved `m6-lookup-sysv-bucket`, `m6-lookup-candidate`,
`m6-lookup-bloom`, `m6-lookup-gnu-hash`, `m6-lookup-sysv` and
`m6-self-lookup` to the walk split at its bucket (`lookupStart`,
`lookupWalk`) and retired `m6-self-value`: the walk passes over an entry
of `st_value` 0 (`lookupCandidate`), so `selfObjectIn`'s own test of it
was redundant and is gone, and `m6-chains-sysv` and `m6-chains-gnu`
with its thirteenth, and `m6-zero-hash-self` with its fourteenth, which
allowed a zero version hash (a name's true hash, which GNU ld emits) and
moved `m6-vernaux-hash` and `m6-verdef-hash` to `zeroHashVersions`,
where such a version makes an object no bias relocation's target. Its
seventeenth review moved `m6-bias-nobits` and `m6-nobits-empty` to the
`@nobits` ranges built once, and its eighteenth added
`m6-relro-dso-name` and moved `m6-relro-objects` to the exemption of
`__dso_handle` alone, and its nineteenth added `m6-dso-size` (the model
gives `__dso_handle` its 8 bytes) and `m6-bloom-wrap`, and its
twenty-first `m6-bss-page`, and its twenty-second `m6-relro-dso-pie`
(the exemption is a PIE's alone), and its twenty-fourth
`m6-relro-dso-used`. The
first review also moved the anchors of `img-dyn-reloc`, `img-dyn-relro`
and `elf-relacount` to the PIE code, and retired `elf-dynreloc-type`.
All 57, and those four, were run once locally: 61 KILLED.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m6-df1-pie` | Target/Elf | dynamicErrors: an ET_DYN with a program interpreter but without DF_1_PIE is read as a PIE | Target/ElfTests `pie_reader` | |
| `m6-relative-nonpie` | Target/Elf | dynRelocErrors: R_X86_64_RELATIVE is allowed in a non-PIE | Target/ElfTests `pie_reader` | |
| `m6-relative-sym` | Target/Elf | dynRelocErrors: R_X86_64_RELATIVE may name a symbol | Target/ElfTests `pie_reader` | |
| `m6-relacount` | Target/Elf | relaCountOk: DT_RELACOUNT may count entries that are not R_X86_64_RELATIVE | Target/ElfTests `pie_relacount` | |
| `m6-relacount-once` | Target/Elf | readTags: DT_RELACOUNT may occur more than once | Target/ElfTests `pie_loader` | |
| `m6-static-pie` | Target/Elf | toRawImage: a static PIE (DF_1_PIE, no program interpreter) passes its own early refusal (the test's file is then refused by pieLayoutErrors: the test asserts the early diagnostic's precedence) | Target/ElfTests `pie_static` | |
| `m6-vaddr0` | Target/Elf | pieLayoutErrors: a PIE's first loadable segment may be at a nonzero p_vaddr (a negative bias) | Target/ElfTests `pie_static` | |
| `m6-pie-span` | Target/Elf | pieLayoutErrors: a PIE's loadable segment may end past pieSpan (beyond what the kernel's PIE base leaves room for) | Target/ElfTests `pie_span` | |
| `m6-pie-align` | Target/Elf | pieLayoutErrors: a PIE may ask a loadAlign above pieAlignMax (which may round the kernel's base to 0) | Target/ElfTests `pie_span` | |
| `m6-phdr-first` | Target/Elf | dynamicErrors: a PIE's PT_PHDR may be missing or follow another program header | Target/ElfTests `pie_loader` | |
| `m6-dyn-writable` | Target/Elf | dynamicErrors: a PIE's dynamic section may be read-only (without DT_DEBUG) | Target/ElfTests `pie_loader` | |
| `m6-dyn-pfw` | Target/Elf | dynamicErrors: a PIE's PT_DYNAMIC may lack PF_W (glibc then rebases on each read) | Target/ElfTests `pie_loader` | |
| `m6-verdef-base` | Target/Elf | lookupTableErrors: a DT_VERDEF entry flagged VER_FLG_BASE defines its index (glibc skips it) | Target/ElfTests `dyn_versym_needed` | |
| `m6-load-order` | Target/Elf | staticErrors: the PT_LOAD headers may be out of p_vaddr order (Linux zero-fills tails in header order) | Target/ElfTests `elf_load_order` | |
| `m6-lookup-sysv-bucket` | Target/Elf | lookupStart: the DT_HASH walk starts at bucket 0 whatever the hash | Target/ElfTests `pie_bias_relocs` | |
| `m6-versym-array` | Target/Elf | lookupTableErrors: DT_VERSYM is allowed when no entry names an index above 0 (glibc then has no version array) | Target/ElfTests `dyn_versym_needed` | |
| `m6-lookup-candidate` | Target/Elf | lookupWalk: an entry of the name that glibc skips (st_value 0, or a type it does not look up) ends the walk | Target/ElfTests `pie_bias_relocs` | |
| `m6-lookup-abs` | Target/Elf | lookupFinds: an absolute entry of value 0 (a match for glibc) is passed over | Target/ElfTests `pie_bias_relocs` | |
| `m6-nobits-empty` | Target/Elf | dynRelocErrors: an empty @nobits section within a bias relocation's field refuses it | Target/ElfTests `pie_reader` | |
| `m6-sweep-fit` | Target/Elf | relocsBySection: a bias relocation straddling its section's end is given to the section | Target/ElfTests `relocs_by_section` | |
| `m6-walk-cache` | Target/Elf | selfObjects: every name is looked up in the walk of bucket 0, whatever its bucket | Target/ElfTests `pie_bias_relocs` | |
| `m6-chains-sysv` | Target/Elf | lookupTableErrors: a PIE's DT_HASH buckets may share chain entries | Target/ElfTests `lookup_chains_disjoint` | |
| `m6-chains-gnu` | Target/Elf | lookupTableErrors: a PIE's DT_GNU_HASH buckets may share chain entries | Target/ElfTests `lookup_chains_disjoint` | |
| `m6-zero-hash-self` | Target/Elf | selfObjectIn: an R_X86_64_64 naming an object whose version has a zero hash (looked up unversioned) is a bias relocation | Target/ElfTests `pie_bias_relocs` | |
| `m6-tag-zero` | Target/Elf | dynamicErrors: a PIE's table-pointer dynamic tag may be 0 (glibc reads a 0 DT_RELA as absent) | Target/ElfTests `pie_loader` | |
| `m6-versym-gap` | Target/Elf | lookupTableErrors: a DT_VERSYM index below the largest defined one may name no version (glibc then looks its symbol up unversioned) | Target/ElfTests `dyn_lookup_walk` | |
| `m6-vernaux-hash` | Target/Elf | zeroHashVersions: a DT_VERNEED auxiliary entry's zero version hash is not read as unversioned | Target/ElfTests `pie_bias_relocs` | |
| `m6-verdef-hash` | Target/Elf | zeroHashVersions: a DT_VERDEF entry's zero version hash is not read as unversioned | Target/ElfTests `dyn_versym_needed` | |
| `m6-bss-page` | Target/Elf | parseSegment: a segment with no file contents at an unaligned address may have its file page beyond the file | Target/ElfTests `seg_bss_unaligned` | |
| `m6-bloom-wrap` | Target/Elf | lookupTableErrors: DT_GNU_HASH may have 2^31 Bloom words (glibc's 2 * nwords wraps in 32 bits) | Target/ElfTests `dyn_gnu_bloom_wrap` | |
| `m6-gnu-shift` | Target/Elf | lookupTableErrors: DT_GNU_HASH's Bloom shift may be 32 to 63 (glibc shifts a 32-bit hash) | Target/ElfTests `dyn_lookup_walk` | |
| `m6-self-lookup` | Target/Elf | selfObjectIn: a symbolic R_X86_64_64 binds to the executable's object whether or not glibc's lookup finds it | Target/ElfTests `pie_bias_relocs` | |
| `m6-lookup-bloom` | Target/Elf | lookupStart: the DT_GNU_HASH walk ignores the Bloom filter | Target/ElfTests `pie_bias_relocs` | |
| `m6-lookup-gnu-hash` | Target/Elf | lookupWalk: the DT_GNU_HASH walk matches a chain entry by name whatever its hash | Target/ElfTests `pie_bias_relocs` | |
| `m6-lookup-sysv` | Target/Elf | lookupWalk: the DT_HASH walk follows bucket 0's chain, which reaches a symbol its own bucket's does not | Target/ElfTests `pie_bias_relocs` | |
| `m6-bias-nobits` | Target/Elf | dynRelocErrors: a bias relocation's field may be in a @nobits section | Target/ElfTests `pie_reader` | |
| `m6-self-global` | Target/Elf | selfObjectIn: an R_X86_64_64 naming a weak object is a bias relocation (LD_DYNAMIC_WEAK) | Target/ElfTests `pie_bias_relocs` | |
| `m6-self-abs` | Target/Elf | selfObjectIn: an R_X86_64_64 naming an absolute (SHN_ABS) object is a bias relocation | Target/ElfTests `pie_bias_relocs` | |
| `m6-bias-pie-only` | Target/Elf | biasRelocs: a non-PIE's relocations are bias relocations | Target/ElfTests `pie_bias_relocs` | |
| `m6-symbolic-targets` | Target/Elf | symbolicTargets: an R_X86_64_64 that is not a bias relocation is left out | Target/ElfTests `pie_bias_relocs` | |
| `m6-with-bias` | Target/Elf | RawSection.withBias: the view at bias 0 keeps the file's bytes in a bias relocation's field | Target/ElfTests `raw_with_bias` | |
| `m6-abscode-instr` | Target/ImageCheck | absCodeProblems: an instruction of ours may have an absolute relocation | Target/ElfTests `pie_abs_code` | |
| `m6-abscode-word` | Target/ImageCheck | absCodeProblems: an address word may be in our .text | Target/ElfTests `pie_abs_code` | |
| `m6-rel-value` | Target/ImageCheck | relativeProblems: a bias relocation of our address word may have another value | Target/ElfTests `pie_relative` | |
| `m6-rel-width` | Target/ImageCheck | relativeProblems: an address word of ours may be narrower than 8 bytes | Target/ElfTests `pie_relative` | Target/PieTransfer/Data (the transfer) |
| `m6-rel-overlap` | Target/ImageCheck | relativeProblems: only the bias relocations at our address word count, not those meeting it | Target/ElfTests `pie_relative` | |
| `m6-rel-elsewhere` | Target/ImageCheck | relativeProblems: a bias relocation may meet our pieces off our address words | Target/ElfTests `pie_relative` | |
| `m6-bias-align` | Target/ImageCheck | biasAlignProblems: a piece of ours may need an alignment that does not divide biasAlign (one above loadAlign in a PIE, above the page in a shared object) | Target/ImageTests `shared_bias_align` | Target/ElfTests `pie_bias_align` (not measured) |
| `m6-bias-align-iface` | Target/ImageCheck | biasAlignProblems: a declared foreign object may need an alignment that does not divide biasAlign | Target/ImageTests `shared_bias_align` | Target/ElfTests `pie_bias_align` (not measured) |
| `m6-bias-align-decl` | Target/ImageCheck | biasAlignProblems: an array of unknown size declared elsewhere may need an alignment that does not divide biasAlign | Target/ImageTests `shared_bias_align` | Target/ElfTests `pie_bias_align` (not measured) |
| `m6-beyond-loads` | Target/ImageCheck | beyondLoadsProblems: a piece may end past every loadable segment | Target/ElfTests `pie_beyond_loads` | |
| `m6-relro-objects` | Target/ImageCheck | retired (issue #244, foreign RELRO): every object our units do not mention may lie under PT_GNU_RELRO; `relro-foreign-unmentioned` mutates the rule | — | — |
| `m6-relro-unknown` | Target/ImageCheck | dynamicProblems: the below-end rule for an object of size 0 that our units mention removed (only one starting strictly inside the range is still refused; one at its start passes) | Target/ElfTests `relro_unknown_extent` | |
| `m6-dso-size` | Target/Elf | dsoHandleSize: __dso_handle keeps its st_size 0 (outside the footprint) | Target/ElfTests `dso_handle_size` | |
| `m6-relro-dso-name` | Target/ImageCheck | retired (issue #244, foreign RELRO): the `__dso_handle` exemption is subsumed | — | — |
| `m6-relro-dso-used` | Target/ImageCheck | retired (issue #244, foreign RELRO): `relro-foreign-mentioned` mutates the mention rule for every object | — | — |
| `m6-relro-dso-pie` | Target/ImageCheck | retired (issue #244, foreign RELRO): a non-PIE's unmentioned `__dso_handle` is exempt too | — | — |

## Milestone 6, PIC PR 4a (shared objects)

The rules that let the check read a shared object
(`docs/design/CODE-MODELS.md`, section 10): the reader's shared-object
rules (no interpreter and no requirement of a `PT_PHDR` first, `DF_1_PIE` telling a static
PIE, `DT_SONAME`, `p_align`, the local definitions) in `Target/Elf`, and
the exports, the entry point, the startup symbol (`--loader-only` too),
the bias alignment of the page, the piece ranges the exports are bisected
in, and the gate that leaves a shared object's dynamic symbols to the
export rules in `Target/ImageCheck`. The coverage is selective: one
mutation per refusal rule and per gate that selects the shared-object
rules. tests/link-image.sh links shared objects with GCC's toolchain and
checks their corruptions too; that `toRawImage` does not validate a shared object's
entry point and the driver's `--start` default (`CheckImage.startFor`)
are covered there only. The sharing of the hash walks among exports
(`sharedExportProblems`'s `walks`) changes no result, so no test can
tell it from a walk per export; it is not tested.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `so-interp` | Target/Elf | dynamicErrors: a file without a program interpreter needs none, whatever its type | Target/ElfTests `shared_reader` | |
| `so-df1-pie` | Target/Elf | dynamicErrors: a shared object needs DF_1_PIE, as a PIE does | Target/ElfTests `shared_reader` | |
| `so-interp-count` | Target/Elf | dynamicErrors: a second PT_INTERP passes | Target/ElfTests `shared_phdr_counts` | |
| `so-dyn-count` | Target/Elf | dynamicErrors: a second PT_DYNAMIC passes | Target/ElfTests `shared_phdr_counts` | |
| `so-soname-utf8` | Target/Elf | dynamicErrors: DT_SONAME's string need not be UTF-8 | Target/ElfTests `shared_soname` | |
| `so-soname-exec` | Target/Elf | dynamicErrors: DT_SONAME is accepted in an executable too | Target/ElfTests `shared_reader` | |
| `so-soname-once` | Target/Elf | dynamicErrors: DT_SONAME may occur twice | Target/ElfTests `shared_reader` | |
| `so-soname-string` | Target/Elf | dynamicErrors: DT_SONAME's offset need name no string | Target/ElfTests `shared_reader` | |
| `so-phdr` | Target/Elf | dynamicErrors: a shared object needs a PT_PHDR first, as a PIE does | Target/ElfTests `shared_reader` | |
| `so-not-dynamic` | Target/Elf | toRawImage: an ET_DYN without a program interpreter needs no dynamic linking information | Target/ElfTests `pie_static` | |
| `so-align-zero` | Target/Elf | sharedLayoutErrors: p_align 0 passes | Target/ElfTests `shared_layout` | |
| `so-align` | Target/Elf | sharedLayoutErrors: a shared object's p_align need not be a multiple of the page | Target/ElfTests `shared_layout` | |
| `so-align-exec` | Target/Elf | sharedLayoutErrors: an executable's p_align must be a positive multiple of the page too | Target/ElfTests `shared_layout` | |
| `so-locals-size` | Target/Elf | localCandidate: a shared object's local symbols of size 0 are in its loader view | Target/ElfTests `shared_locals` | |
| `so-locals-type` | Target/Elf | localCandidate: a shared object's local labels of no type are in its loader view | Target/ElfTests `shared_locals` | |
| `so-locals-section` | Target/Elf | localCandidate: a local may run past the end of the section its index names | Target/ElfTests `shared_locals` | |
| `so-locals-lower` | Target/Elf | localCandidate: a local may start before the section its index names | Target/ElfTests `shared_locals` | |
| `so-locals-alloc` | Target/Elf | localCandidate: a local may lie in a section that is not allocated | Target/ElfTests `shared_local_sections` | |
| `so-locals-tls` | Target/Elf | localCandidate: a local may lie in a thread-local section | Target/ElfTests `shared_local_sections` | |
| `so-locals-reserved` | Target/Elf | localCandidate: a reserved section index (SHN_ABS) names the section of its number | Target/ElfTests `shared_local_sections` | |
| `so-locals-unique` | Target/Elf | rawSymbols: a local name two local symbols have is in a shared object's loader view | Target/ElfTests `shared_locals` | |
| `so-locals-count-all` | Target/Elf | rawSymbols: only the candidates are counted, so a local beside one of no type or size 0 of its name is kept | Target/ElfTests `shared_locals` | |
| `so-locals-taken` | Target/Elf | rawSymbols: a local of a name a global or dynamic symbol has is kept | Target/ElfTests `shared_locals` | |
| `so-locals-undef` | Target/Elf | rawSymbols: a local of a name only an undefined global has (an import) is kept | Target/ElfTests `shared_locals` | |
| `so-locals-dyn` | Target/Elf | rawSymbols: a local of a name only .dynsym has is kept | Target/ElfTests `shared_locals` | |
| `so-locals-dyn-local` | Target/Elf | rawSymbols: a local of a name only a local .dynsym entry has is kept | Target/ElfTests `shared_locals` | |
| `so-locals-unique-blocker` | Target/Elf | rawSymbols: a local of a name only a GNU-unique .symtab symbol has is kept | Target/ElfTests `shared_locals` | |
| `so-locals-meta` | Target/Elf | rawSymbols: a section symbol of a local's name counts against it | Target/ElfTests `shared_locals` | |
| `so-locals-file` | Target/Elf | rawSymbols: a file symbol of a local's name counts against it | Target/ElfTests `shared_locals` | |
| `so-locals-exec` | Target/Elf | rawSymbols: a static executable's local symbols are in its loader view | Target/ElfTests `shared_locals` | |
| `exe-locals-dyn` | Target/Elf | rawSymbols: a dynamically linked executable's localised definitions are left out of its loader view (#245) | Target/ElfTests `shared_locals` | |
| `so-bias-align` | Target/Elf | biasAlign: a shared object's bias is a multiple of its loadable segments' largest p_align | Target/ImageTests `shared_bias_align` | |
| `so-start` | Target/ImageCheck | sharedStartProblems: a startup symbol asked of a shared object is not refused | Target/ImageTests `shared_entry` | |
| `so-entry` | Target/ImageCheck | entryProblemsOf: a shared object's entry point is checked as an executable's | Target/ImageTests `shared_entry` | |
| `so-loader-start` | Target/ImageCheck | loaderFileProblems: a shared object's startup symbol is checked as an executable's (--loader-only) | Target/ImageTests `shared_entry` | |
| `so-dynexport` | Target/ImageCheck | dynamicProblemsWith: a shared object's function of ours in .dynsym is refused as a dynExport | Target/ImageTests `shared_dyn_export` | |
| `so-exports-gate` | Target/ImageCheck | sharedExportProblems: an executable's dynamic symbols are checked as exports | Target/ImageTests `shared_exports` | |
| `so-undef-value` | Target/ImageCheck | sharedExportProblems: an undefined dynamic symbol of nonzero value passes | Target/ImageTests `shared_exports` | |
| `so-abs` | Target/ImageCheck | sharedExportProblems: an absolute dynamic symbol, global, weak or unique and of a type glibc's lookup returns, is not refused (found by a lookup or not) | Target/ImageTests `shared_exports` | |
| `so-abs-unique` | Target/ImageCheck | sharedExportProblems: a GNU-unique absolute dynamic symbol passes | Target/ImageTests `shared_exports` | |
| `so-abs-local` | Target/ImageCheck | sharedExportProblems: a local absolute dynamic symbol is refused too | Target/ImageTests `shared_exports` | |
| `so-our-name` | Target/ImageCheck | sharedExportProblems: a dynamic entry of our definition's name outside our pieces need not be where the model has it | Target/ImageTests `shared_exports_name` | |
| `so-our-name-unique` | Target/ImageCheck | sharedExportProblems: a GNU-unique dynamic entry of our definition's name outside our pieces passes | Target/ImageTests `shared_exports_name` | |
| `so-in-ours` | Target/ImageCheck | sharedExportProblems: a dynamic symbol in our pieces is passed over | Target/ImageTests `shared_exports` | |
| `so-notfn` | Target/ImageCheck | sharedExportProblems: an object of ours, or a symbol of no type, in .dynsym passes the function rules | Target/ImageTests `shared_exports` | |
| `so-entry-def` | Target/ImageCheck | sharedExportProblems: a dynamic symbol in our pieces need not be one of our definitions (a dynamic alias passes) | Target/ImageTests `shared_exports` | |
| `so-entry-iface` | Target/ImageCheck | sharedExportProblems: with C units, an export need not be an entry of the interface | Target/ImageTests `shared_exports` | |
| `so-addr` | Target/ImageCheck | sharedExportProblems: an export need not be at its definition's checked address | Target/ImageTests `shared_exports` | |
| `so-text` | Target/ImageCheck | sharedExportProblems: an export need not be in our code | Target/ImageTests `shared_exports` | |
| `so-bind` | Target/ImageCheck | sharedExportProblems: a weak, unique or local export passes | Target/ImageTests `shared_exports` | |
| `so-vis` | Target/ImageCheck | sharedExportProblems: an export of another visibility passes | Target/ImageTests `shared_exports` | |
| `so-version` | Target/ImageCheck | sharedExportProblems: an export with a named version passes | Target/ImageTests `shared_exports` | |
| `so-version-hidden` | Target/ImageCheck | sharedExportProblems: the hidden bit of an export's version index is ignored | Target/ImageTests `shared_exports` | |
| `so-versym-tag` | Target/ImageCheck | sharedExportProblems: the version table is the first SHT_GNU_VERSYM section, not DT_VERSYM's | Target/ImageTests `shared_exports` | |
| `so-lookup` | Target/ImageCheck | sharedExportProblems: an export glibc's lookup does not find passes | Target/ImageTests `shared_exports` | |
| `so-ranges-merge` | Target/ImageCheck | rangesOf: overlapping or adjacent piece ranges are not merged | Target/ImageTests `shared_ranges` | |
| `so-ranges-empty` | Target/ImageCheck | rangesOf: empty pieces are kept | Target/ImageTests `shared_ranges` | |
| `so-ranges-bisect` | Target/ImageCheck | lastAtOrBelow: a range starting at the address is passed over | Target/ImageTests `shared_ranges` | |
| `so-ranges-end` | Target/ImageCheck | inRanges: a range's end is inside it | Target/ImageTests `shared_ranges` | |

## Milestone 6, PIC PR 4b (a shared object's relocations, protection and initialisers)

The rules PIC PR 4b adds to the check of a shared object
(`docs/design/CODE-MODELS.md`, section 10): no `R_X86_64_COPY`, an
`R_X86_64_JUMP_SLOT` only for a name with no definition in `.dynsym`, no `R_X86_64_64` taken
for a bias relocation, and the initialiser and finaliser tags at most
once, in `Target/Elf`; every slot on the `PT_GNU_RELRO` pages and the
loader metadata meeting no writable load's pages or wholly on the
protected ones (`sharedLoadProblems`, in the full check and `--loader-only`) and the
initialiser and finaliser targets (`initFiniProblems`) in
`Target/ImageCheck`. At least one mutation per rule. `Elf.File.BiasOk`, now a
multiple of `biasAlign`, has one (`sb-bias-ok`, back to `loadAlign`),
which `ImageTests.shared_bias_ok` kills by deciding the `Prop` at a
page bias of a shared object; `PieTransfer.checkFile_nil_at` is what
uses it. tests/link-image.sh links and
loads shared objects with GCC's toolchain. Its real files cover the
unprotected slot (`-z norelro`), the initialiser and finaliser targets
(`-init`, `-fini`, CRT data, `DT_INIT` at 0, a relocated `.init_array`
and `.fini_array` entry), the `R_X86_64_64` address word, the
defined slot (`callplt`) and, under `--loader-only`, an unprotected
`.dynamic` (`norelro`), and a missing `DT_INIT_ARRAYSZ` (`initnosz`:
refused by the full check, passed by `--loader-only`), and each of the
six tags repeated (`tagN`, refused in both modes). The writable lookup
and version tables, the `R_X86_64_COPY` and an unrelocated entry are
covered by the Lean tests alone.

After the first 40, a sweep of narrowings of each of these guards
(first-only, last-only, one-type-only, one-section-only, a dropped
conjunct or case, a bound moved by one byte, and some endpoint and
rounding cases) added the 136 rows from `sb-copy-weak` on, all killed by
their named tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `sb-copy` | Target/Elf | dynRelocErrors: an R_X86_64_COPY passes in a shared object | Target/ElfTests `shared_relocs` | |
| `sb-slot-defined` | Target/Elf | dynRelocErrors: a shared object's R_X86_64_JUMP_SLOT may name a definition of its own (by its symbol or by its name) | Target/ElfTests `shared_relocs` | |
| `sb-self-objects` | Target/Elf | selfObjects: a shared object's R_X86_64_64 naming its own object is a bias relocation | Target/ElfTests `shared_relocs` | |
| `sb-initfini-once` | Target/Elf | dynamicErrors: a shared object's initialiser and finaliser tags may repeat | Target/ElfTests `shared_relocs` | |
| `sb-slot-relro` | Target/ImageCheck | sharedLoadProblems: a JUMP_SLOT slot need not be on the protected pages | Target/ImageTests `shared_slots` | |
| `sb-slot-end` | Target/ImageCheck | sharedLoadProblems: a slot, or a metadata range, need only start on the protected pages (onProt) | Target/ImageTests `shared_slots` | |
| `sb-slot-norelro` | Target/ImageCheck | sharedLoadProblems: with no PT_GNU_RELRO range, every slot and every metadata range counts as protected (onProt) | Target/ImageTests `shared_slots` | |
| `sb-load-wired` | Target/ImageCheck | dynamicProblemsWith: a shared object's slots and metadata are not checked | Target/ImageTests `shared_slots` | |
| `sb-load-loader` | Target/ImageCheck | loaderFileProblems: the loader's view does not check a shared object's slots and metadata | Target/ImageTests `shared_slots` | |
| `sb-meta` | Target/ImageCheck | sharedLoadProblems: the loader metadata may be in a writable segment | Target/ImageTests `shared_meta` | |
| `sb-meta-relro` | Target/ImageCheck | sharedLoadProblems: initially writable loader metadata is refused even on the protected pages | Target/ImageTests `shared_meta` | |
| `sb-meta-strtab` | Target/ImageCheck | sharedLoadProblems: .dynsym's string table is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-strtab-any` | Target/ImageCheck | sharedLoadProblems: every allocated string table is loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-hash` | Target/ImageCheck | sharedLoadProblems: .gnu.hash is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-init-ours` | Target/ImageCheck | initFiniProblems: an initialiser or finaliser may be our code | Target/ImageTests `shared_init_fini` | |
| `sb-init-code` | Target/ImageCheck | initFiniProblems: an initialiser or finaliser need not be in an executable section | Target/ImageTests `shared_init_fini` | |
| `sb-init-reloc` | Target/ImageCheck | initFiniProblems: a table entry without one relative relocation passes | Target/ImageTests `shared_init_fini` | |
| `sb-init-size` | Target/ImageCheck | initFiniProblems: a table size need not be a multiple of 8 | Target/ImageTests `shared_init_fini` | |
| `sb-init-section` | Target/ImageCheck | initFiniProblems: a table need not lie inside one section | Target/ImageTests `shared_init_fini` | |
| `sb-init-table-ours` | Target/ImageCheck | initFiniProblems: a table may meet our pieces | Target/ImageTests `shared_init_fini` | |
| `sb-init-pair` | Target/ImageCheck | initFiniProblems: a table without its size tag (or the reverse) passes | Target/ImageTests `shared_init_fini` | |
| `sb-init-fini` | Target/ImageCheck | initFiniProblems: DT_FINI is not checked | Target/ImageTests `shared_init_fini` | |
| `sb-init-finiarray` | Target/ImageCheck | initFiniProblems: DT_FINI_ARRAY is not checked | Target/ImageTests `shared_init_fini` | |
| `sb-slot-name` | Target/Elf | dynRelocErrors: a JUMP_SLOT is checked by its own symbol, not by every definition of its name | Target/ElfTests `shared_relocs` | |
| `sb-slot-lower` | Target/ImageCheck | sharedLoadProblems: a slot, or a metadata range, may start below the protected pages (onProt) | Target/ImageTests `shared_slots` | |
| `sb-slot-first` | Target/ImageCheck | sharedLoadProblems: only the first slot is checked | Target/ImageTests `shared_slots` | |
| `sb-meta-sysv-hash` | Target/ImageCheck | sharedLoadProblems: .hash is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-versym` | Target/ImageCheck | sharedLoadProblems: .gnu.version is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-verdef` | Target/ImageCheck | sharedLoadProblems: .gnu.version_d is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-verneed` | Target/ImageCheck | sharedLoadProblems: .gnu.version_r is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-dynamic` | Target/ImageCheck | sharedLoadProblems: the dynamic section is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-dynseg` | Target/ImageCheck | sharedLoadProblems: PT_DYNAMIC is not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-arrays` | Target/ImageCheck | sharedLoadProblems: the initialiser and finaliser tables are not loader metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-arrays-empty` | Target/ImageCheck | sharedLoadProblems: an empty initialiser or finaliser table is loader metadata too | Target/ImageTests `shared_meta` | |
| `sb-init-empty` | Target/ImageCheck | initFiniProblems: a table of size 0 must lie inside a section | Target/ImageTests `shared_init_fini` | |
| `sb-init-code-alloc` | Target/ImageCheck | initFiniProblems: an executable section need not be allocated to hold a target | Target/ImageTests `shared_init_fini` | |
| `sb-meta-empty-load` | Target/ImageCheck | sharedLoadProblems: an empty writable load maps no page, even at an unaligned address | Target/ImageTests `shared_meta` | |
| `sb-meta-empty-pages` | Target/ImageCheck | sharedLoadProblems: an aligned empty writable load counts as writable pages | Target/ImageTests `shared_meta` | |
| `sb-bias-ok` | Target/Elf | BiasOk: a shared object's bias must be a multiple of `loadAlign` | Target/ImageTests `shared_bias_ok` | |
| `sb-init-wired` | Target/ImageCheck | dynamicProblemsWith: a shared object's initialisers and finalisers are not checked | Target/ImageTests `shared_init_fini` | |
| `sb-copy-weak` | Target/Elf | dynRelocErrors: only a COPY of a weak symbol is refused | Target/ElfTests `shared_relocs` | |
| `sb-copy-name` | Target/Elf | dynRelocErrors: only a COPY in .rela.dyn is refused | Target/ElfTests `shared_relocs` | |
| `sb-copy-first` | Target/Elf | dynRelocErrors: only a COPY first in its table is refused | Target/ElfTests `shared_relocs` | |
| `sb-copy-bss` | Target/Elf | dynRelocErrors: only a COPY into file-backed storage is refused | Target/ElfTests `shared_relocs` | |
| `sb-slot-relname` | Target/Elf | dynRelocErrors: the defined-name slot rule only in .rela.plt | Target/ElfTests `shared_relocs` | |
| `sb-slot-first-i` | Target/Elf | dynRelocErrors: the defined-name slot rule only for a table's first slot | Target/ElfTests `shared_relocs` | |
| `sb-slot-ref-func` | Target/Elf | dynRelocErrors: the defined-name slot rule only for an STT_FUNC slot symbol | Target/ElfTests `shared_relocs` | |
| `sb-slot-ref-strong` | Target/Elf | dynRelocErrors: the defined-name slot rule only for a non-weak slot symbol | Target/ElfTests `shared_relocs` | |
| `sb-slot-ref-object` | Target/Elf | dynRelocErrors: the defined-name slot rule only for a non-object slot symbol | Target/ElfTests `shared_relocs` | |
| `sb-slot-ref-default` | Target/Elf | dynRelocErrors: the defined-name slot rule only for a default-visibility slot symbol | Target/ElfTests `shared_relocs` | |
| `sb-defn-global` | Target/Elf | dynRelocErrors: only global definitions name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-defn-func` | Target/Elf | dynRelocErrors: only function definitions name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-defn-default` | Target/Elf | dynRelocErrors: only default-visibility definitions name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-defn-nonzero` | Target/Elf | dynRelocErrors: only nonzero-valued definitions name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-defn-notabs` | Target/Elf | dynRelocErrors: an SHN_ABS definition does not name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-defn-notcommon` | Target/Elf | dynRelocErrors: an STT_COMMON definition does not name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-defn-last` | Target/Elf | dynRelocErrors: a name's last .dynsym entry decides | Target/ElfTests `shared_relocs` | |
| `sb-once-two` | Target/Elf | dynamicErrors: a callback tag is refused only when it occurs exactly twice | Target/ElfTests `shared_relocs` | |
| `sb-once-nonzero` | Target/Elf | dynamicErrors: only nonzero entries of a repeated tag count | Target/ElfTests `shared_relocs` | |
| `sb-once-sizes` | Target/Elf | dynamicErrors: the two size tags may repeat in a shared object | Target/ElfTests `shared_relocs` | |
| `sb-once-fini` | Target/Elf | dynamicErrors: DT_FINI may repeat in a shared object | Target/ElfTests `shared_relocs` | |
| `sb-once-jmprel` | Target/Elf | dynamicErrors: the callback tags are checked only with a DT_JMPREL table | Target/ElfTests `shared_relocs` | |
| `sb-relacount-shared` | Target/Elf | relaCountOk: any DT_RELACOUNT passes in a shared object | Target/ElfTests `shared_relocs` | |
| `sb-bias-first` | Target/Elf | BiasOk: only the first load's end bounds the bias | Target/ImageTests `shared_bias_ok` | |
| `sb-prot-first` | Target/ImageCheck | sharedLoadProblems: the first PT_GNU_RELRO range protects | Target/ImageTests `shared_slots` | |
| `sb-prot-empty` | Target/ImageCheck | sharedLoadProblems: an empty protected range protects everything | Target/ImageTests `shared_slots` | |
| `sb-slots-name` | Target/ImageCheck | sharedLoadProblems: only .rela.plt's slots are checked | Target/ImageTests `shared_slots` | |
| `sb-slots-lastsec` | Target/ImageCheck | sharedLoadProblems: only the last relocation section's slots are checked | Target/ImageTests `shared_slots` | |
| `sb-slots-last` | Target/ImageCheck | sharedLoadProblems: only the last slot is checked | Target/ImageTests `shared_slots` | |
| `sb-load-early` | Target/ImageCheck | sharedLoadProblems: nothing is checked with no PT_GNU_RELRO and no slot | Target/ImageTests `shared_slots` | |
| `sb-meta-name` | Target/ImageCheck | sharedLoadProblems: the tables by their conventional names | Target/ImageTests `shared_meta` | |
| `sb-meta-alloc` | Target/ImageCheck | sharedLoadProblems: unallocated table sections count | Target/ImageTests `shared_meta` | |
| `sb-meta-size` | Target/ImageCheck | sharedLoadProblems: empty table sections count | Target/ImageTests `shared_meta` | |
| `sb-meta-dynseg-file` | Target/ImageCheck | sharedLoadProblems: PT_DYNAMIC by its file size | Target/ImageTests `shared_meta` | |
| `sb-meta-arrays-init` | Target/ImageCheck | sharedLoadProblems: only the initialiser table is metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-arrays-first` | Target/ImageCheck | sharedLoadProblems: only the first present table is metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-wr-last` | Target/ImageCheck | sharedLoadProblems: only the last writable load counts | Target/ImageTests `shared_slots` | |
| `sb-meta-wr-first` | Target/ImageCheck | sharedLoadProblems: only the first writable load counts | Target/ImageTests `shared_meta` | |
| `sb-meta-wr-segments` | Target/ImageCheck | sharedLoadProblems: every writable program header counts as a load | Target/ImageTests `shared_meta` | |
| `sb-meta-wr-file` | Target/ImageCheck | sharedLoadProblems: a writable load's file extent, not its memory extent | Target/ImageTests `shared_meta` | |
| `sb-meta-start` | Target/ImageCheck | sharedLoadProblems: only a range's first byte is tested against the writable pages | Target/ImageTests `shared_meta` | |
| `sb-init-ours-first` | Target/ImageCheck | initFiniProblems: only the first piece of ours counts | Target/ImageTests `shared_init_fini` | |
| `sb-init-ours-last` | Target/ImageCheck | initFiniProblems: only the last piece of ours counts | Target/ImageTests `shared_init_fini` | |
| `sb-init-ours-text` | Target/ImageCheck | initFiniProblems: only text pieces of ours count | Target/ImageTests `shared_init_fini` | |
| `sb-init-code-pf` | Target/ImageCheck | initFiniProblems: code by an executable load, not an executable section | Target/ImageTests `shared_init_fini` | |
| `sb-init-code-nobits` | Target/ImageCheck | initFiniProblems: an executable section without file contents is code | Target/ImageTests `shared_init_fini` | |
| `sb-init-code-first` | Target/ImageCheck | initFiniProblems: only the first executable section is code | Target/ImageTests `shared_init_fini` | |
| `sb-init-sec-nobits` | Target/ImageCheck | initFiniProblems: a table may lie in a section without file contents | Target/ImageTests `shared_init_fini` | |
| `sb-init-sec-alloc` | Target/ImageCheck | initFiniProblems: a table may lie in an unallocated section | Target/ImageTests `shared_init_fini` | |
| `sb-init-meets-start` | Target/ImageCheck | initFiniProblems: only a table's first byte is tested against our pieces | Target/ImageTests `shared_init_fini` | |
| `sb-init-entry-first` | Target/ImageCheck | initFiniProblems: only a table's first entry is checked | Target/ImageTests `shared_init_fini` | |
| `sb-init-entry-last` | Target/ImageCheck | initFiniProblems: only a table's last entry is checked | Target/ImageTests `shared_init_fini` | |
| `sb-init-reloc-any` | Target/ImageCheck | initFiniProblems: the first of several relative relocations at an entry decides | Target/ImageTests `shared_init_fini` | |
| `sb-init-negative` | Target/ImageCheck | initFiniProblems: a negative target is not refused | Target/ImageTests `shared_init_fini` | |
| `sb-init-orphan-zero` | Target/ImageCheck | initFiniProblems: a size tag of 0 without its table passes | Target/ImageTests `shared_init_fini` | |
| `sb-init-addr-zero` | Target/ImageCheck | initFiniProblems: a table at address 0 is no table | Target/ImageTests `shared_init_fini` | |
| `sb-init-init` | Target/ImageCheck | initFiniProblems: DT_INIT is not checked | Target/ImageTests `shared_init_fini` | |
| `sb-init-initarray` | Target/ImageCheck | initFiniProblems: DT_INIT_ARRAY is not checked | Target/ImageTests `shared_init_fini` | |
| `sb-init-wired-tags` | Target/ImageCheck | dynamicProblemsWith: callbacks are checked only with a direct tag | Target/ImageTests `shared_init_fini` | |
| `sb-init-wired-relocs` | Target/ImageCheck | dynamicProblemsWith: callbacks are checked only with dynamic relocations | Target/ImageTests `shared_init_fini` | |
| `sb-copy-last` | Target/Elf | dynRelocErrors: only a COPY last in its table is refused | Target/ElfTests `shared_relocs` | |
| `sb-copy-object` | Target/Elf | dynRelocErrors: only a COPY of an STT_OBJECT symbol is refused | Target/ElfTests `shared_relocs` | |
| `sb-copy-size8` | Target/Elf | dynRelocErrors: only a COPY of an 8-byte symbol is refused | Target/ElfTests `shared_relocs` | |
| `sb-slot-last-i` | Target/Elf | dynRelocErrors: the defined-name slot rule only for a table's last slot | Target/ElfTests `shared_relocs` | |
| `sb-slots-firstsec` | Target/ImageCheck | sharedLoadProblems: only the first relocation section's slots are checked | Target/ImageTests `shared_slots` | |
| `sb-meta-end` | Target/ImageCheck | sharedLoadProblems: only a range's last byte is tested against the writable pages | Target/ImageTests `shared_meta` | |
| `sb-meta-arrays-last` | Target/ImageCheck | sharedLoadProblems: only the last present table is metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-tables-first` | Target/ImageCheck | sharedLoadProblems: only the first lookup table section is metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-tables-last` | Target/ImageCheck | sharedLoadProblems: only the last lookup table section is metadata | Target/ImageTests `shared_meta` | |
| `sb-init-code-last` | Target/ImageCheck | initFiniProblems: only the last executable section is code | Target/ImageTests `shared_init_fini` | |
| `sb-init-sec-first` | Target/ImageCheck | initFiniProblems: a table must lie in the first allocated section | Target/ImageTests `shared_init_fini` | |
| `sb-init-sec-last` | Target/ImageCheck | initFiniProblems: a table must lie in the last allocated section | Target/ImageTests `shared_init_fini` | |
| `sb-copy-hdrname` | Target/Elf | dynRelocErrors: only a COPY in a section headed .rela.dyn is refused | Target/ElfTests `shared_relocs` | |
| `sb-slot-hdrname` | Target/Elf | dynRelocErrors: the defined-name slot rule only in a section headed .rela.plt | Target/ElfTests `shared_relocs` | |
| `sb-defn-symtab-name` | Target/Elf | dynRelocErrors: defined names only from a section named .dynsym | Target/ElfTests `shared_relocs` | |
| `sb-copy-target0` | Target/Elf | dynRelocErrors: only a COPY in a table with sh_info 0 is refused | Target/ElfTests `shared_relocs` | |
| `sb-slot-target` | Target/Elf | dynRelocErrors: the defined-name slot rule only in a table with a nonzero sh_info | Target/ElfTests `shared_relocs` | |
| `sb-defn-version` | Target/Elf | dynRelocErrors: only definitions of version index 0 or 1 name a defined slot | Target/ElfTests `shared_relocs` | |
| `sb-copy-jmprel` | Target/Elf | dynRelocErrors: a COPY is refused only with a DT_JMPREL table | Target/ElfTests `shared_relocs` | |
| `sb-slot-rela` | Target/Elf | dynRelocErrors: the defined-name slot rule only with a DT_RELA table | Target/ElfTests `shared_relocs` | |
| `sb-slots-func` | Target/ImageCheck | sharedLoadProblems: only slots of STT_FUNC symbols are checked | Target/ImageTests `shared_slots` | |
| `sb-slots-ends` | Target/ImageCheck | sharedLoadProblems: only the first and last slots are checked | Target/ImageTests `shared_slots` | |
| `sb-meta-tables-ends` | Target/ImageCheck | sharedLoadProblems: only the first and last lookup table sections are metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-wr-ends` | Target/ImageCheck | sharedLoadProblems: only the first and last writable loads count | Target/ImageTests `shared_meta` | |
| `sb-init-walk-type` | Target/ImageCheck | initFiniProblems: entries are checked only in an SHT_INIT_ARRAY or SHT_FINI_ARRAY section | Target/ImageTests `shared_init_fini` | |
| `sb-init-zero-target` | Target/ImageCheck | initFiniProblems: an entry relocated to 0 is an empty callback | Target/ImageTests `shared_init_fini` | |
| `sb-init-entry-ends` | Target/ImageCheck | initFiniProblems: only a table's first and last entries are checked | Target/ImageTests `shared_init_fini` | |
| `sb-init-wired-noinitarray` | Target/ImageCheck | dynamicProblemsWith: callbacks are checked only with DT_INIT, DT_FINI or DT_FINI_ARRAY | Target/ImageTests `shared_init_fini` | |
| `sb-init-short` | Target/ImageCheck | initFiniProblems: a table shorter than one entry is empty | Target/ImageTests `shared_init_fini` | |
| `sb-copy-ends` | Target/Elf | dynRelocErrors: only a COPY first or last in its table is refused | Target/ElfTests `shared_relocs` | |
| `sb-slot-ends` | Target/Elf | dynRelocErrors: the defined-name slot rule only for a table's first or last record | Target/ElfTests `shared_relocs` | |
| `sb-copy-sec-ends` | Target/Elf | dynRelocErrors: only a COPY in the first or last relocation section is refused | Target/ElfTests `shared_relocs` | |
| `sb-slot-sec-ends` | Target/Elf | dynRelocErrors: the defined-name slot rule only in the first or last relocation section | Target/ElfTests `shared_relocs` | |
| `sb-defn-ends` | Target/Elf | dynRelocErrors: defined names only from the first and last definitions | Target/ElfTests `shared_relocs` | |
| `sb-copy-le8` | Target/Elf | dynRelocErrors: only a COPY of at most 8 bytes is refused | Target/ElfTests `shared_relocs` | |
| `sb-slots-functype` | Target/ImageCheck | sharedLoadProblems: only slots of STT_FUNC or STT_NOTYPE symbols are checked | Target/ImageTests `shared_slots` | |
| `sb-meta-wr-endpoints` | Target/ImageCheck | sharedLoadProblems: a range meets a writable load only if an end byte is on it | Target/ImageTests `shared_meta` | |
| `sb-meta-arr-round8` | Target/ImageCheck | sharedLoadProblems: an array's range rounded down to whole entries | Target/ImageTests `shared_meta` | |
| `sb-loader-noarr` | Target/ImageCheck | loaderFileProblems: the arrays are not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-init-wired-pairs` | Target/ImageCheck | dynamicProblemsWith: callbacks are checked only with DT_INIT, DT_FINI or a size tag | Target/ImageTests `shared_init_fini` | |
| `sb-init-fini0` | Target/ImageCheck | initFiniProblems: a DT_FINI of 0 is no finaliser | Target/ImageTests `shared_init_fini` | |
| `sb-init-meets-ends` | Target/ImageCheck | initFiniProblems: only a table's first and last bytes are tested against our pieces | Target/ImageTests `shared_init_fini` | |
| `sb-meta-dynseg-last` | Target/ImageCheck | sharedLoadProblems: only the last program header is looked at for PT_DYNAMIC | Target/ImageTests `shared_slots` | |
| `sb-full-noarr` | Target/ImageCheck | dynamicProblemsWith: the arrays are not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-prot-lo-by1` | Target/ImageCheck | sharedLoadProblems: the protected range's lower bound one byte lower | Target/ImageTests `shared_slots` | |
| `sb-prot-hi-by1` | Target/ImageCheck | sharedLoadProblems: the protected range's upper bound one byte higher | Target/ImageTests `shared_slots` | |
| `sb-meta-tab-size1` | Target/ImageCheck | sharedLoadProblems: a one-byte lookup table is not metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-dynseg-by1` | Target/ImageCheck | sharedLoadProblems: PT_DYNAMIC's range one byte short | Target/ImageTests `shared_meta` | |
| `sb-meta-arr-size1` | Target/ImageCheck | sharedLoadProblems: a one-byte array is not metadata | Target/ImageTests `shared_meta` | |
| `sb-meta-wr-lo-by1` | Target/ImageCheck | sharedLoadProblems: a range starting on a writable load's last byte does not meet it | Target/ImageTests `shared_meta` | |
| `sb-meta-wr-hi-by1` | Target/ImageCheck | sharedLoadProblems: a range ending on a writable load's first byte does not meet it | Target/ImageTests `shared_meta` | |
| `sb-init-ours-size1` | Target/ImageCheck | initFiniProblems: a one-byte piece of ours does not count | Target/ImageTests `shared_init_fini` | |
| `sb-init-code-lo-by1` | Target/ImageCheck | initFiniProblems: the byte before an executable section is code | Target/ImageTests `shared_init_fini` | |
| `sb-init-neg-by1` | Target/ImageCheck | initFiniProblems: a target of -1 is not negative | Target/ImageTests `shared_init_fini` | |
| `sb-init-sec-lo-by1` | Target/ImageCheck | initFiniProblems: a table may start one byte before its section | Target/ImageTests `shared_init_fini` | |
| `sb-init-sec-hi-by1` | Target/ImageCheck | initFiniProblems: a table may end one byte past its section | Target/ImageTests `shared_init_fini` | |
| `sb-full-nodynseg` | Target/ImageCheck | dynamicProblemsWith: PT_DYNAMIC is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-nodynseg` | Target/ImageCheck | loaderFileProblems: PT_DYNAMIC is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-nodynsym` | Target/ImageCheck | dynamicProblemsWith: .dynsym is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-nodynsym` | Target/ImageCheck | loaderFileProblems: .dynsym is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-nostrtab` | Target/ImageCheck | dynamicProblemsWith: the string table is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-nostrtab` | Target/ImageCheck | loaderFileProblems: the string table is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-nohash` | Target/ImageCheck | dynamicProblemsWith: .hash is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-nohash` | Target/ImageCheck | loaderFileProblems: .hash is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-nognuhash` | Target/ImageCheck | dynamicProblemsWith: .gnu.hash is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-nognuhash` | Target/ImageCheck | loaderFileProblems: .gnu.hash is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-noversym` | Target/ImageCheck | dynamicProblemsWith: .gnu.version is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-noversym` | Target/ImageCheck | loaderFileProblems: .gnu.version is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-noverdef` | Target/ImageCheck | dynamicProblemsWith: .gnu.version_d is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-noverdef` | Target/ImageCheck | loaderFileProblems: .gnu.version_d is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-noverneed` | Target/ImageCheck | dynamicProblemsWith: .gnu.version_r is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-noverneed` | Target/ImageCheck | loaderFileProblems: .gnu.version_r is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-full-nodynamic` | Target/ImageCheck | dynamicProblemsWith: .dynamic is not the full check's protected metadata | Target/ImageTests `shared_slots` | |
| `sb-loader-nodynamic` | Target/ImageCheck | loaderFileProblems: .dynamic is not the loader's metadata | Target/ImageTests `shared_slots` | |
| `sb-once-drop1` | Target/Elf | dynamicErrors: the tag-once count skips the first dynamic record | Target/ElfTests `shared_relocs` | |
| `sb-init-ours-empty` | Target/ImageCheck | initFiniProblems: an empty piece of ours meets a table around it | Target/ImageTests `shared_init_fini` | |

## Milestone 9, atomics: the C semantics


Atomics under the sequential semantics (`VerifiedCCSpec/C/Atomic.lean`,
the atomic rules of `Step.lean`, and the atomic cases of `Layout.lean`,
`Value.lean` and `Expr.lean`; docs/C-SEMANTICS.md, *Atomics*). One mutation per rule
or premise, each killed by a definitions-only test, most in
`VerifiedCC/C/SemTestsAtomics.lean` and some in the files that test the
rule the atomics extend (`SemTestsFloat`, `SemTestsVarargs`, as the
table says), so an atomics-only build does not reproduce them all. The runs measured only the named
test; whether the compiler's proofs also reject a mutant is not measured
(the intake refuses atomics, so the proofs only rule the atomic steps
out). Run once each (`-j 8`, and `-j 4` without Lake's artifact cache from the twenty-second batch): all 94 killed in their named tests
(`atom-same-int` was first rejected in the helper `same_int_ne`, before
its named test `cas_failure`; it now names `same_int_ne`). The second
batch (`atom-casfail-order` with its new text, `atom-casfail-store`,
`atom-farith-bool`, `atom-param-nonatomic`, `atom-ext-param-nonatomic`,
`atom-initvol-nonatomic`) came with the first review's fixes, the third
(`atom-extret-nonatomic`, `atom-retout-nonatomic`, `atom-isflt-atomic`,
`atom-casok-expected`, `atom-fence-consume`, `atom-sigfence-consume`,
with the existing mutations whose text the atomics changed:
`atom-farith-back`, `atom-fence-value`, `atom-sigfence-value`,
`extret-decode-before-ops`, `m4v-not-recorded`, `m4v-ptr-expose-init`,
`flt-isflt-double`) with the second's, and the fourth
(`atom-casfail-expected`, `atom-promo-atomic`, `atom-vol-silent`, with
`atom-casfail-order` again) with the third's, and the fifth
(`atom-callin-nonatomic`, `atom-envviol-nonatomic`, and
`atom-farith-bool` and `atom-farith-back` again once the floating rule
used `fltBack`) with the fourth's, and the sixth (`atom-ubsome-back`,
`atom-casok-expected-val`, `atom-volredex-store`, with
`atom-casok-expected` again) with the fifth's, and the seventh
(`atom-ubsome-drop`, `atom-cas-chunk`, `atom-cas-failback`, with the
CAS mutations whose text `casChunk` changed: `atom-casok-same`,
`atom-casfail-writable`, `atom-casfail-spurious`, `atom-casfail-store`)
with the sixth's, and the eighth (`atom-casfail-void`,
`atom-writeback-writable`, with `atom-casfail-store`,
`atom-casfail-writable` and `atom-casfail-spurious` again once the
write-back copied bytes; `atom-casfail-store` was first rejected in the
helper `writeBackCell`, before its named test `cas_failure`, and now
names the helper) with the seventh's, and the ninth (after the rebase
onto the floating-point ABI, #177: `atom-isflt-atomic`, whose test
changed, and the mutations of the ABI sites, `atom-param-nonatomic`,
`atom-ext-param-nonatomic`, `atom-extret-nonatomic`,
`atom-retout-nonatomic`, `atom-envviol-nonatomic` and
`atom-callin-nonatomic`; the last is now first rejected by
`SemTestsFloat.callIn_dbl`, whose statement uses the premise, and names
it) with the eighth's, and the tenth (`atom-settlecall`,
`atom-noabity-atomic`, `atom-callinvol-nonatomic`, with `atom-casfail-void`,
`atom-xchg-new`, `atom-rmw-old`, `atom-casok-same`,
`atom-casfail-writable` and `atom-casfail-spurious` again after the
rebase onto #180 and the new premises) with the ninth's, and the
eleventh (`atom-casfail-void`, `atom-casok-same`,
`atom-casfail-writable`, `atom-casfail-spurious`, `atom-xchg-new` and
`atom-casfail-store` again once the argument checks were withdrawn,
docs/C-SEMANTICS.md, *Compare-exchange*) with the tenth's, and the
twelfth (`atom-opin-conv`, `atom-nodein-rmw-nonatomic`,
`atom-entry-atomic`, `atom-consflt-nonatomic`, with `atom-opin-fenv`,
whose text changed, and #185's `fknr-consflt-never`, whose premise now
reads through `_Atomic`) with the eleventh's, and the thirteenth (after
the rebase onto #189: `atom-extret-nonatomic` and #189's
`cc-extret-plugret`, whose texts now read `rt.ty.nonAtomic` and
`PlugRet`), and the fourteenth (after the rebase onto #176, #194 and
#158: `atom-opin-conv`, whose test now uses a conversion kind outside
the slice since the 128-bit integers convert, `atom-compatin-size`,
whose text gained `tyCompatIn`'s enumeration relation, `atom-opin-fenv`,
`c-contract-extret`, whose text reads `rt.ty.nonAtomic`, and #176's
`sg-cast-ptr-same`, whose test now has `tyCompat` relating the atomic
pointer type to itself), and the fifteenth (`atom-plugret`,
`atom-vol-plugret`, `atom-noreturn-nonatomic`, with `atom-vol-silent`,
whose text now reads `PlugRet`, and #176's `sg-noreturn-ext` and
`sg-noreturn-ext-abi`, whose texts now read `rt.ty.nonAtomic`), and the
sixteenth (`atom-compatin-incomplete`, with `atom-compatin-size`, whose
text changed), and the seventeenth, after #161's varargs
(`atom-va-argsok-nonatomic`, `atom-va-fixed-nonatomic`,
`atom-vacallout-argsok-nonatomic`, `atom-vacallout-fixed-nonatomic`,
with #161's `va-entry-gp`, `va-callout-layout`, `va-internal-variadic`
and `va-internalvol-variadic`, whose texts now read
`incoming.ty.nonAtomic`), and the eighteenth (`atom-vainexact-atomic`,
which replaces #161's `va-inexact-atomic`: `VaInexact` covers an atomic
type only through its base, as `tyCompatIn` now compares atomic types),
and the nineteenth (`atom-vainexact-atomic-base`, `atom-volstore-mem`,
with `atom-vainexact-atomic`, whose text changed), and the twentieth,
after merging #160 (structures as values), whose `OfAbiRet`, `ToAbiRet`,
`OfAbiList` and `ArgsReadable` gained the composite table: the 46
mutations whose texts differ from either parent, `atom-*`, `m4sv-*` and
the others of those sites, all killed), and the twenty-first
(`atom-va-ret-nonatomic`, `atom-vacallout-ret-nonatomic`,
`atom-volub-reveal`, with #161's `va-entry-ret` and `va-callout-ret`,
whose texts now read `ret.ty.nonAtomic`), and the twenty-second
(`atom-byval-atomic`, with the eleven mutations that had deleted a
premise or conjunct, now weakened in place to `True`, `False` or a
conjunction so that their named tests keep their bindings, as the
design notes ask: `atom-rmw-back`, `atom-ptraddr-ub`,
`atom-store-conflict`, `atom-casfail-writable`, `atom-casfail-spurious`,
`atom-casfail-void`, `atom-vol-silent`, `atom-ubsome-drop`,
`atom-redex-done`, `atom-vainexact-atomic`,
`atom-vainexact-atomic-base`), and the twenty-third, after merging #183
(type compatibility follows 6.2.7p1): `atom-vainexact-atomic-base` was
dropped as a duplicate of #183's `va-inexact-atomic-base`; the atomic
case of `tyCompatIn` keeps the size condition (with the incomplete
structure's size 0), so #183's `tc-atomic` now deletes both of its
lines; it was rerun with `atom-vainexact-atomic`, whose test
`ok_atomic_ptr` was merged with #183's, both killed; and the twenty-fourth
(`atom-casfailback-writeback`, with `atom-ubsome-back`, now named with
`rmw_one_no_ubsome`, whose assertion the mutant falsifies, and
`atom-byval-atomic`, whose test's result half no longer has a declaration
of `f`);
each batch was run once on its own.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `atom-lockfree` | C/Atomic | atomicAccessOf: no lock-free check | C/SemTestsAtomics `atomic_access` | not measured |
| `atom-compat-size` | C/Value | tyCompat: atomic sizes unchecked | C/SemTestsAtomics `atomic_compat` | not measured |
| `atom-compatin-size` | C/Value | tyCompatIn: atomic sizes unchecked | C/SemTestsAtomics `atomic_compat` | not measured |
| `atom-compatin-incomplete` | C/Value | tyCompatIn: an incomplete atomic structure (size 0) not compatible with its completion | C/SemTestsAtomics `atomic_compat` | not measured |
| `atom-nv-volatile` | C/Atomic | atomicAccessNV: volatile accepted | C/SemTestsAtomics `atomic_access` | not measured |
| `atom-label-consume` | C/Atomic | labelOrder: `consume` kept | C/SemTestsAtomics `load_reads` | not measured |
| `atom-armw-old` | C/Atomic | Mem.ARmw: stores the old value | C/SemTestsAtomics `exchange_swaps` | not measured |
| `a51b-pick-nopicks` | C/Atomic | AtomicPick: the chunk need not pick | C/SemTestsAtomicPick `bool_no_atomic_pick` | not measured |
| `a51b-pick-caschunk` | C/Atomic | AtomicPick: a compare-exchange judged at the object's chunk, not casChunk's | C/SemTestsAtomicPick `bool_cas_atomic_pick` | not measured |
| `atom-cas-rank` | C/Atomic | casOrdersOk: no rank check | C/SemTestsAtomics `cas_order_ub` | not measured |
| `atom-cas-loadorder` | C/Atomic | casOrdersOk: `release` failure allowed | C/SemTestsAtomics `cas_order_ub` | not measured |
| `atom-store-result` | C/Atomic | storeResult: never `void` | C/SemTestsAtomics `store_writes` | not measured |
| `atom-rmw-back` | C/Atomic | AtomicRMWNew.arith: no conversion back | C/SemTestsAtomics `rmw_fetch_wraps` | not measured |
| `atom-nand-not` | C/Atomic | AtomicRMWNew.nand: no `~` | C/SemTestsAtomics `rmw_nand` | not measured |
| `atom-ptradd-scale` | C/Atomic | AtomicRMWNew.ptrAdd: unscaled | C/SemTestsAtomics `rmw_ptr_scaled` | not measured |
| `atom-ptraddr-ub` | C/Atomic | AtomicRMWNew.ptrAddr: undefined out of an object | C/SemTestsAtomics `rmw_ptr_address` | not measured |
| `atom-farith-back` | C/Atomic | AtomicRMWNew.farith: stores the old value | C/SemTestsAtomics `rmw_double_add` | not measured |
| `atom-opin-fenv` | C/Atomic | AtomicRMWOpIn: `FENV_ACCESS` accepted | C/SemTestsAtomics `rmw_float_in` | not measured |
| `atom-same-int` | C/Atomic | AtomicSame.int: always equal | C/SemTestsAtomics `same_int_ne` | not measured |
| `atom-same-f64` | C/Atomic | AtomicSame.f64: always equal | C/SemTestsAtomics `cas_float_bits` | not measured |
| `atom-same-f32` | C/Atomic | AtomicSame.f32: never equal | C/SemTestsAtomics `cas_float_bits` | not measured |
| `atom-same-ptr` | C/Atomic | AtomicSame.ptr: outcome negated | C/SemTestsAtomics `cas_ptr_same` | not measured |
| `atom-load-order` | C/Atomic | AtomicStep.load: no order check | C/SemTestsAtomics `load_order_ub` | not measured |
| `atom-store-order` | C/Atomic | AtomicStep.store: no order check | C/SemTestsAtomics `store_order_ub` | not measured |
| `atom-store-conflict` | C/Atomic | AtomicStep.store: no conflict check | C/SemTestsAtomics `store_conflict_ub` | not measured |
| `atom-xchg-new` | C/Atomic | AtomicStep.exchange: yields the new value | C/SemTestsAtomics `exchange_swaps` | not measured |
| `atom-rmw-old` | C/Atomic | AtomicStep.rmw: old and new swapped | C/SemTestsAtomics `rmw_add_new` | not measured |
| `atom-casok-same` | C/Atomic | AtomicStep.casOk: no comparison | C/SemTestsAtomics `cas_mismatch_no_store` | not measured |
| `atom-casfail-writable` | C/Atomic | AtomicStep.casFail: no writability check | C/SemTestsAtomics `cas_readonly_ub` | not measured |
| `atom-casfail-spurious` | C/Atomic | AtomicStep.casFail: strong ones fail spuriously | C/SemTestsAtomics `cas_strong_no_spurious` | not measured |
| `atom-casfail-order` | C/Atomic | AtomicStep.casFail: success order label | C/SemTestsAtomics `cas_failure` | not measured |
| `atom-casfail-store` | C/Atomic | Mem.CasWriteBack: `*expected` keeps its bytes | C/SemTestsAtomics `writeBackCell` (the helper `cas_failure` uses) | not measured |
| `atom-fence-value` | C/Atomic | AtomicStep.fence: not `void` | C/SemTestsAtomics `fences_noop` | not measured |
| `atom-sigfence-value` | C/Atomic | AtomicStep.signalFence: not `void` | C/SemTestsAtomics `fences_noop` | not measured |
| `atom-nodein-ex-vol` | C/Atomic | AtomicNodeIn: volatile `expected` covered | C/SemTestsAtomics `stuck_outside` | not measured |
| `atom-nodein-vol-load` | C/Atomic | AtomicNodeIn: volatile loads and stores not covered | C/SemTestsAtomics `step_atomicVolUB` | not measured |
| `atom-volredex` | C/Atomic | AtomicVolRedex: never | C/SemTestsAtomics `atomic_vol_not_silent` | not measured |
| `atom-redex-done` | C/Atomic | AtomicRedex: operands not evaluated | C/SemTestsAtomics `stuck_outside` | not measured |
| `atom-vol-load-addr` | C/Step | AtomicVolStep.load: the object's address | C/SemTestsAtomics `atomic_vol_load` | not measured |
| `atom-vol-store-read` | C/Step | AtomicVolStep.store: a read event | C/SemTestsAtomics `atomic_vol_store` | not measured |
| `atom-step-mem` | C/Step | Step.atomic: memory unchanged | C/SemTestsAtomics `step_atomic` | not measured |
| `atom-stepvol-record` | C/Step | Step.atomicVol: not recorded | C/SemTestsAtomics `step_atomicVol` | not measured |
| `atom-ub-placed` | C/Step | Step.atomicUB: no `RevealMore` | C/SemTestsAtomics `atomic_placement_ub` | not measured |
| `atom-volub-placed` | C/Step | Step.atomicVolUB: never | C/SemTestsAtomics `step_atomicVolUB` | not measured |
| `atom-scalar-int-size` | C/Layout | atomicScalarOk: integer size unchecked | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-scalar-ldouble` | C/Layout | atomicScalarOk: `long double` accepted | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-align-base` | C/Layout | scalarAlign: the base's alignment | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-chunk-sign` | C/Value | chunkOf: atomic integers unsigned | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-chunk-bool` | C/Value | chunkOf: atomic `_Bool` a byte | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-chunk-fnptr` | C/Value | chunkOf: atomic function pointer `.ptr` | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-chunk-float` | C/Value | chunkOf: atomic floating types outside | C/SemTestsAtomics `atomic_types` | not measured |
| `atom-kids-cas` | C/Expr | kidsOf: CAS without `desired` | C/SemTestsAtomics `kids_atomic` | not measured |
| `atom-farith-bool` | C/Atomic | AtomicRMWNew.farith: no `fltBack` (`_Bool` by truncation) | C/SemTestsAtomics `rmw_bool_double` | not measured |
| `atom-param-nonatomic` | C/Step | CallStep.internal: atomic parameter type | C/SemTestsAtomics `call_atomic_param` | not measured |
| `atom-ext-param-nonatomic` | C/Step | ExtTypeOK: atomic parameter type | C/SemTestsAtomics `ext_atomic_param` | not measured |
| `atom-initvol-nonatomic` | C/Step | Step.initVol: atomic type to VolAbi | C/SemTestsAtomics `atomic_vol_init` | not measured |
| `atom-extret-nonatomic` | C/Step | Step.extRet: atomic result type to OfAbiRet | C/SemTestsAtomics `ext_atomic_ret` | not measured |
| `atom-retout-nonatomic` | C/Step | Step.retOut: atomic result type to ToAbiRet | C/SemTestsAtomics `retOut_atomic` | not measured |
| `atom-isflt-atomic` | C/Float | isFltTy: atomic floating type not floating | C/SemTestsAtomics `atomic_flt_ty` | not measured |
| `atom-casok-expected` | C/Atomic | AtomicStep.casOk: `*expected` bytes in label | C/SemTestsAtomics `cas_success` | not measured |
| `atom-fence-consume` | C/Atomic | AtomicStep.fence: consume label | C/SemTestsAtomics `fences_noop` | not measured |
| `atom-sigfence-consume` | C/Atomic | AtomicStep.signalFence: consume label | C/SemTestsAtomics `fences_noop` | not measured |
| `atom-casfail-expected` | C/Atomic | AtomicStep.casFail: expected value in label | C/SemTestsAtomics `cas_failure` | not measured |
| `atom-promo-atomic` | C/Value | promoChanges: atomic parameter never promotes | C/SemTestsAtomics `atomic_promo` | not measured |
| `atom-vol-silent` | C/Step | Step.atomic: volatile load or store also silent | C/SemTestsAtomics `atomic_vol_not_silent` | not measured |
| `atom-callin-nonatomic` | C/Step | InArgs.scalar: atomic parameter type to OfAbiList (Step.callIn, Step.callInVol, Step.callInUB, EnvViolation.callIn) | C/SemTestsFloat `callIn_dbl` (imported first; `SemTestsAtomics.callIn_atomic_param` checks it too) | not measured |
| `atom-ubsome-back` | C/Atomic | AtomicUBSome.farithBack: undefined when the result converts back | C/SemTestsAtomics `rmw_one_no_ubsome` | not measured |
| `atom-casok-expected-val` | C/Atomic | AtomicStep.casOk: object's value for `*expected`'s in label | C/SemTestsAtomics `cas_ptr_provenance` | not measured |
| `atom-volredex-store` | C/Atomic | AtomicVolRedex: volatile store not one | C/SemTestsAtomics `atomic_vol_store_not_silent` | not measured |
| `atom-ubsome-drop` | C/Atomic | AtomicUBSome.farithBack: undefined whatever the result | C/SemTestsAtomics `rmw_one_no_ubsome` | not measured |
| `atom-cas-chunk` | C/Atomic | casChunk: `_Bool` compared as `_Bool` values | C/SemTestsAtomics `cas_bool_bytes` | not measured |
| `atom-cas-failback` | C/Atomic | AtomicUBSome.casFailBack: only when the values differ | C/SemTestsAtomics `cas_weak_readonly_ub` | not measured |
| `atom-casfail-void` | C/Atomic | AtomicStep.casFail: missing `desired` not used | C/SemTestsAtomics `cas_void_desired_ub` | not measured |
| `atom-writeback-writable` | C/Atomic | Mem.CasWriteBack: read-only `*expected` written | C/SemTestsAtomics `cas_weak_readonly_ub` | not measured |
| `atom-settlecall` | C/Atomic | AtomicStep.rmw: operands settled as by a sequence point | C/SemTestsAtomics `atomic_call_compound_ok` | not measured |
| `atom-noabity-atomic` | C/Float | noAbiTy: atomic `long double` has an ABI value | C/SemTestsAtomics `atomic_ldbl64` | not measured |
| `atom-opin-conv` | C/Atomic | AtomicRMWOpIn: floating conversions not checked (`FltCompoundInSlice` dropped) | C/SemTestsAtomics `rmw_float_in` | not measured |
| `atom-nodein-rmw-nonatomic` | C/Atomic | AtomicNodeIn: read-modify-write checked on the atomic object type | C/SemTestsAtomics `atomic_ldbl64_rmw` | not measured |
| `atom-entry-atomic` | C/Step | entryVal: no conversion to a K&R atomic integer parameter | C/SemTestsAtomics `knr_atomic_bool_bind` | not measured |
| `atom-consflt-nonatomic` | C/Step | BindParams.consFlt: declared type not read through `_Atomic` | C/SemTestsAtomics `knr_atomic_float_bind` | not measured |
| `atom-plugret` | C/Step | Step.atomic: result filled by `Plug`, not `PlugRet` | C/SemTestsAtomics `atomic_comma_before_call_ok` | not measured |
| `atom-vol-plugret` | C/Step | Step.atomicVol: result filled by `Plug`, not `PlugRet` | C/SemTestsAtomics `atomicVol_comma_before_call` | not measured |
| `atom-noreturn-nonatomic` | C/Step | Step.extRetNoreturnUB: atomic result type to OfAbiRet | C/SemTestsAtomics `noreturn_atomic_ext_ret_ub` | not measured |
| `atom-va-argsok-nonatomic` | C/Step | CallStep.internalVa: ArgsOK of the atomic parameter type | C/SemTestsAtomics `call_va_atomic_param` | not measured |
| `atom-va-fixed-nonatomic` | C/Step | CallStep.internalVa: vaFixed of the atomic parameter type | C/SemTestsVarargs `call_va_frame` | not measured |
| `atom-vacallout-argsok-nonatomic` | C/Step | VaCallOut: ArgsOK of the atomic parameter type | C/SemTestsAtomics `call_va_atomic_long_double_out` | not measured |
| `atom-vacallout-fixed-nonatomic` | C/Step | VaCallOut: vaFixed of the atomic parameter type | C/SemTestsAtomics `call_va_atomic_not_out` | not measured |
| `atom-volstore-mem` | C/Step | AtomicVolStep.store: the memory before the write kept | C/SemTestsAtomics `atomic_vol_store` | not measured |
| `atom-va-ret-nonatomic` | C/Step | CallStep.internalVa: an atomic structure result entered | C/SemTestsVarargs `call_va_no_struct_ret` | not measured |
| `atom-vacallout-ret-nonatomic` | C/Step | VaCallOut: an atomic structure result not outside | C/SemTestsAtomics `call_va_atomic_struct_ret_out` | not measured |
| `atom-volub-reveal` | C/Step | Step.atomicVolUB: no `RevealMore` | C/SemTestsAtomics `atomic_vol_placement_ub` | not measured |
| `atom-casfailback-writeback` | C/Atomic | AtomicUBSome.casFailBack: undefined whatever the write-back | C/SemTestsAtomics `cas_weak_writable_no_ub` | not measured |
| `atom-byval-atomic` | C/Step | byValComplete: an atomic type complete whatever its base | C/SemTestsAtomics `ext_def_incomplete_atomic` | not measured |

## Milestone 4, thread-local storage: the semantics

The semantics of thread storage duration (docs/C-SEMANTICS.md,
*Thread-local storage*), ahead of the compiler, whose intake still
refuses it. Each mutation keeps the shape of the definition (every
constructor and premise, with its binders) and weakens its condition, so
that its named test fails on the meaning (Codex round 14).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4t-agree` | C/Program | Linked.WF.tlsAgree: a thread-local declaration links with a non-thread-local one | C/SemTestsTls `tls_mismatch_unlinkable` | not measured |
| `m4t-noaddr` | C/Program | Linked.WF.tlsNoAddr: a static initialiser may take a thread-local object's address | C/SemTestsTls `tls_addr_const_unlinkable` | not measured |
| `m4t-noref` | C/Program | Linked.WF.tlsNoRef: a typed static initialiser may name a thread-local object | C/SemTestsTls `tls_typed_ref_unlinkable` | not measured |
| `m4t-thread-start` | C/Env | EnvBadOps.threadStart: a thread start is a violation only when another follows | C/SemTestsTls `thread_start_bad` | not measured |
| `m4t-resolve-in` | C/Tls | Linked.resolveIn: a thread-local name designates the symbol's block in every thread | C/SemTestsTls `resolveIn_other_thread` | not measured |
| `m4t-tls-block` | C/Tls | Linked.tlsBlock: no block is a thread-local symbol's | C/SemTestsTls `resolveIn_other_thread` | not measured |
| `m4t-instance-init` | C/Tls | TlsInstance: a fresh instance need not hold the startup block's bytes | C/SemTestsTls `fresh_instance_init` | not measured |
| `m4t-alloc-bytes` | C/Tls | Linked.tlsBlockOf: a fresh instance is indeterminate, not initialised | C/SemTestsTls `tlsBlockOf_init` | not measured |
| `m4t-alloc-next` | C/Tls | Mem.allocTls: the instance returned is not the block allocated | C/SemTestsTls `allocTls_instance` | not measured |
| `m4t-thread-exit` | C/Env | EnvBadOps.threadExit: ending the main thread is a violation only when another follows | C/SemTestsTls `thread_exit_envWrong` | not measured |
| `m4t-alloc-cursor` | C/Tls | Mem.allocTls: the next block does not advance, so a second allocation overwrites the first | C/SemTestsTls `allocTls_instance` | not measured |
| `m4t-alloc-guard` | C/Tls | Linked.tlsBlockOf: an ordinary object gets a thread's instance | C/SemTestsTls `allocTls_not_tls` | not measured |
| `m4t-alloc-born` | C/Tls | Mem.allocTls: an instance is born after its thread's start, not at it | C/SemTestsTls `allocTls_instance` | not measured |
| `m4t-exit` | C/Tls | TlsKill: the end of a thread leaves its instances alive | C/SemTestsTls `tlsKill_blocks` | not measured |
| `m4t-exit-clock` | C/Tls | TlsExit: the clock does not advance past the end of a thread | C/SemTestsTls `tls_exit_dead` | not measured |
| `m4t-exit-which` | C/Tls | TlsExit: the end of a thread kills the units' blocks after startup whatever their birth time, not exactly its instances | C/SemTestsTls `tls_exit_dead` | not measured |
| `m4t-alloc-clock` | C/Tls | Mem.threadStart: the clock does not advance, so a later allocation is born with the thread's instances | C/SemTestsTls `threadStart_LV` | not measured |
| `m4t-start-all` | C/Tls | Linked.tlsSyms: a thread's start allocates no instances | C/SemTestsTls `threadStart_LV` | not measured |
| `m4t-start-placed` | C/Tls | ThreadStart: the placement is checked on the memory before the instances, so a start no placement can hold is a step | C/SemTestsTls `threadStart_huge_none` (designated) | not measured |
| `m4t-start-fresh` | C/Tls | ThreadStart: a thread may start in a tick in which a block was already born | C/SemTestsTls `threadStart_tick_used` | not measured |
| `m4t-start-next` | C/Tls | ThreadStart: a thread's instances may be allocated among the startup blocks | C/SemTestsTls `threadStart_below_startup` | not measured |
| `m4t-start-zero` | C/Tls | ThreadStart: a thread may start at time zero, the main thread's start | C/SemTestsTls `threadStart_not_at_zero` | not measured |
| `m4t-noref-nest` | C/Program | staticInitRefs: the names in an array or structure initialiser are not collected | C/SemTestsTls `tls_nested_ref_unlinkable` | not measured |
| `m4t-env-ptr` | C/Program | EnvBytes: a foreign object's startup bytes may point to a thread-local object | C/SemTestsTls `env_startup_no_tls_ptr` | not measured |
| `m4t-exit-main` | C/Tls | TlsExit: a time-zero end (the main thread's) is not refused | C/SemTestsTls `tls_exit_not_main` | not measured |
| `m4t-asm-start` | C/Asm | AsmBadOps.threadStart: a thread start in an asm block is a violation only when another follows | C/SemTestsTls `asm_thread_envWrong` | not measured |
| `m4t-asm-exit` | C/Asm | AsmBadOps.threadExit: ending the main thread in an asm block is a violation only when another follows | C/SemTestsTls `asm_thread_envWrong` | not measured |
| `m4t-start-cursor` | C/Tls | ThreadStart: a thread may start with a block at the allocation cursor, which its instance replaces | C/SemTestsTls `threadStart_cursor_used` | not measured |

## Type compatibility follows C17 6.2.7p1

`tyCompatIn`, `CompMatch`, `memberMatch`, `MembersCorrespond`,
`arrayLenCompat`, `promoChanges` and `Linked.WF.knrProto`
(docs/C-SEMANTICS.md, *Type compatibility*): union members in any
order, one to one; atomic, complex and variable length array types; and
the refusal of old-style definitions with atomic parameters that the
promotions could change. One
mutation per change, each killed by a definitions-only test in
`VerifiedCC/C/SemTestsCompat.lean`. Enumerated types are compared by
their definitions since #176 (`Linked.enumRel`, `enumMatch`; the
`sg-enum-*` mutations of *Small constructs, C semantics*); this PR adds
`sg-enum-tag` there, killed by `enum_match`. The milestone-4 mutations
`m4s-r1-compmatch-name`, `-offset` and `-type` now apply to `memberMatch`
(`compMatch` is now `CompMatch`). Run once each (`-j 8`): all killed in
their named tests. Only the named tests were measured, not the
compiler's proofs.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `sg-enum-tag` | C/SmallGaps | enumMatch: the tags not compared | C/SemTestsSmallGaps `enum_match` | not measured |
| `tc-unproto-variadic` | C/Value | funCompat: a type without a prototype is compatible with a variadic prototype | C/SemTestsCompat `compat_unproto_noarg` | not measured |
| `tc-union-order` | C/Value | CompMatch: union members matched in order | C/SemTestsCompat `compat_union_any_order` | not measured |
| `tc-union-perm` | C/Value | MembersCorrespond: any list, not a reordering of the other's members | C/SemTestsCompat `compat_union_any_order` | not measured |
| `tc-union-onto` | C/Value | MembersCorrespond: each member of the other union's in the list, not one to one | C/SemTestsCompat `compat_union_one_to_one` | not measured |
| `tc-atomic` | C/Value | tyCompatIn: an atomic type compatible with nothing | C/SemTestsCompat `compat_atomic` | not measured |
| `tc-atomic-promo` | C/Value | promoChanges: an atomic parameter never changed by the promotions | C/SemTestsCompat `compat_same_unit` (`funCompatIn` now asks `promoChangesIn`, so `compat_atomic_promo` no longer reaches it) | not measured |
| `tc-vla` | C/Value | arrayLenCompat: a variable or `[*]` length only with itself | C/SemTestsCompat `compat_vla` | not measured |
| `tc-vla-elem` | C/Value | tyCompatIn: array element types not compared | C/SemTestsCompat `compat_vla` | not measured |
| `tc-complex` | C/Value | tyCompatIn: a complex type compatible with nothing | C/SemTestsCompat `compat_complex` | not measured |
| `tc-packed` | C/Value | CompMatch: whether `packed` was written compared, not only the layout | C/SemTestsCompat `compat_packed_layout` | not measured |
| `tc-member-align` | C/Value | memberMatch: a member's recorded alignment compared, not only the layout | C/SemTestsCompat `compat_member_align` | not measured |
| `tc-knr-atomic` | C/Program | Linked.WF.knrProto: an old-style definition's `_Atomic short` parameter not refused | C/SemTestsCompat `knr_atomic_unlinkable` | not measured |

## The last gaps of type compatibility

One mutation per rule of docs/C-SEMANTICS.md, *Type compatibility*, that
the PR closing `tyCompatIn`'s last departures adds: an enumerated type
with its compatible integer type (C17 6.7.2.2p4), read in its own unit's
table and only when complete, and the default argument promotions of an
enumerated parameter (`promoChangesIn`); the C qualifiers alone, without
an aligned typedef's alignment (`Quals.cvr`, in `qtCompatIn` and
`Linked.WF.sameObjType`); and the flexible-array flag left out of
`CompMatch`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tc-enum-int-left` | C/Value | tyCompatIn: an enumerated type not compatible with its compatible integer type (on the left) | C/SemTestsCompatGaps `compat_enum_int` | not measured |
| `tc-enum-int-right` | C/Value | tyCompatIn: the same, the enumerated type on the right | C/SemTestsCompatGaps `compat_enum_int` | not measured |
| `tc-enum-int-incomplete` | C/Layout | enumKind (Linked.enumInt): an incomplete enumerated type has its recorded compatible type | C/SemTestsCompatGaps `compat_enum_int` | not measured |
| `tc-enum-int-table` | C/Program | Linked.enumRel: the right type's enumerated types read in the left unit's table | C/SemTestsCompatGaps `compat_enum_int` | not measured |
| `tc-enum-promo` | C/Value | promoChangesIn: an enumerated type always changed by the promotions | C/SemTestsCompatGaps `compat_enum_promo` | not measured |
| `tc-enum-promo-incomplete` | C/Value | promoChangesIn: an incomplete enumerated type never changed | C/SemTestsCompatGaps `compat_enum_promo` | not measured |
| `tc-enum-promo-atomic` | C/Value | promoChangesIn: an atomic enumerated type always changed | C/SemTestsCompatGaps `compat_enum_promo` | not measured |
| `tc-align-qual` | C/Value | qtCompatIn: an aligned typedef's alignment compared with the qualifiers | C/SemTestsCompatGaps `compat_aligned_typedef` | not measured |
| `tc-align-cvr` | C/Value | qtCompatIn: the qualifiers not compared | C/SemTestsCompatGaps `compat_aligned_typedef` | not measured |
| `tc-align-objtype` | C/Program | Linked.WF.sameObjType: an aligned typedef's alignment compared with the qualifiers | C/SemTestsCompatGaps `aligned_typedef_links` | not measured |
| `tc-flexible` | C/Value | CompMatch: whether a structure has a flexible array member compared | C/SemTestsCompatGaps `compat_flexible` | not measured |

## Milestone 4, structures and unions as values (the ABI step)

The semantics copies whole structures and unions (`Red.loadAgg`,
`Red.assignAgg`, `Step.initAggV`, `BindParams.consAgg`), reads members of
values that are not lvalues (`Red.memberVal`), and passes their bytes to
and from the environment (`ToAbi.agg`, `OfAbi.agg`, `ToAbiRet.missingAgg`;
docs/C-SEMANTICS.md, *Structures and unions as values*). The intake
still refuses them. The named tests are in
`VerifiedCC/C/SemTestsStructAbi.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4sv-loadagg-bytes` | C/Mem | LoadAgg: indeterminate bytes, not the object's | C/SemTestsStructAbi `load_agg_bytes` | not measured |
| `m4sv-loadagg-bounds` | C/Mem | LoadAgg: only one byte in the object | C/SemTestsStructAbi `load_agg_oob_ub` | not measured |
| `m4sv-aggtouches-size` | C/Expr | aggTouches: touches of size 0 | C/SemTestsStructAbi `load_agg_touches` | not measured |
| `m4sv-loadagg-clash` | C/Expr | Red.loadAgg: a pending store in the designator does not clash | C/SemTestsStructAbi `load_agg_clash` | not measured |
| `m4sv-aggbits` | C/Expr | aggBits: a whole read reads no bits | C/SemTestsStructAbi `load_agg_bitfield_conflict` | not measured |
| `m4sv-assignagg-overlap` | C/Expr | Red.assignAgg: inexact overlap defined | C/SemTestsStructAbi `assign_agg_overlap_ub` | not measured |
| `m4sv-overlap-exact` | C/Expr | AggSrcOverlap: exact overlap undefined | C/SemTestsStructAbi `assign_agg_exact_ok` | not measured |
| `m4sv-assignagg-noconflict` | C/Expr | Red.assignAgg: conflicting operands | C/SemTestsStructAbi `assign_agg_conflict_ub` | not measured |
| `m4sv-assignagg-clash` | C/Expr | Red.assignAgg: the store may clash with an operand's store | C/SemTestsStructAbi `assign_agg_clash_ub` | not measured |
| `m4sv-assignagg-bits` | C/Expr | Red.assignAgg: the clash check omits the store's bits | C/SemTestsStructAbi `assign_agg_bf_clash_ub` | not measured |
| `m4sv-storeagg-writable` | C/Mem | StoreAgg: read-only objects writable | C/SemTestsStructAbi `assign_agg_readonly_ub` | not measured |
| `m4sv-memberval-offset` | C/Expr | Red.memberVal: the member from the value's first bytes | C/SemTestsStructAbi `member_val_reads` | not measured |
| `m4sv-memberval-vol` | C/Expr | Red.memberVal: a volatile member of a value is not selected | C/SemTestsStructAbi `member_val_volatile` | not measured |
| `m4sv-aggnode-volatile` | C/Expr | AggNodeIn: a structure with a volatile member | C/SemTestsStructAbi `agg_node_volatile_member` | not measured |
| `m4sv-abibytes-indet` | C/Value | AbiBytes: an indeterminate byte has no value | C/SemTestsStructAbi `toAbi_agg_indet_any` | not measured |
| `m4sv-abibytes-defined` | C/Value | AbiBytes: a defined byte is any byte | C/SemTestsStructAbi `toAbi_agg_defined` | not measured |
| `m4sv-ofabi-size` | C/Value | OfAbi.agg: any number of bytes | C/SemTestsStructAbi `ofAbi_agg_size` | not measured |
| `m4sv-ofabi-bool` | C/Value | OfAbi.agg: every byte 0 or 1 | C/SemTestsStructAbi `ofAbi_agg_bool_any` | not measured |
| `m4sv-padstore-undef` | C/Value | PadStore: indeterminate padding stored as such | C/SemTestsStructAbi `pad_store_fills` | not measured |
| `m4sv-padat-cover` | C/Layout | PadAt: a member's data byte is padding | C/SemTestsStructAbi `pad_at_padding` | not measured |
| `m4sv-initagg-whole` | C/Step | initAgg: `struct s l = e;` zeroed first | C/SemTestsStructAbi `init_whole_no_zero` | not measured |
| `m4sv-consagg-volin` | C/Step | consAgg: a parameter with a volatile member is bound | C/SemTestsStructAbi `bind_vol_member_param` | not measured |
| `m4sv-overlap-trailing` | C/Expr | AggSrcOverlap: the footprint's first accesses | C/SemTestsStructAbi `assign_agg_overlap_comma` | not measured |
| `m4sv-toabi-expose` | C/Value | ToAbi.agg: exposes nothing | C/SemTestsStructAbi `toAbi_agg_ptr_exposes` | not measured |
| `m4sv-padstore-frag` | C/Value | PadStore: a fragment kept in padding | C/SemTestsStructAbi `pad_store_no_frag` | not measured |
| `m4sv-membervalagg-fp` | C/Expr | Red.memberValAgg: the value's footprint | C/SemTestsStructAbi `member_val_agg_source` | not measured |
| `m4sv-envviolation-extret-unit` | C/Step | EnvViolation.extRet: unit 0's table | C/SemTestsStructAbi `extRet_agg_unit_table` | not measured |
| `m4sv-layoutsize` | C/Layout | layoutSize: an array member has no storage size | C/SemTestsStructAbi `pad_at_md` | not measured |
| `m4sv-layoutsize-float` | C/Layout | layoutSize: no size for a long double member | C/SemTestsStructAbi `pad_at_ldouble` | not measured |
| `m4sv-toabi-padstore` | C/Value | ToAbi.agg: outgoing padding as stored | C/SemTestsStructAbi `toAbi_agg_pad_any` | not measured |
| `m4sv-laidout-size` | C/Layout | LaidOut: a member of unknown size counts | C/SemTestsStructAbi `pad_store_enum_incomplete_out` | not measured |
| `m4sv-toabi-size` | C/Value | ToAbi.agg: any number of bytes | C/SemTestsStructAbi `toAbi_agg_size` | not measured |
| `m4sv-expraggub` | C/Step | exprAggUB: no step is stuck | C/SemTestsStructAbi `load_agg_oob_wrong` | not measured |
| `m4sv-aggnode-laidout` | C/Expr | AggNodeIn: unknown layout is a node | C/SemTestsStructAbi `enum_struct_out` | not measured |
| `m4sv-aggslaidout` | C/Step | AggsLaidOut: unknown layout counts | C/SemTestsStructAbi `enum_struct_out` | not measured |
| `m4sv-extcall-unit` | C/Step | CallStep.external: unit 0's table | C/SemTestsStructAbi `extCall_agg_step` | not measured |
| `m4sv-retout-unit` | C/Step | Step.retOut: unit 0's table | C/SemTestsStructAbi `retOut_agg_step` | not measured |
| `m4sv-bitfield-bytes` | C/Layout | memberCovers: a bit-field's whole unit | C/SemTestsStructAbi `pad_at_bitfield` | not measured |
| `m4sv-flt-tail` | C/Layout | PadAt.flt: no long double tail | C/SemTestsStructAbi `pad_at_ldouble_tail` | not measured |
| `m4sv-inits-whole` | C/Step | Step.initS: whole initialiser does not start | C/SemTestsStructAbi `init_whole_starts` | not measured |
| `m4sv-callready` | C/Step | Step.callUB: a dead callee with an unlaid-out argument is stuck | C/SemTestsStructAbi `callUB_dead_callee` | not measured |
| `m4sv-callready-compat` | C/Step | CallReady: an incompatible call with an unlaid-out argument is stuck | C/SemTestsStructAbi `callUB_incompat` | not measured |
| `m4sv-callready-void` | C/Step | CallReady: a call passing a missing value is stuck | C/SemTestsStructAbi `callUB_missing_arg` | not measured |
| `m4sv-varaggs` | C/Step | VarAggs: a structure variadic argument passes untyped | C/SemTestsStructAbi `var_aggs_variadic` | not measured |
| `m4sv-extvaraggs-ub` | C/Step | Step.callUB: a structure variadic argument is undefined | C/SemTestsStructAbi `var_aggs_not_ub` | not measured |
| `m4sv-aggnode-void` | C/Expr | AggNodeIn: assigning the missing value to an unlaid-out structure is stuck | C/SemTestsStructAbi `assign_enum_missing_node` | not measured |
| `m4sv-intvolagg-ub` | C/Step | Step.callUB: a call with a volatile-member parameter is undefined | C/SemTestsStructAbi `int_vol_agg_not_ub` | not measured |
| `m4sv-initaggub-volfirst` | C/Step | Step.initAggUB: the missing value into a volatile-member structure is stuck | C/SemTestsStructAbi `init_vol_missing_wrong` | not measured |
| `m4sv-aggnode-volfirst` | C/Expr | AggNodeIn: assigning the missing value to a volatile-member structure is stuck | C/SemTestsStructAbi `assign_vol_missing_node` | not measured |
| `m4sv-laidout-fam` | C/Layout | LaidOut: a flexible array member needs a size | C/SemTestsStructAbi `laidOut_fam` | not measured |
| `m4sv-padat-fam` | C/Layout | PadAt: a flexible array member's bytes are no padding | C/SemTestsStructAbi `fam_tail_pad` | not measured |
| `m4sv-aggnode-member-void` | C/Expr | AggNodeIn: an enumerated member of the missing value is stuck | C/SemTestsStructAbi `agg_node_enum_member` | not measured |
| `m4sv-castagg-tmp` | C/Expr | Red.castAgg: the cast of a structure with an array part is not marked as a temporary | C/SemTestsStructAbi `cast_agg_tmp` | not measured |
| `m4sv-membervalagg-vol` | C/Expr | Red.memberValAgg: a member with a volatile part of a value is not selected | C/SemTestsStructAbi `member_val_agg_vol` | not measured |
| `m4sv-aggnode-member-vol` | C/Expr | AggNodeIn: a member with a volatile part of a value is no node | C/SemTestsStructAbi `agg_node_vol_member` | not measured |
| `m4sv-volin-fam` | C/Value | VolIn: a flexible array member's volatile elements count | C/SemTestsStructAbi `fam_vol_novol` | not measured |
| `m4sv-tmpmark` | C/Expr | TmpFp: a value through a temporary is not marked | C/SemTestsStructAbi `cond_tmp_branch` | not measured |
| `m4sv-volin-unnamed` | C/Value | VolIn: an unnamed volatile bit-field counts | C/SemTestsStructAbi `unnamed_vol_novol` | not measured |
| `m4sv-covers-unnamed` | C/Layout | memberCovers: an unnamed bit-field covers the bytes of its bits | C/SemTestsStructAbi `pad_at_unnamed_bitfield` | not measured |
| `m4sv-initaggub-void` | C/Step | Step.initAggUB: the missing value into an unlaid-out structure is stuck | C/SemTestsStructAbi `init_enum_missing_wrong` | not measured |
| `m4sv-extret-step-unit` | C/Step | Step.extRet: unit 0's table | C/SemTestsStructAbi `extRet_agg_step` | not measured |
| `m4sv-missingagg-size` | C/Step | ToAbiRet.missingAgg: any number of bytes | C/SemTestsStructAbi `toAbiRet_missing_agg` | not measured |
| `m4sv-initagg-store` | C/Mem | InitAgg: stores nothing | C/SemTestsStructAbi `bind_agg_param` | not measured |

## Byte accesses through a member

`Touch.repr`, `lvRepr`, `elemRepr`, `arrRepr` and `qualOnlyPtrConv` (`C/Expr.lean`), with `AsmItem.repr` (`C/Asm.lean`), recorded by every
access rule and used by `Touch.Same`; checked by
`C/SemTestsCharMember.lean` (docs/C-SEMANTICS.md, *Byte accesses through
a member*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cm-same-repr` | C/Expr | Touch.Same: any byte access overlapping a wider one is to the same scalar, so ((g.i = 2) != 0) + g.c is undefined | C/SemTestsCharMember `member_byte_read_step` | not measured |
| `cm-same-repr-left` | C/Expr | Touch.Same: a byte write through a member conflicts with an overlapping wider read | C/SemTestsCharMember `member_byte_write_step` | not measured |
| `cm-lvrepr-member` | C/Expr | lvRepr: a member access may be to a representation | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-lvrepr-var` | C/Expr | lvRepr: a variable may be accessed as a representation | C/SemTestsVolatile `vol_read_stored_value` | not measured |
| `cm-lvrepr-deref` | C/Expr | lvRepr: no dereference is a representation access, so *(unsigned char *)&g.i is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-elemrepr-addrof` | C/Expr | elemRepr: *&g.c may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-assign-clash-repr` | C/Expr | Red.assign: the store's clash check treats a byte member as a possible representation access | C/SemTestsCharMember `assign_member_over_wide_ok` | not measured |
| `cm-elemrepr-cond` | C/Expr | elemRepr: an element through a conditional of member arrays may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-elemrepr-cond-both` | C/Expr | elemRepr: a conditional is a member access if one of its arms is | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-incdec-repr` | C/Expr | Red.incDec: the read and write are recorded as member accesses whatever the lvalue | C/SemTestsCharMember `incdec_deref_touch` | not measured |
| `cm-elemrepr-decay` | C/Expr | elemRepr: *g.b, the first element of a member array, may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-elemrepr-index` | C/Expr | elemRepr: an indexed element of a member array may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-elemrepr-default` | C/Expr | elemRepr: a dereferenced pointer that is not into a declared object is a member access | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-arrrepr-decay` | C/Expr | arrRepr: an element at an index into a member array may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-arrrepr-index` | C/Expr | arrRepr: an element at two indices into a member array may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-arrrepr-cond` | C/Expr | arrRepr: an index added to a conditional of member arrays may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-arrrepr-cond-both` | C/Expr | arrRepr: a conditional is into a member array if one of its arms is | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-arrrepr-default` | C/Expr | arrRepr: an index added to the address of a scalar member (&g.c + 1) stays a member access | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-compound-repr` | C/Expr | Red.compound: the implicit read is checked as a member access whatever the lvalue | C/SemTestsCharMember `compound_repr_over_wide_ub` | not measured |
| `cm-elemrepr-qualconv` | C/Expr | elemRepr: a qualifier-only pointer conversion of &g.b[1] may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-elemrepr-anyconv` | C/Expr | elemRepr: any pointer conversion of a member's address keeps it a member access | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-arrrepr-qualconv` | C/Expr | arrRepr: an index added to a qualifier-only conversion of a member array may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-arrrepr-anyconv` | C/Expr | arrRepr: an index added to any pointer conversion of a member array keeps it a member access | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-arrrepr-addrof` | C/Expr | arrRepr: an index added to &g.b[0] may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-qualonly-any` | C/Expr | qualOnlyPtrConv: every conversion between pointers to integer types changes only qualifiers | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-volrmw-compound-repr` | C/VolRMW | VolRMW.compound: the implicit read is checked as a member access whatever the lvalue | C/SemTestsCharMember `vol_compound_repr_over_wide_ub` | not measured |
| `cm-elemrepr-zero` | C/Expr | elemRepr: *(&g.c + 0) may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-compound-result-repr` | C/Expr | Red.compound: the read and write in the result are recorded as member accesses whatever the lvalue | C/SemTestsCharMember `compound_deref_touch` | not measured |
| `cm-volstep-load-repr` | C/Step | VolStep.load: the volatile read is recorded as a member access whatever its lvalue | C/SemTestsCharMember `vol_deref_load_touch` | not measured |
| `cm-volstep-store-repr` | C/Step | VolStep.store: the volatile store is recorded as a member access whatever its lvalue | C/SemTestsCharMember `vol_deref_store_touch` | not measured |
| `cm-fcompound-result-repr` | C/Expr | Red.fcompound: the read and write in the result are recorded as member accesses whatever the lvalue | C/SemTestsCharMember `fcompound_deref_touch` | not measured |
| `cm-asm-repr` | C/Asm | asmItems: every output operand is recorded as a possible representation access | C/SemTestsAsm `asm_rw_read_conflict_ub` | not measured |
| `cm-elemrepr-comma` | C/Expr | elemRepr: a byte member reached through a comma expression may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-arrrepr-comma` | C/Expr | arrRepr: an index added to a comma expression yielding a member array may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `op-asm-rooted` | C/Asm | asmItems: every output operand is recorded as rooted, so its touches are never opaque | C/SemTestsOpaque `asm_items_rooted` | not measured |
| `op-asm-kind` | C/Asm | asmKindAt: an operand that is not rooted is touched plainly on shared bytes | C/SemTestsOpaque `asm_deref_opaque` | not measured |
| `cm-asm-repr-false` | C/Asm | asmItems: no output operand is recorded as a possible representation access | C/SemTestsCharMember `asm_rw_byte_repr_conflict_ub` | not measured |
| `cm-compound-read-flagged` | C/Expr | Red.compound: the implicit read is checked as a possible representation access whatever the lvalue | C/SemTestsCharMember `compound_member_over_wide_step` | not measured |
| `cm-load-repr` | C/Expr | Red.load: the read is recorded as a member access whatever its lvalue | C/SemTestsCharMember `load_deref_touch` | not measured |
| `cm-load-clash-repr` | C/Expr | Red.load: the read checked against the designator's side effects is a member access whatever its lvalue, so ((unsigned char *)&x)[x++] is defined | C/SemTestsLoadClash `load_byte_clash_ub` | not measured |
| `cm-volrmw-result-repr` | C/VolRMW | VolRMW.compound: the update's read and write are recorded as member accesses whatever the lvalue | C/SemTestsCharMember `vol_compound_deref_touch` | not measured |
| `cm-load-clash-member` | C/Expr | Red.load: the read checked against the designator's side effects is a representation access whatever its lvalue, so g.b[g.i++] is undefined | C/SemTestsCharMember `load_member_pending_wide_ok` | not measured |
| `cm-volstep-load-clash-repr` | C/Step | VolStep.load: the read checked against the designator's side effects is a member access whatever its lvalue | C/SemTestsCharMember `vol_deref_clash_ub` | not measured |
| `cm-volstep-store-clash-repr` | C/Step | VolStep.store: the store checked against the operands' side effects is a member access whatever its lvalue | C/SemTestsCharMember `vol_deref_clash_ub` | not measured |
| `cm-assign-result-member` | C/Expr | Red.assign: the store is recorded as a member access whatever its lvalue, so (g.i = 1) + (*q = 5) is defined | C/SemTestsCharMember `assign_deref_conflicts` | not measured |
| `cm-volrmw-incdec-result-repr` | C/VolRMW | VolRMW.incDec: the increment's read and write are recorded as member accesses whatever the lvalue, so (*q)++ + g.i is defined | C/SemTestsCharMember `vol_incdec_deref_touch` | not measured |
| `cm-member-cast-none` | C/Expr | lvRepr: a member access is never a representation access, so ((union u *)&g.i)->c is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `mr-exempt-none` | C/Expr | MemberRepr: no member path is exempt, so ((union u *)&g.i)->c in a declared union u is a representation access | C/SemTestsMemberRepr `backcast_member_repr` (intended; not run) | not measured |
| `mr-leaf-none` | C/Expr | pathAt: no path ends at a scalar, so ((union u *)&g.i)->c in a declared union u is a representation access | C/SemTestsMemberRepr `backcast_member_repr` (intended; not run) | not measured |
| `mr-untyped-flag` | C/Expr | MemberRepr: a member path in storage with no declared type keeps lvRepr's flag | C/SemTestsMemberRepr `untyped_member_repr` (intended; not run) | not measured |
| `mr-addr-ptradd` | C/Expr | addrPath: an index on a member array's decay is no step, so the expat shape ((const struct ne *)enc)->type[i] is a representation access | C/SemTestsMemberRepr `expat_member_repr` (intended; not run) | not measured |
| `mr-root-any` | C/Expr | MemberRepr: the declared type need not be the path's composite, so ((union q *)&g2.i)->d in a declared union w is a member access | C/SemTestsMemberRepr `other_union_repr` (intended; not run) | not measured |
| `mr-size-pin` | C/Expr | MemberRepr: the block need not have its declared type's size, so ((union u *)&g.i)->c in an 8-byte block is a member access | C/SemTestsMemberRepr `oversized_block_repr` (intended; not run) | not measured |
| `mr-one-index` | C/Expr | MemberRepr: a path may have two element steps, so ((union m2 *)&g3.i)->a[0][2] at a[1][0]'s byte is a member access | C/SemTestsMemberRepr `two_index_repr` (intended; not run) | not measured |
| `mr-ptrroot-any` | C/Expr | ptrRoot: a pointer form it does not recognise (not a conversion, a load, an address or a decay) may start a path, so ((union u *)(&g.c + 2 - 2))->c is a member access | C/SemTestsMemberRepr `arith_root_repr` (intended; not run) | not measured |
| `mr-ptrroot-addr` | C/Expr | ptrRoot: the address of a flagged lvalue over a root base may start a path, so ((union w *)&((struct fake *)&g2.i)->first)->c is a member access | C/SemTestsMemberRepr `fake_root_repr` (intended; not run) | not measured |
| `mr-no-restart` | C/Expr | memberPath: a member access through a dereference starts a path anew after the inner path is rejected, so (((union z *)&k.i)->arr + 2 - 2)->b has a path | C/SemTestsMemberRepr `restart_after_index_path` (intended; not run) | not measured |
| `mr-leaf-off` | C/Expr | pathAt: the leaf does not check the offset, so the int member lvalue ((union u *)&g.i)->i is classified as a member access at the interior offset 1 | C/SemTestsMemberRepr `leaf_interior_repr` (intended; not run) | not measured |
| `mr-leaf-type` | C/Expr | pathAt: the leaf does not check the access's type, so a char access at the start of the int member i is a member access | C/SemTestsMemberRepr `leaf_type_repr` (intended; not run) | not measured |
| `mr-lvbase-deref` | C/Expr | lvBase: a member of any dereference is a root base, so ((union U5 *)&(&g5.s + 2 - 2)->b)->c is a member access | C/SemTestsMemberRepr `arith_addr_root_repr` (intended; not run) | not measured |
| `mr-ptrroot-decay-lvrepr` | C/Expr | ptrRoot: the decay of a flagged member over a root base may start a path, so ((union U5 *)((struct fake *)&g5.i)->a)->c is a member access | C/SemTestsMemberRepr `fake_decay_root_repr` (intended; not run) | not measured |
| `mr-zero-len` | C/Expr | ptrRoot: the decay of an array with no element may start a path, so ((union U0 *)&g0.a->b)->c through a zero-length g0.a is a member access | C/SemTestsMemberRepr `zero_len_addr_root_repr` (intended; not run) | not measured |
| `mr-index-nested` | C/Expr | addrPath: an index after an index is followed, so *(((union v *)&h.i)->s.a + 2 - 2) is a member access | C/SemTestsMemberRepr `nested_index_repr` (intended; not run) | not measured |
| `cm-memberbase-deref` | C/Expr | memberBaseCast: a member through a dereference is never through a converted pointer | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-memberbase-member` | C/Expr | memberBaseCast: a member of a member is not looked through, so ((struct s *)&g)->m.c is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-ptrcast-conv` | C/Expr | ptrCast: a pointer conversion to another type is not a cast | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-ptrcast-cond` | C/Expr | ptrCast: a conditional's second operand is not looked at | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-ptrcast-comma` | C/Expr | ptrCast: a comma expression is not looked through | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-ptrcast-add` | C/Expr | ptrCast: pointer arithmetic is not looked through | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-volstep-load-clash-member` | C/Step | VolStep.load: the read checked against the designator's side effects is a representation access whatever its lvalue | C/SemTestsCharMember `vol_member_pending_wide_ok` | not measured |
| `cm-volstep-store-clash-member` | C/Step | VolStep.store: the store checked against the operands' side effects is a representation access whatever its lvalue | C/SemTestsCharMember `vol_member_pending_wide_ok` | not measured |
| `cm-lvrepr-complit` | C/Expr | lvRepr: a compound literal may be accessed as a representation | C/SemTestsCompLit `lit_incr_defined` | not measured |
| `cm-bytewrites-repr` | C/Expr | byteWrites: a compound literal's zero or string writes are member accesses, so they do not meet a wider scalar | C/SemTestsCompLit `lit_zero_array_alias` | not measured |
| `cm-ptrcast-addrof` | C/Expr | ptrCast: an address is not looked through, so (&*(union u *)&x)->c is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-qualonly-composite` | C/Expr | qualOnlyPtrConv: a qualifier-only conversion of a union pointer changes the type, so ((const union u *)&g)->c is flagged | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-ptrcast-decay` | C/Expr | ptrCast: a decayed member array is not looked through, so ((struct t *)&x)->a[0].c is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-aggtouches-repr` | C/Expr | aggTouches: a whole structure or union access's bytes are member accesses, so a copy does not meet a wider member | C/SemTestsStructAbi `load_agg_touches` | not measured |
| `cm-aggbits-repr` | C/Expr | aggBits: a whole read's bits are not marked, so it does not meet a bit-field write | C/SemTestsCharMember `agg_bits_wide_field_conflict` | not measured |
| `cm-incdec-clash-member` | C/Expr | Red.incDec: the store checked against the designator's side effects is a representation access whatever its lvalue | C/SemTestsCharMember `incdec_member_pending_wide_ok` | not measured |
| `cm-incdec-clash-repr` | C/Expr | Red.incDec: the store checked against the designator's side effects is a member access whatever its lvalue | C/SemTestsCharMember `incdec_repr_pending_wide_ub` | not measured |
| `cm-ptrcast-assign` | C/Expr | ptrCast: an assignment's value is not looked through, so (p = (union u *)&x)->c is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-ptrcast-idcast` | C/Expr | ptrCast: an identity cast hides the conversion under it | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-elemrepr-idcast` | C/Expr | elemRepr: an identity cast of a member pointer may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-arrrepr-idcast` | C/Expr | arrRepr: an identity cast of a member array pointer may be a representation access | C/SemTestsCharMember `frontend_member_lvalues` | not measured |
| `cm-volrmw-incdec-clash-repr` | C/VolRMW | VolRMW.incDec: the store checked against the designator's side effects is a member access whatever its lvalue | C/SemTestsCharMember `vol_incdec_repr_pending_wide_ub` | not measured |
| `cm-ptrcast-inttoptr` | C/Expr | ptrCast: a pointer made from an integer is not a cast, so ((union u *)(unsigned long)&x)->c is a member | C/SemTestsCharMember `frontend_pointer_lvalues` | not measured |
| `cm-fcompound-read-member` | C/Expr | Red.fcompound: the implicit read is checked as a member access whatever the lvalue | C/SemTestsCharMember `fcompound_repr_pending_wide_ub` | not measured |
| `cm-fcompound-store-member` | C/Expr | Red.fcompound: the store is checked as a member access whatever the lvalue | C/SemTestsCharMember `fcompound_repr_pending_wide_ub` | not measured |
| `cm-volrmw-compound-read-flagged` | C/VolRMW | VolRMW.compound: the implicit read is checked as a representation access whatever the lvalue | C/SemTestsVolRMW `vol_add_events` | not measured |
| `cm-volrmw-incdec-clash-member` | C/VolRMW | VolRMW.incDec: the store is checked as a representation access whatever the lvalue | C/SemTestsCharMember `vol_member_update_pending_wide_ok` | not measured |
| `cm-assign-repr` | C/Expr | Red.assign: the store is recorded as a possible representation access whatever its lvalue | C/SemTestsCharMember `assign_member_touch` | not measured |
| `cm-bftouch-repr` | C/Expr | bfTouch: a bit-field's bits are a representation access, so a one-bit field inside an overlapping one of a union conflicts | C/SemTestsCharMember `bf_union_overlap_members_defined` | not measured |

## Floats PR 3b-1 (the floats slice's flag on the intake)

The intake of the language the compiler accepts is pinned to the
floats slice since #692's S3b: `Slice.check := checkAt true`
(`VerifiedCCSpec/Frontend/Slice.lean`; docs/TRUST.md, *The floats
slice's flag*); before S3b it was `checkAt false`, and the pin mutants
went the other way. Run once at S3b: killed in its named test.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fl3b-slice-pin` | Frontend/Slice | check: the intake drops the floats slice (`checkAt false`), so a `double` local is refused | tests/lean/IntakeTests `float_unit_rejected` | the `ids?` `#guard`s on floating sources (the `floatsOnly` ones name the flag, so they do not read the pin) |
| `fl3b-typed-pin` | Frontend/Typed | Typed.check: the typing facts drop the floats slice (`checkAt false`), so a `double` result is refused | VerifiedCC/IR/Lc/LowerTests `typed_check_pin` | |
| `fl3b-fenv-pragma` | Frontend/Slice | fenvPragmas: with floats, a file-scope `#pragma STDC FENV_ACCESS` is not refused | tests/lean/IntakeTests `fenv_pragma_floats_rejected` | the `slice.fenv` `#guard`s |
| `fl3b-fltnode-comma` | Frontend/Typed | fltNode: a floating comma is taken for `node'`, which refuses it | VerifiedCC/IR/Lc/LowerTests `typed_flt_nodes` | |
| `fl3b-fltnode-tovoid` | Frontend/Typed | fltNode: a cast of a floating value to `void` is taken for `nodeF`, which refuses it | VerifiedCC/IR/Lc/LowerTests `typed_flt_nodes` | |

The last three come from Codex's first review of PR #200: the file-scope
`FENV_ACCESS` pragmas with floats (an implicit truth test in their scope
has no `fenvAccess` flag), and `Typed.expr`'s choice between `nodeF` and
`node'` by the node (`fltNode`), which checks each operand once instead
of twice. Run once: all killed in their named tests. Codex's second
review added `fl3b-fenv-words` (the pragma is recognised by the
frontend's words, whatever white space separates them;
`fl3b-fenv-pragma` got its new hunk) and `fl3b-typed-pin` (the typing
facts' pin, beside the intake's), run once with `fl3b-fenv-pragma`: all
killed. Its third added `fl3b-fenv-whole` (the second word whole) and
gave `fl3b-fenv-words` a new hunk; both run once and killed.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fl3b-fenv-words` | Frontend/Slice | isFenvAccess: the separators between the words are not skipped, so runs of spaces pass | tests/lean/IntakeTests `fenv_pragma_words` | |
| `fl3b-fenv-whole` | Frontend/Slice | isFenvAccess: a second word that only begins with `FENV_ACCESS` is taken for it | tests/lean/IntakeTests `fenv_pragma_words` | |
| `fl3b-fenv-vt-ff` | Frontend/Slice | pragmaSep: a vertical tab or form feed between the words is no separator (C17 6.4p3) | tests/lean/IntakeTests `fenv_pragma_words` | |

Codex's fourth review added `fl3b-fenv-vt-ff`, and found that the flag
had left 30 older mutations of `Slice.lean` and `Typed.lean` without a
unique hunk. Their hunks now name the flag-aware text, and the `false`
arm where the arms are split, so each still mutates the language the
compiler accepts: `typed1-void-cond`, `typed1-null-void`,
`typed1-funtype-proto`, `typed1-used-decl-slice`, `m4a-data-16`,
`m4a-const-range`, `m4-func-jumps`, `m4-dowhile-scalar`,
`m4-dowhile-body`, `m4-slice1-dowhile-cond`, `m4-slice1-for-step`,
`m4s-r2-init-dest`, `m4b-compound-bool`, `m4b-incdec-bool`,
`m4b-typed-tobool`, `m4-slice1-switch-body`, `m4-typed1-switch-int`,
`m4-typed1-switch-body`, `m4-typed1-label-body`, `m4-bi-slice1-args`,
`wt-slice1-discarded-stmt`, `wt-slice1-discarded-for`,
`wt-slice1-discarded-comma`, `m4-ovf-typed-mul-untyped`,
`m4s-rb-comp-do`, `m4s-rb-comp-for`, `m4s-rb69-comp-switch`,
`m4s-rb69-comp-case`, `m4s-rb69-comp-switch-ctl` and
`m4s-rb69-comp-label`. Run once with the three `isFenvAccess` mutations
(`-j 8`): all 33 killed in their named tests.

## The home unit of an external definition (semantics first)

The environment's definition of a function is read in the composite and
enumeration table of a home unit, chosen by the first call and recorded
with the calls in `Mem.extCalls` (`ExtDefOK`, `ExtDefAgrees`, `ExtCallOK`). Each mutant
was run once (`scripts/mutation_check.py`) and killed by the named test.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `extdef-decl-home` | C/Step | ExtDefOK: declarations compared in their own tables | C/SemTestsExtDef `ext_send_from_1` | not measured |
| `extdef-call-home` | C/Step | ExtCallOK: the call checked in the caller's table (since #1404 PR 2, `ext_bind_second_ub` is proved through `union_call_home0_ub`) | C/SemTestsExtDef `union_call_home0_ub` | not measured |
| `extdef-agree-home` | C/Step | ExtDefAgrees: a later call may choose another home than the first call's (since #1404 PR 2; the test was `ext_bind_second_ub`, which the re-check of the recorded calls now also gives; `ext_home_pinned` is its instance) | C/SemTestsExtDef `union_call_home0_ub` | not measured |
| `extdef-home-unit` | C/Step | ExtDefOK: the home need not be a unit | C/SemTestsExtDef `ext_def_home_in_units` | not measured |
| `extdef-contract-home` | C/Step | ExtDefOK: a contract's type read in any unit's table | C/SemTestsExtDef `ext_contract_home` | not measured |
| `extdef-byval-complete` | C/Step | ExtDefOK: by-value parameters need not be complete | C/SemTestsExtDef `ext_def_incomplete_param` | not measured |
| `extdef-ret-complete` | C/Step | ExtDefOK: a structure or union result need not be complete | C/SemTestsExtDef `ext_def_incomplete_ret` | not measured |
| `extdef-enum-complete` | C/Step | byValComplete: an enumerated type need not be complete | C/SemTestsExtDef `ext_def_incomplete_enum` | not measured |

## Re-choosing the definition at each call (#1404 PR 2)

Without a contract type each call chooses the definition's type again,
and it must match every earlier call, which `Mem.extCalls` records
(`ExtDefAgrees`, docs/C-SEMANTICS.md c17-1356-1). Registered on the PR:
`tests/mutation_check_test.py` checks that each hunk applies exactly
once.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ext-recheck-home-only` | C/Step | ExtDefAgrees: only the home is kept, the earlier calls are not checked against the definition | C/SemTestsR4 `ext_def_fixed` | not measured |
| `ext-record-latest-only` | C/Step | Mem.recordExt: a call replaces the earlier calls, so only the latest is checked | C/SemTestsExtDef `ext_later_incompatible` | not measured |
| `ext-recheck-no-exc` | C/Step | ExtDefAgrees: an earlier call without a prototype is re-checked without 6.5.2.2p6's exceptions | C/SemTestsExtDef `ext_unproto_arg_both` | not measured |
| `ext-recheck-knr-only` | C/Step | ExtDefAgrees: an earlier call is re-checked with the chosen definition's `knr` alone, not the exceptions every call without a contract type takes | C/SemTestsExtDef `ext_unproto_arg_both` | not measured |

## Function pointers to types without a prototype (fn-ptr F3e, #1356)

Registered on the PR: `scripts/mutation_check_test.py` checks that each
hunk applies exactly once. `extcall-exc-always`,
`extcall-exc-untyped-only`, `unproto-decl-addr-ok` and
`unproto-callee-unwalked` were run once on the PR
(`scripts/mutation_check.py -j 4`, without the artifact cache): 4/4 killed by their named tests. The other kills have not been run (the
merge policy runs mutations weekly on the hosted runner, never on the
merge path), so for them each "Killed by" entry is the test the mutant
is meant to fail, not a verified kill.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `unproto-ptr-params` | Frontend/Slice | CType.slice?: a pointer to a function type without a prototype that lists parameter types is a slice type | tests/lean/IntakeTests `unproto_ptr_slice` | not measured |
| `unproto-ind-fnptr-arg` | Frontend/Slice | unprotoPtrArg: a call without a prototype through a pointer may pass a pointer to a function | tests/lean/IntakeTests `unproto_indirect_checked` | not measured |
| `unproto-ind-any-arg` | Frontend/Slice | unprotoIndirectOk: a call without a prototype through a pointer may pass any argument | tests/lean/IntakeTests `unproto_indirect_checked` | not measured |
| `unproto-ind-unbounded` | Frontend/Slice | unprotoIndirectOk: a call without a prototype through a pointer may pass more than `maxCallArgs` arguments | tests/lean/IntakeTests `unproto_indirect_checked` | not measured |
| `twin-untagged-offsets` | Frontend/Slice | compKeys: untagged twin candidates are compared by member offsets, so an `__attribute__((packed))` copy is no twin (#1404; killed once on PR 1, `-j 4`, without the artifact cache) | tests/lean/IntakeTests `fnptr_twin_offsets` | not measured |
| `unproto-ind-params` | Frontend/Slice | unprotoCallOk: a call through a pointer to a type without a prototype is accepted whatever its arguments | tests/lean/IntakeTests `unproto_indirect_checked` | not measured |
| `proto-params-unchecked` | Frontend/Slice | checkProtoParams: a definition's parameter may have another slice type than its function type's | tests/lean/IntakeTests `unproto_param_merge_checked` | not measured |
| `proto-params-exempt-all` | Frontend/Slice | checkProtoParams: the declared-side exemption replaced by `true`, so every pair is exempt | tests/lean/IntakeTests `unproto_param_merge_checked` | not measured |
| `c2c-proto-params-strict` | Frontend/Slice | `Slice.checkProtoParams`: compares the strict `slice?` views, so a merged parameter with only a volatile-aware view is exempt | tests/lean/IntakeTests `unproto_param_merge_checked_vol` | not measured |
| `unproto-call-twin-unchecked` | Frontend/Slice | callTwin?: the arguments' types of a call through a pointer to a function type without a prototype are not checked for twins | tests/lean/IntakeTests `fnptr_twin_unproto_call` | not measured |
| `unproto-ind-count-msg` | Frontend/Slice | checkUnprotoCall: a call through a pointer refused only for its number of arguments gets the type restriction's message | tests/lean/IntakeTests `unproto_indirect_count_msg` | not measured |
| `redecl-shape-params` | Frontend/Slice | checkRedeclShape: a definition's parameter may differ from its composite type's in having a prototype | tests/lean/IntakeTests `redecl_shape_checked` | not measured |
| `redecl-shape-result` | Frontend/Slice | checkRedeclShape: a definition returning a pointer to a function may have other declarations | tests/lean/IntakeTests `redecl_shape_checked` | not measured |
| `extcall-untyped-knr` | C/Step | ExtCallOK: without a contract type, a call is checked as for the old-style status the first call recorded, not as for an old-style definition | C/SemTestsExtDef `ext_knr_after_proto` | not measured |
| `unproto-decl-addr-ok` | Frontend/Slice | unprotoDeclAddr: the address of a function the unit only declares without a prototype is admitted (the merge with #1349) | tests/lean/IntakeTests `unproto_decl_addr_checked` | not measured |
| `unproto-callee-unwalked` | Frontend/Slice | compNode: the callee of a call that is not direct is not walked, so an address it takes is not checked | tests/lean/IntakeTests `unproto_callee_walked` | not measured |
| `extcall-exc-always` | C/Step | ExtCallOK: a call without a prototype always takes the old-style exceptions, also against an exact prototyped contract | C/SemTestsExtDef `ext_klen_exact_proto_refuses` | not measured |
| `extcall-exc-untyped-only` | C/Step | ExtCallOK: a call without a prototype takes the old-style exceptions only without a contract type, not for an exact old-style contract | C/SemTestsExtDef `ext_klen_exact_knr_takes` | not measured |

## Deferred stores and early reads

`Red.defer`, `Red.pendFire`, `Red.pendLift`, `Red.pendLiftSeqd`,
`Red.compoundRead`, `Red.compoundHeld`, `Red.compoundDrop`, `RedUB.held`,
`RedUB.earlyRead`, `heldRead` and the `pend` arm of
`RedInSlice`, and `litSlotsEarlyOk` (`C/Expr.lean`), `Plug2.pend` (`C/VolRMW.lean`), the
`RExpr.rmwOpen` premises of `Step.call`, `Step.callUB`, `Step.stmtExprS`,
`Step.stmtExprUB` and the atomic steps (`C/Step.lean`), with `liftThrough`, `liftSeqd`,
`seqRestEarlyOk` and `rmwNode` (`C/EvalOrder.lean`); checked by `C/SemTestsEvalOrder.lean`,
`C/SemTestsAtomics.lean` and `C/SemTestsVolRMW.lean`
(docs/C-SEMANTICS.md, *Deferred stores and early reads*). Each mutant
was run once (`scripts/mutation_check.py`) and killed by the named test.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `eo-defer-store` | C/Expr | Red.defer: the deferred store is made at once (the old bytes are not put back) | C/SemTestsEvalOrder `inc_defer` | not measured |
| `eo-pendfire-dead` | C/Expr | Red.pendFire: a pending store is made into a dead object | C/SemTestsEvalOrder `pend_fire_dead_ub` | not measured |
| `eo-pendlift-conv` | C/EvalOrder | liftThrough: a pending store is not lifted out of a conversion's operand, so a load waits for it | C/SemTestsEvalOrder `pend_lift_load` | not measured |
| `eo-pendliftseqd-comma` | C/EvalOrder | liftSeqd: a pending store is not lifted out of the comma's last operand | C/SemTestsEvalOrder `pend_lift_seqd` | not measured |
| `eo-compoundread-call` | C/Expr | Red.compoundRead: the early-read eligibility check (`RExpr.earlyOk true`) is bypassed, so a compound may read before a builtin in its right operand (the ready-call check stays) | C/SemTestsCompoundCall `popcount_after_seq_no_unmarked_step` | not measured |
| `eo-earlyok-src` | C/Expr | RExpr.earlyOk: an unevaluated operand counts as builtin- and call-free | C/SemTestsEvalOrder `compound_read_call_drop` | not measured |
| `eo-compoundheld-mem` | C/Expr | Red.compoundHeld: the compound's step is made on the current object, not the bytes read early | C/SemTestsEvalOrder `order_compound_early` | not measured |
| `eo-held-ub-mem` | C/Expr | RedUB.held: a compound with its read held is undefined as it would be on the current object | C/SemTestsEvalOrder `held_placement_ub` | not measured |
| `eo-inslice-pend` | C/Expr | RedInSlice: a pending store with no step is not a redex of the slice, so one to a dead object is stuck | C/SemTestsEvalOrder `pend_fire_dead_ub` | not measured |
| `eo-compoundread-noexpose` | C/Expr | Red.compoundRead: a read that would expose an object is made early, its exposure left to the compound | C/SemTestsEvalOrder `compound_read_expose_refused` | not measured |
| `eo-compoundread-wholeptr` | C/Expr | heldBytes: bytes read as a pointer are held early when they are an integer's | C/SemTestsEvalOrder `compound_read_ptr_ints_refused` | not measured |
| `eo-earlyok-lit` | C/EvalOrder | exprEarlyOk: a compound literal holds an early read back | C/SemTestsEvalOrder `compound_read_lit` | not measured |
| `eo-compounddrop` | C/Expr | Red.compoundDrop: giving up a held read keeps it | C/SemTestsEvalOrder `compound_read_call_drop` | not measured |
| `eo-compoundread-ready` | C/Expr | Red.compoundRead: a read is made with a call ready in the right operand, so it may alternate with compoundDrop | C/SemTestsEvalOrder `compound_read_call_drop` | not measured |
| `eo-stmtexpr-rmw` | C/Step | Step.stmtExprS: a statement expression starts while a read-modify-write is in progress | C/SemTestsCompLit `stmt_expr_rmw_blocked` | not measured |
| `eo-early-read-ub` | C/Expr | RedUB.earlyRead: an early read with no result is not undefined | C/SemTestsEvalOrder `early_read_dead_ub` | not measured |
| `eo-seqrest-earlyok` | C/EvalOrder | seqRestEarlyOk: a builtin or call in a sequenced operator's later operand is not counted | C/SemTestsEvalOrder `seq_rest_call` | not measured |
| `eo-rmwnode-incdec` | C/EvalOrder | rmwNode: `++`/`--` is no read-modify-write, so a call may start with its store pending | C/SemTestsEvalOrder `inc_defer` | not measured |
| `eo-call-rmw` | C/Step | Step.call: a call starts while a read-modify-write is in progress | C/SemTestsEvalOrder `order_call_rmw_blocked` | not measured |
| `eo-atomic-rmw` | C/Step | Step.atomic: an atomic operation runs while a read-modify-write is in progress | C/SemTestsAtomics `atomic_rmw_blocked` | not measured |
| `eo-atomicvol-rmw` | C/Step | Step.atomicVol: a volatile atomic access runs while a read-modify-write is in progress | C/SemTestsAtomics `atomic_vol_rmw_blocked` | not measured |
| `eo-atomicub-rmw` | C/Step | Step.atomicUB: an atomic operation with no step is undefined while a read-modify-write is in progress | C/SemTestsAtomics `atomic_ub_rmw_blocked` | not measured |
| `eo-atomicvolub-rmw` | C/Step | Step.atomicVolUB: a volatile atomic access with no step is undefined while a read-modify-write is in progress | C/SemTestsAtomics `atomic_vol_ub_rmw_blocked` | not measured |
| `eo-atomicubsome-rmw` | C/Step | Step.atomicUBSome: an undefined atomic operation is undefined while a read-modify-write is in progress | C/SemTestsAtomics `atomic_ub_some_rmw_blocked` | not measured |
| `eo-callub-rmw` | C/Step | Step.callUB: a call with no step is undefined while a read-modify-write is in progress | C/SemTestsAtomics `call_ub_rmw_blocked` | not measured |
| `eo-stmtexprub-rmw` | C/Step | Step.stmtExprUB: a statement expression that cannot start is undefined while a read-modify-write is in progress | C/SemTestsAtomics `stmt_expr_ub_rmw_blocked` | not measured |
| `eo-defer-commit` | C/Expr | Red.defer: a store through an unresolved ambiguous pointer is deferred, its choice made at once | C/SemTestsEvalOrder `defer_amb_refused` | not measured |
| `eo-litslots-held` | C/Expr | litSlotsEarlyOk: a held initialiser is looked into, so a read held over a literal waits for its done call | C/SemTestsEvalOrder `compound_read_lit_held` | not measured |
| `eo-plug2-pend` | C/VolRMW | Plug2.pend: a volatile read-modify-write steps under a pending store only if that store is a read-modify-write's | C/SemTestsVolRMW `vol_add_under_pend` | not measured |
| `eo-heldread` | C/Expr | heldRead: a held read is no read-modify-write in progress, so a call may start with it held | C/SemTestsEvalOrder `compound_read_call_drop` | not measured |

### Initialiser store order (C17 6.7.9p19, p23)

Every `Step.init*` rule of a declared object that writes a pending
initialisation step makes the first pending step's write only
(`Step.initAgg`'s whole-object prefill comes before the steps; a later value may be evaluated first, below), so the
order mutations make a rule take the last step instead (`c-r1-init-order`, `m4v-zero-order`, `io-string-order`);
`m4v-zero-split`,
`str-init-drop-siblings` and `bf-init-store` got new hunks. A compound
literal's evaluations are split from its writes: its value is evaluated
by `Red.litPick` (any pending store; one with the implicit conversion
as if by assignment only as the first pending step's, since #688), kept by `Red.litEval` and held by
`Red.litHold` (`litHold`: for every store of the same expression, a GNU
range's), and written in list order by `Red.litStore` and the others.
The literal mutations got hunks naming the slots, and `cl-agg-keep`,
`cl-eval-fp`, `cl-hold-range`, `cl-store-ub` and `cl-store-bf-ub` were
added. A compound literal's zero step over a structure or union is one step,
`Red.litZeroAgg` (was `litZeroSplit`, which split it into its parts'
steps through `zeroParts`, now gone): `cl-zero-split` got a new hunk,
`cl-zero-agg-foot` was added, and `cl-zero-parts` and
`cl-zero-parts-fam` were removed with `zeroParts`. The intake refuses designators that
put the list out of layout order when a value may have a side effect or
read an object (`Slice.checkInitOrder`: at first because the frontend's
steps were in layout order, until lean-c-frontend#166; it is kept as the
guard of the cases where GCC's order differs):
`s1-init-order`, `s1-init-order-pure`, `s1-init-order-adjacent`,
`s1-init-order-steps`, `s1-names-local-var` and `s1-names-local-comma`,
`s1-names-local-call` (`Expr.namesLocal`) and `s1-reads-nothing-float` were added. Removed with what they mutated: `m4v-init-order`,
`i123-mixed-store-order`, `i123-mixed-zero-order`,
`m4sv-initstore-volwrite-self` (the `VolWrite` premises), `m4sv-volwrite-agg`
(`VolWrite`), `str-volstep-string` (`volStep`), `sg-range-order`
(`stepsShareTemp`), `cl-start-fresh`, `cl-agg-fresh`, `cl-one-step-cover`,
`cl-one-step-string` (`oneStep`, the re-evaluation refusal) and
`cl-start-shared` (`SharedValue`). Run once with
`LAKE_ARTIFACT_CACHE=false -j 4`, with `m4v-zero-silent` and
`bf-init-zero` (whose rules changed, their hunks not): all killed in
their named tests.

A declared object's values are evaluated in any order (issue #688): any
store's value, the first's included, may be evaluated before the steps
ahead of it (one with the implicit conversion as if by assignment,
`convAtWrite`, only as the head step's; none while a GNU
range temporary's assignment is pending) (`Step.initEarly`, `Step.initSlotsEarly`) and held
(`Step.initHoldV`); the slots are then taken in list order, a pending
step as `initRest`'s first (`Step.initSlotsStep`), a held value written
(`Step.initSlotsHeld`, `Step.initSlotsHeldBF`), a zero step over an array
with volatile parts split in place (`Step.initSlotsSplit`); with no slot
left the initialisation is done (`Step.initSlotsNil`). The `io-early-*`,
`io-slots-*`, `io-hold-drop`, `io-held-void` and `io-heldbf-float`
mutations were added, one or more per rule. A value whose outermost node is the frontend's
implicit conversion as if by assignment (`convAtWrite`) is evaluated
early only as the head step, in a declaration
(`io-early-conv`, `io-slots-early-conv`) and in a compound literal
(`cl-pick-conv`, `cl-bf-pick-conv`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `io-string-order` | C/Step | Step.initString: the last pending step is taken, not the first (#175) | C/SemTestsStrings `init_string_before_store` | |
| `io-early-next` | C/Step | Step.initEarly: only a value in the first two remaining steps may be evaluated early, not one further on (6.7.9p23, #688) | C/SemTestsR1 `init_third_first` | |
| `io-early-rule` | C/Step | Step.initEarly: a value whose store has no destination (`a[9]` of `int a[4]`) is evaluated early | C/SemTestsR1 `init_early_needs_rule` | |
| `io-early-range` | C/Step | Step.initEarly: a value is evaluated early while the first step, which assigns a range temporary, is pending | C/SemTestsSmallGaps `range_temp_no_early` | |
| `io-early-head` | C/Step | Step.initEarly: the first step's value is not held before a later pending value is evaluated | C/SemTestsR1 `init_first_held` | |
| `io-slots-early-next` | C/Step | Step.initSlotsEarly: once a value is held, only a value in the first two slots may be evaluated early | C/SemTestsR1 `init_slots_early` | |
| `io-slots-early-head` | C/Step | Step.initSlotsEarly: the first slot's value is not held before a later pending value is evaluated | C/SemTestsR1 `init_slots_head_held` | |
| `io-early-conv` | C/Step | Step.initEarly: a value with the implicit conversion as if by assignment is evaluated behind an earlier pending write, where its conversion could fail before that write | C/SemTestsR1 `init_conv_waits` | |
| `io-slots-early-conv` | C/Step | Step.initSlotsEarly: a value with the implicit conversion as if by assignment is evaluated behind an earlier held value's pending write | C/SemTestsR1 `init_slots_conv_waits` | |
| `io-store-ok-vol` | C/InitOrder | VerifiedCC.C.InitStoreOK: a store into a subobject inside a volatile object is not evaluated early, though only a structure or union's write there has no rule | C/SemTestsStructAbi `init_vol_outer_member_early` | |
| `io-slots-split-drop` | C/Step | Step.initSlotsSplit: the slots after the split zero step are dropped | C/SemTestsMultidim `init_slots_split` | |
| `io-hold-drop` | C/Step | Step.initHoldV: the value evaluated early is dropped, not held in its slot | C/SemTestsR1 `init_hold_keeps` | |
| `io-slots-step-drop` | C/Step | Step.initSlotsStep: the slots after the first are dropped | C/SemTestsR1 `init_held_waits` | |
| `io-held-void` | C/Step | Step.initSlotsHeld: the held value is not the one stored | C/SemTestsR1 `init_held_store` | |
| `io-heldbf-float` | C/Step | Step.initSlotsHeldBF: a held bit-field value is written as a floating one | C/SemTestsBitfields `bf_held_store` | |
| `io-slots-nil` | C/Step | Step.initSlotsNil: the end of the slots is undefined | C/SemTestsR1 `init_slots_done` | |
| `cl-agg-keep` | C/Expr | Red.litStartAgg: a literal evaluated again zeroes the determinate bytes no step writes | C/SemTestsCompLit `lit_reeval_partial_starts` | |
| `cl-eval-fp` | C/Expr | Red.litEval: the footprint before the evaluation is dropped | C/SemTestsCompLit `lit_inits_no_conflict` | C/SemTestsCompLitBF `lit_bf_store_keeps_fp` |
| `cl-hold-range` | C/Expr | litHold: a value is held for no store | C/SemTestsCompLit `lit_range_once` | |
| `cl-store-ub` | C/Expr | RedUB.litStoreUB: a held value that cannot be stored is not undefined | C/SemTestsCompLit `lit_void_store_ub` | |
| `cl-store-bf-ub` | C/Expr | RedUB.litStoreBFUB: a held bit-field value that cannot be written is not undefined | C/SemTestsCompLitBF `lit_bf_void_ub` | |
| `cl-pick-conv` | C/Expr | Red.litPick: a value with the implicit conversion as if by assignment is picked behind an earlier pending write, where its conversion could fail before that write | C/SemTestsCompLit `lit_conv_waits` | |
| `cl-bf-pick-conv` | C/Expr | Red.litPickBF: a bit-field value with the implicit conversion as if by assignment is picked behind an earlier pending write | C/SemTestsCompLitBF `lit_bf_conv_waits` | |
| `s1-init-order` | Frontend/Slice | Slice.checkInitOrder: designators that put the list out of layout order, with a value that has a side effect or reads an object, are in the slice | tests/lean/IntakeTests `init_order_rejected` | the `slice.init-order` guards |
| `s1-init-order-pure` | Frontend/Slice | Slice.checkInitOrder: an out-of-order list of values that read nothing is refused | tests/lean/IntakeTests `init_order_rejected` | |
| `s1-init-order-adjacent` | Frontend/Slice | Slice.descentAt?: a position equal to the one before it is out of order | tests/lean/IntakeTests `init_order_rejected` | |
| `s1-init-order-steps` | Frontend/Slice | Slice.checkInitOrder: a value with a side effect naming the object, with a zero or string step, is in the slice | tests/lean/IntakeTests `init_order_names_rejected` | |
| `s1-reads-nothing-float` | Frontend/Slice | Slice.ExprNode.readsNothing: a floating constant is taken to read memory | tests/lean/IntakeTests `init_order_float_consts` | the floats-slice guards |
| `s1-names-local-var` | Frontend/Slice | Slice.Expr.mentionsLocal (Slice.ExprNode.namesLocal until #749 round 13): a local's name is not taken for the object being initialised | tests/lean/IntakeTests `init_order_names_rejected` | |
| `s1-names-local-call` | Frontend/Slice | Slice.ExprNode.anyKid (Slice.ExprNode.namesLocal until #749 round 13): a call's arguments are not looked at | tests/lean/IntakeTests `init_order_names_rejected` | the `set(&s.a.x)` guard |
| `s1-names-local-comma` | Frontend/Slice | Slice.ExprNode.anyKid (Slice.ExprNode.namesLocal until #749 round 13): the operands of a binary operator, a comma among them, are not looked at | tests/lean/IntakeTests `init_order_names_rejected` | |
| `cl-zero-agg-foot` | C/Expr | Red.litZeroAgg: the zero step of a structure or union leaves its writes out of the footprint | C/SemTestsCompLit `lit_zero_split` | |

### The lean-c-frontend 521a0a90 repin

The frontend now gives an initialiser's steps in list order
(lean-c-frontend#166), where the pinned GCC uses layout order in these
examples (decision 43), so `Slice.checkInitOrder` sorts the stores into layout order
(`layoutStores`, by `pathLayoutLE`) before looking for a descent. On a
list with no hoisted value it refuses exactly what it refused before. It
no longer keeps `init-hoisted.c` refused on its own: `Slice.checkHoisted`
does (below). `s1-init-order-no-sort`,
`s1-path-layout-head` and `s1-path-layout-rest` were added, killed by
`init_order_list_steps`, and `s1-init-order` and
`s1-init-order-adjacent` (hunks unchanged) were run again
(`s1-init-order-pure` got a new hunk in round 2, below). The frontend
evaluates a value that names the object, in a store after the first
elaborated step (which may be an implicit zero), into a
temporary before the object's stores (`hoistSelfReads`), so
`Slice.checkHoisted` refuses such a value unless it is an address whose
evaluation cannot be undefined (`Expr.hoistSafe`, Codex round 6): `s1-hoisted-block`, `s1-hoisted-reads` and `s1-hoisted-names`
were added, killed by `init_hoisted_rejected`, and `s1-hoisted-unsafe-add`
in round 6, killed by `hoisted_unsafe_rejected`. Round 7: `&a[k]` is
accepted up to one past the end, as `a + k` is (6.5.3.2p3), and a
converted index only when the constant is in 0..127, which the conversions
`constIdx?` follows (not one to `_Bool`) keep (6.3.1.3p1;
`(unsigned int)(signed char)255` is refused): `s1-hoisted-idx-conv` and
`s1-hoisted-addr-one-past` were added, killed by
`hoisted_unsafe_rejected`. `entryVal` converts from the frontend's `_Atomic int` incoming
type of a K&R `_Atomic _Bool` parameter too: `atom-entry-atomic-incoming`
was added. Codex round 2: `layoutStores` is a natural merge sort
(`storeRuns`, `mergeStores`), so `s1-init-order-no-sort` got a new hunk
and `s1-store-runs` and `s1-merge-stable` were added; the read of a
hoisted temporary counts as the value it stands for (`Expr.initPure`):
`s1-init-pure-hoisted`, `s1-hoisted-read-volatile`, and a new hunk for
`s1-init-order-pure`; `prune` keeps the other `__asm__` names of a
symbol with their entry: `s1-prune-shared-globals`, `-strs` and
`-refs`; the compare-exchange with write-back has rules
(`AtomicStep.casOkWB`, `casFail` for either): `atom-casokwb-nowb` and
`atom-casfail-nowb` were added, and `atom-kids-cas`,
`atom-casok-expected` and `atom-casok-expected-val` got new hunks. A reference
through another name of a symbol `__asm__` labels share
(`VarRef.global _ (some n)`) is refused under `slice.asm-shared`
(`s1-asm-shared-forbidden`, `s1-asm-shared-node`,
`s1-asm-shared-callee`), and the frontend's three new VLA nodes under
`slice.vla` (`s1-vla-bound-expr`, `s1-vla-ptr-rmw`). The atomic nodes
gained `buffer` (and a compare-exchange `writeBack`), and the rules of
the C semantics match the forms with `buffer` false (the compare-exchange
rules cover either `writeBack`, `casOk` without it and `casOkWB` with it): `atom-nodein-vol-load`,
`atom-volredex`, `atom-volredex-store`, `atom-vol-load-addr`,
`atom-vol-store-read`, `atom-volstore-mem` and `atom-kids-cas` got
hunks with the `false` fields; `la-null-arr-type` and
`la-null-fun-decay` got hunks naming the entry's own name
(`.global s none`). Run once with `LAKE_ARTIFACT_CACHE=false -j 4`: all
killed in their named tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-init-order-no-sort` | Frontend/Slice | Slice.layoutStores: the stores are kept in list order, not sorted into layout order | tests/lean/IntakeTests `init_order_list_steps` | |
| `s1-path-layout-head` | Frontend/Slice | Slice.pathLayoutLE: an earlier first step does not put a path first | tests/lean/IntakeTests `init_order_list_steps` | |
| `s1-path-layout-rest` | Frontend/Slice | Slice.pathLayoutLE: the steps after an equal first step are not compared | tests/lean/IntakeTests `init_order_list_steps` | |
| `s1-store-runs` | Frontend/Slice | Slice.storeRuns: a store out of layout order continues the run | tests/lean/IntakeTests `init_order_list_steps` | |
| `s1-merge-stable` | Frontend/Slice | Slice.mergeStores: of two stores of one place, the later run's comes first | tests/lean/IntakeTests `init_order_list_steps` | |
| `s1-init-pure-hoisted` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-read-volatile` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-prune-shared-globals` | Frontend/Slice | Slice.prune: the other names of a removed object's symbol are kept | tests/lean/IntakeTests `prune_shared_names` | |
| `s1-prune-shared-strs` | Frontend/Slice | Slice.prune: the literals of a kept other name's inline body are removed | tests/lean/IntakeTests `prune_shared_names` | |
| `s1-prune-shared-refs` | Frontend/Slice | Slice.prune: what a kept other name's inline body refers to may be removed | tests/lean/IntakeTests `prune_shared_names` | |
| `atom-casokwb-nowb` | C/Atomic | AtomicStep.casOkWB: a compare-exchange with write-back that succeeds does not copy the old value into *expected | C/SemTestsAtomics `cas_writeback_provenance` | |
| `atom-casokwbback-none` | C/Atomic | AtomicUBSome.casOkWBBack: the premise that `*expected` cannot be written back is reversed (the rule then applies when the write-back can be made, not when it cannot) | C/SemTestsAtomics `cas_writeback_readonly_ub`, which proves `AtomicUBSome.casOkWBBack` of a read-only `*expected` directly | |
| `atom-casfail-nowb` | C/Atomic | AtomicStep.casFail: a failing compare-exchange with write-back has no step | C/SemTestsAtomics `cas_writeback_failure` | |
| `atom-entry-atomic-incoming` | C/Step | entryVal: an argument to a K&R atomic integer parameter whose incoming type is atomic (the frontend's, lean-c-frontend#143) is not converted | C/SemTestsAtomics `knr_atomic_bool_bind_atomic_incoming` | |
| `s1-hoisted-block` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-reads` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-unsafe-add` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-idx-conv` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-addr-one-past` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-names` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-hoisted-temp-only` | Frontend/Slice | retired (lean-c-frontend decision 56, lean-c-frontend#318): the frontend no longer hoists initialiser values into `__initv.N` temporaries, and `Slice.checkHoisted`, `Expr.hoistSafe`, `Expr.hoistedRead` and `isUserInitvName` are deleted | — | — |
| `s1-asm-shared-forbidden` | Frontend/Slice | Slice.ExprNode.forbidden?: a reference through another name of a shared symbol is not forbidden | tests/lean/IntakeTests `asm_shared_rejected` | |
| `s1-asm-shared-node` | Frontend/Slice | Slice.checkNode: a reference through another name of a shared symbol is in the slice | tests/lean/IntakeTests `asm_shared_rejected` | |
| `s1-asm-shared-callee` | Frontend/Slice | Slice.checkCallee: a call through another name of a shared symbol is in the slice | tests/lean/IntakeTests `asm_shared_rejected` | |
| `s1-vla-bound-expr` | Frontend/Slice | Slice.ExprNode.forbidden?: a variable length array bound in a type name is not forbidden | tests/lean/IntakeTests `vla_nodes_forbidden` | |
| `s1-vla-ptr-rmw` | Frontend/Slice | Slice.ExprNode.forbidden?: a compound assignment, '++' or '--' on a pointer to a variable length array is not forbidden | tests/lean/IntakeTests `vla_nodes_forbidden` | |
| `s1-sizeof-erased-vm` | Frontend/Slice | Slice.ExprNode.forbidden?: a sizeof or alignof marked erasedVM is not forbidden | tests/lean/IntakeTests `sizeof_alignof_erased_vm_rejected` | |
| `s1-memcpy-erased-vm` | Frontend/Slice | Slice.memcpyLen?: a sizeof marked erasedVM is a __builtin_memcpy size | tests/lean/IntakeTests `memcpy_size_erased_vm_rejected` | |
| `s1-memcpy-erased-vm-id` | Frontend/Slice | Slice.checkNode: a __builtin_memcpy size marked erasedVM is refused as slice.expr, not slice.vla | tests/lean/IntakeTests `memcpy_size_erased_vm_rejected` | |
| `s1-fn-type-quals` | Frontend/Slice | Slice.checkFunction: a function declared with a qualified function type is accepted | tests/lean/IntakeTests `function_type_quals_rejected` | |
| `vlab-ptrcast` | C/Expr | ptrCast: a pointer conversion under a VLA type name's bound (`vlaBoundExpr`) is not seen | C/SemTestsCharMember `vla_bound_transparent` | |
| `vlab-elemrepr` | C/Expr | elemRepr: a member's address under the bound is taken for a representation access | C/SemTestsCharMember `vla_bound_transparent` | |
| `vlab-arrrepr` | C/Expr | arrRepr: a pointer into a member array under the bound is taken for one into a representation | C/SemTestsCharMember `vla_bound_transparent` | |
| `vlab-lvthrough` | C/Expr | lvThrough: an address under the bound is not followed | C/SemTestsCharMember `vla_bound_transparent` | |
| `vlab-addrobj` | C/Expr | addrObjP: a copy through the bound designates nothing (Codex round 14) | C/SemTestsCharMember `vla_bound_addr` | |
| `vlab-ptrobj` | C/Expr | ptrObj: the object a pointer under the bound designates is lost | C/SemTestsCharMember `vla_bound_ptrObj` | |

## Bit-level footprints

A bit-field access's footprint is its own bits (`bfTouch`, `bfFoot`), a
member access, and a whole access to a structure or union reads or
writes every bit (`aggBits`, `aggBitWrites`). The mutants of the old
byte entries (`bf-foot-bytes`, `bf-foot-write`, `bf-clash-bytes`,
`cl-bf-full-bytes`, `cm-bfinitfoot-repr`, `cm-bffoot-repr`) are gone
with them; `cm-bftouch-repr` is inverted and `bf-touch-unit`
re-anchored. Each mutant below, with those two, was run once
(`scripts/mutation_check.py`, `-j 4`, without the artifact cache) and
killed by the named test.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `bfp-touch-bytes` | C/Expr | bfTouch: the field's bits are numbered as bytes, so a character access to its byte conflicts | VerifiedCC/C/SemTestsBitfields `bf_conflicts` | not measured |
| `bfp-foot-read` | C/Expr | bfFoot: a store's footprint is a read, so two unsequenced stores to the field do not conflict | VerifiedCC/C/SemTestsBitfields `bf_conflicts` | not measured |
| `bfp-initfoot-read` | C/Expr | bfInitFoot: a literal's bit-field initialisation is a read, so a read of the field through an earlier instance does not conflict | VerifiedCC/C/SemTestsCompLitBF `lit_bf_settled` | not measured |
| `bfp-aggbitwrites-read` | C/Expr | aggBitWrites: a whole write's bits are reads, so it does not conflict with a read of a bit-field member | VerifiedCC/C/SemTestsBitFoot `agg_bf_conflict` | not measured |
| `bfp-assignagg-nobits` | C/Expr | Red.assignAgg: the footprint has no bit writes, so a whole store does not conflict with a bit-field read | VerifiedCC/C/SemTestsStructAbi `assign_agg_stores` | not measured |

## Enumerated types: conversions (semantics first)

Mutations of the readings of an enumerated type's integer kind in the
conversions of docs/C-SEMANTICS.md, *Conversions*, *Enumerated types
(`intKindIn`)* (`Conv`, `ConvInSlice`, `IsScalar`, `IsInt64`,
`Conv.toBoolEnum`, `Conv.ptrToBool`, `RedUB.ptrToIntRange`), each killed
by a definitions-only test of `VerifiedCC/C/SemTestsEnumConv.lean` (two
of `VerifiedCC/C/SemTestsComplex.lean`). They replace the mutations of
the retired *Enumerated types and the floating types* rules (`ef-*`,
`cx-enum-to-cplx`, `cx-cplx-to-enum`), whose `EnumFloat.lean`,
`Red.convEnumFlt` and `RedUB.enumFlt` are gone. The table lists the
coverage: `wideToCplx`, `cplxToWide` and `IsWideInt` have no
enumerated-type mutant yet (#1354). Each was run
(`scripts/mutation_check.py -j 4`, without Lake's artifact cache) and
killed in its named test; `en-boolenum-any` first came out ELSEWHERE,
its named test being the wrong theorem, and was killed after the test
was corrected to `flt_to_enum_no_step_in`. The earlier mutations whose
text this stage changed were re-anchored and rerun (`flt-toint-bool`,
`flt-toint-kind`, `flt-slice-tobool`, `cx-slice-promote`,
`cx-slice-wide-src`, `cx-slice-wide-dst`, `cx-slice-bool`,
`sg-flt-towide-range`, `sg-slice-tobool-nullptr`), with
`tc-enum-int-incomplete` (on `enumKind` in `Layout.lean` since E1b),
rerun only. The
compiler's proofs were not run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `en-int-src` | C/Value | Conv.int: an enumerated source has no integer kind (as an integer type only) | C/SemTestsEnumConv `enum_to_int` | not measured |
| `en-int-dst` | C/Value | Conv.int: an enumerated destination has no integer kind (as an integer type only) | C/SemTestsEnumConv `penum_from_int` | not measured |
| `en-ptrtoint-dst` | C/Value | Conv.ptrToInt: no pointer converts to an enumerated type | C/SemTestsEnumConv `addr_to_penum` | not measured |
| `en-ptrtoint-range` | C/Expr | RedUB.ptrToIntRange: no range check to an enumerated type | C/SemTestsEnumConv `addr_to_penum_ub` | not measured |
| `en-ptrtobool-truth` | C/Value | Conv.ptrToBool: the negated truth value | C/SemTestsEnumConv `addr_to_benum` | not measured |
| `en-ptrrange-bool` | C/Expr | RedUB.ptrToIntRange: a pointer converted to a bool-backed enumerated type is range checked | C/SemTestsEnumConv `addr_to_benum_not_ub` | not measured |
| `en-inttoflt-src` | C/Value | Conv.intToFlt: an enumerated value has no conversion to a floating type | C/SemTestsEnumConv `enum_to_double` | not measured |
| `en-flttoint-dst` | C/Value | Conv.fltToInt: a floating value has no conversion to an enumerated type | C/SemTestsEnumConv `double_to_enum` | not measured |
| `en-widetoflt-src` | C/Value | Conv.wideToFlt: an enumerated value with a 128-bit compatible type has no floating conversion | C/SemTestsEnumConv `wenum_to_double` | not measured |
| `en-flttowide-dst` | C/Value | Conv.fltToWide: a floating value has no conversion to an enumerated type with a 128-bit compatible type | C/SemTestsEnumConv `double_to_wenum` | not measured |
| `en-inttocplx-src` | C/Value | Conv.intToCplx: an enumerated value has no conversion to a complex type | C/SemTestsComplex `enum_to_cplx` | not measured |
| `en-cplxtoint-dst` | C/Value | Conv.cplxToInt: a complex value has no conversion to an enumerated type | C/SemTestsComplex `cplx_to_enum` | not measured |
| `en-boolenum-truth` | C/Value | Conv.toBoolEnum: the negated truth value | C/SemTestsEnumConv `benum_from_double` | not measured |
| `en-boolenum-any` | C/Value | Conv.toBoolEnum: the truth value to any enumerated type, not only a bool-backed one | C/SemTestsEnumConv `flt_to_enum_no_step_in` | not measured |
| `en-slice-int` | C/Value | ConvInSlice: an integer conversion to or from an enumerated type is outside the slice | C/SemTestsEnumConv `int_enum_inSlice` | not measured |
| `en-slice-boolenum` | C/Value | ConvInSlice: a floating value to a bool-backed enumerated type is outside the slice | C/SemTestsEnumConv `benum_from_double_inSlice` | not measured |
| `en-scalar-enum` | C/Value | IsScalar: an enumerated type is not scalar, so its toBool is outside the slice | C/SemTestsEnumConv `enum_toBool_inSlice` | not measured |
| `en-scalar-incomplete` | C/Value | IsScalar: an incomplete enumerated type is scalar | C/SemTestsEnumConv `incomplete_toBool_not_inSlice` | not measured |
| `en-slice-ptrtoint` | C/Value | ConvInSlice: a pointer to an enumerated type's conversion is outside the slice | C/SemTestsEnumConv `ptr_enum_inSlice` | not measured |
| `en-slice-inttoptr` | C/Value | ConvInSlice: an enumerated value's conversion to a pointer is outside the slice | C/SemTestsEnumConv `ptr_enum_inSlice` | not measured |
| `en-int64-enum` | C/Value | IsInt64: an enumerated type is no integer type of at most 64 bits | C/SemTestsEnumConv `uenum_inSlice` | not measured |

## Enumerated types: accesses (ENUMS.md E2a)

Mutations of the accesses of an enumerated type (docs/C-SEMANTICS.md,
*Enumerated types*, *Accesses*): `chunkOf`'s enumerated arm,
`VolAbi.enum` and the enum table the volatile rules pass it, and the
readings of an lvalue's integer kind through `intKindIn` in `Red.incDec`,
`NodeInSlice`, `VolRMWRedex` and `VolRMW.incDec`. `VolAbi` now takes the
enum table, so the earlier mutations whose text names it were
re-anchored and rerun (`m4v-store-value`, `m4v-ptr-expose-init`,
`m4v-ptr-expose-load`, `m4v-ptr-expose-store`, `m4v-param-unrevealed`,
`flt-vol-bits`, `atom-initvol-nonatomic`, `ix-volrmw-compound-load`,
`ix-volrmw-incdec-load`, `ix-volrmwread-load`), each killed by its named
test. Each mutant below was run once (`scripts/mutation_check.py`,
`-j 4`, without the artifact cache) and killed by the named test. The compiler's proofs were not run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ea-chunk-enum` | C/Value | chunkOf: a complete enumerated type has no chunk (no access) | C/SemTestsEnumAccess `enum_load_steps` | not measured |
| `ea-chunk-bits` | C/Value | chunkOf: an enumerated type with a bit-precise compatible type has that type's integer chunk | C/SemTestsEnumAccess `access_bits_enum_none` | not measured |
| `ea-chunk-sign` | C/Value | chunkOf: an enumerated type's chunk is unsigned whatever its compatible type | C/SemTestsEnumAccess `senum_load_negative` | not measured |
| `ea-volabi-width` | C/Value | VolAbi.enum: an enumerated value's event is `int`'s width, not its compatible type's | C/SemTestsEnumAccess `vol_wenum_abi` | not measured |
| `ea-volabi-load-table` | C/Step | VolStep.load: the event's value is read with no enum table | C/SemTestsEnumAccess `vol_enum_read_event` | not measured |
| `ea-volabi-store-table` | C/Step | VolStep.store: the event's value is read with no enum table | C/SemTestsEnumAccess `vol_enum_store_event` | not measured |
| `ea-incdec-kind` | C/Expr | Red.incDec: the lvalue's kind is an integer type's only | C/SemTestsEnumAccess `enum_inc_steps` | not measured |
| `ea-slice-compound` | C/Expr | NodeInSlice compoundAssign: an enumerated lvalue is outside the integer domain | C/SemTestsEnumAccess `enum_compound_inSlice` | not measured |
| `ea-slice-incdec` | C/Expr | NodeInSlice incDec: an enumerated lvalue is outside the integer domain | C/SemTestsEnumAccess `enum_incDec_inSlice` | not measured |
| `ea-slice-intptradd` | C/Expr | NodeInSlice intPtrAddAssign: an enumerated lvalue is in GNU `i += p`'s domain (GCC rejects `e += p`) | C/SemTestsEnumAccess `enum_intPtrAdd_not_inSlice` | not measured |
| `ea-intptradd-int` | C/Expr | Red.intPtrAdd: an enumerated lvalue's `e += p` steps | C/SemTestsEnumAccess `enum_intPtrAdd_no_step` | not measured |
| `ea-rmw-redex` | C/VolRMW | VolRMWRedex: a volatile enumerated lvalue's `++` is no read-modify-write | C/SemTestsEnumAccess `vol_enum_rmw_redex` | not measured |
| `ea-rmw-compound-table` | C/VolRMW | VolRMW.compound: the read's event is made with no enum table | C/SemTestsEnumAccess `vol_senum_add_events` | not measured |
| `ea-rmw-incdec` | C/VolRMW | VolRMW.incDec: a volatile enumerated lvalue has no read-modify-write | C/SemTestsEnumAsm `vol_enum_postinc_events` | not measured |

## Enums E3-i: intake of enumerated objects

Mutations of the intake's admission of enumerated objects
(docs/design/ENUMS.md E3-i; `Slice.enumSliceKind?`, the enumerated arms
of `CType.slice?` and `sliceV?`, `memberEnumOk`, `checkGlobalEnumStr`)
and of the refusals that stay until E3b, E5 or a later item
(`CType.enumHeld` in `enumPtrCompat`, `checkConv`'s variadic promotion,
the pointer subtraction's integer type and the computation types of
`node'`), and of the link gate's
member walk (`CLinkCheck.enumWalk`, the one-walk form of `enumOK` that
`enumUnitsOK` runs). Each is killed by a named test of
tests/lean/IntakeTests.lean (the `ei_*` theorems) or, for the link gate,
tests/lean/DriverTests.lean. Each mutant below was run once
(`scripts/mutation_check.py`, `-j 4`, without the artifact cache) and
killed by the named test. The compiler's proofs were not run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ei-slice-arm` | Frontend/Slice | CType.slice?: an enumerated type has no slice type | IntakeTests `ei_enum_object_admitted` | not measured |
| `ei-sliceV-arm` | Frontend/Slice | CType.sliceV?: an enumerated type has no slice type at the volatile views | IntakeTests `ei_typed_enum_object_admitted` | not measured |
| `ei-held-ptr` | Frontend/Slice | CType.enumHeld: a pointer to an enumerated type holds none (`enumPtrCompat` admits `enum E **` for `unsigned **`) | IntakeTests `ei_enum_ptr_compat_deep` | not measured |
| `ei-held-arr` | Frontend/Slice | CType.enumHeld: an array of an enumerated type holds none (`enumPtrCompat` admits `enum E (*)[3]` for `unsigned (*)[3]`) | IntakeTests `ei_enum_ptr_compat_deep` | not measured |
| `ei-typed-compound` | Frontend/Typed | node': a compound assignment computed in an enumerated type is typed | IntakeTests `ei_typed_enum_compute_refused` | not measured |
| `ei-typed-incdec` | Frontend/Typed | node': `++`/`--` computed in an enumerated type is typed | IntakeTests `ei_typed_enum_compute_refused` | not measured |
| `ei-conv-vararg` | Frontend/Slice | checkConv: the default argument promotion of an enumerated value is in (since E5b inverted: it is refused, `ei_enum_vararg_admitted`) | IntakeTests `ei_enum_vararg_refused` | not measured |
| `ei-member` | Frontend/Slice | memberEnumOk: every enumerated member is of the slice | IntakeTests `ei_member_boolenum_refused` | not measured |
| `ei-global-wstr` | Frontend/Slice | checkGlobalEnumStr: a static enumerated array initialised from a wide string is in (c17-139) | IntakeTests `ei_static_enum_wstr_refused` | not measured |
| `ei-ptrdiff-slice` | Frontend/Slice | checkExpr: a pointer subtraction of an enumerated type is in | IntakeTests `ei_ptr_diff_enum_refused` | not measured |
| `ei-ptrdiff-typed` | Frontend/Typed | node': a pointer subtraction of an enumerated type is typed | IntakeTests `ei_ptr_diff_enum_refused` | not measured |
| `ei-link-enumok` | Driver/CLinkCheck | enumWalk (enumUnitsOK): no linked declaration is refused for an enumerated member outside the slice | DriverTests `link_enum_unused` | not measured |
| `ei-ptrcompat-slice` | Frontend/Slice | checkNode (`.conv`): an implicit pointer conversion between pointers to types compatible only through an enumerated type (`enumPtrCompat`) is in | IntakeTests `ei_enum_ptr_compat_refused` | not measured |
| `ei-ptrcompat-typed` | Frontend/Typed | node' (ordinary `pointerToPointer` arm): that implicit conversion is typed | IntakeTests `ei_typed_enum_ptr_compat_refused` | not measured |
| `ei-ptrcompat-typed-vla` | Frontend/Typed | node' (variably modified `pointerToPointer` arm): that implicit conversion is typed at `vla := true` | IntakeTests `ei_typed_enum_ptr_compat_refused` | not measured |
| `ei-cHasInt-enum` | Driver/BoolInit | cHasInt: an enumerated object is not scanned for an erased initialiser reference | DriverTests `bool_init_enum_objects` | not measured |

Re-anchor note (E3-i): E3-i passes the enum table (`es`) through the intake, adds `CType.slice?`'s enumerated arm and replaces the members' `hasEnum` test by `memberEnumOk`, so these earlier mutants were re-anchored to the current text, with the same condition dropped or flipped at the same site: `agg-b-typed-node`, `aos2-decay-row`, `c2-pun2-byte`, `c2c-fnptr-paramv-plain`, `c2c-proto-params-strict`, `c2c-slice-access-size-vol`, `c2c-slice-voidarith-strict`, `c2c-slice-volrest-global`, `c2c-slice-volrest-local`, `c2c-typed-addrof`, `c2c-typed-ptrint`, `c2c-typed-ptrptr-vla-void`, `cfr-link-unmodelled-reach`, `cfr-slice-identity-cast`, `cfr-slice-identity-cast-compat`, `cfr-slice-identity-cast-kind`, `cfr-slice-identity-cast-ptr`, `cfr-slice-identity-cast-same`, `fnptr-addr-type`, `fnptr-callee-va`, `fnptr-param-plain`, `fnptr-va-part`, `knr-param-erase`, `m4-bi-scoped1-builtin`, `m4-bi-slice1-args`, `m4-dowhile-body`, `m4-dowhile-body-flt`, `m4-dowhile-scalar`, `m4-dowhile-scalar-flt`, `m4-for-scalar`, `m4-for-scalar-flt`, `m4-mc-slice-len`, `m4-ovf-typed-target`, `m4-scoped1-case-body`, `m4-scoped1-dowhile-body`, `m4-scoped1-dowhile-cond`, `m4-scoped1-for-cond`, `m4-scoped1-label-body`, `m4-scoped1-switch-cond`, `m4-typed1-case-fits`, `m4-typed1-switch-int`, `m440b-tcin-inttoptr`, `m4a-cmp-int`, `m4a-const-range`, `m4a-ptradd-size`, `m4a-ptrconv-ints`, `m4a-right-operand`, `m4b-boolparam`, `m4b-compound-bool`, `m4b-incdec-bool`, `m4b-tobool-any`, `m4b-typed-tobool`, `m4s-r2-init-dest`, `m4s-r2-init-dest-obj`, `m4s-r2-member-enum`, `m4s-r3-enum-reach-unit`, `m72-union-addr-confined-addrlocals`, `m72-union-addr-confined-write`, `m72-union-unseq-root`, `mdc-decay-any`, `mdc-elem-quals`, `mdc-elem-zero`, `mdc-object-count`, `mdc-object-depth`, `mdc-ptr-target`, `p361-widechunk-off`, `proto-params-exempt-all`, `proto-params-unchecked`, `ptrdiff-void-refused`, `s1-memcpy-erased-vm`, `slice-notbool-vol`, `slice-sliceV-fnptr`, `typed-addrof-fn`, `typed-fcompound-int-control`, `typed-fnptr-callee`, `typed-isptr-fn`, `typed-ptrdiff-positive`, `typed-ptrdiff-result`, `typed-ptrptr-fn`, `typed-vol-compound-rmw`, `typed-vol-fcompound-strict`, `typed-vol-incdec-rmw`, `typed-vol-ptrincdec-rmw`, `typed1-compound-conv`, `typed1-funtype-proto`, `typed1-null-void`, `typed1-used-decl-slice`, `typed1-void-comma`, `typed1-void-cond`, `va-call-double-flag`, `va-def-unproto-typed`, `vp-align-restored`, `vp-condarms-addrderef`, `vp-condarms-arrmode`, `vp-condarms-convin`, `vp-condarms-convin-identity`, `vp-condarms-convin-null`, `vp-condarms-deep`, `vp-condarms-lvmember`, `vp-condarms-memberaddr`, `vp-condarms-memberdecay`, `vp-condarms-mixedaddrderef`, `vp-condarms-mixedaddzero`, `vp-condarms-nested`, `vp-condarms-off`, `vp-condarms-paststart`, `vp-condarms-toplevel`, `vp-pun-off`, `vp-starttc-chain`, `vp-starttc-identity`, `vp-tcin-arith`, `vp-tcin-void`, `vp-void-const`, `vp-void-out`, `vp-void-qual`, `wt-slice1-bswap-ty`, `wt-slice1-memcpy-size-ty`. One re-anchor changes a mutant's scope: `m4s-r2-member-enum` dropped `!QualType.hasEnum m.type`, which refused every enumerated member, and now drops `memberEnumOk es m`, whose checks cover the entry's completeness and width, GNU-wide constants (until E3b), enumerated bit-fields and enumerated types in a member's function type, so it admits only the enumerated members outside the slice; `comp_member_align_enum` kills it by the missing entry (the empty table). After Codex round 1 on E3-i, `unproto-indirect-msg` (the general message now in the arm for an argument holding no enumerated type) and `vp-align-restored` (the size refusal ahead of the `.conv` arm's `checkConv`, after its `enumPtrCompat` refusal) were re-anchored too.

Retired by E3-ii (docs/design/ENUMS.md): E3-ii admits enumerated
parameters, results and arguments, so the refusals these mutants undid are
gone from the trusted text, and with them the mutants: `ei-sigpart`
(`sigPart?`'s enumerated test), `ei-typed-sigty` (`Typed.sigTyOk`'s),
`ei-typed-arg` (`argList`'s), `ei-sig-reject` (`enumSigReject`),
`ei-param-object` (`checkFunction`'s parameter-object refusal),
`ei-unproto-ptr` (`unprotoPtrArg`'s) and `ei-funtypeokv` (`funTypeOkV`'s).
`ei-held-ptr` and `ei-held-arr` keep their hunks: `CType.enumHeld` now
serves `enumPtrCompat` alone, so their tests are now
`ei_enum_ptr_compat_deep`'s pointers to pointers and to arrays.

## Enums E3-ii: enumerated parameters, results and calls

Mutations of what stays refused after E3-ii admits signatures holding
enumerated types (docs/design/ENUMS.md E3-ii): a value of enumerated type
where it would need a variadic class or a default argument promotion
(`CType.enumVal`, `enumVaReject`: a trailing argument of a variadic call,
`checkVaArgs`; an argument of a call without a prototype,
`checkUnprotoArgs`; a named parameter of a variadic definition,
`checkFunction`), and `Typed`'s counterparts (`callArity`'s trailing
arguments and `Typed.func`'s named parameters, at each of its three
arms), and the callee compatibility `Typed.calleeCompat` checks within
the unit (`C.funCompatIn` with `C.EnumCmp.within`); and, from Codex round 1,
`CType.enumHeld` through function types (`enumPtrCompat`) and
`checkRedeclShape`'s enumerated-type guards; and, from round 2, the
internal-linkage result guard and the enumerated twins of one unit
(`checkEnumTwins`) and across units (`CLinkCheck.enumTwinUnitsOK`). Each is killed by a
named test of tests/lean/IntakeTests.lean. Each mutant below was run once
(`scripts/mutation_check.py`, `-j 4`, without the artifact cache) and
killed by the named test. The compiler's proofs were not run against the
mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `eii-va-trailing` | Frontend/Slice | checkVaArgs: a trailing argument of enumerated type is in | IntakeTests `ei_enum_va_trailing_refused` | not measured |
| `eii-enumval-atomic` | Frontend/Slice | CType.enumVal: an atomic enumerated type is none | IntakeTests `ei_enum_va_trailing_refused` | not measured |
| `eii-unproto-arg` | Frontend/Slice | checkUnprotoArgs: an argument of enumerated type of a call without a prototype is in | IntakeTests `ei_enum_unproto_arg_refused` | not measured |
| `eii-va-named` | Frontend/Slice | checkFunction: a named enumerated parameter of a variadic definition is in (since E5b inverted: it is refused, `ei_enum_va_named_admitted`) | IntakeTests `ei_enum_va_named_refused` | not measured |
| `eii-typed-va-named` | Frontend/Typed | func (floats off): a named enumerated parameter of a variadic definition is typed (since E5b, with the -flt and -vla ones, inverted: it is not typed, `ei_typed_enum_va_named_admitted`) | IntakeTests `ei_typed_enum_va_named_refused` | not measured |
| `eii-typed-va-named-flt` | Frontend/Typed | func (floats on): the same | IntakeTests `ei_typed_enum_va_named_refused` | not measured |
| `eii-typed-va-named-vla` | Frontend/Typed | func (variably modified path): the same | IntakeTests `ei_typed_enum_va_named_refused` | not measured |
| `eii-typed-arity` | Frontend/Typed | callArity: a trailing argument of enumerated type is typed | IntakeTests `ei_typed_enum_va_trailing_refused` | not measured |
| `eii-callee-within` | Frontend/Typed | calleeCompat: the callee's type compared without the unit's enumerated types (`C.funCompat`) | IntakeTests `ei_typed_callee_enum_compat_admitted` | not measured |
| `eii-held-fn` | Frontend/Slice | CType.enumHeld: a function type holds no enumerated type (`enumPtrCompat` admits `FE *` for `FU *`) | IntakeTests `eii_enum_ptr_compat_fnptr` | not measured |
| `eii-redecl-param` | Frontend/Slice | checkRedeclShape: a parameter differing from the merged type's in its enumerated types is in | IntakeTests `eii_redecl_enum_param` | not measured |
| `eii-enumshape-enum` | Frontend/Slice | CType.enumShape: an enumerated leaf is recorded as none | IntakeTests `eii_redecl_enum_param` | not measured |
| `eii-redecl-ret` | Frontend/Slice | checkRedeclShape: a result holding an enumerated type with a block-scope declaration is in | IntakeTests `eii_redecl_enum_ret` | not measured |
| `eii-redecl-ret-static` | Frontend/Slice | checkRedeclShape: a static definition's enumerated result with another declaration is in | IntakeTests `eii_redecl_enum_ret_static` | not measured |
| `eii-enum-twins-unit` | Frontend/Slice | checkEnumTwins: enumerated twins of one unit are in | IntakeTests `eii_enum_twins_unit` | not measured |
| `eii-enum-twin-kind` | Frontend/Slice | enumTwin: the compatible integer types are not compared | IntakeTests `eii_enum_twins_unit` | not measured |
| `eii-enum-twin-units` | Driver/CLinkCheck | wfCheckWith: enumerated twins across units link | DriverTests `eii_enum_twin_units` | not measured |
| `eii-enumfn-arm` | Frontend/Slice | fnTwin?: no enumerated type a function type names is picked (checkEnumFnSites refuses nothing) | IntakeTests `eii_enum_fn_sites` | not measured |
| `eii-enumfn-infn` | Frontend/Slice | fnTwin?: an enumerated type is picked outside function types too | IntakeTests `eii_enum_fn_sites` | not measured |
| `eii-enumout-link` | Driver/CLinkCheck | wfCheckWith: a call out through a declaration holding an enumerated type links | DriverTests `eii_enum_out` | not measured |
| `eii-enumout-defs` | Driver/CLinkCheck | enumOutHit: a function another unit defines counts as a call out | DriverTests `eii_enum_out` | not measured |
| `eii-enumout-used` | Frontend/Slice | enumOutDecls: unused declarations count | DriverTests `eii_enum_out` | not measured |
| `eii-enumout-held` | Frontend/Slice | enumOutDecls: every used declaration of a function the environment defines counts | DriverTests `eii_enum_out` | not measured |

Re-anchor note (E3-ii, Codex round 3): the twin walk (`Slice.fnTwin?`
and the walks over it) takes a second predicate, `ebad`, for enumerated
entries, so `fnptr-twin-callee`, `fnptr-twin-stmt`, `fnptr-twin-stmt-expr`,
`fnptr-twin-vla-size` and `fnptr-twin-vla-exit` read `bad ebad` where they
read `bad`, their conditions and sites unchanged; `eii-enum-twin-kind` now
mutates `enumTwin`'s compatible-type test, which replaces its
`C.enumMatch` conjunct (equivalent for complete entries of one tag and
the same constants), placed before the constants' comparison.

Re-anchor note (E3-ii, Codex round 1): `redecl-shape-params`'s hunk now
spans its condition's two lines, since the enumerated-type guard after it
starts with the same first line; the condition and site are unchanged.

Re-anchor note (E3-ii): `unproto-indirect-msg` (the general message, now
in `checkUnprotoCall`'s indirect arm directly, the enum-specific arm gone)
and `typed1-callee-compat` (`calleeCompat` now `C.funCompatIn` within the
unit) were re-anchored to the current text, with the same change at the
same site, and rerun.

## Enums E3b: GNU enumerators outside `int`

E3b (docs/design/ENUMS.md, ruling 2) admits a GNU enumeration with a
constant outside `int`, with GCC 14's types, so `ei-kind-gnuwide`, which
undid its refusal in `enumSliceKind?`, is retired with the refusal
(`Slice.gnuWideEnum`), and `ei-kind-size` is re-anchored to the
shorter condition, its change the same. These mutants undo the admission,
give it a kind other than the compatible type, or check its constants
against `int`'s range.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `e3b-kind-gnuwide` | Frontend/Slice | enumSliceKind?: a GNU enumeration with a constant outside `int` has no slice kind | IntakeTests `e3b_gnuwide_admitted` | not measured |
| `e3b-kind-compat` | Frontend/Slice | enumSliceKind?: an enumeration whose constants have its type (`constantsHaveEnumType`, a C23 fixed-underlying one too) has the kind `unsigned int`, not its compatible type (no change where that already is `unsigned int`) | IntakeTests `e3b_gnuwide_kind` | not measured |
| `e3b-const-range` | Frontend/Typed | constOk: a constant is checked against `int`'s range, not its type's (a range-check mutant: `WIDE = 4294967296UL` as a value is refused) | IntakeTests `e3b_gnuwide_admitted` | not measured |

## Enumerated types: one-byte enums (ENUMS.md E5a)

E5a gives a one-byte enumerated type (a GCC `packed` one, compatible
with `unsigned char` or `signed char`) its compatible type's chunk and a
slice kind, and keeps out C23's `enum E : bool`. So `ea-chunk-onebyte`
and `ei-kind-size`, which gave a one-byte type the chunk and the kind
before E5, are retired with the size tests; `ea-chunk-enum`,
`ea-chunk-bits`, `ea-chunk-sign`, `e3b-kind-gnuwide` and
`e3b-kind-compat` are re-anchored to the new conditions, their changes
the same, and so are the four `m72-union-unseq-*` mutants whose hunks
name `Expr.reprAccess` (it now takes the enum table); `ei-member`'s test
is now `ei_member_boolenum_refused`. These mutants undo the admission at either site, or let the
`bool`-backed type in.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `e5a-chunk-onebyte` | C/Value | chunkOf: a one-byte enumerated type has no chunk | C/SemTestsEnumAccess `access_penum` | not measured |
| `e5a-chunk-bool` | C/Value | chunkOf: a `bool`-backed enumerated type has its compatible type's integer chunk | C/SemTestsEnumAccess `access_benum_none` | not measured |
| `e5a-kind-onebyte` | Frontend/Slice | enumSliceKind?: a one-byte enumerated type has no slice kind | IntakeTests `e5a_onebyte_admitted` | not measured |
| `e5a-kind-bool` | Frontend/Slice | enumSliceKind?: a `bool`-backed enumerated type has a slice kind | IntakeTests `e5a_boolenum_refused` | not measured |
| `e5a-repr-enum` | Frontend/Slice | Expr.reprAccess: a one-byte enumerated access through a union member or a dereference is not a byte access (`slice.union-unseq`) | IntakeTests `e5a_onebyte_repr_unseq` | not measured |

## Enumerated types: parameters (ENUMS.md E2c)

Mutations of the parameters of an enumerated type (docs/C-SEMANTICS.md,
*Enumerated types at the boundary*, *Parameters*): `entryVal`'s
enumerated arm and the enum table `BindParams.cons` passes it, the
callee's unit `CallStep.internal` binds in, `EnumParams`' narrowing to
the parameters with no chunk and the table `IntEnumCall` judges them in,
and `DefCovered`'s enumerated parameters. `entryVal` and `EnumParams`
now take the enum table, so the earlier mutations whose text names them
were re-anchored and rerun (`c-r2-knr-entry`, `wr-bindparams-store`,
`ea-enumparams-atomic`, the `ea-intenumcall-*` ones naming
`EnumParams`, `m50-sig-enum-in`), and the other mutations of the
entry conversion and of `IntEnumCall` were rerun (`atom-entry-atomic`,
`atom-entry-atomic-incoming`, `ea-callub-enumparam`,
`ea-intenumcall-compat`, `ea-intenumcall-fun-unit`,
`ea-intenumcall-arg-unit`, `ea-intenumcall-pass`,
`ea-intenumcall-passable`, `ea-intenumcall-atomic`,
`ea-intenumcall-knr-atomic`, `ea-intenumcall-argexc`,
`ea-intenumcall-args`, `ea-intenumcall-argtype`,
`ea-intenumcall-knr-all`, `m50-defcov-body`, `cs-admits-uncovered`),
each killed by its named test. Each mutant below was run once
(`scripts/mutation_check.py`, `-j 4`, without the artifact cache) and
killed by the named test (`ep-collide` was first rejected elsewhere, by
`SemTestsVolatile`'s use of `CallStep.internal`, which the test file
imported through `SemTestsEnumAccess`, and `ep-callin-table` by
`SemTestsFloat`'s uses of `Step.callIn`, imported through
`SemTestsEnumConv`; the file now restates `SemTestsEnumConv`'s
enumerations and imports `VerifiedCCSpec.C.Step` only, and both are
killed). `ea-intenumcall-argtype`'s
test `cb_noproto_double_ub` calls `cb`, whose `enum u` now has a chunk, so
`EnumParams` fails before the argument check matters; it now names
`cbkx_noproto_double_ub`, an unprototyped call into the old-style
`cbkx` (a packed `enum c` parameter) with a `double` argument. The
compiler's proofs were not run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ep-entry-enum` | C/Step | entryVal: an argument to an enumerated parameter is not converted to its compatible type | C/SemTestsEnumParams `entry_vals` | not measured |
| `ep-entry-table` | C/Step | BindParams.cons: the argument is converted in another unit's enum table (unit 1's, the caller's in the test) | C/SemTestsEnumParams `collide_call_binds` | not measured |
| `ep-enumparams-narrow` | C/Step | EnumParams: every enumerated parameter is one no rule binds, whether or not it has a chunk | C/SemTestsEnumParams `enumParams_narrowed` | not measured |
| `ep-intenumcall-narrow` | C/Step | IntEnumCall: a call into a definition with any enumerated parameter is outside the domain | C/SemTestsEnumParams `intEnumCall_u_none` | not measured |
| `ep-intenumcall-table` | C/Step | IntEnumCall: the callee's parameters are judged in the caller's enum table | C/SemTestsEnumParams `collide_not_enumCall` | not measured |
| `ep-defcov-enum` | C/AbiDomain | DefCovered: a definition with any enumerated parameter is not covered | C/SemTestsEnumParams `defCovered_enum` | not measured |
| `ep-collide` | C/Step | CallStep.internal: the callee's parameters are bound in the caller's unit | C/SemTestsEnumParams `collide_call_binds` | not measured |
| `ep-callin-table` | C/Step | Step.callIn: the callback's coverage is judged in unit 0's enum table, not the callee's unit's | C/SemTestsEnumParams `callIn_collide_binds` | not measured |

## Enumerated types: copies (ENUMS.md E4)

Mutations of `Slice.copyTyOk`'s `.enum` arm (docs/design/ENUMS.md, E4),
which admits a structure assignment of a structure with an enumerated
member when the member's type has a kind of the slice
(`enumSliceKind?`). The neighbouring `agg-b-copy-union` and
`agg-b-copy-complete`, whose hunks sit beside the new arm, were rerun.
Each mutant was run once (`scripts/mutation_check.py`, `-j 4`, without
the artifact cache) and killed by its named test. The member conjuncts
that refuse a volatile enumerated member or an enumerated bit-field are
`copyTyOk`'s existing ones, and `compOk` refuses both first, so no
separate mutation of them is made here. The compiler's proofs were not
run against the mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `e4-copy-enum-none` | Frontend/Slice | copyTyOk: no enumerated member is copied (the E4 arm refuses every enumerated type) | tests/lean/StructsTests `agg_copy_enum` | not measured |
| `e4-copy-enum-kind` | Frontend/Slice | copyTyOk: an enumerated member is copied whenever it has a compatible type (one byte wide, _Bool, __int128 included) | tests/lean/StructsTests `agg_copy_enum` | not measured |

## Enumerated types at the boundary

One mutation per new rule of docs/C-SEMANTICS.md, *Enumerated types at
the boundary* (`OfAbi.enum`, `ToAbi.enum`, `ToAbiRet.missingEnum`, and
the `EnumParams` guards of `Step.callUB` and `Step.callInUB`), each
killed by a definitions-only test of `VerifiedCC/C/SemTestsEnumAbi.lean`.
The relations' new enum-table argument re-anchored 33 earlier mutations
(the hunks name `OfAbi T cs es m`, `L.enums a.unit` and the extended
guards); their changes are as before. Run once each (`-j 8`): the 33
re-anchored ones and the five new ones killed in their named tests
(`ea-callub-enumparam` and `ea-callinub-enumparam` were first rejected
elsewhere, by `SemTestsFloat`'s uses of the two guards, which the test
file then imported; it now imports `SemTests` only, and both are
killed).
After Codex round 1 on PR #205, `IntEnumParam` became a conjunct of the
whole `CallUBGuard` (every call into such a definition, ready or not):
`ea-callub-enumparam`, `m4sv-intvolagg-ub` and `m4sv-callready` were
re-anchored and run again, all killed.
After round 2, `BadArg` keeps the undefined arguments (the missing value
of a call, an indeterminate value, a dangling pointer) undefined into such a
definition: `ea-callub-enumparam` and `m4sv-callready` re-anchored, and
the new `ea-callub-enumparam-badarg` and `ea-callin-violation-enums` (a
callback's arguments checked with the callee's enum table), run once
with `LAKE_ARTIFACT_CACHE=false -j 4`: all four killed.
After round 3, the exemption is limited to calls that could be valid
with an enumerated type and its compatible integer type counted
compatible (`IntEnumCall`, `EnumFunCompat`, `EnumCompatTy`), which
replaces `IntEnumParam` and `BadArg`: `ea-callub-enumparam`,
`m4sv-callready` and `m4sv-callready-void` re-anchored,
`ea-callub-enumparam-badarg` replaced by `ea-intenumcall-pass`, the new
`ea-intenumcall-compat`, `ea-enumcompatty` and
`ea-enumfuncompat-params`, and `ea-callin-violation-enums` (its test now
names a real callback), run once with `LAKE_ARTIFACT_CACHE=false -j 4`:
all eight killed.
After merging main (#203's home unit, `∃ sym h t knr` in `CallReady`),
`m4sv-callready-void` re-anchored and run once: killed.
After round 4, `EnumCompatTy` erases enumerated types at any depth
(`eraseEnums`) and `IntEnumCall` asks `CallReady`'s compatibility and
`ArgsOK` up to it (`EnumFunCompat` dropped, with
`ea-enumfuncompat-params`): `ea-intenumcall-compat`, `ea-enumcompatty`
and `ea-intenumcall-pass` changed or moved, and the new
`ea-intenumcall-args`, `ea-erase-pointer` and `ea-erase-function`, run
once with `LAKE_ARTIFACT_CACHE=false -j 4`: all six killed.
After round 6, `EnumCompatTy` compares position by position
(`alignEnums`: an enumerated type facing another is kept, one facing
anything else erased), so each position may match either way and two
distinct enumerated types do not: `ea-erase-pointer` and
`ea-erase-function` retired (`eraseEnums` now serves only the aligned
positions and the parameters facing no prototype), the new
`ea-align-kept`, `ea-align-pointer`, `ea-align-function`,
`ea-align-noproto` and `ea-intenumcall-passable` (its test
`int_enum_param_unpassable_ub` new), and `ea-enumcompatty` and
`ea-intenumcall-pass` (their tests changed), run once with
`LAKE_ARTIFACT_CACHE=false -j 4`: all seven killed.
After round 7, `eraseEnums` keeps an incomplete enumerated type (its
compatible type is a placeholder): `ea-enumcompatty` re-anchored and the
new `ea-erase-incomplete`, run once with `LAKE_ARTIFACT_CACHE=false
-j 4`: both killed.
After round 8, `OfAbi.enum`, `ToAbi.enum` and `ToAbiRet.missingEnum`
ask a complete entry: `ea-ofabi-compatible`, `ea-toabi-compatible` and
`ea-missingenum-width` re-anchored, the replacements of
`m4v-ptr-expose-init`, `m4v-ptr-expose-load` and `m4v-ptr-expose-store`
given the enum-table argument they lacked (`ToAbi L.target #[] #[]`),
and the new `ea-ofabi-complete`, `ea-toabi-complete`,
`ea-missingenum-complete` and `ea-retoutub-enums`, run once with
`LAKE_ARTIFACT_CACHE=false -j 4`: all ten killed.
After round 9 (and merging main's thread-local storage, #156, whose
`SemTestsTls` return proofs took the enum table), the new
`ea-noreturn-enums` (`Step.extRetNoreturnUB` reading with unit 0's table),
run once with `LAKE_ARTIFACT_CACHE=false -j 4`: killed.
After merging main's atomics (#165, `.nonAtomic` at the ABI sites), the
anchors that now carry both changes (the six `atom-*-nonatomic` ones,
`ea-retoutub-enums`, `ea-noreturn-enums`, `c-contract-extret`,
`extret-decode-before-ops`, `m4v-ptr-expose-init`, `flt-callin-bad`,
`cc-extret-bycall`, `cc-extret-plugret`, `sg-noreturn-ext-abi` and the
five `m4sv-*-unit` ones), run once with `LAKE_ARTIFACT_CACHE=false -j 4`:
all twenty killed.
After round 11, `EnumParams` asks the non-atomic type of a parameter
(`_Atomic enum E`) and `IntEnumCall` compares the arguments with the
parameters' non-atomic types, as `CallReady` does: `ea-intenumcall-args`
re-anchored and the new `ea-enumparams-atomic` and
`ea-intenumcall-atomic`, run once with `LAKE_ARTIFACT_CACHE=false -j 4`:
all three killed.
After round 12, `IntEnumCall` does not check the arguments of an
unprototyped call into an old-style definition with an atomic parameter
(its incoming type unpromoted): `ea-intenumcall-args` and
`ea-intenumcall-atomic` re-anchored, the new `ea-intenumcall-knr-atomic`,
and `ea-align-array` and `ea-align-atomic` for `alignEnums`' array and
atomic cases (untested before; `enum_compat_array_atomic`), run once
with `LAKE_ARTIFACT_CACHE=false -j 4`: all five killed.
After round 13 (and merging main's enumerated-floating conversions,
#219), the exemption is per argument: an argument for an atomic
parameter of an old-style definition, in a call without a prototype, is
not compared, and the number of arguments and the others still are:
`ea-intenumcall-args`, `ea-intenumcall-atomic` and
`ea-intenumcall-knr-atomic` re-anchored, and the new
`ea-intenumcall-argtype` (arguments of any type accepted;
`cb_noproto_double_ub`), run once with `LAKE_ARTIFACT_CACHE=false -j 4`:
all four killed.
After round 14, two mutations for tests of rules already there:
`ea-intenumcall-knr-all` (no argument of an old-style definition's
unprototyped call compared; `cbkm_knr_mixed_ub`) and
`ea-intenumcall-argexc` (the 6.5.2.2p6 exceptions refused;
`cbk_noproto_signed`), run once with `LAKE_ARTIFACT_CACHE=false -j 4`:
both killed.

After #220 made `Linked.CompatTy` relate an enumerated type to its
compatible integer type (`Linked.enumRel`'s `enumInt`), `EnumCompatTy`,
`alignEnums` and `eraseEnums` were redundant and are removed:
`IntEnumCall` asks `Linked.CompatTy` itself. Their mutations
(`ea-enumcompatty`, `ea-erase-incomplete`, `ea-align-kept`,
`ea-align-pointer`, `ea-align-function`, `ea-align-noproto`,
`ea-align-array`, `ea-align-atomic`) are retired, as the tests they
named (`enum_compat_ty`, `enum_fun_compat`, `enum_compat_array_atomic`)
now test `Linked.CompatTy`, whose mutations are #220's.
`ea-intenumcall-compat`, `ea-intenumcall-args`, `ea-intenumcall-atomic`
and `ea-intenumcall-argtype` re-anchored, and they and
`ea-intenumcall-knr-atomic`, `ea-intenumcall-knr-all` and
`ea-intenumcall-argexc` (their definition's text changed), run once
with `LAKE_ARTIFACT_CACHE=false -j 4`: all seven killed. After Codex
round 1 on that PR, `ea-intenumcall-fun-unit` and
`ea-intenumcall-arg-unit` (the callee's types read in the caller's
tables; `cb_cross_unit_not_ub`, a call from unit 0 into unit 1), run
once the same way: both killed.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ea-ofabi-compatible` | C/Value | OfAbi.enum: read as an `int`, whatever the compatible type | C/SemTestsEnumAbi `ofAbi_enum_compatible` | not measured |
| `ea-toabi-compatible` | C/Value | ToAbi.enum: passed as an `int`, whatever the compatible type | C/SemTestsEnumAbi `toAbi_enum_compatible` | not measured |
| `ea-missingenum-width` | C/Step | ToAbiRet.missingEnum: any width | C/SemTestsEnumAbi `toAbiRet_missing_enum` | not measured |
| `ea-ofabi-complete` | C/Value | OfAbi.enum: an incomplete entry read as its placeholder type | C/SemTestsEnumAbi `ofAbi_enum_width` | not measured |
| `ea-toabi-complete` | C/Value | ToAbi.enum: an incomplete entry passed as its placeholder type | C/SemTestsEnumAbi `toAbi_enum_compatible` | not measured |
| `ea-missingenum-complete` | C/Step | ToAbiRet.missingEnum: an incomplete entry has a missing value | C/SemTestsEnumAbi `toAbiRet_missing_enum` | not measured |
| `ea-retoutub-enums` | C/Step | Step.retOutUB: checked with unit 0's enum table | C/SemTestsEnumAbi `retOut_enum_own_table` | not measured |
| `ea-noreturn-enums` | C/Step | Step.extRetNoreturnUB: read with unit 0's enum table | C/SemTestsEnumAbi `extRet_noreturn_enum` | not measured |
| `ea-callub-enumparam` | C/Step | Step.callUB: a call into a definition with an enumerated parameter is undefined | C/SemTestsEnumAbi `int_enum_param_not_ub` | not measured |
| `ea-intenumcall-compat` | C/Step | IntEnumCall: a call through an incompatible type into a definition with an enumerated parameter is stuck | C/SemTestsEnumAbi `int_enum_incompat_ub` | not measured |
| `ea-intenumcall-args` | C/Step | IntEnumCall: a call with too few arguments into such a definition is stuck | C/SemTestsEnumAbi `int_enum_arity_ub` | not measured |
| `ea-intenumcall-pass` | C/Step | IntEnumCall: a call passing the missing value into a definition with an enumerated parameter is stuck | C/SemTestsEnumAbi `int_enum_param_missing_ub` | not measured |
| `ea-intenumcall-passable` | C/Step | IntEnumCall: an indeterminate or dangling argument into such a definition is stuck | C/SemTestsEnumAbi `int_enum_param_unpassable_ub` | not measured |
| `ea-enumparams-atomic` | C/Step | EnumParams: an `_Atomic enum` parameter not counted | C/SemTestsEnumAbi `cba_atomic_not_ub` | not measured |
| `ea-intenumcall-atomic` | C/Step | IntEnumCall: arguments compared with the atomic parameter types | C/SemTestsEnumAbi `cba_atomic_not_ub` | not measured |
| `ea-intenumcall-knr-atomic` | C/Step | IntEnumCall: an old-style atomic parameter checked against its unpromoted type | C/SemTestsEnumAbi `cbka_knr_atomic_not_ub` | not measured |
| `ea-intenumcall-knr-all` | C/Step | IntEnumCall: no argument of an old-style unprototyped call compared | C/SemTestsEnumAbi `cbkm_knr_mixed_ub` | not measured |
| `ea-intenumcall-argexc` | C/Step | IntEnumCall: the 6.5.2.2p6 exceptions refused | C/SemTestsEnumAbi `cbk_noproto_signed` | not measured |
| `ea-intenumcall-fun-unit` | C/Step | IntEnumCall: the callee's function type read in the caller's tables | C/SemTestsEnumAbi `cb_cross_unit_not_ub` | not measured |
| `ea-intenumcall-arg-unit` | C/Step | IntEnumCall: a parameter type read in the caller's tables | C/SemTestsEnumAbi `cb_cross_unit_not_ub` | not measured |
| `ea-intenumcall-argtype` | C/Step | IntEnumCall: arguments of any type accepted, only their number checked | C/SemTestsEnumAbi `cb_noproto_double_ub` | not measured |

## Decision 53, item 3: the model is the program's

`Object.Models` (`Target/X64/Obj.lean`) states that an object's model
(`sections`, `defs`) is its asm program's. One mutation per clause, each
run once (`scripts/mutation_check.py`, `LAKE_ARTIFACT_CACHE=false`) and
killed by the named test of `VerifiedCC/Target/ObjModelsTests.lean`.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `m53-dirsize-instr` | Target/X64/Obj | dirSize?: every instruction has size 0, not its encoding's | Target/ObjModelsTests `instr_size` | not measured |
| `m53-itemdir-align` | Target/X64/Obj | itemDir: alignment padding is empty | Target/ObjModelsTests `align_pad` | not measured |
| `m53-itemdir-other` | Target/X64/Obj | itemDir: an item with no model directive (a comment) is an empty one | Target/ObjModelsTests `comment_none` | not measured |
| `m247-items-cfi-refused` | Target/X64/Obj | itemsModel: a CFI directive is an item with no model directive, so a program with CFI has no model | Target/ObjModelsTests `cfi_skipped` | not measured |
| `m247-items-cfi-bytes` | Target/X64/Obj | itemsModel: a CFI directive moves the offset by a byte | Target/ObjModelsTests `cfi_no_bytes` | not measured |
| `d1a-items-loc-refused` | Target/X64/Obj | itemsModel: a `.loc` line entry is an item with no model directive, so a program with line entries has no model | Target/ObjModelsTests `loc_skipped` | not measured |
| `d1a-items-loc-bytes` | Target/X64/Obj | itemsModel: a `.loc` line entry moves the offset by a byte | Target/ObjModelsTests `loc_no_bytes` | not measured |
| `d1a-items-loc-dir` | Target/X64/Obj | itemsModel: a `.loc` line entry is an empty model directive of its own | Target/ObjModelsTests `loc_shared_offset` | not measured |
| `m53-alignof` | Target/X64/Obj | alignOf: alignment items are ignored, so every section has alignment 1 | Target/ObjModelsTests `alignOf_max` | not measured |
| `m53-sec-kind` | Target/X64/Obj | ObjSection.Models: the kind is not the program section's | Target/ObjModelsTests `kind_rejected` | not measured |
| `m53-sec-start` | Target/X64/Obj | ObjSection.Models: the section need not open with its start label | Target/ObjModelsTests `start_rejected` | not measured |
| `m53-sec-dirs` | Target/X64/Obj | ObjSection.Models: the directives are not the items' | Target/ObjModelsTests `dirs_rejected` | not measured |
| `m53-sec-align` | Target/X64/Obj | ObjSection.Models: the alignment is not the items' | Target/ObjModelsTests `align_rejected` | not measured |
| `m53-sym-name` | Target/X64/Obj | SymDef.Models: the symbol's name is not the definition's | Target/ObjModelsTests `name_rejected` | not measured |
| `m53-sym-binding` | Target/X64/Obj | SymDef.Models: the symbol's binding is not the definition's | Target/ObjModelsTests `binding_rejected` | not measured |
| `m53-sym-type` | Target/X64/Obj | SymDef.Models: the symbol's type is not the definition's | Target/ObjModelsTests `type_rejected` | not measured |
| `m53-sym-bytes` | Target/X64/Obj | SymDef.Models: a symbol's byte size is not the definition's | Target/ObjModelsTests `bytes_rejected` | not measured |
| `m53-sym-until` | Target/X64/Obj | SymDef.Models: a size up to an end label needs no end label | Target/ObjModelsTests `until_rejected` | not measured |
| `m53-sym-until-size` | Target/X64/Obj | SymDef.Models: a size up to an end label is not the size between the labels | Target/ObjModelsTests `until_size_rejected` | not measured |
| `m53-obj-length` | Target/X64/Obj | Object.Models: the model may have fewer sections than the program | Target/ObjModelsTests `length_rejected` | not measured |
| `m53-obj-secs` | Target/X64/Obj | Object.Models: the sections are not the program's | Target/ObjModelsTests `secs_rejected` | not measured |
| `m53-obj-syms` | Target/X64/Obj | Object.Models: a definition need not be a symbol of the program | Target/ObjModelsTests `syms_rejected` | not measured |
| `m53-obj-globals` | Target/X64/Obj | Object.Models: a defined global symbol of the program need not be a definition | Target/ObjModelsTests `globals_rejected` | not measured |
| `m53-obj-names` | Target/X64/Obj | Object.Models: two program sections may have one name | Target/ObjModelsTests `names_rejected` | not measured |
| `m53-obj-defnames` | Target/X64/Obj | Object.Models: two definitions may have one name | Target/ObjModelsTests `defNames_rejected` | not measured |
| `m53-obj-nocommon` | Target/X64/Obj | Object.Models: the program may have a local common symbol | Target/ObjModelsTests `localCommon_rejected` | not measured |
| `m53-layout-jmp` | Target/X64/Obj | layoutBranch: a jmp to a label is not refused, so it gets its near size | Target/ObjModelsTests `jmp_refused` | not measured |
| `m53-layout-jcc` | Target/X64/Obj | layoutBranch: a jcc is not refused, so it gets its near size | Target/ObjModelsTests `jcc_refused` | not measured |
| `m53-layout-jrcxz` | Target/X64/Obj | layoutBranch: a jrcxz is not refused, whatever its reach | Target/ObjModelsTests `jrcxz_refused` | not measured |
| `m53-wordok-pcrel` | Target/X64/Obj | wordOk: a word relative to its own address is kept | Target/ObjModelsTests `word_pcrel_refused` | not measured |
| `m53-obj-anchors-local` | Target/X64/Obj | Object.Models: a weak symbol may anchor a section | Target/ObjModelsTests `anchors_weak_rejected` | not measured |
| `m53-wordok` | Target/X64/Obj | wordOk: every word is kept, a difference of labels the assembler folds included | Target/ObjModelsTests `word_diff_refused` | not measured |
| `m53-itemsmodel-pos` | Target/X64/Obj | itemsModel: the offset does not advance over the items | Target/ObjModelsTests `align_after_items` | not measured |
| `m53-obj-anchors` | Target/X64/Obj | Object.Models: a section's start label need not be a symbol | Target/ObjModelsTests `anchors_rejected` | not measured |
| `m53-sym-until-self` | Target/X64/Obj | SymDef.Models: a size up to the symbol's own label needs the label twice | Target/ObjModelsTests `until_self_models` | not measured |
| `m53-sym-until-self-size` | Target/X64/Obj | SymDef.Models: a size up to the symbol's own label may be any size | Target/ObjModelsTests `until_self_size_rejected` | not measured |
| `m53-addr64` | Target/X64/Obj | dirSize?: an instruction at the 32-bit address size is kept | Target/ObjModelsTests `addr32_refused` | not measured |
| `m53-word-zero` | Target/X64/Obj | dirSize?: a word of no bytes is kept | Target/ObjModelsTests `word_zero_refused` | not measured |
| `m53-obj-secs-order` | Target/X64/Obj | Object.Models: the model sections are matched to the program sections in reverse order | Target/ObjModelsTests `swapped_sections_rejected` | not measured |
| `m53-zero-data` | Target/X64/Obj | itemDir: zero fill is zero bytes of data, not blank | Target/ObjModelsTests `fill_is_blank` | not measured |
| `m53-sym-until-count` | Target/X64/Obj | SymDef.Models: a size up to an end label counts the directives between the labels | Target/ObjModelsTests `until_span_models` | not measured |

## Refinement through an event relation (decision 50, PR A)

The definitions of `Sem/Match.lean` (`Chop`, `Beh.HasPrefixBy`,
`Beh.SameBy`, `Beh.ImprovesBy`; docs/design/ABI-MATCH.md, section 5),
tested directly by `VerifiedCC/Sem/MatchTests.lean`, which imports only
them (the simulation proofs are in `Sem/MatchSim.lean`, so that a mutant
reaches the tests). Each mutant was run once (`scripts/mutation_check.py
-j 4`, without the artifact cache) and killed by the named test; the three
`m50-sameby-react-*` mutants were rerun after Codex's first review of PR
#230 replaced the infinite clauses by one block assignment; the last
fifteen rows were added after its second to fourth reviews. `BSimBy` is
untrusted proof machinery, sound because `BSimBy.refines` is proved from
it; the `m50-bsimby-*` rows named after a `Sem/MatchSim` theorem are
pinned by that proof, which a weakened obligation breaks. These rows, and
the `m50-lblby-*` and `m50-bsimby-*` rows killed by direct tests, are an
explicit exception to *Scope* above: `BSimBy` and `LblBy` are untrusted,
but they sit in the trusted file `VerifiedCCSpec/Sem/Match.lean` beside
the definitions they serve. Their mutants are kept as a cheap check that
the proof machinery's obligations are load-bearing, and nothing depends
on them.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `m50-chop-block` | Sem/Match | Chop: a target event's block need not match it | Sem/MatchTests `chop_nil_zero` | not measured |
| `m50-prefixby-exact` | Sem/Match | HasPrefixBy: the prefix must chop to exactly the source's trace | Sem/MatchTests `improvesBy_ub_block` | not measured |
| `m50-sameby-finite` | Sem/Match | SameBy: finite behaviours of one kind are the same whatever their traces | Sem/MatchTests `not_sameBy_term` | not measured |
| `m50-sameby-react-source` | Sem/Match | SameBy: an infinite source trace need not be matched beyond its start | Sem/MatchTests `not_sameBy_zeros_react` | not measured |
| `m50-sameby-react-diverge` | Sem/Match | SameBy: an infinite target trace matches a silent divergence whatever its later blocks | Sem/MatchTests `not_sameBy_ones_diverge` | not measured |
| `m50-sameby-react-prefix` | Sem/Match | SameBy: the blocks of an infinite target trace need not make the source's trace | Sem/MatchTests `not_sameBy_incoherent` | not measured |
| `m50-improvesby-envbad` | Sem/Match | ImprovesBy: an environment violation permits nothing | Sem/MatchTests `improvesBy_envBad_nil` | not measured |
| `m50-improvesby-fault` | Sem/Match | ImprovesBy: a fault is permitted after a trace the source cannot make | Sem/MatchTests `not_improvesBy_fault` | not measured |
| `m50-sameby-diverge-trace` | Sem/Match | SameBy: a silent divergence's trace is not the blocks before it | Sem/MatchTests `sameBy_once_diverge` | not measured |
| `m50-prefixby-whole` | Sem/Match | HasPrefixBy: every prefix of the target's trace must be chopped | Sem/MatchTests `improvesBy_envBad_unmatched_tail` | not measured |
| `m50-refinesby-witness` | Sem/Match | RefinesBy: the permitting source behaviour need not be the source's | Sem/MatchTests `not_refinesBy_stuck` | not measured |
| `m50-lblby-none` | Sem/Match | LblBy: a silent target step matches any block | Sem/MatchTests `not_lblBy_none` | not measured |
| `m50-lblby-some` | Sem/Match | LblBy: a visible target step matches any block | Sem/MatchTests `not_lblBy_some` | not measured |
| `m50-refinesby-all` | Sem/Match | RefinesBy: only the target's terminations are checked | Sem/MatchTests `not_refinesBy_stuck_target` | not measured |
| `m50-bsimby-bad-prefix` | Sem/Match | BSimBy: a step's block may be matched by a source going wrong after any trace | Sem/MatchTests `not_bsimBy_ub_after_6` | not measured |
| `m50-bsimby-stutter` | Sem/Match | BSimBy: the target may stutter against the source for ever | Sem/MatchTests `not_bsimBy_stutter` | not measured |
| `m50-refinesby-em` | Sem/Match | RefinesBy: behaviours compared through no relation, not the given one | Sem/MatchTests `refinesBy_block` | not measured |
| `m50-bsimby-final` | Sem/Match | BSimBy: a target termination needs no source termination | Sem/MatchSim `BSimBy.refines` | not measured |
| `m50-bsimby-ub` | Sem/Match | BSimBy: target UB needs no source UB | Sem/MatchSim `BSimBy.refines` | not measured |
| `m50-bsimby-envbad` | Sem/Match | BSimBy: a target environment violation needs no source one | Sem/MatchSim `BSimBy.refines` | not measured |
| `m50-bsimby-trap` | Sem/Match | BSimBy: a target trap needs no source trap | Sem/MatchSim `BSimBy.refines` | not measured |
| `m50-bsimby-progress-stuck` | Sem/Match | BSimBy: a stuck target needs no stuck source | Sem/MatchSim `BSimBy.refines` | not measured |
| `m50-bsimby-successor` | Sem/Match | BSimBy: a matched step relates the old target state | Sem/MatchSim `BSimBy.star` | not measured |

## Decision 72: keeping less-defined-than-C17 programs out at intake

The intake refusals of `Slice.checkD72` (docs/C-SEMANTICS.md, *The
decision-72 refusals*): `slice.union-addr`, `slice.union-unseq`,
`slice.builtin-rmw` and `slice.call-order`, and the pass's place in
`Slice.check` (`slice.ptr-bytes`, and its `m72-ptr-bytes-*` mutants,
went with #440 PR 3). Each mutant was run once (`scripts/mutation_check.py -j
4`, without the artifact cache) and killed by the named test; the
`m72-union-unseq*` rows were run again, all fourteen killed, for
d72-unions U1 with UA4′ (#1086).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m72-union-addr` | Frontend/Slice | Slice.unionAddr: the address of a union's member is not refused (slice.union-addr) | tests/lean/StructsTests `d72_union_addr` | tests/run.sh (not measured) |
| `m72-union-addr-rooted` | Frontend/Slice | Slice.unionAddr: the address of a member of a declared union (C.rootedLv) is refused too | tests/lean/StructsTests `d72_union_addr` | not measured |
| `m72-union-cmp` | Frontend/Slice | Slice.unionCmp: a comparison of a pointer from a union member's address is not refused | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-cmp-right` | Frontend/Slice | Slice.unionCmp: only the left operand is checked | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-cmp-elem` | Frontend/Slice | Expr.unionPtrVia: a pointer below &* (an element, a converted pointer) is not followed | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-cmp-moved` | Frontend/Slice | Expr.unionPtrVia: a member address under pointer arithmetic is not followed | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-cmp-comma` | Frontend/Slice | Expr.unionPtrVia: a comma's right operand is not followed | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-cmp-cond` | Frontend/Slice | Expr.unionPtrVia: a conditional's third operand is not followed | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-cmp-assign` | Frontend/Slice | Expr.unionPtrVia: an assignment's value is not followed to its right operand | tests/lean/StructsTests `d72_union_cmp` | not measured |
| `m72-union-addr-arith` | Frontend/Slice | Slice.d72Ptr: pointer arithmetic on any address under * is exempt from slice.union-addr | tests/lean/StructsTests `d72_union_addr` | not measured |
| `m72-union-addr-derefaddr` | Frontend/Slice | Slice.d72PtrArith: an address under &* in pointer arithmetic is exempt from slice.union-addr | tests/lean/StructsTests `d72_union_addr` | not measured |
| `m72-union-path-member` | Frontend/Slice | Slice.Expr.unionPath: a member of a union is not seen | tests/lean/StructsTests `d72_union_addr` | not measured |
| `m72-union-unseq` | Frontend/Slice | Slice.fullChecks: neither syntactic trigger of slice.union-unseq refuses (a write not at the root through a union member with union member accesses selecting two distinct members, or through a union member or a pointer with a member access to a union that is not rooted, a dereference and a character or `_Bool` access through either; sequencing is not looked at) | tests/lean/StructsTests `d72_union_unseq` | tests/run.sh (not measured) |
| `m72-union-unseq-deref` | Frontend/Slice | Slice.fullChecks: the second clause of slice.union-unseq never refuses (a member access to a union that is not rooted, a dereference, a write not at the root through either, and a character or `_Bool` access through either) | tests/lean/StructsTests `d72_union_unseq` | not measured |
| `m72-union-unseq-members` | Frontend/Slice | Slice.FullFacts.join: a union member selected in both operands counts twice, so one member selected twice counts as two distinct members (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-one` | Frontend/Slice | Slice.fullChecks: the first clause of slice.union-unseq needs one union member selected, not two distinct ones, beside a write not at the root through a union member | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char` | Frontend/Slice | Slice.fullChecks: the second clause of slice.union-unseq drops its character-or-`_Bool`-access requirement (a member access to a union that is not rooted, a dereference and a write not at the root through either suffice) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char-read` | Frontend/Slice | Slice.ExprNode.facts: a character or `_Bool` read through a union member or a dereference is not a byte access (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char-write` | Frontend/Slice | Slice.ExprNode.facts: a simple assignment's character or `_Bool` store through a union member or a dereference is not a byte access (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char-compound` | Frontend/Slice | Slice.ExprNode.facts: a compound assignment's character or `_Bool` store through a union member or a dereference is not a byte access (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char-incdec` | Frontend/Slice | Slice.ExprNode.facts: an increment's or decrement's character or `_Bool` store through a union member or a dereference is not a byte access (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char-bool` | Frontend/Slice | Slice.Expr.reprAccess: a `_Bool` access through a union member or a dereference is not a byte access (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-char-named` | Frontend/Slice | Slice.Expr.reprAccess: a character or `_Bool` access to a named object counts, as if it could share a union's bytes (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-rooted` | Frontend/Slice | Slice.ExprNode.facts: a member access to a rooted union (a variable, or a member or element of one) counts as one that is not rooted, for the second clause of slice.union-unseq | tests/lean/StructsTests `d72_union_unseq` | not measured |
| `m72-union-unseq-unrooted-join` | Frontend/Slice | Slice.FullFacts.join: a member access to a union that is not rooted in the second summary is dropped (slice.union-unseq) | tests/lean/StructsTests `d72_union_unseq_members` | not measured |
| `m72-union-unseq-root` | Frontend/Slice | Slice.ExprNode.facts: a root assignment's write counts against it | tests/lean/StructsTests `d72_union_unseq` | not measured |
| `m72-builtin-rmw` | Frontend/Slice | Slice.fullChecks: a callee-like builtin with a read-modify-write it may reach is not refused (slice.builtin-rmw) | tests/lean/StructsTests `d72_builtin_rmw` | tests/run.sh (not measured) |
| `m72-builtin-rmw-addr` | Frontend/Slice | Slice.fullChecks: an automatic object counts as unreachable whether or not its address is taken | tests/lean/StructsTests `d72_builtin_rmw` | not measured |
| `m72-builtin-rmw-memcpy` | Frontend/Slice | Slice.ExprNode.facts: __builtin_memcpy does not count as a callee-like builtin for slice.builtin-rmw | tests/lean/StructsTests `d72_builtin_rmw` | not measured |
| `m72-call-order` | Frontend/Slice | Slice.fullChecks: a call, with a write and another access that may meet it, is not refused (slice.call-order) | tests/lean/StructsTests `d72_call_order` | tests/run.sh (not measured) |
| `m72-call-order-local` | Frontend/Slice | Slice.Access.of: an automatic object whose address is never taken is not flagged unreached, so it counts as reachable through a pointer (Access.unreached unchanged) | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-inner` | Frontend/Slice | Slice.ExprNode.facts: a simple assignment's store, when its operands hold a call, is paired with its own operands' accesses, as if not sequenced after their value computations (6.5.16p3) | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-seq` | Frontend/Slice | Slice.FullFacts.seq: a write before a sequence point is paired with the accesses after it, as if not sequenced with them (NestedWrite.join in place of NestedWrite.seq, which also drops its beforeRoot, byCall and condCalls updates) | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-before` | Frontend/Slice | Slice.FullFacts.callee: a write in a call's arguments counts as unsequenced with the root's store | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-sib` | Frontend/Slice | Slice.FullFacts.sib: two operands not sequenced with each other are combined without pairing a write of one with the other's accesses | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-promote` | Frontend/Slice | Slice.NestedWrite.join: a call beside both members of a pending pair does not make it separable | tests/lean/StructsTests `d72_call_order_sep` | not measured |
| `m72-call-order-reach` | Frontend/Slice | Slice.NestedWrite.join: a call of the write's own operand (one it follows) does not separate it from an access beside it | tests/lean/StructsTests `d72_call_order_sep` | not measured |
| `m72-call-order-args` | Frontend/Slice | Slice.FullFacts.callee: an access in a call's arguments keeps counting as one no call may run with, so a write beside the call is not separated from it | tests/lean/StructsTests `d72_call_order_sep` | not measured |
| `m72-call-order-access` | Frontend/Slice | Slice.NestedWrite.pairAccess: a write in an operand, which a call there may follow, is not separated from the operator's access | tests/lean/StructsTests `d72_call_order_sep` | not measured |
| `m72-call-order-arms` | Frontend/Slice | Slice.ExprNode.facts: a call in one arm of a conditional counts as one that may run with the accesses of the other | tests/lean/StructsTests `d72_call_order_sep` | not measured |
| `m72-call-order-root-precede` | Frontend/Slice | Slice.fullChecks: a write that every call precedes still pairs with the root's store and read | tests/lean/StructsTests `d72_call_order_sep` | not measured |
| `m72-call-order-sure` | Frontend/Slice | Slice.FullFacts.seq: a call in an operand that may be skipped counts as settling the writes before it | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-many` | Frontend/Slice | Slice.fullChecks: an expression past the cap (64 accesses or 64 nested writes, counted before merging) passes the call-order check | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-call-order-base` | Frontend/Slice | Slice.Expr.ptrBase?: a pointer whose syntax shows no variable (a loaded pointer) is taken as into one variable, so its dereference meets no other variable | tests/lean/StructsTests `d72_call_order_base` | not measured |
| `m72-call-order-base-cast` | Frontend/Slice | Slice.Expr.ptrBase?: a conversion of a pointer into a variable keeps the variable | tests/lean/StructsTests `d72_call_order_base` | not measured |
| `m72-call-order-base-same` | Frontend/Slice | Slice.Expr.baseName?: a dereference adds a suffix to the variable's key, so a part reached through it no longer meets the variable itself (*&x against x) | tests/lean/StructsTests `d72_call_order_base` | not measured |
| `m72-call-order-base-member` | Frontend/Slice | Slice.Expr.baseName?: a member step adds a suffix to the variable's key, so a member no longer meets a whole access of the variable (x.m against x = y) | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `m72-call-order-base-p2p` | Frontend/Slice | Slice.Expr.ptrBase?: a pointer-to-pointer conversion keeps the variable | tests/lean/StructsTests `d72_call_order_conv` | not measured |
| `m72-call-order-size` | Frontend/Slice | Slice.sizeMayAlias: accesses of any two sizes count as possibly to one object | tests/lean/StructsTests `d72_call_order` | not measured |
| `m72-union-addr-decay` | Frontend/Slice | Slice.d72Node: a union member array's decay is not checked (`slice.union-addr`) | tests/lean/StructsTests `d72_union_addr` | not measured |
| `m72-union-addr-confined-linkage` | Frontend/Slice | Slice.confinedParam: the internal-linkage requirement is removed, so a function with external linkage counts as a confined callee | tests/lean/StructsTests `d72_union_addr_confined` | not measured |
| `m72-union-addr-confined-leak` | Frontend/Slice | Slice.ExprNode.leaksParam: an operand carrying the parameter or its value (an assignment, a call's argument, a comparison, a conversion, ++) is not a leak | tests/lean/StructsTests `d72_union_addr_confined` | not measured |
| `m72-union-addr-confined-addr` | Frontend/Slice | Slice.ExprNode.leaksParam: the address of an lvalue reached through the parameter (&p[1], p->arr) is not a leak | tests/lean/StructsTests `d72_union_addr_confined` | not measured |
| `m72-union-addr-confined-root` | Frontend/Slice | Slice.Expr.confines: a full expression that is the parameter's value itself (return p, an initialiser q = p) is not a leak | tests/lean/StructsTests `d72_union_addr_confined` | not measured |
| `m72-union-addr-confined-write` | Frontend/Slice | Slice.Expr.confines: a full expression dereferencing the parameter may write anything (through it, a global) | tests/lean/StructsTests `d72_union_addr_confined` | not measured |
| `m72-union-addr-confined-addrlocals` | Frontend/Slice | Slice.confinedParam: every automatic object of the callee counts as unreached, its address taken or not | tests/lean/StructsTests `d72_union_addr_confined` | not measured |
| `m72-check-hooked` | Frontend/Slice | Slice.checkAt: the decision-72 refusals are not part of the intake | tests/lean/StructsTests `d72_checked` | tests/run.sh (not measured) |

## Aggregates PR A: automatic structures without an initialiser

`Slice.checkCompInit` admits an automatic structure, or an array of
them, declared without an initialiser, unless it holds a union by value
at any depth, or the table lacks an entry its by-value walk needs
(`deepAll` fails for both), or it is `register`-like (`C.regLikeIn`;
docs/C-SEMANTICS.md, `c17-146`). `m4s-r1-union-init` was updated for the changed text (`some
c`), and `m4s-r3-comp-init-struct` now refuses a local of entry 0
alone (a structure holding no union) without an initialiser, which the
change admits.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `agg-a-union-unchecked` | Frontend/Slice | checkCompInit: a union, or a structure holding one, needs no initialiser unless `register`-like (the `regLikeIn` check survives) | tests/lean/StructsTests `comp_init` | not measured |
| `agg-a-union-shallow` | Frontend/Slice | checkCompInit: only the object's own entry asked to be no union | tests/lean/StructsTests `comp_init` | not measured |
| `agg-a-reglike-unchecked` | Frontend/Slice | checkCompInit: a `register`-like structure needs no initialiser | tests/lean/StructsTests `comp_init` | not measured |

## Aggregates: uninitialised unions whose members cover them (nauty's `struct sigaction`)

`Slice.checkCompInit` also admits, without an initialiser, an object
holding a union every member of which covers all of it
(`Slice.unionFull`: named, at offset 0, neither a bit-field nor
volatile, of an integer type other than `_Bool`, a pointer type,
`float` or `double`, of the union's size; docs/C-SEMANTICS.md,
`c17-13`, `c17-147`). `agg-a-union-unchecked` and `agg-a-union-shallow`
were updated for the changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `agg-u-union-full-any` | Frontend/Slice | checkCompInit: every union counts as covered (`unionFull` ignored) | tests/lean/StructsTests `comp_init` | not measured |
| `agg-u-union-full-size` | Frontend/Slice | unionFull: a member narrower than the union counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-offset` | Frontend/Slice | unionFull: a member at a nonzero offset counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-bitfield` | Frontend/Slice | unionFull: a bit-field member counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-unnamed` | Frontend/Slice | unionFull: an unnamed member counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-volatile` | Frontend/Slice | unionFull: a volatile member counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-bool` | Frontend/Slice | unionFull: a `_Bool` member counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-scalar` | Frontend/Slice | unionFull: a member of any type with a scalar size (`nullptr_t`) counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-empty` | Frontend/Slice | unionFull: a union with no member counts | tests/lean/StructsTests `union_full` | not measured |
| `agg-u-union-full-complete` | Frontend/Slice | unionFull: an incomplete union counts | tests/lean/StructsTests `union_full` | not measured |

## Aggregates PR B: structure assignment

The intake admits a structure assignment `l = r` where its value is
discarded (`Slice.checkExpr`, `Slice.isAggAssign`), of the shape
`Slice.aggAssignShape` (both designators and the conversion of one
entry, neither volatile; `Slice.checkNode`), of a structure
`Slice.copyOk` admits (`compOk`, no union, bit-field, `long double` or
volatile part at any depth, padding bytes allowed since the nauty padding lift, `copyTyOk`, and 1 to `maxCopySize` bytes;
`Slice.checkAggAssign`, from `compNode`), in its place: the whole full
expression or on a path from its root through successive comma operands
and casts to `void` (a comma with a structure assignment as its right
operand has the structure's type and is refused by `checkExpr`'s type
check, `slice.type`, independently of the placement and value-use checks; `agg-b-value-used`
exercises the value-use guard on `(x = y).a`), with operands holding no store, call (whatever its body does),
builtin (even a pure one) or `volatile` read, as elaborated AST nodes
(`__builtin_expect` and `__builtin_constant_p` are elaborated away
before the check, #358) (`Slice.checkAggPlaced`, from `d72Full`, added
after Codex round 1), and `Typed.node'` types it (`Typed.aggAssignOk`).
`copyTyOk` admits only integer, pointer, `float`, `double` (since the
Quake Q5 PR A), nonempty array and such structure members (no
`long double`, enumerated, atomic or complex one) and
checks a structure's size against `maxCopySize` before its bytes. Each mutant was run once (`scripts/mutation_check.py
-j 4`, without the artifact cache), except `agg-b-copy-float` and
`agg-b-copy-double` (Quake Q5 PR A), not yet run (the weekly hosted run
takes them; each removes one case that an `agg_copy_ty` assertion
expects). Not mutated: `copyOk`'s `0 < n`
(an empty structure is outside `compOk`) and `copyTyOk`'s
`layoutSize`-is-some conjunct (every type the other conjuncts admit has
a size), which no table `compOk` admits can tell apart.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `agg-b-value-used` | Frontend/Slice | checkExpr: a structure assignment's value used | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-value-used-flt` | Frontend/Slice | checkExpr (floats slice): a structure assignment's value used | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-is-agg` | Frontend/Slice | isAggAssign: no structure assignment recognised | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-rhs-shape` | Frontend/Slice | checkNode: a right operand that is no lvalue conversion admitted, unchecked | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-shape-unchecked` | Frontend/Slice | checkNode: `aggAssignShape` not checked | tests/lean/StructsTests `agg_assign_shape` | not measured |
| `agg-b-shape-entry` | Frontend/Slice | aggAssignShape: the four types need not be of one entry | tests/lean/StructsTests `agg_assign_shape` | not measured |
| `agg-b-shape-vol-l` | Frontend/Slice | aggAssignShape: a volatile left designator | tests/lean/StructsTests `agg_assign_shape` | not measured |
| `agg-b-shape-vol-r` | Frontend/Slice | aggAssignShape: a volatile right designator | tests/lean/StructsTests `agg_assign_shape` | not measured |
| `agg-b-copy-union` | Frontend/Slice | copyTyOk: a union copied | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-copy-complete` | Frontend/Slice | copyTyOk: an incomplete structure copied | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-fam` | Frontend/Slice | copyTyOk: a flexible array member's structure copied | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-bitfield` | Frontend/Slice | copyTyOk: a bit-field's structure copied | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-copy-vol-member` | Frontend/Slice | copyTyOk: a volatile member's structure copied | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-member-rec` | Frontend/Slice | copyTyOk: a member's type not checked (a member union is copied) | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-copy-arr-vol` | Frontend/Slice | copyTyOk: an array of volatile elements copied | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-arr-elem` | Frontend/Slice | copyTyOk: an array's element type not checked (an array of unions is copied) | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-copy-other` | Frontend/Slice | copyTyOk: any other type (`long double`) copied | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-nofuel` | Frontend/Slice | copyTyOk: a structure met with no fuel left copied (`copyTyAt`'s `noFuel` refusal dropped) | VerifiedCC/Frontend/CopyTyKernelTests `kernel_nofuel` | KILLED (2026-12-26) |
| `agg-b-copy-float` | Frontend/Slice | copyTyOk: a `float` member refused | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-double` | Frontend/Slice | copyTyOk: a `double` member refused | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-fuel` | Frontend/Slice | copyOk: fuel 1 | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-copy-compok` | Frontend/Slice | copyOk: `compOk` not asked (a packed structure copied) | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-copy-zero-len` | Frontend/Slice | copyTyOk: an array of no element copied | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-copy-size-inner` | Frontend/Slice | copyTyOk: no size bound at a structure | tests/lean/StructsTests `agg_copy_ty` | not measured |
| `agg-b-place-hooked` | Frontend/Slice | d72Full: `checkAggPlaced` not called | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-place-assign-arm` | Frontend/Slice | aggPlaced: the `.assign` arm weakened to `true` | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-place-nested` | Frontend/Slice | aggPlaced: a structure assignment inside a larger expression in place | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-place-scalar` | Frontend/Slice | aggPlaced: one inside a scalar assignment in place | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-place-operands` | Frontend/Slice | aggPlaced: operands with side effects | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-noeffect-volatile` | Frontend/Slice | noEffect: a volatile read has none | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-noeffect-other` | Frontend/Slice | noEffect: no node has one | tests/lean/StructsTests `agg_assign_placed` | not measured |
| `agg-b-copy-max` | Frontend/Slice | copyOk and copyTyOk: no bound of `maxCopySize` (either alone refuses; `agg-b-copy-size-inner` drops the inner one alone) | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-check-assign` | Frontend/Slice | checkAggAssign: every structure assigned | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-comp-hooked` | Frontend/Slice | compNode: `checkAggAssign` not called | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-typed-node` | Frontend/Typed | node': `aggAssignOk` dropped | tests/lean/StructsTests `agg_assign_source` | not measured |
| `agg-b-typed-lvalue` | Frontend/Typed | aggAssignOk: the right designator not typed | tests/lean/StructsTests `typed_agg_assign` | not measured |
| `agg-b-typed-shape` | Frontend/Typed | aggAssignOk: `aggAssignShape` not asked | tests/lean/StructsTests `typed_agg_assign` | not measured |
| `agg-b-typed-copyok` | Frontend/Typed | aggAssignOk: `copyOk` not asked | tests/lean/StructsTests `typed_agg_assign` | not measured |
| `agg-b-typed-conv` | Frontend/Typed | aggAssignOk: any conversion of a designator typed, not only the lvalue conversion | tests/lean/StructsTests `typed_agg_assign` | not measured |

## Quake Q5 PR C1a-i: a structure result returned in memory

The rules mutated here are `C.retInMem`, `C.DefCovered`, `C.inShapes`,
`C.InArgs`, `C.EnvRespOK` (through `C.InArgsDecode`), `C.Step.retOut`
and `C.Step.retOutMemGone`; see their definitions. The twelve
mutations below, of a bound, a premise or a case, are not yet run (the
weekly hosted run takes them); each changes a rule one assertion of
`VerifiedCC/C/SemTestsRetMem.lean` rejects.

The same PR re-anchored the 23 mutations whose hunks quoted a call in's
`OfAbiList` premise, `Act.start` in a call in's binding, `CallInShape`'s
shapes or `DefCovered`'s result clause (`c-r2-callin-ub-event`,
`fknr-callinub-always`, `m50-defcov-sig`, `m50-defcov-ret`,
`c1-callinshape-covered`, `c1-callinshape-shapes`,
`c1-callinshape-nonatomic`, `c1-step-callin-covered`,
`c1-step-callinvol-covered`, `c1-step-callinub-covered`,
`rf-envresp-decode-callin`, `cv-callin-before`, `cv-callinvol-before`,
`cv-callinub-before`, `atom-callin-nonatomic` and the eight
`cs-admits-*`), to `InArgs` and `Act.startIn`, with unchanged tests.
For a result not returned in memory, the separate reads of a call in's
arguments as the parameters' non-atomic types are now `InArgs.scalar`'s
one (`InArgs.mem` and `InArgsDecode` have their own), so
`atom-callin-nonatomic` mutates that branch for every rule that uses
`InArgs`, and `atom-envviol-nonatomic` and `atom-callinvol-nonatomic` are
withdrawn.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `q5-retinmem-size` | C/AbiDomain | retInMem: a structure of more than 8 bytes returned in memory | C/SemTestsRetMem `not_retInMem_16` | not measured |
| `q5-retinmem-union` | C/AbiDomain | retInMem: a union returned in memory | C/SemTestsRetMem `not_retInMem_union` | not measured |
| `q5-retinmem-complete` | C/AbiDomain | retInMem: an incomplete structure returned in memory | C/SemTestsRetMem `not_retInMem_incomplete` | not measured |
| `q5-retinmem-target` | C/AbiDomain | retInMem: on any target (AArch64 included) | C/SemTestsRetMem `not_retInMem_aarch64` | not measured |
| `q5-defcov-retmem` | C/AbiDomain | DefCovered: a result returned in memory not covered | C/SemTestsRetMem `s_covered` | not measured |
| `q5-inshapes-addr` | C/Step | inShapes: no address first | C/SemTestsRetMem `s_inShapes` | not measured |
| `q5-inargs-scalar-retinmem` | C/Step | InArgs.scalar: a result returned in memory read without its address | C/SemTestsRetMem `no_inArgs_nil` | not measured |
| `q5-inargs-mem-resolve` | C/Step | InArgs.mem: the address need not resolve to an object of the result's size and alignment | C/SemTestsRetMem `short_no_inArgs` | not measured |
| `q5-inargs-mem-volatile` | C/Step | InArgs.mem: the result object may have a volatile part | C/SemTestsRetMem `vol_no_inArgs` | not measured |
| `q5-callin-noslot` | C/Step | Step.callIn: a call in allocates a hidden block before it binds the parameters, as the removed result slot did | C/SemTestsRetMem `good_callIn` | not measured |
| `q5-respok-resolve` | C/Step | EnvRespOK: a call in's result object looked for in the memory before its operations | C/SemTestsRetMem `bad_respOK` | not measured |
| `q5-retout-nodest` | C/Step | Step.retOut: a return with a result object may skip the store | C/SemTestsRetMem `ret_dest_steps` | not measured |
| `c17-gone-writable` | C/Step | Step.retOutMemGone: a result object with a const bit is no violation (stuck return) | C/SemTestsRetMem `const_gone_envWrong` | not measured |
| `q5-gone-wrong` | C/Step | Step.retOutMemGone: undefined, not the environment's violation | C/SemTestsRetMem `gone_envWrong` | not measured |

## Quake Q5 C2-int: an internal call whose result is returned in memory

The rules mutated here are `C.CallStep.internalMem`, `C.Step.tmpsEnd`,
`C.Step.retInternal`, `C.Step.retInternalMem`, `C.Step.asmConflictTmpsUB`
and `C.ExprCont.asmConflict`; see their definitions. The seven mutations
below, of a premise, a case or a result, are not yet run (the weekly
hosted run takes them). Each changes a rule that one assertion of
`VerifiedCC/C/SemTestsInternalMem.lean` or `VerifiedCC/C/SemTestsAsm.lean`
rejects. The same PR re-laid out the premises of `Step.retInternal`,
`CallStep.internalMem` and `CallStep.internalMemVol`, so that the hunks of `c-r1-call-settle`,
`c-r1-call-identical`, `c-r1-dangling-arg`, `va-internal-variadic`,
`va-internalvol-variadic`, `cc-retinternal-bycall`,
`cc-retinternal-plugret` and `atom-param-nonatomic` again match once,
with their tests kept (adapted to the new premises).

| Mutation | Module | Change | Test | Kill |
|---|---|---|---|---|
| `q5-c2-tmpsend-free` | C/Step | Step.tmpsEnd: the temporaries are not freed | C/SemTestsInternalMem `tmps_end` | not measured |
| `q5-c2-tmpsend-base` | C/Step | Step.tmpsEnd: the temporaries stay in the activation's base | C/SemTestsInternalMem `tmps_end` | not measured |
| `q5-c2-internalmem-tmp` | C/Step | CallStep.internalMem: the result object is no temporary of the full expression | C/SemTestsInternalMem `call_mem` | not measured |
| `q5-c2-retmem-nostore` | C/Step | Step.retInternalMem: the caller resumes from the memory before the store | C/SemTestsInternalMem `ret_mem_stores` | not measured |
| `q5-c2-retinternal-any` | C/Step | Step.retInternal: a result returned in memory may be returned directly | C/SemTestsInternalMem `ret_mem_only` | not measured |
| `q5-c2-asmconflict-tmps` | C/Step | Step.asmConflictTmpsUB: no conflict under a call's temporaries is undefined | C/SemTestsAsm `asm_conflict_tmps_ub` | not measured |
| `q5-c2-asmconflict-def` | C/Step | ExprCont.asmConflict: no conflict seen under a call's temporaries | C/SemTestsAsm `asm_vol_rmw_read_conflict_tmps_ub` | not measured |

## Quake Q5 PR C1a-ii: a call out whose result is returned in memory

The rules mutated here are `C.CallStep.external`,
`C.CallStep.externalMem` and `C.CallStep.placeMemRefused`, `C.RetShape`, `C.ExtRetVal`, `C.Step.extRet`,
`C.Step.extRetNoreturnUB`, `C.EnvViolation`, `C.EnvRespOK` and
`C.SigCovered`; see their definitions. The fourteen mutations below (a fifteenth, `q5-extretval-nofree`, was removed by PR C2-ext, below) have
not yet had a hosted run (the weekly hosted run takes them; local runs
are recorded under PR C2-ext, below); each changes a rule one
assertion of `VerifiedCC/C/SemTestsCallOutMem.lean`,
`VerifiedCC/C/SemTestsCallOutMemPlace.lean` or
`VerifiedCC/C/SemTestsHandoff.lean` is meant to reject. The trackers'
`ExtCallAt.mem` has none: `TrackerTheorems/` is outside the mutations'
scope (*Scope*), and `ExtCallAt.of_step` does not build without it.

The same PR re-anchored 23 mutations whose hunks quoted text it changed,
with the same named targets:

* `c-callext-defined`, `flt-ext-ret`, `c-r4-pre-log`,
  `c-237-pre-after-share` and `m4sv-extcall-unit` quoted premises
  `CallStep.externalMem` and `CallStep.placeMemRefused` repeat; they mutate `CallStep.external` only,
  their hunks widened to text only it has.
* `c-contract-extret`, `extret-decode-before-ops`, `cc-extret-bycall`,
  `cc-extret-plugret`, `c-extret-guard`, `h699-extret-pop` and
  `h699-extret-last` quote `Step.extRet`, which reads the result with
  `ExtRetVal` and resumes with no temporary.
* `atom-extret-nonatomic` and `m4sv-extret-step-unit` mutate
  `ExtRetVal`'s read of a result in registers, the `OfAbiRet` that
  `Step.extRet`, `EnvViolation` and `EnvRespOK` now share.
  `m4sv-envviolation-extret-unit` reads `EnvViolation`'s result as an
  activation of unit 0's (`{ a with unit := 0 }`), and
  `c1-envviol-extret-conv` and `rf-envresp-decode` drop the
  `ExtRetVal` clause.
* `c1-retshape-val` and `c1-retshape-unit` quote `RetShape`'s shape,
  which asks INTEGER 64 bits for a result returned in memory;
  `c1-retshape-unit` reads both the `retInMem` test and the shape with
  unit 0's tables.
* `m50-sig-proto` quotes `SigCovered`, which covers a call out whose
  result is returned in memory.
* `sg-noreturn-ext-abi`, `atom-noreturn-nonatomic` and
  `ea-noreturn-enums` quote `Step.extRetNoreturnUB`, which reads the
  result with `ExtRetVal`; the last two put back an `OfAbiRet` read with
  the mutated type or table.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `q5-ext-retinmem` | C/Step | CallStep.external: a result returned in memory with no temporary | C/SemTestsCallOutMem `call_out_mem` | not measured |
| `q5-extmem-dest` | C/Step | CallStep.externalMem: the pending frame does not keep the temporary | C/SemTestsCallOutMem `call_out_mem` | not measured |
| `q5-retshape-mem` | C/Step | RetShape: a result returned in memory answered in the result type's shape | C/SemTestsCallOutMem `retShape_mem` | not measured |
| `q5-extretval-ofabiret` | C/Step | ExtRetVal: a result returned in memory read as OfAbiRet reads it | C/SemTestsCallOutMem `extRetVal_reads` | not measured |
| `q5-extret-reset` | C/Step | Step.extRet: the resumed activation keeps its `Act.outDest` (the temporary's designation), not cleared | C/SemTestsCallOutMemPlace `extRet_outDest` | not measured |
| `q5-noreturn-extretval` | C/Step | Step.extRetNoreturnUB: the result read as OfAbiRet reads it | C/SemTestsCallOutMem `noreturn_mem_ret_ub` | not measured |
| `q5-sig-outbound-mem` | C/AbiDomain | SigCovered: a call out with a result returned in memory not covered | C/SemTestsCallOutMem `sig_outbound_mem` | not measured |
| `q5-envviol-ofabiret` | C/Step | EnvViolation: a return checked as OfAbiRet reads it | C/SemTestsCallOutMem `mem_ret_no_violation` | not measured |
| `q5-respok-ofabiret` | C/Step | EnvRespOK: a return admitted only as OfAbiRet reads it | C/SemTestsCallOutMem `mem_ret_respOK` | not measured |
| `q5-placemem-refused` | C/Step | CallStep.placeMemRefused: an unplaceable temporary undefined, not refused | C/SemTestsCallOutMemPlace `call_mem_refused` | not measured |
| `q5-placemem-noplace` | C/Step | CallStep.placeMemRefused: refused where the temporary can be placed | C/SemTestsCallOutMemPlace `call_mem_refused` | not measured |
| `q5-extmem-untyped` | C/Step | CallStep.externalMem: the temporary has the result's declared type, so the callee cannot write a `const` member's bytes, and a `volatile` member keeps the temporary from being a callback's result object | C/SemTestsCallOutMem `call_out_mem_untyped` | not measured |
| `q5-extmem-push` | C/Step | CallStep.externalMem: the call out pushes no view | C/SemTestsHandoff `external_pushes` | not measured |
| `q5-placemem-pre` | C/Step | CallStep.placeMemRefused: refused whether or not the precondition holds | C/SemTestsCallOutMemPlace `refused_needs_pre` | not measured |

## Quake Q5 PR C2-ext: a call out's result buffer lives until the end of the full expression

The rules mutated here are `C.CallStep.externalMem` and `C.ExtRetVal`.
PR C2-ext removed `q5-extretval-nofree` (the return no longer frees the
buffer), re-anchored `q5-extmem-dest`, `q5-extmem-untyped`,
`q5-extmem-push`, `q5-placemem-refused` and `q5-placemem-noplace` on
the new text of `externalMem` and `placeMemRefused` (the buffer is
placed with `Mem.Reveal` and shared, not exposed, and no longer converted
with `ToAbi`), with the same named targets, and added the four below,
each killed by its named test in VerifiedCC/C/SemTestsCallOutMem.lean
when run locally.

Until the move below, `q5-placemem-refused` (the refusal of an
unplaceable buffer made undefined) came out ELSEWHERE: the proof of
`SemTestsVarargs.vaCallOut_no_ub` (`| call _ hcs => subst hw; cases
hcs`) failed first, in a module `SemTestsCallOutMem` imports through
`SemTestsRetMem`, so its named test `call_mem_refused` was not reached.
That theorem's statement still holds: its hypothesis `VaCallOut` needs a
callee defined in a unit (`.function (some u) sym`), and
`placeMemRefused` an external one (`.function none sym`), so the new
`.wrong` step only adds a constructor case that `cases` cannot close by
itself. `call_mem_refused`, `refused_needs_pre` (the target of
`q5-placemem-pre`, which breaks `call_mem_refused`'s proof too) and
`extRet_outDest` (the target of `q5-extret-reset`, which
`Progress/Pres.lean`'s rewrite of the reset can hide the same way) are now in
VerifiedCC/C/SemTestsCallOutMemPlace.lean, which imports only the
semantics and `SemTestsRetMemFixtures`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `q5-c2e-extretval-free` | C/Step | ExtRetVal: the return frees the temporary before the end of the full expression | C/SemTestsCallOutMem `extRetVal_keeps` | not measured |
| `q5-c2e-extmem-tmp` | C/Step | CallStep.externalMem: the temporary not among the full expression's temporaries | C/SemTestsCallOutMem `call_out_mem_tmps` | not measured |
| `q5-c2e-extmem-base` | C/Step | CallStep.externalMem: the temporary not in the caller's base | C/SemTestsCallOutMem `call_out_mem_tmps` | not measured |
| `q5-c2e-extmem-exposed` | C/Step | CallStep.externalMem: the buffer is exposed, so it becomes a candidate for an integer-to-pointer conversion | C/SemTestsCallOutMem `call_out_mem_unexposed` | not measured |

## Quake Q5 PR C2, F2: the environment may not write a call out's result buffer after the return

The rules mutated here are `C.Step.extRet` (which marks the buffer,
`Mem.endEnvWrite`), `C.Mem.EnvOps.write` (which reads the mark through
`Block.EnvWritable`) and `C.Mem.envView` (which erases it from an `asm`
block's contract's view), `C.Step.envPlaceUB` (whose "no execution
completes" clause is judged with the marks erased, `Mem.eraseEnvMarks`)
and `C.EnvViolation`'s `callInUncovered` arm (whose `EnvBadOps` arm
judges the target after a prefix of the operations the environment may
make, so that a marked write after a read that makes the callee
callable is still classified), and `C.InitMem`'s `noEnvMark` (no startup
block is marked).
Each of the six below is killed by its named test when run locally. `q5-envops-write-mark` also breaks
`Proof.CStep.envOps_widen`, which `SemTestsCallOutMem` imports, so its
test is in VerifiedCC/C/SemTestsCallOutMemPlace.lean; so is
`q5-envplace-erase`'s, since the proofs elsewhere that use the erased
clause break under it too. That test's fixture rebuilds
`SemTestsCallSpec.mFrI` there, and the mutant makes the test false, not
only its proof.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `q5-extret-envnowrite` | C/Step | Step.extRet: the return does not mark the temporary, so the environment may still write it | C/SemTestsCallOutMem `write_after_return_bad` | not measured |
| `q5-envops-write-mark` | C/Env | EnvOps.write: the environment's write ignores the mark | C/SemTestsCallOutMemPlace `no_env_write_marked` | not measured |
| `q5-envview-mark` | C/Env | Mem.envView: an `asm` block's contract sees the mark | C/SemTestsCallOutMem `envView_after_return` | not measured |
| `q5-envplace-erase` | C/Step | Step.envPlaceUB: no completing execution judged on the marked memory | C/SemTestsCallOutMemPlace `marked_write_no_fallback` | not measured |
| `q5-uncov-prefix` | C/Step | EnvViolation (callInUncovered): in the EnvBadOps arm, the target is judged before the operations | C/SemTestsCallInVis `uncovered_after_reads_marked` | not measured |
| `q5-initmem-mark` | C/Program | InitMem.noEnvMark: a startup memory may mark a block | C/SemTestsEvalOrderSteps `m0M_not_init` | not measured |

## #440 PR 3b: conversions between pointers and integers

The intake predicates `Slice.ptrToIntConv` and `Slice.intToPtrConv`,
the `Slice.tcIn` and `Slice.punBase` arms for a conversion from an
integer, `Slice.directBase`'s lack of one, `Slice.checkStaticInit`'s refusal of
a retained pointer-to-integer conversion and `Expr.readsNothing`'s
classification of both conversions as impure for the initialiser checks,
and `Slice.intToPtrSiblingAt?`'s refusal of an integer-to-pointer conversion
beside another impure value of the same initialiser (docs/C-SEMANTICS.md, *Lifted by #440 PR 3b*). Each mutant but
`m440b-inttoptr-sibling` was run once (`scripts/mutation_check.py -j 4`,
without the artifact cache) and killed by the named test;
`m440b-inttoptr-sibling`, added in review, has not been run (its killing
test is the one it is listed with, to be confirmed by the weekly run).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m440b-ptrtoint-bool` | Frontend/Slice | Slice.ptrToIntConv: a pointer-to-integer conversion to _Bool is admitted | tests/lean/IntakeTests `conv_ptr_int_edges` | not measured |
| `m440b-inttoptr-src` | Frontend/Slice | Slice.intToPtrConv: any operand type converts to a pointer | tests/lean/IntakeTests `conv_ptr_int_edges` | not measured |
| `m440b-tcin-inttoptr` | Frontend/Slice | Slice.tcIn: a conversion from an integer is not type-changing, so a member access through it passes slice.pun | tests/lean/IntakeTests `intToPtr_pun` | not measured |
| `m440b-punbase-inttoptr` | Frontend/Slice | Slice.punBase: a conversion from an integer is not a base, so an element access through it is refused | tests/lean/IntakeTests `intToPtr_pun` | not measured |
| `m440b-pure-conv` | Frontend/Slice | Expr.readsNothing: a conversion between a pointer and an integer is pure, so an out-of-order initialiser or a GNU range may reorder or replicate it | tests/lean/IntakeTests `ptr_int_conv_impure` | not measured |
| `m440b-inttoptr-sibling` | Frontend/Slice | Slice.intToPtrSiblingAt?: an integer-to-pointer conversion with another impure value of the same initialiser is admitted | tests/lean/IntakeTests `intToPtr_sibling` | not measured |
| `m440b-static-ptrtoint` | Frontend/Slice | Slice.checkStaticInit: a pointer-to-integer conversion in a static initializer is admitted | tests/lean/IntakeTests `static_ptrToInt_rejected` | not measured |

## `void *` in the intake (milestone 4, decision 46)

`void *` is a slice type (`Slice.Ty.void`, a pointer's target only), the
conversions between pointer types of the slice pass the type check
(`Slice.ptrToPtrConv`; the guards below restrict their forms), and arithmetic on `void *` is refused
(`Slice.checkNoVoidArith`; docs/design/SLICES.md, *`void *`*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `vp-void-out` | Frontend/Slice | CType.slice?: `void *` is no slice type | tests/lean/VoidPtrTests `voidptr_types` | tests/intake/accept/voidptr.c (not measured) |
| `vp-void-qual` | Frontend/Slice | CType.slice?: a pointer to `volatile void` is `void *` | tests/lean/VoidPtrTests `voidptr_qualified` | not measured |
| `vp-void-const` | Frontend/Slice | CType.slice?: a pointer to `const void` is no slice type | tests/lean/VoidPtrTests `voidptr_qualified` | tests/intake/accept-libc/memcpy.c (not measured) |
| `vp-ptrconv-identity` | Frontend/Slice | ptrToPtrConv: only pointer types of equal pointee slice types (qualifiers erased) | tests/lean/VoidPtrTests `voidptr_conversions` | tests/intake/accept/voidptr.c (not measured) |
| `vp-void-arith` | Frontend/Slice | checkNoVoidArith: arithmetic on `void *` accepted | tests/lean/VoidPtrTests `voidptr_outside` | tests/intake/reject/voidptr.c (not measured) |
| `vp-condarms-off` | Frontend/Slice | checkCondArms: the mixed-arm rejection (`slice.expr`) removed; a mixed conditional cast is then refused only where `tcIn` holds and `goodPun` fails (`slice.pun`), or by `slice.conv` (a round trip such as `((union u *)(k ? (void *)p : (void *)&g))->c` is admitted) | tests/lean/VoidPtrTests `voidptr_outside` | tests/intake/reject/voidptr-cond.c (not measured) |
| `vp-condarms-all` | Frontend/Slice | mixed: any two starts count as mixed | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-onearm` | Frontend/Slice | startsCls: only a conditional's first arm is a start | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-nested` | Frontend/Slice | mixedConv: an unconverted conditional's second arm is not walked | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-addrderef` | Frontend/Slice | mixedConv: `&*q` not looked through in array mode (element and member-base mode still follow it, through `mixedLv`) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-arrmode` | Frontend/Slice | mixedConv: an index other than the literal 0 (`q[i]`) keeps `C.elemRepr` (`q[0]` keeps it anyway) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-deep` | Frontend/Slice | mixedConv: a conversion's starts are not walked | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-paststart` | Frontend/Slice | mixedConv: a conditional below a conversion's start is judged only when an arm converts (`*(unsigned char *)(void *)((k ? g.b : &g.c) + (k ? 1 : 0))` loses its `slice.expr`, keeping `slice.union-addr`) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-toplevel` | Frontend/Slice | checkCondArms: a conditional above every conversion is judged even when neither arm converts (`*(k ? &g.c : q)` gains `slice.expr` beside its `slice.union-addr`) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-memberaddr` | Frontend/Slice | mixedStarts: a member's address not looked through | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-memberdecay` | Frontend/Slice | mixedStarts: a member array's decay not looked through | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-lvmember` | Frontend/Slice | mixedLv: a member access not followed to its structure or union | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-member` | Frontend/Slice | checkMemberCondArms: skipped for member accesses (neither the member base's mixed arms by `C.ptrCast` nor its `slice.pun`; `*q` is still checked) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-startsaddrderef` | Frontend/Slice | startsCls: a chain stops at `&*q` | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-mixedaddrderef` | Frontend/Slice | mixedStarts: `&*q` taken for a start | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-convin` | Frontend/Slice | mixedConv: a conditional above every conversion is never judged (`*(k ? (char *)(void *)&g.c : q)` loses its `slice.expr`, keeping `slice.union-addr`) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-convin-identity` | Frontend/Slice | convIn: a qualifier-only `pointerToPointer` node counts | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-align-restored` | Frontend/Slice | checkNode (its `.conv` arm): the scalar size refusal restored (before #755 PR 2: `(int *)(unsigned char *)p` refused) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-direct-lvalue` | Frontend/Slice | directBase: a pointer read from an object not a recognised base | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-direct-call` | Frontend/Slice | directBase: a call's result not a recognised base | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-starttc-identity` | Frontend/Slice | startsTC: every start changes the type | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-starttc-chain` | Frontend/Slice | startsTC: a chain not followed past a conversion | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-pun-off` | Frontend/Slice | checkCondArms: the `slice.pun` check removed (the mixed-arm rejection stays, so a mixed conditional cast is still refused) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-pun-member` | Frontend/Slice | goodPun: a member access through a type-changing conversion of a direct base recognised (since #599's C2, killed by a call's result, `((union u *)h())->c`) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `c2-unseq-off` | Frontend/Slice | fullChecks: the `slice.pun-unseq` refusal removed | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `c2-pun2-member` | Frontend/Slice | Expr.facts: a member of `*q` admitted only by memberPun does not count for pun2 | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `c2-pun2-byte` | Frontend/Slice | pun2: only a one-byte access counts, not an aggregate operand (`->t` of `->t.c`) | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `c2-pun2-deref` | Frontend/Slice | Expr.facts: a converted `*q` admitted only by memberPun does not count for pun2 | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `c2-memberpun-base` | Frontend/Slice | memberPun: no member of `*q` admitted | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `c2-memberpun-addrpath` | Frontend/Slice | memberPun: an element of a member array not admitted by `C.addrPath` | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `pun-rd-off` | Frontend/Slice | checkCondArms: a read in place is not exempt (the `slice.pun` read lift undone) | tests/lean/IntakeTests `pun_read_in_place` | not measured |
| `pun-rd-member` | Frontend/Slice | checkNode's `.member` arm: the member access's own check takes it as read in place (a byte member store through a converted pointer is in) | tests/lean/IntakeTests `pun_read_in_place` | not measured |
| `pun-rd-decay-value` | Frontend/Slice | checkNode's `.conv` arm: an array decay passes `rd` although its value is used | tests/lean/IntakeTests `pun_read_in_place` | not measured |
| `pun-rd-ptradd` | Frontend/Slice | checkNode's `.ptrAdd` arm: pointer arithmetic passes `rd` to its pointer operand unread | tests/lean/IntakeTests `pun_read_in_place` | not measured |
| `pun-rd-deref` | Frontend/Slice | checkNode's `.deref` arm: a dereference of a decay passes `rd` although its designation is not read (`&*` of a member array) | tests/lean/IntakeTests `pun_read_in_place` | not measured |
| `pun-premise-deref` | Frontend/Slice | Expr.derefBase: a write through a dereference is not risky (the read lift's premise) | tests/lean/IntakeTests `pun_read_premise` | not measured |
| `vp-pun-index` | Frontend/Slice | goodPun: an index on a recognised chain not recognised | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-tcin-void` | Frontend/Slice | tcIn: a conversion to `void *` is judged by `startsTC` | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-tcin-arith` | Frontend/Slice | tcIn: pointer arithmetic not walked | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-convin-null` | Frontend/Slice | convIn: a `void *` null pointer constant converted to another pointer type does not count | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-startsaddzero` | Frontend/Slice | startsCls: a chain stops at `q + 0` | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-condarms-mixedaddzero` | Frontend/Slice | mixedStarts: `q + 0` taken for a start | tests/lean/VoidPtrTests `voidptr_outside` | not measured |
| `vp-ptrcast-chain` | C/Expr | ptrCast: a pointer conversion judged against its own operand, not the chain's start | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-elemrepr-chain` | C/Expr | elemRepr: the same, for `*(T *)(void *)&m` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-arrrepr-assign` | C/Expr | arrRepr: an assignment not followed to its right operand (`(q = g.b)[1]` flagged) | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-arrrepr-chain` | C/Expr | arrRepr: a pointer conversion judged against its own operand, so `((unsigned char *)(void *)g.b)[1]` is flagged | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-keep` | C/Expr | ptrConvQualOnly: a chain is not followed past a pointer conversion | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-comma` | C/Expr | ptrConvQualOnly: a chain stops at a comma expression | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-assign` | C/Expr | ptrConvQualOnly: a chain stops at an assignment | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-elemrepr-assign` | C/Expr | elemRepr: an assignment is not looked through | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-cond` | C/Expr | ptrConvQualOnly: a chain stops at a conditional | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-cond-one` | C/Expr | ptrConvQualOnly: one arm of a conditional suffices | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-addrderef` | C/Expr | ptrConvQualOnly: a chain stops at `&*q` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-ptrcastbase-addrderef` | C/Expr | ptrCastBase: `&*q'` judged by `ptrCast q'`, not followed to its starts | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-elemreprbase-addrderef` | C/Expr | elemReprBase: the same, by `elemRepr q'` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-arrreprbase-addrderef` | C/Expr | arrReprBase: the same, by `arrRepr q'` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-convbase-addzero` | C/Expr | ptrConvQualOnly: a chain stops at `q + 0` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-ptrcastbase-addzero` | C/Expr | ptrCastBase: `q' + 0` judged by `ptrCast q'` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-elemreprbase-addzero` | C/Expr | elemReprBase: `q' + 0` judged by `elemRepr q'` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-arrreprbase-addzero` | C/Expr | arrReprBase: `q' + 0` judged by `arrRepr q'` | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |
| `vp-base-cond` | C/Expr | elemReprBase: a conditional's arms are not followed to their starts | C/SemTestsCharMember `void_roundtrip_lvalues` | not measured |

The `cm-*` mutations of the `pointerToPointer` arms of `ptrCast`,
`elemRepr` and `arrRepr` (`cm-ptrcast-conv`, `cm-elemrepr-qualconv`,
`cm-elemrepr-anyconv`, `cm-arrrepr-qualconv`, `cm-arrrepr-anyconv`) are
anchored on the arms as they now read, with `ptrConvQualOnly` and the
`...Base` helpers (Codex round 2 on #221); `cm-elemrepr-default` on
`elemRepr`'s own fallback, not `elemReprBase`'s (Codex round 7).

## The ABI relation (decision 50, PR B)

The definitions of `Target/X64/Abi.lean` (`InWindow`, `ArgsAt`, `AlOk`,
`RetAt`, `AbiMatch`, `Touches`, `AccsMatch`, `EvMatch`) and
`C/AbiDomain.lean` (`abiInt`, `abiScalar`, `RetCovered`, `SigCovered`, `DefCovered`;
docs/design/ABI-MATCH.md, section 4), tested directly by
`VerifiedCC/Target/AbiTests.lean`, which imports only them. The first
66 mutants were run together after Codex's seventh review of PR #260
(`scripts/mutation_check.py -j 4`, without the artifact cache), and
`m50-defcov-*`, `m50-accs-rest` and `m50-accs-missing` after its
eighth, and the `m50-sig-*`/`m50-defcov-*` rows of the restructured
predicates and `m50-touches-range` after its ninth, and the
`m50-defcov-*` rows again after its tenth to thirteenth, with the
`m50-sig-enum-*` rows after its twelfth; each was killed by the named
test.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `m50-inwindow` | Target/X64/Abi | InWindow: a stack argument may lie above the window | Target/AbiTests `not_argsAt_stack_window` | not measured |
| `m50-argsat-bytes` | Target/X64/Abi | ArgsAt: an argument's place need not hold its bytes | Target/AbiTests `not_argsAt_swapped` | not measured |
| `m50-al-count` | Target/X64/Abi | AlOk: %al need not count the vector registers used | Target/AbiTests `not_alOk_double` | not measured |
| `m50-al-max` | Target/X64/Abi | AlOk: %al may exceed 8 | Target/AbiTests `not_alOk_nine` | not measured |
| `m50-retat-bytes` | Target/X64/Abi | RetAt: the result registers need not hold the result | Target/AbiTests `not_retAt_int128_swapped` | not measured |
| `m50-callout-addr` | Target/X64/Abi | AbiMatch: a call out may reach any address | Target/AbiTests `not_abiMatch_callOut_addr` | not measured |
| `m50-callout-args` | Target/X64/Abi | AbiMatch: a call out's arguments need not be placed | Target/AbiTests `not_abiMatch_callOut_args` | not measured |
| `m50-callout-al` | Target/X64/Abi | AbiMatch: a call out need not set %al | Target/AbiTests `not_abiMatch_callOut_al` | not measured |
| `m50-callout-df` | Target/X64/Abi | AbiMatch: a call out may have the direction flag set | Target/AbiTests `not_abiMatch_df` | not measured |
| `m50-callout-align` | Target/X64/Abi | AbiMatch: a call out need not align the stack | Target/AbiTests `not_abiMatch_misaligned` | not measured |
| `m50-callin-addr` | Target/X64/Abi | AbiMatch: a call in may be at any address | Target/AbiTests `not_abiMatch_callIn_addr` | not measured |
| `m50-callin-args` | Target/X64/Abi | AbiMatch: a call in's arguments need not be placed | Target/AbiTests `not_abiMatch_callIn_args` | not measured |
| `m50-extret` | Target/X64/Abi | AbiMatch: an environment return's result need not be placed | Target/AbiTests `not_abiMatch_extRet` | not measured |
| `m50-retout` | Target/X64/Abi | AbiMatch: a return out's result need not be placed | Target/AbiTests `not_abiMatch_retOut` | not measured |
| `m50-mainexit-name` | Target/X64/Abi | AbiMatch: main's return is any external call | Target/AbiTests `not_abiMatch_mainExit_name` | not measured |
| `m50-mainexit-status` | Target/X64/Abi | AbiMatch: main's return is exit of any status | Target/AbiTests `not_abiMatch_mainExit_status` | not measured |
| `m50-touches-hi` | Target/X64/Abi | Touches: an access must start below the range's start, not its end | Target/AbiTests `not_accsMatch_unmatched_vol` | not measured |
| `m50-touches-lo` | Target/X64/Abi | Touches: an access straddling a range's start does not touch it | Target/AbiTests `not_accsMatch_unmatched_straddle` | not measured |
| `m50-accs-skip` | Target/X64/Abi | AccsMatch: an unmatched access may touch a volatile range | Target/AbiTests `not_accsMatch_unmatched_vol` | not measured |
| `c1-accs-unread` | Target/X64/Abi | AccsMatch: a volatile event's value may be unread | Target/AbiTests `not_accsMatch_vol_unread` | not measured |
| `m50-accs-bytes` | Target/X64/Abi | AccsMatch: a volatile access need not have the value's bytes | Target/AbiTests `not_accsMatch_vol_value` | not measured |
| `m50-accs-kind` | Target/X64/Abi | AccsMatch: a read may be a volatile write | Target/AbiTests `not_accsMatch_kind` | not measured |
| `m50-sig-ret` | C/AbiDomain | RetCovered: any result type is covered | Target/AbiTests `not_sigCovered_struct_ret` | not measured |
| `m50-sig-param` | C/AbiDomain | SigCovered: any parameter type is covered | Target/AbiTests `not_sigCovered_longDouble` | not measured |
| `m50-sig-float` | C/AbiDomain | abiScalar: long double is a scalar of the slice | Target/AbiTests `not_sigCovered_longDouble` | not measured |
| `m50-sig-valist` | C/AbiDomain | SigCovered: a call in may take a va_list | Target/AbiTests `not_sigCovered_vaList_in` | not measured |
| `m50-sig-variadic` | C/AbiDomain | SigCovered: a call in may be variadic | Target/AbiTests `not_sigCovered_printf_in` | not measured |
| `m50-touches-empty` | Target/X64/Abi | Touches: an empty access touches a range it lies in | Target/AbiTests `accsMatch_empty` | not measured |
| `m50-accs-width` | Target/X64/Abi | AccsMatch: a volatile access may have fewer bytes than the value's width | Target/AbiTests `not_accsMatch_vol_width` | not measured |
| `m50-argbytes-ret` | Target/X64/Abi | argBytes: a stack argument's offset is from %rsp, not above the return address | Target/AbiTests `argsAt_stack` | not measured |
| `m50-argbytes-none` | Target/X64/Abi | argBytes: a stack argument is never readable | Target/AbiTests `argsAt_stack` | not measured |
| `m50-al-exact` | Target/X64/Abi | AlOk: %al must be the exact count | Target/AbiTests `alOk_bound` | not measured |
| `m50-regval-xmm0` | Target/X64/Abi | regVal: %xmm0 holds nothing | Target/AbiTests `retAt_double` | not measured |
| `m50-callin-ops` | Target/X64/Abi | AbiMatch: a call in's operations need not be the machine's | Target/AbiTests `not_abiMatch_callIn_ops` | not measured |
| `m50-extret-ops` | Target/X64/Abi | AbiMatch: an environment return's operations need not be the machine's | Target/AbiTests `not_abiMatch_extRet_ops` | not measured |
| `m50-envstep-ops` | Target/X64/Abi | AbiMatch: an environment step's operations need not be the machine's | Target/AbiTests `not_abiMatch_envStep_ops` | not measured |
| `m50-exit-status` | Target/X64/Abi | AbiMatch: an exit's status need not be the machine's | Target/AbiTests `not_abiMatch_exit_status` | not measured |
| `m50-exit-ops` | Target/X64/Abi | AbiMatch: an exit's operations need not be the machine's | Target/AbiTests `not_abiMatch_exit_ops` | not measured |
| `m50-abort-ops` | Target/X64/Abi | AbiMatch: an abort's operations need not be the machine's | Target/AbiTests `not_abiMatch_abort_ops` | not measured |
| `m50-valist-identity` | C/AbiDomain | isVaListParam: any composite tagged __va_list_tag is the built-in va_list | Target/AbiTests `sigCovered_own_tag_in` | not measured |
| `m50-evmatch-one` | Target/X64/Abi | EvMatch: a non-access machine event need not match its C event | Target/AbiTests `not_evMatch_callOut_addr` | not measured |
| `m50-regval-xmm1` | Target/X64/Abi | regVal: %xmm1 is read as %xmm0 | Target/AbiTests `argsAt_mixed` | not measured |
| `m50-regval-r9` | Target/X64/Abi | regVal: %r9 holds nothing | Target/AbiTests `argsAt_int128_spill` | not measured |
| `m50-sig-proto` | C/AbiDomain | SigCovered: a type without a prototype is covered | Target/AbiTests `not_sigCovered_knr_in` | not measured |
| `m50-sig-bits` | C/AbiDomain | abiScalar: a bit-field width type is a scalar of the slice | Target/AbiTests `not_sigCovered_bits` | not measured |
| `m50-inwindow-start` | Target/X64/Abi | InWindow: a stack argument need only start below the window's end | Target/AbiTests `not_argsAt_stack_crossing` | not measured |
| `m50-regval-rcx` | Target/X64/Abi | regVal: %rcx is read as %r8 | Target/AbiTests `argsAt_stack` | not measured |
| `m50-piece-size` | Target/X64/Abi | piecesBytes: a piece is its whole register, not its size | Target/AbiTests `argsAt_float` | not measured |
| `m50-abity-8` | Target/X64/Abi | abiTy: an 8-bit value has no ABI type | Target/AbiTests `argsAt_narrow` | not measured |
| `m50-abity-16` | Target/X64/Abi | abiTy: a 16-bit value has no ABI type | Target/AbiTests `argsAt_narrow` | not measured |
| `m50-sig-float-none` | C/AbiDomain | abiScalar: no floating type is a scalar of the slice | Target/AbiTests `sigCovered_float_in` | not measured |
| `m50-sig-enum-complete` | C/AbiDomain | abiScalar: an incomplete enumerated type is a scalar of the slice | Target/AbiTests `not_sigCovered_enum_incomplete` | not measured |
| `m50-sig-enum-none` | C/AbiDomain | abiScalar: no enumerated type is a scalar of the slice | Target/AbiTests `sigCovered_enum` | not measured |
| `m50-sig-atomic` | C/AbiDomain | abiScalar: an atomic type is not its non-atomic type | Target/AbiTests `sigCovered_atomic` | not measured |
| `m50-callin-top` | Target/X64/Abi | AbiMatch: a call in's stack window ends above the event's top | Target/AbiTests `not_abiMatch_callIn_stack_top` | not measured |
| `m50-membytes-zero` | Target/X64/Abi | memBytes: an unmapped byte reads as zero | Target/AbiTests `not_argsAt_hole` | not measured |
| `m50-sig-enum-in` | C/AbiDomain | DefCovered: a definition may bind an enumerated parameter | Target/AbiTests `not_defCovered_enum_param` | not measured |
| `m50-sig-valist-atomic` | C/AbiDomain | SigCovered: an atomic va_list parameter is not a va_list parameter | Target/AbiTests `not_sigCovered_atomic_vaList_in` | not measured |
| `m50-callout-top` | Target/X64/Abi | AbiMatch: a call out's stack window ends above the event's top | Target/AbiTests `not_abiMatch_callOut_top` | not measured |
| `m50-callout-al-state` | Target/X64/Abi | AbiMatch: a call out's %al is read from a state with %rax cleared | Target/AbiTests `abiMatch_callOut_sse` | not measured |
| `m50-retout-state` | Target/X64/Abi | AbiMatch: a return out's result is read from no registers | Target/AbiTests `abiMatch_retOut` | not measured |
| `m50-extret-state` | Target/X64/Abi | AbiMatch: an environment return's result is read from no registers | Target/AbiTests `abiMatch_extRet` | not measured |
| `m50-defcov-body` | C/AbiDomain | DefCovered: the parameters the body binds are not checked | Target/AbiTests `not_defCovered_enum_body` | not measured |
| `m50-defcov-sig` | C/AbiDomain | DefCovered: a variadic definition is covered | Target/AbiTests `not_defCovered_variadic` | not measured |
| `m50-sig-float-fmt` | C/AbiDomain | abiScalar: a floating type is covered by its format, long double included | Target/AbiTests `not_sigCovered_longDouble64` | not measured |
| `m50-argbytes-slot` | Target/X64/Abi | argBytes: a stack argument is its whole 8-byte slot | Target/AbiTests `abiMatch_callOut_int_int128` | not measured |
| `m50-accs-rest` | Target/X64/Abi | AccsMatch: accesses after the last volatile event need not be checked | Target/AbiTests `not_accsMatch_extra_vol` | not measured |
| `m50-accs-missing` | Target/X64/Abi | AccsMatch: no accesses match any remaining volatile events | Target/AbiTests `not_accsMatch_missing_vol` | not measured |
| `m50-touches-range` | Target/X64/Abi | Touches: an empty range touches an access around it | Target/AbiTests `accsMatch_empty_range` | not measured |
| `m50-defcov-ret` | C/AbiDomain | DefCovered: any result type is covered | Target/AbiTests `not_defCovered_struct_ret` | not measured |
| `m50-defcov-scalar` | C/AbiDomain | DefCovered: a bound parameter need not be a scalar of the slice | Target/AbiTests `not_defCovered_struct_param` | not measured |
| `m50-defcov-knr-atomic` | C/AbiDomain | DefCovered: a K&R parameter recorded with an atomic passed type is covered | Target/AbiTests `not_defCovered_knr_atomic` | not measured |
| `m50-defcov-knr-promo` | C/AbiDomain | DefCovered: every K&R parameter recorded with an atomic passed type is refused | Target/AbiTests `defCovered_knr_atomic_int` | not measured |
| `m50-defcov-valist-atomic` | C/AbiDomain | DefCovered: an atomic va_list parameter is not a va_list parameter | Target/AbiTests `not_defCovered_atomic_vaList_body` | not measured |

## Foreign thread-local storage (issue #290, item 2)

The reader's rules for another object's `PT_TLS` (`Elf.File.tlsErrors`),
the `.tbss` it leaves out of the loader's view and of the address
lookups, the thread-local symbols it leaves out (`File.definedSymbols`),
and the check's refusal of an anchor in a thread-local section
(`ImageCheck.place`). Killed by `Target/ElfTests.lean` (`tls_*`, `dso_handle_size`) and
`Target/ImageTests.lean` (`place_tls`); tests/link-image.sh links gcc's
`tests/link-image/tls.c` with addr-data's units, as a PIE and not, and
checks the corruptions of its `PT_TLS` too. `elf-tbss-overlap`,
`elf-tbss-image` and `elf-tbss-nobits` make the check refuse what it
should accept (a `.tbss` sharing addresses with the next section, as
`ld` lays it out); so does `elf-tls-empty-meets`, for an empty
initialization image at an address inside an ordinary `.data`. By
review of the PR: the first added `elf-tls-empty-meets` to
`elf-tls-sec-align`; the second `elf-tls-zero`, `elf-tls-sec-pow2` and
`elf-tbss-dso`; the third `elf-tls-meta-empty` and `elf-tls-sym-section`
(and `elf-tls-vaddr-align`, which the fourth replaced by
`elf-tls-offset`); the fourth `elf-sec-align-parse`; the fifth and sixth
`elf-tls-interp`, `elf-tls-sec-offset` and `elf-tls-sym-reserved`; the
eighth `elf-tls-sym-abs` and `elf-tls-sym-object`; the ninth
`elf-tls-dynsym-object` and `elf-tls-readaddr`; the tenth the rows from
`elf-tls-sec-type` to `elf-tls-dynsym-section`, and `elf-tbss-dso`'s
hunk became the thread-local sections'; the eleventh split
`elf-tls-file-tables` (now the section-header table's) into
`elf-tls-file-ehdr` and `elf-tls-file-phdrs`, and added `elf-tls-exec`;
the twelfth moved `elf-tls-sec-type` to `parse` and added the rows from
`elf-tls-mapped-once` to `elf-tls-align-zero`; the thirteenth `elf-tls-bound`,
`elf-tls-bound-value`, `elf-tls-bound-view` and `elf-tls-dynsym-tls-scan`; the fifteenth
`elf-tls-bound-start-value`; the seventeenth `elf-tls-tdata-start` and
`elf-tls-tdata-start-value`; the eighteenth `elf-tls-array-bound`,
`elf-tls-array-bound-value` and `elf-tls-sym-empty`; the nineteenth
`elf-tls-bound-dyn` and `elf-tls-bound-dynview`; the twentieth
`elf-tls-bound-dynscan`; the twenty-first `elf-tls-end-marker`,
`elf-tls-end-marker-value`, `elf-tls-dropped-bounds` and
`elf-tls-dropped-bounds-value`; the twenty-third
`elf-tls-sym-meets-empty`; the twenty-fourth `elf-tls-empty-unmapped`; the twenty-sixth dropped
`elf-tls-bound-value` with the exact `__stop_S` case it mutated (the
prefix case at the section's end covers it; `elf-tls-dropped-bounds-value`). `m6-nobits-empty` and
`m6-dso-size` gained the `.tbss` (and, for `m6-dso-size`, thread-local)
exclusion in their hunks. "Elsewhere" is "not measured" where the run
had no `--full` build. Several named tests
assert the located diagnostic of a case another rule would also refuse
(`tls_filesz`, cases of `tls_align`, `tls_mapped`, `tls_inside` and
`tls_meets`): there the mutant is killed because the diagnostic
changes, a test of the rules' precedence.

| ID | File | Bug | Killed by | Elsewhere |
|---|---|---|---|---|
| `elf-tls-two` | Elf | File.tlsErrors: a second PT_TLS is accepted | ElfTests `tls_two` | tests/link-image.sh (not measured) |
| `elf-tls-filesz` | Elf | File.tlsErrors: PT_TLS may have p_filesz above p_memsz | ElfTests `tls_filesz` | tests/link-image.sh (not measured) |
| `elf-tls-align-pow2` | Elf | File.tlsErrors: PT_TLS's p_align need not be a power of two | ElfTests `tls_align` | tests/link-image.sh (not measured) |
| `elf-tls-mapped` | Elf | File.tlsErrors: the TLS initialization image need not be the file's bytes a readable loadable segment maps there | ElfTests `tls_mapped` | tests/link-image.sh (not measured) |
| `elf-tls-inside` | Elf | File.tlsErrors: a thread-local section with contents may lie outside the initialization image | ElfTests `tls_inside` | tests/link-image.sh (not measured) |
| `elf-tbss-inside` | Elf | File.tlsErrors: a thread-local SHT_NOBITS section may lie outside PT_TLS's zero-filled tail | ElfTests `tls_inside` | not measured |
| `elf-tls-nosegment` | Elf | File.tlsErrors: a thread-local section is accepted without a PT_TLS | ElfTests `tls_inside` | not measured |
| `elf-tls-meets` | Elf | File.tlsErrors: a section that is not thread-local may meet the TLS initialization image | ElfTests `tls_meets` | tests/link-image.sh (not measured) |
| `elf-tbss-overlap` | Elf | File.sectionOverlapErrors: a .tbss counts as taking its addresses, so the section ld places there overlaps it | ElfTests `tls_ok` | tests/link-image.sh (not measured) |
| `elf-tbss-image` | Elf | File.rawSections: a .tbss is a section of the loader's view | ElfTests `tls_ok` | tests/link-image.sh (not measured) |
| `elf-tls-symbols` | Elf | File.definedSymbols: a thread-local symbol's value (a TLS offset) is taken as an address | ElfTests `tls_ok` | tests/link-image.sh (not measured) |
| `elf-tbss-dynfield` | Elf | File.dynRelocErrors: a .tbss can be the writable section a dynamic relocation's field lies in | ElfTests `tls_tbss_relocs` | not measured |
| `elf-tbss-nobits` | Elf | File.dynRelocErrors: a .tbss counts as @nobits memory, so a bias relocation of the section ld places there is refused | ElfTests `tls_tbss_relocs` | tests/link-image.sh (not measured) |
| `elf-tls-empty-meets` | Elf | File.tlsErrors: an empty initialization image at an address inside a section meets it | ElfTests `tls_ok` | not measured |
| `elf-tls-unalloc` | Elf | File.tlsErrors: an SHF_TLS section without SHF_ALLOC escapes the TLS checks | ElfTests `tls_inside` | not measured |
| `elf-tls-align-max` | Elf | File.tlsErrors: PT_TLS's p_align may exceed 2 ^ 47 | ElfTests `tls_align` | not measured |
| `elf-tls-size-max` | Elf | File.tlsErrors: PT_TLS's p_memsz is unbounded | ElfTests `tls_align` | not measured |
| `elf-tls-meta` | Elf | File.tlsErrors: the TLS initialization image may meet the loader's metadata | ElfTests `tls_meets` | not measured |
| `elf-tls-sec-align` | Elf | File.tlsErrors: a thread-local section's alignment need not be met in PT_TLS | ElfTests `tls_align` | not measured |
| `elf-tls-zero` | Elf | File.tlsErrors: a nonempty TLS initialization image may be at address 0 | ElfTests `tls_align` | not measured |
| `elf-tls-sec-pow2` | Elf | File.tlsErrors: a thread-local section's sh_addralign need not be a power of two | ElfTests `tls_align` | not measured |
| `elf-tbss-dso` | Elf | dsoHandleSize: a thread-local section's range (.tbss's, .tdata's) gives __dso_handle its 8 bytes | ElfTests `dso_handle_size` | not measured |
| `elf-tls-offset` | Elf | File.tlsErrors: PT_TLS's p_offset need not be congruent to p_vaddr modulo p_align | ElfTests `tls_align` | not measured |
| `elf-tls-meta-empty` | Elf | File.tlsErrors: an empty range of the loader's metadata meets the initialization image | ElfTests `tls_meets` | not measured |
| `elf-tls-sym-section` | Elf | File.tlsErrors: a defined thread-local symbol may be in a section that is not thread-local | ElfTests `tls_inside` | not measured |
| `elf-sec-align-parse` | Elf | parseSectionRaw: sh_addralign is not read (every section's alignment is 1) | ElfTests `tls_align` | not measured |
| `elf-tls-interp` | Elf | File.tlsErrors: PT_INTERP's range misses the interpreter's name (the p_filesz bytes the loader reads; the program-header rule still refuses the overlap, at PT_INTERP's header: a test of the diagnostic's precedence) | ElfTests `tls_meets` | not measured |
| `elf-tls-sec-offset` | Elf | File.tlsErrors: a .tdata may be at another file offset than PT_TLS maps to its address | ElfTests `tls_inside` | not measured |
| `elf-tls-sym-reserved` | Elf | File.tlsErrors: a symbol's reserved section index is looked up as a position | ElfTests `tls_inside` | not measured |
| `elf-tls-sym-abs` | Elf | File.tlsErrors: a thread-local symbol at SHN_ABS (GNU ld's absolute alias) is refused | ElfTests `tls_inside` | not measured |
| `elf-tls-sym-object` | Elf | File.tlsErrors: an ordinary symbol may be defined in a thread-local section | ElfTests `tls_inside` | not measured |
| `elf-tls-dynsym-object` | Elf | File.tlsErrors: an ordinary dynamic symbol may be defined in a thread-local section | ElfTests `tls_inside` | not measured |
| `elf-tls-readaddr` | Elf | File.readAddr: a field may be read from the TLS initialization image | ElfTests `tls_inside` | not measured |
| `elf-tls-sec-type` | Elf | parse: a thread-local section may be a table (not SHT_PROGBITS or SHT_NOBITS) | ElfTests `tls_sections` | not measured |
| `elf-tls-sec-exec` | Elf | File.tlsErrors: a thread-local section may be executable | ElfTests `tls_sections` | not measured |
| `elf-tls-sec-meet` | Elf | File.tlsErrors: two thread-local sections may share bytes of the TLS block | ElfTests `tls_sections` | not measured |
| `elf-tls-sec-meet-adjacent` | Elf | File.tlsErrors: adjacent thread-local sections are taken to meet | ElfTests `tls_sections` | not measured |
| `elf-tls-file-tables` | Elf | File.tlsErrors: the initialization image's file bytes may be the section-header table | ElfTests `tls_meets` | not measured |
| `elf-tls-file-ehdr` | Elf | File.tlsErrors: the initialization image's file bytes may be the ELF header | ElfTests `tls_meets` | not measured |
| `elf-tls-file-phdrs` | Elf | File.tlsErrors: the initialization image's file bytes may be the program-header table | ElfTests `tls_meets` | not measured |
| `elf-tls-exec` | Elf | File.tlsErrors: the initialization image may be in an executable loadable segment | ElfTests `tls_mapped` | not measured |
| `elf-tls-file-section` | Elf | File.tlsErrors: another section's contents may be the initialization image's file bytes | ElfTests `tls_meets` | not measured |
| `elf-tls-file-segment` | Elf | File.tlsErrors: a program header's bytes (a note) may meet the initialization image by file offset | ElfTests `tls_meets` | not measured |
| `elf-tls-addr-segment` | Elf | File.tlsErrors: a program header's bytes (PT_GNU_PROPERTY) may meet the initialization image by address | ElfTests `tls_meets` | not measured |
| `elf-tls-relro-exempt` | Elf | File.tlsErrors: PT_GNU_RELRO over the initialization image is refused | ElfTests `tls_meets` | not measured |
| `elf-tls-sym-value` | Elf | File.tlsErrors: a symbol the view keeps may label bytes of the initialization image (by its value) | ElfTests `tls_sym_value` | not measured |
| `elf-tls-sym-value-end` | Elf | File.tlsErrors: a size-0 symbol just past the initialization image is taken to label it | ElfTests `tls_sym_value` | not measured |
| `elf-tls-dynsym-value` | Elf | File.tlsErrors: a dynamic definition may label bytes of the initialization image (by its value) | ElfTests `tls_sym_value` | not measured |
| `elf-tls-dynsym-section` | Elf | File.tlsErrors: a dynamic section symbol may be in a thread-local section | ElfTests `tls_sym_value` | not measured |
| `elf-tls-mapped-once` | Elf | File.tlsErrors: a second loadable segment may map the initialization image's file bytes at another address | ElfTests `tls_meets` | not measured |
| `elf-tls-file-null` | Elf | File.tlsErrors: an allocated SHT_NULL entry's contents may be the initialization image's file bytes | ElfTests `tls_meets` | not measured |
| `elf-tls-sec-meet-empty` | Elf | File.tlsErrors: an empty thread-local section inside another is taken to meet it | ElfTests `tls_sections` | not measured |
| `elf-tls-meets-empty` | Elf | File.tlsErrors: an empty allocated section inside the initialization image is taken to meet it | ElfTests `tls_meets` | not measured |
| `elf-tls-file-empty` | Elf | File.tlsErrors: an empty file range inside the initialization image's file range is taken to meet it | ElfTests `tls_meets` | not measured |
| `elf-tls-addr-segment-empty` | Elf | File.tlsErrors: a program header with no bytes inside the initialization image is taken to meet it | ElfTests `tls_meets` | not measured |
| `elf-tls-sym-value-size` | Elf | File.tlsErrors: a size-0 symbol at the initialization image's first byte labels none of it | ElfTests `tls_sym_value` | not measured |
| `elf-tls-align-zero` | Elf | File.tlsErrors: PT_TLS's p_align may be 0 (the gABI's none, which the profile refuses) | ElfTests `tls_align` | not measured |
| `elf-tls-bound` | Elf | File.tlsErrors: GNU ld's __start_S/__stop_S bounds of a thread-local section are refused as ordinary symbols | ElfTests `tls_sym_value` | not measured |
| `elf-tls-bound-start-value` | Elf | File.tlsBound: a __start_S anywhere in the thread-local section counts as its bound | ElfTests `tls_sym_value` | not measured |
| `elf-tls-tdata-start` | Elf | File.tlsBound: GNU ld's __tdata_start marker is not a bound, so it is refused as an ordinary symbol | ElfTests `tls_sym_value` | tests/link-image.sh (not measured) |
| `elf-tls-tdata-start-value` | Elf | File.tlsBound: a __tdata_start anywhere counts as the marker | ElfTests `tls_sym_value` | not measured |
| `elf-tls-array-bound` | Elf | File.tlsBound: GNU ld's empty-array bounds with a thread-local section's index are refused as ordinary symbols | ElfTests `tls_sym_value` | tests/link-image.sh (not measured) |
| `elf-tls-array-bound-value` | Elf | File.tlsBound: an empty-array bound anywhere in a thread-local section counts as a marker | ElfTests `tls_sym_value` | not measured |
| `elf-tls-sym-empty` | Elf | File.tlsErrors: a size-0 thread-local symbol outside a thread-local section is refused | ElfTests `tls_sym_value` | not measured |
| `elf-tls-bound-dyn` | Elf | File.tlsErrors: GNU ld's thread-local markers in the dynamic table are refused as ordinary symbols | ElfTests `tls_sym_value` | tests/link-image.sh (not measured) |
| `elf-tls-bound-dynview` | Elf | File.dynDefSymbols: GNU ld's thread-local markers are symbols of the view | ElfTests `tls_sym_value` | not measured |
| `elf-tls-bound-dynscan` | Elf | File.tlsErrors: GNU ld's thread-local markers in the dynamic table are taken as labels of the initialization image | ElfTests `tls_sym_value` | not measured |
| `elf-tls-end-marker` | Elf | File.tlsBound: a size-0 symbol at its own section's end, where the initialization image starts, labels the image | ElfTests `tls_sym_value` | not measured |
| `elf-tls-end-marker-value` | Elf | File.tlsBound: a size-0 symbol at the image's start counts as a marker whether or not its own section ends there | ElfTests `tls_sym_value` | not measured |
| `elf-tls-dropped-bounds` | Elf | File.tlsBound: the bounds of a dropped empty section, under a thread-local section's index at its end, are refused as ordinary symbols | ElfTests `tls_sym_value` | not measured |
| `elf-tls-dropped-bounds-value` | Elf | File.tlsBound: a __start_/__stop_ symbol anywhere in a thread-local section counts as a marker | ElfTests `tls_sym_value` | not measured |
| `elf-tls-sym-meets-empty` | Elf | File.tlsErrors: a symbol across an empty initialization image's address labels it | ElfTests `tls_ok` | not measured |
| `elf-tls-empty-unmapped` | Elf | File.tlsErrors: an empty initialization image must be mapped from the file too | ElfTests `tls_ok` | not measured |
| `elf-tls-bound-view` | Elf | File.definedSymbols: a thread-local section's bounds are symbols of the view | ElfTests `tls_sym_value` | not measured |
| `elf-tls-dynsym-tls-scan` | Elf | File.tlsErrors: a thread-local dynamic definition's value (an offset) is taken as an address | ElfTests `tls_sym_value` | not measured |
| `img-anchor-tls` | ImageCheck | place: an anchor may be in a thread-local section | ImageTests `place_tls` | not measured |

## RELRO ranges in the model (docs/design/CODE-MODELS.md, D5)

`Link.link` keeps a component's `PT_GNU_RELRO` ranges only where they
meet no other component's piece and no object our units may modify
(`Linked.relroKept`), and `Linked.toImage` adds the kept ones to `Image.readOnly`;
the image check refuses a file the helpers classify as dynamically
loaded (`relroRanges`' predicate: a `PT_INTERP`, or ELF type `ET_DYN`)
with more than one `PT_GNU_RELRO` header, counting a header
whose range rounds empty too (`ImageCheck.relroCountProblems`; a static
`ET_EXEC` with two has no count problem, ElfTests `relro_multiple`, and
passes the full check, tests/link-image.sh's `get-relro2`), and
`ImageCheck.relroRanges` computes a shared object's RELRO ranges without
a `PT_INTERP` (a constructed-input test of that predicate, ElfTests `relro_shared_object`: the checker's reader,
`Elf.File.toRawImage`, refuses a static PIE and reads a shared object since PIC PR 4a). The anchors of
`link-ro-none`, `img-relro-static`, `img-relro-dynamic` and
`m4vb-link-foreign` moved with these definitions. The killing test of
`img-relro-static`, `img-relro-dynamic` and `r5-relro-round` is now
ImageTests `model_relro`:
ImageTests, which ElfTests imports, is built first and fails first.

| id | file | mutation | killing test | result |
|---|---|---|---|---|
| `d5-relro-ro` | Target/X64/Link | toImage: the kept RELRO ranges are not read-only | LinkTests `relro_kept` | not measured |
| `d5-relro-none` | Target/X64/Link | link: no RELRO range is kept | LinkTests `relro_kept` | not measured |
| `d5-relro-pieces` | Target/X64/Link | relroCandidates: a range may meet another component's piece | LinkTests `relro_over_our_data_dropped` | not measured |
| `d5-relro-writable` | Target/X64/Link | relroKept: a range may meet an object our units may modify | LinkTests `relro_over_writable_dropped` | not measured |
| `d5-relro-empty` | Target/X64/Link | relroCandidates: an empty range is kept | LinkTests `relro_empty_dropped` | not measured |
| `d5-relro-count` | ImageCheck | relroCountProblems: several PT_GNU_RELRO headers pass | ElfTests `relro_multiple` | not measured |
| `d5-relro-count-map` | ImageCheck | relroMapProblems: the header count is not checked | ElfTests `relro_multiple` | not measured |
| `d5-relro-shared` | ImageCheck | relroRanges: a shared object without PT_INTERP has no RELRO | ElfTests `relro_shared_object` | not measured |
| `d5-relro-label` | Target/X64/Link | relroCandidates: a label-only piece of another component drops a range around it | LinkTests `relro_label_piece_kept` | not measured |
| `d5-relro-reversed` | Target/X64/Link | relroCandidates: a reversed range is kept | LinkTests `relro_reversed_dropped` | not measured |
| `d5-relro-closed` | Target/X64/Link | relroCandidates: a piece meets a range at its endpoints | LinkTests `relro_piece_endpoints_kept` | not measured |
| `d5-relro-empty-writable` | Target/X64/Link | relroKept: a zero-length writable extent drops a range with its address strictly inside | LinkTests `relro_empty_writable_kept` | not measured |
| `d5-relro-foreign` | Target/X64/Link | relroCandidates: only our components' pieces drop a range | LinkTests `relro_other_foreign_dropped` | not measured |
| `d5-relro-foreign-writable` | Target/X64/Link | writableExtents: a foreign component's writable entries drop ranges too | LinkTests `relro_foreign_writable_kept` | not measured |
| `d5-model-relro` | ImageCheck | modelWith: the foreign component carries none of the file's RELRO ranges | ImageTests `model_relro` | not measured |
| `d5-model-nonempty` | ImageCheck | modelWith: the foreign component carries the file's empty RELRO ranges too | ImageTests `model_relro` | not measured |
| `d5-model-dropped` | ImageCheck | modelWith: a RELRO range the link dropped is not refused | ImageTests `model_relro` | not measured |

## The ABI relation's C side (decision 50, PR C1)

The shape rule (`CallInShape`, `RetShape`), the event `callInUncovered`
and the call-in steps' `DefCovered` premise in `C/Step.lean`, and the
shapes (`AbiVal.shape`, `tyShape`) in `C/AbiDomain.lean`
(docs/design/ABI-MATCH.md, section 4). Most are tested in
`VerifiedCC/C/SemTestsAbiShape.lean`, which imports only the semantics;
the rest by the slice tests whose behaviour they change.
`c1-abity-unread` (`abiTy` of an unread value) was dropped before the
first run: `valBytes` of an unread value is empty, so the mutant is
equivalent.

Nine older mutants were removed with their targets: `flt-callin-bad`,
`flt-readable-flt`, `flt-readable-len` and `fcabi-readable-flt`
mutated `ArgsReadable`, which is gone (a call in to a definition with
a `long double` parameter is now `callInUncovered`, and the argument
count is the shape rule's); `m4sv-envviolation-unit`,
`m4sv-callin-step-unit` and `ea-callin-violation-enums` mutated the
unit whose tables check a call in's aggregate or enum arguments, and
`m4sv-callin-volaggparams` and `ea-callinub-enumparam` the
`Step.callInUB` premises excluding volatile-member and enum
parameters; a covered definition has no aggregate or enum parameter,
so all five became equivalent. `c-r2-impossible-read`,
`c-c4-area-step` and `atom-envviol-nonatomic` were re-anchored and
their tests changed with the shape rule.

All 27, with the twelve older mutants whose hunks or tests changed,
were run together (`scripts/mutation_check.py -j 4`, without the
artifact cache). Three escaped to another test: the two `nonatomic`
mutants broke `callIn_dbl_readable` (imported before
`SemTestsAtomics`), whose statement was then given per parameter so
that it no longer depends on the spelling of the parameter types, and
`c1-retshape-val` dropped `RetShape`'s use of `L` (a section variable,
so the definition lost the argument) and now keeps it. Those three and
the five mutants killed by `callIn_dbl_readable` were run again, and
each of the 39 was killed by the named test.

Codex's first review of PR #284 added `c1-retshape-unread`,
`c1-asmviol-unread`, `c1-uncov-badops` and `c1-envviol-extret-conv`;
they were run with the seven mutants whose tests changed with them
(`asm-bad-ofabi`, `asm-bad-label`, `asm-violation-noblock`,
`m4t-asm-start`, `m4t-asm-exit`, `c1-retshape-nopending`,
`c1-tyshape-enum-complete`), and all eleven were killed by the named
test.

The intake's refusal of definitions outside `C.DefCovered` (a trusted
narrowing of InSlice, `slice.abi`) added `c1-slice-abi` and
`c1-slice-abi-unchecked`; both were killed by the named test. Where no
function may be called, a call in with any arguments is a violation
until C2 (a call in at a non-exported entry); `c1-callinshape-no-target`
and `c1-callinshape-any` replace the two mutants of the canonical
`callIn fa []` that rule had. `c1-accs-unread` drops `AccsMatch.vol`'s
refusal of an `unread` value, which an empty access would otherwise
match.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `c1-callinshape-no-target` | C/Step | CallInShape: where no function may be called, only the empty argument list fits | C/SemTestsAbiShape `callIn_no_target` | not measured |
| `c1-callinshape-any` | C/Step | CallInShape: any argument list fits at any address, a covered definition's too | C/SemTestsAbiShape `callIn_arity_impossible` | not measured |
| `c1-callinshape-covered` | C/Step | CallInShape: a definition that is not covered has callIn shapes too | C/SemTestsStructAbi `callIn_agg_uncovered` | not measured |
| `c1-callinshape-shapes` | C/Step | CallInShape: the arguments' shapes are not compared with the incoming shapes (inShapes) | C/SemTestsFloat `callIn_dbl_readable` | not measured |
| `c1-callinshape-nonatomic` | C/Step | inShapes: an atomic parameter's shape is its atomic type's (none) | C/SemTestsAtomics `callIn_atomic_param` | not measured |
| `c1-retshape-void` | C/Step | RetShape: a void call cannot return | C/SemTestsAbiShape `extRet_void_violation` | not measured |
| `c1-retshape-val` | C/Step | RetShape: a result of any shape fits | C/SemTestsEnumAbi `ext_enum_ret_bad_width` | not measured |
| `c1-retshape-mismatch` | C/Step | RetShape: a void result of a value call, or a value of a void call, fits | C/SemTestsAbiShape `extRet_missing_impossible` | not measured |
| `c1-retshape-unit` | C/Step | RetShape: the result's shape is read with unit 0's tables | C/SemTestsEnumAbi `extRet_enum_unit_table` | not measured |
| `c1-retshape-nopending` | C/Step | RetShape: with no pending call, no return is possible | C/SemTestsAbiShape `extRet_no_pending_violation` | not measured |
| `c1-retshape-nonatomic` | C/Step | RetShape: an atomic result's shape is its atomic type's (none) | C/SemTestsAbiShape `extRet_atomic_result` | not measured |
| `c1-envviol-extret-shape` | C/Step | EnvViolation.extRet: an ill-shaped return is the environment's violation | C/SemTestsEnumAbi `ext_enum_ret_bad_width` | not measured |
| `c1-envviol-callin-shape` | C/Step | EnvViolation.callIn: an ill-shaped call in is the environment's violation | C/SemTestsFloat `callIn_dbl_readable` | not measured |
| `c1-uncov-covered` | C/Step | EnvViolation.callInUncovered: a covered definition's call in may be callInUncovered | C/SemTestsAbiShape `callInUncovered_covered` | not measured |
| `c1-uncov-target` | C/Step | EnvViolation.callInUncovered: an address where no function may be called is uncovered | C/SemTestsAbiShape `callInUncovered_no_target` | not measured |
| `c1-uncov-ops` | C/Step | EnvViolation.callInUncovered: a call in whose read disagrees with memory is a violation | C/SemTestsAbiShape `callInUncovered_impossible_ops` | not measured |
| `c1-step-callin-covered` | C/Step | Step.callIn: a call in may enter a definition that is not covered | C/SemTestsAbiShape `callIn_uncovered_no_step` | not measured |
| `c1-step-callinvol-covered` | C/Step | Step.callInVol: a call in may enter a definition that is not covered | C/SemTestsAbiShape `callIn_uncovered_no_step` | not measured |
| `c1-step-callinub-covered` | C/Step | Step.callInUB: a call in to a definition that is not covered may be undefined | C/SemTestsAbiShape `callIn_uncovered_no_step` | not measured |
| `c1-shape-unread` | C/AbiDomain | AbiVal.shape: an unpassed argument is INTEGER, of either class | C/SemTestsFloat `callIn_dbl_readable` | not measured |
| `c1-tyshape-int` | C/AbiDomain | tyShape: every integer type is 64 bits | C/SemTestsFloat `callIn_dbl_readable` | not measured |
| `c1-tyshape-ptr` | C/AbiDomain | tyShape: a pointer is 32 bits | C/SemTestsAbiShape `callIn_ptr_unread` | not measured |
| `c1-tyshape-f32` | C/AbiDomain | tyShape: a float is 64 SSE bits | C/SemTestsAbiShape `callIn_float_unread` | not measured |
| `c1-tyshape-f64` | C/AbiDomain | tyShape: a double is INTEGER | C/SemTestsFloat `callIn_dbl_readable` | not measured |
| `c1-tyshape-agg` | C/AbiDomain | tyShape: a structure or union has no shape | C/SemTestsAbiShape `extRet_agg_violation` | not measured |
| `c1-tyshape-enum-complete` | C/AbiDomain | tyShape: an incomplete enumerated type has its placeholder's shape | C/SemTestsAbiShape `extRet_incomplete_enum` | not measured |
| `c1-tyshape-enum-int` | C/AbiDomain | tyShape: a complete enumerated type is 32 bits, whatever its compatible type | C/SemTestsAbiShape `extRet_packed_enum` | not measured |
| `c1-retshape-unread` | C/Step | RetShape: a return may carry an unread result | C/SemTestsAbiShape `extRet_unread_impossible` | not measured |
| `c1-asmviol-unread` | C/Step | AsmViolation: an asm block's end may carry an unread output | C/SemTestsAbiShape `asmRet_unread_impossible` | not measured |
| `c1-uncov-badops` | C/Step | EnvViolation.callInUncovered: operations the environment may not make are no violation | C/SemTestsAbiShape `callInUncovered_bad_ops` | not measured |
| `c1-envviol-extret-conv` | C/Step | EnvViolation.extRet: a well-shaped result that is no value of the type is no violation | C/SemTestsAbiShape `extRet_bool_invalid` | not measured |
| `c1-slice-abi` | Frontend/Slice | checkCovered: a definition outside DefCovered is in the slice | IntakeTests `valist_param_rejected` | not measured |
| `c1-slice-abi-unchecked` | Frontend/Slice | checkAt: definitions are not checked against DefCovered | IntakeTests `valist_param_check` | not measured |


## The ABI relation completed for the switch (decision 50, PR C2a)

The cases of `Target/X64/Abi.lean` added for the switch to machine events
(`Readable`, `ArgsInAt`, `abiTy` of an `unread` value, `AbiMatch`'s
`callInUncovered` case, `AccsMatch`'s `xchg` and `forbidden` cases) and
the access bytes of `Target/X64/Event.lean` (`accByte`, `liftAccess`,
`liftFrom`; docs/design/ABI-MATCH.md, sections 2 and 4), tested directly
by `VerifiedCC/Target/AbiTests.lean`. Thirteen PR B and C1 mutants were
re-anchored on the changed text (`Touches` and `AccsMatch.vol` now read
the access's width, `AccsMatch` takes the `xchg` tag, a call in reads
`ArgsInAt`): `m50-callin-addr`, `m50-callin-args`, `m50-callin-ops`,
`m50-callin-top`, `m50-touches-hi`, `m50-touches-lo`, `m50-touches-empty`,
`m50-accs-skip`, `m50-accs-bytes`, `m50-accs-width`, `m50-accs-rest`,
`m50-accs-missing` and `c1-accs-unread`; `m50-inwindow` and
`m50-inwindow-start` are unchanged: they mutate `InWindow`, which
`Readable` calls, but their named tests exercise `ArgsAt`; the call-in
window is tested directly by `c2a-readable-window` (`argsInAt_unread_top`)
and `m50-callin-top` (`not_abiMatch_callIn_stack_top`). The 38 entries were
run once each (`scripts/mutation_check.py -j 4`, without the artifact
cache), each killed by the named test: the other 37 in one batch, and
`c2a-evmatch-tag`, added after Codex's first review of PR #485, in a
separate run then.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `c2a-abity-unread-class` | Target/X64/Abi | abiTy: an unread argument is classified by the other class | Target/AbiTests `not_argsInAt_unread_sse` | not measured |
| `c2a-readable-window` | Target/X64/Abi | Readable: a stack slot reaching past the free stack is readable | Target/AbiTests `argsInAt_unread_top` | not measured |
| `c2a-readable-mapped` | Target/X64/Abi | Readable: a stack slot with an unmapped byte is readable | Target/AbiTests `argsInAt_unread_hole` | not measured |
| `c2a-argsin-unread` | Target/X64/Abi | ArgsInAt: an unread argument may be in a readable slot | Target/AbiTests `not_argsInAt_unread_readable` | not measured |
| `c2a-argsin-readable` | Target/X64/Abi | ArgsInAt: a passed argument may be in an unreadable slot | Target/AbiTests `not_argsInAt_unread_top_value` | not measured |
| `c2a-argsin-bytes` | Target/X64/Abi | ArgsInAt: a passed argument's slot need not hold its bytes | Target/AbiTests `not_abiMatch_callIn_args` | not measured |
| `c2a-callin-argsin` | Target/X64/Abi | AbiMatch: a call in's arguments are read as a call out's | Target/AbiTests `abiMatch_callIn_unread` | not measured |
| `c2a-uncovered-addr` | Target/X64/Abi | AbiMatch: an uncovered call in may be at any address | Target/AbiTests `not_abiMatch_callInUncovered_addr` | not measured |
| `c2a-uncovered-ops` | Target/X64/Abi | AbiMatch: an uncovered call in may have other operations | Target/AbiTests `not_abiMatch_callInUncovered_ops` | not measured |
| `c2a-uncovered-none` | Target/X64/Abi | AbiMatch: an uncovered call in matches no machine call in | Target/AbiTests `abiMatch_callInUncovered` | not measured |
| `c2a-xchg-tag` | Target/X64/Abi | AccsMatch: any instruction's read and write may be one volatile write | Target/AbiTests `not_accsMatch_xchg_plain` | not measured |
| `c2a-xchg-width` | Target/X64/Abi | AccsMatch: an xchg may write fewer bytes than the value's width | Target/AbiTests `not_accsMatch_xchg_width` | not measured |
| `c2a-xchg-unread` | Target/X64/Abi | AccsMatch: an xchg may write an unread value | Target/AbiTests `not_accsMatch_xchg_unread` | not measured |
| `c2a-xchg-bytes` | Target/X64/Abi | AccsMatch: an xchg may write other bytes than the value's | Target/AbiTests `not_accsMatch_xchg_value` | not measured |
| `c2a-forbidden-touch` | Target/X64/Abi | AccsMatch: an access touching no volatile range may be forbidden | Target/AbiTests `not_accsMatch_forbidden_other` | not measured |
| `c2a-forbidden-end` | Target/X64/Abi | AccsMatch: events may follow a forbidden access | Target/AbiTests `not_accsMatch_forbidden_more` | not measured |
| `c2a-forbidden-none` | Target/X64/Abi | AccsMatch: an unmatched access to a volatile range never ends a block | Target/AbiTests `accsMatch_forbidden_after` | not measured |
| `c2a-evmatch-tag` | Target/X64/Abi | EvMatch: an instruction's accesses are matched as if it were never an xchg | Target/AbiTests `evMatch_xchg` | not measured |
| `c2a-lift-before` | Target/X64/Event | liftAccesses: a read sees the memory before the step even after a write of the step | Target/AbiTests `lift_write_read` | not measured |
| `c2a-lift-once` | Target/X64/Event | liftAccesses: a byte written twice is taken from the memory after the step | Target/AbiTests `lift_twice` | not measured |
| `c2a-lift-after` | Target/X64/Event | liftAccesses: a byte written once is taken from the memory before the step, for the write and for a later read of it | Target/AbiTests `lift_read_write` | not measured |
| `c2a-lift-prefix` | Target/X64/Event | liftAccesses: the accesses before an access are not counted | Target/AbiTests `lift_write_read` | not measured |
| `c2a-lift-width` | Target/X64/Event | liftAccess: an access is one byte narrower than its span | Target/AbiTests `lift_read_write` | not measured |

## Milestone 4, volatile, part (c1): a non-volatile access to a volatile object

Each block has its declared type (`Block.ty`, set at every allocation
with no default), whose volatile bits are those volatile at every leaf
(`Block.VolatileAt`, since PR 3d), and an access through a non-volatile
lvalue that touches an object defined `volatile` (`VolTouch`: by
designation for a named lvalue, by those bits through a pointer) is
undefined (C17 6.7.3p7 (N1570's p6),
`RedUB.volObj`), as is a
`__builtin_memcpy` of such bytes (`RedUB.volCopy`). The tests are in
VerifiedCC/C/SemTestsVolatile.lean and SemTestsMemcpy.lean; each mutant
was run once and killed by its named test.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4vc1-volobj` | C/Expr | RedUB.volObj never applies | C/SemTestsVolatile `vol_obj_nonvol_read_ub` | not measured |
| `m4vc1-accessed-assign` | C/Expr | accessed: a simple assignment is no access | C/SemTestsVolatile `vol_obj_nonvol_write_ub` | not measured |
| `m4vc1-entry-read` | C/Expr | RedUB.volObj: the entry read of a volatile parameter is undefined too | C/SemTestsVolatile `entry_read_not_volObj` | not measured |
| `m4vc1-volranges-member` | C/Volatile | volRanges: a structure's members are not looked at | C/SemTestsVolatile `volRanges_member` | not measured |
| `m4vc1-volranges-offset` | C/Volatile | volRanges: a member's ranges are not shifted to its offset | C/SemTestsVolatile `volRanges_member` | not measured |
| `m4vc1-volranges-elems` | C/Volatile | volRanges: only an array's first element's ranges count | C/SemTestsVolatile `volRanges_member_array` | not measured |
| `m4vc1-volobj-nohit` | C/Expr | VolTouch: an access whose lvalue names no object (namedObj = none) touches, whatever the block's bits | C/SemTestsVolatile `other_member_read_not_volObj` | not measured |
| `m4vc1-named-designation` | C/Expr | VolTouch: the designation is ignored, every access is judged by the block's volatile bits | C/SemTestsVolatile `union_member_not_touch` | not measured |
| `m4vc1-named-member-vol` | C/Expr | namedObj: a member declared volatile is not | C/SemTestsVolatile `named_touch` | not measured |
| `m4vc1-named-root-vol` | C/Expr | namedObj: a local declared volatile is not | C/SemTestsVolatile `named_touch` | not measured |
| `m4vc1-named-desc` | C/Expr | VolTouch: a named object's own volatile subobjects are not looked at | C/SemTestsVolatile `named_touch` | not measured |
| `m4vc1-union-merge` | C/Volatile | compRanges: a union's members' ranges are concatenated, not merged | C/SemTestsVolatile `volRanges_union_order` | not measured |
| `m4vc1-volcopy-part` | C/Expr | RedUB.volCopy: a copy from a block with any volatile bit is undefined | C/SemTestsMemcpy `memcpy_ordinary_part_not_volCopy` | not measured |
| `m4vc1-named-global` | C/Expr | namedObj: a global is not named | C/SemTestsVolatile `global_member_designation` | not measured |
| `m4vc1-typesize-float` | C/Volatile | typeSize: an unmodelled floating type has no size | C/SemTestsVolatile `typeSize_storage` | not measured |
| `m4vc1-push-all` | C/Volatile | pushRange: a range joins only the first it overlaps | C/SemTestsVolatile `merge_wide` | not measured |
| `m4vc1-named-subscript` | C/Expr | ptrObj: `a[k]` of a declared array is not named | C/SemTestsVolatile `subscript_member_not_touch` | not measured |
| `m4vc1-typesize-complex` | C/Volatile | typeSize: a complex type has no size | C/SemTestsVolatile `typeSize_storage` | not measured |
| `m4vc1-unsized-member` | C/Volatile | compRanges: an unsized volatile member has no ranges | C/SemTestsVolatile `volRanges_complex_enum` | not measured |
| `m4vc1-coalesce` | C/Volatile | compRanges: a structure's ranges that meet are not joined | C/SemTestsVolatile `volRanges_adjacent` | not measured |
| `m4vc1-named-extent` | C/Expr | VolTouch: a named lvalue is judged by designation out of its object's bytes too | C/SemTestsVolatile `deref_array_past_first_bytes` | not measured |
| `m4vc1-named-deref-array` | C/Expr | namedObj: `*p` is not named, so neither is `*a` of a declared array | C/SemTestsVolatile `deref_array_member_not_touch` | not measured |
| `m4vc1-flexible` | C/Volatile | compRanges: a flexible array member takes every byte to the end | C/SemTestsVolatile `volRanges_flexible` | not measured |
| `m4vc1-flexible-enum` | C/Volatile | volRangesWith: an array of volatile enumerated elements has no volatile bytes | C/SemTestsVolatile `volRanges_flexible_enum` | not measured |
| `m4vc1-named-element` | C/Expr | elemLoc: `a[k]` is always the first element | C/SemTestsVolatile `subscript_later_member_not_touch` | not measured |
| `m4vc1-named-element-bound` | C/Expr | elemLoc: an element past the array's end is designated | C/SemTestsVolatile `subscript_past_array_bytes` | not measured |
| `m4vc1-named-const-idx` | C/Expr | elemLoc: a constant index is taken as element 0 | C/SemTestsVolatile `nested_subscript_const_not_touch` | not measured |
| `m4vc1-const-idx` | C/Expr | constVal: no integer constant has a value | C/SemTestsVolatile `nested_subscript_const_not_touch` | not measured |
| `m4vc1-named-ambiguous` | C/Expr | subscriptObj: an index from the offset under another is taken | C/SemTestsVolatile `nested_subscript_bytes` | not measured |
| `m4vc1-named-addr-subscript` | C/Expr | ptrObj: `(&u)[0]` is not named | C/SemTestsVolatile `addr_subscript_not_touch` | not measured |
| `m4vc1-bitfield` | C/Volatile | compRanges: a volatile bit-field has no volatile bytes | C/SemTestsVolatile `volRanges_bitfield` | not measured |
| `m4vc1-constval-sub` | C/Expr | constVal: a difference is not a constant | C/SemTestsVolatile `nested_subscript_const_expr_not_touch` | not measured |
| `m4vc1-named-elem-addr` | C/Expr | ptrObj: the index of `p + j` is dropped | C/SemTestsVolatile `elem_addr_subscript_not_touch` | not measured |
| `m4vc1-addrobj` | C/Expr | addrObj: `&e` does not point to `e` | C/SemTestsVolatile `memcpy_member_not_volCopy` | not measured |
| `m4vc1-named-size` | C/Expr | VolTouch: a named object's volatile bytes are those of an object the access's size | C/SemTestsVolatile `memcpy_named_one_byte` | not measured |
| `m4vc1-addrobj-int` | C/Expr | addrObj: a conversion through an integer keeps the designation | C/SemTestsVolatile `addrObj_int_cast` | not measured |
| `m4vc1-ovf-designation` | C/Expr | accessed: an overflow builtin's store has no lvalue | C/SemTestsVolatile `ovf_member_designation` | not measured |
| `m4vc1-constval-div` | C/Expr | constVal: a quotient is not a constant | C/SemTestsVolatile `nested_subscript_const_div_not_touch` | not measured |
| `m4vc1-constval-wrap` | C/Expr | constVal: unsigned arithmetic does not wrap | C/SemTestsVolatile `nested_subscript_const_wrap_not_touch` | not measured |
| `m4vc1-addrobj-elem` | C/Expr | addrObj: `p + k` points to nothing | C/SemTestsVolatile `memcpy_first_element_array` | not measured |
| `m4vc1-elements-join` | C/Volatile | volRangesWith: ranges meeting across elements are not joined | C/SemTestsVolatile `volRanges_elements_join` | not measured |
| `m4vc1-volcopy-offset` | C/Expr | RedUB.volCopy: checked at offset 0, not the resolved one | C/SemTestsMemcpy `memcpy_volatile_part_ub` | not measured |
| `m4vc1-voltable-rounds` | C/Volatile | volTable: one level only, so the ranges inherited from an unqualified nested structure are lost | C/SemTestsVolatile `volRanges_nested` | not measured |
| `m4vc1-typesize-2d` | C/Volatile | typeSize: an array of arrays has no size | C/SemTestsVolatile `typeSize_storage` | not measured |
| `m4vc1-accessed-compound` | C/Expr | accessed: a compound assignment is no access | C/SemTestsVolatile `vol_obj_compound_ub` | not measured |
| `m4vc1-accessed-incdec` | C/Expr | accessed: `++`/`--` is no access | C/SemTestsVolatile `vol_obj_inc_ub` | not measured |
| `m4vc1-accessed-ptr-compound` | C/Expr | accessed: a pointer compound assignment is no access | C/SemTestsVolatile `vol_obj_ptr_compound_ub` | not measured |
| `m4vc1-accessed-ptr-incdec` | C/Expr | accessed: pointer `++`/`--` is no access | C/SemTestsVolatile `vol_obj_ptr_inc_ub` | not measured |
| `m4vc1-accessed-overflow` | C/Expr | accessed: an overflow builtin's store is no access | C/SemTestsVolatile `vol_obj_overflow_ub` | not measured |
| `m4vc1-envstatic` | C/Program | EnvStatic: the environment's own storage may be volatile | C/SemTestsVolatile `envStatic_not_volatile` | not measured |
| `m4vc1-volcopy` | C/Expr | RedUB.volCopy never applies | C/SemTestsMemcpy `memcpy_volatile_dst_ub` | not measured |
| `m4vc1-volcopy-src` | C/Expr | RedUB.volCopy: only the destination checked | C/SemTestsMemcpy `memcpy_volatile_src_ub` | not measured |
| `m4vc1-addrobj-nested` | C/Expr | addrObj: `p + k` looks through a decay only | C/SemTestsVolatile `memcpy_nested_element_array` | not measured |
| `m4vc1-addrobj-fallback` | C/Expr | addrObj: `&*p` for a pointer object points to nothing | C/SemTestsVolatile `memcpy_nested_element_array` | not measured |
| `m4vc1-constval-cmp` | C/Expr | constVal: a comparison is not a constant | C/SemTestsVolatile `nested_subscript_const_cmp_not_touch` | not measured |
| `m4vc1-constval-lognot` | C/Expr | constVal: `!e` is `e`'s truth value | C/SemTestsVolatile `constVal_logic` | not measured |
| `m4vc1-constval-logand` | C/Expr | constVal: `a && b` is `a`'s truth value | C/SemTestsVolatile `constVal_logic` | not measured |
| `m4vc1-constval-logor` | C/Expr | constVal: `0 \|\| b` is 0 | C/SemTestsVolatile `constVal_logic` | not measured |
| `m4vc1-constval-cond` | C/Expr | constVal: `c ? t : e` is `t` whatever `c` | C/SemTestsVolatile `constVal_logic` | not measured |
| `m4vc1-constval-lazy` | C/Expr | constVal: an unevaluated `&&` operand must have a value | C/SemTestsVolatile `constVal_logic` | not measured |
| `m4vc1-ptrobj-addr-deref` | C/Expr | ptrObj: `&*p` is a one-element array holding `*p` | C/SemTestsVolatile `elem_addr_subscript_not_touch` | not measured |
| `m4vc1-constval-float` | C/Expr | constVal: a floating constant cast to an integer type is not a constant | C/SemTestsVolatile `constVal_float_cast` | not measured |
| `m4vc1-has-layout` | C/Expr | VolTouch: a named object of a type incomplete in the unit is judged by designation | C/SemTestsVolatile `memcpy_incomplete_global` | not measured |
| `m4vc1-constval-float-bool` | C/Expr | constVal: a floating constant cast to `_Bool` truncates | C/SemTestsVolatile `constVal_float_cast` | not measured |
| `m4vc1-ptrobj-cast` | C/Expr | ptrObj: a conversion between pointers to the same type hides the designation | C/SemTestsVolatile `identity_cast_designation` | not measured |
| `m4vc1-addrobj-char` | C/Expr | addrObj: a conversion to a character pointer hides the designation | C/SemTestsVolatile `char_and_void_trip_designation` | not measured |
| `m4vc1-addrobj-trip` | C/Expr | addrObj: a round trip through `void *` hides the designation | C/SemTestsVolatile `char_and_void_trip_designation` | not measured |
| `m4vc1-ptrobj-char` | C/Expr | ptrObj: a conversion to a character pointer hides the designation | C/SemTestsVolatile `char_and_void_trip_designation` | not measured |
| `m4vc1-ptrobj-trip` | C/Expr | ptrObj: a round trip through `void *` hides the designation | C/SemTestsVolatile `char_and_void_trip_designation` | not measured |
| `m4vc1-addrobj-any-ptr` | C/Expr | addrObj: every pointer conversion keeps the designation | C/SemTestsVolatile `addrObj_conversions` | not measured |
| `m4vc1-addrobj-void` | C/Expr | addrObj: a conversion to `void *` hides the designation | C/SemTestsVolatile `addrObj_conversions` | not measured |
| `m4vc1-ptrobj-any-ptr` | C/Expr | ptrObj: every pointer conversion keeps the designation, so *(int *)(union uv *)&u.i is u.i | C/SemTestsVolatile `union_ptr_cast_bits` | not measured |
| `m4vc1-ptrobj-pend` | C/Expr | ptrObj: a conversion above `&e` is not judged | C/SemTestsVolatile `char_and_void_trip_designation` | not measured |
| `m4vc1-voltable-deps` | C/Volatile | volTable: the structures and unions a member holds are not computed | C/SemTestsVolatile `volRanges_nested` | not measured |
| `m4vc1-compmemo-base` | C/Volatile | compMemo: the fallback past the levels is not kept, so the entry that needs it reads none | C/SemTestsVolatile `compMemo_base_kept` | not measured |
| `m4vc1-voltable-fuel` | C/Volatile | volTable: no levels, so no structure or union has ranges | C/SemTestsVolatile `volRanges_nested` | not measured |
| `m4vc1-accessed-intptr` | C/Expr | accessed: GNU `i += p` makes no access | C/SemTestsVolCases `intPtrAdd_vol_ub` | not measured |
| `m4vc1-volaccess-nullptr` | C/Expr | volAccessOf: a `nullptr_t` access has no chunk | C/SemTestsVolCases `nullptr_vol_read_ub` | not measured |
| `m4vc1-ptrobj-void-void` | C/Expr | ptrObj: a conversion between void and character pointers ends a pending round trip, so *(int *)(void *)(unsigned char *)&u.i is judged by its bytes | C/SemTestsVolCases `qual_void_trip_designation` | not measured |
| `m4vc1-addrobj-void-void` | C/Expr | addrObj: a conversion between `void` pointers ends a pending round trip | C/SemTestsVolCases `qual_void_trip_designation` | not measured |
| `m4vc1-convacc-void` | C/Expr | convAcc: a conversion to `void *` is no designation | C/SemTestsVolCases `qual_void_trip_designation` | not measured |
| `m4vc1-namesize-enum` | C/Layout | scalarSize: a complete enumerated type has no size | C/SemTestsEnumSize `enum_objSize_uint` | not measured |
| `e1b-enum-align` | C/Layout | scalarAlign: a complete enumerated type has no alignment | C/SemTestsEnumSize `enum_objSize_uint` | not measured |
| `m4vc1-asm-vol` | C/Step | Step.asmVolUB: asks a volatile lvalue instead of a non-volatile one | C/SemTestsVolCases `asm_vol_rw_ub` | not measured |
| `m4vc1-volbitfield` | C/Expr | RedUB.volBitField: asks a volatile bit-field lvalue instead of a non-volatile one | C/SemTestsVolCases `bf_vol_read_ub` | not measured |
| `m4vc1-bfaccessed-load` | C/Expr | bfAccessed: a bit-field read makes no access | C/SemTestsVolCases `bf_vol_read_ub` | not measured |
| `m4vc1-asm-rw` | C/Step | Step.asmVolUB: a write-only register output is undefined before the block | C/SemTestsVolCases `asm_vol_out_entry_not_ub` | not measured |
| `m4vc1-asm-ret-vol` | C/Step | Step.asmRetVolUB: a register output's store never touches a volatile object | C/SemTestsVolCases `asm_vol_out_ub` | not measured |
| `m4vc1-bftouch-bytes` | C/Expr | BFTouch: a named bit-field is judged by its bytes, so one sharing a byte with a volatile field is touched | C/SemTestsVolCases `bf_shared_byte` | not measured |
| `m4vc1-bftouch-member` | C/Expr | BFTouch: a bit-field member declared volatile is not a volatile object | C/SemTestsVolCases `bf_shared_byte` | not measured |
| `m4vc1-volva-start` | C/Expr | vaAccessed: va_start accesses no va_list | C/SemTestsVolCases `va_vol_ub` | not measured |
| `m4vc1-volva-copy-src` | C/Expr | vaAccessed: va_copy accesses only its destination | C/SemTestsVolCases `va_vol_ub` | not measured |
| `m4vc1-volva-arg` | C/Expr | vaAccessed: va_arg accesses no va_list | C/SemTestsVolCases `va_vol_ub` | not measured |
| `m4vc1-sameobj-array` | C/Expr | sameObjTy: array types with one bound unknown (`int [2]`, `int []`, compatible) are not the same object type; unequal constant bounds are incompatible, C17 6.7.6.2p6 | C/SemTestsVolCases `array_compat_designation` | not measured |
| `m4vc1-volagg` | C/Expr | RedUB.volAgg never applies | C/SemTestsVolCases `agg_vol_ub` | not measured |
| `m4vc1-volagg-desig` | C/Expr | VolTouchAgg: a copy of a named union is judged also by the block's volatile bits in its volatile ranges, as a scalar access | C/SemTestsVolCases `agg_vol_union_member_not_ub` | not measured |
| `m4vc1-ptrobj-comma` | C/Expr | ptrObj: `*(0, &u.i)` loses the designation of `u.i` | C/SemTestsVolCases `comma_designation` | not measured |
| `m4vc1-addrobj-comma` | C/Expr | addrObjP: `(0, &u.i)` names no object | C/SemTestsVolCases `comma_designation` | not measured |
| `m4vc1-ptrobj-char-trip` | C/Expr | ptrObj: a round trip through a character pointer hides the designation | C/SemTestsVolCases `char_trip_designation` | not measured |
| `m4vc1-addrobj-char-trip` | C/Expr | addrObj: a round trip through a character pointer hides the designation | C/SemTestsVolCases `char_trip_designation` | not measured |
| `m4vc1-volva-end` | C/Expr | vaAccessed: va_end accesses no va_list | C/SemTestsVolCases `va_vol_ub` | not measured |
| `m4vc1-volva-copy-dst` | C/Expr | vaAccessed: va_copy accesses only its source | C/SemTestsVolCases `va_vol_ub` | not measured |
| `m4vc1-asm-vol-disjoint` | C/Step | Step.asmVolUB: overlapping register outputs are undefined, not a refusal | C/SemTestsVolCases `asm_vol_overlap_not_ub` | not measured |
| `m4vc1-asm-vol-placed` | C/Step | Step.asmVolUB: the register outputs' overlap is judged before the placement, so outputs aligned in only some placements never overlap | C/SemTestsVolCases `asm_vol_overlap_placed_not_ub` | not measured |
| `m4vc1-asm-vol-items` | C/Step | Step.asmVolUB: a block whose operands have no meaning (`AsmItemsOK`) is undefined, not a refusal | C/SemTestsVolCases `asm_vol_mixed_not_ub` | not measured |
| `m4vc1-volobj-slice` | C/Expr | RedUB.volObj: a node outside the slice (GNU `v += &g`) is undefined, not a refusal | C/SemTestsVolCases `vol_fnptr_add_not_ub` | not measured |
| `m4vc1-volobj-nullptr` | C/Expr | RedUB.volObj: a `nullptr_t` access, outside `NodeInSlice`, is not judged | C/SemTestsVolCases `nullptr_vol_read_ub` | not measured |
| `m4vc1-volva-slice` | C/Expr | RedUB.volVa: `va_arg` of a `long double`, outside the slice, is undefined, not a refusal | C/SemTestsVolCases `va_vol_long_double_not_ub` | not measured |
| `m4vc1-volranges-unnamed` | C/Volatile | compRanges: an unnamed volatile bit-field, padding, has volatile bytes | C/SemTestsVolCases `volRanges_unnamed_bitfield` | not measured |
| `m4vc1-atomic-volexpected` | C/Atomic | AtomicUBSome.volExpected: a compare-exchange's `*expected` read through a non-volatile lvalue of a volatile object is not undefined | C/SemTestsVolCases `atomic_vol_expected_ub` | not measured |
| `m4vc1-ptrobj-first-member` | C/Expr | ptrObj: `*(int *)&u.s` loses the designation of `u.s` | C/SemTestsVolCases `first_member_designation` | not measured |
| `m4vc1-first-member-vol` | C/Expr | firstMemberObj: a volatile initial member is not | C/SemTestsVolCases `first_member_volatile` | not measured |
| `m4vc1-first-member-union` | C/Expr | firstMemberObjs: a union's members past the first are not candidates | C/SemTestsVolCases `union_cast_ambiguous_bits` | not measured |
| `m4vc1-first-member-ambiguous` | C/Expr | firstMemberObj: of several candidates, the first is taken | C/SemTestsVolCases `union_cast_ambiguous_bits` | not measured |
| `m4vc1-first-member-desc` | C/Expr | firstMemberObj: a pointer converted from `&o` designates `o`, not its initial member | C/SemTestsVolCases `first_member_volatile` | not measured |
| `m4vc1-addrobj-first-member` | C/Expr | addrObjP: `(int *)&u.s` names no object | C/SemTestsVolCases `first_member_designation` | not measured |
| `m4vc1-volbitfield-slice` | C/Expr | RedUB.volBitField: a bit-field access outside the slice (`(*p).f += 1.0L`) is undefined, not a refusal | C/SemTestsVolCases `bf_vol_ld_not_ub` | not measured |
| `m4vc1-constval-wide` | C/Expr | constVal: a floating constant cast to an integer type of more than 64 bits is not a constant | C/SemTestsVolatile `constVal_float_cast` | not measured |
| `m4vc1-volagg-laidout` | C/Expr | RedUB.volAgg: an assignment of a structure without a known layout is undefined, not a refusal | C/SemTestsVolCases `agg_vol_unlaid_not_ub` | not measured |
| `m4vc1-sameobj-qual` | C/Expr | sameObjTy: the qualifiers of an array's elements count, so `(const int (*)[2])&u.a` loses `u.a` | C/SemTestsVolCases `array_qual_designation` | not measured |
| `m4vc1-addrobj-char-addr` | C/Expr | addrObj: a pending conversion stops at `&*` on a character pointer | C/SemTestsVolCases `char_trip_designation` | not measured |
| `m4vc1-addrobj-char-add` | C/Expr | addrObj: a pending conversion stops at `+ k` on a character pointer | C/SemTestsVolCases `char_trip_designation` | not measured |
| `m4vc1-ptrobj-deref-comp` | C/Expr | ptrObj: `*(int *)&*&u.s` loses the designation of `u.s` | C/SemTestsVolCases `first_member_deref_back` | not measured |
| `m4vc1-addrobj-deref-comp` | C/Expr | addrObjP: `(int *)&*&u.s` names no object | C/SemTestsVolCases `first_member_deref_back` | not measured |
| `m4vc1-parent-obj` | C/Expr | ptrObj: `((union U *)&u.s)->s.x` is judged by the bytes, not as `u.s.x` | C/SemTestsVolCases `first_member_deref_back` | not measured |
| `m4vc1-parent-obj-type` | C/Expr | parentObj: the enclosing structure or union is designated whatever type the conversion points to | C/SemTestsVolCases `enum_compat_cast_volatile_parent` | not measured |
| `m4vc1-parent-obj-up` | C/Expr | parentObj: only the immediate structure or union | C/SemTestsVolCases `first_member_deref_back` | not measured |
| `m4vc1-ptrobj-decay-first` | C/Expr | ptrObj: `*(int *)u.a`, for an array of structures `u.a`, loses the designation of `u.a[0]` | C/SemTestsVolCases `first_member_decay_zero_width` | not measured |
| `m4vc1-first-member-zero-width` | C/Expr | firstMemberObjs: a leading zero-width bit-field is the initial member | C/SemTestsVolCases `first_member_decay_zero_width` | not measured |
| `m4vc1-addrobj-comp-comp` | C/Expr | addrObjP: `(union U *)&u.s` names `u.s`, though it may point to an enclosing object | C/SemTestsVolCases `first_member_deref_back` | not measured |
| `m4vc1-addrobj-decay-comp-comp` | C/Expr | addrObjP: `(union U *)u.a`, for an array of structures, names `u.a` | C/SemTestsVolCases `first_member_decay_zero_width` | not measured |
| `m4vc1-vol-block-mask` | C/Expr | VolTouch: a named object's volatile ranges touch where the access's mask meets them, whether or not the block's bits there are volatile | C/SemTestsVolatile `named_union_whole_not_touch` | not measured |
| `m4vc1-ptrobj-add-first` | C/Expr | ptrObj: `*(int *)(u.a + 1)` loses the designation of `u.a[1]` | C/SemTestsVolCases `first_member_decay_zero_width` | not measured |
| `m4vc1-ptrobj-qual-conv` | C/Expr | ptrObj: a qualification conversion drops a pending conversion | C/SemTestsVolCases `first_member_deref_back` | not measured |
| `m4vc1-sign-pointee` | C/Expr | convAcc: a conversion to a pointer to the corresponding unsigned type loses the designation | C/SemTestsVolCases `sign_cast_designation` | not measured |
| `m4vc1-sign-pendkeeps` | C/Expr | pendKeeps: `(unsigned int *)&u.i` names no object | C/SemTestsVolCases `sign_cast_designation` | not measured |
| `m4vc1-ptradd-zero-pend` | C/Expr | ptrObj: a pending conversion stops at `p + 0` of a pointer to a structure | C/SemTestsVolCases `first_member_add0_back` | not measured |
| `m4vc1-fm-count-memo` | C/Expr | fmCount: no levels, so no initial member is ever found | C/SemTestsVolCases `first_member_designation` | not measured |
| `m4vc1-atomic-volexpected-plain` | C/Atomic | AtomicUBSome.volExpected: a compare-exchange is undefined whatever `*expected` touches | C/SemTestsAtomics `cas_weak_writable_no_ub` | not measured |
| `m4vc1-early-volobj` | C/Expr | RedUB.earlyVolObj: a compound assignment's early read of a volatile object through a non-volatile lvalue is not undefined | C/SemTestsEvalOrder `early_read_vol_ub` | not measured |
| `m4vc1-sign-void-trip` | C/Expr | ptrObj: a round trip through `void *` to the corresponding unsigned type loses the designation | C/SemTestsVolCases `sign_cast_designation` | not measured |
| `m4vc1-addrobj-sign-void-trip` | C/Expr | addrObjP: `(unsigned int *)(void *)&u.i` names no object | C/SemTestsVolCases `sign_cast_designation` | not measured |
| `m4vc1-early-volobj-calls` | C/Expr | RedUB.earlyVolObj: the early read is judged with a call left in the right operand | C/SemTestsEvalOrder `early_read_vol_call_not_ub` | not measured |
| `m4vc1-early-volobj-held` | C/Expr | RedUB.earlyVolObj: the early read is judged where its bytes cannot be held (an indeterminate pointer), an order Red.compoundRead does not take | C/SemTestsEvalOrder `early_read_vol_indet_ptr_not_ub` | not measured |
| `m4vc1-early-volobj-expose` | C/Expr | RedUB.earlyVolObj: the early read is judged where the load would expose an object, an order Red.compoundRead does not take | C/SemTestsEvalOrder `early_read_vol_expose_not_ub` | not measured |
| `m4vc1-addrobj-qual-conv` | C/Expr | addrObjP: a qualification conversion drops a pending conversion | C/SemTestsVolCases `first_member_deref_back` | not measured |

**Equivalent mutants, removed (PR 3d, #1048).** Two former rows,
`m4vc1-ptrobj-char-add0` and `m4vc1-ptrobj-char-addr`, mutated
`ptrObj`'s shortcut branches for a pending conversion through a
character or `void` pointer, `p + 0` (`ptrAdd`, `constOff … == some 0`)
and `&*p` (`addrOf (deref p)`), to `if false`. They are equivalent: in a
well-typed AST, `p + 0` and `&*p` have `p`'s type, so the general path
(`pendAcc pd ty acc`, then `constOff … == some 0` or `none`) gives the
same designation as the shortcut. The only difference is an `acc` reset
that `VolTouch`'s location check cannot observe. The two survived every
test, and were removed with the coordinator's agreement. Removing the
redundant branches themselves is a proposed trusted simplification,
#1053.

## Objects that cannot be placed below the bound (issue #309)

| Mutation | File | Change | Designated test | Also rejected by |
|---|---|---|---|---|
| `rf-validaddr-placement` | C/Mem | ValidAddr: the witness is any consistent placement, not a Placement | C/SemTestsPlacement `two_holes_reveal` | not measured |
| `rf-validaddr-placement-env` | C/Mem | ValidAddr: the witness is any consistent placement, not a Placement (an environment allocation's provisional check) | C/SemTestsPlacement `env_alloc_hole_invalid` | not measured |
| `rf-placewith-placement` | C/Mem | PlaceWith: any consistent placement decides a comparison, an unbounded one too | C/SemTestsPlacement `cmp_high_false` | not measured |
| `rf-aligned-placement` | C/Mem | Aligned: every consistent placement must align the pointer, the unbounded ones too | C/SemTestsPlacement `forced_aligned` | not measured |
| `rf-initzerovol-ub` | C/Step | Step.initZeroVolUB: the zero initialisation of a volatile object with no address left is never undefined | C/SemTestsDeep `init_zero_vol_full_ub` | not measured |
| `rf-envalloc-keepsbound` | C/Env | EnvOps.alloc: an environment allocation may take the only bounded room a local needs | C/SemTestsPlacement `env_alloc_keeps_bound` | not measured |
| `rf-envalloc-bounded` | C/Env | EnvOps.alloc: an environment allocation must leave a bounded placement, even in a memory that had none | C/SemTestsPlacement `env_alloc_unbounded_ok` | not measured |
| `rf-argsmem-keepsbound` | C/Args | ArgsMem: the program's arguments may take the only bounded room an object needs | C/SemTestsPlacement `argv_keeps_bound` | not measured |
| `rf-asms0place-ub` | C/Step | Step.asmS0PlaceUB: an asm statement without operands whose live objects cannot all be placed is never undefined | C/SemTestsDeep `asm_s0_place_ub` | not measured |
| `rf-asmplace-ub` | C/Step | Step.asmPlaceUB: an asm block whose live objects cannot all be placed is never undefined | C/SemTestsDeep `asm_place_ub` | not measured |
| `rf-asmplace-itemsok` | C/Step | Step.asmPlaceUB without AsmItemsOK: an asm block with an operand AsmItemsOK refuses is undefined when its objects cannot all be placed | C/SemTestsDeep `asm_place_refused_not_ub` | not measured |
| `rf-asmplace-apart` | C/Asm | AsmOutsApart with the outputs' alignments for 1 in its two Mem.Resolve premises | C/SemTestsVolCases `asm_place_overlap_not_ub` | not measured |
| `rf-retoutshare-ub` | C/Step | Step.retOutShareUB: a return to the environment whose reachable objects cannot be shared at any choice of addresses is never undefined | C/SemTestsDeep `ret_out_share_ub` | not measured |
| `rf-retoutshare-demonic` | C/Step | Step.retOutShareUB: a return is undefined when some conversion at some choice of addresses is followed by no closure, though another is | C/SemTestsDeep `ret_choice_not_ub` | not measured |
| `rf-envplace-ub` | C/Step | Step.envPlaceUB: an environment response that needs an address the units have no room for is never undefined | C/SemTestsDeep `env_read_place_ub` | not measured |
| `rf-fits-align` | C/Mem | Block.Fits: the fresh-block bound drops the alignment term (size ≤ bound, not align + size ≤ bound); the positive-alignment and revealed-address checks stay | C/SemTestsPlacement `fits_exact` | not measured |
| `rf-initzerobf-ub` | C/Step | Step.initZeroBFUB: a bit-field zero step whose write cannot reveal a kept fragment's block is never undefined | C/SemTestsBitfields `bf_zero_place_ub` | not measured |
| `rf-litzerobf-ub` | C/Expr | RedUB.litZeroBFUB: a literal's bit-field zero step whose write cannot reveal a kept fragment's block is never undefined | C/SemTestsCompLitBF `lit_bf_zero_place_ub` | not measured |
| `rf-initzerobf-inblock` | C/Step | Step.initZeroBFUB without FragsInBlock: a bit-field zero step whose kept fragment is beyond its block is undefined | C/SemTestsBitfields `bf_zero_oob_not_ub` | not measured |
| `rf-litzerobf-inblock` | C/Expr | RedUB.litZeroBFUB without FragsInBlock: a literal's bit-field zero step whose kept fragment is beyond its block is undefined | C/SemTestsCompLitBF `lit_bf_zero_oob_not_ub` | not measured |
| `rf-envplace-inblock` | C/Env | EnvPlaceFail.readExpose without FragsInBlock: a read whose fragment is beyond its block is undefined | C/SemTestsDeep `env_read_oob_not_ub` | not measured |
| `rf-envplace-expose-byte` | C/Env | EnvPlaceFail.readExpose without its ByteMayRead premise | C/SemTestsDeep `env_read_expose_wrong_byte` | not measured |
| `rf-bytemayread-bound` | C/Mem | ByteMayRead without the bound on the fragment's block | C/SemTestsDeep `mFr_no_read_high` | not measured |
| `rf-bytemayread-own` | C/Mem | ByteMayRead with the bound on every block, not only the fragment's | C/SemTestsDeep `mFrU_may_read` | not measured |
| `rf-bytemayread-observed` | C/Mem | ByteMayRead without the recorded comparisons | C/SemTestsDeep `mFrC_no_read` | not measured |
| `rf-envplace-expose` | C/Env | EnvPlaceFail.readExpose dropped: a read whose fragment's block has no address left is never undefined | C/SemTestsDeep `env_read_place_ub` | not measured |
| `rf-envplace-closure` | C/Env | EnvPlaceFail.readClosure dropped: a read whose closure has no address left is never undefined | C/SemTestsDeep `env_read_closure_ub` | not measured |
| `rf-envplace-closure-byte` | C/Env | EnvPlaceFail.readClosure: the read's byte need not be the one exposure gives | C/SemTestsDeep `env_read_closure_wrong_byte` | not measured |
| `rf-envresp-pending` | C/Step | EnvRespOK: a step of a call (envStep) need not have a pending call to be undefined | C/SemTestsDeep `env_read_no_pending` | not measured |
| `rf-envresp-decode` | C/Step | EnvRespOK: a return need not be a value of the pending call's type (OfAbiRet) to be undefined | C/SemTestsDeep `env_ret_bad_bool_not_ub` | not measured |
| `rf-envresp-decode-callin` | C/Step | EnvRespOK: a call in's arguments need not be values of the parameters' types (OfAbiList) to be undefined | C/SemTestsAbiShape `callIn_unread_not_respOK` | not measured |

## A call in's target, judged after its operations (issue #487)

| Mutation | File | Change | Designated test | Also rejected by |
|---|---|---|---|---|
| `cv-callin-before` | C/Step | Step.callIn: the target is judged before the operations, so a callback the reads make callable does not start | C/SemTestsCallInVis `callIn_after_reads` | not measured |
| `cv-callinvol-before` | C/Step | Step.callInVol: the target is judged before the operations, so a callback with volatile parameters the reads make callable does not start | C/SemTestsCallInVis `callInVol_after_ops` | not measured |
| `cv-callinub-before` | C/Step | Step.callInUB: the target is judged before the operations, so a callback the reads make callable whose parameters cannot be placed is not undefined | C/SemTestsCallInVis `callInUB_after_ops` | not measured |
| `cv-envviol-target-before` | C/Step | EnvViolation (callIn): the no-target check uses the memory before the operations, so a callback the reads make callable is a violation | C/SemTestsCallInVis `callIn_after_reads_ok` | not measured |
| `cv-envviol-shape-before` | C/Step | EnvViolation (callIn): in the EnvOps arm, uses the CallInShape before the operations, admitting an ill-shaped call in as a violation | C/SemTestsCallInVis `callIn_after_reads_arity` | not measured |
| `cv-uncov-target-before` | C/Step | EnvViolation (callInUncovered): in the EnvOps arm, the target is judged before the operations, so an uncovered callee the reads make callable is no violation | C/SemTestsCallInVis `uncovered_after_reads` | not measured |

## Issue #359: qualification conversions (C17 6.3.2.3p2)

`c-r1-conv-align` and `c-r4-void-round-trip` follow the new premise of
`Conv.ptrToPtr`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c359-qual-conv-checked` | C/Value | Conv.ptrToPtr: a conversion that only adds qualifiers is checked for alignment, so a misaligned foreign int * does not convert to const int * | C/SemTestsR4 `qual_conv_misaligned_ok` | not measured |
| `c359-qual-conv-any-type` | C/Value | addsQuals: any pointee type counts, so (int *)((char *)&x + 1) is not checked for alignment | C/SemTestsR1 `ptr_conv_misaligned_ub` | not measured |
| `c359-qual-conv-drop` | C/Value | addsQuals: qualifiers may be removed, so a misaligned foreign const int * converts to int * | C/SemTestsR4 `qual_conv_drop_ub` | not measured |
| `c359-qual-conv-align` | C/Value | addsQuals: another GNU alignment counts, so a misaligned int * converts to a pointer to an aligned(16) typedef | C/SemTestsR4 `qual_conv_align_ub` | not measured |

## Issue #406: comparisons of pointers that differ in qualifiers

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c406-qual-cmp-cast` | C/Expr | Red.convQualImplicit: a cast counts too, so a misaligned foreign const int * casts to int * | C/SemTestsQualCmp `cast_drop_no_step` | not measured |
| `c406-qual-cmp-any-type` | C/Value | qualsOnly: any pointee type counts, so a misaligned int * converts implicitly to const unsigned * | C/SemTestsQualCmp `implicit_other_type_no_step` | not measured |
| `c406-qual-cmp-align` | C/Value | qualsOnly: another GNU alignment counts, so a misaligned int * converts implicitly to a pointer to an aligned(16) typedef | C/SemTestsQualCmp `implicit_align_no_step` | not measured |

## Issue #245: symbol visibility

The source admits the `default` and `hidden` visibilities
(`SymbolAttrs.visOnly`, `Slice.checkAttrs`), and the linked-image check
compares the visibility our units give each of our symbols with the
image's (`visProblems`, from `st_other`) for the checked set: the names
our units define strongly, and those they make hidden (in a shared
object, a default definition the image has only as a local symbol has
no global entry and is not compared).
`C.Linked.WF.visDef` is a proposition and `CLinkCheck.visDefB` its
decision, proved sound against it (`visDefB_sound`, in
`CLinkCheck.wfCore_sound`). The two sides behave differently under
mutation: weakening `visDefB` while `WF.visDef` stays fixed makes the
checker accept a link the proposition does not admit, which breaks the
soundness proof, so the build rejects it; weakening `WF.visDef` (the
specification) can leave the proof valid, since a stricter check stays
sound, so that side has a test of the proposition itself
(`SemTestsLinkAttrs.hidden_use_not_wf`, mutant `vis-wf-def`), beside the
checker's `visibility_links` tests.
`vis-img-defined` is killed at the helper: `modelWith` passes
`visProblems` only the defined symbols (`Elf.File.definedSymbols`), so
on that path it is equivalent.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `vis-visonly-protected` | C/Program | SymbolAttrs.visOnly: protected visibility is admitted too, so C.Linked.WF (and wfCore) accept it | DriverTests `visibility_links` | not measured |
| `vis-wf-def` | C/Program | C.Linked.WF.visDef: a used hidden declaration needs no definition (the field's conclusion is True) | C/SemTestsLinkAttrs `hidden_use_not_wf` | not measured |
| `vis-slice-protected` | Slice | Slice.checkAttrs: protected visibility is in the slice | IntakeTests `visibility_attrs` | not measured |
| `vis-elf-bits` | Elf | Symbol.vis: a symbol's visibility is the low bit of st_other, not the low two | ImageTests `visibility_checked` (ElfTests, which imports ImageTests, `elf_sym_vis` too) | not measured |
| `vis-elf-offset` | Elf | parseSymbols: st_other (and so the visibility) is read from st_info | ElfTests `elf_sym_vis` | not measured |
| `vis-img-skip` | ImageCheck | ImageCheck.modelWith: our symbols' visibility is not checked (no visProblems) | ImageTests `model_visibility` | not measured |
| `vis-img-want` | ImageCheck | visProblems: every symbol of ours is wanted with the default visibility, also one our units make hidden | ImageTests `visibility_checked` | not measured |
| `vis-img-undefined` | ImageCheck | visProblems: a symbol our units make hidden may have neither a global nor a local definition in the image | ImageTests `visibility_checked` | not measured |
| `vis-img-byref` | ImageCheck | visProblems: a name made hidden only by a hidden declaration's reference passes (its definition default, or foreign) | ImageTests `visibility_checked` | not measured |
| `vis-img-calltarget` | ImageCheck | visProblems: a library or reserved name (memset) may be hidden | ImageTests `visibility_checked` | not measured |
| `vis-name-dunder` | ImageCheck | reservedName: a name with a leading __ (C17 7.1.3p1: __udivti3) may be hidden | ImageTests `visibility_checked` | not measured |
| `vis-name-upper` | ImageCheck | reservedName: a name of _ and an uppercase letter (C17 7.1.3p1: _GLOBAL_OFFSET_TABLE_) may be hidden | ImageTests `visibility_checked` | not measured |
| `vis-name-widen` | ImageCheck | reservedName: a name of _ and a lowercase letter (_lean_main, #243) is refused too | ImageTests `visibility_checked` | not measured |
| `vis-name-library` | ImageCheck | libraryName: a C17 library function (fopen) may be hidden | ImageTests `visibility_checked` | not measured |
| `vis-name-builtin` | ImageCheck | libraryName: a function the frontend lowers its builtin to (index) may be hidden | ImageTests `visibility_checked` | not measured |
| `vis-name-math` | ImageCheck | libraryName: a math function or its f or l variant (floorf, cerf) may be hidden | ImageTests `visibility_checked` | not measured |
| `vis-img-local-any` | ImageCheck | visProblems: a hidden definition the image has as a local symbol only passes whether or not the reader kept it as a localised definition (#245) | ImageTests `visibility_checked` | not measured |
| `vis-img-local-vis` | ImageCheck | visProblems: a localised definition standing for a hidden one of ours passes whatever its ELF visibility, protected or internal included (#245, round 3 of PR #677) | ImageTests `visibility_checked` | not measured |
| `vis-img-local-shared` | ImageCheck | visProblems: a shared object's localised hidden definition passes (#245: refused for now) | ImageTests `visibility_checked` | not measured |
| `vis-img-local-ref` | ImageCheck | visProblems: a localised definition of a name only another unit's reference makes hidden passes (#245) | ImageTests `visibility_checked` | not measured |
| `vis-img-default-local` | ImageCheck | visProblems: in an executable, a default definition of ours the linker made local, kept as a localised definition, passes (#677 round 1) | ImageTests `visibility_checked` | not measured |
| `img-localised-foreign` | ImageCheck | ImageCheck.modelWith: in an executable, a foreign localised definition binds our references (#245) | ImageTests `foreign_localised_unbound` | not measured |
| `img-witness-def` | ImageCheck | localWitness: a unit's anchor that is a name it defines, made local by the linker, witnesses its local symbols (#245) | ImageTests `discards_unwitnessed` | not measured |
| `vis-img-weak` | ImageCheck | visProblems: a weak definition of a name our units make hidden counts as its strong definition | ImageTests `visibility_checked` | not measured |
| `vis-img-defined` | ImageCheck | visProblems: an undefined entry of a hidden symbol counts as its definition (helper-level: modelWith passes only defined symbols) | ImageTests `visibility_checked` | not measured |

## Issue #244: units the link discarded

A `--gc-sections` link can discard a recorded unit whole
(`ImageCheck.unitDiscarded`, `discardsOf`; docs/DRIVER.md, *Units the
link discarded*). `tests/link-image.sh` also checks these on GNU ld's
links and lean-cc's own.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `img-discard-partial` | ImageCheck | unitDiscarded: a unit the link kept part of is taken as discarded whole | ImageTests `discard_partial` | not measured |
| `img-discard-defined` | ImageCheck | unitDiscarded: a unit with no anchor in the image but one of its external names there is taken as discarded | ImageTests `discard_defined` | not measured |
| `img-discard-dynsym` | ImageCheck | SymIndex.of: the dynamic symbol table is not read, so a name of the unit only in .dynsym is no evidence | ImageTests `discard_defined` | not measured |
| `img-discard-binding` | ImageCheck | SymIndex.globalDef: a symbol of any binding counts as one of the unit's external names, so another file's static of that name refuses the discard | ImageTests `discard_whole` | not measured |
| `img-discard-local` | ImageCheck | unitDiscarded: a local symbol of one of the unit's labels is no evidence that the unit was kept | ImageTests `discard_local_kept` | not measured |
| `img-discard-no-anchor` | ImageCheck | unitDiscarded: a piece without an anchor no longer keeps its unit, so a unit whose other anchors are gone is taken as discarded | ImageTests `discard_no_anchor` | not measured |
| `img-discard-symtab` | ImageCheck | discardsOf: an image without a symbol table is classified like one with an empty table (every unit seems discarded) | ImageTests `discards_no_symtab` | not measured |
| `img-discard-all` | ImageCheck | discardsOf: a link whose units all seem discarded is refused only through the fallback, as unwitnessed (discardUnwitnessed), not as allDiscarded | ImageTests `discards_all` | not measured |
| `img-discard-witness` | ImageCheck | discardsOf: a discard needs no unit's retained local anchor to witness that the local symbols were not stripped | ImageTests `discards_unwitnessed` | not measured |
| `img-discard-listed` | ImageCheck | discardsOf: a link with a unit's classification problem (a partial discard, say) flags no discard, so the units it discarded whole are not listed | ImageTests `discards_listed_on_refusal` | not measured |
| `img-discard-defined-only` | ImageCheck | SymIndex.globalDef: an undefined symbol of one of the unit's names counts as evidence that the unit was kept | ImageTests `discard_undefined_weak` | not measured |
| `img-discard-undefined-anchor` | ImageCheck | SymIndex.of: an undefined symbol of an anchor's name counts as the anchor | ImageTests `discard_undefined_anchor` | not measured |
| `img-discard-dynsym-file` | ImageCheck | discards: the file's dynamic symbol table is not passed on, so a name of the unit only in .dynsym is no evidence | ImageTests `discards_dynsym_file` | not measured |
| `img-discard-copies` | ImageCheck | copiesProblem: a unit the image carries two identical records of, with one copy's anchors, passes as kept | ImageTests `discards_copies` | not measured |
| `img-discard-copies-anchorless` | ImageCheck | copiesProblem: a unit carried twice with a piece that has no anchor is refused as kept in part, not left to place | ImageTests `discards_copies` | not measured |

## #36's snapshot part: the memory at a return to the environment (IMAGE-CHECK.md, PR 1)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `snap-retout-internal` | C/Step | Step.retOut: a return into an internal caller may be a return to the environment | C/SemTestsSnap `no_retOut_into_internal` | not measured |
| `snap-retout-late-convert` | C/Step | Step.retOut: the result is converted after the activation's objects die | C/SemTestsSnap `return_local_addr` | not measured |
| `snap-retout-premise` | C/Step | Step.retOut: the snapshot need not agree with the memory (no `Mem.SnapOK` premise) | C/SemTestsTls `main_return_snapshot` | not measured |
| `snap-values` | C/Mem | Mem.SnapOK: a shared byte need only be mapped, to any value | C/SemTestsTls `main_return_snapshot` | not measured |
| `snap-mapped` | C/Mem | Mem.SnapOK: a shared byte may be unmapped in the snapshot | C/SemTestsTls `main_return_snapshot` | not measured |
| `c2b-retout-no-reveal` | C/Step | Step.retOut: the resolution of the shared bytes' dead fragments is discarded (snapshot, mask and record at `m₃`, before it) | C/SemTestsStructAbi `retOut_agg_step` | not measured |
| `c2b-refused-not-fault` | C/Step | openLTS: `State.refused` is not a fault | C/SemTestsRevealShared `huge_return_fault` | not measured |
| `c2b-retout-refused-wrong` | C/Step | Step.retOutRefused: a return whose shared dead fragments cannot be resolved is undefined (`.wrong`, not `.refused`) | C/SemTestsRevealShared `huge_return_refused` | not measured |
| `c2c-retout-refused-shape` | C/Step | Step.retOutRefused: a return is refused without its placement-free shape (no conversion and sharing at some choice of addresses) | C/SemTestsDeep `ret_undef_not_refused` | not measured |
| `c2c-placerefused-presome` | C/Step | CallStep.placeRefused: a call is refused without its contract's precondition at some completion of the view (no `ExtPreSome` premise) | C/SemTestsCompletion `call_completion_not_refused` | not measured |
| `c2c-presome-shape` | C/Step | ExtPreSome: the precondition is judged at a completion without the call's sharing (no placement-free shape) | C/SemTestsCompletion `call_noshape_not_refused` | not measured |
| `c2c-mainretcompub-shape` | C/Closed | CStep.mainRetCompUB: main's refused return is undefined where exit's precondition fails at every completion, also without a placement-free shape (no `ExitShape` premise) | C/SemTestsCompletion `main_noshape_not_wrong` | not measured |
| `c2c-presome-shapeaddrs` | C/Step | ExtPreSome: the shape's addresses need not be a placement (no `Mem.ShapeAddrs`), so a block it places may overlap another and a completion read the other's byte | C/SemTestsCompletion `buf_no_presome` | not measured |
| `c2c-argfragsat-pad` | C/Step | argFragsAt: the completions' exposure includes the padding's fragments (no `¬ PadAt` condition) | C/SemTestsRevealShared `argFragsAt_pad` | not measured |
| `c2c-argfragsat-nolayout` | C/Step | argFragsAt: a structure argument with no layout (`LaidOut` fails) contributes no bytes to the completions' exposure (`ExposeFrags`), so its fragments are not exposed there | C/SemTestsRevealShared `argFragsAt_noLayout` | not measured |
| `c2c-unresolved-undef` | C/Mem | Mem.UnresolvedAt: the completions fill only pointer fragments with no integer value, not indeterminate (`.undef`) shared bytes | C/SemTestsCompletion `mFrF_undef_at` (so `undef_str_refused`) | not measured |
| `c2c-argfill-undef` | C/Env | Mem.argViewFill: the completions' argument views fill only padding, not an aggregate argument's indeterminate bytes | C/SemTestsCompletion `bc_presome` (so `bc_refused`, `bc_preOK`) | not measured |
| `c2c-argfill-pad` | C/Env | Mem.argViewFill: the completions' argument views fill only indeterminate bytes, not a structure argument's known padding | C/SemTestsCompletion `pt_presome` | not measured |
| `c2c-argfill-nolayout` | C/Env | Mem.argViewFill: a structure argument with no layout keeps every byte's view at the completions (no byte may take another value) | C/SemTestsCompletion `e_preOK` (so `e_callReady`, `e_fltCallOut`) | not measured |
| `c2c-retout-refused-share` | C/Step | Step.retOutRefused: a return is refused without the sharing of its placement-free shape (the conversion kept) | C/SemTestsDeep `ret_noshare_not_refused` | not measured |
| `c2b-argview-pad` | C/Env | Mem.argViewAt: a padding byte of an aggregate argument is resolved too (no `¬ PadAt` condition) | C/SemTestsRevealShared `argView_pad` | not measured |
| `c2b-shared-resolved-alive` | C/Mem | Mem.SharedResolved: only live pointees need an address, so a shared fragment of a dead block with none counts as resolved | C/RevealSharedFacts `RevealShared.eq_of_resolved` | not measured |
| `snap-open-label` | Target/X64/Open | Step.retOut: the return's snapshot is empty, not the data memory | OpenTests `retOut_at_ra` | not measured |
| `open-retout-df` | Target/X64/Open | Step.retOut: the direction flag need not be clear | OpenTests `retOut_needs_df_clear` | not measured |
| `open-retout-saved` | Target/X64/Open | Step.retOut: the saved registers need not be restored | OpenTests `retOut_needs_saved` | not measured |
| `m50-retout-mem` | Target/X64/Abi | AbiMatch: a return out's snapshot need not be the data memory | Target/AbiTests `not_abiMatch_retOut_snapshot` | not measured |

## The edition (CHOICE-ORACLE.md section 10, PR 2)

The library clauses take the calling unit's edition: the hunks of the
mutations of `Step.extRet`, `Step.envStep`, `Step.envIdle`, `ContractOK`,
`EnvViolation`, `CallStep.external`, `FltCallOut`, `Step.callIn`,
`Step.callInVol`, `Step.callInUB`, `CStep.mainRet`, `CStep.mainRetUB`
and `Contract.chk` follow the edition-indexed forms, with the faults they
inject unchanged.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ed-contractok-c17` | C/Step | ContractOK: a response is judged at C17 whatever the edition of the pending call's unit | C/SemTestsEdition `response_c99_caller_checked` | not measured |
| `ed-contractok-c99` | C/Step | ContractOK: a response is judged at C99 whatever the edition of the pending call's unit | C/SemTestsEdition `response_c17_caller_free` | not measured |
| `ed-mainret-ub-c17` | C/Closed | CStep.mainRetUB: the implicit exit is judged at C17 whatever main's unit's edition | C/SemTestsEdition `main_return_c99_ub` | not measured |
| `ed-mainret-c99` | C/Closed | CStep.mainRet: the implicit exit is judged at C99 whatever main's unit's edition | C/SemTestsEdition `main_return_c17_calls_exit` | not measured |
| `ed-mainret-ub-unit0` | C/Closed | CStep.mainRetUB: the implicit exit is judged at unit 0's edition, not main's unit's | C/SemTestsEdition `main_return_unit1_c99_ub` | not measured |
| `ed-envstep-c17` | C/Step | Step.envStep: the environment's operations are judged at C17 whatever the call's edition | C/SemTestsEdition `envStep_c99_caller_envBad` | not measured |
| `ed-mainret-unit0` | C/Closed | CStep.mainRet: the implicit exit is judged at unit 0's edition, not main's unit's | C/SemTestsEdition `main_return_unit1_c17_calls_exit` | not measured |
| `ed-envviol-extret-c17` | C/Step | EnvViolation: a return is judged a violation at C17 whatever the call's edition | C/SemTestsEdition `response_c99_caller_envBad_step` | not measured |
| `ed-envviol-envstep-c17` | C/Step | EnvViolation: the environment's operations are judged a violation at C17 whatever the call's edition | C/SemTestsEdition `envStep_c99_caller_envBad_step` | not measured |
| `ed-mainret-c17` | C/Closed | CStep.mainRet: the implicit exit is judged at C17 whatever main's unit's edition | C/SemTestsEdition `main_return_c99_no_exit` | not measured |
| `ed-mainret-ub-c99` | C/Closed | CStep.mainRetUB: the implicit exit is judged at C99 whatever main's unit's edition | C/SemTestsEdition `main_return_c17_no_ub` | not measured |
| `ed-envviol-extret-c99` | C/Step | EnvViolation: a return is judged a violation at C99 whatever the call's edition | C/SemTestsEdition `response_c17_caller_no_violation` | not measured |
| `ed-envviol-envstep-c99` | C/Step | EnvViolation: the environment's operations are judged a violation at C99 whatever the call's edition | C/SemTestsEdition `envStep_c17_caller_no_violation` | not measured |
| `ed-base-c99` | C/Profile | Profile.base: the default profile is C99's | C/SemTestsEdition `base_is_c17` | not measured |

## Issue #440: a pointer's bytes rewritten through a character view

`C/SemTestsPtrBytes.lean` pins what the memory model does with `int x =
0; int *p = &x; unsigned char *v = (unsigned char *)&p`, where `x` is
not yet exposed. With `x` a scalar revealed at the fixed address
`0x1000` and, after the read exposes it, the only candidate, every step of `v[7] = v[7]` then `*p`
(the read exposes `x`, the store, the reload as `&x`, the read of 0) is
checked for every execution; with `x`'s address not yet revealed, every
read exposes it. After `v[7] = 0` with no read, at the fixed address
every reload has empty provenance, or is the one-past pointer of an
exposed object just below `x`; with `x`'s address not yet revealed, one
reload is shown, and every pointer result has empty provenance. In `qm`, at the boundary of two adjacent live, exposed objects, `y` and
`x`, the only candidates at `0x1000`, every load of `p`
holding reconstructed bytes spelling `0x1000`, their shared boundary
(`pInts`, `pStored`), is the ambiguity with the next identifier,
so two loads are distinct ambiguities, which `Mem.SameObj` relates since
#440 PR 2 by linking them (`ambLink`, `Mem.link`: later uses pick
alike); intact fragments of an ambiguous pointer reload as that one
ambiguity. Two ambiguities sharing exactly one candidate, the upper of one and the
lower of the other, a live object block, in distinct classes with no
recorded choice, are related by committing both to it (`ambUpLow`, `ambLowUp`); a pair whose
only common candidate is in the same position has no rule. `ambLink` does not apply
once either side has a recorded choice (`sameObj_amb_committed_none`),
nor do the crossed rules (VerifiedCC/C/SemTestsPtrBytesRed.lean
`sameObj_crossed_committed_none`; one side
normalised to its other candidate, VerifiedCC/C/SemTestsPtrBytes.lean
`sameObj_shared_committed_other_none` and SemTestsPtrBytesRed.lean
`alias_other_choice`). That file also checks the steps that consume the
rules (`Red.ptrRel`, `Red.ptrDiff`), the uses after a link, linked aliases,
unsequenced operands, the environment's returns and frees;
VerifiedCC/IR/Lc/SemTests.lean `lc_amb_link`, `lc_amb_crossed`, `lc_amb_crossed_rel` and
`lc_amb_alias` the IR forms. `Mem.choiceOf` reads a choice
through the representative `Mem.ambRep`, and `Mem.commit` records it
there (`link_picks_alike`); VerifiedCC/C/MemRep.lean proves that `link`
keeps the representative idempotent.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c440-char-read-exposes` | C/Mem | Decode.int: an integer read of a pointer's fragment reveals its object without exposing it, so, for an object not yet exposed, v[7] = v[7] loses *p | C/SemTestsPtrBytes `char_read_exposes` | not measured |
| `c440-expose-skip` | C/Mem | ExposeFrags.fragDead: a live pointer's fragment may be skipped (no reveal of a dead block either), so a character read of it need not expose its object | C/SemTestsPtrBytes `expose_known` | not measured |
| `c440-cand-unexposed` | C/Mem | Cand: an unexposed object is a candidate, so v[7] = 0 with no read, of an object not yet exposed, keeps *p | C/SemTestsPtrBytes `no_cand` | not measured |
| `c440-inttoptr-none-any` | C/Mem | IntToPtr.none: an address with a candidate may still convert to empty provenance, so a reload after v[7] = v[7] may lose *p | C/SemTestsPtrBytes `charcopy_reload_every` | not measured |
| `c440-inttoptr-two-upper` | C/Mem | IntToPtr.two: an address at the boundary of two exposed objects converts to the upper one, not an ambiguity | C/SemTestsPtrBytes `boundary_load` | not measured |
| `c440-amb-same-any` | C/Mem | SameObj.ambSame: two distinct identifiers with the same candidates also compare without a link, returning the memory unchanged, so later uses of the two can pick differently | C/SemTestsPtrBytes `sameObj_distinct_amb` | not measured |
| `c440-ptrints-no-bump` | C/Mem | Decode.ptrInts: the ambiguity counter does not move, so consecutive decodes of one boundary address share an ambiguity | C/SemTestsPtrBytes `ptrInts_amb_fresh` | not measured |
| `c440-link-dropped` | C/Mem | SameObj.ambLink: two ambiguities in previously separate classes are not linked, so their later uses pick independently: one can pick x and the other y | C/SemTestsPtrBytes `sameObj_distinct_amb` | not measured |
| `c440-link-choice-premise` | C/Mem | SameObj.ambLink: the first may already have a recorded choice; the link keeps it and the unresolved second inherits it, while the rule still reports the upper block even when that choice is the lower one | C/SemTestsPtrBytes `sameObj_amb_committed_none` | not measured |
| `c440-uplow-choice-premise` | C/Mem | SameObj.ambUpLow: the first may already have a recorded choice, so a raw pair whose first is committed to its other candidate still compares in the shared block | C/SemTestsPtrBytesRed `sameObj_crossed_committed_none` | not measured |
| `c440-uplow-one-commit` | C/Mem | SameObj.ambUpLow: only the first records the shared candidate, so the second can later pick its other one | C/SemTestsPtrBytes `sameObj_shared_amb` | not measured |
| `c440-link-noop` | C/Mem | Mem.link: changes nothing, so ambiguities in previously separate classes stay separate after a link and do not pick alike | C/SemTestsPtrBytes `link_picks_alike` | not measured |
| `c440-commit-key-self` | C/Mem | Mem.commit: records the choice for the identifier itself, not its representative, so a commit through a nonrepresentative is read by no member of the class, itself included | C/SemTestsPtrBytes `link_picks_alike` | not measured |
| `c440-choiceof-self` | C/Mem | Mem.choiceOf: reads the identifier's own choice, not its representative's, so a link has no effect on reading | C/SemTestsPtrBytes `link_picks_alike` | not measured |

## Issue #418: conversions to pointers to structures, unions and enumerated types

`C.ptrAlign` takes the unit's program: a structure's or union's alignment
from its composite table, an enumerated type's from its compatible type
(the frontend's layout of the unit), and the pointee's own `Quals.align`;
the natural alignment falls back to 1 where neither gives one (an
incomplete structure, union or GNU enumerated type, an `_Atomic` of an
incomplete structure or union).
`Slice.checkCompCast` refused (PR #441, until #755 PR 3) a conversion to
a pointer to a structure or union, or to an array (of arrays) of them,
from a pointer to an object type other than (possibly qualified) `void`
whose pointee type it estimated less aligned. #755 PR 3 removes it with
`Slice.srcAlign`: `ca-slice-src-size`, `ca-slice-dst-size` and
`ca-slice-compcast` are retired with it, and `ca-slice-compcast-restored`
restores the refusal.

The program parameter of `Conv`, `VolRMW` and `AtomicRMWNew` moves the
hunk text of 28 earlier mutations (the `Conv`, `VolRMW` and atomic rules
they mutate are unchanged): they follow it and were not rerun.
`c-r1-conv-align` follows `ptrAlign`'s new argument. `md-ptralign-depth`,
`vla-rowalign-outer` (was `vla-inneralign`) and `vla-ptralign-quals` are
retargeted to `rowAlign` and `ptrAlign`'s new body, and `vla-rowalign-layout`
and `vla-rowalign-quals` to `rowAlign`'s new place in `C/Value.lean`;
`vla-runtimearray` is now killed by a decay (`ptrAlign` no longer asks
`runtimeArray`). `vla-ptralign`, `vla-inneralign-layout` and
`vla-inneralign-quals` are retired with `innerAlign` and `arrayBase`:
`vla-rowalign-layout` and `vla-rowalign-quals` mutate the same rules.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ca-rowalign-comp` | C/Value | rowAlign: a structure or union asks no alignment, so a misaligned char * converts to a structure pointer | C/SemTestsConvAlign `struct_conv_ub` | not measured |
| `ca-rowalign-enum` | C/Value | rowAlign: without the unit's enumeration table (in objAlign and in the frontend's layout), so a misaligned char * converts to an enumerated-type pointer | C/SemTestsConvAlign `enum_conv_ub` | not measured |
| `ca-red-conv-unit` | C/Expr | Red.conv: converts with an empty program, not the acting unit's, so a misaligned char * casts to a structure pointer | C/SemTestsConvAlign `red_struct_conv_no_step` | not measured |
| `ca-red-conv-unit0` | C/Expr | Red.conv: converts with unit 0's program, not the acting unit's | C/SemTestsConvAlign `red_struct_conv_no_step` | not measured |
| `ca-slice-compcast-restored` | Frontend/Slice | Slice.compExpr: the composite alignment refusal (Slice.checkCompCast, before #755 PR 3) restored, so (struct s *)c for a char * c is refused | tests/lean/VoidPtrTests `voidptr_outside` | not measured |

## The indeterminate-read fix, C1 (CHOICE-ORACLE.md section 9, #267)

A character read (`Mem.LoadV`, chunk `.int 1 s`) of a never-written byte
(here and below: a byte whose current contents are `.undef`, never
written or since made so by a copy, `va_end`, an `asm` block's write-only memory output (`"=m"`) that no memory input or read-write memory output of the block covers (`asmKill`) or a
declaration reached again, `Step.initIndet`)
of an object that is not `register`-like picks the byte and writes it
back (`Mem.LoadChar.pick`); a `register`-like object's byte stored as `.undef`
(`Block.regLike`, set at `AllocLocals` from `regLikeIn`, C17 6.3.2.1p2)
and, at C1 (before C2a, section *A dead pointer's fragment reads as its address byte* below),
a dead pointer's fragment still read as `.undef`. `RedUB.picked`
makes a redex undefined when some pick of the byte it reads as a
character (`RedReadsChar`, `readTarget`) leaves it no step. Since #574
the rule is `RedReadsPick`, over a read at any chunk that picks
(`Chunk.picks`), and a wide read picks too (`Mem.LoadV.wide`,
`Mem.PickAt` over a list of bytes): `ix-readschar-any`,
`ix-readschar-anybyte`, `ix-picked-before` and `ix-revealpick-nopick`
follow the new text, and `ix-wide-off`, `ix-wide-mixed`, `ix-wide-indet`,
`ix-wide-int`, `ix-wide-flt` and `ix-pickat-reglike` are new, as are
`ix-revealpick-reveal` and `ix-picked-reveal`: `RedReadsPick` is judged
in the memory after the reveal, as `RedReadsChar` was. Both are
equivalent in verdict: a location that resolves only after a reveal has
a misaligned placement, so the redex is undefined through the reveal
alone (`RedUB.placed`, `RevealPick.reveal`); they are killed because the
tests' proofs use the picked witness. These mutants
of `Mem.LoadV`, `Mem.PickAt` and `Chunk.wide`, but `ix-wide-flt`, are judged by
C/SemTestsIndetWide, which imports no proof of the compiler (a mutant
that makes one false would otherwise fail outside the named test, in
VerifiedCC/IR/Instr/LoadV.lean).
`ix-wide-indet` is an equivalent mutant while `Mem.Decode` gives no
`.undef` at a wide chunk (`Mem.load_wide_ne_undef`); it is killed
because `u_load_not_indet`'s proof uses the premise, not that fact.

The read rules' move to `Mem.LoadV` moves the hunk text of 18 earlier
mutations (`eo-compoundread-call` and `eo-compoundread-noexpose`, whose rule C1 changed, and 16 others: `c-r2-compound-read`, `m4v-read-stored`, `fc-read`,
`cc-compound-call-read`, `cc-fcompound-call-read`, `sg-intptradd-read`,
`sg-intptradd-call`, `lc-load-clash`, `cm-compound-repr`,
`cm-volrmw-compound-repr`, `cm-compound-read-flagged`,
`cm-load-clash-repr`, `cm-load-clash-member`,
`cm-fcompound-read-member`, `cm-volrmw-compound-read-flagged`, and
`m4vc1-alloc-locals`, which follows `AllocLocals`' new `regLike`
argument). The first two were rerun on the branch and killed (their
rows' tests unchanged). The other 16 mutate rules otherwise unchanged;
they follow the move and were not rerun.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ix-pick-reglike` | C/Mem | LoadChar.pick: a register-like object's never-written byte is picked too | C/SemTestsIndet `regLike_read_only` | not measured |
| `ix-pick-written` | C/Mem | LoadChar.pick: any byte of a block whose regLike is false read as indeterminate may also be picked, a fragment of a pointer into a missing block included | C/SemTestsIndet `frag_read_only` | not measured |
| `ix-pick-writeback` | C/Mem | LoadChar.pick: the picked byte is not written back, so a later read may differ | C/SemTestsIndet `pick_read` | not measured |
| `ix-reglike-any` | C/Mem | LoadChar.regLike: any object's never-written character byte may read as undef | C/SemTestsIndet `read_is_pick` | not measured |
| `ix-undef-any` | C/Mem | LoadChar.undef: a never-written character byte may read as undef | C/SemTestsIndet `read_is_pick` | not measured |
| `ix-readschar-any` | C/Expr | RedReadsPick: a _Bool read counts too, so it is judged over a pick of its byte | C/SemTestsIndet `bR_not_ub` | not measured |
| `ix-readtarget-compound` | C/Expr | readTarget: a compound assignment's read is not the redex's own, so c += INT_MAX on a never-written c is defined | C/SemTestsIndet `caR_picked_ub` | not measured |
| `ix-readtarget-intptradd` | C/Expr | readTarget: a GNU integer-plus-pointer assignment's read is not the redex's own, so a pick putting the pointer out of its object is not judged | C/SemTestsSmallGaps `intPtrAdd_char_picked_ub` | not measured |
| `ix-pick-writable` | C/Mem | LoadChar.pick: only a writable object's byte is picked, so a const object's never-written byte is not | C/SemTestsIndet `const_pick` | not measured |
| `ix-picked-before` | C/Expr | RedUB.picked: the redex is judged in the memory before the pick | C/SemTestsIndet `caR_picked_ub` | not measured |
| `ix-reglikein-addr` | C/AddrTaken | regLikeIn: a local whose address is taken is register-like | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-addrtaken-decay` | C/AddrTaken | ExprNode.addrTaken: an array's decay takes no address | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-addrtaken-addrof` | C/AddrTaken | ExprNode.addrTaken: & takes no address of its operand's object | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-baselocal-member` | C/AddrTaken | Expr.baseLocalOf: a member's address is not its object's | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-asm-conv` | C/AddrTaken | Expr.asmAddrTaken: a register asm input's lvalue conversion hides its object | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-baselocal-stmtexpr` | C/AddrTaken | Expr.baseLocalOf: a statement expression's result designates no object | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-reglikein-align` | C/AddrTaken | regLikeIn: an object declared with an alignment is register-like | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-reglikein-notreg` | C/AddrTaken | regLikeIn: a local the frontend marks notRegisterable (an erased address use or alignment specifier) is register-like | C/SemTestsIndet `frontend_regLike_erased` | not measured |
| `ix-alloclocals-reglike` | C/Step | AllocLocals: no local's block is register-like | C/SemTestsIndet `allocLocals_regLike` | not measured |
| `ix-compoundread-load` | C/Expr | Red.compoundRead: the early read is a Load, so it holds a never-written byte the right operand may pick | C/SemTestsIndet `early_read_not_held` | not measured |
| `ix-readschar-anybyte` | C/Expr | RedReadsPick: a redex's read may be judged over any byte | C/SemTestsIndet `caR_reads_only` | not measured |
| `ix-incdec-load` | C/Expr | Red.incDec: the read is a Load, so ++ on a never-written character has no step | C/SemTestsIndet `preIncR_steps` | not measured |
| `ix-fcompound-load` | C/Expr | Red.fcompound: the read is a Load, so a floating compound on a never-written character has no step | C/SemTestsFltCompound `fcompound_pick_ok` | not measured |
| `ix-volload-load` | C/Step | VolStep.load: the read is a Load, so a volatile character read of a never-written byte has no ABI value | C/SemTestsVolatile `vol_char_pick` | not measured |
| `ix-earlyvolobj-loadv` | C/Expr | RedUB.earlyVolObj: the early read is a LoadV leaving the memory unchanged, so a character read that would pick is not judged early | C/SemTestsEvalOrder `early_read_vol_pick_ub` | not measured |
| `ix-revealpick-nopick` | C/Expr | RevealPick: no pick is fixed in advance, so a volatile RMW's failing pick is not undefined | C/SemTestsVolRMW `sadd_pick_ub` | not measured |
| `ix-revealpick-reveal` | C/Expr | RevealPick.pick: the read's location is resolved before the reveal, so a read that only the reveal aligns has no pick (a reveal alone, RevealPick.reveal, still fixes a misaligned placement) | C/SemTestsIndetWide `pick_after_reveal` | not measured |
| `ix-picked-reveal` | C/Expr | RedUB.picked: the read's location is resolved before the reveal, so x += 1 on an unplaced int of alignment 1, whose access resolves only after the reveal, has no picked witness (RedUB.placed still makes it undefined through a misaligned placement) | C/SemTestsIndetWide `addR_picked_after_reveal` | not measured |
| `ix-wide-off` | C/Mem | LoadV.wide: a wide read never picks, so the read of w, a never-written unsigned int that is not register-like, has no result | C/SemTestsIndetWide `w_read_picks` | not measured |
| `ix-wide-mixed` | C/Mem | LoadV.other: a wide read of a never-written byte may still give mixed | C/SemTestsIndetWide `u_load_not_indet` | not measured |
| `ix-wide-indet` | C/Mem | LoadV.other: the premise excludes mixed only, not .undef | C/SemTestsIndetWide `u_load_not_indet` | not measured |
| `ix-wide-int` | C/Mem | Chunk.wide: no multi-byte integer chunk is wide, so the read of w, a never-written unsigned int that is not register-like, gives mixed (LoadV.other) and loses its picked result (character reads still pick) | C/SemTestsIndetWide `w_read_picks` | not measured |
| `ix-wide-flt` | C/Mem | Chunk.wide: no floating chunk picks | C/SemTestsIndetFloat `a0_read_picks` | not measured |
| `ix-pickat-reglike` | C/Mem | PickAt: a register-like object's never-written bytes are picked too | C/SemTestsIndetWide `r_load_indet` | not measured |
| `ix-addrtaken-assign` | C/AddrTaken | ExprNode.addrTaken: an assignment's object stays register-like | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-addrtaken-incdec` | C/AddrTaken | ExprNode.addrTaken: an incremented object stays register-like | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-addrtaken-init` | C/AddrTaken | Stmt.addrTaken: an object declared with an initialiser stays register-like | C/SemTestsIndet `frontend_regLike` | not measured |
| `ix-initmem-reglike` | C/Program | InitMem: a startup block may be register-like (drops notRegLike's content) | C/SemTestsTls `regLike_not_init` | not measured |
| `ix-initmem-reglike-pick` | C/Program | InitMem: a startup block may be register-like, so a never-written byte need not pick | C/SemTestsTls `init_copy_read_picks` | not measured |
| `ix-tlsinstance-reglike` | C/Tls | TlsInstance: a later thread's instance may be register-like (drops regLike's content) | C/SemTestsTls `regLike_not_instance` | not measured |
| `ix-volrmw-compound-load` | C/VolRMW | VolRMW.compound: the read is a Load, so c += 1 on a never-written volatile character has no step | C/SemTestsVolRMW `uadd_pick_steps` | not measured |
| `ix-volrmw-incdec-load` | C/VolRMW | VolRMW.incDec: the read is a Load, so c++ on a never-written volatile character has no step | C/SemTestsVolRMW `uinc_pick_steps` | not measured |
| `ix-volrmwread-load` | C/VolRMW | VolRMWRead: the read is a Load, so c /= 0 on a never-written volatile character goes wrong with no read event | C/SemTestsVolRMW `udiv_not_empty` | not measured |
| `ix-fcompoundback-load` | C/Expr | RedUB.fcompoundBack: the read is a Load, so a picked character's NaN result is not judged | C/SemTestsFltCompound `fcompound_pick_snan_ub` | not measured |
| `ix-intptradd-load` | C/Expr | Red.intPtrAdd: the read is a Load, so GNU c += p on a never-written character has no step | C/SemTestsSmallGaps `intPtrAdd_char_pick` | not measured |
| `ix-chunkof-bits` | C/Value | chunkOf: a bit-field width type has its storage chunk, so a character read of one picks 255 at a 3-bit type | C/SemTestsIndet `bits_no_access` | not measured |
| `ix-volrmwub-evs-orig` | C/Step | Step.volRMWUB: the read event is taken in the original memory, so c += INT_MAX may emit read 0 before wrong | C/SemTestsVolRMW `sadd_no_read0_ub` | not measured |

## The pointer read-modify-write reads pick (#839, third stage)

The read inside `q += n`, `q++` and their variably modified and volatile
forms picks an indeterminate byte (`Mem.LoadV`), and `readTarget` names
their redexes, so `RedUB.picked` judges them (docs/C-SEMANTICS.md,
`c17-155`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ip-rmw-ptrcompound` | C/Expr | Red.ptrCompound: the read of p is a Load, so p += 1 of a pointer holding an indeterminate byte has no step | C/SemTestsPtrRMWIndet `add_steps` | not measured |
| `ip-rmw-ptrincdec` | C/Expr | Red.ptrIncDec: the read of p is a Load, so p++ of a pointer holding an indeterminate byte has no step | C/SemTestsPtrRMWIndet `inc_steps` | not measured |
| `ip-rmw-vmptrcompound` | C/Expr | Red.vmPtrCompound: the read of p is a Load, so the variably modified p += 1 of a pointer holding an indeterminate byte has no step | C/SemTestsPtrRMWIndet `vm_add_steps` | not measured |
| `ip-rmw-vmptrincdec` | C/Expr | Red.vmPtrIncDec: the read of p is a Load, so the variably modified p++ of a pointer holding an indeterminate byte has no step | C/SemTestsPtrRMWIndet `vm_inc_steps` | not measured |
| `ip-vrmw-ptrcompound` | C/VolRMW | VolRMW.ptrCompound: the read of a volatile p is a Load, so p += 1 of a pointer holding an indeterminate byte has no successful read and write events | C/SemTestsPtrRMWIndet `vol_add_events` | not measured |
| `ip-vrmw-ptrincdec` | C/VolRMW | VolRMW.ptrIncDec: the read of a volatile p is a Load, so p++ of a pointer holding an indeterminate byte has no successful read and write events | C/SemTestsPtrRMWIndet `vol_inc_events` | not measured |
| `ip-vrmw-vmptrcompound` | C/VolRMW | VolRMW.vmPtrCompound: the read of a volatile p is a Load, so the variably modified p += 1 of a pointer holding an indeterminate byte has no successful read and write events | C/SemTestsPtrRMWIndet `vol_vm_add_events` | not measured |
| `ip-vrmw-vmptrincdec` | C/VolRMW | VolRMW.vmPtrIncDec: the read of a volatile p is a Load, so the variably modified p++ of a pointer holding an indeterminate byte has no successful read and write events | C/SemTestsPtrRMWIndet `vol_vm_inc_events` | not measured |
| `ip-rt-ptrcompound` | C/Expr | readTarget: p -= 1 has no read target, so RedUB.picked does not judge its pick and an escaping completion is not undefined | C/SemTestsPtrRMWIndet `sub_ub` | not measured |
| `ip-rt-ptrincdec` | C/Expr | readTarget: p-- has no read target, so RedUB.picked does not judge its pick and an escaping completion is not undefined | C/SemTestsPtrRMWIndet `dec_ub` | not measured |
| `ip-rt-vmptrcompound` | C/Expr | readTarget: the variably modified p -= 1 has no read target, so an escaping completion is not undefined | C/SemTestsPtrRMWIndet `vm_sub_ub` | not measured |
| `ip-rt-vmptrincdec` | C/Expr | readTarget: the variably modified p-- has no read target, so an escaping completion is not undefined | C/SemTestsPtrRMWIndet `vm_dec_ub` | not measured |

## Issue #244: lld's `.relro_padding`

The ELF reader leaves lld's zero-filled padding at the end of
`PT_GNU_RELRO`, when nonempty (`rawSections` takes only nonempty
allocated sections into the view), out of the
section view only under all of
`Elf.File.relroPadding`'s conditions (docs/TRUST.md). Eight mutants
drop a condition or one of its separate checks: the name; the type and
the header's `SHF_WRITE` (two rows); the symbol value check (a non-TLS
symbol's raw `st_value` in the section's range, whatever its section),
the symbol index check (any symbol)
and the dynamic symbol table (three rows); and the RELRO end and that the
segment is `PT_GNU_RELRO` (two rows). One more reads a thread-local
symbol's offset as an address, one compares a reserved section index
(`SHN_ABS`) with the section's, and one drops the padding from an
executable segment.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-relro-pad-name` | Elf | File.relroPadding: a section of any name is taken as lld's padding | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-nobits` | Elf | File.relroPadding: a section with file contents (not SHT_NOBITS) is taken as lld's padding | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-write` | Elf | File.relroPadding: a section whose header lacks SHF_WRITE is taken as lld's padding | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-sym-addr` | Elf | File.relroPadding: a matching raw st_value alone (absolute ones included) no longer keeps the section; the index check remains | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-sym-index` | Elf | File.relroPadding: a symbol of the section's index (at another address) does not keep it | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-dynsym` | Elf | File.relroPadding: the dynamic symbol table's parsed entries are not consulted, so a dynamic symbol in the section does not keep it | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-end` | Elf | File.relroPadding: the section need not end where PT_GNU_RELRO ends (any PT_GNU_RELRO header suffices) | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-relro-type` | Elf | File.relroPadding: the end of any segment counts, not only PT_GNU_RELRO's, so the padding's own PT_LOAD ending with it suffices | ElfTests `relro_padding_kept` | not measured |
| `elf-relro-pad-abs-index` | Elf | File.relroPadding: a reserved section index (SHN_ABS) is compared with the section's index, so an absolute symbol keeps a padding section that extended numbering gives that number | ElfTests `relro_padding_out` | not measured |
| `elf-relro-pad-tls` | Elf | File.relroPadding: a thread-local symbol's value, an offset in the TLS block, is read as an address, so it keeps the padding | ElfTests `relro_padding_out` | not measured |
| `elf-relro-pad-exec` | Elf | rawSections: the padding is left out even in an executable segment, so the writable-and-executable check does not see it | ElfTests `relro_padding_kept` | not measured |

## The lean-c-frontend f8a2f9da bump (#526)

`ExprNode.call`'s `generated` flag (lean-c-frontend#228) moves the hunk
text of `cc-call-entry-hole` and `s1-names-local-call`. `NodeInSlice`'s
`fabs` arm, which now admits `double` only, moves `b2-flt-nis`. All three
were rerun and are still killed. The new mutations cover the
double-only premise of `Red.fltBuiltin`, the `fabs` arm of `NodeInSlice`,
and the intake's refusals of the new nodes (#228, #230, #195) and of
GCC's static flexible-member initialiser (#214).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `b2-flt-double` | C/Expr | Red.fltBuiltin: a fabs node at long double steps on a binary64 operand | C/SemTestsBuiltins2 `fabs_off_double_stuck` | not measured |
| `b2-flt-nis-any` | C/Expr | NodeInSlice: fabs is in the slice at every type (fabsf undefined, not stuck) | C/SemTestsBuiltins2 `fabs_off_double_stuck` | not measured |
| `s1-generated-call` | Frontend/Slice | Slice.ExprNode.forbidden?: a call the frontend generates for an atomic operation is in the slice | tests/lean/IntakeTests `new_nodes_forbidden` | not measured |
| `s1-to-integral` | Frontend/Slice | Slice.ExprNode.forbidden?: the roundings to an integral value lose their slice.builtin refusal | tests/lean/IntakeTests `new_nodes_forbidden` | not measured |
| `s1-copysign` | Frontend/Slice | Slice.ExprNode.forbidden?: __builtin_copysign loses its slice.builtin refusal | tests/lean/IntakeTests `new_nodes_forbidden` | not measured |
| `s1-elementwise` | Frontend/Slice | Slice.ExprNode.forbidden?: the elementwise minimum and maximum lose their slice.builtin refusal | tests/lean/IntakeTests `new_nodes_forbidden` | not measured |
| `s1-flex-init` | Frontend/Slice | Slice.checkGlobal: a static initialiser of a flexible array member with one element loses its slice.init refusal (its type keeps slice.type) | tests/lean/IntakeTests `flex_init_rejected` | not measured |

## The lean-c-frontend 92db4912 bump (GNU labels as values)

The intake's refusals of lean-c-frontend#283's labels as values: the
node, the statement, the owner and the flattened item; and `prune`
keeping the function whose label a kept object takes.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-label-addr` | Frontend/Slice | Slice.ExprNode.forbidden?: the address of a label loses its early slice.label-address refusal (checkNode's remains) | tests/lean/IntakeTests `label_values_rejected` | not measured |
| `s1-computed-goto` | Frontend/Slice | Slice.checkStmt: a computed goto loses its slice.computed-goto refusal | tests/lean/IntakeTests `label_values_rejected` | not measured |
| `s1-label-owner` | Frontend/Slice | Slice.checkGlobal: an object that records the function whose label its initialiser takes loses its slice.label-address refusal | tests/lean/IntakeTests `label_values_rejected` | not measured |
| `s1-label-data` | Frontend/Slice | Slice.checkGlobal: a label address in a flattened initialiser loses its slice.label-address refusal (DataItem.inSlice keeps slice.init) | tests/lean/IntakeTests `label_values_rejected` | not measured |
| `s1-prune-label-owner` | Frontend/Slice | Slice.prune: an object's labelOwner does not keep the function, so a folded label address (a _Bool) loses it | tests/lean/IntakeTests `prune_keeps_label_owner` | not measured |
| `s1-prune-label-shared` | Frontend/Slice | Slice.prune: a labelOwner naming a shared-name inline body (sharedFunctions) does not keep its symbol | tests/lean/IntakeTests `prune_keeps_label_owner` | not measured |

## Issue #244: `.text` and `.rodata` share a rank

`SecKind.rank` gives `.text` and `.rodata` one rank (ledger 86), so lld's
layout, read-only data below the code, links; writable data still
follows, and `.bss` after `.data`. `X64.Loaded.extent` is only the
no-wrap bound, so such a link can be loaded (`LinkLowTests.fixture_loaded`).
That an image's code range holds no
read-only data (`LinkCheck.codeUnmappedOk`, tested by LinkTests
`check_code_mapped_ro`) has no mutant: weakening it breaks the proof of
`LinkCheck.check_code_unmapped` first.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extent-ceiling` | X64/Machine | Loaded.extent: the bound is 2^64, not 2^47, so an executable running a byte past the canonical lower half is loaded | TargetTests `edge_not_loaded` | not measured |
| `x64-extent-exclusive` | X64/Machine | Loaded.extent: the bound is strict, so an executable ending exactly at 2^47 (its last byte the last of the canonical lower half) is not loaded | TargetTests `edge_loaded` | not measured |
| `x64-extent-code-start` | X64/Machine | Loaded.extent: the executable's start address must again be at least codeLo, so a link with .rodata below .text is never loaded | LinkLowTests `fixture_loaded` | not measured |
| `link-rank-rodata-split` | Link | SecKind.rank: .rodata ranks after .text again, so lld's .rodata below the code is out of section order | LinkTests `rodata_before_text` | not measured |
| `link-rank-data-ro` | Link | SecKind.rank: .data shares the read-only rank, so a .data piece below .rodata links | LinkTests `data_before_rodata` | not measured |
| `link-rank-bss-data` | Link | SecKind.rank: .bss shares .data's rank, so a .bss piece below .data links | LinkTests `bss_before_data` | not measured |

## Issue #244: foreign objects under `PT_GNU_RELRO`

`ImageCheck.dynamicProblemsWith` refuses a candidate `PT_GNU_RELRO`
range (a nonempty page-rounded range a header describes, read
independently of the model's kept ranges, `Linked.relro`) that meets an
object our units mention (or, for one of modeled size 0, starts below
the range's end), and no longer one our units do not mention
(docs/TRUST.md, *The dynamic loader*). This retires `m6-relro-objects`,
`m6-relro-dso-name`, `m6-relro-dso-used` and `m6-relro-dso-pie` (the
`__dso_handle` exemption is subsumed). Two mutants change the mention
filter: one widens the exemption to every object, one removes the
filter. The mention filter's removal is close to the rule before this
PR but not the same: that rule also exempted an unmentioned 8-byte
`__dso_handle` in an `ET_DYN` file (`f.isPie`), and refused an unmentioned object of size 0 only when
it started in the range. Three more move a boundary by one (#550's
fourth review): the last protected byte for each kind of extent, and
the size-0 cutoff (a mentioned one-byte object taken as of unknown
extent); one drops the function exclusion (#550's fifth review).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `relro-foreign-mentioned` | Target/ImageCheck | dynamicProblems: an object our units mention may lie under PT_GNU_RELRO, as an unmentioned foreign one may | Target/ElfTests `relro_foreign_objects` | not measured |
| `relro-foreign-unmentioned` | Target/ImageCheck | dynamicProblems: the mention filter removed, so a foreign object our units do not mention is refused under PT_GNU_RELRO (and one of size 0 below the range) | Target/ElfTests `relro_foreign_objects` | tests/run.sh `lake` (not measured) |
| `relro-foreign-funcs` | Target/ImageCheck | dynamicProblems: functions our units mention are taken as objects, so a called function of size 0 refuses a range above it | Target/ElfTests `relro_foreign_objects` | not measured |
| `relro-foreign-last-byte` | Target/ImageCheck | dynamicProblems: an object of positive size our units mention is refused only when it starts before the range's last byte | Target/ElfTests `relro_foreign_objects` | not measured |
| `relro-unknown-last-byte` | Target/ImageCheck | dynamicProblems: an object of size 0 our units mention is refused only when it starts before the range's last byte | Target/ElfTests `relro_unknown_extent` | not measured |
| `relro-unknown-size-one` | Target/ImageCheck | dynamicProblems: a one-byte object our units mention is taken as of unknown extent, so one ending at the range's start is refused | Target/ElfTests `relro_foreign_objects` | not measured |

## Milestone 14: function specifications

The C-level function specifications (#239; `C/CallSpec.lean`, and the
environment-progress premise in `Sem/Progress.lean`): the invocation's
extent (`invDepth`, `InCall`), the depth and turns of a state
(`State.depth`, `State.IsWait`), the fields of `CallInTotal`,
`KeepsInv.ret`, the premises of `CImplementsFrom` (`CallerStack`,
`MInv`, `SymAddr` and each of its three clauses, `CallAdmits` and its
`DefCovered` premise, the precondition, the invariant after the call's
operations), and the turns and progress of `total`. `ContractOK` has
none: a response it refuses either has no entry step (the arguments'
shape fails, `CallInShape`, or the whole operation list has neither an
outcome, `EnvOps`, nor a violation, `EnvBadOps`) or reaches
`.envWrong` (`Step.envBad`), which has no further step; it cannot take
the placement fallback, which asks `ContractOK` itself
(`Step.envPlaceUB`), and `CImplementsFrom` admits only a call whose
operations have an outcome the contract permits (`ContractOK` itself).
Dropping it also admits a call that the contract permits on the view before its operations,
whose operations have no outcome, can reach `wrong` by `Step.envPlaceUB`
(`ep_step`); `CallInTotal.safe` excuses that step and the state has no
successor. So each obligation is satisfied or vacuous there and dropping the premise changes no
conclusion.
Each mutation is killed by a test of
`VerifiedCC/C/SemTestsCallSpec.lean` (or, for the six `cs-minv-`
mutations, `VerifiedCC/C/SemTestsMInv.lean`; for those this table names
in `VerifiedCC/Proof/CallSpec/EnvClosed.lean`, a proof there) that shows the bug: a rejection (a
wrong result, a `_Noreturn` return, a return that cannot share, a body
stuck at a pragma (`q_stuck_rejected`), a return breaking
an invariant, a trap, a process end, a diverging loop, an invariant the
operations establish, another callable function at the address), a
specification with a false precondition (`h_pre_false`), a positive
fixture (`fn_symAddr`, `h_admits_any`, `admits_uncovered`), or, for
`CallerStack`, the step inversion that needs it (`stepOut`). The
premises' use in `CImplementsFrom` is tested apart from the predicates:
`cs-cimpl-symaddr-drop` by `no_h_vacuous`, `cs-cimpl-keepsinv-drop` by
`h_cimpl_breaks_priv`, `cs-cimpl-callerstack-drop`
by `h_seven` (whose proof needs the stack's top frame to be no internal
one), `cs-cimpl-admits-drop` by `p_admits_used` (`void p(int n)`, whose
argument decodes in a well-formed memory, `MInv`, where a recorded
comparison puts the next block at 65, so `n`'s object, of alignment 4,
has no placement, so
the call in is undefined at entry, `Step.callInUB`, and only the failed
admission condition makes the statement hold). `cs-admits-decode-before`
decodes in the memory before the call's operations: `p_admits_alloc`
takes the same call with an environment allocation of one byte at 65,
after which `n`'s object is the next block, which has a placement (68
is one), so the call binds there but not before it. The target is
judged after the operations too, in `CallAdmits` and in `SymAddr`, as
the `callIn` steps judge it (#487): `cs-admits-target-before` by
`rk_not_admits` (a call whose own read shares `p`'s block, after which
`n` has no placement) and `cs-symaddr-before` by `after_reads_symAddr`
(the same read makes `SemTestsCallInVis`' static `f` the only target).
Each of the three asks about every outcome of the operations, not one:
a read of a fragment of a pointer to an unrevealed block reveals it at
either of two addresses with the same low byte. `cs-symaddr-some` is
killed by `fu_not_symAddr` (`p`'s block at 64 or 320),
`cs-admits-some` by `o5_not_admits` (an object at 68, where `n` must
be, or at 324) and `cs-cimpl-inv-some` by `o_inv_used`, an application
check: it applies `CImplementsFrom` through its every-outcome invariant
premise, which no longer elaborates once the premise is an existential
(the invariant holds after the reveal at 68, `o_read68`, and fails after
the one at 324, `o_inv_not_every`). `cs-symaddr-onedef-inside`
asks the one-definition clause only of the outcomes, so that operations
with none make it vacuous; `hh_not_symAddr_noOutcome` kills it.
`cs-admits-none` makes
`CallAdmits` reject every call whose arguments decode for a covered
target; where none does, `CallAdmits` holds either way
(`admits_no_target`). `cs-admits-uncovered` drops its `DefCovered`
premise: `admits_uncovered` takes a call in to `void cbc(enum c x)` (`enum c` packed, one byte, so uncovered), with
a decoding of its argument as the predicate quantifies over it (the
`callInUncovered` event itself decodes none), in a memory with no
placement (`uc_decodes_no_bind`: no binding exists, both because `enum
c` has no chunk and because the memory has no placement). Such a call is
the environment's violation as `EnvViolation`'s `callInUncovered` arm
judges it: with an outcome of the whole operation list, the definition
an uncovered target in that outcome; with a violation, an uncovered
target in the memory before the operations.
`KeepsInv.yield`, `Yields`, `Mem.EnvClosed` and `StartupEstablishes` are
mutated with the proofs that the semantics keeps the baseline invariant
(`VerifiedCC/Proof/CallSpec/EnvClosed.lean`, below) and a user-invariant
test of `KeepsInv.yield` (`y_breaks_priv`); the return of a nested
callback (`CallInTotal.ret`'s `invDepth` premise) with the callback
fixtures (below).
`cs-minv-bounded` mutates `MInv` itself, its
`bounded` clause, which no specification test needs on its own
(`cs-minv-died` and `cs-minv-consistent` its other two clauses, by
`died_not_minv` and `cons_not_minv`; `cs-minv-bounded-live` and
`cs-minv-cons-nocon` a dead block at `next` and the recorded comparisons,
by `dbnd_not_minv` and `con_not_minv`, `cs-minv-bounded-next` a block above
`next`, by `gap_not_minv`):
`bnd_not_minv` (VerifiedCC/C/SemTestsMInv.lean, which depends on no
proof that uses `MInv`: it imports the definitions and the shared
fixtures of `VerifiedCC.C.SemTests`) takes a memory with a live block at its `next` that meets
the other clauses. `pk_not_admits` does not kill `cs-admits-all-outcomes`
other than by breaking its proof: with no operations, its one outcome
makes the added premise hold, so the statement stays true; the read of
`fuc_not_admits` reveals `p` at 64 in only some outcomes. The 57
identifiers of the table were run together in one batch (`python3
scripts/mutation_check.py -j 4` followed by the 57 identifiers, with
`LAKE_ARTIFACT_CACHE=false`): 57/57 killed by the named test.
The placement exception of `safe` (`EnvPlaceStep`) is tested here at
entry (`h_total`, whose `safe` case takes it for a call in whose
operations cannot be placed, `Step.envPlaceUB`; `h_seven` uses
`h_total`: dropping it is killed by `h_total`; widening it to any
step by `hN_unsafe`); the nested case, a callback attempted with a
nonempty waiting stack, is tested with the callback fixtures (#519,
`ep_nested`, a `CallInTotal` judgment of that one attempt; its mutant
`cs-envplace-toplevel` restricts the exception to an empty stack). So is `KeepsInv.yield`'s `InCall t` guard
(a yield after the invocation has returned is not asked about), with
its own fixture and mutant in #519.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cs-invdepth-flat` | C/CallSpec | invDepth: a callIn opens no invocation, so a callback's retOut closes the call | C/SemTestsCallSpec `invDepth_cases` | not measured |
| `cs-incall-none` | C/CallSpec | InCall: no trace is inside the call, so safe, noStuck, halt, trap and total (through its InCall antecedent; InfExec.Progress itself is intact) say nothing, and KeepsInv.yield neither (ret, through invDepth, still checks a return) | C/SemTestsCallSpec `hN_unsafe` | not measured |
| `cs-safe-drop` | C/CallSpec | CallInTotal.safe: a call may reach undefined behaviour | C/SemTestsCallSpec `hN_unsafe` | not measured |
| `cs-safe-envplace-drop` | C/CallSpec | CallInTotal.safe: the environment's placement fallback is not excused, so a call whose entry takes the fallback (operations that cannot be placed, `Step.envPlaceUB`) is not safe, though h_total's safe case admits it (h_runs' call with no operations still is safe) | C/SemTestsCallSpec `h_total` | not measured |
| `cs-safe-envplace-wide` | C/CallSpec | EnvPlaceStep: any step, not only an environment response at a waiting state, so every undefined behaviour is excused | C/SemTestsCallSpec `hN_unsafe` | not measured |
| `cs-envplace-wait-drop` | C/CallSpec | EnvPlaceStep: the step need not be from a waiting configuration (nor its memory the configuration's), so a computing state's step with an environment label whose operations fail for want of a placement is excused | C/SemTestsCallSpec `envPlace_needs_wait` | not measured |
| `cs-envplace-label-drop` | C/CallSpec | EnvPlaceStep: the failing operations need not be the step's own label's, so a silent turn from a waiting memory in which some response's read would fail is excused | C/SemTestsCallSpec `envPlace_needs_label` | not measured |
| `cs-envplace-fail-drop` | C/CallSpec | EnvPlaceStep: the operations need not fail for want of a placement, so a response with no outcome for any reason (a read no shared object holds) is excused | C/SemTestsCallSpec `envPlace_needs_fail` | not measured |
| `cs-envplace-ops-drop` | C/CallSpec | EnvPlaceStep: the failing operations need not be the response's own | C/SemTestsCallSpec `envPlace_own_ops` | not measured |
| `cs-envplace-outcome-drop` | C/CallSpec | EnvPlaceStep: operations with an outcome are excused where another way of taking them fails | C/SemTestsCallSpec `envPlace_needs_no_outcome` | not measured |
| `cs-nostuck-drop` | C/CallSpec | CallInTotal.noStuck: a call may get stuck | C/SemTestsCallSpec `q_stuck_rejected` | not measured |
| `cs-ret-post` | C/CallSpec | CallInTotal.ret: a return need not meet post | C/SemTestsCallSpec `h_not_eight` | not measured |
| `cs-halt-drop` | C/CallSpec | CallInTotal.halt: a process end need not meet ends | C/SemTestsCallSpec `x_halt_rejected` | not measured |
| `cs-halt-exit-only` | C/CallSpec | CallInTotal.halt: only a process end by exit need meet ends, not an abort | C/SemTestsCallSpec `x_abort_rejected` | not measured |
| `cs-trap-empty-only` | C/CallSpec | CallInTotal.trap: only a trap with no earlier event of the invocation need meet trap | C/SemTestsCallSpec `x_trap_rejected` | not measured |
| `cs-trap-drop` | C/CallSpec | CallInTotal.trap: a trap need not meet trap | C/SemTestsCallSpec `t_trap_rejected` | not measured |
| `cs-total-drop` | C/CallSpec | CallInTotal.total: a call may diverge | C/SemTestsCallSpec `g_diverges` | not measured |
| `cs-progress-never` | Sem/Progress | InfExec.Progress: no execution has environment progress, so every divergence is excused | C/SemTestsCallSpec `g_diverges` | not measured |
| `cs-iswait-all` | C/CallSpec | State.IsWait: every state is the environment's turn, so a loop of the units at a fixed depth (gLoop) is the environment's | C/SemTestsCallSpec `g_diverges` | not measured |
| `cs-depth-zero` | C/CallSpec | State.depth: every state has depth 0, so a loop of the units calling out is the environment's | C/SemTestsCallSpec `depth_cases` | not measured |
| `cs-iswait-none` | C/CallSpec | State.IsWait: no state is the environment's turn, so an environment that idles for ever is excused nowhere | C/SemTestsCallSpec `depth_cases` | not measured |
| `cs-keepsinv-ret` | C/CallSpec | KeepsInv.ret: the call need not keep the invariant at its return | C/SemTestsCallSpec `h_breaks_priv` | not measured |
| `cs-keepsinv-ret-depth` | C/CallSpec | KeepsInv.ret: without the depth guard, every `retOut` that reaches a waiting state must keep the invariant, not only the invocation's own: a nested callback's return inside the call (the callback fixtures' return of 8) and a later invocation's return after it (`h_keeps_of`, the kill site, excludes it by the depth guard; `h_keeps_flag`'s second call of `h` is that scenario); an `extRet` stays outside | C/SemTestsCallSpec `h_keeps_of` | not measured |
| `cs-symaddr-none` | C/CallSpec | SymAddr: no address is a symbol's, so CImplements says nothing | C/SemTestsCallSpec `fn_symAddr` | not measured |
| `cs-symaddr-unique` | C/CallSpec | SymAddr: another function may be at the address, so a call of it counts as a call of the symbol | C/SemTestsCallSpec `hg_not_h_at_64` | not measured |
| `cs-symaddr-target` | C/CallSpec | SymAddr: the symbol need not be a call-in target at the address | C/SemTestsCallSpec `h_not_at_80` | not measured |
| `cs-symaddr-onedef` | C/CallSpec | SymAddr: one of several definitions of the symbol will do | C/SemTestsCallSpec `hh_not_symAddr` | not measured |
| `cs-cimpl-symaddr-drop` | C/CallSpec | CImplementsFrom: every call in is taken for a call of the symbol | C/SemTestsCallSpec `no_h_vacuous` | not measured |
| `cs-admits-none` | C/CallSpec | CallAdmits: no call whose arguments decode for a covered target is admitted, so CImplements says nothing of them | C/SemTestsCallSpec `h_admits_any` | not measured |
| `cs-admits-uncovered` | C/CallSpec | CallAdmits: the binding is checked for an uncovered definition too, whose call in is the environment's violation or has no step | C/SemTestsCallSpec `admits_uncovered` | not measured |
| `cs-callerstack-internal` | C/CallSpec | CallerStack: a waiting stack may have an internal frame on top | C/SemTestsCallSpec `stepOut` | not measured |
| `cs-cimpl-pre-drop` | C/CallSpec | CImplementsFrom: the precondition is not assumed | C/SemTestsCallSpec `h_pre_false` | not measured |
| `cs-cimpl-inv-before` | C/CallSpec | CImplementsFrom: the invariant is assumed of the memory before the call's operations, not after them | C/SemTestsCallSpec `h_flag_not_eight` | not measured |
| `cs-cimpl-keepsinv-drop` | C/CallSpec | CImplementsFrom: the call need not re-establish the invariant | C/SemTestsCallSpec `h_cimpl_breaks_priv` | not measured |
| `cs-cimpl-callerstack-drop` | C/CallSpec | CImplementsFrom: a waiting stack with an internal frame on top is not excluded | C/SemTestsCallSpec `h_seven` | not measured |
| `cs-admits-decode-before` | C/CallSpec | CallAdmits: the arguments are decoded, and the parameters bound, from the memory before the call's operations | C/SemTestsCallSpec `p_admits_alloc` | not measured |
| `cs-admits-target-before` | C/CallSpec | CallAdmits: the target is judged before the call's operations, so a call whose own read makes its callee callable is not constrained | C/SemTestsCallSpec `rk_not_admits` | not measured |
| `cs-symaddr-before` | C/CallSpec | SymAddr: the target and its uniqueness are judged before the call's operations, so a callback the call's own read makes callable is not a call of the symbol | C/SemTestsCallSpec `after_reads_symAddr` | not measured |
| `cs-symaddr-some` | C/CallSpec | SymAddr: one outcome of the call's operations in which the symbol is the only target suffices | C/SemTestsCallSpec `fu_not_symAddr` | not measured |
| `cs-symaddr-onedef-inside` | C/CallSpec | SymAddr: the one-definition clause is asked only of the operations' outcomes, so with none every symbol has every address | C/SemTestsCallSpec `hh_not_symAddr_noOutcome` | not measured |
| `cs-symaddr-unique-before` | C/CallSpec | SymAddr: only the target is judged after the call's operations, its uniqueness before them, so a function the call's own read shares at the address too does not count | C/SemTestsCallSpec `fh_not_symAddr` | not measured |
| `cs-symaddr-unit` | C/CallSpec | SymAddr: another unit's function with the same declaration and body counts as the symbol | C/SemTestsCallSpec `s2_not_symAddr` | not measured |
| `cs-symaddr-decl` | C/CallSpec | SymAddr: another function of the unit with the same body counts as the symbol | C/SemTestsCallSpec `h2_not_symAddr` | not measured |
| `cs-admits-some` | C/CallSpec | CallAdmits: one outcome of the call's operations whose decodings bind suffices | C/SemTestsCallSpec `o5_not_admits` | not measured |
| `cs-admits-all-outcomes` | C/CallSpec | CallAdmits: only a target callable in every outcome of the call's operations is constrained, so one the read reveals at the address in only some outcomes need not bind | C/SemTestsCallSpec `fuc_not_admits` | not measured |
| `cs-admits-any-target` | C/CallSpec | CallAdmits: where a covered target's arguments decode, some target at the address binding them suffices, though another target's binding fails (Step.callInUB) | C/SemTestsCallSpec `pk_not_admits` | not measured |
| `cs-admits-same-mem` | C/CallSpec | CallAdmits: only decodings that leave the memory unchanged are asked to bind, so a null object-pointer argument (which bumps the ambiguity counter) is not | C/SemTestsCallSpec `pv_not_admits` | not measured |
| `cs-admits-first-param` | C/CallSpec | CallAdmits: only the first parameter need bind | C/SemTestsCallSpec `q2_not_admits` | not measured |
| `cs-cimpl-inv-some` | C/CallSpec | CImplementsFrom: one outcome of the call's operations satisfying the invariant suffices | C/SemTestsCallSpec `o_inv_used` | not measured |
| `cs-cimpl-minv-drop` | C/CallSpec | CImplementsFrom: the entry memory need not be well formed (`MInv`), so a return may have no snapshot and be stuck | C/SemTestsCallSpec `h_seven` | not measured |
| `cs-minv-bounded` | C/MInv | MInv: blocks need not be below `next`, so a memory whose next allocation would overwrite a live block is well formed | C/SemTestsMInv `bnd_not_minv` | not measured |
| `cs-minv-died` | C/MInv | MInv: a live block may have a recorded death, so two live shared bytes may share an address | C/SemTestsMInv `died_not_minv` | not measured |
| `cs-minv-consistent` | C/MInv | MInv: no consistent placement is needed, so two live blocks may be recorded at one address | C/SemTestsMInv `cons_not_minv` | not measured |
| `cs-minv-bounded-live` | C/MInv | MInv: only live blocks need be below next, so a dead block at next, whose identifier the next allocation would reuse, is allowed | C/SemTestsMInv `dbnd_not_minv` | not measured |
| `cs-minv-bounded-next` | C/MInv | MInv: only the slot next need be empty, so a block above next, whose identifier a later allocation would reuse, is allowed | C/SemTestsMInv `gap_not_minv` | not measured |
| `cs-minv-cons-nocon` | C/MInv | MInv: the placement need not agree with the recorded comparisons | C/SemTestsMInv `con_not_minv` | not measured |
| `cs-cimpl-admits-drop` | C/CallSpec | CImplementsFrom: the admission condition is not assumed, so a call undefined at entry must be totally correct | C/SemTestsCallSpec `p_admits_used` | not measured |

The proofs that the semantics keeps `Mem.EnvClosed`
(`VerifiedCC/Proof/CallSpec/EnvClosed.lean`) add five mutants: three
name general proofs there, and `cs-keepsinv-yield` and `cs-startup-nook`
name the fixtures `y_breaks_priv` and `startup_needs_ok` (`int x; int *p
= &x + 2;`, whose startup establishes `False` only through the startup
checks) of `SemTestsCallSpec`, which does not import the proofs,
so a mutant that breaks a proof still reaches it. All the identifiers
of both tables were run together (`python3 scripts/mutation_check.py
-j 4` followed by the identifiers, with `LAKE_ARTIFACT_CACHE=false`),
each killed by the named test.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cs-yields-asm` | C/CallSpec | Yields: an asm event with asmMemory = false (an empty basic asm, an extended asm without a memory clobber) is classified as yielding | Proof/CallSpec/EnvClosed `yields_admissible` | not measured |
| `cs-keepsinv-yield` | C/CallSpec | KeepsInv.yield: the call need not keep the invariant where it yields | C/SemTestsCallSpec `y_breaks_priv` | not measured |
| `cs-envclosed-exposed` | C/CallSpec | Mem.EnvClosed: what the environment reaches is exposed, not shared | Proof/CallSpec/EnvClosed `envClosed_of_exposeClosure` | not measured |
| `cs-startup-noinit` | C/CallSpec | StartupEstablishes: every memory with defined initialisers, not only startup memories | Proof/CallSpec/EnvClosed `startupEstablishes_envClosed` | not measured |
| `cs-startup-nook` | C/CallSpec | StartupEstablishes: every startup memory, not only one passing the startup checks | C/SemTestsCallSpec `startup_needs_ok` | not measured |

### Callbacks, environment turns and observing specifications

The callback fixtures (#239, 2a″) add 21 mutants. Their tests are in
two modules. `VerifiedCC/C/SemTestsCallSpecCb.lean` imports only the shared
fixtures (`SemTestsCallSpecBase`), not `SemTestsCallSpec`: some of these
mutants break `h_total` or `g_diverges` there first, which
`mutation_check.py` would count as `ELSEWHERE`, and the layout lets
every named test be reached. Its tests are:

* a call with a callback (`int p() { asm ("nop"); return 7; }`, whose
  block's contract admits a callback of `q`, which returns 8; of the block's labelled
  responses the environment allows only those and an `exit` before the
  callback), called after an earlier call and with an output operation:
  `pq_nested` proves its `CallInTotal` for a specification whose `post`
  holds only of `p`'s own return of 7, whose `ends` and `trap` hold only
  of the block's `exit` and traps with that entry (trace before the
  call, operations, memory) and the invocation's trace; the block may
  idle for ever (`Step.asmIdle`), which the progress premise of `total`
  excuses;
* an invariant (`dBlk`'s byte is 0) that `p`'s invocation keeps
  (`pq_keeps`), while in a later top-level call of `p` the environment
  writes the byte with the call's entry and `p` then yields
  (`pq_later_breaks`): a yield of a later invocation does not count;
* undefined behaviour at entry (an unplaceable parameter) and inside the
  callback (a `_Noreturn` `q`);
* the environment's placement failure during an external call
  (`ep_nested`): `p` is called back while a call of `g` is pending, with
  a read of a shared byte holding a fragment of a pointer to an object
  that can get no address (the placed blocks fill every eligible address,
  `[1, 2 ^ 47)`);
  the call in is `Step.envPlaceUB` from a waiting state whose stack is
  not the top level's, which `safe` excuses (`EnvPlaceStep`);
* executions with environment turns, against `Progress`: a loop of fresh
  blocks at one depth (`w_loops_rejected`, through `CallInTotal.total`),
  one block idling for ever, one calling back for ever, a callback
  looping in the units, and one waiting for ever in a deeper block
  (`p_cb_excused`, a test no mutant names).

`VerifiedCC/C/SemTestsCallSpecObs.lean` imports `SemTestsCallSpec`,
which none of its mutants breaks. It checks the entry's trace,
operations and memory, the memory after the return and the trace that
`post` receives. The 21 identifiers were run together
(`python3 scripts/mutation_check.py -j 4` followed by the 21
identifiers, with `LAKE_ARTIFACT_CACHE=false`): 21/21 killed by the
named test.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cs-ret-nested` | C/CallSpec | CallInTotal.ret: a nested callback's return, or one after the invocation ended, is taken for the invocation's | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-safe-entry` | C/CallSpec | CallInTotal.safe: a step to undefined behaviour with an empty invocation trace (the entry callIn and silent steps after it) is not checked | C/SemTestsCallSpecCb `k_entry_unsafe` | not measured |
| `cs-safe-nested` | C/CallSpec | CallInTotal.safe: a step to undefined behaviour inside a nested callback is not checked | C/SemTestsCallSpecCb `pqN_unsafe` | not measured |
| `cs-ret-mem-entry` | C/CallSpec | CallInTotal.ret: post receives the entry memory, not the memory after the return | C/SemTestsCallSpecObs `flag_observed` | not measured |
| `cs-ret-trace-drop` | C/CallSpec | CallInTotal.ret: post's trace drops the matching retOut | C/SemTestsCallSpecObs `flag_observed` | not measured |
| `cs-ret-entry-log` | C/CallSpec | CallInTotal.ret: post's entry has an empty trace before the call | C/SemTestsCallSpecObs `flag_observed` | not measured |
| `cs-ret-entry-ops` | C/CallSpec | CallInTotal.ret: post's entry drops the callIn's operations | C/SemTestsCallSpecObs `flag_observed` | not measured |
| `cs-ret-entry-mem` | C/CallSpec | CallInTotal.ret: post's entry memory is the memory after the return | C/SemTestsCallSpecObs `flag_observed` | not measured |
| `cs-halt-trace-drop` | C/CallSpec | CallInTotal.halt: ends receives no trace | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-halt-entry-log` | C/CallSpec | CallInTotal.halt: ends receives an empty trace before the call | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-halt-entry-ops` | C/CallSpec | CallInTotal.halt: ends receives no operations of the call in | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-trap-trace-drop` | C/CallSpec | CallInTotal.trap: trap receives no trace | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-trap-entry-log` | C/CallSpec | CallInTotal.trap: trap receives an empty trace before the call | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-trap-entry-ops` | C/CallSpec | CallInTotal.trap: trap receives no operations of the call in | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-envplace-toplevel` | C/CallSpec | EnvPlaceStep: only a placement failure from the top-level waiting state is excused, not one during an external call | C/SemTestsCallSpecCb `ep_nested` | not measured |
| `cs-keepsinv-yield-incall` | C/CallSpec | KeepsInv.yield: yields after the invocation has closed are asked about too | C/SemTestsCallSpecCb `pq_keeps` | not measured |
| `cs-total-turn-none` | C/CallSpec | CallInTotal.total: the progress premise counts no state as the environment's turn | C/SemTestsCallSpecCb `pq_nested` | not measured |
| `cs-progress-nodrop` | Sem/Progress | InfExec.Progress: infinitely many turns at a depth fail it even when the depth drops below between them | C/SemTestsCallSpecCb `w_loops_rejected` | not measured |
| `cs-progress-strict` | Sem/Progress | InfExec.Progress: only turns below the depth count, which the depth bound rules out, so the premise holds of every execution | C/SemTestsCallSpecCb `idle_excused` | not measured |
| `cs-progress-consecutive` | Sem/Progress | InfExec.Progress: only a suffix consisting entirely of turns at one fixed depth fails it, so endless returning callbacks have progress | C/SemTestsCallSpecCb `cb_forever_excused` | not measured |
| `cs-progress-turn` | Sem/Progress | InfExec.Progress: every state at the depth counts, not only turns, so a callback looping in the units is excused | C/SemTestsCallSpecCb `g_cb_progress` | not measured |

## Milestone 14: per-return snapshot masks (#699, #789)

The contracts and the function specifications see the history projected
(`Mem.histView`: each past `retOut`'s snapshot restricted to the mask its
return recorded, `Mem.retMasks`) and erased (`Event.eraseLog`);
docs/C-SEMANTICS.md, *The projected history*.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p699-retout-record` | C/Step | Step.retOut: the return records no mask | C/SemTestsSnap `return_addr_step` | not measured |
| `p699-retout-hist-raw` | C/Step | Step.retOut: the pending call's history receives the full snapshot | C/SemTestsSnap `callback_return_after_free` | not measured |
| `p699-toplevel-raw-history` | C/Step | ContractOK: the top-level caller's contract sees the raw history | C/SemTestsSnap `private_past_byte_unseen` | not measured |
| `p699-asm-pre-raw-history` | C/Step | Step.asmS0UB: a block's precondition sees the raw history | C/SemTestsAsm `asm_pre_past_private_unseen` | not measured |
| `p699-initmem-masks` | C/Program | InitMem: a startup memory may already hold masks | C/SemTestsSnap `initMem_no_mask` | not measured |
| `p699-mainret-keeps-mask` | C/Closed | CStep.mainRet: the implicit exit keeps the mask of the retOut it replaces | C/SemTestsR1 `main_return_calls_exit` | not measured |
| `p789-invview-witness` | C/CallSpec | invView: a specification sees the invocation's trace with its layout witnesses | C/SemTestsCallSpecCb `invView_erased` | not measured |

## Milestone 14: the views at the last handoffs (#699, the second view)

`Contract.allowed` and `EnvSpec.topLevel` receive the view at the last
handoff (`Mem.lastView`, the head of `Mem.handoffViews`) as well as the
current one; docs/C-SEMANTICS.md, *The view at the last handoff*. The
hunks of 27 earlier mutations were re-anchored on the new signatures;
their changes are as before.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `h699-external-push` | C/Step | CallStep.external: the call out pushes no view | C/SemTestsEnvMem `pre_sees_shared_buffer` | not measured |
| `h699-extret-pop` | C/Step | Step.extRet: the return pops no view | C/SemTestsHandoff `extRet_pops` | not measured |
| `h699-asmenter-push` | C/Step | Step.asmEnter: the block's start pushes no view | C/SemTestsHandoff `asmEnter_pushes` | not measured |
| `h699-asms0-push` | C/Step | Step.asmS0: the start of a block without operands pushes no view | C/SemTestsHandoff `asmS0_pushes` | not measured |
| `h699-asmret-pop` | C/Step | Step.asmRet: the block's end pops no view | C/SemTestsHandoff `asmRet_pops` | not measured |
| `h699-recordret-view` | C/Step | Step.retOut: the return records its mask but keeps the context's old view | C/SemTestsHandoff `retOut_records` | not measured |
| `h699-initmem-views` | C/Program | InitMem: a startup memory may hold any views | C/SemTestsHandoff `initMem_last` | not measured |
| `h699-contractok-last` | C/Step | ContractOK: a pending call's contract gets the current view as the view at the call | C/SemTestsHandoff `delta_allowed` | not measured |
| `h699-extret-last` | C/Step | Step.extRet: the return's contract gets the current view as the view at the call | C/SemTestsHandoff `delta_returns` | not measured |
| `h699-toplevel-last` | C/Step | ContractOK: the top-level contract gets the current view as the view at the last return | C/SemTestsHandoff `top_changed_refused` | not measured |
| `h699-mainret-views` | C/Closed | CStep.mainRet: the call of exit continues with main's views, pushing none | C/SemTestsR1 `main_return_calls_exit` | not measured |
| `h699-envview-views` | C/Env | Mem.envView: an asm block's precondition sees the views at the last handoffs | C/SemTestsHandoff `asm_pre_no_views` | not measured |
| `h699-envview-masks` | C/Env | Mem.envView: an asm block's precondition sees the per-return masks | C/SemTestsHandoff `asm_pre_no_masks` | not measured |
| `h699-callentry-last` | C/CallSpec | CallInTotal.ret: post's entry gets the view after the return as the view at the last handoff | C/SemTestsCallSpecObs `flag_observed` | not measured |

## The switch to machine events (decision 50, PR C2c)

`Target/X64/Open.lean` labels its steps with machine events
(`Abi.X64Event`): a call out, a call in and the returns carry the
machine data, an instruction of ours its data accesses (`memLabel`,
`.mem`), and which C events they are is `Abi.EvMatch`'s (PR B, C1, C2a).
The interface lists the foreign functions by name (`Iface.extNames`),
with no signatures and no entries, and `declsFit` (c) asks of each used
foreign function a label in a foreign `.text` piece, a function symbol
and an address, and (e) an address for every label our placed pieces
mention (instruction operands, branch targets and data words).

Retired, with the signature-driven events (`abiOf`, `argVals`, `sseOf`,
`retVal`, `xmmArgs`, `AbiSig.fitsRegs`, `abiSlot`, `entriesOf`,
`mainEntry`, `Boundary.arity` and `entryArity`), whose ABI reading is now
`Abi.ArgsAt` and `Abi.RetAt`'s (the `m50-*` mutants, Target/AbiTests):
`open-arg-width`, `open-extcall-width`, `open-ret-width`,
`open-local-label`, `open-boot-int`, `open-ext-proto`, `extof-arity`,
`entries-external-local`, `so-entry-iface`, and every `fabi-*` mutant on
`Target/X64/Open.lean` (`fabi-sse-from-gpr`, `fabi-shared-count`,
`fabi-sse-class`, `fabi-sse-high`, `fabi-xmm-order`, `fabi-ret-rax`,
`fabi-fits-total`, `fabi-fits-sse`, `fabi-fits-width`,
`fabi-extcall-fits`, `fabi-callin-fits`, `fabi-slot-float`,
`fabi-slot-width`, `fabi-slot-ldouble`, `fabi-xmm-alias`,
`fabi-extcall-total`, `fabi-callin-total`, `fabi-extof-variadic`,
`fabi-entries-variadic`, `fabi-entries-fit`, `fabi-entries-declared`,
`fabi-callin-ret-int`, `fabi-sse-ok-width`, `fabi-arity-total`,
`fabi-entryarity-total`, `fabi-entries-total`). `fabi-agree-xmm-order` and
`fabi-retval-xmm1` went with the signature-driven events in C2c (their
tests were in `Target/ClassifyAgree.lean`, deleted with
`Target/OpenIface.lean` by ABI-MATCH section 11); their rows above are
removed. Retired with the open step rules that consulted the volatile
table (`Image.vol`, `Ordinary`, `FaultOk`, `Step.vol`, `VolMatch`,
`loadLE`; the table itself, `Object.vols`, `Component.vols` and
`Linked.vols`, stays until PR E moves it out of the trusted link text), now that every access is
in its step's event and `Abi.AccsMatch` decides which are volatile
events and which are forbidden (the `m50-accs-*`, `c2a-xchg-*`,
`c2a-forbidden-*` and `c2a-lift-*` mutants): `m4vb-ordinary-table`,
`m4vb-faultok-tagged`, `m4vb-vol-entry`, `m4vb-vol-match`,
`m4vb-volmatch-kind`, `m4vb-volmatch-width`, `m4vb-vol-single`,
`m4vb-vol-value`, `m4vb-loadle-order` and `m4vb-image-vol`;
`m4vb-touches-edge` and `m4vb-touches-empty` with `Open.Touches`
(`m50-touches-hi`, `m50-touches-lo` and `m50-touches-range` mutate
`Abi.Touches`); `snap-open-label` with the return's snapshot in the
event (`Abi.AbiMatch`'s `retOut` case asks `mem = byte d.dmem`).

Retargeted to the C2c text, with the intent kept: `open-retout-anywhere`, `open-retout-df`, `open-retout-saved`, `open-intercept-ra`, `open-idle-any`, `open-boot-name`, `open-boot-addr`, `open-mainret`, `open-exit-returns`, `open-ext-defined`, `extof-unused`, `open-envstep-any`, `open-envstep-pops`, `open-callin-addr`, `open-ra-ext`, `open-ra-envcode`, `decls-extern`, `decls-ext`, `ifaceof-objaligns`, `r6-exit-frame-rsp`, `r6-extcall-no-slot`, `r7-cc-iface-ext`, `m4-trap-open-step`, `m4vb-ordinary-touch`, `m4vb-fault-touch`, `img-arity-zero`, `img-arity-ignored` and `so-entry-def`.
`fabi-slot-ldbl64` (on `C/Float.lean`, unchanged) is now killed by
`abiFmt_ldouble_ldbl64`, as `abiSlot` is gone. The four
new mutants of `declsFit` (c) and (e) (`c2c-decls-func`,
`c2c-decls-label`, `c2c-decls-none`, `c2c-decls-mention`), the 28
retargeted ones and `fabi-slot-ldbl64` were run once in one batch
(`scripts/mutation_check.py -j 4`, without the artifact cache), each
killed by the named test. `c2c-xchg-never`, `c2c-xchg-always` and
`c2c-hwfault-silent` (Codex's first review of PR #558) were run in a
second batch, and `c2c-ourrefs-symmods` and `c2c-noreturn-any-exit` (the
same review's two fixes to the open model) in a third, the same way,
each killed by the named test.

| id | file | mutation | killing test | trusted/untrusted |
|---|---|---|---|---|
| `c2c-decls-func` | Target/X64/Open | declsFit (c): a used foreign function's label may be an object symbol's | Target/ImageTests `declsFit_funs_checked` | not measured |
| `c2c-decls-label` | Target/X64/Open | declsFit (c): a used foreign function's address may lie in a foreign piece that does not define its label | Target/ImageTests `declsFit_funs_checked` | not measured |
| `c2c-decls-mention` | Target/X64/Open | declsFit (e): a label our placed pieces mention (an instruction operand, a branch target or a data word) need have no address | Target/ImageTests `declsFit_funs_checked` | not measured |
| `c2c-decls-none` | Target/X64/Open | declsFit (c): a used foreign function with no address fits | Target/ImageTests `declsFit_funs_checked` | not measured |
| `c2c-xchg-never` | Target/X64/Open | xchgAt: no instruction is a memory xchg, so an xchg's read and write never match one volatile write | Target/OpenVolTests `xchg_tags` | not measured |
| `c2c-xchg-always` | Target/X64/Open | xchgAt: every instruction is tagged as a memory xchg | Target/OpenVolTests `xchg_tags` | not measured |
| `c2c-hwfault-silent` | Target/X64/Open | Step.hwFault: a hardware fault's step is silent, dropping the accesses granted before it | Target/OpenVolTests `hwFault_keeps_read` | not measured |
| `c2c-ourrefs-symmods` | Target/X64/Open | ourRefsOf: only modified references (symMods) count, so a plain reference of our code to a foreign label is no relocation target | Target/OpenTests `ourRefs_plain_label` | not measured |
| `c2c-noreturn-any-exit` | Target/X64/Open | NoReturn: a call out at the address of any label exit never returns, even when the units do not use exit | Target/OpenTests `exitAlias_returns` | not measured |
| `open-retout-anywhere` | Target/X64/Open | Step.retOut: the unit returns to the environment at any address, not at the return address of the call in | Target/OpenTests `retOut_only_at_ra` | not measured |
| `open-retout-df` | Target/X64/Open | Step.retOut (target): the direction flag need not be clear (the premise s.data.df = false becomes True, same arity) | Target/OpenTests `retOut_needs_df_clear` | not measured |
| `open-retout-saved` | Target/X64/Open | Step.retOut (target): the saved registers need not be restored (the premise sv.Holds s.data.regs becomes True, same arity) | Target/OpenTests `retOut_needs_saved` | not measured |
| `open-intercept-ra` | Target/X64/Open | InnerRet: the return address of the innermost call in is not intercepted, so the unit may execute there | Target/OpenTests `ra_intercepted` | not measured |
| `open-idle-any` | Target/X64/Open | Step.envIdle: the environment steps silently also when no external call is pending | Target/OpenTests `idle_needs_pending` | not measured |
| `open-boot-name` | Target/X64/Open | CStep.boot: the startup call's event is at address 0, not at main's address | Target/OpenTests `boot_calls_main` | not measured |
| `open-boot-addr` | Target/X64/Open | CStep.boot: the startup code may call in anywhere, not at the label main | Target/OpenTests `boot_calls_main` | not measured |
| `open-mainret` | Target/X64/Open | CStep.mainRet: the exit status is taken from rdi, not from main's result in eax | Target/OpenTests `mainRet_exits` | not measured |
| `open-exit-returns` | Target/X64/Open | CStep.step: a call of exit may return | Target/OpenTests `exit_never_returns` | not measured |
| `open-ext-defined` | Target/X64/Open | extNamesOf: a function another unit defines is foreign | Target/OpenTests `iface_two_units` | not measured |
| `extof-unused` | Target/X64/Open | extNamesOf: an unused declaration is a foreign function of the interface | Target/OpenTests `iface_two_units` | not measured |
| `open-envbound-top` | Target/X64/Open | envBound: a pending call's argument window is not cut at the top of the stack | Target/OpenTests `envBound_le_top` | not measured |
| `open-envstep-any` | Target/X64/Open | Step.envStep: the environment makes operations and keeps control also with no external call pending | Target/OpenTests `envStep_needs_pending` | not measured |
| `open-envstep-pops` | Target/X64/Open | Step.envStep: the environment's operations end the pending call | Target/OpenTests `envStep_stays_pending` | not measured |
| `open-callin-addr` | Target/X64/Open | Step.callIn: the event carries address 0, not the address of our code called | Target/OpenTests `callIn_ours` | not measured |
| `open-ra-ext` | Target/X64/Open | ForeignRet: the environment's return address may be a foreign function's address, so a call to that function there is taken for the return (InnerRet disables callOut) or is stuck | Target/OpenTests `callIn_ra_not_ext` | not measured |
| `open-ra-envcode` | Target/X64/Open | ForeignRet: the environment's return addresses lie only in the image's foreign code, not in a shared library outside the image (the real return of main in a dynamic link is no behaviour) | Target/OpenTests `fixture_libc_ret` | not measured |
| `decls-extern` | Target/X64/Open | declsFit: a used foreign function may lie in foreign data | Target/OpenTests `decls_extern_not_text` | not measured |
| `decls-ext` | Target/X64/Open | declsFit: only the externals, not the interface's foreign functions, must lie in foreign code | Target/OpenTests `decls_ext_not_text` | not measured |
| `ifaceof-objaligns` | Target/X64/Open | Open.ifaceOf: no incomplete declaration's alignment is listed (objAligns := []) | Target/OpenTests `iface_incomplete_align` | not measured |
| `r6-exit-frame-rsp` | Target/X64/Open | exitCtl: the synthetic exit frame records the post-main rsp (the geometric window where a call in's return slot may lie grows by 8 bytes into the caller's stack, and the writable upper endpoint of the free stack and argument window, `envBound`, advances by up to 8 bytes) | Target/OpenTests `exit_bound` | not measured |
| `r6-extcall-no-slot` | Target/X64/Open | Open.Step.callOut: 8 bytes more than the return slot are required above rsp (rsp + 16 ≤ top), so a valid call out with rsp = top - 8, its slot mapped, is refused | Compile/OpenLoadedTests `tc_call_out` | not measured |
| `r7-cc-iface-ext` | Target/X64/Open | Open.ifaceOf: the units' interface lists no foreign function | Target/OpenTests `iface_two_units` | not measured |
| `m4-trap-open-step` | Target/X64/Open | Open.Step.trap: the invalid-opcode exception is the permitted fault | Target/OpenTests `ud2_traps` | not measured |
| `m4vb-ordinary-touch` | Target/X64/Open | Step.exec: an instruction's data accesses are not in its event (a volatile access is silent) | Target/OpenVolTests `exec_lists_accesses` | not measured |
| `m4vb-fault-touch` | Target/X64/Open | Step.guard: the accesses before a stack fault are not in its event | Target/OpenVolTests `fault_lists_accesses` | not measured |
| `img-arity-zero` | Target/ImageCheck | arityProblems: a declaration of no arguments is refused even when the prototype has none (the proof arityProblems_nil rejects the weakening direction) | Target/ImageTests `arity_checked` | not measured |
| `img-arity-ignored` | Target/ImageCheck | checkFile: the declared arities are not compared with the prototypes (retargeted in #558's second review: the comparison moved from `ifaceProblems` to `checkFile`, which runs it with or without the interface) | Target/ImageTests `checkFile_arity` | not measured |
| `so-entry-def` | Target/ImageCheck | sharedExportProblems: a dynamic symbol in our pieces need not be one of our definitions (a dynamic alias passes) | Target/ImageTests `shared_exports` | not measured |
| `fabi-slot-ldbl64` | C/Float | abiFmt: a binary64 long double has an ABI format (an SSE slot) | Target/OpenFloatTests `abiFmt_ldouble_ldbl64` | not measured |

## Calls of variadic functions (issue #687)

Registered, not run (the merge policy runs mutations weekly on the
hosted runner, never on the merge path). `typed1-decl-proto`'s hunk
follows the declaration conjunct, which lost its `!f.type.variadic`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `va-call-bound` | Frontend/Slice | checkVaArgs: a variadic call may pass 23 arguments | tests/lean/IntakeTests `variadic_call_checked` | not measured |
| `va-call-trailing` | Frontend/Slice | checkVaArgs: the trailing arguments' types are not checked | tests/lean/IntakeTests `variadic_call_checked` | not measured |
| `va-def-covered-declared` | Frontend/Slice | Slice.checkCovered: a definition's coverage is asked of its declared type, so a variadic one is refused | tests/lean/IntakeTests `variadic_definition_accepted` | not measured |
| `va-calltype-drop` | Frontend/Slice | callType: the first trailing argument is dropped | tests/lean/IntakeTests `variadic_callType` | not measured |
| `va-callarity-bound` | Frontend/Typed | callArity: a variadic call may pass 23 arguments | IR/Lc/LowerTests `typed_callArity` | not measured |

## Function pointers in the intake (fn-ptr F3a, F3b-i, F3b-ii)

Registered, run once locally before the merge (the merge policy runs
mutations weekly on the hosted runner, never on the merge path).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fnptr-twin-tag` | Frontend/Slice | compTwin: two entries of one tag are twins only with the same member data | tests/lean/IntakeTests `fnptr_twin_comp` | not measured |
| `fnptr-twin-untagged` | Frontend/Slice | compTwin: two untagged entries are never twins, complete or not | tests/lean/IntakeTests `fnptr_twin_comp` | not measured |
| `fnptr-twin-site` | Frontend/Slice | CType.fnTwin?: an entry a function type names counts only outside a function type | tests/lean/IntakeTests `fnptr_twin_site` | not measured |
| `fnptr-twin-size` | Frontend/Slice | compTwin: two complete untagged entries are twins only of one size | tests/lean/IntakeTests `fnptr_twin_comp` | not measured |
| `fnptr-twin-union` | Frontend/Slice | compTwin: two complete untagged unions are twins only with their members in one order | tests/lean/IntakeTests `fnptr_twin_comp` | not measured |
| `fnptr-twin-callee` | Frontend/Slice | ExprNode.twin?: an indirect call's callee is not walked | tests/lean/IntakeTests `fnptr_twin_expr` | not measured |
| `fnptr-twin-stmt` | Frontend/Slice | twinStmt: an expression statement is not walked | tests/lean/IntakeTests `fnptr_twin_expr` | not measured |
| `fnptr-twin-stmt-expr` | Frontend/Slice | twinStmt: a GNU statement expression at statement position is not walked (#1383; killed once on the PR, `-j 4`, without the artifact cache) | tests/lean/DriverTests `link_twins` | not measured |
| `fnptr-twin-vla-size` | Frontend/Slice | twinStmt: a VLA bound's and allocation's size are not walked (#1383; killed once on the PR) | tests/lean/IntakeTests `fnptr_twin_vla` | not measured |
| `fnptr-twin-vla-exit` | Frontend/Slice | twinStmt: the jump a `vlaExit` wraps is not walked (#1383; killed once on the PR) | tests/lean/IntakeTests `fnptr_twin_vla` | not measured |
| `fnptr-param-plain` | Frontend/Slice | QualType.sliceParams?: a function type of the slice may have a qualified parameter | tests/lean/IntakeTests `fnptr_slice_types` | not measured |
| `c2c-fnptr-paramv-plain` | Frontend/Slice | `Slice.QualType.sliceParamsV?`: a function type at the volatile-aware view may have a qualified parameter | tests/lean/VolFlipTests `vol_fnptr_param_plain` | not measured |
| `fnptr-ptr-conv` | Frontend/Slice | ptrToPtrConv: a conversion between two function pointers is refused | tests/lean/IntakeTests `fnptr_conv` | not measured |
| `fnptr-ptr-conv-mixed` | Frontend/Slice | ptrToPtrConv: a conversion between a function pointer and void * is admitted | tests/lean/IntakeTests `fnptr_conv` | not measured |
| `fnptr-addr-type` | Frontend/Slice | checkNode: &f may be at a pointer to another function type | tests/lean/IntakeTests `fnptr_addr_type` | not measured |
| `fnptr-callee-bound` | Frontend/Slice | checkCallee: a call through a function pointer may have any number of parameters | tests/lean/IntakeTests `fnptr_callee_checked` | not measured |
| `typed-fnptr-callee` | Frontend/Typed | calleeCompat: a call through a function pointer may be through another function type | IR/Lc/LowerTests `typed_fnptr_callee` | not measured |
| `typed-fnptr-callee-bound` | Frontend/Typed | calleeCompat: a call through a function pointer may have any number of parameters | IR/Lc/LowerTests `typed_fnptr_callee_bound` | not measured |
| `typed-isptr-fn` | Frontend/Typed | isPtr: a function pointer is an object pointer (arithmetic and relational comparison on it) | IR/Lc/LowerTests `typed_fnptr_callee` | not measured |
| `typed-ptrptr-fn` | Frontend/Typed | node': a function pointer converts to any type (the destination unchecked, void * included) | IR/Lc/LowerTests `typed_fnptr_conv_addr` | not measured |
| `typed-addrof-fn` | Frontend/Typed | node': &f may be at a pointer to another function type | IR/Lc/LowerTests `typed_fnptr_conv_addr` | not measured |
| `fnptr-callee-sse` | Frontend/Slice | checkCallee: a call through a function pointer may pass more than 8 SSE arguments, within its 22-parameter total (fn-ptr F3c) | tests/lean/IntakeTests `fnptr_callee_sse` | not measured |
| `fnptr-float-part` | Frontend/Slice | sigPart?: a function type of the slice has no floating parameter or result (fn-ptr F3c undone) | tests/lean/IntakeTests `fnptr_float_parts` | not measured |
| `typed-fnptr-callee-sse` | Frontend/Typed | calleeCompat: a call through a function pointer may pass more than 8 SSE arguments, within its 22-parameter total (fn-ptr F3c) | IR/Lc/LowerTests `typed_fnptr_callee_sse` | not measured |
| `fnptr-va-part` | Frontend/Slice | CType.slice?: a pointer to a variadic function has the type of the non-variadic one with its named parameters (fn-ptr F3d) | tests/lean/IntakeTests `fnptr_va_types` | not measured |
| `fnptr-va-end` | Frontend/Slice | TyList.vaEnd: a variadic parameter list ends in nil, as a non-variadic one (fn-ptr F3d) | tests/lean/IntakeTests `fnptr_va_types` | not measured |
| `fnptr-callee-va` | Frontend/Slice | checkCallee: a call through a pointer to a variadic function has its trailing arguments unchecked (fn-ptr F3d) | tests/lean/IntakeTests `fnptr_callee_va` | not measured |

## Parameters and arguments per register class (floats S2b2b, #692, F16)

`Bounds.tooMany`, `Slice.checkVaArgs` and `Typed.callArity` count a
signature's parameters and a variadic call's arguments per register
class (`Slice.sseTy`: `float` and `double` are SSE): 22 INTEGER (six in
registers, the rest on the stack) and
eight SSE parameters, 22 INTEGER and eight SSE arguments. `va-call-bound`'s
and `va-callarity-bound`'s hunks follow the INTEGER count. Run of
2026-12-19 (`scripts/mutation_check.py -j 4` on these eight, without
the artifact cache): see the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `f16-sse-ty` | Frontend/Slice | sseTy: no type is of class SSE | tests/lean/IntakeTests `bounds_params_per_class` | not measured |
| `f16-bounds-total` | Frontend/Bounds | tooMany: every parameter counts as INTEGER | tests/lean/IntakeTests `bounds_params_per_class` | not measured |
| `f16-bounds-int` | Frontend/Bounds | tooMany: a 23rd INTEGER parameter passes | tests/lean/IntakeTests `bounds_params_per_class` | not measured |
| `f16-bounds-sse` | Frontend/Bounds | tooMany: a ninth SSE parameter passes | tests/lean/IntakeTests `bounds_params_per_class` | not measured |
| `f16-va-total` | Frontend/Slice | checkVaArgs: every argument counts as INTEGER | tests/lean/IntakeTests `variadic_per_class` | not measured |
| `f16-va-sse` | Frontend/Slice | checkVaArgs: a ninth SSE argument passes | tests/lean/IntakeTests `variadic_per_class` | not measured |
| `f16-callarity-total` | Frontend/Typed | callArity: every argument counts as INTEGER | IR/Lc/LowerTests `typed_callArity_per_class` | not measured |
| `f16-callarity-sse` | Frontend/Typed | callArity: a ninth SSE argument passes | IR/Lc/LowerTests `typed_callArity_per_class` | not measured |

## Literal addresses in static initialisers (strings PR 3)

Registered, not run (the merge policy runs mutations weekly on the
hosted runner, never on the merge path). `names1-init`'s hunk follows
`Names.names`, whose initialiser symbols are now filtered by
`Names.isLit`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `names-lit-any` | Frontend/Names | isLit: every initialiser symbol is taken as a literal's, so none is checked | tests/lean/IntakeTests `names_init_lit` | the `#guard` on `int y __asm__(".str.0"); int *p = &y;`; not measured |
| `names-lit-none` | Frontend/Names | names: the unit's literals' symbols in initialisers are checked, so `.str.N` is refused | tests/lean/IntakeTests `names_init_lit` | the `#guard`s calling `Names.check` on `const char *s = "hi";` and on a table and an offset, tests/intake/accept/string-static-init.c; not measured |

## The classification of a frozen unit's files (issue #731)

`VerifiedCC.Frontend.SystemFiles` (`Frontend/SystemFiles.lean`) is the
trusted definition of the files a frozen unit's intake may prune
(docs/TRUST.md, *The classification of a frozen unit's files*). Its
named tests are kernel reductions (`decide +kernel`) on records written
by hand (tests/lean/SystemFilesTests.lean, which imports no
command-defining module, as a named test's module must not).
tests/lean/FrozenKernelTests.lean reduces the classification and the
intake on an `include_c` literal; it imports `include_c`'s module, so it
names no mutation's test, and `intake` (`Slice.intake` with `isSystem`)
has no mutation here. tests/lean/FrozenTests.lean checks the rules by
evaluation (`#guard`) on more records, through the driver's sorted
`FrozenIntake.systemFiles`. The two are complementary. The
first-observation precedence and the lookup-spelling identity fallback
(a path with no identity observation is its own identity) are checked
only in SystemFilesTests, as supplementary kernel checks that no
registered mutation names.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `sf-close-none` | Frontend/SystemFiles | systemFiles: the fixed points stop at their seeds | tests/lean/SystemFilesTests `beside_chain_system` | FrozenKernelTests `kernel_system_files`, FrozenTests' `#guard`s on beside hits; not measured |
| `sf-reached-seed` | Frontend/SystemFiles | systemFiles: the reachability pass is seeded from entries already excluded (user entries), so it has no seed | tests/lean/SystemFilesTests `beside_chain_system` | FrozenKernelTests `kernel_system_files`; not measured |
| `sf-veto-identity` | Frontend/SystemFiles | systemFiles: no veto by a user file's identity | tests/lean/SystemFilesTests `main_identity_veto` | not measured |
| `sf-veto-bytes` | Frontend/SystemFiles | systemFiles: no veto by the primary file's bytes | tests/lean/SystemFilesTests `main_bytes_veto` | not measured |
| `sf-beside-any` | Frontend/SystemFiles | roleOf: every search with a recorded includer directory is a beside hit, also a quoted search that fell back to the search list | tests/lean/SystemFilesTests `quoted_fallback_system` | not measured |
| `sf-user-role` | Frontend/SystemFiles | systemFiles: an unplaced (user) role does not seed the user files | tests/lean/SystemFilesTests `conflicting_user_role` | not measured |
| `sf-dirof-slash` | Frontend/SystemFiles | dirOf: no final `/`, which changes the directories that match a beside hit's | tests/lean/SystemFilesTests `dirOf_cases` | FrozenTests' `dirOf` comparison; not measured |
| `sf-presumed-none` | Frontend/SystemFiles | systemFiles: each system lookup path listed as recorded, not as locations name it (`presumedName`), so the entry of a frontend header's lookup under its `<cfrontend-include>/` name is omitted | tests/lean/SystemFilesTests `frontend_presumed_name` | FrozenTests' `#guard`s on the frontend's `<math.h>`; not measured |
| `sf-presumed-collide` | Frontend/SystemFiles | systemFiles: a system name kept though a user included path has the same name (a root named `<cfrontend-include>`) | tests/lean/SystemFilesTests `presumed_collision_user` | not measured |

## The stack frontier (milestone 11, S1b2)

Run once, on the PR (2026-12-19, 3/3 killed). The named tests are in
`StackFrontierTests.lean`, which does not import `frontier_of_probed`'s
proof, so a mutant reaches them and not a proof that no longer fits it.
The second case's lower bound (`guardLo ≤ %rsp`) has no mutation: the
tests' states have empty memory, and from them a step whose successor
faults in the guard on every step leaves `%rsp` in the guard anyway (the
probe's read starts at `%rsp`). A state with mapped bytes just below the
guard would tell it apart (a `ret` from `guardLo - 12` popping the
address of a `ret`, which then, from `%rsp = guardLo - 4`, below the
guard, reads across `guardLo` and faults in it); no test builds one
yet.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `sf-floor-guard` | Target/X64/StackFrontier | StackFrontier: a step may leave %rsp anywhere from guardLo up (its first case at guardLo, not stackLo) | Proof/Emit/StackFrontierTests `guard_then_quiet` | not measured |
| `sf-no-fault` | Target/X64/StackFrontier | StackFrontier: a step into the guard need not be followed by the fault | Proof/Emit/StackFrontierTests `guard_then_quiet` | not measured |
| `codeat-extent` | Target/X64/StackFrontier | CodeAt: the code must end at or below 2 ^ 12, which the test image (code from 0x1000) does not meet | Proof/Emit/StackFrontierTests `codeAt` | not measured |

## The interpreter of variable locations (milestone 11, D2a1)

Registered and run once on the PR (all killed by their named test). The
mutants change the register numbering, a register's width, the slot's
address and span, and how a composite's pieces combine.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `vl-gpr-order` | Target/X64/VarLoc | gprOfDwarf: DWARF register 1 is rcx, not rdx (the psABI's order is rax, rdx, rcx, rbx) | Target/VarLocTests `dwarf_gpr_map` | not measured |
| `vl-ra-column` | Target/X64/VarLoc | xmmOfDwarf: DWARF register 16, the return-address column, is xmm0 | Target/VarLocTests `ra_column_none` | not measured |
| `vl-gpr-width` | Target/X64/VarLoc | SimpleLoc.read: a general-purpose register holds a 9-byte object | Target/VarLocTests `reg_too_wide` | not measured |
| `vl-xmm-width` | Target/X64/VarLoc | SimpleLoc.read: an xmm register holds a 17-byte object | Target/VarLocTests `xmm_too_wide` | not measured |
| `vl-breg-sign` | Target/X64/VarLoc | SimpleLoc.read: DW_OP_breg7 k reads at %rsp - k | Target/VarLocTests `breg7_read` | not measured |
| `vl-pieces-sum` | Target/X64/VarLoc | VarLoc.read: a composite whose pieces cover fewer bytes than the object is defined | Target/VarLocTests `pieces_short` | not measured |
| `vl-pieces-order` | Target/X64/VarLoc | VarLoc.read: a composite's pieces are taken in reverse order (each piece's bytes kept in order) | Target/VarLocTests `pieces_concat` | not measured |
| `vl-span-wrap` | Target/X64/VarLoc | SimpleLoc.read: a slot's bytes wrap past the end of the address space to address 0 | Target/VarLocTests `breg7_span_end` | not measured |
| `vl-xmm-index` | Target/X64/VarLoc | xmmOfDwarf: DWARF register 17 is xmm1 (an off-by-one in the xmm numbering) | Target/VarLocTests `dwarf_xmm_map` | not measured |

## The call in's stack bottom and the heap-aware free stack (#645 PR C1)

Registered and run once on the PR (all killed by their named test).
`open-scribble-none` keeps the `¬ FreeStack` antecedent, and
`open-boot-name` moved to `boot_of_open`, a positive lifting of an open
startup step at `main`'s address.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `open-callin-lo` | Target/X64/Open | Step.callIn: the event's stack bottom is 0, not `I.base.stackLo` | Target/OpenTests `callIn_lo` | not measured |
| `open-freestack-heap` | Target/X64/Open | FreeStack: a live allocation in the stack is free stack | Target/OpenTests `scribble_keeps_heap` | not measured |
| `open-envmem-heap-before` | Target/X64/Open | EnvMem: the first Scribble sees the heap after the operations | Target/OpenTests `envMem_read_before_free` | not measured |
| `open-envmem-heap-after` | Target/X64/Open | EnvMem: the final Scribble sees the heap before the operations | Target/OpenTests `envMem_alloc_write_keeps` | Target/OpenTests `envMem_free_then_change`; not measured |
| `m50-callin-lo` | Target/X64/Abi | AbiMatch: a call in's stack bottom need not be the machine's | Target/AbiTests `not_abiMatch_callIn_lo` | Target/AbiTests `not_abiMatch_callIn_lo_below`; not measured |

## `_Noreturn` functions (the `functions` unblocker)

Registered, not run (the merge policy runs mutations weekly on the
hosted runner, never on the merge path). The intake no longer refuses
`_Noreturn` functions, only `main` declared so (C17 6.7.4p4), one with
the symbol `main`, and those whose symbol is not their C name or is
shared with another C name (`Slice.checkNoreturn`). The driver's
refusal of promises GCC ignores (`Driver.NoreturnAttr`) is untrusted
code, so it has no mutations here: its tests are `DriverTests
noreturn_attrs` (the scanner), `DriverTests noreturn_builtins` (the
built-in table, explicit spellings included), `DriverTests
noreturn_bare_name` (names without a following `(`), `DriverTests
noreturn_shadowed` (names that a parameter or automatic object
shadows), `DriverTests
noreturn_queries` (feature queries) and the `tests/run.sh` intake
cases.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `nr-main-accepted` | Frontend/Slice | checkNoreturn: main may be _Noreturn | tests/lean/IntakeTests `noreturn_checked` | not measured |
| `nr-main-symbol` | Frontend/Slice | checkNoreturn: a _Noreturn entry named main by its assembler name only loses its main diagnosis | tests/lean/IntakeTests `noreturn_checked` | not measured |
| `nr-main-name` | Frontend/Slice | checkNoreturn: a _Noreturn main with another assembler name loses its main diagnosis | tests/lean/IntakeTests `noreturn_checked` | not measured |
| `nr-asm-accepted` | Frontend/Slice | checkNoreturn: both assembler-name refusals are disabled (another symbol, or a symbol shared with another name) | tests/lean/IntakeTests `noreturn_checked_names` | not measured |
| `nr-shared-accepted` | Frontend/Slice | checkNoreturn: another C name of a _Noreturn function's symbol (sharedFunctions) is not seen | tests/lean/IntakeTests `noreturn_checked_names` | not measured |
| `nr-unused-decls` | Frontend/Slice | checkAt: checkNoreturn sees only the unit's definitions | tests/lean/IntakeTests `noreturn_checked_names` | not measured |

## The stack the units' calls hold (#645 PR C2a)

Registered and run once on the PR (all killed by their named test).
The same PR re-anchored 21 earlier mutations whose hunks quoted
`E.imageArea` or a rule the breach premises extended (`c-contract-extret`,
`c-r2-callin-ub-event`, `c-r2-impossible-read`, `c-c4-area-step`,
`extret-decode-before-ops`, `asm-violation-noblock`, `sg-noreturn-ext-abi`,
`atom-envviol-nonatomic`, `ea-noreturn-enums`, `c1-envviol-callin-shape`,
`c1-uncov-badops`, `c1-envviol-extret-conv`, `rf-envplace-ub`,
`cv-callin-before`, `cv-envviol-shape-before`, `cv-callinvol-before`,
`cv-callinub-before`, `cs-envplace-fail-drop`, `cs-envplace-outcome-drop`,
`cs-cimpl-inv-before`, `cs-cimpl-inv-some`); each was run again and is
killed by its named test.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-active-callin` | C/Env | ActiveCall.next: a call in pushes no call in progress | C/SemTestsStackOwn `active_out` | not measured |
| `c-active-extcall` | C/Env | ActiveCall.next: a call out records no witness | C/SemTestsStackOwn `active_out` | not measured |
| `c-active-extret` | C/Env | ActiveCall.next: a call out's return (`extRet`) keeps its witness | C/SemTestsStackOwn `active_after_ret` | not measured |
| `c-active-retout` | C/Env | ActiveCall.next: a return out pops no call | C/SemTestsStackOwn `active_returned` | not measured |
| `c-holds-waiting` | C/Env | ActiveCall.Holds: a waiting call holds its range from its bottom | C/SemTestsStackOwn `area_above` | not measured |
| `c-holds-running` | C/Env | ActiveCall.Holds: a running call holds nothing | C/SemTestsStackOwn `area_running` | not measured |
| `c-area-image-only` | C/Env | EnvSpec.area: only the image's area | C/SemTestsStackOwn `area_frames` | not measured |
| `c-envmeets-dead` | C/Env | Mem.EnvMeets: a dead announcement still meets the range | C/SemTestsStackOwn `callIn_dead_ok` | not measured |
| `c-envmeets-top` | C/Env | Mem.EnvMeets: the range's end is inclusive | C/SemTestsStackOwn `callIn_above_ok` | not measured |
| `c-envmeets-lo` | C/Env | Mem.EnvMeets: a buffer ending at the range's low end meets it | C/SemTestsStackOwn `callIn_below_lo_ok` | not measured |
| `c-envmeets-empty` | C/Env | Mem.EnvMeets: an empty range can be met | C/SemTestsStackOwn `empty_range_ok` | not measured |
| `c-retbreach-top` | C/Env | RetBreach: the return judges the call's whole range | C/SemTestsStackOwn `ret_breach_above_witness` | not measured |
| `c-viol-ret-breach` | C/Step | EnvViolation (extRet): a return leaving an announcement below the witness is no violation | C/SemTestsStackOwn `ret_breach_envBad` | not measured |
| `c-viol-callin-meets` | C/Step | EnvViolation (callIn): a call in meeting a live announcement is no violation | C/SemTestsStackOwnCall `callIn_callable_envWrong` | not measured |
| `c-envstep-image` | C/Step | Step.envStep: the operations are judged over the image's area only | C/SemTestsStackOwn `alloc_frames_no_step` | not measured |
| `c-extret-guard` | C/Step | Step.extRet: a return leaving an announcement below the witness still resumes the caller | C/SemTestsStackOwn `ret_leak_only_envWrong` | not measured |

## Functions without a prototype (the `functions` unblocker, PR B and its successor)

Registered and run once on the PR (the merge policy runs mutations
weekly on the hosted runner, never on the merge path).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `unproto-decl-accepted` | Frontend/Slice | checkFunction: a function without a prototype need not be a definition of the unit or a declaration unprotoDeclOk takes | tests/lean/IntakeTests `unproto_decl_result_checked` | not measured |
| `unproto-decl-refused` | Frontend/Slice | checkFunction: a declaration without a prototype is refused again, whatever its result | tests/lean/IntakeTests `unproto_function_checked` | not measured |
| `unproto-decl-result` | Frontend/Slice | unprotoDeclOk: a declaration without a prototype may have any result, a pointer or a structure | tests/lean/IntakeTests `unproto_decl_result_checked` | not measured |
| `unproto-decl-shape-params` | Frontend/Slice | unprotoDeclOk: a declaration without a prototype may record a parameter list | tests/lean/IntakeTests `unproto_decl_shape_checked` | not measured |
| `unproto-decl-shape-va` | Frontend/Slice | unprotoDeclOk: a declaration without a prototype may have an ellipsis | tests/lean/IntakeTests `unproto_decl_shape_checked` | not measured |
| `typed1-decl-unproto-va` | Frontend/Typed | check: a used declaration without a prototype may have an ellipsis | IR/Lc/LowerTests `typed_decl_unproto_va` | not measured |
| `img-protos-unproto` | Target/ImageCheck | protosOf: a used foreign declaration without a prototype gives no contract | Target/ImageTests `protos_sse_checked` | not measured |
| `img-protos-unproto-argcall` | Target/ImageCheck | protosOf: `T f();` gives arity zero though a unit calls through a pointer with arguments (#1437) | tests/lean/DriverTests `foreign_unproto_arity` | not measured |
| `img-unproto-need` | Target/ImageCheck | unprotoNeed: no withheld `T f();` needs a contract (#1437) | tests/lean/DriverTests `foreign_unproto_arity` | not measured |
| `img-protos-unproto-params` | Target/ImageCheck | protosOf: a foreign type without a prototype that lists parameters gives a contract | Target/ImageTests `protos_sse_checked` | not measured |
| `img-protos-unproto-va` | Target/ImageCheck | protosOf: a foreign type without a prototype with an ellipsis gives a contract | Target/ImageTests `protos_sse_checked` | not measured |
| `tc-unproto-variadic-in` | C/Value | funCompatIn: a type without a prototype is compatible with another unit's variadic prototype (the link check admits `int f();` against `int f(int, ...)`) | tests/lean/DriverTests `link_compat_c17` | not measured |
| `unproto-decl-args` | Frontend/Slice | unprotoCallOk: a call through a declaration without a prototype may pass arguments | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `unproto-decl-proto-call` | Frontend/Slice | unprotoCallOk: a declaration without a prototype may be called through a prototype | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `unproto-extern-refused` | Frontend/Slice | checkFunction: a definition without a prototype must be static again (`unprotoDeclOk` kept for declarations only) | tests/lean/IntakeTests `unproto_function_checked` | not measured |
| `unproto-indirect-msg` | Frontend/Slice | checkUnprotoCall: a call without a prototype through a pointer gets the general message | tests/lean/IntakeTests `unproto_call_message` | not measured |
| `unproto-asm-msg` | Frontend/Slice | checkUnprotoCall: a direct call through an `__asm__`-labelled name gets the indirect message | tests/lean/IntakeTests `unproto_call_message` | not measured |
| `knr-proto-accepted` | Frontend/Slice | checkFunction: a K&R definition of a function with a prototype is accepted | tests/lean/IntakeTests `unproto_function_checked` | not measured |
| `knr-call-compat` | Frontend/Slice | unprotoCallOk: a call without a prototype need not match the definition's parameters | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `knr-param-erase` | Frontend/Slice | checkFunction: without the floats flag, a K&R `float` parameter passed as a `double` loses its "passed with another type" refusal (`slice.function`; the declared `float` keeps its `slice.type`) | tests/lean/IntakeTests `unproto_param_passed` | KILLED (2026-12-25) |
| `knr-vol-sigty-unvol` | Frontend/Slice | checkFunction: a K&R parameter's declared type is checked with its volatile qualifiers, so a K&R `volatile int` parameter is refused | tests/lean/VolFlipTests `vol_locals_admitted` | KILLED (2026-12-25) |
| `knr-vol-sigty-diag` | Frontend/Slice | checkFunction: a refused K&R parameter's signature diagnostic names its type without volatile | tests/lean/VolFlipTests `vol_locals_refused` | KILLED (2026-12-25) |
| `knr-vol-sigty-knronly` | Frontend/Slice | checkFunction: an unprototyped body not marked K&R has its parameters' signatures checked without volatile too | tests/lean/VolFlipTests `knr_vol_ast_controls` | KILLED (2026-12-25) |
| `knr-vol-pass-unvol` | Frontend/Slice | checkFunction: a K&R definition's declared parameter type is compared with the received one with its volatile qualifiers, at both flags | tests/lean/VolFlipTests `vol_locals_admitted` | KILLED (2026-12-25) |
| `knr-vol-pass-unvol-nofl` | Frontend/Slice | checkFunction: as `knr-vol-pass-unvol`, without the floats flag only | tests/lean/VolFlipTests `vol_locals_admitted` | KILLED (2026-12-25) |
| `knr-vol-pass-unproto` | Frontend/Slice | checkFunction: a K&R body of a function with a prototype (refused) has its declared parameter types compared without volatile too, losing its received-type refusal | tests/lean/VolFlipTests `knr_vol_ast_controls` | KILLED (2026-12-25) |
| `knr-vol-pass-knronly` | Frontend/Slice | checkFunction: every definition's declared parameter type is compared without volatile, prototyped ones included | tests/lean/VolFlipTests `knr_vol_ast_controls` | KILLED (2026-12-25) |
| `knr-comp-roots` | Frontend/Slice | funRoots: a definition's roots come from its own type, so a K&R definition's parameters are no roots of `checkLinkReach` | tests/lean/StructsTests `enum_reach_knr` | not measured |
| `knr-call-def-proto` | Frontend/Slice | unprotoCallOk: a call without a prototype of a definition whose type has one is accepted | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `knr-call-undeclared` | Frontend/Slice | unprotoCallOk: a call without a prototype of a function the unit does not declare is accepted | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `knr-call-decl` | Frontend/Slice | unprotoCallOk: the call's type need not be compatible with the callee's declared type | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `knr-call-params` | Frontend/Slice | unprotoCallOk: a type without a prototype may have a parameter list | tests/lean/IntakeTests `unproto_call_checked` | not measured |
| `knr-deftype-own` | Frontend/Slice | defType: a definition without a prototype is entered at its own type | tests/lean/IntakeTests `unproto_call_checked` | not measured |

## The lean-c-frontend 14f507a3 repin (its decision 56)

The frontend evaluates every initialiser value in place, at its own step
(lean-c-frontend's decision 56, lean-c-frontend#318), so it no longer
hoists a value naming the object into an `__initv.N` temporary, and holds
the value of a GNU range of more than one element in a `__range.N`
temporary when it reads an object as well as when it has side effects. `Slice.checkHoisted`, `Expr.hoistSafe`,
`Expr.hoistedRead`, `hoistedSelfRef?` and `isUserInitvName` are deleted,
and `Expr.initPure` is `Expr.readsNothing`. The eleven mutations of that
code are retired (their rows above say so): `s1-range-hoisted`,
`s1-hoisted-block`, `s1-hoisted-reads`, `s1-hoisted-unsafe-add`,
`s1-hoisted-idx-conv`, `s1-hoisted-addr-one-past`, `s1-hoisted-names`,
`s1-hoisted-temp-only`, `s1-init-pure-hoisted`,
`s1-hoisted-read-volatile` and `s1-user-initv`. No mutation is added.

Codex round 2 of #749 found that a value reading a subobject before any
step stores it sees the zero prefill, and that a replicated floating
operation may choose another NaN at each store. Four mutations were
added, run once and killed by their named tests:

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-self-read` | Frontend/Slice | Slice.selfReadAt?: a value reading a subobject no earlier step stored is in the slice | tests/lean/IntakeTests `self_read_rejected` | not measured |
| `s1-self-read-any` | Frontend/Slice | Slice.Expr.selfUsesStored: a read of the object counts as a permitted use (since the merge of lvcc main's #785; before it, a read of any constant path counted as stored) | tests/lean/IntakeTests `self_read_rejected` | not measured |
| `s1-self-read-whole` | Frontend/Slice | Slice.checkInitOrder: a whole-object store is checked for self-reads too | tests/lean/IntakeTests `self_write_stored_accepted` | not measured |
| `s1-range-float` | Frontend/Slice | Slice.replicatedAt?: a replicated floating operation is in the slice | tests/lean/IntakeTests `range_float_op_rejected` | not measured |

Codex round 3 of #749: an address of the object stored by an earlier
step can carry a later read past the stored-path check, and a floating
constant under a conversion escapes a check of the value's own type.
Two mutations were added, run once and killed by their named tests, with
the round-2 four rerun (6/6); `s1-range-float-inner` was retired in round 4:

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-self-read-leak` | Frontend/Slice | retired with the merge of lvcc main's #785: no read of the object is accepted any more in an initialiser `selfReadAt?` checks (a single whole-object store is not checked), so no stored address can carry one past the check (`s1-self-write-dirty` keeps the `dirty` flag's write case) | — | — |
| `s1-range-float-inner` | Frontend/Slice | retired in round 4: `Expr.floatValued` has no rule for a floating constant inside the value any more, which counts only under a floating operation, a floating comparison or a conversion from it (`!1.5` is under none and passes the replication check), so the test it removed is gone | — | — |

Codex round 4 of #749: a write to a narrower union member leaves a wider
one's other bytes unspecified in C17 (6.2.6.1p7), and a floating operation needs no
floating constant. `s1-self-write-dirty` and `s1-range-float-op` were
added and run once, killed by their named tests; the self-read hunks
follow the `dirty` flag, and the round-2 and round-3 ones were rerun
(7/7 killed).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-self-write-dirty` | Frontend/Slice | Slice.selfReadAt?: a value writing the object leaves what earlier stores wrote known | tests/lean/IntakeTests `self_read_rejected` | not measured |
| `s1-range-float-op` | Frontend/Slice | Slice.Expr.floatValued: a floating operation with no floating constant is not looked for | tests/lean/IntakeTests `range_float_op_rejected` | not measured |

Codex round 5 of #749: a write to a subobject that a later step stores 0
into is undone in list order, while the pinned GCC zeroes a large object
first and skips the stores of 0. `s1-self-write-any` and
`s1-self-write-zero` were added and run once, killed by their named
test; the self-read hunks follow `Expr.selfUsesStored`'s separate read
and write path lists, and the round-2 to round-4 ones and
`s1-init-order-steps`, whose test's witnesses now write a stored
subobject, were rerun (10/10 killed).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-self-write-any` | Frontend/Slice | Slice.Expr.selfUsesStored: a write to any constant path of the object is accepted | tests/lean/IntakeTests `self_read_rejected` | not measured |
| `s1-self-write-zero` | Frontend/Slice | Slice.nonzeroStored: a later store of 0 counts as one GCC makes after the write | tests/lean/IntakeTests `self_read_rejected` | not measured |

Codex round 6 of #749: the frontend elaborates a compound literal of a
structure's type that initialises it as the braced list it holds, so,
when a step has a member path, a value naming the object that may read
or modify an object (not `Expr.initPure`) is refused
(`Slice.compSelfUseAt?`; `{1, &s.x}` passes). `s1-self-comp` was added and run once, killed
by its named test; `s1-init-order-steps` now names
`init_order_steps_rejected`, whose array witnesses reach the zero-step
check, and the round-2 to round-5 mutations were rerun (11/11 killed).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-self-comp` | Frontend/Slice | Slice.compSelfUseAt?: a value naming an object with a structure in it is checked as for an array of scalars | tests/lean/IntakeTests `self_read_rejected` | not measured |

Codex round 7 of #749: the stored-address witnesses had moved under the
structure check, so a mutation of the pure-value update is added with
an array-of-pointers witness, `void *a[2] = {a, a[0]};`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-self-read-pure` | Frontend/Slice | Slice.selfReadAt?: a stored value naming the object that reads nothing leaves what earlier stores wrote known | tests/lean/IntakeTests `self_read_rejected` | not measured |

Codex round 9 of #749: `Expr.floatValued`'s result-type test had no
witness of its own; `[0 ... 1].x = (1 ? 1.5 : 2.5)` is one.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-range-float-type` | Frontend/Slice | Slice.Expr.floatValued: a floating result type alone is not looked for | tests/lean/IntakeTests `range_float_op_rejected` | not measured |

Codex round 10 of #749: `Expr.floatValued`'s comparison and conversion
arms, each with a witness of an integer result type (`0.0 == 1.0`,
`(int)1.0`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-range-float-cmp` | Frontend/Slice | Slice.Expr.floatValued: a floating comparison is not looked for | tests/lean/IntakeTests `range_float_op_rejected` | not measured |
| `s1-range-float-conv` | Frontend/Slice | Slice.Expr.floatValued: a conversion from a floating value is not looked for | tests/lean/IntakeTests `range_float_op_rejected` | not measured |

Codex round 13 of #749: since round 11 the initialiser checks attribute a
use of the object to a value by `Expr.mentionsLocal`, so `Expr.namesLocal`
had no caller left and is deleted. Its three mutations, `s1-names-local-var`,
`s1-names-local-comma` and `s1-names-local-call`, are retargeted to
`Expr.mentionsLocal` and the `Expr.anyNode` walk under it (the variable
test, the binary-operator operands and a call's arguments), with the same
named test, `init_order_names_rejected`.

Merging lvcc main's #785 (the values of an initialiser list evaluated in
any order, `Step.initEarly`) made a read of the object one a value may
make before the store it reads, so `Expr.selfUsesStored` takes no read
of the object any more (`int a[2] = {1, a[0]};` is refused).
`s1-self-read` follows the new line, `s1-self-read-any` is retargeted to
the lvalue arm, `s1-self-read-leak` is retired, `s1-self-read-whole`
names `self_write_stored_accepted`, and `s1-self-read-pure` has a write
after a stored address as its witness (`void *a[2] = {a, (a[0] = 0,
(void *)0)};`). Run once on 61f13ae6 with `s1-self-write-dirty`,
`s1-self-write-any` and the two `checkCompInit` hunks the merge moved
(`m4s-r1-union-init`, `m4s-r3-comp-init-struct`): 8/8 killed by their
named tests.

## Typed blocks: subobjects and per-bit attributes (c17-profile PR 3b, #597)

The subobjects of a block's declared type (`Sub`, `Leaf`) and the
attributes they give (`ConstAt`, `VolatileAt`, `AtomicAt`), in
`VerifiedCCSpec/C/Layout.lean` (docs/design/C17-PROFILE.md, sections 4.2
and 4.3). The tests are `VerifiedCC/C/SemTestsTyped.lean`; `typedSize`'s
complex arm is what makes the initialisation rules' sizes agree with
`Sub`'s (`typedSize_of_objSize`, `VerifiedCC/Proof/CStep/Sub.lean`): on
x86-64 the two sizes coincide, so no semantics test on that target can tell them apart.

All nineteen were run on 2026-12-20, and each was killed by the test it names.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tb-sub-member-quals` | C/Layout | Sub.member: no inherited qualifiers | C/SemTestsTyped `sub_cp_a` | not measured |
| `tb-sub-elem-quals` | C/Layout | Sub.elem: no inherited qualifiers | C/SemTestsTyped `sub_varr1` | not measured |
| `tb-sub-elem-stride` | C/Layout | Sub.elem: element `i` at byte `i` | CStep/Sub `sub_of_subobject` (the initialisation rules' stride; `SemTestsTyped` imports it) | not measured |
| `tb-sub-fam-fit` | C/Layout | Sub.famElem: two elements' room needed | C/SemTestsTyped `sub_f_a1` | not measured |
| `tb-sub-fam-first-byte` | C/Layout | Sub.famElem: the element's first byte suffices | C/SemTestsTyped `f10_fam_bound` | not measured |
| `tb-sub-fam-in-fit` | C/Layout | Sub.famElemIn: no fit in the union-held structure | C/SemTestsTyped `sub_w` | not measured |
| `tb-typedsize-atomic` | C/Layout | typedSize: an atomic type of an incomplete base sized | C/SemTestsTyped `typedSize_atomic_incomplete` | not measured |
| `tb-typedsize-complex` | C/Layout | typedSize: a complex type's size from `layoutSize` | CStep/Sub `typedSize_of_objSize` | not measured |
| `tb-leaf-union-repr` | C/Layout | Leaf.unionRepr: never | C/SemTestsTyped `union_v_not_const` | not measured |
| `tb-leaf-union-unnamed` | C/Layout | Leaf.unionRepr: an unnamed bit-field as an alternative | C/SemTestsTyped `union_unnamed_const` | not measured |
| `tb-constat-some` | C/Layout | ConstAt: some leaf, not every one | C/SemTestsTyped `union_v_not_const` | not measured |
| `tb-volatileat-any` | C/Layout | VolatileAt: every bit with a leaf | C/SemTestsTyped `constAt_x` | not measured |
| `tb-leaf-pad-none` | C/Layout | Leaf.pad: never | C/SemTestsTyped `q_pad_leaf` | not measured |
| `tb-envview-ty` | C/Env | Mem.envView: `ty` and `eff` visible to `asm` | C/SemTestsTyped `envView_ty` | not measured |
| `tb-atomicat-any` | C/Layout | AtomicAt: every byte with a leaf | C/SemTestsTyped `plain_w` | not measured |
| `tb-leaf-tail-quals` | C/Layout | Leaf.tail: the reserved byte without the element's `const` | C/SemTestsTyped `reserved_byte` | not measured |
| `tb-blk-volatileat-guard` | C/Mem | Block.VolatileAt: no `j < blk.size` | C/SemTestsTyped `blk_guard_vol_atomic` | not measured |
| `tb-blk-atomicat-guard` | C/Mem | Block.AtomicAt: no `j < blk.size` | C/SemTestsTyped `blk_guard_vol_atomic` | not measured |
| `tb-memloc-run-contiguous` | C/Layout | MemLoc.bfRun: a run over ordinary members | C/SemTestsTyped `memLoc_b_not_a` | not measured |

## Typed blocks: writability per bit (c17-profile PR 3c, #597)

Writability judged per bit by the block's declared type
(`Block.WritableAt`, `WritableBytes`, `BFWritable`, `Mem.ZeroDst`'s
whole-block rule, `Block.shKind`, `InitBlock.objEnv`'s kind;
docs/design/C17-PROFILE.md, section 4.4), and initialisation exempt from
it (`Mem.Initialise`). The tests are `VerifiedCC/C/SemTestsWritable.lean`.
PR 3c also retargets `c-r3-const-local`, `vla-alloc-kind`,
`c-r4-tentative-const` and `c-r4-extern-const` (the kinds `localKind`,
`vlaKind` and `objKind` they mutated are gone): each now makes the
block untyped, or the environment object writable; the first three are
killed by the same test as before, `c-r4-extern-const` by
`objEnv_all_const` (below). It also retargets `vla-const-depth` (its
`vlaConst` is gone) at `snapLens`, killed by the new
`vla_alloc_const_2d` step test.

The tests are in `VerifiedCC/C/SemTestsWritable.lean`, whose imports
hold no step proof through `BindParams` or `Red.litStore` (the fixtures
it needs are in `SemTestsR1Base.lean` and `SemTestsCompLitBase.lean`), so
that a mutant of a rule other fixtures also prove a step of reaches the
test that names it, and in `SemTestsWritableSteps.lean`, which uses the
fixtures of `SemTestsVarargs` and `SemTestsR3`. `wr-writableat-const` is
killed by the lemma `Block.not_writableBytes_of_constAt`
(`VerifiedCC/C/WritableFacts.lean`, whose test tactics live in
`WritableTactics.lean`), which states the property it breaks. Of the
retargeted mutants, `c-r4-extern-const` names
`SemTestsWritable`'s `objEnv_all_const`. All nine were run on
2026-12-20, and each was killed by the test it names.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `wr-writableat-const` | C/Mem | Block.WritableAt: no bit's constness checked | C/WritableFacts `Block.not_writableBytes_of_constAt` | not measured |
| `wr-bfwritable-mask` | C/BitField | Block.BFWritable: every bit of the field's bytes | C/SemTestsWritable `bf_writable_b` | not measured |
| `wr-zerodst-noconst` | C/Mem | Mem.ZeroDst: no constness rule | C/SemTestsWritable `zeroDst_const_obj` | not measured |
| `wr-zerodst-somebit` | C/Mem | Mem.ZeroDst: one const bit excludes the block | C/SemTestsWritable `zeroDst_const_member` | not measured |
| `wr-vaarg-gp-bytes` | C/Expr | Red.vaArgReg: eight bytes writable, not gp_offset's four | C/SemTestsWritableSteps `va_arg_const_fp` | not measured |
| `wr-vaarg-reg-base` | C/Expr | Red.vaArgReg: gp_offset's bytes checked from the block's start | C/SemTestsWritableSteps `va_arg_reg_const_gp_no_step` | not measured |
| `wr-vaarg-ovf-base` | C/Expr | Red.vaArgOvf: overflow_arg_area's bytes checked from the block's start | C/SemTestsWritableSteps `va_arg_ovf_const_gp` | not measured |
| `wr-envview-kind` | C/Env | Mem.envView: a const declared type writable to an asm contract | C/SemTestsAsm `asm_view_const` | not measured |
| `wr-viewkind-storage` | C/Env | Block.viewKind: read-only storage of no const type writable to a contract | C/SemTestsAsm `view_readonly_storage` | not measured |
| `wr-shkind-const` | C/Env | Block.shKind: a const declared type writable to a contract | C/SemTestsWritable `shKind_const_obj` | not measured |
| `wr-objenv-all` | C/Program | InitBlock.objEnv: writable only if no declaration is const | C/SemTestsWritable `objEnv_one_writable` | not measured |
| `wr-bindparams-store` | C/Step | BindParams.cons: a parameter bound by a store | C/SemTestsWritable `const_param_binds` | not measured |
| `wr-litstore-store` | C/Expr | Red.litStore: a compound literal's member stored, not initialised | C/SemTestsWritable `const_lit_inits` | not measured |

## Inherited volatility in initialisation (the third volatile flip, F1)

A member of a volatile object is volatile (C17 6.5.2.3p3), and so is an
element of one (6.7.3p10). The initialisation of a scalar member of
this kind, other than a complex or `nullptr_t` one, is a volatile write:
an explicit store (`Step.initStore`, `Step.initSlotsHeld`, `inheritVol`)
or the implicit zero of a member left out (`Step.initZeroVol`). An
array is split into its elements (`Step.initZeroSplit`,
`Step.initSlotsSplit`, `volAbove`). A structure or union is still zeroed
by one plain write, as on main (issue #1498), and a compound literal's
store or zero there has no rule (`Red.litStore`, `Red.litZero`,
`Red.litZeroAgg`). The mutations drop:

- the inherited qualifier, in turn and held;
- the `volAbove` case of the volatile zero and of both splits;
- `Step.initZero`'s refusal of an inherited qualifier;
- its exemption of a structure or union;
- the three literal rules' refusals under a volatile object.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `vi-initstore-inherit` | C/Step | Step.initStore: a member's store in a volatile structure a plain write | C/SemTestsVolInherit `vol_member_store_event` | not measured |
| `vi-zerovol-above` | C/Step | Step.initZeroVol: no event for a member left out of a volatile structure | C/SemTestsVolInherit `vol_member_zero_event` | not measured |
| `vi-zero-inherits` | C/Step | Step.initZero: that zero may be silent | C/SemTestsVolInherit `vol_member_zero_not_silent` | not measured |
| `vi-zero-comp` | C/Step | Step.initZero: a structure inside a volatile object stuck | C/SemTestsVolInherit `vol_struct_zero_plain` | not measured |
| `vi-litstore-above` | C/Expr | Red.litStore: a literal's member store inside a volatile object a plain write | C/SemTestsVolInherit `lit_vol_member_store_stuck` | not measured |
| `vi-held-inherit` | C/Step | Step.initSlotsHeld: a held member's store in a volatile structure a plain write | C/SemTestsVolInherit `vol_member_held_store` | not measured |
| `vi-split-above` | C/Step | Step.initZeroSplit: an array inside a volatile structure not split, its zero stuck | C/SemTestsVolInherit `vol_member_array_split` | not measured |
| `vi-slots-split-above` | C/Step | Step.initSlotsSplit: that array not split among the slots | C/SemTestsVolInherit `vol_member_array_slots_split` | not measured |
| `vi-litzero-above` | C/Expr | Red.litZero: a literal's member zero inside a volatile object a plain write | C/SemTestsVolInherit `lit_vol_member_zero_stuck` | not measured |
| `vi-litzeroagg-above` | C/Expr | Red.litZeroAgg: a literal's structure zero inside a volatile object a plain write | C/SemTestsVolInherit `lit_vol_struct_zero_stuck` | not measured |

## Arrays of floating types and pointers to them (#869)

`Slice.Ty.flt` is a pointer's target and an array's element only
(docs/design/FLOATS.md, section 17). The mutations drop the floating
case of `QualType.elem?` (so `double *` is refused) and of
`QualType.object?` (so `double a[2]` is refused), miscount an array of
`float`, and give `Ty.size` of a floating element the wrong value, so
`checkAlign` refuses the type's own alignment. Registered and run once
on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fl869-elem-double` | Frontend/Slice | QualType.elem?: `double` is no element, so a pointer to `double` is refused | tests/lean/IntakeTests `flt_ptr_slice` | the floating-pointer `#guard`s |
| `fl869-object-double` | Frontend/Slice | QualType.object?: an array of `double` is no object type | tests/lean/IntakeTests `flt_array_object` | the floating-array `#guard`s |
| `fl869-object-count` | Frontend/Slice | QualType.object?: an array of `float` counts one element | tests/lean/IntakeTests `flt_array_object` | not measured |
| `fl869-size` | Frontend/Slice | Ty.size: a floating element has size 1, so `checkAlign` refuses its type's alignment | tests/lean/IntakeTests `flt_array_align` | the floating-array `#guard`s |

## Volatility per bit (c17-profile PR 3d)

A non-volatile access whose designation is lost is judged by the
volatile bits of the block it reaches (`Block.VolBits`: a bit is
volatile when every leaf of the block's declared type that holds it is),
a bit-field access by its field's bits (`bfMask`), and a whole structure
or union access by its candidate referents (`Block.VolAggAt`: the
structures and unions of its size at its offset, else the objects
containing it, undefined only when every one is volatile). The
mutations drop the mask, make the fallback never touch, weaken "every
candidate" to "some", drop the candidates' size, give a bit-field all
its bytes' bits, and make every `asm` output store undefined. Registered
and run once on the PR. The masks of volatile bytes, `VolHit` and
`aggCopyRanges` are gone with the PR, and with them their mutations
(`m4vc1-volhit`, `m4vc1-volhit-empty`, the `m4vc1-aggcopy-*` and
`m4vc1-tls-*-mask` ones, `m4vc1-alloc-locals`, `m4vc1-bind-params*`,
`m4vc1-initblock-*`, `m4vc1-env-alloc`, `m4vc1-vla-vol*`,
`m4vc1-volagg-flex`); a block's declared type, which now gives its
volatile bits, is mutated by the `tb-*` and `c-r3-const-local`-style
ones.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `vb-volbits-mask` | C/Mem | Block.VolBits: the access's mask is ignored, so a bit-field beside a volatile one in its byte touches it | C/SemTestsVolBits `bf_beside_vol_ptr_defined` | not measured |
| `vb-voltouch-fallback` | C/Expr | VolTouch: an access whose lvalue names no object (namedObj = none) never touches, whatever the block's bits | C/SemTestsVolBits `union_wholly_volatile_ptr_ub` | not measured |
| `vb-volaggat-some` | C/Expr | Block.VolAggAt: some exact candidate volatile suffices, so a union with a non-volatile sibling is undefined | C/SemTestsVolBits `agg_union_same_type_sibling_defined` | not measured |
| `vb-volaggat-size` | C/Expr | Block.VolAggAt: every structure or union at the offset is a candidate, of any size, so the enclosing non-volatile one wins | C/SemTestsVolBits `agg_vol_member_ptr_ub` | not measured |
| `vb-bftouch-mask` | C/Expr | BFTouch: a bit-field whose designation is lost is judged by all the bits of its bytes | C/SemTestsVolBits `bf_beside_vol_ptr_defined` | not measured |
| `vb-asmret-voltouch` | C/Step | Step.asmRetVolUB: every register output's store after the block is undefined, volatile bits or not | C/SemTestsVolBitsAsm `asm_ret_union_defined` | not measured |
| `vb-volbitfield-touch` | C/Expr | RedUB.volBitField: every bit-field access through a non-volatile lvalue is undefined, whatever it touches | C/SemTestsVolCases `bf_union_alt_read_not_ub` | not measured |

`RedUB.volCopy`'s `0 < n` guard has no mutant: since #1048 round 2,
`VolTouch` asks an accessed bit in its named shortcut too, so no copy
of 0 bytes touches a volatile object, and a mutant dropping the guard
is equivalent. `memcpy_zero_named_volatile_not_volCopy` checks both
facts (no `volCopy` at count 0; no touch of `&v` at count 0).

## Qualified floating types (#870)

`QualType.flt?`, `elem?` and `object?` take the slice's qualifiers
(`sliceQuals`) for `float` and `double` (docs/design/FLOATS.md, section
18). The mutations revert one arm each to `plainQuals` (so a `const`
form is refused), weaken one to the alignment check alone (so a
`volatile` form is admitted), or weaken one to the volatile check alone
(the `-align` mutations, so a form with an aligned typedef's alignment is
admitted). Registered on #1016; not yet run.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `fl870-flt-plain` | Frontend/Slice | QualType.flt?: a `const double` is no floating type of the slice | tests/lean/IntakeTests `flt_quals_slice` | the qualified-floating `#guard`s |
| `fl870-flt-vol` | Frontend/Slice | QualType.flt?: a `volatile float` is a floating type of the slice | tests/lean/IntakeTests `flt_quals_slice` | the `volatile` floating `#guard`s |
| `fl870-elem-vol` | Frontend/Slice | QualType.elem?: a `volatile float` is an element, so a pointer to `volatile float` is admitted | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-object-vol` | Frontend/Slice | QualType.object?: an array of `volatile double` is an object type | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-elem-plain` | Frontend/Slice | QualType.elem?: a `const double` is no element, so a pointer to `const double` is refused | tests/lean/IntakeTests `flt_quals_slice` | the qualified-pointee `#guard`s |
| `fl870-object-plain` | Frontend/Slice | QualType.object?: an array of `const float` is no object type | tests/lean/IntakeTests `flt_quals_slice` | the qualified-array `#guard`s |
| `fl870-flt-float-plain` | Frontend/Slice | QualType.flt?: a `const float` is no floating type of the slice | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-elem-float-plain` | Frontend/Slice | QualType.elem?: a `const float` is no element, so a pointer to `const float` is refused | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-object-double-plain` | Frontend/Slice | QualType.object?: an array of `const double` is no object type | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-flt-double-vol` | Frontend/Slice | QualType.flt?: a `volatile double` is a floating type of the slice | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-elem-double-vol` | Frontend/Slice | QualType.elem?: a `volatile double` is an element, so a pointer to `volatile double` is admitted | tests/lean/IntakeTests `flt_ptr_slice` | not measured |
| `fl870-object-float-vol` | Frontend/Slice | QualType.object?: an array of `volatile float` is an object type | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-flt-d-align` | Frontend/Slice | QualType.flt?: an aligned `double` is a floating type of the slice | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-flt-f-align` | Frontend/Slice | QualType.flt?: a `const` aligned `float` is a floating type of the slice | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-elem-d-align` | Frontend/Slice | QualType.elem?: an aligned `double` is an element, so a pointer to one is admitted | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-elem-f-align` | Frontend/Slice | QualType.elem?: an aligned `float` is an element, so a pointer to one is admitted | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-object-d-align` | Frontend/Slice | QualType.object?: an array of aligned `double` is an object type | tests/lean/IntakeTests `flt_quals_slice` | not measured |
| `fl870-object-f-align` | Frontend/Slice | QualType.object?: an array of aligned `float` is an object type | tests/lean/IntakeTests `flt_quals_slice` | not measured |


## A dead pointer's fragment reads as its address byte (C2a of #267's indeterminate-read fix)

The rules are `Mem.intByte`, `Mem.fragAddr`, `Mem.RevealDead`,
`Mem.DeadAddr`, `Mem.ExposeFrags` and `Mem.AllPlaced`; each mutation in
the table weakens one of them, as its Change column says.
Registered and run once on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c2a-fragaddr-live` | C/Mem | Mem.fragAddr: a dead block's fragment has no address, so a copied pointer byte is lost when its pointee dies | C/SemTestsLostFrag `decode_dead_mk` | not measured |
| `c2a-deadaddr-any` | C/Mem | Mem.DeadAddr: any positive, aligned, bounded address, also one over an object alive with the dead block | C/SemTestsLostFrag `deadAddr_avoids_live` | not measured |
| `c2a-revealdead-unrecorded` | C/Mem | Mem.RevealDead.fresh: the revealed address is not recorded, so intByte stays none (a character read gives undef) | C/SemTestsLostFrag `own_unplaced_reads` | not measured |
| `c2a-expose-noreveal` | C/Mem | ExposeFrags.fragDead: a dead block with no address is not revealed, so intByte stays none (a character read gives undef) | C/SemTestsLostFrag `ownU_expose` | not measured |
| `c2a-allplaced-live` | C/Asm | Mem.AllPlaced: only the live blocks need an address, so an asm entry can leave a dead block unplaced | C/SemTestsAsm `asm_entry_places_dead` | not measured |

## An allocated `STT_COMMON` is an object; only an `STT_NOTYPE` label is made a function (#1068)

The reader classifies an `STT_OBJECT` or allocated `STT_COMMON` row as an
object (`Elf.objType`, `RawSym.obj`) on its static, dynamic and
localised paths, and marks an `STT_NOTYPE` definition `RawSym.notype` in
its static and dynamic definition conversions (a PLT entry it makes for
an import is a function); `ImageCheck.modelWith` makes a contract's
symbol a function only for an `STT_FUNC` or `STT_NOTYPE` row. Each
mutation in the table undoes one of these, as its Change column says.
Runs of 2026-12-21 on the PR (`scripts/mutation-check.sh -j 4`): these
mutations and `so-locals-size` and `so-locals-type`, whose text the PR
changed, 10/10 killed by their named test; then, with
`contract_kind_paths` added, the four it now kills first, retargeted to
it, 4/4 killed by it.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `img-contract-any-kind` | ImageCheck | modelWith: a contract makes a foreign symbol of any ELF type a function | ImageTests `contract_kind_by_type` | not measured |
| `img-contract-not-obj` | ImageCheck | modelWith: a contract makes any symbol that is not an object a function (the rule before #1068) | ImageTests `contract_kind_by_type` | not measured |
| `img-contract-uncontracted` | ImageCheck | modelWith: an `STT_NOTYPE` label is a function without a contract | ImageTests `contract_kind_by_type` | not measured |
| `common-not-object` | Target/Elf | objType: an allocated STT_COMMON is not an object | ImageTests `contract_kind_paths` (ElfTests `common_is_object` too, after it) | not measured |
| `common-local-dropped` | Target/Elf | localCandidate: a local STT_COMMON is not in a shared object's loader view | ImageTests `contract_kind_paths` (ElfTests `common_is_object` too, after it) | not measured |
| `notype-static-lost` | Target/Elf | rawSymbols: a symbol-table row of no type is not marked notype | ImageTests `contract_kind_by_type` | not measured |
| `notype-dyn-lost` | Target/Elf | dynDefSymbols: a dynamic row of no type is not marked notype | ImageTests `contract_kind_paths` (ElfTests `common_is_object` too, after it) | not measured |
| `notype-dyn-broad` | Target/Elf | dynDefSymbols: a dynamic row of any type but a function's or an object's is marked notype | ImageTests `contract_kind_paths` (ElfTests `common_is_object` too, after it) | not measured |

## Common symbols (issue #1075, docs/design/COMMONS.md)

The rules are `SymDef.commonValid`, `expectedResolution`,
`inputDefsFrom`, `keepsLabel`, `Link.linkWith`'s guards, `itemsModel`'s
`.comm` item,
`commonBaseErrors`, `commonPiecesFor`, `commonTailFor`,
`Linked.relroCandidatesWith`, `Object.Models`' `noCommonLabel` and
`SymDef.FormModels`; each mutation in the table changes one of them, as
its Change column says (most weaken a rule; `m53-obj-comm-item` and
`q7-multi-common` instead refuse a valid input). `m53-obj-nocommon` now weakens the local-common
guard (`noLocalCommon`) that replaced `noCommon`, and the mutations of
`Link.link` whose text `linkWith` repeats carry enough context to name
`Link.link`'s copy. Registered and run once on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `q7-common-weak` | Target/X64/Link | SymDef.commonValid: a weak common is valid | Target/LinkTests `bad_common_guards` | not measured |
| `q7-common-func` | Target/X64/Link | SymDef.commonValid: a function common is valid | Target/LinkTests `bad_common_guards` | not measured |
| `q7-common-pow2` | Target/X64/Link | SymDef.commonValid: a common's alignment need not be a power of two | Target/LinkTests `bad_common_guards` | not measured |
| `q7-common-label` | Target/X64/Link | SymDef.commonValid: a common may name a label of its component | Target/LinkTests `bad_common_label` | not measured |
| `q7-res-align-first` | Target/X64/Link | expectedResolution: the common storage takes the first request's alignment, not the largest | Target/LinkTests `common_two_maxima` | not measured |
| `q7-res-weak-common` | Target/X64/Link | expectedResolution: the first weak definition beats a common | Target/LinkTests `res_weak_loses_to_common` | not measured |
| `q7-input-nth` | Target/X64/Link | inputDefsFrom: nth counts every earlier definition, not those of the same name | Target/LinkTests `res_identity_by_name` | not measured |
| `q7-erase-common` | Target/X64/Link | keepsLabel: a regular row of a common-storage name keeps its label | Target/LinkTests `res_weak_loses_to_common` | not measured |
| `q7-two-labels` | Target/X64/Link | linkWith: a foreign component may have two labels of one name before erasure | Target/LinkTests `two_erased_labels` | not measured |
| `q7-multi-common` | Target/X64/Link | linkWith: two common requests of a name are a multiple definition | Target/LinkTests `common_storage` | not measured |
| `q7-notlabel-common` | Target/X64/Link | linkWith: a common definition must name a label (defNotLabel) | Target/LinkTests `common_storage` | not measured |
| `q7-base-align` | Target/X64/Link | commonBaseErrors: a common base need not be a multiple of the alignment | Target/LinkTests `common_base_causes` | not measured |
| `q7-common-ours-foreign` | Target/X64/Link | commonPiecesFor: our part of a common allocation is a foreign piece | Target/LinkTests `common_storage` | not measured |
| `q7-common-tail` | Target/X64/Link | commonTailFor: the split tail starts at the allocation's base | Target/LinkTests `common_storage` | not measured |
| `q7-common-symbol` | Target/X64/Link | linkWith: a common allocation's output symbol has size 0 | Target/LinkTests `common_storage` | not measured |
| `q7-relro-with-foreign` | Target/X64/Link | relroCandidatesWith: another foreign component's piece drops a range | Target/LinkTests `relro_two_gcc_kept` | not measured |
| `q7-relro-with-common` | Target/X64/Link | relroCandidatesWith: a nonforeign common piece does not drop a range | Target/LinkTests `relro_const_common_dropped` | not measured |
| `q7-relro-with-owner` | Target/X64/Link | relroCandidatesWith: an input piece is classified by its own flag, not its component | Target/LinkTests `relro_placed_owner` | not measured |
| `q7-two-labels-twice` | Target/X64/Link | linkWith: a duplicate label that survives erasure is reported before erasure too | Target/LinkTests `two_labels_refused` | not measured |
| `m53-obj-comm-item` | Target/X64/Obj | itemsModel: a .comm item in a section has no model, so the object is refused | Target/ObjModelsTests `common_models_inline` | not measured |
| `m53-obj-common-label` | Target/X64/Obj | Object.Models: a common symbol may name a label in a section | Target/ObjModelsTests `common_label_rejected` | not measured |
| `m53-obj-common-align` | Target/X64/Obj | SymDef.FormModels: a common's alignment need not be the definition's | Target/ObjModelsTests `common_align_rejected` | not measured |
| `m53-obj-common-size` | Target/X64/Obj | SymDef.Models: a common's size need not be the definition's | Target/ObjModelsTests `common_size_rejected` | not measured |
| `m53-obj-form-mixed` | Target/X64/Obj | SymDef.FormModels: a regular definition may model a common symbol | Target/ObjModelsTests `form_regular_vs_comm` | not measured |

## The driver's refusals (issue #1171)

The driver refuses, before lowering, units its source scans find
outside what lean-cc supports (docs/TRUST.md, the driver's refusals):
constructs the pinned frontend translates differently from GCC or folds
without checking, or once did and the driver still refuses
conservatively (`CaseRange`, `AlignofComma`); attributes GCC honours
and the frontend discards (`PlacementAttr`, `NoreturnAttr`, `VisAttr`);
a second elaboration that fails closed when it cannot be completed
(`Overflow`); and function addresses that the code model or the link
cannot give their C meaning (`FnAddr`). Each mutation in the table
changes one scan so that a construct it refused gets through, except
`drv-folded-rem-compound`, `drv-fnaddr-direct-callee`,
`drv-fnaddr-static`, `drv-fnaddr-declared-only` and
`drv-fnaddr-link-defined`, which refuse what the scan accepted, and the
two that change the driver's choice of the frontend's diagnostics
rather than a scan: `drv-provenance-diag-fallback`, which lets a unit
the text's own lexing refuses through, and `drv-provenance-diag-dropped`,
which drops the diagnostics' columns in the file (leaving those in the
preprocessed text) and macro notes and the
refusal of a system header's escape used in the program. Each is
killed by the scan's case in tests/lean/DriverTests.lean (those two by
the diagnostic-selection case). The
function-address scans were tested through the driver's entry points
(tests/run.sh, tests/driver/frozen-ast.sh, the differential harness),
but no Lean declaration tested them directly, so `fn_addr_scans` was
added for their mutations. The table's mutations were registered
and run once on the PR that added this section, except
`drv-fnaddr-inline-only` and `drv-fnaddr-unbound`, added with PR #1336
and run there, `drv-delimited-ucn-operand`, added with the
lean-c-frontend bump to `ec2bbf49` and run there, and
`drv-provenance-diag-fallback` and `drv-provenance-diag-dropped`, added
with the bump to `d52be3b9` and run there. The scans of `Driver/GnuFold.lean`
(`driver.alignof-function`, `driver.alignof-assign`, kept by #1135's
PR 2) have no registered mutation yet.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `drv-delimited-ucn-operand` | Driver/Frontend | delimitedUcnOperand?: a -D or -U operand with a delimited or named universal character name is not refused (a -U can leave the -D's macro defined) | tests/lean/DriverTests `delimited_ucn_operands` | not measured |
| `drv-provenance-diag-fallback` | Driver/Frontend | frontendSliceFull: the diagnostics with the text's provenance are taken even when only the text's own reject (a unit the text's own lexing refuses is accepted) | tests/lean/DriverTests `escape_diagnostics_provenance` | not measured |
| `drv-provenance-diag-dropped` | Driver/Frontend | frontendSliceFull: the diagnostics with the text's provenance are never taken (a macro-produced escape error is at its column in the preprocessed text, and a system header's escape used in the program is accepted) | tests/lean/DriverTests `escape_diagnostics_provenance` | not measured |
| `drv-case-range-ellipsis` | Driver/CaseRange | CaseRange.isRange: a `...` at depth 0 does not make a case label a GNU range | tests/lean/DriverTests `case_ranges` | not measured |
| `drv-bool-init-ident` | Driver/BoolInit | BoolInit.boolOk: an identifier is on the `_Bool` initialiser allowlist | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `drv-folded-rem-compound` | Driver/FoldedRem | FoldedRem.exprRems: a kept `%=` node is not recorded, so its token is refused as folded | tests/lean/DriverTests `folded_rems` | not measured |
| `drv-alignof-comma-group` | Driver/AlignofComma | AlignofComma.group: a comma inside the operand's parentheses is not found | tests/lean/DriverTests `alignof_comma_scan` | not measured |
| `drv-overflow-incomplete` | Driver/Overflow | Overflow.overflowIn: when the second pass reports no `const.overflow`, an error the first pass did not report counts as clean, not incomplete | tests/lean/DriverTests `overflow_fail_closed` | not measured |
| `drv-vol-designator-comma` | Driver/VolInit | VolInit.designatorAt: a designator after a `,` is not found, only one after a `{` | tests/lean/DriverTests `vol_designators` | not measured |
| `drv-placement-noinit` | Driver/PlacementAttr | PlacementAttr.refused?: a written `noinit` attribute is not refused (the table, and so the query refusal, unchanged) | tests/lean/DriverTests `placement_attrs` | not measured |
| `drv-noreturn-conflict-pure` | Driver/NoreturnAttr | NoreturnAttr.scan: a written `pure` attribute is not taken to conflict with `noreturn` (`conflicting`, and so the feature-query answers, unchanged) | tests/lean/DriverTests `noreturn_attrs` | not measured |
| `drv-noreturn-builtins` | Driver/NoreturnAttr | NoreturnAttr.builtinRefusals: a noreturn function named as a GCC built-in with a conflicting attribute is not refused | tests/lean/DriverTests `noreturn_builtins` | not measured |
| `drv-noreturn-shadow-any` | Driver/NoreturnAttr | NoreturnAttr.scan: when the unit lists any resolved position, an identifier of a function with the flag is taken as shadowed at any nonzero offset unique among the name's identifiers, not only at a listed one | tests/lean/DriverTests `noreturn_shadowed` | not measured |
| `drv-noreturn-shadow-offset0` | Driver/NoreturnAttr | NoreturnAttr.scan: the nonzero-offset requirement is dropped, so a listed position at offset 0 (unique among the name's identifiers) is taken as shadowed | tests/lean/DriverTests `noreturn_shadowed` | not measured |
| `drv-vis-gnu-spelling` | Driver/VisAttr | VisAttr.visEntry: the `__visibility__` spelling is not a visibility attribute | tests/lean/DriverTests `visibility_attr_guard` | not measured |
| `drv-fnaddr-direct-callee` | Driver/FnAddr | FnAddr.nodeAddrs: the callee of a direct call counts as an address taken | tests/lean/DriverTests `fn_addr_scans` | not measured |
| `drv-fnaddr-static` | Driver/FnAddr | FnAddr.externalFns: a static function counts as one with external linkage | tests/lean/DriverTests `fn_addr_scans` | not measured |
| `drv-fnaddr-declared-only` | Driver/FnAddr | FnAddr.externalFns: a function with external linkage that the unit defines counts as one it only declares | tests/lean/DriverTests `fn_addr_scans` | not measured |
| `drv-fnaddr-data` | Driver/FnAddr | FnAddr.addrSites: the address items of a defined global's flattened initialiser are not found (an automatic object's are, by the body walk) | tests/lean/DriverTests `fn_addr_scans` | not measured |
| `drv-fnaddr-link-defined` | Driver/FnAddr | FnAddr.linkNoPieRefusal: a function another unit of the link defines is still refused | tests/lean/DriverTests `fn_addr_scans` | not measured |
| `drv-fnaddr-inline-only` | Driver/FnAddr | FnAddr.definedFns: an inline definition alone, which emits no symbol, counts as a definition | tests/lean/DriverTests `fn_addr_scans` | not measured |
| `drv-fnaddr-unbound` | Driver/FnAddr | FnAddr.linkNoPieRefusal: a definition the image does not bind in the executable (bound) still counts | tests/lean/DriverTests `fn_addr_scans` | not measured |

## The trailing-array level (`Profile.flexArrays`, S2a of #1037)

The routes covered: the unit record and the AST record carry the level,
their copies must agree (`--check-ast-record`), a replayed unit is
compiled at its unit record's level, and a checked link or image refuses
kept C units at different levels; the explicit-source image check
(`--c-unit=`) compiles every source at its own command line's one level,
and the assembly-only `--emit-c-unit` compiles at level 0, its assembly
carrying no unit note
(docs/design/SUBOBJECT-PTR.md, section 3.8). The
link's level check (`CLinkCheck.flexLevelB`) is proved sound and used by
`wfCore_sound`, so a mutation dropping it is rejected by that proof
first; these mutate the record routes. Registered and run once on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `drv-flex-check-source` | Driver/AstRecord | AstRecord.checkSource: the AST record's trailing-array level need not be the object's unit record's | tests/lean/DriverTests `flex_record_levels` | not measured |
| `drv-flex-profile-missing` | Driver/AstRecord | AstRecord.profileJson: the profile has no trailing-array member, so a record's profile, which has one, is no profile profileOf? reads | tests/lean/DriverTests `flex_profile_record` | not measured |
| `drv-flex-replay-level` | Driver/CUnit | CUnit.replayDriverOptions: a separately compiled unit is replayed at level 0, not at its unit record's level | tests/lean/DriverTests `unit_records` | not measured |

## The intake's `va_arg` (varargs-defs PR 2)

The checks `Slice.checkVaUses` runs on each `va_arg` (`Slice.vaArgAt`:
the operand, `vaArgOperandOk`; the type, `vaArgTyMsg?`; and the
decision-72 refusal of a type naming a structure or union,
`CType.namesComp`, `slice.va-arg-comp`, and the completeness limit on a
list another function could write, `Expr.vaObj?`, `Stmt.vaEsc` and
`vaTainted`, `slice.va-arg-list`) and
`Typed`'s `vaArg` arms.
Registered and run once on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `va-arg-float-in` | Slice | vaArgTyMsg?: a va_arg of float is in the slice | LowerTests `va_arg_ty_msgs` | not measured |
| `va-arg-short-in` | Slice | vaArgTyMsg?: a va_arg of short is in the slice | LowerTests `va_arg_ty_msgs` | not measured |
| `va-arg-names-ptr` | Slice | CType.namesComp: a pointer to a structure names none | LowerTests `va_arg_names_comp` | not measured |
| `va-arg-names-fn` | Slice | CType.namesComp: a function type's parameters name none | LowerTests `va_arg_names_comp` | not measured |
| `va-arg-comp-unchecked` | Slice | vaArgAt: a va_arg type naming a structure or union is not refused | LowerTests `va_arg_at` | not measured |
| `va-arg-operand-volatile` | Slice | vaArgOperandOk: a pointer to a volatile va_list structure is in the slice | LowerTests `va_arg_at` | not measured |
| `va-arg-operand-any` | Slice | vaArgOperandOk: any pointer is a va_list operand | LowerTests `va_arg_at` | not measured |
| `va-arg-unchecked` | Slice | vaExpr: va_arg's checks are not run | LowerTests `va_arg_at` | not measured |
| `va-arg-typed-ty` | Typed | node': a va_arg of any integer type of the slice is typed | LowerTests `va_arg_typed` | not measured |
| `va-arg-typed-float` | Typed | nodeF: a va_arg of float is typed | LowerTests `va_arg_typed` | not measured |
| `va-arg-operand-unchecked` | Slice | checkNode: va_arg's operand is not checked as an expression | LowerTests `va_arg_operand_checked` | not measured |
| `va-arg-scoped` | Scoped | scN: the operand of a va_arg is not scoped | ScopeTests `scN_vaArg` | not measured |
| `va-arg-list-escape` | Slice | Expr.vaEsc: a va_list named outside va_start, va_end and va_arg does not escape | LowerTests `va_arg_list_esc` | not measured |
| `va-arg-list-operand` | Slice | vaArgAt: va_arg through any pointer to a va_list structure, not only an automatic list named directly | LowerTests `va_arg_at` | not measured |
| `va-arg-list-uses` | Slice | checkVaUses: a list va_arg reads may escape | LowerTests `va_arg_list_uses` | not measured |
| `va-arg-list-copy` | Slice | vaTainted: a va_copy from a list that escapes does not taint its destination | LowerTests `va_arg_list_copy` | not measured |
| `va-arg-list-copy-round` | Slice | vaTainted: one round, not the fixpoint | LowerTests `va_arg_list_copy` | not measured |
| `va-list-init-unchecked` | Slice | checkVaUses: an automatic va_list object with an initialiser is not refused (decision 72) | LowerTests `va_list_init` | not measured |
| `va-list-init-length` | Slice | Slice.vaListTy: an array of the va_list structure of any length is a va_list | LowerTests `va_list_init` (the two-structure array) | not measured |
| `va-list-init-unqual` | Slice | Slice.vaListTy: a const va_list is not a va_list (as vaListObjTy) | LowerTests `va_list_init` (the const list) | not measured |
| `va-list-init-any-ty` | Slice | Slice.vaListTy: no array of one va_list structure is a va_list | LowerTests `va_list_init` | not measured |
| `va-list-init-every-ty` | Slice | Slice.vaListTy: every array type is a va_list | LowerTests `va_list_init` (the int[2]) | not measured |

## The trailing-array level (`Profile.flexArrays`, S2a of #1037)

The routes covered: the unit record and the AST record carry the level,
their copies must agree (`--check-ast-record`), a replayed unit is
compiled at its unit record's level, and a checked link or image refuses
kept C units at different levels; the explicit-source image check
(`--c-unit=`) compiles every source at its own command line's one level,
and the assembly-only `--emit-c-unit` compiles at level 0, its assembly
carrying no unit note
(docs/design/SUBOBJECT-PTR.md, section 3.8). The
link's level check (`CLinkCheck.flexLevelB`) is proved sound and used by
`wfCore_sound`, so a mutation dropping it is rejected by that proof
first; these mutate the record routes. Registered and run once on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `drv-flex-check-source` | Driver/AstRecord | AstRecord.checkSource: the AST record's trailing-array level need not be the object's unit record's | tests/lean/DriverTests `flex_record_levels` | not measured |
| `drv-flex-profile-missing` | Driver/AstRecord | AstRecord.profileJson: the profile has no trailing-array member, so a record's profile, which has one, is no profile profileOf? reads | tests/lean/DriverTests `flex_profile_record` | not measured |
| `drv-flex-replay-level` | Driver/CUnit | CUnit.replayDriverOptions: a separately compiled unit is replayed at level 0, not at its unit record's level | tests/lean/DriverTests `unit_records` | not measured |

## Ledger 188 H a, part A1: the pair classifier for slice.union-unseq

The pair classifier of `VerifiedCCSpec/Frontend/UnionAdmit.lean`
(#1228). The classifier is proved sound (`classify_sound`) and the
enumeration's coverage is proved (`covers_sib`, `covers_own`); three
mutations change the designation extraction, whose link to the semantics
(A2) and to provenance (A3) is still to be proved, and one changes the
coverage guard. Each is killed by its named test in
tests/lean/UnionAdmitTests.lean. Registered and run on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ua-ptr-root-ws` | Frontend/UnionAdmit | ptrRootOk: an automatic pointer the full expression writes is a ptr root | tests/lean/UnionAdmitTests `ua_unresolved` | not measured |
| `ua-named-unreached` | Frontend/UnionAdmit | Expr.desigPath: an automatic object whose address is taken is unreached | tests/lean/UnionAdmitTests `ua_unresolved` | not measured |
| `ua-written-locals` | Frontend/UnionAdmit | Expr.writtenLocals: an increment or assignment of a named automatic object is not a write of it | tests/lean/UnionAdmitTests `ua_unresolved` | not measured |
| `ua-covered-bitfield` | Frontend/UnionAdmit | coveredNode: a bit-field designator is covered | tests/lean/UnionAdmitTests `ua_covered` | not measured |

## Foreign components' external names

`Component.extSyms`, metadata on the non-local names a foreign
component's objects name and do not define, whose foreign values no
current correctness statement uses (it is for the planned joint
statement of an executable with `libc.so`). Two mutations change its
readers (`ImageCommons.inputExtSyms` at the evidence components of
`modelCommons`, `ImageCheck.imageExtSyms`) and one the check of an
evidence component's names against its input (`extSymsProblems`). Each
is killed by its named test in VerifiedCC/Target/ImageCommonsTests.lean.
Registered and run on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `ic-extsyms-reader-empty` | Target/ImageCommons | modelCommons: an evidence component lists no external names, not its input's | ImageCommonsTests `extSyms_read` | not measured |
| `ic-extsyms-unchecked` | Target/ImageCommons | extSymsProblems: a component's external names are not compared with its input's | ImageCommonsTests `extSyms_checked` | not measured |
| `ic-extsyms-image-ours` | Target/ImageCheck | imageExtSyms: a relocation in our pieces counts as a foreign reference | ImageCommonsTests `extSyms_read` | not measured |

## Atomics A5-2: `Typed`'s `atom` flag (docs/design/ATOMICS.md)

The arms of `Typed.node'` at `atom := true` (the value forms of the
atomic load, store, exchange, integer read-modify-write and the fences)
and their helpers (`atomTyOf`, `atomArithOp`, `atomConv`, `atomWidthOk`,
`atomView`). Each mutation is killed by its named test in
tests/lean/AtomTypedTests.lean, which imports no proof. Registered and
run on the PR. Not registered, as equivalent mutants: dropping
`!qIsBool ct` from the read-modify-write arm (`arithOk` already refuses a
`_Bool` computation type), and `C.atomicAccessOf` for
`C.atomicAccessNV` in `atomTyOf` (`QualType.slice?` of the object's
type, which keeps its qualifiers, already refuses a volatile object).
The threading of the flag changed the text of 23 earlier Typed mutations
(`typed1-*`, `m4*`, `agg-b-typed-*`, `m4-ovf-typed-mul-untyped`); their
hunks carry the new column, with the same change.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `a52-load-order` | Frontend/Typed | an atomic load with a store order (release, acq_rel) is typed | tests/lean/AtomTypedTests `atom_orders` | not measured |
| `a52-load-result` | Frontend/Typed | an atomic load's type need not be its object's non-atomic type | tests/lean/AtomTypedTests `atom_results` | not measured |
| `a52-load-buffer` | Frontend/Typed | the buffer form of an atomic load is typed | tests/lean/AtomTypedTests `atom_buffer_refused` | not measured |
| `a52-load-flag` | Frontend/Typed | an atomic load is typed at atom := false | tests/lean/AtomTypedTests `atom_false_refused` | not measured |
| `a52-store-order` | Frontend/Typed | an atomic store with a load order (consume, acquire, acq_rel) is typed | tests/lean/AtomTypedTests `atom_orders` | not measured |
| `a52-store-val` | Frontend/Typed | an atomic store's value need not be of the object's non-atomic type | tests/lean/AtomTypedTests `atom_results` | not measured |
| `a52-xchg-result` | Frontend/Typed | an atomic exchange's type need not be its object's non-atomic type | tests/lean/AtomTypedTests `atom_results` | not measured |
| `a52-rmw-bool` | Frontend/Typed | an atomic read-modify-write of a _Bool object is typed | tests/lean/AtomTypedTests `atom_rmw_shape` | not measured |
| `a52-rmw-op` | Frontend/Typed | atomArithOp: a multiplication has a locked read-modify-write | tests/lean/AtomTypedTests `atom_rmw_shape` | not measured |
| `a52-width-flip` | Frontend/Typed | atomWidthOk: the computation type may be narrower than the object's type, not wider | tests/lean/AtomTypedTests `atom_rmw_shape` | not measured |
| `a52-width-drop` | Frontend/Typed | an atomic read-modify-write's computation type may be narrower than the object's type | tests/lean/AtomTypedTests `atom_rmw_shape` | not measured |
| `a52-conv-drop` | Frontend/Typed | an atomic read-modify-write's conversions are unchecked | tests/lean/AtomTypedTests `atom_rmw_shape` | not measured |
| `a52-conv-from` | Frontend/Typed | atomConv: the conversion back from the computation type may be any | tests/lean/AtomTypedTests `atom_rmw_shape` | not measured |
| `a52-fence-type` | Frontend/Typed | a fence of any type is typed | tests/lean/AtomTypedTests `atom_results` | not measured |
| `a52-init-view` | Frontend/Typed | atomView: an _Atomic subobject is initialised at its atomic type, which has no slice type | tests/lean/AtomTypedTests `atom_init_typed` | not measured |
| `a52-init-vol-drop` | Frontend/Typed | atomVolInit: no subobject is a volatile atomic one, so its store is typed at its base type | tests/lean/AtomTypedTests `atom_init_volatile_refused` | not measured |
| `a52-init-vol-above` | Frontend/Typed | atomVolInit: an enclosing volatile object is not looked at (`C.volAbove`) | tests/lean/AtomTypedTests `atom_init_volatile_refused` | not measured |

## Quake Q5 PR 4a: the intake admits memory-result definitions

`Slice.retMemDefOk` admits a definition whose structure result is
returned in memory, `checkStmt` its `return x;` only in such a
definition (`memRes`), and `Bounds` counts the result's address among
its INTEGER parameters. Two mutations drop conjuncts of the admission
(`copyOk`, `retInMem`) and one its qualifier check; one drops the guard
of the return, two the count. Each is killed by its named test in
tests/lean/IntakeTests.lean. Registered and run on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `q5-retmem-guard` | Frontend/Slice | checkStmt: return x; of a structure admitted outside a retMemDefOk definition | IntakeTests `retmem_return_guard` | not measured |
| `q5-retmem-copyok` | Frontend/Slice | retMemDefOk: the result need not be one copyOk admits | IntakeTests `retmem_admission` | not measured |
| `q5-retmem-retinmem` | Frontend/Slice | retMemDefOk: a structure result returned in registers that copyOk admits passes the predicate, so its result and return are not checked (its independent slice.abi refusal stays) | IntakeTests `retmem_return_guard` | not measured |
| `q5-retmem-quals` | Frontend/Slice | retMemDefOk: a result with a recorded qualifier passes | IntakeTests `retmem_quals` | not measured |
| `q5-bounds-hidden` | Frontend/Bounds | tooMany: the result's address not counted | IntakeTests `retmem_bounds_hidden` | not measured |
| `q5-bounds-hidden-def` | Frontend/Bounds | check: a memory-result definition passes no hidden parameter | IntakeTests `retmem_bounds_hidden` | not measured |

## Bit-fields BF-3: `Typed`'s `bf` flag

The arms of `Typed.node'` at `bf := true` (the lvalue conversion and
assignment, at both `vla`, the compound assignment and `++`/`--` of a
bit-field designator) and their helpers (`bfLvalue`, `bfMemberOk`).
Each mutation is killed by its named test in
tests/lean/BfTypedTests.lean, which imports no proof. Registered and
run on the PR. The `bf3-flag-*` mutations admit a bit-field at
`bf := false`; `bf3-pin` unpins `check`; the `-lt` ones move a bound
by one. The threading of the
flag changed the text of 37 earlier Typed mutations (`typed1-*`,
`typed-vol-*`, `vla-typed-bound-expr-obj`, `m4*`, `agg-b-typed-*`,
`ei-*`, `a52-*`); their hunks carry the new argument, with the same
change, and a hunk that now occurs in both the `bf := false` and the
`bf := true` arm of a node is applied to both.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `bf3-flag-load` | Frontend/Typed | the lvalue conversion of a bit-field is typed at bf := false | BfTypedTests `bf_load_typed` | not measured |
| `bf3-flag-store` | Frontend/Typed | the assignment of a bit-field is typed at bf := false | BfTypedTests `bf_store_typed` | not measured |
| `bf3-flag-compound` | Frontend/Typed | the compound assignment of a bit-field is typed at bf := false | BfTypedTests `bf_rmw_typed` | not measured |
| `bf3-load` | Frontend/Typed | the lvalue conversion of a bit-field is not typed at bf := true | BfTypedTests `bf_load_typed` | not measured |
| `bf3-load-vla` | Frontend/Typed | the lvalue conversion of a bit-field is not typed at bf := true, vla := true | BfTypedTests `bf_load_typed` | not measured |
| `bf3-store` | Frontend/Typed | the assignment of a bit-field is not typed at bf := true | BfTypedTests `bf_store_typed` | not measured |
| `bf3-store-vla` | Frontend/Typed | the assignment of a bit-field is not typed at bf := true, vla := true | BfTypedTests `bf_store_typed` | not measured |
| `bf3-compound` | Frontend/Typed | the compound assignment of a bit-field is not typed at bf := true | BfTypedTests `bf_rmw_typed` | not measured |
| `bf3-incdec` | Frontend/Typed | the increment or decrement of a bit-field is not typed at bf := true | BfTypedTests `bf_rmw_typed` | not measured |
| `bf3-lv-designator` | Frontend/Typed | bfLvalue: the object need not be a designator (lvalue) | BfTypedTests `bf_lvalue_shape` | not measured |
| `bf3-lv-cat` | Frontend/Typed | bfLvalue: a bit-field of a structure value (an rvalue) is typed | BfTypedTests `bf_lvalue_shape` | not measured |
| `bf3-lv-comp` | Frontend/Typed | bfLvalue: the object need not be of the structure the node names | BfTypedTests `bf_lvalue_shape` | not measured |
| `bf3-lv-volobj` | Frontend/Typed | bfLvalue: a bit-field of a volatile object is typed | BfTypedTests `bf_lvalue_shape` | not measured |
| `bf3-lv-volty` | Frontend/Typed | bfLvalue: a bit-field of a volatile type is typed | BfTypedTests `bf_lvalue_shape` | not measured |
| `bf3-lv-member` | Frontend/Typed | bfLvalue: the member need not be a bit-field of the slice (bfMemberOk) | BfTypedTests `bf_lvalue_shape` | not measured |
| `bf3-m-ty` | Frontend/Typed | bfMemberOk: the node's type need not be the field's | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-kind` | Frontend/Typed | bfMemberOk: a bit-field of a 128-bit type is typed | BfTypedTests `bf_member_types` | not measured |
| `bf3-m-bool` | Frontend/Typed | bfMemberOk: a _Bool bit-field is typed | BfTypedTests `bf_member_types` | not measured |
| `bf3-m-width0` | Frontend/Typed | bfMemberOk: a bit-field of width 0 is typed | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-wide` | Frontend/Typed | bfMemberOk: a bit-field may be wider than its type | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-wide-lt` | Frontend/Typed | bfMemberOk: a bit-field as wide as its type is refused | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-signed` | Frontend/Typed | bfMemberOk: a bit-field's signedness need not be its type's | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-cover` | Frontend/Typed | bfMemberOk: a bit-field may cover more than 8 bytes | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-cover-lt` | Frontend/Typed | bfMemberOk: a bit-field covering 8 bytes is refused | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-end` | Frontend/Typed | bfMemberOk: a bit-field may extend past the end of its structure | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-end-lt` | Frontend/Typed | bfMemberOk: a bit-field ending at its structure's last byte is refused | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-offset` | Frontend/Typed | bfMemberOk: a bit-field at an offset of 2 ^ 62 or more is typed | BfTypedTests `bf_member_layout` | not measured |
| `bf3-m-layout` | Frontend/Typed | bfMemberOk: a member with no bit-field layout passes | BfTypedTests `bf_member_types` | not measured |
| `bf3-flag-load-vla` | Frontend/Typed | the lvalue conversion of a bit-field is typed at bf := false, vla := true | BfTypedTests `bf_load_typed` | not measured |
| `bf3-flag-store-vla` | Frontend/Typed | the assignment of a bit-field is typed at bf := false, vla := true | BfTypedTests `bf_store_typed` | not measured |
| `bf3-flag-incdec` | Frontend/Typed | the increment or decrement of a bit-field is typed at bf := false | BfTypedTests `bf_rmw_typed` | not measured |
| `bf3-pin` | Frontend/Typed | check: bf := true | BfTypedTests `bf_check_pinned` | not measured |

## Enums E5b: enumerated values through `...` (docs/design/ENUMS.md 3.7)

| id | file | mutation | test | result |
|---|---|---|---|---|
| `e5b-vaty-enum` | C/Varargs | vaTy: a complete enumerated type is left as itself | SemTestsVarargs `enum_va_paths` | killed |
| `e5b-inslice-vaty` | C/Expr | NodeInSlice: a va_arg is classed at its own type | SemTestsVarargs `enum_va_paths` | killed |
| `e5b-reg-vaty` | C/Expr | Red.vaArgReg: vaTy dropped | SemTestsVarargs `va_arg_enum_env_area` | killed |
| `e5b-ovf-vaty` | C/Expr | Red.vaArgOvf: vaTy dropped | SemTestsVarargs `va_arg_enum_env_no_reg` | killed |
| `e5b-entry-vaty` | C/Step | CallStep.internalVa: named parameters placed at their own types | SemTestsVarargs `call_va_frame` | killed |
| `e5b-callout-vaty` | C/Step | VaCallOut: named parameters placed at their own types | Progress/Expr `not_vaCallOut` (a proof) | killed |
| `e5b-msgin-enum` | Frontend/Slice | vaArgTyMsgIn?: every enumerated va_arg refused | IntakeTests `ei_enum_va_arg_admitted` | killed |
| `e5b-msgin-promoted` | Frontend/Slice | vaArgTyMsgIn?: a promoted compatible type admitted | IntakeTests `ei_enum_va_arg_promoted_refused` | killed |

## Milestone 11, D2e0: the line rows and their read-back

The line rows of a compiled unit (`VerifiedCCSpec/Target/X64/LineRows.lean`)
and the driver's check that the debug sections carry them
(`Driver/DebugRead.lean`, docs/TRUST.md, *The line rows read back*).
Six mutations change the model rows, their section or the lookup.
Thirty-eight change the
decoder or the verdict: an opcode's arithmetic, the file entries and
directory 0 GNU `as` writes, a refusal of what the producer never
writes, a relocation check, or one of the comparisons and ownership
rules.
Each is killed by its named test in VerifiedCC/Target/LineRowsTests.lean
or tests/lean/DriverTests.lean. Registered and run on the PR.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lr-loc-offset` | Target/X64/LineRows | rowsOf: a row at the offset after its instruction's start | LineRowsTests `rows_offsets` | not measured |
| `lr-loc-any` | Target/X64/LineRows | rowsOf: a .loc not directly before an instruction is a row all the same | LineRowsTests `rows_label_between` | not measured |
| `lr-at-end` | Target/X64/LineRows | rowAt: the last row's range includes the code's end | LineRowsTests `at_end` | not measured |
| `lr-at-exact` | Target/X64/LineRows | rowAt: only a row's own offset has it | LineRowsTests `at_between` | not measured |
| `lr-text-first` | Target/X64/LineRows | sectionsRows: the first of two .text sections taken for the code | LineRowsTests `text_two` | not measured |
| `lr-pos-index` | Target/X64/LineRows | Row.pos: file numbers from 0, not 1 | LineRowsTests `pos_named` | not measured |
| `dr-special-base` | Driver/DebugRead | lineProg: a special opcode's line step without the line base | DriverTests `lineprog_versions` | not measured |
| `dr-const-add-pc` | Driver/DebugRead | lineProg: DW_LNS_const_add_pc advances by the adjusted opcode 255, not its address step | DriverTests `lineprog_versions` | not measured |
| `dr-split-dirbase` | Driver/DebugRead | asFileEnt: a directory part matched against the compilation directory as recorded, its trailing / kept | DriverTests `as_file_ent` | not measured |
| `dr-split-empty` | Driver/DebugRead | asFileEnt: a name whose directory part is empty (/a.c) split all the same | DriverTests `as_file_ent` | not measured |
| `dr-split-v4` | Driver/DebugRead | asFileEnt: the compilation directory's names in directory 0 under DWARF 4 too | DriverTests `as_file_ent` | not measured |
| `dr-dir0-raw` | Driver/DebugRead | asDir0: the compilation directory as recorded, its trailing / kept | DriverTests `linerows_paths` | not measured |
| `dr-negate-stmt` | Driver/DebugRead | lineProg: DW_LNS_negate_stmt read (ignored) instead of refused | DriverTests `lineprog_refusals` | not measured |
| `dr-stdlens` | Driver/DebugRead | lineProg: nonstandard standard_opcode_lengths accepted | DriverTests `lineprog_refusals` | not measured |
| `dr-unrelocated` | Driver/DebugRead | lineProg: an unrelocated DW_LNE_set_address accepted in a relocatable object | DriverTests `lineprog_relocs` | not measured |
| `dr-end-unchecked` | Driver/DebugRead | linesProblem: the sequence's end not compared with the code's end | DriverTests `linerows_verdict` | not measured |
| `dr-file-unchecked` | Driver/DebugRead | linesProblem: the file table's names not compared | DriverTests `linerows_verdict` | not measured |
| `dr-anchor-count` | Driver/DebugRead | verdict: any number of symbols of the code's label accepted | DriverTests `linerows_verdict` | not measured |
| `dr-cover` | Driver/DebugRead | verdict: a placement of a unit's code without a line table accepted | DriverTests `linerows_copies` | not measured |
| `dr-dir0` | Driver/DebugRead | linesProblem: DWARF 5's directory 0 not compared with the compilation directory | DriverTests `linerows_verdict` | not measured |
| `dr-seq-start` | Driver/DebugRead | lineProg: a sequence need not begin with DW_LNE_set_address | DriverTests `lineprog_refusals` | not measured |
| `dr-pin-base` | Driver/DebugRead | lineProg: any line base and line range accepted | DriverTests `lineprog_refusals` | not measured |
| `dr-file-time` | Driver/DebugRead | lineProg: a DWARF 2 to 4 file entry's time and size not checked | DriverTests `lineprog_refusals` | not measured |
| `dr-reloc-unused` | Driver/DebugRead | lineProg: a relocation of a field the reader does not relocate accepted | DriverTests `lineprog_relocs` | not measured |
| `dr-reloc-span` | Driver/DebugRead | lineProg: only relocations starting in the unit accounted (a write from before it reaching in accepted) | DriverTests `lineprog_relocs_span` | not measured |
| `dr-scan-strict` | Driver/DebugRead | scanAddr: the strict relocation rules in the scan (another producer's function-symbol relocation refused) | DriverTests `linerows_ownership` | not measured |
| `dr-scan-zero` | Driver/DebugRead | scanAddr: an explicit address 0 in an image is code (GNU ld's discarded sequences taken for ours) | DriverTests `linerows_ownership` | not measured |
| `dr-two-text` | Driver/DebugRead | verdict: a relocatable object with two sections named .text accepted | DriverTests `linerows_ownership` | not measured |
| `dr-hdr-bound` | Driver/DebugRead | lineHdr: the header's fields read past its header_length | DriverTests `lineprog_header` | not measured |
| `dr-scan-setaddr` | Driver/DebugRead | lineRanges: an explicit DW_LNE_set_address target not an address of its sequence (a table set to our code with its rows past it unseen) | DriverTests `linerows_ownership` | not measured |
| `dr-touch-end` | Driver/DebugRead | lineRanges: a row's or explicit address's byte not counted (a row at the code's start escapes the range) | DriverTests `linerows_ownership` | not measured |
| `dr-first-file` | Driver/DebugRead | lineProg: a DW_LNS_set_file before DW_LNE_set_address refused (GNU as's first row in file 2) | DriverTests `linerows_first_file` | not measured |
| `dr-first-file-once` | Driver/DebugRead | lineProg: any number of DW_LNS_set_file before DW_LNE_set_address accepted | DriverTests `linerows_first_file` | not measured |
| `dr-dangling-file` | Driver/DebugRead | lineProg: a DW_LNS_set_file after the last sequence accepted | DriverTests `linerows_first_file` | not measured |
| `dr-touch-empty` | Driver/DebugRead | verdict: an empty sequence range (only its end) inside the code touches it | DriverTests `linerows_ownership` | not measured |
| `dr-op-overrun` | Driver/DebugRead | lineProg: no refusal of an opcode whose operand runs past the unit's end (only the later unit-length refusal) | DriverTests `lineprog_header` | not measured |
| `dr-set-column` | Driver/DebugRead | lineProg: DW_LNS_set_column read (its operand skipped) instead of refused | DriverTests `lineprog_refusals` | not measured |
| `dr-scan-maxops` | Driver/DebugRead | lineRanges: more than one operation per instruction scanned with one's arithmetic | DriverTests `lineprog_header` | not measured |
| `dr-empty-forms` | Driver/DebugRead | lineProg: the file format's index form unchecked when the file table is empty | DriverTests `lineprog_header` | not measured |
| `dr-second-claim` | Driver/DebugRead | verdict: a second line table for code already covered accepted | DriverTests `linerows_copies` | not measured |
| `dr-scan-start` | Driver/DebugRead | lineRanges: the address register's initial 0 unknown in a linked file | DriverTests `linerows_copies` | not measured |
| `dr-placements-distinct` | Driver/DebugRead | verdict: two placements of lean-cc code at one address accepted | DriverTests `linerows_copies` | not measured |
| `dr-touch` | Driver/DebugRead | verdict: only a table starting at a placement touches the code | DriverTests `linerows_copies` | not measured |
| `dr-root-reloc` | Driver/DebugRead | fieldAt: a relocatable object's root entry read with an unrelocated offset into another debug section (issue #1662) | DriverTests `root_relocs` | not measured |
