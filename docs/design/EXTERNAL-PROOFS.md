# External proofs of this repository's statements

A statement of `scripts/main-statements.txt` may be proved in another
repository (ledger 208: the nauty theorems). This repository still owns
the statement: its text, its review and its dependency listing
(`tests/statement-deps/`). The other repository depends on this one at a
pinned commit and proves the statement constant itself. This repository
records the proof, checks it, and the tracker page shows it with a
status. It never depends on the other repository.

The statement must be a definition of a closed `Prop` (no parameters)
whose listing elides no body: a statement with an elided function (in
`tests/statement-deps/elided.txt`) is about whatever that function is, so
a later body could change its truth with its listing unchanged.

## Data

- `scripts/main-external.txt` registers the statements with a theorem in
  another repository, as `MODULE NAME` lines. Registration claims
  nothing: only a current check does (*The page*). `scripts/check-axioms.sh` cross-checks it with the
  other lists:
  - each entry is a statement of `main-statements.txt`, so it has a
    golden file;
  - no entry is proved here (`main-proved.txt`) or listed as unproved
    (`main-unproved.txt`);
  - every statement is proved here, unproved, or registered as external.
- `scripts/tracker/externals.toml` (trusted: it is what the page claims)
  has one `[[external]]` row per statement listed in `main-external.txt`.
  Each row gives the statement and its module, a summary, the programs
  whose pages show it, the repository (`https://github.com/OWNER/NAME`),
  the commit (40 lower-case hex digits, never a branch), the theorem, its
  module, its file (the module's path from the repository's root, the only
  layout accepted) and the licence (an SPDX identifier of a fixed list).
  A statement that elides a body is refused. `scripts/tracker/externalrows.py` checks the
  table, and check-axioms runs it (`--check`).
- `scripts/tracker/externals-results.json` holds at most one check
  record per row. external-check.py writes it, and the PR that records a
  check commits it. A record holds:
  - what was checked: the repository, commit, theorem, its module and
    file, the statement and its module (a record of other values than the
    row's is no record of it);
  - the lvcc commit it pins, the toolchain and the UTC time (a check that
    failed early may have no pin or toolchain);
  - `proved` or `failed` with the reason;
  - the axioms;
  - the SHA-256 of the statement's dependency listing in the checked build;
  - whether a full kernel recheck ran (`kernel_rechecked`, false for now;
    the probe's replay of the repository's own declarations, step 5, is
    not one).

## The check: `python3 -I scripts/tracker/external-check.py NAME`

It runs locally, or in an opt-in job, never on the merge path, with
scratch under `/var/tmp` (a scratch directory under `/tmp`, which is RAM
on the shared host, is refused); each step's output is spooled in the
scratch directory and only its last 4 MiB kept. In order:

1. It validates the row.
2. It clones the repository and checks out the commit.
3. It checks the configuration and the pin:
   - the repository has a `lakefile.toml` and no `lakefile.lean`, which
     Lake would read first and run, and no `.lake`; the `lakefile.toml`,
     parsed, sets no `srcDir`, `buildDir`, `packagesDir` or `leanLibDir`
     at any level, no `enableArtifactCache` and not `restoreAllArtifacts =
     false`; the commit has no git submodules;
   - `lake-manifest.json` keeps its packages in `.lake/packages`, has
     only git packages (a path package, in place or copied under
     `.lake/packages`, has a configuration of its own and is out of the
     reset between the builds) and has exactly one package at this
     repository's URL, at commit Y;
   - Y is an ancestor of the canonical repository's `main`, read with `git
     ls-remote` from its URL (not a fork's, and not a stale remote-tracking
     ref), which this clone must have. This clone may be behind, so
     a pin it does not have or not on its main, a shallow clone, or a
     missing ref, is the checker's trouble, not a refusal (fetch and check
     again; a pin never merged stays unchecked);
   - the manifest pins lvcc with lvcc's `lakefile.toml`, named explicitly,
     and each of lvcc's own dependencies as lvcc's manifest at Y does (type,
     URL, revision, `subDir`, configuration, an omitted one being Lake's
     default `lakefile`: Lake lets the repository supersede one, and the
     probe takes what lvcc's modules import as lvcc's), and every package at
     a commit id (a tag or branch could move under the same commit);
   - git does not rewrite the row's or lvcc's URL (`insteadOf`); a rewrite
     is the checker's trouble;
   - the repository's `lean-toolchain` is Y's, and this checkout's (its
     probe and listing scripts run in the build; another toolchain is the
     checker's trouble);
   - the row's `theorem_file` is a regular file of the commit, and the
     source Lake resolves for the theorem's module (`lake query
     +MODULE:lean`).
4. It runs `lake build +THEOREM_MODULE` with that toolchain's own `lake`
   (resolved through elan, whatever toolchain override the environment
   has), with the Lake artifact cache and its artifacts restored, in an
   environment reduced to `ENV_KEEP` (no `GIT_*`, `ELAN_TOOLCHAIN` or
   other variables of the caller), with `LEAN_NUM_THREADS` at most 8
   (the checker's `-j`), with a `HOME` of the check's own and no global
   or system git configuration, attributes or template
   (`GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`,
   `GIT_ATTR_NOSYSTEM=1`, an empty `GIT_TEMPLATE_DIR`; elan's home and Lake's cache stay the
   caller's), and also git's `core.autocrlf` off, `core.eol` LF and
   `core.ignoreStat` off: the host's git configuration neither converts
   the checkouts nor hides a change. That first build only
   restores the dependencies' artifacts into their build directories;
   its outcome is no verdict. Lake traces only a module's source and its
   imports, so a cached artifact of the repository's can be another
   commit's, whose elaboration read a file that has changed since. The
   checkout is then reset to the commit and cleaned (no file of the first
   build left but the dependencies' checkouts under `.lake/packages`, each
   reset to its manifest pin and cleaned but its own `.lake/build`), and
   the verdict's build, with a `TMPDIR` and `HOME` of its own, elaborates the
   repository's own modules afresh: its build directory removed, the artifact cache off,
   the dependencies' up to date. A failure counts as the proof's only for
   a deterministic source error: a Lean diagnostic at a source position
   (the import header's parser's too, from `lake query`), Lake's refusal
   of an import, or an import cycle, and no host error. Every Lean I/O
   error (`(error code: N)`, at a source position too) is the host's, as
   the errno cannot tell a missing committed file from a missing
   executable, and so are an end of file, a helper process that failed
   and a Lean child killed by a signal; anything else
   is the checker's trouble too. It then checks that the repository is still at
   the commit with its tracked files unchanged, and that the dependency's
   checkout under `.lake/packages` is still exactly Y.
5. It runs `scripts/ExternalProbe.lean`, given the artifacts Lake
   resolved for the theorem's module and each module it imports,
   transitively, private imports included (the import artifacts of `lake
   query +M:setup`, with no name resolved again, and `+M:importAllArts`
   for the module itself; a theorem module of the module system is
   refused): the probe
   imports the constants from exactly those, and the toolchain's modules
   from the toolchain, and runs no initializer. It checks that:
   - the theorem's module is the repository's own build's;
   - the theorem's type is exactly the statement constant (not its
     unfolding, and no hypothesis), the test `CheckStatementType.lean`
     applies to a `Prop` statement;
   - the statement is a definition of a `Prop`, with no universe
     parameters, of the named module;
   - that module's `.olean` is the dependency's;
   - the kernel accepts, again, every declaration the theorem depends on
     outside lvcc's modules, what they import, and the toolchain's
     (`Lean.Kernel.Environment.replay`, onto an environment of those
     only). A build can skip the kernel's check (`debug.skipKernelTC`, in
     the source or in the Lake configuration, or an artifact restored
     from a build that did); lvcc's own modules are built at Y with lvcc's
     configuration;
   - every module lvcc's modules import, but the toolchain's, comes from
     lvcc's checkout or a checkout of one of lvcc's pinned dependencies,
     not from another package that supplies a module of the same name (a
     package may supply a module of the toolchain's, `Std.X`, which Lake
     then resolves lvcc's import to); and every module under a root the
     toolchain has (`Init`, `Std`, `Lean`, `Lake`) comes from the
     toolchain, even from a dependency lvcc pins, as step 6 reads those
     modules from the toolchain;
   - the theorem's axioms are within `propext`, `Classical.choice` and
     `Quot.sound`.
6. It runs this checkout's `scripts/StatementDeps.lean` (with no elision:
   the statement elides nothing) on the same artifacts, the
   repository's own build's left out, linked into one search-path
   directory, and records the SHA-256 of the statement's listing. Then
   both checkouts are checked again as after the build.

A refusal in steps 2 to 6 is recorded as `failed` (exit 1). A bad row, or
trouble on the checker's side (a clone or fetch that fails, any step that
times out or is ended by a signal, a build that fails with no source
error, such as on a full disk, missing history, another toolchain, a local I/O
error), records nothing and leaves the records as they were
(exit 2). Records are merged under a lock, so concurrent checks of
different rows keep each other's. Only a check of the registry's own
rows and lists, against `origin/main`, writes the registry's own records
file.

The check's host premises (the checker does not test them): Linux, the
scratch directory and the checkouts on a local filesystem, a writable
scratch directory, and no `LD_PRELOAD` or similar loader injection. More
generally, what the host's administrator controls is a premise: files under
`/etc`, the system's git configuration, templates and attributes, the
environment beyond `ENV_KEEP`, the kernel, the filesystem and `LD_*`
settings. The check runs on our own machine, against repositories we would
build anyway; it guards against what the checked repository, its proofs and
its dependencies can do.
lvcc's own manifest has only git packages: a path package there would make
every check refuse, as a manifest's path packages are refused.
The host's Lake artifact cache, filled by our own builds, is trusted for
lvcc and its pinned dependencies, like the toolchain (lvcc's own merge gates
trust it the same way). The external repository's modules are never taken
from the cache in the verdict's build, so the premise covers only lvcc and
its pinned dependencies.

## The page

`generate.py` shows each row on its programs' pages, and in the index's
Theorem column for a program that compiles. The status is decided at
generation, in this order:
1. **unchecked**: there is no record, or the record is of other values
   (repository, commit, theorem, module, file, statement) than the row's;
2. **failed**: the record's verdict was `failed`;
3. otherwise the record is compared with the golden file
   `tests/statement-deps/STATEMENT.txt` as committed at the page's
   published revision (the results' commit). The generating checkout must
   be at that revision, with the file on disk its committed one;
   otherwise the record is **unchecked**, with that reason. Then:
   - **stale**: there is no golden file at that revision, or the record's
     listing digest differs from its (the statement's closure changed
     after the pin, or the listing's format did);
   - **current**: the digests match, so the proof is of the statement as
     the published revision states it.

Only **current** counts as proved, and the page calls it "checked
externally by the tracker", never just "proved". Stale, failed and
unchecked theorems count as unproved, in the status chip and in the
index's totals (`externalrows.counts`). The index counts external
theorems apart from this repository's own proofs.

Times are shown in Sydney time (AEDT or AEST), or in UTC, labelled, on a
host without time zone data.

## What is trusted, and what is not

The following are trusted:
- the statement and its listing, as before;
- `main-external.txt` and `check-axioms.sh`'s cross-check of it;
- `externals.toml`, `externalrows.py`, `external-check.py`,
  `ExternalProbe.lean` and the records;
- Lean's kernel, as it ran in the probe's replay, and as it ran in lvcc's
  and the toolchain's builds for their declarations.

The external repository's code is not trusted for what it proves.
Building it does run its code, though: elaboration can do anything a
program can. So the check guards against honest mistakes and drift:
- a weaker or unfolded statement;
- a `sorry` or a new axiom;
- an unpinned or diverged lvcc;
- a statement changed since the proof.

It does not guard against a hostile repository: its build could attack
the machine, or forge the results the check reads (the artifacts, the
axioms, the listing). Run it only on repositories you would build anyway.

The following are not done yet:
- a full kernel recheck of the external environment (`leanexport` and
  `leanchecker`, as `scripts/kernel-check.sh` does for the main theorems),
  lvcc's and the toolchain's declarations included;
- a theorem module of the module system (`module`): refused, as no
  statement of this repository is a module of it, so a theorem of one
  could not import it anyway;
- fresh elaboration of the repository's other dependencies (not lvcc's):
  their artifacts may come from the artifact cache, so a dependency whose
  modules read a file Lake does not trace is as cached (rebuilding them
  for each check would rebuild, say, Mathlib);
- a `theorems.toml` row proved externally;
- a staleness budget that raises a ledger item.

## Tests

`tests/externals_test.py` (tracker area) covers the table's rules, the
records' rules, the status, the page's rendering, counts and provenance
(current only for the committed listing of the published revision), and
the checker against local fixture repositories, fetched from local git
repositories with the pinned toolchain already installed (nothing from
the network). The fixtures' lvcc stand-in has a hyphenated package name
(`«lvcc-fx»` in the manifest), and its statement module imports another
of its modules:
- accepted proofs: one using no axiom, one using `Classical.choice`, one
  through the repository's own inductive type and lemmas, one whose
  module shares its root with the statement's (`Stmt.Proof`), and one
  whose package description contains layout-key text; the first is
  current, and stale on the page once the statement changes;
- refusals, each recorded as a failed check with its reason, for:
  - an unfolded statement;
  - `sorry`;
  - a new axiom;
  - a missing theorem;
  - a hypothesis;
  - a misnamed statement module;
  - a theorem of another module than the row's;
  - a repository with its own module of the statement's name (Lake
    refuses the ambiguous import);
  - a build that edits the pinned dependency;
  - another URL;
  - a toolchain mismatch;
  - a `packagesDir` other than `.lake/packages`;
  - a `lakefile.lean`;
  - no manifest;
  - a `theorem_file` not in the commit;
  - an unknown commit;
  - an invalid proof whose build skipped the kernel's check, by
    `set_option` and by the Lake configuration;
  - a definition, not a theorem, and a theorem with universe parameters;
  - a layout key, plain or quoted;
  - a build that edits the repository's tracked files, or commits;
  - a package supplying a module of the toolchain's that lvcc imports,
    unpinned by lvcc and pinned by lvcc;
  - a manifest with a path package;
  - `restoreAllArtifacts = false`, `enableArtifactCache`, and git
    submodules;
  - a source error, even one quoting a host error's words, a malformed
    import header, a module importing itself and an import cycle;
  - with a warm artifact cache, a commit that changes only a file the
    proof's elaboration reads (the module is elaborated afresh);
- accepted, with a warm cache, a proof whose module of the repository's,
  restored in the first build, is another commit's; a proof whose build
  makes a file (at the root, under `.lake`, in `TMPDIR` and in `HOME`); and a proof
  reading a committed file's bytes on a host whose git configuration has
  `core.autocrlf = true`, `core.eol = crlf` and a smudge filter (for the
  filter the repository's attributes name) that rewrites it; refused, on a host with
  `core.ignoreStat = true`, a build that edits a tracked file;
- and, recording nothing, a branch name, more than 8 build threads, a
  missing comparison ref, a pin not on the comparison clone's main or not
  in it, a build that times out, a host I/O error in the build (an
  existing record kept as it was), a proof repository shadowing the
  statement's module (Lake's missing-file errno), a scratch directory
  under `/tmp`, and a write of the registry's own records with other
  inputs or overrides.

The fixtures are built outside the artifact cache, but the warm-cache
one, with a cache of its own.
