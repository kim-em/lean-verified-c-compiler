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
  - whether the kernel recheck ran (`kernel_rechecked`, false for now).

## The check: `python3 -I scripts/tracker/external-check.py NAME`

It runs locally, or in an opt-in job, never on the merge path, with
scratch under `/var/tmp` (a scratch directory under `/tmp`, which is RAM
on the shared host, is refused); each step's output is spooled in the
scratch directory and only its last 4 MiB kept. In order:

1. It validates the row.
2. It clones the repository and checks out the commit.
3. It checks the configuration and the pin:
   - the repository has a `lakefile.toml` and no `lakefile.lean`, which
     Lake would read first and run;
   - `lake-manifest.json` keeps its packages in `.lake/packages` and has
     exactly one package at this repository's URL, a git package at
     commit Y;
   - Y is an ancestor of `origin/main` (a shallow clone of lvcc, or a
     missing ref, is the checker's trouble, not a refusal);
   - the repository's `lean-toolchain` is Y's, and this checkout's (its
     probe and listing scripts run in the build; another toolchain is the
     checker's trouble);
   - the row's `theorem_file` is a regular file of the commit.
4. It runs `lake build +THEOREM_MODULE` with that toolchain's own `lake`
   (resolved through elan, whatever toolchain override the environment
   has), with the Lake artifact cache and its artifacts restored, in an
   environment reduced to `ENV_KEEP` (no `GIT_*`, `ELAN_TOOLCHAIN` or
   other variables of the caller), with `LEAN_NUM_THREADS` at most 8
   (`-j`). It then checks that the dependency's checkout under
   `.lake/packages` is still exactly Y.
5. It runs `scripts/ExternalProbe.lean` in that environment, which checks
   that:
   - no module of the environment has two `.olean` files on the search
     path, and the theorem's module is the repository's own build's;
   - the theorem's type is exactly the statement constant (not its
     unfolding, and no hypothesis), the test `CheckStatementType.lean`
     applies to a `Prop` statement;
   - the statement is a definition of a `Prop` of the named module;
   - that module's `.olean` was imported from the dependency's directory;
   - the theorem's axioms are within `propext`, `Classical.choice` and
     `Quot.sound`.
6. It runs this checkout's `scripts/StatementDeps.lean` there (with no
   elision: the statement elides nothing) and records the SHA-256 of the
   statement's listing.

A refusal in steps 2 to 6 is recorded as `failed` (exit 1). A bad row, or
trouble on the checker's side (a clone or fetch that fails or times out,
missing history, another toolchain, a local I/O error), records nothing
and leaves the records as they were (exit 2). Records are merged under a
lock, so concurrent checks of different rows keep each other's.

## The page

`generate.py` shows each row on its programs' pages, and in the index's
Theorem column for a program that compiles. The status is decided at
generation, from the record and the golden file
`tests/statement-deps/STATEMENT.txt` of the generating checkout, in this
order:
1. **unchecked**: there is no record, or the record is of other values
   (repository, commit, theorem, module, file, statement) than the row's;
2. **failed**: the record's verdict was `failed`;
3. **stale**: there is no golden file, or the record's listing digest
   differs from the golden file's (the statement's closure changed after
   the pin, or the listing's format did). The external repository bumps
   its pin and re-proves;
4. **current**: the digests match, so the proof is of the statement as the
   generating checkout states it; but only if that checkout's golden file
   is its committed one and its commit is the page's published revision
   (the results' commit). Otherwise it is **unchecked**, with that reason.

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
- Lean's kernel, as it ran in the external build.

The external repository's code is not trusted for what it proves.
Building it does run its code, though: elaboration can do anything a
program can. So the check guards against honest mistakes and drift:
- a weaker or unfolded statement;
- a `sorry` or a new axiom;
- an unpinned or diverged lvcc;
- a statement changed since the proof.

It does not guard against a hostile repository: its build could attack
the machine, or forge the results the check reads (the environment, the
axioms, the listing). Run it only on repositories you would build anyway.

The following are not done yet:
- a kernel recheck of the external environment (`leanexport` and
  `leanchecker`, as `scripts/kernel-check.sh` does for the main theorems);
- a `theorems.toml` row proved externally;
- a staleness budget that raises a ledger item.

## Tests

`tests/externals_test.py` (tracker area) covers the table's rules, the
records' rules, the status, the page's rendering, counts and provenance
(current only for the committed listing of the published revision), and
the checker against local fixture repositories, fetched from local git
repositories with the pinned toolchain already installed (nothing from
the network). The fixtures' lvcc stand-in has a hyphenated package name
(`«lvcc-fx»` in the manifest):
- two accepted proofs, one using no axiom and one using
  `Classical.choice`; the first is current, and stale against a changed
  listing;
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
  - a non-ancestor pin;
  - a pin that is no commit;
  - a toolchain mismatch;
  - a `packagesDir` other than `.lake/packages`;
  - a `lakefile.lean`;
  - no manifest;
  - a `theorem_file` not in the commit;
  - an unknown commit;
- and, recording nothing, a branch name and more than 8 build threads.

The fixtures are built outside the artifact cache.
