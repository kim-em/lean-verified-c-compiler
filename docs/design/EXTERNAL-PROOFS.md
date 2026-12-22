# External proofs of this repository's statements

A statement of `scripts/main-statements.txt` may be proved in another
repository (ledger 208: the nauty theorems). This repository still owns
the statement: its text, its review and its dependency listing
(`tests/statement-deps/`). The other repository depends on this one at a
pinned commit and proves the statement constant itself. This repository
records the proof, checks it, and the tracker page shows it with a
status. It never depends on the other repository.

## Data

- `scripts/main-external.txt` lists the statements proved elsewhere, as
  `MODULE NAME` lines. `scripts/check-axioms.sh` cross-checks it with the
  other lists:
  - each entry is a statement of `main-statements.txt`, so it has a
    golden file;
  - no entry is proved here (`main-proved.txt`) or listed as unproved
    (`main-unproved.txt`);
  - every statement is proved here, unproved, or proved elsewhere.
- `scripts/tracker/externals.toml` (trusted: it is what the page claims)
  has one `[[external]]` row per statement listed in `main-external.txt`.
  Each row gives the statement and its module, a summary, the programs
  whose pages show it, the repository (`https://github.com/OWNER/NAME`),
  the commit (40 hex digits, never a branch), the theorem, its module, its
  file and the licence. `scripts/tracker/externalrows.py` checks the
  table, and check-axioms runs it (`--check`).
- `scripts/tracker/externals-results.json` holds one check record per
  row. external-check.py writes it, and the PR that records a check
  commits it. A record holds:
  - the commit checked, the lvcc commit it pins, the toolchain and the UTC
    time;
  - `proved` or `failed` with the reason;
  - the axioms;
  - the SHA-256 of the statement's dependency listing in the checked build;
  - whether the kernel recheck ran (`kernel_rechecked`, false for now).

## The check: `scripts/tracker/external-check.py NAME`

It runs locally, or in an opt-in job, never on the merge path, with
scratch under `/var/tmp`. In order:

1. It validates the row.
2. It clones the repository and checks out the commit.
3. It checks the configuration and the pin:
   - the repository has a `lakefile.toml` and no `lakefile.lean`, which
     Lake would read first and run;
   - `lake-manifest.json` has exactly one package at this repository's
     URL, a git package at commit Y;
   - Y is an ancestor of `origin/main`;
   - the repository's `lean-toolchain` is Y's;
   - the row's `theorem_file` is a file of the commit.
4. It runs `lake build THEOREM_MODULE` with the Lake artifact cache, in a
   reduced environment (`ENV_KEEP`: no credentials), with
   `LEAN_NUM_THREADS` at most 8 (`-j`). It then checks that
   the dependency's checkout under `.lake/packages` is still exactly Y.
5. It runs `scripts/ExternalProbe.lean` in that environment, which checks
   that:
   - the theorem's type is exactly the statement constant (not its
     unfolding, and no hypothesis), the test `CheckStatementType.lean`
     applies to a `Prop` statement;
   - the statement is a definition of a `Prop` of the named module;
   - that module's `.olean` was imported from the dependency's directory;
   - the theorem's axioms are within `propext`, `Classical.choice` and
     `Quot.sound`.
6. It runs this checkout's `scripts/StatementDeps.lean` there, with this
   checkout's elision file, and records the SHA-256 of the statement's
   listing.

A refusal in steps 2 to 6 is recorded as `failed` (exit 1). A bad row, or
a fault on the checker's side, records nothing (exit 2).

## The page

`generate.py` shows each row on its programs' pages, and in the index's
Theorem column for a program that compiles. The status is decided at
generation, from the record and the golden file
`tests/statement-deps/STATEMENT.txt` of the generating checkout:
- **current**: the golden file hashes to the record's listing digest, so
  the proof is of the statement as this revision states it;
- **stale**: the digests differ, because the statement's closure changed
  after Y (a semantics edit, a frontend change, a toolchain bump). The
  external repository bumps its pin and re-proves; the record then becomes
  current again;
- **failed**: the record's verdict was `failed`;
- **unchecked**: there is no record, or the record is of another commit or
  theorem than the row names.

Only **current** counts as proved, and the page calls it "checked
externally by the tracker", never just "proved". Stale, failed and
unchecked theorems count as unproved, in the status chip and in the
index's totals (`externalrows.counts`). The index counts external
theorems apart from this repository's own proofs.

Times are shown in Sydney time.

## What is trusted, and what is not

The following are trusted:
- the statement and its listing, as before;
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
records' rules, the status, the page's rendering, and the checker against
local fixture repositories:
- one accepted proof, which is current, and stale against a changed
  listing;
- refusals for:
  - an unfolded statement;
  - `sorry`;
  - a new axiom;
  - a missing theorem;
  - a hypothesis;
  - a misnamed statement module;
  - a shadowing module;
  - a build that edits the pinned dependency;
  - another URL;
  - a non-ancestor pin;
  - a pin that is no commit;
  - a toolchain mismatch;
  - a `lakefile.lean`;
  - no manifest;
  - a missing `theorem_file`;
  - an unknown commit;
  - a branch name.

The fixtures are built with the pinned toolchain outside the artifact
cache, and nothing is fetched.
