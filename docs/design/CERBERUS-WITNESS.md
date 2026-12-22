# Cerberus as an independent witness

PLAN.md, *Validation*: Cerberus, run as a binary only, is a differential
witness on a documented overlap of small UB-probing programs. It is neither
an oracle nor an adjudicator: each disagreement is investigated from our own
semantics and the C standard, and the outcome recorded here.

Provenance (docs/SOURCES.md, *Tools run as black-box binaries*): only the
licence files and `cerberus --help` were read. Nothing below rests on
Cerberus's source, semantic definitions, documentation or papers. Its
behaviour was learned only by running it: its allocation order (from a
probe that prints addresses), which switch names it accepts (it warns
`failed to parse switch` on unknown names), and the effect of the
provenance switch (by comparing runs with and without it), and how it
reports results, rejections and command-line errors (from its exit status
and output on small test inputs; see *Classification*). The installed
runtime directory was listed once, by file name, to find the available
`--impl` files. An uncaught-exception backtrace from a misconfigured first
run showed internal file names; nothing else was read.

## Pinned version and licence

* Source: `https://github.com/rems-project/cerberus`, commit
  `956cec5c9318f38c2b077f7552e6ccec99838fa6` (2026-12-11);
  `cerberus --version` prints `cn-pin-164-g956cec5`.
* Licence: BSD 2-Clause, with third-party exceptions for some files
  (MIT, BSD 3/4-Clause, ISC, GPL 2.0+). Nothing is redistributed, and the
  binary is only run.
  `LICENSE` sha256 `34bd71b8bf0195d11c52441ce31ba288e42772ad8ccbd5aa629d69239bab3cbb`,
  `THIRD_PARTY_FILES.md` sha256
  `4a0627e2790a72c0f749453b426253125ee09230131860fd1c3b61a3dfe67c09`.
  The source is registered in `tests/MANIFEST`, record `[cerberus]`
  (PLAN.md, *Licence manifest*): the commit, the URL, the licence and its
  evidence, what is redistributed (nothing), and the two licence files as
  `fetch:` lines with these checksums. The record has `kind: tool`, so
  `bench/fetch.sh` with no record names (and `bench/run.sh`, which
  verifies the benchmark inputs) skips it; `bench/fetch.sh cerberus`
  fetches the two files at the commit and verifies them; no other file of
  the source is fetched or read.
* Build: a dedicated opam switch, so nothing else is affected:

  ```
  git clone https://github.com/rems-project/cerberus.git ~/.local/cerberus/src
  git -C ~/.local/cerberus/src checkout 956cec5c9318f38c2b077f7552e6ccec99838fa6
  opam switch create cerberus ocaml-base-compiler.4.14.2 --no-switch
  R="git+file://$HOME/.local/cerberus/src#956cec5c9318f38c2b077f7552e6ccec99838fa6"
  opam pin add --switch=cerberus -n -k git cerberus-lib "$R"
  opam pin add --switch=cerberus -n -k git cerberus "$R"
  opam install --switch=cerberus cerberus-lib cerberus
  ```

  A `path` pin fails in `dune subst` (no version information without
  `.git`), so a `git` pin is used. opam is the 2.3.0 release binary
  (sha256 `324e78e3f33efeba279aacf9f9610cfec7b2df7d7e0e1640f75f09de85f96cc9`),
  with sandboxing disabled. Resolved dependencies: OCaml 4.14.2,
  dune 3.23.1, lem 2026-05-01, menhir 20260209, zarith 1.14; the full list
  of the switch's package versions is in `tests/cerberus/opam-lock.txt`.
  The binary needs the switch's environment (`opam env --switch=cerberus`).
  The script checks that the switch exists, that `opam env` succeeded and
  activated it (`OPAM_SWITCH_PREFIX` is the switch's prefix), that
  `cerberus` resolves to the switch's binary, and that `cerberus --version`
  prints exactly `cn-pin-164-g956cec5`; otherwise it fails (exit 2).
  Preprocessing uses the host `cc` (GCC 11.5.0 here) with Cerberus's own
  headers (`-nostdinc`).

## Invocation

```
cerberus --exec --json-batch --mode=exhaustive --std=c11 \
  --impl=gcc_4.9.0_x86_64-apple-darwin10.8.0 --switches=PNVI_ae_udi PROBE.c
```

Each run is bounded by 60 seconds of wall-clock time by the helper's own
watchdog (see *Classification*), with standard input from `/dev/null`.
`PROBE.c` is never the probe's own pathname: the helper reads each probe
once, takes its verdict line and its SHA-256 (the Lean check below) from
those bytes, writes them to a private snapshot (a read-only file with the
probe's basename, in a fresh `mkdtemp` directory of mode 0700, removed
afterwards) and gives only that snapshot to Cerberus and to the host `cc`
check. A probe replaced after it is read therefore cannot be the program
run (twenty-third review: the helper read the verdict, hashed the file,
then gave Cerberus the original pathname, three separate reads).
Since only the probe file is snapshotted, a probe must be
self-contained: every directive that reads another file (`#include`,
`#include_next`, `#import`, `#embed`, with `#` also spelled `%:` or
`??=`, after backslash-newlines are removed, anywhere in the source,
comments included) must name a system header (`<...>`). A quoted include
of a file beside the probe (`#include "local.h"`), or one through a
macro, is refused before Cerberus runs, as a runner error naming the
line (exit 2; twenty-fourth review: such a probe failed in the snapshot,
whose directory holds no `local.h`). The directives are looked for twice:
in the text as written, and with every comment (`/* */`, to the end of
the file if unterminated, and `//`) replaced by one space as C
translation phase 3 does, a comment not being recognised inside a string
literal or character constant, nor a digit separator (`1'000`) taken
for one (twenty-fifth review: `#/**/include "local.h"` is a directive
the text as written does not show). Refusing too much is harmless.

* **Dialect:** `--std=c11` (the default, stated explicitly).
* **Implementation choices:** `--impl=gcc_4.9.0_x86_64-apple-darwin10.8.0`.
  This is the default, and the only x86-64 implementation file installed
  (the other is i686). A probe checks that it is LP64 with signed `char`:
  `sizeof(long)`, `sizeof(void *)` and `sizeof(uintptr_t)` are 8, and
  `(char)-1` is -1. That matches the System V x86-64 data layout for every
  type the probes use. No other switch is set, so all other choices are
  Cerberus's defaults, whatever they are. They are not documented here,
  because we did not read the documentation.
* **Provenance mode:** `--switches=PNVI_ae_udi`. Cerberus accepts this
  switch name without warning. Its effect was checked black-box. Without
  it, the user-disambiguation probes p03 and p06 are UB
  (`UB_CERB002b_out_of_bound_store`), while p19 (an unexposed object) is UB
  either way. So the default behaves like PNVI-ae and the switch adds
  user disambiguation.
* **Exploration:** `--mode=exhaustive`, with no bound that Cerberus's CLI
  exposes, plus our 60-second wall-clock bound. As observed, the
  exhaustive mode explores several executions where an unspecified result
  is involved (p07: 2 executions, p17: 4). Allocation is deterministic:
  automatic objects get consecutive, descending addresses with no padding
  beyond alignment, so `y` declared after `x` sits immediately below it
  (`long`: 8 bytes apart; `char`: 1 byte). So Cerberus explores **one
  placement**, while the spike's verdicts range over every consistent
  placement. Random mode (`--mode=random`, the default) is not used.
* **Classification** (`scripts/cerberus-witness.sh` and its helper
  `scripts/cerberus_witness.py`). How Cerberus reports each outcome was
  established black-box only, by running the pinned binary with the pinned
  flags on small inputs and recording its exit status, stdout and stderr:

  | Input | Exit status | stdout | stderr |
  |---|---|---|---|
  | `return 3;` | 0 | one `{"status":"Defined","details":{"value":"Specified(3)",...,"blocked":false}}` | empty |
  | signed overflow | 1 | one `Undefined` record, `"ub":"UB036_exceptional_condition"` | empty |
  | UB in 2 of 4 explored executions | 0 | four records with `"execution":0..3`, mixed `Undefined`/`Defined` | empty |
  | p17 (4 executions, all defined) | 0 | four `Defined` records with `"execution":0..3` | empty |
  | `_Complex double` | 1 | one `Error` record, `"kind":"desugar"`, `"msg":"feature that will never supported: _Complex types"` | empty |
  | syntax error | 1 | one `Error` record, `"kind":"parser"` | empty |
  | `for(;;){}` | none (killed by the bound) | empty | empty |
  | unknown option, missing file, repeated `--switches` | **124** | empty | cmdliner usage message |
  | unknown `--impl` name | 1 | empty | `error: couldn't find the implementation file` |

  So the exit status alone does not separate outcomes (mixed UB exits 0;
  UB and rejection both exit 1), a rejection is an `Error` record, and a
  command-line error exits 124, the same status GNU `timeout` uses for a
  timeout. So the bound is not GNU `timeout`, and not inferred from an
  exit status or the elapsed time: the helper starts each run in a fresh
  process group, with stdout and stderr going to files, waits for the
  process itself to exit, and if it has not after the bound, polls it once
  more and, if it is still running, kills the group with SIGKILL. The
  watchdog is credited only if the process was still running at that poll
  and its status is then death by SIGKILL. So a run that exits, or is
  killed by any signal other than SIGKILL (an external `kill -TERM`, at
  any time), or by SIGKILL before the poll (the kernel's OOM killer, an
  external `kill -KILL`, before the bound or after it), is told apart: a
  run found exited at the poll is classified by its real status, and a
  signal death the watchdog did not send is a runner error. The poll does
  not reap the run (`waitid(WNOHANG | WNOWAIT)`, not Python's `poll()`):
  the run is reaped in one place only, after its group has been killed, so
  until then its pid (held by it, a zombie if it has exited) still names
  its group and cannot have been reused. Were the run reaped before the
  cleanup, the cleanup would refuse to signal the group (whose id another
  process might by then have), as a runner error.

  *Children and orphans.* The helper first resets SIGCHLD to its default
  disposition: a launcher may start it with SIGCHLD ignored (`SIG_IGN` is
  inherited across exec), and then Linux reaps exited children at once,
  even with SIGCHLD blocked, so the run's leader would be gone before its
  group is killed (the cleanup would refuse to signal the group, leaving
  the leader's children running). The run inherits that default
  disposition, not the launcher's `SIG_IGN`, so it does not depend on how
  the helper was launched. The helper also makes itself a child subreaper
  (`prctl(PR_SET_CHILD_SUBREAPER)`): every descendant of the run whose
  parent exits is reparented to the helper. After killing the group and
  reaping the leader, the helper kills (SIGKILL, by pid) and reaps each of
  its children, listed from `/proc`, until none is left (each
  `/proc/PID/stat` is read as bytes and the parent pid taken from the
  fields after the last `)`, since a process name may be any bytes,
  including invalid UTF-8, spaces and parentheses; an entry that vanishes
  or cannot be read or parsed is skipped; twentieth review); an unreaped child's
  pid cannot be reused, and a killed child's children are reparented to the
  helper before it can be reaped, so this removes the whole remaining
  tree, including processes that left the run's process group (`setsid`).
  If the leader has been reaped too early (a bug; the group id may be
  reused, so the group is not signalled) the same sweep still kills the
  orphans before the runner error is reported. If `prctl` fails there is
  no sweep, only the group kill.

  *Interruption.* The run is in its own session, so a Ctrl-C at the
  terminal reaches only the helper. Whatever ends the helper's wait (the
  bound, the run's exit, Ctrl-C, SIGTERM or SIGHUP to the helper, or any
  exception), the helper kills the run's whole process group with SIGKILL
  and reaps the run before going on; an interrupted helper then exits 2
  (runner error), without classifying the remaining probes. There is no
  window in which an interruption can skip that cleanup, because the
  interrupting signals never interrupt anything while a run exists:
  SIGINT, SIGTERM, SIGHUP and SIGCHLD are blocked (`pthread_sigmask`) from
  just before the run is started until after its cleanup has finished,
  and are not unblocked in between. The wait itself takes them
  synchronously (`sigtimedwait` on those four signals, with the time left
  to the bound; SIGCHLD only wakes it to check, with `waitid(WNOWAIT)`,
  whether the run has exited). So no signal handler runs, and no
  exception is raised by a signal, between the start of the run and the
  end of its cleanup: an interruption that arrives during the wait ends
  the wait and is acted on after the cleanup; one that arrives at any
  other moment of that span (right after the start, right after the
  timeout, during the cleanup) stays pending and is taken by the handler
  only when the mask is restored, after the cleanup. An earlier design,
  which blocked the signals only around the start and around the cleanup
  and let a handler raise during the wait, had such a window: a signal
  arriving after the wait timed out but before the cleanup had blocked
  them raised past the cleanup and left the run going. The run itself
  starts with the helper's original signal mask, restored in the child
  before the exec.

  *Known limit.* What the status cannot establish is which SIGKILL ended
  the run. An external SIGKILL that lands after the bound, between the
  poll that finds the process running and the watchdog's own kill, leaves
  the same exit status (death by SIGKILL; the kernel records no sender,
  and the second SIGKILL is a no-op), so that run is reported `exhausted`.
  The window is the few instructions between the two system calls, at
  the bound, and only an OOM kill or an operator's `kill -9` at that
  moment falls in it; the self-test reproduces it with the hook below,
  to record the limit rather than to want it. Narrowing it further (for
  example stopping the group first) leaves the same window after the
  check, so it is not attempted. From these observations the rules are:
  * `none`: exit 0 and every record `Defined` (with `blocked` false).
  * `some`: some, but not all, records `Undefined`.
  * `every`: every record `Undefined`.
  * `unsupported`: exactly one `Error` record, exit 1, **and** the host
    `cc -std=c11 -pedantic-errors -fsyntax-only` accepts the probe. A
    frontend error on a probe the host rejects means the probe is broken,
    which is a runner error, not an unsupported input. The host `cc`
    runs under the same watchdog as Cerberus (its own session and process
    group, SIGKILL at the bound, the group and any orphans killed and
    reaped afterwards), so a `cc` that stalls cannot hang the witness: one
    still running at the bound, or killed by a signal, is a runner error,
    never `unsupported` (twenty-first review). An example is
    `_Complex`; no probe uses it, but the self-test input
    `tests/cerberus/selftest/p93_complex_unsupported.c` does.
  * `exhausted`: the run was still running after the bound, and its
    status after the helper's SIGKILL is death by SIGKILL (the helper's
    own kill, or, the known limit above, an external SIGKILL at that same
    moment).
  * **Runner error** (exit 2), never a category: death by a signal the
    watchdog did not send (other than the known limit), any exit status other than 0 and 1 (including
    124 and 137), non-empty stderr (Cerberus warns there, for example on an
    unknown switch name), no records, a non-JSON line, a record with an
    unknown `status` or missing fields, a `blocked` execution, an `Error`
    record whose `msg` is missing, not a string, or empty or blank (the
    diagnostic is part of the recorded outcome, its first non-blank
    line), an `Error` record next to others, `execution` indices that are not the
    integers 0..n-1 (a lone record may omit its index, but one it has must
    be 0), or all
    `Defined` with a non-zero exit. `-t` must be a positive integer.
    Each of these is reported for its probe and the remaining probes are
    still run. Any exception the helper does not diagnose (a bug, or
    malformed input it fails to recognise: for example an EXPECTED file
    that is not UTF-8, or a JSON line nested too deeply to parse) is also
    exit 2, never 1, which means only that a result differs from EXPECTED.

  Each run is classified as soon as it ends, from its own output files,
  so two probes with the same basename do not collide. The spike's verdict uses the same words, taken
  over all executions of our semantics. They are recorded in each probe's
  `// spike-verdict:` line and justified in its `// spike-cite:` line.

`scripts/cerberus-witness.sh [-t SECONDS] [--lean-check|--no-lean-check]
[PROBE.c ...]` reruns the probes,
prints the table and the agreement summary, and compares every result with
the recorded expectations in `tests/cerberus/EXPECTED`. That file has one
line per probe: our verdict (or `c11:` and the C11 expectation, for a probe
outside the overlap), Cerberus's expected category, the relation (`agree`,
`known-disagreement` or `outside-overlap`), the number of executions
Cerberus explores, and the set of its outcomes (values and UB names). The
script exits 0 when everything matches, 1 on any change in any field (or a
probe without an entry, or, when run on all probes, an entry without a
probe, or a Lean check failure, below), and 2 on a setup or runner error. A relation is computed, not
taken from the file: `agree` when the categories are equal,
`known-disagreement` otherwise, and `outside-overlap` for probes marked
`// overlap: outside`. A new disagreement therefore fails the check until
it is investigated below and recorded. The script is not part of
`tests/run.sh`. It takes about 6 s locally (about 0.3 s per probe).

**Lean check.** Each probe in the overlap has a Lean theorem
`probe_<id>_<verdict>` in `VerifiedCC/Spike/WitnessProbes.lean` (`<id>` is
the `pNN` prefix of the probe's file name, `<verdict>` its recorded
`// spike-verdict:`), whose statement is the verdict's predicate, defined
in that file: `VerdictNone fm pNN v vs` (the results `v` and `vs` are
reachable, the program is `Safe`, and every terminating behaviour has the
trace `[.retOut w]` for some `w` in `v :: vs`, so the list is exhaustive),
`VerdictSome fm pNN v` (some execution reaches UB, another returns `v`)
or `VerdictEvery fm pNN` (some execution reaches UB, every behaviour is
UB), for every float model `fm`. The result list is exhaustive for every
`none` probe, since it is part of the predicate: p01 (2), p03 (11, 0),
p05 (5), p06 (7, 0), p08 (0), p12 (0), p15 (42), p16 (1, 0) and p17 (0).
For p15 and p17 that is the claim that the spike permits only the one
value (Cerberus permits others, (4) and (5) below). The `some` verdict's
`v` is a witness only: p04 lists no complete set of results.
`VerifiedCC/Spike/WitnessCheck.lean`, imported by `VerifiedCC.lean` and so
elaborated by `lake build`, and also built explicitly by hosted CI on `main` (below),
has two lines per such probe:

```
example : p01_source_sha256 = "cc5540e9...38430be" := rfl
example (fm : FloatModel) : VerdictNone fm p01 2 [] := probe_p01_none fm
```

(the hash in full, 64 hex digits). The second line type-checks only if the
theorem proves that predicate about that program. The first binds the
translation to the C program it was reviewed against: `p01_source_sha256`
is defined in WitnessProbes.lean, next to the translation, as the SHA-256
of the probe's C source, so the line type-checks only if the hash in it is
that one. For every in-overlap probe it runs, the script hashes the probe's
bytes as read once (the same bytes Cerberus is given, see *Invocation*)
and requires that hash (column `lean`: `STALE` otherwise, exit 1,
with a message asking for the translation to be re-reviewed): the
verdicts are matched by file name, so without it a same-named probe with
other contents (say `int main(void) { return 2; }` in place of p01) would
pass. Changing a probe therefore means re-reviewing its translation
against the new source and then updating the hash beside it, and the
line here. With `--lean-check`, and by default whenever WitnessCheck.lean
exists, the script reads that file in its fixed format: the copyright
header, the import, an optional module docstring containing no comment
delimiter, the namespace, then only blank lines and verdict lines of the
three forms, each immediately after the hash line of its probe (the
program's `pNN` and the theorem's must be equal, one pair of lines per
probe), and the `end` of the namespace. Anything else, a theorem
named `probe_pNN_none` of type `True`, a line commented out, a `#exit`, an
option, trailing text, is refused as a setup error (exit 2), so every line
it counts is a declaration that `lake build` elaborates. It is also a
setup error if `VerifiedCC.lean` does not import the module in its import
header: the script removes Lean comments (`--` to the end of the line,
and `/-` ... `-/`, nested; inside a block comment `--` and `/-!` start
nothing), stops at the first doc comment `/--` or `/-!` outside a
comment (a command, so Lean rejects an import after it), and then reads
the header (an optional `module` and `prelude`, then the `import`
commands, with any `public`, `private`, `meta` or `all`), stopping at
the first other token. An exact import line inside a block comment, a
nested block comment or a doc comment, a `--`-commented import, or an
import after a module docstring or the first command is refused (each
case checked against `lean` on a scratch file): an earlier version
matched the exact line anywhere, so with the import inside `/- -/` and
p01's verdict line changed it reported `lean ok` while Lean rejected
WitnessCheck.lean. That check alone does not make the module elaborate,
so hosted CI on `main` (`.github/workflows/ci.yml`, step *Build the witness check
module*) also runs `lake build VerifiedCC.Spike.WitnessProbes
VerifiedCC.Spike.WitnessCheck` after the main build, which elaborates
both modules whatever `VerifiedCC.lean` imports. The script
then requires that the file's (probe id, verdict) pairs equal those of
the in-overlap entries of `tests/cerberus/EXPECTED` (the `ours` column),
and, for every probe it runs, that its line has the probe's
`// spike-verdict:` (column `lean`: `ok`, `MISSING` or `WRONG`); a
difference exits 1. Probes outside the overlap are not checked (`-`).
`--lean-check` with no such file is a setup error (exit 2), which the
wrapper reports before it invokes Lake (twenty-first review; it used to
run `lake build` first and exit 1 on the missing module); `--no-lean-check`
skips the check. The Python helper itself does not run Lean. The wrapper
`scripts/cerberus-witness.sh`, with the Lean check on, first has the
helper check the fixed format and the import alone (`--format-only`,
which runs no probe), so that a malformed WitnessCheck.lean is a setup
error (exit 2) even when it would also fail to parse in Lake (exit 1)
(twenty-second review: with `lake` on `PATH`, such a file used to exit 1
from the Lake step before the format check ran). With `lake` on `PATH`,
it then runs `lake build VerifiedCC.Spike.WitnessProbes
VerifiedCC.Spike.WitnessCheck` in the repository and exits 1 if it fails
(the tail of its log on stderr), before running any probe. The nightly
`cerberus` job installs no Lean, so there it prints `lake not on PATH`
and skips that step; the theorems' types are then checked by hosted CI on `main` (the
explicit build above, on the revisions whose CI run reaches it: a push
replaced in CI's queue is not built) and in the nightly `long` job (its
`lake build` and the same explicit build), which fail on any line whose theorem does not have the line's
type. For example, a scratch build
of WitnessCheck.lean (not committed) with the p04 line changed to
`VerdictEvery fm p04 := probe_p04_some fm` and the p03 line to
`VerdictNone fm p03 11 [] := probe_p03_none fm` fails with

```
error: VerifiedCC/Spike/WitnessCheck.lean:24:56: Type mismatch
  probe_p03_none fm
has type
  VerdictNone fm p03 11 [0]
but is expected to have type
  VerdictNone fm p03 11 []
error: VerifiedCC/Spike/WitnessCheck.lean:25:51: Type mismatch
  probe_p04_some fm
has type
  VerdictSome fm p04 0
but is expected to have type
  VerdictEvery fm p04
```

(the script also reports the p04 line as a list mismatch). What the
check rests on is therefore elaboration plus a strict line format, not
the spelling of a name; what it does not cover is whether the predicates
say what this document says they do, which is reviewed in
WitnessProbes.lean.

**Self-test.** `tests/cerberus/selftest.sh` runs the helper with fake
Cerberus binaries: one that never exits, under a 1 s bound (`exhausted`);
one whose run is killed from outside by SIGKILL, well before a 30 s bound,
while a child it started still holds its output open (runner error, exit
2); one that exits 137 by itself (runner error); a run that dies of
SIGTERM after the bound, just before the watchdog polls it and just before
its kill (runner error both times; the ordering is made deterministic by
the helper's test-only hook `CERB_WITNESS_SELFTEST_RACE=POINT[:SIG]`); the
same two orderings with an external SIGKILL (before the poll: runner
error; just before the watchdog's kill: `exhausted`, recording the known
limit above); a run whose shell exits (SIGTERM) after the bound, before
the watchdog polls, leaving a child `sleep`: the poll does not reap the
shell, so the group is killed by its id (the child is gone afterwards)
and the run is a runner error by its status; a run reaped before the
cleanup by the hook (`CERB_WITNESS_SELFTEST_RACE=reap-early`), which the
cleanup refuses to signal (runner error) (with the earlier `poll()`-based
check, both before-poll orderings above and the exiting shell fail); the
same early reap of a shell with a child `sleep` (runner error; the orphaned
child is killed by the subreaper sweep); a run whose child leaves the
process group (`setsid sleep`) and whose shell exits at once (the child is
killed by the sweep); the same with a child whose process name, set by
`prctl(PR_SET_NAME)`, is not UTF-8 and holds `) x (` (the sweep finds and
kills it; it used to die of a `UnicodeDecodeError`); the helper launched with SIGCHLD ignored on a run
whose shell exits before its child `sleep` (the shell is not auto-reaped,
so the group, child included, is killed, and the run starts with SIGCHLD
not ignored, its `SigIgn` bit 17 clear); a lone record with `"execution"`
0 (accepted), 7, `true` or `"0"` (runner errors), a lone record without
an index (accepted), and two records with indices 0, 2 (runner error); the helper sent SIGINT (as Ctrl-C does) and, separately,
SIGTERM while it waits on a fake whose shell has started a child `sleep`
(the shell and the child are both gone afterwards, exit 2), the same
under a launcher that is a child subreaper (`prctl(PR_SET_CHILD_SUBREAPER)`)
and never reaps the orphaned `sleep`, and the same signals delivered by
the helper's hook to itself right after the run is started, before its
cleanup is in place (`CERB_WITNESS_SELFTEST_RACE=after-spawn:SIG`, which
first waits for the run to have started its child), and right after the
wait has timed out under a 2 s bound, before the cleanup
(`CERB_WITNESS_SELFTEST_RACE=after-timeout:SIG`). A process counts as
left running only if `/proc/PID/stat` exists and its state is not `Z`
(zombie) or `X`: a killed process answers `kill -0` until it is reaped, so
under a subreaper that delays reaping `kill -0` reports a dead process
alive (the subreaper case is there to show it). An `Error`
record with an empty `msg` and one with a blank `msg`, each on two probes
(a runner error for both probes, so the second is still run); a valid
`Error` record followed by a host `cc` (first on `PATH`) that stalls,
under a 2 s bound (the `cc` is killed, and it is a runner error, exit 2);
a probe replaced after the helper has read it, by a fake `cerberus` that
overwrites the original and then reports a result only if the path it was
given is not the original and still holds the original bytes (the row is
that result, and the snapshot is gone afterwards), and the same with a
fake `Error` record and a fake host `cc` first on `PATH` that does the
same (the row is `unsupported`; the `cc` was not given the original);
the wrapper `scripts/cerberus-witness.sh --lean-check`, run from a copy of
the scripts in a scratch root with no WitnessCheck.lean, a fake `opam`
whose switch holds a fake `cerberus` of the pinned version, and a fake
`lake` (setup error, exit 2, and `lake` never invoked); the same wrapper
with a malformed WitnessCheck.lean that would not parse, imported by the
scratch root, with `--lean-check` and by default (setup error, exit 2,
`lake` never invoked); a JSON line
nested 10^6 deep, with the soft stack limit set to 8 MiB, so the hard limit must allow 8 MiB, else the case fails as a setup failure (runner error; from
Python 3.14 how deep json can go grows with the stack, and 100000 levels
parse under a 16 MiB limit on 3.14.4); an EXPECTED file that is not UTF-8
(setup error, exit 2); a probe with a sibling `local.h` that it includes
as `#include "local.h"`, with spaces, as `%:include` and `??=include`,
split by a backslash-newline, through a macro, and as `#include_next`
after a comment, with a comment between `#` and the directive name
(`#/**/include`, `%:/* c */include`, a comment spanning lines, a `//`
comment ending the line after `#`), and after a string, a character
constant or a digit-separated number holding `/*` or a quote (each
refused as not self-contained, exit 2), and one that includes only
`<stdint.h>`, plainly and through comments (run); and the Lean check (a line with the recorded verdict, the
probe's source unchanged; a same-named probe with other contents, refused
as `STALE` (exit 1), both for a scratch probe and for a replacement of
p01 against the repository's WitnessCheck.lean; with
another verdict; a line for a probe EXPECTED lacks; no line; refused as
not of the fixed format: a theorem by name only, a line commented out
with `--` or `/- -/`, trailing text, `#exit`, `set_option`, one probe's
program with another's theorem, a duplicate line, a verdict line with no
hash line before it, a hash line with no verdict line after it, a
duplicate hash line, a hash proved `by decide` or in upper case, a hash
line for another probe, a comment opened inside
the docstring, text after the namespace; not imported by the root
module, including an import inside a block comment, a nested block
comment (closing the inner one does not end it), a doc comment, after
`--`, after a module docstring, after a command, glued to `import`, or
of a longer module name; imports accepted after a block comment
containing `--` or `/-!`, after a line
comment containing `/-`, after nested comments, and with `module` and
`public import`; check off; no file under `auto` and under `on`; and the
repository's own WitnessCheck.lean against the real EXPECTED). A theorem
of the wrong type is not a self-test case, since it is a `lake build`
failure, shown above. If the pinned switch is installed it also runs
the real binary on `tests/cerberus/selftest/p90_loop.c`, which loops
forever, with `-t 2`, and expects `exhausted`; on `p92_order_some.c`,
whose `return set() + dv();` calls in unspecified order a function that
sets a global to 1 and one that divides by it, and expects `some` (2
executions: `Specified(1)` and `UB045a_division_by_zero`); and on
`p93_complex_unsupported.c`, a `_Complex double` program the host
`cc -std=c11 -pedantic-errors` accepts, and expects `unsupported` (a
`desugar` error). These have no EXPECTED entries, so each run exits 1
with its row `NEW`, and the self-test checks the row. Its inputs are in
`tests/cerberus/selftest/`, outside the probe set.

**Nightly CI.** The job `cerberus` in `.github/workflows/nightly.yml`
(`ubuntu-latest`, `contents: read`, schedule and manual dispatch only)
first checks that its pinned commit is the `revision:` of the
`tests/MANIFEST` record `[cerberus]` and the commit named in the script,
and runs `bench/fetch.sh cerberus` (the licence files at that commit,
checksums verified). On a cold cache it installs the opam release binary
(checksum verified), clones the source, checks that the clone's
`git rev-parse HEAD` is the commit and that its `LICENSE` and
`THIRD_PARTY_FILES.md` have the checksums of the record's `fetch:` lines,
and only then builds Cerberus with the commands above and the dependency
versions of `tests/cerberus/opam-lock.txt`. It then runs the script (with
the Lean check on, since `WitnessCheck.lean` exists) and the self-test. The opam root is
cached with `actions/cache`, keyed on the commit, the OCaml and opam
versions and the lock file, and saved as soon as the build succeeds.
Expected runtime: about 30-45 minutes with a cold cache (estimated: the
local build took a few minutes on a large machine, and hosted runners have
4 cores); about 2-3 minutes warm (restoring about 2 GB, then the probes).
The CI install steps are derived only from the local install recorded
here, not from Cerberus's build documentation.

## The overlap

A probe is in the documented overlap when the spike language
(`VerifiedCCSpec/Spike/Lang.lean`) can express every operation it uses. Each
probe was checked against `Expr` (constants, variables, `add sub mul and
or xor eq ltu` on integers) and `Stmt` (`load`/`store` at `u8`, `i64`,
`ptr`; `ptrAdd`; `ptrToInt`; `intToPtr`; `ptrEq`; `scope`; `seq`; `ite`;
`loop`; `ret`). Local objects are `scope` blocks; `&x + k` is `ptrAdd`;
`||` is `ite`; `(int)` on the small non-negative values returned is the
identity; the loop bounds `i < 2` and `i < sizeof p` are on non-negative
values, where `ltu` agrees with `<`; the null pointer is `intToPtr 0`
(`Examples.null_add_zero_ub`). Every probe except p18 and p20-p40
is in the overlap. p18 uses relational pointer comparison (`&x < &y`), which the spike lacks
(`ptrEq` is its only pointer comparison). It is marked
`// overlap: outside`, carries a `// c11-expectation:` line instead of a
spike verdict, and is not counted as an agreement or a disagreement.
p26-p30 and p36-p39 (milestone 4) use `switch`, labels and `goto`, which
the spike lacks; they are outside the overlap in the same way, and their C11
expectations are those of the C semantics (`VerifiedCCSpec/C/Step.lean`,
docs/C-SEMANTICS.md, *`switch`, labels and `goto`*).

Probes p20 to p25 (milestone 4, the integer-types slice) are outside the
overlap too: the spike has only 64-bit integers and no shifts or
division. They probe the C semantics' integer rules
(docs/C-SEMANTICS.md, *The integer types in the intake*), each against
its C17 expectation, which Cerberus matches on every one: an
out-of-range conversion to `signed char` is implementation-defined, not
undefined (p20; Cerberus's implementation reduces modulo `2^8`, as the
profile does, so `(signed char)200 + 100` is 44); `unsigned short`
operands promote to `int`, so `65535 * 65535` overflows (p21,
`UB036_exceptional_condition`); a `long` shifted by 64 (p22,
`UB51b_shift_too_large`); `LLONG_MIN / -1` (p23,
`UB045c_quotient_not_representable`); `unsigned char` operands add in
`int`, so `255 + 1 == 256` (p24, `Specified(1)`); `unsigned long` wraps
(p25, `Specified(15)`). Probes p31 and p32 (milestone 4, `_Bool`) are outside
the overlap for the same reason: a conversion to `_Bool` compares with 0
rather than truncating, so `(_Bool)256 + (_Bool)-1 + (_Bool)0 + 10` is
12 (p31, `Specified(12)`; the semantics' `toBool`), and a byte 2 stored
into a `_Bool` through `unsigned char` and read back as `_Bool` is not a
representation of a `_Bool` value (C17 6.2.6.1p5), so the read is
undefined (p32, `UB012_lvalue_read_trap_representation`; the semantics
has no `Decode.bool` rule for it).

Probes p33 to p35 (milestone 4, the structures and unions slice) are
outside the overlap as well: the spike has no structures or unions. They
probe the C semantics' rules of *Structures and unions*
(docs/C-SEMANTICS.md), and Cerberus agrees with each C17 expectation:
union type punning is defined, so the first byte of `0x01020304` is 4 on
x86-64 (p33, `Specified(1)`); member isolation: stores to members
through `.` and `->` leave the other members' values as they were (p34,
`Specified(1)`; it does not observe the padding, whose bytes C17 leaves
unspecified, 6.2.6.1p6); an array of structures with a designated
initialiser, walked by a pointer (p35, `Specified(1)`).

Probe p40 (milestone 4, the void-pointer intake, #221) is outside the
overlap too: the spike's untyped pointer values could express the
value-preserving conversion of the `int` case, but not p40's structure
initialisation or member accesses through the converted pointer.
It is a reference check of the
hand-written C17 expectation against Cerberus, which matches it: pointers
to an `int` (implicitly and by casts) and to a structure (implicitly, and
back by a cast) converted to `void *` and back compare equal to the originals and designate the same
objects (6.3.2.3p1, 6.5.9p6), so the program returns 7 (`Specified(7)`).
As for every probe outside the overlap, no verdict of this repository's
semantics is checked, so it does not test `Conv.ptrToPtr`. Nor does any
other test run the C semantics on p40's operations: `VoidPtrTests`
checks the intake and the lowering of the conversions (no code),
`SemTestsCharMember` `void_roundtrip_lvalues` and `load_roundtrip_touch`
(a `Red.load` from the evaluated location) the access
flags of round trips, and the `+voidptr` difftest feature compares
lean-cc's executables with gcc's on `int` round trips; the narrower
conversion rule is checked by `SemTestsR4` `void_ptr_round_trip`, which
proves the `Conv` judgment for the conversion back only, from `void *` to `int *`, at a
misaligned address; p40 remains the reference-only check of both legs on
live objects.

## The probes

The probes are in `tests/cerberus/`. Citations are to `VerifiedCC/Spike/`
(`Mem.lean`, `Lang.lean`, `SemTests.lean`, `Examples.lean`) and to
[MEMORY-SPIKE.md](MEMORY-SPIKE.md). Probes p03, p04 and p06 find the
adjacent pair in either order, so they exercise the ambiguity wherever the
allocator puts the objects.

| Probe | What | Spike verdict (citation) | Cerberus | Cerberus outcomes | Result |
|---|---|---|---|---|---|
| p01_roundtrip_exposed | `long*` → `uintptr_t` → `long*`, store | none, 2 (`PtrToInt` exposes, `IntToPtr.one`; `exposed_spike`) | none | `Specified(2)` | agree |
| p02_fabricated_int | `*(long*)0x10` | every (`IntToPtr.none`: empty provenance, no `Resolve` rule) | every | `UB043_indirection_invalid_value` | agree |
| p03_onepast_amb_deref | cast `&lo[1]` back, store: picks `hi` | none, 11 if adjacent, else 0 (`amb_cast`, `amb_deref`) | none | `Specified(11)` | agree |
| p04_onepast_amb_conflict | as p03, then a copy steps back into `lo` | some: UB where adjacent (`amb_copy_sub_only_ub`) | every | `UB046_array_pointer_outside` at `q - 1` | known disagreement: consistent on Cerberus's one placement (1) |
| p05_bytewise_copy | `unsigned char` copy of `&x`, deref | none, 5 (`bytecopy_spike`, `Decode.ptrInts`) | none | `Specified(5)` | agree |
| p06_bytewise_onepast | byte copy of `&lo[1]`, store through copy | none, 7 if adjacent (*Pointers through bytes*, `held_deref`) | none | `Specified(7)` | agree |
| p07_dead_ptr_eq | `p == &y`, `p` dangling | every (`PtrEq` needs live operands) | none | `Specified(0)` ×2 | **known disagreement** (2) |
| p08_dead_ptr_copy | `q = p`, `p` dangling | none (assignment copies the value) | none | `Specified(0)` | agree |
| p09_dead_ptr_toint | `(uintptr_t)p`, `p` dangling | every (`MemOpUndefined.ptrToInt` needs `LivePtr`) | none | `Specified(0)` | **known disagreement** (2) |
| p10_dead_ptr_deref | `*p`, `p` dangling | every (`Resolve` needs a live block) | every | `UB043_indirection_invalid_value` | agree |
| p11_null_plus_zero | `(char*)0 + 0` | every (`null_add_zero_ub`) | every | `UB046_array_pointer_outside` | agree |
| p12_uninit_char_copy | `p[1] = p[0]`, `unsigned char`, uninitialised | none (u8 read of `undef` is `undef`, storable) | none | `Specified(0)` | agree |
| p13_uninit_char_use | `if (p[0] == 0)`, uninitialised | every (`Step.condUB`) | every | `UB_CERB004_unspecified__if` | agree |
| p14_uninit_long_use | `p[0] + 1`, uninitialised `long` | every (`Val.mixed`; `MemOpUndefined.assign`) | every | `UB036_exceptional_condition` | agree (3) |
| p15_word_copy_partial | `a[1] = a[0]` with only byte 0 set, read byte 0 of copy | none, 42 (`word_copy_keeps_byte`) | none | `Unspecified('signed int')` | agree, values differ (4) |
| p16_dead_slot_reuse | `&x` of two loop iterations equal? | none, 0 or 1 (`reuse_spike` gives 1) | none | `Specified(0)` | agree |
| p17_onepast_eq_char | `&x+1 == &y \|\| &y+1 == &x`, `char` | none, always 0 (`not_mayAlias_one_byte`, `ptrEq_one_byte`) | none | `Specified(0)`, `Specified(1)` | agree, values differ (5) |
| p18_relational_diff_objects | `&x < &y` | outside the overlap; C11 expectation every (6.5.8p5) | none | `Specified(0)` | outside the overlap, not counted (6) |
| p19_unexposed_guess | `*(long*)((uintptr_t)&x - 8)`, unexposed `y` there | every (`IntToPtr.none`; `int_root_unexposed`) | every | `UB043_indirection_invalid_value` | agree |
| p26_switch_duff | Duff's device, `n = 5` | outside the overlap; C11 expectation none, 5 (6.8.4.2; `duff_case_in_loop`) | none | `Specified(5)` | outside the overlap, not counted |
| p27_goto_past_init | `goto` into a block past `int x = 1;`, `if (x)` | outside the overlap; C11 expectation every (6.8.6.1, 6.2.4p6; `Step.condUB`) | every | `UB_CERB004_unspecified__if` | outside the overlap, not counted |
| p28_switch_indet | `switch` on an uninitialised `int` | outside the overlap; C11 expectation every (6.7.9p10; `Step.switchUB`) | every | `UB_CERB004_unspecified__switch` | outside the overlap, not counted |
| p29_goto_back_reenter | backward `goto` out of a block and in again | outside the overlap; C11 expectation none, 3 (6.8.6.1, 6.2.4p6) | none | `Specified(3)` | outside the overlap, not counted |
| p30_switch_continue | `continue`/`break` in a `switch` in a `for` loop | outside the overlap; C11 expectation none, 312 (6.8.6.2, 6.8.6.3) | none | `Specified(312)` | outside the overlap, not counted |
| p31_bool_conv | conversions to `_Bool` of 256, -1 and 0 | outside the overlap; C11 expectation none, 12 (6.3.1.2; `toBool`) | none | `Specified(12)` | outside the overlap, not counted |
| p32_bool_trap_byte | byte 2 stored through `unsigned char`, read as `_Bool` | outside the overlap; C11 expectation every (6.2.6.1p5; no `Decode.bool` rule) | every | `UB012_lvalue_read_trap_representation` | outside the overlap, not counted |
| p36_switch_no_match | no matching `case`, no `default` | outside the overlap; C11 expectation none, 7 (6.8.4.2p5; `switchSkip`) | none | `Specified(7)` | outside the overlap, not counted |
| p37_switch_into_scope | the jump enters the scope of a declaration without an initialiser | outside the overlap; C11 expectation none, 4 (6.8.4.2p7; `Enter`) | none | `Specified(4)` | outside the overlap, not counted |
| p38_switch_promoted_cases | an `unsigned char` controlling expression, `case -1` and `case 255` | outside the overlap; C11 expectation none, 2 (6.8.4.2p5) | none | `Specified(2)` | outside the overlap, not counted |
| p39_switch_past_init | the jump skips an initialiser, then reads the object | outside the overlap; C11 expectation none, an unspecified value (6.8.4.2p7: indeterminate; int has no trap representation; 6.3.2.1p2 does not apply, as `x` is declared with an initialiser) | none | `Unspecified('signed int')` | outside the overlap, not counted; this semantics is stricter (returning an indeterminate value is undefined, `Step.Passable`), and the first slice refuses it (`slice.jump-init`) |
| p40_void_roundtrip | `int *` converted to `void *` and back implicitly and by casts, `struct s *` implicitly and back by a cast | outside the overlap; C11 expectation none, 7 (6.3.2.3p1, 6.5.9p6; `Conv.ptrToPtr`) | none | `Specified(7)` | outside the overlap, not counted |

Summary (also printed by the script): 40 probes, 18 in the overlap. Of
those, 15 agree on the category (p15 and p17 permit different values) and
3 are known disagreements: p04 (Cerberus explores one placement) and p07,
p09 (Cerberus more permissive than C11). p18 is outside the overlap; its
C11 expectation (`every`) differs from Cerberus's `none`. p20-p40 are
outside the overlap; each C11 expectation is Cerberus's
category (p39's is `none`, an unspecified value, although this semantics,
stricter, makes returning it undefined). None was
unsupported or hit the bound, and every result matches
`tests/cerberus/EXPECTED`.

## Investigation of each difference

**(1) p04: spike `some`, Cerberus `every`.** Recorded as a known
disagreement in category, but it is not a semantic
disagreement. Our verdict quantifies over placements: when the two objects
are not adjacent, the program returns 0 without UB. Cerberus explores one
placement, which is adjacent (see *Exploration*), and it reports UB at the
same operation as ours: `q - 1`, after the store through `p` has picked
the upper object (`amb_copy_sub_only_ub`). Restricted to adjacent
placements, our verdict is also `every`. Outcome: consistent; no change.

**(2) p07 and p09: pointer to a dead object compared with `==`, or
converted to an integer. Spike UB, Cerberus defined.** C11 6.2.4p2: "The
value of a pointer becomes indeterminate when the object it points to (or
just past) reaches the end of its lifetime". J.2 lists as undefined "The
value of a pointer to an object whose lifetime has ended is used (6.2.4)".
Comparing the pointer and converting it are uses of that value. Our
semantics makes these uses UB (`PtrEq` and `MemOpUndefined.ptrToInt`
require `LivePtr`), and only copying is defined (p08, where both agree, in
line with the uninitialised-read rule: copies defined, uses not). Cerberus
under the pinned configuration gives the uses a value. That is a more
permissive reading than the standard's, and it does not show that our UB
is unjustified. Outcome: the spike's verdict stands, justified by C11
6.2.4p2 and J.2. The compiler may rely on this UB. Programs that compare
dangling pointers are outside the defined domain, as the standard says.

**(3) p14: same category, different reason.** Both say UB in every
execution. Cerberus names an exceptional condition in the addition. Ours
is the use of a partly indeterminate value (`Val.mixed`) in arithmetic.
Outcome: agree. The reason is not compared.

**(4) p15: spike 42, Cerberus an unspecified `int`.** Neither has UB. Our
rule (MEMORY-SPIKE.md, *Bytes and the uninitialised-read rule*) keeps the
initialised byte through a word-wise copy. Cerberus treats the whole copied
value as unspecified. Within the latitude of C11 6.2.6.1 and DR 451, an
unspecified result admits 42, so our single result is one of the results
Cerberus permits. Outcome: consistent. Ours is deliberately more
determined, so that compiled word-wise copies (for example of a struct
with padding) keep the initialised bytes. No change.

**(5) p17: spike always 0, Cerberus 0 or 1.** Neither has UB. C11 6.5.9p6
lets one past the end of `x` compare equal to `&y` exactly when `y`
immediately follows `x` in the address space. Cerberus places the two
`char` objects one byte apart (*Exploration*), so 1 is a real outcome
there. The spike aligns every block to 8 bytes (`blockAlign`; MEMORY-SPIKE.md,
*Pointer equality never reveals*), so one past the end of a 1-byte object
(1 modulo 8) is never the start of another (0 modulo 8). That is a
legitimate implementation choice of layout, and it makes our result set a
subset of the standard's. Outcome: consistent. This records the obligation
that compiled code must keep every object 8-aligned, as the bridge already
assumes (`Consistent`, `Inv.consistent`); otherwise a target could compute 1
where the source permits only 0. No change.

**(6) p18: relational comparison of pointers to different objects. Outside
the overlap; C11 says UB, Cerberus defined.** C11 6.5.8p5 defines `<` on
pointers only within the same array object (or one past it), or members of
the same structure or union, and ends "In all other cases, the behavior is
undefined". The spike language has no relational pointer operation, so
there is no spike verdict and the probe is not counted; MEMORY-SPIKE.md
records the intended UB. Cerberus under the pinned configuration compares
the addresses. That is a more permissive choice, and the standard does not
require it. Outcome: the C11 expectation is recorded;
`docs/C-SEMANTICS.md` should cite 6.5.8p5 when relational pointer
comparison is added to the full language.

No difference led to a change of our semantics. Every difference is
explained by Cerberus exploring a single placement (p04), by Cerberus
being more permissive than C11 (p07, p09, and p18 outside the overlap), or
by our semantics being more determined within the standard's latitude
(p15, p17).
