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
  `fetch:` lines with these checksums. `bench/fetch.sh cerberus` fetches
  them at the commit and verifies them; no other file of the source is
  fetched or read.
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
  watchdog is credited only if its kill is what ended the run: the process
  was still running when it was signalled and its status is death by
  SIGKILL. So a run killed by anything else (the kernel's OOM killer, an
  external `kill`, at any time, even just before the bound or between the
  timeout and the watchdog's kill) is told apart; a run found exited at
  that poll is classified by its real status. From these observations the rules are:
  * `none`: exit 0 and every record `Defined` (with `blocked` false).
  * `some`: some, but not all, records `Undefined`.
  * `every`: every record `Undefined`.
  * `unsupported`: exactly one `Error` record, exit 1, **and** the host
    `cc -std=c11 -pedantic-errors -fsyntax-only` accepts the probe. A
    frontend error on a probe the host rejects means the probe is broken,
    which is a runner error, not an unsupported input. An example is
    `_Complex`; no probe uses it.
  * `exhausted`: the run was still running after the bound and was ended
    by the helper's own SIGKILL.
  * **Runner error** (exit 2), never a category: death by a signal the
    watchdog did not send, any exit status other than 0 and 1 (including
    124 and 137), non-empty stderr (Cerberus warns there, for example on an
    unknown switch name), no records, a non-JSON line, a record with an
    unknown `status` or missing fields, a `blocked` execution, an `Error`
    record next to others, non-contiguous `execution` indices, or all
    `Defined` with a non-zero exit. `-t` must be a positive integer.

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

**Lean check.** Each probe in the overlap is to have a checked Lean
theorem stating its spike verdict, in `VerifiedCC/Spike/WitnessProbes.lean`,
named `probe_<id>_<verdict>`: `<id>` is the `pNN` prefix of the probe's
file name, `<verdict>` its recorded `// spike-verdict:` (`none`, `some` or
`every`). With `--lean-check`, and by default whenever that file exists,
the script requires, for every probe in the overlap that it runs, that the
file declares `theorem probe_<id>_<verdict>` (outside comments) and no
`theorem probe_<id>_X` with another `X`; otherwise it exits 1 (column
`lean`: `MISSING` or `WRONG`). Probes outside the overlap are not checked
(`-`). `--lean-check` with no such file is a setup error (exit 2);
`--no-lean-check` skips the check. The check is by name only: the theorems
themselves are checked by `lake build` (CI and the nightly `long` job), so
the `cerberus` job does not build Lean.

**Self-test.** `tests/cerberus/selftest.sh` runs the helper with fake
Cerberus binaries: one that never exits, under a 1 s bound (`exhausted`);
one whose run is killed from outside by SIGKILL, well before a 30 s bound,
while a child it started still holds its output open (runner error, exit
2); one that exits 137 by itself (runner error); a run that dies of
SIGTERM after the bound, just before the watchdog polls it and just before
its kill (runner error both times; the ordering is made deterministic by
the helper's test-only hook `CERB_WITNESS_SELFTEST_RACE`); and the Lean check
(theorem present; another verdict; a second theorem with another verdict;
theorems only in comments or for another id; check off; no file under
`auto` and under `on`). If the pinned switch is installed it also runs
the real binary on `tests/cerberus/selftest/p90_loop.c`, which loops
forever, with `-t 2`, and expects `exhausted`. Its inputs are in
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
the Lean check on once `WitnessProbes.lean` exists) and the self-test. The opam root is
cached with `actions/cache`, keyed on the commit, the OCaml and opam
versions and the lock file, and saved as soon as the build succeeds.
Expected runtime: about 30-45 minutes with a cold cache (estimated: the
local build took a few minutes on a large machine, and hosted runners have
4 cores); about 2-3 minutes warm (restoring about 2 GB, then the probes).
The CI install steps are derived only from the local install recorded
here, not from Cerberus's build documentation.

## The overlap

A probe is in the documented overlap when the spike language
(`VerifiedCC/Spike/Lang.lean`) can express every operation it uses. Each
probe was checked against `Expr` (constants, variables, `add sub mul and
or xor eq ltu` on integers) and `Stmt` (`load`/`store` at `u8`, `i64`,
`ptr`; `ptrAdd`; `ptrToInt`; `intToPtr`; `ptrEq`; `scope`; `seq`; `ite`;
`loop`; `ret`). Local objects are `scope` blocks; `&x + k` is `ptrAdd`;
`||` is `ite`; `(int)` on the small non-negative values returned is the
identity; the loop bounds `i < 2` and `i < sizeof p` are on non-negative
values, where `ltu` agrees with `<`; the null pointer is `intToPtr 0`
(`Examples.null_add_zero_ub`). Every probe except p18 is in the overlap.
p18 uses relational pointer comparison (`&x < &y`), which the spike lacks
(`ptrEq` is its only pointer comparison). It is marked
`// overlap: outside`, carries a `// c11-expectation:` line instead of a
spike verdict, and is not counted as an agreement or a disagreement.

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

Summary (also printed by the script): 19 probes, 18 in the overlap. Of
those, 15 agree on the category (p15 and p17 permit different values) and
3 are known disagreements: p04 (Cerberus explores one placement) and p07,
p09 (Cerberus more permissive than C11). p18 is outside the overlap; its
C11 expectation (`every`) differs from Cerberus's `none`. None was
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
