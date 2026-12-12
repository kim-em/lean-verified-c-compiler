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
provenance switch (by comparing runs with and without it). The installed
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
  `.git`), so a `git` pin is used. Resolved dependencies: OCaml 4.14.2,
  dune 3.23.1, lem 2026-05-01, menhir 20260209, zarith 1.14. The binary
  needs the switch's environment (`eval $(opam env --switch=cerberus)`).
  Preprocessing uses the host `cc` (GCC 11.5.0 here) with Cerberus's own
  headers (`-nostdinc`).

## Invocation

```
cerberus --exec --json-batch --mode=exhaustive --std=c11 \
  --impl=gcc_4.9.0_x86_64-apple-darwin10.8.0 --switches=PNVI_ae_udi PROBE.c
```

Each run is bounded by 60 seconds of wall-clock time (`timeout 60`).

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
* **Classification** (`scripts/cerberus-witness.sh`), over the JSON
  records, one per explored execution:
  * `none`: every execution is `Defined`.
  * `some`: some, but not all, executions are `Undefined`.
  * `every`: every execution is `Undefined`.
  * `unsupported`: an `Error` record (a frontend rejection). An example is
    `_Complex`, "feature that will never supported", which no probe uses.
  * `exhausted`: the 60-second bound was hit.

  The spike's verdict uses the same words, taken over all executions of
  our semantics. They are recorded in each probe's `// spike-verdict:`
  line and justified in its `// spike-cite:` line.

`scripts/cerberus-witness.sh [-t SECONDS] [PROBE.c ...]` reruns the probes
and prints the table. It is not part of `tests/run.sh`. Each run takes
about 0.3 s.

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
| p04_onepast_amb_conflict | as p03, then a copy steps back into `lo` | some: UB where adjacent (`amb_copy_sub_only_ub`) | every | `UB046_array_pointer_outside` at `q - 1` | agree within bounds (1) |
| p05_bytewise_copy | `unsigned char` copy of `&x`, deref | none, 5 (`bytecopy_spike`, `Decode.ptrInts`) | none | `Specified(5)` | agree |
| p06_bytewise_onepast | byte copy of `&lo[1]`, store through copy | none, 7 if adjacent (*Pointers through bytes*, `held_deref`) | none | `Specified(7)` | agree |
| p07_dead_ptr_eq | `p == &y`, `p` dangling | every (`PtrEq` needs live operands) | none | `Specified(0)` ×2 | **disagree** (2) |
| p08_dead_ptr_copy | `q = p`, `p` dangling | none (assignment copies the value) | none | `Specified(0)` | agree |
| p09_dead_ptr_toint | `(uintptr_t)p`, `p` dangling | every (`MemOpUndefined.ptrToInt` needs `LivePtr`) | none | `Specified(0)` | **disagree** (2) |
| p10_dead_ptr_deref | `*p`, `p` dangling | every (`Resolve` needs a live block) | every | `UB043_indirection_invalid_value` | agree |
| p11_null_plus_zero | `(char*)0 + 0` | every (`null_add_zero_ub`) | every | `UB046_array_pointer_outside` | agree |
| p12_uninit_char_copy | `p[1] = p[0]`, `unsigned char`, uninitialised | none (u8 read of `undef` is `undef`, storable) | none | `Specified(0)` | agree |
| p13_uninit_char_use | `if (p[0] == 0)`, uninitialised | every (`Step.condUB`) | every | `UB_CERB004_unspecified__if` | agree |
| p14_uninit_long_use | `p[0] + 1`, uninitialised `long` | every (`Val.mixed`; `MemOpUndefined.assign`) | every | `UB036_exceptional_condition` | agree (3) |
| p15_word_copy_partial | `a[1] = a[0]` with only byte 0 set, read byte 0 of copy | none, 42 (`word_copy_keeps_byte`) | none | `Unspecified('signed int')` | agree, values differ (4) |
| p16_dead_slot_reuse | `&x` of two loop iterations equal? | none, 0 or 1 (`reuse_spike` gives 1) | none | `Specified(0)` | agree |
| p17_onepast_eq_char | `&x+1 == &y \|\| &y+1 == &x`, `char` | none, always 0 (`not_mayAlias_one_byte`, `ptrEq_one_byte`) | none | `Specified(0)`, `Specified(1)` | agree, values differ (5) |
| p18_relational_diff_objects | `&x < &y` | every (C11 6.5.8p5; MEMORY-SPIKE.md *Pointer equality never reveals*) | none | `Specified(0)` | **disagree** (6) |
| p19_unexposed_guess | `*(long*)((uintptr_t)&x - 8)`, unexposed `y` there | every (`IntToPtr.none`; `int_root_unexposed`) | every | `UB043_indirection_invalid_value` | agree |

Summary: 19 probes. 14 agree outright. p04 agrees within Cerberus's
exploration bound. p15 and p17 agree on the category but permit different
values. Three disagree: p07, p09 and p18. None was unsupported or hit the
bound.

## Investigation of each difference

**(1) p04: spike `some`, Cerberus `every`.** This is not a semantic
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

**(6) p18: relational comparison of pointers to different objects. Spike
UB, Cerberus defined.** C11 6.5.8p5 defines `<` on pointers only within
the same array object (or one past it), or members of the same structure
or union, and ends "In all other cases, the behavior is undefined". Our
semantics follows the standard (the spike language has no relational
pointer operation, and MEMORY-SPIKE.md records this UB). Cerberus under the
pinned configuration compares the addresses. That is a more permissive
choice, and the standard does not require it. Outcome: the spike's verdict
stands. `docs/C-SEMANTICS.md` should cite 6.5.8p5 when relational pointer
comparison is added to the full language.

No difference led to a change of our semantics. Every difference is
explained by Cerberus exploring a single placement (p04), by Cerberus
being more permissive than C11 (p07, p09, p18), or by our semantics being
more determined within the standard's latitude (p15, p17).
