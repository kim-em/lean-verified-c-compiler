# The image check's evidence for our common symbols (Q7 PR 2, #1068)

Status: **design section of PR 2** (tracking issue #1068), for review
with full Codex rounds before the implementation. It implements the
interface of docs/design/COMMONS.md (PR #1063, section 8, with sections
4, 5, 6, 9 and 11's PR 2 entry), on top of PR 1 (#1104: `Link.linkWith`,
`Resolution`, `expectedResolution`, `Linked.commonPieces`,
`Linked.commonTails`, `Linked.providerDef`). PR 2 changes no
`VerifiedCCSpec/Correctness.lean` text and no theorem statement; PR 3
(#1076) connects this evidence to `LinkedFrom` and adds the
source-relative part (`CommonEvidenceSrc.needFits`, `wfCheck` on
`srcAt`).

Sources: the ELF gABI (*Symbol Table*: `SHN_COMMON`, `STT_COMMON`,
`STB_GLOBAL` over `STB_WEAK`, the most constraining visibility); the
x86-64 psABI (`st_value` of a common symbol is its alignment;
`SHN_X86_64_LCOMMON`; `R_X86_64_COPY`); the GNU ld manual (*Options*:
`-Map`, `--gc-sections`, `--whole-archive`, `-r`, `-d`, `--sort-common`;
*Simple Assignments*). Every linker fact below was observed with GNU ld
2.41 and GNU as 2.41 (binutils 2.41-50.amzn2023) and GCC 11.5 on this
host (section 10 lists the probes). No formal C semantics and no other
verified compiler was consulted.

## 1. What the check must establish

For an image whose units contribute a common request to some name
(`ourCommonNames units`, computed from the units' definitions of form
`common`, never from the image), an accepted full model verdict
establishes COMMONS.md's `CommonEvidence units img w foreign commons L`
for one witnessed input selection `w`:

* `linked`: `Link.linkWith commons (placedUnits units ++ foreign) envRet
  prof = .ok L`, and the image is `L` as today's verdict states it
  (`ImageFacts`, section 6);
* `contributions`: for each such name, the model's contributions are the
  link's effective static ones, compared through one association
  `w.assoc`;
* `storage`: the image's symbol of each such name is the model's (the
  linker's common allocation, or the exact input provider);
* `provider`: a foreign regular winner's model definition is the
  witnessed input row;
* `sized`: a foreign regular winner has a positive input `st_size`.

When `ourCommonNames units` is empty, the check is today's opaque check,
unchanged (section 5.1). When it is nonempty and any of the evidence
below cannot be established, the image is refused, with a diagnostic
naming the name and the missing fact. The check never falls back to the
single opaque foreign component for such a link.

## 2. What the check reads

Today the check reads the image, `objdump`'s listing and the replayed
units. With commons it also reads, only when `ourCommonNames units` is
nonempty:

1. **GNU ld's link map** (`-Map`), the one the driver already writes
   and reads for every checked link (`Driver/Main.lean`, `mapFile`;
   `UnitRecord.mapOwners`, `mapRows`, `mapNoteRows`);
2. **the selected static inputs' symbol tables**, read from the files
   the map names: each object file, and each archive member as
   `ARCHIVE(MEMBER)` (`UnitRecord.members`, `memberData`, `pickSplit`,
   the existing reading of thin archives included).

On the driver's checked-link path the driver ran the link itself, so
the map is the link's, and the inputs are read right after it. The
standalone check gets two new options:

```
lean-cc --check-image=FILE ... [--link-map=MAP] [--link-dir=DIR]
```

`--link-map` names the link's map; `--link-dir` is the directory the
link ran in, against which the map's relative input paths are read (the
current directory by default). Without `--link-map`, an image check
whose units contribute a common is refused (`commonNoMap`). The
standalone check's correspondence premise (TRUST.md, stated with this
PR) is that the map is the one GNU ld wrote for this image, and that
each file it names held, when the check read it, the bytes the link
read. The driver's path rests on the second half only for the interval
between its own link and its read, as it does today for the unit
records.

`-t` traces and `-y` (`--trace-symbol`) are not read: the map has
everything below, and GNU ld 2.41's `-y` prints `definition of x` for a
common request and a regular definition alike (probe P10), so it does
not tell the forms apart. The forms come from the inputs' own symbol
tables, never from the map's or the image's summary of them.

## 3. The input witness

`InputWitness` (new, `VerifiedCC/Target/CommonEvidence.lean`, trusted
tooling) is the parsed evidence:

```lean
/-- Where an input symbol is defined. -/
inductive InputPlace where
  | undef
  | common (size align : Nat)          -- SHN_COMMON or SHN_X86_64_LCOMMON
  | section (index : Nat) (value : Nat) -- a section of the input
  | other (shndx : Nat)                -- SHN_ABS and any other reserved index

/-- One non-local row of an input's `.symtab`. -/
structure InputSym where
  name : String
  bind : Nat      -- STB_GLOBAL, STB_WEAK, STB_GNU_UNIQUE
  type : Nat      -- STT_NOTYPE, STT_OBJECT, STT_FUNC, STT_COMMON, ...
  vis : Nat
  place : InputPlace
  size : Nat      -- st_size

/-- One selected static input. -/
structure InputObj where
  name : String           -- as the map spells it (`a.o`, `lib.a(m.o)`)
  notes : List String     -- its lean-cc unit records
  secNames : List String  -- section names by index
  syms : List InputSym

structure InputWitness where
  inputs : List InputObj        -- the selected static inputs, in order
  rows : List MapRow            -- input-section rows, kept and discarded
  symRows : List SymRow         -- the symbol rows under each kept row
  allocs : List (String × Nat × String)  -- "Allocating common symbols"
  assigned : List String        -- names a script assignment row sets
```

### 3.1 Selection

The selected static inputs are, in this order:

* each `LOAD` row of the map, in map order, whose file is an ELF
  relocatable object (`ET_REL`), one input per row (an object named
  twice is two inputs, as GNU ld reads it twice);
* for each `LOAD` row naming an archive, at its first such row, the
  members the map's *Archive member included to satisfy reference by
  file (symbol)* table lists for it, in table order. The table lists
  every member GNU ld 2.41 added, a member pulled by a pending common
  (`lib1.a(m1.o)  oursref.o (x)`) and a `--whole-archive` member
  (`lib2.a(m2.o)  (--whole-archive)`) alike (P7, P8).

`LOAD` rows naming a shared object (`ET_DYN`) or a linker script are not
static inputs: a shared library contributes no static contribution
(section 7 covers dynamic binding), and the files a script brings in have
`LOAD` rows of their own. The check refuses (`commonInputUnknown`) when
the map's memory map or discarded list names an owner that is not a
selected input, when an `ARCHIVE(MEMBER)` names no member or several
(`pickSplit`, as today), when an input cannot be read or parsed, and
when an input is LTO intermediate code (a `.gnu.lto_` section, or a
plugin-claimed input) or not an x86-64 `ET_REL`.

The order is not GNU ld's internal file order (GNU ld adds a member
where it extracts it). It matters to no verdict about our names: for a
name with a common request, the resolution is the unique strong
definition, else the common storage, and a weak definition never wins
over a common in either order (probes P1, P2). The order fixes only the
canonical association (section 4), which both sides of `contributions`
read.

### 3.2 Contributions

Each input's rows of a name `n` are read from its `.symtab`, never from
the image or the map. A non-local row (`STB_GLOBAL` or `STB_WEAK`) gives:

| Row | Contribution |
|---|---|
| `SHN_COMMON`, any type (`STT_OBJECT`, GNU as's default, or `STT_COMMON`, `--elf-stt-common=yes`) | `common st_size st_value` |
| `SHN_X86_64_LCOMMON` (`.largecomm`, and GCC's `-mcmodel=medium` commons) | `common st_size st_value` |
| a section index, `STB_GLOBAL` | `strong` |
| a section index, `STB_WEAK` | `weak` |
| `SHN_UNDEF` | none (a reference) |

`func` is `type == STT_FUNC`. For a name in `ourCommonNames`, a row that
is `STB_GNU_UNIQUE`, `STT_TLS`, `STT_GNU_IFUNC`, absolute (`SHN_ABS`) or
in another reserved index is refused (`commonInputForm`): none is a form
the model has. A weak common (`.weak x` with `.comm x`) is refused by
`linkWith`'s `badCommon` (it reaches the model as a weak common row).

`SHN_X86_64_LCOMMON` is read as a common request: GNU ld 2.41 merges
large and ordinary requests into one `COMMON` allocation when one of
them is ordinary (P4: our `.comm x,4,4` with a foreign `.largecomm
x,16,16`, in both orders, gives one 16-byte allocation in `.bss`'s
`COMMON` row). Our units' commons are ordinary, so the allocation of a
name in `ourCommonNames` is always in a `COMMON` row; one found in a
`LARGE_COMMON` row is refused (`commonAllocation`).

`effectiveContributions w` is the list of every selected input's
contributions, each with its input index and its `nth` among the
input's rows of the name. No contribution is dropped: GNU ld resolves
symbols when it loads the inputs, before `--gc-sections` discards
sections, so a definition in a section later discarded took part in the
resolution. A discard touching a name of `ourCommonNames` is refused
instead (section 5.4); the interface's "evidenced discard" set is empty
for those names.

### 3.3 Placements and allocations

From the map, by the columns `mapRowOwner` reads:

* **input-section rows** (`MapRow`): name, owner, output section (none
  when discarded), address and size;
* **symbol rows** (`SymRow`): each row under a kept input-section row
  with an address and a bare name at column 50 (`0x...402020   x`); a
  row with `=` (`x = 0x500000`, `_end = .`) or `PROVIDE` is an
  assignment, and its target is recorded in `assigned`;
* **the common table**: *Allocating common symbols*, one row per
  allocated common, name, size and the file whose `COMMON` holds it
  (`x  0x10  b.o`). GNU ld 2.41 prints it only when it allocates a
  common.

## 4. The association

`w.assoc` maps each model component to an input:

* **our units**, first, by their notes: each unit's input is the one
  selected input whose notes contain the unit's record. The input must
  carry exactly that one note, and its non-local defined rows (name,
  binding, form: section or common with its size and alignment) must be
  exactly the replayed object's (`UnitIdentity`), as multisets. Any other
  case is refused (`commonUnitInput`): an `ld -r` or LTO output in the
  unit's place whose symbol table differs (a partial link of two units,
  or of our unit with a foreign object; `ld -r -d`, which allocates the
  common in the partial object's `.bss`, P9) is refused, while `ld -r` of
  the one unit, which keeps the `SHN_COMMON` row (P9), corresponds as the
  direct object does and is admitted (settled item 7);
* **the evidence components**, next, one for each other selected input
  with a row of a name in `ourCommonNames`, in the order of section 3.1;
* **the opaque component**, last, maps to no input.

Foreign inputs with no row of such a name are part of the opaque
component; they contribute nothing to the names the evidence is about,
on either side.

## 5. The model and the checks

### 5.1 The opaque path

With `ourCommonNames units` empty the check is today's
(`modelWith`, `Link.link` of our placed units and one opaque component),
so `checkFile_nil` and the handoff (`Main/Handoff.lean`) are unchanged.
COMMONS.md section 4's `linkWith []` transfer, which PR 3 applies, has
two premises: no common-form definition (our units have none; the
opaque component's definitions are all regular) and at most one label
of each name in each foreign component. The check now refuses an opaque
component with a repeated label (`opaqueDupLabel`), so the verdict
carries the second premise. The transfer may keep a RELRO range
`Link.link` drops; the check already refuses any dropped candidate
(`relroDropped`), so both links keep every candidate.

### 5.2 The components

With `ourCommonNames units` nonempty:

* **ours**: `place` as today; a unit's common definitions name no label
  (`defNotLabel` exempts them).
* **an evidence component** for input `i`: its rows of each name in
  `ourCommonNames`, in the input's row order (common rows as `form :=
  .common align`, `func := false`, `size := st_size`; regular rows with
  their binding, `func` and input `st_size`). Each regular row's input
  section must have exactly one kept map row (owner `i`, name the
  section's), and that section no other section of `i` of the same name
  (else `commonInputSection`). The component's pieces are those input
  sections as placed (`[addr, addr + size)`, opaque, of the image
  section's kind), with the label of the row's name at `addr + value`,
  and every image symbol of another name inside them, as the opaque
  component carries image symbols today. Same-name rows of one input
  share one label (COMMONS.md section 6); an input whose rows of one
  name are in two sections, or at two values, is refused
  (`commonInputSection`; `linkWith`'s two-label refusal would also catch
  it).
* **the opaque component**: today's `foreignPieces` of the image less our
  pieces, the evidence components' pieces and each common allocation
  `[b, b + s)`; its definitions are today's, less every name of
  `ourCommonNames`.
* **the common bases**: for each name whose `expectedResolution` over the
  model's contributions is `commonStorage s a`, `(n, b)` with `b` the
  image symbol's value. Nothing else is a common in the model: a
  foreign-only common of another name stays opaque image data (COMMONS.md
  section 8: sound for names our units only declare).

The model is `linkWith commons (ours ++ evidence ++ [opaque]) envRet
prof`, and the rest of the check (`check`, relocations, read-back,
`imageProblems`, `ifaceProblems`, `pieProblems`, `sharedExportProblems`)
runs on its `L` as today.

### 5.3 The evidence checks

For each `n ∈ ourCommonNames units`:

* **`contributions`.** `(modelContributions units foreign).filter
  (·.name = n)` equals `(effectiveContributions w).filter (·.name = n)`,
  each mapped through `w.assoc` to `(input, nth, form, func)`. For our
  units this is the replay's correspondence; for the evidence
  components it holds by construction and is checked anyway.
* **`storage`, common storage `commonStorage s a`.** All of:
  * the image symbol `n` is defined, `STB_GLOBAL`, not absolute, of
    type `STT_OBJECT` or `STT_COMMON` (GNU ld 2.41 writes `STT_OBJECT`
    for an allocated `STT_COMMON` input, P5), of `st_size = s`, at `b`
    with `b % a = 0` (`linkWith`'s `commonBase` checks the latter);
  * a kept `COMMON` row of the map, whose owner is an input with a
    common request of `n`, has the symbol row `n` at `b`, and `b + s` is
    at most the row's end and at most the next symbol row's address in
    that row (`--sort-common` reorders the symbols, P6; the rule reads
    the rows as listed);
  * the common table lists `n`, of size `s`, from that owner;
  * no assignment row sets `n` (a script's `x = 0x500000;` gives an
    absolute `x` and no `COMMON` symbol row, P11);
  * `[b, b + s)` lies in one image section that is `SHT_NOBITS`,
    `SHF_ALLOC | SHF_WRITE`, and not `SHF_TLS`.
* **`storage`, a regular winner `regular ⟨i, n, nth⟩`.** For `i` one of
  our units, as today: the image symbol is our label's, which `check`
  compares. For `i` foreign: the image symbol `n` is at the placed
  address of the row's input section plus its value.
* **`provider`.** The model's definition of a foreign winner is the
  input row (size, binding, `func`), and its owner piece is the input
  section as placed: by construction of the evidence component, and
  checked through `L.providerDef n` and `Linked.owners`.
* **`sized`.** A foreign regular winner with input `st_size = 0` is
  refused, before any symbol-row comparison, with its own diagnostic
  (`commonProviderUnsized`). GNU ld 2.41 gives such a winner an
  order-dependent output size (P3), which the model does not predict.
* **The output row of a sized winner** is its input size in every order
  probed (P3: a larger common before and after it, weak definitions
  before and after it), and the model's `L.symbols` row is the
  provider's `SymDef`, so `check`'s symbol comparison refuses a link
  where GNU ld does otherwise. The all-common row is the largest request
  in both orders (P2), which `L.symbols` predicts.

`L.resolution n = expectedResolution … n` then follows from `linked` and
`contributions` by `linkWith`'s definition (COMMONS.md section 8).

**Visibility.** `visProblems` already compares the image's visibility
of every strong or common name our units define with the one they give
it. A foreign hidden weak loser, a hidden strong override, or a hidden
undefined reference makes GNU ld 2.41 write `GLOBAL HIDDEN` (P12), so a
default-visible common of ours is refused there (`visibility`), the
completeness limit of COMMONS.md section 6.

**Alignment and the bias (obligation (a)).** `biasAlignProblems` gets,
for each common base, the allocation's alignment `a` (the largest
request, foreign ones included), so a PIE's `biasAlign % a = 0` covers
the foreign requests (COMMONS.md section 5).

### 5.4 Checkability and discards

* **A common-only unit is checkable.** `CUnit.hasCheckedBytes` counts a
  unit with a common definition, on the driver's checked-link path and
  in `--check-image` (with `-fvcc-require-image-check` the link is then
  checked, not noted as unchecked). DRIVER.md, LINKING.md and TRUST.md's
  descriptions of "nothing to check" gain that third case (routed item
  10 of #1063 round 18).
* **A retained unit whose `COMMON` was discarded** (`--gc-sections` kept
  its code and dropped its unreferenced common: the map lists the
  unit's `COMMON` row among the discarded sections, with a nonzero
  size, and the image has no `n`, P13) is refused
  (`commonDiscarded`): the replay still contributes `n`.
* **A discarded row of a name of ours.** A regular row of a name in
  `ourCommonNames` whose input section is discarded, or a name with no
  kept allocation, is refused (`commonDiscarded`). A zero-size `COMMON`
  row of an input whose request merged into another's allocation may be
  discarded (P13); that alone is no refusal, as long as the allocation
  holding `n` is kept.
* **A unit discarded whole** (`ImageCheck.discards`) is left out of
  `units` as today; if its object has a row of a name in
  `ourCommonNames` of the kept units, the image is refused
  (`commonDiscardedUnit`): its request took part in GNU ld's resolution,
  and the model of the kept units does not have it.

### 5.5 What the theorem states

`checkFileCommons_nil` (PR 2): when the common check of `b` with its
witness `w` returns no problem, there are `L`, `commons` and `foreign`
with `Link.linkWith commons (ours ++ foreign) envRet prof = .ok L`,
`ImageFacts f R L` (the per-`L` conclusions of `checkFile_nil`, factored
out of it so both paths state the same facts), and `CommonEvidence
units img w foreign commons L`, whose fields are stated over the checked
data (`effectiveContributions`, `InputWitness.assoc`, the map rows and
the image symbol). PR 3 relates `placedUnits` to the replay and the
witness to the real link (the correspondence premise).

## 6. Dynamic binding (COMMONS.md section 9)

Keyed by name, for every name of `ourCommonNames units`, whatever its
resolution:

* a `lib` check is refused (`commonShared`);
* the name in `.dynsym`, as a definition or an import, is refused
  (`commonDynamic`);
* an `R_X86_64_COPY` relocation naming it, or one whose target
  `[r_offset, r_offset + size)` (the size of its `.dynsym` symbol) meets
  a common piece of `L` (a split tail included), is refused
  (`commonCopy`). GNU ld 2.41 emits `R_X86_64_COPY x` for our `.comm
  x,4,4` with `movl x(%rip)` against a shared object defining `x`, in a
  PIE and not, and allocates it in `.dynbss` with no `COMMON` symbol row
  (P14).

## 7. Obligation (b): one resolution pass in `linkWith`

PR 1's `linkWith` recomputes `linkContributions cs` (itself quadratic,
`inputDefsFrom`'s `seen.count`) inside `keepsLabel`, `winningDef` and
`commonResolved`, per label and per name: cubic in a component's
definitions, and the opaque component of a hosted link has thousands.
PR 2 restructures it (a trusted change, for the coordinator's approval)
so the resolution is computed once:

* `linkInputs` numbers each row by a per-name counter in one pass
  (`Std.HashMap Label Nat`), not by `seen.count`;
* one table `byName : Std.HashMap Label (List (InputDefId × SymDef))`
  groups the rows, and `resolve n := expectedResolution` of `n`'s group
  is computed once per name;
* `keepsLabel`, `winningDef`, `commonResolved`, `multiplyDefined` and
  `undefinedRef` read the table, not `defsOf` or `linkContributions`.

`Linked.resolution` and `Linked.providerDef` keep their definitions
(they read `Linked.inputs`); a lemma states `byName.getD n [] =
(linkInputs cs).filter (·.2.name == n)`, from which the existing
`LinkWithFacts` and `PieTransfer.Commons` proofs are adapted, and the
PR 1 tests are unchanged. The resolution work is then linear in the
definitions with hash maps; the remaining shared steps (`sortBy`,
`wfErrors`, `eraseDups`) are `Link.link`'s, which today's checker runs
on every link. The PR reports `linkWith`'s time on the largest corpus
link (the tracker's largest program, hosted, with its libc inputs)
beside `Link.link`'s.

## 8. The refusals

Each is a `Problem` with its own constructor and diagnostic:

| Problem | When |
|---|---|
| `commonNoMap` | a standalone check with our commons and no `--link-map` |
| `commonRegistered` | a check with our commons that includes a registered `--unit` (COMMONS.md section 6) |
| `commonInputUnknown` | an owner outside the selected inputs; an unreadable, ambiguous, LTO or non-`ET_REL` input |
| `commonInputForm` | a row of our name that is unique, TLS, IFUNC, absolute or in another reserved index |
| `commonUnitInput` | a unit's note in no input, in several, beside another note, or in an input whose symbol table is not the replay's |
| `commonInputSection` | a regular row of our name whose input section has no unique kept map row, or same-name rows of one input in two places |
| `commonAllocation` | no kept `COMMON` row lists the name at the image symbol, or its extent, size, table row, owner or output section disagrees; a `LARGE_COMMON` allocation; an assignment to the name |
| `commonProviderUnsized` | a foreign regular winner with input `st_size = 0` |
| `commonContribution` | the model's contributions and the witness's differ |
| `commonDiscarded`, `commonDiscardedUnit` | section 5.4 |
| `commonShared`, `commonDynamic`, `commonCopy` | section 6 |
| `opaqueDupLabel` | section 5.1 |

`linkWith`'s own errors (`badCommon`, `commonBase`, `multiplyDefined`,
`duplicateLabel`) are reported through `linkProblems`, as `link`'s are.

## 9. Tests

Levels as the repository has them: `ElfTests` for the symbol readers,
`ImageTests` for the checker on hand-built inputs, `LinkTests` for
`linkWith`, `DriverTests` for parsing and checkability, and a new
real-link script `tests/link-image/commons.sh` in the `link-image` area.
The script assembles hand-written `.comm` units with GNU as, links them
with GNU ld 2.41, and runs a test tool, `vcc-common-evidence`
(`tests/lean/CommonEvidenceTool.lean`, a `lean_exe` like
`vcc-frozen-fixture`, built by `tests/run.sh` for the area). The tool
runs the structural checker directly: the same input collection
`lean-cc` uses, and `checkFileCommons` with units it builds from the
hand-written assembly. It is not `lean-cc --unit`, which refuses our
commons (`commonRegistered`, tested through the CLI). Source-backed CLI
success fixtures come with emission (PR 4, #1077).

Real GNU ld output:

1. a common beats a weak definition: our `.comm x,4,4` with a foreign
   `__attribute__((weak)) int x = 7;`, linked in both orders: the
   program exits with `x` (0), and the check accepts with
   `commonStorage 4 4`;
2. a sized regular winner over a larger common before and after it,
   accepted with the input size as the row; the same with weak
   definitions before and after it, accepted;
3. the all-common row in both orders, accepted;
4. an unsized winner crossed by a two-request permutation in both
   orders, refused with `commonProviderUnsized`, and a direct checker
   test of the gate alone (an `ImageTests` case whose image row is set to
   the model's, so only the gate refuses);
5. a retained unit whose `COMMON` is discarded (`--gc-sections`),
   refused with `commonDiscarded`;
6. a hidden foreign weak loser, a hidden strong override, and a hidden
   foreign reference, of a default-visible common of ours, refused
   (`visibility`);
7. the `STT_COMMON` encoding (`--elf-stt-common=yes`) of a foreign and
   of our request, accepted, its input row read as a common request;
8. `SHN_X86_64_LCOMMON`: a foreign `.largecomm x,4,4` beside our `.comm
   x,16,16`, where the final row is unchanged: accepted, and the
   witness's contributions include the large request (asserted); with
   the request removed from the witness, refused (`commonContribution`);
9. an archive member pulled by our pending common, and one pulled for
   another name carrying a common, and a `--whole-archive` member, each
   in the witness;
10. `ld -r` of our unit alone, accepted; `ld -r -d`, and `ld -r` of our
    unit with a foreign strong `x`, refused (`commonUnitInput`);
11. a shared object defining `x`: `R_X86_64_COPY`, refused
    (`commonDynamic`, `commonCopy`), PIE and not; a `-shared` link,
    refused (`commonShared`);
12. a script assignment `x = 0x500000;`, refused (`commonAllocation`);
13. `--sort-common`, accepted;
14. the PIE bias: a foreign `.comm x,8192,8192` beside ours, refused by
    `biasAlign`; a page-aligned one, accepted.

Unit tests: each `Problem` of section 8 by a minimal mutation of an
accepted witness (an input row's form, a map row's address or owner, the
common table's size, a discarded row, a second note); the opaque path's
`opaqueDupLabel`; `hasCheckedBytes` of a common-only unit; and
`linkWith`'s restructuring, by the PR 1 tests unchanged and a timing
test on a component of many definitions.

## 10. Probes (GNU ld 2.41, GNU as 2.41, GCC 11.5)

`ld -e _start` links of hand-written units unless stated.

* **P1.** `.comm x,4,4` with a weak `x = 7` in `.data`, both orders:
  `x` in `COMMON` of our object, size 4; the program reads 0.
* **P2.** All-common, `.comm x,4,4` and `.comm x,32,32`, both orders: one
  32-byte allocation; the table names the larger request's file.
* **P3.** A strong `x` of `.size 8` with `.comm x,32,32` before and after
  it, with our `.comm x,4,4`, and with a weak `x` before it: output size
  8 in every order. An unsized strong `x` with requests of 4 and 32, or
  2 and 32: output sizes 4, 32, 2, 2, 32 by order.
* **P4.** `.largecomm x,16,16` beside `.comm x,4,4`, both orders: one
  16-byte allocation in `.bss`'s `COMMON` row (the large request's
  file's); `.largecomm` alone: `LARGE_COMMON` in `.lbss`.
* **P5.** `--elf-stt-common=yes`: input `COMMON GLOBAL DEFAULT COM`;
  output row `OBJECT`.
* **P6.** `--sort-common`: the `COMMON` row's symbols by decreasing
  alignment.
* **P7.** A pending common pulls an archive member with a strong `x`;
  the member table lists `lib1.a(m1.o)  oursref.o (x)`.
* **P8.** `--whole-archive`: the table lists `(--whole-archive)`.
* **P9.** `ld -r`: `x` stays `COM`; `ld -r -d`: `x` defined in `.bss`.
* **P10.** `-y x`: `definition of x` for commons and regular
  definitions alike.
* **P11.** A script's `x = 0x500000;`: an absolute `x`, the map's row
  `x = 0x500000`, no `COMMON` symbol row.
* **P12.** A hidden weak loser, a hidden strong override, a hidden
  undefined reference: `GLOBAL HIDDEN`.
* **P13.** `--gc-sections` with an unreferenced `.comm x,4,4` of a kept
  object: its `COMMON` row discarded, no `x`. Two commons of one object,
  one referenced: both kept in one `COMMON` row. Our merged request's
  zero-size `COMMON` row may be discarded with the allocation kept
  elsewhere.
* **P14.** A shared object defining `x` and our `.comm x,4,4` read by
  `movl x(%rip)`: `R_X86_64_COPY x`, `x` in `.dynbss` (owner `crt1.o`)
  and in `.dynsym`, PIE and not.

## 11. Elsewhere

* The reader's kind rule for an allocated `STT_COMMON` final row, and
  function-kind inference only for `STT_NOTYPE` (#1063 round 19's
  routed P2 and its regression), are #1102's (branch
  `q7-stt-common-kind`). PR 2 does not depend on them: GNU ld 2.41
  writes `STT_OBJECT` for every allocated common (P5).
* `needFits`, `wfCheck` on `srcAt`, the strengthened `declsFit` and the
  handoff are PR 3's (#1076).
* CLI success fixtures from C sources are PR 4's (#1077), with
  emission.
