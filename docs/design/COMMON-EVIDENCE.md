# The image check's evidence for our common symbols (Q7 PR 2, #1068)

Status: **design section of PR 2** (tracking issue #1068), reviewed with
full Codex rounds before the implementation. It implements the interface
of docs/design/COMMONS.md (PR #1063, sections 4, 5, 6, 8 and 9, and
section 11's PR 2 entry) on top of PR 1 (#1104: `Link.linkWith`,
`Resolution`, `expectedResolution`, `Linked.commonPieces`,
`Linked.commonTails`, `Linked.providerDef`). PR 2 changes no
`VerifiedCCSpec/Correctness.lean` text and keeps every existing theorem
statement but one: `checkFile_nil` gains the conclusion that every
definition of the units is of regular form (section 5.1). It adds the
evidence theorems of sections 5.1 and 5.7. PR 3
(#1076) connects this evidence to `LinkedFrom` and adds the
source-relative part (`CommonEvidenceSrc.needFits`, `wfCheck` on
`srcAt`, the strengthened `declsFit`).

Sources:
- the ELF gABI, *Symbol Table*: `SHN_COMMON`, `STT_COMMON`, `STB_GLOBAL`
  over `STB_WEAK`, the most constraining visibility;
- the x86-64 psABI: a common symbol's `st_value` is its alignment;
  `SHN_X86_64_LCOMMON`; `R_X86_64_COPY`;
- the GNU ld manual: *Options* (`-Map`, `--print-map-discarded`,
  `--gc-sections`, `--whole-archive`, `--just-symbols`, `-r`, `-d`,
  `--sort-common`), *PROVIDE*, *Simple Assignments*.

Every linker fact below was observed with GNU ld 2.41, GNU as 2.41
(binutils 2.41-50.amzn2023) and GCC 11.5 on this host; assembler
defaults (`--elf-stt-common`, chosen when binutils is configured) are
this build's. Section 10 lists
the probes, each with its commands' shape and observed rows. Where a
fact is stated only for the probed links, the check verifies it on each
image instead of assuming it. No formal C semantics and no other
verified compiler was consulted.

## 1. What the check must establish

`ourCommonNames units` is the set of names to which a unit of ours
contributes a common request. It is computed from the definitions of
form `common` of **every recorded unit**, kept or discarded whole
(section 5.6), never from the image. For an image where that set is
nonempty, an accepted full model verdict establishes COMMONS.md's
`CommonEvidence units img w foreign commons L` for one witnessed input
selection `w`, over one byte snapshot `b` of the image (section 5.7).
The implemented structure is `ImageCommons.CommonEvidence units objs f
R fw g L`, where `fw = focusOf units objs (canonWitness w)`: `objs` are
the replayed objects, `f` and `R` the parsed image and its loader view,
`canonWitness w` the witness with its inputs in the order of their
identities, `fw` the focused witness the evidence reads (its relevant
inputs renumbered `0, 1, ...`, their map rows with their statement lines
renumbered, the symbol rows under them, and the common table's rows and
assignments of our names; settled item 16), and `g` the evidence the
pre-model phases gathered from `fw`. Intake on the full witness is a
separate result, `preStage f units (canonWitness w) objs = .ok ()`
(section 5.7 lists what each conjunct says).

* `linked`: `Link.linkWith commons (ours ++ foreign) envRet = .ok L`
  (an executable's profile, the default: section 6 refuses a shared
  object), where `ours` is `place` of the units on the image parsed from `b`.
  Also `ImageFacts f R L listing start iface protos contracts units`:
  the per-`L` facts that `checkFile_nil` states today, factored out and
  parameterised by their inputs, so both paths state the same ones
  (section 5.7).
* `contributions`: for each such name, the model's contributions are the
  link's effective static ones, compared through the association the
  checker derives from the witness (section 4);
* `storage`: the image's symbol of each such name is the model's: the
  linker's common allocation, or the exact input provider;
* `provider`: a foreign regular winner's model definition is the
  witnessed input row, selected by its `InputDefId`;
* `sized`: a foreign regular winner has a positive input `st_size`;
* `notOverridden`: no name of our commons resolves to a foreign regular
  winner (Q7 4c-3: the check then refuses it, `overrideProblems`).

When the set is empty, the check is today's opaque check, unchanged:
it refuses nothing new, and a proved transfer gives its `linkWith []`
witness (section 5.1).

When the set is nonempty and any evidence below cannot be established,
the image is refused. The check never falls back to the single opaque
foreign component. A refusal about a name names it and the missing
fact. A refusal at map or input intake names the map line or the input
(section 8).

Each refusal of a program that GNU ld links is an admission limit,
listed as a completeness limit in TRUST.md; decision 72 (PLAN.md) is the
separate requirement on the source semantics, since a successful GNU ld
link can contain an ISO C violation (C17 6.9p5 across the program,
6.9.2p2 within a translation unit, J.5.11 informative). The
program may well be defined under the supported GNU toolchain's
precedence rules for multiple external definitions (the common extension
C17 J.5.11 records, against 6.9p5; docs/C-SEMANTICS.md); it is just not
one the check accepts.

## 2. What the check reads

Today the check reads the image, `objdump`'s listing and the replayed
units. When `ourCommonNames units` is nonempty it also reads:

1. **GNU ld's link map** (`-Map`). The driver already writes it for
   every checked link and reads it there (`Driver/Main.lean`, `mapFile`;
   `UnitRecord.mapOwners`, `mapRows`, `mapNoteRows`).
2. **The selected static inputs**, read from the files the map names:
   each object file, and each archive member. The existing archive
   machinery is reused (`UnitRecord.members`, `memberData`, `pickSplit`,
   thin archives included).
3. **The replayed objects** of our units, whose symbol tables are
   compared with the inputs (section 4). Today's replay gives a
   `Backend.X64.Obj` (`CUnit.compileRecorded`, the frozen replay) and
   projects it to a `CompiledUnit` (`CUnit.unitOfObj`); neither is ELF.
   When `ourCommonNames units` is nonempty the driver also prints the
   replayed `Obj`'s program with the printer and wrapper the compile
   used (`Obj.asm.print`, as `Driver/Main.lean`'s compile path prints
   it, not `CompiledUnit.asm`, whose `toProgram` prints a common as a
   label), and assembles it into a private scratch object with the
   driver's own assembler (`gcc -c -x assembler`, as for the startup
   object), on all three paths (record, explicit `--c-unit`, frozen).
   The compile's own assembler is not recorded (a `-B` or sysroot
   choice selects it), so nothing assumes the two agree: `UnitIdentity`
   compares the two symbol tables, and an assembler that produced a
   different table makes the check refuse (`commonUnitInput`). The
   check fails closed on a mismatch; it never reads the input's table
   as the replay's. The data flow (`CheckImage.commonInputs`): the
   collector (`CommonEvidence.collectWitness`) is given the image and
   the map first, and reads the selected inputs from them, before any
   replay is assembled; then each replay is assembled
   (`CheckImage.assembleUnitObj`), and what is carried onward is its
   `UnitObj`: the one note and the section and symbol tables read from
   the assembled object (`CommonEvidence.readRelObj`), not its bytes,
   which stay in the scratch directory. On the explicit path the image is read once, and
   that one byte snapshot is given to `place`, `objdump` and the verdict
   (`checkPath`'s snapshot argument, which the explicit path then always
   supplies).

**The driver's path.** The driver ran the link, so the map is the
link's, and it reads the inputs right after the link. That read rests
on one premise: the inputs did not change between the driver's link and
its read. The same premise already covers the unit records.

**The standalone check** gets two new options (a Driver change, sent to
the coordinator as a trusted diff before it is pushed):

```
lean-cc --check-image=FILE ... [--link-map=MAP] [--link-dir=DIR]
```

* `--link-map` names the link's map.
* `--link-dir` is the directory the link ran in. The map's relative
  input paths are read against it (default: the current directory).
* Without `--link-map`, a check whose units contribute a common is
  refused (`commonNoMap`).

The standalone correspondence premise (TRUST.md, stated with this PR)
has two halves:

* **authenticity**: the map is the one GNU ld wrote for this image;
* **retention**: each file it names still holds the bytes the link
  read.

A map is only reusable with its inputs. The driver's maps name its
temporary objects and its private `vcc-start.o`, which it deletes. A
standalone check of such a link therefore needs every object of the
link, the startup object included: the user's own objects (`-c` first,
then link) with a hosted startup or a retained user-supplied
freestanding one. Otherwise it is refused when an input cannot be read
(`commonInputUnknown`). DRIVER.md says so.

**Completeness is checked, not assumed.** An authentic map can still
omit evidence. Under `--no-print-map-discarded` it lists no discarded
input sections, and the heading *Discarded input sections* is absent
both then and when nothing was discarded (P15). So the check never
reads the absence of a row as "kept". Each regular section a placement
needs, and the winning allocation's `COMMON` row, must have exactly one
row, kept or discarded, by the rules of section 5.3 (a merged request
can have no `COMMON` row of its own, P13). A section with no row refuses the image
(`commonMapIncomplete`). The driver's own links already refuse
`--no-print-map-discarded`; the standalone check gets the same
guarantee from the per-section rule.

`-t` traces and `-y` (`--trace-symbol`) are not read. The map has
everything below, and `-y` prints `definition of x` for a common request
and a regular definition alike (P10). The forms come from the inputs'
own symbol tables, never from the map's or the image's summary of them.

## 3. The input witness

`InputWitness` is new (`VerifiedCC/Target/CommonEvidence.lean`, trusted
tooling). It is the parsed evidence:

```lean
/-- Where an input symbol is defined. -/
inductive InputPlace where
  | undef
  | common (size align : Nat) (large : Bool)  -- SHN_COMMON, SHN_X86_64_LCOMMON
  | section (index : Nat) (value : Nat)
  | other (shndx : Nat) (value : Nat)         -- SHN_ABS, any other reserved index

/-- One `.symtab` row (all but `STT_SECTION` and `STT_FILE` rows). -/
structure InputSym where
  index : Nat        -- its index in the input's `.symtab`
  name : String
  bind : Nat
  type : Nat
  vis : Nat
  place : InputPlace
  size : Nat         -- st_size

/-- One section of an input. -/
structure InputSec where
  name : String
  type : Nat
  flags : Nat
  size : Nat
  align : Nat        -- sh_addralign

/-- One selected static input, by occurrence. -/
structure InputObj where
  occ : Nat                 -- the occurrence's identity: distinct, independent of its place in `inputs`
                            -- (the collector numbers archive-table members first, then LOAD objects)
  name : String             -- as the map spells it (`a.o`, `lib.a(m.o)`, a thin member's path)
  notes : List String       -- its lean-cc unit records
  secs : List InputSec      -- by section index
  syms : List InputSym

/-- One row of "Allocating common symbols". -/
structure CommonRow where
  name : String
  size : Nat
  file : String             -- the file of the allocated request, as the map spells it

structure InputWitness where
  inputs : List InputObj
  rows : List MapRow        -- input-section rows, kept and discarded, in map order, each with its statement
  symRows : List SymRow     -- symbol rows under each kept row: (row index, address, text)
  assigns : List Assign     -- active script assignments: (address, target)
  allocs : List CommonRow   -- "Allocating common symbols"
  loads : List String       -- the LOAD rows naming shared objects (for diagnostics only)
  needed : List String      -- the image's direct dependencies: its DT_NEEDED entries
```

The witness holds no association. The checker derives it from the
witness (section 4), and its theorems are stated over the derived
association (settled item 21).

### 3.1 Selection and occurrence

The selected static inputs are:

* each `LOAD` row of the map naming an x86-64 `ET_REL` object, one input
  per row (an object named twice is two occurrences, P16);
* each member listed in the map's *Archive member included to satisfy
  reference by file (symbol)* table. GNU ld 2.41 lists there every
  member it added: one pulled by a pending common (`lib1.a(m1.o)
  oursref.o (x)`, P7), one pulled for another name, and a
  `--whole-archive` member (`lib2.a(m2.o)  (--whole-archive)`, P8).

A member is spelled `ARCHIVE(MEMBER)` for a regular archive. For a thin
archive it is spelled as the member's own path (`fx.o  sf.o (f)`, P17).
The spelling is resolved with the existing rules: `pickSplit` over the
`(` positions for `ARCHIVE(MEMBER)`, and for a plain path, a member of a
loaded thin archive whose file is that path. A spelling that resolves
to no member, to several, or both to a direct `LOAD` object and to a
thin member, is refused (`commonInputUnknown`).

The map's *As-needed library included to satisfy reference by file
(symbol)* table has the archive table's shape, and is read only to make
sure that it holds no archive member: an archive member printed after
that table could not be told from one of its entries, and such a member,
a selected static input, would be missing from the witness. So each of
its entries must name an x86-64 `ET_DYN` file. An entry whose path
(read against the link's directory) is a readable x86-64 `ET_DYN` file
is accepted. GNU ld prints a library there by its `DT_SONAME` (glibc's
is the bare name `libc.so.6`; Ubuntu's GCC passes `--as-needed` by
default), or with no `DT_SONAME` by the file name `-l` found (`libx.so`
for `-lx`, with the row `LOAD ./libx.so`) or the path it was given.
Otherwise an entry with no `/` is accepted when exactly one file among
the `LOAD` rows' shared objects is named by a row whose last path
component the entry is (rows whose files have one real path count once:
GNU ld repeats a library it loads twice, and can spell one file two
ways), and the entry can be no archive member: it is not of the form
`A(M)` (a regular archive's member, nested ones included), its own path
is no x86-64 relocatable object when the map loads a thin archive (whose
members are spelled by their paths), and it reads as no member of a
loaded archive.
Anything else is refused (`commonInputUnknown`). So is a library whose
`DT_SONAME` is not the file name of any `LOAD` row's shared object,
with no shared object of that name in the link's directory: `-lz` alone,
in a link that keeps zlib for a reference, gives the row
`LOAD …/libz.so` and the entry `libz.so.1`.

`LOAD` rows naming a shared object (`ET_DYN`) are recorded in `loads`,
for diagnostics only: GNU ld opens files it does not select (a saved
hosted map lists `libgcc_s` twice under `LOAD`, while the executable's
`DT_NEEDED` names only `libx.so` and `libc.so.6`,
`/var/tmp/1068-probe/p3/c1`). The selected
shared objects are recorded as `needed`, the image's `DT_NEEDED`
entries in order: the direct dependency names, not file identities (two
library builds can share a SONAME, and a dependency can load a
transitive one absent from the list). No shared object needs a static
identity in the witness: section 6 refuses any name of ours in the
image's `.dynsym`, so no library, direct or transitive, binds one, and
section 6's refusals read the image's `.dynsym` and relocations
directly. Rows naming a linker script are
skipped: the files a script brings in get `LOAD` rows of their own.

**Why shared objects need no static evidence.** A shared library takes
no part in the static resolution of a name in `ourCommonNames`, because
the check refuses any such name in the image's `.dynsym` (section 6).
Without a `.dynsym` entry the name is neither imported from a library
nor exported to one, so no library can bind it at run time. A
library's other routes to our storage (a pointer it is handed) are
covered in two periods: until entry to `main`, by the closed-start
premise of TRUST.md (startup and initialisers preserve the visible
initial bytes); after it, by the existing environment model, in which a
foreign access through an escaped pointer is an environment step. Under `--as-needed` the same
procedure applies to the link GNU ld resolved: the evidence reads the
map's selected static inputs and the output's own dynamic tables, both
after that resolution.

The check also refuses (`commonInputUnknown`):

* a memory-map or discarded-list owner that is not a selected input;
* an input that cannot be read or parsed;
* an input that is LTO intermediate code (a `.gnu.lto_` section);
* an input that is not an x86-64 `ET_REL`;
* an input with a row of a name in `ourCommonNames` none of whose
  sections has any map row. GNU ld's `--just-symbols=fx.o` gives
  exactly this: a `LOAD fx.o` row, no section rows, and an absolute
  `x` (P18).

**Occurrences.** The map identifies an input by spelling, not by
occurrence. Two `LOAD a.o` rows give two inputs whose section rows
cannot be told apart. The check refuses (`commonInputAmbiguous`) when
two occurrences share a spelling and either one has a row of a name in
`ourCommonNames` or owns a row the evidence reads. Every other
ownership lookup is then by a unique spelling, so it identifies one
occurrence.

**Order.** `LOAD` rows and the archive table do not give GNU ld's
input order: a member is added where it is extracted, possibly at a
later `LOAD` of the same archive or in a group rescan. Within one
input-section statement without `SORT`, though, GNU ld lists the
matching input sections in its input order (P19: in `s2.o la.a b.o
la.a`, a member extracted at the second listing follows `b.o` in `*(.text
…)`). The *relevant* occurrences are our units' and the evidence
components' (section 4). Their physical order is read from the
statements of the memory map that have no `SORT` and have a row (kept,
or zero-size) for every relevant occurrence (the *covering*
statements). Every covering statement is read, and they must agree:
each lists every relevant occurrence once, all in one order, or the
image is refused (`commonOrderUnknown`). The GNU as and GCC objects
probed carry a `.text`, which the default script's `*(.text .stub
.text.* …)` lists even when empty (P1, P19); an input without a
covering row falls under the refusal below. Without such a statement, or with an
occurrence listed twice in it, the order cannot be identified and the
image is refused (`commonOrderUnknown`), as COMMONS.md section 8
requires. What is established is the **relative physical order of the
relevant occurrences**, which is what the association (section 4) and
every evidence field read; the selected-input inventory (every selected occurrence,
for the owner and occurrence rules) is kept separately, in map order,
and claims no order. The map prints the **effective** selector: with
`--sort-section=alignment`, GNU ld 2.41 prints the default script's
`*(.text .stub …)` as `*(SORT_BY_ALIGNMENT(.text)
SORT_BY_ALIGNMENT(.stub) …)` and lists the sections in sorted order
(P21). So a sorted statement is never read as an unsorted one, on the
standalone path as on the driver's: a link whose only covering
statements are sorted is refused (`commonOrderUnknown`), a confirmed
completeness limit (section 8). This is the one mechanism: the driver
has no separate `--sort-section` check.

**`SHF_LINK_ORDER` is not input order.** GNU ld places a section with
`SHF_LINK_ORDER` in the order of the sections it links to, whatever its
input order, under a statement without `SORT` (P22: `*(.ordered)`
listed `c.o b.o` for inputs `a.o b.o c.o`). So a covering statement
with a row of a relevant input's `SHF_LINK_ORDER` section is no
evidence of the order, and the image is refused (`commonOrderUnknown`);
a reliable order statement is a `SORT`-free one none of whose relevant
rows is such a section. The other reorderings probed do not reach a
`SORT`-free covering statement: `--sort-common` orders symbols within
each `COMMON` row, not the rows; `--section-ordering-file` (upstream
since binutils 2.43; this host's `GNU ld version 2.41-50.amzn2023.0.5`
lists it in `ld --help`, a distribution backport, and the probe ran it)
prints its own statement for each listed section, so no one
`SORT`-free statement covers the reordered inputs; `SORT_NONE` and the
init-priority sorts contain `SORT` and are refused already;
`--enable-non-contiguous-regions` keeps the input order within a
statement (P22).

**An orphan is not input order.** GNU ld places an input section no
statement names (an orphan) in an existing output section of its name,
after that section's last statement, and the map prints its row under
that statement's selector, after the statement's own rows, whatever the
input order (P24: `*(.foo)` listed `a.o`, `c.o`, then `b.o`'s orphan
`.mydata`, for inputs `a.o b.o c.o`). So a covering statement is read
only if its selector is a plain `*(P1 … Pn)`, inside `KEEP` or not, and
each of its relevant rows' section names matches one of the patterns
(`selectorPatterns`, `globMatch`: `*` and `?`; a character class
matches nothing). A covering statement with a relevant row no pattern
names, or with any other selector form (a named file, `EXCLUDE_FILE`,
`INPUT_SECTION_FLAGS`), is refused (`commonOrderUnknown`).

**Split function sections.** An evidence input built with
`-ffunction-sections` (or `-fdata-sections`) has two or more rows under
one covering statement (its `.text` and `.text.f` under `*(.text .stub
.text.* …)`), and such a statement lists it twice, so the image is
refused (`commonOrderUnknown`, "lists a relevant input twice"). Reading
the first row of each input would need GNU ld to list one input's rows
of a statement together, which the check does not establish; it is a
completeness limit (section 8).

The verdict about our names does not depend on the order. For a name
with a common request the resolution is the unique strong definition,
else the common storage, and a weak definition never wins over a common
in either order (P1, P2, P3); `expectedResolution` is order-independent
for such a name. The order fixes the association's component
numbering (section 4), which both sides of `contributions` read, and
the association's relative physical order.

**The order is the associated occurrences' (settled item 16).** The
witness's order is the relative order of the associated occurrences
(our units' and the evidence components'); where the other selected
inputs sit is not established, and the check does not depend on it.
This is proved, not claimed:

* **`checkFileCommons_unassoc_perm`**: for two witnesses `w`, `w'`
  where `w'.inputs` is a permutation of `w.inputs` (`hperm`) and the
  rest of `w'` is `w`'s (`hrest : { w' with inputs := w.inputs } = w`),
  `checkFileCommons … w' objs = checkFileCommons … w objs`. Permuting or
  interleaving the unassociated occurrences, the associated ones
  keeping their relative order, records and rows, is a special case.
  The proof: the check first refuses a witness whose occurrence
  identities (`InputObj.occ`) are not distinct (`occDistinct`), and
  otherwise reads the inputs only in the order of those identities
  (`canonWitness`, a merge sort by `occ`), and two permutations of one
  list with distinct identities sort to one list (`canonInputs_perm`).
* **`checkFileCommons_unassoc`**: for two witnesses `w`, `w'` with
  distinct occurrence identities whose relevant inputs agree (less
  their identities, in order), whose other inputs are a permutation of
  each other, whose relevant rows are equal up to a consistent
  renumbering of their statements' map lines (`renumberStmts`: moving
  an unrelated row across a selector shifts every later line), whose
  rows' owners are a permutation of each other, and whose focused
  symbol rows, allocations and assignments agree:
  the focused witnesses are equal (`focusOf`), the pre-model stage
  passes for one exactly when it passes for the other (`preStage`),
  and `checkFileCommons` accepts one exactly when it accepts the other.
  Renumbering and interleaving the unassociated inputs, and moving
  their rows anywhere, is a special case. When the check refuses, the
  two refusals may name different problems (the weaker form settled
  item 16 admits). Intake reads every input; every later phase reads
  the focused witness only.
* The physical order the check reads is the relevant occurrences' order
  in one `SORT`-free statement (`orderOf`, which keeps only the
  relevant occurrences' rows of that statement); the owner and
  occurrence rules read the inputs' spellings and the rows' owners as
  sets and counts, not positions.
* Any rule that would read an unassociated occurrence's position is a
  refusal, never a verdict that depends on it.

A real-link fixture pins it (section 9, case 24).

### 3.2 Contributions

Each input's rows of a name `n` in `ourCommonNames` are read from its
`.symtab`, never from the image or the map. Only these combinations
are admitted:

| Binding | Section index | Type | Contribution | `func` |
|---|---|---|---|---|
| `STB_GLOBAL` | `SHN_COMMON` or `SHN_X86_64_LCOMMON` | `STT_OBJECT` (this GNU as build's default), `STT_COMMON` (`--elf-stt-common=yes`), `STT_NOTYPE` | `common st_size st_value` | false |
| `STB_GLOBAL` | a section | `STT_OBJECT`, `STT_NOTYPE` | `strong` | false |
| `STB_GLOBAL` | a section | `STT_FUNC` | `strong` | true |
| `STB_WEAK` | a section | `STT_OBJECT`, `STT_NOTYPE` | `weak` | false |
| `STB_WEAK` | a section | `STT_FUNC` | `weak` | true |
| `STB_GLOBAL`, `STB_WEAK` | `SHN_UNDEF` | `STT_NOTYPE`, `STT_OBJECT`, `STT_FUNC`, `STT_COMMON` | none (a reference) | |

`STB_LOCAL` rows are filtered out first, before classification, the
association and the occurrence rules: a foreign `static int x;` is
another object, outside the external `x`'s resolution (C17 6.2.2p2-3).
Any other non-local row of such a name refuses the image
(`commonInputForm`). That includes:

* `STB_GNU_UNIQUE`;
* `STT_TLS` and `STT_GNU_IFUNC`, defined or undefined;
* a common of type `STT_FUNC`;
* an absolute row, or any other reserved index;
* a weak common.

GNU as refuses `.weak` with `.comm` itself. A weak common row (from a
reader or a synthetic fixture) would reach the model and be refused by
`linkWith`'s `badCommon` anyway; the form table refuses it first.

A regular row's section must be one of the input's sections with
`SHF_ALLOC`, without `SHF_MERGE`, `SHF_STRINGS`, `SHF_COMPRESSED` or
`SHF_GROUP`, and the row must fit in it: `value + size ≤
secs[index].size` (else `commonInputForm`). The excluded flags are the
ones under which GNU ld may move bytes inside the section, so offsets
are refused by flag, not by a size comparison.

`SHN_X86_64_LCOMMON` is read as a common request. GNU ld 2.41 merges
large and ordinary requests into one `COMMON` allocation when one of
them is ordinary (P4): our `.comm x,4,4` with a foreign `.largecomm
x,16,16`, in either order, gives one 16-byte allocation in `.bss`'s
`COMMON` row, owned by the large request's file. Our requests are
ordinary, so an allocation of a name in `ourCommonNames` found in a
`LARGE_COMMON` row is refused (`commonAllocation`).

**Definition ordinals.** A row's `nth` counts the input's earlier
*definitions* of the name: admitted rows other than `SHN_UNDEF`, in
`.symtab` order. This is `InputDefId.nth`'s domain, in
`Component.defs` order. Each row also keeps its raw `.symtab` index for
row identity (`InputSym.index`).

`effectiveContributions w` lists every selected input's contributions:
each with its occurrence, its `nth` and its raw index. Nothing is
dropped. GNU ld resolves symbols when it loads the inputs, before
`--gc-sections` discards sections, so a definition in a section that is
later discarded still took part in the resolution (P13). A discard that
touches a name in `ourCommonNames` is refused instead (section 5.6).
For those names the interface's "evidenced discard" set is empty.

### 3.3 The map's records

The map is parsed by the byte columns `mapRowOwner` reads (`mapCols`),
with these records. Anything else inside a table the parser reads is
an error (`commonMapUnreadable`, naming the line).

* **Input-section rows** (`MapRow`): name, owner, output section (none
  in the discarded list), address and size, as `mapRows` reads them
  today, and the **statement** that selected it: the index of the
  nearest selector line above it, with that line's text, so two adjacent selectors, `*(.text.a) *(.text.b)`, are two
  statements even when their rows run on (none in the discarded list).
  A long name is alone on the line before.
* **Selector lines** open a statement for the rows below them: any line
  in an output section that starts with one space and a non-space
  character and is not a row, a symbol row or an assignment (` *(…)`,
  ` KEEP (…)`, a file-qualified ` startup.o(.text.boot)`, an
  ` EXCLUDE_FILE (…) *(…)`, `SORT…` forms). Their text is kept; a
  statement is `SORT`-free when its text contains no `SORT`. A line
  that fits no record of this list is an error, so an unrecognised
  selector is never passed over into the previous statement.
* **Records passed over**, as `mapRows` passes them today, without
  ending the current input-section row: `(size before relaxing)`
  continuation lines, fill rows, `LOAD`, `START GROUP` and `END GROUP`
  rows, `OUTPUT(…)`, and blank lines. Parsing stops at a *Cross
  Reference Table* heading (`--cref`).
* **Output-section headers** are no row of their own, but they end both
  the current statement and the current input-section row: the rows
  and symbol rows after a header belong to no statement and no row
  until the next selector line and input-section row.
* **Symbol rows** (`SymRow`): within a kept output section, a line with
  an address at column 16 and text at column 50 that is not an
  assignment. The text is kept verbatim (a demangled `helper()`, a
  `--print-map-locals` row with its `(local)` marker). Every symbol row
  is kept: the allocation's bounds walk (section 5.3) reads the next
  row whatever its name, and only the *selection* of `n`'s row is by
  exact text. It belongs to the nearest input-section row above it in
  that output section. Fill rows (`*fill*`) and assignment rows may lie
  between a section row and its symbols, and do not end it.
* **Assignments** (`Assign`): a line with an address at column 16 whose
  text at column 50 is one of these forms. Any of them is an active
  assignment of `n`:
  * `n = EXPR`
  * `PROVIDE (n = EXPR)`
  * `HIDDEN (n = EXPR)`
  * `PROVIDE_HIDDEN (n = EXPR)`

  A line whose address column reads `[0x…]` (GNU ld's bracketed form
  of an assignment's final value, where intermediate values were
  discarded) is active too. A line whose address column reads
  `[!provide]` is an inactive
  `PROVIDE` (GNU ld prints it so when the name is already defined, a
  common included, P11) and is not an assignment. Location-counter
  assignments (`. = …`) have no target name.
* **The archive table**: after its heading, one entry per member. Each
  entry is a member spelling from column 0, then the reason (a file and
  a symbol in parentheses, or `(--whole-archive)`) from column 30. When
  the spelling reaches column 30, the reason is on the next line,
  indented. An entry that fits neither shape is an error.
* **The common table**: after *Allocating common symbols* and its
  column heading, one row per allocated common. Each row is a name from
  column 0, then the size (`0x…`) from column 20 and the file from
  column 38. A long name is alone on its line, with the size and the
  file on the next line. GNU ld 2.41 fills this table when it allocates
  the commons, before `--gc-sections` (P13: a discarded allocation still
  has its row). So the table is a pre-GC record. The check reads it
  only beside the kept `COMMON` row and the final ELF, each checked on
  its own.

## 4. The association

The association maps each model component index to an input
occurrence. It is derived in the checker, from the witness, never
supplied with it (settled item 21): `ImageCommons.associate` gives it
as a list of `(component index, occurrence)` pairs, the gathered
evidence holds it (`Gathered.assoc`), and the theorems are stated over
it (`CommonEvidence.assoc`, section 5.7):

* **Our units come first.** Each unit's input is the one selected
  occurrence carrying its record:
  * on the record path, a note equal to the unit's record;
  * on the explicit `--c-unit` path, whose units have no record, a note
    whose unit tag (`Record.tag`) is the replayed unit's tag. The
    replay returns the tag it compiled with and the driver passes it to
    the association explicitly; it is never recovered from anchors, which
    a common-only unit does not have.

  The occurrence must carry exactly one note, and its symbol table must
  correspond to the replayed object's (`UnitIdentity`). Otherwise the
  image is refused (`commonUnitInput`): no such occurrence, several, a
  second note beside it, or a table that differs.
* **The evidence components come next**, one for each other selected
  occurrence with an admitted definition of a name in `ourCommonNames`
  (`evidenceOccs`), in the input order of section 3.1 (`orderOf`).
* **The opaque component comes last** and maps to no input.

Foreign inputs with no row of such a name are part of the opaque
component. They contribute nothing to the names the evidence is about,
on either side.

The association is **total**, and **injective by a check**: each unit's
occurrence is the one carrying its note (`unitProblems` refuses none or
several), the evidence occurrences are those of the other occurrences
that define a name in `ourCommonNames`, and each is numbered once, from
the input order. Uniqueness of each lookup does not make the whole
injective: two units given one replay (one note) each find the same one
occurrence. So three checks keep the construction honest: the input
order must list every relevant occurrence exactly once (`orderOf`,
`commonOrderUnknown`); the input order must give back each evidence
occurrence, by its spelling (else `commonOrderUnknown`); and the
association's occurrences must be distinct (`distinctB`, else
`commonUnitInput`: "two units, or a unit and an evidence input, are
associated with one selected input"). So every occurrence with an
admitted definition of a name in `ourCommonNames` is some component's,
and no two components share one (`WitnessValid.order` states the
distinctness).

**`UnitIdentity`.** Three comparisons, all required:

* **notes**: the input carries exactly one lean-cc unit note: equal to
  the unit's record on the recorded and frozen paths, and with the
  replay's tag on the explicit path;
* **sections**: the allocated sections (`SHF_ALLOC`) of the two objects
  are equal as multisets of `(name, type, flags, sh_size,
  sh_addralign)`, so a section a foreign object adds, even one with only
  `STT_SECTION` or `STT_FILE` rows, is a difference;
* **symbols**: the two symbol tables, without their `STT_SECTION` and
  `STT_FILE` rows, are equal as multisets of these projections:

  * name, binding, type and visibility;
  * place: a section, by its name (with the section's type and flags)
    and the value; or common with its size, alignment and `large`; or
    undefined, or absolute with its value;
  * `st_size`.

Values are offsets within their section. `ld -r` of the one unit keeps
each row's projection (P9: a `.comm` stays `COM` with its size and
alignment, and a regular row keeps its section name and offset), so it
corresponds as the direct object does and is admitted (settled item 7).
Each of these changes the note, the sections or a projected row and is
refused (`commonUnitInput`):

* `ld -r -d`, which allocates the common in the partial object's `.bss`
  (P9);
* a partial link of two units (two notes, whatever the rows);
* a partial link of our unit with a foreign object that changes a
  projection, including one that adds only an allocated section with
  `STT_SECTION` and `STT_FILE` rows (the section comparison);
* LTO output.

A partial link whose result matches every projection is admitted, by
COMMONS.md's correspondence rule: the final link sees it as one input
that corresponds to the unit. For example, our noted `.comm x,16,16`
partially linked with a note-free object holding only `.comm x,4,4` and
empty sections gives the same note, sections and `x` row.

The control is `ld -r` of the one unit, whose note, allocated sections
and projected rows are unchanged (P9), accepted.

## 5. The model and the checks

### 5.1 The opaque path

With `ourCommonNames units` empty, the check's model is today's:
`modelWith`, then `Link.link` of our placed units and one opaque
component. The handoff (`Main/Handoff.lean`) keeps its statements;
`checkFile_nil` keeps its statement but for one added conclusion, that
every definition of the units is of regular form (the legacy gate,
section 2). The opaque path gains **no new check and no new
refusal**: nothing main accepts today is newly refused (settled ruling,
/var/tmp/1068-settled.md item 13). Its `linkWith []` witness is proved,
not checked.

**The opaque transfer obligation.** PR 2 extends PR 1's
`LinkWithFacts.linkWith_nil_of_link` and splits it (settled items 18
and 20):

* **Labels: `linkWith_nil_of_link h hreg hlab`**, the base theorem. From
  `h : link cs envRet prof = .ok L`, `hreg : AllRegular cs` and `hlab :
  DupLabelsKept cs`, `linkWith [] cs envRet prof` succeeds with every
  conjunct of the transfer but RELRO. `DupLabelsKept` replaces the
  premise `∀ c ∈ cs, c.foreign → c.labels.Nodup` by the weaker one
  `linkWith` actually needs: for each foreign component `i` and each
  name `l` it labels twice (`dupLabels`) and defines by a regular row,
  `keepsLabel cs i l`. `linkWith` refuses a repeated foreign label only
  when the component loses the name (its `twoLabels`); when the
  component keeps it, both `link` and `linkWith` see the repeat in
  `Linked.wfErrors`, so `link`'s success already excludes it. The old
  premise implies the new one (`dupLabelsKept_of_nodup`).
* **RELRO: `linkWith_nil_of_link_relro h hreg hlab hdis`**, the corollary
  that carries `L'.relro = L.relro`, under `hdis :
  RelroApartFromForeign cs`: no nonempty range of a component meets a
  nonempty piece of another foreign component. That is the one overlap
  on which `Linked.relroCandidates cs` (any other component's piece
  drops a range) and `Linked.relroCandidatesWith cs []` (only another
  nonforeign component's piece does, and there are no common pieces)
  disagree (`relroCandidatesWith_nil`); `relroKept`'s writable-extent
  filter reads only what the base theorem already shows equal. Without
  a premise the equality fails (`LinkTests.relro_transfer_needs_nonforeign_empty`,
  `LinkTests.relro_transfer_needs_one_foreign`).
* **The one-foreign corollary,
  `linkWith_nil_of_link_relro_of_one_foreign`**: `hdis` follows from
  `hro` (every nonforeign component has `relro = []`) and `hone` (at
  most one component is foreign), by `relroApart_of_one_foreign`.

`checkFile_nil_linkWith` (`VerifiedCC/Target/ImageOpaque.lean`)
discharges the premises from what an accepted opaque verdict already
establishes:

* every definition is regular (`hreg`): our units' by the legacy gate
  (`commonEntry`), the foreign component's by construction;
* our placed components have `relro = []` (`place`), and `fc` is the
  only foreign component, which give `hdis` through
  `relroApart_of_one_foreign`;
* `fc` defines no name our units define strongly (`fsyms` excludes
  `strongOurs`), so `fc` loses a name only to an earlier weak row of
  ours, and an accepted verdict has `weakTies = []`, which refuses
  exactly a weak `fsyms` row of a name a unit defines weakly. Hence
  `keepsLabel` holds for every name `fc` defines, repeated or not
  (`dupLabelsKept_ours_fc`).
  `envRet`'s label is added only when no `fsyms` row has the name, so
  it repeats nothing.

If the proof does not fit PR 2, the work stops and is reported to the
Q7 agent; no check replaces it (item 13).

**The legacy entry is gated.** `ImageCheck.checkFile`, the existing
full-check API, reads every definition as regular (`Link.link`), so a
unit with a common-form definition could pass it without a map, a valid
common or a `linkWith` witness. `checkFile` therefore refuses any unit
with a common-form definition (`commonEntry`). The problem is added to
the problem list, not returned early: the model and the ABI checks
still run and report, so `checkFile_model`, `checkFile_arity` and
`checkFile_sse` keep their statements (a legacy fixture with a common
and a conflicting `get:1` contract reports both `arity` and
`commonEntry`). The common-aware
entry (`checkFileCommons`) is the only one that admits them; the
driver dispatches on `ourCommonNames`. `checkFile_nil` gains one
conclusion, `∀ u ∈ units, ∀ d ∈ u.defs, d.form = .regular`, its
statement otherwise unchanged. A model that does not build (`Link.link`
has no common, so a common-only unit's label is not a definition there)
returns its own problems before the append, without `commonEntry`; the
verdict is a refusal either way. The legacy gate's test calls
`checkFile` itself and observes `arity` and `commonEntry` from one call
(`ImageCommonsTests.legacy_gate`). The same test turns a labelled
regular `x` of a passing fixture into `.common 4` and asserts
`commonEntry`.

A new theorem, `checkFile_nil_linkWith`, gives `Link.linkWith [] (ours
++ [fc]) envRet = .ok L'` with `ImageFacts f R L'` beside today's
`link` witness, by the extended transfer above. So every accepted verdict carries a `linkWith` witness
at the PR 2 boundary, and PR 3 needs no further transfer for it.

### 5.2 One model builder for both paths

There is no shared builder with an evidence argument. `modelWith` gains
only the link it calls, `lk` (default `Link.link`; the opaque path's
`linkWith []` transfer of section 5.1 instantiates it). The common path
has its own builder, `ImageCommons.modelCommons`, which reconstructs the
common-aware model from the gathered evidence: the evidence components,
the reserved ranges (each evidence piece, and each common allocation
`[b, b + s)`), the evidenced names (`ourCommonNames units`) and
`commons`, and runs the same model-stage steps as `modelWith`.

Every step of `modelCommons` runs on the full component list `ours ++
evidence ++ [opaque]`:

* `place`;
* the foreign symbols `fsyms` and their contracts (`fdefs`, the
  `STT_NOTYPE` rule included);
* the `envRet` label;
* `foreignMissing`, `contractProblems`, `visProblems`, `weakTies`,
  `symTypeProblems` (on the new link's winners: `winningDef` through
  `L.providerDef`, and the common output rows);
* `alignErrors` of `placements`;
* `relroDropped`;
* `arityProblems protos foreign` and `sseProblems foreign`, which
  `checkFile` runs after the model today, run on the common path too,
  with the same `protos` and `foreign` (the explicit path's
  `--foreign` contracts and the units' prototypes), and their inputs
  are parameters of `ImageFacts` (section 5.7).

The **RELRO candidates** stay on the opaque component, which carries
them today.

**Each final symbol is classified once.** `fsyms` and `fdefs` are
computed as today (the foreign symbols outside our pieces, with their
contracts and the `STT_NOTYPE` rule), except that symbols inside a
common allocation are left out, as symbols inside our pieces are today.
Then every symbol of `fsyms` whose name is in `ourCommonNames` is
removed from every reconstructed definition list: an evidenced name's
definitions are only its witnessed input rows (so a foreign strong `x`
that wins is defined once, by its row, not again by its final symbol).
Each remaining symbol, with its `fdefs` entry (contract included), goes
to the component whose piece holds its address:

* **in our pieces**: none, as today;
* **in an evidence piece**: that evidence component (an unrelated
  callable `helper` in the same input section keeps its contract);
* **in a common allocation**: none; it was left out above, as a symbol
  inside our pieces is today. Only the allocation's own label `n` is placed there, by
  `commonPiecesFor`. GNU ld's `_edata` and `__bss_start` at `x`'s base
  (P1, P2) are such symbols. A reference of ours to one of them then
  gets `undefinedRef`, as a reference into our own pieces would today;
* **elsewhere**: in the opaque component, as today.

The `envRet` label is looked up in the same way, so it is found in an
evidence piece too.

**An evidence component** for occurrence `i` has:

* **definitions**: its rows of each name in `ourCommonNames`, in
  `.symtab` order. A common row becomes `form := .common align`, `func
  := false`, `size := st_size`. A regular row keeps its binding, its
  `func` and its input `st_size`. These come first, then the
  remaining final symbols assigned to its pieces, above;
* **pieces**: one per `(i, section index)` holding a regular row of
  such a name. The piece is the input section as placed (phase 2 of
  section 5.3),
  opaque, of the image section's kind. It carries one label per
  distinct `(name, offset)`: same-name rows at one offset share it, and
  each keeps its own `InputDefId`;
* **a refusal**: rows of one name at two places (two sections, or two
  offsets) refuse the image (`commonInputSection`). COMMONS.md
  section 6 requires one label per name per foreign component, and
  `linkWith`'s two-label refusal would also catch it.

**The opaque component** is today's `foreignPieces` of the image, less
our pieces and the reserved ranges. Its definitions are today's, less
every name in `ourCommonNames` and every symbol in a reserved range.

**The common bases** come from the pre-model phase below: for each
name whose witness-predicted resolution is `commonStorage s a`,
`(n, b)` with `b` the allocation that phase evidenced. Nothing else is
a common in the model. A foreign-only common of another name stays
opaque image data, which COMMONS.md section 8 shows is sound for names
our units only declare.

The model is `linkWith commons (ours ++ evidence ++ [opaque]) envRet`,
an executable's profile (`ImageCommons.modelLink`, through
`linkWithFast`, section 7). The rest of the check runs on its `L` as today:

* `check`;
* the relocation check;
* the read-back;
* `imageProblems`;
* `ifaceProblems`;
* `pieProblems`, with obligation (a), below;
* `sharedExportProblems`.

`symTypeProblems` leaves the evidenced names to the final-row check of
section 5.3, which owns their size and kind (`modelCommons` filters
them out of its components' definitions before the scan, so their
winners are not resolved there). `check`'s symbol comparison
(`checkFast`, in `postProblems`) runs over the whole model, evidenced
names included; phase 4 (the final-row check) runs before it, in
`commonStage`, so a name whose final row disagrees is refused with
`commonRow` first, and `postProblems` is reached only when every
evidenced name passed it.

**Splitting foreign pieces.** An evidence piece is cut out of the
opaque piece it would otherwise belong to. A foreign declare-only
object whose declared source extent (its declaration's size, not the
image's recorded `st_size`) runs across the boundary of an evidence
piece (an assembly `table` spanning two input sections, the second
holding a losing weak `x`) then spans two foreign pieces, and
`declsFit`, which places a source extent in one piece, refuses it. This
is an admission limit, listed in section 8's limits and TRUST.md, with
an `ImageCommonsTests` fixture (`split_pieces`).

### 5.3 The evidence checks

The checks run in phases. Each fact has one owner (the last paragraph
of this section).

**Phase 1: before any model.** The dynamic refusals of section 6, on the
parsed ELF, then intake (sections 3 and 4), then assignments: any active
assignment whose target is a name of `ourCommonNames` refuses the image
(`commonAssigned`), whatever the resolution. A script's `x = 0x500000;`
gives an absolute `x` (P11), and an assignment at a regular winner's
address would otherwise leave the address check true.

**The image row of `n`** is selected once, here, from the parsed
`.symtab` (`f.symbols`), independently of the reader's `R.symbols`
(whose `localCandidate` filter, after #1102, admits a localised
`STT_COMMON` row as an object's, but drops other local rows the
selection below reads).
`STT_FILE` and `STT_SECTION` rows are filtered out first, as the reader
does. The row is the one defined non-local row of `n`; else the one defined
local row of `n`; else none. Two candidates refuse
(`commonAllocation`). A local row is selected whatever the visibility
our units give `n`, and judged later: the allocation (or the winning
row's placement) must put it where the evidence does, and the model's
`visProblems` then admits it as a hidden name's localisation, or
refuses a default name's (`defaultLocalized`, case 6), so that a
localised default common is not preempted by the allocation's "no
final symbol" (`commonAllocation`). The final row's binding admits
`STB_LOCAL` only for a hidden name. A local `n` of another kind, such
as a foreign file-scope `static int x` (a distinct object, C17
6.2.2p2-3), fails the allocation or placement comparison, or the model's
reading (the reader does not let a localised row stand for a foreign
definition). Every
later phase reads this row. A selected row of type `STT_COMMON` is
read as an object's, by #1102's kind rule (`Elf.objType`; the reader
reads it so on every path, the localised one included), and phase 4
compares its kind, not its type byte (`sameKind`).

**Request validity**, still in phase 1: every common request of an
evidenced name, winning or losing, has a positive size and a
power-of-two alignment (`SymDef.commonValid`'s conditions); otherwise
the image is refused with `linkWith`'s own `badCommon`, before any
allocation arithmetic reads the request.

**Phase 2: the witness's resolution and placements, still before the
model.** For each `n`, the witness's contributions give a predicted
resolution, from the index (section 7). The image symbol of `n` is the
row phase 1 selected.

* **The provider-kind guard.** If the prediction is a regular row that is
  `STT_FUNC`, or `STT_NOTYPE` with a function contract (a `--foreign`
  contract, or a prototype our units give), the image is refused
  (`commonProviderKind`). This is the checker's evidence rule, not a
  `linkWith` refusal: `linkWith`'s resolver picks the unique strong row
  whatever its `func`, so a strong function can win over an object
  common in the model, and the guard refuses it. Where both
  declarations are C declarations of the same entity, they are also
  incompatible (C17 6.2.7p2). Running before the model, the guard also
  keeps `linkWith`'s `noArity` from preempting the diagnostic. An
  `STT_NOTYPE` winner with no contract is read with `func = false`
  (section 3.2), and its raw type is kept for the final-row check.
* **Every regular row's placement**, losers included, for each
  `(occurrence, section index)` holding a regular row of `n` (the
  evidence pieces' sections, and our units' sections of a winning
  row):
  * no row of that input section in the map: `commonMapIncomplete`;
  * a row only in the discarded list: `commonDiscarded` (GNU ld resolved
    with the row; it took part, and its piece is gone);
  * more than one row, another section of that occurrence with the same
    name, or a map size other than the input section's `sh_size`:
    `commonInputSection`;
  * otherwise the kept row at `A` with its output section, cached; the
    piece is `[A, A + sh_size)`. The section's flags already exclude
    the ones under which GNU ld moves bytes (section 3.2), and each
    row's extent `[value, value + st_size)` is inside the section.
* **Common storage `commonStorage s a`.** The allocation is classified
  before the bases exist, starting from the allocation itself: the
  common table's one row for `n` (written before garbage collection)
  gives its owner `F` and size; no row, or two, is `commonAllocation`.
  Then:
  * a kept `COMMON` row of `F` with a symbol row `n` (the allocation was
    kept) and no image symbol of `n` (a `--retain-symbols-file` or
    stripped output): `commonAllocation`, naming the missing final
    symbol;
  * no kept `COMMON` row of any occurrence has a symbol row `n`, no
    image symbol of `n`, and `F`'s `COMMON` row is in the discarded
    list: `commonDiscarded` (P13: `--gc-sections` kept the unit's code
    and dropped its unreferenced common). A discarded row of another
    occurrence, or another name's discard in `F`, is not attributed to
    `n`;
  * no kept row for `n`, no image symbol, and no discarded `COMMON` row
    of `F` (with the discarded list suppressed, P15):
    `commonMapIncomplete`;
  * otherwise all of the following, or `commonAllocation`:
    * the image symbol is defined in an ordinary section index (not
      `SHN_ABS` or any other reserved index), at `b`. Its binding and
      visibility are not tested here: visibility is `visProblems`'
      (section 5.4) and binding the final row's, so a `GLOBAL HIDDEN`
      row of a default common (P12), a hidden undefined reference's
      effect, and a localised default common each report `visibility`
      or `defaultLocalized`, not `commonAllocation`;
    * exactly one kept `COMMON` row `R` has a symbol row `n`, and there
      is exactly one such symbol row; it is at `b`, with `R.addr ≤ b`
      and `b + s ≤ R.addr + R.size`, and `b + s` is at most the address
      of the next symbol row of `R` after `n`, whatever that row's name
      (a foreign-only `y` bounds `x` too), in listed order
      (`--sort-common` reorders the symbols, P6); `R`'s owner is an
      occurrence with a common request of `n`;
    * the image section the symbol's `st_shndx` names has the name
      `R.out`, contains `[b, b + s)`, and is `SHT_NOBITS`, `SHF_ALLOC |
      SHF_WRITE` and not `SHF_TLS`;
    * the common table has exactly one row for `n`, with size `s` and
      `R`'s owner spelling;
    * `b % a = 0` (so `linkWith`'s `commonBase` cannot fire first).

  Then `(n, b)` is a common base.

**Phase 3: the model**, `linkWith` (section 5.2); its own errors are
reported through `linkProblems`.

**Phase 4: after the model**, for each `n`, keyed by `L.resolution n`.

* **`contributions`.** Each side's rows of `n` are canonicalised as
  `(component index, nth, form, func)`, sorted by component index and
  then `nth`:
  * the model side: `(linkInputs cs).filter (·.2.name = n)`, by the
    component index of `InputDefId`, each row projected through
    `SymDef.contribution`, so a common carries its size as well as its
    alignment (the raw `SymDef.form` holds only the alignment);
  * the witness side: `effectiveContributions w`, each occurrence
    mapped to its component through the inverse of the association
    (total by section 4).

  The two lists must be equal (`commonContribution`). For our units this
  is the replay's correspondence. For the evidence components it holds
  by construction, and it is checked anyway. With them equal,
  `L.resolution n` is phase 2's prediction.
* **`storage` for a foreign `regular ⟨i, n, nth⟩`.** The row is selected
  by identity, never by name: component `i`'s `nth` definition of `n`,
  whose occurrence is the association's for `i`, gives its raw `.symtab` index, its
  section `k` and its value. The image symbol is defined at `A + value`
  (`A` from phase 2's cached placement of `k`), in the image section
  named by the row's output section, which contains `[A, A + sh_size)`
  (`commonProvider` otherwise).
* **`storage` for our own `regular ⟨i, n, nth⟩`.** The same, through
  `InputDefId` and the association: unit `i`'s occurrence, its `nth` row of `n`,
  phase 2's placement of its section, and the image symbol at `A +
  value`. In addition the placed label `n` of our unit (`place`, at the
  anchor's address plus the label's layout offset) must be at `A +
  value`. So the witness, the placed unit and the image agree on the one
  address, and a witness whose kept row is shifted while the ELF, the
  input table and the placement are unchanged is refused
  (`commonProvider`).
* **`provider`.** For a foreign winner, `L.providerDef n` must be the row
  selected by `InputDefId`, with its size, binding and `func`, and
  `Linked.owners` must give that row's piece component `i`
  (`commonProvider`). Both are compared against the witness row, not
  looked up by name; a weak and a strong `x` with different sizes at
  one place are told apart by `nth`.
* **`sized`.** A foreign regular winner whose selected row has `st_size
  = 0` is refused, before the final-row comparison, with its own
  diagnostic (`commonProviderUnsized`). GNU ld 2.41 can give such a
  winner an output size that depends on the input order (P3), which the
  model does not predict.
* **The final row.** For each evidenced name the check compares the
  image symbol's row explicitly (`commonRow`). It runs before `check`'s
  generic symbol comparison (section 5.2), so that this check owns the
  raw ELF type, the provenance (the witness row, not a name lookup) and
  the diagnostic's precedence; it checks
  everything `LinkCheck.symOkWith` checks for an object symbol, so `check
  L R = []` still holds of every accepted image, and the theorem states
  it:
  * the address is `L.addr n` (phase 4's `storage` already ties it to
    the witness);
  * `st_size` is `s` for common storage, or the selected row's
    `st_size` for any regular winner, foreign or our own, and equals the
    size of `n` in `L.symbols`. For our own winner the selected row is
    the replayed unit's, through `InputDefId`, so a changed output
    `st_size` alone is refused;
  * the binding is `STB_GLOBAL`, as `L.symbols`' strong symbol requires,
    or `STB_LOCAL` for the localised row phase 1 admits for a hidden
    name of ours; a `STB_WEAK` final row is refused, whatever its
    visibility;
  * `LinkCheck.symOkWith` on the loader-view row, `R.symbols`' entry
    for `n` (whose size the reader may adjust, as for a zero-size row it
    extends to its section), against `L`'s: the raw comparisons above
    own the diagnostic, and this one establishes `check L R = []` for
    the evidenced names without a raw-to-loader equivalence proof. GNU ld 2.41 gives a sized
    winner its input size in every order probed: a larger common before
    and after it, a weak definition before and after it (P3). The
    all-common row is the largest request in both orders (P2). The
    check still compares, so a link where GNU ld does otherwise is
    refused.
  * The kind is an object's, `STT_OBJECT`, which GNU ld 2.41 wrote for
    every allocated common probed (P5), or, for a regular winner, the
    selected row's own type (`STT_OBJECT`, or `STT_NOTYPE` with no
    function contract), but for an `STT_NOTYPE` row in a section without
    `SHF_EXECINSTR`, for which GNU ld 2.41 writes `STT_OBJECT` (P23;
    `winnerOutType`). The probe gave `STT_OBJECT` in `.text` too; the
    rule is narrower and refuses that case (`commonRow`). The kind is #1102's reader's (`sameKind`): the
    expected type itself, or, for an object, either object type
    (`STT_OBJECT` or `STT_COMMON`). So a final `STT_COMMON` row is an
    object's on this path as on the reader's (`Elf.File.localCandidate`
    admits a localised one as an object, for `visProblems` and
    `check`).

**Which guard reports.** The phases above are the order. Within them:
the dynamic refusals; intake (`commonMapUnreadable`,
`commonInputUnknown`, `commonInputAmbiguous`, `commonOrderUnknown`,
`commonInputForm`, `commonUnitInput`); `commonAssigned`; the image
row's selection; request validity (`badCommon`); the
provider-kind guard; placements (`commonMapIncomplete`, then
`commonDiscarded`, then `commonInputSection`); the allocation
(`commonDiscarded`, `commonMapIncomplete`, `commonAllocation`, which
does not test the image row's size, type, binding or visibility);
`linkWith`'s errors and the model-stage problems, `visibility` and
`defaultLocalized` among them;
`commonContribution`; `commonProvider`; `commonProviderUnsized`;
`commonRow`. Each focused test holds every earlier guard satisfied.
Phases 1 to 3 are global: each runs over every evidenced name before
the next phase starts, so one name's intake or allocation refusal
reports before another name's phase-4 one. Phase 4 is per name: for
each name in turn, `commonContribution`, `commonProvider`,
`commonProviderUnsized` and `commonRow`, and the next name's problems
follow.

`L.resolution n = expectedResolution … n` then follows from `linked` and
`contributions` by `linkWith`'s definition (COMMONS.md section 8).

### 5.4 Visibility

`visProblems` compares the image's visibility of every strong or common
name our units define with the visibility they give it, on the
component list of section 5.2:

* A default-visible common of ours whose image row is `GLOBAL HIDDEN` is
  refused (`visibility`). GNU ld 2.41 writes that row when a foreign
  hidden weak loser, a hidden strong override or a hidden undefined
  reference is present (P12). This is the completeness limit of
  COMMONS.md section 6.
* A default-visible common of ours that the image localises is refused
  (`defaultLocalized`), as for any default definition of ours today.
* A hidden common of ours (`CompiledUnit.hidden`) is admitted on a
  `GLOBAL HIDDEN` row, or on the localised row `visProblems` admits.

The storage check reads the same row (section 5.3).

### 5.5 Alignment and the bias (obligation (a))

For each common base `(n, b)`, the allocation's alignment `a` (the
largest request, foreign ones included) is passed to
`biasAlignProblems`, on both the reference path (`pieProblems`) and the
fast one (`pieProblemsFast`), from the same `L.resolution`. So a PIE's
`biasAlign % a = 0` covers the foreign requests (COMMONS.md section 5).
`ImageFacts` keeps the checked divisibility for each common base, for
PR 3's rebasing.

### 5.6 Checkability and discards

* **A common-only unit is checkable.** `CUnit.hasCheckedBytes` counts a
  unit with a common definition. This applies on the driver's
  checked-link path and in `--check-image`, on its explicit
  (`--c-unit`) and recorded paths. Under `-fvcc-require-image-check`,
  such a link is checked, not noted as unchecked. The descriptions of
  "nothing to check" gain this third case in:
  * DRIVER.md (both places);
  * LINKING.md;
  * TRUST.md;
  * IMAGE-CHECK.md section 6;
  * DRIVER.md's PIC table, its shared-object refusal list and its
    driver-action table, with the explicit `--c-unit` and
    `-fvcc-require-image-check` descriptions;
  * DRIVER.md's discard classification and its explicit-unit
    description, which equate a piece-free unit with declarations alone;
  * COMPILER-ARCH.md's classification of a kept unit without code or
    data as unchecked.

  This is routed item 10 of #1063 round 18.
* **The trigger survives the discard filter.** `ourCommonNames` is taken
  over every recorded unit before `ImageCheck.discards` filters out the
  units discarded whole. A unit discarded whole that has a common
  definition is refused (`commonDiscardedUnit`). Its request took part
  in GNU ld's resolution, before GC, and may have set the allocation's
  size (P13: our `.comm x,32,32` in a unit whose code is collected,
  beside a referenced foreign `.comm x,16,16`, gives a 32-byte `x`). The
  model of the kept units does not have it. So such an image never
  reaches the opaque verdict.
* **A common-aware discard classification.** `unitDiscarded` looks up
  every name of `u.defs` among the image's global definitions, so a
  unit whose code is collected but whose merged common survives gets
  `discardDefined` today, and a common-only unit (no anchor) is kept.
  The classification is split: anchored retention is decided, as today,
  on the unit's pieces and its regular definitions only (common
  definitions are left out of the `discardDefined` lookup); common
  retention is decided separately, per common definition, by the
  allocation check of section 5.3. A unit whose anchors are all gone
  and that has a common definition is `commonDiscardedUnit`, before the
  existing diagnostic and filter run; a unit with no pieces and only
  commons is a kept common-only unit, checked by the evidence.
* **A retained unit whose common allocation was discarded** is refused
  (`commonDiscarded`). The common table's row for `n` names the
  allocation's owner, that owner's `COMMON` row is discarded, no kept
  `COMMON` row has a symbol row `n`, and the image has no `n` (P13:
  `--gc-sections` kept the unit's code and dropped its unreferenced
  common). A kept allocation whose final symbol is missing is
  `commonAllocation` instead (section 5.3, phase 2). The replay still
  contributes `n`. Only under common storage does this case arise: the
  allocation check of section 5.3, phase 2, runs only then.
* **A regular row of `n` in a discarded section**, or with no row, is
  refused (`commonDiscarded`, `commonMapIncomplete`).
* **Rows that are not refusals.** A zero-size `COMMON` row of an
  occurrence whose request merged into another's allocation may be
  discarded while the allocation is kept (P13, the positive case). So
  may such a row under a regular winner (P7: the archive winner's link
  keeps a zero-size `COMMON` row for our merged request). Neither is a
  refusal.

### 5.7 What the theorem states

`ImageFacts` is parameterised by every input of the facts it states:
`ImageFacts f R L listing start iface protos contracts units`, the
read-back's `listing`, the start contract, the interface, the
prototypes `protos` and the declared foreign contracts `contracts :
List ForeignFn` (for `arityProblems` and `sseProblems`), and
the units (for `pieProblems` and `sharedExportProblems`). It holds the
facts about the linked program and the image only. Each builder's own
success is stated separately: `model … = .ok ([], L)` with today's
`link` equation for the opaque path, and the `linkWith` equation and
the model-stage problem lists for the common path. `checkFile_nil_linkWith`
(section 5.1) transports `ImageFacts` to the opaque path's `L'` by the
extended transfer's equalities (pieces, externs, exported names,
symbols, vols, `envRet`, profile and `relro`); it does not transport `model`'s own
equation, which is about `L`.

The common-aware entry is

```lean
def checkFileCommons (b : ByteArray) (listing : String) (units : List CompiledUnit)
    (contracts : List ForeignFn) (envRet : Label) (start : Option Label)
    (iface : Option Open.Iface) (protos : List ForeignFn)
    (w : InputWitness) (objs : List UnitObj) : List Problem
```

where `objs` are the units' replayed objects, in unit order
(`UnitObj`: the note the unit's input must carry, and the replayed
object's sections and symbol rows, for `UnitIdentity`). It refuses a
witness whose occurrence identities are not distinct, and otherwise
reads `canonWitness w`.

`checkFileCommons_nil` (PR 2) assumes `checkFileCommons b listing units
contracts envRet start iface protos w objs = []`. It concludes that
there are `f`, `R`, `ours`, the foreign components `foreign : List
Link.Component`, `commons`, `L`, the gathered evidence `g` and the model
`M` (the contracts `contracts : List ForeignFn` are a parameter, not one
of these) with:

* `Elf.parse b = .ok f` and `f.toRawImage = .ok R`;
* `units.mapM (place f.sections f.definedSymbols) = .ok ours`;
* `Link.linkWith commons (ours ++ foreign) envRet = .ok L` (from the
  checker's `linkWithFast` link by `linkWithFast_apply`, section 7);
* `preStage f units (canonWitness w) objs = .ok ()`: intake on the full
  witness (the dynamic refusals, the owner and spelling rules, the input
  order, the input forms);
* with `fw = focusOf units objs (canonWitness w)`, the focused witness
  (section 1): `gather … fw objs = .ok g` and `modelCommons f R units
  contracts envRet fw g = .ok ([], M)`, the model-stage
  problem lists empty, with `M.ours = ours`, `M.foreign = foreign`
  (`evidence ++ [opaque]`), `M.commons = commons` and `M.L = L`;
* `ImageFacts f R L listing start iface protos contracts units`;
* `CommonEvidence units objs f R fw g L`: `assoc`, the
  gathered association is the one `associate` derives from the witness
  (section 4); and, for each name of `ourCommonNames units`,
  `contributions` (`modelCanon L n = witnessCanon g.assoc g.rows n`),
  `storage` (`StorageFact`: common storage with its final row and its
  allocation facts, `AllocFact`: the model's resolution is `linkWith`'s
  ordinary one, and the kept `COMMON` row of `fw`, its symbol row at the
  final address inside the row's extent, the one common-table row of the
  name with the size and owner, an admitted common row of that owner, and
  the output section's name, extent and `NOBITS`, writable, allocated,
  not-TLS flags; or a regular winner's witnessed row, placed section and
  final row),
  `provider` (`L.providerDef n` is the row `rowOfId` selects, for a
  foreign regular winner), `sized` (that row's `st_size` is
  positive) and `notOverridden` (no foreign regular winner of our
  names);
* `DynamicFacts f units L`: `f` is not a shared object, `dynProblems`
  and `copyIntoProblems` are empty (section 6);
* `WitnessValid units objs fw`: the focused witness's internal
  consistency, which the check decides:
  * the occurrence identities are distinct;
  * the owner and spelling rules hold (`ownerProblems`);
  * every row of our names has an admitted form (`formProblemsOf`);
  * each unit's input is the one occurrence carrying its note, and its
    `UnitIdentity` holds (`unitProblems`);
  * the input order is read (`orderOf`), and the derived association
    selects distinct inputs (two units' replays, or a unit and an
    evidence input, never one occurrence; section 4);
  * no active assignment targets our names (`assignProblems`).

**The driver keeps the accepted pair.** A freestanding checked link
runs `checkStartCall` after `postLink`. Today it rereads the file and
runs `model`, that is, `Link.link`, which reports `defNotLabel` for any
common request (a common names no label), so a link the common check
accepted would fail delivery. The check returns its accepted `f` and
`L` from the run that gave the verdict (`checkFileCommonsWith`, whose
first component is `checkFileCommons`; `checkFileCommons_accepted`: a
returned pair is that run's `f` and `L`, with every fact of
`checkFileCommons_nil` about them), and the driver calls
`startCallProblemOf` on that pair (`CheckImage.postLink` returns it for
every passing link with commons; without commons, the start check is
today's). The start-call check itself is
unchanged. `commons.sh` runs the freestanding plumbing through the tool
(`vcc-common-evidence --start-call`, which takes its pair from
`CheckImage.postLink`) on a real link of a hand-written common unit with
the driver's startup object, independently of PR 4's emission.

The correspondence premise (the relation of `w` to the real link) is
stated by PR 2, in TRUST.md (section 2). Using it to connect the verdict
to `LinkedFrom`, with the driver's collection to `w` and `ours` to the
compiler's `placedUnits`, is PR 3's, which also takes the source and
runtime correspondence premises there.

## 6. Dynamic binding (COMMONS.md section 9)

These checks run on the parsed ELF, before any model is built, so a
failed static reconstruction cannot mask them. They are keyed by name,
for every name in `ourCommonNames units`, whatever its resolution:

* **a `lib` check** is refused (`commonShared`);
* **the name in `.dynsym`**, as a definition or an import, is refused
  (`commonDynamic`). GNU ld 2.41 puts a copied `x` in `.dynsym` (P14);
* **an `R_X86_64_COPY` relocation naming it** is refused (`commonCopy`).

Once the common allocations are known, one more check runs:

* **a COPY into an allocation**: an `R_X86_64_COPY` of any name whose
  target `[r_offset, r_offset + max st_size 1)` meets a common piece of
  `L` (a split tail included) is refused (`commonCopy`). `st_size` is
  that of the relocation's `.dynsym` symbol; a zero-size one is taken as
  one byte, a conservative guard (`copyIntoProblems`, `DynamicFacts`),
  so a zero-size COPY at an allocation's address is refused too.

GNU ld 2.41 emits `R_X86_64_COPY x` for our `.comm x,4,4` with `movl
x(%rip)` against a shared object defining `x`, in a PIE and not. It
allocates the copy in `.dynbss`, owned by the startup object (`crt1.o`,
or `Scrt1.o` for the PIE), with no `COMMON` symbol row (P14).

The interface's two premises are TRUST.md's, stated with this PR:

* a shared object's other route to our storage, such as a pointer it is
  given: until entry to `main`, the closed-start premise; after it, the
  existing environment model;
* a foreign object's static references resolve where the model's
  resolution says. This is a premise about the foreign references, not
  only ours, and ordinary ELF precedence does not establish it: a
  `--wrap=x` link, for example, redirects a foreign reference to `x`
  while ours may still match.

## 7. Obligation (b): the checker's resolution is one pass

PR 1's `linkWith` recomputes `linkContributions cs` inside `keepsLabel`,
`winningDef` and `commonResolved`, per label and per name.
`linkContributions` is itself quadratic, because of `inputDefsFrom`'s
`seen.count`. The whole is cubic in a component's definitions, and the
opaque component of a hosted link has thousands.

**The checker's resolution is one pass, through `linkWithFast` with
`linkWithFast_eq`** (settled item 17). The trusted `Link.linkWith` is
unchanged, and the statements keep reading it. A new untrusted module,
`VerifiedCC/Target/LinkWithFast.lean`, defines `linkWithFast` and
proves `linkWithFast_eq : @linkWithFast = @Link.linkWith`, an
unconditional function equality of all four arguments (the `@`s keep
the profile an argument rather than the default `.exe`) on complete
results, errors and their order included; `linkWithFast_apply` is the
same equality applied. The checker calls `linkWithFast`
(`ImageCommons.modelLink`), and `checkFileCommons_nil` rewrites by
`linkWithFast_apply`. One index, built once per call, holds:

* `names`: the distinct defined names, in order of first definition
  (one pass with a `Std.HashSet`, the order `eraseDups` gives today);
* `inputs`: `linkInputs cs`, numbered by a per-name counter
  (`Std.HashMap Label Nat`) instead of `seen.count`;
* `rows`: for each name, its rows in link order (`Std.HashMap Label
  (List (InputDefId × SymDef))`, built by prepending and reversed once
  per name at the end, so one name with many rows is linear too);
* `res`: for each name, `expectedResolution` of its rows. Where that is
  `none`, it also records whether there is a conflict (two strong rows)
  or no definition, and the first strong row, which erasure keeps on a
  conflict as `keepsLabel` does today;
* the common allocations, `ourCommonSize`, the label sets per
  component (a `Std.HashSet`, read by `badCommons`' label test, which is
  `c.labels.contains` per common today), and per component the names it
  defines by a regular row (read by erasure's per-label test).

Indexed versions of `keepsLabel`, `eraseWith`, `winningDef`,
`commonResolved`, `commonAllocs` and `commonBaseErrors` are defined in
that module, and its `multiplyDefined`,
`undefinedRef` and `noArity` passes and the symbols read the index.
Every list they build follows the order today's code gives, never
hash-table iteration order:

* lists over names follow `names`, and lists over components follow
  `cs`;
* `commonBaseErrors`' errors for a base whose name is not common
  storage (one that `commons` lists and no name resolves to) follow
  first occurrence in `commons`, after the errors for the common names,
  as PR 1's code gives them: with no components and `commons = [("z",
  8), ("a", 16), ("z", 8)]` it emits `commonBase "z"` then `commonBase
  "a"`, and an exact-list `LinkTests` case pins that list.

So the pieces, symbols and errors come out in the order `linkWith`
gives.

The reference is the trusted `linkWith` itself, with its own helpers,
so a regression in an indexed helper is on one side of the equality
only (round 4's P2-4, settled by construction). The existing
`LinkWithFacts` and `PieTransfer.Commons` proofs and the PR 1 tests are
unchanged.

**Runtime callers.** Every runtime call of `Link.link` or
`Link.linkWith` either moves to `linkWithFast` or does not run on
corpus-sized input; the PR lists them (`ImageCheck.modelWith`'s opaque
`link`, today's code, unchanged; the common path's `linkWithFast`; the
test fixtures, all small).

`Linked.resolution` and `Linked.providerDef` keep their definitions, so
the statements are unaffected. They scan `Linked.inputs` per query. The
checker does not call `Linked.resolution` per name: it builds, once per
check, the model index (`ImageCommons.modelIndex`, the full
`(InputDefId, SymDef)` rows of `L.inputs` by name, one pass, by
prepending and reversing), and reads the resolution and the model side's
canonical rows from it; `indexResolution_eq` and `indexCanon_eq` prove
those lookups equal to `L.resolution n` and `modelCanon L n`. The
witness side reads the gathered rows from an index by name built once
(`witnessCanonIdx`, `rowOfIdx` over `groupBy` of the rows), proved equal
to `witnessCanon` and `rowOfId` (`witnessCanonIdx_eq`, `rowOfIdx_eq`).
The provider comparison reads the model's input definitions by
`InputDefId` from `provIndex L`, built once per check, so it is about
the full row, size included; `provIndex_eq` proves the lookup equal to
`L.providerDef n` for a name whose resolution is `regular x`. Phase 4
binds these indexes, the extern index and the owner bases outside its
per-name loop.

**Measurement** (the plan; no results are recorded in this document
yet, and the PR reports the ones it supplies). The PR reports wall time for the complete
`linkWithFast` call beside `Link.link`'s, on the same components:

* the largest program of the tracker corpus, linked hosted with its
  libc inputs, through the opaque path (its opaque component's
  definition count is reported);
* synthetic links that reach resolution, timed on `linkWithFast` at
  full size, and, against `Link.linkWith` (the only common-aware
  reference, cubic), at a calibrated smaller size (2,000 regular
  definitions and 200 common names; the reference's per-name
  `linkInputs` makes the full size impractical), with `linkWithFast_eq`
  covering the results at scale:
  * a common-heavy link: 20,000 distinct regular definitions in one
    component, and 2,000 names each with a common request in a second
    component and a weak labelled row in a third (a component may not
    hold a common and a label of the same name, `commonValid`), with a
    valid base for each allocation;
  * a single-name link: 5,000 common requests of one name, one per
    component, and a weak labelled row in another component, with its
    base: the case a per-name append would make quadratic.

  Each run first asserts a successful link, the expected number of
  common allocations and the number of retained input rows, so a fast
  refusal or dropped rows cannot pass as a timing;
* a mixed-component link: one component with 20,000 regular labels and
  2,000 differently named commons, the case `badCommons`' label scan
  and erasure's per-label scan would make quadratic;
* the evidence pass on the common-heavy link: the whole
  `checkFileCommons` stage after `linkWith` (phase 4's index and
  comparisons) on its 2,000 names, reported beside the link.

The bound to meet is `linkWithFast` no slower than twice `Link.link` on the
corpus link (an all-regular input, where both run). The parts of `Link.link` that `linkWith` shares (`sortBy`,
`wfErrors`, the duplicate-label scan) keep their current cost; the
measurement covers them, and obligation (b) is met by the measurement
for them and by the index for the resolution.

## 8. The refusals

Each is a `Problem` with its own constructor and diagnostic:

| Problem | When |
|---|---|
| `commonNoMap` | a standalone check with our commons and no `--link-map` |
| `commonRegistered` | a check with our commons that includes a registered `--unit` (COMMONS.md section 6) |
| `commonMapUnreadable` | a line of a table the parser reads fits none of section 3.3's records (names the line) |
| `commonMapIncomplete` | a section the evidence reads has no map row |
| `commonInputUnknown` | an owner outside the selected inputs; an unreadable, LTO, non-`ET_REL` or `--just-symbols` input; an unresolvable or doubly resolvable spelling |
| `commonInputAmbiguous` | two occurrences of one spelling, where ownership is read |
| `commonOrderUnknown` | no `SORT`-free statement lists every relevant occurrence once (section 3.1); a sorted link's map has none (P21); two covering statements disagree; a covering statement has a row of a relevant input's `SHF_LINK_ORDER` section (P22), lists a relevant input twice (`-ffunction-sections`), has a relevant row its patterns do not name (an orphan, P24), or is not a plain `*(…)` selector |
| `commonInputForm` | a row of our name outside section 3.2's table, or past its section |
| `commonUnitInput` | a unit's note in no occurrence, in several, beside another note, or in an occurrence whose table is not the replay's; two components associated with one occurrence (section 4) |
| `commonInputSection` | a regular row's section has more than one map row, shares its name with another section of the occurrence, or was resized; same-name rows of one occurrence in two places; two evidence sections overlap (both named) |
| `commonAllocation` | no unique kept `COMMON` row and symbol row at the image symbol, or its bounds, owner, output section or section flags disagree, or the common table has no single matching row; a `LARGE_COMMON` allocation (the size and kind of the image row are `commonRow`'s) |
| `commonAssigned` | an active assignment to our name |
| `commonProvider` | a foreign regular definition overrides a common of ours (`overrideProblems`, after the model); `L.providerDef` or `Linked.owners` disagrees with the selected row; the image symbol is not at the placed address `A + value`, or its section does not contain the placed section; our placed label is elsewhere |
| `commonProviderUnsized` | a foreign regular winner with input `st_size = 0` |
| `commonProviderKind` | a function winning our object common |
| `commonRow` | the image row's size, kind or binding differs from the model's, or its loader view fails `symOkWith` |
| `commonContribution` | the canonical contribution lists differ |
| `commonDiscarded`, `commonDiscardedUnit` | section 5.6 |
| `commonShared`, `commonDynamic`, `commonCopy` | section 6 |
| `commonEntry` | `checkFile` given a unit with a common-form definition (section 5.1) |

`linkWith`'s own errors (`badCommon`, `commonBase`, `multiplyDefined`,
`duplicateLabel`, `defNotLabel`) are reported through `linkProblems`,
as `link`'s are.

**Links outside the check's scope** (`Driver.uncheckedReason`: an
executable's `-z lazy` or `-static` link with the host C library; settled
items 22, 23 and 25). No `Problem` is reached, since the check is not
run; the driver refuses instead, so that a unit with a common is never
only noted (`CheckImage.uncheckedVerdict`). The units judged are those
compiled in the invocation and the records of the occurrences the link
included (`UnitRecord.selectedOwners`), not the output's notes: every
object on the command line and assembly the link assembles, and an
archive's member the link's map names (the driver's private map, which
such a link gets when its pre-scan found records in an archive's
members, copied byte for byte to a user's `-Map`). With no map the
driver can read (`-M` or `--print-map`, `-Map=-`, a `%` in the map's
name, a map named by a directory, `--no-print-map-discarded`, or one
that cannot be read), every member counts as possibly included (item 25
(d), failing closed; the refusal says so). A unit, compiled here or a
recorded one whose replay succeeds, with a common-form definition is
refused by name (`CheckImage.uncheckedCommonRefusal`). A recorded unit
whose replay fails (its record does not decode, a frozen record has no
matching AST record, it does not compile, it compiles to other assembly,
or the replay throws) is judged by the included objects that carry its
record, read by the pre-scan (`UnitRecord.prescan`, through
`CheckImage.commonRowsOf`, the reader of section 4) with no replay: a
`SHN_COMMON` or `SHN_X86_64_LCOMMON` row in any of them, a symbol table
that cannot be read or is absent, a record in assembly the link
assembles (no object), or no such object at all, refuses
(`commonUnchecked`, `CheckImage.uncheckedOwnersRefusal`); otherwise the
link gets today's note, unchanged. A checked link never reads this.

**Completeness limits.** These refuse links GNU ld accepts. Each is
CONFIRMED by the coordinator (/var/tmp/1068-settled.md items 13 and 15), applies
only to links with a common of ours, and is listed at implementation
time in C-SEMANTICS.md and TRUST.md wherever refusals are listed (as a
refusal, not a decision-72 row):

* **Sorted input-section statements → `commonOrderUnknown`.** A link
  whose only statements covering the relevant occurrences are sorted
  (by the script's `SORT…` or by `--sort-section`, which GNU ld 2.41
  prints as the effective `SORT_BY_…` selector, P21) is refused, on the
  driver's path and the standalone one alike: COMMONS.md section 8
  refuses "when it cannot identify the selected inputs and their order
  uniquely".
* **An input listed twice, or an orphan, under a covering statement →
  `commonOrderUnknown`** (section 3.1; round 7's coordinator ruling for
  the first). A relevant input with two rows under the statement that
  covers the relevant inputs, such as an evidence object built with
  `-ffunction-sections`, is refused; so is a covering statement with a
  relevant row its patterns do not name (an orphan GNU ld appended,
  P24), or with a selector other than a plain `*(…)`.
* **Split foreign pieces.** Section 5.2's admission limit: a foreign
  declare-only name whose source extent spans two adjacent evidence
  pieces is refused (`declsFit`); a recorded size that spans them while
  the source extent stays in one piece passes.
* **Input forms, `commonInputForm`.** Section 3.2's refusal of TLS and
  IFUNC rows of our names, and of `SHF_MERGE`, `SHF_STRINGS`,
  `SHF_COMPRESSED` or `SHF_GROUP` sections holding them: COMMONS.md
  section 8's missing-evidence case, since GNU ld moves bytes there or
  the model has no matching kind.

No link without a common of ours is newly refused; the opaque path's
`linkWith []` witness is the proved obligation of section 5.1.

* **`--just-symbols` and unresolvable thin spellings.** Not proposed:
  a `--just-symbols` input has no section rows (P18), and a spelling
  naming no member, several, or both a direct object and a thin member
  does not identify the input. Both are COMMONS.md section 8's
  refusals when the inputs cannot be identified.
* **`commonEntry`.** Not proposed: main has no common-form definition
  (PR 1 adds `SymDef.form`), so the legacy entry refuses nothing main
  accepts.

## 9. Tests

The tests sit at the repository's existing levels:

* `CommonEvidenceTests` (`tests/lean/CommonEvidenceTests.lean`) for the
  readers and the map parser (`Driver.CommonEvidence`);
* `ImageCommonsTests` (`VerifiedCC/Target/ImageCommonsTests.lean`) for
  the checker on hand-built inputs;
* `LinkWithFastTests` and `LinkTests` for `linkWith`;
* `DriverTests` (`CommonDriver`) for checkability, the common-aware
  discard classification, `commonInputs`' refusals and the out-of-scope
  verdict;
* a new real-link script, `tests/link-image/commons.sh`, run by
  `tests/link-image.sh` in the `link-image` area.

**Where the hand-built controls are.** In `ImageCommonsTests`: case
2's same-address weak and strong pair of different sizes, reordered,
with the selected `InputDefId`, raw index, size and `Linked.owners`
asserted, component order differing from address order
(`provider_identity`); case 4's direct case, the image row the model's
(`regular_winner`); case 13's mutation moving the next symbol row
inside `x`'s extent (`allocation_refusals`); two covering statements
that agree, and that disagree in order (`order_refusals`); two
overlapping evidence extents, the refusal naming both input sections
(`provider_identity`); a winning `STT_NOTYPE` row with a function
contract, and with a prototype of ours (`untyped_function_winner`).

**The script.** It assembles hand-written `.comm` units with GNU as,
compiles foreign C with `gcc -fcommon` where a case says so, and links
with GNU ld 2.41, with the repository's freestanding startup
(`tests/link-image/start.s`) or hosted. It then runs a test tool,
`vcc-common-evidence` (`tests/lean/CommonEvidenceTool.lean`). The tool
is a `lean_exe` like `vcc-frozen-fixture`, which `tests/run.sh` builds
for the area. Its exit status is the verdict, and the script checks it
and the diagnostic on each case.

**The tool** runs the structural checker directly: `lean-cc`'s own
input collection, then the driver's common-aware discard
classification (section 5.6) on the unfiltered units and the check's
ELF snapshot, then `checkFileCommons` with units built from the
hand-written assembly. So `commonDiscardedUnit` (cases 5 and 19) is
reached through the stage that owns it, and the checker never sees a
filtered list that has lost a unit's request. The unit's assembled object is the replay. The
fixture is assembled from its own `.s`, not through
`CompiledUnit.toProgram`, which would print a common as a label. It is
not `lean-cc --unit`, which refuses our commons (`commonRegistered`).

**The CLI and driver-boundary tests** (structural fixtures, no PR 4
emission needed):
* A fixture with a common, `commonUnit`, is **not** added to the public
  `ImageUnits.registry`, whose `--emit-unit` prints through
  `CompiledUnit.asm` and would emit it as a label. The driver-boundary
  test passes a test registry holding it to the CLI's entry
  (`CheckImage.runWith registry args`, the function `CheckImage.main`
  calls with the public registry). `lean-cc --check-image
  --unit=commonUnit --link-map=MAP` with the link's genuine map must
  refuse with `commonRegistered` (`commonRegistered` precedes
  `commonNoMap`); the same without `--link-map` refuses with
  `commonRegistered` too, and a separate case reaches `commonNoMap`
  through the tool's no-map entry.
* `--link-dir`, through the real CLI: `lean-cc --check-image` (the
  `CheckImage.main` parser and its forwarding to the collector) with
  structural units injected at the driver boundary, run from another
  directory, resolves the map's relative paths against `--link-dir` and
  accepts; without `--link-dir`, refuses (`commonInputUnknown`); without
  `--link-map`, refuses (`commonNoMap`). The tool's own path-resolution
  test is kept beside it.
* A genuine map of another link of the same inputs, which differs in a
  checkable fact (the allocation's address): refused
  (`commonAllocation`). A genuine map from `--no-print-map-discarded`
  with a discard of a regular row's section: refused
  (`commonMapIncomplete`).
* Checkability: `hasCheckedBytes` of a common-only unit, on the driver's
  checked-link decision and on both `--check-image` paths, and the
  `-fvcc-require-image-check` decision for such a link (`DriverTests`).
* The freestanding start-call plumbing (section 5.7).

Source-backed CLI success fixtures come with emission (PR 4, #1077).

Each real-link case is linked as a final `ET_EXEC` (and, where marked,
a PIE), with a normal entry and startup, so only the named fact
differs; the exception is case 11's `-shared` link, which is refused
on its file type (`commonShared`):

1. **Common beats weak.** Our `.comm x,4,4` with a foreign
   `__attribute__((weak)) int x = 7;` (GCC), linked in both orders. The
   program exits with `x`, which is 0, and the check accepts with
   `commonStorage 4 4`.
2. **A sized regular winner** (`.size 8`) with a `.comm x,32,32` before
   it, and again after it, with ours: the evidence holds, the row being
   its input size, and since Q7 4c-3 the check refuses the foreign
   override of our common. The same with a weak `x` before the winner,
   and again after it. Row identity is pinned on a hand-built input table
   (`ImageCommonsTests`), since GNU as gives one row per name per object: one
   occurrence with two rows of `x` at one section and offset, of sizes 4
   and 8, a weak then a strong; reordered, the selected raw index and
   size follow the strong row; the fixture also puts a distinct foreign
   piece before the winning piece in address order, with component
   order different from address order, and asserts the winning piece
   and its `Linked.owners` entry beside the raw row and size. A shifted
   kept map row for our own strong
   `x` (ELF, input table and placement unchanged, the row still unique
   and of its section's size) is refused (`commonProvider`); a second
   map row for that section, and a row whose size differs from
   `sh_size`, are refused (`commonInputSection`). With our own regular
   winner, only the output row's `st_size` changed: refused
   (`commonRow`). A default-visible final `x` changed from
   `STB_GLOBAL` to `STB_WEAK`, address, type and size kept: refused
   (`commonRow`).
3. **The all-common row**, in both orders, with a GCC `-fcommon` foreign
   `int x[8];`: accepted.
4. **An unsized winner** crossed by a two-request permutation, in both
   orders: refused with `commonProviderUnsized` in both. The script
   asserts the winner's input `st_size = 0` and the two final `st_size`
   values GNU ld 2.41 writes, which differ between the orders (P3), so
   the two runs are known to be distinct permutations. A direct `ImageCommonsTests`
   case sets the image row to the model's, so only the gate refuses.
5. **`--gc-sections`.** A retained unit whose `COMMON` is discarded:
   refused (`commonDiscarded`). A unit discarded whole whose request
   merged into a kept foreign allocation: refused
   (`commonDiscardedUnit`). With the repository's foreign startup
   (`tests/link-image/start.s`), a checked unit with `main` and a merged
   request whose zero-size `COMMON` row is discarded, and a foreign
   common contributor with a live `.text` section (a function `main`
   calls): accepted, with the discarded zero-size row asserted and both
   occurrences' kept `.text` rows asserted in one unsorted statement
   for the order (P13). With the discarded
   list suppressed (`--no-print-map-discarded`), the retained-unit case
   gives `commonMapIncomplete`.
6. **Visibility.** A hidden foreign weak loser, a hidden strong
   override, and a hidden foreign reference, each beside a
   default-visible common of ours: refused (`visibility`), each with
   the allocation otherwise valid, so `commonAllocation` cannot preempt
   it. A default common that the image localises: `defaultLocalized`.
   A hidden common of ours: accepted.
7. **The `STT_COMMON` encoding** (`--elf-stt-common=yes`): a foreign
   request so encoded is accepted, the input row read as a common
   request. Ours so encoded is refused (`commonUnitInput`): the
   driver's assembler, which assembles the replay without the option,
   gives `STT_OBJECT`, so the replay's table is not the input's, and the
   check fails closed (section 2, `UnitIdentity`).
8. **`SHN_X86_64_LCOMMON`.** A foreign `.largecomm x,4,4` beside our
   `.comm x,16,16`, where the final row is unchanged: accepted, with the
   witness's large request asserted on the witness itself. Removing it
   from the witness's side only, after the model is built: refused
   (`commonContribution`). The case is repeated with GCC
   `-mcmodel=medium -mlarge-data-threshold=1 -fcommon`.
9. **Archives.** A member pulled by our pending common, a member pulled
   for another name that carries a common, a `--whole-archive` member,
   and a thin archive's member: each in the witness, accepted, except
   that the member pulled by our pending common is a strong `x`, a
   foreign override of our common, which the check refuses (Q7 4c-3). The same
   archive listed twice, `s2.o la.a b.o la.a`, where `b.o` has a weak
   `x` and pulls the member (with a common `x`) at the second listing:
   accepted, and the witness puts `b.o` before the member (P19's
   order).
10. **Partial links**, each followed by a final link: `ld -r` of our
    unit alone, accepted; `ld -r -d`, `ld -r` of our unit with a
    foreign strong `x`, `ld -r` of our unit with a foreign object
    holding only a byte in an allocated `.foo` (only `STT_SECTION` and
    `STT_FILE` rows), and `ld -r` of two units, all refused
    (`commonUnitInput`).
11. **Dynamic binding.** A shared object defining `x`: a COPY reloc,
    refused in a PIE and not, and every applicable dynamic diagnostic is
    reported (section 6 lists all, not the first): the test asserts
    `commonCopy` as well as `commonDynamic`. An `ImageCommonsTests` case runs
    the named-COPY predicate alone on the parsed named-COPY fixture,
    where both predicates hold, and asserts `commonCopy`. A
    dynamic import of `x` without COPY (a `.quad x` word): refused
    (`commonDynamic`). A regular winner of ours exported in `.dynsym`:
    refused. A `-shared` link: refused (`commonShared`). An `ImageCommonsTests`
    case with a COPY of another name into a split tail is refused; its
    control, a COPY of another name ending at the start of the whole
    allocation (so it meets neither our prefix nor the tail), is
    accepted. A direct case of the interval predicate, a COPY starting
    before the allocation and extending one byte into it, is refused,
    so a test of `r_offset` alone fails it.
12. **Assignments.** A script assignment to `x` in an otherwise
    admissible link: refused (`commonAssigned`). The same at a regular
    winner's address: refused. An inactive `[!provide]` of `x`:
    accepted.
13. **`--sort-common`**, with our `x` before another allocation in its
    own `COMMON` row: accepted. An `ImageCommonsTests` mutation that moves the
    next symbol row inside `x`'s extent is refused.
14. **The PIE bias.** A hosted, reader-admissible PIE (`gcc -pie
    -fPIE -Wl,-z,now`, the system interpreter) with foreign requests
    crossed: `(8192 bytes, alignment 4)` in one object and `(4 bytes,
    alignment 8192)` in another, beside ours. The allocation is 8192
    bytes, 8192-aligned; both maxima are asserted on `L.resolution`. GNU
    ld raises the containing `PT_LOAD`'s `p_align` to 0x2000 (P20), so
    the real link has `loadAlign` 8192: accepted, asserted before any
    patch. Its controlled twin is the same file with that `PT_LOAD`'s
    `p_align` byte-patched to 0x1000 (`x`'s address unchanged, every other
    check unaffected): `loadAlign` 4096, refused (`biasAlign`) only
    because of the foreign request, so removing obligation (a) flips
    it.
15. **Duplicate spelling.** `a.o a.o`, with commons: refused
    (`commonInputAmbiguous`).
16. **`--just-symbols`.** A `--just-symbols` input with our name:
    refused (`commonInputUnknown`).

17. **Map grammar.** The complete maps of a hosted non-PIE and PIE link
    (`(size before relaxing)` rows under CRT `.eh_frame`, groups, `LOAD`
    rows) and of a `--cref` link parse; a hosted link whose map has
    `LOAD` rows of a shared object the image does not need (`libgcc_s`,
    absent from `DT_NEEDED`) is accepted, with `w.needed` the
    `DT_NEEDED` list; an active `[0x…]` assignment
    (`x = x + 0`) is `commonAssigned`, separately from `[!provide]`.
18. **Forms.** A foreign `static int x;` beside our common is filtered
    out and accepted; a typed undefined reference (`STT_OBJECT`) is
    admitted; an undefined `STT_TLS` reference is refused
    (`commonInputForm`). A regular row in an `SHF_MERGE` section is
    refused (`commonInputForm`). A model with our request of 4 in place of
    the replay's 8, beside a foreign 16 that fixes the final row, is
    refused (`commonContribution`). A witness with a second, conflicting
    common-table row for `x` is refused (`commonAllocation`), separately
    from a single wrong row. A final `STT_COMMON` row (type byte
    patched) of our name is accepted, an object's by #1102's kind
    rule; a final `STT_TLS` or `STT_FUNC` row is refused (`commonRow`).
19. **Discards.** A unit whose code is collected while its merged
    common survives is `commonDiscardedUnit`, not `discardDefined`; a
    common-only unit is kept and checked.
20. **ABI checks on the common path.** A `--foreign=get:1` contract for
    a prototype `int get(void)` in a link with our common is refused
    (`arity`), and a contract with nine SSE arguments
    (`sseProblems`).
21. **A `STT_COMMON` final row, localised.** A hidden common of ours in
    a link whose output localises it: accepted unpatched, and accepted
    with its final row's type byte patched to `STT_COMMON`: the reader
    admits the localised row as an object (#1102), and phase 4 compares
    its kind (`sameKind`).
22. **A mixed invocation.** A structural driver-boundary case with an
    ordinary registered unit (no common) and a replayed unit with a
    common: refused (`commonRegistered`), so the trigger is read from
    every unit, not only the registry's.
23. **Split pieces.** An `ImageCommonsTests` fixture with a declare-only foreign
    `table` spanning two input sections, the second holding a losing
    weak `x`: refused by `declsFit`, the admission limit of section 5.2.
24. **Unassociated inputs.** A link in which a group rescan extracts an
    archive member for an unrelated helper, its code under another
    selector than the covering statement: accepted, with the same
    verdict and the same `L.resolution` as the link without the member
    (the helper supplied by a direct object instead); an `ImageCommonsTests`
    case evaluates `checkFileCommons` on a witness and on the same
    witness with an unassociated occurrence moved, and asserts equal
    results.
25. **A sorted map.** The P21 layout with our common in `a.o` and a
    foreign request in `b.o`: with `--sort-section=alignment`, refused
    (`commonOrderUnknown`) through the standalone tool and through the
    driver's checked link; without it, accepted.
26. **An untyped sized winner** (P23). A foreign `.globl x; .size x,4`
    with no `.type` (`STT_NOTYPE`) in `.data` beside our `.comm x,4,4`,
    in both orders: GNU ld writes the final `x` as `STT_OBJECT`, and the
    evidence holds (the check then refuses the override, Q7 4c-3); the final row patched to type 0 is refused
    (`commonRow`).
27. **The dynamic refusals before map and replay intake.** A `-shared`
    link whose map names a missing object is refused with
    `commonShared`, not `commonInputUnknown`; a COPY link whose unit's
    replay cannot be assembled is refused with `commonCopy`, not
    `commonUnitInput` (section 6 runs before map and replay intake).

**Unit tests.**
* Each `Problem` of section 8, by a minimal mutation of an accepted
  witness: an input row's form, type or extent; a map row's address,
  size or owner; the common table's size; a discarded row; a missing
  row; a second note; a wrapped archive-table entry and a long-name
  common-table row parsed; a malformed line refused.
* The opaque path refuses nothing new: every existing ImageCheck and
  link-image case keeps its verdict. The old diagnostics of the repeated
  label are asserted as today: a repeat of a name the foreign component
  keeps is `duplicateLabel` (`Linked.wfErrors`, on `link`), and one it
  loses under a weak tie is `weakTie`. A positive witness check: on an
  accepted opaque verdict, and on one whose `PT_GNU_RELRO` range is
  retained, `ImageCommonsTests` evaluates `Link.linkWith []` on the model's
  components and asserts it succeeds with the same pieces, symbols and
  `relro` as `link`, the instance `checkFile_nil_linkWith` proves.
* Map statements: two adjacent selectors, `*(.text.a) *(.text.b)`,
  which together list every relevant occurrence while neither does
  alone, refuse (`commonOrderUnknown`); one selector `*(.text.a .text.b
  .text)` naming their rows' sections and listing them is read. A
  covering statement with a relevant row its patterns do not name (an
  orphan, P24) refuses (`ImageCommonsTests.orphan_rows`).
* The legacy gate: a labelled common with a conflicting `get:1` contract
  through `checkFile` reports both `arity` and `commonEntry`.
* `hasCheckedBytes` of a common-only unit.
* `linkWithFast_eq`, the PR 1 tests unchanged, and the measurement of
  section 7.

## 10. Probes (GNU ld 2.41, GNU as 2.41, GCC 11.5)

Unless stated otherwise, these are `ld -e _start` links of hand-written
units in `/var/tmp/1068-probe`, with `-Map`. Ours is `.comm x,4,4`.

* **P1.** Ours with a weak `x = 7` in `.data`, both orders. `x` is in
  our object's `COMMON` row, with size 4. A second pair, whose `_start`
  loads `x` into `%edi` and makes the `exit` system call
  (`/var/tmp/1068-probe/p4`), exits with status 0 in both orders. `_edata` and `__bss_start` coincide with `x`'s base.
* **P2.** All-common: `.comm x,4,4` and `.comm x,32,32`, both orders.
  One 32-byte allocation results, and the common table names the larger
  request's file.
* **P3.** A strong `x` with `.size 8` beside `.comm x,32,32`, in these
  orders (with ours in the last four):
  * the common before the strong `x`, and after it;
  * ours, strong, common;
  * common, ours, strong;
  * weak, ours, strong, common (a weak before the winner);
  * ours, strong, weak, common, and common, strong, weak, ours (a weak
    after it).

  The output size is 8 in every one. An unsized strong `x` with
  requests of 4 and 32, or 2 and 32, gives output sizes of 4, 32, 2, 2
  and 32 depending on the order.
* **P4.** `.largecomm x,16,16` beside ours, in both orders. One 16-byte
  allocation results, in `.bss`'s `COMMON` row of the large request's
  file. `.largecomm` alone gives `LARGE_COMMON` in `.lbss`.
* **P5.** With `--elf-stt-common=yes`, the input row is `COMMON GLOBAL
  DEFAULT COM` and the output row is `OBJECT`. This holds for the links
  probed. As an input encoding both are read as a common request
  (section 3.2); as a final row, `STT_COMMON` is read as an object's,
  by #1102's kind rule (section 5.3).
* **P6.** `--sort-common` gives `COMMON` symbol rows `b` (16), `c` (2),
  `a` (1) for requests of alignment 1, 16 and 2: decreasing alignment
  in this probe.
* **P7.** A pending common pulls an archive member with a strong `x`.
  The archive table lists `lib1.a(m1.o)  oursref.o (x)`. The map keeps
  a zero-size `COMMON` row for our merged request.
* **P8.** `--whole-archive`: the table lists `lib2.a(m2.o)
  (--whole-archive)`.
* **P9.** `ld -r` keeps `x` as `COM` with size 4 and alignment 4, and a
  regular row's section name and offset. `ld -r -d` defines `x` in
  `.bss`. `ld -r` of one object keeps its allocated sections, with the
  same names, types, flags, sizes and alignments, in another order
  (`p3/rr.o` from `ours2.o`); `ld -r` with an assembly object holding
  one byte in `.section .foo,"a"` adds `.foo` (`p3/rr2.o`).
* **P10.** `-y x` prints `definition of x` for commons and for regular
  definitions alike.
* **P11.** A script's `x = 0x500000;` gives an absolute `x`, a map row
  `x = 0x500000`, and no `COMMON` symbol row. `PROVIDE (x = 0x500000)`
  beside our common is printed `[!provide]` and has no effect, while an
  active `PROVIDE (q = …)` is printed with its address.
* **P12.** A hidden weak loser, a hidden strong override, and a hidden
  undefined reference each give `GLOBAL HIDDEN`.
* **P13.** `--gc-sections`:
  * an unreferenced `.comm x,4,4` of a kept object: its `COMMON` row is
    discarded with size 4, and there is no `x` (the common table still
    lists it);
  * two commons of one object, one of them referenced: both are kept in
    one `COMMON` row;
  * our `.comm x,4,4` in a unit whose code is collected, with a
    referenced foreign `.comm x,16,16`: `x` is 16 bytes in the foreign
    `COMMON` row. With ours first, our zero-size `COMMON` row is listed
    as discarded; with the foreign object first, ours has no `COMMON`
    row at all;
  * our `.comm x,32,32` in the same position: `x` is 32 bytes in our
    `COMMON` row, kept.
* **P14.** A shared object defining `x`, with ours read by `movl
  x(%rip)`. Linked non-PIE: `R_X86_64_COPY x`, `x` in `.dynbss` (owner
  `crt1.o`) and in `.dynsym`. Linked as a PIE: the same, with owner
  `Scrt1.o`.
* **P15.** `--no-print-map-discarded` with a discard: no *Discarded
  input sections* heading and no discard rows. A link with no discard:
  no such heading either, but the line *There are no discarded input
  sections*. The check still requires per-section evidence.
* **P16.** `c8.o c8.o`, both common-only: two `LOAD c8.o` rows, and
  section rows that cannot be told apart.
* **P17.** A thin archive's member is spelled as its path in the archive
  table (`fx.o  sf.o (f)`) and in section rows.
* **P18.** `--just-symbols=fx.o`: a `LOAD fx.o` row, no section rows of
  `fx.o`, an absolute `x` of size 16, and a common-table row naming
  `fx.o`.
* **P19.** `s2.o la.a b.o la.a`, where `b.o` pulls the member `m.o`:
  the `*(.text .stub .text.* …)` statement lists `s2.o`, `b.o`,
  `la.a(m.o)` in that order.
* **P20.** A PIE with a foreign `.comm x,8192,8192`: the containing
  `PT_LOAD` has `p_align` 0x2000 and `x` is at 0x4000, with or without
  `-z max-page-size=4096` and `-z separate-code` (`ld -pie`). The
  hosted `gcc -pie -fPIE -Wl,-z,now` link gives the same `p_align`
  0x2000, with `x` at 0x8000.
* **P21.** `--sort-section=alignment` with `a.o` (`.text` alignment 1)
  before `b.o` (alignment 64): the map prints the statement as
  `*(SORT_BY_ALIGNMENT(.text) SORT_BY_ALIGNMENT(.stub)
  SORT_BY_ALIGNMENT(.text.*) …)` and lists `b.o` first; without the
  option, `*(.text .stub .text.* …)` lists `a.o` first
  (`/var/tmp/1068-probe/p6`).
* **P22.** Input reorderings under a statement without `SORT`, with
  inputs `a.o b.o c.o`. Sections with `SHF_LINK_ORDER` (`"awo"`) under
  `*(.ordered)` are listed `c.o b.o`, in the order of their linked
  sections, not the input order. `--sort-common` orders the symbols
  within each input's `COMMON` row and keeps the rows in input order.
  `--section-ordering-file` (in this host's `GNU ld version
  2.41-50.amzn2023.0.5`, a backport: upstream binutils added it in 2.43)
  prints its own statement for each listed section (` *c2.o(.data)`),
  so no one `SORT`-free statement covers the reordered inputs. `SORT_NONE` and the init-priority sorts print
  `SORT` in the statement. `--enable-non-contiguous-regions` keeps the
  input order within a statement. `SHF_LINK_ORDER` is the only
  reordering found under a `SORT`-free covering statement.
* **P23.** A `.globl x; .size x,4` with no `.type` (`STT_NOTYPE`)
  beside `.comm x,4,4`, both orders: the final `x` is `STT_OBJECT`, in
  `.data`, `.rodata`, `.bss` and `.text` alike.
* **P24.** An orphan in an existing output section, with the script
  `SECTIONS { … .mydata : { *(.foo) } … }` and inputs `a.o` (`.foo`),
  `b.o` (`.mydata`, which no statement names) and `c.o` (`.foo`): the
  map prints `*(.foo)` with the rows `a.o`'s `.foo`, `c.o`'s `.foo`,
  then `b.o`'s `.mydata`, all under that selector, though `b.o` comes
  before `c.o` in the input order.

## 11. Elsewhere

* **#1102** (branch `q7-stt-common-kind`) owns the reader's kind rule:
  an allocated `STT_COMMON` final row is an object on every reader
  path, and function-kind inference applies only to `STT_NOTYPE`. It
  also owns its regression (#1063 round 19's routed items). It is in
  the base: the final-row comparison of section 5.3 reads the kind by
  the same rule (`sameKind`, on `Elf.objType`), so both paths use one
  rule, and a final `STT_COMMON` row of an evidenced name is an
  object's. PR 2 does not rely on the opaque path's reading of other
  names.
* `needFits`, `wfCheck` on `srcAt`, the strengthened `declsFit` and the
  handoff are PR 3's (#1076).
* CLI success fixtures from C sources are PR 4's (#1077), with
  emission.
