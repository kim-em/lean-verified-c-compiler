# Linking: the target semantics of linked programs (milestone 3)

Status: **draft; the definitions it describes are part of the trusted
base (docs/TARGET-SEMANTICS.md, *Linked programs*) and wait for human
review.**

PLAN.md asks for the target semantics to be Kraken's x86-64 semantics
"lifted to linked programs using the asm library's link model", and for
the theorem to be about the bytes that are loaded. Milestone 3 covers
non-PIC static linking of one or more of our units with foreign
components. This note explains the design; the definitions are in

| File | Contents |
|---|---|
| `VerifiedCCSpec/Target/X64/Machine.lean` | `Image.readOnly`, `Image.perms` (writes refused on read-only data), `Loaded.readOnly` |
| `VerifiedCCSpec/Target/X64/Link.lean` | pieces, components, `link`, `Linked`, `Linked.exe`, `Linked.model`, `Linked.toImage`, `InitMem`, `LinkLoaded`, `Linked.single`, `SepCompCorrect` |
| `VerifiedCC/Target/LinkCheck.lean` | `RawImage`, `check`, `check_initMem`, `check_code_unmapped`, `check_code`, `check_symbols` |
| `VerifiedCC/Target/LinkTests.lean` | regression tests (definitions only), the targets of the milestone-3 mutations |
| `VerifiedCC/Spike/LinkedSingle.lean` | the milestone-2 theorems restated for `Linked.single` |
| `VerifiedCC/Target/Elf.lean` | the ELF64 reader: `Elf.parse`, `File.toRawImage` (the loader's view) |
| `VerifiedCC/Target/ImageCheck.lean` | `CompiledUnit`, `ForeignFn`, the model of a linked file (`model`), `checkFile`, `CompiledUnit.toProgram`/`asm` |
| `VerifiedCC/Target/ImageUnits.lean` | hand-written units standing for the code generator's output in the end-to-end tests |
| `Driver/CheckImage.lean` | the driver's post-link step (`postLink`), `lean-cc --check-image` and `--emit-unit` |
| `tests/link-image.sh`, `tests/link-image/`, `tests/lean/ElfTests.lean` | the end-to-end tests with `as`, `gcc` and `ld`, and the reader's unit tests |

## The idea

The single-unit semantics (`X64.Step` over an `Image`) already treats
the environment as code that is not modelled: control reaching the
address of an external's label is a call out; the environment calls in at
exported labels and returns through `envRet`. In milestone 2 those labels
were one-byte stubs at the end of the unit's code.

Linking changes *where* the boundary is, not *what* it is. In a linked
program the externals are the entry points of foreign functions, which
live in the foreign components' `.text`; calls between our units become
ordinary Kraken `call`s between labels of one executable and disappear
from the trace. So a linked program is again one `Image`:

* its `Executable` is every placed piece of every component, laid out at
  its final address (`Linked.exe`). Our units' pieces are their Kraken
  directives. Foreign pieces are *opaque*: the labels of their symbols
  and runs of bytes that are no instruction (`blank n`, an empty
  `byteArray` claiming `n` bytes, inert as Kraken runs it, refused by
  `Fetch`). Execution never enters foreign code: it is intercepted at the
  foreign function's label (`Boundary.stub` holds since no instruction is
  there), and entering foreign code anywhere else is a stuck state, which
  the theorem rules out. The opacity is enforced, not assumed: a foreign
  piece with any directive but labels and empty `byteArray`s is a link
  error (`LinkError.notOpaque`, part of `Linked.wfErrors` and so of
  `LinkLoaded`; PR 10's first review, test `foreign_instr`). Without it a
  foreign instruction away from the intercepted labels could be fetched,
  and the linked-image check, which skips foreign pieces, would never
  have compared it with the image;
* its code range is the `.text` hull, its read-only data the `.rodata`
  hull and the kept `PT_GNU_RELRO` ranges (`Linked.toImage`,
  `Linked.relro`); the stack is the loader's (`Linked.Stack`).
  The executable is the pieces in address order, so it may extend past
  the code range on either side (lld puts `.rodata` below `.text`): the
  labels and data directives of `.rodata`, `.data` and `.bss` give the
  data labels their addresses; only an instruction does work when fetched (`Fetch` asks, of the group of directives at `pc`, for an instruction of positive size, every instruction of positive size, every other directive inert, and every directive's extent inside the code range). `Loaded.extent` therefore bounds the executable only
  by the canonical lower half (`2^47`), neither by `codeHi` nor by
  `codeLo` (issue #244; PR 10's first review:
  with `codeHi` no linked program with data was loaded, so `LinkLoaded`
  was vacuous for them; `fixture_loaded` now proves it for the test
  fixture);
* its externals are the foreign functions with an arity (from their
  contracts) that won resolution, and every foreign function one of our
  units refers to must have one (`LinkError.noArity`, PR 10's fourth
  review: without it the function is no external, so a call of it from
  our code would reach an opaque foreign address and get stuck); its exported functions are our units'
  functions that won; `envRet` is a label of a foreign `.text` piece (the
  startup code's return site).

The milestone-2 stubs are the degenerate case: `Linked.single` is one
`.text` piece holding the unit's code and stubs, `single_exe` shows its
executable is exactly the unit's laid-out code, and
`compile_correct_single`/`spike_correct_single` are the old theorems for
it. Nothing in `X64.Step` changed for linking except read-only data.

## Sections and permissions

`SecKind` is `.text`, `.rodata`, `.data`, `.bss`. Their address order
is `SecKind.rank`'s (`Linked.wfErrors` checks it): `.text` and `.rodata`
share a rank, so their pieces may come in any order, interleaved too
(by default GNU ld places `.rodata` after `.text`, lld before it;
issue #244, ledger 86), then `.data`, then `.bss`. In an image, code
and read-only data still may not interleave: no non-executable section
meets the model's code range, the hull of its `.text` pieces, even in
part (`LinkCheck.codeUnmappedOk`), and, in the full ELF check, no
writable or executable loadable segment maps memory in the model's
`.rodata` hull (`ImageCheck.roSegmentProblems`), so code between two
read-only pieces is refused too, and no non-executable loadable segment
maps memory in the code range (`segmentProblems`). Permissions:

| Section | Kraken | Data memory | Read | Write | Execute |
|---|---|---|---|---|---|
| `.text` | directives, fetched from `exe` | unmapped (`Loaded.code`) | refused | refused | `Image.canExec` |
| `.rodata` | labels and data directives | mapped (`InitMem.mapped`) | yes | refused (`Image.readOnly`) | refused |
| `.data` | labels and data directives | mapped, initial bytes (`InitMem.bytes`) | yes | yes, outside `Image.readOnly` | refused |
| `.bss` | labels and zero fill | mapped, zero (`InitMem.zero`) | yes | yes, outside `Image.readOnly` | refused |

A kept `PT_GNU_RELRO` range (D5) can cover foreign `.data` or `.bss`
bytes (the checked executable's own `.dynamic` and GOT), which are then
read-only too;
it never covers a byte of a nonempty extent of an object our units may
modify, ours or a foreign definition one of our declarations reaches
(`Linked.relroKept`).

Data directives in `exe` give the labels their addresses; their bytes are
in data memory, where the loader put them. Reading `.text` as data is
refused although hardware allows it: compiled code never does, and the
code-not-data separation is what keeps Kraken's fetch from `exe`
faithful (milestone 2's choice, kept).

The environment's own writes (`Accesses`) are not checked against
`readOnly`: an environment that writes our `.rodata` breaks its contract
in the source; letting the target environment do it only adds target
behaviours to cover.

## Symbol resolution and preemption

`link cs envRet` is the static linker's resolution (ELF gABI):

* every name has at most one strong (global) definition
  (`multiplyDefined`);
* the winner is the strong definition, else the first weak one in link
  order (`winner`);
* every name one of our units refers to (`Component.refs`: the names its
  instructions and data words mention and it does not define) has a
  winner (`undefinedRef`; undefined weak references are out of scope);
* a losing definition is *preempted*: its label is erased (`erase`), so
  Kraken resolves the name, in every component, to the winner. This is
  what the linker's relocations against the symbol do; the asm library's
  checker already rejects the references `as` would fold to the local
  definition of a weak symbol (`replaceableFolded`);
* all labels of the linked program are distinct (`duplicateLabel`):
  local labels and static symbols of different units must have distinct
  names. Kraken's executable has one label namespace; the compiler
  qualifies local names per unit (a requirement on milestone 3's code
  generator).

Dynamic preemption (interposition at load time) needs PIC and the GOT
(milestone 6). In a static link the link unit is the whole executable, so
`Linked.model` has `pre = false` for every name and binds each to its
label's address: `LinkModel.Wf` holds (`model_wf`), and the asm library's
loader hypothesis `∀ l, label? l = M.defAddr l` is `model_place`, so the
asm library's lowering theorems (`dataAddr_correct`, `call_correct`, …)
apply to code run in the linked program.

## Symbol visibility

The compiler gives an external symbol hidden ELF visibility (`.hidden`,
`STV_HIDDEN` in `st_other`) under `-fvisibility=hidden`, for the
definitions without a `visibility` attribute (`Compile.Opts.hiddenDefault`),
and under `__attribute__((visibility("hidden")))` (on a definition or on
a declaration it refers to); `visibility("default")` (Lean's
`LEAN_EXPORT`) keeps the default. Declarations without a `visibility`
attribute keep the default under `-fvisibility=hidden`, and an internal
symbol is local and default, attribute or not, as with GCC
(`Emit.visOf`, `Emit.undefVis`). A hidden declaration's undefined symbol
is hidden only when the emitted code or data refers to it: one whose
every use was discarded (`(void)&x;`) is left default, since GNU ld
requires a definition of every undefined hidden symbol, referred to or
not, and GCC emits none. `protected` and `internal` are refused, as a
flag (`Build.verifiedUnhonoured`) and as an attribute: by the intake on
the declarations it reads (`Slice.checkAttrs`, `C.Linked.WF.noObjAttrs`),
and by the driver wherever one is written (`Driver.VisAttr`, which also
refuses a second distinct explicit visibility in a unit (the same
value written twice passes), a restriction: the
frontend keeps a symbol's last and GCC its first, and with one per unit
they agree on the value; an explicit hidden in a unit with an assembler
label, since GCC 11 emits an asm-named declaration's undefined symbol
default whatever its attribute; and, as an allowlist of positions, one anywhere but a
file-scope GNU attribute outside every parenthesis, not after a `*`, not
on a tag and not in a `typedef`, or a file-scope C23 attribute at the
start of a declaration (C23 waits: lean-cc refuses `-std=c2x`): so every position where GCC takes it as a
type's and ignores it, which the frontend could give to the entity, is
refused, with some GCC honours, docs/COMPLETENESS.md).

**The link-model rule: hidden symbols are not preemptible.** In the
executables checked (non-PIE and PIE; a shared object, which the
driver's `-shared` links and checks, has its own rules, docs/DRIVER.md,
*Shared objects*, and docs/design/CODE-MODELS.md, section 10) no name of
our units is preemptible at all: `Linked.model` has `pre = false`
(*Symbol resolution and preemption*). Visibility does not change the static
binding of an admitted link (a hidden definition is still the one
definition of its name in the link; on the paths that run
`CLinkCheck` (the driver's link, `--check-image` with C units only) a
hidden reference no C unit defines is refused, not bound, and the image
check establishes, on every path, a strong hidden definition within the
static link that a unit of ours makes hidden itself (`hiddenUndefined`
and `hiddenByReference` together), and a foreign object linked into the image may still call
it, as `CallInTarget` admits by address), so `Link.lean` does not
model it. The linked-image check establishes the rest of the rule of
the image (`ImageCheck.visProblems`, with `dynamicProblemsWith`): every
one of our external symbols has, in the image's symbol table, the
visibility our units give it (the linker merges a symbol's visibilities
to the most constraining, ELF gABI, so a foreign object that makes one of
our default definitions hidden is refused, when the image keeps a global
entry for it: in a shared object, a default definition the image has
only as a local symbol, as a version script's `local:` or a foreign
hidden reference makes it, is not compared; our weak definitions and the
foreign symbols our units refer to with the default visibility are not
compared: the checked set is the names our units define strongly and
those they make hidden); in an executable, a hidden definition is never
in `.dynsym` (no definition in our pieces is, `dynExport`; a shared
object's exports are `sharedExportProblems`'), so no other image can
resolve it by name; and a name our units make hidden has a strong
definition of ours in the image, a global (`STB_GLOBAL`) one or, in a
dynamically linked executable, a localised one (below), so it binds
within the static link, never to a shared library. What GNU ld 2.41 does with
a hidden definition is a matter of its output binding in `.symtab`: it
keeps it `GLOBAL HIDDEN` in a static non-PIE executable, and in a
dynamically linked non-PIE one without `--export-dynamic` and without
an export selection or localisation rule naming it; in the dynamically linked executables measured
(tests/visibility), under `--export-dynamic` (PIE or not) it makes every
hidden definition local (`LOCAL DEFAULT`), referred to or not; in a PIE
without it, it makes local one that an `R_X86_64_PLT32` relocation
refers to (a call's, or a tail call's `jmp`, which GCC's code uses too;
the branch then binds directly to the definition), and keeps global one
that is unreferenced or referred to only by address (RIP-relative or in
data). The bundled `lld` always makes it `LOCAL HIDDEN`. These are
examples, not the whole rule: an export selection or a localisation
rule naming the symbol (`--export-dynamic-symbol`, `--dynamic-list`, a
version script's `local:`) makes it `LOCAL DEFAULT` in a dynamically
linked non-PIE too (a static non-PIE link keeps it `GLOBAL HIDDEN`
under all three, measured with GNU ld 2.41);
what the check needs is the definition `GLOBAL HIDDEN` in `.symtab`, or,
in a dynamically linked executable, a localised one: a local symbol the
ELF reader keeps as a candidate (`Elf.File.localCandidate`: a function
or object of nonzero size whose ordinary section index names an
allocated, non-thread-local section holding it, whose name no other
local symbol, section and file symbols aside, no non-local symbol of
`.symtab`, defined or not, and no entry of `.dynsym` has;
`Elf.File.rawSymbols`, the existing shared-object rule of PIC PR 4a and
4b, extended to dynamically linked executables by #245's second
part) and the model compares at our definition's address, with its size
and type (`LinkCheck.symErrors`). No static of ours has the name, since
our internal symbols carry the unit tag; a foreign file-scope `static`
of it makes two locals of the name, and the link is refused
(`hiddenLocalUnwitnessed`), as is a localised definition in a static
executable, whose locals the reader does not read. A localised
definition stands only for one of our hidden definitions, with the
visibility `STV_HIDDEN` (lld) or `STV_DEFAULT` (GNU ld; a protected or
internal one is refused, `visibility`): in an
executable, one standing for a name our units define with the default
visibility is refused (`defaultLocalized`: the image binds the name
locally, which the default visibility does not; the units checked may
not be the ones linked, as `--c-unit` without the original
`-fvisibility=hidden`, or the linker made a default definition local,
as a foreign hidden reference does in a PIE), and the
model takes no foreign definition from one, so that a
reference of ours does not bind to a foreign `static` with a unique
name. A shared object's localised hidden definitions are refused for
now (`hiddenLocalized`; the shared-object slice after PIC PR 5). Under
`-x`, which strips the input objects' local symbols but keeps the
linker's localised definitions, our units' anchors (their tagged
section-start labels, `Emit.startLabel`) are gone, and a localised
definition is no witness that they were not stripped
(`ImageCheck.localWitness`): the link is refused, as before. A name our
units make hidden must also be one a unit of ours defines hidden
(`hiddenByReference`): a hidden declaration's reference alone would make
a default definition hidden, and whether a compiler keeps the reference
is not fixed by the source (GCC drops one in code it discards). Nor
may it be a name GCC may call on its own (`hiddenCallTarget`,
`libraryName`: a C17 library, math, POSIX or glibc name such as `memset`
or `memcpy`, or a name C17 7.1.3p1 reserves for every use): GCC lowers a loop
to such a call, whose undefined symbol it emits default, and in a PIE
the call's `R_X86_64_PLT32` makes GNU ld localise the hidden definition.
The intake refuses the same names' explicit hidden attribute on a symbol
with external linkage (`Driver.hiddenCallTarget`; GCC ignores an
internal one's), the compile a unit's symbol hidden under one
(`CUnit.hiddenLibrarySymbol`, `-fvisibility=hidden`'s too), and a hidden reference that an unused
system-header definition holds, which the intake prunes and GCC at
`-O0` may emit (`Driver.prunedHiddenRef`), or any external reference
that a definition GCC may emit holds (`Driver.prunedEmittedRef`: GCC's
call through `R_X86_64_PLT32` localises a hidden definition in a PIE).
The definitions counted as emitted are a conservative root set (a
static function that is not inline or whose inline declaration may
follow its definition, a file-scope static object) and every removed
definition the roots reach through internal references. An emitted one
with assembly is refused whatever it names, because the references of
an `asm` template are not C references. A hidden function a PIC unit
defines with a local alias is checked as any hidden definition: its
unit's calls bind to the alias, so GNU ld keeps it `GLOBAL HIDDEN` in a
PIE where GCC's `R_X86_64_PLT32` call makes it local (unless another
trigger localises it: another object's `R_X86_64_PLT32` call,
`--export-dynamic` or an export selection or localisation rule naming
it, when the check reads it as a localised definition); both are hidden,
neither is in `.dynsym`, and the image's binding is the one the program
and the flags require (round 10 of PR #469 refused it, as a difference
from GCC's binding, until #245's second part).

**The source side.** `C.Linked.WF` admits default and hidden visibility
attributes (`noObjAttrs`, `noFunAttrs`, `SymbolAttrs.visOnly`), with
resolution's rule that a hidden reference is to a symbol a unit defines
(`visDef`: a hidden declaration counts when its unit refers to the
name, by the source's references, `usedSyms`; so a discarded address
still counts, a restriction, and a reference only in a typed
initialiser, which resolution's `visDef` counts, does not: with no unit
defining the name, such a link
is admitted by `Linked.WF` and has no resolution, and the driver
refuses every admitted initialiser that makes one, `Driver.BoolInit`;
the GNU builtins that can retain one, as `__builtin_add_overflow_p`'s
third operand, are the slice's `slice.builtin` refusal).
Visibility thus decides whether a link is admitted (`openInit` takes
`Linked.WF`); once it is, the steps and `ExportReach` do not read it,
and the environment may reach every external definition by name, a
hidden one too, which over-approximates. Resolving units whose only
attributes are visibilities, on their primary entries (`globals`,
`functions`; `sharedGlobals` and `sharedFunctions` are not erased), with
no inline-only definition, merged zero runs, not `Linked.plain`, in an
environment where `Linked.nullSym` is false of every name, referenced or
not (as `LinkEnv.plain`), gives, for every choice, those units with
those attributes erased (`resolveWith_visOnly`,
`VerifiedCC/C/VisErase.lean`). They are resolutions exactly when
`ResolveOK` holds, whose own obligations (`symSpell`, `ldAssign`,
`ldRefs`) `Linked.WF` does not state (`resolves_visOnly_iff`); the
closed start states have premises of their own (`closedInitA`). A plain
link resolves to itself in `LinkEnv.plain` (`resolves_plain`; a resolution in another environment also needs `ResolveOK`).

2026-12-18 (#245, coordinator ruling): visibility is not yet an input of
`srcOf` or of source startup's shared symbols, as the milestone 14 text
of PR #236 has it. In the executables supported it changes no source
behaviour; making the effective default and the attribute overrides
inputs of the source semantics moves to the `-shared` slice, where
interposition first matters.

## External calls

`X64.Step.extCall` is unchanged: at a foreign function's label, with the
stack aligned, the return slot mapped and inside the stack and the
direction flag clear, the machine emits `extCall g args` (the integer
argument registers, SysV) and waits; `extRet`, `callIn` and `retOut` are
as in milestone 2. These are the spike's source events (`Spike.Event`:
64-bit argument and result words, the environment's accesses as byte
reads and writes), and `SepCompCorrect` asks for a source LTS over
exactly `Spike.Event`. Calls between our units, and from our units to
our units through function pointers, are Kraken steps and produce no
event.

**Outstanding: the C semantics' events differ.** The C LTS
(`VerifiedCC/C`, docs/C-SEMANTICS.md) uses `VerifiedCC.C.Event`, whose
calls and returns carry sized ABI values, whose results are optional
(`void`), and whose environment operations include allocation and
freeing as well as accesses; it also has termination events (`exit`,
`abort`), which the target does not. So it cannot instantiate
`SepCompCorrect` as stated. Milestone 3 must either give the target the C events (an
ABI-level reading of `extCall`/`extRet`/`callIn`/`retOut`: argument
widths from the external's type, `void` returns, the environment's
allocations as newly mapped memory) or state the theorem through a
relation between the two event types; until then the statement shape
and the C semantics do not meet (docs/C-SEMANTICS.md, *Known
imprecisions*: the target lifting must carry the allocation and free
annotations and the ABI-width events).

## The separate-compilation statement

`SepCompCorrect compile obj Meets srcLink Init envRet` is the statement
shape of the primary theorem: if every unit compiles, every foreign
object meets its specification (`Meets`: the ABI and its behavioural
contract), the objects link into `L`, the loader assumption holds
(`LinkLoaded`) and the initial states are related (`Init`), then the image
of `L` refines `srcLink units specs`, the linked sources with the foreign
specifications. The whole-program theorem is the corollary with the C
library and startup files as the foreign components. It is a `Prop` with
the source side as parameters; the C semantics and the milestone-3
compiler instantiate and prove it.

## The loader assumption

`LinkLoaded L st s₀`: `L.wfErrors = []`; `X64.Loaded (L.toImage st) s₀`
(code unmapped, guard unmapped, stack mapped, read-only data outside the
guard and the stack, the boundary, the executable inside the canonical
lower half); and `InitMem L (byte s₀.data.dmem)`. It is satisfiable for
a program with data: `fixture_loaded` (`Target/LinkTests.lean`) proves
it for the test fixture with the stack and the image's data sections
mapped, using `check_initMem` for `InitMem`.

The linked-image check proves the parts that are about the image's bytes
from the image: `check_initMem` gives `InitMem L R.dataByte`, and
`check_code_unmapped` the image's part of `Loaded.code`. What remains
trusted (docs/TRUST.md) is that the loader maps the image's allocated
non-executable sections as `R.dataByte` says, sets up the stack and guard
as `Stack` says, and leaves the rest (heap, other mappings) to the
environment.

## The linked-image check (PLAN.md, *Testing*, item 6)

`check L R` compares a produced image `R` (`RawImage`: allocated
sections with flags and bytes, global and weak symbols and, in a shared object or a dynamically linked
executable, the local symbols that qualify as candidates,
`Elf.File.localCandidate`, and the dynamic definitions and PLT entries
the reader adds, as an ELF reader gives them, `Elf.File.rawSymbols`)
with the model:

* **sections**: no overlap, no writable-and-executable section, no data
  mapped in the code range (no non-executable section meets it; checked
  per section, not per byte, so the kernel can evaluate the check of an
  image whose `.text` hull is large), each nonempty section inside the model's hull of its
  kind (`RawSection.kind`, with the write and execute flags the reader
  derives from the `PT_LOAD` that maps them), so every nonempty executable section
  is in the model's code range and every byte of a nonwritable,
  non-executable section in the `.rodata` hull. These are checks of classification, containment,
  overlap and the code range, not an equality of permissions (an
  executable section is readable on the machine, while the model keeps
  code out of data memory). This
  is the section view only: the pages `PT_GNU_RELRO` makes read-only
  after relocation are a separate, page-level contribution to
  `Image.readOnly` (they may hold writable sections, padding no section
  covers, or bytes already read-only), checked by the image check's
  RELRO rules (docs/design/CODE-MODELS.md, D5);
* **sizes**: every byte of every piece lies in a section of its kind;
* **code**: at every instruction of our units, an encoding by the asm
  library's encoder (near or short branches) of the layout's size, with no
  GOT/PLT/TLS relocation, whose relocations resolve against the model's
  addresses without overflow (`Fragment.resolve`: `S + A − P` in range of
  its field), equals the image's bytes; so the instruction boundaries,
  the resolved relocations and the branch targets are the model's;
* **data**: our `.rodata`/`.data` bytes are the directives' bytes with
  data words resolved (in range), our `.bss` is zero;
* **symbols**: each symbol of the model is in the image's symbol table at
  its label's address, with the model's size, type and binding for ours.

### Reading the linked file (`Target/Elf.lean`)

`Elf.parse` reads an ELF64 little-endian `EM_X86_64` `ET_EXEC` file, or
an `ET_DYN` PIE (docs/design/CODE-MODELS.md; milestone 6), or an
`ET_DYN` shared object (no `PT_INTERP`; docs/design/CODE-MODELS.md,
section 10), as
the gABI lays it out: the file header (with extended numbering), the
program headers, the section headers and their names, the symbol table
and its strings, and the `SHT_RELA` sections `ld --emit-relocs` keeps.
Every read is bounds-checked and every field it relies on validated
(entry sizes, counts against the file's size, string tables
NUL-terminated and UTF-8, segment file contents inside the file when the
segment has any, `p_filesz > 0`: a `.bss`-only segment reads nothing at
its `p_offset`, which may be past the end of the file;
`p_vaddr ≡ p_offset` modulo the 4 KiB page, as the loader maps the file,
and modulo `p_align`, a power of two; symbol section indexes naming a
section, or `SHN_ABS`; relocation symbols inside the table, and the
address of each relocation of an allocated section inside that section,
`sh_info`. A relocation of a section that is not allocated is not
checked against it: `ld` writes its `r_offset` as an address from the
section's `sh_addr`, which need not be 0, and a compressed section's
`sh_size` is not the size its relocations address; PR 18's second and
third reviews; the relocation tables' file ranges disjoint, checked
before any is decoded, so headers describing one table again and again
cannot make the reader decode it again and again, PR 18's fifth review);
a failure is an `Elf.Error` naming the header, section, symbol or
relocation. It recurses only over `List.range` of checked counts. Symbol
names are decoded once per string-table offset and reused, so many
entries sharing one long name cost no more memory than the name (PR 18's
fourth review); the duplicate-name check of the global and weak symbols
keeps the names seen in a hash set, not a linear scan (PR 18's fifth
review).

`File.toRawImage` is the loader's view, which is what the check must see:

* non-PIC (`ET_EXEC`), static, or dynamically linked with eager binding
  (*Dynamically linked executables* below), or a PIE (`ET_DYN` with
  `DF_1_PIE`, eagerly bound, read at its link addresses, by the driver's
  post-link check and by `lean-cc --check-image`;
  docs/design/CODE-MODELS.md), or an eagerly bound shared object, read
  likewise (by `lean-cc --check-image`, and by the post-link check of
  the driver's `-shared`; docs/design/CODE-MODELS.md, section 10); no `STT_GNU_IFUNC`; thread-local storage
  only another object's (see `File.tlsErrors`, *Foreign thread-local
  storage* in `Target/Elf.lean`; issue #290, item 2);
* a program-header table Linux loads: one to 73 entries. Linux reads the
  table into one buffer of at most 64 KiB and at most a page (4 KiB on
  x86-64, so 73 entries of 56 bytes); with 74 it refuses the file
  (`ENOEXEC`, checked on Linux 6.12; PR 18's third review). Linux counts
  `e_phnum` itself and does not read the gABI's extended numbering, so
  `e_phnum = PN_XNUM` (`0xffff`, the count in section 0's `sh_info`) is
  refused whatever section 0 says (`Header.phXnum`; Linux gives
  `ENOEXEC`; PR 18's fourth review);
* the allocated sections do not overlap (see `sectionOverlapErrors`), checked on the
  section headers
  before any section's bytes are copied (`Elf.Error.sectionsOverlap`), so
  sections claiming one large range cannot make the reader copy it again
  and again;
* the `PT_LOAD` headers ascend by `p_vaddr`, as the ELF specification
  requires (Linux maps them in header order and zero-fills a tail only
  past the highest file-backed end it has seen, so a lower segment's
  tail listed after a higher segment may stay unmapped; #169's sixth
  review), and the segments are disjoint at 4 KiB page granularity (the
  loader maps pages, so a shared page would share permissions);
* each allocated section lies in one `PT_LOAD`; a section with contents
  lies in its file part at the offset the segment maps to its address, so
  `RawSection.bytes` are the bytes loaded there; a `SHT_NOBITS` section
  lies in the zero-filled part (a `.tbss`: see `File.tlsErrors`);
* a section's permissions are its segment's (`PF_W`, `PF_X`), which is
  what the loader grants, and the segment must grant what the section's
  flags ask for (`PF_R` always, `PF_W` for `SHF_WRITE`, `PF_X` for
  `SHF_EXECINSTR`; `Elf.Error.permission`): an `SHF_EXECINSTR` section in a
  segment without `PF_X` is refused (its bytes would not execute), and a
  segment more permissive than its sections (a writable `.rodata`) makes
  them so, which `check` refuses;
* an executable's entry point `e_entry` is in an executable section
  (`Elf.Error.entry`; a shared object's `e_entry` is read but not
  validated as a startup address);
* every `PT_LOAD` ends, page-rounded, at most at `2 ^ 47` (the canonical
  user half; sectionless segments included), and one that is not
  writable has no zero-filled tail (`p_memsz = p_filesz`): Linux does
  not ensure the zero fill of a read-only segment's last file page, and
  maps its further tail pages anonymously, which the reader does not
  model, so it refuses the case (`ld` puts `.bss` in the writable data
  segment, so ordinary output passes);
* a section the check reads is the only section of the file with its
  name (`Elf.Error.duplicateSection`), so the rows `objdump` lists under
  that name are this section's;
* read-only `SHT_NOTE` sections (`.note.gnu.property`, which gcc emits)
  are loader metadata, like the ELF and program headers the first segment
  maps below `.text`, and are not part of the program. Bytes the ELF
  file maps outside every section of the view are not compared with the
  model (the comparison reads `RawImage.sections`; an omitted note or
  `.relro_padding` still had its header, load, permissions and overlaps
  checked by the reader first). Inside the model's code range (a gap between `.text`
  and `.init`, say) they are no data memory (`Loaded.code`), and no
  instruction there is fetched as ours. Outside it, where the model maps
  them as data memory, they are environment data, under two separate
  rules: our instructions reach them as `Image.perms` allows (a write
  needs the span outside `Image.readOnly`, so not in a kept RELRO
  range), and for the environment's listed operations (`Open.Ops.read`,
  `Open.Ops.write`) the byte being mapped is the whole access
  condition (its allocations, `Open.Ops.alloc`, also need no read-only
  byte), a listed read still reporting the byte earlier operations
  left;
* lld's zero-filled `.relro_padding` at the end of `PT_GNU_RELRO`, when
  nonempty (empty sections are absent from the section view), is left
  out of the section view, only under the conditions of
  `Elf.File.relroPadding` and in a non-executable load segment, so that
  no piece of the model is there; what
  is trusted of its memory is in docs/TRUST.md, *lld's `.relro_padding`*;
* each symbol name once.

### The model of a linked file (`Target/ImageCheck.lean`)

The check compares the file with the model built from **our compiled
units** and **the declared foreign components**:

* a `CompiledUnit` is what the code generator produces: pieces of Kraken
  directives with their layout sizes, and the unit's global and weak
  symbols. Each piece starts with a label that `as` keeps in the symbol
  table (its anchor; not a `.L` label); the piece's base is the address of
  the one image symbol of that name (`place`). An anchor is not
  preemptible: a local label of the unit, matched with a local symbol, or
  one of its strong symbols, matched with a global one, in a section; a
  weak symbol is no anchor (`anchorWeak`), since when it loses
  resolution the image's symbol of its name is the winner's (so `aux`'s
  weak `tally` piece is placed by the local label `aux_data`). The
  anchor's symbol has exactly the binding asked for (`STB_LOCAL` or
  `STB_GLOBAL`), and the piece lies inside the allocated section its
  section index names (`anchorSection`). Where the linker put each
  input section is its choice; everything else about our pieces is
  checked, not read. `CompiledUnit.asm` prints the unit through the asm
  library's `Program` (checked by `Program.check`) as the `as` source the
  driver assembles;
* the foreign components are the rest of the image: every part of an
  allocated section outside our pieces is an opaque foreign piece of the
  section's kind, labelled with the image's global and weak symbols in it
  (linker-defined symbols past a section's end, such as `_end`, label no
  byte and are left out; a symbol our units define strongly is never
  taken as foreign, so a wrong value of it is a symbol error). A
  `ForeignFn` declares a foreign function's contract: its numbers of
  INTEGER arguments (its arity in the link) and of SSE ones, and its
  result's class (`--foreign=NAME:SIG`, docs/DRIVER.md); a
  declared function the image lacks is an error (`foreignMissing`), and
  a foreign function our units refer to without a declaration has no
  arity, which `link` rejects (`LinkError.noArity`). The environment's return
  label (`__vcc_env_ret`, `--env-ret`) is an image symbol in foreign code;
* the components are linked by `link` (foreign first, so that between
  weak definitions the image's choice wins; a tie the image cannot
  settle is refused, see *Weak ties* below), which includes the linked
  program's well-formedness (`Linked.wfErrors`: layout, opaque foreign
  pieces, arities, no relocation modifier `sym@MOD`, so a unit calling
  `helper@PLT` is refused even though `ld -static` resolves it to a
  direct call), and `check` runs; every retained relocation in our
  pieces must be `R_X86_64_64`, `_PC32`, `_PLT32`, `_32` or `_32S`. A
  relocation is in our pieces by its address, unless its relocation
  section is that of a section that is not loaded (`unloadedRelocs`:
  `sh_info` names a section that is not allocated, the relocation
  section's name is `.rela` and that section's, and every relocation's
  address is in that section's addresses unless it is compressed): `ld`
  may place a debug section at the address of our code, and its
  relocations patch no loaded byte; a relocation section that fails
  this, say `.rela.text` naming `.comment`, is read by address (PR 18's
  fifth review);
* the rest of the loader's view is checked against the model
  (`imageProblems`): every external (`Linked.externs`) has an address in
  an executable section, distinct from every other external's and from
  the environment's return label's (`boundaryProblems`, giving
  `X64.Boundary`'s `extAddr`, `extInj` and `extRet`: a C alias of a
  declared function declared too is refused); no loadable segment that is
  not executable meets the model's code range at page granularity
  (`segmentProblems`: a data segment holding no section, absent from
  `RawImage`, is mapped all the same); the entry point is in an
  executable section, outside our pieces, and, with a startup contract
  (`--start`, by default `_start`), the startup symbol's value
  (`entryProblems`); no
  writable segment, and none that is not executable, meets the code
  range; no writable or executable segment meets the `.rodata` hull
  (`Linked.hull .rodata`, the first of the image's `readOnly` ranges
  when there are `.rodata` pieces, all of it, bytes a kept `PT_GNU_RELRO` range also covers included; the
  kept ranges, which a writable segment usually holds, are checked
  separately) at page granularity (`roSegmentProblems`: a writable segment with no section
  between two read-only sections is refused; PR 18's third review);
  every exported function's address is one the model can fetch an
  instruction at (`exportProblems`, `fetchOk`, which implies `X64.Fetch`:
  `Boundary.entryFetch`; the empty data a losing weak alias's label is
  erased to, `Link.erase`, is inert there);
* every foreign label in code that our units refer to (a call's or
  jump's target, or an address taken), weak definitions of ours that
  lost included, needs a declared contract (`noContract`), whatever its
  ELF type: a declared foreign function is a function with its
  contract's arity even as an untyped assembly label; a function
  declared with two different contracts (an argument count or the
  result's class) is refused (`foreignConflict`). The names
  counted are all those our units mention (`Component.mentions`), not
  only those they leave undefined (`Component.refs`): a unit's call of a
  weak function it defines itself binds, after resolution, to the
  foreign winner when that one wins, and needs its contract; `link`'s
  `noArity` counts them the same way (PR 18's third review). A foreign
  label our code branches to (a `call`'s, `jmp`'s or `jcc`'s target)
  needs a contract wherever it is, not only in code
  (`foreignCodeLabels`): a foreign data object that preempts a weak
  function of ours that we call is not exempt (PR 18's fourth review);
* every direct branch of our code (`call`, `jmp`, `jcc`, `jrcxz`),
  resolved at its own address as Kraken's semantics computes it
  (`branchDests`, `constValue`: a `.rel c` operand reaches the
  instruction's end plus `c`, a `jcc` its label's address), reaches
  exactly the address of a declared foreign function (an external, whose
  address `boundaryProblems` checks is executable, and where the
  boundary intercepts the call) or the start of an instruction of ours
  (`fetchOk`; `callTargetProblems`, `callTarget`): a call of a name a
  foreign data object won is refused, with or without a contract (with
  one, `boundaryProblems` also refuses its non-executable address; PR 18's
  fourth review), and so is `call helper+1`, which names the declared
  `helper` but reaches inside it, as is a branch whose destination has
  no value (PR 18's fifth review);
* our symbols' ELF types (`symTypeProblems`, in `model`): for every name
  our units define whose winner in the link model (`Link.winner` over
  `ours ++ [fc]`) is ours, the image's symbol has the winner's type,
  `STT_FUNC` or `STT_OBJECT`. The winner is the model's, not found by
  address: a weak object label at the end of one unit's piece may share
  its address with a strong function of the next (PR 18's fourth and
  fifth reviews);
* finally our code is read back (`Target/Disasm.lean`), each reading
  compared with the model's instruction normalised and resolved at its
  address (`X86Asm.Decode.normalise`): by the asm library's decoder
  on the image's bytes (`decodeErrors`: one instruction of the layout's
  size, equal to the model's), and by `objdump -d -z -w --insn-width=16`,
  the independent disassembler (`disasmErrors`: an instruction starts at
  each of ours, of the layout's size, and its mnemonic, prefixes and
  operands, branch targets and `%rip` displacements included, are the
  model's, as the asm library's reader of `objdump`'s AT&T text,
  `Encoding.checkText`, compares them; `checkText` compares only the
  `lock`, `notrack` and `rep` prefixes, so `prefixesOk` also refuses any
  other prefix word `objdump` prints, such as `data16` or `repnz` on a
  `ret`, unless the instruction has it: `addr32` for a 32-bit address
  size, and any on a `nop`, whose padding forms `objdump` prints with
  prefixes; PR 18's third review; `objdump`'s `xchg` reading of the
  model's two-byte `nop`, which `checkText` accepts without reading its
  operands, must be `xchg %ax,%ax`, the rendering of the encoder's
  two-byte `nop` `66 90` (`Encode.nopBytes 2`), `nopXchgOk`: `xchg
  %ax,%bx` is no `nop` (PR 18's fourth review), nor is the
  self-exchange `xchg %ecx,%ecx`, which clears the upper half of `rcx`
  (PR 18's fifth review)). The row read is the one listed at
  the address under the image's section holding it (`objdump` lists the
  executable sections that are not allocated too, and one may share an
  address with ours), exactly one, and its bytes must be the image's
  there, so `objdump` reads the bytes the other checks read. A bug in the
  encoder therefore passes only if the decoder and `objdump` agree with
  it.

The checks of a piece's bytes go by interval (`RawImage.covers`,
`RawSection.meets`): the sections cover the piece, and every section
meeting it has the piece's kind (`pieceOk`), maps data there
(`pieceMapped`) or holds zero there (`bssOk`, a `@nobits` section
without enumerating its bytes), so a large `.bss` in a small file costs
nothing; `pieceMapped_spec` and `bssOk_spec` give the byte-wise facts
`check_initMem` uses.

`checkFile_nil`: a file that passes parses, its loader view is `R`, and
`L` is the exact result of `model` (with no problem): the link of our
units placed by `place` and then a foreign component (`ours ++ [fc]`,
the order of `Main.LinkedFrom`: compiled units first; PR 21's eighth
review, `ImageTests.model_linkedFrom_order`); `check L R = []`, and
the relocation, read-back and `imageProblems` lists are empty. Hence
`L.wfErrors = []`, `InitMem L R.dataByte`, no code mapped as data by a
section or by a segment (nor writable), no writable or executable
segment in the `.rodata` hull, the boundary's address facts
(`BoundaryAddrs`), every exported function fetchable (`entryFetch`),
and, in an executable, the entry point in an executable section, outside
our pieces, at the startup symbol when one is supplied (a shared
object's `e_entry` is not validated as a startup address): the `wf` and
`init` parts of `LinkLoaded`, the image's
part of `Loaded.code`, and `Boundary.extAddr`, `extInj` and `extRet`.

The conditions PLAN.md lists for the linked-image check, and where each
is checked:

| PLAN.md condition | Where |
|---|---|
| instruction boundaries | `LinkCheck.instrOk` (the encoding has the layout's size, at the layout's address); `Disasm.decodeErrors` (the decoder reads the layout's size); `Disasm.disasmErrors` (`objdump` starts an instruction there, of that size); `place` and `pieceErrors` (pieces at their anchors, inside sections of their kind) |
| data | `LinkCheck.dataDirOk`, `bssOk` (our `.rodata`/`.data` bytes, `.bss` zero), `sectionErrors` (a nonempty nonwritable, non-executable section is in the `.rodata` hull, no writable code, no data in the code range; the protection after relocation is the RELRO checks', below), `Elf.File.rawSection` (bytes and permissions as the loader maps them) |
| symbols | `LinkCheck.symErrors` (every model symbol at its label's address; ours with the model's size, type and binding); `symTypeProblems` (the link model's winner, if ours, `STT_FUNC` or `STT_OBJECT`); `place` (one non-preemptible image symbol per anchor); `foreignMissing`; `boundaryProblems` (the externals' addresses); `weakTies` (no weak tie the link order settles) |
| entry point | `Elf.File.toRawImage` and `entryProblems`, for an executable (`e_entry` executable, outside our pieces, the startup symbol when one is supplied); a shared object's `e_entry` is not validated as a startup address, and it has no startup symbol (`sharedStartProblems`) |
| an image Linux loads, within the checker's supported rules (for a dynamically loaded file, one `PT_GNU_RELRO` header at most) | `Elf.File.staticErrors` (the program-header table, no `PN_XNUM`, the segments), `segmentProblems` and `roSegmentProblems` (the segments' permissions in the code range and the `.rodata` hull); for a dynamically loaded file, `relroMapProblems` (at most one `PT_GNU_RELRO` header, its pages mapped) and no page executable (`relroMeetsExec`: in a full check through `dynamicProblems`, which also refuses a `.text` piece there; in `--loader-only` through `relroExecProblems`), and `Problem.relroDropped` in the model (no range the link left out) |
| resolved relocations | `LinkCheck.instrOk` (`Fragment.resolve` against the model's addresses, in range) and `Linked.dirBytes` for data words; `relocProblems` (retained relocations of static kinds, every one read by its address, whatever section it names, except those of a relocation section of a section that is not loaded, `unloadedRelocs`); `LinkError.modifier` (no `sym@MOD`) |
| branch targets | `LinkCheck.instrOk` (the resolved displacement's bytes); `Disasm.decodeErrors` and `disasmErrors` (the decoded or disassembled target is the model's label address); `callTargetProblems` (each destination, resolved at the branch's address, exactly a declared foreign function's address or the start of an instruction of ours) |
| the asm library's decoder | `Disasm.decodeErrors` |
| an independent disassembler | `Disasm.disasmErrors` (GNU `objdump`) |
| part of the delivery path; `lean-cc` fails on a mismatch | the post-link gate in `Driver/Main.lean` (the map, the records, their replay and the listing of discards, any of which may refuse the link first), then the image comparison `Driver/CheckImage.postLink`, against the units the link kept (*Units the link discarded* in docs/DRIVER.md), after a link of C compiled in the invocation or of objects with unit records, which it replays (*Checking separate links* there): freestanding (`-nostdlib`, static non-PIE) and with the host C library (a PIE or not, as the host gcc's default is or `-pie`/`-no-pie` say; `-z now`, `Driver.hostLinkArgs`), and `-shared` (a shared object, with the C library or without it). Outside it by its options: a user's `-static` or `-z lazy` executable link with the host C library (refused under `-shared`). Not reached for want of checked bytes: a link that included none of its inputs' recorded units (an archive of which it took no member), or whose units have no code or data (declarations alone). Each of these, in an executable's link, gets a note on standard error (under `-shared` each is refused: docs/DRIVER.md, *Shared objects*) (a freestanding one, after the checked-`main` requirement of `CLinkCheck.mainProblem`, which refuses it without one), or is refused under `-fvcc-require-image-check` (a temporary deviation from PLAN.md, docs/TRUST.md) |
| executable or shared object | non-PIE executables, static or dynamically linked with `-z now` (*Dynamically linked executables*); PIEs with eager binding (milestone 6, docs/design/CODE-MODELS.md); shared objects: the standalone `--check-image` reads one linked externally (PIC PR 4a, docs/design/CODE-MODELS.md, section 10), and the driver's `-shared` links and checks one (PIC PR 6b; docs/DRIVER.md, *Shared objects*) |

### In the driver (`Driver/CheckImage.lean`)

`postLink` is the image comparison the post-link gate of
`Driver/Main.lean` reaches after its own checks (the map, the records,
their replay, the listing of discards, any of which may refuse the link
before it). It runs after a link `lean-cc` performs of C units it compiled in
the same invocation (or replayed from their records), with those of them
the link kept (`CUnit.unitOfObj`; docs/DRIVER.md, *Units the link
discarded*), the foreign functions their prototyped declarations name with their
contracts (`CUnit.foreignOf`, through `ImageCheck.protosOf` since decision
50's PR C2c removed `Open.extOf`), and, separately, the units' prototypes
(`protos`, `CUnit.protosOfTagged`). The prototype comparison
`ImageCheck.arityProblems` reads both, and they can differ on a
standalone check, where an explicit `--foreign` contract can disagree
with the derived prototype. The planned PR C3 removes the link model's
arity gates, `LinkError.arity` and `noArity`, but not these inputs.
`postLink` fails the build and lists the diagnostics the image checker
returns (a reader or model error is returned before the later checks
run). It runs on **freestanding links** (`-nostdlib`): the
driver links them with `-static -no-pie -Wl,--emit-relocs` and its own
startup object first (`Driver.startupAsm`: `_start` calls `main`, the
return site is `__vcc_env_ret`, the process exits with `main`'s result),
so the image is in the reader's scope and the check is mandatory. It
also runs, mandatory, on **links with the host C library**, which the
driver links against the shared library with eager binding, keeping the
relocations, a PIE or not as gcc links by default (`-Wl,-z,now
-Wl,--emit-relocs` and no `-pie` or `-no-pie` of the driver's:
`Driver.hostLinkArgs`, `CheckImage.dynLinkFlags`; *Dynamically linked
executables* and docs/design/CODE-MODELS.md, section 6; a user's `-pie`
or `-no-pie` selects the kind, also checked; the environment's return label is then
`__vcc_env_ret` if the image defines it, else `_start`,
`CheckImage.envRetFor`; a `-shared` link, with the C library or
without it, makes a shared object, checked as one, docs/DRIVER.md,
*Shared objects*). Only what the user asks for explicitly stays
outside its scope (`Driver.uncheckedReason`): in an executable's link,
a static glibc (`-static`) and lazy binding (`-z lazy`; under `-shared`
both are refused, docs/DRIVER.md, *Shared objects*). For those the driver
prints a note on standard error (`Driver.uncheckedNote`), and
`-fvcc-require-image-check` refuses the link instead. This is a
temporary deviation from PLAN.md (*Testing*, item 6), recorded in
docs/TRUST.md. A link in scope, where the check is mandatory, can
still leave it nothing to check, and the check does not run: one that
included none of the recorded units its inputs carry (an archive of
lean-cc's units of which it took no member), or whose kept units have
no code or data (declarations alone, `CUnit.hasCheckedBytes`). An
executable's link of either kind gets a note (`Driver.uncheckedNote`,
with that reason), and `-fvcc-require-image-check` refuses it after the
link, publishing neither the executable nor a requested link map
(`-Map`; a compile step's output, such as a `-MD` dependency file, may
already be written); a freestanding one is refused before that by
the checked-`main` requirement (`CLinkCheck.mainProblem`), and under
`-shared` each is refused (docs/DRIVER.md, *Shared objects*). A link
whose image has a symbol table and carries the units' records, and in
which every unit appears discarded (each has code or data, and none of
its anchors or symbols is in the image's tables, as after `ld -x`
strips the local symbols of units with internal linkage only), is
refused (`ImageCheck.Problem.allDiscarded`), not let through as one
that checks nothing. A link in which some units appear discarded and
no unit has a local anchor in the image to witness that its local
symbols were not stripped (a declarations-only unit has none) is
refused too (`ImageCheck.Problem.discardUnwitnessed`). The note above
for kept units of declarations alone comes only after these discard
checks pass: a unit of declarations alone never appears discarded, so
a link whose recorded units are all declarations alone gets it. An
image with no `SHT_SYMTAB` section (`.symtab`; stripped, whether or not
it keeps `.dynsym`) is refused by the ELF reader
(`Elf.Error.noSymtab`) when the image comparison runs (a link that kept
none of its recorded units, or whose kept units are declarations alone,
gets the note instead, stripped or not). Objects compiled by `lean-cc -c` (or `-r`) carry unit
records (`.note.vcc.unit`), and a later link of them is checked from
those records, replayed (docs/DRIVER.md, *Checking separate links*),
against the units the link kept; a final link with no record in its
inputs and no C compiled in the invocation gets a note in an
executable's link, and is refused under `-fvcc-require-image-check`
(PR 21's ninth and tenth reviews), or always under `-shared`
(docs/DRIVER.md, *Shared objects*).
`--check-image=FILE` without `--unit`, `--c-unit` or `--loader-only` checks an image
from its records the same way, and `--check-image=FILE --c-unit=FILE.c...`
from the given sources. The record-based check reads `FILE` once and
its result is about those bytes: a consumer keeps that version of the
file.
`lean-cc --check-image=FILE --unit=NAME...
--foreign=NAME:SIG... [--env-ret=LABEL] [--start=SYMBOL]
[--objdump=CMD]` runs the check alone against registered units, and
`lean-cc --emit-unit=NAME` prints one. The mode option must come first
(so a value of another option, `-o --emit-unit=x`, never selects a
mode). The units come from registered units (`--unit`) and C files
compiled again (`--c-unit`), both together when both are given, or, with
neither, from the unit records the image carries (`UnitRecord`). With
any `--unit`, the C-source interface and the C link check
(`CLinkCheck`) are skipped for the whole invocation, so a mixed one
checks its C units' images but not their C interface. With no unit with
code or data from any of them (none at all, or only declarations, such
as a `--c-unit` holding `extern int f(void);`; `hasCheckedBytes`) every
byte would be foreign and the comparisons vacuous, so the check refuses
to run. `--loader-only` is a separate invocation, which takes neither
`--unit` nor `--c-unit` and replays no record, and checks the loader's view
alone (`ImageCheck.loaderProblems`: the
reader's loader view, no writable and executable section, the
startup symbol, and, for a dynamically loaded file, the RELRO checks
on the file alone: at most one `PT_GNU_RELRO` header, its pages mapped
and none executable, `relroMapProblems` and `relroExecProblems`; it
builds no model, so it cannot compare the ranges with the ones a link
keeps (`Problem.relroDropped`), so needs no environment return
label, and runs no disassembler, so needs no `objdump`; PR 18's third
review). The disassembler is `objdump` (or `$VCC_OBJDUMP`); if it
cannot be run the check fails. It runs with `LC_ALL=C` (the listing's
headings are read in English) and gets `--` before the file name; a
relative name starting with `@`, which GNU `objdump` would read as a
response file even after `--`, is passed as `./@...` (PR 18's fourth
review).

### Tests

`tests/link-image.sh` prints the units of `Target/ImageUnits.lean`,
assembles them with `as`, links them with `ld -static` (with and without
`--emit-relocs`) to a startup file and a gcc-compiled C function, reads
the result back and checks it; then each corruption must be rejected for
its reason: a flipped byte in a call, a displacement, a data word, a
`.long` and `.rodata`; a wrong symbol value (ours, a foreign function's,
an anchor's); overlapping segments; `.rodata` writable by its segment, or
`SHF_WRITE` in a read-only segment; `.text` in a segment without `PF_X`,
`.rodata` in one without `PF_R`; a writable `.text`; a segment whose
address and offset differ in page offset, or whose `p_align` is not a
power of two; the entry point in `.data`, in our code, or not at
`_start`; our object `counter` as `STT_NOTYPE`; a symbol section index
past the table; a truncated file; a stripped file; an undeclared
(`noArity`) or missing foreign function; two declared foreign functions
at one address (a C alias); a unit calling `helper@PLT` (`modifier`); a
dynamically linked executable; a file that is not ELF; a check without
`--unit` or `--loader-only`. A fixture `corrupt.py` cannot generate is
a failure, and the script's status is nonzero on any failure. These
pass: `aux`'s weak `tally` losing to a strong foreign `tally`; a 4 GiB
foreign `.bss` (checked by interval); `--loader-only` alone; and
`-c x.s -o --emit-unit=demo` compiles (an option's value is no mode). PR 18's second review adds: rejected, a
read-only segment with a zero-filled tail, two sections named `.text`,
an anchor indexing a section that is not allocated, an untyped assembly
`helper` called without a contract, two arities for `helper`; passing,
an image with compressed debug sections (`--compress-debug-sections`),
the check under a French locale, an image file named `-image`, and the
untyped `helper` with its contract. PR 18's third review adds: rejected,
a call of the `weakCall` unit's own weak `wfn` when a foreign `wfn`
without a contract wins, a writable sectionless segment between two
read-only sections (`.rodata` and a far `.farro`), 74 program headers
(also with `--loader-only`), two allocated sections at one range, a GOT
relocation at our call in a relocation section naming `.comment`, a
missing startup symbol with `--loader-only`, and `objdump` showing
`data16 ret` or `repnz ret`; passing, `weakCall` with its weak
definitions winning, and losing (`wcall`'s address then holds the erased
weak alias `walias`; `--foreign=wfn:0`), a `.debug_info` at a nonzero
address, the far read-only section, a `.bss`-only segment whose file
offset is past the end of the file (it also runs), 73 program headers
(it also runs), the relocation section naming `.comment` (read by
address), and `--loader-only` on a minimal executable with no
`__vcc_env_ret` and no `objdump`. PR 18's fourth review adds: rejected,
the `weakCall` unit's call of `wfn` when a strong foreign data object
`wfn` (`wfn-data.s`) wins, without a contract (`noContract` and
`callTarget`) and with one (the boundary's non-executable address); a
weak foreign `wfn` (`wfn-weak.s`) linked before `weakCall`, which wins
the tie (`weakTie`); `e_phnum = PN_XNUM` with the count in section 0
(also with `--loader-only`; Linux refuses it); passing, the weak foreign
`wfn` linked after `weakCall` (ours wins, as with our units first), and
an image named `@image` next to a file `image` that `objdump` would read
as a response file. PR 18's fifth review adds: rejected, the `demoOff`
unit's `call helper+1` (`callTarget`), `.rela.debug_vcc` naming
`.comment` (read by address: its `R_X86_64_16` at `main`), and
`.rela.data` given `.rela.text`'s file range (overlapping relocation
tables, also with `--loader-only`); passing, a foreign `.debug_vcc`
(`dbgvcc.s`) placed at `main`'s address with an `R_X86_64_16`
relocation there. The flipped call byte is also reported by the
decoder and by `objdump`. Then the independent disassembler is replaced
by a wrong one (`tests/link-image/fake-objdump.sh`, `--objdump`): a wrong
mnemonic, register or branch target, a missing instruction, a moved
boundary and other bytes than the image's are each rejected, as is a
disassembler that cannot be run.

`Target/ElfTests.lean` checks the reader on hand-built bytes: the header
and segment validation, and the loader's view of a small static
executable (permissions from the segment and the permissions a section
needs, page congruence and `p_align`, page-shared segments, a wrong file
offset, `SHT_NOBITS` in the file part, an interpreter, the entry point,
symbol section indexes, duplicate and local symbols, relocation
addresses outside their allocated section; PR 18's third review: a
`.bss`-only segment's offset past the end, overlapping sections, the
program-header limit, relocations of sections that are not allocated,
the loader-only check; PR 18's fourth review: `PN_XNUM`, symbols sharing
a string-table offset; PR 18's fifth review: overlapping relocation
tables). `Target/ImageTests.lean` checks the read-back on the
`LinkTests` fixture (the decoder on a changed register and a short
instruction; hand-written `objdump` listings with a wrong mnemonic,
register, target, length, bytes, a missing line, another section's row
at our address), the retained relocation kinds, the foreign pieces'
intervals, the anchors' placement (weak and local anchors), our symbols'
ELF types, the boundary's addresses (an alias, an external at `envRet`,
one in `.rodata`), a data segment in the code range, and the entry
point; PR 18's third review: a contract for a call of a unit's own weak
function, relocations read by address, segments in the read-only data
range, an export at an erased weak alias, and `objdump`'s prefixes; PR
18's fourth review: branch targets (a foreign data object winning a
called name), a contract for a foreign callee outside code, weak ties,
`objdump`'s `xchg` for a two-byte `nop`, the ELF type of the winner of
two of our definitions, and `./` before an image name starting with
`@`; PR 18's fifth review: branch destinations resolved at their
addresses (`call helper+1`, `call main+1`, a `jcc`), only `xchg
%ax,%ax` for the two-byte `nop`, the relocations of a section that is
not loaded, and the winner's ELF type where a losing weak label shares
its address.
`Target/LinkTests.lean`'s `weak_self_call_no_arity` checks `link`'s
`noArity` for a unit's own weak function preempted by a foreign one. The
tests over strings are evaluated when the file is elaborated (`run_tac
expectEq`), as the kernel does not reduce the string functions; the
mutation blocks of `Target/Elf.lean`, `ImageCheck.lean` and
`Disasm.lean` (docs/design/MUTATIONS.md) are killed by them.

Lane D adds (*Dynamically linked executables*): passing, the `dynMain`
unit (`main` returns `labs(-5)` and reads through `environ`) linked by gcc against
`libc.so.6` with `-no-pie -z now`, also with IBT PLT entries
(`-z ibtplt`), and `demo`/`aux`/`helper.c` likewise (both run), and the
loader's view of a minimal `-z now` executable; rejected, lazy binding
(gcc's default here, and `DT_FLAGS`/`DT_FLAGS_1` cleared), a PIE, a
corrupted `.plt` or `.plt.sec` byte, a corrupted GOT byte, the
`R_X86_64_JUMP_SLOT` moved off its slot, a corrupted byte of our call of
`labs`, another interpreter, `main` exported (`-E`), a dynamic relocation
retargeted at our `counter`, and `PT_GNU_RELRO` grown over our `.data`.
`Target/ElfTests.lean` checks the reader's dynamic parts on a hand-built
parsed file (`dynF`: `dyn_ok`, `dyn_lazy`, `dyn_interp`, `dyn_tables`,
`dyn_relocs`, `plt_symbols`, `plt_got`, `dyn_meta`) and
`ImageCheck.dynamicProblems` against the linking fixture
(`dyn_problems`); `Target/OpenTests.lean` `fixture_libc_ret` the
environment's return addresses outside the image.

### Weak ties (a restriction)

`checkFile_nil` describes the link `ours ++ [fc]` (our units first, the
order of `Main.LinkedFrom` and `SepCompCorrect`), but the image's linker
may have seen the foreign objects first (`crt1.o` before ours, say). The
two orders resolve every name alike except a tie between weak
definitions, where the linker takes the first in link order. The image's
symbol table shows only the winner, so the check cannot recover the
order in which `ld` saw the losers. It therefore refuses a name with a weak definition in
one of our units whose image symbol is a weak foreign one (`weakTies`,
`Problem.weakTie`): with our units first, ours would have won. Every
other case agrees in both orders: a strong definition wins in any order
(two strong definitions do not link), and when a weak definition of
ours wins, it is the first weak one with our units first. So the
restriction is: **a weak definition in our units may lose only to a
strong definition.** Link our objects before the foreign ones (as
`lean-cc` does), or make the foreign definition strong, and ordinary
`ld` output passes. `tests/link-image.sh` links a weak foreign `wfn`
(`wfn-weak.s`) before and after the `weakCall` unit: before, the image
is refused; after, it passes.

### What the check does not do yet, and where it goes

* **Read-back of data and of foreign code**: the decoder and `objdump`
  read back our instructions only; our data is compared byte by byte
  with the model (`dataDirOk`), and foreign code is opaque. Padding
  (`blank`) and byte directives in our `.text` are not disassembled, and
  `objdump` may lose synchronisation after them (it then reports no
  instruction at our next one, which fails the check, not passes it).
* **The startup code of the C library**: with glibc's `crt1.o` the
  environment's return site has no symbol (the checker then takes the
  startup symbol as the environment's return label, which the open
  semantics does not use; *Dynamically linked executables*); a static
  glibc has `STT_GNU_IFUNC` and IRELATIVE relocations, which the
  reader refuses (its `PT_TLS` alone would pass as another object's). Linking against the shared `libc.so.6` with `-no-pie
  -z now` is covered.
* **Linker relaxation**: under the static model nothing is relaxed
  (no GOT, no TLS). GOT-to-direct call relaxation and TLS relaxation
  come with the GOT and TLS.

## Dynamically linked executables (lane D)

A non-PIE executable linked against the shared C library (`gcc -no-pie
-Wl,-z,now,--emit-relocs`: `Driver.hostLinkArgs` gives the
`-Wl,-z,now -Wl,--emit-relocs`, and `-no-pie` is the user's explicit
choice, or the default of a host that does not link PIEs; #187's
fourteenth review) is checked like a static one. Measured on this host (gcc 11.5, ld 2.41, glibc 2.34):
such a link has `PT_PHDR`, `PT_INTERP` (`/lib64/ld-linux-x86-64.so.2`),
`PT_DYNAMIC` and `PT_GNU_RELRO` besides the loadable segments; read-only
dynamic-linking metadata before `.text` (`.interp`, `.gnu.hash`,
`.dynsym`, `.dynstr`, `.gnu.version`, `.gnu.version_r`, `.rela.dyn`,
`.rela.plt`); `.init`, `.plt` (and `.plt.sec` with `-z ibtplt`), `.text`,
`.fini` in the code; `.dynamic` and `.got` (with `-z now` the PLT's slots
are in `.got`, inside RELRO) before `.data`. The dynamic relocations are
`R_X86_64_GLOB_DAT` (only `crt1.o`'s, for `__libc_start_main` and the
weak `__gmon_start__`/`_ITM_*`), one `R_X86_64_JUMP_SLOT` per function of
a shared library our code calls, and `R_X86_64_COPY` for each object of
a shared library our non-PIC code reads (`environ` is copied as
`__environ`, and defined in `.dynsym` under its three names).

The model:

* **the PLT entries are the shared libraries' functions**
  (`Elf.File.pltSymbols`): an entry of `.plt` or `.plt.sec` that is `jmp
  *G(%rip)` (after an `endbr64` and/or a `bnd` prefix) through the field
  `G` of a `R_X86_64_JUMP_SLOT` relocation against the undefined function
  `f` is `f`'s address. Our call of `f` is resolved by `ld` to the entry
  (`call f`, `R_X86_64_PLT32` or `_PC32`, no `@PLT` modifier), and the
  boundary intercepts it there as a call of `f` (`extCall`), with `f`'s
  contract (`--foreign`). As a consistency check, `G` holds what `ld`
  writes there, the entry's lazy stub (`push $i` of the relocation's
  index), though eager binding overwrites it: so a corrupted PLT byte, a
  corrupted GOT byte, and a relocation moved off its slot are each
  rejected (`tests/link-image.sh`, `Target/ElfTests.lean` `plt_symbols`,
  `plt_got`);
* **the shared libraries' objects are the executable's copies**
  (`dynDefSymbols`): our `environ` is the copy (see also
  `versionedDynName`);
* **`.dynamic`, `.got`/`.got.plt`** are foreign opaque `.data` pieces, as
  any foreign data; **`.interp`, the hash and version tables, `.dynsym`,
  `.dynstr` and the dynamic relocation tables** are loader metadata, like
  the notes, not part of the program (`dynMeta`): they lie before `.text`,
  where the model has no section kind;
* **the dynamic loader is trusted** (docs/TRUST.md, *The dynamic
  loader*): before control reaches `e_entry` it resolves every relocation
  to the named symbol's definition. The reader checks that the file asks
  for no more (`Elf.File.dynamicErrors`): the psABI's interpreter (its
  name also mapped, readable, at `PT_INTERP`'s `p_vaddr`; PR 21's ninth
  review); the
  dynamic section at `PT_DYNAMIC`; known tags only, the ones it reads
  once each; `DT_HASH`, `DT_GNU_HASH`, `DT_VERSYM`, `DT_VERNEED` and
  `DT_VERDEF` the sections of their types, loaded from their contents,
  and walkable inside them (`lookupTableErrors`; PR 21's seventh review;
  every `DT_HASH` chain a bucket reaches ends at index 0, PR 21's ninth
  review; `DT_VERSYM` present exactly when `DT_VERNEED` or `DT_VERDEF`
  is, PR 21's tenth review; each `DT_VERNEED` entry's `vn_file` one of
  the `DT_NEEDED` entries by name, PR 21's eleventh review and PR #43's
  first, and without a dynamic string token, `$ORIGIN`, `$LIB` or
  `$PLATFORM`, braced or not, which the loader expands in `DT_NEEDED`
  but compares unexpanded in `vn_file`, PR #43's second and fourth
  reviews; another `$` is literal);
  the program-header table mapped from the file by the first `PT_LOAD`,
  and by no other (Linux passes the last `PT_LOAD` whose file range
  contains `e_phoff` as `AT_PHDR`; PR 21's tenth review),
  and any `PT_PHDR` that table (PR 21's seventh review); eager binding (`DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW`;
  lazy binding is refused); `DT_SYMTAB`, `DT_STRTAB`, `DT_RELA` and
  `DT_JMPREL` exactly the sections it reads (`DT_PLTREL`, `DT_JMPREL`
  and `DT_PLTRELSZ` together, and the two ranges in a layout glibc's
  range merging applies whole, `relaLayoutOk`; PR 21's ninth review;
  disjoint: `DT_JMPREL` as the tail of `DT_RELA`, which GNU ld 2.41
  never emits (its `DT_RELASZ` is `.rela.dyn` alone, with or without
  `-z combreloc`), is refused, PR 21's tenth review), and those sections and
  `.dynamic` allocated, nonempty, with file contents, in the file part of
  a `PT_LOAD` at the offset it maps them from, so the bytes the loader
  reads at their addresses are the bytes the reader decodes at their
  offsets (`loadBacked`; PR 21's fourth review); `DT_RELACOUNT` absent
  or 0 (the loader would apply that many leading `DT_RELA` entries as
  relative relocations, which are not supported); no text relocations; no
  preinitializers (`DT_PREINIT_ARRAY`, run before `e_entry`; PR 21's
  fifth review); the dynamic relocations of the kinds above, their fields
  inside writable sections that are not executable, no two overlapping
  (each byte is written at most once, so a jump slot holds its symbol's
  address whatever order the loader applies them in; PR 21's fifth
  review);
* **what the loader may not touch** (`ImageCheck.dynamicProblems`): no
  dynamic relocation's field meets our pieces (our bytes are the file's
  once loaded: a function pointer to a library function in our data,
  which needs a run-time `R_X86_64_64`, is refused); no dynamic symbol the
  executable defines lies in our pieces (a shared library binding to a
  definition of ours, say our `malloc` called by `libc.so.6` before
  `main`, is not modelled; `-rdynamic`/`-E` is refused); `PT_GNU_RELRO`,
  which the loader makes read-only after relocation, during startup (the
  kept ranges, `Linked.relro`, are in `Image.readOnly` from the first state;
  docs/design/CODE-MODELS.md, D5), from the page of its start to the page of its end, exclusive
  (glibc rounds both ends down, so a trailing partial page stays
  writable), meets none of our pieces, no code (a `.text` piece, ours or
  foreign, or an executable segment: `PROT_READ` removes execute
  permission) and no object symbol our units mention: one of positive
  modeled size whose extent meets the range, or one of modeled size 0,
  of unknown extent, starting below the range's end (PR 21's fifth
  review; since #244's foreign-RELRO PR, an object our units do not
  mention may lie there; why nothing of ours writes it, by source block
  and writability, is docs/TRUST.md, *The dynamic loader*; no executable segment,
  in `--loader-only` too, PR 21's ninth review), checked only when the
  dynamic loader applies it, to a file with a program interpreter or to
  a shared object (`ET_DYN` without one, which `ld.so` protects when it
  loads it; `relroRanges`): for a static `ET_EXEC` file, the supported
  startup is trusted to apply no
  `PT_GNU_RELRO` (PR 21's fourth review; a static glibc, whose startup
  does, is refused by the reader for its `R_X86_64_IRELATIVE`
  relocations); and `.dynamic`, whose `DT_DEBUG` value the loader
  writes, meets none of our pieces (it is foreign).

**The environment's return address.** In a dynamic link `main` is called
by `__libc_start_call_main` in `libc.so.6` (measured: its return address
is in `/lib64/libc.so.6`, outside the image, at no symbol). The open
semantics takes the environment's return addresses in the image's
foreign code *or* outside the image (`Open.EnvCode`, part of
`Open.ForeignRet`), so the real run, and every callback from a shared
library, is a behaviour of the model. The single `envRet` label of
`Link.link` and `X64.Loaded` is not used by `Open.lts`; the checker
takes `__vcc_env_ret` if the image defines it, else the startup symbol
(`_start`, `Driver.CheckImage.envRetFor`), which satisfies `X64.Boundary`
(a foreign code label, no external's or export's address).

**Restrictions**: eager binding only; a PIE is covered as its own case
(docs/design/CODE-MODELS.md; docs/TRUST.md, *Position-independent
executables*); a shared library's
function our units call needs a PLT entry in `.plt`/`.plt.sec` (a
`.plt.got` entry, which `ld` makes when foreign code also takes the
function's GOT slot, gives no address); no function pointer to a shared
library's function in our data; no definition of ours exported to the
shared libraries; the hash tables (`.gnu.hash`) are trusted to be what
`ld` writes (the loader finds the executable's copies through them); no
preinitializers; and foreign initializers (the libraries' constructors,
the executable's `DT_INIT`/`DT_INIT_ARRAY`) are trusted to write no byte
our units can see before `main`: a foreign constructor that writes one
of our globals voids the guarantee (docs/TRUST.md, *The dynamic loader*,
*Initializers and finalizers*).

## Hooks for later milestones

* GOT, PLT: `Linked.model.got`/`plt` are `none`; `Linked.exe` resolves no
  modifier (`resolve? = none`), and `Linked.wfErrors` rejects every
  `sym@MOD` in a linked program (`LinkError.modifier`, collected by
  `Directive.symMods`; PR 10's third review, tests `plt_call_rejected`
  and `tpoff_word_rejected`), so `LinkLoaded` enforces the no-modifier
  invariant rather than relying on the byte check; later `exe` uses
  `withResolver model.resolver`, and the checker accepts the GOT kinds
  and checks the GOT's contents (`GotFilled`) as data.
* TLS: `SecKind` gains `.tdata`/`.tbss`, `model.tp`/`tlsBlock` are set,
  and the image gets a TLS block per thread.
* Shared objects: `pre` from `CodeModel.indirectName`, interposition
  (`LinkModel.interpose`), RELRO (read-only after relocation) as a
  section kind; the `R_X86_64_JUMP_SLOT` fields' protection is already checked of a
  shared object (docs/design/CODE-MODELS.md, section 10). PIEs are
  done (milestone 6, docs/design/CODE-MODELS.md): the model is placed at
  the run-time addresses (`Linked.rebase β`), our address words are the
  loader's bias relocations (`R_X86_64_RELATIVE`, and the
  `R_X86_64_64` of an object the executable defines and glibc's lookup
  finds), and a passing check gives the facts `PieTransfer.AtBias`
  lists at every bias the kernel may choose
  (`PieTransfer.checkFile_nil_at`), with the statements unchanged; a
  premise the check does not establish for an `ET_EXEC` file either
  (such as `Open.LinkLoaded.volsFit`) stays an assumption (docs/TRUST.md). Lazy
  binding (the PLT's lazy stubs and the loader's resolver) is not
  covered; `-z now` is required.
* Common symbols (`.comm`) and undefined weak references.
