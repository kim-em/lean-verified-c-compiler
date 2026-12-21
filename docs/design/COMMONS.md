# Common symbols: real `.comm`, and a statement about resolution

Status: **design (ledger 183 = d, 2026-12-21).** This note fixes the
design. The statement text in section 3 is for Kim's review: Kim reviews
`VerifiedCCSpec/Correctness.lean` text. No code changes with this note.
Section 11 lists the implementation PRs.

Sources: C17 (6.2.2, 6.2.7, 6.2.8, 6.7.3, 6.7.5, 6.7.9p10, 6.9p5, 6.9.2,
J.2, J.5.11); the ELF gABI, *Symbol Table* (`SHN_COMMON`, `STT_COMMON`,
and the precedence of `STB_GLOBAL` over `STB_WEAK`); the x86-64 psABI
(`st_value` as the alignment of a common symbol, copy relocations); the
GNU ld manual (*Options*: archive search, `-t -t`, `-Map`,
`--warn-common`, `--gc-sections`); the GCC manual (*Code Gen Options*:
`-fcommon`; *Common Variable Attributes*: `common`, `nocommon`). Small
GCC 11.5 and GNU ld 2.41 probes back the linker facts. No formal C
semantics and no other verified compiler was consulted.

## 1. The problem

PR #1054 emitted a common definition as a weak `.bss` definition. That
encoding differs from a GNU common in ways the link can observe:

* An ordinary weak definition placed first beats our weak `x`, nonzero
  initialiser included. A real global common beats a weak definition in
  either order: a global symbol, common or not, takes precedence over a
  weak one (gABI).
* Two weak definitions reserve storage twice, and the first label wins.
  Commons get one allocation, at the maximum requested size and the
  maximum requested alignment, which may come from different inputs.
* In #1054's checked link, a foreign definition that wins a lean-cc
  common's name gives the verdict `LinkError.commonForeign`, GCC
  `-fcommon`'s `.comm` among them. The host linker still produces the
  executable, but the check refuses it.

`TotalStatement` also never says which storage a data symbol resolves
to. It names the exported functions, and gives each name the units
define an object entry of the right kind, strong. Option (a) weakened
that to "strong or common", which the proof discharges from
`d.weak = d.common` without consulting the source.

This design does three things:

* it emits real `.comm`;
* it makes common a definition form of the object and link models;
* it restates the totality conclusion as the resolution of every
  interface name, data included: which input provides it, what the
  source requires of it, at what address, and that the symbol's value
  there is what every reference uses.

The refinement statements, the image check and the loader premises
change with it.

## 2. Emission and the source rule

Under `-fcommon` (#1055; the default stays `-fno-common`, GCC's since
GCC 10), and for the `common` attribute, the source rule applies at the
end of each translation unit, after C17 6.9.2.

* **Eligible tentative definitions.** An external tentative definition
  with no initialiser in its unit (6.9.2p2 makes it a definition with a
  zero initialiser) whose frontend entry is common is emitted as
  `.comm name, size, align`.
  * "Common" means the frontend's resolved decision, `GlobalVar.common`,
    which applies GCC's flag and attribute rules, `nocommon` included,
    in declaration order. The admitted slice already excludes weak, TLS
    and named-section definitions.
  * The symbol is `STB_GLOBAL` and `STT_OBJECT`, with `st_shndx =
    SHN_COMMON` (a reserved index: no input section holds it),
    `st_size = size` and `st_value = align`. The input has no allocated
    bytes for it.
* **Everything else is ordinary.**
  * A full definition, `int x = 0;` included, is an ordinary `STB_GLOBAL`
    definition in `.rodata`, `.data` or `.bss` (`globalKind`).
  * So is a tentative definition under `-fno-common` or `nocommon`.
  * A declaration (`extern int x;`) contributes no storage.
  * An object of internal linkage stays a local definition of its unit.
* **`size` and `align`.** These are the object's size and alignment as
  the frontend's layout gives them (`GlobalVar.align`), a positive power
  of two. An incomplete array type completed by 6.9.2p2 has one element.
  C has no zero-sized object, so `size > 0`.
* **A `const` common.** The linker allocates common storage in `.bss`
  (GNU ld's `*(COMMON)`), which is writable, so a `const` common is
  emitted as `.comm` all the same, as GCC does. Its read-only-ness is the
  source's (C17 6.7.3p7: modifying it is undefined), not the image's.

The intake admits common entries; #1054's lift of `Slice.checkGlobal`'s
refusal is kept.

## 3. The statements

### The definitions

These are new definitions of `VerifiedCCSpec`. The sketch below gives
their meaning; the statement PR fixes the exact Lean.

```lean
/-- How one input contributes to a name: a strong (`STB_GLOBAL`) or weak
definition with storage or code in its sections, or a common request. -/
inductive Contribution.Form
  | strong | weak
  | common (size align : Nat)

structure Contribution where
  name : Label
  form : Contribution.Form
  func : Bool

/-- The contributions of the `i`-th source unit, from its AST
(`srcOf`). Each external function definition is `strong` with `func`.
Each external object definition is `strong`, except that a common one
(`GlobalVar.common`, status not `declaration`, no initialiser) is
`common size align`. Declarations contribute nothing. -/
def sourceContributions (units : List (Opts × Ast.Program)) (i : Nat) : List Contribution

/-- What the source asks of the storage or code of interface name `n`,
from every unit's declarations of it (`C.Linked.objDecls`,
`funDecls`):
* a function: code;
* an object: its size (the largest complete one declared), its
  alignment (the largest declared), and whether some unit may modify it
  (`writableNames`' test, over every interface object). -/
inductive Need
  | code
  | storage (size align : Nat) (writable : Bool)

def need (units : List (Opts × Ast.Program)) (n : Label) : Option Need

/-- An input definition: the component, by its index in link order, and
the name it defines. -/
structure InputDefId where
  comp : Nat
  name : Label

inductive Resolution
  /-- The definition `provider` (the unique strong one, or the first weak
  one) supplies the storage or code. -/
  | regular (provider : InputDefId)
  /-- The linker allocates one zero-filled object for the commons of the
  name: the largest size and the largest alignment requested. -/
  | commonStorage (size align : Nat)

/-- The resolution static linking gives `n` among the contributions `cs`,
each with its component index, in link order: the unique strong
definition, else the commons' storage, else the first weak definition.
`none` means either that no input defines `n`, or that two strong
definitions conflict. -/
def expectedResolution (cs : List (Nat × Contribution)) (n : Label) : Option Resolution :=
  let ds := cs.filter (·.2.name == n)
  match ds.filter (·.2.form == .strong) with
  | [(i, _)] => some (.regular ⟨i, n⟩)
  | _ :: _ :: _ => none
  | [] =>
    match ds.filterMap fun (_, c) => match c.form with | .common s a => some (s, a) | _ => none with
    | [] => ds.head?.map fun (i, _) => .regular ⟨i, n⟩
    | rs => some (.commonStorage (rs.foldl (fun m x => max m x.1) 0) (rs.foldl (fun m x => max m x.2) 0))

/-- The contributions of the link's inputs: the source units' first, in
order (`sourceContributions`), then each foreign component's
(`Link.Component.contributions`, from its definitions' forms). -/
def inputContributions (units : List (Opts × Ast.Program)) (foreign : List Link.Component) :
    List (Nat × Contribution)

/-- The interface names: every symbol of external linkage of the linked
units (`C.Linked.syms` with no unit), defined or used, data included. -/
def interfaceNames (units : List (Opts × Ast.Program)) : List Label

/-- `L` realises resolution `r` of `n`, meeting need `k`, at address `a`.
* Under `regular ⟨j, n⟩`, the definition of `n` of component `j` is the
  label of `n` in one of component `j`'s pieces of `L`, at `a`.
* Under `commonStorage size align`, the label is the linker's common
  piece for `n` (`Link.Linked.commonPieces`): a `.bss` piece of `size`
  bytes whose only label is `n`, at its start, with `a % align = 0`.

In either case the need must be met:
* for `code`, the piece is `.text` and `a` is strictly inside it;
* for `storage sz al w`, `a % al = 0`, `[a, a + sz)` lies in the piece,
  and the piece is `.data` or `.bss` when `w` holds, and otherwise
  `.rodata`, `.data` or `.bss`. -/
def RealizesStorageOrCode (L : Link.Linked) (n : Label) (k : Need) (r : Resolution) (a : Nat) : Prop

/-- The symbol `n` of `L` has the value `a`: exactly one directive of
`L`'s pieces labels `n` (the realiser's), and `L.addr n` is `a`. A
reference to `n` (an operand or data word `n + k`, PC-relative or
absolute) is computed from that value by the model's layout
(`Linked.exe`), as today; whether the reference's encoding fits is
`Linked.wfErrors`' and the image check's, as today. -/
def SymbolValue (L : Link.Linked) (n : Label) (a : Nat) : Prop :=
  ((L.pieces.flatMap Link.Piece.labels).count n = 1) ∧ L.addr n = some (Int64.ofNat a)
```

### `TotalStatement`

It keeps the first conjunct (each accepted unit compiles), the compile
clause and the export clause. The rest of the conjunct is new.

```lean
def TotalStatement (compile : Compiler) (Accepted : Ast.Program → Prop) : Prop :=
  (∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compile o p = .ok obj) ∧
  ∀ units : List (Opts × Ast.Program), (∀ u ∈ units, u.1.TagOk ∧ Accepted u.2) →
    (units.map (·.1.unitTag)).Nodup → (srcOf Target.x86_64_linux units).WF →
    ∃ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs ∧
      -- Each object contributes exactly what its source unit does (as a
      -- multiset: the order within a unit is not resolution's).
      (∀ (i : Nat) (o : Backend.X64.Object), objs[i]? = some o →
        o.contributions.Perm (sourceContributions units i)) ∧
      ∀ (prof : Link.Profile) (bases : List (List Nat)) (commons : List (Label × Nat))
        (foreign : List Link.Component) (envRet : Label),
        Placed objs bases commons foreign → ForeignFor units foreign commons envRet prof →
        ∃ L, Link.link (placedComps objs bases ++ foreign) commons envRet prof = .ok L ∧
          (∀ n, n ∈ L.exported ↔ n ∈ definedFuns units) ∧
          ∀ n ∈ interfaceNames units, ∃ k r a,
            need units n = some k ∧
            expectedResolution (inputContributions units foreign) n = some r ∧
            L.resolution n = some r ∧
            RealizesStorageOrCode L n k r a ∧ SymbolValue L n a
```

Notes on the statement:

* **The contribution clause.** It replaces "every defined name has a
  strong definition of its kind" and "the objects define no other name".
  Contributions are exact:
  * a common unit definition is a common request of the source's size
    and alignment;
  * a full definition is strong;
  * nothing else is defined.

  `Object.contributions` reads the definitions' forms (`o.defs`,
  section 4), as `Component.contributions` does. Within a unit the
  comparison is up to permutation; across units, link order is the
  component index.
* **The resolution clause.** It holds for every interface name, so a data
  symbol now has a promised provider, a met need and a value, which
  nothing promised before.
  * The need is the source's, not the provider's own claim. An
    undersized object of ours (`st_size = 1` for `int counter = 7;`)
    fails `RealizesStorageOrCode`, and so does an undersized foreign
    provider or common.
  * `expectedResolution` is over the units' contributions and the
    *selected* foreign inputs (section 7). The theorem quantifies over the
    foreign components the link takes, whatever selected them.
  * `expectedResolution` is `none` exactly when no input defines the name
    or two strong definitions conflict. The conclusion's `some r` is
    therefore a claim that the inputs are fit, which `ForeignFor`
    provides (section 6). Layout and the other link checks are
    `Link.link`'s own, under `Placed` and `ForeignFor`, as today.
* **`SymbolValue`** is about `L`, where the model's relocations live. The
  bindings of references from opaque foreign code and from a dynamic
  loader are premises (section 9).
* **`Placed` and `LinkedFrom`** take the common bases `commons`: one base
  per name with a common resolution, a multiple of its largest alignment,
  apart from every piece, below `2 ^ 47`. `Link.link` takes them too.

### The refinement statements

`RefinesAt`, `NoStuckStatement` and `SafeAt` keep their shape. The units
they read become the units *resolved against the link*, and every
interface-dependent premise reads that resolution:

```lean
/-- The units as the link resolves them: `C.Linked.Resolves (envOf units
foreign)`, with `LinkEnv.overrides n` set exactly when `n`'s expected
resolution is a foreign regular provider and some unit has a common
definition of `n`. -/
def srcAt (T : Target) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : C.Linked

-- RefinesAt, for example:
  LinkedFrom compile units bases commons foreign envRet L prof → (srcOf T units).WF →
  Open.LinkLoaded L st (Open.ifaceOf (srcAt T units foreign) tags) s₀ prof → …
  ∃ c₀, ImageStart (srcAt T units foreign) L s₀ c₀ ∧
    RefinesBy (abiRel …) (Open.lts (Open.image L st F)) (Open.init s₀) (C.openLTS (srcAt T units foreign) E) c₀
```

* **One interface.** The interface `F` is built from `srcAt`, not from
  the raw units, in `Open.LinkLoaded` (`objsFit`, `declsFit`,
  `volsFit`), in `ImageMem`'s pins, in `abiRel`'s ranges and in the
  checker's calls alike. A common that a foreign strong definition
  provides is then an object of the environment in `F.objs`, with the
  source's size and alignment. `declsFit` checks its foreign piece, and
  its disjointness from every other environment object
  (TRUST.md, *Distinct foreign definitions*). So a foreign `x` aliased to
  `y` is refused as today.
* **The overridden common stays an entity.** `resolveGlobal` (LinkAttrs)
  rewrites a common definition whose name the environment overrides into
  a declaration. The rewrite:
  * keeps its type and alignment;
  * clears `common`;
  * keeps the symbol in the resolved `syms`, even when no unit names it,
    as `ResolveOK.extKept` asks, so a block of the environment's exists
    for it. A foreign `int *p = &x;` dereferenced by our code then reads
    the environment's `x` (C17 6.6p9, 6.5.3.2p4).

  Its initial bytes are the loaded ones (`C.EnvBytes`).
* **A common that resolves to common storage** is the units' one object,
  zero-filled, with the source's size and alignment (`InitBlock.objUnit`).
  The allocation may be larger, when a foreign common requests more. The
  bytes past the source's extent belong to no C object: the source
  semantics never reaches them, and foreign code touching them is the
  environment's business, like any foreign storage.
* **`envStrong`** (`ResolveOK`) is narrowed for commons: it refuses an
  override of the units' *strong* definitions only. Commons still take
  precedence over weak definitions in `strongDef`'s other consumers
  (`defsExt`).
* `ImageMem` and `ImageStart` read `imageLabel`'s address from `L.addr`,
  which `SymbolValue` makes the resolved one.

The statement PR gives the exact text of these three statements with the
totality text.

## 4. The object and link models

### Definitions get a form

`Link.SymDef` gets `form : SymDef.Form`, either `regular` or `common
(align : Nat)`. A common definition is valid only when it is an object,
not weak, has a positive size, and has a positive power-of-two
alignment. `LinkError.badCommon name` refuses any other, foreign or ours.
GNU `as` and `ld` accept `.comm x,0,8`, which the model refuses (a
completeness limit; no C object has size zero). `SymDef.common` (#1054)
is dropped.

`Component.contributions` maps each definition to a `Contribution`:

| Definition | Contribution |
|---|---|
| `regular`, `weak = false` | `strong` |
| `regular`, `weak = true` | `weak` |
| `common a` | `common size a` |

### `Object.Models`: an exact correspondence

`Object.Models.noCommon` is replaced by an exact correspondence for the
form. `SymDef.Models` gets a case for it:

* A `common a` definition is the program's global symbol of that name
  with `definition = some (.common size a)` (`Symbol.isCommon`), of type
  object, with `d.size = size`. No model section has a label of it.
* A `regular` definition is as today (`atLabel`).
* `globals` and `syms` cover both forms. So the model's definitions are
  exactly the program's non-local defined symbols, global commons
  included.
* A *local* `.comm` (`.local` then `.comm`) stays refused: the assembler
  allocates it in the object's own `.bss`, outside the model's items.

Tests (`ObjModelsTests`): one positive case, `.comm x,8,16`. Negative
cases:
* a wrong size;
* a wrong alignment;
* a common with no model definition;
* a model common beside a label of the same name;
* the existing local-common refusal.

### `Link.link` with commons

* **`defNotLabel`** exempts `common` definitions, ours and foreign: they
  name no label of their component.
* **Resolution** is `Linked.resolution : Label → Option Resolution`, the
  `expectedResolution` of the components' contributions, for every name
  some component defines or refers to.
  * A regular definition that loses is preempted, and `erase` blanks its
    label as today.
  * A common request names no label, so nothing is erased for it.
* **`multiplyDefined`** is unchanged: two strong regular definitions.
  Unequal common requests merge.
* **Common bases.** `Link.link` takes `commons : List (Label × Nat)`.
  * For each name with a `commonStorage s a` resolution, there must be
    exactly one base `b`, with `b % a = 0`.
  * A missing base, a duplicate, a misaligned one, or a base for a name
    without a common resolution, is `LinkError.commonBase name`.
  * The linker adds the piece `{ foreign := false, kind := .bss, base :=
    b, dirs := [⟨.label n, 0⟩, blank s] }`, listed as
    `Linked.commonPieces`. The layout checks (`Apart`, `tooHigh`) cover
    it like any other piece.
* **`Linked.symbols`** gets, for each common allocation, the output
  symbol `{ name := n, weak := false, func := false, size := s }`.
  `LinkCheck`'s symbol comparison, the object-fit checks and
  `Open.footprint` read it like any other symbol. The other winners'
  entries are as today.
* **`InitMem`.** A common piece is nonforeign `.bss`, so `InitMem.zero`
  makes its bytes zero with no change.

`LinkError.commonForeign` (#1054) and `ForeignFor.weakOfDefined` are
removed (section 6).

## 5. The PIE transfer

`PieTransfer` relates a link at one base to the link at a bias. The
transfer shifts the common bases with the component pieces: the bias
adds to each entry of `commons`. Every winning common alignment must
divide every admitted bias. The bias is a multiple of the page size, so
the transfer requires each common's largest alignment to be at most the
page size. `biasAlignProblems` gets the common alignments, foreign
requests included, and refuses a larger one. The resolution and
`SymbolValue` relations carry through the biased link.

## 6. The refusals, each at its layer

| What fails | Layer | Mechanism |
|---|---|---|
| Two strong definitions of a name (ours, foreign, or one of each) | static resolution | `LinkError.multiplyDefined`, as today |
| A reference of ours with no definition of the name in any input | static resolution | `LinkError.undefinedRef` (nonforeign components' references, as today) |
| An invalid common definition | static resolution | `LinkError.badCommon` (new) |
| A missing, duplicate or misaligned common base | static resolution | `LinkError.commonBase` (new) |
| Incompatible C types of one name's declarations in our units | the source | `C.Linked.WF.sameObjType` (6.2.7p2), as today |
| Our units' declarations of one name of different sizes, or commons of different alignments (C17 6.7.5p8 asks the specifiers to be equivalent) | the source (model restrictions, stronger than C) | `WF.sameSize`, `WF.commons` and `alignDef`, as today |
| Two common definitions of one name in our units with a volatile part | the driver's link check | `CLinkCheck.commonsOKB`, a completeness limit (#979), as today |
| A foreign provider of the wrong kind, too small, misaligned, or read-only where the units may write | the refinement contract | `ForeignFor.providerFits` (new) |
| A foreign strong definition of a name the units define strongly | the refinement contract | `ForeignFor.oneStrong`, widened to count the units' strong contributions |

* **`providerFits`.** For each interface name `n` whose expected
  resolution is `regular ⟨j, n⟩` with `j` foreign, the winning
  component's definition must:
  * be a function exactly when `need units n` is `code`;
  * have a surviving label of `n` in one of its pieces, which meets the
    need as `RealizesStorageOrCode` reads it (kind, interior address for
    code, extent, alignment, writability).

  For each name whose resolution is `commonStorage s a`, the largest
  request meets the need: `need units n = some (storage sz al _)` with
  `sz ≤ s` and `al ≤ a`, and not `code`. This covers a foreign-only
  common of a name the units only declare (`extern int a[8];` against a
  foreign `.comm a,4,4` is refused, and so is a foreign `.comm f` for a
  function `f`).
* **The label premises** are restated on the labels that survive the
  *combined* resolution (`expectedResolution` over `inputContributions`),
  not on the foreign components alone. This covers `keptLabels`,
  `defLabels` (common definitions exempt), `definedLabels`,
  `labelsNodup`, `labelsApart` and `envRetLabel`.
  * A foreign strong `x` that wins over our common keeps its label.
  * The common pieces' labels are distinct from every surviving foreign
    label and from `envRet`.
* **The C side.** `C.Linked.WF.oneDef` refuses a strong definition plus
  a common one of a name in our units today (#950; a completeness limit
  under decision 72, #1038). Under the row of section 10, the strong
  definition is the object and the commons are its declarations. The
  emission PR lifts that refusal from `oneDef` (`objDefs` keeps the
  strong definition and drops the commons) and closes #1038.

A lean-cc common linked with GCC's `.comm` of the same name now merges.

## 7. Archive extraction is an input

GNU ld's archive search adds a member when it defines a symbol that is
undefined at that point. The GNU ld 2.41 probes show:

* A pending common pulls a member giving a strong data definition of
  the name, an `STT_NOTYPE` data label included.
* It does not pull a member giving only a weak definition, another
  common, or an `STT_FUNC` definition.
* An undefined weak reference alone pulls nothing.
* `--whole-archive` includes members regardless, and a group search can
  revisit archives.
* A member pulled for any name contributes all its symbols.

The statements do not model this search. They quantify over the selected
inputs, `foreign`: whatever the search chose, in link order. The theorem
holds for every selection that satisfies `ForeignFor`, with no claim
about which one GNU ld makes. The image check (next section) observes
the selection.

## 8. The image check

Today `ImageCheck` reconstructs one opaque foreign component from the
reader's retained sections and its symbol view, synthetic PLT entries
included. Our pieces are cut out of it. That reconstruction cannot tell
which inputs requested a final `.bss` symbol, nor which input provided a
regular definition.

**Where provenance is needed.** Only for the names to which our units
contribute a common. Every other name is checked as today, PLT bindings
included. A name our units only declare is an environment object, the
same in the source whichever foreign form provided it.

**The evidence.** The driver's checked link passes `-Wl,-Map=FILE` and
`-Wl,-t,-t`, and keeps both. Its record of the link's inputs is already
used for the unit replay.

* **Inputs.** The map's and the trace's lists give the selected inputs
  in link order: objects, and extracted archive members (`-t -t` names
  members; one `-t` names only the archive).
* **Placement.** The map gives each input section's output address and
  the discarded sections (`--gc-sections`, COMDAT groups).
* **Symbols.** Each selected input's ELF symbol table is read through a
  new input-object view, `Elf.RelSymbols`:
  * `ET_REL` headers are accepted;
  * `st_value` is a section offset for a regular symbol and the
    alignment for `SHN_COMMON`;
  * both `STT_OBJECT` and `STT_COMMON` forms of a common are read.

  The final-image reader keeps refusing an unallocated common.

**From the evidence to `inputContributions`.**

* Contributions in discarded sections are dropped. A common is dropped
  when the map shows no allocation for it.
* A name of ours whose provider is lost to a discard is refused.

**The checks.**

* **Common storage.** For each name with a common resolution, the image
  symbol of the name gives the base. The check asks:
  * that `st_size` equals the largest request;
  * that the base is a multiple of the largest alignment;
  * that the map places it in `COMMON` within a `.bss` output section;
  * that no other piece overlaps it.

  The extent is cut from the foreign reconstruction. This gives the
  model's `commons`.
* **A foreign regular provider.** The provider is the selected input
  whose non-common definition of the name is at the image symbol's
  address: its input section's mapped address plus the symbol's section
  offset. If no input matches, or two do, the check refuses. `st_size`
  and the section kind are checked against `providerFits`.
* **References.** The two existing checks cover a reference to common
  storage:
  * `relocProblemsWith` screens the retained relocations against our
    pieces by kind;
  * `LinkCheck` compares our instruction and data bytes, the references'
    encodings among them, with the model's, whose label for the name sits
    at the common base.
* **Checkability.** A recorded unit whose only contribution is a common
  has no piece bytes. `CUnit.hasCheckedBytes` counts common
  contributions, so such a link is checked, not skipped.

**Where the evidence cannot be had, the check refuses** any link in which
our units contribute a common:

* a standalone `lean-cc --check-image` without `--link-map=FILE`;
* a partial link (`ld -r`) input carrying one of our commons, since its
  merged symbol table does not separate the constituents;
* a GCC LTO link whose `.ltrans.o` inputs are gone.

**What ties the evidence to the image.** The checked link records the map
and trace it produced. For a standalone check, the map's correspondence
to the image is a stated premise of the verdict (TRUST.md), the same as
the replay's premise that the sources are the ones compiled. The map's
relative paths are read in the recorded working directory.

**Tests** (implementation PRs):

* two contributors with independent maxima: sizes 16 and 4, alignments
  8 and 64, laid out so that alignment 8 would be wrong; the final size
  and address are asserted in both orders;
* a lean-cc common merged with GCC `-fcommon`'s `.comm`, in either order;
* a GCC strong definition supplying a lean-cc common's storage, with a
  nonzero initialiser that our code reads;
* our `int x = 7;` beside our common in another unit, in both orders,
  read and written through both units;
* a weak foreign definition beaten by a lean-cc common, in either order;
* each `providerFits` failure on its own: undersized, misaligned, wrong
  kind, read-only;
* archive selection:
  * an unselected member with a larger common;
  * a member selected for another name that brings a common;
  * a strong member pulled for a pending common;
* a recorded unit with only a common, with a GCC `main`: once live, and
  once discarded by `--gc-sections`;
* source eligibility: `.comm`'s binding, index, size and alignment, and
  the absence of section bytes for a genuine common. Controls: an
  initialised definition, an internal `static`, an incomplete array,
  `nocommon`, and the last of `-fcommon` and `-fno-common` winning;
* wrong provenance with provenance present: two providers whose ELF
  metadata agrees, with a mismatched map. The check must refuse;
* refusals: a strong-plus-strong link; a standalone check without a map;
  a COPY relocation onto a common; a common in a shared object (section
  9); and the PIE-bias alignment, passing and failing.

## 9. Premises made explicit (TRUST.md)

* **Opaque foreign code's static references.** A foreign component's
  own references to a name resolve where the model's resolution says.
  This is the gABI's rule, and the image check reads only our pieces'
  references. It is the existing trust in foreign pieces, now stated for
  data names too.
* **Dynamic linking is refused for commons.** Static resolution and
  runtime binding have different evidence, so the first implementation
  refuses every case in which a common's binding would be dynamic. The
  refusals are at the image-check and driver layer, not in `Link.link`,
  whose static resolution of a `lib` link is the same as an
  executable's.
  * In an executable, a common piece of ours must not be a dynamic
    definition: the existing refusal of dynamic definitions in our pieces
    extends to common pieces. This also rules out a shared object's
    constructor writing `x` before the observed start.
  * No `R_X86_64_COPY` relocation may target a common piece. That rules
    out an executable common resolved, through a copy, against a shared
    object's definition.
  * A common resolution in a `lib` link is refused, standalone check
    included. A default-visible data symbol of a shared object can be
    interposed by the executable, and stating that premise is a later
    PR's.
* **The assembler's `.comm`.** GNU `as` encodes `.comm n, s, a` as the
  `SHN_COMMON` symbol of section 2. This is the asm library's printer
  plus the assembler, trusted as every other directive is (TRUST.md,
  *Known weakness of the statements*).
* **The linker's `*(COMMON)` allocation** is checked (section 8), not
  trusted.
* **The standalone check's map** corresponds to the image (section 8).

## 10. The C-SEMANTICS row

docs/C-SEMANTICS.md, *Common symbols* and the c17-164 row, are updated
in the emission PR. The row is *More defined than C17 (6.9p5, J.2;
J.5.11 describes the extension)*. It forbids treating as undefined a
program in which one external object has, in two or more units,
external definitions that are common under `-fcommon` or `common`:

* compatible tentative definitions, with no initialiser in their units;
* possibly with one regular definition of it as well: an explicit
  initialiser, or a tentative definition under `-fno-common` or
  `nocommon` (zero-initialised, C17 6.9.2p2 and 6.7.9p10), in one of our
  units or in foreign code.

These are one object:
* the regular definition's, with its initialisation, if there is one;
* otherwise the units' zero-filled object, of the source's size and
  alignment.

ISO C makes the program undefined because there is more than one
external definition (6.9p5, J.2). A lone tentative definition per name
is within C17 and needs no row.

The storage the linker allocates, at the largest size and alignment
requested (GNU ld's rule, not J.5.11's), may be larger than the C object.
Incompatible declarations stay refused (6.2.7p2), and so do the model
restrictions of section 6.

The emission PR also updates the prose that would contradict the new
behaviour:
* the intake;
* the `envStrong` refusal table (C-SEMANTICS.md, *Linkage attributes*);
* TRUST.md's `Object.Models` line and loader baseline;
* TARGET-SEMANTICS.md's object-model description;
* DRIVER.md's "only `-fno-common`" text (with PR 5).

## 11. Implementation PRs, and #1054 and #1055

1. **Link and object model** (TRUSTED; no statement text). This PR
   covers:
   * `SymDef.form` and `LinkError.badCommon`;
   * `Component.contributions`;
   * `Linked.resolution`, `commonPieces`, the common output symbols and
     `LinkError.commonBase`;
   * the exact `Object.Models` correspondence;
   * `Link.link`'s `commons` argument, defaulting to `[]`, so the
     statement texts are unchanged;
   * the PIE transfer of common bases.

   The compiler still emits no common, so every existing proof carries
   over with commons empty. The statement-dependency goldens change
   here, because the statements depend on `Link.link` and `SymDef`.
   Tests: `LinkTests` for each resolution case and each new error, and
   `ObjModelsTests` (section 4).
2. **Image check** (TRUSTED tooling). This PR covers:
   * `Elf.RelSymbols`;
   * the map and trace evidence;
   * the provenance, common-storage and provider checks;
   * the refusals of section 9 and the standalone `--link-map`.

   The reader and the evidence parsing can be developed beside PR 1. The
   checker integration and its end-to-end fixtures (GCC `-fcommon`
   objects, hand-written `.comm` units in `ImageUnits`) need PR 1 and
   merge after it.
3. **Statement** (Kim reviews the text). This PR covers:
   * the new `TotalStatement` (section 3);
   * `ForeignFor` with `providerFits`, the widened `oneStrong` and the
     combined-resolution label premises, and without `weakOfDefined`;
   * `Placed` and `LinkedFrom` with `commons`;
   * the refinement statements over `srcAt`, with one interface;
   * the `resolveGlobal` rewrite and the `envStrong` narrowing (section 3,
     with their tests);
   * the totality proof of the resolution clause for links in which the
     units contribute no commons yet;
   * the goldens.

   It needs PR 1.
4. **Emission and the J.5.11 source rule.** This PR covers:
   * `.comm` for common entries;
   * `objDefs` dropping commons beside a strong definition (closes
     #1038);
   * the C-SEMANTICS row and the prose of section 10;
   * the proofs with commons;
   * the end-to-end tests of section 8.

   It needs PRs 1, 2 and 3. Carried from #1054:
   * the intake lift (`Slice.checkGlobal`);
   * `Lc.Global.common`;
   * the const-common `globalKind` rule;
   * the C-side tests.

   Not carried:
   * the weak-`.bss` emission;
   * `SymDef.common`;
   * `commonForeign`;
   * the option (a) commit 7b7a23d51.
5. **Driver** (#1055, restacked onto PR 4). Its flags are unchanged
   (`-fcommon` and `-fno-common` as frontend options in `cppArgs`,
   refused when forwarded), and so is its tracker change (the `common`
   unblocker retired). Its link-image test, which expects `w O .bss` and
   checks without a map, is rewritten for `.comm` and the checked link's
   evidence.

**#1054** is closed as superseded once PR 4 opens; its branch is kept
until then. **#1055** stays a draft until PR 4 exists.
