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
* Two retained weak definitions reserve storage twice, and the model (as
  GNU ld) takes the first in link order.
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
  * The symbol is `STB_GLOBAL` and, in GNU `as`'s default encoding,
    `STT_OBJECT` (`--elf-stt-common=yes` gives `STT_COMMON`), with `st_shndx =
    SHN_COMMON` (a reserved index: no input section holds it),
    `st_size = size` and `st_value = align`. The input has no allocated
    bytes for it.
* **Everything else is ordinary.**
  * A full definition, `int x = 0;` included, is an ordinary `STB_GLOBAL`
    definition in `.rodata`, `.data` or `.bss` (`globalKind`).
  * So is a tentative definition whose resolved `GlobalVar.common` is
    false (under `-fno-common` without the `common` attribute, or with
    `nocommon`; GCC emits `.comm` for `int x __attribute__((common));`
    even under `-fno-common`).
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
  (`writableNames`' test, over every interface object).
`none` for an object no unit declares with a complete type: the slice
refuses a used global of incomplete type, so no interface name of an
accepted unit has one. -/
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
* for `code`, the piece is `.text` and `p.base ≤ a < p.hi`;
* for `storage sz al w`, `a % al = 0`; the provider's own object, of
  `Linked.symbols`' size `m` for `n` (the definition's `st_size`, or the
  allocation's size), has `sz ≤ m` and `[a, a + m)` inside the piece; and
  the piece is `.data` or `.bss` when `w` holds, else `.rodata`, `.data`
  or `.bss`.

The piece is found through `Linked.owner`, which keeps each placed
piece's component index (section 4). -/
def RealizesStorageOrCode (L : Link.Linked) (n : Label) (k : Need) (r : Resolution) (a : Nat) : Prop

/-- The objects of distinct interface names do not overlap: their
`[a, a + m)` extents (`m` as above) are disjoint. So no object borrows
another's storage. -/
def ObjectsApart (L : Link.Linked) (names : List Label) : Prop

/-- The symbol `n` of `L` has the value `a`: exactly one directive of
`L`'s pieces labels `n` (the realiser's), and `L.addr n` is `a`. A
reference to `n` (an operand or data word `n + k`, PC-relative or
absolute) is computed from that value by the model's layout
(`Linked.exe`), as today. Whether a reference's encoding fits (a far
PC-relative displacement) is the encoder's and the image check's, as
today, not `Linked.wfErrors`'. -/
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
          ObjectsApart L (interfaceNames units) ∧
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
    provider or common. A label placed on another object's storage fails
    `ObjectsApart`. With the need, this closes #255 for interface
    objects.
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
  `Placed` also asks each object section's base to be a multiple of its
  alignment, as `LinkedFrom` already does; without it a `.data` piece at
  an odd base could not meet an `int`'s need.

### The refinement statements

`RefinesAt`, `NoStuckStatement` and `SafeAt` keep their shape. The units
they read become the units *resolved against the link*, and every
interface-dependent premise reads that resolution:

```lean
/-- The names whose commons a foreign regular definition provides: some
unit has a common definition of `n`, and `n`'s expected resolution is a
foreign regular provider. -/
def overriddenCommons (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : List Label

/-- The units as the link resolves them: `srcOf`, with each common
definition of an overridden name rewritten to a retained declaration
(`C.Linked.overrideCommons`, a direct rewrite, not the attribute
semantics' `Resolves`). -/
def srcAt (T : Target) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : C.Linked :=
  (srcOf T units).overrideCommons (overriddenCommons units foreign)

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
  its disjointness from the other sized environment objects (`F.objs`;
  TRUST.md, *Distinct foreign definitions*), so two such objects at one
  address are refused as today.
* **The overridden common stays an entity.** `overrideCommons` rewrites
  each common definition of an overridden name into a declaration. The
  rewrite:
  * keeps its type and alignment;
  * clears `common`;
  * marks it retained, so `C.Linked.syms` keeps the symbol even when no
    unit names it, and a block of the environment's exists for it. A
    foreign `int *p = &x;` dereferenced by our code then reads the
    environment's `x` (C17 6.6p9, 6.5.3.2p4).

  Its initial bytes are the loaded ones (`C.EnvBytes`). The rewrite is a
  plain function of `C.Linked`, not `C.Linked.Resolves`: it does not
  bring the attribute semantics' checks (`ResolveOK.ldRefs` and the
  rest) to units that only have commons. The statement PR proves that it
  preserves `WF`.
* **A common that resolves to common storage** is the units' one object
  when some unit has a common definition of it: zero-filled, with the
  source's size and alignment (`InitBlock.objUnit`). The allocation may
  be larger, when a foreign common requests more. The link then splits
  it (section 4): the source's extent is our piece, and the tail is a
  foreign opaque piece. So the tail is the environment's storage, in
  `Open.image`'s visibility and in the footprint, as any foreign storage
  is.
* **A foreign-only common** (our units only declare the name) is an
  environment object, and its whole allocation is a foreign piece. So
  `declsFit` finds it in a foreign piece, as for any environment object.
* **The attribute semantics** (`LinkAttrs`, `ResolveOK.envStrong`) is
  unchanged: it is not the refinement statements' source.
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
* a regular model definition backed by a `.comm` symbol, and a common
  model definition backed by an `.atLabel` symbol, with name, size and
  alignment matching;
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
* **Every common definition is validated**, the preempted and merged
  ones included, so `badCommon` does not depend on which definition wins.
* **Common bases.** The common-aware link, `Link.linkWith commons` (see
  *Compatibility* below), takes `commons : List (Label × Nat)`.
  * For each name with a `commonStorage s a` resolution, there must be
    exactly one base `b`, with `b % a = 0`.
  * A missing base, a duplicate, a misaligned one, or a base for a name
    without a common resolution, is `LinkError.commonBase name`.
  * Let `o` be the largest size requested by a common of a nonforeign
    component (0 if none). The linker adds the allocation as up to two
    pieces, listed as `Linked.commonPieces`:
    * if `o > 0`, the nonforeign piece `{ foreign := false, kind :=
      .bss, base := b, dirs := [⟨.label n, 0⟩, blank o] }`, our C
      object's storage;
    * if `o < s`, the foreign opaque piece of the tail, `s - o` bytes at
      `b + o`. When `o = 0` it is the whole allocation and holds the
      label `n`.

    So the bytes past the source's extent, and a foreign-only common's
    storage, are the environment's. The layout checks (`Apart`,
    `tooHigh`) cover these pieces like any other.
* **`Linked.owner`** keeps, for each placed piece, the index of the
  component it came from (`none` for the linker's common pieces), in the
  model's link order: our units first, then the foreign components. The
  realiser reads a regular provider's piece through it. Units-first
  order gives the real link's weak resolution, because our units have no
  weak definition (the intake refuses `weak`), and the foreign
  components keep their relative order.
* **`Linked.symbols`** gets, for each common allocation, the output
  symbol `{ name := n, weak := false, func := false, size := s }`.
  `LinkCheck`'s symbol comparison, the object-fit checks and
  `Open.footprint` read it like any other symbol. The other winners'
  entries are as today.
* **`InitMem`.** Our common piece is nonforeign `.bss`, so
  `InitMem.zero` makes its bytes zero with no change. The tail's bytes
  are foreign and opaque.

**Compatibility (PR 1).** The statements keep `Link.link` until PR 3.
`Link.link cs envRet prof` is defined as `linkWith []` over the
components with every definition's form read as `regular`, so it means
exactly what it means today, on every input. In particular, a foreign
component with a `common` definition and a matching label links as it
does today, and the old totality theorem's domain is unchanged. PR 3
moves the statements to `linkWith`.

`LinkError.commonForeign` (#1054) and `ForeignFor.weakOfDefined` are
removed (section 6).

## 5. The PIE transfer

`PieTransfer` relates a link at one base to the link at a bias. The
transfer shifts the common bases with the component pieces: the bias
adds to each entry of `commons`. Every winning common alignment must
divide every admitted bias. The image's `biasAlign` (`Elf.lean`; for a PIE, its `loadAlign`) is the
modulus every admitted bias is a multiple of, so the condition is
`biasAlign % a = 0` for each winning common alignment `a`, foreign
requests included. `biasAlignProblems` gets the common alignments and
refuses one that fails it. The resolution and
`SymbolValue` relations carry through the biased link.

## 6. The refusals, each at its layer

| What fails | Layer | Mechanism |
|---|---|---|
| Two strong definitions of a name (ours, foreign, or one of each) | static resolution | `LinkError.multiplyDefined`, as today |
| A reference of ours with no definition of the name in any input | static resolution | `LinkError.undefinedRef` (nonforeign components' references, as today) |
| An invalid common definition | static resolution | `LinkError.badCommon` (new) |
| A missing, duplicate or misaligned common base | static resolution | `LinkError.commonBase` (new) |
| Incompatible C types of one name's declarations in our units | the source | `C.Linked.WF.sameObjType` (6.2.7p2), as today |
| Our units' declarations of one name with different complete layouts, compatible types included | the source (a model restriction, a completeness limit under decision 72) | `WF.sameSize`, as today |
| Our units' commons of one name with different effective alignments, or a declaration whose effective alignment does not divide the definition's | the source (model restrictions on effective alignment, checked by divisibility; C17 6.7.5p8 governs the alignment specifiers, and lets a declaration omit one the definition has) | `WF.commons` and `alignDef`, as today |
| Two common definitions of one name in our units with a volatile part | the driver's link check | `CLinkCheck.commonsOKB`, a completeness limit (#979), as today |
| An invalid foreign common definition, shadowed or not | the totality premise | `ForeignFor` form validity (new) |
| A foreign provider of the wrong kind, too small, misaligned, or read-only where the units may write | the totality premise; for refinement, the image check (section 8) and the loader's `declsFit` | `ForeignFor.providerFits` (new) |
| A foreign strong definition of a name the units define strongly | the totality premise; for refinement, the image check's resolution | `ForeignFor.oneStrong`, widened to count the units' strong contributions |

* **Form validity.** `ForeignFor` requires every common definition in
  every selected foreign component to be valid (positive size, power-of-
  two alignment, no label of the name in the same component), the
  preempted and merged ones included. Our compiled components' commons
  are valid by construction (section 4), so `badCommon` is outside the
  theorem's domain only through a foreign premise.
* **`providerFits`** constrains interface names only; other names get
  form validity and nothing more. For each interface name `n` whose
  expected resolution is `regular ⟨j, n⟩` with `j` foreign, the winning
  component's definition must:
  * be a function exactly when `need units n` is `code`;
  * have a surviving label of `n` in one of its pieces, which meets the
    need as `RealizesStorageOrCode` reads it (kind, interior address for
    code, extent, alignment, writability). The extent is the input
    definition's own `SymDef.size` and the room its piece has past the
    label, not the output symbol's `st_size`: the final symbol takes
    its size from the winning input definition, so the two agree, but
    the premise is stated on the input so a client can discharge it
    before linking.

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

* A pending common pulls a member giving a strong definition of the
  name that is not `STT_FUNC`: `STT_OBJECT`, and `STT_NOTYPE` too, even
  in `.text`. The distinction is the symbol type, not the section, so
  the provider check (section 6) keeps the section-kind validation.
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

## 8. The image check: the interface it must meet

The image check's evidence and mechanism (which linker outputs it reads,
and how it reconstructs the inputs) are PR 2's design, written and
reviewed with that PR against real GNU ld output (section 11). This
section fixes only what the statements need from it.

**What an accepted verdict establishes.** The refinement statements
take `LinkedFrom compile units bases commons foreign envRet L prof`: the
image is the model link of our compiled units at `bases` and the
selected foreign inputs `foreign`, in link order, with the common bases
`commons`. Today the check establishes this with `foreign` one opaque
component reconstructed from the image. When some selected input
contributes a common to a name, that is not enough, because the
resolution clause and `srcAt` read *which* inputs contributed what.
So for an accepted image the check must establish:

```lean
/-- The image check's evidence about common symbols, for an accepted
image. -/
structure CommonEvidence (units : List (Opts × Ast.Program)) (img : Elf.File)
    (foreign : List Link.Component) (commons : List (Label × Nat)) (L : Link.Linked) : Prop where
  /-- The image is the model link, as today's verdict states it. -/
  linked : LinkedFrom compile units bases commons foreign envRet L prof
  /-- For each such name, `foreign`'s contributions are exactly the
  selected inputs' (read from their ELF symbol tables), common requests
  included, preempted and merged ones too, with the sizes and alignments
  the inputs give. -/
  contributions : ∀ n ∈ commonNames units foreign,
    (inputContributions units foreign).filter (·.name = n)
      = (Elf.inputContributions (selectedInputs img)).filter (·.name = n)
  /-- The image's symbol for each such name is the model's: at `L.addr n`;
  for a `commonStorage s a` resolution, of size `s` in a `.bss` output
  section; for `regular ⟨i, n⟩`, inside input `i`'s own definition. -/
  storage : ∀ n ∈ commonNames units foreign, ImageSymbolIs img L n
```

Here:
* `commonNames units foreign` is every interface name (one our units
  define or declare) to which any selected input, ours or foreign,
  contributes a common. A name our units only declare is included when
  a foreign input contributes a common to it, since the final symbol
  does not record the requested alignment. A foreign common on a name
  our units never mention is foreign storage, checked as today.
* `selectedInputs img` is the link's selected input objects in link
  order, extracted archive members included, as PR 2's evidence
  determines them. That this is the real link's selection is the check's
  premise (below).

`L.resolution n = expectedResolution … n` then follows from `linked` and
`contributions` by `Link.linkWith`'s definition; it is not separate
evidence. Every other name is checked as today.

**Refusal when the evidence is missing.** When `commonNames units
foreign` is nonempty and the check cannot establish `CommonEvidence`, it
refuses the image. It never falls back to today's single opaque foreign
component for such a link. This refuses one link today's check accepts:
a unit that only declares `x`, beside a foreign `.comm x`, checked
without the evidence. That is deliberate: the statement's resolution
clause reads the alignment request the final image has lost. In
particular, the check refuses:

* when it cannot identify the selected inputs and their order, or a
  name's provider, uniquely;
* when an input carrying one of our unit notes cannot be shown to be
  that unit's object (a partial link or LTO output in its place);
* when the binding of such a name could be dynamic (section 9).

The premises the check's verdict rests on (for a standalone check, that
its inputs correspond to the image) are TRUST.md premises, stated with
PR 2.

## 9. Premises made explicit (TRUST.md)

* **Opaque foreign code's static references.** A foreign component's
  own references to a name resolve where the model's resolution says.
  The image check reads only our pieces' references, so this is part of
  the loader and environment premise, the existing trust in foreign
  pieces, now stated for data names too. The gABI's precedence rule does
  not give it for every accepted GNU option: `--wrap=x` can redirect a
  foreign object's undefined reference while ours agrees with the
  model.
* **Dynamic linking is refused for commons.** Static resolution and
  runtime binding have different evidence, so the first implementation
  refuses every case in which a common's binding would be dynamic. The
  refusals are at the image-check and driver layer, not in `Link.link`,
  whose static resolution of a `lib` link is the same as an
  executable's.
  * In an executable, a common piece of ours must not be a dynamic
    definition: the existing refusal of dynamic definitions in our pieces
    extends to common pieces. This excludes a shared object binding to
    `x` directly. A shared object's constructor can still write `x`
    through a pointer it gets otherwise (a foreign exported `int *p =
    &x;`), so the existing startup premise, that nothing writes our
    storage before the observed start by any route, stays.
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
* **The linker's `*(COMMON)` allocation** is checked (section 8, `CommonEvidence.resolved`), not
  trusted.
* **The image check's evidence** corresponds to the image, for a
  standalone check (section 8; the exact premise is PR 2's).

## 10. The C-SEMANTICS row

docs/C-SEMANTICS.md, *Common symbols* and the c17-164 row, are updated
in the emission PR. The row is *More defined than C17 (6.9p5, J.2;
J.5.11 describes the extension)*. It forbids treating as undefined a
program in which one external object has two or more external
definitions, at least one of them common and at most one regular:

* the common ones: compatible tentative definitions whose resolved
  `GlobalVar.common` is true (under `-fcommon`, or with the `common`
  attribute, which GCC honours under `-fno-common` too), with no
  initialiser in their units;
* at most one regular definition: an explicit initialiser, or a
  tentative definition whose resolved `common` is false
  (zero-initialised, C17 6.9.2p2 and 6.7.9p10), in one of our units or
  in foreign code.

One common `int x;` with one `int x = 7;` elsewhere is the principal
mixed case: two external definitions under 6.9.2p2.

These are one object:
* the regular definition's, with its initialisation, if there is one;
* otherwise the units' zero-filled object, of the source's size and
  alignment.

ISO C makes the program undefined because there is more than one
external definition (6.9p5, J.2). Exactly one external definition of
the name in the program is within C17 and needs no row.

The storage the linker allocates, at the largest size and alignment
requested (GNU ld's rule, not J.5.11's), may be larger than the C object.
Incompatible declarations stay refused (6.2.7p2), and so do the model
restrictions of section 6.

The emission PR also updates the prose that would contradict the new
behaviour:
* the intake;
* the `envStrong` refusal table (C-SEMANTICS.md, *Linkage attributes*);
* TRUST.md's loader baseline (its `Object.Models` description changes
  with PR 1, and its totality contract and *Known weakness* text with
  PR 3);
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
   * the common-aware `Link.linkWith commons`, beside `Link.link`, which
     keeps today's meaning on today's domain (section 4,
     *Compatibility*), so the statement texts are unchanged;
   * the PIE transfer of common bases;
   * TRUST.md's `Object.Models` description.

   The compiler still emits no common, so every existing proof carries
   over. The statement-dependency goldens change here, because the
   statements depend on `Link.link` and `SymDef`. Tests: `ObjModelsTests`
   (section 4), and `LinkTests` for each resolution case and each branch
   of each new error: a shadowed malformed common (validated though
   preempted); zero and non-power-of-two alignments; each `commonBase`
   cause (missing, duplicate, misaligned, a base for a regular winner);
   two allocations that overlap, and one straddling `2 ^ 47`; and a
   compatibility case, a foreign `common` definition with a label, that
   `Link.link` accepts as today.
2. **Image check** (TRUSTED tooling). This PR covers:
   * its own design section (the evidence, its parsing and the checks),
     reviewed with full Codex rounds when the PR is implemented against
     real GNU ld output, and tracked in #1068;
   * establishing `CommonEvidence` (section 8), and refusing whenever it
     cannot;
   * the dynamic-binding refusals of section 9.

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
   * `C.Linked.overrideCommons` and its `WF` preservation (section 3,
     with its tests);
   * the totality proof of the resolution clause for links in which the
     units contribute no commons yet;
   * the source-relative part of the image check (`providerFits` against
     the need) and its C fixtures;
   * TRUST.md's totality contract and *Known weakness* text;
   * the goldens.

   It needs PR 1.
4. **Emission and the J.5.11 source rule.** This PR covers:
   * `.comm` for common entries;
   * `objDefs` dropping commons beside a strong definition (closes
     #1038);
   * the C-SEMANTICS row and the prose of section 10;
   * the proofs with commons;
   * the end-to-end tests (PR 2's design lists them), through the
     `common` attribute.

   It needs PRs 1, 2 and 3. Carried from #1054:
   * the intake lift (`Slice.checkGlobal`);
   * `Lc.Global.common`;
   * the C-side tests.

   A const common keeps its behaviour: it is emitted as `.comm`, so it
   is writable `.bss` storage at run time, as GCC's is. #1054's
   const-common `globalKind` rule placed it in writable `.bss` in the
   input object, which `.comm` bypasses, so it is not carried.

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
   evidence. It takes the flag tests: the last of `-fcommon` and
   `-fno-common` winning, and the source-eligibility cases through the
   flags.

**#1054** is closed as superseded once PR 4 opens; its branch is kept
until then. **#1055** stays a draft until PR 4 exists.
