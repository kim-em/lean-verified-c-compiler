# Common symbols: real `.comm`, and a statement about resolution

Status: **design (ledger 183 = d, 2026-12-21).** This note fixes the
design. The statement text in section 3 is for Kim's review: Kim reviews
`VerifiedCCSpec/Correctness.lean` text. No code changes with this note.
Section 10 lists the implementation PRs.

Sources: C17 (6.2.2, 6.2.7, 6.9p5, 6.9.2, J.2, J.5.11); the ELF gABI,
*Symbol Table* (`SHN_COMMON`, `STB_GLOBAL`/`STB_WEAK` precedence); the
x86-64 psABI (`SHN_COMMON` and `st_value` as alignment for common
symbols, copy relocations); the GNU ld manual (*Options*: archive
search, `--warn-common`, `--sort-common`); the GCC manual
(*Code Gen Options*: `-fcommon`; *Common Variable Attributes*:
`common`, `nocommon`). No formal C semantics and no other verified
compiler was consulted.

## 1. The problem

PR #1054 emitted a common definition as a weak `.bss` definition. That
encoding differs from a GNU common in ways the link can observe (ledger
183, Codex's findings):

* An ordinary weak definition placed first in the link beats our weak
  `x`, nonzero initialiser included. A real global common beats a weak
  definition in either order (gABI: a global symbol, common or not,
  takes precedence over a weak one).
* Two weak definitions reserve storage twice, and the first label
  wins. Commons get one allocation, at the maximum of the requested
  sizes and the maximum of the requested alignments, and those two
  maxima may come from different inputs.
* A lean-cc common cannot be merged with GCC `-fcommon`'s `.comm`
  symbol. #1054 refuses such a link (`LinkError.commonForeign`).

`TotalStatement` also never says which storage a data symbol resolves
to. It names the exported functions, and gives each name the units
define an object entry of the right kind, strong. Option (a) weakened
that conjunct to "strong or common", which the proof discharges from
`d.weak = d.common` without consulting the source.

The design below:
* emits real `.comm`;
* makes common a definition form of the object and link models;
* restates the totality conclusion as the resolution of every interface
  name, data included: which input provides it, at what address, and
  that every reference binds there.

## 2. Emission and the source rule

Under `-fcommon` (#1055; the default stays `-fno-common`, as GCC's since
GCC 10), and for the `common` attribute, the source rule is applied at
the end of each translation unit, after C17 6.9.2.

* **Eligible tentative definitions.** An external tentative definition
  with no initialiser in its unit (6.9.2p2: it becomes a definition with
  a zero initialiser) whose frontend entry is common
  (`GlobalVar.common`: `-fcommon`, or the `common` attribute, and not
  `nocommon`) is emitted as `.comm name, size, align`. That is an
  `STB_GLOBAL`, `STT_OBJECT` symbol in section `SHN_COMMON`, with
  `st_size = size` and `st_value = align`, and no bytes in any section of
  the object.
* **Everything else is ordinary.** A full definition, `int x = 0;`
  included, and a definition under `-fno-common` stay ordinary
  definitions in `.data` or `.bss`, `STB_GLOBAL`. A declaration
  (`extern int x;`) contributes no storage. An object of internal
  linkage stays a local definition of its unit.
* **`size` and `align`.** These are the object's size and alignment as
  the frontend's layout gives them (`GlobalVar.align`). An incomplete
  array type completed by 6.9.2p2 has one element.
* **A `const` common.** A common's storage is allocated by the linker in
  `.bss` (GNU ld's `*(COMMON)`), which is writable. A `const` common is
  emitted as `.comm` all the same, as GCC does. Its read-only-ness is the
  source's (6.7.3p6: a store to it is undefined), not the image's.
  `globalKind` never places a common in `.rodata`; #1054 already made
  that rule.

The intake admits common entries (#1054's lift of
`Slice.checkGlobal`'s refusal, kept).

## 3. The statement

The sketch keeps `TotalStatement`'s first conjunct (each accepted unit
compiles) and its compile clause. It replaces three things:

* the two definition conjuncts (`definedNames` defined strongly, and no
  other name);
* the link conjunct's premises (`ForeignFor` loses `weakOfDefined`);
* the link conjunct's conclusion, which keeps the export clause.

The names are new definitions of `VerifiedCCSpec`, listed after the
sketch.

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
(`srcOf`): each external function definition is `strong` with
`func`; each external object definition is `strong`, but a common
one (`GlobalVar.common`, status not `declaration`, no initialiser)
is `common size align`. Declarations contribute nothing. -/
def sourceContributions (units : List (Opts × Ast.Program)) (i : Nat) : List Contribution

/-- An input definition: the component, by its index in link order, and
the name it defines. -/
structure InputDefId where
  comp : Nat
  name : Label

inductive Resolution
  /-- The definition `provider` (strong, or the first weak one) supplies
  the storage or code. -/
  | regular (provider : InputDefId)
  /-- The linker allocates one zero-filled object for the commons of the
  name: the largest size and the largest alignment requested. -/
  | commonStorage (size align : Nat)

/-- The resolution static linking gives `n` among the contributions `cs`
(each with its component index, in link order): the unique strong
definition, else the commons' storage, else the first weak definition.
Two strong definitions have none (the link refuses them). -/
def expectedResolution (cs : List (Nat × Contribution)) (n : Label) : Option Resolution :=
  let ds := cs.filter (·.2.name == n)
  match ds.filter (·.2.form == .strong) with
  | [(i, _)] => some (.regular ⟨i, n⟩)
  | _ :: _ :: _ => none
  | [] =>
    match ds.filterMap fun (_, c) => match c.form with | .common s a => some (s, a) | _ => none with
    | [] => ds.head?.map fun (i, _) => .regular ⟨i, n⟩
    | rs => some (.commonStorage (rs.foldl (fun m x => max m x.1) 0) (rs.foldl (fun m x => max m x.2) 0))

/-- The contributions of the link's inputs, the source units' first (in
order, by `sourceContributions`), then each foreign component's
(`Link.Component.contributions`, from its definitions' forms). -/
def inputContributions (units : List (Opts × Ast.Program)) (foreign : List Link.Component) :
    List (Nat × Contribution)

/-- The interface names: every symbol of external linkage of the linked
units (`C.Linked.syms` with no unit), defined or used, data included. -/
def interfaceNames (units : List (Opts × Ast.Program)) : List Label

/-- `L` realises resolution `r` of `n` at address `a`:
* `regular ⟨j, n⟩`: the definition of `n` of component `j` is the
  label of `n` in one of component `j`'s pieces of `L`, at `a`. For a
  function, the piece is `.text`. For an object, the piece is
  `.rodata`, `.data` or `.bss`, and the definition's size from `a`
  lies in the piece.
* `commonStorage size align`: `a % align = 0`, and `L` has the linker's
  common piece for `n` at `a` (`Link.Linked.commonPieces`). It is a
  `.bss` piece of `size` bytes whose only label is `n`, at its start. -/
def RealizesStorageOrCode (L : Link.Linked) (n : Label) (r : Resolution) (a : Nat) : Prop

/-- Every reference to `n` in `L` binds to `a`: exactly one directive of
`L`'s pieces labels `n` (the realiser's), so every instruction operand
and data word naming `n` evaluates to `a` (`Linked.exe`). -/
def ReferencesBindTo (L : Link.Linked) (n : Label) (a : Nat) : Prop :=
  ((L.pieces.flatMap Link.Piece.labels).count n = 1) ∧ L.addr n = some (Int64.ofNat a)

def TotalStatement (compile : Compiler) (Accepted : Ast.Program → Prop) : Prop :=
  (∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compile o p = .ok obj) ∧
  ∀ units : List (Opts × Ast.Program), (∀ u ∈ units, u.1.TagOk ∧ Accepted u.2) →
    (units.map (·.1.unitTag)).Nodup → (srcOf Target.x86_64_linux units).WF →
    ∃ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs ∧
      -- Each object contributes exactly what its source unit does.
      (∀ (i : Nat) (o : Backend.X64.Object), objs[i]? = some o →
        o.contributions = sourceContributions units i) ∧
      ∀ (prof : Link.Profile) (bases : List (List Nat)) (commons : List (Label × Nat))
        (foreign : List Link.Component) (envRet : Label),
        Placed objs bases commons foreign → ForeignFor units foreign envRet prof →
        ∃ L, Link.link (placedComps objs bases ++ foreign) commons envRet prof = .ok L ∧
          (∀ n, n ∈ L.exported ↔ n ∈ definedFuns units) ∧
          ∀ n ∈ interfaceNames units, ∃ r a,
            expectedResolution (inputContributions units foreign) n = some r ∧
            L.resolution n = some r ∧ L.addr n = some (Int64.ofNat a) ∧
            RealizesStorageOrCode L n r a ∧ ReferencesBindTo L n a
```

Notes on the sketch.

* **The contribution clause.** It replaces "every defined name has a
  strong definition of its kind" and "the objects define no other name".
  Contributions are exact: a common unit definition is a common request
  of the source's size and alignment, a full definition is strong, and
  nothing else is defined. `Object.contributions` reads its
  definitions' forms (`o.defs`, section 4), as `Component.contributions`
  does for a component.
* **The resolution clause.** It is about every interface name, so a data
  symbol now has a promised provider and address, which nothing promised
  before. `expectedResolution` is over the units' contributions and the
  *selected* foreign inputs (section 6): the theorem quantifies over the
  foreign components the link takes, whatever selected them.
* **`ReferencesBindTo`** is the binding of references within `L`, which
  is where the model's relocations live. References from opaque foreign
  code and from a dynamic loader are premises (section 7).
* **Why resolution is unique.** `expectedResolution` returns `none`
  exactly when the link would refuse (two strong definitions), so the
  conclusion's `some r` is also a claim that the link's inputs are fit.
  `ForeignFor` provides that (section 5).
* **What else changes.** `Placed` takes the common bases `commons` (one
  base per common name the link allocates, aligned to the largest
  alignment requested, apart from every piece, below `2 ^ 47`).
  `Link.link` takes them too. `LinkedFrom` takes them and passes them on.
* **The refinement statements** (`RefinesAt`, `NoStuckStatement`,
  `SafeAt`) keep their shape. Their source becomes the units resolved
  against the link's environment, `C.Linked.Resolves (envOf units
  foreign)`. Here `envOf` sets `LinkEnv.overrides n` exactly when `n`'s
  expected resolution is a foreign regular provider. In that case the
  units' tentative definitions of `n` are declarations of an environment
  object: one object, the environment's, with its initial bytes the
  loaded ones (`C.EnvBytes`). With a common resolution the object is the
  units', zero-filled. `ImageMem` and `ImageStart` read
  `imageLabel`'s address from `L.addr`, which `ReferencesBindTo` makes
  the resolved one. The exact text goes in the statement PR with the
  totality text.

## 4. The object and link models

### Definitions get a form

`Link.SymDef` gets `form : SymDef.Form` (`| regular | common (align :
Nat)`), and loses `weak`'s role as the only binding distinction. Its
fields become: `name`, `weak` (for `regular` only), `func`, `size`
(`st_size`), `arity`, `form`. `SymDef.common` (#1054) is dropped.

`Component.contributions` maps each definition to a `Contribution`:
* `regular` with `weak = false` gives `strong`;
* `regular` with `weak = true` gives `weak`;
* `common a` gives `common size a`.

### `Object.Models`: an exact correspondence

`Object.Models.noCommon` is replaced by an exact correspondence for the
form. `SymDef.Models` gets a case for it:

* A `common a` definition is the program's symbol of that name with
  `definition = some (.common size a)` (the asm library's
  `Symbol.isCommon`), with binding global, type object, and `d.size =
  size`. It has no label in any model section.
* A `regular` definition is as today (`atLabel`).
* `globals` and `syms` cover both forms, and each common symbol of the
  program has its definition. So the model's definitions are exactly the
  program's non-local defined symbols, commons included.

### `Link.link` with commons

* **`defNotLabel`.** A `common` definition names no label of its
  component, so `defNotLabel` exempts it.
* **Resolution** (`winner`, extended to `resolution : Label → Option
  Resolution`) is `expectedResolution` over the components' definitions,
  as above:
  * a strong regular definition wins;
  * else any common makes `commonStorage maxSize maxAlign`;
  * else the first weak definition wins.
  A regular definition that loses is preempted, and `erase` blanks its
  label as today. A common request that loses names no label, so
  nothing is erased for it.
* **`multiplyDefined`** is unchanged: two strong regular definitions.
  Unequal common requests merge.
* **New error `commonBase name`.** The link takes the common bases
  `commons : List (Label × Nat)`. For each name whose resolution is
  `commonStorage s a`, there must be exactly one base `b` with `b % a =
  0`. The linker adds the piece `{ foreign := false, kind := .bss, base
  := b, dirs := [⟨.label n, 0⟩, blank s] }` to `Linked.pieces` (it is
  listed as `Linked.commonPieces`). The layout check (`Apart`, `tooHigh`)
  covers it like any other piece. A base for a name with no common
  resolution is also `commonBase`.
* **`Linked.resolution`** is a new field: the resolution of every name
  some component defines or refers to. The image check compares it
  (section 5).
* **`InitMem`.** A common piece is zero-filled: its `blank s` is `.bss`
  zero fill (`Linked.dirBytes`), so `InitMem` covers it with no change.

`LinkError.commonForeign` (#1054) and `ForeignFor.weakOfDefined` are
removed. Their replacements are in section 5.

## 5. The refusals, each at its layer

| What fails | Layer | Mechanism |
|---|---|---|
| Two strong definitions of a name (ours, foreign, or one of each) | static resolution | `LinkError.multiplyDefined`, as today |
| A reference with no definition of the name in any input | static resolution | `LinkError.undefinedRef`, as today |
| No common base, or two, for a name with a common resolution, or a misaligned one | static resolution | `LinkError.commonBase` (new) |
| Incompatible C types of one name's declarations in our units (6.2.7p2) | the source | `C.Linked.WF` (`sameObjType`, `sameSize`, `commons` alignment agreement), as today |
| A foreign provider's storage too small, misaligned, of the wrong kind, or read-only where the units write | the refinement contract | `ForeignFor.providerFits` (new), replacing `weakOfDefined` |
| A foreign strong definition of a name the units define strongly | the refinement contract | `ForeignFor.oneStrong` widened to count the units' strong contributions, so the link conjunct's `multiplyDefined` is excluded by the premise |

* **`providerFits`.** For each interface name whose
  `expectedResolution` is `regular ⟨j, n⟩` with `j` a foreign component:
  * the definition is a function exactly when the units' entity is;
  * its `size` is at least the units' extent (`C.Linked.objDecls`'
    sizes);
  * its piece is `.data` or `.bss` when the name is in a
    writable-declaration set (`writableNames`, now over every interface
    object, not only undefined ones);
  * its address meets the units' alignment.

  For a common resolution, the largest-request rule gives the source's
  size and alignment at least, by construction.
* **The C side.** `C.Linked.WF.oneDef` refuses a strong definition plus
  a common one of a name in our units today (#950, a completeness limit
  under decision 72, #1038). Under the J.5.11 row (section 8) the strong
  definition is the object and the commons are its declarations. The
  emission PR lifts that refusal from `oneDef` (`objDefs` keeps the
  strong definition and drops the commons), and closes #1038.
* **The attribute semantics.** `ResolveOK.envStrong` (LinkAttrs) refuses
  every case of `LinkEnv.overrides s` where the units have a strong or
  common definition of `s`. For a common, the statement PR narrows it to
  the units' strong definitions. A common overridden by the environment
  becomes a declaration of an environment object, as a dropped weak
  definition does (`defsExt`).

The only refusals left are the ones that say a contract fails. A
lean-cc common linked with GCC's `.comm` of the same name now merges.

## 6. Archive extraction is an input

GNU ld's archive search adds a member when it defines a symbol still
undefined at that point. A pending common is not undefined, so it pulls
no member that would only add another common. A member may still be
pulled for a pending common when it gives a real (non-common) definition
of the name (the GNU ld manual's *Options*; `--warn-common` reports the
cases). A member pulled for any name contributes all its symbols.

The statements do not model this search. They quantify over the selected
inputs, `foreign`: whatever the archive search chose, in link order.
Choosing which members are pulled is the linker's, and the theorem holds
for every selection that satisfies `ForeignFor`. So the theorem input is
the list of selected members, with no claim that GNU ld's selection is
any particular one. The image check (next section) observes what was
selected.

## 7. The image check

`ImageCheck` reconstructs the foreign components from the final image:
every allocated byte that is not one of our pieces, with the image's
global and weak symbols as definitions. A final `.bss` symbol does not
say whether its storage came from common requests or from a regular
definition, nor which inputs asked for it.

* **Provenance from the input symbol tables.** The driver's checked link
  knows its input files: our objects, the foreign objects and the
  selected archive members (GNU ld `--trace` or `-Map`'s *Archive
  member included* list, a link map the driver asks for and reads). The
  check reads each selected input's ELF symbol table
  (`Elf.File.rawSymbols`, extended to `SHN_COMMON` entries, `st_value` as
  alignment). From those it builds `inputContributions` and so the
  model's `expectedResolution`.
  * `lean-cc --check-image` on a file it did not link takes the same
    inputs as arguments, or a link map produced by `ld -Map`.
  * Without either, a common name is refused: the provider's provenance
    cannot be established.
* **Common storage.** For each name with a common resolution, the image
  symbol of the name gives the base. The check asks for:
  * `st_size ≥` the largest request, and the base a multiple of the
    largest alignment;
  * the extent inside a `.bss` output section, apart from every other
    piece (our pieces and the foreign reconstruction, from which the
    extent is cut);
  * zero bytes, if the section's bytes are present, as `.bss` has none
    in the file.

  This gives the model's `commons` placement.
* **A foreign regular provider.** The image symbol must lie in a foreign
  piece, with `st_size` and section kind matching `providerFits`. The
  provider's component is the input whose symbol table defines the name
  non-commonly.
* **References.** Every relocation the image keeps (`--emit-relocs`)
  against one of our pieces is checked as today. Against a common
  storage address it is the same check: the model's label sits there.
* **Tests** (implementation PRs):
  * two lean-cc commons of different sizes merge at the maximum;
  * a lean-cc common merges with GCC `-fcommon`'s `.comm`, in either
    order;
  * a GCC strong definition supplies a lean-cc common's storage, with a
    nonzero initialiser that the program reads;
  * a weak foreign definition is beaten by a lean-cc common, in either
    order;
  * a strong-plus-strong link is refused;
  * a check run without input provenance is refused.

## 8. Premises made explicit (TRUST.md)

* **Static resolution of opaque foreign code.** A foreign component's
  own references to a name resolve where the model's resolution says.
  This is the gABI's rule, and the image check reads only our pieces'
  relocations. It is the existing trust in foreign pieces, now stated
  for data names too.
* **Dynamic loading.**
  * In an executable (PIE or not), a name the executable defines,
    common storage included, binds every reference from shared objects
    to the executable's definition. The gABI lookup scope puts the
    executable first; for a shared object's data reference this may be
    a copy relocation, in which case the executable's copy is the
    object. This is a loader premise.
  * In a shared object (`Link.Profile.lib`), a default-visible data
    symbol can be interposed by the executable. The current shared-image
    check refuses exported data of our pieces. The first implementation
    keeps that, and refuses a common resolution in a `lib` link as a
    completeness limit, until a later PR states the interposition
    premise.
* **The assembler's `.comm`.** GNU `as` encodes `.comm n, s, a` as the
  `SHN_COMMON` symbol of section 2. This is the asm library's printer
  plus the assembler, trusted as for every other directive (TRUST.md,
  *Known weakness of the statements*).
* **The linker's `*(COMMON)` allocation.** The image check checks the
  allocation (section 7); it is not trusted.

## 9. The C-SEMANTICS row

docs/C-SEMANTICS.md, *Common symbols* and the c17-164 row, are updated
in the emission PR. They read: *More defined than C17 (6.9p5, 6.9.2,
J.2, J.5.11)*. The row:

* forbids treating as undefined a program whose units have compatible
  tentative definitions of one external object (common under `-fcommon`
  or `common`), with or without one compatible full definition of it in
  one unit or in foreign code;
* makes them one object: the full definition's, with its initialiser,
  if there is one, and otherwise zero-filled storage of the largest size
  and alignment requested;
* is UB in ISO C (6.9p5: more than one external definition; J.2);
* is described by J.5.11 as a common extension.

Incompatible declarations stay refused (6.2.7p2, `Linked.WF`).

## 10. Implementation PRs, and #1054 and #1055

1. **Link and object model** (TRUSTED; no statement text). This PR
   covers:
   * `SymDef.form`;
   * `Component.contributions`;
   * `resolution`, `commonPieces` and `LinkError.commonBase`;
   * the exact `Object.Models` correspondence;
   * `Link.link`'s `commons` argument, defaulting to `[]`, so
     `LinkedFrom` and the statements are unchanged.

   The compiler still emits no common, so every existing proof carries
   over with commons empty. Tests: `LinkTests` for each resolution case
   and each new error, and `ObjModelsTests` for the correspondence.
2. **Image check** (TRUSTED tooling). It covers:
   * `SHN_COMMON` in the ELF reader;
   * input provenance from the driver's link inputs and link map;
   * common storage checks;
   * the `--check-image` input arguments.

   No emission yet: fixtures use GCC `-fcommon` objects and hand-written
   `.comm` assembly units (`ImageUnits`).
3. **Statement** (Kim reviews the text). The new `TotalStatement`
   (section 3) and `ForeignFor` (`providerFits`, the widened
   `oneStrong`, no `weakOfDefined`). It also covers:
   * `Placed` and `LinkedFrom` with `commons`;
   * the refinement statements' resolved source (`envOf`);
   * the totality proof of the resolution clause, for links where the
     units contribute no commons yet;
   * the goldens.
4. **Emission and the J.5.11 source rule.** It covers:
   * `.comm` under `common`;
   * `objDefs` dropping commons beside a strong definition (closes
     #1038);
   * the `envStrong` narrowing;
   * the C-SEMANTICS row;
   * the proofs of the resolution clause with commons;
   * the end-to-end tests of section 7.

   #1054's intake lift (`Slice.checkGlobal`), `Lc.Global.common`, the
   const-common `globalKind` rule and the C-side tests are carried here.
   Its weak-`.bss` emission, `SymDef.common`, `commonForeign` and the
   option (a) commit 7b7a23d51 are not.
5. **Driver.** #1055's flags are unchanged (`-fcommon` and `-fno-common`
   as frontend options in `cppArgs`, refused when forwarded). The PR is
   restacked onto PR 4, with its tracker change (the `common` unblocker
   retired) kept.

**#1054** is closed as superseded once PR 4 opens, and its branch is
kept until then. **#1055** stays a draft, rebased onto PR 4 when PR 4
exists. Its own diff does not change.

Order: PR 1 and PR 2 can proceed in parallel. PR 3 waits for Kim's
review of the statement text, and needs PR 1. PR 4 needs PR 1, PR 2 and
PR 3. PR 5 needs PR 4.
