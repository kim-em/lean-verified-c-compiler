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
* In #1054's encoding (weak `.bss` objects in separate objects), two
  retained weak definitions reserve storage twice, and the model (as GNU
  ld) takes the first in link order.
  When common storage wins (no strong definition), the commons get one
  allocation, at the maximum requested size and the maximum requested
  alignment, which may come from different inputs. A strong winner
  supplies its own storage instead.
* In #1054's checked link, a foreign definition that wins a lean-cc
  common's name gives the verdict `LinkError.commonForeign`, GCC
  `-fcommon`'s `.comm` among them. The host linker still produces the
  executable, but the check refuses it.

`TotalStatement` also leaves the data binding implicit. It gives the
compiled objects, for each name the units define, an object entry of the
right kind, strong; then it promises a successful model link, whose
winner rule and label checks imply a binding, and names the exported
functions; it does not state the exact provider,
its address or the source extent there. Option (a) weakened
that to "strong or common", which the proof discharges from
`d.weak = d.common` without consulting the source.

This design does three things:

* it emits real `.comm`;
* it makes common a definition form of the object and link models;
* it restates the totality conclusion as the resolution of every
  interface name, data included: which input provides it (a regular
  provider, or the merged allocation of the commons), what the
  source requires of it, at what address, and that the symbol has that
  value with one label (whether each reference's encoding fits is the
  encoder's and the image check's, section 3). Opaque foreign code's
  references are a premise; dynamic binding is refused for the names
  our units contribute a common to, a foreign regular winner included,
  and follows the existing rules for other names (section 9).

The refinement statements, the image check and the loader premises
change with it.

## 2. Emission and the source rule

Under `-fcommon` (#1055; the default stays `-fno-common`, GCC's since
GCC 10), and for the `common` attribute, the source rule applies at the
end of each translation unit, after C17 6.9.2.

* **Eligible tentative definitions.** A tentative definition with
  external linkage and no initialiser in its unit (6.9.2p2 makes it a definition with a
  zero initialiser) whose frontend entry is common is emitted as
  `.comm name, size, align`.
  * "Common" means the frontend's resolved decision, `GlobalVar.common`,
    which applies GCC's flag and attribute rules, `nocommon` included.
    The placement follows the unit's tentative definitions; a nondefining
    `extern` declaration does not select the form directly, though its attributes
    can affect a later tentative definition through GCC's conflict
    handling (`extern int x __attribute__((nocommon)); int x
    __attribute__((common));` under `-fno-common` gives GCC 11.5 a
    regular definition), and it can change the composite type and so the request's size (`int x[];
    extern int x[3];` gives GCC 11.5's `.comm x,12,8`; C17 6.2.7p3-4,
    6.9.2p2), and GCC 11.5 emits a common for
    `int x __attribute__((nocommon)); int x;` under `-fcommon`
    (conflicting-attribute diagnostics are a separate matter); PR 4
    tests the frontend's decision (#1077). The
    admitted slice already excludes weak, TLS and named-section
    definitions.
  * The symbol is `STB_GLOBAL` and, in the tested GNU `as` configuration's
    default encoding (a build-time `--enable-elf-stt-common` can change
    it), `STT_OBJECT` (`--elf-stt-common=yes` gives `STT_COMMON`), with `st_shndx =
    SHN_COMMON` (a reserved index: no input section holds it),
    `st_size = size` and `st_value = align`. The input has no allocated
    bytes for it.
* **Everything else is ordinary.**
  * A full definition of external linkage, `int x = 0;` included, is an
    ordinary `STB_GLOBAL`
    definition in `.rodata`, `.data` or `.bss` (`globalKind`).
  * So is a tentative definition whose resolved `GlobalVar.common` is
    false (under `-fno-common` without the `common` attribute, or when
    an effective `nocommon` clears it; GCC emits `.comm` for `int x __attribute__((common));`
    even under `-fno-common`).
  * A declaration (`extern int x;`) contributes no storage.
  * An object of internal linkage stays a local definition of its unit.
* **`size` and `align`.** These are the object's size and alignment as
  the frontend's layout gives them (`GlobalVar.align`). The alignment is
  a power of two (C17 6.2.8); the size is positive but need not be one
  (lean-cc will emit `.comm x,12,4` for `int x[3]`, its frontend layout;
  GCC 11.5 emits `.comm x,12,8`, a stronger alignment it chooses). An array with a tentative definition in the unit whose
  composite type at the end of the unit (6.2.7p3-4) still has unknown
  bound is completed by 6.9.2p2 with one element (C17 6.9.2 Example 2);
  a unit with only `extern int a[];` leaves it incomplete. An object occupies one or more
  bytes (6.2.6.1p2) and an array bound is positive (6.7.6.2p1), so
  `size > 0`.
* **A `const` common.** GNU ld's default script allocates `*(COMMON)`
  in `.bss`; a script may name another writable `SHT_NOBITS` output
  section, which the repository classifies as `.bss` by kind when its
  load segment is writable and nonexecutable, not by
  name. So a `const` common is emitted as `.comm` all the same, as GCC
  does. Its read-only-ness is the source's, not the image's: assigning
  to `x` directly violates the modifiable-lvalue constraint (C17
  6.5.16p2), and writing it through an unqualified lvalue after a cast
  is undefined (6.7.3p7, N1570's p6). When common storage wins, it is writable
  `.bss` at run time; a strong `const int x = 7;` winner supplies
  its own storage instead, ordinarily `.rodata` (a read-only need also
  admits `.data` or `.bss`, section 3). The object's writability metadata
  (`Component.writable`, which the RELRO and `readOnlyObject` checks
  read) and the lowered global's `Lc.Global.readOnly` are derived from
  the C type, not from the `.bss` placement (IR detail: #1077). So a
  strong `const int x = 7;` in `.rodata`, ours or foreign, can provide it
  (its need is `storage … false`) without `readOnlyObject`.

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
is `common size align`. "Common one" is one predicate,
`GlobalVar.isCommonDef` (external linkage, status `.tentative`,
`common`, no initialiser), used alike by the intake, emission, these
contributions and both rewrites (`dropShadowedCommons`,
`overrideCommons`), with the intake invariant `common → isCommonDef` on
every global entry, declarations included (where the intake and
`WellTyped` establish it: #1077). Declarations contribute nothing. -/
def sourceContributions (units : List (Opts × Ast.Program)) (i : Nat) : List Contribution

/-- What the source asks of the storage or code of interface name `n`,
from every unit's declarations of it (`C.Linked.objDecls`,
`funDecls`):
* a function: code;
* an object: its size (the largest complete one declared), its
  alignment (the largest declared), and whether some unit may modify it
  (`writableNames`' test, over every interface object).
`none` for an object no unit declares with a complete type: the slice
refuses a used global of incomplete type, so every accepted interface
object has at least one declaration with a modelled size (another may be
incomplete: an unused `extern int a[];` beside `extern int a[4];`, C17
6.2.7p3, 6.7.6.2p6), and its alignment still comes from all its
declarations. -/
inductive Need
  | code
  | storage (size align : Nat) (writable : Bool)

def need (units : List (Opts × Ast.Program)) (n : Label) : Option Need

/-- An input definition: the component, by its index in link order, the
name it defines, and which of that component's definitions of the name it
is (`nth`, from 0, in `Component.defs` order). A foreign component may
carry several rows for one name (two weak ones, or a weak then a strong),
so the row is part of the identity. Its regular rows of the name all
name the component's one label of it (a premise, section 6), so they
share one location and keep their own row metadata (binding, size,
`func`, arity); common rows have no label; a unit of ours defines
each name at most once, so its `nth` is 0 and the order of its object's definitions
does not matter. How `linkWith` finds the row (the resolver): #1075. -/
structure InputDefId where
  comp : Nat
  name : Label
  nth : Nat

inductive Resolution
  /-- The definition `provider` supplies the storage or code: the unique
  strong one, or, when the name has neither a strong definition nor a
  common request, the first weak one. -/
  | regular (provider : InputDefId)
  /-- The linker allocates one object for the commons of the name, of
  the largest size and the largest alignment requested; the design
  admits only a zero-filled writable `SHT_NOBITS` allocation (`.bss`,
  where the default script puts `*(COMMON)`). Which of its bytes the
  model's loader premise constrains is separate: `InitMem.zero` covers
  our nonforeign prefix, and a foreign tail's bytes are opaque
  (section 4). -/
  | commonStorage (size align : Nat)

/-- The resolution static linking gives `n` among the contributions `cs`,
each with its input definition, in link order: the unique strong
definition, else the commons' storage, else the first weak definition.
`none` means either that no input defines `n`, or that two strong
definitions conflict. -/
def expectedResolution (cs : List (InputDefId × Contribution)) (n : Label) : Option Resolution :=
  let ds := cs.filter (·.2.name == n)
  match ds.filter (·.2.form == .strong) with
  | [(d, _)] => some (.regular d)
  | _ :: _ :: _ => none
  | [] =>
    match ds.filterMap fun (_, c) => match c.form with | .common s a => some (s, a) | _ => none with
    | [] => ds.head?.map fun (d, _) => .regular d
    | rs => some (.commonStorage (rs.foldl (fun m x => max m x.1) 0) (rs.foldl (fun m x => max m x.2) 0))

/-- The contributions of the link's inputs: the source units' first, in
order (`sourceContributions`), then each foreign component's
(`Link.Component.contributions`, one per row of `Component.defs`, in
order, from its definitions' forms), each with its `InputDefId`. -/
def inputContributions (units : List (Opts × Ast.Program)) (foreign : List Link.Component) :
    List (InputDefId × Contribution)

/-- The interface names: every symbol of external linkage of the linked
units (`C.Linked.syms` with no unit), data included: a name some unit
defines, or declares and retains (uses). A name no unit defines or
retains is not one; for a retained name, every unit's declarations of
it count (`need`), an unused header declaration included. -/
def interfaceNames (units : List (Opts × Ast.Program)) : List Label

/-- `L` realises resolution `r` of `n`, meeting need `k`, at address `a`.
* Under `regular ⟨j, n, nth⟩`, `L.providerDef n` is component `j`'s
  `nth` definition row of `n` (the exact row `expectedResolution`
  names), and a label directive of `n` in one of component `j`'s pieces
  of `L` is at `a` (the one such directive, shared by the component's
  rows of `n`). The realiser reads that input definition's size, which the
  output symbol row does not determine. The need is met there, by the
  same `ProviderFits need d p` that `providerFits` states (section 4),
  so the row is a function exactly when the need is `code`:
  * for `code`, `(L.providerDef n).func`, the piece is `.text` and
    `p.base ≤ a < p.hi`;
  * for `storage sz al w`, `(L.providerDef n).func = false`,
    `a % al = 0`; the provider's own object, of
    the input definition's size `m` (`(L.providerDef n).size`), has `sz ≤ m` and
    `[a, a + m)` inside the piece; and the piece is `.data` or `.bss`
    when `w` holds, else `.rodata`, `.data` or `.bss`.

  The piece is found through `Linked.owner`, which keeps each placed
  piece's component index (section 4).
* Under `commonStorage size align`, `a` is the allocation's base, with
  `a % align = 0`, and the linker's common pieces for `n`
  (`Link.Linked.commonPieces`, section 4) are `.bss` pieces exactly
  covering `[a, a + size)`, contiguous, the first one labelled `n` at
  `a`, and no other piece carrying `n`. The need `storage sz al _` is
  met by the labelled first piece: `sz` is at most its length and `al`
  divides `a`. (When our units contribute the common, that piece is our
  source extent; the rest is the foreign tail.) -/
def RealizesStorageOrCode (L : Link.Linked) (n : Label) (k : Need) (r : Resolution) (a : Nat) : Prop

/-- The objects of distinct interface names do not overlap: their need
extents `[L.addr n, L.addr n + sz)`, `sz` the size of `need n` (functions
excluded), are pairwise disjoint. So no two interface objects of the source share
storage (a unit-local object is apart from them by the layout, section
6). The extent is the source's, not the provider's: a foreign `x`
of input size 8 with `y` four bytes in is apart from `y` for two `int`
declarations, and C reads no further; for an 8-byte `x` declaration it
is not. -/
def ObjectsApart (L : Link.Linked) (need : Label → Option Need) (names : List Label) : Prop

/-- The symbol `n` of `L` has the value `a`: exactly one directive of
`L`'s pieces labels `n` (the realiser's), and `L.addr n` is `a`. A
reference to `n` (an operand or data word `n + k`, PC-relative or
absolute) is evaluated from that value by the model's encoding of the
laid-out directives (`Linked.exe`, `Linked.dirBytes`,
`Linked.wordBytes`, `Linked.model`), as today; `SymbolValue` states only
the address and the label count. Whether a reference's encoding fits (a far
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
    (units.map (·.1.unitTag)).Nodup → (srcJ Target.x86_64_linux units).WF →
    ∃ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs ∧
      -- Each object contributes exactly what its source unit does (as a
      -- multiset: the order within a unit is not resolution's).
      (∀ (i : Nat) (o : Backend.X64.Object), objs[i]? = some o →
        o.contributions.Perm (sourceContributions units i)) ∧
      ∀ (prof : Link.Profile) (bases : List (List Nat)) (commons : List (Label × Nat))
        (foreign : List Link.Component) (envRet : Label),
        Placed objs bases commons foreign → ForeignFor units foreign commons envRet prof →
        ∃ L, Link.linkWith commons (placedComps objs bases ++ foreign) envRet prof = .ok L ∧
          (∀ n, n ∈ L.exported ↔ n ∈ definedFuns units) ∧
          ObjectsApart L (need units) (interfaceNames units) ∧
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
  * a full definition is strong, and so is a tentative definition whose
    resolved `common` is false (section 2);
  * nothing else is defined.

  The contributions are each unit's own, fixed before the link (C17
  6.9.2p1-2 classify each unit's definitions): a unit's `int x;` under
  `-fcommon` is a common request whether or not another unit defines
  `x` strongly, so the same object serves every link it is in. The link
  preempts the request when a strong definition is present (section 4).

  `Object.contributions` reads the definitions' forms (`o.defs`,
  section 4), as `Component.contributions` does. Within a unit the
  comparison is up to permutation; across units, link order is the
  component index.
* **The resolution clause.** It holds for every interface name, so a data
  symbol now has an exact provider, the source's need met there, and a
  symbol value; the old statement promised only a strong definition of
  the right kind for names our units define.
  * The need is the source's, not the provider's own claim. An
    undersized object of ours (`st_size = 1` for `int counter = 7;`)
    fails `RealizesStorageOrCode`, and so does an undersized foreign
    provider or common. Two interface objects whose need extents overlap
    fail `ObjectsApart` (a foreign label inside a foreign object's
    larger extent, apart from the source's extents, does not). With the need, this closes the extent part of
    #255 for interface objects (that the source-sized bytes exist at the
    address). The other parts are separate obligations, as today: that
    memory holds the model's directives is `Link.InitMem`'s (the loader
    premise); that our emitted bytes encode the C initialiser is compiler
    correctness; and for a foreign override the source's environment
    block imports the loaded bytes (`ImageMem`).
  * `expectedResolution` is over the units' contributions and the
    *selected* foreign inputs (section 7). The theorem quantifies over the
    foreign components the link takes, whatever selected them.
  * `expectedResolution` is `none` exactly when no input defines the name
    or two strong definitions conflict. The conclusion's `some r` is
    therefore a claim that the inputs are fit, which `ForeignFor`
    provides (section 6). Layout and the other link checks are
    `Link.linkWith`'s own, under `Placed` and `ForeignFor`, as today.
* **`SymbolValue`** is about `L`, where the model's relocations live. The
  bindings of references from opaque foreign code are a premise
  (section 9); dynamic binding is refused for our common names (section
  9) and follows the existing rules for other names.
* **`Placed` and `LinkedFrom`** take the common bases `commons`. Its
  domain is exactly the names with a common resolution, one base each, a
  multiple of the largest alignment. The layout premise is stated over
  the generated common pieces (section 4) and the input pieces together,
  in `linkWith`'s order: pairwise `Apart`, each with `p.hi ≤ 2 ^ 47`. So
  a common at `2 ^ 47 − 4` of 8 bytes and alignment 4, or two common allocations of distinct names at one base (or two base
  entries for one name),
  fail `Placed`, so they are outside the totality guarantee; called on
  them directly, `linkWith` refuses them too (`tooHigh`, the layout's
  overlap, and `commonBase` respectively). `Link.linkWith` takes `commons` too.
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

/-- The linked units under the rule of section 10: `srcOf`, with each
common definition of a name some unit also defines strongly, by a
strong external definition of the same linked symbol (a `static int x
= 7;` elsewhere does not shadow it, C17 6.2.2p2-3), rewritten to a
declaration of it (`C.Linked.dropShadowedCommons`: `status :=
.declaration` and `common := false`, type and alignment kept, so
`WF.commons` does not see it, and marked retained, as `overrideCommons`
does, so `C.unitSyms` keeps it in its original position and block
numbering is unchanged). This is a rewrite of the linked source
only; each unit's object still carries its common request (the link
preempts it). `srcOf`, the shared `objDefs` and `WF.oneDef` are
unchanged, so the attribute semantics (`openInitA` over `Resolves`) is
unchanged too. -/
def srcJ (T : Target) (units : List (Opts × Ast.Program)) : C.Linked :=
  (srcOf T units).dropShadowedCommons

/-- The units as the link resolves them: `srcJ`, with each common
definition of an overridden name rewritten to a retained declaration
(`C.Linked.overrideCommons`, a direct rewrite, not the attribute
semantics' `Resolves`). -/
def srcAt (T : Target) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : C.Linked :=
  (srcJ T units).overrideCommons (overriddenCommons units foreign)

-- RefinesAt, for example:
  LinkedFrom compile units bases commons foreign envRet L prof → (srcAt T units foreign).WF →
  let F := Open.ifaceOf (srcAt T units foreign) tags
  Open.LinkLoaded L st F s₀ prof → …
  ∃ c₀, ImageStart T units (srcAt T units foreign) L s₀ c₀ ∧
    RefinesBy (abiRel …) (Open.lts (Open.image L st F)) (Open.init s₀) (C.openLTS (srcAt T units foreign) E) c₀
```

* **One interface.** Both computations use `srcAt`, not the raw
  units. The interface `F = Open.ifaceOf (srcAt …) tags` feeds
  `Open.LinkLoaded` (`objsFit`, `declsFit`, `volsFit`), `abiRel`'s
  ranges and the checker's calls alike. `ImageStart`'s placement pins
  (`pin`) enumerate `srcAt`'s statics (a unit-local `static int y`
  included, which has no `F.objs` entry), name them with the original
  units' tags and look their addresses up in `L`. A common that a foreign strong definition
  provides is then an object of the environment in `F.objs`, with the
  source's size; its alignment comes from `F.objs` and `F.objAligns`
  together (an unused aligned `extern int a[];` contributes only to the
  latter). `declsFit` checks its foreign piece, and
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

  Its initial bytes are the loaded ones: `ImageMem` imports `x`'s bytes,
  within the representations `C.EnvBytes` admits. When a foreign `int
  *p = &x;` is also an environment object of the interface, `ImageMem`
  imports `p`'s bytes too, as integers, and the existing `C.Mem.Cand`
  rule reconstructs the pointer when the source reads `p` (details:
  #1076). The rewrite is a
  plain function of `C.Linked`, not `C.Linked.Resolves`: it does not
  bring the attribute semantics' checks (`ResolveOK.ldRefs` and the
  rest) to units that only have commons.
* **The refinement statements take `(srcAt T units foreign).WF`**, the
  well-formedness of the source they read, not of `srcOf` or `srcJ`. No
  preservation lemma is claimed: the premise is checked. The rewrite
  does not always preserve `WF`: if any unit retains a
  *used* explicitly hidden declaration of an overridden name (the common
  itself declared with `visibility("hidden")`, or another unit's `extern int x
  __attribute__((visibility("hidden")));`), no unit defines it after the
  rewrite, and `WF.visDef` refuses it. Those links are outside the
  statements; the image check refuses them (a completeness limit,
  section 6; the checker's gate: #1076). A common hidden only by
  `-fvisibility=hidden` stays in `C.Linked` and is rewritten as any
  other, but the option supplies no source visibility attribute for
  `WF.visDef` to read (it is a code-generation option); its output
  visibility is the ELF visibility check's (section 6). The
  totality statement needs no such premise.
* **The startup reading of the intermediate program.** The linked IR
  applies the same rewrites as `srcAt`, and PR 4 proves that lowering
  commutes with them (settled item 11; spec: #1077).
* **A common that resolves to common storage** is the units' one object
  when some unit has a common definition of it: zero-filled, with the
  source's size and alignment (`InitBlock.objUnit`). The allocation may
  be larger, when a foreign common requests more. The link then splits
  it (section 4): the source's extent is our piece, and the tail is a
  foreign opaque piece. The tail is in the footprint, and it is not an
  interface object, so it is not in `Open.image.visible`: the
  environment may change it without listing the change (`Private`,
  `Scribble`), as any foreign storage outside the interface. That is
  sound, because the source's object ends at the source's size: a C
  access past it is undefined (C17 6.5.6p7-8, 6.5.3.2p4), so no source
  behaviour reads the tail through `x`. The design keeps the invariant
  that a split tail is outside all interface visibility, and a guard
  enforces it: the refinement loader premise (`Open.LinkLoaded`,
  `declsFit`) requires every interface extent, a source extent or a
  visible range from another symbol's recorded size, to be disjoint from
  every split tail. A split tail is `L.commonTails`, recorded by
  `linkWith`: the foreign suffix of an allocation whose nonforeign
  prefix is nonempty (a foreign-only common's allocation is not a tail).
  (The motivating case and its tests: #1076.)
* **A foreign-only common** (common storage wins with only foreign
  requests; a foreign `.comm x` beside our `int x = 7;` has no
  allocation): its whole allocation is a foreign piece, and when our units
  declare and retain the name it is an environment object of the source
  interface. So
  `declsFit` finds it in a foreign piece, as for any environment object.
* **The attribute semantics** (`LinkAttrs`, `ResolveOK.envStrong`) is
  unchanged: it is not the refinement statements' source.
* **Unit tags stay with the units.** `ImageStart`, `ImageMem`, their
  pins and `SafeAt`'s premise and initial states take the original
  `units` beside the linked source they read (`srcAt …`): `imageLabel`
  names a unit's local and anonymous statics by that unit's tag (two
  units' `static int y` are `u1.y` and `u2.y`), and `C.Linked` carries
  no tags. The rewrites keep each unit's index, so `units[u].1.unitTag` is
  the tag of `srcAt`'s unit `u`.
* `ImageMem` and `ImageStart` read `imageLabel`'s address from `L.addr`,
  which a successful `linkWith` resolution and layout make the resolved
  one, for any `LinkedFrom` witness. (`SymbolValue` records the same fact
  in totality.)

The statement PR gives the exact text of these three statements with the
totality text.

## 4. The object and link models

### Definitions get a form

`Link.SymDef` gets `form : SymDef.Form`, either `regular` or `common
(align : Nat)`. A common definition is valid (`SymDef.commonValid c
d`) only when it is an object (`func = false`; `SymDef.func` defaults to
`true`, so a common must set it), not weak, has a positive size and a
positive power-of-two alignment, and its component `c` has no label of
its name. `LinkError.badCommon name` refuses any other, foreign or ours.
GNU `as` and `ld` accept `.comm x,0,8`, which the model refuses (a
completeness limit; no object of the admitted C17 slice has size zero,
6.2.6.1p2, 6.7.6.2p1; GNU zero-length arrays are a separate extension). `SymDef.common` (#1054)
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
  object, with `d.size = size`. That no model section has a label of it
  is a separate predicate (`Object.noCommonLabel`), so the form
  correspondence can be tested on its own.
* A `regular` definition is as today (`atLabel`).
* `globals` and `syms` cover both forms. So the model's definitions are
  exactly the program's non-local defined symbols, global commons
  included.
* A *local* `.comm` (`.local` then `.comm`) stays refused: the assembler
  allocates it in the object's own `.bss`, outside the model's items.

Tests (`ObjModelsTests`, the fixture repairs and the mutant): #1075.

### `Link.linkWith`: the link with commons

* **`defNotLabel`** exempts `common` definitions, ours and foreign: they
  name no label of their component.
* **Resolution** is `Linked.resolution : Label → Option Resolution`, the
  `expectedResolution` of the components' contributions, for every name
  some component defines or refers to.
  * Erasure is per component and name. A component whose regular row
    of `n` is the winner (`L.providerDef n`) keeps its one label of `n`,
    whatever its other rows of `n` (a losing weak `x` beside the winning
    strong `x` in one component shares that label, section 6); a
    component all of whose regular rows of `n` lose has its label of `n`
    blanked, as today (regressions, the weak row on either side of the
    strong one: #1075).
  * A common request names no label, so nothing is erased for it.
* **`multiplyDefined`** is unchanged: two strong regular definitions.
  Unequal common requests merge.
* **Every common definition is validated** by `commonValid`, the
  preempted and merged ones included, so `badCommon` does not depend on which definition wins.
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
      label `n`. When `o > 0` it is a *split tail*, listed in
      `Linked.commonTails`; a wholly foreign allocation is not one.

    So the bytes past the source's extent, and a foreign-only common's
    storage, are the environment's. The layout checks (`Apart`,
    `tooHigh`) cover these pieces like any other.
* **`Linked.owner`** keeps, for each placed piece, the index of the
  component it came from (`none` for the linker's common pieces), in the
  model's link order: our units first, then the foreign components. The
  realiser reads a regular provider's piece through it. Units-first
  order gives the real link's weak resolution for source units, because
  they have no weak definition (the intake refuses `weak`), and the
  foreign components keep their relative order. A registered fixture
  with a weak definition (`weakCall`) is checked by the existing
  `weakTies` rule, as today.
* **RELRO ranges across foreign owners.** `linkWith`'s
  `relroCandidates` keeps only nonempty ranges, and drops a nonempty
  candidate only when it meets a *nonforeign* piece of another component, or a nonforeign common piece
  of the link (`L.commonPieces`, `owner = none`; an unreferenced `const`
  common has no `Component.writable` row, so `relroKept` alone would not
  protect it); pieces of other foreign components do not drop it (settled
  items 13, 14). How `relroKept` takes the candidate list, and the
  regressions: #1075. A direct reference of ours to a const provider
  inside RELRO stays refused (section 6).
* **`Linked.symbols`** gets, for each common allocation, the output
  symbol `{ name := n, weak := false, func := false, size := s }`.
  `LinkCheck`'s symbol comparison (which reads an allocated `STT_COMMON`
  final row as an object, section 8), the object-fit checks and
  `Open.footprint` read it like any other symbol. A sized strong regular winner
  that preempts common requests has its input size as its output row; an
  unsized strong regular winner over a common of ours is refused by the
  image check (section 6; `linkWith` itself does not refuse it); weak definitions are never assumed
  to behave like strong regular ones; GNU ld's actual rows are pinned by PR 2's
  probes, and the image check refuses a link whose row differs from the
  model's (settled items 14, 16; spec: #1068). The provider's input definition `L.providerDef n` is
  kept separately from the output row. `providerFits` is one pre-link
  predicate, `ProviderFits need d p`, on the winning input definition and
  its placed piece, which the realiser applies to `L.providerDef n` and
  the owner piece. The other winners' entries are as today.
* **`InitMem`.** Our common piece is nonforeign `.bss`, so
  `InitMem.zero` requires its loaded bytes to be zero, with no change.
  The tail keeps `InitMem.mapped`'s mapping requirement; its contents
  are foreign and opaque.

**Compatibility (PR 1).** The statements keep `Link.link` until PR 3.
`Link.link` keeps today's implementation, winner and error path
included (the provisional first-strong winner used to erase labels
while collecting `multiplyDefined`), reading every definition's form as
`regular`. `Link.linkWith` is a separate function. So `Link.link`
means exactly what it means today, complete error lists included, on
every input. In particular, a foreign component with a common-form
definition and a matching label links as today's link of the
corresponding regular-form input does, and the old totality theorem's
domain is unchanged. PR 3 moves the statements to `linkWith`.

The `linkWith []` transfer starts from a successful `Link.link … = .ok
L` and has two input-shape premises: no input has a common-form
definition, and every foreign component keeps each name it labels
more than once by a regular row (`DupLabelsKept`, PR 2: #1115; at most
one label of each name per foreign component implies it) (section 6; `Link.link` accepts two `x` labels in
a losing component, which erasure removes, and `linkWith` refuses them).
It preserves the listed projections, not the whole `Linked`: the
resolution, the addresses (`L.addr`), the placed pieces and their
owners, the exported names, `wfErrors`' verdict and the layout.
`linkWith` may keep a RELRO range that `Link.link` drops, by the settled
RELRO filter (settled items 13, 14), which changes the image's read-only
set (`Linked.toImage.readOnly`); so the loader and refinement premises
are established for the resulting `linkWith` image, not carried over
from `Link.link`'s. The two read-only sets are equal exactly when no
component's RELRO range meets a nonempty piece of another foreign
component (`RelroApartFromForeign`, PR 2: #1115); one foreign component and
none of our units carrying a range imply it. Without it they differ:
a range in one of our units (`LinkTests.relro_transfer_needs_nonforeign_empty`),
or a second foreign component whose piece sits inside the first's
range (`LinkTests.relro_transfer_needs_one_foreign`). The image check
always links our units with one foreign component, and our units carry
no range, so its verdicts meet the premise. Its consumers (PR 2's evidence
handoff, PR 3's statements) carry the label premise, which `ForeignFor`
states. The transfer's proof obligations and the compatibility tests:
#1075.

`LinkError.commonForeign` (#1054) and `ForeignFor.weakOfDefined` are
removed (section 6).

## 5. The PIE transfer

`PieTransfer` relates a link at one base to the link at a bias. The
transfer shifts the common bases with the component pieces: the bias
adds to each entry of `commons`. Every winning common alignment must
divide every admitted bias. The image's `biasAlign` (`Elf.lean`; for a PIE, its `loadAlign`) is the
modulus every admitted bias is a multiple of, so the enforced sufficient condition
is `biasAlign % a = 0` for each winning common alignment `a`, foreign
requests included. `biasAlignProblems` gets the common alignments and
refuses one that fails it. The resolution and
`SymbolValue` relations carry through the biased link. The rebased
witness also carries the generated common pieces and `L.commonTails`,
moved by the bias with the component pieces and the RELRO ranges, and
PR 1's transfer carries the layout, the tail coordinates and the
disjointness facts to the bias. PR 3 uses them to establish the
strengthened `declsFit` (section 3) at every admitted bias, as
`AtBias.fits` does for today's predicate: no interface extent or
recorded-size visible range meets a split tail in the rebased
coordinates. (Proofs and a nonzero-bias regression that tells the old
tail coordinates from the rebased ones: #1075, #1076.)

## 6. The refusals, each at its layer

| What fails | Layer | Mechanism |
|---|---|---|
| Two strong definitions of a name (ours, foreign, or one of each) | static resolution | `LinkError.multiplyDefined`, as today |
| An unresolved reference of ours (one in `Component.refs`, not resolved by its own component's labels) whose name has no input definition | static resolution | `LinkError.undefinedRef`, as today; a name with two strong definitions gives `multiplyDefined`, not `undefinedRef` (error computation: #1075) |
| An invalid common definition | static resolution | `LinkError.badCommon` (new) |
| A missing, duplicate or misaligned common base, or a base for a name with no common resolution (a regular winner, or no winner) | static resolution | `LinkError.commonBase` (new) |
| Incompatible C types of one name's declarations in our units | the source | `WF.sameObjType` (two object declarations), `WF.oneKind` (an object against a function), `WF.sameFunType` with `knrProto` (two function declarations); C17 6.2.7p2, 6.7.6.3p15; as today |
| Our units' declarations of one name with different known byte sizes (an incomplete declaration has none to compare), compatible types included | the source (a model restriction, a completeness limit under decision 72) | `WF.sameSize`, as today |
| Our units' commons of one name with different effective alignments, or a declaration whose effective alignment does not divide the definition's | the source (model restrictions on effective alignment, checked by divisibility; C17 6.7.5p8 governs the alignment specifiers, and lets a declaration omit one the definition has) | over `srcJ` (totality): `WF.commons` over the commons that survive its rewrite, and `alignDef` over every declaration against the definition (a strong definition aligned for both requests admits two differently aligned commons it shadows); over `srcAt` (refinement): after a foreign override both commons are declarations, and the loader checks the winning address against every source declaration's alignment (`declsFit`); as today |
| Two common definitions of one name in our units with a volatile part | the driver's link check, on the common entries that survive the rewrites (today's slice refuses volatile globals in any case) | `CLinkCheck.commonsOKB`, a completeness limit (#979), as today |
| An invalid foreign common definition, shadowed or not | the totality premise | `ForeignFor` form validity (new), the same predicate as `badCommon`'s |
| A foreign provider of the wrong kind (an allocated `STT_COMMON` row is an object, section 8), too small, misaligned, or read-only where the units may write | the totality premise; for refinement, the loader premise's `objsFit` (declared size against the symbol) and `declsFit` (source extent, alignment, kind, disjointness; it admits a `.rodata` piece), the static link's `readOnlyObject` (writability: a writable source extent meeting the `.rodata` hull) and the image check's RELRO rules, and, for an evidenced foreign override of one of our commons, the check of the need against the witnessed input extent (section 8) | `ForeignFor.providerFits` (new) |
| Two foreign providers whose need extents overlap | the totality premise; for refinement, `declsFit`'s disjointness | `ForeignFor.providersApart` (new) |
| A foreign override that leaves a used hidden declaration of ours with no definition | the refinement premise `(srcAt …).WF`; the image check's `wfCheck` on `srcAt` (section 8) | `WF.visDef`, as today (a completeness limit) |
| A foreign common whose name is in the compiler's label namespace (`u1.slot`) | the totality premise | `Reserved` (`Correctness.lean`), applied to every foreign definition's name, commons included |
| A common of ours, surviving the applicable rewrite, named by a linker-assigned symbol (`_edata`) | the source layer: `WF.commons` (`C.ldAssigned`) and `commonsOKB`, as today | `WF.commons`, unchanged (distinct from `Reserved`, which protects the compiler's synthetic labels) |
| A foreign strong definition of a name the units define strongly | the totality premise (over `srcJ`); for refinement (over `srcAt`), the image check's resolution | `ForeignFor.oneStrong`, widened to count the units' strong contributions |

* **Form validity.** One predicate, `SymDef.commonValid c d` (strong
  binding, `weak = false`; object, `func = false`; positive size;
  positive power-of-two alignment; no label of the name in component
  `c`), is what `linkWith`'s `badCommon` refuses and what `ForeignFor`
  requires of every common definition in every selected foreign
  component, checked before resolution, so preempted and merged ones are
  included. Our compiled components' commons satisfy it by construction
  (section 4), so `badCommon` is outside the theorem's domain only
  through a foreign premise.
* **`providerFits`** and `providersApart` are the premises limited to
  interface names; other names still get every other premise (form validity, `arity`, a
  valid base and the layout for a foreign `.comm scratch,8,8`). For each interface name `n` whose
  expected resolution is `regular ⟨j, n, nth⟩` with `j` foreign, that
  input definition (component `j`'s `nth` row of `n`) must:
  * be a function exactly when `need units n` is `code`;
  * have a surviving label of `n` in one of its pieces, which meets the
    need as `RealizesStorageOrCode` reads it (kind, interior address for
    code, extent, alignment, writability). The extent is the input
    definition's own `SymDef.size` and the room its piece has past the
    label, not the output symbol's `st_size`. For a sized regular input
    definition, the model's output row takes its size from it, and an
    accepted evidenced link has GNU ld's row agree (section 4); the
    premise is stated on the input so a client can discharge
    it before linking. A regular input definition whose row records a zero
    extent (no `.size`, or an explicit `.size x, 0`) cannot establish a
    positive storage need, so it fits none: GNU ld may
    give the output symbol the overridden common's size, which is not
    evidence of the provider's object.

  For each interface name `n` whose resolution is `commonStorage s a`,
  the largest request meets the need: `need units n = some (storage sz
  al _)` with `sz ≤ s` and `al ≤ a`, and not `code`. This covers a
  foreign-only common of a name the units only declare (`extern int
  a[8];` against a foreign `.comm a,4,4` is refused, and so is a foreign
  `.comm f` for a function `f`). A foreign common on a name outside the
  interface (`.comm scratch,8,8` in a member selected for `helper`) gets
  form validity, the namespace premise and the layout, and no fit.
* **`providersApart`.** The need extents (`[a, a + sz)`, section 3) of
  distinct interface names with foreign regular providers are disjoint.
  `ObjectsApart` needs it for foreign providers. Our own objects are
  apart by the compiler's layout within each section and the link's
  separation of pieces; the common allocations by the link's separation
  of pieces.
* **The compiler's label namespace.** The existing `Reserved` premise,
  that foreign labels avoid our units' synthetic names (`u1.slot` for a `static` of
  unit `u1`) is extended to every foreign definition's name, commons
  included, whether or not it is an interface name: a foreign `.comm
  u1.slot,4,4` makes a label of that name in the link.
* **`arity` and `hasArity`** keep their two guards, restated on the
  winner under the combined resolution: a winning foreign regular
  function with arity metadata is within the bound (`arity`), and a
  winning foreign function the source retains a reference to has
  metadata (`hasArity`); an unused foreign function with no metadata
  stays admitted. (Which references count, at each layer, and the
  regressions: #1076.)
* **The label premises** are restated on the labels that survive the
  *combined* resolution (`expectedResolution` over `inputContributions`),
  not on the foreign components alone. This covers `keptLabels`,
  `definedLabels`, `labelsNodup`, `labelsApart` and `envRetLabel`.
  `defLabels` is the exception: every regular input definition, losers
  included, names a label of its component, and commons name none: `linkWith`
  checks it before erasure (#1075), and the `ForeignFor` premise states
  it (#1076).
  * **Same-name rows share one label.** A foreign component has at most
    one label of each name, before erasure, so its several regular rows
    for one name (two weak ones, or a weak then a strong) all describe
    the symbol at that label (an object or a function); `linkWith` refuses a component with two
    labels of one name. The winning row's size is then checked at the
    one label, and erasure keeps or drops that label with the component.
    Inputs that need separate locations for one name in one component
    are refused (a completeness limit).
  * A foreign strong `x` that wins over our common keeps its label.
  * The common pieces' labels are distinct from every surviving foreign
    label and, for an `.exe` link (where `envRet` is used, as the
    current premise has it), from `envRet`.
* **The C side.** `C.Linked.WF.oneDef` refuses a strong definition plus
  a common one of a name in our units today (#950). ISO C makes such a
  program undefined (6.9p5), so this is a gap in implementing the
  selected GNU rule under decision 72 (#1038), not a place where we are
  less defined than ISO C. Under the row of section 10, the strong
  definition is the object and the commons are its declarations. Totality
  reads `srcJ` and refinement reads `srcAt` (section 3); both apply
  `dropShadowedCommons`, which rewrites those commons (shadowed by a
  strong external definition of the same symbol) to declarations in
  the linked source (`srcAt` also turns commons a foreign strong
  definition overrides into declarations of environment objects), so
  `WF.oneDef`, the shared `objDefs` and the attribute semantics stay as
  they are. Each unit has already contributed its `.comm` request
  (separate compilation), and the link preempts it. The emission PR
  closes #1038.

**Completeness limits** (refused though GNU ld accepts the link):
* an override leaving a used hidden declaration of ours with no
  definition: the refinement premise `(srcAt …).WF`, checked by the
  image check's `wfCheck`;
* a shared-object (`lib`) link with `ourCommonNames units` nonempty,
  and, in every profile, such a name in the dynamic symbol table
  (section 9);
* a direct reference of ours to a const provider of one of our common
  names inside a RELRO range (the RELRO regression: #1075), refused by the existing `dynamicProblemsWith` rule;
* an unsized strong regular definition preempting a common of ours (section 4;
  GNU ld accepts it, and the size it may inherit can depend on input
  order; the design refuses the unsized input in either case);
* a retained unit whose common allocation the map lists as discarded
  (its replay still contributes the name; accepting it would need a
  partial-unit `LinkedFrom`);
* a link in which the output visibility of one of our common names
  differs from the visibility our units give it, because a foreign
  symbol of the name is more restrictive (a losing hidden weak `x`, a
  hidden strong override, or only a hidden undefined reference; the gABI
  takes the most constraining visibility): in the executable probes GNU
  ld 2.41 emits `GLOBAL HIDDEN` in each case (a common-bearing `-shared`
  link is refused anyway, section 9), and
  `visProblems` keeps deriving the expected visibility from our units;
* a zero-size common (section 4);
* a foreign component with two labels of one name (same-name rows share
  one label, above);
* a common contributed by one of our objects in an image check that
  includes a registered `--unit` (no source to replay; section 8);
* two commons of one name in our units with a volatile part, surviving
  the rewrites (#979).

A lean-cc common linked with GCC's `.comm` of the same name now merges
when common storage wins, and both are preempted together by a strong
regular definition, subject to the admission checks above.

## 7. Archive extraction is an input

GNU ld's archive search adds a member when it defines a symbol that is
pending as a nonweak undefined symbol at that point, one introduced by
`-u x` or `--undefined` included. The GNU ld
2.41 probes show, for pending commons and the archive options:

* A pending common pulls a member giving a strong `STT_OBJECT` or
  `STT_NOTYPE` definition of the name, the latter even in `.text` or as
  an absolute symbol, and a strong `STT_TLS` one (which GNU ld then
  rejects as a TLS mismatch). These are probe cases: extraction alone
  establishes neither the provider's kind nor its storage, so the
  provider check (section 6) keeps the section-kind validation, and the
  theorem's selected-input premise carries the rest.
* It does not pull a member giving only a weak definition, another
  common, an `STT_FUNC` or an `STT_GNU_IFUNC` definition.
* An undefined weak reference alone pulls nothing.
* `--whole-archive` includes members regardless, and a group search can
  revisit archives.
* A member pulled for any name contributes every non-local definition
  it supplies, weak definitions included, to resolution (its local symbols do not enter it), less any
  evidenced discard.

The statements do not model this search. They quantify over the selected
inputs, `foreign`: whatever the search chose, in link order. The theorem
holds for every selection that satisfies `ForeignFor`, with no claim
about which one GNU ld makes. The image check (next section) observes
the selection.

## 8. The image check: the interface it must meet

The image check's evidence and mechanism (which linker outputs it reads,
and how it reconstructs the inputs) are PR 2's design (#1068), written
and reviewed with that PR against real GNU ld output (section 11). This
section fixes only what the statements need from it.

**What an accepted verdict establishes.** This is about the full
linked-image check's model verdict (`--loader-only`, which builds no
model link, is not in scope). Today an accepted image is the model link
of the checker's placed units and one opaque foreign component
reconstructed from the image. Any foreign model consistent
with the image serves the refinement statements: they hold for every
`LinkedFrom` witness. So for a name our units only declare, the opaque
reconstruction stays sound whatever form the foreign definition had
(the source reads it as an environment object either way, and `srcAt`
does not depend on it). Provenance is needed only where `srcAt` and the
split common pieces depend on it: the names to which a unit of ours
contributes a common, `ourCommonNames units`. That set comes from the
units (the replay), not from the reconstruction, so the reconstruction
cannot empty it.

**What the check establishes.** (For the repository's compiler: a
verdict witnesses the checker's own replay compiler, and the theorem
applies under the compiler and pin correspondence of IMAGE-CHECK.md's
handoff.) Every accepted full verdict whose units are all replayed from C or a frozen AST (each `--c-unit`, each
`--ast-record`, or each unit record the image carries) is a `linkWith`
verdict (`LinkedFrom`), the opaque path included, and has passed
`wfCheck` on `srcAt` (the premise `(srcAt …).WF`), whether or not
`ourCommonNames units` is empty. A verdict that
includes a registered `--unit` (a compiled fixture, with no source; a
mix skips the source interface and C link checks, as today) still uses
`linkWith`, and establishes the model link over its supplied components
and no source statement. Since `ourCommonNames` and `srcAt`
are source-relative, such an invocation is refused when any of our
objects contributes a common (section 6). When
`ourCommonNames units` is nonempty it also establishes, for each such
name, from one witnessed input selection: the model's contributions
are the link's effective static ones (preempted and merged requests
included; shared libraries are section 9's); the image's storage for
the name is the model's (the linker's common allocation, or the exact
input provider); and a foreign regular winner is sized and meets the
source's need on its input extent. `L.resolution n = expectedResolution
… n` over the model components' contributions then follows by
`linkWith`'s definition. `srcAt` (`overriddenCommons`) reads the
resolution over the AST contributions (`inputContributions`) instead,
and the handoff has no `(srcJ …).WF` (two commons of different
effective alignments can fail it and still be aligned declarations of
one foreign strong provider in `srcAt`). The bridge is a per-unit
contribution correspondence with no linked-source premise: a successful
compilation's object contributes, up to permutation, exactly
`sourceContributions` of its unit. PR 3's handoff is parameterised by
that correspondence and proves its instance for the compiler of that
time, which still refuses our commons; PR 4 supplies the common-aware
instance. With it the two resolutions are equal. A source-bearing accepted
verdict also establishes, on the same `srcAt` interface and
`LinkedFrom` witness, the file-side facts of the loader premise, the
strengthened `declsFit` included: no interface extent, a source extent
or a visible range from another symbol's recorded size, meets a split
tail (section 3). The evidence obligations above do not imply it (a
foreign `y` whose source extent ends at our `x` but whose recorded size
reaches into `x`'s tail), so the checker checks it, as it checks
`declsFit` today. `Open.LinkLoaded` itself, which also speaks of the
running state `s₀` (the unmapped guard, the mapped stack), then follows
under the existing runtime loader premises, as in today's handoff
(IMAGE-CHECK.md); the file verdict does not establish those.

**The handoff names the resolved source.** Today's certificate
identifies the ordered ASTs and profiles. With commons, the same frozen
units read as different sources in different links: a unit with `int
x;` and `main` returning `1 / (x + 1)` reads `x` as zero where common
storage wins (C17 6.9.2p2, 6.7.9p10), and as a foreign `x = -1` where a
sized foreign regular definition provides it, whose `srcAt` imports
that value and divides by zero (6.5.5p5). Both images can pass the same
AST and profile comparison. So the handoff checks that a source proof
(safety, startup) is about the same `srcAt` as the file verdict (the
same overridden names), or requires a proved transport to it; a proof
indexed by the raw source alone does not discharge the premise for a
link that overrides one of its commons. The identity is beside, not
instead of, the existing image-specific premises: two foreign winners
initialised to `0` and `-1` give the same overridden names and
different safety outcomes for execution from their (valid) initial
states, so a safety or startup proof also discharges
its premises for the verdict's `L`, loaded bytes and environment where
the statement uses them (PR 3; the paired regression,
identical frozen units under different resolutions: #1076). The evidence structure,
the input witness and its model-to-input association, the replay
checkability and partial-discard rules, and the tests are PR 2's spec
(#1068); the source-relative part is PR 3's (#1076).

**Attack claim: the opaque reconstruction is sound for objects our units
only declare.** Reviewers should try to break this. (A function our
units only declare is checked as today: `declsFit` requires code, so a
foreign `.comm f` is refused. For that to hold the final row's kind must
be read faithfully: the gABI keeps an allocated `STT_COMMON` symbol's
type, so the reader treats an allocated `STT_COMMON` row as an object,
and the checker infers a function kind from a contract only for an
`STT_NOTYPE` row; a `.comm f` assembled with `--elf-stt-common=yes` and
placed in executable memory is then refused on kind, not admitted as
code. The same reading applies to the output-row comparison (section 4)
and the wrong-kind refusal (section 6); the regression, executable
placement and the contract fixed while the symbol type varies: #1068.) An object name `n` our units only declare
and use (no unit defines it, strongly or as a common, so
`n ∉ ourCommonNames units` and it is not unit-owned) needs no
provenance. (A name some unit defines strongly, when no unit
contributes a common request to it, is also outside `ourCommonNames`,
but it is our own object, checked as today.) It needs
none whatever the foreign input that provides
it: a `.comm`, a regular `.bss` or `.data` object, or a merge of several.
The argument has three parts.
1. **Every witness serves.** The refinement statements hold for every
   `LinkedFrom compile units bases commons foreign envRet L prof`
   witness whose premises hold: in common, `(srcAt …).WF`,
   `Open.LinkLoaded` and `E.imageArea` covering the footprint;
   `NoStuckStatement` adds the intake, and `SafeAt` the safety premise. They do not ask that `foreign` be the inputs the real link
   read, only that `LinkedFrom`'s model-link equation hold for it and
   that the loader premise and the checker give the placement and
   memory correspondence with the image; foreign content stays
   opaque. A witness
   that is opaque for `n` (a reconstructed regular definition of `n` at
   the image's address and of the reader's modelled size, the final
   `st_size` except where the reader models one, as for `__dso_handle`)
   serves, while the
   evidence for `ourCommonNames` is retained in the same witness: a link
   with our split common `x` and a declare-only `y` reconstructs `y`
   opaquely and keeps `x`'s contributions.
2. **`srcAt` does not depend on the foreign form.** `overriddenCommons`
   reads only names to which some unit has a common definition, so
   `srcAt` is the same whether `n` was provided by a foreign common or a
   foreign regular definition. In both cases `n` is an environment
   object of the interface: a sized `F.objs` entry with the source's
   size, its alignment from `F.objs` and `F.objAligns` together (an
   unused aligned `extern int a[];` contributes to the latter). (A name with only incomplete declarations would
   be an `F.objAligns`-only entry, whose size `objsFit` does not check;
   its `Need` is `none`, and the slice refuses a used global of
   incomplete-only type, section 3.)
3. **The need is checked against the image, not against the lost
   request.** The source's need for `n` (its declared size and
   alignment, and writability) is checked against what the image itself
   shows, jointly by the loader premise's shape and placement checks and
   by the writability checks: `objsFit` lower-bounds the final symbol's
   modelled size (the reader's) by the declared size; `declsFit` places the *source extent*
   `[addr, addr + sz)` in a foreign piece and checks alignment (by
   divisibility), kind and separation (it admits read-only data pieces);
   and, for a writable declaration, `readOnlyObject` (a static-link
   error) and the RELRO rules (link filtering and image-check policy). A symbol
   row larger than the piece can pass both for a smaller declaration;
   what the source reads is its own extent, which `declsFit` places. The foreign common's requested alignment, which the
   final image does not record, is never needed: the source reads `n` at
   its address, and the address's own alignment is what is checked.

So the evidence is required only for `ourCommonNames units`, where
`srcAt` (which commons are overridden) and the split common pieces
depend on what the foreign inputs contributed: whether common storage
wins, and so whether our prefix exists, and how long the foreign tail
is (raising a foreign request from 4 to 16 beside our 4 leaves our
prefix 4 bytes and lengthens the tail).

**Refusal when the evidence is missing.** When `ourCommonNames units`
is nonempty and the check cannot establish this evidence, it refuses
the image. It never falls back to the single opaque foreign component
for such a link. In particular, it refuses:

* when it cannot identify the selected inputs uniquely, together with
  the relative order of the occurrences the evidence associates (the
  inputs it does not associate stay opaque, and the checked result
  must not depend on where they sit: PR 2 proves this by a
  permutation and interleaving lemma, #1068), or, for a name, a unique
  winning input row (a regular resolution) or
  one witnessed allocation with its contributing requests (common
  storage);
* when an input carrying one of our unit notes cannot be shown to be
  that unit's object (a partial link or LTO output in its place whose
  replayed symbol table does not correspond; a partial link that
  corresponds as a direct object does is admitted);
* when `wfCheck` fails on `srcAt` under the evidenced resolution
  (section 3: a used hidden declaration of an overridden name);
* when the binding of such a name could be dynamic (section 9).

The premises the check's verdict rests on (for a standalone check, that
its inputs correspond to the image) are TRUST.md premises, stated with
PR 2.

## 9. Premises made explicit (TRUST.md)

* **Opaque foreign code's static references.** A foreign component's
  own references to a name subject to global resolution resolve where
  the model's resolution says. (A foreign `static int x;` beside our
  external common `x` is a different object: its references bind within
  its unit, C17 6.2.2p2-3, `STB_LOCAL`.)
  The image check reads only our pieces' references, so this is part of
  the loader and environment premise, the existing trust in foreign
  pieces, now stated for data names too. The gABI's precedence rule does
  not give it for every accepted GNU option: `--wrap=x` can redirect a
  foreign object's undefined reference while ours agrees with the
  model.
* **Dynamic binding of our common names is refused.** A hosted PIE may
  resolve our commons statically while dynamically linking libc; what is
  limited is the dynamic binding of `ourCommonNames`, and those names in
  `lib` links. Static resolution and runtime binding have different
  evidence, so the first implementation's full model verdicts refuse every case
  in which the binding of one of those names would be dynamic (a driver
  link on a documented unchecked path, such as `-z lazy`, is not such a
  verdict), and a `lib` check with nonempty `ourCommonNames units` is
  refused unconditionally. The
  refusals are at the image-check and driver layer, not in
  `Link.linkWith`, whose static resolution of a `lib` link is the same as
  an executable's. They are keyed by name, for every name in
  `ourCommonNames units` (section 8), whatever the resolution: a common
  allocation (a split tail is part of it, not a resolution of its own)
  or a foreign regular winner. The name ban below applies to either; the
  COPY interval check also covers the tail.
  * In any profile, no such name may be in the dynamic symbol table, as
    a definition or an import. This excludes a shared object binding
    to `x` directly. A shared object's constructor can still write `x`
    through a pointer it gets otherwise (a foreign exported `int *p =
    &x;`), so the existing closed-start premise (TRUST.md) stays: startup
    and initialiser code preserve the visible initial bytes of the
    modelled image our units can see (our storage, and visible foreign
    objects, a common turned environment object included) through entry
    to `main`, by any route (TRUST.md; `Open.Scribble`). The loader's own relocation writes (a foreign `int *const x =
    &z;` relocated before `main`) are part of that modelled initial
    image, not such writes.
  * No `R_X86_64_COPY` relocation may name such a name, or overlap one
    of the model's common allocations (`L.commonPieces`; a declare-only
    foreign allocation is opaque, section 8). GNU ld 2.41 emits `R_X86_64_COPY x` for our
    default-visible `.comm x,4,4` with an instruction reference
    (`movl x(%rip), %eax`) when a shared object defines `x`, with no
    `COMMON` allocation, so a check keyed only to a common piece would
    miss it. (With only a writable `.data` word `.quad x`, or with no
    reference, it leaves `x` a dynamic import, `R_X86_64_64` in the
    first case, which the import refusal above catches. A hidden common
    is allocated statically.)
  * A name our units only declare, provided by a foreign common or a
    foreign regular definition, is a foreign object, and its dynamic
    binding is under today's rules for foreign objects.
  * A `lib` link with `ourCommonNames units` nonempty is refused,
    whatever the resolution (common storage or a regular winner),
    standalone check included. A default-visible data symbol of a shared
    object can be interposed by the executable, and stating that premise
    is a later PR's.
* **The assembler's `.comm`.** GNU `as` encodes a global `.comm n, s, a`
  (the form this design emits) as the `SHN_COMMON` symbol of section 2;
  a `.local` common is allocated in the input's `.bss` (section 4). This is the asm library's printer
  plus the assembler, trusted as every other directive is (TRUST.md,
  *Known weakness of the statements*).
* **The linker's `*(COMMON)` allocation** of our common names is
  checked (section 8), not trusted.
* **The image check's evidence** corresponds to the image, for a
  standalone check (section 8; the exact premise is PR 2's).

## 10. The C-SEMANTICS row

docs/C-SEMANTICS.md, *Common symbols* and the c17-164 row, are updated
in the emission PR. The row is *More defined than C17 (6.9p5, J.2;
J.5.11 describes the extension)*. It has two parts. The C part forbids treating a program as undefined on
account of the definition count under 6.9p5 when our C units give one
external object two or more external definitions, at least one of them
common and at most one strong regular. The ELF part is the link rule
beside it: common requests and at most one strong external ELF
definition (ours or foreign) provide one object, whether or not the C
count exceeds one (a C `int x;` beside a sized assembly `x` is one C
definition). The definitions counted:

* the common ones: compatible tentative definitions whose resolved
  `GlobalVar.common` is true (under `-fcommon`, or with the `common`
  attribute, which GCC honours under `-fno-common` too), with no
  initialiser in their units;
* at most one strong regular definition: in one of our units, an
  explicit initialiser or a tentative definition whose resolved `common`
  is false (zero-initialised, C17 6.9.2p2 and 6.7.9p10); in foreign
  code, a strong external ELF object definition meeting the premises of
  section 6 (a sized assembly object `x: .long 7` with `.size x,4`
  included).

One common `int x;` with one `int x = 7;` elsewhere is the principal
mixed case: two external definitions, the tentative one by C17 6.9.2p2
and the initialised one by 6.9.2p1, which 6.9p5 excludes. J.5.11
(informative) describes a multiple-definition extension; the selection
of the regular definition over the commons is GNU ld's rule, which this
project adopts.

These are one object:
* the strong regular definition's, with its initialisation, if there
  is one;
* otherwise the units' zero-filled object, of the source's size and
  alignment. A weak definition (`__attribute__((weak)) int x = 7;`,
  foreign) loses to a common, in either order (GNU ld; gABI: a global
  symbol takes precedence over a weak one), so `x` is 0.

For two C units (`int x;` in one, `int x = 7;` in another), ISO C makes
the program undefined because there is more than one external
definition (6.9p5, J.2). A foreign ELF provider may or may not represent a C
external definition (a GCC object from `int x = 7;` does, counted over
the whole C program under 6.9p5 and 6.9.2p1-2; a sized assembly `x`
does not), and the ELF row alone cannot tell which; either way the ELF
rule applies: one strong external ELF definition beside common requests
provides the object. Exactly one C external definition of the name
satisfies 6.9p5's count and needs no C definition-count exception
(the ELF rule can still govern the link); its declarations
must still be compatible (6.2.7p2) and meet 6.7.5p8.

When common storage wins, the storage the linker allocates, at the
largest size and alignment requested (GNU ld's rule, not J.5.11's), may be larger than the C object.
Incompatible declarations among our units stay refused (6.2.7p2,
`WF.sameObjType`), and so do the model restrictions of section 6. A
foreign definition's C type is not checked: our `int x;` against a GCC
`unsigned int x = 7;` passes the model's and the loader's checks (kind,
size, alignment, writability), and its compatibility is the foreign
code's obligation, as for any foreign object today.

The implementation PRs also update the prose that would contradict the
new behaviour, each entry with the PR named (the emission PR where none
is):
* the intake;
* the `envStrong` refusal table (C-SEMANTICS.md, *Linkage attributes*),
  qualified to say which source entry point each row describes: the
  attribute semantics (`ResolveOK`, unchanged) or the statements'
  `srcAt`;
* the c17-164 profile index entry, for the mixed case;
* C-SEMANTICS.md's old plan to refuse foreign storage for a common and
  its later statement that the intake refuses every common (both
  contradicted by a supported `common`-attribute link);
* C-SEMANTICS.md's *Tentative definitions* paragraph on two defining
  units, qualified as describing the raw `Linked.WF`, with a pointer to
  the `srcJ` entry point;
* LINKING.md's backlog entry listing `.comm` as future work;
* TRUST.md's loader baseline (its `Object.Models` description changes
  with PR 1, and its totality contract and *Known weakness* text with
  PR 3);
* TARGET-SEMANTICS.md's object-model description, and its restriction
  that the link model has no common symbols (kept for `Link.link`,
  lifted for `linkWith`, with PR 1), and its loader-premise description,
  for the new tail-disjointness rule (an interface symbol whose recorded
  size reaches a split tail is refused even if its source-sized range
  fits; with PR 3); and its symbol-kind paragraph, which says a
  section-backed `STT_COMMON` row can be made a function by a contract:
  contract-based inference is then limited to `STT_NOTYPE` (with PR
  2);
* IMAGE-CHECK.md's handoff section, which says a successful check always
  compares compiled bytes: a common-only replay passes through
  contribution evidence with no compiled bytes, and the common bases
  enter `LinkedFrom` (with PR 2 and PR 3); and the other descriptions of
  a unit with no compiled code or data as leaving nothing to check
  (DRIVER.md, the explicit `--c-unit` path and `-fvcc-require-image-check`
  included; LINKING.md; TRUST.md), which gain the kept common-only unit
  as a third case (with PR 2);
* DRIVER.md's *Lean's Lake* standalone-link guarantee (checks for GNU
  ld and lld outputs), qualified by the evidence requirement for units
  that contribute commons, so an otherwise checkable lld image may be
  refused (with PR 2);
* TRACKER.md's `common` unblocker row and summary, which point to the
  `driver.option` refusal of `-fcommon`, and tests/MANIFEST's WinQuake
  entry, which names that refusal as the blocker (with PR 5);
* C-SEMANTICS.md's placement-attribute paragraph that says the intake
  refuses the resulting commons, and its visibility discussion that
  says the intake refuses commons and points to `LinkEnv.overrides`
  (which then describes the attribute semantics only);
* CODE-MODELS.md's D5 discussion and TRUST.md's loader description of
  RELRO ranges: the `linkWith` rule beside `Link.link`'s (with PR 1);
* `Driver/PlacementAttr.lean`'s introductory claim that `[slice.global]`
  refuses a resulting common (with PR 4, which admits `int x
  __attribute__((common));`);
* `Driver/PlacementAttr.lean`'s description of `-fno-common` as the only
  accepted mode, and its explanation of why a dropped pointer-declarator
  `nocommon` matters, extended to default commons under `-fcommon`
  (with PR 5);
* DRIVER.md's rejected-option table (which lists `-fcommon`) and its
  accepted-option table (`-fno-common`), the option lists of the
  `--check-image … --c-unit` and `--emit-c-unit` commands, and
  C-SEMANTICS.md's *Common
  attribute* entry and placement-attribute explanation, which state the
  "only `-fno-common`" restriction (all with PR 5).

## 11. Implementation PRs, and #1054 and #1055

Each PR's implementation spec and its tests are in its tracking issue,
reviewed under that PR's code rounds against real code: PR 1 #1075, PR 2
#1068, PR 3 #1076, PR 4 #1077, PR 5 #1055 (settled items 15, 19).

1. **Link and object model** (TRUSTED; no statement text; #1075). It
   covers `SymDef.form`, `commonValid` and `badCommon`;
   `Component.contributions`; `Linked.resolution`, `commonPieces`, the
   output symbols and `commonBase`; the exact `Object.Models`
   correspondence; `Link.linkWith` beside an unchanged `Link.link`
   (section 4, *Compatibility*), so the statement texts are unchanged;
   the PIE transfer; TRUST.md's `Object.Models` and RELRO descriptions.
   Existing theorems' statements are preserved; proofs that unfold
   `Link.link` or the old `Object.Models` (`Main/LinkOk.lean` among
   them) are adapted, and the statement-dependency goldens change.

   **Trusted-change summary.** The TRUSTED changes (each one's tests are
   in #1075):
   * `SymDef.form`, `commonValid`, `badCommon`;
   * `Linked.resolution` and `expectedResolution`, with the winning-row
     resolver (`L.providerDef`, which is the row `expectedResolution`
     names);
   * `linkWith`'s common bases, split pieces, `commonTails` and output
     symbols, and its error computation (absence versus conflict);
   * `linkWith`'s arity guards and surviving-label checks on the combined
     winner, its definition-label guard on every regular input
     definition, losers included, and its pre-erasure guard of at most
     one label of each name per foreign component (regressions: #1075);
   * the exact `Object.Models` correspondence;
   * `Link.link` unchanged, and the `linkWith []` transfer from it, under
     its premises (section 4);
   * **`linkWith`'s RELRO candidate filter** (`relroCandidates`;
     settled items 13, 14): a nonempty candidate is dropped only when it
     meets another component's nonforeign piece or a nonforeign common piece,
     and the later `relroKept` filter keeps its separate writable-extent
     rule; `Link.link`'s results unchanged;
     tested by the two-GCC-object PIE regression and an unreferenced
     `const` common under a foreign range;
   * the PIE transfer of common bases, common pieces and split tails
     (section 5; PR 3 uses it for the strengthened `declsFit`).
2. **Image check** (TRUSTED tooling; #1068). Its own design section,
   reviewed with full rounds against real GNU ld output; establishing the
   evidence of section 8 over the checker's placed units and `linkWith`,
   refusing whenever it cannot; the refusals of section 9.
   **Named obligation (settled E of PR 1):** PR 1's callers pass `[]` to
   `biasAlignProblems`; PR 2 passes the foreign common alignments it
   learns from the inputs, so section 5's `biasAlign % a = 0` check
   covers foreign requests. This is safe in between because no theorem
   reads `linkWith` until PR 3 and the compiler emits no common until
   PR 4.
   **Named obligation (PR 1 P3-9, coordinator-confirmed):** one
   resolution pass; `linkWith` no worse than O(n log n) in a component's
   definitions, or measured on the largest corpus link. PR 1's
   `linkWith` recomputes row identities and contributions inside
   per-name loops (cubic in a component's distinct definitions); the
   cost matters once the checker runs `linkWith` on real files. PR 2
   cannot reach its stop round without it.
   The reader and parsing can be developed beside PR 1; integration
   merges after it. Test obligations: #1068.
3. **Statement** (Kim reviews the text; needs PRs 1 and 2; #1076). The
   new `TotalStatement`; `ForeignFor` (`providerFits`, `providersApart`,
   `commonValid`, `Reserved` over every foreign name, `arity` and
   `hasArity` on the combined winner, the widened `oneStrong`, the
   combined-resolution label premises, no `weakOfDefined`); `Placed`
   and `LinkedFrom` with `commons`; `srcJ`, `srcAt`, and the refinement
   statements over `srcAt` with the premise `(srcAt …).WF`; the
   connection of PR 2's evidence to `LinkedFrom`, naming the resolved
   source `srcAt` that a consumer's proof must match (section 8), with
   the strengthened
   `declsFit` on `srcAt` and the handoff parameterised by the per-unit
   contribution correspondence, with its instance for the
   common-refusing compiler (section 8); the source gates
   replaced by `wfCheck` on `srcAt`; the totality proof
   for links without our commons; the source-relative part of the image
   check; TRUST.md's totality and *Known weakness* text; the goldens.
   Test obligations (over ASTs and premises): #1076.
4. **Emission and the J.5.11 source rule** (needs PRs 1, 2 and 3, and
   must not merge before PR 2;
   #1077). `.comm` for common entries, kept beside another unit's
   strong definition (closes #1038); the linked IR's rewrites and the
   commuting proof; `const` writability from the type; the C-SEMANTICS
   row and the prose of section 10; the proofs with commons; the goldens
   with the intake lift. New: the common-aware instance of the per-unit
   contribution correspondence of section 8 (no linked-source premise).
   Carried from #1054: the intake lift, `Lc.Global.common`, the C-side
   tests (`common_strong_refused` stays
   as the raw-entry guard). A `const` common definition is refused
   (`lower.const-common`, `Lower.constCommonCheck`, docs/COMPLETENESS.md):
   without the refusal its lowered read-only flag would be a
   declaration's (the admitted, non-`const` commons lower writable),
   while the startup
   block of the symbol's definition (which may be a compatible `const`
   definition in a writable section) may be one the model lets a store
   change (`C.Block.WritableAt`); the intake lift
   (stage 4c-3) moved the refusal into `Slice.checkGlobal`
   (`slice.const-common`) when it removed the blanket refusal of the
   common bit (formerly under `slice.global`), the lowering's
   check kept as a guard. Stage 4c-3 also refuses, in the linked-image
   check, a foreign regular definition that wins one of our common names
   (`ImageCommons.overrideProblems`, docs/COMPLETENESS.md). Not carried: the weak-`.bss` emission,
   `SymDef.common`, `commonForeign`, the #1054 `globalKind` rule, the
   option (a) commit 7b7a23d51. Test obligations: #1077.
5. **Driver** (#1055, restacked onto PR 4). The flags as frontend
   options in `cppArgs`, refused when forwarded, and accepted by the two
   explicit replay entry points, which filter options before
   `Driver.parse` (`--check-image … --c-unit`, through `frontendArg`, and
   `--emit-c-unit`), so a unit compiled with `-fcommon` is replayed with
   the same definition form (the explicit `--c-unit` option set applies
   to all C inputs; a link mixing `-fcommon` and `-fno-common` units is
   replayed from per-unit recorded options); the tracker's `driver.option` rule for `-fcommon` removed, and the `common` unblocker kept for the refusal of a `const` common definition (`slice.const-common`) alone. Test obligations: #1055.

**#1054** is closed as superseded by this design; its branch `q7-comm`
is kept at d3f6f1bd3 for PR 4 to reuse (the material carried from it,
above). **#1055** stays a draft until it is restacked onto PR 4.
