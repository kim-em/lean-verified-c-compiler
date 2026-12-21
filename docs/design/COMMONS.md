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
  When common storage wins (no strong definition), the commons get one
  allocation, at the maximum requested size and the maximum requested
  alignment, which may come from different inputs. A strong winner
  supplies its own storage instead.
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
  interface name, data included: which input provides it (a regular
  provider, or the merged allocation of the commons), what the
  source requires of it, at what address, and that the symbol's value
  there is what every modelled reference uses. Opaque foreign code's
  references are a premise; dynamic binding is refused for the names
  our units contribute a common to, a foreign regular winner included,
  and follows the existing rules for other names (section 9).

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
    which applies GCC's flag and attribute rules, `nocommon` included.
    The placement follows the unit's tentative definitions; an `extern`
    declaration does not change the common-selection flag, though it can
    change the composite type and so the request's size (`int x[];
    extern int x[3];` gives GCC 11.5's `.comm x,12,8`; C17 6.2.7p3-4,
    6.9.2p2), and GCC 11.5 emits a common for
    `int x __attribute__((nocommon)); int x;` under `-fcommon`
    (conflicting-attribute diagnostics are a separate matter). PR 4 tests
    the frontend's decision against GCC 11.5 on these orders. The
    admitted slice already excludes weak, TLS and named-section
    definitions.
  * The symbol is `STB_GLOBAL` and, in GNU `as`'s default encoding,
    `STT_OBJECT` (`--elf-stt-common=yes` gives `STT_COMMON`), with `st_shndx =
    SHN_COMMON` (a reserved index: no input section holds it),
    `st_size = size` and `st_value = align`. The input has no allocated
    bytes for it.
* **Everything else is ordinary.**
  * A full definition of external linkage, `int x = 0;` included, is an
    ordinary `STB_GLOBAL`
    definition in `.rodata`, `.data` or `.bss` (`globalKind`).
  * So is a tentative definition whose resolved `GlobalVar.common` is
    false (under `-fno-common` without the `common` attribute, or with
    `nocommon`; GCC emits `.comm` for `int x __attribute__((common));`
    even under `-fno-common`).
  * A declaration (`extern int x;`) contributes no storage.
  * An object of internal linkage stays a local definition of its unit.
* **`size` and `align`.** These are the object's size and alignment as
  the frontend's layout gives them (`GlobalVar.align`). The alignment is
  a power of two (C17 6.2.8); the size is positive but need not be one
  (lean-cc will emit `.comm x,12,4` for `int x[3]`, its frontend layout;
  GCC 11.5 emits `.comm x,12,8`, a stronger alignment it chooses). An incomplete array type completed by 6.9.2p2 has
  one element (C17 6.9.2 Example 2). An object occupies one or more
  bytes (6.2.6.1p2) and an array bound is positive (6.7.6.2p1), so
  `size > 0`.
* **A `const` common.** GNU ld's default script allocates `*(COMMON)`
  in `.bss`; a script may name another writable `SHT_NOBITS` output
  section, which the repository classifies as `.bss` by kind, not by
  name. So a `const` common is emitted as `.comm` all the same, as GCC
  does. Its read-only-ness is the source's, not the image's: assigning
  to `x` directly violates the modifiable-lvalue constraint (C17
  6.5.16p2), and writing it through an unqualified lvalue after a cast
  is undefined (6.7.3p7). When common storage wins, it is writable
  `.bss` at run time; a strong `const int x = 7;` winner supplies
  `.rodata` instead. The object's writability metadata
  (`Component.writable`, which the RELRO and `readOnlyObject` checks
  read) and the lowered global's `Lc.Global.readOnly` are derived from
  the C type, not from the `.bss` placement: a `const` common is not a
  writable row, and is `readOnly` in the IR (today `Lower.global` gives
  an uninitialised tentative `const` `readOnly = false`; PR 4 changes
  that, so the linked-IR rewrite to a declaration does not flip it, and
  tests the field). So a strong `const int x = 7;`
  in `.rodata`, ours or foreign, can provide it (its need is
  `storage … false`) without `readOnlyObject`.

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
`overrideCommons`). The rewrites rely on the invariant `common →
isCommonDef` on *every* global entry, declarations included: an unused
`extern int x;` entry with `common := true` would otherwise reach
`WF.commons` through `objDecls` beside another unit's definition, and
neither rewrite would clear it. The frontend's `WellTyped` judgment
gives it (`GlobalWT.common`: tentative, external; `GlobalWT.initIsDef`:
no initialiser on a tentative entry); the intake (`Slice`), which is
formulated independently and checks definitions and referenced
declarations only through `checkGlobal`, gets its own check over every
global entry. Declarations contribute nothing. -/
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

/-- An input definition: the component, by its index in link order, the
name it defines, and the row of `Component.defs` (a component may carry
several rows for one name, two weak ones or a weak then a strong, and
the first row of the winning form wins, as `winner` picks it). One
resolver, `Link.winningDef cs n`, selects the exact row; `providerFits`,
`L.providerDef` and the arity premises all read it. -/
structure InputDefId where
  comp : Nat
  name : Label
  row : Nat

inductive Resolution
  /-- The definition `provider` (the unique strong one, or the first weak
  one) supplies the storage or code. -/
  | regular (provider : InputDefId)
  /-- The linker allocates one object for the commons of the name, of
  the largest size and the largest alignment requested; the ELF
  allocation is zero-filled (`SHT_NOBITS`). Which of its bytes the
  model's loader premise constrains is separate: `InitMem.zero` covers
  our nonforeign prefix, and a foreign tail's bytes are opaque
  (section 4). -/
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
units (`C.Linked.syms` with no unit), data included: a name some unit
defines, or declares and retains (uses). An unused declaration from a
header is not one. -/
def interfaceNames (units : List (Opts × Ast.Program)) : List Label

/-- `L` realises resolution `r` of `n`, meeting need `k`, at address `a`.
* Under `regular ⟨j, n⟩`, the definition of `n` of component `j` is the
  label of `n` in one of component `j`'s pieces of `L`, at `a`. Its
  input definition is `L.providerDef n` (`linkWith` records the winning
  input `SymDef` for each regular resolution), so the realiser reads the
  input size, which the output symbol row (`Linked.symbols`) does not
  determine. The need is met there:
  * for `code`, the piece is `.text` and `p.base ≤ a < p.hi`;
  * for `storage sz al w`, `a % al = 0`; the provider's own object, of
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
excluded), are pairwise disjoint. So no two objects of the source share
storage. The extent is the source's, not the provider's: a foreign `x`
of input size 8 with `y` four bytes in is apart from `y` for two `int`
declarations, and C reads no further; for an 8-byte `x` declaration it
is not. -/
def ObjectsApart (L : Link.Linked) (need : Label → Option Need) (names : List Label) : Prop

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
  symbol now has a promised provider, a met need and a value, which
  nothing promised before.
  * The need is the source's, not the provider's own claim. An
    undersized object of ours (`st_size = 1` for `int counter = 7;`)
    fails `RealizesStorageOrCode`, and so does an undersized foreign
    provider or common. Two interface objects whose need extents overlap
    fail `ObjectsApart` (a foreign label inside a foreign object's
    larger extent, apart from the source's extents, does not). With the need, this closes #255 for interface
    objects.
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
  a common at `2 ^ 47 − 4` of 8 bytes and alignment 4, or two commons at one address,
  fail `Placed`, so they are outside the totality guarantee; called on
  them directly, `linkWith` refuses them too (`tooHigh`, overlap). `Link.linkWith` takes `commons` too.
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
common definition of a name some unit also defines strongly rewritten to
a declaration of it (`C.Linked.dropShadowedCommons`: `status :=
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

  Its initial bytes are the loaded ones: `ImageMem` records them as
  `.int` bytes, which meets `C.EnvBytes`, and a load of a foreign `int *p
  = &x;` reconstructs its provenance from the candidate blocks, of which
  the retained `x` is one. A foreign pointer object initialised to a
  foreign private static keeps the existing startup-provenance
  restriction (`Correctness.lean`). The rewrite is a
  plain function of `C.Linked`, not `C.Linked.Resolves`: it does not
  bring the attribute semantics' checks (`ResolveOK.ldRefs` and the
  rest) to units that only have commons.
* **The refinement statements take `(srcAt T units foreign).WF`**, the
  well-formedness of the source they read, not of `srcOf` or `srcJ`. No
  preservation lemma is claimed: the premise is checked. The rewrite
  does not always preserve `WF`: if any unit retains a
  *used* hidden declaration of an overridden name (the common itself
  hidden, or another unit's `extern int x
  __attribute__((visibility("hidden")));`), no unit defines it after the
  rewrite, and `WF.visDef` refuses it. (An unused hidden common
  rewritten to a retained declaration is not a used one.) Those links
  are outside the statements; the image check runs the sound `wfCheck`
  (`Driver/CLinkCheck.lean`) on `srcAt` with the evidenced resolution
  and refuses when it fails (section 8). This is a policy refusal and a
  completeness limit: GNU ld accepts the link, making the winner hidden.
  The totality statement needs no such premise: the link succeeds
  either way.
* **The startup reading of the intermediate program.** The proofs reach
  `srcAt` through the linked IR, whose storage owner and initialiser
  must come from the same resolution. Each unit's lowered global keeps
  its own contribution (`Lc.Global.common` on a common unit definition;
  its zero initialiser is the unit's, as today). The linked IR applies
  the same two rewrites as `srcAt`, over its globals: a common global of
  a name with a strong definition of ours, or of an overridden name, is
  a declaration (its initialiser dropped), kept at its position in
  `Unit.syms`, so `Lc.syms` and `srcAt`'s symbol order agree and the
  bridge's block identities match; an overridden name is
  environment-owned, so its initial bytes are the loaded ones; and for a
  common resolution the units' common globals are one object with the
  first one's zero initialiser. The emission PR proves that lowering
  commutes with the rewrites, so the startup bridge reads one object
  per name, owned and initialised as `srcAt` says.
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
  Without the guard, a foreign empty `.bss` piece labelled `y` at the
  tail's start would let `declsFit` place our `extern int y;` in the
  tail, and `y`'s symbol row would then put its recorded extent in
  `Open.image.visible`: the tail would become partly visible, which the
  design rules out. The guard prevents that extra visible range. The image check enforces it for `ourCommonNames` (section 8);
  `providerFits` gives the same for totality.
* **A foreign-only common** (our units only declare the name) is an
  environment object, and its whole allocation is a foreign piece. So
  `declsFit` finds it in a foreign piece, as for any environment object.
* **The attribute semantics** (`LinkAttrs`, `ResolveOK.envStrong`) is
  unchanged: it is not the refinement statements' source.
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
  object, with `d.size = size`. That no model section has a label of it
  is a separate predicate (`Object.noCommonLabel`), so the form
  correspondence can be tested on its own.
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
* the form mismatch, tested on the form predicate of `SymDef.Models`
  directly in both directions (a regular model definition against a
  `.comm` symbol, a common one against an `.atLabel` symbol), with name,
  size, alignment, binding and type fixed and `noCommonLabel` not in
  play, each beside a positive control that differs only in the form;
* the local-common refusal, with the existing fixture
  (`noCommon_rejected`) repaired: it lacks the symbol for its section
  anchor `s`, so it fails for that reason too. The repaired fixture
  models successfully once the local common is removed, and is refused
  with it. Its neighbours (`secs_rejected`, `syms_rejected`,
  `globals_rejected`, `names_rejected`, `defNames_rejected`,
  `anchors_weak_rejected`) have the same isolation problem (a missing
  anchor, or a missing model definition) and are repaired the same way,
  each from a valid anchored positive control varied in one condition.

### `Link.linkWith`: the link with commons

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
  order gives the real link's weak resolution, because our units have no
  weak definition (the intake refuses `weak`), and the foreign
  components keep their relative order.
* **RELRO ranges across foreign owners.** `linkWith`'s
  `relroCandidates` drops a candidate range only when it meets a
  *nonforeign* piece of another component, or a nonforeign common piece
  of the link (`L.commonPieces`, `owner = none`; an unreferenced `const`
  common has no `Component.writable` row, so `relroKept` alone would not
  protect it); pieces of other foreign components do not drop it. Provenance splits the foreign side into one
  component per selected input (section 8), and GNU ld puts several
  inputs' `.data.rel.ro` contributions in one `PT_GNU_RELRO` range; all
  of them are the environment's storage, so a range over them protects
  nothing of ours that it should not. The writable-extent filter of
  `relroKept` is shared and unchanged, but its candidate list becomes a
  parameter: `Link.link` passes today's `relroCandidates cs`, and
  `linkWith` passes its own `relroCandidatesWith cs L` (the filter
  above, which sees `L.commonPieces`). Calling `relroKept cs L` as it is
  today from `linkWith` would drop the two-GCC-object range and miss the
  ownerless common. Regression: a PIE where our units contribute commons
  `int *const x` and `int *const y`, never referenced by our code, each
  strongly defined in a different GCC object (`= &z`, `= &w`), with one
  `PT_GNU_RELRO` range over both; it asserts that `L.relro` keeps the
  range. It covers range retention only. A direct reference of ours to
  such a const provider inside RELRO (`*x + *y`) stays refused by the
  existing `dynamicProblemsWith` rule (a mentioned object whose extent
  meets RELRO), a completeness limit this design does not change.
  Second regression: an unreferenced `const` common of ours under a
  foreign range, whose range is dropped.
* **`Linked.symbols`** gets, for each common allocation, the output
  symbol `{ name := n, weak := false, func := false, size := s }`.
  `LinkCheck`'s symbol comparison, the object-fit checks and
  `Open.footprint` read it like any other symbol. A *sized* regular
  winner that preempts common requests has its input size as its output
  row (PR 2 pins this against GNU ld 2.41 output, with a larger common
  before and after it; if GNU ld does otherwise, PR 2 refuses the case).
  When weak definitions take part alongside a sized regular winner (a
  weak before and after it, with a common), the same rule holds only if
  PR 2's probes show it does, else PR 2 refuses the case; weak
  definitions are never assumed to behave like regular ones (and never
  win over a common, settled item 12). The all-common case's row (the
  allocation size, no regular definition) is pinned the same way: PR 2
  probes both input orders and refuses any case GNU ld resolves
  differently from the model.
  An *unsized* regular winner preempting a common of ours fits no
  storage need, and its output size is order-dependent in GNU ld 2.41
  (it inherits a common request's or a weak definition's size, which may
  come before or after it, not the largest request), so it is refused (`providerFits`; the image check
  refuses it before comparing rows), and the model need not predict its
  row. The provider's own input definition is recorded as
  `L.providerDef n`, which the realiser and `CommonEvidence.provider`
  read, separately from the output row that `LinkCheck` compares.
  `providerFits` is a pre-link premise and does not read `L`: it is one
  predicate, `ProviderFits need d p`, on the winning input definition
  `d` and its placed piece `p`, which `ForeignFor` selects through
  `expectedResolution`; the realiser applies the same predicate to
  `L.providerDef n` and the linked owner piece. The other
  winners' entries are as today.
* **`InitMem`.** Our common piece is nonforeign `.bss`, so
  `InitMem.zero` makes its bytes zero with no change. The tail's bytes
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
domain is unchanged. The compatibility test compares the full error
list, with two labelled strong definitions of one name among its
cases. PR 3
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
| A reference of ours to a name no input defines | static resolution | `LinkError.undefinedRef` over our components' unresolved `refs` (`Component.refs`, which has already dropped unit-local labels), as today. A name with two strong definitions also has no resolution, but it is defined: it gives `multiplyDefined`, not `undefinedRef`; `linkWith` distinguishes absence from conflict when computing errors |
| An invalid common definition | static resolution | `LinkError.badCommon` (new) |
| A missing, duplicate or misaligned common base, or a base for a name with no common resolution (a regular winner, or no winner) | static resolution | `LinkError.commonBase` (new) |
| Incompatible C types of one name's declarations in our units | the source | `WF.sameObjType` (two object declarations), `WF.oneKind` (an object against a function), `WF.sameFunType` with `knrProto` (two function declarations); C17 6.2.7p2, 6.7.6.3p15; as today |
| Our units' declarations of one name with different byte sizes, compatible types included | the source (a model restriction, a completeness limit under decision 72) | `WF.sameSize`, as today |
| Our units' commons of one name with different effective alignments, or a declaration whose effective alignment does not divide the definition's | the source (model restrictions on effective alignment, checked by divisibility; C17 6.7.5p8 governs the alignment specifiers, and lets a declaration omit one the definition has) | over `srcJ` (totality): `WF.commons` over the commons that survive its rewrite, and `alignDef` over every declaration against the definition (a strong definition aligned for both requests admits two differently aligned commons it shadows); over `srcAt` (refinement): after a foreign override both commons are declarations, and the loader checks the winning address against every source declaration's alignment (`declsFit`); as today |
| Two common definitions of one name in our units with a volatile part | the driver's link check, on the common entries that survive the rewrites (today's slice refuses volatile globals in any case) | `CLinkCheck.commonsOKB`, a completeness limit (#979), as today |
| An invalid foreign common definition, shadowed or not | the totality premise | `ForeignFor` form validity (new), the same predicate as `badCommon`'s |
| A foreign provider of the wrong kind, too small, misaligned, or read-only where the units may write | the totality premise; for refinement, the loader's checks: `objsFit` (declared size against the symbol), `declsFit` (source extent, alignment, kind, disjointness) and the writability checks (`readOnlyObject`, RELRO), and, for an evidenced foreign override of one of our commons, `CommonEvidenceSrc.needFits` against the witnessed input extent | `ForeignFor.providerFits` (new) |
| Two foreign providers whose need extents overlap | the totality premise; for refinement, `declsFit`'s disjointness | `ForeignFor.providersApart` (new) |
| A foreign override that leaves a used hidden declaration of ours with no definition | the refinement premise `(srcAt …).WF`; the image check's `wfCheck` on `srcAt` (section 8) | `WF.visDef`, as today (a completeness limit) |
| A foreign common whose name is in the compiler's label namespace (`u1.slot`) | the totality premise | `Reserved` (`Correctness.lean`), applied to every foreign definition's name, commons included |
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
* **`providerFits`** is the only premise limited to interface names;
  other names still get every other premise (form validity, `arity`, a
  valid base and the layout for a foreign `.comm scratch,8,8`). For each interface name `n` whose
  expected resolution is `regular ⟨j, n⟩` with `j` foreign, the winning
  component's definition must:
  * be a function exactly when `need units n` is `code`;
  * have a surviving label of `n` in one of its pieces, which meets the
    need as `RealizesStorageOrCode` reads it (kind, interior address for
    code, extent, alignment, writability). The extent is the input
    definition's own `SymDef.size` and the room its piece has past the
    label, not the output symbol's `st_size`. For a sized regular input
    definition, the final symbol takes its size from it, so the two
    agree; the premise is stated on the input so a client can discharge
    it before linking. A regular input definition of size zero (no
    `.size`) has no known extent and fits no storage need: GNU ld may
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
  `ObjectsApart` needs it for foreign providers; our own objects and the
  common allocations are apart by the layout.
* **The compiler's label namespace.** The existing `Reserved` premise,
  that foreign labels avoid our units' synthetic names (`u1.slot` for a `static` of
  unit `u1`) is extended to every foreign definition's name, commons
  included, whether or not it is an interface name: a foreign `.comm
  u1.slot,4,4` makes a label of that name in the link.
* **`arity` and `hasArity`** keep their two guards, restated on the
  winner under the combined resolution: a winning foreign regular
  function with arity metadata is within the bound (`arity`), and a
  winning foreign function the source retains a reference to has
  metadata (`hasArity`). `ForeignFor` has no compiled pieces, so it uses
  the source's conservative retained-reference set (a retained `(void)&f`
  counts, even if emission keeps no reference); `linkWith`'s own guard
  keeps the linker's `mentions` condition. Both select the combined
  winner. An unused foreign function with
  no metadata stays admitted, as today. Today's premises take the first
  nonweak foreign definition, which a foreign common before a strong
  function of the same name would wrongly be; the regressions keep that
  earlier common.
* **The label premises** are restated on the labels that survive the
  *combined* resolution (`expectedResolution` over `inputContributions`),
  not on the foreign components alone. This covers `keptLabels`,
  `definedLabels`, `labelsNodup`, `labelsApart` and `envRetLabel`.
  `defLabels` is the exception: `linkWith`'s `defNotLabel` checks every
  regular input definition before erasure, so the premise is that every
  regular definition, the losers included (a foreign weak `x` beside our
  `int x = 7;`), names a label of its component, and commons name none.
  Only the collision and return-label premises read the surviving
  labels.
  * A foreign strong `x` that wins over our common keeps its label.
  * The common pieces' labels are distinct from every surviving foreign
    label and, for an `.exe` link (where `envRet` is used, as the
    current premise has it), from `envRet`.
* **The C side.** `C.Linked.WF.oneDef` refuses a strong definition plus
  a common one of a name in our units today (#950; a completeness limit
  under decision 72, #1038). Under the row of section 10, the strong
  definition is the object and the commons are its declarations. The
  statements read `srcJ` (section 3), whose `dropShadowedCommons`
  rewrites those commons to declarations in the linked source, so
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
  names inside a RELRO range (`*x + *y` in the RELRO regression of
  section 4), refused by the existing `dynamicProblemsWith` rule;
* an unsized regular definition preempting a common of ours (section 4;
  GNU ld accepts it with an order-dependent inherited size);
* a link in which the output visibility of one of our common names
  differs from the visibility our units give it, because a foreign
  definition (a losing hidden weak `x`, or a hidden strong override)
  supplies it: GNU ld 2.41 emits `GLOBAL HIDDEN` in either order, and
  `visProblems` keeps deriving the expected visibility from our units;
* a zero-size common (section 4);
* two commons of one name in our units with a volatile part, surviving
  the rewrites (#979).

A lean-cc common linked with GCC's `.comm` of the same name now merges.

## 7. Archive extraction is an input

GNU ld's archive search adds a member when it defines a symbol that is
the subject of an unresolved nonweak reference at that point. The GNU ld
2.41 probes show, for pending commons and the archive options:

* A pending common pulls a member giving a strong `STT_OBJECT` or
  `STT_NOTYPE` definition of the name, the latter even in `.text`. The
  distinction is the symbol type, not the section, so the provider
  check (section 6) keeps the section-kind validation.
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

**Every accepted verdict is a `linkWith` verdict.** `LinkedFrom` moves
to `linkWith`, and `Linked` gains resolution, owner and provider fields,
so the opaque path (empty `ourCommonNames`, today's links) must give a
`linkWith [] cs = .ok L` witness too, not a `Link.link` one. PR 1 proves
the transfer: when no component has a common-form definition, `linkWith
[]` gives `Link.link`'s pieces and symbols, with the new fields
determined, so the existing opaque reconstruction and check supply the
new witness unchanged.

For an accepted image with `ourCommonNames units` nonempty, the check
establishes, over the checker's placed units (PR 2) and `linkWith`:

```lean
/-- The image check's evidence about our common symbols. -/
structure CommonEvidence (units : List CheckedUnit) (img : Elf.File) (w : InputWitness)
    (foreign : List Link.Component) (commons : List (Label × Nat)) (L : Link.Linked) : Prop where
  /-- The image is the model link, as today's verdict states it, with
  the common bases. -/
  linked : Link.linkWith commons (placedUnits units ++ foreign) envRet prof = .ok L ∧ ImageIs img L
  /-- For each such name, the model's contributions are the link's
  effective ones: every selected *static* input's (`w`'s objects and
  archive members; shared libraries are not contributions, their
  participation is section 9's), read from its ELF symbol table,
  preempted and merged common requests included, and only those in an
  evidenced discard dropped. Both lists are canonicalised by model
  component index through one explicit association `w.assoc`, from
  model components to physical inputs (our units by their unit notes,
  first; the foreign static inputs after them, in their relative
  physical order; a reconstructed opaque component maps to no input).
  So a foreign weak object physically before our common compares equal.
  `storage`, `provider`, `sized` and `needFits` read the same
  association. -/
  contributions : ∀ n ∈ ourCommonNames units,
    (modelContributions units foreign).filter (·.name = n)
      = (effectiveContributions w).filter (·.name = n)
  /-- The image's symbol for each such name is the model's: at `L.addr n`.
  For a `commonStorage s a` resolution, the interval `[L.addr n, + s)` is
  the linker's common allocation for `n` (not a symbol a script assigns
  over other storage), in a writable `SHT_NOBITS` output section. For
  `regular ⟨i, n⟩`, the address is exactly input `i`'s placed symbol
  start, and its input-defined extent is in input `i`'s own section. -/
  storage : ∀ n ∈ ourCommonNames units, ImageSymbolIs img w L n
  /-- For a foreign `regular ⟨i, n⟩` winner of such a name (`i` a
  combined index past our units, so `i - units.length` indexes
  `foreign`; our own regular winner is covered by `storage`), the model's
  definition is the witnessed input symbol: `SymDef.size` is the input
  symbol's own `st_size` (zero for an unsized one, never the output
  symbol's), its kind and binding are the input's, and its owner piece
  in `L` is input `i`'s section as placed. -/
  provider : ∀ n ∈ ourCommonNames units, ∀ i, L.resolution n = some (.regular ⟨i, n⟩) →
    units.length ≤ i → ModelsInputSymbol w (w.assoc i) n
  /-- A foreign regular winner of such a name has a positive input
  `st_size`: an unsized one is refused here, before any symbol-row
  comparison, with its own diagnostic. -/
  sized : ∀ n ∈ ourCommonNames units, ∀ i, L.resolution n = some (.regular ⟨i, n⟩) →
    units.length ≤ i → 0 < (inputSymbol w (w.assoc i) n).size

/-- The source-relative extension (PR 3): the source need of each such
name is met by the witnessed input extent of a foreign regular winner
(`sz ≤` its input `st_size`, inside its input section). `objsFit` and
`declsFit` read the output row and the output piece; this reads the
input. -/
structure CommonEvidenceSrc (units) (img) (w) (foreign) (commons) (L) (need : Label → Option Need) : Prop
    extends CommonEvidence units img w foreign commons L where
  needFits : ∀ n ∈ ourCommonNames units, ∀ i, L.resolution n = some (.regular ⟨i, n⟩) →
    units.length ≤ i → InputExtentMeets w (w.assoc i) n (need n)
```

PR 2 establishes `CommonEvidence`, structural and source-free, its
`sized` refusal included; PR 3 establishes `CommonEvidenceSrc`.

`w : InputWitness` is one witnessed input selection: the selected
static inputs and shared libraries, their physical order, their input
sections' placements, and the evidenced discards. Every field reads the
same `w`, so `contributions`, `storage`, `provider`, `sized` and
`needFits` describe one link. The final ELF alone does not determine
it: minimal inputs, a `.comm x,16,16` object linked with and without a
second `.comm x,4,4` object, can give byte-identical executables (and in
any case the same address, size and allocation for `x`). How PR 2 establishes `w` is
its design; the standalone check's correspondence premise is that `w`
is the real link's.

A retained unit whose common allocation the map lists as discarded
(`--gc-sections` kept its code and anchor, dropped its `COMMON`, and
omitted `x`) is refused: its exact replay still contributes `x`, and
accepting it would need a partial-unit `LinkedFrom` extension.

A recorded unit whose only contribution is a common, preempted or not,
enters this evidence checking: a retained common contribution counts as
checkable (`hasCheckedBytes`, on both the driver's checked-link path and
the standalone `--check-image`), distinct from a declarations-only unit.

`L.resolution n = expectedResolution … n` then follows from `linked` and
`contributions` by `Link.linkWith`'s definition; it is not separate
evidence. PR 3 connects the checker's placed units to `LinkedFrom`, by
the replay, as today. Every other name is checked as today.

**Attack claim: the opaque reconstruction is sound for names our units
only declare.** Reviewers should try to break this. A name `n` our units
only declare and use (no unit defines it, strongly or as a common, so
`n ∉ ourCommonNames units` and it is not unit-owned) needs no
provenance. (A name some unit defines strongly, when no unit
contributes a common request to it, is also outside `ourCommonNames`,
but it is our own object, checked as today.) It needs
none whatever the foreign input that provides
it: a `.comm`, a regular `.bss` or `.data` object, or a merge of several.
The argument has three parts.
1. **Every witness serves.** The refinement statements hold for every
   `LinkedFrom compile units bases commons foreign envRet L prof`
   witness. They do not ask that `foreign` be the inputs the real link
   read, only that the model link of `foreign` be the image. A witness
   that is opaque for `n` (a reconstructed regular definition of `n` at
   the image's address and of the image's `st_size`) serves, while the
   evidence for `ourCommonNames` is retained in the same witness: a link
   with our split common `x` and a declare-only `y` reconstructs `y`
   opaquely and keeps `x`'s contributions.
2. **`srcAt` does not depend on the foreign form.** `overriddenCommons`
   reads only names to which some unit has a common definition, so
   `srcAt` is the same whether `n` was provided by a foreign common or a
   foreign regular definition. In both cases `n` is an environment
   object of the interface, a sized `F.objs` entry with the source's
   size and alignment. (A name with only incomplete declarations would
   be an `F.objAligns`-only entry, whose size `objsFit` does not check;
   its `Need` is `none`, and the slice refuses a used global of
   incomplete-only type, section 3.)
3. **The need is checked against the image, not against the lost
   request.** The source's need for `n` (its declared size and
   alignment, and writability) is checked against what the image itself
   shows, by the loader: `objsFit` lower-bounds the final symbol's
   `st_size` by the declared size; `declsFit` places the *source extent*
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
is nonempty and the check cannot establish `CommonEvidence`, it refuses
the image. It never falls back to the single opaque foreign component
for such a link. In particular, it refuses:

* when it cannot identify the selected inputs and their order, or a
  name's provider, uniquely;
* when an input carrying one of our unit notes cannot be shown to be
  that unit's object (a partial link or LTO output in its place);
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
  evidence, so the first implementation refuses every case in which the
  binding of one of those names would be dynamic. The
  refusals are at the image-check and driver layer, not in
  `Link.linkWith`, whose static resolution of a `lib` link is the same as
  an executable's. They are keyed by name, for every name in
  `ourCommonNames units` (section 8), whatever the storage was
  reconstructed as: our common allocation, its foreign tail, or a
  foreign regular winner.
  * In any profile, no such name may be in the dynamic symbol table, as
    a definition or an import. This excludes a shared object binding
    to `x` directly. A shared object's constructor can still write `x`
    through a pointer it gets otherwise (a foreign exported `int *p =
    &x;`), so the existing closed-start premise (TRUST.md) stays: startup
    and initialiser code write nothing of the modelled initial image our
    units can see (our storage, and visible foreign objects, a common
    turned environment object included) before `main` is entered, by any
    route. The loader's own relocation writes (a foreign `int *const x =
    &z;` relocated before `main`) are part of that modelled initial
    image, not such writes.
  * No `R_X86_64_COPY` relocation may name such a name, or overlap a
    common allocation. GNU ld 2.41 emits `R_X86_64_COPY x` for our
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
* **The assembler's `.comm`.** GNU `as` encodes `.comm n, s, a` as the
  `SHN_COMMON` symbol of section 2. This is the asm library's printer
  plus the assembler, trusted as every other directive is (TRUST.md,
  *Known weakness of the statements*).
* **The linker's `*(COMMON)` allocation** of our common names is
  checked (section 8, `CommonEvidence.storage`), not trusted.
* **The image check's evidence** corresponds to the image, for a
  standalone check (section 8; the exact premise is PR 2's).

## 10. The C-SEMANTICS row

docs/C-SEMANTICS.md, *Common symbols* and the c17-164 row, are updated
in the emission PR. The row is *More defined than C17 (6.9p5, J.2;
J.5.11 describes the extension)*. It forbids treating as undefined a
program in which one external object has two or more external
definitions, at least one of them common and at most one strong
regular:

* the common ones: compatible tentative definitions whose resolved
  `GlobalVar.common` is true (under `-fcommon`, or with the `common`
  attribute, which GCC honours under `-fno-common` too), with no
  initialiser in their units;
* at most one strong regular definition: an explicit initialiser, or a
  tentative definition whose resolved `common` is false
  (zero-initialised, C17 6.9.2p2 and 6.7.9p10), in one of our units or
  in foreign code.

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

ISO C makes the program undefined because there is more than one
external definition (6.9p5, J.2). Exactly one external definition of
the name satisfies 6.9p5's count and needs no row; its declarations
must still be compatible (6.2.7p2) and meet 6.7.5p8.

The storage the linker allocates, at the largest size and alignment
requested (GNU ld's rule, not J.5.11's), may be larger than the C object.
Incompatible declarations among our units stay refused (6.2.7p2,
`WF.sameObjType`), and so do the model restrictions of section 6. A
foreign definition's C type is not checked: our `int x;` against a GCC
`unsigned int x = 7;` passes the model's and the loader's checks (kind,
size, alignment, writability), and its compatibility is the foreign
code's obligation, as for any foreign object today.

The emission PR also updates the prose that would contradict the new
behaviour:
* the intake;
* the `envStrong` refusal table (C-SEMANTICS.md, *Linkage attributes*),
  qualified to say which source entry point each row describes: the
  attribute semantics (`ResolveOK`, unchanged) or the statements'
  `srcAt`;
* the c17-164 profile index entry, for the mixed case;
* C-SEMANTICS.md's *Tentative definitions* paragraph on two defining
  units, qualified as describing the raw `Linked.WF`, with a pointer to
  the `srcJ` entry point;
* LINKING.md's backlog entry listing `.comm` as future work;
* TRUST.md's loader baseline (its `Object.Models` description changes
  with PR 1, and its totality contract and *Known weakness* text with
  PR 3);
* TARGET-SEMANTICS.md's object-model description, and its restriction
  that the link model has no common symbols (kept for `Link.link`,
  lifted for `linkWith`, with PR 1);
* IMAGE-CHECK.md's handoff section, which says a successful check always
  compares compiled bytes: a common-only replay passes through
  contribution evidence with no compiled bytes, and the common bases
  enter `LinkedFrom` (with PR 2 and PR 3);
* TRACKER.md's `common` unblocker row and summary, which point to the
  `driver.option` refusal of `-fcommon` (with PR 5);
* C-SEMANTICS.md's placement-attribute paragraph that says the intake
  refuses the resulting commons, and its visibility discussion that
  says the intake refuses commons and points to `LinkEnv.overrides`
  (which then describes the attribute semantics only);
* CODE-MODELS.md's D5 discussion and TRUST.md's loader description of
  RELRO ranges: the `linkWith` rule beside `Link.link`'s (with PR 1);
* `Driver/PlacementAttr.lean`'s description of `-fno-common` as the only
  accepted mode, and its explanation of why a dropped pointer-declarator
  `nocommon` matters, extended to default commons under `-fcommon`
  (with PR 5);
* DRIVER.md's "only `-fno-common`" text, and C-SEMANTICS.md's *Common
  attribute* entry pointing to that driver restriction (both with PR
  5).

## 11. Implementation PRs, and #1054 and #1055

Each PR's detailed test list is in its tracking issue: PR 1 #1075, PR 2
#1068, PR 3 #1076, PR 4 #1077, PR 5 #1055. Below, one line per test
obligation.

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

   **Trusted-change summary.** The TRUSTED changes, each with its tests:
   * `SymDef.form`, `commonValid`, `badCommon`: one otherwise valid
     common per guard (weak; a function; a same-name label; zero size;
     zero and non-power-of-two alignment), each asserting `badCommon` and
     the name; a shadowed malformed common; a malformed common with a
     missing base (validation first).
   * `Linked.resolution` and `expectedResolution`: each resolution case;
     the maxima from different requests, `(16, 4)` and `(8, 64)` giving
     `.commonStorage 16 64`, in both orders.
   * `linkWith`'s bases, split pieces and output symbols: each
     `commonBase` cause (missing, duplicate, misaligned, a base for a
     regular winner, for an unmentioned name, divisible by 4 but not 64
     for the merge); overlapping allocations; `2 ^ 47 − 4` (alignment 4)
     reaching `tooHigh`; `2 ^ 47 − 8` linking (inclusive end).
   * `linkWith` with our reference to a name with two labelled strong
     definitions: `multiplyDefined`, not `undefinedRef`;
   * the `linkWith []` transfer from `Link.link` with no common-form
     definition (section 8);
   * the exact winning row: a component with two weak rows for `x` (sizes
     1 then 4) and one with a weak then a strong row;
   * `linkWith`'s arity errors with an earlier foreign common: a strong
     `f` of arity 7 (`arity`); one without metadata that we call, and
     one referenced only by address (`noArity`). (PR 3 tests the
     `ForeignFor` premises on the same cases separately.)
   * `Object.Models`: the tests of section 4, the six neighbouring
     fixtures repaired, and the `m53-obj-nocommon` mutant retargeted to
     the local-common guard.
   * `Link.link`'s compatibility: the full error list compared, two
     labelled strong definitions among the cases.
   * **`linkWith`'s RELRO filter** (settled items 13, 14): a candidate
     is dropped only when it meets another component's nonforeign piece
     or a nonforeign common piece. `relroKept`'s writable-extent filter
     is shared and takes the candidate list as a parameter: `Link.link`
     passes today's `relroCandidates`, `linkWith` its own
     `relroCandidatesWith`; `Link.link`'s results are unchanged. Tests: the two-GCC-object PIE regression (section 4),
     whose range `L.relro` keeps, and an unreferenced `const` common
     under a foreign range, whose range is dropped.
   * The PIE transfer: a nonforeign request with a larger foreign one
     whose alignment divides `loadAlign` (bases, symbol values and both
     common pieces shift, with ownership), and one exceeding it
     (refused).
2. **Image check** (TRUSTED tooling; #1068). Its own design section,
   reviewed with full rounds against real GNU ld output; establishing
   `CommonEvidence` (section 8) over the checker's placed units and
   `linkWith`, refusing whenever it cannot; the refusals of section 9.
   The reader and parsing can be developed beside PR 1; integration
   merges after it. Test obligations:
   * a common beats a weak definition, in both orders, against real
     GNU ld output (the section 10 row rests on it);
   * the output row of a regular winner preempting commons, against
     GNU ld 2.41 output: a sized winner with a larger common before and
     after it (its input size); the same with weak definitions before
     and after it (rule confirmed by the probe, else refused); the
     all-common row in both input orders; an unsized winner crossed by a
     two-request permutation in both orders, refused with `sized`'s own
     diagnostic asserted; and a direct checker test of the `sized` gate
     alone, since the model leaves an unsized winner's row unspecified
     and no real-link control can hold the row comparison fixed;
   * a retained unit whose `COMMON` allocation is discarded, refused;
   * a hidden foreign weak loser, and a hidden strong override, of a
     default-visible common of ours, refused;
   * each evidence field and each refusal of sections 8 and 9.
3. **Statement** (Kim reviews the text; needs PRs 1 and 2; #1076). The
   new `TotalStatement`; `ForeignFor` (`providerFits`, `providersApart`,
   `commonValid`, `Reserved` over every foreign name, `arity` and
   `hasArity` on the combined winner, the widened `oneStrong`, the
   combined-resolution label premises, no `weakOfDefined`); `Placed`
   and `LinkedFrom` with `commons`; `srcJ`, `srcAt`, and the refinement
   statements over `srcAt` with the premise `(srcAt …).WF`; the
   connection of `CommonEvidence` to `LinkedFrom`; the totality proof
   for links without our commons; the source-relative part of the image
   check; TRUST.md's totality and *Known weakness* text; the goldens.
   Test obligations (over ASTs and premises; the intake still refuses
   commons):
   * `wfCheck` on the rewritten AST: a used hidden declaration fails, a
     default-visibility control passes;
   * block numbering: `srcJ`'s `syms`/`statics` order and the block of
     `&y`;
   * retention without a direct use, under a real foreign override;
   * provider fit: kind both ways, input extent, alignment, need-extent
     disjointness, the exclusive code boundary (a function at `p.hi`
     refused, at `p.hi − 1` accepted); `InputExtentMeets` tested
     directly with a sized 2-byte input object against a 4-byte need
     (refused) and a 4-byte control (inherited-size rejection is
     `sized`'s, PR 2's);
   * the two raw source gates replaced: the driver's
     `CLinkCheck.problem` before `postLink` and the standalone replay's
     raw verdict both become `wfCheck` on `srcAt`, computed after
     resolution; the mixed pair passes through both entry points;
   * `ForeignFor.arity` and `hasArity` on the combined winner, with an
     earlier common: arity 7; no metadata, called; no metadata,
     referenced only by address;
   * the split-tail guard: a `y` whose source extent ends before the
     tail but whose recorded symbol range reaches into it (refused, so
     source extents alone are not what is checked), and a foreign-only
     common witness (accepted, not a tail);
   * `defLabels` before erasure: a foreign weak `x` with no label beside
     our `int x = 7;` falls outside `ForeignFor`, and `linkWith` gives
     `defNotLabel`;
   * `isCommonDef` and the `common → isCommonDef` invariant tested
     directly (the blanket common refusal still in place would hide
     them through intake);
   * `hasArity` with a retained `(void)&f` that emission drops.
4. **Emission and the J.5.11 source rule** (needs PRs 1, 2 and 3;
   #1077). `.comm` for common entries, kept beside another unit's
   strong definition (closes #1038); the linked IR's rewrites and the
   commuting proof; `const` writability from the type; the C-SEMANTICS
   row and the prose of section 10; the proofs with commons; the goldens
   with the intake lift. Carried from #1054: the intake lift,
   `Lc.Global.common`, the C-side tests (`common_strong_refused` stays
   as the raw-entry guard). A `const` common is `.comm`, writable `.bss`
   when common storage wins. Not carried: the weak-`.bss` emission,
   `SymDef.common`, `commonForeign`, the #1054 `globalKind` rule, the
   option (a) commit 7b7a23d51. Test obligations:
   * the end-to-end tests of PR 2's design, through the `common`
     attribute;
   * the mixed pair through both the driver and the standalone replay,
     and with a `nocommon` strong provider;
   * the lowered half of block numbering;
   * the checked C halves of PR 3's `wfCheck` and retention cases, and of
     the inherited-size case, whose rejection is asserted on `sized`'s
     diagnostic;
   * both `const` strong-provider cases;
   * `common_rejected` and `cfr-slice-common` retired and replaced;
   * the frontend's common decision against GCC 11.5 on declaration
     orders;
   * a `const` common's `Lc.Global.readOnly`, before and after the
     linked-IR rewrite;
   * after the intake lift, a malformed entry (`.definition` with
     `common := true`, and an unused `extern` with `common := true`)
     beside an otherwise identical eligible tentative definition, both
     outcomes asserted through intake.
5. **Driver** (#1055, restacked onto PR 4). The flags as frontend
   options in `cppArgs`, refused when forwarded; the `common` unblocker
   retired. Test obligations: the flag order (the last of `-fcommon` and
   `-fno-common` wins); source eligibility through the flags; the
   link-image test rewritten for `.comm` and the checked link's
   evidence.

**#1054** is closed as superseded once PR 4 opens; its branch is kept
until then. **#1055** stays a draft until PR 4 exists.
