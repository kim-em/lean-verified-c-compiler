/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Compile.Error
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCCSpec.Target.X64.Open
import VerifiedCCSpec.Target.X64.Abi
import VerifiedCCSpec.Target.X64.DynLink
import VerifiedCCSpec.C.LinkImages
import VerifiedCCSpec.Sem.Match
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.C.Commons
import VerifiedCCSpec.Frontend.Typed
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCCSpec.Frontend.Names
import VerifiedCCSpec.Frontend.Scoped
import VerifiedAsm.Program.Names
import LeanCFrontend.Check.WellTyped

/-!
# The main theorems: their statements

PLAN.md requires the refinement and totality theorems to be stated here,
in a form a reader can audit without reading the proofs. This file is
part of the specification library `VerifiedCCSpec`, which imports nothing
from the compiler (`scripts/spec-imports.sh`).

Each theorem is stated as a definition of its statement
(`…Statement (compile : Compiler) : Prop`), for an arbitrary compiler
`compile` of units to objects (`Compiler`). The compiler proves them of
itself (`Main/Theorems.lean`: `theorem compile_refines : RefinesStatement
Compile.compileObj`, and so on; `scripts/main-proved.txt`), where
`Compile.compileObj` is the driver's `Compile.compileUnit` with the
compiler-side fields of its output forgotten (`Backend.X64.Obj.toObject`;
`scripts/CheckStatementType.lean` checks both). The refinement statements are
stated for a C-level target `T`, one of the frontend's profiles
(`RefinesAt T compile` and `SafeAt`: the target the source units are
read for, `srcOf`, which `C.Linked.WF` asks every unit to have been
elaborated for), and `RefinesStatement` and `SafeStatement` are their
instances at x86-64 Linux, `Target.x86_64_linux`, the C-level target of
the machine they name. The statements whose premises include the first
slice (`NoStuckStatement`, `TotalWTStatement`) are x86-64 Linux's only:
the slice asks that target (docs/TRUST.md, *Target genericity*).
`scripts/main-statements.txt`
lists the statements, so that `scripts/statement-deps.sh` tracks the
constants they depend on (docs/design/HYGIENE.md).

Everything a statement mentions is a definition of the trusted base
(docs/C-SEMANTICS.md, docs/TARGET-SEMANTICS.md), the compiler `compile`
(a variable, inside the success hypothesis only), or a definition in
this file.

## Reading the refinement statement

Units `units` (each with its options, among them the unit tag) compile
(`compile`); their objects, placed at `bases`, link with the foreign
components `foreign` (GCC output, the C library, the startup files),
with the bases `commons` of the common allocations, into `L`
(`Link.linkWith`, which checks symbol resolution, common symbols
included, and that the labels surviving resolution are distinct,
`duplicateLabel`: it sees only labels, not unit tags); the source units,
as the link resolves them (`srcAt`: a common definition that a foreign
definition provides is a declaration of the environment's object),
link (`C.Linked.WF`), and the statements read that source throughout
(its interface `F`, `Open.ifaceOf`, the initial states and the C
semantics); and the image of `L` is loaded (`Open.LinkLoaded`: `Link.LinkLoaded`,
the boundary's addresses and a guard of at least a page; for the
interface's sized objects, `F.objs`, the sizes of their foreign
definitions, `Open.objsFit`, a size comparison only (the matching
symbol's existence is `declsFit`'s); the placement of the foreign
definitions of `F.objs` and of the external functions, and the
addresses and alignments of `F.objAligns`, `Open.declsFit`; and the extents of the volatile
objects, `F.vols`, `Open.volsFit`; each as its definition states); and the environment `E` keeps its
allocations out of the loaded image (`E.imageArea` covers
`Open.footprint`: for an executable, the stack and the 16 bytes below
it; for a shared object (`Link.Linked.profile = .lib`), those 16 bytes
alone; plus the `.text` hull, our pieces and the symbol table's objects
(decision 12)). Then some initial state `c₀` of the open
semantics of the source units exists that matches the loaded image
(`ImageStart`: a startup memory `m₀`, `C.InitMem`, with the
environment in control and the empty trace, or undefined behaviour from
startup if a static initialiser is undefined, `C.StartupOK` of the
pinned memory; `m₀` has no block but the static objects'
(`C.Linked.statics`: the symbols, then the units' string literals),
each one whose label the link places placed at that address (`pins`,
which the initial state's memory records, `pin`), the revealed ones
(`C.InitMem`) revealed there, and the
foreign objects hold the loaded bytes as integers, `ImageMem`) from which every behaviour of the machine (`Open.lts`,
whose events are the machine's, `Abi.X64Event`: the address, registers
and memory at each transfer of control between our code and the
environment, and the data accesses of each instruction of ours) is
permitted by a behaviour of the linked C units (`C.openLTS`, whose
states carry the trace so far, which the contracts see; the target
checks no contract and has none) in every environment that keeps the
contracts `E`, through the one trusted relation between machine events
and C events, `Abi.EvMatch` (`abiRel`; `Sem.RefinesBy`,
`Sem.Beh.ImprovesBy`). A machine event matches a block of C events: a
call or a return matches one C event whose values its registers and
stack hold where the System V psABI puts them (`Abi.AbiMatch`), the one
the source state's step takes when several do; one instruction's data
accesses match the volatile accesses it performs, in order, with the
same kind, address and bytes (an `xchg`'s read and write of one span
jointly one volatile write), and an access that performs none and
touches a selected volatile object with static storage duration ends
the block with `forbidden`, which no source trace from startup has.
The machine behaviour, read through this relation, is one of them, or
it extends a trace prefix after which some source execution reaches
undefined behaviour or the environment breaks its contract, or it is a
stack-exhaustion fault after a prefix of a source trace. Calls between
our units are internal on both sides: no C event, and the machine's
accesses of their `call` and `ret` match none. The foreign
components are the environment: their conformance to the calling
convention is `Abi.AbiMatch`'s (trusted), their behaviour is `E`.
If some source execution reaches undefined behaviour with an empty trace,
the guarantee is vacuous for that environment (PLAN.md).

**Executables and shared objects** (PIC PR 5; docs/design/CODE-MODELS.md,
section 10, D4). The link and the load are of a profile `prof`
(`Link.Profile`), over which the statements quantify: an executable
(`exe`), started on its own stack, or a shared object (`lib`), which
`ld.so` maps at a bias (in the placement `bases` and the common bases
`commons`, as for a PIE) and which
the environment (the executable, the other libraries, `ld.so` and the
initialisers it runs) calls on its stack, `st`. The statements are the
same for both, and so are their premises, but for the environment's return
label `envRet`: an executable's link asks for it in a foreign `.text`
piece (`Link.linkWith`, `ForeignFor.envRetLabel`), the return address of
the milestone-2 machine's calls in, while a shared object has no single
return address, and neither its link nor its load asks for one (its
link takes a label that resolves nowhere: `Link.linkWith` sets a fresh
one, `Link.freshLabel`, as `Link.link` does, `Link.link_lib_envRet`; and
its legacy loader image `L.toImageAs prof st` exports nothing, while the
open image's entries are the interface's); `Open.lts` takes
each call in's own return address, for either profile; and the
footprint's stack, which the link's profile selects
(`Link.Linked.profile`, `Open.footprint`: an executable's whole stack,
a shared object's 16 bytes below it). For a shared
object the initial state is the one after `ld.so` has relocated it and
applied its `PT_GNU_RELRO` protection, before it dispatches any
initialiser of this load; the facts about the real load that this relies
on (no call in before then, our pieces then holding the checked image's
bytes at the bias with its relocations applied, one load, one caller
stack, imports resolving outside our pieces, no tail-jump re-entry that
keeps a return address of ours) are premises of the trusted base, not
hypotheses of the theorems (docs/TRUST.md, *Shared objects*). The link
binds a library's calls to functions it defines to its own definitions
(D1), whatever an executable's lookup would find for the same name. A
shared object's caller may announce its own stack's objects (#645 PR
C2b; of a shared object's stack, the footprint's stack term keeps only
the 16 bytes below it). The abstract shared-object link admits commons.
The common-aware image check is to refuse a checked `.lib` image when one
of our units contributes a common (docs/design/COMMONS.md, section 9,
planned); in this draft the intake refuses our commons before emission.

**What the traces cover** (PR 21's seventh review). The environment's
memory operations and I/O are events during an external call
(`envStep`, `extRet`) or the operations of a call in, `exit` or `abort`.
With nothing pending neither semantics has an `envStep`, and the state
is final: an environment that acts at the top level and then never
calls in or ends the process (reading the units' exported state for ever
after the last return) has those operations in no trace, and the
statements say nothing about them (docs/C-SEMANTICS.md, *Restrictions*,
10). Nor do they cover every use of the address of a foreign global
that a foreign function hands out when startup gave the global no block
(no unit declares and uses it under any name) and no earlier
announcement gave it one: announcing it is a bad operation where the
announcement's span meets the footprint (`C.Mem.EnvBadOps.allocBad`,
when the operations reach it), and the pointer, unannounced, is rebuilt
from the candidate blocks at the return (`C.OfAbi.ptr`,
`C.Mem.IntToPtr`), so a later use can fail where C17 defines it
(*Restrictions*, 8 (d), which gives the cases).

Nor do they cover a real execution past its first access below the
initial mapping of Linux's main stack: the stack `st` is fixed, its guard
unmapped for ever (`Open.Step.guard` ends the behaviour in `fault`),
where Linux grows the stack (*Restrictions*, 11; PR 21's eighth review);
nor one from an environment allocation in an unmapped gap of the
image's read-only data hull, which `Open.Ops.alloc` refuses
(*Restrictions*, 12).

## The intake predicate

Theorem 2' is stated for units that pass the intake check (`Intake`): the
first slice (`Slice.InSlice`, which `lower` decides, rejecting the unit
otherwise; with the floats slice, `float` and `double` scalars, since
#692's S3b pinned `Slice.check` and `Typed.check` to `checkAt true`, see
docs/TRUST.md, *The floats slice's flag*) and the facts `Frontend.Typed` and `Proof.Progress.Scoped`,
which the frontend's elaboration guarantees and the pipeline checks after
lowering (`Compile.checkLowered`, an internal error if they fail). Lane A
proves progress of the source (`C.progress_units`) under `Typed` and
`Scoped`.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile
open VerifiedCC.Target.Link (expectedResolution)

/-- The linked C program of a list of units (each with its options), for
the C-level target `T` (the frontend's `Target`: its type sizes, layouts
and ABI facts). It does not retarget a unit: the units must already be
elaborated for `T`, which `C.Linked.WF` asks (`target`, by the target's
name). The name determines the profile only among the frontend's
profiles (`Target.all`, whose names are distinct), so the refinement
statements, which take `T` as a parameter (`RefinesAt`, `SafeAt`), are
meant at a profile: the main theorems instantiate them at
`Target.x86_64_linux`, and a second target's at its own (the statements
assert nothing for all `T`, so no premise restricts `T`). That the
values the frontend recorded in a unit (`sizeof`, the layouts) are
`T`'s is not a premise: the statements are about the units' ASTs as
given, whatever they record, and a unit agrees with `T` when the
frontend elaborated it at the profile `T` (as the driver does), not
merely under its name. The main theorems are about the x86-64
instance, `Target.x86_64_linux` (docs/TRUST.md, *Target genericity*).
Each unit is under the semantic profile its options select
(`Opts.profile`, a `C.Profile`; a unit index past the list has none,
and is given `C.Profile.base`). -/
def srcOf (T : Target) (units : List (Opts × Ast.Program)) : C.Linked :=
  { target := T, units := units.map (·.2),
    profile := fun u => (units[u]?.map (·.1.profile)).getD C.Profile.base }

/-- **The linked units under the common rule** (docs/design/COMMONS.md,
sections 3 and 10): `srcOf`, with each common definition
(`GlobalVar.isCommonDef`) of a name some unit also defines strongly, by
an external object definition of the same linked symbol that is not
common (a `static int x = 7;` elsewhere does not shadow it, C17
6.2.2p2-3), a retained declaration of it (`C.Linked.dropShadowedCommons`:
type and alignment kept, `common` cleared, its position among the
symbols kept, `C.Linked.retained`). The strong definition is the object
and the commons are its declarations. A rewrite of the linked source
only: each unit's object still carries its common request, which the
link preempts. `srcOf`, `C.Linked.objDefs`, `C.Linked.WF.oneDef` and the
attribute semantics are unchanged. The totality statement reads it. -/
def srcJ (T : Target) (units : List (Opts × Ast.Program)) : C.Linked :=
  (srcOf T units).dropShadowedCommons

/-- **The intake predicate** of a unit: the first slice, with the typing
and scoping facts `Typed` and `Scoped` (see the module documentation). -/
def Intake (p : Ast.Program) : Prop :=
  Frontend.Slice.InSlice p ∧ Frontend.Typed p ∧ Proof.Progress.Scoped p

/-- **A compiler** of units (each with its options) to objects: what the
statements quantify over. The compiler instantiates them with
`Compile.compileObj`. -/
abbrev Compiler : Type := Opts → Ast.Program → Except CompileError Backend.X64.Object

/-- **The link of compiled units.** Every unit compiles by `compile`
(the statements' compiler); the objects, the `i`-th
placed at `bases[i]`, one base per section (`Object.component` places
only the sections that have a base), each a multiple of its section's
alignment (`ObjSection.align`: the objects of a section are aligned
relative to its start; the linker honours a section's `sh_addralign`, and
the linked-image check compares it, `LinkCheck.alignErrors`), are linked, in order and
before the foreign components `foreign`, into `L`, a link of profile
`prof` (`Link.Profile`: an executable by default, or a shared object),
by the link with commons (`Link.linkWith`, docs/design/COMMONS.md,
section 4), with the bases `commons` of its common allocations;
`envRet` is the label the link model requires in foreign code of an
executable (`Link.linkWith`; a shared object's link ignores it; the open
semantics does not use it). The compiler is a parameter so that its body is not
part of what the statements depend on (docs/design/HYGIENE.md): the
statements hold of whatever it computes. The proved instances of the
statements (`Main`) are for `Compile.compileObj`. -/
def LinkedFrom (compile : Compiler) (units : List (Opts × Ast.Program))
    (bases : List (List Nat)) (commons : List (Label × Nat)) (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (prof : Link.Profile := .exe) : Prop :=
  ∃ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs ∧ bases.length = objs.length ∧
    (∀ (i : Nat) (o : Backend.X64.Object) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : Backend.X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0) ∧
    (∀ c ∈ foreign, c.foreign = true) ∧
    Link.linkWith commons ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet prof = .ok L

/-- A unit tag the asm library accepts as the prefix of the labels
`tag.name` of internal symbols: a plain name (`VerifiedAsm.Names.isPlain`)
starting with a letter or `_`, not with the compiler's reserved prefix
`__vcc_` (lane E's `NamesOk.tag`). The driver chooses such tags (`u1`,
`u2`, …). -/
def _root_.VerifiedCC.Compile.Opts.TagOk (o : Opts) : Prop :=
  VerifiedAsm.Names.isPlain o.unitTag = true ∧ (o.unitTag.front.isAlpha ∨ o.unitTag.front = '_') ∧
    ¬ o.unitTag.startsWith "__vcc_"

/-- The label of the static object `s` of the source units in the link
(`C.Linked.statics`): its name for a symbol of external linkage,
`Open.localLabel` of its unit's tag for a symbol of internal linkage or
an anonymous object of the unit, a string literal (the labels emission
gives the symbols, as `Open.ifaceOf`'s entries, and the literals: a literal's
symbol `.str.owner.N` gives the label `tag..str.owner.N`, #695). -/
def imageLabel (units : List (Opts × Ast.Program)) (s : C.Sym) : Option Label :=
  match s.unit with
  | none => some s.name
  | some u => units[u]?.map fun x => Open.localLabel x.1.unitTag s.name

/-- **A startup memory of the source that matches the loaded image**
`s₀` of `L` (PR 21's second review; ledger decision 49:d): beyond
`C.InitMem`,
* its blocks are the static objects' (`next`, `C.Linked.statics`: the
  symbols, then the units' anonymous static objects, the string
  literals): no block of the environment's own static storage
  (`C.EnvStatic`), so a block the image does not have (one filling the
  address space, say) is not assumed;
* a revealed block of a static object is at the address the link gives
  its label (`imageLabel`, `Open.addrNat`): a symbol's, or for an
  anonymous object of unit `u` the label `u`'s object gives it (a
  string literal `.str.owner.N` of the unit tagged `tag` is `tag..str.owner.N`);
* each byte of an object of the environment (an object the units declare
  and no unit defines) is the loaded byte at its address, as an integer
  (`C.EnvBytes` allows it).

The placement of the blocks that are not revealed is fixed by the initial
state's memory, `pin` (`ImageStart`). Nothing here asks two static objects
to be at different addresses: whether two blocks may share storage is the
memory model's (`C.Mem.Consistent`). The model does not let string
literals share the storage that C17 6.4.5p7 allows them to share: every
literal is a block of its own, and a consistent placement puts two
blocks whose lifetimes overlap at disjoint addresses
(docs/C-SEMANTICS.md, *Model choice: distinct storage*). So the pinned
memory (`pin`, whose `pins` put each literal's block whose label the
link places at that label's address, and say nothing of a literal whose
label it does not place) has a consistent placement only if the link
gives any two literals whose labels it places disjoint storage: the
compiler must merge no literals (no `SHF_MERGE` string sections, no tail
merging). For `Compile.compileObj`, under the statements' premises, the
pinned memory has a consistent placement (`Main.pin_consistent`): emission
gives each literal its own label and the layout gives the labels
disjoint extents. Letting literals share storage would change the
memory model, not this definition.

So a pointer that a foreign component stores at startup in an object our
units declare and use (a relocated `int *p = &x;`, `p` a symbol whose
source block the environment owns, the blocks whose bytes `ImageMem`
constrains) is integer bytes here, of no provenance. A unit's load of
those unchanged bytes as an object pointer rebuilds a pointer by
`C.Mem.IntToPtr`'s candidate rule (`C.Mem.Cand`), in the load's pointer
decode (`C.Mem.Decode`). When no block satisfies `C.Mem.Cand` at the
load (as can happen for `x` the component's private static object), the
pointer has empty provenance, and an otherwise supported load or store
through it in our
units is undefined in the source, and outside the slice-1 guarantee
(docs/TRUST.md; docs/C-SEMANTICS.md, *Restrictions*, 7). When the
pointed-to object is instead an external one that only the foreign
component defines and a unit declares and uses (`a` in a foreign
`int a[2]; int *p = a + 1;`), its startup block (`C.InitMem.blocks`,
`C.InitBlock.objEnv`) is shared and exposed (`C.ExportReach.sym`,
`C.InitMem.sharedIff`, `exposedShared`), so it is a candidate for an
address inside it, under that rule (docs/TRUST.md, *The source's initial
state*). -/
def ImageMem (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) (s₀ : MachineState) (m : C.Mem) :
    Prop :=
  m.next = S.statics.length ∧
  (∀ b s blk a, S.statics[b]? = some s → m.blocks b = some blk → blk.addr = some a →
    ∃ l, imageLabel units s = some l ∧ Open.addrNat L l = some a) ∧
  (∀ b s blk, S.syms[b]? = some s → m.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    ∀ i, i < blk.size → ∃ l a w, imageLabel units s = some l ∧ Open.addrNat L l = some a ∧
      X64.byte s₀.data.dmem (a + i) = some w ∧ blk.contents i = .int w)

/-- **The image's placement of the static objects' blocks** (PR 21's
fourth review, issue #29; ledger decision 49:d): for each static object
of the source units (`C.Linked.statics`) whose label the link places,
the recorded placement fact that its block starts at the label's address
(a `C.PlaceCon` comparing the block's start with that address, equal).
A placement of the memory (`C.Mem.Consistent`) respects every recorded
comparison, so with these it puts every such block at its address in
the image, revealed or not: the unspecified comparisons of unrevealed
addresses (`C.Mem.PtrEq.unknownMay`) and the addresses revealed later
(`C.Mem.Reveal`) are the image's. Nothing is revealed or exposed. -/
def pins (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) : List C.PlaceCon :=
  S.statics.zipIdx.filterMap fun (s, b) => do
    let a ← Open.addrNat L (← imageLabel units s)
    pure ⟨.blk b 0, .addr (BitVec.ofNat 64 a), true⟩

/-- A startup memory `m` with the image's placement of its blocks fixed
(`pins`, for the blocks whose labels have addresses in the link): the
memory of the statements' defined initial states (`ImageStart`'s
`.wait [] (pin units S L m)`; where `C.StartupOK` fails, the initial
state is `.wrong` instead). For the
compiler `Compile.compileObj` at `Target.x86_64_linux`, under the
statements' premises (`LinkedFrom`, `C.Linked.WF`, `Open.LinkLoaded`)
and for a startup memory `m` with `C.InitMem` and `ImageMem`, it has a
consistent placement (`C.Mem.Consistent`): `Main.pin_consistent`. For
`ImageStart`'s initial states, `Main.imageStart_consistent` gives, under
the same premises, either branch: `.wrong`, or `.wait [] m'` with a
consistent placement of `m'` (issue #733). -/
def pin (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) (m : C.Mem) : C.Mem :=
  { m with constraints := pins units S L ++ m.constraints }

/-- **The initial states of the source for the loaded image**: as
`C.openInit`'s (the linked units, the empty trace, the environment in
control with a startup memory, or undefined behaviour from startup if a
static initialiser is undefined, `C.StartupOK`), for a startup memory
that matches the image (`ImageMem`), and with the image's placement of
the static objects' blocks recorded in the initial state's memory
(`pin`); whether the static initialisers are defined is decided under
that placement (`C.StartupOK` of the pinned memory: the alignment that
converting an address constant asks, C17 6.3.2.3p7, is that of the
image's address; the initialiser's other operations are checked as
well, 6.6p9, 6.5.6p8). The statements choose their initial
state among them, and the safe-program corollary asks safety of these
only, not of startup states unrelated to the image. -/
def ImageStart (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) (s₀ : MachineState)
    (c : C.State × List C.Event) : Prop :=
  S.WF ∧ c.2 = [] ∧ ∃ m, C.InitMem S m ∧ ImageMem units S L s₀ m ∧
    ((C.StartupOK S (pin units S L m) ∧ c.1 = .wait [] (pin units S L m)) ∨
      (¬ C.StartupOK S (pin units S L m) ∧ c.1 = .wrong))

/-- **The boundary's ABI context** for units of interface `F`
(`Open.ifaceOf` of the linked source the statement reads), linked into
`L` with the stack `st`: the link's symbol addresses
(`Open.addrNat`), where a call out to the function `f` must go, and the
byte ranges of the objects with static storage duration whose type has a
volatile part that the units define, or declare and use, or retain
(`C.Linked.retained`; `Open.volRangesOf`), which an access of our instructions that performs
no source volatile access touches only by ending its block with
`forbidden` (`Abi.AccsMatch`). -/
def abiCtx (F : Open.Iface) (L : Link.Linked) (st : Link.Linked.Stack) : Abi.Ctx :=
  { addr := Open.addrNat L, volRanges := Open.volRangesOf L st F }

/-- **The boundary relation** the statements compare traces through: a
machine event against a block of C events (`Abi.EvMatch`) in the
context `abiCtx`. -/
def abiRel (F : Open.Iface) (L : Link.Linked) (st : Link.Linked.Stack) :
    Abi.X64Event → List C.Event → Prop :=
  Abi.EvMatch (abiCtx F L st)

/-! ## What linking asks of the foreign components

Theorem 1 says that the objects link (`TotalStatement`, its second
conjunct) with any foreign components that define the symbols the units
refer to and do not define, placed apart from them. The model's linker
(`Link.linkWith`) checks more than symbol resolution, so `ForeignFor` lists
what its checks ask of foreign code (a field per check, or several
for one check, as for `duplicateLabel`), and
`Placed` what its layout checks ask of the placement. `ForeignFor` is
stated in terms of the source units and the link model, never of the
compiled objects, so that no compiler can make it unsatisfiable by its
choice of labels. `Placed` reads the objects' sections (their number and
sizes), so the statement does not say that a placement exists: objects
too large for the address space would link at none (docs/TRUST.md,
*Known weakness of the link conjunct*). The link is the model's symbol
resolution by name: of a foreign definition of a symbol the units use it
asks the name, the binding, a function's arity and the section of an
object the units may modify; `ForeignFor.providerFits` and
`ForeignFor.providersApart` ask in addition the provider's kind, size,
alignment and section against the source's need (`need`), and that
the source extents of distinct names are apart. It does not ask a type
compatible with the units'
declarations (C17 6.2.7p2), which stays a foreign-code obligation. No model input carries a foreign
definition's C type: the refinement theorem's boundary relation
(`Abi.AbiMatch`) reads the ABI shapes of the source's C events, and
`Open.Iface` the object layout the units' own declarations give, not
C17 compatibility with foreign definitions. -/

/-- The names of external linkage the units define: a function with a
body, or an object (a tentative definition included, C17 6.9.2p2). -/
def definedNames (units : List (Opts × Ast.Program)) : List Label :=
  ((srcOf Target.x86_64_linux units).syms.filter fun s =>
    s.unit.isNone && (!((srcOf Target.x86_64_linux units).objDefs s).isEmpty || !((srcOf Target.x86_64_linux units).funDefs s).isEmpty)).map (·.name)

/-- The functions of external linkage the units define (with a body):
those a link of their objects exports (`Link.Linked.exported`). -/
def definedFuns (units : List (Opts × Ast.Program)) : List Label :=
  ((srcOf Target.x86_64_linux units).syms.filter fun s =>
    s.unit.isNone && !((srcOf Target.x86_64_linux units).funDefs s).isEmpty).map (·.name)

/-- **The symbols the units refer to and do not define**: every symbol
of external linkage of the linked units (`C.Linked.syms`: defined, or
declared and used by some unit, `C.usedSyms`, so an unused declaration
from a header is none) that no unit defines. The foreign components must
define them (`ForeignFor.defines`). The uses are those the frontend's
elaborated program keeps (`C.usedSyms`): an operand that constant
folding drops, as `b` in `1 ? &a : &b`, is none, though C17 6.9p5 still
asks the program for a definition of it. Asking the foreign components
for fewer definitions makes the conjunct stronger. -/
def foreignSyms (units : List (Opts × Ast.Program)) : List Label :=
  ((srcOf Target.x86_64_linux units).syms.filter fun s =>
    s.unit.isNone && ((srcOf Target.x86_64_linux units).objDefs s).isEmpty && ((srcOf Target.x86_64_linux units).funDefs s).isEmpty).map (·.name)

/-- The objects of external linkage that some unit declares with a type
that is not `const` (`C.constObj`) and no unit defines: a unit may store
to them (C17 6.7.3p7), so their foreign definitions must be writable
(`ForeignFor.writable`). -/
def writableNames (units : List (Opts × Ast.Program)) : List Label :=
  ((srcOf Target.x86_64_linux units).syms.filter fun s =>
    s.unit.isNone && ((srcOf Target.x86_64_linux units).objDefs s).isEmpty && ((srcOf Target.x86_64_linux units).funDefs s).isEmpty &&
      ((srcOf Target.x86_64_linux units).objDecls s).any fun d => !C.constObj d.2.type).map (·.name)

/-- **The compiler's label namespace**: the labels of the units' objects
other than the names of their external symbols. They are those starting
with `.Lv` (the local labels of functions: blocks, trampolines and ends),
with `__vcc_text.Lv`, `__vcc_rodata.Lv`, `__vcc_data.Lv` or `__vcc_bss.Lv`
(the sections' start labels), or with a unit's tag and a dot
(`tag.name`, the labels of internal symbols, `Open.localLabel`). It is
the compiler's own namespace, which the foreign components must avoid
(`ForeignFor.labelsApart`). Every label in it holds a dot, which no C
identifier does, so it is disjoint from the C identifiers of any unit,
ours or foreign (C17 7.1.3 reserves `__vcc_…` to the implementation,
but would not keep an implementation from giving such an identifier
external linkage; the dot does). C17 constrains identifiers, not the
labels of a foreign object.
`.L` is only the GNU assembler's convention for local labels (`as -L`
keeps them, and `.globl` can export one), and another compiler's local
symbols may fall in the namespace (GCC names a block-scope
`static int u1` the local symbol `u1.0`): the components must leave
such labels out. The namespace leaves out the rest of `__vcc_`, so the
driver's own startup code may define `__vcc_env_ret`
(`Driver.defaultEnvRet`). -/
def Reserved (units : List (Opts × Ast.Program)) (l : Label) : Prop :=
  l.startsWith ".Lv" ∨ (∃ s ∈ ["text", "rodata", "data", "bss"], l.startsWith ("__vcc_" ++ s ++ ".Lv")) ∨
    ∃ u ∈ units, l.startsWith (u.1.unitTag ++ ".")

/-- The objects `objs` as link components, the `i`-th placed at
`bases[i]` (`Object.component`), as `LinkedFrom` links them. -/
def placedComps (objs : List Backend.X64.Object) (bases : List (List Nat)) : List Link.Component :=
  (objs.zip bases).map fun (o, b) => o.component b

/-- Two placed pieces, `p` before `q` in the link's order, are apart:
the one the linker places first ends before the other starts, and is of
a section of the same rank or an earlier one: `.text` and `.rodata` (one
rank, in either order), then `.data`, then `.bss` (`SecKind.rank`). The linker sorts the pieces by base,
stably (`Link.sortBy`), so at equal bases `p` comes first. -/
def Apart (p q : Link.Piece) : Prop :=
  (p.base ≤ q.base → p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank) ∧
    (q.base < p.base → q.hi ≤ p.base ∧ q.kind.rank ≤ p.kind.rank)

/-! ## Contributions, needs and resolution (docs/design/COMMONS.md, section 3)

Symbol resolution is stated over what each input contributes to a name
(`Link.Contribution`: strong, weak, or a common request of a size and an
alignment), in link order: the units' first, then the foreign
components'. `Link.expectedResolution` gives the resolution static
linking gives each name: the unique strong definition, else the merged
storage of the commons, else the first weak definition. -/

/-- **The contributions of the `i`-th source unit**, from its AST: each
external function definition (with a body) is `strong` with `func`; each
external object definition is `strong`, except that a common one
(`GlobalVar.isCommonDef`) is `common size align`, the object's size at
x86-64 Linux (`C.objSize`, with the unit's composite table) and its
alignment as the frontend gives it (`GlobalVar.align`). Declarations
contribute nothing. The contributions are each unit's own, fixed before
the link (C17 6.9.2p1-2 classify each unit's definitions): a unit's
common is a request whether or not another unit defines the name
strongly. The classification assumes ordinary binding, as
`C.Linked.WF` gives (`noObjAttrs` for objects, `noFunAttrs` for
functions; both admit only default and hidden visibility): it reads no
binding, so a weak object or function definition
(`__attribute__((weak))`) would be `strong` here; a caller that
admits nonordinary binding needs a binding-aware one. -/
def sourceContributions (units : List (Opts × Ast.Program)) (i : Nat) : List Link.Contribution :=
  match units[i]? with
  | none => []
  | some (_, P) =>
    (P.globals.toList.filter fun g => g.linkage == .external && g.status != .declaration).map (fun g =>
      ({ name := g.symbol, func := false,
         form := if g.isCommonDef then .common ((C.objSize Target.x86_64_linux P.composites P.enums g.type.ty).getD 0) g.align
           else .strong } : Link.Contribution)) ++
    (P.functions.toList.filter fun f => f.linkage == .external && f.body.isSome).map fun f =>
      ({ name := f.symbol, func := true, form := .strong } : Link.Contribution)

/-- The contributions `cs` of the `i`-th input, each with its input
definition (`Link.InputDefId`): `nth` counts the earlier contributions of
the same name in `cs`. -/
def withInputIds (i : Nat) (cs : List Link.Contribution) : List (Link.InputDefId × Link.Contribution) :=
  cs.zipIdx.map fun (c, k) => (⟨i, c.name, ((cs.take k).filter (·.name == c.name)).length⟩, c)

/-- The input definitions of the foreign components, each with its
input definition (`Link.Component.inputDefs`), by the component's index
in the link, after the units (`units.length + j` for the `j`-th). -/
def foreignInputs (units : List (Opts × Ast.Program)) (foreign : List Link.Component) :
    List (Link.InputDefId × Link.SymDef) :=
  foreign.zipIdx.flatMap fun (c, j) => c.inputDefs (units.length + j)

/-- **The contributions of the link's inputs**: the source units' first,
in order (`sourceContributions`), then each foreign component's (one per
row of `Link.Component.defs`, in order, from its definitions' forms,
`Link.SymDef.contribution`), each with its input definition. -/
def inputContributions (units : List (Opts × Ast.Program)) (foreign : List Link.Component) :
    List (Link.InputDefId × Link.Contribution) :=
  ((List.range units.length).flatMap fun i => withInputIds i (sourceContributions units i)) ++
    (foreignInputs units foreign).map fun (x, d) => (x, d.contribution)

/-- **What the source asks of the storage or code of a name.** -/
inductive Need where
  /-- Code: the name is a function. -/
  | code
  /-- Storage of at least `size` bytes, aligned to `align`, which some
  unit may modify when `writable`. -/
  | storage (size align : Nat) (writable : Bool)
  deriving DecidableEq, Repr

/-- **What the source asks of the storage or code of interface name
`n`**, from every unit's declarations of it (`C.Linked.funDecls`,
`C.Linked.objDecls`, used or not): a function, code; an object, its size
(the largest complete one declared, `C.objSize`), its alignment (the
largest declared) and whether some unit may modify it (a declaration of
a type that is not `const`, `C.constObj`, as `writableNames` asks).
`none` for an object no unit declares with a complete type (the slice
refuses a used global of incomplete type; another declaration of it may
be incomplete, C17 6.2.7p3, 6.7.6.2p6). -/
def need (units : List (Opts × Ast.Program)) (n : Label) : Option Need :=
  let S := srcOf Target.x86_64_linux units
  let s : C.Sym := ⟨none, n⟩
  if !(S.funDecls s).isEmpty then some .code else
    match (S.objDecls s).filterMap fun (u, g) => C.objSize S.target (S.comps u) (S.enums u) g.type.ty with
    | [] => none
    | sz :: szs => some (.storage ((sz :: szs).foldl max 0) ((S.objDecls s).foldl (fun m d => max m d.2.align) 0)
        ((S.objDecls s).any fun d => !C.constObj d.2.type))

/-- **The interface names**: every symbol of external linkage of the
linked units (`C.Linked.syms` with no unit), data included: a name some
unit defines, or declares and uses. A name no unit defines or uses is
not one; for one that is, every unit's declarations of it count
(`need`). -/
def interfaceNames (units : List (Opts × Ast.Program)) : List Label :=
  ((srcOf Target.x86_64_linux units).syms.filter (·.unit.isNone)).map (·.name)

/-- The names whose commons a foreign regular definition provides: some
unit has a common definition (`GlobalVar.isCommonDef`) of `n`, and `n`'s
expected resolution is a regular provider of a foreign component. -/
def overriddenCommons (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : List Label :=
  -- The contributions are computed once, at the first common name, if any.
  let ics : Thunk (List (Link.InputDefId × Link.Contribution)) := Thunk.mk fun _ => inputContributions units foreign
  ((units.flatMap fun u => (u.2.globals.toList.filter (·.isCommonDef)).map (·.symbol)).eraseDups).filter fun n =>
    match expectedResolution ics.get n with
    | some (.regular x) => decide (units.length ≤ x.comp)
    | _ => false

/-- **The units as the link resolves them**: `srcJ`, with each common
definition of a name a foreign regular definition provides
(`overriddenCommons`) a retained declaration of it
(`C.Linked.overrideCommons`, a direct rewrite, not the attribute
semantics' `C.Linked.Resolves`): the object is then the environment's,
an entity of the source still (its block, `C.Linked.retained`), so a
foreign `int *p = &x;` dereferenced by our code reads the environment's
`x` (C17 6.6p9, 6.5.3.2p4). The refinement statements read it. -/
def srcAt (T : Target) (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : C.Linked :=
  (srcJ T units).overrideCommons (overriddenCommons units foreign)

/-- The piece `p` holds a label directive of `n` at the address `a`. -/
def LabelAt (p : Link.Piece) (n : Label) (a : Nat) : Prop :=
  ∃ sz, (a, (⟨.label n, sz⟩ : Link.SDir)) ∈ p.withAddrs

/-- **A provider fits a need**: the input definition `d` at the address
`a` of the piece `p` meets the need `k`, on the input definition's own
size (`SymDef.size`) and the room its piece has past `a`, not on the
output symbol's. For `code`, a function in `.text`, `a` inside the piece
(`p.base ≤ a < p.hi`); for `storage sz al w`, an object, `a` a multiple
of `al`, at least `sz` bytes (`sz ≤ d.size`), `[a, a + d.size)` inside
the piece, and the piece `.data` or `.bss`, or, when no unit may modify
the object, `.rodata`. A regular definition of size zero (no `.size`, or
`.size x, 0`) meets no positive storage need. -/
def ProviderFits : Need → Link.SymDef → Link.Piece → Nat → Prop
  | .code, d, p, a => d.func = true ∧ p.kind = .text ∧ p.base ≤ a ∧ a < p.hi
  | .storage sz al w, d, p, a => d.func = false ∧ a % al = 0 ∧ sz ≤ d.size ∧ p.base ≤ a ∧ a + d.size ≤ p.hi ∧
      (p.kind = .data ∨ p.kind = .bss ∨ (w = false ∧ p.kind = .rodata))

/-- **`L` realises the resolution `r` of `n`, meeting the need `k`, at
the address `a`.**
* Under `regular x`: the provider's input definition is `x`'s row
  (`Link.winningRow` of `L.inputs`, whose definition is
  `L.providerDef n`), and a label directive of `n` is at `a` in a piece
  of `L` that `x`'s component placed (`Link.Linked.owners`), where that
  definition fits the need (`ProviderFits`).
* Under `commonStorage size align`: `a` is the allocation's base, a
  multiple of `align`; its pieces (`Link.Linked.commonPieces`, the
  linker's) are pieces of the link (`L.pieces`) and `.bss` pieces,
  contiguous, exactly covering `[a, a + size)`, the first labelled `n`
  only, by a label directive at its start `a` (`LabelAt`), and the
  others unlabelled, and no
  other piece of `L` carries `n`; the need is storage, met by the first
  piece: no more bytes than it has, and an alignment dividing `a`. (When
  our units contribute the common, that piece is our source extent; the
  rest is the foreign tail.) -/
def RealizesStorageOrCode (L : Link.Linked) (n : Label) (k : Need) : Link.Resolution → Nat → Prop
  | .regular x, a => ∃ d, Link.winningRow L.inputs n = some (x, d) ∧
      ∃ (i : Nat) (p : Link.Piece), L.pieces[i]? = some p ∧ L.owners[i]? = some (some x.comp) ∧ LabelAt p n a ∧ ProviderFits k d p a
  | .commonStorage size align, a => a % align = 0 ∧
      ∃ p ps, (p :: ps) <:+: L.commonPieces ∧ (∀ q ∈ p :: ps, q ∈ L.pieces ∧ q.kind = .bss) ∧ p.base = a ∧
        p.labels = [n] ∧ LabelAt p n a ∧
        (∀ q ∈ ps, q.labels = []) ∧
        (∀ (i : Nat) q q', (p :: ps)[i]? = some q → (p :: ps)[i + 1]? = some q' → q.hi = q'.base) ∧
        ((p :: ps).map Link.Piece.size).sum = size ∧ (∀ q ∈ L.pieces, n ∈ q.labels → q = p) ∧
        ∃ sz al w, k = .storage sz al w ∧ sz ≤ p.size ∧ a % al = 0

/-- **The objects of distinct interface names do not overlap**: their
need extents `[a, a + sz)`, at the address `L` gives the name and of the
size of its need (`need`; functions excluded), are pairwise disjoint.
The extent is the source's, not the provider's: a foreign `x` of input
size 8 with `y` four bytes in is apart from `y` for two `int`
declarations, and not for an 8-byte declaration of `x`. -/
def ObjectsApart (L : Link.Linked) (need : Label → Option Need) (names : List Label) : Prop :=
  ∀ n ∈ names, ∀ m ∈ names, n ≠ m → ∀ sz al w sz' al' w' a a',
    need n = some (.storage sz al w) → need m = some (.storage sz' al' w') →
    Open.addrNat L n = some a → Open.addrNat L m = some a' → a + sz ≤ a' ∨ a' + sz' ≤ a

/-- **The symbol `n` of `L` has the value `a`**: exactly one directive
of `L`'s pieces labels `n` (the realiser's), and `L.addr n` is `a`. A
reference to `n` is evaluated from that value by the model's encoding of
the laid-out directives (`Link.Linked.exe`), as before; whether a
reference's encoding fits is the encoder's and the image check's. -/
def SymbolValue (L : Link.Linked) (n : Label) (a : Nat) : Prop :=
  ((L.pieces.flatMap Link.Piece.labels).count n = 1) ∧ L.addr n = some (Int64.ofNat a)

/-- The pieces `Link.linkWith commons` adds to the components `cs` for
their common allocations (`Link.commonAllocs`, `Link.commonPiecesFor`). -/
def commonPiecesOf (commons : List (Label × Nat)) (cs : List Link.Component) : List Link.Piece :=
  (Link.commonAllocs commons cs).flatMap fun (n, s, o, b) => Link.commonPiecesFor n s o b

/-- **A placement of the objects** at `bases` beside the foreign
components, with the common bases `commons`: one base per object and
one per section of each, each a multiple of its section's alignment; one
base for each name the components resolve to common storage
(`Link.commonResolved`), a multiple of the allocation's alignment (the
largest requested), and none for any other name; and every two pieces of
the link (the objects' sections, the foreign components' pieces and the
generated common pieces, `commonPiecesOf`, in `Link.linkWith`'s order)
apart, ending in the canonical lower half (at most `2 ^ 47`). It is the
layout the model's linker checks (`Link.Linked.wfErrors`: `layout`,
`tooHigh`; `Link.LinkError.commonBase`); the static linker chooses
one. -/
def Placed (objs : List Backend.X64.Object) (bases : List (List Nat)) (commons : List (Label × Nat))
    (foreign : List Link.Component) : Prop :=
  let cs := placedComps objs bases ++ foreign
  let ps := cs.flatMap (·.pieces) ++ commonPiecesOf commons cs
  bases.length = objs.length ∧
    (∀ (i : Nat) (o : Backend.X64.Object) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : Backend.X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0) ∧
    (∀ n s a, (n, s, a) ∈ Link.commonResolved cs → ∃ b, commons.filter (·.1 == n) = [(n, b)] ∧ b % a = 0) ∧
    (∀ e ∈ commons, ∃ s a, (e.1, s, a) ∈ Link.commonResolved cs) ∧
    (∀ p ∈ ps, p.hi ≤ 2 ^ 47) ∧ ps.Pairwise Apart

/-- `keepsLabel` over the contributions `ics` of a link whose foreign
components start at index `off`, computed only for a label of a
regular row. -/
def keepsLabelIn (ics : Thunk (List (Link.InputDefId × Link.Contribution))) (off j : Nat) (c : Link.Component)
    (l : Label) : Bool :=
  !(c.defs.any fun d => d.name == l && d.form == .regular) ||
    match expectedResolution ics.get l with
    | some (.regular x) => x.comp == off + j
    | _ => false

/-- The `j`-th foreign component `c` keeps its label of `l` through the
combined resolution: it defines `l` by no regular row, or its row of `l`
is the provider (`expectedResolution` over `inputContributions`). -/
def keepsLabel (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (j : Nat)
    (c : Link.Component) (l : Label) : Bool :=
  keepsLabelIn (Thunk.mk fun _ => inputContributions units foreign) units.length j c l

/-- **The foreign labels that survive resolution**: the labels of the
foreign components that the combined resolution keeps (`keepsLabel`),
over the units' contributions and the foreign components' together. -/
def keptLabels (units : List (Opts × Ast.Program)) (foreign : List Link.Component) : List Label :=
  -- The contributions are computed once, at the first label of a regular row, if any.
  let ics : Thunk (List (Link.InputDefId × Link.Contribution)) := Thunk.mk fun _ => inputContributions units foreign
  foreign.zipIdx.flatMap fun (c, j) => c.labels.filter (keepsLabelIn ics units.length j c)

/-- The winning foreign definition of `n` under the combined resolution,
with its input definition: the foreign row `expectedResolution` over
`inputContributions` names, if it names one. -/
def foreignWinner (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (n : Label) :
    Option (Link.InputDefId × Link.SymDef) :=
  match expectedResolution (inputContributions units foreign) n with
  | some (.regular x) => (foreignInputs units foreign).find? (·.1 == x)
  | _ => none

/-- A foreign label of `n` is at the address `a`: the combined
resolution of `n` is a regular provider of a foreign component, one of
whose pieces holds a label directive of `n` at `a`. -/
def ForeignAt (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (n : Label) (a : Nat) : Prop :=
  ∃ x c p, expectedResolution (inputContributions units foreign) n = some (.regular x) ∧ units.length ≤ x.comp ∧
    foreign[x.comp - units.length]? = some c ∧ p ∈ c.pieces ∧ LabelAt p n a

/-- **The provider of interface name `n` fits the source's need**
(`ForeignFor.providerFits`). If the combined resolution of `n` is a
foreign regular provider, that input definition (its component's `nth`
row of `n`) fits the need at a label of `n` in one of its component's
pieces (`ProviderFits`); if it is common storage, the need is storage,
of no more bytes than the largest request and an alignment dividing the
largest requested. A provider of ours is the compiler's. -/
def ProviderFor (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (n : Label) : Prop :=
  match expectedResolution (inputContributions units foreign) n with
  | some (.regular x) => units.length ≤ x.comp → ∃ k d c p a, need units n = some k ∧
      foreignWinner units foreign n = some (x, d) ∧ foreign[x.comp - units.length]? = some c ∧
      p ∈ c.pieces ∧ LabelAt p n a ∧ ProviderFits k d p a
  | some (.commonStorage s al) => ∃ sz al' w, need units n = some (.storage sz al' w) ∧ sz ≤ s ∧ al % al' = 0
  | none => True

/-- **Foreign components fit for the units** (with `commons` the common
bases, `envRet` the label the link model requires in foreign code of an
executable, `Link.linkWith`, and `prof` the link's profile): what the
checks of the model's linker ask of foreign code (a field per check, or
several for one, as for `duplicateLabel`), and, in `providerFits` and
`providersApart`, what the totality conclusion's provider fit and
disjointness ask.
Where the check reads the link after resolution, so does the field: it
reads the combined resolution of the units' contributions and the
foreign components' (`inputContributions`, `expectedResolution`,
`keepsLabel`), which the link's is, the units' objects contributing what
their source does. -/
structure ForeignFor (units : List (Opts × Ast.Program)) (foreign : List Link.Component)
    (commons : List (Label × Nat)) (envRet : Label) (prof : Link.Profile := .exe) : Prop where
  /-- They are foreign components (the link model's flag). -/
  isForeign : ∀ c ∈ foreign, c.foreign = true
  /-- `undefinedRef`: every symbol the units refer to and do not define
  has a definition, strong, weak or common, in a foreign component. -/
  defines : ∀ n ∈ foreignSyms units, ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = n
  /-- `multiplyDefined`: at most one strong definition of each name
  among the units' contributions and the foreign components' together. -/
  oneStrong : ∀ n, ((inputContributions units foreign).filter fun x => x.2.name == n && x.2.form == .strong).length ≤ 1
  /-- `badCommon`: every foreign common definition is valid
  (`Link.SymDef.commonValid`: an object, strong, of positive size and a
  positive power-of-two alignment, naming no label of its component),
  preempted and merged ones included. -/
  commonValid : ∀ c ∈ foreign, ∀ d ∈ c.defs, d.commonValid c = true
  /-- `defNotLabel`: every regular foreign definition, losers included,
  names a label of its component. -/
  defLabels : ∀ c ∈ foreign, ∀ d ∈ c.defs, d.form = .regular → d.name ∈ c.labels
  /-- `duplicateLabel`, before erasure: a foreign component has at most
  one label of each name it defines, which its rows of the name share. -/
  oneLabel : ∀ c ∈ foreign, ∀ d ∈ c.defs, c.labels.count d.name ≤ 1
  /-- `duplicateLabel`: a foreign label that is a name the units define
  is the label of a regular definition of its component, so the combined
  resolution decides whether it survives (`keepsLabel`). -/
  definedLabels : ∀ c ∈ foreign, ∀ l ∈ c.labels, l ∈ definedNames units →
    ∃ d ∈ c.defs, d.name = l ∧ d.form = .regular
  /-- `duplicateLabel`: the foreign labels that survive resolution and the
  labels of the common allocations (one per base) are distinct. -/
  labelsNodup : (keptLabels units foreign ++ commons.map (·.1)).Nodup
  /-- `duplicateLabel`: no foreign label that survives resolution is in
  the compiler's namespace (`Reserved`). -/
  labelsApart : ∀ l ∈ keptLabels units foreign, ¬ Reserved units l
  /-- `duplicateLabel`: no foreign definition, a common one included, is
  of a name in the compiler's namespace (`Reserved`): a foreign `.comm
  u1.slot,4,4` makes a label of that name in the link when common
  storage wins it (and none when a regular definition does), so the
  name is guarded before either outcome. -/
  defsApart : ∀ c ∈ foreign, ∀ d ∈ c.defs, ¬ Reserved units d.name
  /-- `envRet`: in an executable's link (`Link.Profile.exe`), the
  environment's return label is no name the units define, and a label
  that survives resolution of a `.text` piece of a foreign component. A
  shared object's link asks for no return label. -/
  envRetLabel : prof = .exe → envRet ∉ definedNames units ∧ ∃ (j : Nat) (c : Link.Component), foreign[j]? = some c ∧
    ∃ p ∈ c.pieces, p.kind = .text ∧ envRet ∈ p.labels ∧ keepsLabel units foreign j c envRet = true
  /-- `arity` (`Link.Linked.wfErrors`): a foreign function that wins the
  combined resolution has, if it has arity metadata
  (`Link.SymDef.arity`), an arity of at most six: the count of its fixed
  INTEGER-class parameters, metadata that bounds no call (a call of a
  variadic function may pass more arguments, related by `AbiMatch`). A
  check of the link model's own; abi-match PR C3 removes it (decision
  50), and this field with it. -/
  arity : ∀ n x (d : Link.SymDef), foreignWinner units foreign n = some (x, d) → d.func = true →
    ∀ k, d.arity = some k → k ≤ 6
  /-- `noArity`: a foreign function that wins the combined resolution of
  a symbol the units refer to and do not define gives its arity. A check
  of the link model's own; it goes with `arity` in abi-match PR C3
  (decision 50). -/
  hasArity : ∀ n ∈ foreignSyms units, ∀ x (d : Link.SymDef), foreignWinner units foreign n = some (x, d) →
    d.func = true → d.arity.isSome
  /-- `notOpaque` (and so `content` and `modifier`): every foreign piece
  holds labels (of size zero, as `Link.opaquePiece` makes them) and opaque
  bytes only (`Link.blank`). Stricter than the check, which takes labels
  of any size: a restriction of the representation (`Link.opaquePiece`
  makes labels of size zero) that the proof relies on. -/
  opaqueDirs : ∀ c ∈ foreign, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs,
    (∃ l, d = ⟨.label l, 0⟩) ∨ d.directive = .byteArray ByteArray.empty
  /-- `readOnlyObject`: a foreign label that survives resolution and
  names an object the units may modify (`writableNames`) is in a `.data`
  or `.bss` piece. Stricter than the check, which asks only that the
  object's extent overlap no loaded object's `.rodata` range
  (`Link.Linked.readOnlyObjects`; a link with no `.rodata` skips it). -/
  writable : ∀ (j : Nat) (c : Link.Component), foreign[j]? = some c → ∀ p ∈ c.pieces,
    ∀ l ∈ p.labels, keepsLabel units foreign j c l = true → l ∈ writableNames units → p.kind = .data ∨ p.kind = .bss
  /-- The provider of each interface name fits the source's need
  (`ProviderFor`): kind, extent, alignment and writability, for a foreign
  regular provider at its label and on its input definition's size, and
  for common storage against the largest request. -/
  providerFits : ∀ n ∈ interfaceNames units, ProviderFor units foreign n
  /-- The need extents of distinct interface names with foreign regular
  providers are disjoint (`ForeignAt`, `need`), as `ObjectsApart` asks. -/
  providersApart : ∀ n ∈ interfaceNames units, ∀ m ∈ interfaceNames units, n ≠ m →
    ∀ sz al w sz' al' w' a a', need units n = some (.storage sz al w) → need units m = some (.storage sz' al' w') →
      ForeignAt units foreign n a → ForeignAt units foreign m a' → a + sz ≤ a' ∨ a' + sz' ≤ a

/-- **Theorem 1 (totality), its statement** (docs/design/COMMONS.md,
section 3). Under options satisfying `Opts.TagOk`, every unit that
satisfies the totality premises `Accepted` compiles to the asm library's
checked program (`X64.Object`, whose `checked` field is the checker's
acceptance); and units that satisfy them, each under options satisfying
`Opts.TagOk` and the tags distinct, that link as C units under the
common rule (`srcJ`, `C.Linked.WF`), compile to objects such that
* each object contributes exactly what its source unit does
  (`sourceContributions`, as a multiset: the order within a unit is not
  resolution's), a common definition a common request of the source's
  size and alignment;
* they link (`Link.linkWith`) with any foreign components fit for them
  (`ForeignFor`) at any placement apart from them with any common bases
  for the names resolving to common storage (`Placed`), as an executable
  or as a shared object (`Link.Profile`), and the link exports exactly
  the functions the units define (`definedFuns`);
* the objects of distinct interface names lie apart (`ObjectsApart`);
* every interface name (`interfaceNames`) resolves in the link
  (`Link.Linked.resolution`) as static linking resolves it among the
  inputs (`expectedResolution` of `inputContributions`), and the link
  realises that resolution (`RealizesStorageOrCode`), meeting the
  source's need (`need`) at the symbol's address (`SymbolValue`).
The statement takes the premise as a parameter: `TotalIntakeStatement`
instantiates it with the intake, and `TotalWTStatement` with the pinned
frontend's `WellTyped` judgement and the named source predicates
(PLAN.md, *Totality*); both instances are proved (`Main.compile_total`,
`Main.compile_total_wt`). The pipeline's checks between passes
(`Compile.checkLowered`: `Typed`, `Scoped`, `Lc.Ok`) are internal
errors, so totality against `WellTyped` owes them: `WellTyped` with
`InSlice` implies `Typed` and `Scoped` (`Proof.WellTyped.typed_of`,
`Proof.WellTyped.scoped_of_wt`; `Main.total_of_passes`). -/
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

/-- **Theorem 1 (totality) for the intake, its statement.** Every unit
that passes the intake check (`Intake`: the first slice, `Typed` and
`Scoped`) and the first slice's implementation limits, `Bounds` (at
most 22 parameters of class INTEGER and 8 of class SSE, counted apart,
per defined function, used declaration and called function type;
objects and initialisers below
`2 ^ 62` bytes; every global's alignment a positive power of two) and `Names` (every symbol, other than a string
literal's `.str.owner.N` an initialiser takes the address of, an ASCII
identifier that is neither `_GLOBAL_OFFSET_TABLE_` nor starts with
`__vcc_` (`Names.nameOk`; other identifiers C17 7.1.3 reserves are
accepted), or a block-scope static object's
`name.owner.N` (`Names.blockStatic`: `name` taken by `Names.nameOk`, not `str`);
distinct symbols), compiles, under options satisfying `Opts.TagOk`, to
the asm library's checked program; and the objects of such units, each
under options satisfying `Opts.TagOk` and the tags distinct, that link
as C units, link with any foreign components fit for them
(`TotalStatement`). -/
def TotalIntakeStatement (compile : Compiler) : Prop :=
  TotalStatement compile (fun p => Intake p ∧ Frontend.Bounds p ∧ Frontend.Names p)

/-- **Theorem 1 (totality) against the frontend's judgement, its
statement** (PLAN.md, *Totality*; PR 21's fourth review). Every unit
that satisfies the pinned frontend's `WellTyped` judgement for x86-64
Linux (`LeanCFrontend.Check.WellTyped`, which `checkWellTyped` decides) and
the named source predicates, the first slice (`Slice.InSlice`), its
implementation limits (`Bounds`) and its names (`Names`), compiles,
under options satisfying `Opts.TagOk`, to the asm library's checked
program, and the objects of such linked units, each under options
satisfying `Opts.TagOk` and the tags distinct, link
(`TotalStatement`). Proved as `Main.compile_total_wt`: it follows from
`TotalIntakeStatement` with `WellTyped ∧ InSlice → Typed ∧ Scoped`
(`Proof.WellTyped.typed_of`, `Proof.WellTyped.scoped_of_wt`),
docs/TRUST.md, *Totality against the frontend's `WellTyped`*. The
target is not a parameter here: `InSlice` asks x86-64 Linux
(`Slice.targetName`), so `WellTyped` at another target would contradict
it and the statement would hold vacuously (docs/TRUST.md, *Target
genericity*). -/
def TotalWTStatement (compile : Compiler) : Prop :=
  TotalStatement compile (fun p => LeanCFrontend.Check.WellTyped Target.x86_64_linux p ∧ Frontend.Slice.InSlice p ∧
    Frontend.Bounds p ∧ Frontend.Names p)

/-- **Theorem 2 (refinement, separate compilation with foreign
components: the primary form), for a C-level target.** See the module
documentation, *Executables and shared objects* (the statement is of
either profile `prof`: an executable, or a shared object) and *What the
traces cover* there: the environment's
activity at the top level is related only as the operations of its next
call in, `exit` or `abort`. The source units are read for the C-level
target `T`, meant as one of the frontend's profiles (`srcOf`), as the
link resolves them (`srcAt`), for which `(srcAt T units foreign).WF`
asks them to have been
elaborated (`srcOf`: by the name, which among the profiles names `T`;
the values the units record, `sizeof` and the layouts, are taken as
given); the machine is the x86-64 instance (docs/TRUST.md,
*Target genericity*), and the main theorem is about
`Target.x86_64_linux` (`RefinesStatement`). -/
def RefinesAt (T : Target) (compile : Compiler) : Prop :=
  ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (Label × Nat)) (foreign : List Link.Component) (envRet : Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases commons foreign envRet L prof → (srcAt T units foreign).WF →
    let F := Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → E.imageArea x) →
    ∃ c₀, ImageStart units (srcAt T units foreign) L s₀ c₀ ∧
      RefinesBy (abiRel F L st) (Open.lts (Open.image L st F)) (Open.init s₀)
        (C.openLTS (srcAt T units foreign) E) c₀

/-- **Theorem 2, its statement for x86-64 Linux**: `RefinesAt` at the
C-level target of the x86-64 instance. -/
def RefinesStatement (compile : Compiler) : Prop := RefinesAt Target.x86_64_linux compile

/-- **Theorem 2' (no unexpected stuck states), its statement.** Under the
premises of Theorem 2, for units that pass the intake check (`Intake`), every machine
behaviour is permitted through the boundary relation (`abiRel`) by a
source behaviour that is not stuck: a stuck
machine (a failed state `failHw` or `unsupported`, or no step) is
possible only after a trace prefix at which the source reaches undefined
behaviour or the environment breaks its contract. The environment's
activity at the top level is related only as the operations of its next
call in, `exit` or `abort` (module documentation, *What the traces
cover*). The C-level target is x86-64 Linux, not a parameter as in
`RefinesAt`: the intake's `InSlice` asks it (`Slice.targetName`), so
with `(srcAt T units foreign).WF` at a target `T` of another name the statement
would say nothing of any link with a unit of ours (only of the
foreign-only links, `units = []`; docs/TRUST.md, *Target genericity*). -/
def NoStuckStatement (compile : Compiler) : Prop :=
  ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (Label × Nat)) (foreign : List Link.Component) (envRet : Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases commons foreign envRet L prof → (srcAt Target.x86_64_linux units foreign).WF →
    let F := Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st F)) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ bs ∧
          bt.ImprovesBy (abiRel F L st) bs ∧ ∀ tr, bs ≠ .stuck tr

/-- **The safe-program corollary, for a C-level target.** Under the premises of
Theorem 2, if no source execution from any initial state matching the
loaded image (`ImageStart`) reaches undefined behaviour (`Sem.Safe`), every machine behaviour is,
through the boundary relation (`abiRel`), a source behaviour, or extends
a trace prefix after which the environment broke its contract, or is a
stack-exhaustion fault after a trace chopped to a source trace prefix.
Safety is in the environment `E` (PLAN.md, *The correctness
theorems*, *Safety*): its contracts restrict its responses during an
external call (`C.Contract.allowed`) and, with nothing pending, its calls
into the units (`C.EnvSpec.topLevel`, PR 21's third review), so an
exported `int f(int x) { return 1 / x; }` can be safe in an environment
whose top-level caller never passes `0`, a call it forbids being the
environment's violation (`Beh.envBad`), not undefined behaviour. The
environment's activity at the top level is related only as the
operations of its next call in, `exit` or `abort` (module documentation,
*What the traces cover*). The C-level target `T` is a parameter, as in
`RefinesAt`. -/
def SafeAt (T : Target) (compile : Compiler) : Prop :=
  ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (Label × Nat)) (foreign : List Link.Component) (envRet : Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases commons foreign envRet L prof → (srcAt T units foreign).WF →
    let F := Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → E.imageArea x) →
    (∀ c₀, ImageStart units (srcAt T units foreign) L s₀ c₀ → Safe (C.openLTS (srcAt T units foreign) E) c₀) →
    ∃ c₀, ImageStart units (srcAt T units foreign) L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st F)) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcAt T units foreign) E) c₀ bs ∧
          (bt.SameBy (abiRel F L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel F L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel F L st) tt tr ∧ bs.HasPrefix tr)

/-- **The safe-program corollary, its statement for x86-64 Linux**:
`SafeAt` at `Target.x86_64_linux`. -/
def SafeStatement (compile : Compiler) : Prop := SafeAt Target.x86_64_linux compile

/-! ## Theorem 2D: a program with musl's `libc.so`

The joint statement for a dynamically linked program of two images, the
executable and musl's `libc.so` (docs/design/MUSL-SHARED.md, section
4.3; ledger 195, SQ2 (b)). The checked units in both images are
compiled by `compile`. The
process the loader starts is one link of both images' components, in
lookup order, with each image's definitions that it does not export,
and that image's references to them, qualified by the image
(`Link.qualName`), and each losing definition demoted
(`Link.demoteLosers`). The source is a resolution of all the units across
the two images, with the same names qualified (`C.Linked.ResolvesIn`,
`dynUnits`). That covers interposition, within these limits. Both images
hold checked units and foreign code. When the executable defines and
exports a name that `libc.so` also exports, such as `malloc`, the
executable's definition serves `libc.so`'s references that the loader
binds through its global lookup after the final relocation pass (its
eligible startup lookup). A reference that `libc.so` binds inside itself
does not reach it. musl's loader does not allocate through an
interposed allocator: `ldso/dynlink.c` defines `malloc`, `calloc`,
`realloc` and `free` as the hidden internal entry points
`__libc_malloc`, `__libc_calloc`, `__libc_realloc` and `__libc_free`
(declared in `src/include/stdlib.h`). Its bootstrap `calloc` is
`__libc_calloc` (`src/malloc/libc_calloc.c`, which compiles
`src/malloc/calloc.c` under that name), which reads the replacement
flag `__malloc_replaced`; the loader sets that flag after relocation
when its lookup of `malloc` finds a definition outside the loader
(`ldso/dynlink.c`). A program that defines `malloc` uses an extension: C17 reserves
the name for use as an identifier with external linkage (7.1.3p1), and
defining it is undefined there (7.1.3p2). musl supports replacing the
allocation functions. The joint statement admits a replacement only
within its premises: the executable's definitions are exported with
default visibility (`C.Linked.ImagesOK`), and `libc.so`'s references to
them are bound through the global lookup, which for checked code is the
PIC step's acceptance item (docs/design/MUSL-SHARED.md, the obligations
after T-S5). musl's own `malloc` is an alias of a `static` function
(`weak_alias(default_malloc, malloc)`, `src/malloc/lite_malloc.c`),
which resolution refuses (`C.Linked.AliasOK`) until the
static-target-alias step admits it.

The profile's PIE ruling (MUSL-SHARED.md, section 7, MUSL-SH-2) plans
a driver mode that requires the executable to be a PIE and refuses a
non-PIE dynamic link; the current driver has no such mode. The profile
has no copy relocations, and that is a separate planned check: being a
PIE does not ensure it, since GNU ld can emit an `R_X86_64_COPY` in a
PIE too (*PIE*, below).
For a name that the units of both images define, `libc.so`'s definition
loses: the references that the loader binds through its global lookup
bind to the executable's. ELF also binds some references inside their
own image: an exported protected definition is in `.dynsym`, so other
images' lookups can return it, and its own image's references bind to
it locally; a default-visibility definition's references can bind locally
too, under `-Bsymbolic-functions`. The earlier-image rule is about the
global lookups only, and `ImagesOK`'s default-visibility condition and
the machine restriction (*The restriction*, below) exclude the local
bindings of a losing name. `C.Linked.ImagesOK` admits such a name only when each image
exports it (`DynImage.exported`: the image's export list has it and no
unit makes it hidden) and every entry of it has default visibility and
none is common. Its other clauses ask lookup order, cross-image
references through default-visibility declarations to an exporting
image, at most one strong definition of a losing name in the losing
image, no alias to a losing target, a name that the environment
overrides defined by the units of one image only, and a name that a
foreign object of one image defines defined by no unit of another. A
program that fails one is refused. `ImagesOK` does not
check that `libc.so` binds none of its references to a losing name inside
itself: that is a fact about the machine code (*The restriction*,
below).
A run in which a call reaches the environment's `dlopen` entry is not
covered past that call. Nor is a run in which a call reaches the
environment's `dlsym` entry with a handle other than `RTLD_DEFAULT`.

How the statement carries these:

* **Namespaces.** Each image's non-exported definitions are its own;
  exported names bind across images by interposition. A name that image
  `i` defines (in a unit or a foreign component) and does not export
  (`DynImage.exports`, the image's dynamic symbol table, less what a unit
  makes hidden: `DynImage.exported`) is spelt `s$i` (`Link.qualName`,
  `DynImage.ren`) in every unit of `i` (`renProgram`: its external
  entries, references and alias targets) and every component of `i`
  (`Link.renameComp`: labels, mentions, definitions; a foreign
  component's included), on both sides, before anything else reads them.
  A name that image `i` refers to and does not define stays as written,
  whether or not its export list has it: an undefined import binds to
  another image's export or to the environment. When neither image
  exports `_init` and `_fini` (the synthetic export lists of
  `VerifiedCC/Compile/DynLocalTests.lean`), the executable's (a foreign
  `crti.o`'s) and `libc.so`'s are four names, each bound inside its
  image, and neither the admission (`ImagesOK.foreignOne`) nor the
  demotion sees a pair. The pinned gcc-built `libc.so` exports both:
  `readelf --dyn-syms -d` on it lists `_init` and `_fini` in `.dynsym`
  as weak, default-visibility functions at `0x1c916` and `0x1d29f`, and
  its `DT_INIT` and `DT_FINI` entries are those two addresses. That
  fixes the library's spelling only. The refusal needs both images to
  keep the public spelling: when the executable also exports the names
  that its foreign `crti.o` defines, and a `libc.so` unit defines them,
  `ImagesOK.foreignOne` refuses the program, a completeness limit
  (`DynLocalTests.exported_init_refused`, where both export lists have
  `_init`). When the executable does not export them, its definitions
  are qualified (`_init$0`) and `foreignOne` sees distinct names. The
  qualified spelling is one resolution accepts as a symbol
  (`C.ResolveOK.symSpell`), so it is not outside every name an image can
  spell: the premise `DynNamesFresh` refuses an image with a name
  containing `$`. Every use in the statement reads the qualified names
  (`dynUnits`, `dynEnv`, `dynImages`, `dynIface`, `dynComps`, the
  resolution and everything read from it, the loader's data objects
  `dynLoaderObjs`, and the environment's contracts for `dlopen` and
  `dlsym`, `dynSpellings`), but for `PreHandoffFree` and
  `OnlyLoaderNames`, which read the names as written and are so at least
  as strong as on the qualified ones. The alternative not taken is (ii),
  a narrow exception for the names both images define and neither
  exports, which leaves every other private name of one image visible to
  the other's references.
* **PIE.** The link model has no PIE mode and adds no load bias: the
  executable profile (`Link.Profile.exe`) is for a PIE or not, and each
  section is placed at the base it is given, which `BasesFit` asks only
  to be aligned, one base per section, supplied independently. For the
  real images those bases are each image's link-time addresses plus that
  image's own load bias, which the linked-image check ties to `P`. Three
  separate things make the real executable fit: the driver's link mode
  requires a PIE; the compiler's position-independent code; and the
  executable link check, which is to reject an `R_X86_64_COPY` in a PIE
  too (MUSL-SHARED.md, section 7, MUSL-SH-2; the current executable
  check, `VerifiedCC/Target/Elf.lean`, admits one).
  The fixtures place the executable near `0x401000` and `libc.so` near
  `0x7f0000000000` (`VerifiedCC/Compile/DynLoadedTests.lean`), farther
  apart than a 32-bit displacement reaches. Emission writes a call as
  `call f` (`rel32`, `Backend/X64/Seq.lean`), and the link model
  computes its target as the label's full address, so the model admits
  a direct call between the images that the real encoding cannot hold.
  `Link.link` refuses a relocation modifier (`f@PLT`,
  `LinkError.modifier`). In the real images such a call goes through a
  PLT stub and a GOT slot, foreign bytes; replayed instruction by
  instruction in `Open`, that transit would look like an external call,
  where the joint source has a call between checked units. The checked
  representation or projection of that transit, with its relocation
  width and actual target, and a real cross-image call fixture are the
  PIC step's acceptance item (MUSL-SHARED.md, the obligations after
  T-S5).
* **The restriction** is the one premise `C.Linked.ImagesOK` on the
  units. Its machine counterpart, that a losing image binds none of its
  references to the name inside itself, is a fact about the compiler's
  position-independent code and the real images, which the proof and the
  linked-image check owe; it is not a premise.
* **`dlopen`** (musl loads images at run time only through `dlopen`;
  `dlsym` loads nothing, and musl has no `dlmopen`): the premise on the
  environment gives its contract for `dlopen`, under either image's
  spelling of the name (`dynSpellings`), no precondition that holds. So a
  call that reaches that foreign entry, directly or through a pointer, is
  undefined in the source, and the refinement says nothing past it. The
  condition is on calls reaching the environment's entry, not on every
  call spelt `dlopen`. A load that foreign code starts on its own is the
  run assumption below.
* **`dlsym`**: the premise on the environment lets its contract for
  `dlsym` hold only of a call whose first argument is the null pointer,
  `RTLD_DEFAULT` in musl's `<dlfcn.h>` (`(void *)0`, a null pointer
  constant, C17 6.3.2.3p3, which converts to a null pointer). A call that reaches the entry with another handle is
  undefined in the source. The condition only restricts which calls the
  contract admits: it promises nothing about `dlsym`'s result. Any
  promise that a call returns the same winner as a relocation
  (`C.Linked.ResolvesIn`), or a pointer at all, needs a contract that
  says so and evidence about the real loader's lookup. With
  `RTLD_DEFAULT` musl's `dlsym` searches from the head of the global
  order (`do_dlsym` calls `find_sym2(head, s, 0, 0)`, `ldso/dynlink.c`).
  On the admitted runs (no image loaded by `dlopen`) that is the same
  global search order as the eligible startup relocations of the
  admitted profile, not the same lookup: relocation also binds a local
  symbol without a global search, asks a `JUMP_SLOT` for a definition
  (`need_def`), and can use the large-file spelling fallback.
  `dlsym` with `RTLD_NEXT`, or with a handle from `dlopen`, can return a
  losing definition, which the source does not have. On x86-64 musl's
  `dlsym` is assembly (`src/ldso/x86_64/dlsym.s`) and `dlopen` is the
  loader's (`ldso/dynlink.c`), both foreign, so a call of either from
  checked code, direct or through a pointer, reaches the environment's
  entry.
* **The resolution.** Theorem 2's well-formed units carry no symbol
  attributes but a visibility (`default` or `hidden`, which `Linked.WF`
  admits), so its source is one link and `C.openLTS (srcOf T units) E`
  has no choice to make. These units also have weak definitions and
  aliases (`libc.so`'s), so their source is a resolution. C17 leaves
  unspecified whether a call of a function with an inline definition
  uses it or the external definition (6.7.4p7); a resolution fixes one
  choice for each call position of a unit (`C.LinkChoice.inlineAt`).
  That choice is the compiler's, so the resolution is chosen first and
  the refinement is about it. The load premise and the footprint read
  `dynIface`, the interface of the units resolved across the images
  (aliases to their targets, a checked definition a foreign one
  overrides dropped) with no inline copy called, not of the chosen
  resolution, so the choice cannot make the load premise impossible.
  With no inline-only definition (`DynNoInlineOnly`, a completeness
  limit), every admitted resolution is that one, so `dynIface` is the
  chosen resolution's interface (`Open.ifaceOf (srcOf T R) (R.map (·.1.unitTag))`, which the target image
  reads; `VerifiedCC.Compile.DynIfaceAgree.dynIface_agree`).
  The premise that Theorem 2 states as `(srcOf T units).WF` is here that
  some admitted resolution is well formed, and the chosen one must be
  too. The units as written need not be well formed: two images may each
  define an exported name, as the two definitions of `f` in
  `VerifiedCC/Compile/DynLinkTests.lean`'s fixture do.
* **The loader's writes** (ledger 195 T a). The modelled run starts at
  a loaded state of `P` (`Open.LinkLoaded`), with the environment in
  control (`Open.init` is a `.wait` state). The trace has no loader
  program counter, no transition from process entry, and no required
  handoff. In the real process musl's loader, foreign code of `libc.so`
  (`ldso`), runs first: before it hands control to the executable it
  calls into checked libc and stores to some of libc's objects that
  checked code reads (`__malloc_replaced` is read by the bootstrap
  `calloc` before the loader may set it). The loader's contract
  (docs/TRUST.md, *The dynamic loader*) relates that real startup to the
  open trace; under it, the modelled observations of those calls and
  writes (calls in, loader writes, and the handoff marker when it is
  represented, below) are part of the open trace. The joint source lists the hidden objects the loader names
  directly (`dynSrc`, `Link.loaderDataObjs`, a conservative list of
  candidates), under their joint names (`dynLoaderObjs`: qualified, being
  private). The source's environment operations judge a loader write
  (`C.EnvOp.loaderWrite`): before the handoff, one integer byte per
  operation, within the listed object and only where it is writable.
  The target's (`Open.Ops.loaderWrite`) check only that the label is
  listed and the byte mapped.
  The private-object rule: the startup leaves a listed object private
  unless a block the environment reaches at startup holds a pointer to
  it or the environment owns it (`C.ExportReach`), and a checked unit's
  pointer to it, passed to the environment, shares it (the model's
  boundary rule).
  `OnlyLoaderNames` rules out a foreign component other than the
  loader's that names a listed object directly (a mention, an external
  name or a definition); it does not rule out a pointer to the object
  reaching foreign code, at startup through a reached block, or later
  through a checked unit. Being hidden, a listed object is not in
  `libc.so`'s dynamic symbol table, so `dlsym` cannot return it.
  Ordinary shared writes are separate: while the environment has
  control, an ordinary environment write (`C.EnvOp.write`) may modify a
  byte of a live, shared object that has an address, where the object is
  writable (`C.Mem.SharedAt`, `C.Block.WritableBytes`), a listed object
  once it is shared included. Sharing does not make a byte writable: a
  checked unit can share the address of the listed `const`
  `__libc_version`, and no ordinary write modifies it. (C17 governs the
  checked accesses: 6.5p7 for the types through which an object is
  accessed, 6.7.3p6 for modifying a `const` object.) The loader also
  writes `__environ`, which is exported: it is an ordinary shared object,
  which an ordinary environment write may modify under the same
  conditions. The target lists the same objects (`dynImage`). When the
  list is empty (`dynLoaderObjs`), the startup memory has
  `Mem.loaderOn` false, the trace has no `.handoff`, and a handoff is the
  environment's violation, as in any link with no list.
  The inventory script, which counts as foreign every object without a
  valid record of a `lean-cc` compile, scans its selected libc, CRT and
  archive inputs of the `lean-cc`-built `libc.so` (MUSL-SH-6) against the
  candidate spellings; that scan is pending until the build exists. The
  scan and `OnlyLoaderNames` are not interchangeable. The scan reads a
  larger candidate set (`__environ` included) over its own selected
  inputs; the premise reads the fixed list `Link.loaderDataObjs` over
  the foreign components of the joint inputs, less `ldso`. So a hit of
  the scan need not falsify the premise, and an empty scan, with its
  inputs complete, is sufficient evidence for the premise only on
  components that are the authenticated per-object components of both
  images (MUSL-SHARED.md, the `libc.so` check's acceptance item). It
  does not establish `OnlyLoaderNames` over an arbitrary executable's
  selected foreign inputs, which the application of the theorem checks
  (MUSL-SHARED.md, the application's acceptance item). In plain words:
  before the handoff the loader may write, byte by byte, the listed libc
  objects, which are hidden libc internals that no foreign code but the
  loader names directly, and it may write `__environ`, an ordinary
  shared object. The statement asserts refinement from the modelled
  loaded state, for the runs in which those writes are the loader's only
  writes to storage checked code reads. The connection from process
  entry to that loaded state is owed by the loader's contract and the
  image checks. That the loader hands off once,
  before it transfers to the executable's entry, writes none of the
  listed objects after it, and leaves the process as the modelled loaded
  state says on everything checked code reads before it, is the loader's
  contract, not a premise. That contract is about the real loader. The
  trace carries the handoff only as a marker (`C.EnvOp.handoff`,
  `Open.Ops.handoff`) in the operation list of an environment response
  at a boundary, a return to checked code or a call in; the foreign
  transfer to the executable's entry is no event of its own. So the
  marker is represented only when the list is nonempty, in a response
  at a boundary after the real handoff, and a run that reaches no boundary
  after the handoff has no marker in its trace.
* **RELRO.** With per-object foreign components (`DynImage`), a
  `PT_GNU_RELRO` range that spans several input objects is not
  represented in the joint link: `Link.link`'s candidates
  (`Link.Linked.relroCandidates`) drop a range that meets another
  component's piece. Theorem 2D does not need the modelled RELRO. A
  checked store reaches only a writable object (a modification of an
  object defined `const` is undefined, C17 6.7.3p6), and the image
  check's obligation (MUSL-SH-5, MUSL-SHARED.md's obligations list)
  refuses a writable extent of a checked unit that overlaps its image's
  `PT_GNU_RELRO`, so every writable checked object lies outside each
  image's RELRO. A checked store can also reach a foreign object through
  a declaration: the executable's file-scope declaration of `int x`
  with the external storage-class specifier, no unit defining `x`, and
  `x` in `libc.so`'s foreign data. A unit's writable extents
  (`Link.Component.writable`) include its declarations, so the check
  compares each one at its resolved provider's address with the
  provider image's RELRO range as musl rounds it, a foreign provider
  included, not only the extents defined in the consuming image. C17
  6.7.3p6 excludes modifying an object defined `const`; it does not
  exclude a store to a mutable object that ELF placed in RELRO. Foreign
  writes are the environment's.
* **The modelled footprint and the real run.** The statement has two
  premises on the loaded state: that it is a loaded state of `P` for the
  load interface (`Open.LinkLoaded` with `dynIface`), and that its
  footprint lies within the environment's image area (`E.imageArea`), so
  that the environment announces no allocation there. Both are about the
  state at which the modelled run starts. The statement does not connect
  that state to process entry: that musl's startup, from process entry
  until the modelled run begins, leaves such a state is the missing
  startup/run connection, to be supplied by the loader's contract and
  the real images' checks. The loader's work before that point is not in
  the trace. That connection is owed against the evolving state, not one
  snapshot. Before the handoff the loader calls checked code in a state
  that its own earlier writes changed: musl's stage 2b (`__dls2b`,
  `ldso/dynlink.c`) stores `libc.tls_size` (`libc` is the listed hidden
  `__libc`) and then calls `__copy_tls` (`src/env/__init_tls.c`) on the
  loader's `builtin_tls`, and `__copy_tls` reads `libc.tls_size`. A fully
  relocated initial `.bss` and the state after those writes differ, so
  each boundary before the handoff must agree with the modelled state as
  it is at that boundary. The kernel's `argv`, `envp` and auxiliary
  vector are storage that checked code reads through pointers (C17
  5.1.2.2.1p2 for the hosted `argv` strings). The startup memory has no
  block for them (`ImageMem`: no block of the environment's own static
  storage), and an announcement of them inside the executable's modelled
  stack interval breaks the footprint premise (`Open.footprint` holds
  the whole stack). How the stack boundary is chosen, how those objects
  are represented or announced, and a first-call fixture that reaches
  checked code with neither an environment violation nor source
  undefined behaviour are owed by the startup bridge (MUSL-SHARED.md,
  the obligations after T-S5).
* **Loading inside foreign code.** A restriction on the real runs to
  which the result applies, not a premise of the statement. In plain
  words: no foreign code loads an image at run time other than through a
  call of `dlopen` that the units make. The environment's contracts
  cannot see a load that foreign code starts on its own. musl's loader
  implements `dlopen` (`ldso/dynlink.c`), so it loads images after the
  handoff when `dlopen` is called; its startup path, the work it does
  before the handoff, starts no load after the handoff.
* **Hosted startup.** Joining the images makes `main` reachable by
  address once its block is shared; it does not change the type check
  at the call. musl 1.2.5's `libc_start_main_stage2`
  (`src/env/__libc_start_main.c`) calls `main` through a pointer of type
  `int (*)(int, char **, char **)`. When that caller is a checked unit,
  a `main` defined as `int main(void)` or `int main(int, char **)`, both
  hosted forms (C17 5.1.2.2.1p1), has a type not compatible with that
  one (6.7.6.3p15), so the call is undefined (6.5.2.2p9) and the source
  run ends before `main` is entered. When that caller is foreign, the
  call of `main` is a call in from the environment at the ABI, a
  different route. Either route needs the hosted startup adapter of
  MUSL-SHARED.md, section 4.3, with a test for each supported `main`
  form. The application of the theorem states which route it uses
  (MUSL-SHARED.md, the application's acceptance item). -/

/-- One image's inputs: its units with their options, the bases of their
objects' sections (as `LinkedFrom`'s), its foreign components, and the
names it exports (`exports`): the names of its accepted dynamic
definitions, the definitions in its dynamic symbol table that the
loader's global lookup accepts (`C.Images.exports`), which the
linked-image check authenticates against the real image (MUSL-SH-5).
Those accepted definitions are the authoritative input for both images.
For `libc.so` they are a subset of its `.dynsym`, which also holds
undefined entries. For the executable, `ld`'s export mechanisms (a
shared library on the link line referring to a definition of a PIE,
`--dynamic-list`, `-rdynamic`) export only definitions eligible for
export, so they describe the list only through what they produce. A name that
a unit of the image makes hidden is not exported, whatever the list says
(`DynImage.exported`). Each foreign component is built from one input
object of the image, the way the image check's commons evidence
components are, so that its external names (`Link.Component.extSyms`)
are that object's, which the check authenticates (for `libc.so`, the
MUSL-SH-5 check; docs/TRUST.md, *A foreign component's external
names*). The image check's merged foreign component, whose `extSyms`
are lossy, is not one. Some bytes of a real image come from no input
object: the linker creates them (the pinned `libc.so` has `.plt`,
`.got` and `.got.plt`). The check is to represent them as a residual
opaque component, as the commons check adds one beside its per-input
evidence components (`VerifiedCC/Target/ImageCommons.lean`),
authenticated against the image, and to keep it out of the input
references that `OnlyLoaderNames` and `dynEnv.bounds` read
(MUSL-SHARED.md, the `libc.so` check's acceptance item). A
`PT_GNU_RELRO` range that spans several such components is not
represented in the joint link (module documentation, *RELRO*). -/
structure DynImage where
  units : List (Opts × Ast.Program)
  bases : List (List Nat)
  foreign : List Link.Component
  exports : List String

/-- Image `img` defines `s`, as written: an external definition of one of
its units (an alias included, `C.definesExt`), or a definition of one of
its foreign components. -/
def DynImage.defines (img : DynImage) (s : String) : Bool :=
  img.units.any (fun u => C.definesExt u.2 s) || img.foreign.any fun c => c.defs.any (·.name == s)

/-- Hidden or internal visibility (`STV_HIDDEN`, `STV_INTERNAL`): the
image's static link keeps the symbol out of its dynamic symbol table.
Protected visibility does not keep a symbol out: an exported protected
definition is in `.dynsym`, and other images' lookups can return it,
though its own image's references bind to it locally (gABI, *Symbol
Visibility*); an export policy can still leave a protected definition
out of `.dynsym`. `C.Linked.ImagesOK.shared` refuses
a protected definition of a name both images define. -/
def hiddenVis (a : Ast.SymbolAttrs) : Bool :=
  a.visibility == some .hidden || a.visibility == some .internalVis

/-- **A unit of `img` makes `s` hidden**: an entry of the external symbol
`s` (its own or another C name's, `sharedGlobals`, `sharedFunctions`)
has hidden or internal visibility, in a unit that defines `s` or refers
to it (`C.liveUsedSyms`, `C.liveTypedRefs`, as `C.Linked.visOK` counts:
GCC emits no symbol for a declaration its unit does not use). The ELF
linker gives the image's symbol the most constraining visibility of its
input symbols (gABI, *Symbol Visibility*). -/
def DynImage.hidden (img : DynImage) (s : String) : Bool :=
  img.units.any fun u =>
    C.declLinkage u.2 s == some .external &&
      (C.definesExt u.2 s || (C.liveUsedSyms u.2 ++ C.liveTypedRefs u.2).contains s) &&
      ((u.2.globals.toList ++ u.2.sharedGlobals.toList).any (fun g => g.symbol == s && hiddenVis g.attrs) ||
        (u.2.functions.toList ++ u.2.sharedFunctions.toList).any fun f => f.symbol == s && hiddenVis f.attrs)

/-- **Image `img` exports `s`**: its list has `s` and no unit makes it
hidden. -/
def DynImage.exported (img : DynImage) (s : String) : Bool := img.exports.contains s && !img.hidden s

/-- **The joint spelling of image `i`'s name `s`**: qualified
(`Link.qualName`) when `img` defines `s` and does not export it, so that
it binds only inside the image; as written otherwise (exported, or not
the image's: a reference to another image's export, or to the
environment). -/
def DynImage.ren (img : DynImage) (i : Nat) (s : String) : String :=
  if img.defines s && !img.exported s then Link.qualName i s else s

/-- The rewriting of unit `P`'s references by `f`: a reference to a
symbol of external linkage in `P` is renamed, any other stays, as
resolution reads linkage (`C.Linked.refMap`); nothing is null and no
call is redirected (`C.RefMap`). -/
def renRefMap (f : String → String) (P : Ast.Program) : C.RefMap :=
  ⟨fun s => if C.declLinkage P s == some .external then f s else s, fun _ => false, fun _ _ => none⟩

/-- Attributes with the alias target renamed. -/
def renAttrs (r : C.RefMap) (a : Ast.SymbolAttrs) : Ast.SymbolAttrs := { a with aliasOf := a.aliasOf.map r.ren }

/-- An object entry renamed: its symbol, alias target and initialiser
(both forms, `C.mapInit`). -/
def renGlobal (r : C.RefMap) (g : Ast.GlobalVar) : Ast.GlobalVar :=
  { g with symbol := r.ren g.symbol, attrs := renAttrs r g.attrs, ownAttrs := g.ownAttrs.map (renAttrs r),
           init := g.init.map (C.mapInit r) }

/-- A function entry renamed: its symbol, alias target and body
(`C.mapStmt`). Its C name stays. -/
def renFun (r : C.RefMap) (f : Ast.FunctionDecl) : Ast.FunctionDecl :=
  { f with symbol := r.ren f.symbol, attrs := renAttrs r f.attrs, ownAttrs := f.ownAttrs.map (renAttrs r),
           body := f.body.map fun b => { b with body := C.mapStmt r b.body } }

/-- **Unit `P` with its external names renamed by `f`** (`renRefMap`):
every entry of a symbol of external linkage, the other C names'
included, every reference to one in a body or a static initialiser, and
every alias target. A reference through another C name of a symbol
(`.global s (some n)`), which `C.mapExpr` keeps, is outside the slice
(`slice.asm-shared`); an assembler template's text is not rewritten
(resolution asks a unit with one to be plain, `C.ResolveOK.asmPlain`). -/
def renProgram (f : String → String) (P : Ast.Program) : Ast.Program :=
  let r := renRefMap f P
  { P with globals := P.globals.map (renGlobal r), functions := P.functions.map (renFun r),
           sharedGlobals := P.sharedGlobals.map (renGlobal r), sharedFunctions := P.sharedFunctions.map (renFun r) }

/-- Image `img`'s units, as image `i` of the joint link: their names
spelt jointly (`DynImage.ren`). -/
def DynImage.qualUnits (img : DynImage) (i : Nat) : List (Opts × Ast.Program) :=
  img.units.map fun u => (u.1, renProgram (img.ren i) u.2)

/-- Image `img`'s foreign components, as image `i` of the joint link. -/
def DynImage.qualForeign (img : DynImage) (i : Nat) : List Link.Component :=
  img.foreign.map (Link.renameComp (img.ren i))

/-- **The units of both images**, the executable's first, with each
image's names spelt jointly (`DynImage.qualUnits`). -/
def dynUnits (exe lib : DynImage) : List (Opts × Ast.Program) := exe.qualUnits 0 ++ lib.qualUnits 1

/-- The foreign components of both images, the executable's first, with
each image's names spelt jointly. -/
def dynForeign (exe lib : DynImage) : List Link.Component := exe.qualForeign 0 ++ lib.qualForeign 1

/-- **The spellings of the name `s`** in the joint link: in the
executable's units and components, and in `libc.so`'s. -/
def dynSpellings (exe lib : DynImage) (s : String) : List String := [exe.ren 0 s, lib.ren 1 s]

/-- **The images, as binding across them sees them**, on the joint names:
unit `u` is in the executable (image `0`) or in `libc.so` (image `1`);
image `i` exports what its list has and its units do not make hidden
(`DynImage.exported`; a qualified name is in no list, `DynNamesFresh`);
a foreign component of image `i` defines what its definitions name. -/
def dynImages (exe lib : DynImage) : C.Images where
  image u := if u < exe.units.length then 0 else 1
  exports i s := if i = 0 then exe.exported s else if i = 1 then lib.exported s else false
  foreign i s := ((if i = 0 then exe.qualForeign 0 else if i = 1 then lib.qualForeign 1 else []).any
    fun c => c.defs.any (·.name == s))

/-- **The link environment** of the units, from the foreign components of
both images (`C.LinkEnv`), on the joint names: a name is undefined when
neither the units nor a foreign component defines it; a foreign strong
definition overrides; a foreign reference to a section bound `__start_n`
or `__stop_n` (a mention of its pieces, or one of its external names,
`Link.Component.extSyms`) asks for the bounds of `n`. -/
def dynEnv (exe lib : DynImage) : C.LinkEnv where
  undefined s := !(dynUnits exe lib).any (fun u => C.definesExt u.2 s) &&
    !(dynForeign exe lib).any fun c => c.defs.any (·.name == s)
  overrides s := (dynForeign exe lib).any fun c => c.defs.any fun d => d.name == s && !d.weak
  bounds n := (dynForeign exe lib).any fun c =>
    (c.refs ++ c.extSyms).contains ("__start_" ++ n) || (c.refs ++ c.extSyms).contains ("__stop_" ++ n)

/-- **The names of image `img` as written**: its units' symbols (every
entry's, the other C names' included), alias targets and references
(`C.usedSyms`, and the other C names' bodies'), its foreign components'
labels, mentions, external names and definitions, and its export list. -/
def DynImage.names (img : DynImage) : List String :=
  img.units.flatMap (fun u =>
    (u.2.globals.toList ++ u.2.sharedGlobals.toList).flatMap (fun g => g.symbol :: g.attrs.aliasOf.toList) ++
    (u.2.functions.toList ++ u.2.sharedFunctions.toList).flatMap (fun f => f.symbol :: f.attrs.aliasOf.toList) ++
    C.usedSyms u.2 ++ u.2.sharedFunctions.toList.flatMap C.fnRefs) ++
  img.foreign.flatMap (fun c => c.labels ++ c.mentions ++ c.extSyms ++ c.defs.map (·.name)) ++ img.exports

/-- **No name of either image is spelt as a qualified one could be**: none
holds a `$` (`Link.qualName`). So within each image the joint spelling
is one-to-one on its names, and a qualified name is none of the raw
names of either image and none of the other image's qualified names
(they end in `$0` and `$1`): no reference of one image reaches another's
private definition through it. Across the images the spelling is not
one-to-one, by design: an executable and `libc.so` that both export `f`
both keep the spelling `f`, which is how interposition binds.
A label that the compiler makes for an object (none holds a `$`, but the
statement does not ask) and that equals a qualified name would be a
second label of the link, which `Link.link` refuses
(`LinkError.duplicateLabel`). A program with such a name is refused, a
completeness limit; C17 allows `$` in an identifier only as an
implementation-defined character (6.4.2.1p1). -/
def DynNamesFresh (exe lib : DynImage) : Prop :=
  ∀ s ∈ exe.names ++ lib.names, '$' ∉ s.toList

/-- **No unit of either image has an inline-only definition**: a
definition with `inline` and external linkage whose unit has no
external definition of the function (C17 6.7.4p7), or a `gnu_inline`
one declared with both `inline` and the external storage-class
specifier (`Ast.FunctionDef.inlineOnly`). Every
admitted resolution of such units is then the one calling no inline
copy, so the interface the run reads (`Open.ifaceOf (srcOf T R) (R.map (·.1.unitTag))`) is the load
interface the premises read (`dynIface`;
`VerifiedCC.Compile.DynIfaceAgree.dynIface_agree`). A program with an
inline-only definition is refused, a completeness limit; the pinned
musl units, nauty and Quake have none. -/
def DynNoInlineOnly (exe lib : DynImage) : Prop :=
  ∀ u ∈ dynUnits exe lib, ∀ f ∈ u.2.functions.toList, f.definition ≠ .inlineOnly

/-- The image of each component of the joint link: the executable's
objects and foreign components first, then `libc.so`'s. -/
def dynCompImage (exe : DynImage) (j : Nat) : Nat :=
  if j < exe.units.length + exe.foreign.length then 0 else 1

/-- The objects `objs` placed at `bases` as `LinkedFrom` asks: one base
list per object and one base per section, each a multiple of its
section's alignment. -/
def BasesFit (objs : List Backend.X64.Object) (bases : List (List Nat)) : Prop :=
  bases.length = objs.length ∧
    ∀ (i : Nat) (o : Backend.X64.Object) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : Backend.X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0

/-- **The joint link's components**: the executable's objects and
foreign components, then `libc.so`'s, each image's names spelt jointly
(`Link.renameComp` by `DynImage.ren`, as the units' are, `dynUnits`),
each image's pieces marked as of its loaded object (`Link.inImage`: the
executable `0`, `libc.so` `1`), with each losing definition demoted
(`Link.demoteLosers`). The objects are those of the units as written;
the renaming is the link's. -/
def dynComps (exe lib : DynImage) (objsE objsL : List Backend.X64.Object) : List Link.Component :=
  Link.demoteLosers (dynCompImage exe)
    (Link.inImage 0 ((placedComps objsE exe.bases ++ exe.foreign).map (Link.renameComp (exe.ren 0))) ++
      Link.inImage 1 ((placedComps objsL lib.bases ++ lib.foreign).map (Link.renameComp (lib.ren 1))))

/-- **The joint link of compiled images.** Every unit of both images
compiles by `compile`; the objects are placed at their images' bases;
each image's own components bind each name once and request no common
(`Link.imageOwnOK`, on the names as written: the joint spelling is
one-to-one on them, `DynNamesFresh`); and the executable's objects, its
foreign components, `libc.so`'s objects and its foreign components
(`dynComps`) link as an executable (`Link.link`) into `P`, the process.
`envRet` is the joint link's label (for a label the executable defines
and does not export, its qualified spelling). -/
def DynLinkedFrom (compile : Compiler) (exe lib : DynImage) (envRet : Label) (P : Link.Linked) : Prop :=
  ∃ objsE objsL, exe.units.mapM (fun u => compile u.1 u.2) = .ok objsE ∧
    lib.units.mapM (fun u => compile u.1 u.2) = .ok objsL ∧
    BasesFit objsE exe.bases ∧ BasesFit objsL lib.bases ∧
    (∀ c ∈ exe.foreign ++ lib.foreign, c.foreign = true) ∧
    Link.imageOwnOK (placedComps objsE exe.bases ++ exe.foreign) = true ∧
    Link.imageOwnOK (placedComps objsL lib.bases ++ lib.foreign) = true ∧
    Link.link (dynComps exe lib objsE objsL) envRet .exe = .ok P

/-- **The loader's data objects in the joint link**: those of
`Link.loaderDataObjs` that a unit of `libc.so` defines (`C.definesExt`)
and `libc.so` does not export (`DynImage.exported`), spelt as
`libc.so`'s (`DynImage.ren`). Each is then qualified (`s$1`), a name
only `libc.so` defines (`DynNamesFresh`), so it marks one of
`libc.so`'s blocks and no executable object of the same name. A listed
name `libc.so`'s units do not define, or that it exports, is left out:
the loader's writes to it are not modelled as loader writes. A listed
object is private unless the startup or a boundary crossing shares it
(`dynSrc`); `OnlyLoaderNames` asks only that no other foreign component
name one directly. The list can be empty: a `libc.so` whose units define
no listed object, or export each one they define
(`DynLocalTests.local_crt_names` checks `dynLoaderObjs lib = []` for
one). Then `Mem.loaderOn` is false (`C.InitMem.loaderOn`), the trace has
no `.handoff` (`C.Mem.EnvOps.handoff` and `Open.Ops.handoff` each ask
for a nonempty list), and a handoff is the environment's violation
(`C.Mem.EnvBadOps.handoffBad`), as in any link with no list. -/
def dynLoaderObjs (lib : DynImage) : List Label :=
  (Link.loaderDataObjs.filter fun s => lib.units.any (fun u => C.definesExt u.2 s) && !lib.exported s).map
    (lib.ren 1)

/-- **The joint source** of the resolved units `R`: their link, listing
the loader's data objects (`dynLoaderObjs`). The environment may write a
listed object by a loader write (`C.EnvOp.loaderWrite`), which the
source's environment operations admit only before the handoff, as an
integer byte within the object where it is writable. The startup leaves
a listed object private unless a block the environment reaches there
holds a pointer to it or the environment owns it (`C.ExportReach`);
once it is shared, at startup or by a later boundary crossing, an
ordinary environment write (`C.EnvOp.write`) may also modify a byte of
it while the environment has control, where it is writable, as of any
live, shared object with an address. With an empty list
(`dynLoaderObjs`) the startup memory has `Mem.loaderOn` false, the
trace has no `.handoff`, and a handoff is the environment's violation
(`C.Mem.EnvBadOps.handoffBad`). -/
def dynSrc (T : Target) (lib : DynImage) (R : List (Opts × Ast.Program)) : C.Linked :=
  { srcOf T R with loaderObjs := dynLoaderObjs lib }

/-- **The joint process image**: `Open.image` of `P` listing the
loader's data objects (`dynLoaderObjs`), so that the target's environment
may write them (`Open.Ops.loaderWrite`, which checks that the label is
listed and the byte mapped) and hand off (`Open.Ops.handoff`). That a
loader write comes before the handoff, within the object, where it is
writable, is the source's to judge (`C.Mem.EnvOps`, `C.Mem.EnvBadOps`).
With an empty list (`dynLoaderObjs`) the target admits no handoff
(`Open.Ops.handoff` asks for a nonempty list), as the source's
`Mem.loaderOn` is then false and a handoff the environment's violation. -/
def dynImage (lib : DynImage) (P : Link.Linked) (st : Link.Linked.Stack) (F : Open.Iface) : Open.Image :=
  { Open.image P st F with loaderObjs := dynLoaderObjs lib }

/-- **An initial state of the joint statement**: `ImageStart` with the
joint source (`dynSrc`) in place of `srcOf T R`, so that the startup
memory marks the loader's data objects (`C.InitMem.loaderData`,
`C.InitMem.loaderOn`). The placement (`ImageMem`, `pin`) reads the
symbols and statics, which the list does not change. -/
def DynImageStart (T : Target) (lib : DynImage) (R : List (Opts × Ast.Program)) (P : Link.Linked)
    (s₀ : MachineState) (c : C.State × List C.Event) : Prop :=
  (dynSrc T lib R).WF ∧ c.2 = [] ∧ ∃ m, C.InitMem (dynSrc T lib R) m ∧ ImageMem R (srcOf T R) P s₀ m ∧
    ((C.StartupOK (dynSrc T lib R) (pin R (srcOf T R) P m) ∧ c.1 = .wait [] (pin R (srcOf T R) P m)) ∨
      (¬ C.StartupOK (dynSrc T lib R) (pin R (srcOf T R) P m) ∧ c.1 = .wrong))

/-- **No executable definition of a name the loader reaches before the
handoff** (`Link.preHandoffData`): neither the executable's units nor
its foreign components define one, so the loader's accesses before the
handoff, and the program's references after it that bind `__environ`,
reach `libc.so`'s object. A reference to an alias such as `environ` has
its own binding, which this premise does not constrain. It reads
the names as written: a definition the executable does not export would
be its own (qualified), but is refused too. -/
def PreHandoffFree (exe : DynImage) : Prop :=
  ∀ s ∈ Link.preHandoffData, (exe.units.any fun u => C.definesExt u.2 s) = false ∧
    ∀ c ∈ exe.foreign, ∀ d ∈ c.defs, d.name ≠ s

/-- **Only the loader names the loader's data objects**: no foreign
component of either image other than the loader's (`ldso`) names one
(`Link.loaderDataObjs`) directly. It is about names, not pointers: a
listed object that the startup shares (`C.ExportReach`), or a pointer to
it that a checked unit passes out after startup, can reach other foreign
code, and the source then treats the object as shared. A component names
`s` when a piece mentions it, when it is one of its external names
(`Link.Component.extSyms`, its input object's undefined non-local
symbols; a component is one input object, `DynImage`), or when it
defines it. The inventory script scans its selected libc, CRT and
archive inputs of the `lean-cc`-built `libc.so` (MUSL-SH-6) against the
candidate spellings, pending until that build exists. The scan is not
this premise: it reads a larger candidate set (`__environ` included)
over its own selected inputs, so a hit need not falsify the premise, and
an empty scan with complete inputs is sufficient evidence for it only on
components that are the authenticated per-object components of both
images (MUSL-SHARED.md, the `libc.so` check's acceptance item). That
scan does not establish this premise over an arbitrary executable's
selected foreign inputs, which the application of the theorem checks
(MUSL-SHARED.md, the application's acceptance item). It reads the
names as written: a mention by a component of `libc.so` is one of the
joint name, and a mention by one of the executable's, which does not
reach `libc.so`'s private object, is refused too. -/
def OnlyLoaderNames (exe lib : DynImage) (ldso : List Link.Component) : Prop :=
  ∀ c ∈ exe.foreign ++ lib.foreign, c ∉ ldso → ∀ s ∈ Link.loaderDataObjs,
    s ∉ c.mentions ++ c.extSyms ++ c.defs.map (·.name)

/-- The choice that calls no inline copy (C17 6.7.4p7): every call of an
inline-only function calls its external definition. -/
def extChoice : C.LinkChoice := ⟨fun _ f => f ++ "@inline", fun _ _ => false⟩

/-- The resolved units `L'` with the options of `units`. -/
def resUnits (units : List (Opts × Ast.Program)) (L' : C.Linked) : List (Opts × Ast.Program) :=
  (units.map (·.1)).zip L'.units

/-- **The load interface of the joint program**: the interface
(`Open.ifaceOf` of their source, `srcOf`) of its units after resolution across the images with every
call of an inline-only function calling its external definition
(`extChoice`). Resolution renames each alias reference to its target and
drops a checked definition a foreign one overrides, so the interface
asks for what the loaded process provides: a checked alias's address in
our code, not a foreign piece, and a foreign winner's object with the
units' declared size. The interface is fixed by this construction, so
it depends on no choice the compiler makes. That it equals the
interface of the chosen resolution (`Open.ifaceOf (srcOf T R) (R.map (·.1.unitTag))`, which the run reads)
follows from `DynNoInlineOnly`
(`VerifiedCC.Compile.DynIfaceAgree.dynIface_agree`). -/
def dynIface (T : Target) (exe lib : DynImage) : Open.Iface :=
  let R := resUnits (dynUnits exe lib)
    (((srcOf T (dynUnits exe lib)).demoteLosers (dynImages exe lib)).resolveWith (dynEnv exe lib) extChoice)
  Open.ifaceOf (srcOf T R) (R.map (·.1.unitTag))

/-- **Theorem 2D (refinement of a program with `libc.so`), for a C-level
target.** For the executable `exe` and `libc.so`'s inputs `lib`, compiled
by `compile` and linked into the process `P` (`DynLinkedFrom`), with no
name of either image spelt with a `$` (`DynNamesFresh`, so that each
image's private names, qualified on both sides, are apart), with no
inline-only definition (`DynNoInlineOnly`, so that the load interface
`dynIface` is the chosen resolution's), the
program admitted across the images (`C.Linked.ImagesOK`), with no
executable definition of a name the loader reaches before the handoff
(`Link.preHandoffData`), no foreign component other than the loader's
(`ldso`, among `libc.so`'s) naming one of the loader's data objects
(`Link.loaderDataObjs`), and some admitted resolution of its units well
formed: some resolution `L'` of the units across
the images (the compiler's choices of inline definitions) is such that,
for every environment whose contract for `dlopen` has no precondition
that holds and whose contract for `dlsym` holds only of a call with a
null first argument (`RTLD_DEFAULT`), under either image's spelling of
each name (`dynSpellings`), and for every loaded state of `P` for the
load interface (`Open.LinkLoaded` with `dynIface`) whose footprint lies
within the environment's image area (`E.imageArea`), the process, its
environment able to write
the loader's data objects before the handoff (`dynImage`), refines the
open semantics of `L'` listing them (`dynSrc`), from a joint initial
state (`DynImageStart`), as Theorem 2 states it of one link
(`RefinesAt`). The loaded state is a premise: the statement does not
connect it to process entry (module documentation, *The modelled
footprint and the real run*). Nor does it make the startup's call of
`main` a valid C call: with a checked `libc_start_main_stage2`, a
`main` defined in either hosted form (C17 5.1.2.2.1p1) is called
through the type `int (*)(int, char **, char **)`, compatible with
neither, so the call is undefined (6.5.2.2p9), and the application needs the hosted startup adapter (module documentation,
*Hosted startup*). The premise `ImagesOK` is implied by the existence of
an admitted well-formed resolution (`C.Linked.ResolvesIn` includes it);
it is stated separately so that the admission is visible. -/
def RefinesDynAt (T : Target) (compile : Compiler) : Prop :=
  ∀ (exe lib : DynImage) (ldso : List Link.Component) (envRet : Label) (P : Link.Linked),
    (∀ c ∈ ldso, c ∈ lib.foreign) →
    DynLinkedFrom compile exe lib envRet P → DynNamesFresh exe lib → DynNoInlineOnly exe lib →
    (srcOf T (dynUnits exe lib)).ImagesOK (dynImages exe lib) (dynEnv exe lib) →
    PreHandoffFree exe → OnlyLoaderNames exe lib ldso →
    (∃ L', (srcOf T (dynUnits exe lib)).ResolvesIn (dynImages exe lib) (dynEnv exe lib) L' ∧ L'.WF) →
    ∃ L', (srcOf T (dynUnits exe lib)).ResolvesIn (dynImages exe lib) (dynEnv exe lib) L' ∧ L'.WF ∧
      ∀ (E : C.EnvSpec) (st : Link.Linked.Stack) (s₀ : MachineState),
        let R := resUnits (dynUnits exe lib) L'
        (∀ n ∈ dynSpellings exe lib "dlopen", ∀ std log args V, ¬ (E.contract n).pre std log args V) →
        (∀ n ∈ dynSpellings exe lib "dlsym", ∀ std log args V, (E.contract n).pre std log args V →
          args.head? = some (.ptr { addr := some 0, blocks := [] })) →
        Open.LinkLoaded P st (dynIface T exe lib) s₀ .exe →
        (∀ x, Open.footprint P st (dynIface T exe lib) x → E.imageArea x) →
        ∃ c₀, DynImageStart T lib R P s₀ c₀ ∧
          let F := Open.ifaceOf (srcOf T R) (R.map (·.1.unitTag))
          RefinesBy (abiRel F P st) (Open.lts (dynImage lib P st F)) (Open.init s₀)
            (C.openLTS (dynSrc T lib R) E) c₀

/-- **Theorem 2D, its statement for x86-64 Linux.** -/
def RefinesDynStatement (compile : Compiler) : Prop := RefinesDynAt Target.x86_64_linux compile

end VerifiedCC.Main
