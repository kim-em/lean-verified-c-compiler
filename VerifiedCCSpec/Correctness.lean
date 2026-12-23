/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Compile.Error
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCCSpec.Target.X64.Open
import VerifiedCCSpec.Target.X64.Abi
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
  object's extent not overlap the `.rodata` hull (and which a link with
  no `.rodata` skips). -/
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

end VerifiedCC.Main
