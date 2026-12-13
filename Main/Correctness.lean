/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Target.Open
import VerifiedCC.C.Closed
import VerifiedCC.Frontend.Typed1
import VerifiedCC.Frontend.Bounds1
import VerifiedCC.Frontend.Names1
import VerifiedCC.Proof.Progress.Scope
import LeanX86Asm.Program.Names

/-!
# The main theorems: their statements

PLAN.md requires the refinement and totality theorems to be stated here,
in a form a reader can audit without reading the proofs.

The milestone-3 compiler is being built (docs/design/COMPILER-ARCH.md):
its passes, and the per-pass lemmas the theorems compose from, are not
proved yet. PLAN.md forbids a `sorry` or a placeholder theorem, so each
theorem is stated here as a definition of its statement (`…Statement :
Prop`). `Main/Compose.lean` proves each of them *from* hypotheses that
name the owning lane's lemma (COMPILER-ARCH.md, section 4, *How they
compose*). When the lanes deliver their lemmas, the theorems
`compile_total`, `compile_refines` and `compile_no_stuck` are added here
as `theorem compile_refines : RefinesStatement := …`, and listed in
`scripts/main-theorems.txt`. Until then `scripts/main-statements.txt`
lists the statements, so that `scripts/statement-deps.sh` already tracks
the constants they depend on (docs/design/HYGIENE.md).

Everything a statement mentions is a definition of the trusted base
(docs/C-SEMANTICS.md, docs/TARGET-SEMANTICS.md), the compiler
`Compile.compileUnit` (inside the success hypothesis only), or a
definition in this file.

## Reading the refinement statement

Units `units` (each with its options, among them the unit tag) compile
(`compileUnit`); their objects, placed at `bases`, link with the foreign
components `foreign` (GCC output, the C library, the startup files) into
`L` (`Link.link`, which checks symbol resolution and the unit tags'
distinctness, `duplicateLabel`); the source units link (`C.Linked.WF`);
and the image of `L` is loaded (`Open.LinkLoaded`: `Link.LinkLoaded`,
the boundary's addresses and a guard of at least a page, and every object
our units declare and the foreign components define at least as large as
their declarations, `Open.objsFit`); and the environment `E` keeps its
allocations out of the loaded image (`E.imageArea` covers
`Open.footprint`: the stack with the 16 bytes below it, the `.text` hull,
our pieces and the symbol table's objects; decision 12). Then some initial state `c₀` of the open
semantics of the source units exists (`C.openInit`: a startup memory
`m₀`, `C.InitMem`, with the environment in control and the empty trace,
or undefined behaviour from startup if a static initialiser is undefined,
`C.StartupOK`) from which every behaviour of the machine (`Open.lts`, the
C semantics' events) is permitted by a behaviour of the linked C units
(`C.openLTS`, whose states carry the trace so far, which the contracts
see; the target checks no contract and has none) in every environment
that keeps the contracts `E` (`Sem.Refines`, `Sem.Beh.Improves`): it is
one of them, or
it extends a trace prefix after which some source execution reaches
undefined behaviour or the environment breaks its contract, or it is a
stack-exhaustion fault after a prefix of a source trace. Calls between
our units are internal on both sides and have no event. The foreign
components are the environment: their conformance to the calling
convention is the target lifting's (trusted), their behaviour is `E`.
If some source execution reaches undefined behaviour with an empty trace,
the guarantee is vacuous for that environment (PLAN.md).

## The intake predicate

Theorem 2' is stated for units that pass the intake check (`Intake`): the
first slice (`Slice1.InSlice1`, which `lower` decides, rejecting the unit
otherwise) and the facts `Frontend.Typed1` and `Proof.Progress.Scoped1`,
which the frontend's elaboration guarantees and the pipeline checks after
lowering (`Compile.checkLowered`, an internal error if they fail). Lane A
proves progress of the source (`C.progress1_units`) under `Typed1` and
`Scoped1`.
-/

namespace VerifiedCC.Main

open CFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile

/-- The linked C program of a list of units (each with its options). -/
def srcOf (units : List (Opts × Ast.Program)) : C.Linked :=
  { target := Target.x86_64_linux, units := units.map (·.2) }

/-- The interface of the units with the environment, at the target: the
foreign functions they call (with the signature of their prototyped
declarations, `Open.extOf_lookup`), their functions' entries at the
labels emission gives them (unit-qualified for internal linkage,
`Open.localLabel`), and the objects they declare that no unit defines,
with their declared sizes. -/
def ifaceOf (units : List (Opts × Ast.Program)) : Open.Iface :=
  Open.ifaceOf (srcOf units) (units.map (·.1.unitTag))

/-- **The intake predicate** of a unit: the first slice, with the typing
and scoping facts `Typed1` and `Scoped1` (see the module documentation). -/
def Intake (p : Ast.Program) : Prop :=
  Frontend.Slice1.InSlice1 p ∧ Frontend.Typed1 p ∧ Proof.Progress.Scoped1 p

/-- **The link of compiled units.** Every unit compiles by `compile`
(the statements below pass `compileUnit`); the objects, the `i`-th
placed at `bases[i]`, one base per section (`Obj.component` places
only the sections that have a base), each a multiple of its section's
alignment (`ObjSection.align`: the objects of a section are aligned
relative to its start; the linker honours a section's `sh_addralign`, and
the linked-image check compares it, `LinkCheck.alignErrors`), are linked, in order and
before the foreign components `foreign`, into `L`; `envRet` is the label
the link model requires in foreign code (`Link.link`; the open semantics
does not use it). The compiler is a parameter so that its body is not
part of what the statements depend on (docs/design/HYGIENE.md, *Elided
bodies*): the statements hold of whatever it computes. -/
def LinkedFrom (compile : Opts → Ast.Program → Except CompileError Backend.X64.Obj) (units : List (Opts × Ast.Program))
    (bases : List (List Nat)) (foreign : List Link.Component) (envRet : Label) (L : Link.Linked) : Prop :=
  ∃ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs ∧ bases.length = objs.length ∧
    (∀ (i : Nat) (o : Backend.X64.Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : Backend.X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0) ∧
    (∀ c ∈ foreign, c.foreign = true) ∧
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L

/-- A unit tag the asm library accepts as the prefix of the labels
`tag.name` of internal symbols: a plain name (`LeanX86Asm.Names.isPlain`)
starting with a letter or `_`, not with the compiler's reserved prefix
`__vcc_` (lane E's `NamesOk.tag`). The driver chooses such tags (`u1`,
`u2`, …). -/
def _root_.VerifiedCC.Compile.Opts.TagOk (o : Opts) : Prop :=
  LeanX86Asm.Names.isPlain o.unitTag = true ∧ (o.unitTag.front.isAlpha ∨ o.unitTag.front = '_') ∧
    ¬ o.unitTag.startsWith "__vcc_"

/-- **Theorem 1 (totality), its statement.** For a unit tag the asm
library accepts (`Opts.TagOk`), every unit that satisfies the
totality premises `Accepted` compiles to the asm library's checked
program (`X64.Obj`, whose `checked` field is the checker's acceptance).
The premises are the frontend's `WellTyped` and the named source
predicates `Slice1.InSlice1` and `Bounds1` (COMPILER-ARCH.md, section 4);
`WellTyped` (lean-c-frontend milestones 5 and 6) does not exist yet, so
the statement takes the predicate as a parameter, and the theorem will be
stated for the conjunction. The pipeline's checks between passes
(`Compile.checkLowered`: `Typed1`, `Scoped1`, `Lc.Ok`) are internal
errors, so totality owes them: `WellTyped` is to imply `Typed1` and
`Scoped1` (`Main.total_of_passes`). -/
def TotalStatement (Accepted : Ast.Program → Prop) : Prop :=
  ∀ (o : Opts) (p : Ast.Program), o.TagOk → Accepted p → ∃ obj, compileUnit o p = .ok obj

/-- **Theorem 1 (totality) for the intake, its statement.** Every unit
that passes the intake check (`Intake`: the first slice, `Typed1` and
`Scoped1`) and the first slice's implementation limits, `Bounds1` (at
most six parameters per function type; objects and initialisers below
`2 ^ 62` bytes) and `Names1` (every symbol an ASCII identifier, not
reserved, C17 7.1.3; distinct symbols), compiles, for every unit tag
the asm library accepts, to the asm library's checked program. -/
def TotalIntakeStatement : Prop :=
  TotalStatement (fun p => Intake p ∧ Frontend.Bounds1 p ∧ Frontend.Names1 p)

/-- **Theorem 2 (refinement, separate compilation with foreign
components: the primary form), its statement.** See the module
documentation. -/
def RefinesStatement : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compileUnit units bases foreign envRet L → (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf units) x → E.imageArea x) →
    ∃ c₀, C.openInit (srcOf units) c₀ ∧
      Refines (Open.lts (Open.image L st (ifaceOf units))) (Open.init s₀) (C.openLTS (srcOf units) E) c₀

/-- **Theorem 2' (no unexpected stuck states), its statement.** Under the
premises of Theorem 2, for units that pass the intake check (`Intake`), every machine
behaviour is permitted by a source behaviour that is not stuck: a stuck
machine (a failed state `failHw` or `unsupported`, or no step) is
possible only after a trace prefix at which the source reaches undefined
behaviour or the environment breaks its contract. -/
def NoStuckStatement : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compileUnit units bases foreign envRet L → (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf units) x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, C.openInit (srcOf units) c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf units) E) c₀ bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr

/-- **The safe-program corollary, its statement.** Under the premises of
Theorem 2, if no source execution from any initial state reaches
undefined behaviour (`Sem.Safe`), every machine behaviour is a source
behaviour, or extends a trace prefix after which the environment broke
its contract, or is a stack-exhaustion fault after a source trace
prefix. -/
def SafeStatement : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compileUnit units bases foreign envRet L → (srcOf units).WF → Open.LinkLoaded L st (ifaceOf units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf units) x → E.imageArea x) →
    (∀ c₀, C.openInit (srcOf units) c₀ → Safe (C.openLTS (srcOf units) E) c₀) →
    ∃ c₀, C.openInit (srcOf units) c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf units) E) c₀ bs ∧
          (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

end VerifiedCC.Main
