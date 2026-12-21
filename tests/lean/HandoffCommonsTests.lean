/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.HandoffCommons
import Main.Compose
import CompiledLoadedTests
import Driver.Build
import HandoffImage
import HandoffCommonsImage

/-!
# The common check's evidence as `LinkedFrom` (issue #1167)

`Main.Handoff.linkedFrom_of_checkCommons` turns a passing
`ImageCommons.checkFileCommons` into the statements' `Main.LinkedFrom
compileObj` premise, at the link addresses. Here:

* `checkCommons_consumed`: for any program `p` that `compileObj` compiles
  under `CompiledLoadedTests.opts` (unit tag `u`) to an object `o`, a
  passing common check of an image against `o`, with any witness and
  replayed objects, gives one link `L` that is the `LinkedFrom compileObj`
  witness, the link of the model the check accepted (with its commons and
  foreign components), the link `CommonEvidence` is about, and the link
  `ImageFacts` (its interface fit and well-formedness) is about. The
  compilation and the passing check are hypotheses: `compileObj` and the
  check's code read-back do not reduce in the kernel;
* `checkCommons_surplus`: the same with a surplus unit name, which has no
  object;
* `commonsImage_consumed`, `commonsImage_check`: `checkCommons_consumed`
  at a real image of this unit (`HandoffCommonsImage`, linked by GNU ld,
  with the driver's evidence of the link), whose hypotheses
  `commonsImage_check` evaluates on the same terms (evaluation, not
  proof): the unit compiles, and the common check passes; with one byte
  of the compiled `f` changed, it does not;
* `commonsImage_inputs`: the fixture's witness and unit note are the
  driver's (`CheckImage.commonInputs` of the fixture's image, map and
  input objects, at test time, with the unit replayed from its record as
  `lean-cc`'s checked link replays it), and, with the same link, the evidence
  collection refuses the unit replayed as the Handoff image fixture's was
  assembled (its printed assembly, with no lean-cc unit note), with the
  message pinned.

The unit has no common: this shows that the common check's hypotheses
can be met, not a common. A fixture with a common of ours is #1077's,
once the compiler emits `.comm`.
-/

namespace VerifiedCC.HandoffCommonsTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Compile VerifiedCC.Compile.CompiledLoadedTests

/-- **The common check's handoff, consumed** (coverage of
`linkedFrom_of_checkCommons`): for any program `p` that `compileObj`
compiles under `opts` to an object `o` (both hypotheses), a passing common
check of an image against `o` (any file, listing, interface `F`, witness
and replayed objects the check accepts, also a hypothesis) gives one link
`L` that is all of: the statements' `LinkedFrom compileObj` witness, with
common bases `commons` and foreign components `foreign`; the link, commons
and foreign components of the model `M` the check accepted (`modelCommons`
with no problems, at the check's focus `focusOf … (canonWitness w)`), each
foreign component marked foreign; the link `CommonEvidence` is about; and
the link the image facts are about: `L`'s interface fits (`objsFit`,
`declsFit`) and its well-formedness come from `ImageFacts` of that same
`L`. Its linked source is the units' (`srcAt_of_linkedFrom`). -/
theorem checkCommons_consumed {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (h : compileObj opts p = .ok o) {b : ByteArray} {listing : String} {contracts : List ImageCheck.ForeignFn}
    {envRet : Label} {start : Option Label} {F : Open.Iface} {protos : List ImageCheck.ForeignFn}
    {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (hc : ImageCommons.checkFileCommons b listing (Main.Handoff.unitsOf ["u"] [o]) contracts envRet start (some F)
      protos w uobjs = []) :
    ∃ L bases commons foreign, Main.LinkedFrom compileObj [(opts, p)] bases commons foreign envRet L ∧
      (∃ f R g M, ImageCommons.modelCommons f R (Main.Handoff.unitsOf ["u"] [o]) contracts envRet
          (ImageCommons.focusOf (Main.Handoff.unitsOf ["u"] [o]) uobjs (ImageCommons.canonWitness w)) g =
          .ok ([], M) ∧ M.L = L ∧ M.commons = commons ∧ M.foreign = foreign ∧
        ImageCommons.CommonEvidence (Main.Handoff.unitsOf ["u"] [o]) uobjs f R
          (ImageCommons.focusOf (Main.Handoff.unitsOf ["u"] [o]) uobjs (ImageCommons.canonWitness w)) g L) ∧
      (∀ c ∈ foreign, c.foreign = true) ∧
      Open.objsFit L F = true ∧ Open.declsFit L F = true ∧ L.wfErrors = [] ∧
      Main.srcAt LeanCFrontend.Target.x86_64_linux [(opts, p)] foreign =
        Main.srcOf LeanCFrontend.Target.x86_64_linux [(opts, p)] := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨f, R, _, foreign, commons, L, g, M, -, -, -, -, -, hm, -, hMf, hMc, hML, hF, hE, -, -, -, hfor, hL⟩ :=
    Main.Handoff.linkedFrom_of_checkCommons hobjs (Nat.le_refl _) hc
  obtain ⟨hof, hdf⟩ := hF.ifaceFits F rfl
  exact ⟨L, _, commons, foreign, hL, ⟨f, R, g, M, hm, hML, hMc, hMf, hE⟩, hfor, hof, hdf, hF.wf,
    Main.srcAt_of_linkedFrom hL _⟩

/-- **Surplus names** (coverage of `linkedFrom_of_checkCommons`'s
`objs.length ≤ names.length`): a passing common check of units named
`["u", "unused"]` against the one object `o` (the second name has no
object, and `unitsOf` drops it) still gives the `LinkedFrom compileObj`
witness of `p`'s one unit, at the link of the model the check accepted. -/
theorem checkCommons_surplus {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (h : compileObj opts p = .ok o) {b : ByteArray} {listing : String} {contracts : List ImageCheck.ForeignFn}
    {envRet : Label} {start : Option Label} {iface : Option Open.Iface} {protos : List ImageCheck.ForeignFn}
    {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (hc : ImageCommons.checkFileCommons b listing (Main.Handoff.unitsOf ["u", "unused"] [o]) contracts envRet start
      iface protos w uobjs = []) :
    ∃ L bases commons foreign M, Main.LinkedFrom compileObj [(opts, p)] bases commons foreign envRet L ∧
      M.L = L ∧ ∃ f R g, ImageCommons.modelCommons f R (Main.Handoff.unitsOf ["u", "unused"] [o]) contracts envRet
        (ImageCommons.focusOf (Main.Handoff.unitsOf ["u", "unused"] [o]) uobjs (ImageCommons.canonWitness w)) g =
        .ok ([], M) := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨f, R, _, foreign, commons, L, g, M, -, -, -, -, -, hm, -, -, -, hML, -, -, -, -, -, -, hL⟩ :=
    Main.Handoff.linkedFrom_of_checkCommons hobjs (by simp) hc
  exact ⟨L, _, commons, foreign, M, hL, hML, f, R, g, hm⟩

/-! ### A passing common check, by evaluation

`checkCommons_consumed`'s hypotheses are met by a real image, as
evaluated, not proved: `compileObj` and the check's code read-back do not
reduce in the kernel, so the theorem below keeps the compilation and the
check as hypotheses, and `commonsImage_check` evaluates them (when this
file is elaborated) on the very terms the theorem names: the unit parsed
from `CompiledLoadedTests.src`, its object, and `commonsProblems` of the
image of `HandoffCommonsImage` with its witness and replayed object. -/

/-- The foreign functions, prototypes and interface of the unit `p`, as
`lean-cc --check-image --c-unit` takes them (`CUnit.foreignOf`,
`CUnit.protosOfTagged`, `CUnit.ifaceOfTagged`), at the tag `u`. -/
def imageForeign (p : LeanCFrontend.Ast.Program) : List ImageCheck.ForeignFn := Driver.CUnit.foreignOf [p]
def imageProtos (p : LeanCFrontend.Ast.Program) : List ImageCheck.ForeignFn := Driver.CUnit.protosOfTagged [(p, "u")]
def imageIface (p : LeanCFrontend.Ast.Program) : Open.Iface := Driver.CUnit.ifaceOfTagged [(p, "u")]

/-- The common check of the bytes `b` against the object `o` of the unit
`p`: `checkFileCommons` with the fixture's listing, witness and replayed
object, the environment's return label `__vcc_env_ret`, the startup
symbol `_start`, and `p`'s foreign functions, interface and prototypes. -/
def commonsProblemsOf (b : ByteArray) (p : LeanCFrontend.Ast.Program) (o : Backend.X64.Object) :
    List ImageCheck.Problem :=
  ImageCommons.checkFileCommons b HandoffCommonsImage.listing (Main.Handoff.unitsOf ["u"] [o]) (imageForeign p)
    "__vcc_env_ret" (some "_start") (some (imageIface p)) (imageProtos p) HandoffCommonsImage.witness
    HandoffCommonsImage.unitObjs

/-- `commonsProblemsOf` the fixture's bytes. -/
def commonsProblems (p : LeanCFrontend.Ast.Program) (o : Backend.X64.Object) : List ImageCheck.Problem :=
  commonsProblemsOf HandoffCommonsImage.imageBytes p o

/-- **`checkCommons_consumed` at the fixture's image**: for the unit parsed
from `src` (`_hp`), compiled to `o`, a passing common check of the
fixture's image gives the `LinkedFrom compileObj` link that is the link of
the model the check accepted and the link the image facts are about. Its
three hypotheses are the terms `commonsImage_check` evaluates. -/
theorem commonsImage_consumed {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (_hp : IR.Lc.LowerTests.parse src = .ok p) (h : compileObj opts p = .ok o) (hc : commonsProblems p o = []) :
    ∃ L bases commons foreign, Main.LinkedFrom compileObj [(opts, p)] bases commons foreign "__vcc_env_ret" L ∧
      (∃ f R g M, ImageCommons.modelCommons f R (Main.Handoff.unitsOf ["u"] [o]) (imageForeign p) "__vcc_env_ret"
          (ImageCommons.focusOf (Main.Handoff.unitsOf ["u"] [o]) HandoffCommonsImage.unitObjs
            (ImageCommons.canonWitness HandoffCommonsImage.witness)) g = .ok ([], M) ∧
        M.L = L ∧ M.commons = commons ∧ M.foreign = foreign) ∧
      Open.objsFit L (imageIface p) = true ∧ Open.declsFit L (imageIface p) = true ∧ L.wfErrors = [] ∧
      Main.srcAt LeanCFrontend.Target.x86_64_linux [(opts, p)] foreign =
        Main.srcOf LeanCFrontend.Target.x86_64_linux [(opts, p)] := by
  unfold commonsProblems commonsProblemsOf at hc
  obtain ⟨L, bases, commons, foreign, hL, ⟨f, R, g, M, hm, hML, hMc, hMf, -⟩, -, hof, hdf, hwf, hsrc⟩ :=
    checkCommons_consumed h hc
  exact ⟨L, bases, commons, foreign, hL, ⟨f, R, g, M, hm, hML, hMc, hMf⟩, hof, hdf, hwf, hsrc⟩

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The fixture meets `commonsImage_consumed`'s hypotheses, by
evaluation** (when this file is elaborated; this is evaluation, not
proof): `HandoffCommonsImage.imageBytes` hash to the recorded
`imageSha256` (`Driver.Sha256`); `IR.Lc.LowerTests.parse src` gives a
unit `p`; `compileObj opts p` gives an object `o`; and `commonsProblems p
o`, the check `commonsImage_consumed` names, of those same `p` and `o`, is
`[]`. Control: with one byte of the compiled `f` changed
(`HandoffCommonsImage.fOffset`) the same check, `commonsProblemsOf`,
reports that the image's code is not the model's at `f`'s address
(`ImageError.code HandoffCommonsImage.fAddr`). -/
theorem commonsImage_check : True := by
  run_tac do
    expectEq (Driver.Sha256.hashBytes HandoffCommonsImage.imageBytes) HandoffCommonsImage.imageSha256
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let o ← match compileObj opts p with
      | .ok o => pure o
      | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    let ps := commonsProblems p o
    unless ps.isEmpty do throw (.error .missing s!"the common check fails: {ps.map toString}")
    let b := HandoffCommonsImage.imageBytes
    let bad := b.set! HandoffCommonsImage.fOffset (b.get! HandoffCommonsImage.fOffset ^^^ 0xff)
    let isCode (q : ImageCheck.Problem) : Bool := match q with
      | .image (.code a) => a == HandoffCommonsImage.fAddr
      | _ => false
    unless (commonsProblemsOf bad p o).any isCode do
      throw (.error .missing s!"the common check does not refuse f's changed byte as code at f: {(commonsProblemsOf bad p o).map toString}")
  trivial

/-! ### The fixture's evidence is the driver's -/

/-- The evidence collection (`CheckImage.commonInputs`) of the unit of
`o` replayed from `src` (`CheckImage.ReplaySrc`), for an image of the
fixture's and its map, passed directly (by default the static `ET_EXEC`
executable's), and the two input objects, written to a fresh scratch
directory: the witness, as `repr`, and the replayed objects' unit notes,
or the problems, each prefixed with `refused: `. -/
def inputsOf (o : Backend.X64.Object) (src : Driver.CheckImage.ReplaySrc)
    (image : ByteArray := HandoffCommonsImage.imageBytes) (map : String := HandoffCommonsImage.mapText) :
    IO (List String) := do
  let dir ← Driver.mkTempDir
  try
    IO.FS.writeBinFile (dir ++ "/start.o") (HandoffImage.ofHex HandoffCommonsImage.startObjHex)
    IO.FS.writeBinFile (dir ++ "/u.o") (HandoffImage.ofHex HandoffCommonsImage.unitObjHex)
    let us := Main.Handoff.unitsOf ["u"] [o]
    match ← Driver.CheckImage.commonInputs (us.map fun u => (u, src)) image (some map) (some dir)
        Driver.mkTempDir with
    | .error ps => return ps.map (s!"refused: {·}")
    | .ok (w, objs) => return reprStr w :: objs.map (·.note)
  finally
    IO.FS.removeDirAll dir

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The fixture's evidence is the driver's, and a unit with no lean-cc
unit note is refused** (by running the evidence collection when this file
is elaborated: it assembles the replayed unit with the host's `gcc`).
`CheckImage.commonInputs` of the fixture's image, map and input objects,
with the unit replayed as `lean-cc`'s checked link replays it, from its
record and compiled object (`ReplaySrc.record`, the record being the
fixture's unit note: `CheckImage.replayAsm`, the driver's assembly with
its note), gives exactly `HandoffCommonsImage.witness` and
the unit note of `unitObjs`. The replayed object's sections and symbols
are compared only by `regen.sh --check`, on the recorded toolchain: they
depend on the host assembler (GNU as's `.note.gnu.property`, for one).
Control: with the same image, map and input objects, and the unit
replayed from its printed assembly with no note (how the Handoff image
fixture's unit object, `HandoffImage`'s, was assembled), it refuses: the
replayed object carries no unit note. -/
theorem commonsImage_inputs : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let u ← match compileUnit opts p with
      | .ok u => pure u
      | .error e => throw (.error .missing s!"compileUnit fails: {reprStr e}")
    let note ← match HandoffCommonsImage.unitObjs with
      | [uo] => pure uo.note
      | _ => throw (.error .missing "the fixture does not have one replayed object")
    let got ← (inputsOf u.toObject (.record note u) : IO _)
    expectEq got (reprStr HandoffCommonsImage.witness :: HandoffCommonsImage.unitObjs.map (·.note))
    let bare ← (inputsOf u.toObject (.asm u.asm.print) : IO _)
    expectEq bare ["refused: unit u: its input in the link cannot be shown to be its object: its replayed object " ++
      "carries 0 lean-cc unit notes, not one"]
  trivial

/-! ### At a load bias (issue #1179)

`Main.Handoff.linkedFrom_of_checkCommons_at` at a consumer, and at the
fixture's position-independent executable (`HandoffCommonsImage.pie…`,
linked by GNU ld from the same two objects). -/

/-- The model the common check accepted, as the consumers below name it,
identified by the check's own stages: the evidence `g` that `gather`
collects from the file `f` for the units (with the contracts' and
prototypes' names, at the check's focus `focusOf … (canonWitness w)`),
and `modelCommons` of `f`'s view `R` with that `g` accepting, with no
problem, a model `M` whose placement is `ours`, whose link is `L`, with
the common bases `commons` and the foreign components `foreign`. -/
def Accepted (f : Elf.File) (R : LinkCheck.RawImage) (units : List ImageCheck.CompiledUnit)
    (contracts protos : List ImageCheck.ForeignFn) (envRet : Label) (w : CommonEvidence.InputWitness)
    (uobjs : List ImageCommons.UnitObj) (ours : List Component) (L : Linked) (commons : List (Label × Nat))
    (foreign : List Component) : Prop :=
  ∃ g M, ImageCommons.gather f units (Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name)))
      (ImageCommons.focusOf units uobjs (ImageCommons.canonWitness w)) uobjs = .ok g ∧
    ImageCommons.modelCommons f R units contracts envRet
      (ImageCommons.focusOf units uobjs (ImageCommons.canonWitness w)) g = .ok ([], M) ∧
    M.ours = ours ∧ M.L = L ∧ M.commons = commons ∧ M.foreign = foreign

/-- What `checkCommons_consumed_at` states of the bias `β`: the
`LinkedFrom compileObj` witness of `L` moved by `β`, at the placed bases
and the common bases moved by `β`, with the foreign components moved by
`β`; `L` moved by `β` as the `linkWith` of those moved common bases and
of the moved components `ours ++ foreign`; its initial data the reader's
view at `β` (`Elf.dataByteAt` of the bias relocations); every directive
of our moved code accepted against the moved view (`codeDirOk`, at
`R.shift β`); and it fits the interface `F` and is well formed. -/
def AtBiasConsumed (f : Elf.File) (R : LinkCheck.RawImage) (p : LeanCFrontend.Ast.Program) (ours : List Component)
    (L : Linked) (commons : List (Label × Nat)) (foreign : List Component) (envRet : Label) (F : Open.Iface)
    (β : Nat) : Prop :=
  Main.LinkedFrom compileObj [(opts, p)] ((ours.map fun c => c.pieces.map (·.base)).map (·.map (· + β)))
      (PieTransfer.Rebase.shiftCommons β commons) (foreign.map (·.rebase β)) envRet (L.rebase β) ∧
    linkWith (PieTransfer.Rebase.shiftCommons β commons) ((ours ++ foreign).map (·.rebase β)) envRet =
      .ok (L.rebase β) ∧
    InitMem (L.rebase β) (Elf.dataByteAt R f.biasRelocs β) ∧
    (∀ q ∈ (L.rebase β).pieces, q.foreign = false → q.kind = .text → ∀ x ∈ q.withAddrs,
      LinkCheck.codeDirOk (L.rebase β) (R.shift β) x.1 x.2 = true) ∧
    Open.objsFit (L.rebase β) F = true ∧ Open.declsFit (L.rebase β) F = true ∧ (L.rebase β).wfErrors = []

/-- **The common check's handoff at a load bias, consumed** (coverage of
`linkedFrom_of_checkCommons_at`): for any program `p` that `compileObj`
compiles under `opts` to an object `o`, a passing common check of an image
against `o` gives the file `f`, its view `R`, the placement `ours` and the
model it accepted (`Accepted`), whose link `L`, with its common bases and
foreign components, is a `LinkedFrom compileObj` witness at the placed
bases; and, for a PIE (`isPie`; the common check refuses a shared
object), at every bias `β` that `Elf.File.BiasOk` admits, what
`AtBiasConsumed` lists of `L` moved by `β`. -/
theorem checkCommons_consumed_at {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (h : compileObj opts p = .ok o) {b : ByteArray} {listing : String} {contracts : List ImageCheck.ForeignFn}
    {envRet : Label} {start : Option Label} {F : Open.Iface} {protos : List ImageCheck.ForeignFn}
    {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (hc : ImageCommons.checkFileCommons b listing (Main.Handoff.unitsOf ["u"] [o]) contracts envRet start (some F)
      protos w uobjs = []) :
    ∃ f R ours L commons foreign, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      (Main.Handoff.unitsOf ["u"] [o]).mapM (ImageCheck.place f.sections f.definedSymbols) = .ok ours ∧
      Accepted f R (Main.Handoff.unitsOf ["u"] [o]) contracts protos envRet w uobjs ours L commons foreign ∧
      Main.LinkedFrom compileObj [(opts, p)] (ours.map fun c => c.pieces.map (·.base)) commons foreign envRet L ∧
      (f.isPie = true → ∀ β, f.BiasOk β → AtBiasConsumed f R p ours L commons foreign envRet F β) := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨f, R, ours, foreign, commons, L, g, M, hp, hr, hu, hg, hm, hMo, hMf, hMc, hML, -, -, hL, hat⟩ :=
    Main.Handoff.linkedFrom_of_checkCommons_at hobjs (Nat.le_refl _) hc
  refine ⟨f, R, ours, L, commons, foreign, hp, hr, hu, ⟨g, M, hg, hm, hMo, hML, hMc, hMf⟩, hL,
    fun hpi β hβ => ?_⟩
  obtain ⟨A, hw, hLβ⟩ := (hat hpi).2 β hβ
  exact ⟨hLβ, hw, A.init, A.code, (A.fits F rfl).1, (A.fits F rfl).2, A.wf⟩

/-- **Surplus names at a load bias** (coverage of
`linkedFrom_of_checkCommons_at`'s `objs.length ≤ names.length`): a passing
common check of units named `["u", "unused"]` against the one object `o`
gives, for a PIE at every admissible bias, the moved `LinkedFrom
compileObj` witness of `p`'s one unit. -/
theorem checkCommons_surplus_at {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (h : compileObj opts p = .ok o) {b : ByteArray} {listing : String} {contracts : List ImageCheck.ForeignFn}
    {envRet : Label} {start : Option Label} {iface : Option Open.Iface} {protos : List ImageCheck.ForeignFn}
    {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (hc : ImageCommons.checkFileCommons b listing (Main.Handoff.unitsOf ["u", "unused"] [o]) contracts envRet start
      iface protos w uobjs = []) :
    ∃ (f : Elf.File) (L : Linked) (bases : List (List Nat)) (commons : List (Label × Nat))
      (foreign : List Component), Elf.parse b = .ok f ∧ (f.isPie = true → ∀ β, f.BiasOk β →
      Main.LinkedFrom compileObj [(opts, p)] (bases.map (·.map (· + β))) (PieTransfer.Rebase.shiftCommons β commons)
        (foreign.map (·.rebase β)) envRet (L.rebase β)) := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨f, _, _, foreign, commons, L, _, _, hp, -, -, -, -, -, -, -, -, -, -, -, hat⟩ :=
    Main.Handoff.linkedFrom_of_checkCommons_at hobjs (by simp) hc
  exact ⟨f, L, _, commons, foreign, hp, fun hpi β hβ => ((hat hpi).2 β hβ).2.2⟩

/-- **A misaligned bias is refused, at the consumer** (the common
alignments' constraint, `ImageFacts.commonAlign`, used): a passing common
check gives the file `f` and the link `L` of the model it accepted
(`Accepted`), a `LinkedFrom compileObj` witness, such that, for a PIE,
when `L` resolves a name to common storage of alignment `a`, no bias that
`a` does not divide is one `Elf.File.BiasOk` admits, so none is one the
handoff speaks of. -/
theorem checkCommons_misaligned {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (h : compileObj opts p = .ok o) {b : ByteArray} {listing : String} {contracts : List ImageCheck.ForeignFn}
    {envRet : Label} {start : Option Label} {iface : Option Open.Iface} {protos : List ImageCheck.ForeignFn}
    {w : CommonEvidence.InputWitness} {uobjs : List ImageCommons.UnitObj}
    (hc : ImageCommons.checkFileCommons b listing (Main.Handoff.unitsOf ["u"] [o]) contracts envRet start iface
      protos w uobjs = []) :
    ∃ f R ours L commons foreign, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      Accepted f R (Main.Handoff.unitsOf ["u"] [o]) contracts protos envRet w uobjs ours L commons foreign ∧
      Main.LinkedFrom compileObj [(opts, p)] (ours.map fun c => c.pieces.map (·.base)) commons foreign envRet L ∧
      ∀ n s a β, f.isPie = true → L.resolution n = some (.commonStorage s a) → ¬ a ∣ β → ¬ f.BiasOk β := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨f, R, ours, foreign, commons, L, g, M, hp, hr, -, hg, hm, hMo, hMf, hMc, hML, -, -, hL, hat⟩ :=
    Main.Handoff.linkedFrom_of_checkCommons_at hobjs (Nat.le_refl _) hc
  exact ⟨f, R, ours, L, commons, foreign, hp, hr, ⟨g, M, hg, hm, hMo, hML, hMc, hMf⟩, hL,
    fun n s a β hpi hra hnd hβ => hnd ((hat hpi).1 n s a hra β hβ)⟩

/-- `checkCommons_misaligned` at a hypothetical common of alignment 8192,
stricter than a page: when the accepted model's link resolves `c` to it
in a PIE, the page-aligned bias 4096 is not admitted. -/
example {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o) {b : ByteArray}
    {listing : String} {contracts : List ImageCheck.ForeignFn} {envRet : Label} {start : Option Label}
    {iface : Option Open.Iface} {protos : List ImageCheck.ForeignFn} {w : CommonEvidence.InputWitness}
    {uobjs : List ImageCommons.UnitObj}
    (hc : ImageCommons.checkFileCommons b listing (Main.Handoff.unitsOf ["u"] [o]) contracts envRet start iface
      protos w uobjs = [])
    (hcommon : ∀ f R ours L commons foreign, Elf.parse b = .ok f →
      Accepted f R (Main.Handoff.unitsOf ["u"] [o]) contracts protos envRet w uobjs ours L commons foreign →
      f.isPie = true ∧ L.resolution "c" = some (.commonStorage 8 8192)) :
    ∃ f, Elf.parse b = .ok f ∧ ¬ f.BiasOk 4096 := by
  obtain ⟨f, R, ours, L, commons, foreign, hp, -, hA, -, hmis⟩ := checkCommons_misaligned h hc
  obtain ⟨hpi, hra⟩ := hcommon f R ours L commons foreign hp hA
  exact ⟨f, hp, hmis "c" 8 8192 4096 hpi hra (by decide)⟩

/-- The common check of the PIE's bytes `b` against the object `o` of the
unit `p`: `commonsProblemsOf`'s, with the PIE's listing, witness and
replayed object. -/
def pieProblemsOf (b : ByteArray) (p : LeanCFrontend.Ast.Program) (o : Backend.X64.Object) :
    List ImageCheck.Problem :=
  ImageCommons.checkFileCommons b HandoffCommonsImage.pieListing (Main.Handoff.unitsOf ["u"] [o]) (imageForeign p)
    "__vcc_env_ret" (some "_start") (some (imageIface p)) (imageProtos p) HandoffCommonsImage.pieWitness
    HandoffCommonsImage.pieUnitObjs

/-- `pieProblemsOf` the fixture's PIE. -/
def pieProblems (p : LeanCFrontend.Ast.Program) (o : Backend.X64.Object) : List ImageCheck.Problem :=
  pieProblemsOf HandoffCommonsImage.pieImageBytes p o

/-- **`checkCommons_consumed_at` at the fixture's PIE**: for the unit
parsed from `src` (`_hp`), compiled to `o`, a passing common check of the
PIE gives the placement and the model it accepted (`Accepted`, with the
PIE's witness and replayed object), whose link is a `LinkedFrom
compileObj` witness, and, at every admissible bias, what `AtBiasConsumed`
lists of that link moved. Its hypotheses are the terms `pieImage_check`
evaluates, which also evaluates that the PIE is `ET_DYN`. -/
theorem pieImage_consumed {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (_hp : IR.Lc.LowerTests.parse src = .ok p) (h : compileObj opts p = .ok o) (hc : pieProblems p o = []) :
    ∃ f R ours L commons foreign, Elf.parse HandoffCommonsImage.pieImageBytes = .ok f ∧ f.toRawImage = .ok R ∧
      (Main.Handoff.unitsOf ["u"] [o]).mapM (ImageCheck.place f.sections f.definedSymbols) = .ok ours ∧
      Accepted f R (Main.Handoff.unitsOf ["u"] [o]) (imageForeign p) (imageProtos p) "__vcc_env_ret"
        HandoffCommonsImage.pieWitness HandoffCommonsImage.pieUnitObjs ours L commons foreign ∧
      Main.LinkedFrom compileObj [(opts, p)] (ours.map fun c => c.pieces.map (·.base)) commons foreign
        "__vcc_env_ret" L ∧
      (f.isPie = true → ∀ β, f.BiasOk β →
        AtBiasConsumed f R p ours L commons foreign "__vcc_env_ret" (imageIface p) β) := by
  unfold pieProblems pieProblemsOf at hc
  exact checkCommons_consumed_at h hc

section
/-- `Elf.File.BiasOk` decided, for `pieImage_check` only (a local
instance): its `isPie` case, a multiple of `biasAlign` with every load,
page-rounded and moved, ending by `2 ^ 47`. -/
local instance biasOkDecidable (f : Elf.File) (β : Nat) : Decidable (f.BiasOk β) := by
  unfold Elf.File.BiasOk; infer_instance

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The PIE meets `pieImage_consumed`'s hypotheses, by evaluation**
(when this file is elaborated; evaluation, not proof):
`HandoffCommonsImage.pieImageBytes` hash to the recorded
`pieImageSha256`; they parse to an `ET_DYN` file (`isPie`) with
`biasAlign` 4096, at which `Elf.File.BiasOk` admits the biases 4096 and
`2 ^ 47 - 8192` (at which the last load, page-rounded and moved, ends
exactly at `2 ^ 47`) and refuses 8 (not a multiple of 4096) and
`2 ^ 47 - 4096` (a multiple, at which that load would end beyond
`2 ^ 47`);
and `pieProblems p o`, of the unit `p` parsed from `src` and its object
`o`, is `[]`. Control: with one byte of the compiled `f` changed
(`HandoffCommonsImage.pieFOffset`) the same check reports that the image's
code is not the model's at `f`'s link address
(`ImageError.code HandoffCommonsImage.pieFAddr`). -/
theorem pieImage_check : True := by
  run_tac do
    expectEq (Driver.Sha256.hashBytes HandoffCommonsImage.pieImageBytes) HandoffCommonsImage.pieImageSha256
    let f ← match Elf.parse HandoffCommonsImage.pieImageBytes with
      | .ok f => pure f
      | .error e => throw (.error .missing s!"the PIE does not parse: {e}")
    expectEq f.isPie true
    expectEq f.biasAlign 4096
    expectEq (decide (f.BiasOk 4096)) true
    expectEq (decide (f.BiasOk (2 ^ 47 - 8192))) true
    expectEq (decide (f.BiasOk 8)) false
    expectEq (decide (f.BiasOk (2 ^ 47 - 4096))) false
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let o ← match compileObj opts p with
      | .ok o => pure o
      | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    let ps := pieProblems p o
    unless ps.isEmpty do throw (.error .missing s!"the common check of the PIE fails: {ps.map toString}")
    let b := HandoffCommonsImage.pieImageBytes
    let bad := b.set! HandoffCommonsImage.pieFOffset (b.get! HandoffCommonsImage.pieFOffset ^^^ 0xff)
    let isCode (q : ImageCheck.Problem) : Bool := match q with
      | .image (.code a) => a == HandoffCommonsImage.pieFAddr
      | _ => false
    let qs := pieProblemsOf bad p o
    unless qs.any isCode do
      throw (.error .missing s!"the common check does not refuse f's changed byte in the PIE as code at f: {qs.map toString}")
  trivial
end

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The PIE's evidence is the driver's** (by running the evidence
collection when this file is elaborated, as `commonsImage_inputs` does):
`CheckImage.commonInputs` of the PIE, its map and the two input objects,
with the unit replayed from its record, gives exactly
`HandoffCommonsImage.pieWitness` and the unit note of `pieUnitObjs`.
Control: with bytes that are not an ELF file in place of the PIE, and the
same map and input objects, the collection refuses, so `inputsOf` reads
the image it is given. -/
theorem pieImage_inputs : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let u ← match compileUnit opts p with
      | .ok u => pure u
      | .error e => throw (.error .missing s!"compileUnit fails: {reprStr e}")
    let note ← match HandoffCommonsImage.pieUnitObjs with
      | [uo] => pure uo.note
      | _ => throw (.error .missing "the fixture does not have one replayed object for the PIE")
    let got ← (inputsOf u.toObject (.record note u) HandoffCommonsImage.pieImageBytes
      HandoffCommonsImage.pieMapText : IO _)
    expectEq got (reprStr HandoffCommonsImage.pieWitness :: HandoffCommonsImage.pieUnitObjs.map (·.note))
    let junk ← (inputsOf u.toObject (.record note u) (ByteArray.mk #[0, 1, 2, 3])
      HandoffCommonsImage.pieMapText : IO _)
    expectEq junk ["refused: ELF: truncated: the ELF identification needs 16 bytes at offset 0x0, but the file has 4"]
  trivial

end VerifiedCC.HandoffCommonsTests
