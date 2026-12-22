/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Handoff
import Main.Compose
import CompiledLoadedTests
import Driver.CUnit
import Driver.Sha256
import HandoffImage

/-!
# The checker's evidence as `LinkedFrom` (docs/design/IMAGE-CHECK.md, section 7)

`Main.Handoff` turns a passing image check into the statements'
`Main.LinkedFrom compileObj` premise, at the link addresses and, for an
`ET_DYN` image (a PIE or a supported shared object), at every admissible
load bias. Here:

* `unitOfObj_eq`: the driver's unit of a compiled object
  (`Driver.CUnit.unitOfObj`, what `lean-cc --check-image` and the checked
  link place) is `Handoff.unitOf` of its `Object`, the unit the handoff
  theorems are about;
* `check_consumed`: for any program `p` that `compileObj` compiles under
  `CompiledLoadedTests.opts` (unit tag `u`) to an object `o`, a passing
  check of an image against `o` gives one link `L'` that is both the
  `LinkedFrom compileObj` witness and the link `ImageFacts` (its
  interface fit and well-formedness) is about (`linkedFrom_of_check`).
  The compilation and the passing check are hypotheses: `compileObj` and
  the check's code read-back do not reduce in the kernel;
* `image_consumed`, `image_check`: `check_consumed` at a real image of
  this unit (`HandoffImage`, linked by GNU ld), whose hypotheses
  `image_check` evaluates on the same terms (evaluation, not proof):
  the unit compiles, and the image check passes;
* `cc_linkedFromC_at`: the generic `linkedFrom_rebase` with a common
  base: the compiled unit linked with a foreign common request of `c` at
  `0x700000`, moved by `0x200000`, is a `LinkedFrom compileObj` link with
  `c`'s base at `0x900000`, `c` still common storage there;
* `cc_linkedFrom_at`: the compiled link of `CompiledLoadedTests` (one
  unit, `void g(void); void f(void) { g(); }`, at `0x401000`), moved by
  the nonzero bias `0x200000` (a multiple of a PIE's 2 MiB load
  alignment), is a `LinkedFrom compileObj` link at the moved bases with
  the moved foreign component (#293's eighth review, P3 28: the
  nonzero-bias handoff, with the rebased placements).
-/

namespace VerifiedCC.HandoffTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests VerifiedCC.Compile VerifiedCC.Compile.CompiledLoadedTests

/-- The driver's unit of a compiled object is the handoff's. -/
theorem unitOfObj_eq (n : String) (o : Backend.X64.Obj) :
    Driver.CUnit.unitOfObj n o = Main.Handoff.unitOf n o.toObject := rfl

/-- The bias. -/
def β : Nat := 0x200000

/-- **The compiled link at the bias `0x200000`** (coverage of
`linkedFrom_rebase`, not of `linkedFrom_of_check`): from the compiler's
output (`cc_compiled` checks these facts by evaluation), the link moved
by `β` is a `LinkedFrom compileObj` link of the unit at `0x601000`, with
no common bases and the environment's component moved by `β`. -/
theorem cc_linkedFrom_at {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    (hs : o.sections = [ccSec]) (hd : o.defs = ccDefs) (hw : o.writable = []) (hv : o.vols = []) :
    Main.LinkedFrom compileObj [(opts, p)] [[0x601000]] [] [ccEnv.rebase β] envRetL (ccL.rebase β) := by
  have := Main.Handoff.linkedFrom_rebase (β := β) (cc_linkedFrom h hs hd hw hv) ?_ ?_ ?_
  · simpa [β, PieTransfer.Rebase.shiftCommons] using this
  · intro q hq
    rw [ccL_eq] at hq
    simp only [ccL', List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> decide
  · intro objs hobjs o' ho' s hs'
    simp only [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hobjs
    subst hobjs
    simp only [List.mem_singleton] at ho'
    subst ho'
    rw [hs] at hs'
    simp only [List.mem_singleton] at hs'
    subst hs'
    rfl
  · -- No input of the link is a common request, so no name resolves to common storage.
    intro n s a hr
    rw [LinkWithFacts.linkWith_resolution cc_link] at hr
    obtain ⟨y, hy, -, s', hf⟩ := LinkWithFacts.commonStorage_align hr
    have hall : (linkContributions [ccComp, ccEnv]).all
        (fun y => match y.2.form with | .common _ _ => false | _ => true) = true := by decide +kernel
    have := List.all_eq_true.mp hall y hy
    rw [hf] at this
    cases this

/-- **The checker's handoff, consumed** (coverage of `linkedFrom_of_check`):
for any program `p` that `compileObj` compiles under the options `opts` of
`CompiledLoadedTests` to an object `o` (both hypotheses), a passing check
of an image against `o` (any file, listing and interface `F` the check
accepts, also a hypothesis) gives one link `L'`
that is both the statements' `LinkedFrom compileObj` witness and the link
the image facts are about: `L'`'s interface fits (`objsFit`, `declsFit`)
and its well-formedness come from `ImageFacts` of that same `L'`; its
linked source is the units' (`srcAt_of_linkedFrom`); and it records no
common piece or split tail, so no clause of `declsFit` reads one. -/
theorem check_consumed {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    {b : ByteArray} {listing : String} {foreign : List ImageCheck.ForeignFn} {envRet : Label} {start : Option Label}
    {F : Open.Iface} {protos : List ImageCheck.ForeignFn}
    (hc : ImageCheck.checkFile b listing (Main.Handoff.unitsOf ["u"] [o]) foreign envRet start (some F) protos = []) :
    ∃ L' bases fc, Main.LinkedFrom compileObj [(opts, p)] bases [] [fc] envRet L' ∧
      Open.objsFit L' F = true ∧ Open.declsFit L' F = true ∧ L'.wfErrors = [] ∧
      L'.commonPieces = [] ∧ L'.commonTails = [] ∧
      Main.srcAt LeanCFrontend.Target.x86_64_linux [(opts, p)] [fc] =
        Main.srcOf LeanCFrontend.Target.x86_64_linux [(opts, p)] := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨_, _, _, _, fc, L', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcp, hct, -, hF, hL, -⟩ :=
    Main.Handoff.linkedFrom_of_check hobjs (Nat.le_refl _) hc
  obtain ⟨hof, hdf⟩ := hF.ifaceFits F rfl
  exact ⟨L', _, fc, hL, hof, hdf, hF.wf, hcp, hct, Main.srcAt_of_linkedFrom hL _⟩

/-- A surplus name is dropped (`unitsOf_take`), and the handoff takes it:
`linkedFrom_of_check` needs only `objs.length ≤ names.length`. -/
theorem check_surplus_name {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    {b : ByteArray} {listing : String} {foreign : List ImageCheck.ForeignFn} {envRet : Label} {start : Option Label}
    {iface : Option Open.Iface} {protos : List ImageCheck.ForeignFn}
    (hc : ImageCheck.checkFile b listing (Main.Handoff.unitsOf ["u", "v"] [o]) foreign envRet start iface protos = []) :
    Main.Handoff.unitsOf ["u", "v"] [o] = Main.Handoff.unitsOf ["u"] [o] ∧
      ∃ L' bases fc, Main.LinkedFrom compileObj [(opts, p)] bases [] [fc] envRet L' := by
  have hobjs : [(opts, p)].mapM (fun u => Compile.compileObj u.1 u.2) = .ok [o] := by
    simp [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure]
  obtain ⟨_, _, _, _, fc, L', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ :=
    Main.Handoff.linkedFrom_of_check hobjs (by simp) hc
  exact ⟨(Main.Handoff.unitsOf_take ["u", "v"] [o]).symm, L', _, fc, hL⟩

/-! ### A passing check, by evaluation (settled item 33 of issue #1076)

`check_consumed`'s hypotheses are met by a real image, as evaluated, not
proved: `compileObj` and the check's code read-back do not reduce in the
kernel, so the theorem below keeps the compilation and the check as
hypotheses, and `image_check` evaluates them (when this file is
elaborated) on the very terms the theorem names: the unit parsed from
`CompiledLoadedTests.src`, its object, and `imageProblems` of the image of
`HandoffImage` (a static executable GNU ld linked from that unit and the
startup code `tests/handoff-fixtures/handoff-image/start.s`; regenerated by
`tests/handoff-fixtures/handoff-image/regen.sh`). -/

/-- The foreign functions, prototypes and interface of the unit `p`, as
`lean-cc --check-image --c-unit` takes them (`CUnit.foreignOf`,
`CUnit.protosOfTagged`, `CUnit.ifaceOfTagged`), at the tag `u`. -/
def imageForeign (p : LeanCFrontend.Ast.Program) : List ImageCheck.ForeignFn := Driver.CUnit.foreignOf [p]
def imageProtos (p : LeanCFrontend.Ast.Program) : List ImageCheck.ForeignFn := Driver.CUnit.protosOfTagged [(p, "u")]
def imageIface (p : LeanCFrontend.Ast.Program) : Open.Iface := Driver.CUnit.ifaceOfTagged [(p, "u")]

/-- The image check of the bytes `b` against the object `o` of the unit `p`:
`checkFile` with the fixture's listing, the environment's return label
`__vcc_env_ret`, the startup symbol `_start` (the driver's defaults for an
executable that defines both, `CheckImage.envRetOf`, `startFor`), and
`p`'s foreign functions, interface and prototypes. -/
def imageProblemsOf (b : ByteArray) (p : LeanCFrontend.Ast.Program) (o : Backend.X64.Object) : List ImageCheck.Problem :=
  ImageCheck.checkFile b HandoffImage.listing (Main.Handoff.unitsOf ["u"] [o]) (imageForeign p) "__vcc_env_ret"
    (some "_start") (some (imageIface p)) (imageProtos p)

/-- `imageProblemsOf` the fixture's bytes. -/
def imageProblems (p : LeanCFrontend.Ast.Program) (o : Backend.X64.Object) : List ImageCheck.Problem :=
  imageProblemsOf HandoffImage.imageBytes p o

/-- **`check_consumed` at the fixture's image**: for the unit parsed from
`src` (`_hp`), compiled to `o`, a passing check of the fixture's image
gives the `LinkedFrom compileObj` link the image facts are about. Its
three hypotheses are the terms `image_check` evaluates: this is a
theorem about those hypotheses, and `image_check` shows, by evaluation
and not by proof, that the fixture meets them. -/
theorem image_consumed {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object}
    (_hp : IR.Lc.LowerTests.parse src = .ok p) (h : compileObj opts p = .ok o) (hc : imageProblems p o = []) :
    ∃ L' bases fc, Main.LinkedFrom compileObj [(opts, p)] bases [] [fc] "__vcc_env_ret" L' ∧
      Open.objsFit L' (imageIface p) = true ∧ Open.declsFit L' (imageIface p) = true ∧ L'.wfErrors = [] ∧
      L'.commonPieces = [] ∧ L'.commonTails = [] ∧
      Main.srcAt LeanCFrontend.Target.x86_64_linux [(opts, p)] [fc] =
        Main.srcOf LeanCFrontend.Target.x86_64_linux [(opts, p)] :=
  check_consumed h hc

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The fixture meets `image_consumed`'s hypotheses, by evaluation**
(when this file is elaborated; this is evaluation, not proof):
`HandoffImage.imageBytes` hash to the recorded `imageSha256`
(`Driver.Sha256`); `IR.Lc.LowerTests.parse src` gives a unit `p`;
`compileObj opts p` gives an object `o`; and `imageProblems p o`, the
check `image_consumed` names, of those same `p` and `o`, is `[]`. Control:
with one byte of the compiled `f` changed (`HandoffImage.fOffset`) the
same check, `imageProblemsOf`, refuses with the image's code disagreeing
with the model's (`ImageError.code`), not with just any refusal. -/
theorem image_check : True := by
  run_tac do
    expectEq (Driver.Sha256.hashBytes HandoffImage.imageBytes) HandoffImage.imageSha256
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let o ← match compileObj opts p with
      | .ok o => pure o
      | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    let ps := imageProblems p o
    unless ps.isEmpty do throw (.error .missing s!"the image check fails: {ps.map toString}")
    let b := HandoffImage.imageBytes
    let bad := b.set! HandoffImage.fOffset (b.get! HandoffImage.fOffset ^^^ 0xff)
    -- The refusal must be the image's code disagreeing with the model's
    -- (`ImageError.code`), not any refusal (an ELF parse error, say).
    let codeBad : ImageCheck.Problem → Bool
      | .image (.code _) => true
      | _ => false
    unless (imageProblemsOf bad p o).any codeBad do
      throw (.error .missing s!"a byte of f changed gives no code-disagreement refusal: {(imageProblemsOf bad p o).map toString}")
  trivial

/-! ### The generic rebase with a common base -/

/-- Foreign code's common request of `c`, 8 bytes aligned to 8. -/
def cReq : Component :=
  { relro := [], foreign := true, pieces := [], defs := [{ name := "c", func := false, size := 8, form := .common 8 }] }

/-- `c`'s common base. -/
def cBases : List (Label × Nat) := [("c", 0x700000)]

def ccLinkC : Except (List LinkError) Linked := linkWith cBases [ccComp, cReq, ccEnv] envRetL

def ccLC : Linked := match ccLinkC with
  | .ok L => L
  | .error _ => ccL

theorem cc_linkC : linkWith cBases [ccComp, cReq, ccEnv] envRetL = .ok ccLC := by
  have h : ccLinkC.isOk = true := by decide +kernel
  unfold ccLC
  show ccLinkC = _
  revert h
  cases ccLinkC with
  | ok L => intro _; rfl
  | error e => intro h; cases h

/-- The link resolves `c` to common storage at its base. -/
theorem ccLC_c : ccLC.resolution "c" = some (.commonStorage 8 8) ∧ Open.addrNat ccLC "c" = some 0x700000 := by
  decide +kernel

/-- The compiled unit, linked with a foreign common request of `c` at `c`'s base. -/
theorem cc_linkedFromC {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    (hs : o.sections = [ccSec]) (hd : o.defs = ccDefs) (hw : o.writable = []) (hv : o.vols = []) :
    Main.LinkedFrom compileObj [(opts, p)] [[0x401000]] cBases [cReq, ccEnv] envRetL ccLC := by
  obtain ⟨objs, hobjs, hlen, hb, -, -⟩ := cc_linkedFrom h hs hd hw hv
  refine ⟨objs, hobjs, hlen, hb, ?_, ?_⟩
  · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> rfl
  · have : objs = [o] := by
      simp only [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hobjs
      exact hobjs.symm
    subst this
    show linkWith cBases [o.component [0x401000], cReq, ccEnv] envRetL = .ok ccLC
    rw [cc_component hs hd hw hv]; exact cc_linkC

/-- **The generic rebase at a nonzero bias with a common base**
(`linkedFrom_rebase`): the link above, moved by `β = 0x200000` (a multiple
of `c`'s alignment 8), is a `LinkedFrom compileObj` link with `c`'s base
moved to `0x900000` (`shiftCommons`), the foreign components moved, and
`c` still common storage, now at `0x900000`. -/
theorem cc_linkedFromC_at {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    (hs : o.sections = [ccSec]) (hd : o.defs = ccDefs) (hw : o.writable = []) (hv : o.vols = []) :
    Main.LinkedFrom compileObj [(opts, p)] [[0x601000]] [("c", 0x900000)] [cReq.rebase β, ccEnv.rebase β] envRetL
      (ccLC.rebase β) ∧
    (ccLC.rebase β).resolution "c" = some (.commonStorage 8 8) ∧ Open.addrNat (ccLC.rebase β) "c" = some 0x900000 := by
  have hfits : PieTransfer.Rebase.Fits β ccLC := by
    intro q hq
    have hall : ccLC.pieces.all (fun q => decide (q.hi + β ≤ 2 ^ 47)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
  have := Main.Handoff.linkedFrom_rebase (β := β) (cc_linkedFromC h hs hd hw hv) hfits ?_ ?_
  · refine ⟨by simpa [β, cBases, PieTransfer.Rebase.shiftCommons] using this, ?_⟩
    decide +kernel
  · intro objs hobjs o' ho' s hs'
    simp only [List.mapM_cons, List.mapM_nil, h, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hobjs
    subst hobjs
    simp only [List.mem_singleton] at ho'
    subst ho'
    rw [hs] at hs'
    simp only [List.mem_singleton] at hs'
    subst hs'
    rfl
  · -- Every common request of the link's inputs asks for an alignment dividing `β`.
    intro n s a hr
    rw [LinkWithFacts.linkWith_resolution cc_linkC] at hr
    obtain ⟨y, hy, -, s', hf⟩ := LinkWithFacts.commonStorage_align hr
    have hall : (linkContributions [ccComp, cReq, ccEnv]).all
        (fun y => match y.2.form with | .common _ a => decide (a ∣ β) | _ => true) = true := by decide +kernel
    have := List.all_eq_true.mp hall y hy
    rw [hf] at this
    exact of_decide_eq_true this

end VerifiedCC.HandoffTests
