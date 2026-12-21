/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Handoff
import CompiledLoadedTests
import Driver.CUnit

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

end VerifiedCC.HandoffTests
