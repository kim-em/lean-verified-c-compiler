/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import Main.Theorems

/-!
# The statements of the sample theorems, for any program

`CSpecOf program P` and `MachineSpecOf program P`: the C theorem and
the machine-code corollary of a whole program that is the one unit
`program`, stating that every behaviour has the property `P`
(docs/TRACKER.md, *Theorems*). A sample theorem's `P` is one fact about
what the program writes, `Common.Says` of a property of its text, such
as a line's value. Each program's statements (`CSpec`, `MachineSpec` in
`TrackerTheorems/*/Spec.lean`) are these applied to its `program` and
its fact, which `scripts/tracker/theorem-proofs.py` checks: so these two
definitions, `Common` and the contracts are what a reader of any sample
theorem trusts, with the fact the page shows.
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- **The C theorem's statement.** For options `o` of the C17 profile
(lean-cc's, `-std=gnu17`) and every image area `A`: from every initial
state of the open semantics, no execution has undefined behaviour, and
every behaviour has the property `P`. -/
def CSpecOf (program : LeanCFrontend.Ast.Program) (P : Beh C.Event → Prop) : Prop :=
  ∀ (o : Compile.Opts) (A : Nat → Prop) (c₀ : C.State × List C.Event), o.profile = C.Profile.ofStd .c17 →
    C.openInit (srcOf Target.x86_64_linux [(o, program)]) c₀ →
      Safe (C.openLTS (srcOf Target.x86_64_linux [(o, program)]) (env A)) c₀ ∧
        ∀ b, Behaves (C.openLTS (srcOf Target.x86_64_linux [(o, program)]) (env A)) c₀ b → P b

/-- **The machine-code corollary's statement.** For options `o` of the
C17 profile, every link profile `prof` (an executable, or another the
linker supports, `Link.Profile`), every link `L` of the unit's compiled
object (`Main.LinkedFrom` with `Compile.compileObj`) with that profile
loaded at `s₀`, and every
image area `A` that covers the image's footprint: some initial state
`c₀` of the linked source the link resolves (`Main.srcAt`, with the
common bases `commons` of `LinkedFrom`; for the compiled unit it is
`srcOf`, `Main.srcAt_of_linkedFrom`) matches the loaded image
(`Main.ImageStart`), and
every behaviour of the machine is matched, through the boundary relation
(`Main.abiRel`), by a source behaviour from `c₀` with the property
`P`: the same behaviour, or one after a prefix of
which the environment broke its contract, or a stack-exhaustion fault
after a prefix of it. -/
def MachineSpecOf (program : LeanCFrontend.Ast.Program) (P : Beh C.Event → Prop) : Prop :=
  ∀ (o : Compile.Opts) (prof : Link.Profile) (bases : List (List Nat)) (commons : List (Label × Nat))
    (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) (A : Nat → Prop),
    o.profile = C.Profile.ofStd .c17 →
    LinkedFrom Compile.compileObj [(o, program)] bases commons foreign envRet L prof →
    let S := srcAt Target.x86_64_linux [(o, program)] foreign
    let F := Open.ifaceOf S [o.unitTag]
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → A x) →
    ∃ c₀, ImageStart [(o, program)] S L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st F)) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS S (env A)) c₀ bs ∧ P bs ∧
          (bt.SameBy (abiRel F L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel F L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel F L st) tt tr ∧ bs.HasPrefix tr)

end TrackerTheorems.Common
