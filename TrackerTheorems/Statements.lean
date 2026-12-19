/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import Main.Theorems

/-!
# The statements of the sample theorems, for any program

`CSpecOf program output` and `MachineSpecOf program output`: the C
theorem and the machine-code corollary of a whole program that is the
one unit `program` and is meant to write `output` with `putchar`
(docs/TRACKER.md, *Theorems*). Each program's statements (`CSpec`,
`MachineSpec` in `TrackerTheorems/*/Spec.lean`) are written out in full
for the page to show, and `scripts/tracker/theorem-proofs.py` checks that
each is, definitionally, these applied to the program's `program` and
`output`: so these two definitions, `Common` and the contracts are what
a reader of any sample theorem trusts.
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- **The C theorem's statement.** For options `o` of the C17 profile
(lean-cc's, `-std=gnu17`) and every image area `A`: from every initial
state of the open semantics, no execution has undefined behaviour, and
every behaviour has the outcome `Outcome output`. -/
def CSpecOf (program : LeanCFrontend.Ast.Program) (output : String) : Prop :=
  ∀ (o : Compile.Opts) (A : Nat → Prop) (c₀ : C.State × List C.Event), o.profile = C.Profile.ofStd .c17 →
    C.openInit (srcOf Target.x86_64_linux [(o, program)]) c₀ →
      Safe (C.openLTS (srcOf Target.x86_64_linux [(o, program)]) (env A)) c₀ ∧
        ∀ b, Behaves (C.openLTS (srcOf Target.x86_64_linux [(o, program)]) (env A)) c₀ b → Outcome output b

/-- **The machine-code corollary's statement.** For options `o` of the
C17 profile, every link profile `prof` (an executable, or another the
linker supports, `Link.Profile`), every link `L` of the unit's compiled
object (`Main.LinkedFrom` with `Compile.compileObj`) with that profile
loaded at `s₀`, and every
image area `A` that covers the image's footprint: some initial state
`c₀` of the source matches the loaded image (`Main.ImageStart`), and
every behaviour of the machine is matched, through the boundary relation
(`Main.abiRel`), by a source behaviour from `c₀` with the outcome
`Outcome output`: the same behaviour, or one after a prefix of
which the environment broke its contract, or a stack-exhaustion fault
after a prefix of it. -/
def MachineSpecOf (program : LeanCFrontend.Ast.Program) (output : String) : Prop :=
  ∀ (o : Compile.Opts) (prof : Link.Profile) (bases : List (List Nat)) (foreign : List Link.Component) (envRet : Label)
    (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) (A : Nat → Prop),
    o.profile = C.Profile.ofStd .c17 →
    LinkedFrom Compile.compileObj [(o, program)] bases foreign envRet L prof →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux [(o, program)]) s₀ prof →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux [(o, program)]) x → A x) →
    ∃ c₀, ImageStart Target.x86_64_linux [(o, program)] L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux [(o, program)]))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf Target.x86_64_linux [(o, program)]) (env A)) c₀ bs ∧ Outcome output bs ∧
          (bt.SameBy (abiRel Target.x86_64_linux [(o, program)] L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel Target.x86_64_linux [(o, program)] L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel Target.x86_64_linux [(o, program)] L st) tt tr ∧ bs.HasPrefix tr)

end TrackerTheorems.Common
