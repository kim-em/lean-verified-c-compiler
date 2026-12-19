/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Theorem
import Main.PinConsistent

/-!
# hanoi: the machine-code corollary

`machine_spec : MachineSpec`, from the full description for the
machine code, `machine_run`, and the first number of `output` (`output_first`).
`machine_run` is from `Main.compile_safe` and the C theorem's proof
(`reach_init`, not `c_run` itself: the image's start
has placement facts recorded that `C.openInit`'s does not). Besides the object link (`LinkedFrom`) and the loaded state
(`Open.LinkLoaded`), its premises, `compile_safe` asks that the source
link is well formed (`C.Linked.WF`, `linked_wf`) and that the source is safe from every initial state
matching the loaded image (`Main.ImageStart`). Those states start from a
startup memory with the image's placement of its symbols' blocks recorded
(`Main.pin`): placement facts that name only those blocks
(`pins_below`) and leave a placement (`Main.pin_consistent`), so the
derivation of the C theorem starts from them too (`reach_init`), and
gives both the safety and the outcome of every behaviour
(`outcome_of_reach`).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target VerifiedCC.Logic LeanCFrontend

/-- **From every initial state matching the loaded image**, no undefined
behaviour, and every behaviour has the outcome `Common.Outcome output`. -/
theorem image_outcome {o : Compile.Opts} {bases : List (List Nat)} {foreign : List Link.Component}
    {envRet : Label} {L : Link.Linked} {st : Link.Linked.Stack} {s₀ : MachineState} {A : Nat → Prop}
    {c₀ : C.State × List C.Event} {prof : Link.Profile}
    (hL : LinkedFrom Compile.compileObj [(o, program)] bases foreign envRet L prof)
    (hld : Open.LinkLoaded L st (ifaceOf Target.x86_64_linux [(o, program)]) s₀ prof)
    (hs : ImageStart Target.x86_64_linux [(o, program)] L s₀ c₀) :
    Safe (C.openLTS (linked o) (Common.env A)) c₀ ∧
      ∀ b, Behaves (C.openLTS (linked o) (Common.env A)) c₀ b → Common.Outcome output b := by
  obtain ⟨hwf, hlog, m, hm, hi, hst⟩ := hs
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    have hcs : ∀ c ∈ pins Target.x86_64_linux [(o, program)] L ++ m.constraints, PtrBelow 6 c.p ∧ PtrBelow 6 c.q := by
      intro c hc
      rw [hm.constraints, List.append_nil] at hc
      exact pins_below L c hc
    exact outcome_of_reach rfl (reach_init hm hcs (Main.pin_consistent hL hwf hld hm hi))
  · exact absurd (startupOK o _) hno

/-- **The full description, for the machine code**: as
`MachineSpec`, with the outcome `Common.Outcome output` for the fact. -/
theorem machine_run : Common.MachineSpecOf program (Common.Outcome output) := by
  intro o prof bases foreign envRet L st s₀ A _ hL hld hfp
  obtain ⟨c₀, hst, hb⟩ := compile_safe prof (Common.env A) [(o, program)] bases foreign envRet L st s₀ hL (linked_wf o)
    hld hfp fun _ hc => (image_outcome hL hld hc).1
  refine ⟨c₀, hst, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hrel⟩ := hb bt hbt
  exact ⟨bs, hbs, (image_outcome hL hld hst).2 bs hbs, hrel⟩

/-- **The machine-code corollary** (`Spec.lean`, `MachineSpec`), from the
full description. -/
theorem machine_spec : MachineSpec := machine_run.mono (Common.says_of_outcome output_bytes output_first)

end TrackerTheorems.Hanoi
