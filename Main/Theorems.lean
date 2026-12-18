/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartMem
import Main.StartBlocks
import Main.DataImage
import VerifiedCC.Proof.Progress.Main
import Main.Total
import VerifiedCC.Proof.WellTyped.Scoped

/-!
# The milestone-3 theorems, proved

`Chain.ofPieces` (`Main/Start.lean`) assembles the composition's one
field, `bridge_init`, from the three pieces of the startup relation,
each proved: `StartBuild.startMemPiece` (`Main/StartMem.lean`),
`startBlocksPiece` (`Main/StartBlocks.lean`) and `dataImagePiece`
(`Main/DataImage.lean`). With lane A's source progress
(`C.progress_units`), Theorem 2 (`RefinesStatement`), Theorem 2'
(`NoStuckStatement`) and the safe-program corollary (`SafeStatement`)
hold with no hypothesis.
-/

namespace VerifiedCC.Main

/-- The composition, every field proved. -/
def chain : Chain := Chain.ofPieces StartBuild.startMemPiece startBlocksPiece dataImagePiece

/-- Lane A's source progress, as the composition states it. -/
theorem progressUnits : ProgressUnits := fun E units m₀ ht hs h₀ tr =>
  C.progress_units E units _ m₀ ht hs h₀ tr

/-- **Theorem 2**: compiled units refine their source. -/
theorem compile_refines : RefinesStatement Compile.compileObj := chain.refines

/-- **Theorem 2'**: every machine behaviour is permitted by a source behaviour that is not stuck. -/
theorem compile_no_stuck : NoStuckStatement Compile.compileObj := chain.noStuck (ProgressStatement.of_units progressUnits)

/-- **The safe-program corollary.** -/
theorem compile_safe : SafeStatement Compile.compileObj := safe_of_refines compile_refines

/-- **Theorem 1 (totality) for the intake**: every unit of the intake
within the first slice's implementation limits (`Bounds`, `Names`)
compiles, for every unit tag the asm library accepts; the objects of
linked such units link with any foreign components fit for them. -/
theorem compile_total : TotalIntakeStatement Compile.compileObj := total_intake

/-- **Theorem 1 (totality) against the frontend's judgement**: every unit
that the pinned frontend's `WellTyped` judgement admits for x86-64
Linux, in the first slice and within its implementation limits
(`Bounds`, `Names`), compiles, for every unit tag the asm library
accepts, and the objects of linked such units link. `WellTyped` and
`InSlice` give the intake's `Typed` and `Scoped`
(`Proof.WellTyped.typed_of`, `scoped_of_wt`, issue #28). -/
theorem compile_total_wt : TotalWTStatement Compile.compileObj :=
  Links.TotalStatement.mono (fun _ ⟨hw, hs, hb, hn⟩ =>
    ⟨⟨hs, Proof.WellTyped.typed_of hw hs, Proof.WellTyped.scoped_of_wt hw hs⟩, hb, hn⟩) compile_total

end VerifiedCC.Main
