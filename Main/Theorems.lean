/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartMem
import Main.StartBlocks
import Main.DataImage
import VerifiedCC.Proof.Progress.Main
import Main.Total

/-!
# The milestone-3 theorems, proved

`Chain.ofPieces` (`Main/Start.lean`) assembles the composition's one
field, `bridge_init`, from the three pieces of the startup relation,
each proved: `StartBuild.startMemPiece` (`Main/StartMem.lean`),
`startBlocksPiece` (`Main/StartBlocks.lean`) and `dataImagePiece`
(`Main/DataImage.lean`). With lane A's source progress
(`C.progress1_units`), Theorem 2 (`RefinesStatement`), Theorem 2'
(`NoStuckStatement`) and the safe-program corollary (`SafeStatement`)
hold with no hypothesis.
-/

namespace VerifiedCC.Main

/-- The composition, every field proved. -/
def chain : Chain := Chain.ofPieces StartBuild.startMemPiece startBlocksPiece dataImagePiece

/-- Lane A's source progress, as the composition states it. -/
theorem progress1Units : Progress1Units := fun E units m₀ ht hs h₀ tr =>
  C.progress1_units E units m₀ ht hs h₀ tr

/-- **Theorem 2**: compiled units refine their source. -/
theorem compile_refines : RefinesStatement Compile.compileObj := chain.refines

/-- **Theorem 2'**: every machine behaviour is permitted by a source behaviour that is not stuck. -/
theorem compile_no_stuck : NoStuckStatement Compile.compileObj := chain.noStuck (ProgressStatement.of_units progress1Units)

/-- **The safe-program corollary.** -/
theorem compile_safe : SafeStatement Compile.compileObj := safe_of_refines compile_refines

/-- **Theorem 1 (totality) for the intake**: every unit of the intake
within the first slice's implementation limits (`Bounds1`, `Names1`)
compiles, for every unit tag the asm library accepts. -/
theorem compile_total : TotalIntakeStatement Compile.compileObj := total_intake

end VerifiedCC.Main
