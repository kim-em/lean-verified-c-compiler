/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartMem
import Main.StartBlocks
import Main.DataImage
import Main.OneStrong
import VerifiedCC.Proof.Progress.Main
import VerifiedCC.Proof.Lower.CommonsProgress
import Main.Total
import VerifiedCC.Proof.WellTyped.Scoped

/-!
# The milestone-3 theorems, proved

`Chain.ofPieces` (`Main/Start.lean`) assembles the composition's one
field, `bridge_init`, from the three pieces of the startup relation,
each proved: `StartBuild.startMemPiece` (`Main/StartMem.lean`),
`startBlocksPiece` (`Main/StartBlocks.lean`) and `dataImagePiece`
(`Main/DataImage.lean`). With lane A's source progress
(`C.progress`), the proofs of Theorem 2 (`RefinesStatement`),
Theorem 2' (`NoStuckStatement`) and the safe-program corollary
(`SafeStatement`) discharge every lane's obligation: no obligation is
left as a hypothesis, and each holds under its statement's own premises.
Theorems 2 and 2' and the corollary are proved for any schedule whose
passes meet the contract (`Opt.run_refines`), and totality (Theorem 1)
for any schedule whose passes meet it and x86-64's `Opt.X64Keeps`
(`Opt.run_pre`, `Opt.run_refs`, `Opt.middleAt_x64`; docs/design/OPT.md,
section 2.4).

This file, as every file of the composition and the header files it
reads (docs/design/OPT.md, section 2.1, lists them; not
`Proof/Opt/Schedule.lean`, whose `schedule_correct` reads the schedule's
passes by design), makes the schedule irreducible,
so no proof here closes a goal by unfolding it implicitly. (An explicit
`unfold` still would; none of these proofs has one. Totality's files,
`Main/Total.lean`, `Main/Links.lean` and `Proof/Emit/TotalUnit.lean`,
make it irreducible too.)
-/

namespace VerifiedCC.Main

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

/-- The composition, every field proved. -/
def chain : Chain := Chain.ofPieces StartBuild.startMemPiece startBlocksPiece dataImagePiece OneStrong.linksPiece

/-- Lane A's source progress, as the composition states it: at the
source the link resolves, whose units have `UnitsAt`'s facts
(`Proof.Lower.unitsAt_srcAt`). -/
theorem progressUnits : ProgressUnits := fun E units foreign _ ht hs hi hmr hv h₀ tr =>
  C.progress E _ (Proof.Lower.unitsAt_srcAt units foreign ht hs hi hmr hv) h₀ tr

/-- **Theorem 2**: compiled units refine their source. -/
theorem compile_refines : RefinesStatement Compile.compileObj := chain.refines

/-- **Theorem 2'**: every machine behaviour is permitted by a source behaviour that is not stuck.
Proved for any schedule whose passes meet the contract
(docs/design/OPT.md, section 2.1). -/
theorem compile_no_stuck : NoStuckStatement Compile.compileObj := chain.noStuck (ProgressStatement.of_units progressUnits)

/-- **The safe-program corollary.** -/
theorem compile_safe : SafeStatement Compile.compileObj := safe_of_refines compile_refines

/-- **Theorem 1 (totality) for the intake**: every unit of the intake
within the first slice's implementation limits (`Bounds`, `Names`)
compiles, under options satisfying `Opts.TagOk`; the objects of
such units, with distinct tags satisfying `Opts.TagOk`, that link as C units, link
with any foreign components fit for them (`ForeignFor`) at any placement
satisfying `Placed` (`VerifiedCCSpec/Correctness.lean`: a base for each
section, every two pieces `Apart`, each ending at most at `2 ^ 47`). Proved for any
schedule whose passes meet the contract and x86-64's `Opt.X64Keeps`
(docs/design/OPT.md, section 2.4). -/
theorem compile_total : TotalIntakeStatement Compile.compileObj := total_intake

/-- **Theorem 1 (totality) against the frontend's judgement**: every unit
that the pinned frontend's `WellTyped` judgement admits for x86-64
Linux, in the first slice and within its implementation limits
(`Bounds`, `Names`), compiles, under options satisfying `Opts.TagOk`, and the objects of
such units, with distinct tags satisfying `Opts.TagOk`,
that link as C units, link with any foreign components fit for them
(`ForeignFor`) at any placement satisfying `Placed` (`VerifiedCCSpec/Correctness.lean`: a base for each
section, every two pieces `Apart`, each ending at most at `2 ^ 47`). `WellTyped` and
`InSlice` give the intake's `Typed` and `Scoped`
(`Proof.WellTyped.typed_of`, `scoped_of_wt`, issue #28). As
`compile_total`, proved for any schedule whose passes meet the contract
and `Opt.X64Keeps` (docs/design/OPT.md, section 2.4). -/
theorem compile_total_wt : TotalWTStatement Compile.compileObj :=
  Links.TotalStatement.mono (fun _ ⟨hw, hs, hb, hn⟩ =>
    ⟨⟨hs, Proof.WellTyped.typed_of hw hs, Proof.WellTyped.scoped_of_wt hw hs⟩, hb, hn⟩) compile_total

end VerifiedCC.Main
