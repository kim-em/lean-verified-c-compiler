/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCall
import VerifiedCC.Proof.Lower.SimStmtMain
import VerifiedCC.Proof.Lower.InitString
import VerifiedCC.Proof.Lower.CallSearch
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.Proof.Lower.ExprMidEnterAll
import VerifiedCC.Proof.Lower.StmtAt

/-!
# `Lower.correct`

`Lower.correct`'s statement (`CorrectStatement`) is the refinement of
the lowering at the flag (`correctAt`, StmtAt.lean) at `true`, each unit
keeping its retained declarations (`lowerKAt true`, `LowersAt`). With
nothing retained, that is `lower`, since the floats were switched on
(#692, S3b; `lowerAt_true`).
`correctAt` puts together the expression match's facts
(`exprFactsAt`: its start, resumptions, step `exprMatch_step_all`,
`CodeOK` and calls), the statements' steps (`stmtAt_reach`, with the
zero initialisations' `zeroH` and the calls' `call_reach`), the target's
progress (`rel_progress`) and the first slice's facts
(`sliceFacts_setting`, `objPos_init`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem

/-- **`Lower.correct`**, with no hypothesis: the lowering at the flag
(`correctAt` at `true`, `lowerKAt true` keeping the retained
declarations), which with nothing retained is `lower` since the pin
flip (#692, S3b; `lowerAt_true`). -/
theorem correct : CorrectStatement := by
  intro ps _ lcs E m₀ hl hk _ hwf hm
  exact correctAt (fl := true) (vo := true) hl hk hwf hm nofun nofun

end VerifiedCC.Proof.Lower
