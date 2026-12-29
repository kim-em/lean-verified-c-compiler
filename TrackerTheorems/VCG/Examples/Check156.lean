/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.Examples.CallArgHeapGraphRow

/-!
# naugraph.c:156's call as the frontend gives it is `permsetCall`'s

A regression check of the shape `Examples/CallArgHeapGraphRow.lean` claims for updatecan's
`permset(GRAPHROW(g,lab[i],M),ph,M,workperm)` (naugraph.c:156): in the frontend's tree of naugraph
(`TrackerTheorems.NautyCanonIO.naugraph` in `TrackerTheorems/NautyCanonIO/Program.lean`, the
program the nauty theorems are about), the body of updatecan's last `for` is the expression
statement `permsetCall` of the global `permset`, its first argument `rowE` (the dynamic build's
`GRAPHROW0`, nauty.h:686, with the typedef names `graph`, `set` and `size_t` the frontend keeps)
and its other arguments `rest156`. Only the source positions and `permset`'s types are left free.
`updatecan` is found by its symbol and the loop as the last of its body's blocks whose second
statement is a `for` over an expression statement, so the check does not depend on the indices
of other functions.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallArgHeapGraphRowEx

open LeanCFrontend LeanCFrontend.Ast

/-- The body of updatecan's last `for` (naugraph.c:155-156), an expression statement's
expression. -/
def updatecanCall : Option Ast.Expr :=
  match TrackerTheorems.NautyCanonIO.naugraph.functions.find? (fun d => d.symbol = "updatecan" && d.body.isSome) with
  | some d => match d.body with
    | some b => match b.body with
      | .block _ ss => (ss.toList.filterMap fun
          | Stmt.block _ s' => match s'[1]? with
            | some (Stmt.for _ _ (Stmt.expr e) _) => some e
            | _ => none
          | _ => none).getLast?
      | _ => none
    | none => none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:156 call is `permsetCall`'s**, first argument `rowE`. -/
theorem updatecanCall_eq : ∃ (p : RowPos) (ld lc lph lm lw : SrcPos) (tF tFP tR : QualType) (fty : FunType),
    updatecanCall = some (permsetCall (.global "permset" none) tF tFP (rest156 lph lm lw) fty tR ld lc p) :=
  ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _, rfl⟩

end VerifiedCC.Logic.VCG.Examples.CallArgHeapGraphRowEx
