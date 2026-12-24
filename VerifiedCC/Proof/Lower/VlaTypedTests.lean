/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.LowRTy
import VerifiedCC.Proof.Lower.SimVoid

/-!
# The lowered-value theorems at `vla := true`

Milestone 9, PR 2b-i: `lowR_valOkAt`, `lowR_valOkTAt` and `lowR_void`
apply to typing facts at `vla := true` (a regression that pins any of
them back to `vla := false` fails here).
-/

namespace VerifiedCC.Proof.Lower.VlaTypedTests

open LeanCFrontend VerifiedCC.Frontend VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower

example {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) {vo : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowR X e n code r n') (ht : Typed.expr Y e false true vo = true) : ValOkAt Y.P.enums vo e.ty r :=
  lowR_valOkAt hT hE e h ht

example {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums) {vo : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowRAt X true e n code r n') (ht : Typed.expr Y e true true vo = true) : ValOkAt Y.P.enums vo e.ty r ∧ FltOk Y.P.enums e.ty r :=
  lowR_valOkTAt hT hE e h ht

example {X : ECtx} {Y : Typed.Ctx} {vo fl : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowRAt X fl e n code r n') (ht : Typed.expr Y e fl true vo = true) (hv : e.ty.ty = .void) : r = none :=
  lowR_void h ht hv

end VerifiedCC.Proof.Lower.VlaTypedTests
