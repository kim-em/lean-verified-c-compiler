/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.LinChecks
import VerifiedCC.Proof.Lower.LowRTy
import VerifiedCC.Proof.Lower.SimVoid
import VerifiedCC.Proof.Lower.EmitFacts

/-!
# The leaf consumers of the lowering at `bf := true`

Bit-fields, PR BF-4b-i: `lowR_ok`, `lowR_valOkAt`, `lowR_valOkTAt`,
`lowR_void` and `lowR_good` apply to typing facts at `bf := true`, where
`Typed` types the bit-field accesses (a regression that pins any of them
back to `bf := false` fails here).
-/

namespace VerifiedCC.Proof.Lower.BfLeafTests

open LeanCFrontend VerifiedCC.Frontend VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower

example {N : Nat} {X : ECtx} (hN : ∀ x s, X.slotOf x = some s → s < N) {Y : Typed.Ctx}
    (hC : X.P.composites = Y.P.composites) {vo fl : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowRAt X fl e n code r n') (ht : Typed.expr Y e fl false vo false true = true) :
    CodeOkAt vo N code ∧ ROk N r :=
  lowR_ok hN (fun _ => hC) h ht

example {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums)
    {va vo am : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowR X e n code r n') (ht : Typed.expr Y e false va vo am true = true) : ValOkAt Y.P.enums vo e.ty r :=
  lowR_valOkAt hT hE e h ht

example {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} (hE : X.P.enums = Y.P.enums)
    {va vo am : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowRAt X true e n code r n') (ht : Typed.expr Y e true va vo am true = true) :
    ValOkAt Y.P.enums vo e.ty r ∧ FltOk Y.P.enums e.ty r :=
  lowR_valOkTAt hT hE e h ht

example {X : ECtx} {Y : Typed.Ctx} {va vo am fl : Bool} {e : Ast.Expr} {n code r n'}
    (h : LowRAt X fl e n code r n') (ht : Typed.expr Y e fl va vo am true = true) (hv : e.ty.ty = .void) :
    r = none :=
  lowR_void h ht hv

example {X : ECtx} {Y : Typed.Ctx} {S : List String} {vo am fl : Bool} (hT : X.T = Target.x86_64_linux)
    (hY : Y.P.view = X.P) {e : Ast.Expr} {n code r n'} (h : LowRAt X fl e n code r n')
    (ht : Typed.expr Y e fl false vo am true = true) (hs : ∀ s ∈ C.exprRefs e, s ∈ S) :
    CodeGood Y.P S code vo ∧ RGood Y.P S r :=
  lowR_good hT hY h ht hs

end VerifiedCC.Proof.Lower.BfLeafTests
