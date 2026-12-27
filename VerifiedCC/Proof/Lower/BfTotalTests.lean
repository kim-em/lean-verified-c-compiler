/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.RvalueAt

/-!
# The lowering's totality at `bf := true`

Bit-fields, PR BF-4b-iv-a: `rvalue_succ` and `rvalue_succT` apply to
typing facts at `bf := true`, where `Typed` types the bit-field
accesses (`Typed.bfLvalue`): a bit-field read, an assignment to a
bit-field, a compound assignment and `++`/`--` of one lower, with a
value of the field's lowered type (`bfAcc_at`). A regression that pins
any of them back to `bf := false` fails here.

The whole unit's totality (`Lower.total`) stays at `bf := false`: the
intake refuses every bit-field access (`Slice.checkAt`) until BF-5.
-/

namespace VerifiedCC.Proof.Lower.BfTotalTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower

/-- Any typed expression at `bf := true` lowers, at either flag. -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {e : Ast.Expr}
    (h : Typed.expr Y e fl false vo am true = true) : Succ (rvalue X e fl) (ValOkAt Y.P.enums vo e.ty) :=
  rvalue_succ hc e h

/-- With the flag, also with its floating value (`ValOkT`). -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {vo am : Bool} {e : Ast.Expr}
    (h : Typed.expr Y e true false vo am true = true) : Succ (rvalue X e true) (ValOkT Y.P.enums vo e.ty) :=
  rvalue_succT hc e h

/-- The read of a bit-field (`Red.bfLoad`). -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {x : Ast.Expr} {c i : Nat}
    {bty ty : QualType} {c₀ l₀ cat loc} {cf fe : Bool} {rp}
    (h : Typed.expr Y (.mk (.conv .lvalue (.mk (.bitField x c i) bty c₀ l₀) cf fe rp) ty cat loc) fl false vo am true = true) :
    Succ (rvalue X (.mk (.conv .lvalue (.mk (.bitField x c i) bty c₀ l₀) cf fe rp) ty cat loc) fl) (ValOkAt Y.P.enums vo ty) :=
  rvalue_succ hc _ h

/-- An assignment to a bit-field (`Red.bfAssign`). -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {x r : Ast.Expr} {c i : Nat}
    {bty ty : QualType} {c₀ l₀ cat loc}
    (h : Typed.expr Y (.mk (.assign (.mk (.bitField x c i) bty c₀ l₀) r) ty cat loc) fl false vo am true = true) :
    Succ (rvalue X (.mk (.assign (.mk (.bitField x c i) bty c₀ l₀) r) ty cat loc) fl) (ValOkAt Y.P.enums vo ty) :=
  rvalue_succ hc _ h

/-- A compound assignment to a bit-field (`Red.bfCompound`). -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {x r : Ast.Expr} {c i : Nat}
    {bty ty ct : QualType} {c₀ l₀ cat loc} {op k a b fe}
    (h : Typed.expr Y (.mk (.compoundAssign op k (.mk (.bitField x c i) bty c₀ l₀) r ct a b fe) ty cat loc) fl false vo am true = true) :
    Succ (rvalue X (.mk (.compoundAssign op k (.mk (.bitField x c i) bty c₀ l₀) r ct a b fe) ty cat loc) fl)
      (ValOkAt Y.P.enums vo ty) :=
  rvalue_succ hc _ h

/-- `++`/`--` of a bit-field (`Red.bfIncDec`). -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {x : Ast.Expr} {c i : Nat}
    {bty ty ct : QualType} {c₀ l₀ cat loc} {pre inc k fe}
    (h : Typed.expr Y (.mk (.incDec pre inc (.mk (.bitField x c i) bty c₀ l₀) k ct fe) ty cat loc) fl false vo am true = true) :
    Succ (rvalue X (.mk (.incDec pre inc (.mk (.bitField x c i) bty c₀ l₀) k ct fe) ty cat loc) fl) (ValOkAt Y.P.enums vo ty) :=
  rvalue_succ hc _ h

/-- A typed bit-field designator has the lowering's access (`bfAcc`), at
either flag, of the lowered type of its slice type. -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {x : Ast.Expr} {c i : Nat}
    {bty : QualType} {c₀ l₀} {τ : Slice.Ty} (hb : Typed.bfLvalue Y (.mk (.bitField x c i) bty c₀ l₀) fl false vo am = true)
    (hτ : Slice.QualType.sliceAt? Y.P.enums vo bty = some τ) (fl' : Bool) :
    ∃ w s bfl sz, sty τ = .int w s ∧ bfAcc X.T X.P.enums X.P.composites c i bty x.ty.quals.volatile fl' = some (bfl, sz, w, s) :=
  bfAcc_at hc hb hτ fl'

end VerifiedCC.Proof.Lower.BfTotalTests
