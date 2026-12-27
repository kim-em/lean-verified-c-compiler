/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.RvalueAt
import VerifiedCC.C.SemTestsBitfields

/-!
# The lowering's totality at `bf := true`

Bit-fields, PR BF-4b-iv-a: pins the interfaces of `rvalue_succ` and
`rvalue_succT` at `bf := true`, where `Typed` types the bit-field
accesses (`Typed.bfLvalue`): a bit-field read, an assignment to a
bit-field, a compound assignment and `++`/`--` of one lower, with a
value of the field's lowered type (`bfAcc_at`). The concrete section
gives typing witnesses for the four accesses, typed at `bf := true` and
refused at `bf := false`.

The whole unit's totality (`Lower.total`) stays at `bf := false`: the
intake refuses every bit-field access (`Slice.checkAt`) until BF-5.
-/

namespace VerifiedCC.Proof.Lower.BfTotalTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower

/-- Any typed expression at `bf := true` lowers, at either flag. -/
example {X : ECtx} {Y : Typed.Ctx} (hc : Compat X Y) {fl vo am : Bool} {e : Ast.Expr}
    (h : Typed.expr Y e fl false vo am true = true) : Succ (rvalue X e fl) (ValOkAt Y.P.enums vo e.ty) :=
  rvalue_succ hc e h

/-- With the flag, `ValOkT`: `ValOkAt`, and in addition a floating result when `flt?`
recognizes the type. -/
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

/-! ### Concrete accesses

The theorems applied to typing facts proved of concrete expressions, on
`SemTestsBitfields`' unit (`P`: `s` a `struct S1`, whose field 1 is
`unsigned b:5`; `a` an array of two; `n` an `unsigned long`), each typed
at `bf := true` and not at `bf := false`. -/

section Concrete
open VerifiedCC.C.SemTestsBitfields (P ex sE fE uintTy ulongTy s1Ty s1ArrTy)
open VerifiedCC.C.SemTests (intTy)

/-- The objects `s`, `a` and `n`. -/
def Yc : Typed.Ctx :=
  { P, vars := [{ name := "s", type := s1Ty, align := 8, loc := default }, { name := "a", type := s1ArrTy, align := 8, loc := default },
      { name := "n", type := ulongTy, align := 8, loc := default }] }

def rv (n : ExprNode) (ty : QualType) : Ast.Expr := .mk n ty .rvalue default
def s1PtrTy : QualType := .mk (.pointer s1Ty) {} none

/-- `s.b`, read. -/
def ldB : Ast.Expr := rv (.conv .lvalue (fE 0 1 uintTy) false false []) uintTy
/-- `a[s.b]`: an element of `a` indexed by a bit-field read. -/
def elemAB : Ast.Expr :=
  ex (.deref (rv (.ptrAdd (rv (.conv .arrayDecay (ex (.var (.local "a")) s1ArrTy) false false []) s1PtrTy)
    (rv (.conv .intPromotion ldB false false []) intTy) 16 false) s1PtrTy) true) s1Ty
/-- `a[s.b].b`, read: a bit-field of a designator holding another's read. -/
def ldAB : Ast.Expr := rv (.conv .lvalue (ex (.bitField elemAB 0 1) uintTy) false false []) uintTy
/-- `s.b = 2`. -/
def asgB : Ast.Expr := rv (.assign (fE 0 1 uintTy) (rv (.conv .assign (rv (.intConst 2) intTy) false false []) uintTy)) uintTy
/-- `s.b <<= n`: the shift count of its own type (C17 6.5.7p3). -/
def shlB : Ast.Expr :=
  rv (.compoundAssign .shl (.signed 32) (fE 0 1 uintTy) (rv (.conv .lvalue (ex (.var (.local "n")) ulongTy) false false []) ulongTy)
    intTy .intPromotion .assign false) uintTy
/-- `s.b++`. -/
def postIncB : Ast.Expr := rv (.incDec false true (fE 0 1 uintTy) (.signed 32) intTy false) uintTy
/-- `--s.b`. -/
def preDecB : Ast.Expr := rv (.incDec true false (fE 0 1 uintTy) (.signed 32) intTy false) uintTy

theorem ldAB_typed : Typed.expr Yc ldAB false false false false true = true := by decide +kernel
theorem asgB_typed : Typed.expr Yc asgB false false false false true = true := by decide +kernel
theorem shlB_typed : Typed.expr Yc shlB false false false false true = true := by decide +kernel
theorem postIncB_typed : Typed.expr Yc postIncB false false false false true = true := by decide +kernel
theorem preDecB_typed : Typed.expr Yc preDecB false false false false true = true := by decide +kernel

/-- At `bf := false` none is typed. -/
example : Typed.expr Yc ldAB false false false false false = false ∧ Typed.expr Yc asgB false false false false false = false ∧
    Typed.expr Yc shlB false false false false false = false ∧ Typed.expr Yc postIncB false false false false false = false ∧
    Typed.expr Yc preDecB false false false false false = false := by decide +kernel

example {X : ECtx} (hc : Compat X Yc) : Succ (rvalue X ldAB false) (ValOkAt Yc.P.enums false uintTy) :=
  rvalue_succ hc ldAB ldAB_typed
example {X : ECtx} (hc : Compat X Yc) : Succ (rvalue X asgB false) (ValOkAt Yc.P.enums false uintTy) :=
  rvalue_succ hc asgB asgB_typed
example {X : ECtx} (hc : Compat X Yc) : Succ (rvalue X shlB false) (ValOkAt Yc.P.enums false uintTy) :=
  rvalue_succ hc shlB shlB_typed
example {X : ECtx} (hc : Compat X Yc) : Succ (rvalue X postIncB false) (ValOkAt Yc.P.enums false uintTy) :=
  rvalue_succ hc postIncB postIncB_typed
example {X : ECtx} (hc : Compat X Yc) : Succ (rvalue X preDecB false) (ValOkAt Yc.P.enums false uintTy) :=
  rvalue_succ hc preDecB preDecB_typed

end Concrete

end VerifiedCC.Proof.Lower.BfTotalTests
