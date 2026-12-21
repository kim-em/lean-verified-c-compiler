/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.PrintFacts
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.CallN

/-!
# The parts of `isqrt`'s definition

The definition in the frozen AST (`program`),

    static unsigned long isqrt(unsigned long n) {
      unsigned long x = n, y = (n + 1) / 2;
      if (n < 2)
        return n;
      while (y < x) {
        x = y;
        y = (x + n / x) / 2;
      }
      return x;
    }

and its parts, named, with their shapes, proved by evaluation
(`iBody_body`). Its type, `unsigned long (unsigned long)`, has a
prototype (`iFty`), and so does every call of it; its parameter is an
`unsigned long`, which arrives as it was passed (`Param.incoming` is the
declared type). The constants `1` and `2` are `int`s converted by the
usual arithmetic conversions (C17 6.3.1.8p1). The declarations of `x`
and `y` are the body block's, allocated at its entry (C17 6.2.4p6).
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The type of `isqrt`, `unsigned long (unsigned long)`. -/
abbrev iFty : FunType := .mk tULong [tULong] false true

/-! ### The declaration -/

/-- `isqrt`'s declaration. -/
def iDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "isqrt")).get!
/-- `isqrt`'s body. -/
def iBody : FunctionBody := iDecl.body.get!

theorem iDecl_body : iDecl.body = some iBody := by rfl
theorem iDecl_type : iDecl.type = iFty := by rfl
theorem iDecl_variadic : iDecl.type.variadic = false := by rfl
theorem iBody_hasVolParam : hasVolParam iBody = false := by rfl
theorem iDecl_noreturn (L : Linked) : ¬ L.NoreturnFn iDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show iDecl.noreturn = false by rfl, show iDecl.linkage = .internal by rfl] at h
theorem iBody_names : iBody.params.toList.map (·.var.name) = ["n"] := by rfl
theorem iBody_incoming : iBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .ulong] := by rfl

/-- `isqrt`'s parameter: an `unsigned long`. -/
theorem iBody_params : ∃ p, iBody.params.toList = [p] ∧ IntParam Target.x86_64_linux p 8 false :=
  ⟨_, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-! ### Expressions -/

/-- The `unsigned long` variable `x`, an lvalue. -/
abbrev lvU (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tULong .lvalue l
/-- The rvalue of the `unsigned long` variable `x`. -/
abbrev rdU (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvU x l₁) false false []) tULong .rvalue l₂
/-- The `int` constant `k`, converted to `unsigned long` by the usual
arithmetic conversions. -/
abbrev cUA (k : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.intConst k) tInt .rvalue l₁) false false []) tULong .rvalue l₂

/-- `(n + 1) / 2`. -/
abbrev y0E (l : List SrcPos) : Expr :=
  .mk (.arith .div (.unsigned 64)
    (.mk (.arith .add (.unsigned 64) (rdU "n" l[0]! l[1]!) (cUA 1 l[2]! l[3]!) false) tULong .rvalue l[4]!)
    (cUA 2 l[5]! l[6]!) false) tULong .rvalue l[7]!

/-- `n < 2`. -/
abbrev nLt2 (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.unsigned 64) (rdU "n" l[0]! l[1]!) (cUA 2 l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `y < x`. -/
abbrev yLtX (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.unsigned 64) (rdU "y" l[0]! l[1]!) (rdU "x" l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `(x + n / x) / 2`. -/
abbrev nextE (l : List SrcPos) : Expr :=
  .mk (.arith .div (.unsigned 64)
    (.mk (.arith .add (.unsigned 64) (rdU "x" l[0]! l[1]!)
      (.mk (.arith .div (.unsigned 64) (rdU "n" l[2]! l[3]!) (rdU "x" l[4]! l[5]!) false) tULong .rvalue l[6]!) false)
      tULong .rvalue l[7]!)
    (cUA 2 l[8]! l[9]!) false) tULong .rvalue l[10]!

/-- `x = y;`. -/
abbrev asgXY (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU "x" l[0]!) (rdU "y" l[1]! l[2]!)) tULong .rvalue l[3]!)

/-- `y = (x + n / x) / 2;`. -/
abbrev asgY (l ln : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU "y" l[0]!) (nextE ln)) tULong .rvalue l[1]!)

/-- The loop's body: `x = y; y = (x + n / x) / 2;`. -/
abbrev passS (l₁ l₂ ln : List SrcPos) : Stmt := .block #[] #[asgXY l₁, asgY l₂ ln]

/-- **`isqrt`'s body**: the declarations of `x` (initialised by `n`) and
`y` (by `(n + 1) / 2`), the test `n < 2` with its `return n`, the loop,
and `return x`. -/
theorem iBody_body : ∃ (lx₁ lx₂ : SrcPos) (ly lc lw l₁ l₂ ln : List SrcPos) (rn₁ rn₂ r₁ r₂ : SrcPos),
    iBody.body = .block #["x", "y"] #[.init "x" #[.store #[] (rdU "n" lx₁ lx₂)], .init "y" #[.store #[] (y0E ly)],
      .ite (nLt2 lc) (.ret (some (rdU "n" rn₁ rn₂))) .null,
      .while (yLtX lw) (passS l₁ l₂ ln), .ret (some (rdU "x" r₁ r₂))] :=
  ⟨_, _, [_, _, _, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _], [_, _],
    [_, _, _, _, _, _, _, _, _, _, _], _, _, _, _, rfl⟩

/-- The call `isqrt(n)`, `n` a read of an `unsigned long` variable. -/
abbrev isqrtCall (fT pT : QualType) (lv lf : SrcPos) (x : String) (la : List SrcPos) (l : SrcPos) : Expr :=
  callNE (.global "isqrt" none) fT lv pT lf #[rdU x la[0]! la[1]!] iFty false tULong .rvalue l

end TrackerTheorems.Isqrt
