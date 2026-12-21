/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.PrintFacts
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.CallN

/-!
# The parts of `gcd`'s and `lcm`'s definitions

The definitions in the frozen AST (`program`),

    static unsigned long gcd(a, b)
      unsigned long a;
      unsigned long b;
    {
      while (b != 0) {
        unsigned long t = a % b;
        a = b;
        b = t;
      }
      return a;
    }

    static unsigned long lcm(a, b)
      unsigned long a;
      unsigned long b;
    {
      return a / gcd(a, b) * b;
    }

and their parts, named, with their shapes, proved by evaluation
(`gBody_body`, `lBody_body`). Both are old-style definitions (C17
6.9.1p6, their bodies `knr`), so their type, `unsigned long ()`, has no
prototype (6.7.6.3p14, `gFty`), and it is the type of every call of
them; their parameters are `unsigned long`s, which the default argument
promotions leave as they are (6.5.2.2p6), so each arrives as it was
passed (`Param.incoming` is the declared type). The constant `0` of `b
!= 0` is an `int` converted by the usual arithmetic conversions (C17
6.3.1.8p1). `a / gcd(a, b) * b` is `(a / gcd(a, b)) * b` (6.5.5p1).
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The type of `gcd` and `lcm`, `unsigned long ()`: an old-style
definition's, with no prototype. -/
abbrev gFty : FunType := .mk tULong [] false false

/-! ### The declarations -/

/-- `gcd`'s declaration. -/
def gDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "gcd")).get!
/-- `gcd`'s body. -/
def gBody : FunctionBody := gDecl.body.get!
/-- `lcm`'s declaration. -/
def lDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "lcm")).get!
/-- `lcm`'s body. -/
def lBody : FunctionBody := lDecl.body.get!

theorem gDecl_body : gDecl.body = some gBody := by rfl
theorem gDecl_type : gDecl.type = gFty := by rfl
theorem gDecl_variadic : gDecl.type.variadic = false := by rfl
theorem gBody_hasVolParam : hasVolParam gBody = false := by rfl
theorem gBody_knr : gBody.knr = true := by rfl
theorem gDecl_noreturn (L : Linked) : ¬ L.NoreturnFn gDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show gDecl.noreturn = false by rfl, show gDecl.linkage = .internal by rfl] at h
theorem gBody_names : gBody.params.toList.map (·.var.name) = ["a", "b"] := by rfl
theorem gBody_incoming : gBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .ulong, .int .ulong] := by rfl

theorem lDecl_body : lDecl.body = some lBody := by rfl
theorem lDecl_type : lDecl.type = gFty := by rfl
theorem lDecl_variadic : lDecl.type.variadic = false := by rfl
theorem lBody_hasVolParam : hasVolParam lBody = false := by rfl
theorem lBody_knr : lBody.knr = true := by rfl
theorem lDecl_noreturn (L : Linked) : ¬ L.NoreturnFn lDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show lDecl.noreturn = false by rfl, show lDecl.linkage = .internal by rfl] at h
theorem lBody_names : lBody.params.toList.map (·.var.name) = ["a", "b"] := by rfl
theorem lBody_incoming : lBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .ulong, .int .ulong] := by rfl

/-- `gcd`'s parameters: two `unsigned long`s. -/
theorem gBody_params : ∃ p₁ p₂, gBody.params.toList = [p₁, p₂] ∧ IntParam Target.x86_64_linux p₁ 8 false ∧
    IntParam Target.x86_64_linux p₂ 8 false :=
  ⟨_, _, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints]), IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-- `lcm`'s parameters: two `unsigned long`s. -/
theorem lBody_params : ∃ p₁ p₂, lBody.params.toList = [p₁, p₂] ∧ IntParam Target.x86_64_linux p₁ 8 false ∧
    IntParam Target.x86_64_linux p₂ 8 false :=
  ⟨_, _, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints]), IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-! ### Expressions -/

/-- The `unsigned long` variable `x`, an lvalue. -/
abbrev lvU (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tULong .lvalue l
/-- The rvalue of the `unsigned long` variable `x`. -/
abbrev rdU (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvU x l₁) false false []) tULong .rvalue l₂
/-- The `int` constant `k`, converted to `unsigned long` by the usual
arithmetic conversions. -/
abbrev cUA (k : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.intConst k) tInt .rvalue l₁) false false []) tULong .rvalue l₂

/-- `b != 0`. -/
abbrev bNe0 (l : List SrcPos) : Expr :=
  .mk (.cmp .ne (.unsigned 64) (rdU "b" l[0]! l[1]!) (cUA 0 l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `a % b`. -/
abbrev aRemB (l : List SrcPos) : Expr :=
  .mk (.arith .rem (.unsigned 64) (rdU "a" l[0]! l[1]!) (rdU "b" l[2]! l[3]!) false) tULong .rvalue l[4]!

/-- `x = y;`, `x` and `y` `unsigned long` variables. -/
abbrev asgU (x y : String) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU x l[0]!) (rdU y l[1]! l[2]!)) tULong .rvalue l[3]!)

/-- The loop's body: `unsigned long t = a % b; a = b; b = t;`. -/
abbrev passS (lr l₁ l₂ : List SrcPos) : Stmt :=
  .block #["t"] #[.init "t" #[.store #[] (aRemB lr)], asgU "a" "b" l₁, asgU "b" "t" l₂]

/-- **`gcd`'s body**: the loop and `return a;`, in a block with no
declarations. -/
theorem gBody_body : ∃ (lc lr l₁ l₂ : List SrcPos) (r₁ r₂ : SrcPos),
    gBody.body = .block #[] #[.while (bNe0 lc) (passS lr l₁ l₂), .ret (some (rdU "a" r₁ r₂))] :=
  ⟨[_, _, _, _, _], [_, _, _, _, _], [_, _, _, _], [_, _, _, _], _, _, rfl⟩

/-- The call `gcd(x, y)`, `x` and `y` reads of `unsigned long` variables. -/
abbrev gcdCall (fT pT : QualType) (lv lf : SrcPos) (x y : String) (la : List SrcPos) (l : SrcPos) : Expr :=
  callNE (.global "gcd" none) fT lv pT lf #[rdU x la[0]! la[1]!, rdU y la[2]! la[3]!] gFty false tULong .rvalue l

/-- `a / gcd(a, b) * b`. -/
abbrev lcmE (fT pT : QualType) (lv lf : SrcPos) (la : List SrcPos) (lg : SrcPos) (l : List SrcPos) : Expr :=
  .mk (.arith .mul (.unsigned 64)
    (.mk (.arith .div (.unsigned 64) (rdU "a" l[0]! l[1]!) (gcdCall fT pT lv lf "a" "b" la lg) false) tULong .rvalue l[2]!)
    (rdU "b" l[3]! l[4]!) false) tULong .rvalue l[5]!

/-- **`lcm`'s body**: `return a / gcd(a, b) * b;`, in a block with no
declarations. -/
theorem lBody_body : ∃ (fT pT : QualType) (lv lf : SrcPos) (la : List SrcPos) (lg : SrcPos) (l : List SrcPos),
    lBody.body = .block #[] #[.ret (some (lcmE fT pT lv lf la lg l))] :=
  ⟨_, _, _, _, [_, _, _, _], _, [_, _, _, _, _, _], rfl⟩

end TrackerTheorems.Gcdkr
