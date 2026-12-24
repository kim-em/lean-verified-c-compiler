/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.PrintBody
import TrackerTheorems.Logic.Params
import TrackerTheorems.Logic.Frame

/-!
# The parts of `roman`'s definition

The definition of `roman` in the frozen AST (`program`),

    static int roman(int n, char *out) {
      int len = 0, place = 6, unit = 1000;
      while (unit > 0) {
        int d = n / unit;
        n %= unit;
        if (d == 9) {
          out[len++] = letters[place];
          out[len++] = letters[place + 2];
        } else if (d == 4) {
          out[len++] = letters[place];
          out[len++] = letters[place + 1];
        } else {
          if (d >= 5) {
            out[len++] = letters[place + 1];
            d -= 5;
          }
          while (d-- > 0)
            out[len++] = letters[place];
        }
        unit /= 10;
        place -= 2;
      }
      return len;
    }

and its parts, named, with their shapes, proved by evaluation
(`rmBody_body`). The subscripts are the frontend's `*(E1 + E2)`
(C17 6.5.2.1p2); `letters`, an array, decays to a pointer to its first
element (6.3.2.1p3), of type `const char *`; the element read is
converted to `char`, the type of the assignment (6.3.2.1p2, 6.5.16.1p2).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `char`. -/
abbrev tChar : QualType := .mk (.int .char) {} none
/-- `const char`. -/
abbrev tCC : QualType := .mk (.int .char) { const := true } none
/-- `char *`. -/
abbrev tPC : QualType := .mk (.pointer tChar) {} none
/-- `const char *`. -/
abbrev tPCC : QualType := .mk (.pointer tCC) {} none
/-- `const char[8]`, `letters`' type. -/
abbrev tLetters : QualType := .mk (.array tCC (.fixed 8)) {} none
/-- `char[16]`, `buf`'s type. -/
abbrev tBuf : QualType := .mk (.array tChar (.fixed 16)) {} none

/-- `roman`'s type, `int (int, char *)`, with a prototype. -/
abbrev rmFty : FunType := .mk tInt [tInt, tPC] false true

/-- `roman`'s declaration. -/
def rmDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "roman")).get!

/-- `roman`'s body. -/
def rmBody : FunctionBody := rmDecl.body.get!

theorem rmDecl_body : rmDecl.body = some rmBody := by rfl
theorem rmDecl_type : rmDecl.type = rmFty := by rfl
theorem rmDecl_variadic : rmDecl.type.variadic = false := by rfl
theorem rmBody_hasVolParam : hasVolParam rmBody = false := by rfl
theorem rmDecl_noreturn (L : VerifiedCC.C.Linked) : ¬ L.NoreturnFn rmDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show rmDecl.noreturn = false by rfl, show rmDecl.linkage = .internal by rfl] at h

theorem rmBody_names : rmBody.params.toList.map (·.var.name) = ["n", "out"] := by rfl

theorem rmBody_incoming : rmBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .int, tPC.ty] := by rfl

/-- `roman`'s parameters: an `int` and a pointer. -/
theorem rmBody_params : ∃ p₁ p₂, rmBody.params.toList = [p₁, p₂] ∧ IntParam Target.x86_64_linux p₁ 4 true ∧
    PtrParam Target.x86_64_linux p₂ :=
  ⟨_, _, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints]), PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl⟩

/-! ### The body -/

/-- The `int` local `x`, an lvalue. -/
abbrev lvL (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tInt .lvalue l

/-- The rvalue of the `int` local `x`. -/
abbrev rdL (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvL x l₁) false false []) tInt .rvalue l₂

/-- The `int` constant `v`. -/
abbrev cK (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tInt .rvalue l

/-- `place + k`. -/
abbrev placeK (k : Int) (l : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 32) (rdL "place" l[0]! l[1]!) (cK k l[2]!) false) tInt .rvalue l[3]!

/-- `letters[i]`, read: `*(letters + i)`, converted to `char`. -/
abbrev letE (i : Expr) (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "letters" none)) tLetters
    .lvalue l[0]!) false false []) tPCC .rvalue l[1]!) i 1 false) tPCC .rvalue l[2]!) true) tCC .lvalue l[3]!) false false [])
    tChar .rvalue l[4]!

/-- `len++`. -/
abbrev lenInc (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvL "len" l[0]!) (.signed 32) tInt false) tInt .rvalue l[1]!

/-- `out[len++]`: `*(out + len++)`, an lvalue. -/
abbrev outE (l : List SrcPos) : Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.local "out")) tPC .lvalue l[0]!) false false []) tPC .rvalue
    l[1]!) (lenInc [l[2]!, l[3]!]) 1 false) tPC .rvalue l[4]!) true) tChar .lvalue l[5]!

/-- `out[len++] = letters[i];`. -/
abbrev putS (i : Expr) (lo li : List SrcPos) (a : SrcPos) : Stmt :=
  .expr (.mk (.assign (outE lo) (letE i li)) tChar .rvalue a)

/-- `d op k`, a comparison of an `int` with an `int` constant. -/
abbrev cmpK (o : CmpOp) (a : Expr) (k : Int) (l : List SrcPos) : Expr :=
  .mk (.cmp o (.signed 32) a (cK k l[0]!) false) tInt .rvalue l[1]!

/-- `x op= e`, `x` an `int` local and `e` an `int`. -/
abbrev cpdS (o : ArithOp) (x : String) (e : Expr) (l : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign o (.signed 32) (lvL x l[0]!) e tInt .usualArith .assign false) tInt .rvalue l[1]!)

/-- `d--`. -/
abbrev dDec (l : List SrcPos) : Expr :=
  .mk (.incDec false false (lvL "d" l[0]!) (.signed 32) tInt false) tInt .rvalue l[1]!

/-- The `else` of `d == 4`: `if (d >= 5) { … d -= 5; } while (d-- > 0) …`. -/
abbrev elseS (lg lg5 lo₁ li₁ lp₁ : List SrcPos) (a₁ : SrcPos) (ls : List SrcPos) (lw lw0 lo₂ li₂ : List SrcPos)
    (a₂ : SrcPos) : Stmt :=
  .block #[] #[.ite (cmpK .ge (rdL "d" lg[0]! lg[1]!) 5 lg5)
      (.block #[] #[putS (placeK 1 lp₁) lo₁ li₁ a₁, cpdS .sub "d" (cK 5 ls[0]!) [ls[1]!, ls[2]!]]) .null,
    .while (cmpK .gt (dDec lw) 0 lw0) (putS (rdL "place" lw[2]! lw[3]!) lo₂ li₂ a₂)]

/-- The pass of `roman`'s loop. -/
abbrev passS (ld lc : List SrcPos) (l9 l9c lo₁ li₁ lo₂ li₂ lp₂ : List SrcPos) (a₁ a₂ : SrcPos)
    (l4 l4c lo₃ li₃ lo₄ li₄ lp₄ : List SrcPos) (a₃ a₄ : SrcPos) (lg lg5 lo₅ li₅ lp₅ : List SrcPos) (a₅ : SrcPos)
    (ls lw lw0 lo₆ li₆ : List SrcPos) (a₆ : SrcPos) (lu lpl : List SrcPos) : Stmt :=
  .block #["d"] #[
    .init "d" #[.store #[] (.mk (.arith .div (.signed 32) (rdL "n" ld[0]! ld[1]!) (rdL "unit" ld[2]! ld[3]!) false) tInt
      .rvalue ld[4]!)],
    cpdS .rem "n" (rdL "unit" lc[0]! lc[1]!) [lc[2]!, lc[3]!],
    .ite (cmpK .eq (rdL "d" l9[0]! l9[1]!) 9 l9c)
      (.block #[] #[putS (rdL "place" l9[2]! l9[3]!) lo₁ li₁ a₁, putS (placeK 2 lp₂) lo₂ li₂ a₂])
      (.ite (cmpK .eq (rdL "d" l4[0]! l4[1]!) 4 l4c)
        (.block #[] #[putS (rdL "place" l4[2]! l4[3]!) lo₃ li₃ a₃, putS (placeK 1 lp₄) lo₄ li₄ a₄])
        (elseS lg lg5 lo₅ li₅ lp₅ a₅ ls lw lw0 lo₆ li₆ a₆)),
    cpdS .div "unit" (cK 10 lu[0]!) [lu[1]!, lu[2]!],
    cpdS .sub "place" (cK 2 lpl[0]!) [lpl[1]!, lpl[2]!]]

/-- **`roman`'s body**: a block declaring `len`, `place` and `unit`,
their initialisations, the loop, and the return of `len`. -/
theorem rmBody_body : ∃ (z₀ z₁ z₂ : SrcPos) (lu0 : List SrcPos) (ld lc : List SrcPos)
    (l9 l9c lo₁ li₁ lo₂ li₂ lp₂ : List SrcPos) (a₁ a₂ : SrcPos)
    (l4 l4c lo₃ li₃ lo₄ li₄ lp₄ : List SrcPos) (a₃ a₄ : SrcPos) (lg lg5 lo₅ li₅ lp₅ : List SrcPos) (a₅ : SrcPos)
    (ls lw lw0 lo₆ li₆ : List SrcPos) (a₆ : SrcPos) (lu lpl : List SrcPos) (r₁ r₂ : SrcPos),
    rmBody.body = .block #["len", "place", "unit"] #[
      .init "len" #[.store #[] (cK 0 z₀)], .init "place" #[.store #[] (cK 6 z₁)],
      .init "unit" #[.store #[] (cK 1000 z₂)],
      .while (cmpK .gt (rdL "unit" lu0[0]! lu0[1]!) 0 [lu0[2]!, lu0[3]!])
        (passS ld lc l9 l9c lo₁ li₁ lo₂ li₂ lp₂ a₁ a₂ l4 l4c lo₃ li₃ lo₄ li₄ lp₄ a₃ a₄ lg lg5 lo₅ li₅ lp₅ a₅
          ls lw lw0 lo₆ li₆ a₆ lu lpl),
      .ret (some (rdL "len" r₁ r₂))] :=
  ⟨_, _, _, [_, _, _, _], [_, _, _, _, _], [_, _, _, _],
    [_, _, _, _], [_, _], [_, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _], _, _,
    [_, _, _, _], [_, _], [_, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _], _, _,
    [_, _], [_, _], [_, _, _, _, _, _], [_, _, _, _, _], [_, _, _, _], _,
    [_, _, _], [_, _, _, _], [_, _], [_, _, _, _, _, _], [_, _, _, _, _], _, [_, _, _], [_, _, _], _, _, rfl⟩

end TrackerTheorems.Roman
