/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Start
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.Call1

/-!
# The parts of `reverse`'s and `main`'s definitions

The definitions in the frozen AST (`program`),

    static void reverse(char *s, int len) {
      if (len < 2)
        return;
      char *lo = (char *)s;
      char *hi = (char *)s + len - 1;
      while (lo < hi) {
        char t = *lo;
        *lo = *hi;
        *hi = t;
        lo++;
        hi--;
      }
    }

    int main(void) {
      int i = 0, start = 0;
      for (;;) {
        if (text[i] == ' ' || text[i] == '\0') {
          reverse(text + start, i - start);
          start = i + 1;
        }
        if (text[i] == '\0')
          break;
        i++;
      }
      for (i = 0; text[i] != '\0'; i++)
        putchar(text[i]);
      putchar('\n');
      return 0;
    }

and their parts, named, with their shapes, proved by evaluation
(`rvBody_body`, `mainBody_body`). `(char *)s` of a `char *` is an
identity cast, which the frontend elaborates as `.conv .cast` (C17
6.5.4p5); `(char *)s + len - 1` is `((char *)s + len) - 1` (6.5.6);
`text`, an array, decays to a pointer to its first element (6.3.2.1p3)
and `text[i]` is `*(text + i)` (6.5.2.1p2), a `char`, promoted to `int`
for the comparisons (6.3.1.1p2, 6.5.9p4) and converted to `int` as
`putchar`'s argument (6.5.2.2p7). The frontend ends `main`'s body with a
second `return 0;` (5.1.2.2.3: reaching the `}` of `main` returns 0).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Types -/

/-- `int`. -/
abbrev tInt : QualType := .mk (.int .int) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none
/-- `char`. -/
abbrev tChar : QualType := .mk (.int .char) {} none
/-- `char *`. -/
abbrev tPC : QualType := .mk (.pointer tChar) {} none
/-- `char[31]`, `text`'s type. -/
abbrev tText : QualType := .mk (.array tChar (.fixed 31)) {} none

/-- `putchar`'s type, `int (int)`, with a prototype. -/
abbrev pcFty : FunType := .mk tInt [tInt] false true
/-- `reverse`'s type, `void (char *, int)`, with a prototype. -/
abbrev rvFty : FunType := .mk tVoid [tPC, tInt] false true

/-! ### The declarations -/

/-- `reverse`'s declaration. -/
def rvDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "reverse")).get!
/-- `reverse`'s body. -/
def rvBody : FunctionBody := rvDecl.body.get!
/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!
/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem rvDecl_body : rvDecl.body = some rvBody := by rfl
theorem rvDecl_type : rvDecl.type = rvFty := by rfl
theorem rvDecl_variadic : rvDecl.type.variadic = false := by rfl
theorem rvBody_hasVolParam : hasVolParam rvBody = false := by rfl
theorem rvDecl_noreturn (L : VerifiedCC.C.Linked) : ¬ L.NoreturnFn rvDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show rvDecl.noreturn = false by rfl, show rvDecl.linkage = .internal by rfl] at h
theorem rvBody_names : rvBody.params.toList.map (·.var.name) = ["s", "len"] := by rfl
theorem rvBody_incoming : rvBody.params.toList.map (·.incoming.ty.nonAtomic) = [tPC.ty, .int .int] := by rfl

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl
theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

/-! ### Expressions -/

/-- The `int` local `x`, an lvalue. -/
abbrev lvL (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tInt .lvalue l
/-- The rvalue of the `int` local `x`. -/
abbrev rdL (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvL x l₁) false false []) tInt .rvalue l₂
/-- The `int` constant `v`. -/
abbrev cK (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tInt .rvalue l
/-- The `char *` local `x`, an lvalue. -/
abbrev lvP (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tPC .lvalue l
/-- The rvalue of the `char *` local `x`. -/
abbrev rdP (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvP x l₁) false false []) tPC .rvalue l₂

/-- `len < 2`. -/
abbrev lenLt2 (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdL "len" l[0]! l[1]!) (cK 2 l[2]!) false) tInt .rvalue l[3]!
/-- `(char *)s`. -/
abbrev castS (l : List SrcPos) : Expr := .mk (.conv .cast (rdP "s" l[0]! l[1]!) true false []) tPC .rvalue l[2]!
/-- `(char *)s + len - 1`. -/
abbrev hiE (lc ll : List SrcPos) (a c d : SrcPos) : Expr :=
  .mk (.ptrAdd (.mk (.ptrAdd (castS lc) (rdL "len" ll[0]! ll[1]!) 1 false) tPC .rvalue a) (cK 1 c) 1 true) tPC .rvalue d
/-- `lo < hi`. -/
abbrev loLtHi (l : List SrcPos) : Expr :=
  .mk (.cmp .lt .pointer (rdP "lo" l[0]! l[1]!) (rdP "hi" l[2]! l[3]!) false) tInt .rvalue l[4]!
/-- `*x`, `x` a `char *` local, an lvalue. -/
abbrev starLv (x : String) (l : List SrcPos) : Expr := .mk (.deref (rdP x l[0]! l[1]!) false) tChar .lvalue l[2]!
/-- `*x`, read. -/
abbrev starRd (x : String) (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (starLv x [l[0]!, l[1]!, l[2]!]) false false []) tChar .rvalue l[3]!
/-- The rvalue of the `char` local `t`. -/
abbrev rdT (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "t")) tChar .lvalue l₁) false false []) tChar .rvalue l₂
/-- `x++` (`inc`) or `x--`, `x` a `char *` local. -/
abbrev ptrStep (inc : Bool) (x : String) (l₁ l₂ : SrcPos) : Stmt :=
  .expr (.mk (.ptrIncDec false inc (lvP x l₁) 1) tPC .rvalue l₂)

/-- The loop's body: `char t = *lo; *lo = *hi; *hi = t; lo++; hi--;`. -/
abbrev swapS (lt lsl lsh : List SrcPos) (a₁ : SrcPos) (lhl : List SrcPos) (l₁ l₂ : SrcPos) (a₂ : SrcPos)
    (i₁ i₂ d₁ d₂ : SrcPos) : Stmt :=
  .block #["t"] #[.init "t" #[.store #[] (starRd "lo" lt)],
    .expr (.mk (.assign (starLv "lo" lsl) (starRd "hi" lsh)) tChar .rvalue a₁),
    .expr (.mk (.assign (starLv "hi" lhl) (rdT l₁ l₂)) tChar .rvalue a₂),
    ptrStep true "lo" i₁ i₂, ptrStep false "hi" d₁ d₂]

/-- **`reverse`'s body**: a block declaring `lo` and `hi`, the early
return, their initialisations and the loop. -/
theorem rvBody_body : ∃ (l2 lc₁ lc₂ ll : List SrcPos) (a c d : SrcPos) (lw lt lsl lsh : List SrcPos) (a₁ : SrcPos)
    (lhl : List SrcPos) (l₁ l₂ a₂ i₁ i₂ d₁ d₂ : SrcPos),
    rvBody.body = .block #["lo", "hi"] #[.ite (lenLt2 l2) (.ret none) .null,
      .init "lo" #[.store #[] (castS lc₁)], .init "hi" #[.store #[] (hiE lc₂ ll a c d)],
      .while (loLtHi lw) (swapS lt lsl lsh a₁ lhl l₁ l₂ a₂ i₁ i₂ d₁ d₂)] :=
  ⟨[_, _, _, _], [_, _, _], [_, _, _], [_, _], _, _, _, [_, _, _, _, _], [_, _, _, _], [_, _, _], [_, _, _, _], _,
    [_, _, _], _, _, _, _, _, _, _, rfl⟩

/-- `text`, decayed. -/
abbrev txDecay (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global "text" none)) tText .lvalue l₁) false false []) tPC .rvalue l₂
/-- `text + x`, `x` an `int` local. -/
abbrev txAdd (x : String) (l : List SrcPos) : Expr :=
  .mk (.ptrAdd (txDecay l[0]! l[1]!) (rdL x l[2]! l[3]!) 1 false) tPC .rvalue l[4]!
/-- `text[i]`, read: `*(text + i)`, a `char`. -/
abbrev txAt (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (txAdd "i" [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!]) true) tChar .lvalue l[5]!) false false [])
    tChar .rvalue l[6]!
/-- `text[i] op c`, `text[i]` promoted to `int`. -/
abbrev txCmp (o : CmpOp) (c : Int) (l : List SrcPos) : Expr :=
  .mk (.cmp o (.signed 32) (.mk (.conv .intPromotion (txAt [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!]) false false [])
    tInt .rvalue l[7]!) (cK c l[8]!) false) tInt .rvalue l[9]!
/-- `x++`, `x` an `int` local. -/
abbrev incL (x : String) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec false true (lvL x l₁) (.signed 32) tInt false) tInt .rvalue l₂

/-- `reverse(text + start, i - start)`. -/
abbrev callRv (rT rP : QualType) (l₁ l₂ : SrcPos) (la ld : List SrcPos) (l : SrcPos) : Expr :=
  callNE (.global "reverse" none) rT l₁ rP l₂
    #[txAdd "start" la, .mk (.arith .sub (.signed 32) (rdL "i" ld[0]! ld[1]!) (rdL "start" ld[2]! ld[3]!) false) tInt
      .rvalue ld[4]!] rvFty false tVoid .rvalue l

/-- The first loop's body. -/
abbrev scanS (lw₁ lw₂ : List SrcPos) (lo : SrcPos) (rT rP : QualType) (r₁ r₂ : SrcPos) (la ld : List SrcPos)
    (rl : SrcPos) (ls : List SrcPos) (lz : List SrcPos) (i₁ i₂ : SrcPos) : Stmt :=
  .block #[] #[
    .ite (.mk (.logOr (txCmp .eq 32 lw₁) (txCmp .eq 0 lw₂)) tInt .rvalue lo)
      (.block #[] #[.expr (callRv rT rP r₁ r₂ la ld rl),
        .expr (.mk (.assign (lvL "start" ls[0]!) (.mk (.arith .add (.signed 32) (rdL "i" ls[1]! ls[2]!) (cK 1 ls[3]!) false)
          tInt .rvalue ls[4]!)) tInt .rvalue ls[5]!)]) .null,
    .ite (txCmp .eq 0 lz) .break .null,
    .expr (incL "i" i₁ i₂)]

/-- `putchar(text[i]);`. -/
abbrev putS (gT gP : QualType) (lp lt : List SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) gT lp[0]! gP lp[1]! (.mk (.conv .assign (txAt lt) false false []) tInt .rvalue lp[2]!)
    pcFty false tInt .rvalue lp[3]!)

/-- **`main`'s body**: a block declaring `i` and `start`, their
initialisations, the first loop, the second (its first clause before it,
in a block), `putchar('\n')` and `return 0;` twice. -/
theorem mainBody_body : ∃ (z₁ z₂ : SrcPos) (lw₁ lw₂ : List SrcPos) (lo : SrcPos) (rT rP : QualType) (r₁ r₂ : SrcPos)
    (la ld : List SrcPos) (rl : SrcPos) (ls lz : List SrcPos) (i₁ i₂ : SrcPos) (lz₀ lc : List SrcPos) (j₁ j₂ : SrcPos)
    (gT gP : QualType) (lp lt : List SrcPos) (nT nP : QualType) (ln : List SrcPos) (q₁ q₂ : SrcPos),
    mainBody.body = .block #["i", "start"] #[.init "i" #[.store #[] (cK 0 z₁)], .init "start" #[.store #[] (cK 0 z₂)],
      .for none none (scanS lw₁ lw₂ lo rT rP r₁ r₂ la ld rl ls lz i₁ i₂) .none,
      .block #[] #[.expr (.mk (.assign (lvL "i" lz₀[0]!) (cK 0 lz₀[1]!)) tInt .rvalue lz₀[2]!),
        .for (some (txCmp .ne 0 lc)) (some (incL "i" j₁ j₂)) (putS gT gP lp lt) .expr],
      .expr (call1E (.global "putchar" none) nT ln[0]! nP ln[1]! (cK 10 ln[2]!) pcFty false tInt .rvalue ln[3]!),
      .ret (some (cK 0 q₁)), .ret (some (cK 0 q₂))] :=
  ⟨_, _, [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, [_, _, _, _, _],
    [_, _, _, _, _], _, [_, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _], _, _, [_, _, _], [_, _, _, _, _, _, _, _, _, _],
    _, _, _, _, [_, _, _, _], [_, _, _, _, _, _, _], _, _, [_, _, _, _], _, _, rfl⟩

end TrackerTheorems.Revcast
