/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.SumSpec
import TrackerTheorems.Logic.CallN

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation:

    int main(void) {
      int i;
      for (i = 0; i < N - 1; i++) {
        pool[i].is_link = 1;
        pool[i].v.next = &pool[i + 1];
      }
      pool[N - 1].is_link = 0;
      pool[N - 1].v.num = 42;
      for (i = 0; i < N; i += 9) {
        print_long(sum_chain(&pool[i]));
        putchar('\n');
      }
      return 0;
    }

with `N` 64. The frontend writes `pool[e]` as `*(pool + e)`, the array
decayed to a pointer to its first element (C17 6.5.2.1p2, 6.3.2.1p3),
and keeps `N - 1` as the subtraction of two `int` constants. The body's
block ends with the `return 0;` the frontend adds after the last
statement of `main` (C17 5.1.2.2.3p1), unreached.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-! ### The expressions -/

/-- `struct cell[64]`, `pool`'s type. -/
abbrev tArr : QualType := .mk (.array tCell (.fixed 64)) {} none

/-- `i`, an lvalue. -/
abbrev lvI (l : SrcPos) : Expr := .mk (.var (.local "i")) tI .lvalue l

/-- The rvalue of `i`. -/
abbrev rdI (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvI l₁) false false []) tI .rvalue l₂

/-- The `int` constant `v`, for `v` in `int`'s range (`-2 ^ 31 ≤ v < 2 ^ 31` on
this target), the range of the AST nodes the frontend gives an `int`
constant (C17 6.4.4.1p5). -/
abbrev cI (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tI .rvalue l

/-- `N - 1`, as the frontend keeps it: `64 - 1`. -/
abbrev n1E (l : List SrcPos) : Expr := .mk (.arith .sub (.signed 32) (cI 64 l[0]!) (cI 1 l[1]!) false) tI .rvalue l[2]!

/-- `i + 1`. -/
abbrev i1E (l : List SrcPos) : Expr := .mk (.arith .add (.signed 32) (rdI l[0]! l[1]!) (cI 1 l[2]!) false) tI .rvalue l[3]!

/-- `pool`, decayed to a pointer to its first cell. -/
abbrev poolE (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global "pool" none)) tArr .lvalue l₁) false false []) tPC .rvalue l₂

/-- `pool[e]`, the frontend's `*(pool + e)`. -/
abbrev cellE (e : Expr) (l : List SrcPos) : Expr :=
  .mk (.deref (.mk (.ptrAdd (poolE l[0]! l[1]!) e 16 false) tPC .rvalue l[2]!) true) tCell .lvalue l[3]!

/-- `pool[e].is_link`. -/
abbrev isLinkE (e : Expr) (l : List SrcPos) : Expr := .mk (.member (cellE e l) 10 0) tI .lvalue l[4]!

/-- `pool[e].v`. -/
abbrev vE (e : Expr) (l : List SrcPos) : Expr := .mk (.member (cellE e l) 10 1) tValue .lvalue l[4]!

/-- `pool[e].v.next`. -/
abbrev nextE (e : Expr) (l : List SrcPos) : Expr := .mk (.member (vE e l) 11 1) tPC .lvalue l[5]!

/-- `pool[e].v.num`. -/
abbrev numE (e : Expr) (l : List SrcPos) : Expr := .mk (.member (vE e l) 11 0) tL .lvalue l[5]!

/-- `&pool[e]`. -/
abbrev addrE (e : Expr) (l : List SrcPos) : Expr := .mk (.addrOf (cellE e l)) tPC .rvalue l[4]!

/-- `i = 0;`. -/
abbrev zeroI (l : List SrcPos) : Stmt := .expr (.mk (.assign (lvI l[0]!) (cI 0 l[1]!)) tI .rvalue l[2]!)

/-- `pool[e].is_link = v;`. -/
abbrev linkS (e : Expr) (v : Int) (l : List SrcPos) (l₁ l₂ : SrcPos) : Stmt :=
  .expr (.mk (.assign (isLinkE e l) (cI v l₁)) tI .rvalue l₂)

/-- `pool[i].v.next = &pool[i + 1];`. -/
abbrev nextS (l lr li l' : List SrcPos) (l₁ : SrcPos) : Stmt :=
  .expr (.mk (.assign (nextE (rdI lr[0]! lr[1]!) l) (addrE (i1E li) l')) tPC .rvalue l₁)

/-- `pool[N - 1].v.num = 42;`. -/
abbrev numS (l ln : List SrcPos) (l₁ l₂ l₃ : SrcPos) : Stmt :=
  .expr (.mk (.assign (numE (n1E ln) l) (.mk (.conv .assign (cI 42 l₁) false false []) tL .rvalue l₂)) tL .rvalue l₃)

/-- `i < N - 1`. -/
abbrev cond1 (l ln : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdI l[0]! l[1]!) (n1E ln) false) tI .rvalue l[2]!

/-- `i++`. -/
abbrev step1 (l : List SrcPos) : Expr := .mk (.incDec false true (lvI l[0]!) (.signed 32) tI false) tI .rvalue l[1]!

/-- The first loop's body: `pool[i].is_link = 1; pool[i].v.next = &pool[i + 1];`. -/
abbrev body1 (la lra lb lrb li l' : List SrcPos) (a₁ a₂ b₁ : SrcPos) : Stmt :=
  .block #[] #[linkS (rdI lra[0]! lra[1]!) 1 la a₁ a₂, nextS lb lrb li l' b₁]

/-- The first loop's `for` node, without its initializer: the frontend
gives `i = 0` as the statement before it in its block (`zeroI`,
`ForInit.expr`, C17 6.8.5.3p1), so entering this node does not reset
`i`. -/
abbrev for1 (lc ln ls la lra lb lrb li l' : List SrcPos) (a₁ a₂ b₁ : SrcPos) : Stmt :=
  .for (some (cond1 lc ln)) (some (step1 ls)) (body1 la lra lb lrb li l' a₁ a₂ b₁) .expr

/-- `i < N`. -/
abbrev cond2 (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdI l[0]! l[1]!) (cI 64 l[2]!) false) tI .rvalue l[3]!

/-- `i += 9`. -/
abbrev step2 (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .add (.signed 32) (lvI l[0]!) (cI 9 l[1]!) tI .usualArith .assign false) tI .rvalue l[2]!

/-- The argument of the call of `sum_chain`, `&pool[i]`. -/
abbrev sumArgs (lr la : List SrcPos) : Array Expr := #[addrE (rdI lr[0]! lr[1]!) la]

/-- `sum_chain(&pool[i])`. -/
abbrev sumE (sT sP : QualType) (l lr la : List SrcPos) : Expr :=
  callNE (.global "sum_chain" none) sT l[0]! sP l[1]! (sumArgs lr la) sumFty false tL .rvalue l[2]!

/-- `print_long(sum_chain(&pool[i]));`. -/
abbrev plS (pT pP sT sP : QualType) (l ls lr la : List SrcPos) : Stmt :=
  .expr (call1E (.global "print_long" none) pT l[0]! pP l[1]! (sumE sT sP ls lr la) plFty false tVoid .rvalue l[2]!)

/-- `putchar('\n');`. -/
abbrev nlS (cT cP : QualType) (l : List SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) cT l[0]! cP l[1]! (cI 10 l[2]!) pcFty false tI .rvalue l[3]!)

/-- The second loop's `for` node, without its initializer: `i = 0` is
the statement before it in its block (`zeroI`, `ForInit.expr`), so
entering this node does not reset `i`. -/
abbrev for2 (pT pP sT sP cT cP : QualType) (lc ls lp lps lpr lpa lnl : List SrcPos) : Stmt :=
  .for (some (cond2 lc)) (some (step2 ls)) (.block #[] #[plS pT pP sT sP lp lps lpr lpa, nlS cT cP lnl]) .expr

/-- `return 0;`. -/
abbrev ret0 (l : SrcPos) : Stmt := .ret (some (cI 0 l))

/-- **`main`'s body** (module documentation). -/
theorem mainBody_body : ∃ (pT pP sT sP cT cP : QualType)
    (lz lc ln ls la lra lb lrb li l' lk lkn ln' lnn lz' lc' ls' lp lps lpr lpa lnl : List SrcPos)
    (a₁ a₂ b₁ k₁ k₂ n₁ n₂ n₃ r₁ r₂ : SrcPos),
    mainBody.body = .block #["i"]
      #[.init "i" #[], .block #[] #[zeroI lz, for1 lc ln ls la lra lb lrb li l' a₁ a₂ b₁],
        linkS (n1E lkn) 0 lk k₁ k₂, numS lnn ln' n₁ n₂ n₃,
        .block #[] #[zeroI lz', for2 pT pP sT sP cT cP lc' ls' lp lps lpr lpa lnl], ret0 r₁, ret0 r₂] :=
  ⟨_, _, _, _, _, _, [_, _, _], [_, _, _], [_, _, _], [_, _], [_, _, _, _, _], [_, _], [_, _, _, _, _, _], [_, _],
    [_, _, _, _], [_, _, _, _, _], [_, _, _, _, _], [_, _, _], [_, _, _], [_, _, _, _, _, _], [_, _, _],
    [_, _, _, _], [_, _, _], [_, _, _], [_, _, _], [_, _], [_, _, _, _, _], [_, _, _, _],
    _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Cells
