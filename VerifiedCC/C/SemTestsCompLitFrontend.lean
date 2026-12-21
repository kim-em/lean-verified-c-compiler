/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.Names
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Compound literals and statement expressions at the frontend boundary

The C semantics' compound literals (`Red.litStart` to `Red.litDone`) and
statement expressions (`Step.stmtExprS` to `Step.gotoInUB`) rest on how the
pinned frontend represents them (docs/C-SEMANTICS.md, *Compound literals
and statement expressions*). These tests run it on C source and check that
representation:

* a block-scope compound literal is a `compoundLit x steps` whose object
  `x` is a local of the innermost enclosing block, a loop body being a
  block of its own (`frontend_lit_in_loop_block`: so a new object for each
  iteration, C17 6.5.2.5p5), and of the block holding a label a `goto`
  goes back to (`frontend_lit_goto_same_block`: the jump keeps it, so the
  literal designates the same object, 6.5.2.5p15, while a loop's
  body gets a new one each iteration, p16), while a literal in a loop's
  controlling expression is a local of a block around the loop
  (`frontend_lit_loop_header_block`: the same object on every test);
* C17 6.5.2.5p15's example as written has its literal in the block
  holding `again`, one store of `j++` into `i` (`frontend_lit_p15_example`);
* a file-scope compound literal is a global `__compound_literal.N` with no
  linkage and a static initialiser, which the program's start
  initialises as any other object of static storage duration
  (`frontend_lit_file_scope`, 6.5.2.5p5), and whose symbol the intake
  refuses (`names.symbol`: it has a dot);
* a GNU range designator of more than one element with side effects in
  a literal uses a temporary for each such expression leaf, assigned at
  its first surviving store, which the intake refuses
  (`frontend_lit_range_temp`), as does one that reads an object, and one with neither repeats the value expression
  in each store
  (`frontend_lit_range_shared`);
* in GNU C a literal of the declared object's own type as its
  initialiser is the braced list itself, with no literal object
  (`frontend_lit_same_type_init`);
* `(union U){.i = 7}` is one store, `(int[2]){}` one zero step and
  `(char[4]){"ab"}` one string step (`frontend_lit_single_steps`);
* `++*q` with `q` a pointer to a pointer to a VLA is the dedicated node
  `vmPtrIncDec` (`frontend_vm_ptr_incdec`), and a VLA type name in an
  expression the node `vlaBoundExpr` (`frontend_vla_bound_expr`), no
  longer a compound literal and a statement expression;
* a statement expression is `stmtExpr locals body value`: its objects,
  its statements and its last expression statement
  (`frontend_stmt_expr_shape`), always an rvalue: a body GCC 14 folds to
  an lvalue is that lvalue, with no `stmtExpr` node
  (`frontend_stmt_expr_lvalue`), and a literal of its own is read inside
  (`frontend_stmt_expr_own_literal`); a trailing null statement is skipped
  for the value (`frontend_stmt_expr_trailing_null`);
* a label in a statement expression is found by `seekList` in its
  statements (`Cont.seekIn`), not by the function body's `seek`
  (`frontend_stmt_expr_label_inside`), and a jump into a statement
  expression, by `goto` or `switch`, is refused
  (`frontend_stmt_expr_jump_into`);
* the frontend folds `sizeof` of a statement expression with a labelled
  final expression to the size of its value's type, 4, as GCC does
  (`frontend_stmt_expr_labelled_sizeof`).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsCompLitFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source in a dialect (`gnu17` by default):
its program, or the identifiers of its error diagnostics. -/
def parse (src : String) (d : LeanCFrontend.Dialect := .default) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := { dialect := d }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The body of the function `f` of a C source. -/
def bodyOf (src : String) (d : LeanCFrontend.Dialect := .default) : Except String Stmt :=
  match parse src d with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some fb, .. } => .ok fb.body
    | _ => .error "no function f"

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

/-- The locals of the blocks of a statement, outermost first, in order. -/
partial def blockLocals : Stmt → List (List String)
  | .block xs ss => xs.toList :: ss.toList.flatMap blockLocals
  | .ite _ t e => blockLocals t ++ blockLocals e
  | .while _ s | .doWhile s _ | .for _ _ s _ | .switch _ s | .case _ _ s | .default s | .label _ s => blockLocals s
  | _ => []

/-- The first `for` statement's body. -/
partial def firstForBody : Stmt → Option Stmt
  | .for _ _ s _ => some s
  | .block _ ss => ss.toList.findSome? firstForBody
  | .ite _ t e => (firstForBody t).orElse fun _ => firstForBody e
  | .while _ s | .doWhile s _ | .label _ s => firstForBody s
  | _ => none

/-- The compound literal of `p = &(int){i};` in a `for` body is a local
of the body's block, not of an enclosing one: each iteration enters the
block, so allocates a new object (C17 6.5.2.5p5, 6.2.4p6). -/
theorem frontend_lit_in_loop_block : True := by
  run_tac do
    let src := "int f(int n) { int *p; for (int i = 0; i < n; i++) { p = &(int){i}; } return 0; }"
    expectOk ((bodyOf src).map fun b => (firstForBody b).map blockLocals)
      (some [["__compound_literal.0"]])
    expectOk ((bodyOf src).map fun b => (blockLocals b).take 2) [["p"], ["i"]]
  trivial

/-- The locals of the innermost block that holds a `for` statement
directly among its statements. -/
partial def forBlockLocals : Stmt → Option (List String)
  | .block xs ss =>
    (ss.toList.findSome? forBlockLocals).orElse fun _ =>
      if ss.toList.any (fun | .for .. => true | _ => false) then some xs.toList else none
  | .ite _ t e => (forBlockLocals t).orElse fun _ => forBlockLocals e
  | .while _ s | .doWhile s _ | .for _ _ s _ | .label _ s => forBlockLocals s
  | _ => none

/-- A compound literal in a `for` loop's controlling expression is not a
local of the body's block but of the block immediately around the loop
(with `i`, not the function body's, with `s`), so every test
of the condition evaluates it again in the same object's lifetime, over
the earlier instance (`SemTestsCompLit.lit_reeval_multi_starts`). -/
theorem frontend_lit_loop_header_block : True := by
  run_tac do
    let src := "int f(int n) { int s = 0; for (int i = 0; i < *(int[2]){n, 1}; i++) { s++; } return s; }"
    match bodyOf src with
    | .error e => throwError m!"{e}"
    | .ok b =>
      unless (firstForBody b).map blockLocals == some [[]] do
        throwError m!"the body's blocks: {(firstForBody b).map blockLocals}"
      match forBlockLocals b with
      | some xs =>
        unless xs.contains "__compound_literal.0" && !xs.contains "s" do
          throwError m!"the block around the loop: {xs}"
      | none => throwError m!"no block around the loop: {blockLocals b}"
  trivial

/-- The steps of the compound literals in an expression (under `&`,
conversions, the right of an assignment and the operands of a comma). -/
partial def litSteps : Ast.Expr → List (Array InitStep)
  | .mk (.compoundLit _ steps) _ _ _ => [steps]
  | .mk (.addrOf e) _ _ _ | .mk (.conv _ e _ _ _) _ _ _ | .mk (.assign _ e) _ _ _ => litSteps e
  | .mk (.comma a b) _ _ _ => litSteps a ++ litSteps b
  | _ => []

/-- The steps of the compound literals in a statement's expressions and
initialisers. -/
partial def stmtLitSteps : Stmt → List (Array InitStep)
  | .block _ ss => ss.toList.flatMap stmtLitSteps
  | .expr e => litSteps e
  | .label _ s => stmtLitSteps s
  | .init _ steps => steps.toList.flatMap fun | .store _ e => litSteps e | _ => []
  | _ => []

/-- `(union U){.i = 7}`, with `union U { int i; long l; }`, is the
literal of a single store, into `i` (4 of its 8 bytes), and
`(int[2]){}` the literal of a single zero step over the whole array, and
`(char[4]){"ab"}` of a single string step: the shapes
`SemTestsCompLit.lit_reeval_partial_starts`, `lit_reeval_zero_runs` and
`lit_string_runs` take. -/
theorem frontend_lit_single_steps : True := by
  run_tac do
    for (src, want) in [("union U { int i; long l; }; int f(void) { union U *p = &(union U){.i = 7}; return 0; }",
          "store [member 0]"), ("int f(void) { int *p = (int[2]){}; return 0; }", "zero []"),
        ("int f(void) { char *p = (char[4]){\"ab\"}; return p[1]; }", "string []")] do
      match bodyOf src with
      | .error e => throwError m!"{e}"
      | .ok b => match stmtLitSteps b with
        | [steps] => match steps.toList, want with
          | [.store #[.member _ 0] _], "store [member 0]" => pure ()
          | [.zero #[]], "zero []" => pure ()
          | [.string #[] _ _], "string []" => pure ()
          | _, _ => throwError m!"{src}: {steps.size} steps"
        | ls => throwError m!"{src}: {ls.length} literals"
  trivial

/-- The compound literal after `L:` is a local of the block holding the
label, so the `goto L` back keeps its block (`Step.gotoS`, `keptPart`):
it designates the same object when evaluated again (6.5.2.5p15, whose
example has `p == q` hold). -/
theorem frontend_lit_goto_same_block : True := by
  run_tac do
    let src := "int f(void) { int *p, *q = 0; L: p = &(int){1}; if (!q) { q = p; goto L; } return p == q; }"
    expectOk ((bodyOf src).map blockLocals) [["p", "q", "__compound_literal.0"], []]
  trivial

/-- C17 6.5.2.5p15 (EXAMPLE 8) as written, in strict C17: the literal
`(struct s){ j++ }` is a local of the function body's block, which holds
the label `again` (so the backward `goto` keeps its object), and is a
single store of the post-increment `j++` into member `i`: the shape
`SemTestsCompLit.lit_p15_struct` runs twice, the second time over the
initialised object. The whole program is not run: that needs
an executable stepper for the semantics, and the pull request that adds
one is to test the example through its final `return` (a known gap). -/
theorem frontend_lit_p15_example : True := by
  run_tac do
    let src := "struct s { int i; };\nint f(void) {\n  struct s *p = 0, *q;\n  int j = 0;\nagain:\n  q = p, p = &((struct s){ j++ });\n  if (j < 2) goto again;\n  return p == q && q->i == 1;\n}"
    match bodyOf src ⟨.c17, false⟩ with
    | .error e => throwError m!"{e}"
    | .ok b =>
      match blockLocals b with
      | xs :: _ =>
        unless xs.contains "__compound_literal.0" && xs.contains "p" && xs.contains "j" do
          throwError m!"the body's block: {xs}"
      | [] => throwError "no block"
      match stmtLitSteps b with
      | [steps] => match steps.toList with
        | [.store #[.member _ 0] (.mk (.incDec false true _ _ _ _) _ _ _)] => pure ()
        | _ => throwError m!"{steps.size} steps, not one store of j++ into i"
      | ls => throwError m!"{ls.length} literals"
  trivial

/-- In GNU C (not in strict C17, where it is a constraint violation at
file scope, 6.7.9p4, and a literal at block scope), a compound literal of
the declared object's own type as its initialiser is taken as the braced
list itself (GCC's extension; the frontend's `compoundAsList?`), at
file and at block scope: no `compoundLit` node and no
`__compound_literal.N` object, so neither the semantics' literal rules
nor `names.symbol` apply to it. -/
theorem frontend_lit_same_type_init : True := by
  run_tac do
    match parse "int x = (int){42}; int f(void) { int y = (int){7}; return x + y; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      unless (p.globals.toList.map (·.name)) == ["x"] do
        throwError m!"globals: {p.globals.toList.map (·.name)}"
      match p.globals.toList with
      | [g] => unless (g.init.map (·.flat.toList)) == some [.int 4 42] do
          throwError m!"x's data: {repr (g.init.map (·.flat))}"
      | _ => throwError "no x"
    expectOk ((bodyOf "int f(void) { int y = (int){7}; return y; }").map fun b =>
      ((blockLocals b), stmtLitSteps b |>.length)) ([["y"]], 0)
    match parse "int x = (int){42};" ⟨.c17, false⟩ with
    | .error _ => pure ()
    | .ok _ => throwError "strict C17 took a file-scope compound literal as a constant initialiser"
  trivial

/-- A file-scope compound literal is an object of static storage duration
(6.5.2.5p5): a global with no linkage, a definition, and a static
initialiser, which the program's start writes (`InitMem`) as for any
global: here the data `1, 2`; `p`'s data is the address of the literal's
global. The literal is representable, not compiled: its symbol has a dot,
which the intake's `names.symbol` check refuses, for the object and for
the address in `p`'s initialiser. -/
theorem frontend_lit_file_scope : True := by
  run_tac do
    match parse "int *p = (int[]){1, 2}; int f(void) { return p[1]; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p =>
      match p.globals.toList.find? (·.name == "__compound_literal.p.0"), p.globals.toList.find? (·.name == "p") with
      | some g, some gp =>
        unless g.linkage == .none && g.status == .definition do
          throwError m!"the literal's global: {repr g.linkage}, {repr g.status}"
        unless (g.init.map (·.flat.toList)) == some [.int 4 1, .int 4 2] do
          throwError m!"the literal's data: {repr (g.init.map (·.flat))}"
        unless (gp.init.map (·.flat.toList)) == some [.addr "__compound_literal.p.0" 0] do
          throwError m!"p's data: {repr (gp.init.map (·.flat))}"
        unless g.symbol == "__compound_literal.p.0" &&
            ((VerifiedCC.Frontend.Names.check p).map (·.id)).toList == ["names.symbol", "names.symbol"] do
          throwError m!"the literal's symbol {g.symbol} is not refused by Names"
      | _, _ => throwError "no global for the literal or for p"
  trivial

/-- `++*q`, `q` a pointer to a pointer to a VLA: the frontend gives the
dedicated node `vmPtrIncDec` (lean-c-frontend 2ea5ed2, #142), one
read-modify-write of `*q` scaled by the element size, where it used to
make a compound literal `(T **){&*q}` and increment through it. Its
lvalue is `*q`, of `q` read, and its stride the saved bound of `n` times
4. The
intake refuses the node (`slice.vla`); its rule is `Red.vmPtrIncDec`
(`SemTestsVolRMW`: `vm_ptr_inc`). -/
theorem frontend_vm_ptr_incdec : True := by
  run_tac do
    -- `(pre, inc)`, the lvalue `*q` (a dereference of `q` read), and
    -- the stride, the saved bound `__vla_bound.0` times 4
    let ok : Ast.Expr → Ast.Expr → Bool := fun l sz =>
      (match l.node, l.cat with
        | .deref ⟨.conv .lvalue ⟨.var (.local "q"), _, _, _⟩ _ _ _, _, _, _⟩ false, .lvalue => true
        | _, _ => false) &&
      (match sz.node with
        | .arith .mul (.unsigned 64) ⟨.conv .lvalue ⟨.var (.local "__vla_bound.0"), _, _, _⟩ _ _ _, _, _, _⟩
            ⟨.intConst 4, _, _, _⟩ _ => true
        | _ => false)
    let shape : Stmt → Option (Bool × Bool × Bool)
      | .expr ⟨.conv _ ⟨.vmPtrIncDec pre inc l sz, _, _, _⟩ _ _ _, _, _, _⟩ => some (pre, inc, ok l sz)
      | .expr ⟨.vmPtrIncDec pre inc l sz, _, _, _⟩ => some (pre, inc, ok l sz)
      | _ => none
    expectOk ((bodyOf "int f(int n, int (**q)[n]) { ++*q; return 0; }").map fun
        | .block _ ss => ss.toList.findSome? shape
        | _ => none) (some (true, true, true))
  trivial

/-- The bound name of the `vlaBoundExpr` an expression is, under
conversions. -/
def vlaBoundOf : Ast.Expr → Option String
  | ⟨.vlaBoundExpr b _ _, _, _, _⟩ => some b
  | ⟨.conv _ e _ _ _, _, _, _⟩ => vlaBoundOf e
  | _ => none

/-- A VLA type name in an expression, `sizeof(int[n])`, becomes the
dedicated node `vlaBoundExpr` (lean-c-frontend 2ea5ed2, #161), which
saves the bound and yields its `rest`, where it used to be a `comma`
whose first operand is a statement expression. The intake refuses the
node (`slice.vla`); its rules are `Red.vlaBoundL` and `Red.vlaBoundR`
(`SemTestsVla`: `vla_bound_expr_value`). -/
theorem frontend_vla_bound_expr : True := by
  run_tac do
    let shape : Stmt → Option String
      | .ret (some e) => vlaBoundOf e
      | _ => none
    expectOk ((bodyOf "int f(int n) { return sizeof(int[n]); }").map fun
        | .block _ ss => (ss.toList.findSome? shape).map (·.startsWith "__vla_bound.")
        | _ => none) (some true)
  trivial

/-- `({ int x = 1; x + 1; })`: its object `x`, the statement before the
value, and the value, an rvalue. -/
theorem frontend_stmt_expr_shape : True := by
  run_tac do
    expectOk ((bodyOf "int f(void) { return ({ int x = 1; x + 1; }); }").map fun
        | .block _ #[.ret (some ⟨.stmtExpr xs body (some v), _, cat, _⟩)] =>
            some (xs.toList, body.size, v.cat == .rvalue, cat == .rvalue)
        | _ => none) (some (["x"], 1, true, true))
  trivial

/-- `({ x; }) = 3` is accepted: a statement expression whose body is an
lvalue expression only is that lvalue (GCC 14), and the frontend gives
the lvalue itself, with no `stmtExpr` node (lean-c-frontend#392). -/
theorem frontend_stmt_expr_lvalue : True := by
  run_tac do
    expectOk ((bodyOf "int f(int x) { ({ x; }) = 3; return x; }").map fun
        | .block _ ss => ss.toList.findSome? fun
          | .expr ⟨.assign ⟨.var (.local x), _, cat, _⟩ _, _, _, _⟩ =>
              some (x, cat == .lvalue)
          | _ => none
        | _ => none) (some ("x", true))
  trivial

/-- `({ (int){42}; })`: the value is the compound literal's, an object
of the statement expression itself; a statement expression is always an
rvalue (lean-c-frontend#392), so the lvalue conversion is inside it, read
while the object is alive (`Step.stmtExprVal`). -/
theorem frontend_stmt_expr_own_literal : True := by
  run_tac do
    let shape : Stmt → Option (Bool × Bool)
      | .ret (some ⟨.stmtExpr xs _ (some ⟨.conv .lvalue ⟨.compoundLit x _, _, _, _⟩ _ _ _, _, vcat, _⟩), _, cat, _⟩) =>
          some (xs.contains x, vcat == .rvalue && cat == .rvalue)
      | _ => none
    expectOk ((bodyOf "int f(void) { return ({ (int){42}; }); }").map fun
        | .block _ ss => ss.toList.findSome? shape
        | _ => none) (some (true, true))
  trivial

/-- `({ x++; ; })`: as in GCC 14, the value is that of the last item that
is not a null statement, so `x++`'s (lean-c-frontend#392); the null
statement is the body, before the value. -/
theorem frontend_stmt_expr_trailing_null : True := by
  run_tac do
    expectOk ((bodyOf "int f(int x) { ({ x++; ; }); return x; }").map fun
        | .block _ ss => ss.toList.findSome? fun
          | .expr ⟨.stmtExpr _ #[.null] (some ⟨.incDec false true ⟨.var (.local x), _, _, _⟩ _ _ _, _, _, _⟩), _, _, _⟩ => some x
          | _ => none
        | _ => none) (some "x")
  trivial

/-- `({ L: x++; if (x < 3) goto L; x; })`: the label `L` is in the
statement expression's statements, where `seekList` (so `Cont.seekIn`)
finds it, and the function body's `seek` does not look into the
expression (`Step.gotoS` does not apply; `Step.gotoInS` does). -/
theorem frontend_stmt_expr_label_inside : True := by
  run_tac do
    let src := "int f(int x) { ({ L: x++; if (x < 3) goto L; x; }); return x; }"
    let inner : Stmt → Option Bool
      | .expr ⟨.stmtExpr _ body _, _, _, _⟩ | .expr ⟨.conv _ ⟨.stmtExpr _ body _, _, _, _⟩ _ _ _, _, _, _⟩ =>
          some (seekList (.label "L") body.toList).isSome
      | _ => none
    expectOk ((bodyOf src).map fun b => ((seek (.label "L") b).isSome, match b with
      | .block _ ss => ss.toList.findSome? inner
      | _ => none)) (false, some true)
  trivial

/-- A jump into a statement expression is refused (GCC: "Jumping into a
statement expression with goto or using a switch statement outside the
statement expression with a case or default label inside the statement
expression is not permitted"), by `goto` and by `switch`. -/
theorem frontend_stmt_expr_jump_into : True := by
  run_tac do
    for src in ["int f(int x) { goto L; ({ L: x++; x; }); return x; }",
        "int f(int x) { switch (x) { case 0: ({ case 1: x++; x; }); } return x; }"] do
      match parse src with
      | .error ids => unless ids.contains "stmt.jump-into-stmt-expr" do throwError m!"{src}: {ids}"
      | .ok _ => throwError m!"{src}: the jump into is accepted"
  trivial

/-- A GNU range designator whose value has no side effects and reads no
object, `(int[3]){[0 ... 1] = 7, [2] = ++i}`, is a store per element of
the range, each with the same value expression (here `7`): the semantics
evaluates it once and holds the value for both stores (`litHold`,
`SemTestsCompLit.lit_range_once`), the shared value GCC's range gives. A value that reads an
object, `[0 ... 1] = i`, the frontend holds in a `__range.N` temporary
since lean-c-frontend's decision 56 (lean-c-frontend#318), assigned by
the first store, as for a value with side effects (below). -/
theorem frontend_lit_range_shared : True := by
  run_tac do
    match bodyOf "int f(void) { int i = 0; int *p = (int[3]){[0 ... 1] = 7, [2] = ++i}; return p[0]; }" with
    | .error e => throwError m!"{e}"
    | .ok b => match stmtLitSteps b with
      | [steps] => match steps.toList with
        | [.store _ e₀, .store _ e₁, .store _ e₂] =>
          unless e₀ == e₁ && !(e₁ == e₂) do
            throwError m!"the range's stores do not share their value: {repr e₀} / {repr e₁}"
          unless e₀ matches .mk (.intConst 7) .. do throwError m!"the range's value is {repr e₀}"
          unless e₂ matches .mk (.incDec true true (.mk (.var (.local "i")) ..) ..) .. do
            throwError m!"the third store's value is {repr e₂}, not ++i"
        | _ => throwError m!"{steps.size} steps, not three stores"
      | ls => throwError m!"{ls.length} literals"
    match bodyOf "int f(void) { int i = 0; int *p = (int[3]){[0 ... 1] = i, [2] = ++i}; return p[0]; }" with
    | .error e => throwError m!"{e}"
    | .ok b => match stmtLitSteps b with
      | [steps] => match steps.toList with
        | [.store _ (.mk (.assign (.mk (.var (.local t)) _ _ _) rhs) _ _ _), .store _ e₁, .store _ e₂] =>
          unless t.startsWith "__range." do throwError m!"the first store assigns {t}"
          unless rhs matches .mk (.conv .lvalue (.mk (.var (.local "i")) ..) ..) .. do
            throwError m!"the temporary is assigned {repr rhs}, not a read of i"
          match e₁ with
          | .mk (.conv .lvalue (.mk (.var (.local t')) ..) ..) .. =>
            unless t' == t do throwError m!"the second store reads {t'}, not {t}"
          | _ => throwError m!"the second store's value is {repr e₁}, not a read of {t}"
          unless e₂ matches .mk (.incDec true true (.mk (.var (.local "i")) ..) ..) .. do
            throwError m!"the third store's value is {repr e₂}, not ++i"
        | _ => throwError m!"{steps.size} steps, not a store assigning the temporary and two more"
      | ls => throwError m!"{ls.length} literals"
  trivial

/-- A GNU range designator with side effects in a compound literal,
`(int[2]){[0 ... 1] = ++i}`: the frontend evaluates `++i` once into an
unnamed temporary `__range.N`, assigned by the first store and read by
the second. The semantics evaluates a literal's values in any order
(`Red.litPick`; a declared object's too, `Step.initEarly`; a converted
value, `convAtWrite`, only as the first pending one), so without a
guard a store could read the temporary before it is assigned. The
semantics refuses a literal whose store assigns it (`RangeTemp`,
`SemTestsCompLit.lit_range_temp_stuck`), and the intake refuses the
temporary (`Slice.isRangeTemp`, `slice.range`) for literals as for
declarations. Checked here: that the function has such a temporary
among its locals, and that the literal has two steps, the first a store
assigning a `__range.` local; the second step's expression (that it
reads the temporary) is not checked. -/
theorem frontend_lit_range_temp : True := by
  run_tac do
    match parse "int f(void) { int i = 0; int *p = (int[2]){[0 ... 1] = ++i}; return p[1]; }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p => match p.functions.toList.find? (·.name == "f") with
      | some { body := some fb, .. } =>
        unless fb.locals.toList.any VerifiedCC.Frontend.Slice.isRangeTemp do
          throwError m!"no range temporary among {fb.locals.toList.map (·.name)}"
        match stmtLitSteps fb.body with
        | [steps] => match steps.toList with
          | [.store _ (.mk (.assign (.mk (.var (.local t)) _ _ _) _) _ _ _), _] =>
            unless t.startsWith "__range." do throwError m!"the first store assigns {t}"
          | _ => throwError m!"{steps.size} steps, not a store assigning the temporary and one more"
        | ls => throwError m!"{ls.length} literals"
      | _ => throwError "no function f"
  trivial

/-- The integer constant an expression folds to (under conversions):
an integer constant, or a folded `sizeof`. -/
partial def constOf : Ast.Expr → Option Int
  | .mk (.intConst v) _ _ _ => some v
  | .mk (.sizeofType _ v _) _ _ _ => some v
  | .mk (.conv _ e _ _ _) _ _ _ => constOf e
  | _ => none

/-- A labelled final expression is the statement expression's value
(lean-c-frontend 9a423d8, #155): `sizeof(({ goto L; L: 42; }))` folds to
`sizeof (int)`, 4, as GCC gives, where the frontend used to give the
statement expression no value and fold the `sizeof` to `void`'s size,
1. -/
theorem frontend_stmt_expr_labelled_sizeof : True := by
  run_tac do
    match bodyOf "int f(void) { return sizeof(({ goto L; L: 42; })); }" with
    | .error e => throwError m!"{e}"
    | .ok (.block _ ss) => match ss.toList with
      | [.ret (some e)] => unless constOf e == some 4 do throwError m!"the sizeof is folded to {constOf e}, not 4"
      | _ => throwError "not one return"
    | .ok _ => throwError "no block"
  trivial

end VerifiedCC.C.SemTestsCompLitFrontend
