/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import CFrontend.Frontend
import VerifiedCCSpec.Frontend.Slice
import Lean.Elab.Tactic

/-!
# Variable length arrays and `alloca` at the frontend boundary

The C semantics' rules for variably modified types (docs/C-SEMANTICS.md,
*Variable length arrays and `alloca`*) follow the statements and nodes
the frontend gives for them. These tests run the pinned frontend on C
source and check that it gives them:

* `int a[n];` is a `vlaBound` of a hidden `size_t` bound, then a
  `vlaAlloc` of `a` with the element's alignment, which `vlaAlign` raises
  to 16; the block ends with a `vlaFree` of `a`, and a `return` out of it
  is wrapped in a `vlaExit` of `a`; `sizeof a` is a `vlaSizeof` node
  (`frontend_vla_stmts`); for `int a[n][3]` the allocation's size and
  `sizeof a` are both the saved bound times 12 (`frontend_vla_sizes`);
  `int a[f()][g()]` calls `g` first, into two saved bounds that the size
  reads (`frontend_vla_two_bounds`);
* a `break` out of a loop body with a variable length array is wrapped in
  a `vlaExit` of it (`frontend_vla_break`), and a `continue` in a `for`
  frees the body's array and not the first clause's
  (`frontend_vla_continue`);
* a `goto` back before the declaration is wrapped in a `vlaExit`, one
  inside the scope is not (`frontend_vla_goto_back`); a type name
  `sizeof(int[n])` sets its bound in a synthesised statement expression
  (`frontend_vla_typename`); a compound literal of VLA type is rejected,
  one of pointer-to-VLA type is not (`frontend_vla_compound_literal`);
* a `goto` or `switch` into the scope of a variable length array is
  rejected (C17 6.8.6.1p1, 6.8.4.2p2; `frontend_jump_into_vla`): the
  semantics' `gotoS` and `switchV` do not check the constraint and rely
  on this (a jump over a typedef that sets no bound is not rejected,
  lean-c-frontend#150);
* `__builtin_alloca` is rejected unless the embedder declares it; with
  `allocaDecl` declared it is an embedder builtin of that name, with its
  operand converted to `unsigned long` and a `void *` result, and the
  intake refuses it (`slice.builtin`, `frontend_alloca`);
* a variably modified parameter is `[*]` in the function's type and has a
  variable bound in its body, whose first statement sets the bound; the
  two types are compatible (`qtCompat`, C17 6.7.6.2p6), and indexing it is
  a `vmPtrAdd` (`frontend_vm_param`);
* `va_arg(ap, P)` for `typedef int (*P)[n]` reads the bound the typedef
  set and evaluates none, while `__builtin_va_arg(ap, int (*)[n])` sets a
  fresh bound in a synthesised statement expression first
  (`frontend_va_arg_bounds`);
* a statement expression of `void` value that allocates a VLA has a
  result temporary of type `void`, on which the semantics is stuck
  (`frontend_stmt_expr_void_vla`, lean-c-frontend#173);
* a block-scope `static _Thread_local` pointer to a VLA type gives a
  `vlaBound` and a `vmStatic`, and the intake refuses it
  (`frontend_tls_vm_static`);
* `p += -1` on an `_Atomic` pointer to a VLA type reaches an
  out-of-range pointer-to-`long` conversion (`frontend_atomic_vm_ptr_add`,
  lean-c-frontend#186);
* a `goto` out of a statement expression in an `asm` operand gets no
  `vlaExit` (`frontend_asm_goto_no_vla_exit`, lean-c-frontend#197).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsVlaFrontend

open Lean Elab Tactic
open CFrontend CFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source with the options `opts`: its program,
or the identifiers of its error diagnostics. -/
def parseWith (opts : CFrontend.Options) (src : String) : Except (List String) Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The function `f` of a C source. -/
def fnOf (opts : CFrontend.Options) (name src : String) : Except String (FunctionDecl × FunctionBody) :=
  match parseWith opts src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (fun f => f.name == name && f.body.isSome) with
    | some f => match f.body with
      | some b => .ok (f, b)
      | none => .error "no body"
    | none => .error s!"no function {name}"

/-- The statements of a block body. -/
def blockOf : Stmt → Except String (Array Stmt)
  | .block _ ss => .ok ss
  | _ => .error "not a block"

def check (b : Bool) (what : String) : Except String Unit := if b then .ok () else .error what

def expectOk (r : Except String Unit) : TacticM Unit :=
  match r with
  | .ok () => pure ()
  | .error e => throwError m!"{e}"

def expectRejected (opts : CFrontend.Options) (src id : String) : TacticM Unit :=
  match parseWith opts src with
  | .error ids => unless ids.contains id do throwError m!"rejected with {ids}, want {id}"
  | .ok _ => throwError m!"accepted, want {id}"

def ulongQ : QualType := .mk (.int .ulong) {} none

/-- `int a[n]`: the bound, listed among the block's objects (allocated at
its entry, so that `vlaBoundS` has a block to write) while the array is
not (`vlaAlloc` allocates it), the allocation with alignment 4 (16 once
raised), the free at the block's end, the `vlaExit` around the
`return`, and `sizeof a` a `vlaSizeof` of `a`'s type. -/
theorem frontend_vla_stmts : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { int a[n]; a[0] = 1; return (int)sizeof a; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound bnd _) := ss[0]? | .error "first: not a vlaBound"
    let some (Stmt.vlaAlloc "a" _ al) := ss[1]? | .error "second: not a vlaAlloc of a"
    check (al == 4 && vlaAlign al == 16) s!"alignment {al}"
    -- the block allocates the bound at its entry, and not the array, which `vlaAlloc` allocates
    let .block names _ := b.body | .error "the body is not a block"
    check (names.contains bnd) "the block does not list the bound"
    check (!names.contains "a") "the block lists the array"
    let some lvB := b.locals.find? (·.name == bnd) | .error "no bound local"
    check (lvB.type == ulongQ) "the bound is not size_t"
    let some lvA := b.locals.find? (·.name == "a") | .error "no local a"
    check (lvA.type.ty == .array (.mk (.int .int) {} none) (.variable bnd)) "a's type"
    check (ss.back? == some (.vlaFree #["a"])) "last: not a vlaFree of a"
    let some (Stmt.vlaExit #["a"] (.ret (some e))) := ss[ss.size - 2]? | .error "no vlaExit around the return"
    let .conv .cast (.mk (.vlaSizeof t _) _ _ _) _ _ := e.node | .error "not a sizeof of a VLA"
    check (t == lvA.type) "sizeof's type"
  trivial

/-- The canonical size expression `len * elemSize` (lean-c-frontend
`docs/AST.md`, *Variably modified types*): a `size_t` product of the
lvalue conversion of the bound `bnd` and the constant `sz`. -/
def isSizeOf (bnd : String) (sz : Int) (e : Ast.Expr) : Bool :=
  match e.node with
  | .arith .mul _ l r _ =>
    (match l.node with
     | .conv .lvalue (.mk (.var (.local x)) _ _ _) _ _ => x == bnd
     | _ => false) &&
    (match r.node with
     | .intConst v => v == sz
     | _ => false) &&
    e.ty.ty == .int .ulong
  | _ => false

/-- `int a[n][3]`: the allocation's size and `sizeof a` are the same
canonical expression, the saved bound times the row's 12 bytes, so the
semantics, which evaluates them as given, computes `n * 12` from the
bound for both (`vla_sizeof_saved_bound`, `vla_goto_back_reads_bound`). -/
theorem frontend_vla_sizes : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { int a[n][3]; a[0][0] = 1; return (int)sizeof a; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound bnd _) := ss[0]? | .error "first: not a vlaBound"
    let some (Stmt.vlaAlloc "a" sz _) := ss[1]? | .error "second: not a vlaAlloc of a"
    check (isSizeOf bnd 12 sz) s!"the allocation's size is not bound * 12: {repr sz.node}"
    let some (Stmt.vlaExit #["a"] (.ret (some e))) := ss[ss.size - 2]? | .error "no vlaExit around the return"
    let .conv .cast (.mk (.vlaSizeof _ so) _ _ _) _ _ := e.node | .error "not a sizeof of a VLA"
    check (isSizeOf bnd 12 so) s!"sizeof's size is not bound * 12: {repr so.node}"
  trivial

/-- `int a[f()][g()]`: two bounds, set innermost first (GCC's order, the
frontend's `docs/AST.md`), so `g`'s call before `f`'s, each in its own
`vlaBound` of a distinct saved bound; the allocation's size is `f`'s
bound times `g`'s bound times 4 (`frontend_vla_sizes` has one bound only). -/
theorem frontend_vla_two_bounds : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "h"
      "int f(void); int g(void); int h(void) { int a[f()][g()]; a[0][0] = 1; return a[0][0]; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound b₁ e₁) := ss[0]? | .error "first: not a vlaBound"
    let some (Stmt.vlaBound b₂ e₂) := ss[1]? | .error "second: not a vlaBound"
    check (b₁ != b₂) "the two bounds share a saved bound"
    check ((reprStr e₁).contains "VarRef.global \"g\"") "the first bound does not call g"
    check ((reprStr e₂).contains "VarRef.global \"f\"") "the second bound does not call f"
    let some (Stmt.vlaAlloc "a" sz _) := ss[2]? | .error "third: not a vlaAlloc of a"
    -- `len * elemSize`: `f`'s bound times the row's size, `g`'s bound times 4
    let .arith .mul _ l r _ := sz.node | .error "the size is not a product"
    let .conv .lvalue (.mk (.var (.local x)) _ _ _) _ _ := l.node | .error "the length is not a bound's value"
    check (x == b₂) "the outer length is not f's bound"
    check (isSizeOf b₁ 4 r) s!"the row size is not g's bound times 4: {repr r.node}"
    check (sz.ty.ty == .int .ulong) "the size is not a size_t"
  trivial

/-- `break` out of a loop body with `int b[n]` frees `b`. -/
theorem frontend_vla_break : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { for (;;) { int b[n]; if (n) break; } return 0; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.for _ _ body _) := ss[0]? | .error "not a for"
    let bs : Array Stmt ← blockOf body
    check (bs.back? == some (.vlaFree #["b"])) "no vlaFree of b"
    check (bs.any fun s => match s with
      | .ite _ (.vlaExit #["b"] .break) .null => true
      | _ => false) "no vlaExit around the break"
  trivial

/-- `continue` in a `for` with `int a[n]` in its first clause and `int
b[n]` in its body frees only `b` (`vla_exit_continue_frees`): it is
wrapped in a `vlaExit` of `b`, the body ends with a `vlaFree` of `b`, and
the loop's own block, which holds `a`, ends with a `vlaFree` of `a`. -/
theorem frontend_vla_continue : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f"
      "int f(int n) { int s = 0; for (int a[n], i = 0; i < n; i += a[0]) { int b[n]; a[0] = 1; if (i) continue; s++; } return s; }"
    let ss : Array Stmt ← blockOf b.body
    let some loopBlk := ss.find? (fun s => match s with | .block _ _ => true | _ => false) | .error "no loop block"
    let ls : Array Stmt ← blockOf loopBlk
    check (ls.any fun s => match s with | .vlaAlloc "a" _ _ => true | _ => false) "no vlaAlloc of a in the loop's block"
    check (ls.back? == some (.vlaFree #["a"])) "the loop's block does not end with a vlaFree of a"
    let some (Stmt.for _ (some _) body _) := ls.find? (fun s => match s with | .for .. => true | _ => false)
      | .error "no for with a step"
    let bs : Array Stmt ← blockOf body
    check (bs.back? == some (.vlaFree #["b"])) "no vlaFree of b"
    check (bs.any fun s => match s with
      | .ite _ (.vlaExit #["b"] .continue) .null => true
      | _ => false) "no vlaExit of b alone around the continue"
  trivial

/-- A `goto` back to a label before `int a[n]` leaves `a`'s scope and is
wrapped in a `vlaExit` of `a`; one to a label after the declaration stays
in the scope and is not. -/
theorem frontend_vla_goto_back : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { l: ; int a[n]; a[0] = n; if (n--) goto l; return 0; }"
    let ss : Array Stmt ← blockOf b.body
    check (ss.any fun s => match s with
      | .ite _ (.vlaExit #["a"] (.goto "l")) _ => true
      | _ => false) "the goto back is not wrapped"
    let (_, b) ← fnOf {} "f" "int f(int n) { int a[n]; l: a[0] = n; if (n--) goto l; return 0; }"
    let ss : Array Stmt ← blockOf b.body
    check (ss.any fun s => match s with
      | .ite _ (.goto "l") _ => true
      | _ => false) "the goto inside the scope is wrapped"
  trivial

/-- `sizeof(int[n])`: the bound is set by a statement expression the
frontend synthesises, the first operand of a comma, which then runs
(`SemTestsVla.vla_typename_runs`). -/
theorem frontend_vla_typename : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "unsigned long f(int n) { return sizeof(int[n]); }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.ret (some e)) := ss[0]? | .error "not a return"
    let .comma (.mk (.stmtExpr #[] #[.vlaBound _ _] none) _ _ _) (.mk (.vlaSizeof _ _) _ _ _) := e.node
      | .error "not a comma of a statement expression and a vlaSizeof"
  trivial

/-- A `goto` or a `switch` into the scope of a variable length array is a
constraint violation, and so is one into the scope of a pointer to one
(`vmDecl`, no bound saved or array allocated at the declaration, C17
6.8.6.1p1) or of a block-scope `static` one (`vmStatic`: `static Row *q`,
with `Row` an earlier VLA typedef, saves no bound at `q`). -/
theorem frontend_jump_into_vla : True := by
  run_tac do
    expectRejected {} "int f(int n) { goto l; { int a[n]; l: a[0] = 1; } return 0; }" "stmt.jump-into-vm-scope"
    expectRejected {} "int f(int n) { switch (n) { int a[n]; case 1: return 0; } return 0; }"
      "stmt.jump-into-vm-scope"
    expectRejected {} "int f(int n) { typedef int Row[n]; goto l; Row *p; l: return 0; }"
      "stmt.jump-into-vm-scope"
    expectRejected {} "int f(int n) { typedef int Row[n]; goto l; static Row *q; l: return 0; }"
      "stmt.jump-into-vm-scope"
  trivial

/-- A compound literal whose type is a VLA is a constraint violation
(C17 6.5.2.5p1); one of pointer-to-VLA type is accepted (an object as
any compound literal is, docs/C-SEMANTICS.md). -/
theorem frontend_vla_compound_literal : True := by
  run_tac do
    expectRejected {} "int g(int n) { int *q = (int[n]){ 0 }; return q[0]; }" "expr.compound-literal-vla"
    expectOk do
      let _ ← fnOf {} "g" "int g(int n) { int (*p)[n] = (int (*)[n]){ 0 }; return p == 0; }"
  trivial

/-- The operand of an array decay, under the conversions around it. -/
partial def decayOperand (e : Ast.Expr) : Option Ast.Expr :=
  match e.node with
  | .conv .arrayDecay x _ _ => some x
  | .conv _ x _ _ => decayOperand x
  | _ => none

/-- A flexible array member (`int data[]`) is a member of type
`.array _ .incomplete`, and its decay asks no size (`decayExtent`, C17
6.7.2.1p18), so `s->data` is defined even with no room for an element,
and so is `*(&s->data)`, a `deref` of the member's address (`derefAddr`);
`Row (*p)[]` for `typedef int Row[n]` points to an `.incomplete` array of
VLA rows, whose decay asks one row (`vla_decay_incomplete_rows`). -/
theorem frontend_flex_and_incomplete_rows : True := by
  run_tac expectOk do
    let src := "struct S { int tag; int data[]; }; int *f(struct S *s) { return s->data; }"
    let p ← match parseWith {} src with
      | .ok p => pure p
      | .error ids => .error s!"rejected: {ids}"
    let (fd, b) ← fnOf {} "f" src
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.ret (some e)) := ss[0]? | .error "not a return"
    let some x := decayOperand e | .error "no decay"
    let .member .. := x.node | .error "the decay's operand is no member"
    let .array _ .incomplete := x.ty.ty | .error "the member is not of incomplete array type"
    let a : Act := { unit := 0, fn := fd, body := b, locals := fun _ => none, va := none }
    check (decayExtent { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [p] } a Mem.empty x == (0, 4))
      "the flexible member's decay asks a size"
    let src2 := "struct S { int tag; int data[]; }; int *f(struct S *s) { return *(&s->data); }"
    let p2 ← match parseWith {} src2 with
      | .ok p => pure p
      | .error ids => .error s!"rejected: {ids}"
    let (fd2, b2) ← fnOf {} "f" src2
    let ss2 : Array Stmt ← blockOf b2.body
    let some (Stmt.ret (some e2)) := ss2[0]? | .error "*&: not a return"
    let some x2 := decayOperand e2 | .error "*&: no decay"
    let .deref (.mk (.addrOf (.mk (.member ..) _ _ _)) _ _ _) _ := x2.node
      | .error "*&: the decay's operand is not a deref of the member's address"
    let a2 : Act := { unit := 0, fn := fd2, body := b2, locals := fun _ => none, va := none }
    check (decayExtent { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [p2] } a2 Mem.empty x2 == (0, 4))
      "*(&s->data) asks a size"
    let (_, b) ← fnOf {} "g" "int g(int n) { typedef int Row[n]; Row (*p)[] = 0; return p == 0; }"
    let some lv := b.locals.find? (·.name == "p") | .error "no local p"
    let .pointer (.mk (.array (.mk (.array _ (.variable _)) _ _) .incomplete) _ _) := lv.type.ty
      | .error s!"p's type: {repr lv.type.ty}"
  trivial

/-- The `vmPtrDiff` under conversions: its operands and element size. -/
partial def findPtrDiff (e : Ast.Expr) : Option (Ast.Expr × Ast.Expr × Ast.Expr) :=
  match e.node with
  | .vmPtrDiff a b sz => some (a, b, sz)
  | .conv _ x _ _ => findPtrDiff x
  | _ => none

/-- `&a[0] - &a[2]` for `int a[3][n]`: a `vmPtrDiff` whose left operand
is the row of index 0 and right the row of index 2, its element size the
saved bound times 4 (`vm_ptr_diff_negative` gives -2). -/
theorem frontend_vm_ptr_diff : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "long f(int n) { int a[3][n]; return &a[0] - &a[2]; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound bnd _) := ss[0]? | .error "first: not a vlaBound"
    let some (Stmt.vlaExit _ (.ret (some e))) := ss[ss.size - 2]? | .error "no vlaExit around the return"
    let some (l, r, sz) := findPtrDiff e | .error s!"no vmPtrDiff: {repr e.node}"
    check ((reprStr l).contains "intConst 0" && !(reprStr l).contains "intConst 2") "the left operand is not a[0]"
    check ((reprStr r).contains "intConst 2") "the right operand is not a[2]"
    check (isSizeOf bnd 4 sz) s!"the element size is not bound * 4: {repr sz.node}"
  trivial

/-- The right operand of an assignment that is a `vmPtrAdd`, under
conversions. -/
partial def findPtrAdd (e : Ast.Expr) : Option (Ast.Expr × Ast.Expr × Ast.Expr × Bool) :=
  match e.node with
  | .vmPtrAdd a i sz sub => some (a, i, sz, sub)
  | .conv _ x _ _ => findPtrAdd x
  | .assign _ r => findPtrAdd r
  | _ => none

/-- The expression without its outer conversions. -/
def stripConv : Ast.Expr → Ast.Expr
  | .mk (.conv _ x _ _) .. => stripConv x
  | e => e

/-- `e` is the local `x`, read or decayed. -/
def isLocal (x : String) (e : Ast.Expr) : Bool :=
  match (stripConv e).node with
  | .var (.local y) => y == x
  | _ => false

/-- `e` is `(*p)[2] = 99` as the frontend gives it: a store of 99 to
`*(&(*p)[0] + 2)` with the `int` element size 4, `(*p)` the row that the
local `p` points to, decayed. -/
def storesRowElem (e : Ast.Expr) : Bool :=
  match (stripConv e).node with
  | .assign lhs rhs =>
    (match (stripConv rhs).node with | .intConst 99 => true | _ => false) &&
    match lhs.node with
    | .deref ptr _ => match ptr.node with
      | .ptrAdd base idx 4 false =>
        (match (stripConv idx).node with | .intConst 2 => true | _ => false) &&
        match base.node with
        | .conv .arrayDecay row _ _ => match row.node with
          | .deref q _ => match (stripConv q).node with
            | .var (.local "p") => true
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- C17 6.5.6p10's example from source: `p += 1` is an assignment to `p`
(the local `p` itself, not only a computed value) of a `vmPtrAdd` of 1 scaled by the bound of `n` that `p`'s declarator
saved, times 4, `(*p)[2] =
99` stores 99 to element 2 (element size 4) of the row `*p`
(`storesRowElem`), and `p - a` is a `vmPtrDiff`
of the same element size (`SemTestsVla.vla_std_example` runs these steps
with that size). -/
theorem frontend_std_example : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f"
      "long f(int m, int n) { int a[m][n]; int (*p)[n] = a; p += 1; (*p)[2] = 99; return p - a; }"
    let ss : Array Stmt ← blockOf b.body
    let bnds := ss.filterMap fun s => match s with | .vlaBound x _ => some x | _ => none
    -- the bound of `p`'s type `int (*)[n]`, the last one saved
    let some bn := bnds.back? | .error "no bound for n"
    let some (pa, i, sz, sub) := ss.findSome? (fun s => match s with
        | .expr e => match (stripConv e).node with
          | .assign lhs r => match (stripConv lhs).node with
            | .var (.local "p") => findPtrAdd r
            | _ => none
          | _ => none
        | _ => none) | .error "p += 1 is no assignment of a vmPtrAdd to p"
    check (!sub && isLocal "p" pa && (match (stripConv i).node with | .intConst 1 => true | _ => false))
      "the vmPtrAdd does not add 1 to p"
    check (isSizeOf bn 4 sz) s!"the vmPtrAdd's element size is not n * 4: {repr sz.node}"
    check (ss.any fun s => match s with
      | .expr e => storesRowElem e | _ => false)
      "(*p)[2] = 99 is not a store of 99 to element 2 of the row *p"
    let some (Stmt.vlaExit _ (.ret (some e))) := ss[ss.size - 2]? | .error "no vlaExit around the return"
    let some (l, r, sz') := findPtrDiff e | .error s!"p - a is no vmPtrDiff: {repr e.node}"
    check (isLocal "p" l && isLocal "a" r) "the vmPtrDiff is not p - a"
    check (isSizeOf bn 4 sz') s!"the vmPtrDiff's element size is not n * 4: {repr sz'.node}"
  trivial

/-- `typedef int Elem[8] __attribute__((aligned(32))); typedef Elem
Row[n];`: the frontend keeps the alignment on the element type of `Row`
(`Quals.align`), which `ptrAlign` asks (`vm_ptr_align_typedef`). -/
theorem frontend_aligned_row : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" ("typedef int Elem[8] __attribute__((aligned(32)));\n" ++
      "int f(int n) { typedef Elem Row[n]; Row *p = 0; return p == 0; }")
    let some lv := b.locals.find? (·.name == "p") | .error "no local p"
    let .pointer row := lv.type.ty | .error "p is no pointer"
    let .array (.mk (.array _ (.fixed 8)) q _) (.variable _) := row.ty | .error s!"Row's type: {repr row.ty}"
    check (q.align == 32) s!"the element's alignment: {q.align}"
    check (ptrAlign Target.x86_64_linux row == 32) "ptrAlign"
  trivial

/-- `__builtin_alloca`: rejected without its declaration; with it, an
embedder builtin of its name, of type `void *`, with one operand of type
`unsigned long`, which the compiler's intake refuses (`slice.builtin`). -/
theorem frontend_alloca : True := by
  run_tac do
    let src := "int f(int n) { void *p = __builtin_alloca(n); return p != 0; }"
    expectRejected {} src "unsupported.builtin"
    expectOk do
      let (_, b) ← fnOf { builtins := #[allocaDecl] } "f" src
      let ss : Array Stmt ← blockOf b.body
      let some (Stmt.init "p" steps) := ss[0]? | .error "not the init of p"
      let some (InitStep.store _ e) := steps[0]? | .error "not a store"
      let .builtin .embedder args nm _ := e.node | .error "not an embedder builtin"
      check (nm == allocaName) s!"name {nm}"
      check (e.ty == .mk (.pointer (.mk .void {} none)) {} none) "result type"
      check (args.map (·.ty) == #[ulongQ]) "operand type"
    expectOk do
      let .ok p := parseWith { builtins := #[allocaDecl] } src | .error "rejected"
      let ids := (VerifiedCC.Frontend.Slice.check p).map (·.id)
      check (ids.contains "slice.builtin") s!"intake: {ids}"
  trivial

/-- A caller and a callee with `int a[n][n]` as a parameter. -/
def paramSrc : String :=
  "int sum(int n, int a[n][n]);\n" ++
  "int sum(int n, int a[n][n]) { return a[1][0]; }\n" ++
  "int g(int n) { int b[n][n]; b[1][0] = 5; return sum(n, b); }"

/-- `int a[n][n]` as a parameter: `int (*)[*]` in the function's type,
`int (*)[__vla_bound.N]` in its body, which sets the bound first from the
parameter `n`; compatible; `a[1]` scales by the row's run-time size (a
`vmPtrAdd`, its element size reading the bound). The call in `g` passes
`b`, of type `int (*)[__vla_bound.M]`: the definition's type is
compatible with the call's (`Linked.CompatTy` within one unit, which is
`tyCompat` without composites), and each argument's type, converted to the
prototype's `int (*)[*]`, with the definition's incoming parameter type,
as `CallStep.internal`'s `ArgsOK` checks (6.5.2.2p6, p9, 6.7.6.2p6;
`vla_param_args_ok`). -/
theorem frontend_vm_param : True := by
  run_tac expectOk do
    let (f, b) ← fnOf {} "sum" paramSrc
    let some pt := f.type.params[1]? | .error "no second parameter type"
    let some pv := b.params[1]? | .error "no second parameter"
    let row := QualType.mk (.int .int) {} none
    check (pt == .mk (.pointer (.mk (.array row .unspecified) {} none)) {} none) "prototype type"
    let .pointer (.mk (.array _ (.variable bnd)) _ _) := pv.var.type.ty | .error "body type"
    check (qtCompat pt pv.var.type) "not compatible"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound bnd' e) := ss[0]? | .error "first: not a vlaBound"
    check (bnd == bnd') "another bound"
    check ((reprStr e).contains "VarRef.local \"n\"") "the bound is not read from n"
    check (((reprStr b.body).splitOn "vmPtrAdd").length == 2) "not one vmPtrAdd"
    check ((reprStr b.body).contains s!"VarRef.local \"{bnd}\"") "the row size does not read the bound"
    let (_, gb) ← fnOf {} "g" paramSrc
    let gs : Array Stmt ← blockOf gb.body
    let some (Stmt.vlaExit _ (.ret (some r))) := gs.back? >>= fun _ => gs[gs.size - 2]?
      | .error "no vlaExit around the return in g"
    let .call _ args fty := r.node | .error "not a call"
    check (funCompat f.type fty) "the definition's type is not compatible with the call's"
    check (args.size == 2 && (fty.params.zip args.toList).all fun (q, x) => tyCompat x.ty.ty q.ty)
      "an argument's type is not compatible with its parameter's in the call's type"
    -- `CallStep.internal`'s `ArgsOK`: against the definition's parameters as it receives them
    check (b.params.size == 2 && (b.params.toList.zip args.toList).all fun (q, x) => tyCompat x.ty.ty q.incoming.ty)
      "an argument's type is not compatible with the definition's incoming parameter type"
    check (args.toList.any fun x => x.ty == pt) "the argument is not converted to the prototype's int (*)[*]"
  trivial

/-- The `va_arg` of an expression: its type, and whether a synthesised
statement expression setting a bound comes first (`(({ bound; }), va_arg)`). -/
partial def findVaArg (e : Ast.Expr) : Option (QualType × Option String) :=
  match e.node with
  | .vaArg _ => some (e.ty, none)
  | .comma (.mk (.stmtExpr #[] #[.vlaBound bnd _] none) _ _ _) x =>
    (findVaArg x).map fun (t, _) => (t, some bnd)
  | .conv _ x _ _ => findVaArg x
  | _ => none

/-- The two ways to name a pointer-to-VLA type in `va_arg` evaluate its
bound at different points (docs/C-SEMANTICS.md, *Variadic functions*).
`typedef int (*P)[n]; ... va_arg(ap, P)` sets the typedef's bound at the
typedef (C17 6.7.8p3), so `n = 7;` after it does not change `P`, and the
`va_arg` evaluates no bound: its type reads the typedef's saved bound.
`__builtin_va_arg(ap, int (*)[n])` sets a fresh bound in a synthesised
statement expression, the left operand of a comma whose right operand is
the `va_arg`, whose type reads that bound. -/
theorem frontend_va_arg_bounds : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" ("int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); " ++
      "typedef int (*P)[n]; n = 7; P q = __builtin_va_arg(ap, P); __builtin_va_end(ap); return q == 0; }")
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound bnd e) := ss[2]? | .error "typedef: the third statement is not a vlaBound"
    check ((reprStr e).contains "VarRef.local \"n\"") "typedef: the bound is not read from n"
    let some (Stmt.expr a) := ss[3]? | .error "typedef: n = 7 is not after the bound"
    let .assign .. := a.node | .error "typedef: the fourth statement is not n = 7"
    let some (Stmt.init "q" #[.store #[] x]) := ss[5]? | .error "typedef: no initialiser of q"
    let some (t, none) := findVaArg x | .error "typedef: not a va_arg with no bound of its own"
    let .pointer (.mk (.array _ (.variable bnd')) _ _) := t.ty | .error "typedef: the va_arg's type"
    check (bnd == bnd') "typedef: the va_arg's type does not read the typedef's bound"
    let (_, c) ← fnOf {} "f" ("int f(int n, ...) { __builtin_va_list ap; __builtin_va_start(ap, n); " ++
      "int (*q)[n] = __builtin_va_arg(ap, int (*)[n]); __builtin_va_end(ap); return q == 0; }")
    let cs : Array Stmt ← blockOf c.body
    let some (Stmt.vlaBound qb _) := cs[2]? | .error "inline: q's bound"
    let some (Stmt.init "q" #[.store #[] y]) := cs[4]? | .error "inline: no initialiser of q"
    let some (t, some vb) := findVaArg y | .error "inline: no bound set before the va_arg"
    let .pointer (.mk (.array _ (.variable vb')) _ _) := t.ty | .error "inline: the va_arg's type"
    check (vb == vb' && vb != qb) "inline: the va_arg's type does not read its own bound"
  trivial

/-- A statement expression of `void` value that allocates a variable
length array: the frontend lists a result temporary of type `void` among
its locals and initialises it with the `(void)` value, which
`Step.stmtExprS`'s `AllocLocals` cannot size (`objSize` of `void` is
none), so the semantics is stuck there (docs/C-SEMANTICS.md, *Not
covered, stuck*; lean-c-frontend#173). Without a VLA the same value is
the statement expression's own, with no temporary. -/
theorem frontend_stmt_expr_void_vla : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { int r = 0; ({ int a[n]; a[0] = 42; (void)(r = a[0]); }); return r; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.expr e) := ss[1]? | .error "no statement expression"
    let .stmtExpr ls _ _ := e.node | .error "not a statement expression"
    let some tmp := ls.toList.find? (fun x => b.locals.any fun lv => lv.name == x && lv.type.ty == .void)
      | .error "no void temporary"
    check (objSize Target.x86_64_linux #[] .void == none) "void has a size"
    let .stmtExpr _ body _ := e.node | .error "not a statement expression"
    check (body.any fun st => match st with | .init x _ => x == tmp | _ => false)
      "the void temporary is not initialised"
    let (_, c) ← fnOf {} "f" "int f(int n) { int r = 0; ({ int x = 1; (void)(r = x); }); return r; }"
    check (!c.locals.any (·.type.ty == .void)) "a void local without a VLA"
  trivial

/-- The `vmPtrAdd` under derefs, decays, conversions and ordinary
pointer arithmetic. -/
partial def findVmAdd (e : Ast.Expr) : Option (Ast.Expr × Ast.Expr × Ast.Expr) :=
  match e.node with
  | .vmPtrAdd a i sz _ => some (a, i, sz)
  | .deref x _ | .conv _ x _ _ => findVmAdd x
  | .ptrAdd a b _ _ => (findVmAdd a).orElse fun _ => findVmAdd b
  | _ => none

/-- The bound a synthesised statement expression under conversions sets
(`(({ bound = e; }), x)`). -/
partial def savedIn (e : Ast.Expr) : Option String :=
  match e.node with
  | .comma (.mk (.stmtExpr #[] #[.vlaBound bnd _] none) _ _ _) _ => some bnd
  | .conv _ x _ _ => savedIn x
  | _ => none

/-- `((int (*)[n])a)[1][0]`: the cast's type name saves a fresh bound in
a synthesised statement expression inside the pointer operand of the
`vmPtrAdd`, and the element size reads that bound, so it must be
evaluated after the operand (`Red.vmStride`;
`SemTestsVla.vm_ptr_add_stride_after_operand`). -/
theorem frontend_vm_stride_reads_operand_bound : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { int a[2][n]; a[1][0] = 42; return ((int (*)[n])a)[1][0]; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaExit _ (.ret (some r))) := ss.toList.find? (fun st => match st with
        | .vlaExit _ (.ret _) => true | _ => false) | .error "no return"
    let some (ptr, _, sz) := findVmAdd r | .error "no vmPtrAdd"
    let bnds := b.locals.filter (·.name.startsWith "__vla_bound")
    let some cb := bnds.back? | .error "no bound"
    check (bnds.size == 2) "not two bounds"
    check (savedIn ptr == some cb.name) "the pointer operand does not save the cast's bound"
    check ((reprStr sz).contains s!"VarRef.local \"{cb.name}\"") "the element size does not read the cast's bound"
  trivial

/-- A block-scope `static _Thread_local int (*p)[n];` (valid C17: a
thread-local object may be of a variably modified type that is not a VLA
type, 6.7.6.2p2) gives a `vlaBound` for `n` and a `vmStatic` for `p`,
which step (`Step.vlaBoundS`, `Step.vmStaticS`); the intake refuses it. -/
theorem frontend_tls_vm_static : True := by
  run_tac expectOk do
    let src := "int f(int n) { static _Thread_local int (*p)[n]; return p == 0; }"
    let (_, b) ← fnOf {} "f" src
    let ss : Array Stmt ← blockOf b.body
    check (ss.any fun s => match s with | .vlaBound .. => true | _ => false) "no vlaBound"
    check (ss.any fun s => match s with | .vmStatic .. => true | _ => false) "no vmStatic"
    let .ok p := parseWith {} src | .error "rejected"
    check (!(VerifiedCC.Frontend.Slice.check p).isEmpty) "the intake accepts it"
  trivial

/-- Does the intake refuse `src` for a full expression with both an
update of a pointer to a VLA and a call (`Slice.Stmt.vmRmwCall`)? -/
def rmwCallRefused (src : String) : Except String Bool := do
  let .ok p := parseWith {} src | .error "rejected"
  pure ((VerifiedCC.Frontend.Slice.check p).any fun r =>
    (r.message.splitOn "lets the call run between its load and store of p").length > 1)

/-- `p++` on a pointer to a VLA in a full expression with a call, `(p++,
0) + (put(&p), 0)`: the frontend's `p = p + 1` lets `put` run between the
load and the store, an outcome C17 excludes (`p == a + 1` when `put`
stores `a + 2`; 6.5.2.4p2, 6.5.2.2p10), so the intake refuses it for
itself (docs/C-SEMANTICS.md, *Intake refusals for VLAs*), and so is the
same with `__builtin_memcpy(&p, &q, sizeof p)`, a builtin sequenced as a
call. The common
row loop, `for (int (*row)[n] = a; row < a + 3; row++)`, whose `row++`
is a full expression of its own, is not refused by this rule, nor is
`p++;` as a statement after a call in another one. -/
theorem frontend_vm_rmw_call_refused : True := by
  run_tac expectOk do
    check (← rmwCallRefused
      "void put(void *q); int f(int n) { int a[3][n]; int (*p)[n] = a; (void)((p++, 0) + (put(&p), 0)); return 0; }")
      "the update with a call is not refused"
    check (← rmwCallRefused
      "int f(int n) { int a[4][n]; int (*p)[n] = a; int (*q)[n] = a + 2; (void)((p++, 0) + (__builtin_memcpy(&p, &q, sizeof p), 0)); return 0; }")
      "the update with a builtin (sequenced as a call) is not refused"
    check (!(← rmwCallRefused
      "int f(int n) { int a[3][n]; int s = 0; for (int (*row)[n] = a; row < a + 3; row++) s += (*row)[0]; return s; }"))
      "the row loop is refused by the rule"
    check (!(← rmwCallRefused
      "int g(void); int f(int n) { int a[3][n]; int (*p)[n] = a; int k = g(); p++; return k; }"))
      "a separate statement's call is counted"
  trivial

/-- The atomic `atomicRMW` node of `e`, at any depth of conversions. -/
def findAtomicRMW (e : Ast.Expr) : Option (AtomicRMWOp × Ast.Expr) :=
  match (stripConv e).node with
  | .atomicRMW op _ v _ _ => some (op, v)
  | _ => none

/-- `p += -1` on `int (*_Atomic p)[n]`: the frontend gives an atomic byte
addition whose operand is `(long)(void *)` of the `unsigned long` product
of the index and the stride, so a negative index reaches an out-of-range
pointer-to-`long` conversion, undefined (C17 6.3.2.3p6), where C17
defines the update (6.5.16.2p3, 6.5.6p8): spurious undefined behaviour,
refused at the intake for itself (`vmAtomicPtrAdd`, docs/C-SEMANTICS.md,
*Intake refusals for VLAs*; lean-c-frontend#186, the mechanism of #146). -/
theorem frontend_atomic_vm_ptr_add : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f"
      "int f(int n) { int a[2][n]; int (*_Atomic p)[n] = a + 1; p += -1; return p == a; }"
    let ss : Array Stmt ← blockOf b.body
    let some (op, v) := ss.findSome? (fun s => match s with
        | .expr e => findAtomicRMW e | _ => none) | .error "p += -1 is no atomicRMW"
    check (match op with | .ptrAdd 1 false _ => true | _ => false) "not a byte addition"
    let .conv .pointerToInt x _ _ := v.node | .error "operand is not a pointer-to-integer conversion"
    let .conv .intToPointer y _ _ := x.node | .error "no integer-to-pointer conversion inside"
    let .arith .mul (.unsigned 64) _ _ _ := y.node | .error "no unsigned 64-bit product inside"
  trivial

/-- A `goto` out of a statement expression in an `asm` operand, from a
VLA's scope, gets no `vlaExit` from the frontend (lean-c-frontend#197):
the jump skips the `vlaFree`, so the array outlives its scope, a Known
imprecision (C17 6.2.4p7). Every other `goto` out of a VLA's scope is
wrapped (`frontend_vla_break`, `frontend_vla_goto_back`). -/
theorem frontend_asm_goto_no_vla_exit : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f"
      "void f(int n) { { int a[n]; asm volatile(\"\" : : \"r\" (({ goto out; 0; }))); } out: ; }"
    let body := reprStr b.body
    check (body.contains "Stmt.asm" && body.contains "Stmt.goto") "no asm with a goto"
    check (!body.contains "vlaExit") "the goto is wrapped in a vlaExit (lean-c-frontend#197 fixed?)"
  trivial

end VerifiedCC.C.SemTestsVlaFrontend
