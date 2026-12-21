/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import LeanCFrontend.Frontend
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
  `sizeof(int[n])` sets its bound in a `vlaBoundExpr`
  (`frontend_vla_typename`), and for the four operands of
  `frontend_sizeof_vla_evaluates` the size is evaluated for the two of
  VLA type (C17 6.5.3.4p2) and not for the two that are not (a bound
  that cannot affect the result, as in `sizeof(int (*[n++])[m++])`'s
  `m++`, is evaluated by the model's choice, which 6.7.6.2p5 leaves
  open: docs/C-SEMANTICS.md, c17-119); `sizeof *p` for a named pointer
  `p` to a VLA type evaluates its operand, reading `p` and decaying `*p`,
  as does `sizeof p[0][0]` for `int (*p)[2][n]`
  (`frontend_sizeof_deref_evaluates`; lean-c-frontend #219), while the
  operands `trivialSizeofOperand` accepts, the null designators such as
  `*(0 ? p : 0)` and `((Row *)0)[0]` and the designators of a named
  array, stay a bare `vlaSizeof` (`frontend_sizeof_null_cond_elided`); a
  compound literal of VLA type is
  rejected, one of pointer-to-VLA type is not
  (`frontend_vla_compound_literal`);
* a `goto` or `switch` into the scope of a variable length array is
  rejected (C17 6.8.6.1p1, 6.8.4.2p2; `frontend_jump_into_vla`): the
  semantics' `gotoS` and `switchV` do not check the constraint and rely
  on this (a jump over a typedef that sets no bound is not rejected,
  lean-c-frontend#150);
* `__builtin_alloca` is the frontend's `Builtin.alloca` node (since
  lean-c-frontend#365), with its operand converted to `unsigned long` and
  a `void *` result, as are its `_with_align` and `_with_align_and_max`
  forms; the profile class `alloca` rejects them, and the intake refuses
  them (`slice.builtin`; `frontend_alloca`); the plain form is the node
  the semantics allocates by (`IsAlloca`, `frontend_alloca_return8`);
* a variably modified parameter is `[*]` in the function's type and has a
  variable bound in its body, whose first statement sets the bound; the
  two types are compatible (`qtCompat`, C17 6.7.6.2p6), and indexing it is
  a `vmPtrAdd` (`frontend_vm_param`); `p += 1` is a `vmPtrCompoundAssign`
  (`frontend_std_example`), and `p++`, `++p`, `p--`, `p += n` and
  `p -= n` are each one read-modify-write node (`frontend_vm_ptr_rmw`);
* `va_arg(ap, P)` for `typedef int (*P)[n]` reads the bound the typedef
  set and evaluates none, while `__builtin_va_arg(ap, int (*)[n])` sets a
  fresh bound in a `vlaBoundExpr` first (`frontend_va_arg_bounds`);
* a statement expression of `void` value that allocates a VLA has no
  result temporary, and frees the array before it ends
  (`frontend_stmt_expr_void_vla`; lean-c-frontend#173 fixed);
* a block-scope `static _Thread_local` pointer to a VLA type gives a
  `vlaBound` and a `vmStatic`, and the intake refuses it
  (`frontend_tls_vm_static`);
* `p += -1` on an `_Atomic` pointer to a VLA type is an atomic byte
  addition of `(long)` of the `unsigned long` product of the index and
  the stride, with no pointer conversion (`frontend_atomic_vm_ptr_add`;
  lean-c-frontend#186 fixed);
* a `goto` out of a statement expression in an `asm` operand is wrapped
  in a `vlaExit` (`frontend_asm_goto_vla_exit`; lean-c-frontend#197
  fixed).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsVlaFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source with the options `opts`: its program,
or the identifiers of its error diagnostics. -/
def parseWith (opts : LeanCFrontend.Options) (src : String) : Except (List String) Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The function `f` of a C source. -/
def fnOf (opts : LeanCFrontend.Options) (name src : String) : Except String (FunctionDecl × FunctionBody) :=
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

def expectRejected (opts : LeanCFrontend.Options) (src id : String) : TacticM Unit :=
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
    let .conv .cast (.mk (.vlaSizeof t _) _ _ _) _ _ _ := e.node | .error "not a sizeof of a VLA"
    check (t == lvA.type) "sizeof's type"
  trivial

/-- The canonical size expression `len * elemSize` (lean-c-frontend
`docs/AST.md`, *Variably modified types*): a `size_t` product of the
lvalue conversion of the bound `bnd` and the constant `sz`. -/
def isSizeOf (bnd : String) (sz : Int) (e : Ast.Expr) : Bool :=
  match e.node with
  | .arith .mul _ l r _ =>
    (match l.node with
     | .conv .lvalue (.mk (.var (.local x)) _ _ _) _ _ _ => x == bnd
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
    let .conv .cast (.mk (.vlaSizeof _ so) _ _ _) _ _ _ := e.node | .error "not a sizeof of a VLA"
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
    let .conv .lvalue (.mk (.var (.local x)) _ _ _) _ _ _ := l.node | .error "the length is not a bound's value"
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

/-- `sizeof(int[n])`: a `vlaBoundExpr` whose size reads `n` and whose
`rest` is the `vlaSizeof` reading the bound it sets
(`SemTestsVla.vla_bound_expr_stores`, `vla_bound_expr_value`). -/
theorem frontend_vla_typename : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "unsigned long f(int n) { return sizeof(int[n]); }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.ret (some e)) := ss[0]? | .error "not a return"
    let .vlaBoundExpr bn size (.mk (.vlaSizeof _ sz) _ _ _) := e.node
      | .error "not a vlaBoundExpr of a vlaSizeof"
    check ((reprStr size).contains "VarRef.local \"n\"") "the size does not read n"
    check ((reprStr sz).contains s!"VarRef.local \"{bn}\"") "the vlaSizeof does not read the bound"
  trivial

/-- C17 6.5.3.4p2: the operand of `sizeof` is evaluated if its type is a
variable length array type, and not otherwise (a size expression that
cannot affect the result may or may not be evaluated, 6.7.6.2p5: the
model evaluates it, docs/C-SEMANTICS.md c17-119; not tested here). `sizeof(int[n++])` and
`sizeof(int[3][n++])` are `vlaBoundExpr`s whose size has the increment,
the operand the node evaluates first (`SemTestsVla.vla_bound_expr_kids`);
`sizeof(int[3])` and `sizeof(n++)`, of types that are not, are
constants, 12 and 4 on x86-64: nothing of them is evaluated. The
VLA results read the bound the node saves, the value of `n++`, `n`
before the increment: `bound * 4` and `3 * (bound * 4)`. -/
theorem frontend_sizeof_vla_evaluates : True := by
  run_tac expectOk do
    for (src, rows) in [("unsigned long f(int n) { return sizeof(int[n++]); }", (none : Option Int)),
        ("unsigned long f(int n) { return sizeof(int[3][n++]); }", some 3)] do
      let (_, b) ← fnOf {} "f" src
      let ss : Array Stmt ← blockOf b.body
      let some (Stmt.ret (some e)) := ss[0]? | .error "not a return"
      let .vlaBoundExpr bn size rest := e.node | .error s!"{src}: not a vlaBoundExpr"
      check (match size.node with
        | .incDec false true ⟨.var (.local "n"), _, _, _⟩ _ _ _ => true
        | _ => false) s!"{src}: the size is not n++"
      let .vlaSizeof _ sz := rest.node | .error s!"{src}: the rest is not a vlaSizeof"
      check (match rows, sz.node with
        | none, _ => isSizeOf bn 4 sz
        | some k, .arith .mul (.unsigned 64) ⟨.intConst k', _, _, _⟩ r _ => k' == k && isSizeOf bn 4 r
        | _, _ => false) s!"{src}: the result is not the saved bound times the row size"
    for (src, v) in [("unsigned long f(int n) { return sizeof(int[3]); }", 12),
        ("unsigned long f(int n) { return sizeof(n++); }", 4)] do
      let (_, b) ← fnOf {} "f" src
      let ss : Array Stmt ← blockOf b.body
      let some (Stmt.ret (some e)) := ss[0]? | .error "not a return"
      check (!(reprStr e).contains "ExprNode.incDec" && !(reprStr e).contains "vlaBoundExpr")
        s!"{src}: something is evaluated"
      check (match e.node with | .sizeofType _ v' _ => v' == v | _ => false) s!"{src}: not the constant {v}"
  trivial

/-- The one expression statement (`ret = false`) or `return` (`ret =
true`) of `b`'s top-level statements whose expression `pick` accepts. -/
def stmtExprOf (b : FunctionBody) (ret : Bool) (pick : Ast.Expr → Bool) : Except String Ast.Expr := do
  let ss : Array Stmt ← blockOf b.body
  let es := ss.toList.filterMap fun
    | .expr e => if !ret && pick e then some e else none
    | .ret (some e) => if ret && pick e then some e else none
    | _ => none
  let [e] := es | .error s!"{es.length} statements of the expected kind, want one"
  pure e

/-- The size of a `vlaSizeof` of type `t`: the saved bound of `t`'s
outer length times `scale`, of type `size_t` (`isSizeOf`). -/
def sizeOfRow (t : QualType) (scale : Int) (sz : Ast.Expr) : Bool :=
  match t.ty with
  | .array _ (.variable bn) => isSizeOf bn scale sz
  | _ => false

/-- The operand of `sizeof *p` is evaluated (C17 6.5.3.4p2; lean-c-frontend
#219's fix, decision 55, in the effective pin since #749, cd0ea7c50):
for a named pointer `p` to a VLA type the pinned frontend gives
`(void)(*p decayed), vlaSizeof`, of type `size_t`, so `p` is read and
`*p`'s designator decays (`SemTestsVla.vla_sizeof_deref_from_load` to
`vla_sizeof_deref_short_ub`), and the size is the saved bound of `*p`'s
type times its element's size: discarded (`sizeof *p;`, an expression
statement) with a parameter `p`, volatile or not, and for `p` one past an inner array
(`a[0] + 2` for `int a[2][2][n]`), scale 4; returned (`return sizeof
*p;`) in the short-backing case of docs/design/VLA.md section 3.4 (`char
a[2]; char (*p)[n] = (void *)&a;`), scale 1. A subscript reads `p` too:
`sizeof p[0][0]` for `int (*p)[2][n]`, whose operand is of type
`int[n]`, is evaluated, its designator decayed, with the read of `p`
inside (C17 6.5.2.1p2). -/
theorem frontend_sizeof_deref_evaluates : True := by
  run_tac expectOk do
    for (src, ret, scale) in [("int f(int n, int (*p)[n]) { sizeof *p; return 0; }", false, (4 : Int)),
        ("int f(int n, int (*volatile p)[n]) { sizeof *p; return 0; }", false, 4),
        ("int f(int n) { int a[2][2][n]; int (*p)[n] = a[0] + 2; sizeof *p; return 0; }", false, 4),
        ("unsigned long f(int n) { char a[2]; char (*p)[n] = (void *)&a; return sizeof *p; }", true, 1)] do
      let (_, b) ← fnOf {} "f" src
      let e ← (stmtExprOf b ret fun e => e.node matches .comma ..).mapError (s!"{src}: " ++ ·)
      let .comma (.mk (.conv .toVoid (.mk (.conv .arrayDecay (.mk (.deref (.mk (.conv .lvalue
          (.mk (.var (.local "p")) _ _ _) _ _ _) _ _ _) _) rt _ _) _ _ _) _ _ _) _ _ _) _ _ _) (.mk (.vlaSizeof t sz) st _ _) :=
          e.node | .error s!"{src}: not (void)(*p decayed), vlaSizeof"
      check (t == rt) s!"{src}: the vlaSizeof's type is not *p's"
      check (rt.ty matches .array _ (.variable _)) s!"{src}: *p is not of a VLA type"
      check (sizeOfRow t scale sz) s!"{src}: the size is not the saved bound times {scale}"
      check (st == ulongQ && e.ty == ulongQ) s!"{src}: not of type size_t"
    let src := "int f(int n, int (*p)[2][n]) { sizeof p[0][0]; return 0; }"
    let (_, b) ← fnOf {} "f" src
    let e ← (stmtExprOf b false fun e => e.node matches .comma ..).mapError (s!"{src}: " ++ ·)
    let .comma (.mk (.conv .toVoid (.mk (.conv .arrayDecay x _ _ _) _ _ _) _ _ _) _ _ _) (.mk (.vlaSizeof t sz) _ _ _) :=
        e.node | .error s!"{src}: not (void)(x decayed), vlaSizeof"
    check (x.ty == t && (t.ty matches .array _ (.variable _))) s!"{src}: the operand is not of the VLA type"
    check ((reprStr x).contains "VarRef.local \"p\"") s!"{src}: p is not read"
    check (sizeOfRow t 4 sz) s!"{src}: the size is not the saved bound times 4"
  trivial

/-- The `sizeof` operands of VLA type the pinned frontend does not
evaluate (`trivialSizeofOperand`, lean-c-frontend
`LeanCFrontend/Elab/Body.lean`): a named object, or `*` of a pointer
that is the decay of such an operand, a literal-zero offset (`e[0]`) of
such a pointer, the conversion of a literal `0` to a null pointer
(`nullToPointer`), or a conditional with an integer-constant condition
whose selected arm is such a pointer (C17 6.5.15p4). Each is an
expression statement that is a bare `vlaSizeof`, of type `size_t` with
the saved bound times 4, with no decay and no read of `p`:

* null designators, more defined than C17 (6.5.3.4p2 evaluates them,
  6.5.3.2p4, 6.5.6p8): `*(0 ? p : 0)`, `(0 ? p : 0)[0]`, `*(1 ? 0 : p)`
  for `int (*p)[n]`, and `*(Row *)0`, `((Row *)0)[0]` for `typedef int
  Row[n]` (`SemTestsVla.vla_sizeof_null_cond_elided`);
* designators of a named array: `sizeof a` for `int a[n]`, and `*b`,
  `b[0]`, `*(1 ? b : 0)` for `int b[2][n]`, also with `b` `register`
  (whose decay C17 6.3.2.1p3 makes undefined; docs/C-SEMANTICS.md, the
  `register` VLA).

Outside the rule, evaluated: `*(int (*)[n])0`, whose type name has a
bound of its own (a `vlaBoundExpr`), and `*(0 ? p : (void *)0)`, whose
selected arm is a converted `void *` null pointer, not the literal. -/
theorem frontend_sizeof_null_cond_elided : True := by
  run_tac expectOk do
    for src in ["int f(int n, int (*p)[n]) { sizeof *(0 ? p : 0); return 0; }",
        "int f(int n, int (*p)[n]) { sizeof ((0 ? p : 0)[0]); return 0; }",
        "int f(int n, int (*p)[n]) { sizeof *(1 ? 0 : p); return 0; }",
        "int f(int n) { typedef int Row[n]; sizeof *(Row *)0; return 0; }",
        "int f(int n) { typedef int Row[n]; sizeof ((Row *)0)[0]; return 0; }",
        "int f(int n) { int a[n]; sizeof a; return 0; }",
        "int f(int n) { int b[2][n]; sizeof *b; return 0; }",
        "int f(int n) { int b[2][n]; sizeof b[0]; return 0; }",
        "int f(int n) { int b[2][n]; sizeof *(1 ? b : 0); return 0; }",
        "int f(int n) { register int b[2][n]; sizeof b[0]; return 0; }"] do
      let (_, b) ← fnOf {} "f" src
      let e ← (stmtExprOf b false fun e => e.node matches .vlaSizeof ..).mapError (s!"{src}: " ++ ·)
      let .vlaSizeof t sz := e.node | .error s!"{src}: not a bare vlaSizeof"
      check (e.ty == ulongQ && sizeOfRow t 4 sz) s!"{src}: the size is not the saved bound times 4, of type size_t"
      check (!(reprStr e).contains "VarRef.local \"p\"") s!"{src}: p is read"
      check (!(reprStr e).contains "ConvKind.arrayDecay") s!"{src}: a decay is evaluated"
    for src in ["int f(int n) { sizeof *(int (*)[n])0; return 0; }",
        "int f(int n, int (*p)[n]) { sizeof *(0 ? p : (void *)0); return 0; }"] do
      let (_, b) ← fnOf {} "f" src
      let e ← (stmtExprOf b false fun e => e.node matches .comma ..).mapError (s!"{src}: " ++ ·)
      let .comma (.mk (.conv .toVoid (.mk (.conv .arrayDecay _ _ _ _) _ _ _) _ _ _) _ _ _) (.mk (.vlaSizeof _ _) _ _ _) :=
          e.node | .error s!"{src}: not evaluated"
  trivial

/-- A compound literal of a pointer-to-VLA type, `(int (*)[n]){ 0 }`, is
`*` of a `vlaBoundExpr` whose `rest` is the literal's address, an rvalue
(lean-c-frontend `VlaBoundExprOK`): the node yields a value
(`Red.vlaBoundR`), never an object. -/
theorem frontend_vla_lit_shape : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "void *f(int n) { return (int (*)[n]){ 0 }; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.ret (some e)) := ss[0]? | .error "not a return"
    let .conv _ (.mk (.conv .lvalue (.mk (.deref (.mk (.vlaBoundExpr _ _ rest) _ _ _) _) _ _ _) _ _ _) _ _ _) _ _ _ := e.node
      | .error "not * of a vlaBoundExpr"
    check (rest.cat == .rvalue) "rest is not an rvalue"
    let .addrOf (.mk (.compoundLit _ _) _ _ _) := rest.node | .error "rest is not the literal's address"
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
  | .conv .arrayDecay x _ _ _ => some x
  | .conv _ x _ _ _ => decayOperand x
  | _ => none

/-- A flexible array member (`int data[]`) is a member of type
`.array _ .incomplete`, and its decay asks no size (`decayExtent`: no
array type of no run-time length does, the model's rule, c17-160), so
`s->data` is defined even with no room for an element, as C17
6.7.2.1p18 asks, and so is `*(&s->data)`, a `deref` of the member's
address;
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
  | .conv _ x _ _ _ => findPtrDiff x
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

/-- The expression without its outer conversions. -/
def stripConv : Ast.Expr → Ast.Expr
  | .mk (.conv _ x _ _ _) .. => stripConv x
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
        | .conv .arrayDecay row _ _ _ => match row.node with
          | .deref q _ => match (stripConv q).node with
            | .var (.local "p") => true
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- C17 6.5.6p10's example from source: `p += 1` is a
`vmPtrCompoundAssign` of the local `p` and 1, scaled by the bound of `n`
that `p`'s declarator saved, times 4 (one read-modify-write,
`SemTestsVolRMW.vm_ptr_add`), `(*p)[2] = 99` stores 99 to element 2
(element size 4) of the row `*p` (`storesRowElem`), and `p - a` is a
`vmPtrDiff` of the same element size. -/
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
          | .vmPtrCompoundAssign l i sz sub => some (l, i, sz, sub)
          | _ => none
        | _ => none) | .error "p += 1 is no vmPtrCompoundAssign"
    check (!sub && isLocal "p" pa && (match (stripConv i).node with | .intConst 1 => true | _ => false))
      "the vmPtrCompoundAssign does not add 1 to p"
    check (isSizeOf bn 4 sz) s!"the vmPtrCompoundAssign's element size is not n * 4: {repr sz.node}"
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
    check (ptrAlign Target.x86_64_linux default row == 32) "ptrAlign"
  trivial

/-- The builtin node of `p`'s initialiser in the function `f` of `src`. -/
def allocaInit (opts : LeanCFrontend.Options) (src : String) : Except String Ast.Expr := do
  let (_, b) ← fnOf opts "f" src
  let ss : Array Stmt ← blockOf b.body
  let some (Stmt.init "p" steps) := ss[0]? | .error "not the init of p"
  let some (InitStep.store _ e) := steps[0]? | .error "not a store"
  pure e

/-- `__builtin_alloca` (lean-c-frontend#365) and its `_with_align` and
`_with_align_and_max` forms: the frontend's own node `Builtin.alloca
align max`, of type `void *`, with the one size operand converted to
`unsigned long`; each rejected under the profile class `alloca`, which
the driver selects (`profile.alloca`), and refused by the intake
(`slice.builtin`). The plain form is the node the semantics gives
alloca's meaning (`IsAlloca`, `isAllocaCall_iff`); the aligned forms are
not. -/
theorem frontend_alloca : True := by
  run_tac do
    let forms : List (String × Option Nat × Option Nat) :=
      [("__builtin_alloca(n)", none, none), ("__builtin_alloca_with_align(n, 128)", some 128, none),
       ("__builtin_alloca_with_align_and_max(n, 128, 64)", some 128, some 64)]
    for (call, al, mx) in forms do
      let src := s!"int f(int n) \{ void *p = {call}; return p != 0; }"
      expectRejected { profile := .ofList [.alloca] } src "profile.alloca"
      expectOk do
        let e ← allocaInit {} src
        let .builtin b@(.alloca al' mx') args _ _ := e.node | .error s!"{call}: not the alloca builtin"
        check (al' == al && mx' == mx) s!"{call}: align {al'}, max {mx'}"
        check (isAllocaCall b == (al.isNone && mx.isNone)) s!"{call}: isAllocaCall"
        check (e.ty == .mk (.pointer (.mk .void {} none)) {} none) s!"{call}: result type"
        check (args.map (·.ty) == #[ulongQ]) s!"{call}: operand type"
      expectOk do
        let .ok p := parseWith {} src | .error s!"{call}: rejected"
        let ids := (VerifiedCC.Frontend.Slice.check p).map (·.id)
        check (ids.contains "slice.builtin") s!"{call}: intake: {ids}"
    -- GCC's `alloca` spelling, with no macro: a call of an external
    -- `void *alloca(unsigned long)` in a GNU dialect is the builtin.
    let bare := "void *alloca(unsigned long);\nint f(int n) { void *p = (alloca)(n); return p != 0; }"
    expectRejected { profile := .ofList [.alloca] } bare "profile.alloca"
    expectOk do
      let e ← allocaInit {} bare
      let .builtin b _ _ _ := e.node | .error "(alloca)(n): not the alloca builtin"
      check (isAllocaCall b) "(alloca)(n): not the plain alloca node"
  trivial

/-- `int f(void) { return __builtin_alloca(8) != 0; }`: the frontend's
operand of `!=` is the plain node (`IsAlloca`) with the `int` constant 8
converted to `unsigned long` as its one operand and type `void *`, the
expression `SemTestsVla.alloca_return8_steps` unfolds and allocates by
(`Red.allocaUnfold`, `Step.alloca`). -/
theorem frontend_alloca_return8 : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(void) { return __builtin_alloca(8) != 0; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.ret (some r)) := ss[0]? | .error "not a return"
    let .cmp _ _ a _ _ := r.node | .error s!"not a comparison: {repr r.node}"
    let .builtin bl args nm fe := a.node | .error s!"not a builtin: {repr a.node}"
    check (isAllocaCall bl && nm == "__builtin_alloca" && !fe) s!"not the plain alloca node: {repr a.node}"
    check (a.ty == .mk (.pointer (.mk .void {} none)) {} none && a.cat == .rvalue) "result type"
    let #[n] := args | .error "not one operand"
    -- `8`, an `int` constant, converted to `size_t` as by assignment.
    let .conv .assign i false false _ := n.node | .error s!"operand: {repr n}"
    check (n.ty == ulongQ && n.cat == .rvalue && i.node == .intConst 8 && i.ty == .mk (.int .int) {} none &&
      i.cat == .rvalue) s!"operand: {repr n}"
  trivial

/-- **A `static` definition named `__builtin_alloca` hides the builtin**
(lean-c-frontend#482, in the pin since 650ee909): a call of
`__builtin_alloca` in its scope is an ordinary call of that function, not
the frontend's `alloca` node, as GCC calls it. So neither the driver's
profile class `alloca` (`profile.alloca`) nor the intake
(`slice.builtin`) refuses the unit; `tests/intake/accept/alloca-static-shadow.c`
runs it. A declaration of `__builtin_alloca` with external linkage is
not (GCC calls the builtin or the declared function, depending on the
declaration and the optimisation level): its use is refused,
`unsupported.builtin-redeclaration`, with or without the profile, and
not as `profile.alloca` (`tests/intake/reject/alloca-redeclaration.c`);
the declaration alone, never called, is accepted. -/
theorem frontend_alloca_static_shadow : True := by
  run_tac do
    let src := "static void *__builtin_alloca(unsigned long n) { (void)n; return 0; }\n" ++
      "int f(int n) { void *p = __builtin_alloca(n); return p != 0; }"
    for opts in [({} : LeanCFrontend.Options), { profile := .ofList [.alloca] }] do
      expectOk do
        let e ← allocaInit opts src
        let .call callee args _ _ := e.node | .error s!"not an ordinary call: {repr e.node}"
        let .mk (.conv .functionDecay (.mk (.var (.global nm _)) _ _ _) _ _ _) _ _ _ := callee
          | .error s!"callee: {repr callee}"
        check (nm == "__builtin_alloca" && args.size == 1) s!"callee {nm}, {args.size} operands"
        let .ok p := parseWith opts src | .error "rejected"
        check (p.functions.any fun g => g.name == "__builtin_alloca" && g.symbol == nm && g.body.isSome &&
            g.linkage == .internal)
          s!"no static definition of __builtin_alloca whose symbol is the callee's, {nm}"
        let ids := (VerifiedCC.Frontend.Slice.check p).map (·.id)
        check ids.isEmpty s!"intake: {ids}"
    let decl := "void *__builtin_alloca(unsigned long);\n" ++
      "int f(int n) { void *p = __builtin_alloca(n); return p != 0; }"
    for opts in [({} : LeanCFrontend.Options), { profile := .ofList [.alloca] }] do
      match parseWith opts decl with
      | .error ids =>
        unless ids.contains "unsupported.builtin-redeclaration" && !ids.contains "profile.alloca" do
          throwError m!"rejected with {ids}, want unsupported.builtin-redeclaration and no profile.alloca"
      | .ok _ => throwError m!"accepted, want unsupported.builtin-redeclaration"
    -- The declaration alone, never called, is accepted: the refusal is
    -- of the use.
    let declOnly := "void *__builtin_alloca(unsigned long);\nint f(int n) { return n; }"
    for opts in [({} : LeanCFrontend.Options), { profile := .ofList [.alloca] }] do
      match parseWith opts declOnly with
      | .ok _ => pure ()
      | .error ids => throwError m!"the declaration alone rejected with {ids}"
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
    let .call _ args fty _ := r.node | .error "not a call"
    check (funCompat f.type fty) "the definition's type is not compatible with the call's"
    check (args.size == 2 && (fty.params.zip args.toList).all fun (q, x) => tyCompat x.ty.ty q.ty)
      "an argument's type is not compatible with its parameter's in the call's type"
    -- `CallStep.internal`'s `ArgsOK`: against the definition's parameters as it receives them
    check (b.params.size == 2 && (b.params.toList.zip args.toList).all fun (q, x) => tyCompat x.ty.ty q.incoming.ty)
      "an argument's type is not compatible with the definition's incoming parameter type"
    check (args.toList.any fun x => x.ty == pt) "the argument is not converted to the prototype's int (*)[*]"
  trivial

/-- The outermost bound of an array parameter, `int a[n++]`, adjusted
away from the type (`int *a`, 6.7.6.3p7), is still evaluated on entry
(6.9.1p10): the body's first statement is its `vlaBound`, with the
increment, which `Step.vlaBoundS`/`vlaBoundV` run and `Step.vlaBoundUB`
makes undefined when the value is not positive (6.7.6.2p5). -/
theorem frontend_vm_param_outer : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n, int a[n++]) { return a[0]; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.vlaBound bnd e) := ss[0]? | .error "first: not a vlaBound"
    check ((reprStr e).contains "ExprNode.incDec") "the bound has no increment"
    let some pa := b.params[1]? | .error "no parameter a"
    check (match pa.var.type.ty, pa.incoming.ty with
      | .pointer (.mk (.int .int) _ _), .pointer (.mk (.int .int) _ _) => true
      | _, _ => false) "a is not adjusted to int *"
    check (match pa.outerBound with
      | some { len := .variable x, static := false } => x == bnd
      | _ => false) "a's outerBound is not the bound the first statement sets"
    check (b.params[0]?.any (·.outerBound.isNone)) "n has an outerBound"
  trivial

/-- The `va_arg` of an expression: its type, and the bound a
`vlaBoundExpr` around it sets, if any. -/
partial def findVaArg (e : Ast.Expr) : Option (QualType × Option String) :=
  match e.node with
  | .vaArg _ => some (e.ty, none)
  | .vlaBoundExpr bnd _ x => (findVaArg x).map fun (t, _) => (t, some bnd)
  | .conv _ x _ _ _ => findVaArg x
  | _ => none

/-- The two ways to name a pointer-to-VLA type in `va_arg` evaluate its
bound at different points (docs/C-SEMANTICS.md, *Variadic functions*).
`typedef int (*P)[n]; ... va_arg(ap, P)` sets the typedef's bound at the
typedef (C17 6.7.8p3), so `n = 7;` after it does not change `P`, and the
`va_arg` evaluates no bound: its type reads the typedef's saved bound.
`__builtin_va_arg(ap, int (*)[n])` sets a fresh bound in a
`vlaBoundExpr` whose `rest` is the `va_arg`, whose type reads that
bound. -/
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
length array: no result temporary (lean-c-frontend#173 fixed; before, a
`void` local that `Step.stmtExprS`'s `AllocLocals` could not size, on
which the semantics was stuck). The statement expression has no value
(`none`), its last statements are the `(void)` expression and the
`vlaFree` of the array, and it runs as a `void` statement expression does
(`Step.stmtExprVoid`). Without a VLA, `(void)(r = x)`, there is no `void`
local either. -/
theorem frontend_stmt_expr_void_vla : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f" "int f(int n) { int r = 0; ({ int a[n]; a[0] = 42; (void)(r = a[0]); }); return r; }"
    let ss : Array Stmt ← blockOf b.body
    let some (Stmt.expr e) := ss[1]? | .error "no statement expression"
    let .stmtExpr _ body none := e.node | .error "not a statement expression of no value"
    check (!b.locals.any (·.type.ty == .void)) "a void temporary"
    let some (Stmt.vlaFree names) := body.back? | .error "the last statement is not a vlaFree"
    check (names == #["a"]) "the vlaFree does not free a"
    check (match body[body.size - 2]? with
      | some (.expr ⟨.conv .toVoid ⟨.assign ⟨.var (.local "r"), _, _, _⟩ _, _, _, _⟩ _ _ _, _, _, _⟩) => true
      | _ => false) "the statement before the vlaFree is not (void)(r = ...)"
    let (_, c) ← fnOf {} "f" "int f(int n) { int r = 0; ({ int x = 1; (void)(r = x); }); return r; }"
    check (!c.locals.any (·.type.ty == .void)) "a void local without a VLA"
  trivial

/-- The `vmPtrAdd` under derefs, decays, conversions and ordinary
pointer arithmetic. -/
partial def findVmAdd (e : Ast.Expr) : Option (Ast.Expr × Ast.Expr × Ast.Expr) :=
  match e.node with
  | .vmPtrAdd a i sz _ => some (a, i, sz)
  | .deref x _ | .conv _ x _ _ _ => findVmAdd x
  | .ptrAdd a b _ _ => (findVmAdd a).orElse fun _ => findVmAdd b
  | _ => none

/-- The bound a `vlaBoundExpr` under conversions sets. -/
partial def savedIn (e : Ast.Expr) : Option String :=
  match e.node with
  | .vlaBoundExpr bnd _ _ => some bnd
  | .conv _ x _ _ _ => savedIn x
  | _ => none

/-- `((int (*)[n])a)[1][0]`: the cast's type name saves a fresh bound in
a `vlaBoundExpr` inside the pointer operand of the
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

/-- The read-modify-write node of a statement `e;`, under conversions. -/
def rmwOf (e : Ast.Expr) : Option ExprNode :=
  match (stripConv e).node with
  | n@(.vmPtrIncDec ..) | n@(.vmPtrCompoundAssign ..) => some n
  | _ => none

/-- `e` is the local `x` as an lvalue, with no conversion. -/
def rawLocal (x : String) (e : Ast.Expr) : Bool :=
  match e.node, e.cat with
  | .var (.local y), .lvalue => y == x
  | _, _ => false

/-- `sz` is the element size of the VLA rows `l`, a pointer to `T[b]`,
points to: the bound `b` it saved, times 4 (`int` rows). -/
def strideOfP (l sz : Ast.Expr) : Bool :=
  match l.ty.ty with
  | .pointer (.mk (.array (.mk (.int .int) _ _) (.variable b)) _ _) => isSizeOf b 4 sz
  | _ => false

/-- `p++`, `++p`, `p--`, `--p`, `p += 2` and `p -= 2` on a pointer to a VLA are
each one node, `vmPtrIncDec` or `vmPtrCompoundAssign` of the local `p` (an
lvalue, unconverted), the index 2 and the stride `p`'s saved bound times 4,
one read-modify-write (`rmwNode`, `SemTestsVolRMW.vm_ptr_inc`,
`vm_ptr_add`): no call starts between its read and its store
(`Step.call`, `RExpr.rmwOpen`), so in `(p++, 0) + (put(&p), 0)`, with
`put` storing `a + 2` to `p`, which pointed to `a[0]`, the outcomes are
C17's, `a + 2` and `a + 3` (6.5.2.4p2, 6.5.2.2p10); the frontend's
earlier form, `p = p + 1`, also gave `a + 1`, and the intake refused it
for that (lean-c-frontend#142, fixed). The ordering is
`SemTestsVla.vm_rmw_call_waits`'s. -/
theorem frontend_vm_ptr_rmw : True := by
  run_tac expectOk do
    let pre := "void put(void *q); int f(int n) { int a[3][n]; int (*p)[n] = a; "
    for (stmt, want) in [("p++;", (false, true)), ("++p;", (true, true)), ("p--;", (false, false)),
        ("--p;", (true, false))] do
      let (_, b) ← fnOf {} "f" (pre ++ stmt ++ " return 0; }")
      let ss : Array Stmt ← blockOf b.body
      let some n := ss.findSome? (fun s => match s with | .expr e => rmwOf e | _ => none)
        | .error s!"{stmt}: no read-modify-write node"
      let .vmPtrIncDec pr inc l sz := n | .error s!"{stmt}: not a vmPtrIncDec"
      check ((pr, inc) == want && rawLocal "p" l) s!"{stmt}: the wrong vmPtrIncDec"
      check (strideOfP l sz) s!"{stmt}: the stride is not p's saved bound times 4"
      check (rmwNode n) s!"{stmt}: not a read-modify-write"
    for (stmt, sub) in [("p += 2;", false), ("p -= 2;", true)] do
      let (_, b) ← fnOf {} "f" (pre ++ stmt ++ " return 0; }")
      let ss : Array Stmt ← blockOf b.body
      let some n := ss.findSome? (fun s => match s with | .expr e => rmwOf e | _ => none)
        | .error s!"{stmt}: no read-modify-write node"
      let .vmPtrCompoundAssign l i sz sb := n | .error s!"{stmt}: not a vmPtrCompoundAssign"
      check (sb == sub && rawLocal "p" l) s!"{stmt}: the wrong vmPtrCompoundAssign"
      check (match i.node with | .intConst 2 => true | _ => false) s!"{stmt}: the index is not 2"
      check (strideOfP l sz) s!"{stmt}: the stride is not p's saved bound times 4"
      check (rmwNode n) s!"{stmt}: not a read-modify-write"
    let (_, b) ← fnOf {} "f" (pre ++ "(void)((p++, 0) + (put(&p), 0)); return 0; }")
    check (((reprStr b.body).splitOn "ExprNode.vmPtrIncDec").length == 2) "the update with a call is not one vmPtrIncDec"
    check (!(reprStr b.body).contains "ExprNode.vmPtrAdd") "a vmPtrAdd in the update with a call"
  trivial

/-- The atomic `atomicRMW` node of `e`, at any depth of conversions. -/
def findAtomicRMW (e : Ast.Expr) : Option (AtomicRMWOp × Ast.Expr) :=
  match (stripConv e).node with
  | .atomicRMW op _ v _ _ => some (op, v)
  | _ => none

/-- `p += -1` on `int (*_Atomic p)[n]`: the frontend gives an atomic byte
addition whose operand is `(long)` of the `unsigned long` product of the
index and the stride, a conversion to a signed type that wraps (C17
6.3.1.3p3, GCC: modulo), to `-4 * n` here: no pointer-to-integer
conversion, whose range made the update undefined before
lean-c-frontend#186 was fixed (the intake refused it for that; it
refuses every atomic operation, `slice.atomic`). -/
theorem frontend_atomic_vm_ptr_add : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f"
      "int f(int n) { int a[2][n]; int (*_Atomic p)[n] = a + 1; p += -1; return p == a; }"
    let ss : Array Stmt ← blockOf b.body
    let some (op, v) := ss.findSome? (fun s => match s with
        | .expr e => findAtomicRMW e | _ => none) | .error "p += -1 is no atomicRMW"
    check (match op with | .ptrAdd 1 false _ => true | _ => false) "not a byte addition"
    let .conv .cast x _ _ _ := v.node | .error "operand is not a cast"
    check (v.ty.ty == .int .long) "the operand is not a long"
    let .arith .mul (.unsigned 64) idx sz _ := x.node | .error "no unsigned 64-bit product inside"
    check (match idx.node with
      | .conv .usualArith ⟨.unary .neg (.signed 32) ⟨.intConst 1, _, _, _⟩, _, _, _⟩ _ _ _ => idx.ty.ty == .int .ulong
      | _ => false) "the index is not -1 converted to unsigned long"
    -- `p`'s bound, the second, after `a`'s
    let some bn := (b.locals.filter (·.name.startsWith "__vla_bound"))[1]? | .error "no bound of p"
    check (isSizeOf bn.name 4 sz) "the stride is not p's saved bound times 4"
    check (!(reprStr v).contains "pointerToInt" && !(reprStr v).contains "intToPointer")
      "a pointer conversion in the operand"
  trivial

/-- A `goto` out of a statement expression in an `asm` operand, from a
VLA's scope, is wrapped in a `vlaExit` of the array, as every other
`goto` out of its scope is (`frontend_vla_break`,
`frontend_vla_goto_back`; lean-c-frontend#197 fixed: before, the jump
skipped the `vlaFree`). -/
theorem frontend_asm_goto_vla_exit : True := by
  run_tac expectOk do
    let (_, b) ← fnOf {} "f"
      "void f(int n) { { int a[n]; asm volatile(\"\" : : \"r\" (({ goto out; 0; }))); } out: ; }"
    let body := reprStr b.body
    check (body.contains "Stmt.asm") "no asm"
    check (body.contains "Stmt.vlaExit #[\"a\"] (LeanCFrontend.Ast.Stmt.goto \"out\")")
      "the goto is not wrapped in a vlaExit of a"
  trivial

end VerifiedCC.C.SemTestsVlaFrontend
