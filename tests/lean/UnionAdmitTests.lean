/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Elab.Decl
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.UnionAdmit
import Lean.Elab.Tactic.Basic

/-!
# The pair classifier on full expressions (ledger 188 H a)

The pairs `Slice.pairs` enumerates for a full expression, each classified
(`Slice.classify`) on the designations of its two accesses
(`Slice.occDesig`). Nothing here changes what the intake admits.
-/

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Frontend.Slice

namespace UnionAdmitTests

/-- Elaborate preprocessed text, or `none` if the frontend reports an error. -/
def elab? (src : String) : Option Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- The body and full expressions of the top-level statements of the
last function. -/
def lastBody (p : Ast.Program) : Option (Stmt × List Expr) := do
  let f ← p.functions.back?
  let b ← f.body
  match b.body with
  | .block _ ss => some (b.body, ss.toList.filterMap fun
      | .expr e => some e
      | .ret (some e) => some e
      | _ => none)
  | _ => none

/-- A designation's class against another: unresolved if either has none. -/
def classOf (cs : Array Composite) (addr : List String) (e : Expr) (pq : List Nat × List Nat) :
    PairClass :=
  match occDesig accessSize addr e pq.1, occDesig accessSize addr e pq.2 with
  | some d₁, some d₂ => classify cs d₁ d₂
  | _, _ => .unresolved

/-- The classes of the pairs of each full expression of the last function. -/
def classes? (src : String) : Option (List (List PairClass)) := do
  let p ← elab? src
  let (body, es) ← lastBody p
  let addr := Stmt.addrLocals body
  some (es.map fun e => (pairs e).map (classOf p.composites addr e))

/-- Whether each full expression of the last function is covered. -/
def covered? (src : String) : Option (List Bool) := do
  let p ← elab? src
  let (_, es) ← lastBody p
  some (es.map Expr.covered)

def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : Lean.Elab.Tactic.TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-! ### Admissible: every pair disjoint or exact -/

theorem ua_admissible : True := by
  -- Members of one union of different sizes, neither a byte access
  -- (decision Q3 of the plan; `(u.i = 1) + u.s` is defined, 6.2.5p20).
  run_tac (expectEq (classes? "union U { int i; short s; } g; int f(void) { return (g.i = 1) + g.s; }")
    (some [[.disjoint]]))
  -- An automatic union no pointer reaches, against an access through a
  -- pointer; the pointer's own read against the store.
  run_tac (expectEq (classes? "int f(unsigned *p) { union U { int i; short s; } l; return (l.i = 1) + *p; }")
    (some [[.disjoint, .disjoint]]))
  -- Elements of one array of structures (zlib's `tree[n].Dad`), and of
  -- unions: the same object exactly when the subscripts are equal.
  run_tac (expectEq (classes? "struct S { int a; int b; } t[4];
    int f(int n, int m) { return (t[n].a = 1) + t[m].a; }") (some [[.exact, .disjoint]]))
  run_tac (expectEq (classes? "union U { int i; short s; } a[4];
    int f(int n, int m) { return (a[n].i = 1) + a[m].i; }") (some [[.exact, .disjoint]]))
  -- wjcrypt's SHA-1 `blk(i)`: a store through an automatic pointer the
  -- expression does not write, against the named operands.
  run_tac (expectEq (classes? "typedef union { unsigned char c[64]; unsigned l[16]; } B;
    unsigned f(B *block, unsigned z, unsigned w, unsigned i) {
      z += (w ^ 3) + (block->l[i & 15] = block->l[(i + 13) & 15] ^ block->l[(i + 8) & 15]) + 7; return z; }")
    (some [[.disjoint, .disjoint], []]))
  -- zlib's `tree[n].Code = bi_reverse(next_code[len]++, len)`: the call
  -- settles the increment before the store (`ownMeets`).
  run_tac (expectEq (classes? "typedef unsigned short ush;
    struct ct { union { ush freq; ush code; } fc; union { ush dad; ush len; } dl; } tree[10];
    ush next_code[16]; unsigned bi_reverse(unsigned c, int l);
    void f(int n, int len) { tree[n].fc.code = (ush)bi_reverse(next_code[len]++, len); }")
    (some [[.disjoint, .disjoint]]))
  trivial

/-! ### Unresolved -/

theorem ua_unresolved : True := by
  -- Members of one union with the same bytes and size: the model has one
  -- object where C17 has two.
  run_tac (expectEq (classes? "union U { int i; unsigned u; } g; int f(void) { return (g.i = 1) + g.u; }")
    (some [[.unresolved]]))
  -- A byte access through a pointer, against a named union member: the
  -- foreign `_Bool` or character route.
  run_tac (expectEq (classes? "union u { unsigned i; unsigned char c; } g;
    int f(unsigned char *q) { return ((g.i = 2) != 0) + *q; }") (some [[.unresolved, .disjoint]]))
  -- An automatic union whose address is taken, against an access through
  -- a pointer.
  run_tac (expectEq (classes? "int f(void) { union U { int i; short s; } l; short *q = &l.s;
    return (l.i = 1) + *q; }") (some [[.unresolved, .disjoint]]))
  -- A pointer the expression writes is no `ptr` root: the two members
  -- through it are unresolved. The read of `p` and `p++` are one object
  -- (`exact`); `p` and what it points to are disjoint, also for the load's
  -- own read against the increment in its operand (`C.WriteClash`).
  run_tac (expectEq (classes? "union U { int i; short s; } a[4];
    int f(union U *p) { return (p->i = 1) + (p++)->s; }") (some [[.unresolved, .disjoint, .exact, .disjoint]]))
  -- Nor is one the expression assigns: `p->i` and `p->s` may be through
  -- two values of `p` (`Expr.writtenLocals`).
  run_tac (expectEq (classes? "union U { int i; short s; } a[4];
    int f(union U *p) { return (p->i = 1) + (p = a, p->s); }") (some [[.disjoint, .unresolved, .disjoint, .exact]]))
  trivial

/-! ### Coverage -/

theorem ua_covered : True := by
  -- A compound literal is not covered; the next statement is.
  run_tac (expectEq (covered? "struct P { int x; } ; int f(int a) { a = (struct P){ 3 }.x; return a + 1; }")
    (some [false, true]))
  trivial

end UnionAdmitTests
