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

/-- The body of the last function, and the expressions of its top-level
expression statements and value returns: not every full expression (an
initialiser or a condition is one too, C17 6.8p4). -/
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
  match occDesig (accessSize #[]) addr e pq.1, occDesig (accessSize #[]) addr e pq.2 with
  | some d₁, some d₂ => classify cs d₁ d₂
  | _, _ => .unresolved

/-- The classes of the pairs of each expression `lastBody` selects. -/
def classes? (src : String) : Option (List (List PairClass)) := do
  let p ← elab? src
  let (body, es) ← lastBody p
  let addr := Stmt.addrLocals body
  some (es.map fun e => (pairs e).map (classOf p.composites addr e))

/-- Whether each expression `lastBody` selects is covered. -/
def covered? (src : String) : Option (List Bool) := do
  let p ← elab? src
  let (_, es) ← lastBody p
  some (es.map Expr.covered)

/-- The pairs of each expression `lastBody` selects. -/
def pairs? (src : String) : Option (List (List (List Nat × List Nat))) := do
  let p ← elab? src
  let (_, es) ← lastBody p
  some (es.map pairs)

/-- Sizes for `float` (4 bytes) and `float _Complex` (8), which
`Slice.accessSize` does not give; no size for the other floating types. -/
def floatSize (q : QualType) : Option Nat := match q.ty with
  | .complex .float => some 8
  | .float .float => some 4
  | .complex _ | .float _ => none
  | _ => accessSize #[] q

/-- For each pair of each expression `lastBody` selects, with sizes from
`size`: the kinds and sizes of its two designations, and its class. -/
def kindsSz? (size : QualType → Option Nat) (src : String) :
    Option (List (List (Option VerifiedCC.C.TouchKind × Option VerifiedCC.C.TouchKind × Option Nat × Option Nat × PairClass))) := do
  let p ← elab? src
  let (body, es) ← lastBody p
  let addr := Stmt.addrLocals body
  some (es.map fun e => (pairs e).map fun pq =>
    let d₁ := occDesig size addr e pq.1
    let d₂ := occDesig size addr e pq.2
    (d₁.map Desig.kind, d₂.map Desig.kind, d₁.map Desig.size, d₂.map Desig.size,
      match d₁, d₂ with
      | some a, some b => classify p.composites a b
      | _, _ => .unresolved))

def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : Lean.Elab.Tactic.TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-! ### Admissible: every pair disjoint or exact -/

theorem ua_admissible : True := by
  -- Members of one union of different sizes, neither a byte access
  -- (decision Q3 of the plan): distinct objects (6.2.5p20), so the
  -- unsequenced store and read are no pair on one object (6.5p2).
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
  -- zlib 1.3.1 `gen_codes`: `tree[n].Code = bi_reverse(next_code[len]++, len)`,
  -- with `tree` a parameter and `next_code` an automatic array. The call
  -- settles the increment before the store (`ownMeets`).
  run_tac (expectEq (classes? "typedef unsigned short ush;
    typedef struct ct { union { ush freq; ush code; } fc; union { ush dad; ush len; } dl; } ct_data;
    unsigned bi_reverse(unsigned c, int l);
    void f(ct_data *tree, int n, int len) { ush next_code[16];
      tree[n].fc.code = (ush)bi_reverse(next_code[len]++, len); }")
    (some [[.disjoint, .disjoint, .disjoint]]))
  -- The positions of those pairs: the increment against the loads of
  -- `tree` and of `n` in the store's designator, and against the read of
  -- `len` beside it.
  run_tac (expectEq (pairs? "typedef unsigned short ush;
    typedef struct ct { union { ush freq; ush code; } fc; union { ush dad; ush len; } dl; } ct_data;
    unsigned bi_reverse(unsigned c, int l);
    void f(ct_data *tree, int n, int len) { ush next_code[16];
      tree[n].fc.code = (ush)bi_reverse(next_code[len]++, len); }")
    (some [[([0, 0, 0, 0, 0], [1, 0, 1, 0]), ([0, 0, 0, 0, 1], [1, 0, 1, 0]), ([1, 0, 1, 0], [1, 0, 2])]]))
  -- A comma settles a write before a compound's store, but not before its
  -- read (`C.CompoundNoConflict`, `ownMeets`): the pair stays. A call
  -- settles it before both, and the pair goes (6.5.17p2, 6.5.2.2p10).
  run_tac (expectEq (pairs? "union U { int i; short s; } u; int f(void) { u.i += (u.s = 1, 2); return 0; }")
    (some [[([], [1, 0])], []]))
  run_tac (expectEq (pairs? "union U { int i; short s; } u; int g(int);
    int f(void) { u.i += g(u.s = 1); return 0; }") (some [[], []]))
  -- A stable automatic pointer is a `ptr` root: two members through it are
  -- of one root, and of different sizes; the read of `p` is another object.
  run_tac (expectEq (classes? "union U { int i; short s; } a[4];
    int f(union U *p) { return (p->i = 1) + p->s; }") (some [[.disjoint, .disjoint]]))
  run_tac (expectEq (pairs? "union U { int i; short s; } a[4];
    int f(union U *p) { return (p->i = 1) + p->s; }") (some [[([0], [1, 0]), ([0], [1, 0, 0, 0, 0])]]))
  -- Adjacent members of a structure in a union: disjoint by their byte
  -- ranges. C17 orders the members (6.7.2.1p15) and allows padding
  -- between them; in this target's layout the first ends where the
  -- second starts.
  run_tac (expectEq (classes? "struct S { int a; int b; }; union U { struct S s; short t; } u;
    int f(void) { return (u.s.a = 1) + u.s.b; }") (some [[.disjoint]]))
  -- A declared character member is no representation access: against a
  -- wider member of the same union, distinct objects.
  run_tac (expectEq (classes? "union u { unsigned i; unsigned char c; } g;
    int f(void) { return ((g.i = 2) != 0) + g.c; }") (some [[.disjoint]]))
  trivial

/-! ### Unresolved -/

theorem ua_unresolved : True := by
  -- Members of one union with the same bytes and size: the model has one
  -- object where C17 has two.
  run_tac (expectEq (classes? "union U { int i; unsigned u; } g; int f(void) { return (g.i = 1) + g.u; }")
    (some [[.unresolved]]))
  -- A character access through a pointer, against a named union member:
  -- the foreign byte route.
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
  -- Nor is a pointer whose own address is taken: it may be changed through
  -- the address.
  run_tac (expectEq (classes? "union U { int i; short s; } a[4];
    int f(union U *p) { union U **pp = &p; return (p->i = 1) + p->s; }") (some [[.unresolved, .unresolved]]))
  -- A whole complex access (`C.touchKind` `.whole`, 8 bytes) against a
  -- 4-byte member of the same union. `Slice.accessSize` has no size for
  -- these types, so the sizes are given (`floatSize`); as `.plain` the
  -- pair would be `disjoint` (different sizes, one root).
  run_tac (expectEq (kindsSz? floatSize "union C { float _Complex z; float f; } g;
    int f(void) { return (g.z = 1) + g.f; }")
    (some [[(some .whole, some .plain, some 8, some 4, .unresolved)]]))
  -- Equal touch values from different producers (settled item 13): the
  -- index's read of `u.a[0]` and the load of `u.b[0]` make the same touch.
  -- The store against the index read, the witness B2 gives, is `exact`;
  -- the store against the load is still enumerated, `unresolved`.
  run_tac (expectEq (pairs? "union U { int a[1]; int b[1]; } u;
    int f(void) { return (u.a[0] = 1) + u.b[u.a[0] & 0]; }") (some [[([0], [1]), ([0], [1, 0, 0, 1, 0])]]))
  run_tac (expectEq (classes? "union U { int a[1]; int b[1]; } u;
    int f(void) { return (u.a[0] = 1) + u.b[u.a[0] & 0]; }") (some [[.unresolved, .exact]]))
  -- An increment of a pointer writes it (`Expr.writtenLocals`).
  run_tac (expectEq ((elab? "union U { int i; short s; } a[4];
    int f(union U *p) { return (p->i = 1) + (p++)->s; }").bind fun p =>
      (lastBody p).map fun (_, es) => es.map Expr.writtenLocals) (some [["p"]]))
  trivial

/-! ### Node-identical arms of `?:`

`ExprReachH` records a touch at every position `PlugAt` gives its redex,
which includes the arm of a `?:` that was not evaluated where the two
arms have the same nodes. There the occurrences, designations and
classes at the two positions are the same, so the record under the twin
arm changes no verdict. The source cannot spell two such arms (their
operands' locations differ), so the else arm is replaced by the then arm. -/

/-- `l + (c ? t : e)` with the else arm replaced by the then arm. -/
def twin : Expr → Option Expr
  | .mk (.arith o k a (.mk (.cond c t _) ty cat loc) fe) ty' cat' loc' =>
      some (.mk (.arith o k a (.mk (.cond c t t) ty cat loc) fe) ty' cat' loc')
  | _ => none

/-- The arms of the `?:` of `l + (c ? t : e)`, as text. -/
def armsText : Expr → Option (String × String)
  | .mk (.arith _ _ _ (.mk (.cond _ t e) _ _ _) _) _ _ _ => some (toString (repr t), toString (repr e))
  | _ => none

/-- Whether the source's arms differ and `twin`'s are the same. -/
def twinArms? (src : String) : Option Bool := do
  let p ← elab? src
  let (_, es) ← lastBody p
  let e ← es.head?
  let (t, f) ← armsText e
  let (t', f') ← armsText (← twin e)
  some (t != f && t' == f')

/-- The pairs and classes of the first expression `lastBody` selects, its
`?:` arms made the same (`twin`). -/
def twinClasses? (src : String) : Option (List ((List Nat × List Nat) × PairClass)) := do
  let p ← elab? src
  let (body, es) ← lastBody p
  let e ← twin (← es.head?)
  some ((pairs e).map fun pq => (pq, classOf p.composites (Stmt.addrLocals body) e pq))

theorem ua_twin_arms : True := by
  -- The source's arms differ (`g.j`, `g.i`: unresolved and exact against
  -- the store); made the same, the class at both arm positions is the
  -- then arm's.
  run_tac (expectEq (twinArms? "union U { int i; int j; } g;
    int f(int c) { return (g.i = 1) + (c ? g.j : g.i); }") (some true))
  run_tac (expectEq (classes? "union U { int i; int j; } g;
    int f(int c) { return (g.i = 1) + (c ? g.j : g.i); }") (some [[.disjoint, .unresolved, .exact]]))
  run_tac (expectEq (twinClasses? "union U { int i; int j; } g;
    int f(int c) { return (g.i = 1) + (c ? g.j : g.i); }")
    (some [(([0], [1, 0]), .disjoint), (([0], [1, 1]), .unresolved), (([0], [1, 2]), .unresolved)]))
  run_tac (expectEq (twinClasses? "union U { int i; int j; } g;
    int f(int c) { return (g.i = 1) + (c ? g.i : g.j); }")
    (some [(([0], [1, 0]), .disjoint), (([0], [1, 1]), .exact), (([0], [1, 2]), .exact)]))
  trivial

/-! ### Coverage -/

theorem ua_covered : True := by
  -- A compound literal is not covered; the next statement is.
  run_tac (expectEq (covered? "struct P { int x; } ; int f(int a) { a = (struct P){ 3 }.x; return a + 1; }")
    (some [false, true]))
  -- A bit-field, a statement expression and a builtin, each under `+`.
  run_tac (expectEq (covered? "struct B { int b : 3; } s; int f(int a) { a = s.b + 1; a = ({ 1; }) + a;
    a = __builtin_popcount(a) + 1; return a + 1; }") (some [false, false, false, true]))
  -- An atomic, a volatile, and a variable-length array type.
  run_tac (expectEq (covered? "_Atomic int x; volatile int v; int f(int n) { n = x + 1; n = v + 1;
    n = (int)sizeof(int[n]) + 1; return n; }") (some [false, false, false, true]))
  trivial

end UnionAdmitTests
