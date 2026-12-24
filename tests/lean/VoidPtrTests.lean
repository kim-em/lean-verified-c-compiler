/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCC.Compile.Lower
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-! Unit tests of `void *` in the intake (milestone 4, decision 46):
`void *` objects, parameters and results, the conversions between `void *`
and the other pointer types of the slice, and between those (C17
6.3.2.3p1, p7), implicit and cast, null pointer constants, and (since
#440 PR 3b) the conversions between `void *` and the integer types; and
what stays outside (arithmetic on `void *`, `volatile void *`). Each theorem is the named test of a mutation of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md). This module
imports no proof, so that a mutant the proofs would also reject is still
killed by its named test. -/

namespace VerifiedCC.VoidPtrTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Compile VerifiedCC.Frontend

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- Parse and elaborate a C source without preprocessing (as
`LowerTests.parse`). -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- The identifiers of the frontend's errors on a C source (no
preprocessing), `[]` if it parses and elaborates. -/
def frontendErrors (src : String) (dialect : Dialect := Dialect.default) : List String :=
  let opts : Options := { dialect }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  let errs := (ds.filter (·.severity == .error)).toList.map (·.id)
  if !errs.isEmpty then errs else
  let (_, ds) := Elab.elaborate opts sys tu
  (ds.filter (·.severity == .error)).toList.map (·.id)

/-- The rejection identifiers of a C source, `[]` if it lowers (and is
`Typed`), `["untyped"]` if it lowers but is not `Typed`, or
`["internal"]`. -/
def rejections (src : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match lower p with
    | .error (.rejected rs) => (rs.map (·.id)).toList
    | .error (.internal ..) => ["internal"]
    | .ok _ => if Typed.check p then [] else ["untyped"]

/-- The rejection identifiers of a C source, as `rejections`, with a
`slice.conv` whose message names `Slice.checkCompCast` told apart as
`slice.conv/align`. That alignment refusal is gone since #755 PR 3, so no
expectation below lists `slice.conv/align`: one reappearing is a
regression. -/
def reasons (src : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match lower p with
    | .error (.rejected rs) =>
      (rs.map fun r => if r.id == "slice.conv" && (r.message.splitOn "Slice.checkCompCast").length > 1
        then "slice.conv/align" else r.id).toList
    | .error (.internal ..) => ["internal"]
    | .ok _ => if Typed.check p then [] else ["untyped"]

/-- Whether a rejection `id` of a C source has a message containing
`frag` (since #599's C2: pins the wording of `slice.pun-unseq`). -/
def rejectionSays (src id frag : String) : Bool :=
  match parse src with
  | .ok p => match lower p with
    | .error (.rejected rs) => rs.any fun r => r.id == id && (r.message.splitOn frag).length > 1
    | _ => false
  | .error _ => false

/-- The lowered body of `f`, printed, or why there is none (the source
does not parse, elaborate or lower, or has no function `f`). -/
def bodyOps (src : String) (f : String) : Except String String :=
  match parse src with
  | .error e => .error e
  | .ok p => match lower p with
    | .ok u => match u.funcs.find? (·.name.name == f) with
      | some fn => .ok (reprStr fn.body)
      | none => .error s!"no function {f}"
    | .error e => .error (reprStr e)

/-- A `pointerToPointer` conversion node: its cast flag, whether it
changes only the qualifiers (`C.qualsOnly`, the guard of
`C.Red.convQualImplicit`), and whether it removes one (the source
pointee has a qualifier the destination pointee lacks). -/
def ptpOf : Ast.Expr → List (Bool × Bool × Bool)
  | .mk (.conv .pointerToPointer x cst _ _) ty .. =>
    let removes := match x.ty.ty, ty.ty with
      | .pointer a, .pointer b => !b.quals.includes a.quals
      | _, _ => false
    [(cst, VerifiedCC.C.qualsOnly x.ty.ty ty.ty, removes)]
  | _ => []

/-- The `pointerToPointer` conversions at the top of the left and the
right operand of `f`'s returned comparison, or (on the right) at the top
of a returned expression that is no comparison, as `ptpOf` gives them;
`none` if the source does not elaborate or `f`'s body is not one
`return`. -/
def retPtp (src : String) : Option (List (Bool × Bool × Bool) × List (Bool × Bool × Bool)) :=
  match parse src with
  | .error _ => none
  | .ok p => match p.functions.find? (·.name == "f") with
    | some { body := some { body := .block _ #[.ret (some e)], .. }, .. } =>
      match e with
      | .mk (.cmp _ _ a b _) .. => some (ptpOf a, ptpOf b)
      | _ => some ([], ptpOf e)
    | _ => none

open Lean Elab Tactic in
/-- Both sources lower, and the bodies of their `f` are the same. -/
def expectSameBody (a b : String) : TacticM Unit :=
  match bodyOps a "f", bodyOps b "f" with
  | .ok x, .ok y => expectEq x y
  | .error e, _ | _, .error e => throwError m!"no body: {e}"

/-- **`void *` is a slice type**: objects, parameters and results of type
`void *`, a `void **`, calls passing and returning it, comparisons with
other pointers and with null pointer constants (`0`, `(void *)0`), its
truth value, and a cast of it to `void`. -/
theorem voidptr_types : True := by
  run_tac expectEq (rejections "void *g; void **gp = &g; void *f(void *p) { return p; }") []
  run_tac expectEq (rejections "void *h(void *); void *f(void *p) { void *q = h(p); return q; }") []
  run_tac expectEq (rejections "int f(void *p, int *q) { return p == q && p != 0 && p != (void *)0; }") []
  run_tac expectEq (rejections "int f(void *p) { _Bool b = p; return !p || b; }") []
  run_tac expectEq (rejections "void f(void *p) { (void)p; }") []
  run_tac expectEq (rejections "void *f(int c, int *a, void *b) { return c ? a : b; }") []
  trivial

/-- `volatile void *`, at the slice's qualifiers. -/
def volVoidPtrTy : QualType := .mk (.pointer (.mk .void { volatile := true } none)) {} none

/-- **`const void *` is in, and so is `volatile void *`**: `void` as a
pointer's target takes the slice's qualifiers (`Slice.sliceQuals`, the
qualifiers slice: `const` or not, not `volatile`), and a pointer to
`volatile void` is a pointer to volatile (`Slice.volPtrTy`, #1190 (a)),
of the value view (`Slice.QualType.sliceP?`) but not of the strict one
(`slice?`). The library's `memcpy`, whose source parameter is a
`const void *`, is called. -/
theorem voidptr_qualified : True := by
  run_tac expectEq (Slice.QualType.slice? #[] volVoidPtrTy, Slice.QualType.sliceP? #[] volVoidPtrTy) (none, some (.ptr .void))
  run_tac expectEq (rejections "void f(volatile void *p) { }") []
  run_tac expectEq (rejections "void f(const volatile void *p) { }") []
  run_tac expectEq (rejections "int f(const void *p) { return *(const unsigned char *)p; }") []
  run_tac expectEq (rejections "void *memcpy(void *restrict d, const void *restrict s, unsigned long n); struct s { int a; } x, y; void f(void) { memcpy(&x, &y, sizeof y); }") []
  trivial

/-- **The conversions between pointer types of the slice** (C17
6.3.2.3p1, p7; `Slice.ptrToPtrConv`): to and from `void *`, implicit (by
assignment, initialisation, argument passing and return) and cast, and
between two object pointer types (a cast); each lowers to no code. -/
theorem voidptr_conversions : True := by
  run_tac expectEq (rejections "struct node { int v; struct node *next; }; void *malloc(unsigned long);
    struct node *f(void) { struct node *n = malloc(sizeof *n); return n; }") []
  run_tac expectEq (rejections "void free(void *); void f(int *p) { free(p); }") []
  run_tac expectEq (rejections "int *f(void *p) { return p; }") []
  run_tac expectEq (rejections "void *f(int *p) { return p; }") []
  run_tac expectEq (rejections "int f(void *p) { return *(int *)p; }") []
  run_tac expectEq (rejections "unsigned char f(int *p) { return *(unsigned char *)p; }") []
  -- A byte member access through a type-changing conversion written
  -- inline is in since #599's C2 (`Slice.memberPun`: the semantics
  -- recognises its member path, `C.ptrRoot`); through a variable it was
  -- in already. A wider one is in since #361 P1 (`Slice.wideChunk`: the
  -- semantics reads the classification only for a byte access).
  run_tac expectEq (rejections "struct s { unsigned char a; }; unsigned char f(char *p) { return ((struct s *)(void *)p)->a; }") []
  run_tac expectEq (rejections "struct s { unsigned char a; }; unsigned char f(char *p) { struct s *q = (struct s *)(void *)p; return q->a; }") []
  run_tac expectEq (rejections "struct s { long a; }; long f(char *p) { return ((struct s *)(void *)p)->a; }") []
  run_tac expectEq (rejections "struct s { long a; }; long f(char *p) { struct s *q = (struct s *)(void *)p; return q->a; }") []
  run_tac expectEq (rejections "void f(void **pp, int *x) { *pp = x; }") []
  -- No code: the lowering keeps the value (`C.Conv.ptrToPtr`).
  run_tac expectSameBody "int *f(void *p) { return p; }" "int *f(int *p) { return p; }"
  run_tac expectSameBody "int *f(void *p) { return (int *)p; }" "int *f(int *p) { return p; }"
  run_tac expectSameBody "void *f(int *p) { return p; }" "void *f(void *p) { return p; }"
  run_tac expectSameBody "void *f(int *p) { return (void *)p; }" "void *f(void *p) { return p; }"
  run_tac expectSameBody "int *f(long *p) { return (int *)p; }" "int *f(int *p) { return p; }"
  -- `Slice.ptrToPtrConv`, the type check, admits any conversion between
  -- pointer types of the slice; an implicit one between incompatible
  -- pointer types (C17 6.5.16.1p1: only to or from `void *`, otherwise
  -- compatible pointees) is refused by the frontend before the slice check,
  -- and a cast such as `(int **)p` of a `void **p` is in, as is the cast
  -- `(long *)` of an `int *` (since #755 PR 2, `voidptr_outside`), where
  -- the implicit conversion is the frontend's error.
  run_tac expectEq (frontendErrors "long *f(int *p) { return p; }") ["conv.incompatible-pointer"]
  run_tac expectEq (frontendErrors "int **f(void **p) { return p; }") ["conv.incompatible-pointer"]
  run_tac expectEq (frontendErrors "void f(long *q, int *p) { q = p; }") ["conv.incompatible-pointer"]
  run_tac expectEq (frontendErrors "void g(long *); void f(int *p) { g(p); }") ["conv.incompatible-pointer"]
  run_tac expectEq (rejections "int **f(void **p) { return (int **)p; }") []
  -- `__builtin_memcpy`'s pointer operands must be conversions to `void *`
  -- (`Slice.checkMemcpyPtr`): a `void *` source (converted to
  -- `const void *`) and a destination cast to `void *` are in, a bare
  -- `void *` destination and a bare `const void *` source (each already of
  -- the parameter's type, so not converted) are not.
  run_tac expectEq (rejections "struct s { int a; }; struct s dst; void f(void *s) { __builtin_memcpy((void *)&dst, s, sizeof dst); }") []
  run_tac expectEq (rejections "void f(int *d, void *s) { __builtin_memcpy(d, s, 4); }") []
  run_tac expectEq (rejections "void f(void *d, int *s) { __builtin_memcpy(d, s, 4); }") ["slice.expr"]
  run_tac expectEq (rejections "void f(int *d, const void *s) { __builtin_memcpy(d, s, 4); }") ["slice.expr"]
  trivial

/-- **Outside**: arithmetic on `void *` (a GNU extension, C17 6.5.6p2),
its dereference, and the inline views below; with, as controls,
conversions between `void *` and integer types, in the slice since #440
PR 3b. Where an expectation lists `slice.union-addr`, the union's members
are reached through a pointer (`gp` for `union u g, *gp = &g`, or a
parameter `p`), an lvalue that is not rooted: since UA2′ the same
addresses taken from the declared `g` (`C.rootedLv`) are admitted. -/
theorem voidptr_outside : True := by
  run_tac expectEq (rejections "void *f(void *p) { return p + 1; }") ["slice.expr"]
  run_tac expectEq (rejections "void *f(void *p) { return p - 1; }") ["slice.expr"]
  run_tac expectEq (rejections "void f(void *p) { p++; }") ["slice.expr"]
  run_tac expectEq (rejections "void f(void *p) { --p; }") ["slice.expr"]
  run_tac expectEq (rejections "void f(void *p) { p += 2; }") ["slice.expr"]
  run_tac expectEq (rejections "void f(void *p) { *p; }") ["slice.type"]
  -- `&*p` (C17 6.5.3.2p3: `p` is evaluated, neither `*` nor `&` is) is
  -- refused with its operand.
  run_tac expectEq (rejections "void *f(void *p) { return &*p; }") ["slice.type"]
  -- Conversions between `void *` and integer types, both ways, are in
  -- the slice since #440 PR 3b.
  run_tac expectEq (rejections "unsigned long f(void *p) { return (unsigned long)p; }") []
  run_tac expectEq (rejections "void *f(unsigned long x) { return (void *)x; }") []
  -- Conditionals whose arms the semantics classifies differently (a
  -- member, a representation), refused until subobject provenance: see
  -- `Slice.checkCondArms`.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(int k) { return *(char *)(k ? (void *)&g.c : (void *)&g.i); }") ["slice.expr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; unsigned x; char f(int k) { return ((union u *)(k ? (void *)&g : (void *)&x))->c; }") ["slice.expr", "slice.expr"]
  -- (Refused twice: by `C.ptrCast` for the member, `C.elemRepr` for `*q`.)
  -- Refused by slice.union-addr (#279, decision 72; see #435) through a
  -- pointer, admitted from the declared object (`C.rootedLv`, UA2′).
  run_tac expectEq (rejections "union u { unsigned i; char c; }; char f(int k, union u *p) { return *(char *)(k ? (void *)&p->c : (void *)&p->c); }") ["slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(int k) { return *(char *)(k ? (void *)&g.c : (void *)&g.c); }") []
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(int k) { return ((union u *)(k ? (void *)&g : (void *)&g))->c; }") []
  -- Refused by slice.union-addr (#279, decision 72; see #435) through a
  -- pointer, admitted from the declared object.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; char f(int k, char *q, union u *p) { return *(k ? &p->c : q); }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(int k, char *q) { return *(k ? &g.c : q); }") []
  -- A member access is classified by `C.ptrCast` (`checkMemberCondArms`;
  -- see `Slice.startsCls`). The read is in place, so `slice.pun` no
  -- longer refuses it (the `slice.pun` read lift); a store does.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; unsigned x; char f(int k, union u *p) { return ((union u *)(k ? (void *)p : (void *)&x))->c; }") ["slice.expr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; unsigned x; void f(int k, union u *p) { ((union u *)(k ? (void *)p : (void *)&x))->c = 1; }") ["slice.expr", "slice.pun"]
  -- Conservative: `*q` is checked with `C.elemRepr` also as a member's
  -- operand, so arms `p` and `&g`, alike to `C.ptrCast`, are refused.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(int k, union u *p) { return ((union u *)(k ? (void *)p : (void *)&g))->c; }") ["slice.expr"]
  -- A converted conditional nested in an arm of one that is not converted,
  -- in either arm.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k, int j) { return *(k ? (char *)(j ? (void *)&gp->c : (void *)&gp->i) : &gp->c); }") ["slice.expr", "slice.union-addr", "slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; int x; char f(int k, int j) { return *(k ? (char *)&x : (char *)(j ? (void *)&gp->c : (void *)&gp->i)); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- A conditional above every conversion, an arm going through a conversion
  -- between different types (`Slice.convIn`): judged, arms differing are
  -- refused, alike they pass `checkCondArms` (and may still get
  -- `slice.union-addr`, #435); with only identity conversions in its arms
  -- it is not judged (`*(k ? &g.c : q)`, above).
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k, char *q) { return *(k ? (char *)(void *)&gp->c : q); }") ["slice.expr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k) { return *(k ? &gp->c : (char *)&gp->i); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k) { return *(k ? (char *)(void *)&gp->c : &gp->c); }") ["slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k, char *q) { return *(k ? (const char *)&gp->c : q); }") ["slice.union-addr"]
  -- A null pointer constant of type `void *` converted to `char *` counts as
  -- such a conversion; the integer constant `0` does not.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k) { return k ? *(k ? &gp->c : (void *)0) : 0; }") ["slice.expr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k) { return k ? *(k ? &gp->c : 0) : 0; }") ["slice.union-addr"]
  -- Each conversion is judged on its own: a sibling arm classified as a
  -- representation (`(char *)&x`) does not mask a mixed conversion.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; int x; char f(int k, int j) { return *(k ? (char *)(j ? (void *)&gp->c : (void *)&gp->i) : (char *)&x); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char x; char f(int k, int j) { return *(k ? (char *)(j ? (void *)&gp->c : (void *)&gp->c) : &x); }") ["slice.union-addr", "slice.union-addr"]
  -- A conditional below a conversion's start (past `+ 1`, as `C.arrRepr`
  -- judges it), its arms classified differently (see `Slice.checkCondArms`). `+ 0`
  -- is part of the chain (`C.ptrConvQualOnly`: `q + 0` is `q`), so its
  -- arms are starts, judged against the chain's destination.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char b[4]; }; union u g, *gp = &g; unsigned char f(int k) { return *(unsigned char *)(void *)((k ? gp->b : (unsigned char *)&gp->i) + 1); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char b[4]; }; union u g, *gp = &g; unsigned char f(int k) { return *(unsigned char *)(void *)((k ? gp->b : gp->b) + 1); }") ["slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; unsigned char b[4]; }; union u g, *gp = &g; unsigned char f(int k) { return *(unsigned char *)(void *)((k ? gp->b : &gp->c) + (k ? 1 : 0)); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; unsigned char b[4]; }; union u g, *gp = &g; unsigned char f(int k) { return *(unsigned char *)(void *)((unsigned char *)(k ? (void *)gp->b : (void *)&gp->c) + 0); }") ["slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(int k) { return *(unsigned char *)(void *)((k ? &gp->c : (unsigned char *)&gp->i) + 0); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(int k) { return *(unsigned char *)(void *)((k ? &gp->c : &gp->c) + 0); }") ["slice.union-addr", "slice.union-addr"]
  -- A conditional reached through the address or decay of a member, below
  -- a conversion (the classifiers follow a member to its structure or
  -- union, `C.memberBaseCast`). The member access and its `*` are refused
  -- too: their conditional, above every conversion, has an arm going
  -- through one (`Slice.convIn`).
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u g; unsigned x; char f(int k) { return *(char *)(void *)&(k ? &g : (union u *)&x)->c; }") ["slice.expr", "slice.expr", "slice.expr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u g; unsigned x; unsigned char f(int k) { return ((unsigned char *)(void *)(k ? &g : (union u *)&x)->b)[1]; }") ["slice.expr", "slice.expr", "slice.expr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u g, h; char f(int k) { return *(char *)(void *)&(k ? &g : &h)->c; }") ["slice.union-addr"]
  -- A mixed conversion below the start of another (through `&*`): refused at
  -- both dereferences.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int j) { return *(char *)(void *)&*(char *)(j ? (void *)&gp->c : (void *)&gp->i); }") ["slice.expr", "slice.expr", "slice.union-addr", "slice.union-addr"]
  -- `&*q` is `q` in a chain (`C.ptrConvQualOnly`): to `unsigned char *` both
  -- starts are flagged, so the outer dereference is not mixed (it is a
  -- type-changing access written inline, read in place, so not
  -- `slice.pun` since the `slice.pun` read lift; a store through it is);
  -- the inner one is.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; unsigned char f(int j) { return *(unsigned char *)(void *)&*(char *)(j ? (void *)&gp->c : (void *)&gp->i); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; void f(int j) { *(unsigned char *)(void *)&*(char *)(j ? (void *)&gp->c : (void *)&gp->i) = 1; }") ["slice.pun", "slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Converted conditionals with mixed arms in both arms of an unconverted
  -- one, and one reached through `&*` (`C.arrRepr` follows it).
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k, int j) { return *(k ? (char *)(j ? (void *)&gp->c : (void *)&gp->i) : (char *)(j ? (void *)&gp->c : (void *)&gp->i)); }") ["slice.expr", "slice.union-addr", "slice.union-addr", "slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; unsigned char b[4]; }; union u g, *gp = &g; int f(int k) { return (&*(unsigned char *)(void *)(k ? &gp->c : gp->b))[k ? 0 : 1]; }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; unsigned char b[4]; }; union u g, *gp = &g; int f(int k) { return (&*(unsigned char *)(void *)(k ? gp->b : gp->b))[k ? 0 : 1]; }") ["slice.union-addr", "slice.union-addr"]
  -- A conversion to a structure or union pointer of a pointer into a member
  -- of another type, through any chain: since #361's P2 (`checkBackCast`
  -- removed) the conversion alone is in, as the same value through a
  -- pointer variable was; an access through it is judged where it is made
  -- (`slice.pun`, `slice.union-addr`; C17 6.7.2.1p15, p16 back-casts the
  -- semantics classifies as representation accesses).
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u g, *gp = &g; union u *f(void) { return (union u *)&gp->i; }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u g, *gp = &g; union u *f(void) { return (union u *)(void *)&gp->i; }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u g, *gp = &g; union u *f(void) { return (union u *)(0, (void *)&gp->i); }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; union u *f(union u *p) { return (union u *)&p->i; }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; struct s { unsigned char x; }; union u g, *gp = &g; struct s *f(void) { return (struct s *)gp->b; }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; unsigned char b[4]; }; struct s { unsigned char x; }; union u g, *gp = &g; struct s *f(void) { return (struct s *)&gp->b[1]; }") ["slice.union-addr"]
  -- These two were also refused by `Slice.checkCompCast` until #755 PR 3:
  -- from `unsigned char *` to a union of alignment 4.
  run_tac expectEq (reasons "union u { unsigned i; char c; unsigned char b[4]; }; union u g, *gp = &g; union u *f(void) { return (union u *)((unsigned char *)(void *)&gp->i + 0); }") ["slice.union-addr"]
  run_tac expectEq (reasons "union u { unsigned i; char c; unsigned char b[4]; }; union u g, *gp = &g; union u *f(void) { return (union u *)((unsigned char *)(void *)&gp->i + 1 - 1); }") ["slice.union-addr"]
  run_tac expectEq (rejections "struct s { int a; }; void *malloc(unsigned long); int f(void *v) { struct s *p = (struct s *)malloc(sizeof(struct s)); struct s *q = (struct s *)v; return p->a + q->a; }") []
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(void) { return ((union u *)(void *)&g)->c; }") []
  run_tac expectEq (rejections "struct node { int v; void *next; }; int f(struct node *n) { struct node *m = (struct node *)n->next; return m->v; }") []
  run_tac expectEq (rejections "struct s { int a; }; struct o { struct s in; int z; }; struct o g; int f(void) { return ((struct s *)(void *)&g.in)->a; }") []
  run_tac expectEq (rejections "struct s { unsigned char c; }; struct o { struct s in; int z; }; struct o g; unsigned char f(void) { return ((struct s *)(void *)&g.in)->c; }") []
  run_tac expectEq (rejections "struct s { int a; }; struct o { struct s in; int z; }; struct o g; struct s *f(void) { return (struct s *)(0, (void *)&g.in); }") []
  -- A round trip through `char *`, refused by `Slice.checkCompCast` until
  -- #755 PR 3 (from `char *` to a structure of alignment 4).
  run_tac expectEq (reasons "struct s { int a; }; struct o { struct s in; int z; }; struct o g; struct s *f(void) { return (struct s *)((char *)(void *)&g.in + 0); }") []
  -- Accesses through a type-changing conversion written inline
  -- (`slice.pun`, decision 72): see `Slice.checkCondArms`. Since
  -- the `slice.pun` read lift a read in place is not `slice.pun`'s (the address of a
  -- union member stays `slice.union-addr`'s); a store is.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(void) { return *(unsigned char *)&gp->i; }") ["slice.union-addr"]
  -- A byte view of a variable of a scalar type is in since #361 P1
  -- (`Slice.varView`): the variable is its own object, which no other
  -- declared object overlaps; a byte view of a member, of a union member
  -- in particular, is not (above, below): a read of one is in only in
  -- place (the `slice.pun` read lift), and a store through one is refused.
  run_tac expectEq (rejections "unsigned x; unsigned char f(void) { return ((unsigned char *)&x)[0]; }") []
  run_tac expectEq (rejections "struct t { unsigned i; } y; unsigned char f(void) { return ((unsigned char *)&y.i)[0]; }") []
  run_tac expectEq (rejections "struct t { unsigned i; } y; unsigned char f(void) { return ((unsigned char *)&y)[0]; }") []
  run_tac expectEq (rejections "struct t { unsigned i; } y; void f(void) { ((unsigned char *)&y.i)[0] = 1; }") ["slice.pun"]
  run_tac expectEq (rejections "struct t { unsigned i; } y; void f(void) { ((unsigned char *)&y)[0] = 1; }") ["slice.pun"]
  -- Under an index other than the literal 0, `Slice.mixedConv` judges the
  -- start in array mode (`C.arrRepr` flags every non-array address, also
  -- under `0 + 0`, which designates the byte of `g.c`), and `Slice.tcIn`
  -- finds the conversion through the pointer arithmetic.
  run_tac expectEq (rejections "unsigned x; unsigned char f(void) { return ((unsigned char *)&x)[1]; }") []
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; unsigned char f(void) { return ((unsigned char *)&gp->c)[0 + 0]; }") ["slice.union-addr"]
  run_tac expectEq (rejections "unsigned char f(int *p, int i) { return ((unsigned char *)p)[i]; }") []
  -- Stored through too: not read in place, so only `Slice.punBase`
  -- (which follows the offset) admits it.
  run_tac expectEq (rejections "void f(int *p, int i) { ((unsigned char *)p)[i] = 1; }") []
  -- Pointer arithmetic below the start does not hide the conversion
  -- (`Slice.tcIn` recurses through it): a computed zero offset to a first
  -- member (6.7.2.1p15).
  run_tac expectEq (rejections "union u { unsigned i; struct { unsigned char c; } s; }; union u g, *gp = &g; unsigned char f(void) { return *(unsigned char *)(void *)(&gp->s + (0 + 0)); }") ["slice.union-addr"]
  -- A conversion that changes only qualifiers, also of a pointer pointee,
  -- changes no type (`identityConv`; in before the void-pointer intake).
  run_tac expectEq (rejections "int *p; int *f(void) { return *(int *const *)&p; }") []
  -- A forward cast to a first member (6.7.2.1p15) is in since #599's C2
  -- (`Slice.memberPun`); `C.MemberRepr` keeps its flag (the block is a
  -- `struct s`), which matters only beside a write `slice.pun-unseq` refuses.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; struct s { union u u; }; struct s h; unsigned char f(void) { return ((union u *)&h)->c; }") []
  -- The next two were also refused by `Slice.checkCompCast` until #755
  -- PR 3 (from `unsigned char *` to a union of alignment 4). Reads in
  -- place, in since the `slice.pun` read lift; the store stays `slice.pun`.
  run_tac expectEq (reasons "union u { unsigned i; unsigned char c; }; union u g; unsigned char f(void) { return ((union u *)((unsigned char *)&g + 1 - 1))->c; }") []
  run_tac expectEq (reasons "union u { unsigned i; unsigned char c; }; union u g; void f(void) { ((union u *)((unsigned char *)&g + 1 - 1))->c = 1; }") ["slice.pun", "slice.pun"]
  run_tac expectEq (reasons "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(void) { return ((union u *)((unsigned char *)(void *)&gp->i + 1 - 1))->c; }") ["slice.union-addr"]
  run_tac expectEq (rejections "struct s { int a; }; int f(void *v) { return ((struct s *)v)->a; }") []
  -- A member wider than a byte through a conversion of a call's result:
  -- no member path the semantics recognises (`C.ptrRoot`), in only
  -- because the access is wider than a byte (`Slice.wideChunk`).
  run_tac expectEq (rejections "struct s { int a; }; void *h(void); int f(void) { return ((struct s *)h())->a; }") []
  -- Stored through too (a store is not read in place, so only
  -- `Slice.wideChunk` admits it).
  run_tac expectEq (rejections "struct s { int a; }; void *h(void); void f(void) { ((struct s *)h())->a = 1; }") []
  -- A byte member through a conversion of a call's result: no member
  -- path the semantics recognises (`Slice.goodPun` recognises no member
  -- access), in as a read in place (the `slice.pun` read lift); a store stays
  -- `slice.pun`.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; void *h(void); unsigned char f(void) { return ((union u *)h())->c; }") []
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; void *h(void); void f(void) { ((union u *)h())->c = 1; }") ["slice.pun"]
  -- An element of a member array through a converted pointer read from an
  -- object, recognised by `C.addrPath` (`Slice.memberPun`), as expat's
  -- `SB_BYTE_TYPE`.
  run_tac expectEq (rejections "struct ne { int k; unsigned char type[4]; }; unsigned char f(void *e) { return ((struct ne *)e)->type[1]; }") []
  -- Stored through too (not read in place, so only `Slice.memberPun`
  -- admits it).
  run_tac expectEq (rejections "struct ne { int k; unsigned char type[4]; }; void f(void *e) { ((struct ne *)e)->type[1] = 1; }") []
  -- Since #599's C2: an access admitted only by `Slice.memberPun` beside
  -- a write, not at the root, through a pointer, is `slice.pun-unseq`:
  -- through a pointer read from an object (`.member` of `*q`), through a
  -- member of a structure operand (`->t.c`, `Slice.pun2` of an
  -- aggregate), and not beside a write to a variable.
  run_tac expectEq (rejections "struct ne { unsigned char type[4]; int k; }; union U { int i; struct ne s; }; union U g; void *p = &g; int *q = (int *)&g; int f(void) { return (*q = 1) + ((struct ne *)p)->type[0]; }") ["slice.pun-unseq"]
  run_tac expectEq (rejections "struct T { unsigned char c; }; struct S { struct T t; }; union U { int i; struct S s; }; union U g; int *q = (int *)&g; int f(void) { return (*q = 1) + ((struct S *)&g)->t.c; }") ["slice.pun-unseq"]
  run_tac expectEq (rejections "struct B { unsigned char c; int k; }; union U { int i; struct B b; }; union U g; void *p = &g; int *q = (int *)&g; int f(void) { return (*q = 1) + ((struct B *)p)->c; }") ["slice.pun-unseq"]
  -- The root's own store is sequenced after its operands (C17 6.5.16p3),
  -- so it does not count; a nested store of the access itself is refused
  -- even alone (conservative; docs/C-SEMANTICS.md, step 2).
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; unsigned *q = (unsigned *)&g; void f(void) { *q = 1u + ((struct S *)&g)->c; }") []
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; int x; void f(void) { x = (((struct S *)&g)->c = 1); }") ["slice.pun-unseq"]
  -- A converted aggregate `*q` alone, with no member selected (`pun2` of
  -- `.deref`; `&*` cancels, C17 6.5.3.2p3), is refused beside such a write.
  run_tac expectEq (rejections "struct S { int x; }; struct O { struct S s; } g; int z; int *q = &z; int f(void) { return (*q = 1) + (&*(struct S *)&g != 0); }") ["slice.pun-unseq"]
  -- A byte `*q` read in place (the `slice.pun` read lift) counts too.
  run_tac expectEq (rejections "struct S { unsigned char c; int b; } g; int z; int *q = &z; int f(void) { return (*q = 1) + *(unsigned char *)(&g.b + 1 - 1); }") ["slice.pun-unseq"]
  -- Nested read-modify-writes through a pointer count; at the root they
  -- do not (C17 6.5.16.2p3, 6.5.2.4p2, 6.5.3.1p2).
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; unsigned *q = (unsigned *)&g; int f(void) { return (*q += 1u) + ((struct S *)&g)->c; }") ["slice.pun-unseq"]
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; unsigned *q = (unsigned *)&g; int f(void) { return (*q)++ + ((struct S *)&g)->c; }") ["slice.pun-unseq"]
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; unsigned *q = (unsigned *)&g; void f(void) { *q += ((struct S *)&g)->c; }") []
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; void f(void) { ++((struct S *)&g)->c; }") []
  -- A root under an implicit conversion (of a returned value) is not the
  -- root of the elaborated expression: refused, conservatively.
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; int f(void) { return ++((struct S *)&g)->c; }") ["slice.pun-unseq"]
  run_tac expectEq (rejectionSays "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; int f(void) { return ++((struct S *)&g)->c; }" "slice.pun-unseq" "an implicit conversion, such as of a returned value, is a root above it") true
  run_tac expectEq (rejectionSays "struct S { int x; }; struct O { struct S s; } g; int z; int *q = &z; int f(void) { return (*q = 1) + (&*(struct S *)&g != 0); }" "slice.pun-unseq" "a designation through a type-changing pointer conversion, of a byte or an aggregate") true
  -- Casts to `void` at the root are transparent (`Expr.facts` passes the
  -- root through `.conv .toVoid`); under a comma the update is nested.
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; void f(void) { (void)++((struct S *)&g)->c; }") []
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; void f(void) { (void)(++((struct S *)&g)->c, 0); }") ["slice.pun-unseq"]
  -- Pointer-valued nested updates through a pointer count too.
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { int *p; struct S s; } g; int **q = (int **)&g; int f(void) { return ((*q += 1) != 0) + ((struct S *)&g)->c; }") ["slice.pun-unseq"]
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { int *p; struct S s; } g; int **q = (int **)&g; int f(void) { return ((*q)++ != 0) + ((struct S *)&g)->c; }") ["slice.pun-unseq"]
  -- A member wider than a byte through a loaded root beside a write
  -- through a pointer: exempt from `pun2` (`!wideChunk`, and `goodPun` of
  -- its base `*p`), so in.
  run_tac expectEq (rejections "struct S { int x; } g; void *p = &g; long f(long *q) { return (*q = 1) + ((struct S *)p)->x; }") []
  -- The back-cast keeps only `slice.union-addr` (for `&g.i`): its member
  -- access is no longer `slice.pun`.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(void) { return ((union u *)(void *)&gp->i)->c; }") ["slice.union-addr"]
  -- A write to a union member directly: `slice.pun-unseq` (since UA4′ not
  -- `slice.union-unseq`, `g.i` being rooted; through a union pointer, both).
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g; void *p = &g; int f(void) { return (g.i = 1u) + ((struct S *)p)->c; }") ["slice.pun-unseq"]
  run_tac expectEq (rejections "struct S { unsigned char c; }; union U { unsigned i; struct S s; }; union U g, *gp = &g; void *p = &g; int f(void) { return (gp->i = 1u) + ((struct S *)p)->c; }") ["slice.union-unseq", "slice.pun-unseq"]
  -- A write to another variable, with the byte's flag kept (the block is
  -- a union): in.
  run_tac expectEq (rejections "struct ne { unsigned char type[4]; int k; }; union V { int i; struct ne s; } h; void *p = &h; int x; int f(void) { return (x = 1) + ((struct ne *)p)->type[0]; }") []
  run_tac expectEq (rejections "struct ne { int k; unsigned char type[4]; }; void *p; int x; int f(void) { return (x = 1) + ((struct ne *)p)->type[0]; }") []
  -- In since #599's C2 (`Slice.memberPun`, `C.ptrRoot`: a pointer read from an object).
  run_tac expectEq (rejections "struct s { char a; }; char f(void *v) { return ((struct s *)v)->a; }") []
  run_tac expectEq (rejections "int f(void *p) { return *(int *)p; }") []
  run_tac expectEq (rejections "unsigned x; unsigned char f(void) { unsigned char *p = (unsigned char *)&x; return p[1]; }") []
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(void) { return *(unsigned char *)(void *)&gp->c; }") ["slice.union-addr"]
  -- Refused although C17 defines them (conservative, decision 52 widens
  -- them; issue #361): a round trip through an intermediate object pointer
  -- type (`Slice.tcIn` judges the inner conversion on its own), an access
  -- whose `*` an `&` cancels (C17 6.5.3.2p3; the operand of `&` is checked
  -- as an access), a conditional of a round trip and its start (the
  -- classifiers of `Slice.mixedConv` know no pointer-to-pointer start),
  -- and an equality of a structure pointer with a converted address. The
  -- second was also refused by `Slice.checkCompCast` until #755 PR 3 (from
  -- `char *`).
  run_tac expectEq (rejections "union u { unsigned i; unsigned char c; }; union u g, *gp = &g; unsigned char f(void) { return *(unsigned char *)(char *)(void *)&gp->c; }") ["slice.union-addr"]
  -- (The round trip through `char *` to a member, `((union u *)(char *)(void
  -- *)&g)->c`, is in since #599's C2, `Slice.memberPun`.)
  run_tac expectEq (reasons "union u { unsigned i; unsigned char c; }; union u g; unsigned char f(void) { return ((union u *)(char *)(void *)&g)->c; }") []
  -- (Since #361 P1, `&*(unsigned char *)(void *)&x` and
  -- `&((unsigned char *)(void *)&x)[0]` are in, as byte views of a
  -- variable, `Slice.varView`; of a member they stay out.)
  run_tac expectEq (rejections "unsigned x; unsigned char *f(void) { return &*(unsigned char *)(void *)&x; }") []
  run_tac expectEq (rejections "unsigned x; unsigned char *f(void) { return &((unsigned char *)(void *)&x)[0]; }") []
  run_tac expectEq (rejections "struct t { unsigned i; } y; unsigned char *f(void) { return &*(unsigned char *)(void *)&y.i; }") ["slice.pun"]
  run_tac expectEq (rejections "int *p; int *f(int k) { return *(k ? (int **)(void *)&p : &p); }") ["slice.expr"]
  run_tac expectEq (rejections "struct s { int a; }; struct s g; int x; int f(void) { return &g == (void *)&x; }") []
  -- A null pointer constant converted to a structure or union pointer is
  -- in, in either operand order of an equality (C17 6.5.9p5 converts it to
  -- the other operand's type; the frontend converts the right operand to
  -- the left's), as is any `void *` operand, `(0, v)` too since #361's P2.
  run_tac expectEq (rejections "struct s { int a; }; int f(struct s *p) { return p == (void *)0 || (void *)0 == p; }") []
  run_tac expectEq (rejections "union u { int a; }; int f(union u *p) { return p != (void *)0 && (void *)0 != p; }") []
  run_tac expectEq (rejections "struct s { int a; }; struct s *f(void) { return (struct s *)(void *)0; }") []
  run_tac expectEq (rejections "struct s { int a; }; int f(struct s *p, void *v) { return p == v && v == p; }") []
  run_tac expectEq (rejections "struct s { int a; }; int f(struct s *p, void *v) { return p == (0, v); }") []
  run_tac expectEq (rejections "struct s { int a; }; int f(struct s *p, void *v) { return (0, v) == p; }") []
  -- A null pointer converted through `char *`, refused by
  -- `Slice.checkCompCast` (which judged only the types) until #755 PR 3.
  run_tac expectEq (reasons "struct s { int a; }; struct s *f(void) { return (struct s *)(char *)(void *)0; }") []
  -- `Slice.checkCompCast` refused, until #755 PR 3, a conversion to a
  -- pointer to a structure or union, or to an array (of arrays) of them,
  -- from a pointer to an object type other than (possibly qualified)
  -- `void` whose pointee it estimated to be less aligned than the
  -- destination. None of these is refused for that now: the semantics
  -- checks the destination's alignment (`C.ptrAlign`) at the value in
  -- every permitted placement (C17 6.3.2.3p7; a value some permitted
  -- placement misaligns has no step, C-SEMANTICS `c17-129`, SemTestsR1
  -- `direct_struct_unrevealed_ub`). The rest of the intake still applies
  -- (`slice.type`, `slice.pun`, `slice.union-addr`).
  run_tac expectEq (reasons "struct s { int a; }; struct s *f(char *c) { return (struct s *)c; }") []
  run_tac expectEq (reasons "struct lo { char c; }; struct hi { int x; }; struct hi *f(struct lo *p) { return (struct hi *)p; }") []
  run_tac expectEq (reasons "struct lo { char c; }; union hi { int x; }; union hi *f(struct lo *p) { return (union hi *)p; }") []
  -- SemTestsR1 `direct_struct_unrevealed_ub`'s source: a byte array's
  -- address read from a pointer variable is in, directly and through
  -- `void *`, and since #361's P2 the bare decay too (the same value;
  -- `c17-129`).
  run_tac expectEq (reasons "struct S { int x; }; int f(void) { unsigned char buf[8]; unsigned char *b = buf; struct S *p = (struct S *)b; struct S *q = (struct S *)(void *)b; return (p != 0) + (q != 0); }") []
  run_tac expectEq (reasons "struct S { int x; }; int f(void) { unsigned char buf[8]; struct S *p = (struct S *)buf; return p != 0; }") []
  run_tac expectEq (reasons "struct S { int x; }; int f(void) { unsigned char buf[8]; struct S *p = (struct S *)(void *)buf; return p != 0; }") []
  -- Since #361's P2, a conversion to a first member's structure type in a
  -- builtin's operand, a static initializer's address constant, and the
  -- direct odd-address conversion to an incomplete pointee (C17
  -- 6.7.2.1p15, 6.6p9, 6.3.2.3p7) are in as well.
  run_tac expectEq (rejections "struct B { int x; }; struct D { struct B b; }; struct D d = {{7}}; int f(void) { struct B out; __builtin_memcpy(&out, (struct B *)&d, sizeof out); return out.x; }") []
  run_tac expectEq (rejections "struct B { int x; }; struct D { struct B b; }; struct D d = {{7}}; struct B *g = (struct B *)&d;") []
  run_tac expectEq (rejections "struct opaque; static int x; struct opaque *f(void) { return (struct opaque *)((char *)&x + 1); }") []
  run_tac expectEq (reasons "struct lo { char c[4]; }; struct hi { int x; }; struct hi *f(struct lo *p) { return (struct hi *)p; }") []
  run_tac expectEq (rejections "struct s { int a, b; }; struct s *f(unsigned *p) { return (struct s *)p; }") []
  -- Since the arrays-of-structures unblocker's PR 1, a conversion to a
  -- pointer to an array of structures is in too (`C.ptrAlign`, the
  -- structure's alignment at the innermost depth).
  run_tac expectEq (reasons "struct s { int a; }; struct s (*f(char *c))[2] { return (struct s (*)[2])c; }") []
  run_tac expectEq (reasons "struct s { int a; }; struct s (*f(char *c))[2][3] { return (struct s (*)[2][3])c; }") []
  run_tac expectEq (reasons "struct s { int a; }; static unsigned char raw[8]; struct s (*rp)[2] = (struct s (*)[2])raw;") []
  run_tac expectEq (reasons "struct __attribute__((aligned(16))) s { int a; }; struct s *f(long *p) { return (struct s *)p; }") []
  run_tac expectEq (rejections "struct __attribute__((aligned(16))) a { char c; }; struct s { int x; }; struct s *f(struct a *p) { return (struct s *)p; }") []
  run_tac expectEq (reasons "struct S { int x; }; struct S s; struct S *p = (struct S *)(char *)&s;") []
  run_tac expectEq (rejections "struct O; struct B { char c; }; struct B *f(struct O *p) { return (struct B *)p; }") []
  run_tac expectEq (reasons "union u { double d; char c; }; union u *f(int *p) { return (union u *)p; }") []
  run_tac expectEq (reasons "struct s { int a; }; struct t; struct s *f(struct t *p) { return (struct s *)p; }") []
  run_tac expectEq (rejections "struct b { int t; }; struct d { struct b b; long x; }; struct b *f(struct d *p) { return (struct b *)p; }") []
  run_tac expectEq (rejections "struct s { int a; }; union u { int x; char c; }; union u *f(struct s *p) { return (union u *)p; }") []
  run_tac expectEq (rejections "struct t; struct t *f(char *c) { return (struct t *)c; }") []
  run_tac expectEq (rejections "struct s { int a; }; struct s *f(void *v) { return (struct s *)v; }") []
  -- A tag completed after the cast (C17 6.7.2.3p4, p7: the two
  -- declarations name the same type).
  run_tac expectEq (reasons "struct S; struct S *f(char *c) { return (struct S *)c; } struct S { int x; };") []
  run_tac expectEq (reasons "union U; union U *f(char *c) { return (union U *)c; } union U { int x; };") []
  run_tac expectEq (rejections "struct L; struct S { int x; }; struct S *f(struct L *p) { return (struct S *)p; } struct L { int y; };") []
  -- From `const void *` and from `void **` (a pointer to a pointer, of
  -- alignment 8) to a structure of alignment 16.
  run_tac expectEq (rejections "struct __attribute__((aligned(16))) s { int a; }; const struct s *f(const void *v) { return (const struct s *)v; }") []
  run_tac expectEq (reasons "struct __attribute__((aligned(16))) s { int a; }; const struct s *f(void **v) { return (const struct s *)v; }") []
  run_tac expectEq (rejections "struct s { long a; }; struct s *f(void **v) { return (struct s *)v; }") []
  -- A conversion from a function pointer stays refused (`slice.conv`), by
  -- type: of a null pointer value the explicit cast is defined (C17
  -- 6.3.2.3p4, 6.5.4), of any other value it is no C17 conversion; the
  -- parameter is in the slice since fn-ptr F3b-i.
  run_tac expectEq (reasons "struct s { int a; }; struct s *f(int (*p)(void)) { return (struct s *)p; }") ["slice.conv"]
  -- The intake no longer refuses the conversions `Slice.checkBackCast`'s
  -- size check refused (since #755 PR 2): between pointer types of the
  -- slice, the source's pointee not `void`, the destination's an integer
  -- or pointer type of a larger `Ty.size`, a structure source counting 1
  -- (so `(int *)p` of a `struct s { int a; } *p`, of equal alignment, was
  -- refused too); the examples below pass the rest of the intake too,
  -- which still applies (`slice.union-addr`, `slice.pun`; `checkCompCast`
  -- is gone since #755 PR 3, `checkBackCast` since #361's P2). The semantics checks
  -- the destination's alignment in every permitted placement, as C17
  -- 6.3.2.3p7 does at the value; a value some permitted placement
  -- misaligns has no step, less defined than C17 where another aligns it
  -- (C-SEMANTICS `c17-129`, a class already admitted through an
  -- equal-alignment checked source; the `void *` spelling below loses
  -- it only at a later operation needing the alignment; SemTestsR1
  -- `direct_narrow_unrevealed_ub`).
  run_tac expectEq (rejections "int *f(int *p) { return (int *)(unsigned char *)p; }") []
  run_tac expectEq (rejections "long *f(int *p) { return (long *)p; }") []
  run_tac expectEq (rejections "struct s { int a; }; int *f(struct s *p) { return (int *)p; }") []
  run_tac expectEq (rejections "int **f(char *p) { return (int **)p; }") []
  run_tac expectEq (rejections "unsigned f(const unsigned char *b) { return *(const unsigned *)b; }") []
  -- The tracker's former `bounds` demo (scripts/tracker/classics/records.c):
  -- a byte pointer back to a structure of a stricter alignment, refused by
  -- `checkCompCast` alone until #755 PR 3; it is in, as through
  -- `const void *`.
  run_tac expectEq (reasons "struct rec { unsigned key; unsigned val; }; unsigned f(const unsigned char *b) { const struct rec *r = (const struct rec *)b; return r->key; }") []
  run_tac expectEq (rejections "struct rec { unsigned key; unsigned val; }; unsigned f(const unsigned char *b) { const struct rec *r = (const struct rec *)(const void *)b; return r->key; }") []
  run_tac expectEq (rejections "int *f(int *p) { return (int *)(void *)(unsigned char *)p; }") []
  run_tac expectEq (rejections "int *f(unsigned *p) { return (int *)p; }") []
  run_tac expectEq (rejections "char *f(int *p) { return (char *)p; }") []
  -- More boundaries: implicit qualifier loss (C17 6.5.16.1p1, 6.8.6.4p3)
  -- is the frontend's refusal, the casts are in; mixed arms through an
  -- assignment or a comma; `- 0` in a chain; an index on a call's result;
  -- `void **` arithmetic (`void *` is complete) against `const void *`;
  -- a `_Bool` first member (one byte, a tie).
  run_tac expectEq (frontendErrors "int *f(const void *p) { return p; }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "void *f(const int *p) { return p; }") ["conv.discards-qualifiers"]
  -- An implicit pointer conversion that removes a qualifier comes only
  -- from a comparison's operand (`Red.convQualImplicit`, TRUST.md): an
  -- assignment, initialisation, argument or return that would make one is
  -- the frontend's error; the comparisons of #406 are in.
  run_tac expectEq (frontendErrors "void f(const int *q) { int *p; p = q; }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "void f(const int *q) { int *p = q; }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "void g(int *p); void f(const int *q) { g(q); }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "int *f(const int *q) { return q; }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "void **f(void *const *q) { return q; }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "void f(void *const *q) { void **p; p = q; }") ["conv.discards-qualifiers"]
  run_tac expectEq (rejections "int eq1(int *p, const int *q) { return p == q; }") []
  run_tac expectEq (rejections "int eq2(const int *q, int *p) { return q == p; }") []
  run_tac expectEq (rejections "int eq3(void **p, void *const *q) { return p == q; }") []
  run_tac expectEq (rejections "int eq4(void *const *q, void **p) { return q == p; }") []
  run_tac expectEq (retPtp "int f(int *p, const int *q) { return p == q; }") (some ([], [(false, true, true)]))
  run_tac expectEq (retPtp "int f(const int *q, int *p) { return q == p; }") (some ([], [(false, true, false)]))
  run_tac expectEq (retPtp "int f(void **p, void *const *q) { return p == q; }") (some ([], [(false, true, true)]))
  run_tac expectEq (retPtp "int f(void *const *q, void **p) { return q == p; }") (some ([], [(false, true, false)]))
  run_tac expectEq (retPtp "int f(int *p, const int *q) { return p < q; }") (some ([], [(false, true, true)]))
  run_tac expectEq (rejections "int f(int *p, const int *q) { return p < q; }") []
  run_tac expectEq (retPtp "int f(int *const *p, int *restrict *q) { return p != q; }") (some ([], [(false, true, true)]))
  run_tac expectEq (rejections "int f(int *const *p, int *restrict *q) { return p != q; }") []
  -- An object pointer compared with a `void *` converts to the `void *`
  -- (C17 6.5.9p5; lean-c-frontend#494, before which the `void *` converted).
  run_tac expectEq (retPtp "int f(int *p, void *q) { return p == q; }") (some ([(false, false, false)], []))
  -- A conditional's result has both arms' qualifiers (C17 6.5.15p6), so
  -- its arms' conversions add them, and returning it as `int *` is a
  -- discard.
  run_tac expectEq (frontendErrors "int *f(int k, int *p, const int *q) { return k ? p : q; }") ["conv.discards-qualifiers"]
  run_tac expectEq (frontendErrors "int *f(int k, int *p, const int *q) { return k ? q : p; }") ["conv.discards-qualifiers"]
  run_tac expectEq (retPtp "int f(int **p, int *restrict *q) { return p == q; }") (some ([], [(false, true, true)]))
  run_tac expectEq (rejections "int f(int **p, int *restrict *q) { return p == q; }") []
  run_tac expectEq (retPtp "int *f(const int *q) { return (int *)q; }") (some ([], [(true, true, true)]))
  run_tac expectEq (rejections "int *f(const void *p) { return (int *)p; }") []
  run_tac expectEq (rejections "void *f(const int *p) { return (void *)p; }") []
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; void *v; char f(int k) { return *(char *)(v = k ? &gp->c : (void *)&gp->i); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; char f(int k) { return *(char *)(0, k ? (void *)&gp->c : (void *)&gp->i); }") ["slice.expr", "slice.union-addr", "slice.union-addr"]
  -- Refused by slice.union-addr (#279, decision 72); see #435.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g, *gp = &g; void *v; char f(void) { return *(char *)(v = &gp->c); }") ["slice.union-addr"]
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; char f(void) { return ((union u *)(void *)(&g - 0))->c; }") []
  -- Stored through too: not read in place, so only the round trip
  -- through `void *` (`Slice.startsTC`, `Slice.tcIn`) admits it.
  run_tac expectEq (rejections "union u { unsigned i; char c; }; union u g; void f(void) { ((union u *)(void *)(&g - 0))->c = 1; }") []
  run_tac expectEq (rejections "void *getbuf(void); unsigned char f(int i) { return ((unsigned char *)getbuf())[i]; }") []
  run_tac expectEq (rejections "void *f(void **p) { return p[1]; }") []
  run_tac expectEq (rejections "const void *f(const void *p) { return p + 1; }") ["slice.expr"]
  run_tac expectEq (rejections "struct s { _Bool a; }; _Bool *f(struct s *p) { return (_Bool *)p; }") []
  -- In the default GNU dialect, arithmetic on `void *` in an unevaluated
  -- operand is folded away before the slice check (`sizeof(p + 1)` is 8,
  -- the size of a `void *`); under `-std=c17` the frontend refuses it.
  run_tac expectEq (rejections "unsigned long f(void *p) { return sizeof(p + 1); }") []
  run_tac expectSameBody "unsigned long f(void *p) { return sizeof(p + 1); }" "unsigned long f(void *p) { return 8UL; }"
  run_tac expectEq (frontendErrors "unsigned long f(void *p) { return sizeof(p + 1); }") []
  run_tac expectEq (frontendErrors "unsigned long f(void *p) { return sizeof(p + 1); }" ⟨.c17, false⟩) ["expr.pointer-arith"]
  -- Arithmetic on other pointers is still in.
  run_tac expectEq (rejections "char *f(void *p) { return (char *)p + 1; }") []
  trivial

end VerifiedCC.VoidPtrTests
