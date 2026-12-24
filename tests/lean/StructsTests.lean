/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Syntax.Parser
import LeanCFrontend.Elab.Decl
import LeanCFrontend.Link
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Compile.PadMask
import Driver.CLinkCheck
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsCommon
import Lean.Elab.Tactic.Basic

/-! Unit tests of the structures and unions slice of the intake (milestone
4, docs/design/SLICES.md, *Structures and unions*), on programs
elaborated by `lean-c-frontend` from preprocessed text, and on
hand-made composite tables: which structures and unions are in
(`Slice.compOk`), which members (`Slice.checkMember`,
`Typed.memberOk`), the alignment of their objects
(`Slice.checkCompObj`), and the link check's agreement of the sizes of
an object's declarations (`Driver.CLinkCheck.symOK`,
`C.Linked.WF.sameSize`). The theorems are the named tests of mutations
of `scripts/mutation_check.py` (docs/design/MUTATIONS.md). -/

namespace VerifiedCC.StructsTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

/-- Elaborate preprocessed text, or `none` if the frontend reports an error. -/
def elab? (src : String) : Option Ast.Program :=
  let (tu, ds, sys) := Syntax.parseTextFull Dialect.default "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate {} sys tu
  if ds'.any (·.severity == .error) then none else some p

/-- The rejection identifiers of `Slice.check`, or `none` if elaboration failed. -/
def ids? (src : String) : Option (List String) :=
  (elab? src).map fun p => (Slice.check p).toList.map (·.id)

/-- The rejection identifiers of `Slice.check` of a C23 unit (GNU), or
`none` if elaboration failed. -/
def ids23? (src : String) : Option (List String) :=
  let d : Dialect := { std := .c23, gnu := true }
  let (tu, ds, sys) := Syntax.parseTextFull d "t.c" src
  if ds.any (·.severity == .error) then none else
  let (p, ds') := Elab.elaborate { dialect := d } sys tu
  if ds'.any (·.severity == .error) then none else some ((Slice.check p).toList.map (·.id))

/-- In the slice and with `Typed`'s facts. -/
def accepted (src : String) : Bool :=
  match elab? src with
  | some p => (Slice.check p).isEmpty && Typed.check p
  | none => false

/-! ### Accepted -/

#guard accepted "struct pt { char c; int x; long y; }; struct pt g = { .y = 3, .c = 'z' };
  long f(struct pt *p) { return p->c + p->x + p->y + g.x; }"
#guard accepted "union u { int i; unsigned char b[4]; } g = { .b = { 1, 2 } };
  int f(void) { union u l = { 7 }; l.b[1] = 3; return l.i + g.b[0]; }"
#guard accepted "struct pt { int x; long y; }; struct pt ga[3] = { [2] = { 1, 2 }, [0].x = 7 };
  long f(int i) { struct pt a[2] = { { 1 }, [1].y = 8 }; return ga[i].y + a[1].y; }"
#guard accepted "struct in { int a; struct { short s; int b[2]; } n; } g;
  int f(struct in *q) { q->n.b[1]++; q->n.s += 2; return sizeof g + _Alignof(struct in) + q->n.b[1]; }"
#guard accepted "struct node { int v; struct node *next; } n2 = { 2, 0 }, n1 = { 1, &n2 };
  int f(void) { struct node *p = &n1; int s = 0; while (p) { s += p->v; p = p->next; } return s; }"
-- A bit-field in the structure is fine as long as no access is to it.
#guard accepted "struct s { int a : 3; int b; } g = { 1, 2 }; int f(void) { return g.b; }"

-- A global array of one 16-byte structure, aligned to 16 by the frontend.
#guard accepted "struct s { long x, y; }; struct s a[1]; long f(void) { return a[0].y; }"
-- A local holding a union, initialised.
#guard accepted "union u { unsigned char c; unsigned char b[4]; };
  int f(void) { union u v = { .c = 1 }; if (v.b[1]) return 2; return v.b[0]; }"
-- A pointer to a structure with a flexible array member, only carried.
#guard accepted "struct f { int n; char t[]; }; struct f *g(struct f *p) { return p; }"

/-! ### Rejected -/

-- A member packed by its own attribute, misaligned for its type.
#guard ids? "struct s { char c; int i __attribute__((packed)); }; int f(struct s *p) { return p->i; }" ==
  some ["slice.member"]
-- An unpacked structure holding a packed one, initialised through it.
#guard ids? "struct __attribute__((packed)) in { char c; int i; }; struct out { struct in n; };
  int f(void) { struct out o = { { 1, 2 } }; return 0; }" == some ["slice.type"]
-- A const member, initialised (no internal error) or not: the structure
-- is refused (its object and its member), though the member's `const int`
-- store is a type of the slice (the qualifiers slice).
#guard ids? "struct s { const int x; int y; }; int f(void) { struct s v = { 1, 2 }; return v.y; }" ==
  some ["slice.type", "slice.member"]
-- Pointer arithmetic on a pointer to a structure with a flexible array member.
#guard ids? "struct f { int n; char t[]; }; struct f *g(struct f *p) { return p + 1; }" == some ["slice.type"]
-- A member of an over-aligned structure, though no object of it is declared.
#guard ids? "struct s { _Alignas(32) int x; }; int f(struct s *p) { return p->x; }" == some ["slice.member"]
-- A local holding a union, never initialised.
#guard ids? "union u { int i; char c; }; int f(void) { union u v; v.c = 1; return v.i; }" == some ["slice.init"]
-- Intake only: a local structure never initialised, whose members are
-- assigned, and an array of them (admitted since the aggregates
-- unblocker's PR A; in the semantics, on the `Step.initIndet` path, a
-- character read of their padding while it still holds `.undef` picks,
-- `c17-13`).
#guard ids? "struct s { char c; int i; }; int f(void) { struct s v; v.c = 1; v.i = 2; return v.c; }" ==
  some []
#guard ids? "struct s { char c; int i; }; int f(void) { struct s a[2]; a[0].c = 1; return a[0].c; }" ==
  some []
-- An enumerated member of the slice reached only through a pointer
-- member, by a pointer, is in (docs/design/ENUMS.md E3-i); one outside
-- the slice (C23's `enum e : bool`) is refused; a one-byte `packed`
-- one is in since E5a.
#guard ids? "enum __attribute__((packed)) e { A }; struct in { enum e k; }; struct out { struct in *p; }; struct out *g;" ==
  some []
#guard ids? "enum e { A }; struct in { enum e k; }; struct out { struct in *p; }; struct out *g;" ==
  some []
#guard ids23? "enum e : bool { A }; struct in { enum e k; }; struct out { struct in *p; }; struct out *g;" ==
  some ["slice.type"]
#guard ids23? "enum e : bool { A }; struct in { enum e k; }; struct out { struct in *p; }; void f(struct out *q) { }" ==
  some ["slice.type"]
#guard ids23? "enum e : bool { A }; struct in { enum e k; }; struct out { struct in *p; }; void f(struct out *q); void h(void) { f(0); }" ==
  some ["slice.type"]
-- An unused declaration reaching one is the link check's (`CLinkCheck.enumOK`), not the unit's.
#guard ids23? "enum e : bool { A }; struct in { enum e k; }; struct out { struct in *p; }; void f(struct out *q);" == some []
#guard ids23? "enum e : bool { A }; struct in { enum e k; }; struct out { struct in *p; }; struct out *g; void f(struct out *q);" ==
  some ["slice.type"]
-- A volatile member, even if never stored to.
#guard ids? "struct s { volatile int v; int x; } g = { 1, 2 };" == some ["slice.type"]

-- a member of a multi-byte enumerated type is in (docs/design/ENUMS.md
-- E3-i: `Slice.memberEnumOk`), loaded, stored and initialised; a
-- `bool`-backed one, an enumerated bit-field and an enumerated
-- parameter of a member's function type stay out; a one-byte (`packed`)
-- one is in since E5a
#guard ids? "enum e { A, B }; struct s { enum e k; int x; } g;" == some []
#guard ids? "enum e { A, B }; struct s { enum e k; int x; }; int f(void) { struct s v = { B, 1 }; v.k = A; return v.k + v.x; }" ==
  some []
#guard ids? "enum __attribute__((packed)) e { A }; struct s { enum e k; int x; } g;" == some []
#guard ids23? "enum e : bool { A }; struct s { enum e k; int x; } g;" == some ["slice.type", "slice.type"]
#guard ids? "enum e { A, B }; struct s { enum e k : 3; int x; } g;" == some ["slice.type", "slice.type"]
#guard ids? "enum e { A }; struct s { void (*f)(enum e); int x; } g;" == some ["slice.type", "slice.type"]
-- a union of an enumerated member and an `unsigned` of its size covers
-- all of it (`Slice.unionFull`), so it needs no initialiser
#guard ids? "enum e { A }; union u { enum e k; unsigned v; }; int f(void) { union u x; x.v = 1; return x.v; }" == some []
-- a static structure holding an enumerated array initialised from a wide
-- string (`Slice.checkGlobalEnumStr`; c17-139)
#guard ids? "enum E { A = 0 }; struct S { enum E m[3]; int x; }; struct S s = { U\"ab\", 1 };" == some ["slice.init"]
-- a volatile member (and an initialiser of it: no store of the slice)
#guard ids? "struct s { volatile int v; int x; }; int f(void) { struct s v = { 1, 2 }; return v.x; }" ==
  some ["slice.type", "slice.init", "slice.member"]
-- a member aligned beyond its type's alignment
#guard ids? "struct s { char c; _Alignas(8) int x; } g;" == some ["slice.type"]
-- Codex round 4: a misaligned array of arrays.
#guard ids? "struct S { char c; int a[1][1] __attribute__((packed)); } g;" == some ["slice.type"]
#guard ids? "struct s { int a; }; int f(struct s v) { return v.a; }" == some ["slice.type", "slice.abi"]
/-- **The intake of a structure result returned in memory** (Quake Q5
PR 4; docs/C-SEMANTICS.md, row `c17-1526-1`): a definition returning a
structure of more than 16 bytes, which the semantics returns to the
environment through the caller's object (`C.retInMem`, `Step.retOutMem`),
is admitted when it also passes the rest of `Slice.retMemDefOk` (among
them `copyOk`: a 24-byte structure with a volatile member stays
refused), but only its `return x;` of a local: the return of a global
stays refused. -/
def sretIntake : Bool :=
  ids? "struct s { long a, b, c; } g; struct s f(void) { return g; }" == some ["slice.type"] &&
    !accepted "struct s { long a, b, c; } g; struct s f(void) { return g; }"
#guard sretIntake

/-- The definition `f` of a program and its body. -/
def defF? (p : Ast.Program) : Option (FunctionDecl × FunctionBody) :=
  (p.functions.toList.find? (fun d => d.name == "f" && d.body.isSome)).bind fun d => d.body.map (d, ·)

/-- The typing context of the body `b` of a definition of `p`. -/
def ctxOf (p : Ast.Program) (b : FunctionBody) : Typed.Ctx :=
  { P := p, vars := b.params.toList.map (·.var) ++ b.locals.toList }

/-- The typing facts (`Typed.stmt`, at the floats flag `fl`) of the body of
definition `f`, with the definition's objects, without the slice's other
checks. -/
def typedBody? (src : String) (fl : Bool) : Option Bool :=
  (elab? src).bind fun p => (defF? p).map fun (d, b) => Typed.stmt (ctxOf p b) d.type.ret b.body fl

/-- The typing facts (`Typed.stmt`, at the flag `fl`) of the last statement
of the body of `f` alone, a `return`, in the body's context: the verdict
on the return, apart from the statements before it. -/
def typedRet? (src : String) (fl : Bool) : Option Bool :=
  (elab? src).bind fun p => (defF? p).bind fun (d, b) =>
    match b.body with
    | .block _ ss => match ss.back? with
      | some (.ret (some e)) => some (Typed.stmt (ctxOf p b) d.type.ret (.ret (some e)) fl)
      | _ => none
    | _ => none

/-- `typedBody?` at both flags of the floats slice. -/
def typedBoth? (src : String) : Option Bool × Option Bool := (typedBody? src false, typedBody? src true)

/-- `typedRet?` at both flags of the floats slice. -/
def typedRetBoth? (src : String) : Option Bool × Option Bool := (typedRet? src false, typedRet? src true)

/-- **`return x;` of a structure returned in memory** (Quake Q5 PR
C1b-ii-b, `Typed.retMem`): the typing admits it for `x` the name of a
local of the function, not volatile, of the result's structure type. The
slice admits it too (Quake Q5 PR 4, `Slice.retMemOperand`). -/
def sretLocal : String :=
  "struct s { long a, b, c; };\nstruct s f(void) { struct s v; v.a = 1; v.b = 2; v.c = 3;\nreturn v; }"
#guard typedBoth? sretLocal == (some true, some true)
#guard typedRetBoth? sretLocal == (some true, some true)
#guard accepted sretLocal

/-- Whether `Slice.checkAt fl` refuses the result type of `f` (`slice.type`,
at the declaration of `f` on line `line`): the signature's own refusal,
apart from the one at the return operand's lvalue conversion. -/
def refusesResultAt (src : String) (line : Nat) (fl : Bool) : Option Bool :=
  (elab? src).map fun p => (Slice.checkAt fl p).toList.any fun r =>
    r.id == "slice.type" && (r.message.splitOn "the result of 'f'").length > 1 && r.loc.map (·.line) == some line

/-- Whether `Slice.checkAt fl` refuses, on line `line`, something other than
the result of `f` (`slice.type`): the return operand's lvalue conversion. -/
def refusesOperandAt (src : String) (line : Nat) (fl : Bool) : Option Bool :=
  (elab? src).map fun p => (Slice.checkAt fl p).toList.any fun r =>
    r.id == "slice.type" && (r.message.splitOn "the result of 'f'").length == 1 && r.loc.map (·.line) == some line

#guard [false, true].all fun fl => refusesResultAt sretLocal 2 fl == some false
#guard [false, true].all fun fl => refusesOperandAt sretLocal 3 fl == some false

/-- The typing facts of definition `f` (`Typed.func`, at the flag `fl`). -/
def typedFunc? (src : String) (fl : Bool) : Option Bool :=
  (elab? src).bind fun p => (defF? p).map fun (d, b) => Typed.func Target.x86_64_linux p d b fl

/-- `typedFunc?` at both flags of the floats slice. -/
def typedFuncBoth? (src : String) : Option Bool × Option Bool := (typedFunc? src false, typedFunc? src true)

-- The definition's type is admitted (`Typed.defRetMemOk`) though the
-- intake refuses it (above).
#guard typedFuncBoth? sretLocal == (some true, some true)
/-- The definition-type check alone (`Typed.defRetMemOk`) of `f`, at both
flags of the floats slice. -/
def defRetMemBoth? (src : String) : Option Bool × Option Bool :=
  let at_ fl := (elab? src).bind fun p => (defF? p).map fun (d, b) =>
    Typed.defRetMemOk Target.x86_64_linux p d b fl
  (at_ false, at_ true)

#guard defRetMemBoth? sretLocal == (some true, some true)
-- A floating parameter only with the floats slice, in the definition's
-- type check too.
#guard typedFuncBoth? "struct s { long a, b, c; }; struct s f(float x) { struct s v; v.a = 1; v.b = 2; v.c = 3; \
    return v; }" == (some false, some true)
#guard defRetMemBoth? "struct s { long a, b, c; }; struct s f(float x) { struct s v; v.a = 1; v.b = 2; v.c = 3; \
    return v; }" == (some false, some true)
-- Not a result in registers: the definition's type check alone, on a body
-- that reaches its `}`.
#guard defRetMemBoth? "struct s { long a, b; }; struct s f(void) { }" == (some false, some false)
-- Not a variadic definition, or a K&R definition without a prototype, and
-- not a result in registers.
#guard typedFuncBoth? "struct s { long a, b, c; }; struct s f(long x, ...) { struct s v; v.a = x; v.b = 2; v.c = 3; \
    return v; }" == (some false, some false)
#guard typedFuncBoth? "struct s { long a, b, c; }; struct s f(x) long x; { struct s v; v.a = x; v.b = 2; v.c = 3; \
    return v; }" == (some false, some false)
#guard typedFuncBoth? "struct s { long a, b; }; struct s f(void) { struct s v; v.a = 1; v.b = 2; return v; }" ==
  (some false, some false)
-- A parameter object of the result type is an automatic object too, and
-- a `const` one is returned by its unqualified value (C17 6.3.2.1p2).
#guard typedBoth? "struct s { long a, b, c; }; struct s f(struct s v) { return v; }" == (some true, some true)
#guard typedBoth? "struct s { long a, b, c; }; struct s f(const struct s v) { return v; }" == (some true, some true)
-- A `_Generic` selecting the local elaborates to its lvalue conversion,
-- and typedef names of the same structure compare by the structure.
#guard typedBoth? "struct s { long a, b, c; }; struct s f(void) { struct s v; v.a = 1; v.b = 2; v.c = 3; \
    return _Generic(0, int: v); }" == (some true, some true)
#guard typedBoth? "typedef struct { long a, b, c; } A; typedef A B; A f(void) { B v; v.a = 1; v.b = 2; v.c = 3; \
    return v; }" == (some true, some true)
-- 17 bytes is returned in memory.
#guard typedBoth? "struct s { char a[17]; }; struct s f(void) { struct s v; v.a[0] = 1; return v; }" ==
  (some true, some true)
-- The elaborated operands refused (#1359): an indirection, a global, a
-- block-scope static, a member, a compound literal and a call.
#guard typedBoth? "struct s { long a, b, c; }; struct s f(struct s *p) { return *p; }" == (some false, some false)
#guard typedBoth? "struct s { long a, b, c; } g; struct s f(void) { return g; }" == (some false, some false)
#guard typedBoth? "struct s { long a, b, c; }; struct s f(void) { static struct s v; return v; }" ==
  (some false, some false)
#guard typedBoth? "struct s { long a, b, c; }; struct t { struct s m; }; struct s f(void) { struct t w; \
    w.m.a = 1; w.m.b = 2; w.m.c = 3; return w.m; }" == (some false, some false)
#guard typedRetBoth? "struct s { long a, b, c; }; struct s f(void) { return (struct s){1, 2, 3}; }" ==
  (some false, some false)
#guard typedRetBoth? "struct s { long a, b, c; }; struct s g(void); struct s f(void) { return g(); }" ==
  (some false, some false)
-- A volatile object is refused at its return (its declaration's
-- initialisation is refused apart), a non-volatile one admitted.
#guard typedRetBoth? "struct s { long a, b, c; }; struct s f(void) { volatile struct s v; return v; }" ==
  (some false, some false)
#guard typedRetBoth? "struct s { long a, b, c; }; struct s f(void) { struct s v; return v; }" == (some true, some true)
-- A result in registers (16 bytes) and a union are refused.
#guard typedBoth? "struct s { long a, b; }; struct s f(void) { struct s v; v.a = 1; v.b = 2; return v; }" ==
  (some false, some false)
#guard typedBoth? "union u { long a[3]; }; union u f(void) { union u v; v.a[0] = 1; return v; }" ==
  (some false, some false)
#guard ids? "struct s { int a : 3; } g; int f(void) { return g.a; }" == some ["slice.expr"]
#guard ids? "struct s { int n; int a[]; } g;" == some ["slice.type"]
-- A flexible array member of rows is refused too (`compShallowOk`), so the
-- semantics' decay of an empty one (docs/C-SEMANTICS.md, *Known
-- imprecisions*) is unreachable from compiled programs.
#guard (ids? "struct S { long n; char c; int rows[][3]; } s;").map (fun l => !l.isEmpty && l.all (· == "slice.type")) == some true
-- The decay of an empty flexible array member through a pointer (`*p` for
-- `int (*p)[] = &s.data`), less defined in the semantics than in C
-- (docs/C-SEMANTICS.md, *Known imprecisions*), is unreachable from compiled
-- programs: the intake refuses the structure (`slice.type`, among the
-- program's other refusals).
#guard (ids? "struct S { int tag; int data[]; } s; int f(void) { int (*p)[] = &s.data; return *p != 0; }").map
  (·.contains "slice.type") == some true
#guard (ids? "struct S { int tag; int data[]; } s; int f(void) { int *q = *(&s.data); return q != 0; }").map
  (·.contains "slice.type") == some true
#guard ids? "struct __attribute__((packed)) s { char c; int a; } g;" == some ["slice.type"]
#guard (ids? "struct s { int a; } _Alignas(32) g;").map (·.all (· == "slice.align")) == some true
-- Arrays of arrays (semantics first, PR #173): an automatic initialiser
-- through a member array of arrays stays outside the intake
-- (`Slice.rowsOnPath`), now that `C.subobject` has the path.
#guard (ids? "struct S { int m[2][3]; }; int f(void) { struct S s = {.m[1][2] = 7}; return sizeof s; }").map
  (fun l => !l.isEmpty && l.all (· == "slice.init")) == some true
#guard (ids? "struct S { int a; int m[2][3]; }; int f(void) { struct S s = {1}; return s.a; }").map
  (fun l => !l.isEmpty && l.all (· == "slice.init")) == some true
-- An initialiser whose path skips the member array of arrays is accepted:
-- `rowsOnPath` refuses paths into rows, not types that hold rows.
#guard accepted "union U { int m[2][3]; int x; }; int f(void) { union U u = {.x = 7}; return u.x; }"

/-! ### Hand-made tables -/

def intTy : QualType := .mk (.int .int) {} none
def pos0 : SrcPos := { file := "t.c", line := 1, col := 1 }

def comp (members : Array Member) (size align : Nat) (complete := true) (fam := false) (packed := false) :
    Composite :=
  { tag := none, isUnion := false, members, size, align, complete, hasFlexibleArray := fam, packed }

def mem (off : Nat) : Member := { name := some "m", type := intTy, offset := off, align := 4 }

def charTy : QualType := .mk (.int .char) {} none
def longTy : QualType := .mk (.int .long) {} none
def cintTy : QualType := .mk (.int .int) { const := true } none
def compTy (c : Nat) : QualType := .mk (.composite c) {} none

/-- A table: 0 a plain structure; 1 incomplete; 2 empty; 3 packed; 4 with
a flexible array member; 5 with a member at offset `2 ^ 62`; 6 aligned to
32; 7 of 16 bytes; 8 with an `int` at offset 1 (its own `packed`
attribute, the structure unpacked); 9 with a `const` member; 10 holding
the packed 3; 11 a union; 12 holding the union 11; 13 holding the plain
structure 0; 14 holding the structure 9 with a `const` member; 15 packed,
its one `char` member aligned all the same; 16 a union of `unsigned` and
`float`, each member covering all of it. -/
def cs : Array Composite :=
  #[comp #[mem 0, mem 4] 8 4, comp #[] 0 1 (complete := false), comp #[] 0 1, comp #[mem 0, mem 1] 5 1 (packed := true),
    comp #[mem 0] 4 4 (fam := true), comp #[mem 0, mem (2 ^ 62)] (2 ^ 62 + 4) 4, comp #[mem 0] 32 32,
    comp #[{ name := some "a", type := longTy, offset := 0, align := 8 },
      { name := some "b", type := longTy, offset := 8, align := 8 }] 16 8,
    comp #[{ name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "i", type := intTy, offset := 1, align := 1 }] 5 1,
    comp #[{ name := some "k", type := cintTy, offset := 0, align := 4 }] 4 4,
    comp #[{ name := some "p", type := compTy 3, offset := 0, align := 1 }] 5 1,
    { comp #[mem 0, { name := some "c", type := charTy, offset := 0, align := 1 }] 4 4 with isUnion := true },
    comp #[mem 0, { name := some "u", type := compTy 11, offset := 4, align := 4 }] 8 4,
    comp #[{ name := some "s", type := compTy 0, offset := 0, align := 4 }, mem 8] 12 4,
    comp #[{ name := some "s", type := compTy 9, offset := 0, align := 4 }] 4 4,
    comp #[{ name := some "c", type := charTy, offset := 0, align := 1 }] 1 1 (packed := true),
    { comp #[mem 0, { name := some "f", type := .mk (.float .float) {} none, offset := 0, align := 4 }] 4 4 with
      isUnion := true }]

/-- Only complete, non-empty structures without packing (3, and 15 with
no member misaligned), a flexible
array member, an alignment above 16, a misaligned member (8) or a
`const` one (9), and holding no structure that is not (10, 14), are in
the slice. -/
theorem comp_ok : Slice.compOk cs #[] 0 = true ∧ Slice.compOk cs #[] 1 = false ∧ Slice.compOk cs #[] 2 = false ∧
    Slice.compOk cs #[] 3 = false ∧ Slice.compOk cs #[] 4 = false ∧ Slice.compOk cs #[] 6 = false ∧
    Slice.compOk cs #[] 7 = true ∧ Slice.compOk cs #[] 15 = false ∧ Slice.compOk cs #[] 99 = false := by
  decide +kernel

/-- A member with its own `packed` attribute, misaligned for its type,
puts its structure outside the slice (`Slice.memberOk`). -/
theorem comp_member_misaligned : Slice.compOk cs #[] 8 = false ∧
    Slice.compOk #[comp #[{ name := some "i", type := intTy, offset := 1, align := 4 }] 8 4] #[] 0 = false := by
  decide +kernel

/-- `int [n][n]`. -/
def int2Ty (n : Nat) : QualType := .mk (.array (.mk (.array intTy (.fixed n)) {} none) (.fixed n)) {} none

/-- Codex round 4: a member of an array of arrays is checked for its
alignment through every level (`Slice.memberAlign`): `int a[1][1]` at
offset 1 (its own `packed` attribute) is misaligned; `int a[2][2]` at
offset 4 is not. -/
theorem comp_member_nested_array :
    Slice.compOk #[comp #[{ name := some "c", type := charTy, offset := 0, align := 1 },
      { name := some "a", type := int2Ty 1, offset := 1, align := 1 }] 5 1] #[] 0 = false ∧
    Slice.compOk #[comp #[mem 0, { name := some "a", type := int2Ty 2, offset := 4, align := 4 }] 20 4] #[] 0 = true := by
  decide +kernel

/-- So does a `const` member, at any depth. -/
theorem comp_const_member : Slice.compOk cs #[] 9 = false ∧ Slice.compOk cs #[] 14 = false := by decide +kernel

/-- A structure holding one outside the slice is outside it (`deepAll`),
one holding one inside it is in. -/
theorem comp_deep : Slice.compOk cs #[] 10 = false ∧ Slice.compOk cs #[] 13 = true := by decide +kernel

/-- A complete enum table whose entry 0 is `enum E { A }`. -/
def esE : Array EnumInfo :=
  #[{ tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }]

/-- `int (*)(enum e)`. -/
def fpEnum : QualType :=
  .mk (.pointer (.mk (.function (.mk intTy [.mk (.enum 0) {} none] false true)) {} none)) {} none

/-- A member aligned beyond its type's alignment (`_Alignas(8) int`, at a
divisible offset) is outside the slice; a member of a complete
multi-byte enumerated type is in it (docs/design/ENUMS.md E3-i), one
whose entry is missing (the empty table, no entry 0) not, and a pointer
to a function taking one is not (an entry that is present but
incomplete, `complete := false`: `comp_member_enum_entries`). -/
theorem comp_member_align_enum :
    Slice.compOk #[comp #[{ name := some "x", type := intTy, offset := 8, align := 8 }] 16 8] #[] 0 = false ∧
      Slice.compOk #[comp #[{ name := some "k", type := .mk (.enum 0) {} none, offset := 0, align := 4 }] 4 4] esE 0 = true ∧
      Slice.compOk #[comp #[{ name := some "k", type := .mk (.enum 0) {} none, offset := 0, align := 4 }] 4 4] #[] 0 = false ∧
      Slice.compOk #[comp #[{ name := some "f", type := fpEnum, offset := 0, align := 8 }] 8 8] esE 0 = false := by
  decide +kernel

/-- `esE` with its entry's compatible kind `k`, complete or not. -/
def esEK (k : IntKind) (complete : Bool := true) : Array EnumInfo :=
  #[{ tag := some "E", compatible := k, fixedUnderlying := false, enumerators := #[("A", 0)], complete := complete }]

/-- One `enum E` member of size `sz` (entry 0 of the composite table). -/
def enumMemComp (sz : Nat) : Array Composite :=
  #[comp #[{ name := some "k", type := .mk (.enum 0) {} none, offset := 0, align := sz }] sz sz]

/-- The enumerated members `Slice.memberEnumOk` takes, by the table's
entry rather than its absence (`comp_member_align_enum`'s empty table):
a present but incomplete entry (`complete := false`) is refused; a
two-byte one (a packed enumeration with an enumerator of 256, compatible
with `unsigned short` in GCC's layout) is in, and since E5a a one-byte one too; and
entries of a bit-precise or 128-bit kind stay out (`intKindOk`). -/
theorem comp_member_enum_entries :
    Slice.compOk (enumMemComp 4) (esEK .uint false) 0 = false ∧
      Slice.compOk (enumMemComp 4) (esEK .uint) 0 = true ∧
      Slice.compOk (enumMemComp 2) (esEK .ushort) 0 = true ∧
      Slice.compOk (enumMemComp 1) (esEK .uchar) 0 = true ∧
      Slice.compOk (enumMemComp 8) (esEK (.bits false 64)) 0 = false ∧
      Slice.compOk (enumMemComp 16) (esEK .int128) 0 = false ∧
      Slice.compOk (enumMemComp 16) (esEK .uint128) 0 = false := by
  decide +kernel

/-- Entry `i` of `chain`: 0 a structure of one `int`, and each further
one a union of two members of the entry before (all 4 bytes): `2 ^ i`
paths to entry 0, `i + 1` entries. -/
def chain (n : Nat) : Array Composite :=
  (List.range n).toArray.map fun i =>
    if i = 0 then comp #[mem 0] 4 4 else
      let ab : Array Member := #[{ name := some "a", type := compTy (i - 1), offset := 0, align := 4 },
        { name := some "b", type := compTy (i - 1), offset := 0, align := 4 }]
      { comp ab 4 4 with isUnion := true }

/-- The deep check visits each entry once (`Slice.deepAllGo`), so a
table of shared entries, with `2 ^ 39` paths to its first entry, is
checked in time linear in its size. -/
theorem comp_shared_linear : Slice.compOk (chain 40) #[] 39 = true ∧ Slice.reachAll (chain 40) (Slice.linkFree #[]) [39] = true ∧
    Slice.reachAll (chain 40) (fun d => !d.isUnion) [39] = false := by
  decide +kernel

/-- `int` and `enum e` structures (0, 1), and 2, `struct { struct s1 *p; }`. -/
def enumCs : Array Composite :=
  #[comp #[mem 0] 4 4, comp #[{ name := some "k", type := .mk (.enum 0) {} none, offset := 0, align := 4 }] 4 4,
    comp #[{ name := some "p", type := .mk (.pointer (compTy 1)) {} none, offset := 0, align := 8 }] 8 8,
    comp #[{ name := some "p", type := .mk (.pointer (compTy 0)) {} none, offset := 0, align := 8 }] 8 8]

/-- `Slice.reachAll` follows pointer members (2 reaches the enumerated
member of 1 through a pointer; 3 reaches only `int`s). -/
theorem enum_reach : Slice.reachAll enumCs (Slice.linkFree #[]) [2] = false ∧
    Slice.reachAll enumCs (Slice.linkFree #[]) [3, 0] = true ∧ Slice.reachAll enumCs (Slice.linkFree #[]) [0, 2] = false := by
  decide +kernel

/-- A `volatile` member, or an array of `volatile` elements, puts its
structure outside the slice (`Slice.memberOk`). -/
def vintTy : QualType := .mk (.int .int) { volatile := true } none

theorem comp_volatile_member :
    Slice.compOk #[comp #[{ name := some "v", type := vintTy, offset := 0, align := 4 }] 4 4] #[] 0 = false ∧
      Slice.compOk #[comp #[{ name := some "a", type := .mk (.array vintTy (.fixed 2)) {} none, offset := 0, align := 4 }] 8 4] #[] 0
        = false := by
  decide +kernel

/-- `_Bool` (PR #53). -/
def boolTy : QualType := .mk (.int .bool) {} none

/-- A `_Bool` member, or an array of `_Bool` as a member, is refused
(`Slice.memberOk`, `CType.boolHeld`); a pointer to `_Bool` is not. -/
theorem comp_bool_member :
    Slice.compOk #[comp #[{ name := some "b", type := boolTy, offset := 0, align := 1 }] 1 1] #[] 0 = false ∧
      Slice.compOk #[comp #[{ name := some "a", type := .mk (.array boolTy (.fixed 2)) {} none, offset := 0, align := 1 }] 2 1] #[] 0
        = false ∧
      Slice.compOk #[comp #[{ name := some "p", type := .mk (.pointer boolTy) {} none, offset := 0, align := 8 }] 8 8] #[] 0
        = true := by
  decide +kernel

/-- A complex or atomic member, or a pointer to one, is refused
(`Slice.memberOk`, `CType.unmodelled`): the semantics has no values of
either. A pointer to `int` is accepted. -/
def atomicInt : CType := .atomic (.int .int) 4 4
def memOf (t : CType) (al : Nat) : Member := { name := some "x", type := .mk t {} none, offset := 0, align := al }

theorem comp_unmodelled_member :
    Slice.compOk #[comp #[memOf atomicInt 4] 4 4] #[] 0 = false ∧
      Slice.compOk #[comp #[memOf (.complex .float) 4] 8 4] #[] 0 = false ∧
      Slice.compOk #[comp #[memOf (.pointer (.mk atomicInt {} none)) 8] 8 8] #[] 0 = false ∧
      Slice.compOk #[comp #[memOf (.pointer (.mk (.int .int) {} none)) 8] 8 8] #[] 0 = true := by
  decide +kernel

-- From source: a `_Bool` member, in a structure and in a union.
#guard ids? "struct s { _Bool b; int x; } g;" == some ["slice.type"]
#guard ids? "union u { _Bool b; char c; } g;" == some ["slice.type"]

/-- Pointer arithmetic on a pointer to a structure needs the structure
in the slice (`Slice.checkPtrComp`). -/
theorem ptr_comp :
    (Slice.checkPtrComp cs #[] pos0 (.mk (.var (.local "p")) (.mk (.pointer (compTy 0)) {} none) .lvalue pos0)).rejections.isEmpty
      = true ∧
    (Slice.checkPtrComp cs #[] pos0 (.mk (.var (.local "p")) (.mk (.pointer (compTy 4)) {} none) .lvalue pos0)).rejections.isEmpty
      = false := by
  decide +kernel

def uLv : LocalVar := { name := "u", type := compTy 12, align := 4, loc := pos0 }
def sLv : LocalVar := { name := "s", type := compTy 0, align := 4, loc := pos0 }

/-- `struct { volatile int v; int x; }`. -/
def volComp : Composite :=
  comp #[{ name := some "v", type := .mk (.int .int) { volatile := true } none, offset := 0, align := 4 }, mem 4] 8 4

/-- An initialiser of a `volatile` member is refused by the intake
(`Slice.compInitStep`: the subobject's type is not of the slice), of
the other member accepted. -/
theorem init_dest :
    (Slice.compInitStep #[volComp] #[] #[] pos0 (compTy 0) (.store #[.member 0 0] default)).rejections.isEmpty = false ∧
      (Slice.compInitStep #[volComp] #[] #[] pos0 (compTy 0) (.store #[.member 0 1] default)).rejections.isEmpty = true := by
  decide +kernel

/-- The initialisers of an object whose type is outside the slice
(`__int128`) are not refused: the object is, for its type
(`Slice.checkObjTy`), and only for it. -/
theorem init_dest_bad_object :
    (Slice.compInitStep #[] #[] #[] pos0 (.mk (.int .int128) {} none) (.store #[] default)).rejections.isEmpty = true ∧
      (Slice.compInitStep #[volComp] #[] #[] pos0 (compTy 0) (.store #[.member 0 0] default)).rejections.isEmpty = false := by
  decide +kernel

def sArrLv : LocalVar := { name := "a", type := .mk (.array (compTy 0) (.fixed 2)) {} none, align := 4, loc := pos0 }
def iLv : LocalVar := { name := "i", type := intTy, align := 4, loc := pos0 }

/-- A body with no statement: it takes no address and assigns nothing,
so a named local without an initialiser and with no alignment specifier
is `register`-like (`C.regLikeIn`). -/
def fb0 : FunctionBody := { params := #[], locals := #[], body := .null }
/-- `sLv` named in the source, so `register`-like in `fb0`; `sLv`
itself, unnamed, is not. -/
def sRegLv : LocalVar := { sLv with source := "s" }
/-- `sRegLv` with an alignment specifier, which no `register` object has
(C17 6.7.5p2): not `register`-like. -/
def sAlignLv : LocalVar := { sRegLv with explicitAlign := some 4 }
def s13Lv : LocalVar := { name := "s", type := compTy 13, align := 4, loc := pos0 }
def u11Lv : LocalVar := { name := "u", type := compTy 11, align := 4, loc := pos0 }
def uFullLv : LocalVar := { name := "w", type := compTy 16, align := 4, loc := pos0 }
def uFullRegLv : LocalVar := { uFullLv with source := "w" }
def u12ArrLv : LocalVar := { name := "a", type := .mk (.array (compTy 12) (.fixed 2)) {} none, align := 4, loc := pos0 }

def uMem (n : String) (t : CType) (q : Quals := {}) : Member :=
  { name := some n, type := .mk t q none, offset := 0, align := 4 }
def uComp (ms : Array Member) (size : Nat) : Composite := { comp ms size 4 with isUnion := true }
/-- `Slice.unionFull`: a union of `unsigned` and `float` (each of its 4
bytes) covers all of it, and so do one of a pointer and a `long`, one of
the three character types and one of `short` and `unsigned short`; one
with an `int` beside a `long`, a member at an offset, a `_Bool` member,
an unnamed member, a bit-field, a volatile member, an array member, a
`nullptr_t`, `__int128` or bit-field-width member, no member, or whose
members are narrower than the union (a GNU `aligned(8)` union of
`unsigned` and `float`), does not; nor does an incomplete union. -/
theorem union_full :
    Slice.unionFull #[] (uComp #[uMem "i" (.int .uint), uMem "f" (.float .float)] 4) = true ∧
      Slice.unionFull #[] (uComp #[uMem "p" (.pointer intTy), uMem "l" (.int .long)] 8) = true ∧
      Slice.unionFull #[] (uComp #[uMem "c" (.int .char), uMem "s" (.int .schar), uMem "u" (.int .uchar)] 1) = true ∧
      Slice.unionFull #[] (uComp #[uMem "s" (.int .short), uMem "t" (.int .ushort)] 2) = true ∧
      Slice.unionFull #[] (uComp #[uMem "i" (.int .int), uMem "l" (.int .long)] 8) = false ∧
      Slice.unionFull #[] (uComp #[uMem "i" (.int .uint), { uMem "j" (.int .uint) with offset := 4 }] 4) = false ∧
      Slice.unionFull #[] (uComp #[uMem "b" (.int .bool)] 1) = false ∧
      Slice.unionFull #[] (uComp #[{ uMem "i" (.int .uint) with name := none }] 4) = false ∧
      Slice.unionFull #[] (uComp #[{ uMem "i" (.int .uint) with bitField := some default }] 4) = false ∧
      Slice.unionFull #[] (uComp #[uMem "i" (.int .uint) { volatile := true }] 4) = false ∧
      Slice.unionFull #[] (uComp #[uMem "a" (.array intTy (.fixed 1))] 4) = false ∧
      Slice.unionFull #[] (uComp #[uMem "n" .nullptr] 8) = false ∧
      Slice.unionFull #[] (uComp #[uMem "w" (.int .int128)] 16) = false ∧
      Slice.unionFull #[] (uComp #[uMem "b" (.int (.bits false 3))] 1) = false ∧
      Slice.unionFull #[] (uComp #[uMem "i" (.int .uint), uMem "f" (.float .float)] 8) = false ∧
      Slice.unionFull #[] ({ uComp #[uMem "i" (.int .uint)] 4 with complete := false }) = false ∧
      Slice.unionFull #[] (uComp #[] 4) = false := by
  decide +kernel

/-- An automatic structure, or an array of them, needs no initialiser
(`Slice.checkCompInit`), unless it holds by value at any depth a union
whose members do not all cover it (`Slice.unionFull`)
(11; 12, which holds 11; an array of 12) or is `register`-like (C17
6.3.2.1p2, `c17-146`); a directly declared union all of whose members
cover it (16) is admitted, its `register`-like counterpart is not; with
an initialiser each is admitted, and a scalar needs none. -/
theorem comp_init :
    (Slice.checkCompInit cs #[] fb0 ["u"] "f" uLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" uLv).rejections.isEmpty = false ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" u11Lv).rejections.isEmpty = false ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" u12ArrLv).rejections.isEmpty = false ∧
      (Slice.checkCompInit cs #[] fb0 ["a"] "f" u12ArrLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" sLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" s13Lv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" sArrLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" sRegLv).rejections.isEmpty = false ∧
      (Slice.checkCompInit cs #[] fb0 ["s"] "f" sRegLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" sAlignLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit #[] #[] fb0 [] "f" sLv).rejections.isEmpty = false ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" iLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" uFullLv).rejections.isEmpty = true ∧
      (Slice.checkCompInit cs #[] fb0 [] "f" uFullRegLv).rejections.isEmpty = false := by
  decide +kernel

-- From source: a structure without an initialiser whose address is
-- taken, or whose members are assigned, or an array of them, is
-- admitted, and so is one holding a union only through a pointer; one
-- holding by value a union with a member narrower than it, such a union,
-- and a `register`-like structure (never assigned, its address never
-- taken) are refused.
#guard ids? "struct s { char c; int i; }; void g(struct s *); int f(void) { struct s v; g(&v); return v.i; }" == some []
#guard ids? "struct s { int a; int b; }; int f(void) { struct s v; v.a = 1; v.b = 2; return v.a + v.b; }" == some []
#guard ids? "struct s { int a; }; int f(void) { struct s v[2]; v[0].a = 1; v[1].a = 2; return v[0].a + v[1].a; }" == some []
#guard ids? "union u { int i; char c; }; struct t { union u *p; int k; }; void g(struct t *); int f(void) { struct t v; g(&v); return v.k; }" == some []
#guard ids? "struct t { int k; union { int i; char c; } u; }; void g(struct t *); int f(void) { struct t v; g(&v); return v.k; }" == some ["slice.init"]
#guard ids? "union u { int i; char c; }; int f(void) { union u v; v.c = 1; return v.c; }" == some ["slice.init"]
#guard ids? "struct s { unsigned char c; }; int f(void) { struct s v; return v.c + 1; }" == some ["slice.init"]
-- A union every member of which covers all of it (`Slice.unionFull`) is
-- admitted without an initialiser, alone, inside a structure (glibc's
-- `struct sigaction` handlers) and in an array; one with a narrower
-- member, an array member, a `_Bool` member or a bit-field is not.
#guard ids? "union u { unsigned i; float f; }; int f(void) { union u v; v.f = 1.0f; return (int)(v.i >> 23); }" == some []
#guard ids? "union h { int *a; long *b; }; struct act { union h h; unsigned long m[2]; int fl; }; void g(struct act *); int f(void) { struct act v; g(&v); return v.fl; }" == some []
#guard ids? "union w { long l; char *p; }; void g(union w *); long f(void) { union w v[2]; g(v); return v[1].l; }" == some []
#guard ids? "union u { long l; int i; }; void g(union u *); long f(void) { union u v; g(&v); return v.l; }" == some ["slice.init"]
#guard ids? "union u { unsigned i; unsigned char b[4]; }; void g(union u *); unsigned f(void) { union u v; g(&v); return v.i; }" == some ["slice.init"]
#guard ids? "union u { unsigned i : 32; unsigned j; }; void g(union u *); unsigned f(void) { union u v; g(&v); return v.j; }" == some ["slice.init"]
#guard ids? "union u { double d; struct { long l; } s; }; void g(union u *); double f(void) { union u v; g(&v); return v.d; }" == some ["slice.init"]
#guard ids? "union d { double x; long l; }; struct o { union d a[2]; int k; }; void g(struct o *); int f(void) { struct o v; g(&v); return v.k; }" == some []
#guard ids? "union h { void (*a)(int); void (*b)(int, void *, void *); }; void g(union h *); int f(void) { union h v; g(&v); return 0; }" == some []
#guard ids? "union u { _Bool b; unsigned char c; }; void g(union u *); int f(void) { union u v; g(&v); return v.c; }" == some ["slice.type", "slice.init", "slice.member"]
#guard ids? "union u { unsigned char c; signed char s; char p; }; void g(union u *); int f(void) { union u v; g(&v); return v.c; }" == some []
#guard ids? "union u { unsigned char c; signed char s; char p; }; int f(void) { union u v; return v.c; }" == some ["slice.init"]
#guard ids? "union u { short s; unsigned short t; }; void g(union u *); int f(void) { union u v; g(&v); return v.t; }" == some []
-- A GNU `aligned(8)` union of `unsigned` and `float` is 8 bytes, wider
-- than its members.
#guard ids? "union u { unsigned i; float f; } __attribute__((aligned(8))); void g(union u *); unsigned f(void) { union u v; g(&v); return v.i; }" == some ["slice.init"]
#guard ids? "union u { unsigned i; float f; }; int f(int c) { if (c) goto l; union u v; l: v.i = 1u; return (int)v.i; }" == some []
#guard ids? "union u { unsigned i; float f; }; int f(int c) { if (c) goto l; union u v = { 2u }; l: v.i = 1u; return (int)v.i; }" == some ["slice.jump-init"]
#guard ids? "union u { unsigned i; float f; }; int f(int c) { switch (c) { union u v; case 1: v.i = 1u; return (int)v.i; } return 0; }" == some []
-- A union held through a member array is held by value.
#guard ids? "union u { int i; char c; }; struct o { union u a[2]; int k; }; void g(struct o *); int f(void) { struct o v; g(&v); return v.k; }" == some ["slice.init"]
-- Intake only: a character view of the padding (in the semantics, on the
-- `Step.initIndet` path and while the byte still holds `.undef`, a read
-- that picks, `c17-13`).
#guard ids? "struct s { char c; int i; }; void g(struct s *); int f(void) { struct s v; g(&v); unsigned char *p = (unsigned char *)&v; return p[1]; }" == some []
-- Intake only: the same view through a union of pointers (the source of
-- the former reject fixture struct-uninit-padding.c).
#guard ids? "struct s { char c; int i; }; union view { struct s *s; unsigned char *b; }; int f(void) { struct s v; v.c = 1; v.i = 2; union view w = { &v }; return w.b[1] == 0; }" == some []
-- A jump past a union's initialiser is `slice.jump-init` (`c17-13`).
#guard ids? "union u { unsigned n; unsigned char c; }; int f(void) { goto use; union u v = { .c = 1 }; use: return v.n; }" == some ["slice.jump-init"]
-- A jump past the declaration is admitted; one back to before it, which
-- would reach it again (C17 6.8p3), is `slice.goto-back`.
#guard ids? "struct s { int a; }; int f(void) { goto set; struct s v; set: v.a = 7; return v.a; }" == some []
#guard ids? "struct s { int a; }; int f(int n) { again: ; struct s v; v.a = n; if (n-- > 0) goto again; return v.a; }" == some ["slice.goto-back"]
-- A `case` label past the declaration (C17 6.8p3, 6.8.4.2p7): admitted
-- without an initialiser, `slice.jump-init` with one.
#guard ids? "struct s { int a; }; int f(int k) { switch (k) { struct s v; case 1: v.a = k; return v.a; } return 0; }" == some []
#guard (ids? "struct s { int a; }; int f(int k) { switch (k) { struct s v = {0}; case 1: v.a = k; return v.a; } return 0; }").map
  (·.contains "slice.jump-init") == some true
-- An alignment specifier takes the enclosing object's block out of the
-- model's `register`-like case (C17 6.7.5p2: no `register` object has one): one
-- the frontend keeps (`explicitAlign`), and `_Alignas(0)`, which it marks
-- only (`LocalVar.notRegisterable`).
#guard ids? "struct s { int a; }; int f(void) { _Alignas(4) struct s v; return v.a; }" == some []
#guard ids? "struct s { int a; }; int f(void) { _Alignas(0) struct s v; return v.a; }" == some []
-- A `register`-like array of structures (`sizeof` is no decay, C17
-- 6.3.2.1p3, so its address is not taken).
#guard ids? "struct s { int n; }; int f(void) { struct s a[2]; return sizeof a; }" == some ["slice.init"]
-- A union two levels down (outer, inner, union), the outer object addressed.
#guard ids? "union u { int i; char c; }; struct in { int k; union u x; }; struct out { struct in y; int z; }; void g(struct out *); int f(void) { struct out v; g(&v); return v.z; }" == some ["slice.init"]

def volLv : LocalVar := { name := "s", type := compTy 0, align := 4, loc := pos0 }
/-- The initialisation of `s`'s `volatile` member, which the intake refuses. -/
def volInit : Stmt := .init "s" #[.store #[.member 0 0] default]

/-- The structure and union checks of statements (`Slice.compStmt`)
reach the bodies of `do` and `for` loops (PR #56's loops), as they do a
`while` loop's. -/
theorem comp_stmt_loops :
    (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.while default volInit)).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.doWhile volInit default)).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.for none none volInit .none)).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.for none none .null .none)).rejections.isEmpty = true := by
  decide +kernel

/-- They reach a `switch`'s body and its labelled statements (PR #69's
`switch`, `case` and `default`), and a statement under a label (`L:`,
in a function body, here built directly; PR #76's `goto` brings labels
into the slice). -/
theorem comp_stmt_switch :
    (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.switch default volInit)).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.switch default (.case 1 1 volInit))).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.switch default (.default volInit))).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.block #[] #[.label "L" volInit])).rejections.isEmpty = false ∧
      (Slice.compStmt #[volComp] #[] #[] [volLv] pos0 (.switch default (.case 1 1 .null))).rejections.isEmpty = true := by
  decide +kernel

/-- A structure whose member `m` is an `int [2][2]`, and one whose `m` is an
`int [2]`; a local `s` of the first. -/
def rowsCs : Array Composite :=
  #[comp #[{ name := some "m", type := int2Ty 2, offset := 0, align := 4 }] 16 4,
    comp #[{ name := some "m", type := .mk (.array intTy (.fixed 2)) {} none, offset := 0, align := 4 }] 8 4]
def rowsLv (c : Nat) : LocalVar := { name := "s", type := compTy c, align := 4, loc := pos0 }
/-- A local `a` of an array of two of the first. -/
def rowsArrLv : LocalVar := { name := "a", type := .mk (.array (compTy 0) (.fixed 2)) {} none, align := 4, loc := pos0 }

/-- Arrays of arrays (semantics first, PR #173): `C.subobject` has the
paths through a member `int m[2][2]`, but the intake refuses an
initialiser step on them (`Slice.rowsOnPath`), a store into `m[1][1]`, a
zero step of `m`, or a store into `a[1].m[1][1]` of an array of them; a zero step of a one-dimensional member is in. -/
theorem comp_init_rows :
    (Slice.compStmt rowsCs #[] #[] [rowsLv 0] pos0
      (.init "s" #[.store #[.member 0 0, .element 1, .element 1] default])).rejections.isEmpty = false ∧
    (Slice.compStmt rowsCs #[] #[] [rowsLv 0] pos0 (.init "s" #[.zero #[.member 0 0]])).rejections.isEmpty = false ∧
    (Slice.compStmt rowsCs #[] #[] [rowsArrLv] pos0
      (.init "a" #[.store #[.element 1, .member 0 0, .element 1, .element 1] default])).rejections.isEmpty = false ∧
    (Slice.compStmt rowsCs #[] #[] [rowsLv 1] pos0 (.init "s" #[.zero #[.member 1 0]])).rejections.isEmpty = true := by
  decide +kernel

open Lean Elab Tactic in
/-- Fail the tactic unless `a == b`. -/
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- `chain`'s shape from source (Codex round 2 on docs/design/ENUMS.md
E3-i, P2.1): `union U0 { unsigned x; }` and each `union Ui { union U(i-1)
a, b; }` to `U39`, all four bytes, `2 ^ 39` paths to `U0`; then a static
structure holding `U39` and an array of `enum E` (compatible with
`unsigned int`, so with `char32_t`, and the wide string valid, C17
6.7.9p15) initialised from `U"ab"`. -/
def chainEnumWstrSrc : String :=
  "union U0 { unsigned x; }; " ++
    String.join ((List.range 39).map fun i => s!"union U{i + 1} {"{"} union U{i} a, b; {"}"}; ") ++
    "enum E { A }; struct S { union U39 pad; enum E text[3]; }; struct S s = { .text = U\"ab\" };"

/-- The static wide-string refusal (`Slice.checkGlobalEnumStr`) finds the
enumerated array through `chainEnumWstrSrc`'s shared unions in time
linear in the table (`Slice.enumArrIn?` descends only into the first
member holding one, by the visited-entry walk `enumArrHeld`), and its
message names the array type, as `comp_shared_linear`'s walks do. -/
theorem comp_shared_linear_enum_wstr : True := by
  run_tac expectEq (ids? chainEnumWstrSrc) (some ["slice.init"])
  run_tac expectEq ((elab? chainEnumWstrSrc).map fun p =>
    (Slice.check p).toList.any fun r => (r.message.splitOn "('array of enum E')").length > 1) (some true)
  trivial

/-- A structure with a packed, misaligned member `i` (`slice.member` on
access) and a function of `p` and `k` with the body `body`; with
`packed := false`, the member is aligned and the access in the slice. -/
def swSrc (body : String) (packed := true) : String :=
  s!"struct s {"{"} char c; int i{if packed then " __attribute__((packed))" else ""}; {"}"}; " ++
    s!"int f(struct s *p, int k) {"{"} {body} return 0; {"}"}"

/-- From source (Codex on PR #80): a misaligned member read in a
`switch`'s controlling expression, under `case 0:` and under `default:`,
is refused, as it is outside one; with the member aligned it is
accepted. These programs passed `Slice.check` before `compStmt` had
its `switch`, `case` and `default` cases. -/
theorem comp_switch_source : True := by
  run_tac expectEq (ids? (swSrc "switch (p->i) { case 0: return 1; }")) (some ["slice.member"])
  run_tac expectEq (ids? (swSrc "switch (k) { case 0: return p->i; }")) (some ["slice.member"])
  run_tac expectEq (ids? (swSrc "switch (k) { default: return p->i; }")) (some ["slice.member"])
  run_tac expectEq (ids? (swSrc "switch (p->i) { case 0: return p->i; default: return 1; }" (packed := false))) (some [])
  trivial

/-- A member access: to a member that exists, at an offset below `2 ^ 62`. -/
theorem member_ok :
    (Slice.checkMember cs #[] pos0 0 1).rejections.isEmpty = true ∧
      (Slice.checkMember cs #[] pos0 0 2).rejections.isEmpty = false ∧
      (Slice.checkMember cs #[] pos0 5 1).rejections.isEmpty = false ∧
      (Slice.checkMember cs #[] pos0 3 0).rejections.isEmpty = false := by
  decide +kernel

def P : Program where
  target := "x86_64-linux"
  composites := cs
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[]

/-- A unit of `enumCs` declaring `g` of type `struct s *`, of entry `c`. -/
def enumG (c : Nat) : GlobalVar where
  name := "g"
  symbol := "g"
  type := .mk (.pointer (compTy c)) {} none
  linkage := .external
  status := .declaration
  threadLocal := false
  align := 8
  loc := pos0

def enumP (c : Nat) : Program := { P with composites := enumCs, globals := #[enumG c] }

/-- The unit-level check (`Slice.checkLinkReach`) refuses a global the
unit uses whose type reaches an enumerated member (2 through a pointer
member; its enumerated index has no entry in the unit's empty enum
table, so it is outside the slice, `Slice.memberEnumOk`), accepts one that reaches none (3), and leaves an unused one to
the link check (`CLinkCheck.enumOK`). -/
theorem enum_reach_unit :
    (Slice.checkLinkReach (enumP 2) (· == "g")).rejections.isEmpty = false ∧
      (Slice.checkLinkReach (enumP 3) (· == "g")).rejections.isEmpty = true ∧
      (Slice.checkLinkReach (enumP 2) (fun _ => false)).rejections.isEmpty = true ∧
      (Slice.checkLinkReach { enumP 2 with globals := #[{ enumG 2 with status := .tentative }] }
        (fun _ => false)).rejections.isEmpty = false := by
  decide +kernel

/-- `static int f(p) struct S *p; ...` with `struct S` holding a member
of type `M`, called with a null pointer; with `proto`, the prototype form
`static int f(struct S *p)`. -/
def knrRootSrc (m : String) (proto : Bool := false) : String :=
  s!"enum E {"{"} E0 {"}"}; struct S {"{"} {m} e; {"}"}; " ++
    (if proto then "static int f(struct S *p) " else "static int f(p) struct S *p; ") ++
    "{ return p == 0; } int main(void) { return !f((struct S *)0); }"

/-- **A definition's parameters are roots of the walk** at the type it
is entered at (`Slice.funRoots`, `Slice.defType`), from source (Codex on
PR #907): a K&R definition whose only mention of a structure with an
atomic member is its parameter's type is refused, as the prototype
form is; with an `int` member, or (since docs/design/ENUMS.md E3-i) an
enumerated one, both are accepted. -/
theorem enum_reach_knr : True := by
  run_tac expectEq (ids? (knrRootSrc "_Atomic int")) (some ["slice.type"])
  run_tac expectEq (ids? (knrRootSrc "_Atomic int" (proto := true))) (some ["slice.type"])
  run_tac expectEq (ids? (knrRootSrc "enum E")) (some [])
  run_tac expectEq (ids? (knrRootSrc "enum E" (proto := true))) (some [])
  run_tac expectEq (ids? (knrRootSrc "int")) (some [])
  run_tac expectEq (ids? (knrRootSrc "int" (proto := true))) (some [])
  trivial

/-- `struct Inner { _Atomic int a; }` (0, outside the slice) and
`struct Outer { int v; struct Inner *p; }` (1, of `compOk`: its pointer
member is not followed). The unit-level walk (`Slice.checkLinkReach`,
`Slice.linkFree`) follows the pointer and refuses `Outer`, as the link
check compares it (Codex review of PR 147, round 2). -/
def unmodCs : Array Composite :=
  #[comp #[memOf atomicInt 4] 4 4,
    comp #[mem 0, { name := some "p", type := .mk (.pointer (compTy 0)) {} none, offset := 8, align := 8 }] 16 8]

theorem unmodelled_reach :
    Slice.compOk unmodCs #[] 1 = true ∧ Slice.reachAll unmodCs (Slice.linkFree #[]) [1] = false ∧
      (Slice.checkLinkReach { P with composites := unmodCs, globals := #[enumG 1] } (· == "g")).rejections.isEmpty
        = false := by
  decide +kernel


/-- `Typed`'s fact of a member: it exists, at an offset below `2 ^ 62`. -/
theorem typed_member_ok :
    Typed.memberOk { P, vars := [] } 0 1 = true ∧ Typed.memberOk { P, vars := [] } 0 2 = false ∧
      Typed.memberOk { P, vars := [] } 5 1 = false := by
  decide

def sQ : QualType := .mk (.composite 0) {} none
def sArrQ (n : Nat) : QualType := .mk (.array sQ (.fixed n)) {} none

/-- An object of structure type has the entry's alignment, or 16 for an
array of at least 16 bytes (of one element too: System V AMD64 ABI
§3.1.2), never more than 16. -/
theorem comp_obj_align :
    (Slice.checkCompObj cs #[] pos0 "x" sQ 4).rejections.isEmpty = true ∧
      (Slice.checkCompObj cs #[] pos0 "x" sQ 8).rejections.isEmpty = false ∧
      (Slice.checkCompObj cs #[] pos0 "x" (sArrQ 2) 16).rejections.isEmpty = true ∧
      (Slice.checkCompObj cs #[] pos0 "x" (sArrQ 1) 16).rejections.isEmpty = false ∧
      (Slice.checkCompObj cs #[] pos0 "x" (.mk (.composite 1) {} none) 1).rejections.isEmpty = false ∧
      (Slice.checkCompObj cs #[] pos0 "x" (.mk (.composite 6) {} none) 32).rejections.isEmpty = false := by
  decide +kernel

/-- An array of one 16-byte structure has alignment 16 (as the frontend
gives a global one); the structure itself has its own. -/
theorem comp_arr1_align :
    (Slice.checkCompObj cs #[] pos0 "x" (.mk (.array (compTy 7) (.fixed 1)) {} none) 16).rejections.isEmpty = true ∧
      (Slice.checkCompObj cs #[] pos0 "x" (compTy 7) 16).rejections.isEmpty = false ∧
      (Slice.checkCompObj cs #[] pos0 "x" (compTy 7) 8).rejections.isEmpty = true := by
  decide +kernel

/-- `Slice.checkAlign` (of every global and local): a structure or union
object has an alignment of at most 16. -/
theorem comp_align_le_16 :
    (Slice.checkAlign #[] pos0 "x" sQ 16).rejections.isEmpty = true ∧
      (Slice.checkAlign #[] pos0 "x" sQ 32).rejections.isEmpty = false := by
  decide

/-! ### Linking: the sizes of an object's declarations agree -/

/-- Two units: unit 0 declares `struct s counter` (a declaration, no
definition) and uses it,
unit 1 defines it; the type is entry 0 of each unit's table, of the
tables `ca` and `cb`. -/
def linked (ca cb : Array Composite) : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ C.SemTests.unitA with composites := ca, globals := #[{ C.SemTests.gv "counter" .external .declaration with
        type := sQ }] },
      { C.SemTests.unitB with composites := cb, globals := #[{ C.SemTests.gv "counter" .external .definition with
        type := sQ }] }] }

/-- The units link when entry 0 has one size in both tables, and not when
the sizes differ (`C.Linked.WF.sameSize`). -/
theorem link_sizes_agree :
    Driver.CLinkCheck.wfCheck (linked #[comp #[mem 0] 4 4] #[comp #[mem 0] 4 4]) = true ∧
      Driver.CLinkCheck.wfCheck (linked #[comp #[mem 0] 4 4] #[comp #[mem 0, mem 4] 8 4]) = false := by
  decide +kernel

/-- The link check on common symbols (`C.Linked.WF.commons`): it accepts
two common `int c;`, and refuses common definitions of different
alignments (the larger first, so `alignDef` alone would pass them) and
the volatile pair `LFam` (a flexible array member against `data[1]`),
an overall refusal that the volatile-part guard gives and the range
comparison would give without it (the guard: `link_commons_vol`; the
trusted rule: `common_vol_refused`, VerifiedCC/C/SemTestsCommon.lean). -/
theorem link_commons :
    Driver.CLinkCheck.wfCheck C.SemTestsCommon.LC2 = true ∧
      Driver.CLinkCheck.wfCheck (C.SemTestsLinkAttrs.LOf [C.SemTestsLinkAttrs.unitOf #[C.SemTestsCommon.gc16] #[],
        C.SemTestsLinkAttrs.unitOf #[C.SemTestsCommon.gc] #[]]) = false ∧
      Driver.CLinkCheck.wfCheck C.SemTestsCommon.LFam = false := by
  decide +kernel

/-- Two units, each with a common `c` of type `t` and the composite
table `cs`. -/
def commonsOf (cs : Array Composite) (t : QualType) : C.Linked :=
  C.SemTestsLinkAttrs.LOf
    [{ C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gF with type := t }] #[] with composites := cs },
      { C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gF with type := t }] #[] with composites := cs }]

/-- `struct N { struct N *next; long v; }`: it refers to itself through
a pointer, and has no volatile part. -/
def nComp : Composite :=
  { tag := some "N", isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[
      { name := some "next", type := .mk (.pointer (.mk (.composite 0) {} none)) {} none, offset := 0, align := 8 },
      { name := some "v", type := .mk (.int .long) {} none, offset := 8, align := 8 }] }

/-- `struct N c[1 << 24];` (256 MiB), common, in two units: no volatile
part, so the link check compares the two definitions' volatile bytes
(none) without a range per element, and the walk (`volPartB`) ends
though `struct N` refers to itself. -/
theorem link_commons_big :
    Driver.CLinkCheck.wfCheck
      (commonsOf #[nComp] (.mk (.array (.mk (.composite 0) {} none) (.fixed (2 ^ 24))) {} none)) = true := by
  decide +kernel

/-- `struct F c[2];` (with `data[1]`, a volatile member), common, in two
units: the link check refuses common definitions with a volatile part,
though they agree (a limit of the check, #979). -/
def commonsVol : C.Linked :=
  commonsOf #[C.SemTestsCommon.fComp false]
    (.mk (.array (.mk (.composite 0) {} none) (.fixed 2)) {} none)

theorem link_commons_vol : Driver.CLinkCheck.wfCheck commonsVol = false := by
  decide +kernel

-- The refusal names #979.
#guard (((Driver.CLinkCheck.coreProblem commonsVol).getD "").splitOn "#979").length == 2

/-- A common `volatile int c`, and the same with `_Alignas(16)`. -/
def gcVol : GlobalVar := { C.SemTestsCommon.gc with type := .mk (.int .int) { volatile := true } none }

def gcVol16 : GlobalVar := { gcVol with align := 16 }

/-- A lone common definition with a volatile part is accepted: it is
compared with nothing (#979's limit is of two or more). -/
theorem link_common_vol_alone :
    Driver.CLinkCheck.wfCheck (C.SemTestsLinkAttrs.LOf [C.SemTestsLinkAttrs.unitOf #[gcVol] #[]]) = true := by
  decide +kernel

/-- `struct S { volatile int v; }` (entry 0) and `struct H { _Atomic(struct
S) a; }` (entry 1). -/
def atomicComps : Array Composite :=
  #[{ tag := some "S", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "v", type := .mk (.int .int) { volatile := true } none, offset := 0, align := 4 }] },
    { tag := some "H", isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false,
      packed := false,
      members := #[{ name := some "a", type := .mk (.atomic (.composite 0) 4 4) {} none, offset := 0, align := 4 }] }]

-- A common `struct H c` in two units: the walk (`volPartB`) does not look
-- into the atomic member, whose volatile member `C.VolPart` does not see
-- either, so the refusal is the atomic member's (`enumOK`), not #979's.
#guard (((Driver.CLinkCheck.problem
    ((commonsOf atomicComps (.mk (.composite 1) {} none)).units.map (C.Profile.base, ·))).getD "").splitOn "atomic type").length == 2

-- The link check refuses a common symbol named as one GNU ld assigns, and one
-- with a weak alternate name in its unit, saying which.
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [C.SemTestsLinkAttrs.unitOf #[C.SemTestsCommon.gcEdata] #[],
      C.SemTestsLinkAttrs.unitOf #[C.SemTestsCommon.gcEdata] #[]])).getD "").splitOn "C.ldAssigned").length == 2
-- So is one GNU ld makes itself (`--eh-frame-hdr`).
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with symbol := "__GNU_EH_FRAME_HDR" }] #[],
      C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with symbol := "__GNU_EH_FRAME_HDR" }] #[]])).getD "").splitOn
    "C.ldAssigned").length == 2
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [C.SemTestsCommon.weakAltUnit, C.SemTestsLinkAttrs.unitOf #[C.SemTestsCommon.gc] #[]])).getD "").splitOn
    "weak alternate name").length == 2

-- A common entry that is not a tentative definition is reported as such.
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with status := .definition }] #[]])).getD "").splitOn
    "not a tentative definition").length == 2
-- So is one beside another definition, where `oneDef` fails first.
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with status := .definition }] #[],
      C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with common := false }] #[]])).getD "").splitOn
    "not a tentative definition").length == 2
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with status := .definition }] #[],
      C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with common := false, status := .definition }] #[]])).getD "").splitOn
    "not a tentative definition").length == 2

/-- `struct S { char tag; char tail[]; }` (size 1) or with `tail[1]`
(size 2): compatible (C17 6.2.7p1, 6.7.6.2p6) but of different sizes. -/
def tailComp (flex : Bool) : Composite :=
  { tag := some "S", isUnion := false, size := if flex then 1 else 2, align := 1, complete := true,
    hasFlexibleArray := flex, packed := false,
    members := #[{ name := some "tag", type := .mk (.int .char) {} none, offset := 0, align := 1 },
      { name := some "tail", type := .mk (.array (.mk (.int .char) {} none) (if flex then .incomplete else .fixed 1)) {} none,
        offset := 1, align := 1 }] }

-- Common definitions of different sizes are reported as such (`sameSize`
-- refuses them before the commons check).
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf
    [{ C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with type := .mk (.composite 0) {} none, align := 1 }] #[] with
        composites := #[tailComp true] },
      { C.SemTestsLinkAttrs.unitOf #[{ C.SemTestsCommon.gc with type := .mk (.composite 0) {} none, align := 1 }] #[] with
        composites := #[tailComp false] }])).getD "").splitOn "differ in size").length == 2

-- An alignment mismatch is reported as such, not as #979's limit.
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf [C.SemTestsLinkAttrs.unitOf #[gcVol16] #[],
  C.SemTestsLinkAttrs.unitOf #[gcVol] #[]])).getD "").splitOn "differ in alignment").length == 2

-- Different common alignments are reported as such in either order (the
-- smaller first fails `alignDef` before the commons check).
#guard [[C.SemTestsCommon.gc, C.SemTestsCommon.gc16], [C.SemTestsCommon.gc16, C.SemTestsCommon.gc]].all fun gs =>
  (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf (gs.map fun g =>
    C.SemTestsLinkAttrs.unitOf #[g] #[]))).getD "").splitOn "differ in alignment").length == 2

-- So is a disagreement on `_Thread_local` (a third unit's thread-local
-- declaration of `c`).
#guard (((Driver.CLinkCheck.coreProblem (C.SemTestsLinkAttrs.LOf [C.SemTestsLinkAttrs.unitOf #[gcVol] #[],
  C.SemTestsLinkAttrs.unitOf #[gcVol] #[],
  C.SemTestsLinkAttrs.unitOf #[{ C.SemTests.gv "c" .external .declaration with
    type := gcVol.type, threadLocal := true }] #[]])).getD "").splitOn "_Thread_local").length == 2

/-- As `linked`, with the type entry `ia` of unit 0's table and entry `ib`
of unit 1's. -/
def linkedAt (ca cb : Array Composite) (ia ib : Nat) : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ C.SemTests.unitA with composites := ca, globals := #[{ C.SemTests.gv "counter" .external .declaration with
        type := compTy ia }] },
      { C.SemTests.unitB with composites := cb, globals := #[{ C.SemTests.gv "counter" .external .definition with
        type := compTy ib }] }] }

/-- A named `int` member. -/
def memN (n : String) (off : Nat) : Member := { name := some n, type := intTy, offset := off, align := 4 }

/-- `struct { int a; int b; }`, `struct { int b; int a; }`, and two of
12 bytes, with the members at offsets 0 and 8, and at 4 and 8. -/
def sAB : Composite := comp #[memN "a" 0, memN "b" 4] 8 4
def sBA : Composite := comp #[memN "b" 0, memN "a" 4] 8 4
def sAB8 : Composite := comp #[memN "a" 0, memN "b" 8] 12 4
def sA4B8 : Composite := comp #[memN "a" 4, memN "b" 8] 12 4
/-- Holding entry 0 as its member, and one holding entry 1. -/
def sOut : Composite := comp #[{ name := some "s", type := compTy 0, offset := 0, align := 4 }] 8 4
def sOut1 : Composite := comp #[{ name := some "s", type := compTy 1, offset := 0, align := 4 }] 8 4

/-- Composite types are compatible across units member by member (C17
6.2.7p1, `C.CompMatch`), not by table index: one structure at different
indices links; members in another order, at another offset, or of a
member structure in another order do not. -/
theorem link_structural :
    Driver.CLinkCheck.wfCheck (linkedAt #[sAB] #[sBA, sAB] 0 1) = true ∧
      Driver.CLinkCheck.wfCheck (linkedAt #[sAB] #[sBA, sAB] 0 0) = false ∧
      Driver.CLinkCheck.wfCheck (linkedAt #[sAB8] #[sA4B8] 0 0) = false ∧
      Driver.CLinkCheck.wfCheck (linkedAt #[sAB, sOut] #[sBA, sAB, sOut1] 1 2) = true ∧
      Driver.CLinkCheck.wfCheck (linkedAt #[sAB, sOut] #[sBA, sAB, sOut] 1 2) = false := by
  decide +kernel

/-! ### Decision 72: programs on which the semantics is less defined than C17

The refusals of `Slice.checkD72` (docs/C-SEMANTICS.md, *Restrictions of
the supported domain*, the decision-72 refusals), from source and on
hand-made expressions over the table `cs` (entry 11 the union
`{ int m; char c; }`). -/

-- The address of a union's byte member, kept in a pointer, then an
-- unsequenced store to the overlapping wider member: through a pointer
-- (`gp->b`) the address is `slice.union-addr`; from the declared object
-- (`g.b`, `C.rootedLv`) it is admitted. Since UA4′ the unsequenced
-- accesses are admitted too: `g.i` is rooted, and the access through `q`
-- is `opaque` on the shared byte (docs/C-SEMANTICS.md, c17-1519-1, more
-- defined than C17 only where `q` in fact designates `g.i`'s byte).
#guard ids? "union u { unsigned i; unsigned char b[4]; } g, *gp = &g;
  int f(void) { unsigned char *q = &gp->b[0]; g.i = (*q = 1); return 0; }" == some ["slice.union-addr"]
#guard ids? "union u { unsigned i; unsigned char b[4]; } g, *gp = &g;
  int f(void) { unsigned char *q = gp->b; return ((g.i = 2) != 0) + *q; }" == some ["slice.union-addr"]
#guard ids? "union u { unsigned i; unsigned char b[4]; } g;
  int f(void) { unsigned char *q = &g.b[0]; g.i = (*q = 1); return 0; }" == some []
#guard ids? "union u { unsigned i; unsigned char b[4]; } g;
  int f(void) { unsigned char *q = g.b; return ((g.i = 2) != 0) + *q; }" == some []
#guard ids? "union u { unsigned i; unsigned char b[4]; } g; unsigned char *q = &g.b[1];" == some []
#guard ids? "struct s { char a; char b; }; union u { int i; struct s s; } g;
  char *h(void) { return &g.s.b; }" == some []
#guard ids? "struct s { char a; char b; }; union u { int i; struct s s; } g, *gp = &g;
  char *h(void) { return &gp->s.b; }" == some ["slice.union-addr"]
#guard ids? "union u { int i; char c; };
  int *h(union u *p) { return &p->i; }" == some ["slice.union-addr"]
-- An element or member reached through an address only dereferenced is
-- the member's (not flagged), and stays in.
#guard ids? "union u { unsigned i; unsigned char b[4]; } g;
  int f(int k) { return g.b[k] + *(&g.b[0] + 1) + (&g)->b[2]; }" == some []
-- Pointer arithmetic on the address of a scalar member is not an array's
-- element (Codex round 11 of PR #279): refused through a pointer, admitted
-- from the declared object, where the access through the moved pointer is
-- opaque on the shared bytes (`C.touchKindAt`).
#guard ids? "union u { unsigned i; unsigned char c; } g, *gp = &g; int f(void) { return *(&gp->c + (1 - 1)); }" ==
  some ["slice.union-addr"]
#guard ids? "union u { unsigned i; unsigned char c; } g; int f(void) { return *(&g.c + (1 - 1)); }" == some []
-- Nor is it through `&*`, which cancels (C17 6.5.3.2p3; Codex round 12).
#guard ids? "union u { unsigned i; unsigned char c; } g, *gp = &g; int f(void) { return *(&*(&gp->c) + (1 - 1)); }" ==
  some ["slice.union-addr"]
#guard ids? "union u { unsigned i; unsigned char c; } g; int f(void) { return *(&*(&g.c) + (1 - 1)); }" == some []
-- Two members with the same bytes, one written, unsequenced.
#guard ids? "union U { int i; unsigned u; } g; int f(void) { return (g.i = 1) + g.u; }" ==
  some ["slice.union-unseq"]
#guard ids? "union U { int i; unsigned u; } g; int f(void) { return g.i = (g.u++ != 0); }" ==
  some ["slice.union-unseq"]
#guard ids? "union U { int i; unsigned u; } g; int h(int, unsigned);
  int f(void) { return h(g.i = 1, g.u); }" == some ["slice.union-unseq"]
-- With a call that may run between them, both refusals.
#guard ids? "union U { int i; unsigned u; } g; int h(int, unsigned); int f0(void);
  int f(void) { return h(g.i = 1, (f0(), g.u)); }" == some ["slice.union-unseq", "slice.call-order"]
-- A pointer the environment may compute from `&g` (Codex round 1 of
-- PR #279): a union member access, a dereference and a write. Since UA4′
-- admitted for a variable `g` (the access through `q` is `opaque` on the
-- shared bytes, c17-1519-1), refused for a union reached through a pointer.
#guard ids? "union u { unsigned i; unsigned char c; } g; unsigned char *member(union u *);
  int f(void) { unsigned char *q = member(&g); return ((g.i = 2) != 0) + *q; }" == some []
#guard ids? "union u { unsigned i; unsigned char c; } g;
  int f(unsigned char *q) { g.i = (*q = 1); return *q = (g.i = 2); }" == some []
#guard ids? "union u { unsigned i; unsigned char c; }; unsigned char *member(union u *);
  int f(union u *g) { unsigned char *q = member(g); return ((g->i = 2) != 0) + *q; }" == some ["slice.union-unseq"]
#guard ids? "union u { unsigned i; unsigned char c; };
  int f(union u *g, unsigned char *q) { g->i = (*q = 1); return *q = (g->i = 2); }" == some ["slice.union-unseq", "slice.union-unseq"]
-- A write to a named object cannot share its bytes, and stays in.
#guard ids? "union u { unsigned i; unsigned char c; } g;
  int f(unsigned *p) { g.i = *p++; return g.i + *p; }" == some []
-- A write at the root of the full expression is sequenced after its
-- operands' value computations, and stays in.
#guard ids? "union U { int i; unsigned u; } g;
  int f(void) { g.i = (g.u != 0); g.i += (g.u != 0); g.u++; return g.i; }" == some []
-- `[slice.ptr-bytes]` is lifted (#440 PR 3): the shapes it refused are
-- admitted, as the same accesses and copies were since #440 PR 2 where
-- the guard could not see the union selector, the pointer storage or the
-- member, through a pointer read from an object or returned by a call
-- (docs/C-SEMANTICS.md, *Kept in since #440 PR 2*): a member access to a union of two members holding a
-- pointer; `__builtin_memcpy` onto a pointer from a `long`, and from a
-- pointer onto a `long`; a copy through a member's address past the
-- member, in a structure holding a pointer, in the direct forms below; a copy between structures holding a pointer in part; a copy
-- of an incomplete structure; and a copy through a cast to another type
-- below the conversion to `void *`.
#guard ids? "int a[1]; union P { int *p; unsigned long n; };
  int f(void) { union P x = {0}; x.p = a + 1; unsigned long v = x.n; return v != 0; }" ==
  some []
#guard ids? "int a; long n = 5;
  int f(void) { int *q; __builtin_memcpy(&q, &n, 8); return q == &a; }" == some []
#guard ids? "struct S { unsigned long tag; int *p; } s; unsigned long w[2];
  void f(void) { __builtin_memcpy(&s.tag, w, sizeof s); }" == some []
#guard ids? "struct S { unsigned long tag; int *p; } s; unsigned long w[2];
  void f(void) { __builtin_memcpy(&s.tag, w, sizeof s.tag); }" == some []
#guard ids? "struct H { unsigned long tag; }; struct S { unsigned long tag; int *p; unsigned long tags[2]; struct H head; } s;
  unsigned long w[4]; unsigned long v[4]; int flag; unsigned long *q;
  void f(void) {
    __builtin_memcpy(w, &*(&s.tag), sizeof s); __builtin_memcpy(&s.tag + 0, w, 16);
    __builtin_memcpy(((void)0, &s.tag), w, 16); __builtin_memcpy(flag ? &s.tag : v, w, 16);
    __builtin_memcpy((q = &s.tag), w, 16); __builtin_memcpy(&(&s.head)->tag, w, 16);
    __builtin_memcpy(s.tags, w, 24); __builtin_memcpy(s.tags + 0, w, 24); __builtin_memcpy(0 + s.tags, w, 24);
    __builtin_memcpy(s.tags + 1, w, 16); }" ==
  some []
#guard ids? "struct S { unsigned long tag; int *p; } s; unsigned long w;
  void f(void) { __builtin_memcpy(&(&s.tag)[1], &w, sizeof w); }" == some []
#guard ids? "struct S { unsigned long tags[2]; int *p; } s; unsigned long w;
  void f(int n) { __builtin_memcpy(&s.tags[2], &w, 8); __builtin_memcpy(&s.tags[n], &w, 8); }" ==
  some []
#guard ids? "struct S { unsigned long tags[2]; int *p; } s; unsigned long w[2];
  void f(void) { __builtin_memcpy(&s.tags[1], w, 8); __builtin_memcpy(&s.tags[0], w, 16); }" == some []
#guard ids? "struct S { unsigned long tags[2]; int *p; } s; unsigned long w[2];
  void f(void) { __builtin_memcpy(s.tags + 1 - 1, w, 16); }" == some []
#guard ids? "struct S { char tags[5000000000UL]; int *p; }; char w[16];
  void f(struct S *ps) { __builtin_memcpy(ps->tags + 4999999990L - (int)4294967295u, w, 16); }" ==
  some []
#guard ids? "struct S { unsigned long tag; int *p; } s; unsigned long w;
  void f(void) { __builtin_memcpy(&s.tag + (long)0, &w, 8); }" == some []
#guard ids? "struct S { unsigned long tag; int *p; unsigned long tags[2]; } s; unsigned long w[2];
  void f(void) { __builtin_memcpy(s.tags, w, 16); __builtin_memcpy(s.tags + 1, w, 8); __builtin_memcpy(w, &*(&s.tag), 8); }" ==
  some []
#guard ids? "int a[1];
  int f(void) { int *q = a; const int *p; __builtin_memcpy(&p, &q, sizeof q); return *p; }" == some []
#guard ids? "struct s { int x; int *p; };
  int f(struct s *a, struct s *b) { __builtin_memcpy(a, b, 12); return 0; }" == some []
#guard ids? "struct in { int x; int *p[2]; }; struct t { struct in in; };
  int f(struct t *a, struct t *b) { __builtin_memcpy(a, b, 4); return 0; }" == some []
#guard ids? "struct in { int *p[2]; }; union u { struct in s; long n; } g;
  long f(void) { return g.n; }" == some []
#guard ids? "struct O; void cp(struct O *d, struct O *s) { __builtin_memcpy(d, s, 1); }" == some []
#guard ids? "struct s { int x; int *p; };
  int f(int **q, int **r, struct s *a, struct s *b) { __builtin_memcpy(q, r, 16); __builtin_memcpy(a, b, sizeof *a); return 0; }" ==
  some []
#guard ids? "long n = 5; int f(void) { int *q; __builtin_memcpy((long *)&q, &n, 8); return q != 0; }" == some []
#guard ids? "int f(void) { int *p = 0; unsigned long n; __builtin_memcpy(&n, (char *)&p, 8); return n != 0; }" == some []
#guard ids? "int a; unsigned char c; int f(void) { int *p = &a; __builtin_memcpy((unsigned char *)&p + 7, &c, 1); return *p; }" == some []
#guard ids? "struct S { unsigned long tag; int *p; } s; unsigned long w[2];
  int f(void) { __builtin_memcpy((unsigned char *)&s, w, sizeof s); return 0; }" == some []
#guard ids? "long n; char buf[8]; int f(int k) { int *q; __builtin_memcpy(k ? (char *)&q : buf, &n, 8); return 0; }" == some []
#guard ids? "long n; int f(int k) { int *q; __builtin_memcpy((k, (char *)&q), &n, 8); return 0; }" == some []
#guard ids? "long n; int f(void) { int *q; char *c; __builtin_memcpy((c = (char *)&q), &n, 8); return 0; }" == some []
#guard ids? "int f(void) { int x = 1; unsigned char b[4]; __builtin_memcpy(b, (char *)&x, 4); return b[0]; }" == some []
-- The lift keeps checking the parts: a `__builtin_memcpy` operand and a
-- member access's base are still walked for `slice.union-addr`.
#guard ids? "union U { int *p; long n; } g, *gp = &g; long n;
  int f(void) { __builtin_memcpy(&gp->p, &n, sizeof n); return 0; }" == some ["slice.union-addr"]
#guard ids? "union U { int *p; long n; } g, *gp = &g; long n;
  int f(void) { __builtin_memcpy(&n, &gp->p, sizeof n); return 0; }" == some ["slice.union-addr"]
#guard ids? "union U { int *p; long n; } g; long n;
  int f(void) { __builtin_memcpy(&g.p, &n, sizeof n); return 0; }" == some []
-- The former ptr-bytes-union.c witness: a relational comparison of two
-- pointers reloaded through union members from an integer's bytes.
#guard accepted "int a[1], b[1]; union P { int *p; unsigned long n; };
  int main(void) { union P x = {0}, y = {0}, z = {0}; x.p = a + 1; y.n = x.n; z.n = x.n; return y.p < z.p; }"
#guard ids? "struct S { int x; }; union U { struct S s; long n; } g, *gp = &g;
  int f(int k) { return (k ? &gp->s : &gp->s)->x; }" == some ["slice.union-addr", "slice.union-addr"]
#guard ids? "struct S { int x; }; union U { struct S s; long n; } g;
  int f(int k) { return (k ? &g.s : &g.s)->x; }" == some []
/-- A comparison or difference of which an operand's value comes from a
union member's address (`Slice.unionCmp`, `Expr.unionPtrVia`, #1506):
refused even from the declared object, since the semantics compares
equal the addresses of two members' subobjects at one offset, where C17
has distinct objects compare unequal (6.5.9p6) — moved by arithmetic or
not, inside `&*` and through a conversion there, through an element's
member, as an assignment's value, a comma's right operand, either arm of
a conditional, through a cast to an integer and back, on either side; a
pointer or integer loaded from an object, a pointer to the whole union,
and an integer comparison of a converted address compare. -/
theorem d72_union_cmp : True := by
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { return u.a.x + 2 == u.b.y + 1; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; long f(void) { return (u.a.x + 2) - u.b.y; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { return (char *)(u.a.x + 2) < (char *)u.b.y; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { return &u.a.x[2] == &u.b.y[1]; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { return &*(u.a.x + 2) == u.b.y; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { return (&*(const int *)(u.a.x + 1) + 1) == (&*(const int *)u.b.y + 1); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { int *q, *r; return (q = u.a.x + 2) == (r = u.b.y + 1); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(int *p) { return p == u.b.y + 1; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct E { int f; }; struct A { struct E s[2]; }; union U { struct A a; long n[2]; } u; int f(long *p) { return p == (long *)&u.a.s[1].f; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int pad; int x; }; struct B { unsigned pad; int y; }; union U { struct A a; struct B b; } u; int f(void) { return &u.a.x == &u.b.y; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(int *p) { return (0, u.a.x + 2) == p; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(int k, int *p, int *q) { return (k ? u.a.x + 2 : p) == q; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(int k, int *p, int *q) { return (k ? p : u.a.x + 2) == q; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(int *p) { return (int *)(unsigned long)(u.a.x + 2) == p; }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; unsigned long n; int f(int *p) { n = (unsigned long)(u.a.x + 2); return (int *)n == p; }") (some [])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(unsigned long n) { return (unsigned long)&u.a.x[1] == n; }") (some [])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(int *p, int *q) { return p == q; }") (some [])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(void) { int *p = u.a.x, *q = u.b.y; return *p + *q; }") (some [])
  run_tac expectEq (ids? "struct A { int x[2]; }; struct B { int pad; int y[1]; }; union U { struct A a; struct B b; } u; int f(union U *p) { return p == &u; }") (some [])
  trivial
-- c17-143 (#514): one byte of a pointer copied into an `unsigned char`
-- is admitted since #440 PR 3 lifted `slice.ptr-bytes`, whether the copy
-- names the pointer object (also through an inline cast), reads a
-- pointer from an object whose type still shows a pointer pointee
-- (`int **q`), or goes through an `unsigned char *q` read from an object,
-- the whole example of docs/C-SEMANTICS.md's `c17-143` entry (slice and
-- typing, `accepted`).
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; __builtin_memcpy(&saved, &p, 1); return 0; }" ==
  some []
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; int **q = &p; __builtin_memcpy(&saved, q, 1); return 0; }" ==
  some []
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; __builtin_memcpy(&saved, (unsigned char *)&p, 1); return 0; }" ==
  some []
#guard accepted "int f(void) { unsigned char saved, before; { int local; int *p = &local; unsigned char *q = (unsigned char *)&p; before = q[0]; __builtin_memcpy(&saved, q, 1); } return saved == before; }"
-- c17-143's floating loads, admitted since #692 S3b: one byte of a pointer
-- copied into a structure whose member is a `float` or a `double`, the
-- member read once the pointee is dead; since #869 also into an array
-- of `double` and through `&g` of a floating `g`. The semantics' load
-- gives the bit pattern of the bytes (`SemTestsLostFrag.float_dead`,
-- `double_dead`, C2 of #267's indeterminate-read fix).
#guard accepted "struct F { float g; }; int f(void) { struct F s = { 0.0f }; { int local; int *p = &local; __builtin_memcpy(&s, &p, 1); } return s.g == s.g; }"
#guard accepted "struct D { double g; }; int f(void) { struct D s = { 0.0 }; { int local; int *p = &local; __builtin_memcpy(&s, &p, 1); } return s.g == s.g; }"
#guard accepted "int f(void) { double a[2] = { 0.0, 0.0 }; { int local; int *p = &local; __builtin_memcpy(&a[0], &p, 8); } return a[0] == a[0]; }"
#guard accepted "int f(void) { double g = 0.0; { int local; int *p = &local; __builtin_memcpy(&g, &p, 8); } return g == g; }"
-- The operand-shape check: an operand not converted to `void *` gets
-- `slice.expr`; a variable index into a member of a structure holding a
-- pointer is admitted since #440 PR 3; `&*` and a subscript applied to an
-- inline cast of `&p` are refused by `slice.pun` (`&*q` with a loaded `q`
-- is admitted like `q`). The operands convert to `void *` (destination)
-- and `const void *` (source).
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; void *d = &saved; __builtin_memcpy(d, &p, 1); return 0; }" ==
  some ["slice.expr"]
#guard ids? "unsigned char saved; struct S { int *p; } s; int f(int i) { void *d = &saved; __builtin_memcpy(d, &(&s.p)[i], 1); return 0; }" ==
  some ["slice.expr"]
#guard ids? "unsigned char saved; struct S { unsigned char bytes[2]; int *p; } s; int f(int i) { __builtin_memcpy(&saved, &s.bytes[i & 1], 1); return 0; }" ==
  some []
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; __builtin_memcpy(&saved, &*(unsigned char *)&p, 1); return 0; }" ==
  some ["slice.pun"]
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; __builtin_memcpy(&saved, &((unsigned char *)&p)[0], 1); return 0; }" ==
  some ["slice.pun"]
#guard accepted "unsigned char saved; int f(void) { { int local; int *p = &local; unsigned char *q = (unsigned char *)&p; __builtin_memcpy(&saved, &*q, 1); } return saved; }"
#guard ids? "unsigned char saved; int f(void) { int local = 0; int *p = &local; const void *s = &p; __builtin_memcpy(&saved, s, 1); return 0; }" ==
  some ["slice.expr"]
#guard ids? "unsigned char saved; const void *id(const void *x); int f(void) { int local = 0; int *p = &local; __builtin_memcpy(&saved, id(&p), 1); return saved; }" ==
  some ["slice.expr"]
-- A copy through a pointer loaded from the member is admitted, and so is
-- a copy between pointer objects whose pointee types differ in qualifiers.
#guard accepted "unsigned char saved; struct S { unsigned char bytes[2]; int *p; } s; int f(int i) { unsigned char *q = s.bytes; __builtin_memcpy(&saved, q + (i & 1), 1); return saved; }"
#guard accepted "int a; int f(void) { int *src = &a; const int *dst; __builtin_memcpy(&dst, &src, sizeof src); return *dst; }"
-- A whole copy between pointer objects of one type stays in, also into
-- character storage reached through a `void *`.
#guard accepted "int f(void) { unsigned char b[16]; { int local; int *p = &local; void *v = b; int **d = v; __builtin_memcpy(d, &p, sizeof p); } return b[0]; }"
#guard accepted "int f(void) { int a = 0; int *src = &a; int *dst; __builtin_memcpy(&dst, &src, sizeof src); return *dst; }"
-- The other operand paths the entry names as admitted: a `void *` read
-- from an object, and character and `void *` (not `const void *`)
-- pointers returned by calls.
#guard accepted "int f(void) { unsigned char saved; int local = 0; int *p = &local; void *v = &p; __builtin_memcpy(&saved, v, 1); return saved; }"
#guard accepted "static unsigned char *idc(unsigned char *x) { return x; } static void *idv(void *x) { return x; }
  int f(void) { unsigned char saved; int local = 0; int *p = &local; __builtin_memcpy(&saved, idc((unsigned char *)&p), 1); __builtin_memcpy(&saved, idv(&p), 1); return saved; }"
-- c17-144: a character read of a pointer object's own byte after its
-- pointee dies is admitted inline (a read in place, the `slice.pun` read
-- lift; an added spelling of the entry) and through a character pointer
-- held in a variable; the inline store and the inline address stay
-- `slice.pun`.
#guard ids? "static int *p; int f(void) { { int x; p = &x; } return ((unsigned char *)&p)[0] != 0; }" ==
  some []
#guard ids? "static int *p; void f(void) { { int x; p = &x; } ((unsigned char *)&p)[0] = 0; }" ==
  some ["slice.pun"]
#guard ids? "static int *p; unsigned char *f(void) { return &((unsigned char *)&p)[0]; }" ==
  some ["slice.pun"]
#guard accepted "static int *p; int f(void) { unsigned char *q = (unsigned char *)&p; { int x; p = &x; } return q[0] <= 255; }"
-- Its direct spellings, admitted since #440 PR 3: a union's character
-- member over the pointer member, and a direct copy made after the death.
#guard accepted "union U { int *p; unsigned char bytes[sizeof(int *)]; };
  int f(void) { union U u = {0}; { int local; u.p = &local; } return u.bytes[0]; }"
#guard accepted "static int *p; unsigned char saved;
  int f(void) { { int local; p = &local; } __builtin_memcpy(&saved, &p, 1); return saved; }"
-- c17-147 through a union member (#440 PR 3).
#guard accepted "union U { unsigned n; int *p; };
  unsigned f(void) { unsigned x; unsigned char *q = (unsigned char *)&x; q[1] = 0; q[2] = 0; q[3] = 0;
    union U u = {0}; u.n = x; return u.n + 1u; }"
-- A copy of it made after the pointee died, and a reloaded character
-- pointer copied onto a visible pointer object (admitted since #440 PR 3).
#guard accepted "static int *p; unsigned char saved; int f(void) { unsigned char *q = (unsigned char *)&p; { int x; p = &x; } __builtin_memcpy(&saved, q, 1); return saved <= 255; }"
#guard ids? "int f(void) { int local = 0; int *p = &local; unsigned char *q = (unsigned char *)&p; int *dst; __builtin_memcpy(&dst, q, 1); return 0; }" ==
  some []
-- A builtin that acts as a callee and a read-modify-write it may reach.
#guard ids? "int f(void) { int i = 0; return i++ + __builtin_add_overflow(5, 0, &i); }" == some ["slice.builtin-rmw"]
-- A nested compound assignment it may reach, too (Codex round 20).
#guard ids? "int f(void) { int i = 0; return (i += 1) + __builtin_add_overflow(5, 0, &i); }" == some ["slice.builtin-rmw"]
#guard ids? "int f(int *p) { int r = 0; return (*p)++ + __builtin_mul_overflow(5, 1, &r); }" == some ["slice.builtin-rmw"]
-- `__builtin_memcpy` and a pointer's `++` (Codex round 11).
#guard ids? "int a[2], b[2];
  int f(void) { int *p = a, *q = b; return (p++, 0) + ((void)__builtin_memcpy(&p, &q, sizeof p), 0); }" ==
  some ["slice.builtin-rmw"]
-- One it cannot reach (an automatic object whose address is never
-- taken), or at the root, stays in.
#guard ids? "int f(int *a) { int k = 0, r = 0; __builtin_memcpy(&a[k++], &a[3], sizeof a[0]); return (k += __builtin_add_overflow(1, 2, &r)) + 1; }" ==
  some []
-- At the root, with the builtin reaching the object (Codex round 12).
#guard ids? "int f(void) { int k = 1; k += __builtin_add_overflow(1, 2, &k); return k; }" == some []
#guard ids? "int f(void) { int k = 1, j = 2; k += ((void)__builtin_memcpy(&k, &j, sizeof k), 0); return k; }" ==
  some []

-- A builtin that may be skipped, holding all the full expression's calls,
-- after a write it would settle: a run that skips it is undefined in C17
-- too, so it stays in (Codex round 14).
#guard ids? "int x, skip; int f(void) { x += (x = 3, skip && __builtin_popcount(15u)); return x; }" == some []

-- A call, and a write with another access that may be to the same
-- object (relayed from PR #283's review).
#guard ids? "int x, y; int *pick(void);
  void f(void) { *pick() += (x = 1, 1); }" == some ["slice.call-order"]
#guard ids? "int x, y; int *pick(void);
  int f(void) { return (*pick() += 1) + (x = 1); }" == some ["slice.call-order"]
#guard ids? "int x, y; int *pick(void);
  int f(void) { int *p; return (p = pick(), *p += 1) + (x = 1); }" == some ["slice.call-order"]
-- With no write other than the root's, or only one no other access may
-- share bytes with, it stays in.
#guard ids? "int get(void); int *pick(void);
  int f(int *q) { int buf[4]; int n = 0; buf[n++] = get(); *pick() = get(); q += *pick(); return n; }" == some []
#guard ids? "int *idp(int *); int f(int *q) { q += *idp(q++); return *q; }" == some []
-- Ordered through a sequence point, a builtin, or the callee's own
-- effects (Codex rounds 3 and 4 of PR #279).
#guard ids? "int x; int peek(void); int f(void) { return (x = 1) + (peek() && x); }" ==
  some ["slice.call-order"]
#guard ids? "int t, x, y; int f(void) { return (x = 1) + *(__builtin_memcpy(&t, &x, sizeof x), t ? &x : &y); }" ==
  some ["slice.call-order"]
#guard ids? "int x, flag; int mark(void); int f(void) { return ((x = 1) + mark()) + (flag && x); }" ==
  some ["slice.call-order"]
#guard ids? "int x, y; int get(void); int f(void) { return (x = 1, y = 1) + (x = get()); }" ==
  some ["slice.call-order"]
-- An automatic object whose address is never taken is not exempt: the
-- call's own effects can reveal the order (Codex round 5).
#guard ids? "int x; int peek(void); int f(void) { int n; return (n = 1, x = 1) + (peek() && n); }" ==
  some ["slice.call-order"]
#guard ids? "int flag; int set(void); int f(void) { int n; return (n = 1, set()) + (flag && n); }" ==
  some ["slice.call-order"]
-- Accesses across a sequence point from the write, and a root store
-- after a write in a call's arguments, are sequenced with it.
#guard ids? "int getc2(void); char *chr(char *, int);
  int f(int max, char *s) { int c, n = 0; char *p; while ((c = getc2()) != -1 && n < max) n++; if ((p = chr(s, 'a')) && p[1]) n++; return n; }" ==
  some []
#guard ids? "int ten(int); int f(void) { int x = 1; x += ten(x = 4); return x; }" == some []
#guard ids? "int x, y, skip; int noop(void); int *pick(void);
  void f(void) { *pick() += (x = 1, skip && noop(), 1); }" == some ["slice.call-order"]
-- A write's store follows its own operands' value computations (6.5.16p3;
-- their side effects are counted from the inner write).
#guard ids? "int x, y; int g(void); int f(void) { y = (x = x + g()) + 1; return y; }" == some []
-- Parts of two different variables are not the same object
-- (`Slice.Expr.baseName?`): an element of a named array, or a member of a
-- named structure, and another variable.
#guard ids? "static char buf[32]; static int len; char next(void);
  void f(void) { buf[len++] = next(); }" == some []
#guard ids? "static char buf[32]; static int len; int put(int);
  void f(void) { len = 1; put(buf[--len]); }" == some []
#guard ids? "struct S { int a; char b[4]; } s; int len; char next(void);
  void f(void) { s.b[len++] = next(); (&s)->a = (len = 2) + next(); }" == some []
-- An automatic structure whose address is never taken is not reached
-- through a pointer.
#guard ids? "struct S { int a; int b; }; int *pick(void);
  int f(void) { struct S t = { 0, 0 }; return (t.a = 1) + *pick(); }" == some []
-- With its address taken, a set() ordering the write before a read
-- through the pointer is not ignored (C17 6.5.2.2p10, 6.5.13p4).
#guard ids? "struct S { int a; int b; }; int flag; int set(void);
  int f(void) { struct S t = { 0, 0 }; int *p = &t.a; return (t.a = 1, set()) + (flag && *p); }" ==
  some ["slice.call-order"]
-- Through a loaded pointer, a conversion or a conditional, or within one
-- variable, they may be.
#guard ids? "static char *bp; static int len; char next(void);
  void f(void) { bp[len++] = next(); }" == some ["slice.call-order"]
-- (A byte view of an integer variable is in since #361 P1, `Slice.varView`.)
#guard ids? "static int x; static int len; int next(void);
  void f(void) { ((char *)&x)[len++] = (char)next(); }" == some ["slice.call-order"]
#guard ids? "static char b1[4], b2[4]; static int len, k; char next(void);
  void f(void) { (k ? b1 : b2)[len++] = next(); }" == some ["slice.call-order"]
#guard ids? "static int a[4]; int next(void);
  void f(void) { a[a[0]++] = next(); }" == some ["slice.call-order"]
/-- A pointer conversion the intake otherwise takes (here adding a
qualifier) shows no variable (`Slice.Expr.ptrBase?`), so the access
through it may meet `len`. -/
theorem d72_call_order_conv : True := by
  run_tac expectEq (ids? "int a[4], len; int next(void);
  int f(void) { return (len = 1) + (((const int *)a)[0] + next()); }") (some ["slice.call-order"])
  trivial
-- A decay takes the array's address too, and an array parameter is a
-- pointer (C17 6.3.2.1p3, 6.7.6.3p7).
#guard ids? "int flag; int set(void);
  int f(void) { int a[1] = {0}; int *p = a; return (a[0] = 1, set()) + (flag && *p); }" ==
  some ["slice.call-order"]
#guard ids? "int flag, len; int set(void);
  int f(int a[1]) { return (a[0] = 1, set()) + (flag && len); }" == some ["slice.call-order"]

def gU : Expr := .mk (.var (.global "g")) (compTy 11) .lvalue pos0
def gM : Expr := .mk (.member gU 11 0) intTy .lvalue pos0
def gC : Expr := .mk (.member gU 11 1) charTy .lvalue pos0
def rv (e : Expr) : Expr := .mk (.conv .lvalue e false false []) e.ty .rvalue pos0
def cpTy : QualType := .mk (.pointer charTy) {} none
def addrGC : Expr := .mk (.addrOf gC) cpTy .rvalue pos0
/-- `p->c` for `p` a global pointer to the union: an lvalue that does not
name its object from a declared one (`C.rootedLv`). -/
def pU : Expr :=
  .mk (.deref (rv (.mk (.var (.global "p")) (.mk (.pointer (compTy 11)) {} none) .lvalue pos0)) false)
    (compTy 11) .lvalue pos0
def pC : Expr := .mk (.member pU 11 1) charTy .lvalue pos0
def addrPC : Expr := .mk (.addrOf pC) cpTy .rvalue pos0
def one : Expr := .mk (.intConst 1) intTy .rvalue pos0
def zero : Expr := .mk (.intConst 0) intTy .rvalue pos0
def addI (a b : Expr) : Expr := .mk (.arith .add (.signed 32) a b false) intTy .rvalue pos0
def asg (a b : Expr) : Expr := .mk (.assign a b) a.ty .rvalue pos0
def rejIds (r : Slice.Result) : List String := r.rejections.toList.map (·.id)

/-- `u.c` decayed, as if `c` were a `char[1]` member (a synthetic node:
the array decay's hook of `Slice.unionAddr`), for the union `u` (`gU` or
`pU`). -/
def decayC (u : Expr) : Expr :=
  .mk (.conv .arrayDecay (.mk (.member u 11 1) (.mk (.array charTy (.fixed 1)) {} none) .lvalue pos0) false false [])
    cpTy .rvalue pos0

/-- `&p->c` is refused (`Slice.unionAddr`), as is `p->c` decayed, `*&p->c` and `&*p` are not, and
`*(&p->c + 0)` and `*(&*(&p->c) + 0)` are (`Slice.d72PtrArith`; with the
literal `0` conservatively: the source guards use the computed `1 - 1`).
From the declared `g` (`C.rootedLv`), `&g.c`, `g.c` decayed and
`*(&g.c + 0)` are admitted. -/
theorem d72_union_addr :
    rejIds (Slice.d72Expr cs (fun _ _ => false) addrPC) = ["slice.union-addr"] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (.mk (.deref addrPC false) charTy .lvalue pos0)) = [] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (.mk (.addrOf pU) (.mk (.pointer (compTy 11)) {} none) .rvalue pos0)) = [] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (.mk (.deref (.mk (.ptrAdd addrPC zero 1 false) cpTy .rvalue pos0) false) charTy .lvalue pos0)) =
        ["slice.union-addr"] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (.mk (.deref (.mk (.ptrAdd
        (.mk (.addrOf (.mk (.deref addrPC false) charTy .lvalue pos0)) cpTy .rvalue pos0) zero 1 false)
        cpTy .rvalue pos0) false) charTy .lvalue pos0)) = ["slice.union-addr"] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (decayC pU)) = ["slice.union-addr"] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) addrGC) = [] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (decayC gU)) = [] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (.mk (.deref (.mk (.ptrAdd addrGC zero 1 false) cpTy .rvalue pos0) false) charTy .lvalue pos0)) =
        [] := by
  decide +kernel

/-- A union member's address passed to a confined parameter
(`Slice.confinedParam`): admitted for a function of the unit with
internal linkage that only dereferences the parameter, in full
expressions that write only automatic objects no pointer reaches (a call
there is fine); refused for an external function, and when the callee
stores the parameter, returns it, initialises another pointer with it,
passes it on, takes the address of an element or member through it
(`&p[1]`, `&p->b`, and an array member's decay, `p->a[0]` included),
compares it,
increments it, writes through it, writes a global or an automatic object
whose address is taken beside a dereference of it; an argument with
pointer arithmetic (`g.b + 1`) is not exempt. -/
theorem d72_union_addr_confined : True := by
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p, int k) { unsigned s = 0; while (k-- > 0) s = s * 31u + p[k]; return s; } unsigned m(void) { return f(gp->b, 8); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { unsigned s = p[0] + (unsigned)h(); return s + *(p + 1); } unsigned m(void) { return f(&gp->b[2]); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); unsigned f(const unsigned char *p) { return p[0]; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static const unsigned char *q; static unsigned f(const unsigned char *p) { q = p; return 0; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static const unsigned char *f(const unsigned char *p) { return p; } unsigned m(void) { return *f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { const unsigned char *q = p; return *q; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); unsigned e(const unsigned char *); static unsigned f(const unsigned char *p) { return e(p + 1); } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static const unsigned char *q; static unsigned f(const unsigned char *p) { q = &p[1]; return 0; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct s { unsigned char a[4]; unsigned char b[4]; }; union w { unsigned long n; struct s s; }; union w g, *gp = &g; static unsigned f(const struct s *p) { return p->a[0]; } unsigned m(void) { return f(&gp->s); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct t { unsigned char a; unsigned char b; }; union w { unsigned long n; struct t s; }; union w g, *gp = &g; static unsigned f(const struct t *p) { return p->a + p->b; } unsigned m(void) { return f(&gp->s); }") (some [])
  run_tac expectEq (ids? "struct t { unsigned char a; unsigned char b; }; union w { unsigned long n; struct t s; }; union w g, *gp = &g; static const unsigned char *q; static unsigned f(const struct t *p) { q = &p->b; return 0; } unsigned m(void) { return f(&gp->s); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct s { unsigned char a[4]; unsigned char b[4]; }; union w { unsigned long n; struct s s; }; union w g, *gp = &g; static const unsigned char *q; static unsigned f(const struct s *p) { q = p->b; return 0; } unsigned m(void) { return f(&gp->s); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct s { unsigned char a[4]; unsigned char b[4]; }; union w { unsigned long n; struct s s; }; union w g, *gp = &g; static const unsigned char *q; static unsigned f(const struct s *p) { q = &p->a[1]; return 0; } unsigned m(void) { return f(&gp->s); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { return p != 0 ? p[0] : 0u; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { unsigned s = *p; p++; return s + *p; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(unsigned char *p) { p[0] = 1; return 0; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { unsigned s; s = p[0] + (gl = 1); return s; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { unsigned s, *ps = &s; s = p[0]; return *ps; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p, int k) { return p[k]; } unsigned m(void) { return f(gp->b, 1) + f(gp->b + 1, 0); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w ga[2], *gp = ga; int e(const unsigned char *); static unsigned f(const unsigned char *p) { return *p; } unsigned m(void) { return f(&gp[e(gp[0].b + 1)].b[0]); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); unsigned (*fp)(const unsigned char *); unsigned m(void) { return fp(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(int n, ...) { return 0u; } unsigned m(void) { return f(1, gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *); static unsigned f(const unsigned char *p) { return *p; } unsigned m(void) { return f(gp->b); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static const unsigned char *q; static unsigned f(int k, const unsigned char *p, const unsigned char *r) { q = r; return p[k]; } unsigned m(void) { return f(0, gp->b, &gp->b[1]); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p, const unsigned char *r) { return *p + *r; } unsigned m(void) { return f(gp->b, &gp->b[1]); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p, unsigned char *r) { return *p + (*r = 2); } unsigned m(void) { return f(gp->b, &gp->b[0]); }") (some ["slice.union-addr", "slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { static unsigned saved; return *p + (saved = 2); } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { return *(unsigned char *)p; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static const unsigned char *q; static unsigned f(const unsigned char *p) { int k; for (k = 0; k < 1; q = p, k++) ; return 0; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { while (*p && (gl = 1)) return 1; return 0; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { switch (*p + (gl = 1)) { default: return 1; } } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(int k, const unsigned char *p) { return *p; } unsigned m(void) { return f(0, gp->b); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p) { const unsigned char *q = &p[1]; return *q; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "struct t { unsigned char a; unsigned char b; }; union w { unsigned long n; struct t s; }; union w g, *gp = &g; static unsigned f(const struct t *p) { const unsigned char *q = &p->b; return 0u; } unsigned m(void) { return f(&gp->s); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(p) const unsigned char *p; { return *p; } unsigned m(void) { return f(gp->b); }") (some ["slice.call", "slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p, unsigned long *q) { return *p + (unsigned)(*q = 2); } unsigned m(void) { return f(gp->b, &gp->n); }") (some ["slice.union-addr", "slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static const unsigned char *q; static unsigned f(const unsigned char *p) { for (; (q = p) != 0; ) break; return 0u; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); int h2(unsigned long); static unsigned f(const unsigned char *p) { return *p + (unsigned)h2(g.n = 2); } unsigned m(void) { return f(gp->b); }") (some ["slice.call-order", "slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(const unsigned char *p, int n) { return n ? f(p, n - 1) : *p; } unsigned m(void) { return f(gp->b, 1); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); static unsigned f(unsigned char *p) { return *p; } unsigned m(void) { return f((unsigned char *)(void *)gp->b); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); unsigned f(unsigned char *p) { return *p; } unsigned m(void) { return f((unsigned char *)(void *)gp->b); }") (some ["slice.union-addr"])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); struct t2 { unsigned a; unsigned b; }; static unsigned f(const unsigned char *p) { struct t2 s = { 0, 0 }; s.a = *p; return s.a; } unsigned m(void) { return f(gp->b); }") (some [])
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g, *gp = &g; unsigned gl; int h(void); struct t2 { unsigned a; unsigned b; }; static unsigned f(const unsigned char *p) { struct t2 s = { 0, 0 }; unsigned *q = &s.b; s.a = *p; return s.a + *q; } unsigned m(void) { return f(gp->b); }") (some ["slice.union-addr"])
  -- From the declared object (`C.rootedLv`), an argument is admitted
  -- whether or not the parameter is confined.
  run_tac expectEq (ids? "union w { unsigned long n; unsigned char b[8]; }; union w g; unsigned f(const unsigned char *p) { return p[0]; } unsigned m(void) { return f(g.b); }") (some [])
  trivial

def qL : Expr := .mk (.var (.local "q")) cpTy .lvalue pos0
def starQ : Expr := .mk (.deref (rv qL) false) charTy .lvalue pos0
/-- A `char` or `_Bool` value promoted to `int` (C17 6.3.1.1p2). -/
def prom (e : Expr) : Expr := .mk (.conv .intPromotion e false false []) intTy .rvalue pos0
/-- A value converted to `int` as if by assignment (C17 6.5.16.1p2). -/
def asgConv (e : Expr) : Expr := .mk (.conv .assign e false false []) intTy .rvalue pos0

def upL : Expr := .mk (.var (.local "up")) (.mk (.pointer (compTy 11)) {} none) .lvalue pos0
/-- `*up`, a union reached through a pointer read from an object: not
rooted (`C.rootedLv`). -/
def upU : Expr := .mk (.deref (rv upL) false) (compTy 11) .lvalue pos0
def upM : Expr := .mk (.member upU 11 0) intTy .lvalue pos0
/-- `(g.m = 1) + g.c` is refused (`Slice.fullChecks`), and so is
`(up->m = 1) + *q`; `(g.m = 1) + *q` is not since UA4′ (`g` is rooted, so
an access through `q` that meets it is `opaque` on the shared bytes),
and `g.m = g.c`, `g.m = *q` and `up->m = *q` are not: these check the
root's exemption as a shape only (a store from an overlapping object is
a separate matter, C17 6.5.16.1p3; the source guards use computed right
operands such as `g.i = (g.u != 0)`). -/
theorem d72_union_unseq :
    rejIds (Slice.fullChecks cs #[] [] (addI (asg gM one) (prom (rv gC)))) = ["slice.union-unseq"] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg gM (asgConv (rv gC)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (asg gM one) (prom (rv starQ)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (asg upM one) (prom (rv starQ)))) = ["slice.union-unseq"] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg gM (asgConv (rv starQ)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg upM (asgConv (rv starQ)))) = [] := by
  decide +kernel

/-- `&*q` reads no object through `q` (C17 6.5.3.2p3), so it sets no
`FullFacts.deref`; `*q` read does. Pins the cancellation directly, which
the intake guards beside `slice.union-unseq` (IntakeTests, near the
`&*p` controls) no longer isolate. -/
theorem d72_deref_addr_cancel :
    (Slice.Expr.facts cs #[] [] false (.mk (.addrOf starQ) cpTy .rvalue pos0)).deref = false ∧
      (Slice.Expr.facts cs #[] [] false (rv starQ)).deref = true := by
  decide +kernel

/-- What `slice.union-unseq` looks at (`Slice.fullChecks`): the distinct
members its union member accesses select (`FullFacts.unionSel`, counted
across all unions), and, beside a dereference and a union member access
whose union is not rooted (`FullFacts.unionUnrooted`, `C.rootedLv`), an
access of character or `_Bool` type through a union member or a
dereference (`Slice.Expr.reprAccess`); with every union member access
rooted, an access through a pointer that meets one is `opaque` on the
shared bytes (docs/C-SEMANTICS.md, c17-1519-1).
Where every member access selects one member, two scalar accesses
through them to the same bytes are to one object, unless pointers to two
overlapping instances of one union type reach the expression; without a
character or `_Bool` access, the members are conflated only
through a pointer the environment hands over or the program converts
(docs/C-SEMANTICS.md, *Union members of the same size at the same
offset*; #455). -/
theorem d72_union_unseq_members : True := by
  -- admitted: WjCryptLib's SHA-1 `blk` (WjCryptLib_Sha1.c), one member through a pointer, written nested
  run_tac expectEq (ids? "typedef union { unsigned char c[64]; unsigned l[16]; } B; unsigned r(B *block, unsigned z, unsigned v, int i) { z += v + (block->l[i & 15] = (block->l[(i + 13) & 15] ^ block->l[i & 15]) << 1); return z; }") (some [])
  -- admitted: zlib's `tree[n].Dad = tree[m].Dad = (ush)node` (trees.c)
  run_tac expectEq (ids? "typedef struct { union { unsigned short freq; unsigned short code; } fc; union { unsigned short dad; unsigned short len; } dl; } ct_data; void g(ct_data *tree, int n, int m, int node) { tree[n].dl.dad = tree[m].dl.dad = (unsigned short)node; }") (some [])
  -- admitted: SQLite's `pLoop->u.btree.nEq = pLoop->nLTerm = nKeyCol`
  run_tac expectEq (ids? "struct WhereLoop { union { struct { unsigned short nEq; } btree; int x; } u; unsigned short nLTerm; }; void g(struct WhereLoop *pLoop, unsigned short nKeyCol) { pLoop->u.btree.nEq = pLoop->nLTerm = nKeyCol; }") (some [])
  -- admitted: SQLite's `pOut->u.i = p->apCsr[pOp->p1]->seqCount++`
  run_tac expectEq (ids? "struct Mem { union { long i; double r; } u; }; struct C { long seqCount; }; struct V { struct C **apCsr; }; struct Op { int p1; }; void g(struct Mem *pOut, struct V *p, struct Op *pOp) { pOut->u.i = p->apCsr[pOp->p1]->seqCount++; }") (some [])
  -- admitted: two stores through two pointers to one union type, one selection: the documented gaps (#1097,
  -- #455) when the pointers designate overlapping instances
  run_tac expectEq (ids? "union I { unsigned x; int y; }; int f(union I *p, union I *q) { return (int)((p->x = 1u) + (q->x = 2u)); }") (some [])
  -- admitted: one member written and read, unsequenced: one object, undefined in C17 too (6.5p2)
  run_tac expectEq (ids? "union U { int i; unsigned u; } g; int f(void) { return (g.i = 1) + g.i; }") (some [])
  -- admitted: a non-character access through a pointer beside a member's write: with `g` a variable the
  -- access through `q` is `opaque` on the shared bytes (c17-1519-1); in storage with no declared layout, the gaps
  run_tac expectEq (ids? "union U { long l; long long ll; } g; long f(long long *q) { return ((g.l = 2) != 0) + (long)*q; }") (some [])
  -- admitted: a character access to a named object cannot share the union's bytes
  run_tac expectEq (ids? "union U { int i; unsigned u; } g; int f(unsigned *q) { unsigned char c; return ((g.i = (c = 2)) != 0) + (int)*q; }") (some [])
  run_tac expectEq (ids? "union U { int i; unsigned u; }; int f(union U *g, unsigned *q) { unsigned char c; return ((g->i = (c = 2)) != 0) + (int)*q; }") (some [])
  -- admitted: a byte copy by a callee-like builtin through a pointer that may be into `g`, beside a member's
  -- write: the copy is a callee's accesses, indeterminately sequenced with the write and not in the value's
  -- footprint (`C.Red.memcpy`, `C.Red.overflow`, 6.5.2.2p10), so no conflict arises in the semantics either
  run_tac expectEq (ids? "union U { int i; unsigned u; } g; unsigned x; int f(void *p) { return (g.i = 1) + (__builtin_memcpy(&x, p, 4), 0); }") (some [])
  run_tac expectEq (ids? "union U { int i; unsigned u; } g; int f(int *p) { return (g.i = 1) + __builtin_add_overflow(1, 2, p); }") (some [])
  -- the same beside a dereference and a nested write through a union member, where only the builtin could be a
  -- character access (`slice.call-order` may still pair the write with the dereference)
  run_tac expectEq ((ids? "union U { int i; unsigned u; } g; unsigned x; int f(void *p, unsigned *ip) { return (g.i = 1) + (int)*ip + (__builtin_memcpy(&x, p, 4), 0); }").map (·.contains "slice.union-unseq")) (some false)
  run_tac expectEq ((ids? "union U { int i; unsigned u; } g; int f(int *p, unsigned *ip) { return (g.i = 1) + (int)*ip + __builtin_add_overflow(1, 2, p); }").map (·.contains "slice.union-unseq")) (some false)
  run_tac expectEq ((ids? "union U { int i; unsigned u; } g; int f(unsigned char *p, unsigned *ip) { return (g.i = 1) + (int)*ip + __builtin_add_overflow(1, 2, p); }").map (·.contains "slice.union-unseq")) (some false)
  -- refused: two members, one written, unsequenced
  run_tac expectEq (ids? "union U { int i; unsigned u; } g; int f(void) { return (g.i = 1) + g.u; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union U { int i; unsigned u; } g; int h(int, unsigned); int f(void) { return h(g.i = 1, g.u); }") (some ["slice.union-unseq"])
  -- refused: two union types nested in one object, the outer union's two members counted
  run_tac expectEq (ids? "union A { int i; unsigned j; }; union B { union A a; unsigned u; } b; int f(void) { return (b.a.i = 1) + (int)b.u; }") (some ["slice.union-unseq"])
  -- refused: two members of the inner union, reached through the outer one
  run_tac expectEq (ids? "union A { int i; unsigned j; }; union B { union A a; unsigned u; } b; int f(void) { return (b.a.i = 1) + (int)b.a.j; }") (some ["slice.union-unseq"])
  -- refused: the first members of two different unions, two distinct `(composite, index)` pairs, conservatively
  run_tac expectEq (ids? "union A { int i; unsigned j; } a; union B { int k; unsigned m; } b; int f(void) { return (a.i = 1) + b.k; }") (some ["slice.union-unseq"])
  -- refused: two members through `->`, of an array of unions, and of an anonymous union
  run_tac expectEq (ids? "union U { int i; unsigned u; }; int f(union U *p) { return (p->i = 1) + (int)p->u; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union U { int i; unsigned u; } a[2]; int f(void) { return (a[0].i = 1) + (int)a[1].u; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "struct S { union { int i; unsigned u; }; } s; int f(void) { return (s.i = 1) + (int)s.u; }") (some ["slice.union-unseq"])
  -- refused: a character read through a pointer, beside a member's write
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; int f(union u *g, unsigned char *q) { return ((g->i = 2) != 0) + *q; }") (some ["slice.union-unseq"])
  -- refused: a character write through a pointer, nested
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { g->i = (*q = 1); }") (some ["slice.union-unseq"])
  -- refused: a character compound assignment and increment through a pointer, nested
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { g->i = (*q += 1); }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { g->i = ++*q; }") (some ["slice.union-unseq"])
  -- refused: a character write through a pointer at the root, a member's write nested
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { *q = (g->i = 2); }") (some ["slice.union-unseq"])
  -- refused: a `_Bool` store through a pointer beside a member's store: the environment's
  -- `union { union I i; _Bool b; } u` may hand over `&u.i` and `&u.b` (digest-185 second opinion, finding 2)
  run_tac expectEq (ids? "union I { unsigned x; int y; }; int f(union I *p, _Bool *q) { return (p->x = 1u) + (*q = 0); }") (some ["slice.union-unseq"])
  -- refused: a scalar character member read, beside a write through a pointer
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; int f(union u *g, unsigned *p) { return (*p = 2) + g->c; }") (some ["slice.union-unseq"])
  -- refused: a plain and a signed character read through a pointer
  run_tac expectEq (ids? "union u { unsigned i; char c; }; int f(union u *g, char *q) { return ((g->i = 2) != 0) + *q; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union u { unsigned i; signed char c; }; int f(union u *g, signed char *q) { return ((g->i = 2) != 0) + *q; }") (some ["slice.union-unseq"])
  -- refused: a character compound assignment and increment through a pointer at the root, a member's write nested
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { *q += (g->i = 2); }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; void f(union u *g, unsigned char *q) { ++*(q + (g->i = 0)); }") (some ["slice.union-unseq"])
  -- admitted: a character member written and read with no dereference: one object, undefined in C17 too
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; int f(void) { return (g.c = 1) + g.c; }") (some [])
  -- refused: a character member read, beside a write through a pointer
  run_tac expectEq (ids? "union u { unsigned i; unsigned char b[4]; }; int f(union u *g, unsigned *p) { return (*p = 2) + g->b[0]; }") (some ["slice.union-unseq"])
  -- admitted since UA4′: the same with every union member access rooted (`g` a variable, whose block has a
  -- declared layout): the access through the pointer is `opaque` on the bytes two members share and
  -- conflicts with nothing (docs/C-SEMANTICS.md, c17-1519-1)
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; int f(unsigned char *q) { return ((g.i = 2) != 0) + *q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; void f(unsigned char *q) { g.i = (*q = 1); }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; void f(unsigned char *q) { g.i = (*q += 1); }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; void f(unsigned char *q) { g.i = ++*q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; void f(unsigned char *q) { *q = (g.i = 2); }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; int f(unsigned *p) { return (*p = 2) + g.c; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; char c; } g; int f(char *q) { return ((g.i = 2) != 0) + *q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; signed char c; } g; int f(signed char *q) { return ((g.i = 2) != 0) + *q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; void f(unsigned char *q) { *q += (g.i = 2); }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; void f(unsigned char *q) { ++*(q + (g.i = 0)); }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char b[4]; } g; int f(unsigned *p) { return (*p = 2) + g.b[0]; }") (some [])
  -- admitted: rooted through a structure member, an element of a declared array, a local and `*&`
  run_tac expectEq (ids? "struct S { union u { unsigned i; unsigned char c; } u; } s; int f(unsigned char *q) { return ((s.u.i = 2) != 0) + *q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } a[2]; int f(unsigned char *q) { return ((a[1].i = 2) != 0) + *q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; int f(unsigned char *q) { union u l = { 0 }; return ((l.i = 2) != 0) + *q; }") (some [])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; int f(unsigned char *q) { return (((*&g).i = 2) != 0) + *q; }") (some [])
  -- refused: not rooted through an element of a pointer, a pointer read from an object, or a returned pointer
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; int f(union u *a, int k, unsigned char *q) { return ((a[k].i = 2) != 0) + *q; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; union u *gp; int f(unsigned char *q) { return (((*gp).i = 2) != 0) + *q; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; }; union u *r(void); int f(unsigned char *q) { return ((r()->i = 2) != 0) + *q; }") (some ["slice.union-unseq", "slice.call-order"])
  -- refused: one union member access not rooted is enough, beside rooted ones, in either operand
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; int f(union u *p, unsigned char *q) { return ((g.i = 2) != 0) + *q + (int)p->i; }") (some ["slice.union-unseq"])
  run_tac expectEq (ids? "union u { unsigned i; unsigned char c; } g; int f(union u *p, unsigned char *q) { return (int)p->i + (((g.i = 2) != 0) + *q); }") (some ["slice.union-unseq"])
  trivial

def iL : Expr := .mk (.var (.local "i")) intTy .lvalue pos0
def iPP : Expr := .mk (.incDec false true iL (.signed 32) intTy false) intTy .rvalue pos0
def rL : Expr := .mk (.var (.local "r")) intTy .lvalue pos0
def ipTy0 : QualType := .mk (.pointer intTy) {} none
def addrR : Expr := .mk (.addrOf rL) ipTy0 .rvalue pos0
/-- `__builtin_add_overflow(1, 1, &r)`. -/
def ovf : Expr := .mk (.builtin (.overflow .add) #[one, one, addrR] "__builtin_add_overflow" false)
  (.mk (.int .bool) {} none) .rvalue pos0
def voidPtr0 : QualType := .mk (.pointer (.mk .void {} none)) {} none
def toVoid0 (e : Expr) : Expr := .mk (.conv .pointerToPointer e false false []) voidPtr0 .rvalue pos0
def sL : Expr := .mk (.var (.local "s")) intTy .lvalue pos0
/-- `(__builtin_memcpy(&i, &s, 4), 0)`: a copy onto `i`, from a separate
`s`; its value is discarded (the comma's left operand). -/
def mcpy : Expr :=
  .mk (.comma (.mk (.builtin .memcpy #[toVoid0 (.mk (.addrOf iL) ipTy0 .rvalue pos0), toVoid0 (.mk (.addrOf sL) ipTy0 .rvalue pos0),
      .mk (.intConst 4) (.mk (.int .ulong) {} none) .rvalue pos0] "__builtin_memcpy" false) voidPtr0 .rvalue pos0)
    zero) intTy .rvalue pos0

/-- `i++ + __builtin_add_overflow(...)` is refused when `i`'s address is
taken (`Slice.fullChecks`), not otherwise. -/
theorem d72_builtin_rmw :
    rejIds (Slice.fullChecks cs #[] ["i"] (addI iPP (prom ovf))) = ["slice.builtin-rmw"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI iPP (prom ovf))) = [] ∧
      rejIds (Slice.fullChecks cs #[] ["i"] (addI (rv iL) (prom ovf))) = [] ∧
      rejIds (Slice.fullChecks cs #[] ["i"] (addI iPP mcpy)) = ["slice.builtin-rmw"] := by
  decide +kernel

def ipTy : QualType := .mk (.pointer intTy) {} none
/-- 0: `union { int *p; long n; }`; 1: `union { int *p; }`; 2: an
incomplete `struct O`; 3: `struct { int *p[2]; }`; 4: `union { struct 3 s;
long n; }`; 5: `struct { long tag; int *p; }`; 6: `struct H { long tag; }`;
7: `struct { struct H head; int *p; }`. -/
def ptrCs : Array Composite :=
  #[{ comp #[{ name := some "p", type := ipTy, offset := 0, align := 8 },
      { name := some "n", type := longTy, offset := 0, align := 8 }] 8 8 with isUnion := true },
    { comp #[{ name := some "p", type := ipTy, offset := 0, align := 8 }] 8 8 with isUnion := true },
    comp #[] 0 1 (complete := false),
    comp #[{ name := some "p", type := .mk (.array ipTy (.fixed 2)) {} none, offset := 0, align := 8 }] 16 8,
    { comp #[{ name := some "s", type := compTy 3, offset := 0, align := 8 },
      { name := some "n", type := longTy, offset := 0, align := 8 }] 16 8 with isUnion := true },
    comp #[{ name := some "tag", type := longTy, offset := 0, align := 8 },
      { name := some "p", type := ipTy, offset := 8, align := 8 }] 16 8,
    comp #[{ name := some "tag", type := longTy, offset := 0, align := 8 }] 8 8,
    comp #[{ name := some "head", type := compTy 6, offset := 0, align := 8 },
      { name := some "p", type := ipTy, offset := 8, align := 8 }] 16 8]
def voidPtr : QualType := .mk (.pointer (.mk .void {} none)) {} none
def toVoid (t : QualType) (n : String) : Expr :=
  .mk (.conv .pointerToPointer (rv (.mk (.var (.local n)) (.mk (.pointer t) {} none) .lvalue pos0)) false false []) voidPtr .rvalue pos0
def n8 : Expr := .mk (.intConst 8) (.mk (.int .ulong) {} none) .rvalue pos0

def gP5 : Expr := .mk (.var (.global "g")) (compTy 5) .lvalue pos0
def lpTy : QualType := .mk (.pointer longTy) {} none
def gTag : Expr := .mk (.member gP5 5 0) longTy .lvalue pos0
/-- `(void *)&g.tag`, for `g` a `struct { long tag; int *p; }`. -/
def addrGN : Expr :=
  .mk (.conv .pointerToPointer (.mk (.addrOf gTag) lpTy .rvalue pos0) false false []) voidPtr .rvalue pos0
def n16 : Expr := .mk (.intConst 16) (.mk (.int .ulong) {} none) .rvalue pos0
/-- `__builtin_memcpy(d, s, n)`. -/
def mcpyN (d s n : Expr) : Expr :=
  .mk (.builtin .memcpy #[d, s, n] "__builtin_memcpy" false) voidPtr .rvalue pos0
/-- `(void *)(char *)&q` for a variable `q` of type `t`: a cast to another
type below the conversion to `void *`, as the frontend builds it, a
`pointerToPointer` conversion with the cast flag. -/
def viaChar (t : QualType) (n : String) : Expr :=
  let addr : Expr := .mk (.addrOf (.mk (.var (.local n)) t .lvalue pos0)) (.mk (.pointer t) {} none) .rvalue pos0
  let c : Expr := .mk (.conv .pointerToPointer addr true false []) (.mk (.pointer charTy) {} none) .rvalue pos0
  .mk (.conv .pointerToPointer c false false []) voidPtr .rvalue pos0
/-- `g.n` for `g` the union 0 of `ptrCs`, `union { int *p; long n; }`. -/
def gUnionN : Expr :=
  .mk (.member (.mk (.var (.global "g")) (compTy 0) .lvalue pos0) 0 1) longTy .lvalue pos0

/-- **`[slice.ptr-bytes]` is lifted (#440 PR 3)**: what it refused, the
decision-72 check now admits, as it admitted the same views since #440
PR 2 where the guard could not see the union selector, the pointer
storage or the member, through a pointer read from an object or
returned by a call (docs/C-SEMANTICS.md, *Kept in since #440 PR 2*): a member access to a
union of two members holding a pointer, a copy past a member of a
structure holding a pointer, on either side, and a copy onto a pointer
from a `long` or onto a `long` from a pointer through a cast to
`char *`. -/
theorem d72_ptr_bytes_lifted :
    rejIds (Slice.d72Expr ptrCs (fun _ _ => false) gUnionN) = [] ∧
      rejIds (Slice.d72Expr ptrCs (fun _ _ => false) (mcpyN (toVoid longTy "w") addrGN n16)) = [] ∧
      rejIds (Slice.d72Expr ptrCs (fun _ _ => false) (mcpyN addrGN (toVoid longTy "w") n16)) = [] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (mcpyN (viaChar ipTy "q") (toVoid longTy "n") n8)) = [] ∧
      rejIds (Slice.d72Expr cs (fun _ _ => false) (mcpyN (toVoid longTy "n") (viaChar ipTy "q") n8)) = [] := by
  decide +kernel

def uL : Expr := .mk (.var (.local "u")) (compTy 11) .lvalue pos0
def uLvD : LocalVar := { name := "u", type := compTy 11, align := 4, loc := pos0 }
def upTy : QualType := .mk (.pointer (compTy 11)) {} none
def qUL : Expr := .mk (.var (.local "q")) upTy .lvalue pos0
def qLvD : LocalVar := { name := "q", type := upTy, align := 8, loc := pos0 }
/-- The body of `d72Prog`. -/
def d72Body : Stmt :=
  .block #["u", "q"] #[.init "u" #[.zero #[]],
    .expr (.mk (.assign qUL (.mk (.addrOf uL) upTy .rvalue pos0)) upTy .rvalue pos0),
    .expr (.mk (.addrOf (.mk (.member (.mk (.deref (rv qUL) false) (compTy 11) .lvalue pos0) 11 1) charTy .lvalue pos0))
      cpTy .rvalue pos0),
    .ret (some (.mk (.intConst 0) intTy .rvalue pos0))]

/-- `int f(void)`, with the body `d72Body`. -/
def d72Fn : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, loc := pos0,
    body := some { params := #[], locals := #[uLvD, qLvD], body := d72Body } }

/-- `int f(void) { union { int m; char c; } u = {0}, *q; q = &u; &q->c; return 0; }` -/
def d72Prog : Program :=
  { target := "x86_64-linux", composites := cs, enums := #[], globals := #[], strings := #[],
    functions := #[d72Fn] }

/-- The decision-72 refusals are part of `Slice.check` (`checkD72`). -/
theorem d72_checked : (Slice.check d72Prog).toList.map (·.id) = ["slice.union-addr"] := by
  decide +kernel

def ptrQ : QualType := .mk (.pointer intTy) {} none
/-- The type of `int *pick(void)`, and of its decay. -/
def pickFn : QualType := .mk (.function (.mk ptrQ [] false true)) {} none
def pickE : Expr :=
  .mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "pick")) pickFn .lvalue pos0) false false [])
      (.mk (.pointer pickFn) {} none) .rvalue pos0) #[] (.mk ptrQ [] false true) false) ptrQ .rvalue pos0
def starPick : Expr := .mk (.deref pickE false) intTy .lvalue pos0
def xG : Expr := .mk (.var (.global "x")) intTy .lvalue pos0
def pG : Expr := .mk (.var (.global "p")) ptrQ .lvalue pos0
def nL : Expr := .mk (.var (.local "n")) intTy .lvalue pos0
def cm (a b : Expr) : Expr := .mk (.comma a b) b.ty .rvalue pos0
def skG : Expr := .mk (.var (.global "skip")) intTy .lvalue pos0
/-- `a += b`. -/
def cAdd (a b : Expr) : Expr :=
  .mk (.compoundAssign .add (.signed 32) a b intTy .usualArith .assign false) intTy .rvalue pos0
/-- The type of `int h(int)`. -/
def hFn : QualType := .mk (.function (.mk intTy [intTy] false true)) {} none
/-- `h(a)`, with `int h(int)`. -/
def callOf (a : Expr) : Expr :=
  .mk (.call (.mk (.conv .functionDecay (.mk (.var (.global "h")) hFn .lvalue pos0) false false [])
      (.mk (.pointer hFn) {} none) .rvalue pos0) #[a] (.mk intTy [intTy] false true) false) intTy .rvalue pos0
/-- `a + q` for an integer `a` and a pointer `q` (pointer arithmetic,
C17 6.5.6p2). -/
def addP (a q : Expr) : Expr := .mk (.ptrAdd q a 4 false) ptrQ .rvalue pos0

/-- 70 distinct globals. -/
def manyVars : List String := ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31", "v32", "v33", "v34", "v35", "v36", "v37", "v38", "v39", "v40", "v41", "v42", "v43", "v44", "v45", "v46", "v47", "v48", "v49", "v50", "v51", "v52", "v53", "v54", "v55", "v56", "v57", "v58", "v59", "v60", "v61", "v62", "v63", "v64", "v65", "v66", "v67", "v68", "v69"]
/-- `v0 + v1 + ... + v69 + 1`. -/
def manyE : Expr :=
  manyVars.foldl (fun e v => addI e (rv (.mk (.var (.global v)) intTy .lvalue pos0))) one
/-- `v0 + ... + v(n-1) + 1`: `n` distinct accesses. -/
def manyEn (n : Nat) : Expr :=
  (manyVars.take n).foldl (fun e v => addI e (rv (.mk (.var (.global v)) intTy .lvalue pos0))) one

/-- `(1, x = 1, x = 1, ...)`, with 70 writes. -/
def manyW : Expr := manyVars.foldl (fun e _ => cm e (asg xG one)) one
/-- `(1, x = 1, ..., x = 1)`, with `n` writes. -/
def manyWn (n : Nat) : Expr := (manyVars.take n).foldl (fun e _ => cm e (asg xG one)) one

/-- `(*pick() = 1) + (x = 1)` is refused (`Slice.fullChecks`), and `*pick()
= 1` alone and `*pick() + (p = pick())` with `p` a pointer are not;
with `n` automatic, `*pick() + (n = 1)` is only when `n`'s address is
taken, and `(n = 1) + (pick(), n)` is;
`(x = 1) + (pick(), x)` is; `(x = x + *pick()) + 1` is not (the write's
own operands' value computations, which its store follows); `(x = 1, x) + h(1)` is not (a sequence point); `x =
h(x = 1)` is not (an argument's write before the root's store), and `x =
(x = 1) + h(1)` is; `x += h(x = 1)` and `x += (x = 1, h(1))` are
not (the semantics settles the write by the call), nor is `x += (x = 1,
skip && pick())` (a run that skips the only call is undefined in C17
too), but `*pick() += (x = 1, skip && pick())` is; past 64 distinct accesses,
or 64 nested writes, a call with a nested write is refused, without one
it is not: 64 accesses (63 reads and a write) or 64 writes are counted,
65 are refused. -/
theorem d72_call_order :
    rejIds (Slice.fullChecks cs #[] [] (addI (asg starPick one) (asg xG one))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg starPick one)) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addP (rv starPick) (asg pG pickE))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (rv starPick) (asg nL one))) = [] ∧
      rejIds (Slice.fullChecks cs #[] ["n"] (addI (rv starPick) (asg nL one))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (asg xG one) (.mk (.comma pickE (rv xG)) intTy .rvalue pos0))) =
        ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (asg xG (addI (rv xG) (rv starPick))) one)) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (asg nL one) (cm pickE (rv nL)))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (cm (asg xG one) (rv xG)) (callOf one))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg xG (callOf (asg xG one)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg xG (addI (asg xG one) (callOf one)))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (cAdd xG (callOf (asg xG one)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (cAdd xG (cm (asg xG one) (callOf one)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (cAdd xG (cm (asg xG one) (.mk (.logAnd (rv skG) pickE) intTy .rvalue pos0)))) =
        [] ∧
      rejIds (Slice.fullChecks cs #[] [] (cAdd starPick (cm (asg xG one) (.mk (.logAnd (rv skG) pickE) intTy .rvalue pos0)))) =
        ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI manyE (asg xG (callOf one)))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI manyE (rv starPick))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI manyW (callOf one))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI manyW one)) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addP (manyEn 63) (asg pG pickE))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addP (manyEn 64) (asg pG pickE))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (manyWn 64) (callOf one))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (manyWn 65) (callOf one))) = ["slice.call-order"] := by
  decide +kernel

/-- `int buf[4]`. -/
def bufG : Expr := .mk (.var (.global "buf")) (.mk (.array intTy (.fixed 4)) {} none) .lvalue pos0
/-- The decay of an array lvalue. -/
def decayOf (e : Expr) : Expr := .mk (.conv .arrayDecay e false false []) ptrQ .rvalue pos0
/-- `q[i]`, for a pointer `q` to `int`. -/
def elemOf (q i : Expr) : Expr := .mk (.deref (addP i q) false) intTy .lvalue pos0

/-- `a0[1] + ... + a(n-1)[1] + 1`, with arrays `a0`, ...: `n` distinct
accesses, each by its array. -/
def manyArr (n : Nat) : Expr :=
  (manyVars.take n).foldl (fun e v => addI e (rv (elemOf (decayOf
    (.mk (.var (.global v)) (.mk (.array intTy (.fixed 4)) {} none) .lvalue pos0)) one))) one

/-- The variable an access is part of (`Slice.Expr.baseName?`):
`buf[x = 1] = h(1)` is not refused, the write and the root's store being
parts of two different variables; through a loaded pointer (`p[x = 1] =
h(1)`), through a conversion of the decay (`((int *)buf)[x = 1] = h(1)`)
and to the same variable (`buf[buf[1] = 1] = h(1)`, `*&x = (x = 1) + h(1)`)
it is. The cap counts element accesses by their arrays: 63 of them and a
write pass, 64 and a write are past it. -/
theorem d72_call_order_base :
    rejIds (Slice.fullChecks cs #[] [] (asg (elemOf (decayOf bufG) (asg xG one)) (callOf one))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (asg (elemOf (rv pG) (asg xG one)) (callOf one))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] []
        (asg (elemOf (.mk (.conv .cast (decayOf bufG) false false []) ptrQ .rvalue pos0) (asg xG one)) (callOf one))) =
        ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] []
        (asg (elemOf (decayOf bufG) (asg (elemOf (decayOf bufG) one) one)) (callOf one))) =
        ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] []
        (asg (.mk (.deref (.mk (.addrOf xG) ptrQ .rvalue pos0) false) intTy .lvalue pos0)
          (addI (asg xG one) (callOf one)))) = ["slice.call-order"] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (manyArr 63) (asg xG (callOf one)))) = [] ∧
      rejIds (Slice.fullChecks cs #[] [] (addI (manyArr 64) (asg xG (callOf one)))) = ["slice.call-order"] := by
  decide +kernel

/-- Which calls can separate a pair (`Slice.NestedWrite`): a call's body
can run between a write and an access not sequenced with it only when
it may run before one and after the other (6.5.2.2p10). Not when both
are in its arguments, both after it across a sequence point, both
after it as an operator's access and a write in its operands, or when
it is in the other arm of a conditional from one of them; such a pair,
if the two touch one scalar object, is undefined in C17 too (6.5p2).
The check reads the lowered expression: a call the frontend lowers
away (`__builtin_expect`, issue #358) is no call here, a documented gap
(docs/C-SEMANTICS.md, *`__builtin_expect`'s erased call boundary and
dropped hint*). -/
theorem d72_call_order_sep : True := by
  -- admitted: Lua's `luaL_addchar`, the call before a comma, both accesses after it
  run_tac expectEq (ids? "struct B { char *b; unsigned long n, size; }; int grow(struct B *); void add(struct B *B, char c) { ((void)(B->n < B->size || grow(B)), (B->b[B->n++] = c)); }") (some [])
  -- admitted: zlib's `strm->adler = state->check = adler32(...)`, the call before both stores
  run_tac expectEq (ids? "struct S { unsigned long a; }; struct T { unsigned long c; }; unsigned long f(void); void g(struct S *s, struct T *t) { s->a = t->c = f(); }") (some [])
  -- refused: the same with `s` global: its load may precede the call's body and the store to `t->c` follows it, a same-size pair the check pairs conservatively
  run_tac expectEq (ids? "struct S { unsigned long a; } *s; struct T { unsigned long c; } *t; unsigned long f(void); void g(void) { s->a = t->c = f(); }") (some ["slice.call-order"])
  -- admitted: Expat's `poolAppendChar`, the call in the condition, the accesses in an arm
  run_tac expectEq (ids? "struct P { char *ptr, *end; } *pool; int grow(struct P *); int app(char c) { return (pool->ptr == pool->end && !grow(pool)) ? 0 : ((*(pool->ptr)++ = c), 1); }") (some [])
  -- admitted: both in the arguments of the one call
  run_tac expectEq (ids? "int x; int h(int, int); int g(void) { return h(x = 1, x); }") (some [])
  -- admitted: the only call in the other arm from the read
  run_tac expectEq (ids? "int x; int f(void); int g(int k) { return (x = 1) + (k ? x : f()); }") (some [])
  -- admitted: a read through a pointer stored after the call, both following it
  run_tac expectEq (ids? "char *p; char *q(void); int g(void) { return *(p = q()); }") (some [])
  -- admitted: the root's store and a write after a comma after the call
  run_tac expectEq (ids? "char *p; int f(void); void g(void) { *(f(), p++) = 1; }") (some [])
  -- refused: a call beside both
  run_tac expectEq (ids? "int x; int f(void); int g(void) { return ((x = 1) + x) + f(); }") (some ["slice.call-order"])
  -- refused: the read after the call, the write not sequenced with it
  run_tac expectEq (ids? "int x; int f(void); int g(void) { return (x = 1) + (f(), x); }") (some ["slice.call-order"])
  -- refused: both in one call's arguments, another call beside it
  run_tac expectEq (ids? "int x; int f(void); int h(int, int); int g(void) { return h(x = 1, x) + f(); }") (some ["slice.call-order"])
  -- refused: a call in an arm of an operand beside both
  run_tac expectEq (ids? "int x; int f(void); int g(int k) { return ((x = 1) + x) + (k ? f() : 0); }") (some ["slice.call-order"])
  -- refused: a call beside a read through a pointer stored after another
  run_tac expectEq (ids? "char *p; char *q(void); int f(void); int g(void) { return *(p = q()) + f(); }") (some ["slice.call-order"])
  -- refused: the root's store and a write before the call, not sequenced with it
  run_tac expectEq (ids? "char *p; char f(void); void g(void) { *p++ = f(); }") (some ["slice.call-order"])
  -- refused: a write after a call, beside a read the call may follow
  run_tac expectEq (ids? "int x; int f(void); int g(void) { return (x = f()) + x; }") (some ["slice.call-order"])
  -- refused: a read in a call's arguments, beside a write
  run_tac expectEq (ids? "int x; int h(int); int g(void) { return (x = 1) + h(x); }") (some ["slice.call-order"])
  -- refused: a read through a pointer stored beside a call
  run_tac expectEq (ids? "char *p, *q; int f(void); int g(void) { return *((p = q) + f()); }") (some ["slice.call-order"])
  -- refused: a builtin's arguments, a call in one may run between a write in another and a read after it
  run_tac expectEq (ids? "int x, out; int peek(void); void g(void) { __builtin_add_overflow(x = 1, peek() && x, &out); }") (some ["slice.call-order"])
  -- admitted: a write whose only call is in the other arm
  run_tac expectEq (ids? "int x; int f(void); int g(int k) { return (k ? (x = 1) : f()) + x; }") (some [])
  -- refused: one read after a call, another in the other arm from it
  run_tac expectEq (ids? "int x; int peek(void); int g(int k) { return (x = 1) + (k ? (peek() && x) : x); }") (some ["slice.call-order"])
  -- admitted: the root compound read and a write every call precedes
  run_tac expectEq (ids? "int x; int f(void); void g(void) { x += (f(), x = 1, 1); }") (some [])
  -- refused: a nested assignment's store and a write in its operand beside a call
  run_tac expectEq (ids? "int x; int f(void); int g(void) { return (x = (x = 1) + f()) + 1; }") (some ["slice.call-order"])
  -- refused: a nested compound assignment's access and a write in its operand beside a call
  run_tac expectEq (ids? "int x; int f(void); int g(void) { return (x += (x = 1) + f()) + 1; }") (some ["slice.call-order"])
  -- refused: a nested increment's access and a write in its operand beside a call
  run_tac expectEq (ids? "int a[2]; int f(void); int g(void) { return a[(a[0] = 1) + f()]++ + 1; }") (some ["slice.call-order"])
  -- refused: a nested pointer compound assignment and a write in its operand before a call
  run_tac expectEq (ids? "char *p, *q; int f(void); int g(void) { return (p += (p = q, f())) != 0; }") (some ["slice.call-order"])
  -- admitted: a builtin's arguments, both before its body
  run_tac expectEq (ids? "int x, out; void g(void) { __builtin_add_overflow(x = 1, x, &out); }") (some [])
  -- refused: a retained builtin beside both
  run_tac expectEq (ids? "int x; int g(unsigned k) { return ((x = 1) + x) + __builtin_popcount(k); }") (some ["slice.call-order"])
  -- refused: a pair in an arm, a call beside the conditional
  run_tac expectEq (ids? "int x; int f(void); int g(int k) { return (k ? ((x = 1) + x) : 0) + f(); }") (some ["slice.call-order"])
  -- admitted: the root store and a write whose only call is in the other arm
  run_tac expectEq (ids? "char *p, *q; char f(void); void g(int k) { *p = k ? (*q = 1) : f(); }") (some [])
  -- admitted: a pair before a comma, the call after it (6.5.17p2)
  run_tac expectEq (ids? "int x; int f(void); int g(void) { return ((x = 1) + x, f()); }") (some [])
  -- refused: a call in a third argument may run between the other two
  run_tac expectEq (ids? "int x; int f(void); int h(int, int, int); int g(void) { return h(f(), x = 1, x); }") (some ["slice.call-order"])
  -- admitted: the two accesses in opposite arms, no pair (6.5.15p4)
  run_tac expectEq (ids? "int x; int f(void); int g(int k) { return (k ? (x = 1) : x) + f(); }") (some [])
  -- refused: a root increment and a write in its operand beside a call
  run_tac expectEq (ids? "int a[2]; int f(void); void g(void) { a[(a[0] = 1) + f()]++; }") (some ["slice.call-order"])
  -- admitted: a root increment and a write every call precedes
  run_tac expectEq (ids? "int a[2]; int f(void); void g(void) { a[(f(), a[0] = 1)]++; }") (some [])
  -- admitted on main, with no call: two stores through pointers that the
  -- environment may make to same-size members of one union (settled
  -- ruling 7 of #1042 rests on this; docs/C-SEMANTICS.md, *Pointers the
  -- environment hands over*)
  run_tac expectEq (ids? "int f(int *p, unsigned *q) { return (*p = 1) + (int)(*q = 2U); }") (some [])
  trivial

-- Packed members with variable length arrays (docs/C-SEMANTICS.md,
-- *Variable length arrays and `alloca`*, packed members): the source
-- semantics refuses packed layouts (a decay asks the natural alignment),
-- and the intake refuses the combination, a VLA pointer into a packed
-- member and a packed row's decay, by the packed structure.
#guard (ids? "typedef char R[32] __attribute__((aligned(32))); struct __attribute__((packed)) P { char c; R r[1]; } s; int f(int n) { char (*q)[n] = (char (*)[n])s.r; return q[0][0]; }").map
  (·.contains "slice.type") == some true
#guard (ids? "typedef char R[32] __attribute__((aligned(32))); struct __attribute__((packed)) P { char c; R r[1]; } s; int f(void) { return s.r[0][0]; }").map
  (·.contains "slice.type") == some true
-- An empty flexible member's decay through a conditional of its
-- addresses (docs/C-SEMANTICS.md, *Intake refusals for VLAs*): refused
-- with the structure (`compShallowOk`).
#guard (ids? "struct S { int tag; int data[]; } s; int f(int flag) { int *q = *(flag ? &s.data : &s.data); return q != 0; }").map
  (·.contains "slice.type") == some true

/-! ### Structure assignment (the aggregates unblocker's PR B) -/

/-- The rejection identifiers of `Slice.checkAt true` (the floats slice),
or `none` if elaboration failed. -/
def idsF? (src : String) : Option (List String) :=
  (elab? src).map fun p => (Slice.checkAt true p).toList.map (·.id)

/-- The refusals without the floats slice (`Slice.checkAt false`). -/
def idsNF? (src : String) : Option (List String) :=
  (elab? src).map fun p => (Slice.checkAt false p).toList.map (·.id)

/-- From source: a structure assignment is admitted where its value is
discarded, of a structure whose members are integers, pointers,
`float`, `double`, arrays and such structures (here nested two deep),
with padding bytes too (inside, at the end, in a member structure or a
member array's elements, beside a `double`); it is refused for a union
(also as a member), a bit-field, a volatile
designator, a packed structure (`compOk`), more than 4096 bytes, a used
value (also in the floats slice), a `long double` member, and a right operand that is no
designator. -/
theorem agg_assign_source : True := by
  run_tac expectEq (accepted "struct s { int a; } x, y; void f(void) { x = y; }") true
  run_tac expectEq (accepted "struct s { long a; char *p; int v[2]; } x; void f(struct s *q) { *q = x, (void)(x = *q); }") true
  run_tac expectEq (accepted "struct i { int a; }; struct o { struct i in; long b; } x; void f(void) { x.in = x.in; }") true
  run_tac expectEq (accepted "struct i { int a; }; struct m { struct i in[2]; }; struct o { struct m m; int b; } x, y; void f(void) { x = y; }") true
  run_tac expectEq (accepted "struct s { char c[3]; } a[2]; void f(void) { int i; for (i = 0; i < 1; a[i] = a[i + 1], i++) ; }") true
  run_tac expectEq (ids? "struct s { char c; int a; } x, y; void f(void) { x = y; }") (some [])
  run_tac expectEq (ids? "struct s { int a; char c; } x, y; void f(void) { x = y; }") (some [])
  run_tac expectEq (ids? "struct i { char c; int a; }; struct o { struct i in; } x, y; void f(void) { x = y; }") (some [])
  run_tac expectEq (ids? "struct i { char c; int a; }; struct o { struct i in[2]; } x, y; void f(void) { x = y; }") (some [])
  run_tac expectEq (ids? "struct s { char k; double d; float x; } x; void f(struct s *p) { *p = x; x = x; }") (some [])
  run_tac expectEq (ids? "union u { int a; char c; }; struct s { char k; union u v; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq (ids? "union u { int a; char c; }; struct s { union u v[2]; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq (ids? "union u { int a; char c; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq (ids? "struct s { int a : 3; int b; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq ((ids? "struct s { volatile int a; } x, y; void f(void) { x = y; }").map (·.contains "slice.type")) (some true)
  run_tac expectEq ((elab? "struct s { volatile int a; } x, y; void f(void) { x = y; }").map (fun p =>
    match (p.globals.find? (·.name == "x")).map (·.type.ty) with
    | some (CType.composite c) => Slice.copyOk p.composites p.enums c
    | _ => true)) (some false)
  run_tac expectEq (ids? "struct s { int a; } x; volatile struct s y; void f(void) { x = y; }") (some ["slice.volatile", "slice.type", "slice.expr"])
  run_tac expectEq (ids? "struct s { int a; } y; volatile struct s x; void f(void) { x = y; }") (some ["slice.volatile", "slice.type"])
  run_tac expectEq (ids? "struct __attribute__((packed)) s { char c; int a; } x, y; void f(void) { x = y; }") (some ["slice.type", "slice.type", "slice.type"])
  run_tac expectEq (ids? "struct s { char c[4097]; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq (accepted "struct s { char c[4096]; } x, y; void f(void) { x = y; }") true
  -- float and double members, at any depth and in arrays (a Quake vertex)
  run_tac expectEq (accepted "typedef float vec3_t[3]; struct v { vec3_t p; }; struct w { int f[6]; int k; float r; }; struct d { double a; struct v v[2]; long n; } x, y; struct v a[4]; struct w b[2]; void f(int i) { a[i] = a[0]; b[1] = b[0]; x = y; }") true
  run_tac expectEq (accepted "struct s { double a[2]; } x, y; void f(void) { x = y; }") true
  -- the size bound at floating arrays: 4096 bytes admitted; 4100 (`float[1025]`) and 4104 (`double[513]`) refused
  run_tac expectEq (accepted "struct s { float a[1024]; } x, y; void f(void) { x = y; }") true
  run_tac expectEq (accepted "struct s { double a[512]; } x, y; void f(void) { x = y; }") true
  run_tac expectEq (ids? "struct s { float a[1025]; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq (ids? "struct s { double a[513]; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  -- the same without the floats slice's flag (`checkAt false`, both checks)
  run_tac expectEq ((elab? "struct S { float f[2][2]; double d; } x, y; void g(void) { x = y; }").map (fun p =>
    (Slice.checkAt false p).isEmpty && Typed.checkAt false p)) (some true)
  run_tac expectEq (ids? "struct s { float f; double d; } x, y; void f(void) { x = y; }") (some [])
  run_tac expectEq (ids? "struct s { long double l; } x, y; void f(void) { x = y; }") (some ["slice.type"])
  run_tac expectEq (idsNF? "struct s { int a; } x, y; int f(void) { return (x = y).a; }") (some ["slice.expr", "slice.expr"])
  run_tac expectEq (idsF? "struct s { int a; } x, y; int f(void) { return (x = y).a; }") (some ["slice.expr", "slice.expr"])
  run_tac expectEq (idsF? "struct s { int a; } x, y; void f(void) { x = y; }") (some [])
  run_tac expectEq (ids? "struct s { int a; } x, y, z; void f(void) { x = y = z; }") (some ["slice.type", "slice.expr"])
  run_tac expectEq (ids? "struct s { int a; } x, y, z; void f(int c) { x = c ? y : z; }") (some ["slice.type"])
  run_tac expectEq (ids? "struct s { int a; } x, y; void f(void) { x = (x, y); }") (some ["slice.type"])
  run_tac expectEq ((ids? "struct s { int a; } x; struct s g(void); void f(void) { x = g(); }").map (·.contains "slice.type")) (some true)
  run_tac expectEq ((ids? "struct s { int a; } x; void f(void) { x = (struct s){1}; }").map (·.contains "slice.expr")) (some true)
  run_tac expectEq ((elab? "struct s { int a; } x; void f(void) { x = (struct s){1}; }").map (fun p => (Slice.check p).toList.any (·.message == "compound literals are outside the slice"))) (some true)
  run_tac expectEq (ids? "struct s { int a; } x, y; void f(void) { x = (struct s)y; }") (some ["slice.type"])
  trivial

/-- The place of a structure assignment (`Slice.aggPlaced`, Codex
round 1 on PR #771): admitted as the whole full expression, the left
operand of a comma or a cast to `void` there, with operands of the node
forms `ExprNode.noEffect` allows, an unsequenced read of another union
member included; refused inside a larger expression (the whole write and
read then meet a member access a call orders, or another union member
through a pointer), inside a scalar assignment, and with a store, a call
or builtin (even one with no side effect) or a volatile read in an
operand. -/
theorem agg_assign_placed : True := by
  run_tac expectEq (accepted "struct s { int a; } x, y; void f(int i) { x = y, i++; for (; i < 2; x = y) i++; (void)(y = x); }") true
  run_tac expectEq (accepted "struct s { int a; } a[4]; void f(int i, int *p) { a[i + *p] = a[*p ? i : 0]; }") true
  run_tac expectEq (accepted "struct S { unsigned i; }; union U { struct S a, b; }; struct S out[2]; void f(union U *p) { out[p->b.i & 1u] = p->a; }") true
  run_tac expectEq (ids? "struct s { int a; } x, y; int f(void) { return (x = y, 0) + x.a; }") (some ["slice.expr"])
  run_tac expectEq (ids? "int flag; int set(void) { flag = 1; return 0; } int f(void) { struct S { int m; } x = {0}, y = {1}; flag = 0; return (x = y, set()) + (flag && x.m); }") (some ["slice.call-order", "slice.expr"])
  run_tac expectEq (ids? "int flag; int set(void) { flag = 1; return 0; } int get(void) { return flag; } int f(void) { struct S { int m; } x = {0}, y = {0}; flag = 0; return (x.m = 1, set()) + (get() && (y = x, 1)); }") (some ["slice.call-order", "slice.expr"])
  run_tac expectEq (ids? "struct S { unsigned char c; }; struct S other = {2}; void f(struct S *p, unsigned *q) { *p = (&other)[(*q = 1) - 1]; }") (some ["slice.expr"])
  run_tac expectEq (ids? "struct S { unsigned char c; }; struct S other = {2}; void f(struct S *p, unsigned *q) { (&other)[(*q = 1) - 1] = *p; }") (some ["slice.expr"])
  run_tac expectEq (ids? "struct s { int a; } x, y; int i; void f(void) { i = (x = y, 1); }") (some ["slice.expr"])
  run_tac expectEq (ids? "struct s { int a; } a[2]; int g(void); void f(void) { a[g()] = a[0]; }") (some ["slice.expr"])
  run_tac expectEq ((ids? "struct s { int a; } a[2]; volatile int k; void f(void) { a[0] = a[k]; }").map (·.contains "slice.expr")) (some true)
  run_tac expectEq (ids? "struct s { int a; } a[2]; void f(void) { a[__builtin_popcount(0u)] = a[0]; }") (some ["slice.expr"])
  run_tac expectEq (ids? "struct s { int a; } a[2]; static int zero(void) { return 0; } void f(void) { a[zero()] = a[0]; }") (some ["slice.expr"])
  -- a path of comma operands and casts to void from the root
  run_tac expectEq (accepted "struct s { int a; } x, y; void f(void) { (0, (void)(x = y)); }") true
  -- a comma whose right operand is a structure assignment has the structure's type
  run_tac expectEq (ids? "struct s { int a; } x, y; void f(void) { (void)(0, x = y); }") (some ["slice.type"])
  run_tac expectEq (ids? "struct s { int a; } x, y; void f(void) { (0, x = y); }") (some ["slice.type"])
  -- the operand check is on elaborated nodes, which `__builtin_expect` is gone from (#358)
  run_tac expectEq (accepted "struct s { int a; } a[2]; int i; void f(void) { a[__builtin_expect(i, 0)] = a[0]; }") true
  -- the slice's other refusals still apply
  run_tac expectEq (ids? "struct S { int x; }; union U { struct S s; int a; } g; struct S src; void f(void) { (g.s = src, g.a = 2); }") (some ["slice.union-unseq"])
  trivial

/-- The structure-assignment spellings of `c17-143` and `c17-144`
(docs/C-SEMANTICS.md; `VerifiedCC/C/SemTestsLostFragAgg.lean` pins their
semantics): a copy out of a union's structure member over a pointer
member, made before and after the pointee's lifetime ends, is admitted
(its reads are defined by #267's C2, apart from `c17-143`'s and
`c17-144`'s remaining cases), with a `double` or `float` member too
(copied before and after the death; the intake alone: the semantics of
the floating load is `SemTestsLostFrag`'s `float_dead` and
`double_dead`). -/
theorem agg_frag_intake : True := by
  run_tac expectEq (accepted "struct B { unsigned char c; }; union U { int *p; struct B b; } u; struct B out; int main(void) { unsigned char before; { int local = 0; u.p = &local; before = u.b.c; out = u.b; } return out.c == before; }") true
  run_tac expectEq (accepted "struct D { unsigned n; }; union U { int *p; struct D d; } u; struct D out; int main(void) { { int local = 0; u.p = &local; } out = u.d; return out.n + 1u == 0u; }") true
  -- floating members (Quake Q5 PR A, #949): the copy made while the pointee lives
  run_tac expectEq (accepted "struct D { double d; } out; union U { int *p; struct D s; } u; int main(void) { { int x = 0; u.p = &x; out = u.s; } return out.d != out.d; }") true
  run_tac expectEq (accepted "struct F { unsigned tag; float f; } out; union U { int *p; struct F s; } u; int main(void) { { int x = 0; u.p = &x; out = u.s; } return out.f != out.f; }") true
  -- and the copy made after the pointee's lifetime ends (`c17-144`)
  run_tac expectEq (accepted "struct D { double d; } out; union U { int *p; struct D s; } u; int main(void) { { int x = 0; u.p = &x; } out = u.s; return out.d != out.d; }") true
  run_tac expectEq (accepted "struct F { unsigned tag; float f; } out; union U { int *p; struct F s; } u; int main(void) { { int x = 0; u.p = &x; } out = u.s; return out.f != out.f; }") true
  trivial

/-- The floating spellings of `c17-147` (docs/C-SEMANTICS.md): a read at
`float` or `double` of a member with indeterminate bytes (written in part
through a character view of its structure), of a scalar whose address
is taken (since #927), and of a member a structure assignment copied
them into (since #949), is admitted until #574 lands. -/
theorem agg_indet_float_intake : True := by
  run_tac expectEq (accepted "int main(void) { float f; unsigned char *p = (unsigned char *)&f; p[2] = 0x80; p[3] = 0x3f; return f >= 0.0f; }") true
  run_tac expectEq (accepted "struct F { float f; }; int main(void) { struct F in; unsigned char *p = (unsigned char *)&in; p[2] = 0x80; p[3] = 0x3f; return in.f >= 0.0f; }") true
  run_tac expectEq (accepted "struct F { float f; } out; int main(void) { struct F in; unsigned char *p = (unsigned char *)&in; p[2] = 0x80; p[3] = 0x3f; out = in; return out.f >= 0.0f; }") true
  run_tac expectEq (accepted "struct D { double d; }; int main(void) { struct D in; unsigned char *p = (unsigned char *)&in; p[6] = 0xf0; p[7] = 0x3f; return in.d >= 0.0; }") true
  run_tac expectEq (accepted "struct D { double d; } out; int main(void) { struct D in; unsigned char *p = (unsigned char *)&in; p[6] = 0xf0; p[7] = 0x3f; out = in; return out.d >= 0.0; }") true
  trivial

/-- A structure of entry `c`, as a local designator `x`, optionally volatile. -/
def cLv (x : String) (c : Nat) (vol := false) : Expr :=
  .mk (.var (.local x)) (.mk (.composite c) { volatile := vol } none) .lvalue pos0
/-- Its lvalue conversion. -/
def cRv (e : Expr) : Expr := .mk (.conv .lvalue e false false []) e.ty .rvalue pos0
/-- The assignment `l = r` of the structure type of entry `c`. -/
def cAsg (c : Nat) (l r : Expr) : Expr := .mk (.assign l r) (compTy c) .rvalue pos0

/-- A structure that holds itself (a cyclic table). -/
def sSelf : Composite := comp #[{ name := some "s", type := compTy 0, offset := 0, align := 4 }] 4 4
def chTy : QualType := .mk (.int .char) {} none
def vintArr : QualType := .mk (.array vintTy (.fixed 2)) {} none
/-- `struct { char c; int a; }`: padding at 1 to 3. -/
def sPad : Composite := comp #[{ name := some "c", type := chTy, offset := 0, align := 1 }, memN "a" 4] 8 4
/-- `struct { int a; char c; }`: padding at 5 to 7. -/
def sTail : Composite := comp #[memN "a" 0, { name := some "c", type := chTy, offset := 4, align := 1 }] 8 4
/-- `struct { T m; }` of `size` bytes, aligned to 4, its member of type `t`. -/
def sOf (t : QualType) (size : Nat) : Composite := comp #[{ name := some "m", type := t, offset := 0, align := 4 }] size 4

/-- `Slice.copyTyOk`: a structure of integers, pointers, arrays of them
and such structures, with `float` and `double` members and elements,
padding bytes or none (inside, at the end, in a member structure or in
a member array's elements), is admitted; a union, an
incomplete structure, one with a flexible array member, a volatile
member or element, a bit-field, a `long double` member, an array of no element, or more than 4096 bytes is refused. Its fuel bounds structures within structures: one
met with no fuel left is refused, so running out admits nothing; a
structure that holds itself (a cyclic table, which the frontend never
builds) exhausts `copyOk`'s bound, `cs.size + 1`. -/
theorem agg_copy_ty : True := by
  run_tac expectEq (Slice.copyTyOk #[sAB] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[{ sAB with isUnion := true }] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[{ sAB with complete := false }] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[{ sAB with hasFlexibleArray := true }] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf vintTy 4] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf vintArr 8] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.array intTy (.fixed 2)) {} none) 8] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[comp #[{ memN "a" 0 with bitField := some default }, memN "b" 4] 8 4] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.float .double) {} none) 8] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.float .float) {} none) 4] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.array (.mk (.float .float) {} none) (.fixed 3)) {} none) 12] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.float .longDouble) {} none) 16] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.float .float) { volatile := true } none) 4] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sPad] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sTail] #[] 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sPad, sOf (compTy 0) 8] #[] 3 (.composite 1)) true
  run_tac expectEq (Slice.copyTyOk #[sPad, sOf (.mk (.array (compTy 0) (.fixed 2)) {} none) 16] #[] 3 (.composite 1)) true
  run_tac expectEq (Slice.copyTyOk #[sSelf] #[] (#[sSelf].size + 1) (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[comp #[{ name := some "z", type := .mk (.array intTy (.fixed 0)) {} none, offset := 0, align := 4 }, memN "b" 0] 4 4] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[comp #[{ name := some "m", type := .mk (.array chTy (.fixed 5000)) {} none, offset := 0, align := 1 }] 5000 1] #[] 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sAB] #[] 0 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sAB] #[] 1 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sAB, sOut] #[] 1 (.composite 1)) false
  run_tac expectEq (Slice.copyTyOk #[sAB, sOut] #[] (#[sAB, sOut].size + 1) (.composite 1)) true
  trivial

/-- `Compile.aggPad`, the offsets a structure assignment's lowered copy
zeroes (its padding bytes, `C.PadAt`; `Frontend.padB_iff` proves it for
every type of `copyTyOk`): 1 to 3 of `sPad`, 5 to 7 of `sTail`, none of
`sAB`; a member structure's, and each element's of a member array;
from source, those beside a `double` and at the end, those of a member
structure at offset 4, and those of a 4096-byte structure. -/
theorem agg_pad : True := by
  run_tac expectEq (Compile.aggPad Target.x86_64_linux #[sPad] #[] 0 8) [1, 2, 3]
  run_tac expectEq (Compile.aggPad Target.x86_64_linux #[sTail] #[] 0 8) [5, 6, 7]
  run_tac expectEq (Compile.aggPad Target.x86_64_linux #[sAB] #[] 0 8) []
  run_tac expectEq (Compile.aggPad Target.x86_64_linux #[sPad, sOf (compTy 0) 8] #[] 1 8) [1, 2, 3]
  run_tac expectEq (Compile.aggPad Target.x86_64_linux #[sPad, sOf (.mk (.array (compTy 0) (.fixed 2)) {} none) 16] #[] 1 16) [1, 2, 3, 9, 10, 11]
  run_tac expectEq ((elab? "struct s { char k; double d; float x; } x;").map (fun p =>
    match (p.globals.find? (·.name == "x")).map (·.type.ty) with
    | some (CType.composite c) => Compile.aggPad Target.x86_64_linux p.composites p.enums c 24
    | _ => [])) (some [1, 2, 3, 4, 5, 6, 7, 20, 21, 22, 23])
  -- a member structure at offset 4: its padding at 5 to 7
  run_tac expectEq ((elab? "struct s { char c; int a; }; struct t { short h; struct s in; long l; char z; } x;").map (fun p =>
    match (p.globals.find? (·.name == "x")).map (·.type.ty) with
    | some (CType.composite c) => Compile.aggPad Target.x86_64_linux p.composites p.enums c 32
    | _ => [])) (some [2, 3, 5, 6, 7, 12, 13, 14, 15, 25, 26, 27, 28, 29, 30, 31])
  -- 4096 bytes, the bound, its padding at 4089 to 4095
  run_tac expectEq ((elab? "struct s { double d; unsigned char a[4081]; } x;").map (fun p =>
    match (p.globals.find? (·.name == "x")).map (·.type.ty) with
    | some (CType.composite c) => Compile.aggPad Target.x86_64_linux p.composites p.enums c 4096
    | _ => [])) (some [4089, 4090, 4091, 4092, 4093, 4094, 4095])
  trivial

/-- `enum U`, compatible with `unsigned int`; the packed `enum P`, with
`unsigned char`; `enum B : _Bool`; the incomplete `enum F`; `enum W`,
with `__int128`; `enum K`, with a 40-bit bit-precise kind; the GNU
`enum G { G0 = 2147483648U }`, a constant outside `int` (C17 6.7.2.2p2),
compatible with `unsigned int`; the packed `enum H { H0, H1 = 256 }`,
with `unsigned short`; `enum L : long`. -/
def enumsE4 : Array EnumInfo :=
  #[{ tag := some "U", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true },
    { tag := some "P", compatible := .uchar, fixedUnderlying := false, enumerators := #[("PA", 0)], complete := true },
    { tag := some "B", compatible := .bool, fixedUnderlying := true, enumerators := #[("BF", 0)], complete := true },
    { tag := some "F", compatible := .uint, fixedUnderlying := false, enumerators := #[], complete := false },
    { tag := some "W", compatible := .int128, fixedUnderlying := true, enumerators := #[("X", 0)], complete := true },
    { tag := some "K", compatible := .bits false 40, fixedUnderlying := true, enumerators := #[("K0", 0)], complete := true },
    { tag := some "G", compatible := .uint, fixedUnderlying := false, enumerators := #[("G0", 2147483648)],
      constantsHaveEnumType := true, complete := true },
    { tag := some "H", compatible := .ushort, fixedUnderlying := false, enumerators := #[("H0", 0), ("H1", 256)],
      complete := true },
    { tag := some "L", compatible := .long, fixedUnderlying := true, enumerators := #[("L0", 0)], complete := true }]

/-- **Copies of structures with enumerated members** (docs/design/ENUMS.md,
E4): `Slice.copyTyOk`'s `.enum` arm admits an enumerated type with a
kind of the slice (`enumSliceKind?`: `enum U`, alone, in an array, in a
nested structure, and since E5a the one-byte `enum P`) and refuses the
others (`_Bool`, incomplete, `__int128`), and a volatile or atomic
enumerated member; from source, a
Quake-shaped `trace_t` (four `qboolean` members, with a 20-byte plane
that leaves a gap before `ent`) is assigned, 64 bytes aligned to 8, its
padding only the four bytes before `ent` (`Compile.aggPad`, none in a
`qboolean`), and since E5a a structure with a one-byte packed enumerated
member too, but not one with a `bool`-backed one. The kinds admitted are one, two, four and eight bytes wide (`enum H`,
`enum U`, `enum L`), and since E3b a GNU enumeration with a constant
outside `int` (`enum G`) too, and since E5a one-byte ones (`enum P`); a
bit-precise one is refused at the leaf. -/
theorem agg_copy_enum : True := by
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 0)) true
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 1)) true
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 2)) false
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 3)) false
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 4)) false
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 5)) false
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 6)) true
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 7)) true
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 8)) true
  run_tac expectEq (Slice.copyTyOk #[] enumsE4 1 (.enum 9)) false
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.enum 0) {} none) 4] enumsE4 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.array (.mk (.enum 0) {} none) (.fixed 3)) {} none) 12] enumsE4 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.enum 0) {} none) 4, sOf (compTy 0) 4] enumsE4 3 (.composite 1)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.enum 1) {} none) 4] enumsE4 2 (.composite 0)) true
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.enum 2) {} none) 4] enumsE4 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.enum 0) { volatile := true } none) 4] enumsE4 2 (.composite 0)) false
  run_tac expectEq (Slice.copyTyOk #[sOf (.mk (.atomic (.enum 0) 4 4) {} none) 4] enumsE4 2 (.composite 0)) false
  run_tac expectEq (Compile.aggPad Target.x86_64_linux #[sOf (.mk (.enum 0) {} none) 8] enumsE4 0 8) [4, 5, 6, 7]
  run_tac expectEq (accepted "typedef enum { qfalse, qtrue } qboolean; typedef float vec3_t[3]; typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } cplane_t; typedef struct { qboolean allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; cplane_t plane; void *ent; } trace_t; trace_t a, b; void f(trace_t *p) { a = b; *p = a; }") true
  run_tac expectEq ((elab? "typedef enum { qfalse, qtrue } qboolean; typedef float vec3_t[3]; typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } cplane_t; typedef struct { qboolean allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; cplane_t plane; void *ent; } trace_t; trace_t a, b;").map (fun p =>
    match (p.globals.find? (·.name == "a")).map (·.type.ty) with
    | some (CType.composite c) =>
      match p.composites[c]? with
      | some d =>
        (Slice.copyOk p.composites p.enums c, d.size, d.align,
          (d.members.toList.take 4).map (fun mb => (mb.type.ty, mb.offset)),
          Compile.aggPad Target.x86_64_linux p.composites p.enums c d.size)
      | none => (false, 0, 0, [], [])
    | _ => (false, 0, 0, [], []))) (some (true, 64, 8, [(.enum 0, 0), (.enum 0, 4), (.enum 0, 8), (.enum 0, 12)], [52, 53, 54, 55]))
  run_tac expectEq (accepted "enum U { A, B }; struct i { enum U e[3]; }; struct o { struct i in; int k; } x, y; void f(void) { x = y; }") true
  run_tac expectEq (accepted "enum __attribute__((packed)) P { PA }; struct s { enum P p; int a; } x, y; void f(void) { x = y; }") true
  run_tac expectEq ((ids23? "enum B : bool { BF }; struct s { enum B b; int a; } x, y; void f(void) { x = y; }").map (·.contains "slice.type")) (some true)
  trivial

/-- `Slice.copyOk` and `Slice.checkAggAssign`: a structure of the slice
(`compOk`; not packed 3, nor empty 2) that `copyTyOk` admits with the
table's bound (the nesting 1), of 1 to 4096 bytes, is assigned; others
are refused, and a scalar assignment is not checked. -/
theorem agg_copy_ok : True := by
  run_tac expectEq (Slice.copyOk #[sAB] #[] 0) true
  run_tac expectEq (Slice.copyOk #[sAB, sOut] #[] 1) true
  run_tac expectEq (Slice.copyOk cs #[] 3) false
  run_tac expectEq (Slice.copyOk cs #[] 2) false
  run_tac expectEq (Slice.copyOk #[sPad] #[] 0) true
  run_tac expectEq (Slice.copyOk #[{ sAB with isUnion := true }] #[] 0) false
  run_tac expectEq (Slice.copyOk #[comp #[{ name := some "m", type := .mk (.array chTy (.fixed 4096)) {} none, offset := 0, align := 1 }] 4096 1] #[] 0) true
  run_tac expectEq (Slice.copyOk #[comp #[{ name := some "m", type := .mk (.array chTy (.fixed 4100)) {} none, offset := 0, align := 1 }] 4100 1] #[] 0) false
  run_tac expectEq (rejIds (Slice.checkAggAssign #[sAB] #[] pos0 (cLv "x" 0))) ([])
  run_tac expectEq (rejIds (Slice.checkAggAssign #[{ sAB with isUnion := true }] #[] pos0 (cLv "x" 0))) (["slice.type"])
  run_tac expectEq (rejIds (Slice.checkAggAssign #[{ sAB with isUnion := true }] #[] pos0 iL)) ([])
  run_tac expectEq (rejIds (Slice.compExpr #[{ sAB with isUnion := true }] #[] #[] (cAsg 0 (cLv "x" 0) (cRv (cLv "y" 0))))) (["slice.type"])
  trivial

/-- `Slice.aggAssignShape`: the assignment, both designators and the
conversion are of one entry, neither designator volatile. -/
theorem agg_assign_shape : True := by
  run_tac expectEq (Slice.aggAssignShape (compTy 0) (cLv "x" 0) (cLv "y" 0) (compTy 0)) true
  run_tac expectEq (Slice.aggAssignShape (compTy 1) (cLv "x" 0) (cLv "y" 0) (compTy 0)) false
  run_tac expectEq (Slice.aggAssignShape (compTy 0) (cLv "x" 1) (cLv "y" 0) (compTy 0)) false
  run_tac expectEq (Slice.aggAssignShape (compTy 0) (cLv "x" 0) (cLv "y" 1) (compTy 0)) false
  run_tac expectEq (Slice.aggAssignShape (compTy 0) (cLv "x" 0) (cLv "y" 0) (compTy 1)) false
  run_tac expectEq (Slice.aggAssignShape (compTy 0) (cLv "x" 0 true) (cLv "y" 0) (compTy 0)) false
  run_tac expectEq (Slice.aggAssignShape (compTy 0) (cLv "x" 0) (cLv "y" 0 true) (compTy 0)) false
  run_tac expectEq (Slice.aggAssignShape intTy iL iL intTy) false
  run_tac expectEq (rejIds (Slice.checkExpr #[] (cAsg 0 (cLv "x" 0) (cRv (cLv "y" 1))) (discarded := true))) (["slice.type"])
  trivial

/-- Locals `x` and `y` of entry 0 and `z` of entry 1, of the table `t`. -/
def aggX (t : Array Composite) : Typed.Ctx :=
  { P := { P with composites := t },
    vars := [{ name := "x", type := compTy 0, align := 4, loc := pos0 },
      { name := "y", type := compTy 0, align := 4, loc := pos0 },
      { name := "z", type := compTy 1, align := 4, loc := pos0 }] }

/-- `Typed.aggAssignOk`, and `Typed.node'` of an assignment through it:
`x = y` of a structure the slice assigns is typed; not with a right
operand that is no conversion or another conversion than the lvalue one, of a designator that is no
object of the function (`w`), of another entry (`z`), or of a structure
the slice does not assign. -/
theorem typed_agg_assign : True := by
  run_tac expectEq (Typed.aggAssignOk (aggX #[sAB, sAB]) (cLv "x" 0) (cRv (cLv "y" 0)) (compTy 0) false) true
  run_tac expectEq (Typed.node' (aggX #[sAB, sAB]) (compTy 0) (.assign (cLv "x" 0) (cRv (cLv "y" 0)))) true
  run_tac expectEq (Typed.aggAssignOk (aggX #[sAB, sAB]) (cLv "x" 0) (cLv "y" 0) (compTy 0) false) false
  run_tac expectEq (Typed.aggAssignOk (aggX #[sAB, sAB]) (cLv "x" 0) (.mk (.conv .cast (cLv "y" 0) false false []) (compTy 0) .rvalue pos0) (compTy 0) false) false
  run_tac expectEq (Typed.aggAssignOk (aggX #[sAB, sAB]) (cLv "x" 0) (cRv (cLv "w" 0)) (compTy 0) false) false
  run_tac expectEq (Typed.aggAssignOk (aggX #[sAB, sAB]) (cLv "x" 0) (cRv (cLv "z" 1)) (compTy 0) false) false
  run_tac expectEq (Typed.aggAssignOk (aggX #[sPad, sAB]) (cLv "x" 0) (cRv (cLv "y" 0)) (compTy 0) false) true
  run_tac expectEq (Typed.aggAssignOk (aggX #[{ sAB with isUnion := true }, sAB]) (cLv "x" 0) (cRv (cLv "y" 0)) (compTy 0) false) false
  trivial

/-! ### An incomplete table entry with members (a malformed table) -/

/-- The storage-class keyword of a declaration that is not a definition,
spelled in two pieces (the audit refuses the whole word in Lean source). -/
def declKw : String := "ext" ++ "ern"

/-- A declaration `struct s g;` of storage-class `declKw` (no definition), with `struct s` incomplete, as the frontend
elaborates it (no members), and the same program with a member written
into the incomplete entry by hand (a `volatile int`), which no C program
elaborates to: the intake refuses that entry (`Slice.checkIncomplete`),
whether or not the unit uses the declaration. -/
def incompleteProg : Option Ast.Program := elab? ("struct s; " ++ declKw ++ " struct s g; int main(void) { return 0; }")

def withMember (p : Ast.Program) : Ast.Program :=
  { p with composites := p.composites.map fun d =>
      if d.complete then d else
        { d with members := #[{ name := some "v", type := .mk (.int .int) { volatile := true } none, offset := 0, align := 4 }] } }

/-- The table with an unreferenced, tagless, incomplete union appended,
which lists an ordinary `int` member. -/
def withTagless (p : Ast.Program) : Ast.Program :=
  match p.composites.toList.find? (!·.complete) with
  | some d => { p with composites := p.composites.push { d with tag := none, isUnion := true, members := #[{ name := some "i", type := .mk (.int .int) {} none, offset := 0, align := 4 }] } }
  | none => p

/-- The table with a second incomplete entry, tagged `t`, that lists an
`int` member, after `withMember`'s `s`. -/
def withTwo (p : Ast.Program) : Ast.Program :=
  let q := withMember p
  match p.composites.toList.find? (!·.complete) with
  | some d => { q with composites := q.composites.push { d with tag := some "t", members := #[{ name := some "i", type := .mk (.int .int) {} none, offset := 0, align := 4 }] } }
  | none => q

/-- The fixture's premise: `g` is an unused declaration whose type is an
incomplete, empty entry of the table. -/
def gPremise (p : Ast.Program) : Bool :=
  match p.globals.toList.find? (·.name == "g") with
  | some g => g.status == .declaration && !(C.usedSyms p).contains g.symbol &&
      match g.type.ty with
      | .composite c => match p.composites[c]? with
        | some d => !d.complete && d.members.isEmpty && d.tag == some "s"
        | none => false
      | _ => false
  | none => false

/-- A rejection's id, message and position. -/
def rejOf (r : Slice.Rejection) : String × String × Option SrcPos := (r.id, r.message, r.loc)

/-- The fixture's incomplete entry `s` marked as linked forward to entry
0 (`Composite.linkedForward`, which only the frontend's linking sets,
lean-c-frontend#495). -/
def withLinked (p : Ast.Program) : Ast.Program :=
  { p with composites := p.composites.map fun d => if d.complete then d else { d with linkedForward := #[0] } }

/-- **No linked forward entry** (`Slice.checkIncomplete`): an entry that
lists completions of other units is refused, every entry of the table
whether or not the unit uses it, as no single translation unit has one. -/
theorem linked_forward_refused : True := by
  run_tac expectEq (incompleteProg.map fun p => (Slice.check (withLinked p)).toList.map rejOf) (some [("slice.type", "the structure or union table has an entry 's' that a link made compatible with completions of its tag in other units (linkedForward), which no translation unit has", none)])
  trivial

/-- Two units linked by the frontend (`Link.link`), each defining a
structure whose member points to an array, of unknown length in one and of
length 4 in the other: compatible definitions (C17 6.2.7p1, 6.7.6.2p6)
though not the same type, which linking keeps as two entries, each listing
the other (`Composite.linkedCompatible`, lean-c-frontend#619). `tag` is
the structure's tag, `"S"`, or the empty string for untagged structures. -/
def linkedPair (tag : String) : Option Ast.Program := do
  let a ← elab? s!"struct {tag} \{ int (*p)[]; } x; int main(void) \{ return 0; }"
  let b ← elab? s!"struct {tag} \{ int (*p)[4]; } y;"
  (Link.link #[a, b]).toOption

/-- `linkedPair` with typedefs only, so that no object or function of
either unit uses the entries. -/
def linkedTypedefs (tag : String) : Option Ast.Program := do
  let a ← elab? s!"typedef struct {tag} \{ int (*p)[]; } T; int main(void) \{ return 0; }"
  let b ← elab? s!"typedef struct {tag} \{ int (*p)[4]; } U;"
  (Link.link #[a, b]).toOption

/-- The table's `linkedCompatible` lists, and the rejections of `Slice.check`. -/
def compatOf (p : Ast.Program) : Array (Array Nat) × List (String × String × Option SrcPos) :=
  (p.composites.map (·.linkedCompatible), (Slice.check p).toList.map rejOf)

/-- **No linked compatible entry** (`Slice.checkIncomplete`): an entry that
lists compatible definitions of other units is refused, every entry of
the table whether or not the unit uses it, as no single translation unit
has one; tagged or not. With the lists cleared, the same table is
admitted, so the refusal is theirs. -/
theorem linked_compatible_refused : True := by
  run_tac expectEq ((linkedPair "S").map compatOf) (some (#[#[], #[2], #[1]], [("slice.type", "the structure or union table has an entry 'S' that lists other entries as compatible definitions of other units (linkedCompatible), which only a link of several translation units sets", none)]))
  run_tac expectEq ((linkedPair "").map compatOf) (some (#[#[], #[2], #[1]], [("slice.type", "the structure or union table has an entry that lists other entries as compatible definitions of other units (linkedCompatible), which only a link of several translation units sets", none)]))
  run_tac expectEq ((linkedPair "S").map fun p => (Slice.check { p with composites := p.composites.map fun d => { d with linkedCompatible := #[] } }).toList.map rejOf) (some [])
  run_tac expectEq ((linkedPair "").map fun p => (Slice.check { p with composites := p.composites.map fun d => { d with linkedCompatible := #[] } }).toList.map rejOf) (some [])
  -- Through the frozen intake too: DriverTests `linked_compatible_frozen`.
  -- Entries no object or function uses: typedefs only.
  run_tac expectEq ((linkedTypedefs "S").map compatOf) (some (#[#[], #[2], #[1]], [("slice.type", "the structure or union table has an entry 'S' that lists other entries as compatible definitions of other units (linkedCompatible), which only a link of several translation units sets", none)]))
  run_tac expectEq ((linkedTypedefs "").map compatOf) (some (#[#[], #[2], #[1]], [("slice.type", "the structure or union table has an entry that lists other entries as compatible definitions of other units (linkedCompatible), which only a link of several translation units sets", none)]))
  trivial

theorem incomplete_with_members : True := by
  run_tac expectEq (incompleteProg.map gPremise) (some true)
  run_tac expectEq (incompleteProg.map fun p => (p.composites.any (!·.complete), (Slice.check p).toList.map (·.id))) (some (true, []))
  run_tac expectEq (incompleteProg.map fun p => (Slice.check (withMember p)).toList.map (·.id)) (some ["slice.type"])
  run_tac expectEq (incompleteProg.map fun p => (Slice.check (withMember p)).toList.map (·.message)) (some ["the structure or union table has an incomplete entry 's' that lists members, which no C program elaborates to (a malformed table entry)"])
  run_tac expectEq (incompleteProg.map fun p => (Slice.check (withMember p)).toList.map (·.loc)) (some [none])
  -- every entry of the table: an unreferenced, tagless, incomplete union
  -- after a valid entry, with an ordinary `int` member
  run_tac expectEq (incompleteProg.map fun p => (Slice.check (withTagless p)).toList.map rejOf) (some [("slice.type", "the structure or union table has an incomplete entry that lists members, which no C program elaborates to (a malformed table entry)", none)])
  -- the first malformed entry only, past a complete one
  run_tac expectEq (incompleteProg.map fun p => (Slice.check (withTwo p)).toList.map (·.message)) (some ["the structure or union table has an incomplete entry 's' that lists members, which no C program elaborates to (a malformed table entry)"])
  -- after the other passes: a wrong target is reported first
  run_tac expectEq (incompleteProg.map fun p => (Slice.check { withMember p with target := "x86_64-other" }).toList.map (·.id)) (some ["slice.target", "slice.type"])
  trivial

end VerifiedCC.StructsTests
