/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCC.Compile.Lower
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-! Unit tests of arrays of arrays and pointers to arrays in the intake
(aggregates PR C, #709): the object types `Slice.QualType.object?` admits
(arrays of arrays of the slice's scalar types, to any depth, flattened to
their scalar elements), the pointee types `Slice.QualType.elem?` admits
(`Slice.Ty.arr`), the decay of an array of arrays to a pointer to its row
(`Slice.checkConv`), conversions to pointers to arrays, since the
arrays-of-structures unblocker pointers to arrays of structures and
unions, since its PR 2 arrays of arrays of structures and unions as
objects and their decay, and what stays outside (pointers to arrays of
unknown length or to `va_list` objects, automatic initialisers of an
array of arrays, `Slice.rowsOnPath`). The
type-level theorems (`object_multidim`, `ptr_to_array_types`,
`decay_row`, `comp_rows`) and `multidim_outside` are the named tests of mutations of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md); the rest
(`backcast_array`, `multidim_programs`) are regressions. This module imports no proof, so that a
mutant the proofs would also reject is still killed by its named test. -/

namespace VerifiedCC.MultidimTests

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

/-! ### Types -/

def intQ (q : Quals := {}) : QualType := .mk (.int .int) q none
def arrQ (e : QualType) (n : Nat) (q : Quals := {}) : QualType := .mk (.array e (.fixed n)) q none
def ptrQ (e : QualType) : QualType := .mk (.pointer e) {} none
/-- `int [3]`, `int [2][3]` and `int [2][3][4]`. -/
def row3 : QualType := arrQ (intQ) 3
def mat : QualType := arrQ row3 2
def cube : QualType := arrQ (arrQ (arrQ intQ 4) 3) 2
/-- `struct S [2][2]`, of entry 0 of a table. -/
def smat : QualType := arrQ (arrQ (.mk (.composite 0) {} none) 2) 2

/-- **The object types of arrays of arrays** (`Slice.QualType.object?`):
the scalar element and the number of scalar elements, in all dimensions
(`int [2][3]` is 6 `int`s, `int [2][3][4]` 24); one-dimensional arrays
and scalars as before. Not an array of arrays of structures, of length
0 in any dimension, or volatile at any depth. -/
theorem object_multidim : True := by
  run_tac expectEq (Slice.QualType.object? #[] mat) (some (.int .int, 6))
  run_tac expectEq (Slice.QualType.object? #[] cube) (some (.int .int, 24))
  run_tac expectEq (Slice.QualType.object? #[] row3) (some (.int .int, 3))
  run_tac expectEq (Slice.QualType.object? #[] (arrQ row3 1)) (some (.int .int, 3))
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ intQ 1) 2)) (some (.int .int, 2))
  run_tac expectEq (Slice.QualType.object? #[] intQ) (some (.int .int, 1))
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ (ptrQ intQ) 2) 5)) (some (.ptr (.int .int), 10))
  run_tac expectEq (Slice.QualType.object? #[] smat) none
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ intQ 0) 2)) none
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ intQ 3) 0)) none
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ (intQ { volatile := true }) 3) 2)) none
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ intQ 3 { volatile := true }) 2)) none
  run_tac expectEq (Slice.QualType.object? #[] (arrQ (arrQ intQ 3) 2 { volatile := true })) none
  trivial

/-- **Pointers to arrays** (`Slice.QualType.elem?`, `Slice.Ty.arr`):
`int (*)[3]` and `int (*)[2][3]` are slice types, `const` elements too,
and since the arrays-of-structures unblocker `struct S (*)[2]` and
`struct S (*)[3][2]` (entry 1; entry 0 is the frontend's built-in
`va_list` structure, whose rows stay out: `Slice.vaEntry`); not a
pointer to an array of unknown length, of length 0, of volatile
elements or of volatile structures, and an array is still no value's
type. -/
theorem ptr_to_array_types : True := by
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ row3)) (some (.ptr (.arr (.int .int) 3)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ intQ 1))) (some (.ptr (.arr (.int .int) 1)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ mat)) (some (.ptr (.arr (.arr (.int .int) 3) 2)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (intQ { const := true }) 3))) (some (.ptr (.arr (.int .int) 3)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (.mk (.array intQ .incomplete) {} none))) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ intQ 0))) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (.mk (.composite 0) {} none) 2))) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (.mk (.composite 1) {} none) 2))) (some (.ptr (.arr (.comp 1) 2)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (arrQ (.mk (.composite 1) {} none) 2) 3))) (some (.ptr (.arr (.arr (.comp 1) 2) 3)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (.mk (.composite 1) { const := true } none) 2))) (some (.ptr (.arr (.comp 1) 2)))
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (.mk (.composite 1) { volatile := true } none) 2))) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (.mk (.composite 1) {} none) 0))) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (arrQ (.mk (.composite 0) {} none) 1) 2))) none
  -- The views at `vol := true` and with variable lengths, each on its own.
  run_tac expectEq (Slice.QualType.elemV? #[] (arrQ (.mk (.composite 1) {} none) 2)) (some (.arr (.comp 1) 2))
  run_tac expectEq (Slice.QualType.elemV? #[] (arrQ (.mk (.composite 1) {} none) 2 { volatile := true })) (some (.arr (.comp 1) 2))
  run_tac expectEq (Slice.QualType.elemV? #[] (arrQ (.mk (.composite 1) { volatile := true } none) 2)) none
  run_tac expectEq (Slice.QualType.elemV? #[] (arrQ (.mk (.composite 0) {} none) 1)) none
  run_tac expectEq (Slice.QualType.elemV? #[] (arrQ (.mk (.composite 1) {} none) 0)) none
  run_tac expectEq (Slice.QualType.vmElem? #[] (arrQ (.mk (.composite 1) {} none) 2)) (some (.arr (.comp 1) 2))
  run_tac expectEq (Slice.QualType.vmElem? #[] (arrQ (.mk (.composite 0) {} none) 1)) none
  run_tac expectEq (Slice.QualType.vmElem? #[] (.mk (.array (arrQ (.mk (.composite 1) {} none) 3) (.variable "n")) {} none)) (some (.vla (.arr (.comp 1) 3)))
  run_tac expectEq (Slice.QualType.vmElem? #[] (.mk (.array (arrQ (.mk (.composite 0) {} none) 1) (.variable "n")) {} none)) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ (intQ { volatile := true }) 3))) none
  run_tac expectEq (Slice.QualType.slice? #[] (ptrQ (arrQ intQ 3 { volatile := true }))) none
  run_tac expectEq (Slice.QualType.slice? #[] mat) none
  run_tac expectEq (Slice.QualType.slice? #[] row3) none
  trivial

/-- Whether the intake admits the decay of `src` to `dst`. -/
def decayOk (src dst : QualType) : Bool := (Slice.checkConv #[] default .arrayDecay src dst).rejections.isEmpty

/-- **The decay of an array of arrays** (`Slice.checkConv`, C17
6.3.2.1p3): `int [2][3]` decays to `int (*)[3]`, not to `int *` or to
`int (*)[2]`; `int [3]` to `int *` as before. -/
theorem decay_row : True := by
  run_tac expectEq (decayOk mat (ptrQ row3)) true
  run_tac expectEq (decayOk cube (ptrQ (arrQ (arrQ intQ 4) 3))) true
  run_tac expectEq (decayOk row3 (ptrQ intQ)) true
  run_tac expectEq (decayOk mat (ptrQ intQ)) false
  run_tac expectEq (decayOk mat (ptrQ (arrQ intQ 2))) false
  run_tac expectEq (decayOk cube (ptrQ row3)) false
  run_tac expectEq (decayOk intQ (ptrQ intQ)) false
  trivial

/-- `struct S`, of entry 1 of a table (entry 0 is the built-in `va_list`
structure), and arrays of it. -/
def s1 (q : Quals := {}) : QualType := .mk (.composite 1) q none
def s0 : QualType := .mk (.composite 0) {} none

/-- **Arrays of arrays of structures and unions as objects** (the
arrays-of-structures unblocker's PR 2, `Slice.QualType.compObject?`): the
entry and the number of structures in all dimensions, the slice's
qualifiers on every array and on the structure, fixed positive lengths;
the decay of such an array to a pointer to its row (`Slice.checkConv`,
`struct S [2][3]` to `struct S (*)[3]`, not to `struct S *`), and none
of an array of `va_list` objects to a pointer to one (`Slice.vaEntry`). -/
theorem comp_rows : True := by
  run_tac expectEq (Slice.QualType.compObject? (s1)) (some (1, 1))
  run_tac expectEq (Slice.QualType.compObject? (arrQ (s1) 3)) (some (1, 3))
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1) 3) 2)) (some (1, 6))
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (arrQ (s1) 4) 3) 2)) (some (1, 24))
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1 { const := true }) 3) 2)) (some (1, 6))
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1) 3) 0)) none
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1) 0) 2)) none
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1 { volatile := true }) 3) 2)) none
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1) 3 { volatile := true }) 2)) none
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1) 3) 2 { volatile := true })) none
  run_tac expectEq (Slice.QualType.compObject? (arrQ (.mk (.array (s1) .incomplete) {} none) 2)) none
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ intQ 3) 2)) none
  run_tac expectEq (decayOk (arrQ (arrQ (s1) 3) 2) (ptrQ (arrQ (s1) 3))) true
  run_tac expectEq (decayOk (arrQ (arrQ (arrQ (s1) 4) 3) 2) (ptrQ (arrQ (arrQ (s1) 4) 3))) true
  run_tac expectEq (decayOk (arrQ (s1) 3) (ptrQ (s1))) true
  run_tac expectEq (decayOk (arrQ (arrQ (s1) 3) 2) (ptrQ (s1))) false
  run_tac expectEq (decayOk (arrQ (arrQ (s1) 3) 2) (ptrQ (arrQ (s1) 2))) false
  run_tac expectEq (decayOk (arrQ (arrQ (s1) 3) 2) (ptrQ (arrQ (.mk (.composite 2) {} none) 3))) false
  run_tac expectEq (decayOk (arrQ (arrQ s0 1) 2) (ptrQ (arrQ s0 1))) false
  run_tac expectEq (decayOk (arrQ (arrQ s0 1) 2) (ptrQ s0)) false
  -- A `const` inner array: counted, and its decay to a pointer to the
  -- row; a one-dimensional array of structures does not decay to a row
  -- pointer, nor an array of arrays of them to a scalar pointer.
  run_tac expectEq (Slice.QualType.compObject? (arrQ (arrQ (s1) 3 { const := true }) 2)) (some (1, 6))
  run_tac expectEq (decayOk (arrQ (arrQ (s1) 3 { const := true }) 2) (ptrQ (arrQ (s1) 3))) true
  run_tac expectEq (decayOk (arrQ (s1) 3) (ptrQ (arrQ (s1) 3))) false
  run_tac expectEq (decayOk (arrQ (arrQ (s1) 3) 2) (ptrQ intQ)) false
  trivial

/-- **Conversions to pointers to arrays**: the intake refuses none
(the size check went in #843, and `Slice.checkBackCast` in #361's P2), so
`(unsigned char (*)[4][4])p` from an `unsigned char *` (tiny-AES-c's
`(state_t *)buf`) and `(int (*)[3])p` from a `char *` are both in; the
semantics' `C.Conv.ptrToPtr` checks the element's alignment
(`C.ptrAlign`, c17-129). -/
theorem backcast_array : True := by
  run_tac expectEq (rejections "typedef unsigned char state_t[4][4];
    unsigned char g(state_t *s) { return (*s)[1][2]; }
    unsigned char f(unsigned char *buf) { return g((state_t *)buf); }") []
  run_tac expectEq (rejections "int f(char *p) { int (*r)[3] = (int (*)[3])p; return r[0][1]; }") []
  run_tac expectEq (rejections "int f(void *p) { int (*r)[3] = p; return r[0][1]; }") []
  trivial

/-! ### Programs -/

/-- **Arrays of arrays and pointers to arrays in programs**: static
arrays of arrays with initialisers, automatic ones without, indexing,
row decays, row pointers as parameters, results and locals, their
arithmetic, difference and comparisons, `sizeof *p` and `p[1][0]` (the
strides are the frontend's: VerifiedCC/C/SemTestsMultidim
`frontend_row_stride`), `&a`, and conversions to and
from `void *`. -/
theorem multidim_programs : True := by
  run_tac expectEq (rejections "static const unsigned int t[2][3] = {{1, 2, 3}, {4, 5, 6}};
    unsigned int f(int i, int j) { return t[i][j]; }") []
  run_tac expectEq (rejections "int c[2][2][2]; int f(void) { int (*p)[2][2] = c; return p[1][1][0] + **c[1]; }") []
  run_tac expectEq (rejections "int f(void) { int a[3][2]; int i; for (i = 0; i < 3; i++) { a[i][0] = i; a[i][1] = -i; }
    return a[2][0] + *a[1]; }") []
  run_tac expectEq (rejections "int g(int m[][2]) { return m[1][1]; } int a[3][2]; int f(void) { return g(a) + g(a + 1); }") []
  run_tac expectEq (rejections "long d(int (*p)[3], int (*q)[3]) { return (q - p) + (p < q) + (p == q); }
    int (*next(int (*p)[3]))[3] { return p + 1; }") []
  run_tac expectEq (rejections "long s(int (*p)[3]) { return sizeof *p + p[1][0]; }") []
  run_tac expectEq (rejections "int (*next(int (*p)[3]))[3];
    int a[3][3]; int f(void) { int (*r)[3] = next(a); return r[0][1] + (*next(r))[2]; }
    int (*next(int (*p)[3]))[3] { return p + 1; }") []
  run_tac expectEq (rejections "static char s[2][3] = {\"ab\", \"cd\"}; int f(void) { return s[1][0] + s[1][2]; }") []
  run_tac expectEq (rejections "struct Leaf { int v; }; struct S { struct Leaf m[2][3]; int n; };
    struct S g = {.n = 3}; int f(void) { return g.n; }") []
  run_tac expectEq (rejections "struct Leaf { int v; }; struct S { struct Leaf m[2][3]; int n; };
    int f(void) { struct S s = {.n = 3}; return s.n; }") ["slice.init"]
  run_tac expectEq (rejections "struct S { int m[2][3]; }; struct T { struct S s; int x; };
    int f(void) { struct T t = {.x = 1}; return t.x; }") []
  run_tac expectEq (rejections "int a[2][3]; void *f(void) { int (*p)[2][3] = &a; return p; }") []
  -- Pointers to arrays of structures and unions (the arrays-of-structures
  -- unblocker): parameters, `&a` of a one-dimensional array, row
  -- arithmetic, a difference and comparisons, members through rows.
  -- (`f`'s caller passes a pointer into an array of at least two rows.)
  run_tac expectEq (rejections "struct S { int x; long y; }; struct S r[2];
    long f(struct S (*p)[2], struct S (*q)[2]) { return p[1][0].x + (*q)[1].y + (q - p) + (p < q); }
    long g(struct S (*p)[2]) { return f(p, p + 1); } long h(void) { struct S (*p)[2] = &r; return (*p)[1].x; }") []
  -- A `va_list` held by value in a row's structure is ordinary bytes,
  -- as through `struct W *` (docs/design/SLICES.md, *Calls of variadic
  -- functions*).
  run_tac expectEq (rejections "typedef __builtin_va_list V; struct W { V a; int k; };
    unsigned f(struct W (*p)[2]) { return (*p)[1].a[0].gp_offset + (*p)[0].k; }") []
  -- Rows of rows: the type and its arithmetic are in (PR 1); the decay
  -- of `*p`, an array of arrays of structures, since PR 2 (below).
  run_tac expectEq (rejections "struct S { int x; }; long f(struct S (*p)[2][3]) { return (p + 1) - p; }") []
  -- Arrays of arrays of structures and unions as objects (PR 2): static
  -- and automatic, the rows' decay, a row passed as a pointer to its
  -- first structure, a structure assigned into a row, a difference of
  -- element pointers (WinQuake's r_aclip.c and r_draw.c), `*p` of a
  -- pointer to such an array, `&*p` and `&p[0]`, a member of that type,
  -- a static initialiser, and a union case.
  run_tac expectEq (rejections "typedef struct { int v[3]; int flags; } fv_t; static fv_t fv[2][8];
    static int clip(fv_t *in, fv_t *out, int n) { int i; for (i = 0; i < n; i++) out[i] = in[i]; return n; }
    long f(int pp) { fv[0][1].flags = 3; clip(fv[pp], fv[pp ^ 1], 3); return (&fv[1][2] - &fv[0][0]) + fv[pp][0].v[2]; }") []
  run_tac expectEq (rejections "struct M { int p[3]; }; int f(struct M *b, int n) { struct M verts[2][100]; int i;
    for (i = 0; i < n; i++) verts[0][i] = b[i]; verts[1][0] = verts[0][n - 1]; return verts[1][0].p[2]; }") []
  run_tac expectEq (rejections "struct S { int x; }; int f(struct S (*p)[2][3]) { return (*p)[0][0].x + (&*p == p) + (&p[0] == p); }") []
  run_tac expectEq (rejections "struct Leaf { int v; }; struct S { struct Leaf m[2][3]; int n; };
    struct S g = {.n = 3}; int f(void) { return g.m[1][0].v; }") []
  run_tac expectEq (rejections "struct P { int a; long b; }; static struct P t[2][2] = {{{1, 2}, {3, 4}}, {{5, 6}}};
    long f(void) { return t[1][0].b + t[0][1].a; }") []
  -- Three dimensions, directly and through a typedef of the row, and
  -- `const` rows (the frontend puts the qualifier on the elements).
  run_tac expectEq (rejections "struct S { int x; char c; }; typedef struct S R[3][4]; static R a[2]; static struct S b[2][3][4];
    long f(struct S (*p)[3][4], R *q) { return p[1][2][3].x + (q + 1 - q) + (long)sizeof *p + (long)sizeof a; }
    long g(void) { return f(b, a) + f(a, b); }") []
  run_tac expectEq (rejections "struct S { int x; }; typedef struct S R[3]; const R a[2] = {{{1}}};
    int f(void) { const struct S (*p)[3] = a; return p[0][0].x; }") []
  -- An array of arrays of 16 bytes of structures of alignment 4, global
  -- and local (its alignment 16, `checkCompObj`).
  run_tac expectEq (rejections "struct S { int x; }; struct S a[2][2];
    int f(void) { struct S l[2][2]; l[1][1].x = 1; return l[1][1].x + a[1][1].x; }") []
  -- A `va_list` held by value in rows of structures, assigned whole.
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; struct T { va_list ap; int k; } g[2][2];
    int f(void) { g[1][1] = g[0][0]; return g[1][1].k; }") []
  run_tac expectEq (rejections "union U { int i; unsigned u; }; union U r[2][3];
    unsigned f(void) { union U (*p)[3] = r; p[1][2].i = 3; return r[1][2].u; }") []
  run_tac expectEq (rejections "union U { int i; unsigned u; }; union U r[2];
    int f(void) { union U (*p)[2] = &r; (*p)[1].i = 3; return (int)(*p)[1].u; }") []
  run_tac expectEq (rejections "int a[2][3]; int f(void *v) { int (*p)[3] = v; ++p; p += 0; p--; return (*p)[2]; }") []
  -- Through `void *`, by a row-pointer variable; the same read through a
  -- cast in place is in since #361 P1 (an `int` access, `Slice.wideChunk`),
  -- and a byte read through one since the `slice.pun` read lift (a read
  -- in place); a byte store through one stays refused (`slice.pun`, as
  -- for any pointer).
  run_tac expectEq (rejections "static int m[2][3] = {{7}}; void *v = m; int f(void) { int (*p)[3] = v; return (*p)[0]; }") []
  run_tac expectEq (rejections "static int m[2][3] = {{7}}; void *v = m; int f(void) { return (*(int (*)[3])v)[0]; }") []
  run_tac expectEq (rejections "static unsigned char m[2][3] = {{7}}; void *v = m; int f(void) { return (*(unsigned char (*)[3])v)[0]; }") []
  run_tac expectEq ((rejections "static unsigned char m[2][3] = {{7}}; void *v = m; void f(void) { (*(unsigned char (*)[3])v)[0] = 1; }").contains "slice.pun") true
  trivial

/-- **What stays outside**: an automatic array of arrays of structures
with an initialiser (`slice.init`), volatile or packed rows of
structures, an array of `va_list` objects used through its decay, a pointer to a `va_list` object (`slice.va-list-ptr`, in each spelling)
or to an array of unknown length, a structure shaped as the built-in
`va_list` one at another table entry (`slice.va-list-entry`), arithmetic
on a pointer to an array of structures outside the slice
(`checkPtrComp`), a row pointer to volatile integers, and an
automatic array of arrays with an initialiser (`Slice.rowsOnPath`,
`slice.init`), also a string literal's row. -/
theorem multidim_outside : True := by
  -- An automatic array of arrays of structures with an initialiser
  -- (`Slice.rowsOnPath`), a volatile row, an array of arrays of packed
  -- structures, and an array of `va_list` objects used as a pointer.
  run_tac expectEq ((rejections "struct S { int x; }; int f(void) { struct S a[2][2] = {{{1}}}; return a[0][0].x; }").contains "slice.init") true
  run_tac expectEq (rejections "struct S { int x; }; volatile struct S a[2][2];") ["slice.volatile", "bounds.volatile"]
  run_tac expectEq (rejections "struct __attribute__((packed)) S { char c; int x; }; struct S a[2][2];") ["slice.type"]
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; int f(int n, ...) { va_list aps[2]; __builtin_va_start(aps[1], n); __builtin_va_end(aps[1]); return n; }") ["slice.va-list-ptr", "slice.va-list-ptr", "slice.expr", "slice.expr"]
  -- A pointer to a `va_list` object (`&ap`, `va_list *`), its own
  -- refusal (`slice.va-list-ptr`), the parameter's and the function type's.
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; int f(va_list *p) { return 0; }") ["slice.va-list-ptr", "slice.va-list-ptr"]
  run_tac expectEq ((rejections "typedef __builtin_va_list va_list;
    int f(int n, ...) { va_list ap; void *v = &ap; return n + (v != 0); }").contains "slice.va-list-ptr") true
  -- Its other spellings: qualified, behind a further pointer, an array of
  -- them, a cast, a member, a `typeof` of the row structure.
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; int f(const va_list *p) { return 0; }") ["slice.va-list-ptr", "slice.va-list-ptr"]
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; int f(va_list **p) { return 0; }") ["slice.va-list-ptr", "slice.va-list-ptr"]
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; va_list *a[2];") ["slice.va-list-ptr"]
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; int f(void *v) { return (va_list *)v != 0; }") ["slice.va-list-ptr", "slice.va-list-ptr"]
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; struct T { va_list *pp; } t; int f(void) { return t.pp != 0; }") ["slice.va-list-ptr", "slice.va-list-ptr"]
  run_tac expectEq (rejections "typedef __builtin_va_list va_list; int f(int n, ...) { va_list ap; __typeof__(ap[0]) (*p)[1] = &ap; return n + (p != 0); }") ["slice.va-list-ptr", "slice.va-list-ptr", "slice.va-list-ptr", "slice.va-list-ptr"]
  run_tac expectEq (rejections "int f(int (*p)[]) { return 0; }") ["slice.type", "slice.type"]
  -- A structure shaped as the built-in `va_list` structure beside it
  -- (`Slice.checkVaTag`), and a table renumbered so that the built-in is
  -- not at entry 0; a structure of the tag with other members is ordinary.
  run_tac expectEq (rejections "struct __va_list_tag { unsigned gp_offset, fp_offset; void *overflow_arg_area, *reg_save_area; } s; unsigned f(void) { return s.gp_offset; }") ["slice.va-list-entry"]
  run_tac expectEq (rejections "struct __va_list_tag { int x; } s; int f(void) { return s.x; }") []
  run_tac expectEq (match parse "typedef __builtin_va_list V; struct S { int a; } s;" with
    | .ok p => (Slice.checkVaTag { p with composites := #[p.composites[1]!, p.composites[0]!] }).rejections.map (·.id)
    | .error e => #[e]) #["slice.va-list-entry"]
  -- Pointer arithmetic on a row pointer whose structure is outside the
  -- slice (packed: `Slice.compOk`), `Slice.checkPtrComp`.
  run_tac expectEq (rejections "struct __attribute__((packed)) S { char c; int x; }; long f(struct S (*p)[2], struct S (*q)[2]) { return q - p; }") ["slice.type", "slice.type"]
  run_tac expectEq ((rejections "int f(void) { int a[2][2] = {{1, 2}, {3, 4}}; return a[1][0]; }").contains "slice.init") true
  run_tac expectEq ((rejections "int f(void) { char a[2][3] = {\"ab\", \"cd\"}; return a[1][0]; }").contains "slice.init") true
  -- A pointer to a volatile array is a pointer to volatile (#1190 (a)).
  run_tac expectEq (rejections "int f(volatile int (*p)[2]) { return 0; }") []
  trivial

end VerifiedCC.MultidimTests
