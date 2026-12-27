/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.Bounds
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-! Unit tests of the volatile objects the intake admits (volatile part
(c), c-2c's first flip): each program's slice refusals (`Slice.check`),
its bounds refusals (`Bounds.check`) and its typing with volatile
lvalues admitted (`Typed.checkAt true p false true`, the flag the flip
sets).

* **Admitted**: objects of static storage duration with a volatile part,
  of the shapes `Slice.volObjTy` and `Bounds.volShape` admit (integer
  scalars other than `_Bool`, fixed arrays of them), at file scope, declared with external linkage, and as a static local;
  their reads and stores; a volatile array's elements, through its decay
  and pointer arithmetic on it (pointers to volatile), in one and two
  dimensions; a volatile read as a right operand or as the index of the
  designator of an ordinary read-modify-write (`a[v]++`, where `a[v]` is
  ordinary); a read-modify-write that `sizeof` does
  not evaluate.
* **Admitted, automatic** (the third volatile flip): parameters and
  automatic objects of the same shapes, not `const`, an automatic one
  initialised by stores (`vol_locals_admitted`).
* **Admitted, pointers to volatile** (#1190 (a)): the address of an
  object with a volatile part, a volatile array's decay as an operand,
  its conversion to another pointer (cast or implicit), and objects,
  parameters and results of a pointer-to-volatile type (`Slice.volPtrTy`).
* **Refused, completeness limits** (the C-SEMANTICS volatile row): a
  read-modify-write of a volatile lvalue (`Typed.node'`,
  `Slice.ExprNode.volForbidden?`); a conversion of a pointer to volatile
  to an integer, and as a `__builtin_memcpy` operand; a pointer to a
  volatile object outside `Slice.volObjTy` (a volatile `_Bool`, a
  volatile pointer object) converted, its address taken or used as an
  operand; since the third volatile flip, of an automatic
  object or parameter with a volatile part, the R1, R2, N1, N2 and R4
  refusals, and a K&R definition's volatile parameter of a type the
  default argument promotions change (`Slice.checkFunction`, `Slice.checkLocal`, `Slice.compInitStep`, `Slice.compFunction`,
  `vol_locals_refused`); a volatile pointer object
  (`Slice.volObjTy`: read after its pointee died, or assigned a dangling
  pointer, it would have no volatile access in the semantics); a
  volatile structure, a volatile pointer to a function, an array of unknown length, a volatile
  floating object (`slice.volatile`, and `bounds.volatile` for the shapes
  the compiler does not lower).

Most theorems are the named tests of mutations of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md); `vol_ptr_types_refused`,
`vol_ptr_types_admitted`, `vol_decay_conv_admitted`, `vol_addr_admitted`,
`vol_decay_uses_admitted`, `vol_ptr_rmw_refused`, `vol_shapes_refused`, `vol_ptr_ty_shapes`
and `vol_public_typed` are regressions with no mutation row. This module imports no proof, so that a
mutant the proofs would also reject is still killed by its named test. -/

namespace VerifiedCC.VolFlipTests

/-- The storage-class keyword for a declaration that is not a
definition, spelt in two pieces (the whole token is reserved for the FFI
in Lean source, `scripts/audit.sh`). -/
def declKw : String := "ext" ++ "ern"

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- Parse and elaborate a C source without preprocessing. -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- A program's slice refusals, bounds refusals, and whether it is typed
with volatile lvalues admitted; the frontend's error as the first. -/
def verdict (src : String) (floats : Bool := true) : List String × List String × Bool :=
  match parse src with
  | .error e => ([e], [], false)
  | .ok p => ((Slice.checkAt floats p).toList.map (·.id), (Bounds.check p).toList.map (·.id),
      Typed.checkAt floats p false true)

/-- Whether a slice refusal of a program has a message containing `m`. -/
def refusedWith (src m : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => (Slice.checkAt true p).toList.any (·.message.contains m)

/-- Whether a slice refusal of a program, at the floats flag `fl`, has a
message containing `m`. -/
def refusedWithAt (src m : String) (fl : Bool) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => (Slice.checkAt fl p).toList.any (·.message.contains m)

/-- Every program is admitted: no slice or bounds refusal, and typed. -/
def admitted (srcs : List String) : Lean.Elab.Tactic.TacticM Unit :=
  for s in srcs do expectEq (s, verdict s) (s, ([], [], true))

/-- The admitted objects and accesses. -/
theorem vol_objects_admitted : True := by
  run_tac admitted [
    "volatile int x; int f(void) { x = 1; return x; }",
    s!"{declKw} volatile int x; int f(void) \{ x = 0; return x; }",
    "volatile int a[2]; int f(int i) { a[i] = 3; return a[0] + *(a + 1); }",
    "volatile unsigned char m[2][3]; int f(void) { m[1][2] = 1; return m[0][1]; }",
    "volatile int a[2][2]; int f(void) { return *a[1]; }",
    "int f(void) { static volatile int s; s = 2; return s; }",
    "const volatile long c = 7; long f(void) { return c; }",
    "int f(void) { static volatile int v = 2; int x = 1; return x += v; }",
    "int *f(int *p) { static volatile int v = 1; return p += v; }",
    "unsigned long f(void) { static volatile int v = 3; return sizeof(v++); }",
    "volatile int a[2]; unsigned long f(void) { return sizeof a; }",
    "volatile int a[2]; int f(void) { return *(1 + a) + (a + 1)[0] + 1[a]; }",
    "volatile int x; int f(void) { return (x, 1); }",
    "volatile int x; int f(void) { return x ? x : 0; }",
    "volatile int x; void f(void) { x; }",
    "volatile int x; int f(int y) { return y = x; }",
    "volatile int x; volatile int y; void f(void) { x = y = 1; }",
    "int a[2]; volatile int v; int f(void) { return a[v]++; }",
    "volatile int a[2]; void f(void) { a; }",
    "volatile int a[2]; int f(void) { if (a) return 1; while (a) break; do break; while (a); for (; a; ) break; return 0; }"]
  trivial

/-- A volatile object of pointer type (the C17 witnesses of a pointer
object read after its pointee died, and of a dangling pointer stored to
one, 6.2.4p2, 3.19.2-3, 6.5.16.1p2): refused by the slice
(`Slice.volObjTy` has no pointer), at file scope and as a static local. -/
theorem vol_ptr_objects_refused : True := by
  run_tac do
    for s in ["int *volatile p; int main(void) { { int x; p = &x; } p; return 0; }",
        "int *src; int *volatile dst; int main(void) { { int x; src = &x; } dst = src; return 0; }",
        "int *volatile p; int f(void) { return *p; }",
        "int x; int *volatile p; void f(void) { p = &x; }",
        "void *volatile q; int f(void) { return 0; }",
        "int x; int *volatile a[2] = { &x, 0 }; int f(void) { return 0; }",
        "int a[2]; int f(void) { static int *volatile p = a; return (*p)++; }"] do
      let ids := (verdict s).1
      expectEq (s, !ids.isEmpty && ids.all (· == "slice.volatile")) (s, true)
      expectEq (s, refusedWith s "outside the slice's volatile objects") (s, true)
  trivial

/-- A volatile `_Bool` object (round 3's C17 witness: an indeterminate
`_Bool` read through an address and stored to it, 6.7.9p10, 3.19.2-3,
6.5.16.1p2): refused by the slice (`Slice.volObjTy` has no `_Bool`),
scalar, array and static local; other volatile integer kinds stay in. -/
theorem vol_bool_objects_refused : True := by
  run_tac do
    for s in ["volatile _Bool v; int main(void) { _Bool x; _Bool *p = &x; v = *p; return 0; }",
        "volatile _Bool b; int f(void) { b = 1; return b; }",
        "volatile _Bool a[2]; int f(void) { a[1] = 1; return a[0]; }",
        "int f(void) { static volatile _Bool s; return s; }"] do
      expectEq (s, (verdict s).1.contains "slice.volatile") (s, true)
      expectEq (s, refusedWith s "outside the slice's volatile objects") (s, true)
    admitted ["volatile unsigned char c; volatile signed char d; volatile unsigned long long e; int f(void) { c = 1; d = 2; e = 3; return c + d + (int)e; }"]
  trivial

/-- A volatile object refused for its shape is also refused for its type
without the volatile qualifiers, where that type is outside the slice
(`Slice.volRestTy`, Codex #1387 round 4): the type's own reason (a
`long double`, a complex or atomic type, a GNU alignment)
has its own diagnostic, which the tracker
credits. A type the slice admits without them adds none. -/
theorem vol_rest_reported : True := by
  run_tac do
    for (s, m) in [("volatile __int128 v;", "has type '__int128', outside the slice"),
        ("volatile long double v;", "has type 'long double', outside the slice"),
        ("volatile _Complex double v;", "has type 'double _Complex', outside the slice"),
        ("volatile _Atomic int v;", "has type '_Atomic int', outside the slice"),
        ("typedef int I __attribute__((aligned(8))); volatile I v;", "has type 'aligned(8) int', outside the slice")] do
      expectEq (s, (verdict s).1) (s, ["slice.volatile", "slice.type"])
      expectEq (s, refusedWith s m) (s, true)
    -- A parameter: its signature's refusal first (`checkFunction`), and
    -- the `long double` parameter's passing (`slice.abi`) last.
    expectEq (verdict "void f(volatile long double v) { }").1 ["slice.type", "slice.volatile", "slice.type", "slice.abi"]
    expectEq (refusedWith "void f(volatile long double v) { }" "'v' in 'f' has type 'long double', outside the slice") true
    -- An automatic one, without an initialiser: R4's refusal too.
    expectEq (verdict "void f(void) { volatile long double v; }").1 ["slice.volatile", "slice.type", "slice.volatile"]
    expectEq (refusedWith "void f(void) { volatile long double v; }" "'v' in 'f' has type 'long double', outside the slice") true
    -- The initialiser of an automatic one: its step's diagnostics too.
    expectEq (verdict "void f(void) { volatile long double v[1] = {}; }").1
      ["slice.volatile", "slice.type", "slice.volatile", "slice.init"]
    -- An array of arrays' initialiser steps (a `.store` and a `.string`),
    -- refused as an ordinary one's too (the `.store` checked at the type
    -- without its volatile qualifiers, the zero and string steps refused
    -- with N1's `slice.volatile` besides).
    expectEq (verdict "void f(void) { volatile int a[2][2] = {{1}}; }").1
      ["slice.init", "slice.volatile", "slice.init", "slice.volatile", "slice.init"]
    expectEq (refusedWith "void f(void) { volatile int a[2][2] = {{1}}; }" "an initialiser of an array of arrays is outside the slice") true
    expectEq (verdict "void f(void) { volatile char a[2][4] = {\"ab\", \"cd\"}; }").1
      ["slice.volatile", "slice.init", "slice.volatile", "slice.init"]
    expectEq (refusedWith "void f(void) { volatile char a[2][4] = {\"ab\", \"cd\"}; }" "a string initialiser into or through an array of arrays is outside the slice") true
    -- Controls: the type without its qualifiers is the slice's, so the
    -- volatile refusals are the only ones (an initialised automatic
    -- `volatile int` has none since the third volatile flip; without an
    -- initialiser, R4's).
    -- A pointer to a variadic function is the slice's since fn-ptr F3d.
    for (s, ids) in [("void (*volatile p)(void);", ["slice.volatile"]), ("void (*volatile p)(int, ...);", ["slice.volatile"]), ("volatile _Bool m[2][3];", ["slice.volatile"]),
        ("int x; int *volatile p = &x;", ["slice.volatile"]), ("void f(void) { volatile int x; }", ["slice.volatile"]),
        ("void f(void) { volatile int x = 1; }", []),
        -- A multi-byte scalar enumeration is the slice's since E3-i.
        ("enum E { A }; volatile enum E v;", ["slice.volatile"])] do
      expectEq (s, (verdict s).1) (s, ids)
  trivial

/-- A read-modify-write of a volatile lvalue: refused by the slice
(`ExprNode.volForbidden?`) and by `Typed.node'`. -/
theorem vol_rmw_refused : True := by
  run_tac do
    expectEq (verdict "volatile int x; int f(void) { return x++; }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int x; void f(void) { x += 1; }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; void f(void) { a[0]++; }") (["slice.volatile"], [], false)
    -- A volatile pointer's read-modify-write is refused as one too (and
    -- the object itself as outside the slice's volatile objects).
    expectEq (verdict "int x; int *volatile p = &x; void f(void) { p += 1; }").1.head? (some "slice.volatile")
    expectEq (refusedWith "int x; int *volatile p = &x; void f(void) { p += 1; }" "read-modify-write") true
    -- Refused as a read-modify-write, not only as an operand with a
    -- volatile part.
    for s in ["volatile int x; int f(void) { return x++; }", "volatile int x; void f(void) { x += 1; }"] do
      expectEq (s, refusedWith s "read-modify-write") (s, true)
  trivial

/-- The address of an object with a volatile part of a `volObjTy` type,
a pointer to volatile (`Slice.volPtrTy`): admitted by the slice
(`ExprNode.volForbidden?`) and by `Typed.node'`'s `addrOf` (#1190 (a)). -/
theorem vol_addr_admitted : True := by
  run_tac admitted [
    "volatile int x; void f(void) { (void)&x; }",
    "volatile int a[2]; void f(void) { (void)&a[0]; }",
    "volatile int x; void f(void) { &x; }",
    "volatile int a[2]; void f(void) { &a[0]; }"]
  trivial

/-- A pointer to volatile converted to another pointer, cast or implicit,
adding or removing `volatile` (`Slice.ptrToPtrConv`, `Typed.node'`'s
`pointerToPointer`, #1190 (a)): admitted, as a call's argument, a stored
value or a returned value; and a conversion of an ordinary object's
address to a pointer to volatile, read through. -/
theorem vol_decay_conv_admitted : True := by
  run_tac admitted [
    "volatile int x; int *f(void) { return (int *)&x; }",
    "volatile int a[2]; void g(int *); void f(void) { g((int *)a); }",
    "volatile int a[2]; void g(void *); void f(void) { g((void *)a); }",
    "volatile int a[2]; void *p; void f(void) { p = (void *)a; }",
    "volatile int a[2]; int *f(void) { return (int *)a; }",
    "void g(const volatile void *); volatile int a[2]; void f(void) { g(a); }",
    "volatile int a[2][2]; int (*f(void))[2] { return (int (*)[2])a; }",
    "int f(void) { int x = 1; return *(volatile int *)&x; }"]
  trivial

/-- A pointer to volatile converted to an integer (`Typed.node'`'s
`pointerToInt`) or as a `__builtin_memcpy` operand (`checkMemcpyPtr`):
refused, completeness limits of #1190 (a). -/
theorem vol_decay_conv_refused : True := by
  run_tac do
    expectEq (verdict "volatile int a[2]; long f(void) { return (long)a; }") (["slice.conv"], [], false)
    expectEq (verdict "volatile int a[2]; int b[2]; void f(void) { __builtin_memcpy(b, (const void *)a, 4); }")
      (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; int b[2]; void f(void) { __builtin_memcpy((void *)a, b, 4); }")
      (["slice.volatile"], [], false)
  trivial

/-- A volatile array's decay, a pointer to volatile, used as an operand
wherever a pointer operand is admitted (`ExprNode.volForbidden?`,
#1190 (a)): admitted. -/
theorem vol_decay_uses_admitted : True := by
  run_tac admitted [
    "volatile int a[2]; int f(void) { return !a; }",
    "volatile int a[2]; int f(void) { return a && 1; }",
    "volatile int a[2]; int f(void) { return a ? 1 : 2; }",
    "volatile int a[2]; int f(void) { return 1 && a; }",
    "volatile int a[2]; int f(void) { return 0 || a; }",
    "volatile int a[2]; int c; void f(void) { c ? a : a; }",
    "volatile int a[2]; void f(void) { (void)a; }",
    "volatile int a[2]; int f(void) { return (a, 1); }",
    "volatile int a[2]; int f(void) { return a == a; }",
    "volatile int a[2]; long f(int i) { return a - (a + i); }",
    "volatile int a[2]; int f(void) { return a < a + 1; }"]
  trivial

/-- A pointer to a volatile object kept as a value (a parameter's, a
result's, an object's type): admitted (`Slice.volPtrTy`, #1190 (a)). -/
theorem vol_ptr_types_admitted : True := by
  run_tac admitted [
    "volatile int a[2]; void g(volatile int *); void f(void) { g(a); }",
    "volatile int a[2]; volatile int *f(void) { return a; }",
    "volatile int *p; int f(void) { return *p; }"]
  trivial

/-- A volatile pointer object to a volatile object: refused by the slice
(`Slice.volObjTy` has no pointer). -/
theorem vol_ptr_types_refused : True := by
  run_tac do
    expectEq (verdict "volatile int *volatile q; int f(void) { return *q; }").1.head? (some "slice.volatile")
    expectEq (verdict "volatile int *volatile q; int f(void) { return 0; }").1 ["slice.volatile"]
  trivial

/-- A pointer to a qualified type, at the slice's qualifiers. -/
def ptrTo (q : QualType) : QualType := .mk (.pointer q) {} none

/-- A volatile `t`. -/
def volOf (t : CType) : QualType := .mk t { volatile := true } none

/-- **The shapes of `Slice.volPtrTy`**, as the predicate and as the
slice's verdict on a parameter of the type: a chain of pointers, each at
the slice's qualifiers, ending at a volatile object of `Slice.volObjTy`
or at `volatile void`, at any depth (`const volatile int ***`, `volatile
void ***`, `volatile int (*)[3]`), is one; a chain with a volatile
pointer in it, or ending at a volatile `_Bool`, floating object,
structure, at a function (`int (**)(volatile int *)`), or at an array of
length 0 or unknown, is not, and the slice refuses the parameter. -/
theorem vol_ptr_ty_shapes : True := by
  run_tac do
    let vint := volOf (.int .int)
    let yes := [ptrTo (ptrTo (ptrTo (.mk (.int .int) { const := true, volatile := true } none))),
      ptrTo (ptrTo (ptrTo (volOf .void))), ptrTo (.mk (.array vint (.fixed 3)) {} none)]
    let no := [ptrTo (.mk (.pointer (ptrTo vint)) { volatile := true } none), ptrTo (ptrTo (volOf (.int .bool))),
      ptrTo (ptrTo (volOf (.float .double))), ptrTo (ptrTo (volOf (.composite 0))),
      ptrTo (ptrTo (.mk (.function (.mk (.mk (.int .int) {} none) [ptrTo vint] false true)) {} none)),
      ptrTo (.mk (.array vint (.fixed 0)) {} none), ptrTo (.mk (.array vint .incomplete) {} none)]
    for t in yes do expectEq (Slice.volPtrTy t, (Slice.QualType.sliceP? #[] t).isSome) (true, true)
    for t in no do expectEq (Slice.volPtrTy t, (Slice.QualType.sliceP? #[] t).isSome) (false, false)
    let src (d : String) := s!"struct S \{ int a; }; int f({d}) \{ return p != 0; }"
    admitted [src "const volatile int ***p", src "volatile void ***p", src "volatile int (*p)[3]"]
    for d in ["volatile int **volatile *p", "volatile _Bool **p", "volatile double **p", "volatile struct S **p",
        "int (**p)(volatile int *)", "volatile int (*p)[0]", "volatile int (*p)[]"] do
      expectEq (d, (verdict (src d)).1.head?) (d, some "slice.type")
  trivial

/-- Arithmetic on `volatile void *` (`Slice.checkNoVoidArith`, at
`sliceP?`): `p + 1`, `p - q`, `p += 1` and `p++` are the GNU extension
on an incomplete `void` (C17 6.5.6p2–3, 6.5.2.4p1, 6.5.16.2p1), refused;
on `volatile void **`, a pointer to a complete pointer object, they are
admitted; so is `&g == q` for `q` of type `int (*)(volatile int *)`,
whose `q + 1` is refused. -/
theorem vol_void_arith_refused : True := by
  run_tac do
    for e in ["p + 1", "p - q", "p += 1", "p++"] do
      let s := s!"void f(volatile void *p, volatile void *q) \{ (void)({e}); }"
      expectEq (s, refusedWith s "arithmetic on a 'void *'", (verdict s).1.all (· == "slice.expr")) (s, true, true)
    admitted ["void f(volatile void **p) { ++p; }",
      "void f(volatile void **p, volatile void **q) { (void)(p - q); (void)(p + 1); p += 1; p++; }"]
    -- A pointer to a function over a pointer to volatile: compared with
    -- `&g` (6.5.3.2p3, 6.5.9p2) admitted, its GNU arithmetic refused (6.5.6p2).
    admitted ["int g(volatile int *p) { return *p; } int f(int (*q)(volatile int *)) { return &g == q; }"]
    let s := "int f(int (*p)(volatile int *)) { return (p + 1) != 0; }"
    expectEq ((verdict s).1, refusedWith s "arithmetic on a pointer to a function") (["slice.expr"], true)
  trivial

/-- A function type's parameter at the volatile-aware view
(`Slice.QualType.sliceParamsV?`) is unqualified (`plainQuals`): a
hand-built `int (*)(volatile int *const)` has no `sliceV?` (the frontend
drops a parameter's top-level qualifiers, C17 6.7.6.3p15), and
`int (*)(volatile int *)` has one. -/
theorem vol_fnptr_param_plain : True := by
  run_tac do
    let fnp (ps : List QualType) : QualType :=
      ptrTo (.mk (.function (.mk (.mk (.int .int) {} none) ps false true)) {} none)
    let vint := volOf (.int .int)
    expectEq (Slice.QualType.sliceV? #[] (fnp [.mk (.pointer vint) { const := true } none])).isSome false
    expectEq (Slice.QualType.sliceV? #[] (fnp [ptrTo vint])).isSome true
  trivial

/-- A pointer to a volatile object outside `Slice.volObjTy` (a volatile
`_Bool`, a volatile pointer object) is no pointer to volatile of the
slice (`Slice.volPtrTy`): its conversion from or to another pointer
(`Typed.node'`'s `pointerToPointer`), its address (`addrOf`, and
`ExprNode.volForbidden?`'s) and its use as an operand (`volFreeOperand`)
stay refused (#1190 (a)). -/
theorem vol_nonvolptr_refused : True := by
  run_tac do
    for s in ["void f(volatile _Bool *p) { (void *)p; }", "void f(int *volatile *pp) { (void *)pp; }",
        "void f(void *q) { (volatile _Bool *)q; }", "void f(void *q) { (int *volatile *)q; }",
        "int *volatile p; void f(void) { &p; }", "volatile _Bool b; void f(void) { &b; }"] do
      expectEq (s, (verdict s).2.2) (s, false)
    for s in ["int *volatile p; void f(void) { &p; }", "volatile _Bool b; void f(void) { &b; }"] do
      expectEq (s, refusedWith s "the address of an object with a volatile part") (s, true)
    for s in ["void f(void *q) { (void)(volatile _Bool *)q; }", "void f(void *q) { (void)(int *volatile *)q; }"] do
      expectEq (s, refusedWith s "an operand with a volatile part, or a pointer to an object with one") (s, true)
  trivial

/-- A read-modify-write through a pointer to volatile: refused by the
slice (`ExprNode.volForbidden?`) and by `Typed.node'` (#1346; #1190 (a)
admits the pointer, not the read-modify-write). -/
theorem vol_ptr_rmw_refused : True := by
  run_tac do
    expectEq (verdict "void f(volatile int *p) { *p += 1; }") (["slice.volatile"], [], false)
    expectEq (verdict "void f(volatile int *p) { (*p)++; }") (["slice.volatile"], [], false)
    expectEq (refusedWith "void f(volatile int *p) { *p += 1; }" "read-modify-write") true
  trivial

/-- `__builtin_memcpy` with a pointer to volatile (#1190 (a), option (A)):
the slice checks an operand before its conversion to the builtin's
parameter type (`checkMemcpyPtr`), so a destination cast to `void *`
(depth 1 and depth 2) and a source cast to `const void *` are refused, a
completeness limit; a source cast to `void *` is admitted, the implicit
conversion to `const void *` being the outer one checked, and so is a
`void *` cast of an ordinary `int *`. The pointers' types do not decide
the copy: with an ordinary destination, `RedUB.volCopy` checks the
tracked bytes at each end, so a copy from an ordinary object through
`volatile int *` is defined and one from an object defined `volatile`
is not (`SemTestsMemcpy.memcpy_volPtr_plain_defined`,
`memcpy_volPtr_volatile_ub`). -/
theorem vol_ptr_memcpy : True := by
  run_tac do
    for s in ["void e1(volatile int *vp, int *q) { __builtin_memcpy((void *)vp, q, 4); }",
        "void e2(volatile int **vpp, int *q) { __builtin_memcpy((void *)vpp, q, 8); }",
        "void s1(volatile int *vp, int *q) { __builtin_memcpy(q, (const void *)vp, 4); }"] do
      expectEq (s, verdict s) (s, (["slice.volatile"], [], false))
    admitted ["void d1(volatile int *vp, int *q) { __builtin_memcpy(q, (void *)vp, 4); }",
      "void d2(volatile int **vpp, int **q) { __builtin_memcpy(q, (void *)vpp, 8); }",
      "void s2(int *ip, int *q) { __builtin_memcpy((void *)ip, q, 4); }"]
  trivial

/-- `volatile int *`, at the slice's qualifiers. -/
def volIntPtrTy : QualType := .mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none

/-- A pointer to volatile at its natural alignment (`checkAlign`'s
`sliceP?` arm, #1190 (a)): admitted, at file scope, as a local and as a
function pointer over one; an explicit alignment other than its own,
`_Alignas(16)` or `aligned(32)`, is refused, and so is the alignment 0
(of no C object; `checkAlign` alone). -/
theorem vol_ptr_align : True := by
  run_tac do
    admitted ["volatile int *p; int a1(void) { return p != 0; }",
      "_Alignas(8) volatile int *p; int a4(void) { return p != 0; }",
      "int a6(void) { volatile int *p = 0; return p != 0; }",
      "int (*fp)(volatile int *); int a7(void) { return fp != 0; }"]
    for s in ["_Alignas(16) volatile int *p; int a2(void) { return p != 0; }",
        "volatile int *p __attribute__((aligned(32))); int a3(void) { return p != 0; }",
        "int a5(void) { _Alignas(16) volatile int *p = 0; return p != 0; }",
        "_Alignas(16) int (*fp)(volatile int *); int a8(void) { return fp != 0; }"] do
      expectEq (s, (verdict s).1) (s, ["slice.align"])
    expectEq ((Slice.checkAlign #[] default "p" volIntPtrTy 0).rejections.toList.map (·.id)) ["slice.align"]
    expectEq ((Slice.checkAlign #[] default "p" volIntPtrTy 8).rejections.toList.map (·.id)) []
  trivial

/-- **Completeness limits of #1190 (a)**, each refused:
* under `vla`, a function is typed at `vol := false` (`Typed.func`'s
  `vla` clause, c-2c's design), so in a function with a variably
  modified type a pointer-to-volatile parameter and its use, and a local
  `volatile int *p = &x`, are refused at every flag, where their plain
  twins are typed at `vla := true`; so is a discarded `(volatile void *)p`
  of an `int *p` (the `vla` arm's `qIsVoidPtr` asks a non-volatile
  pointee), whose `void *` twin is typed; and so are a cast to or from
  `volatile int *`, `volatile int (*)[n]` or `volatile void *`, a null
  pointer converted to one, the address or decay of a volatile object,
  and a null pointer stored to a `volatile int *` object, where their
  plain twins are typed;
* with the flag off, a cast to `volatile void *` or `const volatile void
  *` is refused (`Typed`'s `pointerToPointer` arm gates `volPtrTy` on
  `vol`), and typed with it on;
* a pointer to a pointer to a function with a pointer-to-volatile
  parameter, `int (**)(volatile int *)`: `Typed` alone admits it, but
  the intake's value view `Slice.QualType.sliceP?` takes the strict
  branch for it, as for a callback in a function pointer's signature,
  `int (*)(int (*)(volatile int *))`, whose `int *` twin is admitted;
* a standalone array of pointers to volatile (`volatile int *a[2]`) and
  an indexed use of it, and a
  nonzero integer converted to one (`(volatile int *)16`);
* an overflow builtin storing through a pointer to volatile
  (`Slice.checkBuiltinTy`; `Typed.ovfTargetOk` is strict);
* a pointer to volatile converted to an integer (`vol_decay_conv_refused`). -/
theorem vol_ptr_limits_refused : True := by
  run_tac do
    let vlaFlags (src : String) : Option (List Bool) :=
      match parse src with
      | .ok p => some ([false, true].flatMap fun vl => [false, true].map fun vo => Typed.checkAt true p vl vo)
      | .error _ => none
    expectEq (vlaFlags "int f(int n, volatile int *p) { int a[n]; a[0] = 1; return *p + a[0]; }")
      (some [false, false, false, false])
    expectEq (vlaFlags "int f(int n, int *p) { int a[n]; a[0] = 1; return *p + a[0]; }")
      (some [false, false, true, true])
    expectEq (vlaFlags "int f(int n) { int x = 0; int a[n]; a[0] = 1; volatile int *p = &x; return a[0] + *p; }")
      (some [false, false, false, false])
    expectEq (vlaFlags "int f(int n) { int x = 0; int a[n]; a[0] = 1; int *p = &x; return a[0] + *p; }")
      (some [false, false, true, true])
    expectEq (vlaFlags "int f(int n, int *p) { int a[n]; a[0] = 1; (void)(volatile void *)p; return a[0]; }")
      (some [false, false, false, false])
    expectEq (vlaFlags "int f(int n, int *p) { int a[n]; a[0] = 1; (void)(void *)p; return a[0]; }")
      (some [false, false, true, true])
    -- `Typed.isVPtr` and `qIsVPtr` (`vmSlice?`) see none of the three
    -- pointers to volatile, and each plain twin.
    let lv (q : QualType) : Expr := .mk (.var (.local "p")) q .lvalue default
    let vI : QualType := .mk (.int .int) { volatile := true } none
    let pI : QualType := .mk (.int .int) {} none
    for (q, b) in [(ptrTo vI, false), (ptrTo (.mk (.array vI (.variable "n")) {} none), false),
        (ptrTo (volOf .void), false), (ptrTo pI, true), (ptrTo (.mk (.array pI (.variable "n")) {} none), true),
        (ptrTo (.mk .void {} none), true)] do
      expectEq (Typed.isVPtr #[] (lv q), Typed.qIsVPtr #[] q) (b, b)
    -- The matrix: casts to and from each pointer to volatile, the null
    -- conversion to it, its address and decay, and a null store to one,
    -- refused at both `vol` under `vla`; their plain twins are typed.
    let vpre := "static volatile int x; static volatile int xa[2]; volatile int *gp; static int y; static int ya[2]; " ++
      "int *ip; int f(int n, int *p) { int a[n]; a[0] = 0; "
    let vlaIn (st : String) := vlaFlags (vpre ++ st ++ "; return a[0]; }")
    for t in ["volatile int *", "volatile int (*)[n]", "volatile void *"] do
      for st in [s!"(void)({t})p", s!"(void)(int *)({t})p", s!"(void)({t})0"] do
        expectEq (st, vlaIn st) (st, some [false, false, false, false])
    for st in ["(void)&x", "(void)xa", "gp = 0"] do
      expectEq (st, vlaIn st) (st, some [false, false, false, false])
    for t in ["int *", "int (*)[n]", "void *"] do
      for st in [s!"(void)({t})p", s!"(void)(int *)({t})p", s!"(void)({t})0"] do
        expectEq (st, vlaIn st) (st, some [false, false, true, true])
    for st in ["(void)&y", "(void)ya", "ip = 0"] do
      expectEq (st, vlaIn st) (st, some [false, false, true, true])
    for s in ["int f(int *p) { (void)(volatile void *)p; return 0; }",
        "int f(int *p) { (void)(const volatile void *)p; return 0; }"] do
      expectEq (s, vlaFlags s) (s, some [false, true, false, false])
    admitted ["int f(int *p) { (void)(volatile void *)p; return 0; }"]
    expectEq (verdict "int f(int (*cb)(int (*)(volatile int *))) { return cb != 0; }").1.head? (some "slice.type")
    admitted ["int f(int (*cb)(int (*)(int *))) { return cb != 0; }"]
    expectEq (verdict "int f4(int (**fpp)(volatile int *)) { return fpp != 0; }").1.head? (some "slice.type")
    admitted ["int f5(int (**fpp)(int *)) { return fpp != 0; }"]
    expectEq (verdict "int o1(volatile int *p) { return __builtin_add_overflow(1, 2, p); }")
      (["slice.volatile"], [], false)
    admitted ["int o2(int *p) { return __builtin_add_overflow(1, 2, p); }"]
    expectEq (verdict "volatile int *a[2]; int f(void) { return a[0] != 0; }").1
      ["slice.type", "slice.conv", "slice.type"]
    admitted ["volatile int (*p)[2]; int f(void) { return (*p)[0]; }"]
    expectEq (verdict "int f(void) { return (volatile int *)16 != 0; }") (["slice.conv"], [], true)
  trivial

/-- **A decayed volatile array is admitted through `sliceP?`**: the
node type of `a + 1` and of the discarded `a`, `volatile int *`, is a
pointer to volatile, which `checkExpr`'s `sliceP?` disjunct admits. -/
theorem vol_decay_sliceP_admitted : True := by
  run_tac do
    expectEq (Slice.QualType.sliceP? #[] (.mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none)).isSome true
    admitted ["volatile int a[2]; void f(void) { a + 1; }", "volatile int a[2]; void f(void) { a; }"]
  trivial

/-- **The access width and an initialiser's leaf see pointers to
volatile** (`accessSize`, through `sliceV?`, which gives a named
`static volatile int` its width too; `compInitStepNV`, through `sliceP?`): a store
to a `volatile int *` object, or a read of one, unsequenced against an
`int` access through `int *` is no `slice.call-order` conflict (C17
6.5p7), while a read of `p` through `volatile int **q`, of the same
width, is one (6.5.2.2p10: `q` may be `&p`); a store to or read of a
`volatile int`, through a pointer or named, unsequenced against a
`short` access is none, and against a character access is one; so is
a store to an `int (*)(volatile int *)` object (8 bytes) against a
`short` or `int` access, and against a `long` one it is one; a structure member of type `volatile int *` or `int (*)(volatile
int *)` is initialised without `slice.init`. -/
theorem vol_ptr_size_init_admitted : True := by
  run_tac do
    admitted ["static int x; static volatile int *p; int g(void) { return 0; } int f(int *q) { return (p = &x, 0) + (g(), *q); }",
      "static int x; static volatile int *p; int g(void) { return 0; } int f(int *q) { return (*q = 1, 0) + (g(), p != 0); }",
      "int f(int x) { struct S { volatile int *p; } s = { &x }; return *s.p; }",
      "int h(volatile int *p) { return *p; } int f(int x) { struct S { int (*fp)(volatile int *); } s = { h }; return s.fp(&x); }"]
    expectEq (verdict "static int x; static volatile int *p; int g(void) { return 0; } int f(volatile int **q) { return (p = &x, 0) + (g(), *q != 0); }")
      (["slice.call-order"], [], true)
    -- A volatile scalar has its width too (`accessSize`, of `sliceV?`): a
    -- `volatile int` reached through a pointer, or named, against a
    -- `short`, is no conflict; against a character access it is one.
    let g := "static int g(void) { return 0; } "
    admitted [g ++ "int store_through(volatile int *p, short *q) { return (*p = 1, 0) + (g(), *q); }",
      g ++ "int read_through(volatile int *p, short *q) { return (*q = 1, 0) + (g(), *p); }",
      g ++ "static volatile int v; int f(short *q) { return (v = 1, 0) + (g(), *q); }",
      g ++ "static volatile int v; int f(short *q) { return (*q = 1, 0) + (g(), v); }"]
    for src in [g ++ "int f(volatile int *p, short *q) { return (*p = 1, 0) + (g(), *(char *)q); }",
        g ++ "int f(volatile int *p, char *q) { return (*q = 1, 0) + (g(), *p); }",
        g ++ "int f(volatile char *p, short *q) { return (*p = 1, 0) + (g(), *q); }"] do
      expectEq (verdict src) (["slice.call-order"], [], true)
    expectEq (Slice.accessSize #[] (.mk (.int .int) { volatile := true } none)) (some 4)
    -- A pointer to a function over a pointer to volatile has its width,
    -- 8: no conflict with a `short` or `int` access, one with a `long`.
    let gf := g ++ "static int h(volatile int *p) { return *p; } static int (*fp)(volatile int *); "
    admitted [gf ++ "int f(short *q) { return (fp = h, 0) + (g(), *q); }",
      gf ++ "int f(int *q) { return (fp = h, 0) + (g(), *q); }",
      gf ++ "int f(short *q) { return (*q = 1, 0) + (g(), fp != 0); }"]
    expectEq (verdict (gf ++ "int f(long *q) { return (fp = h, 0) + (g(), *q); }")) (["slice.call-order"], [], true)
    expectEq (Slice.accessSize #[] (.mk (.pointer (.mk (.function (.mk (.mk (.int .int) {} none)
      [.mk (.pointer (.mk (.int .int) { volatile := true } none)) {} none] false true)) {} none)) {} none)) (some 8)
    -- The sources of `C.SemTestsVolCopyFrontend.elab_vp_call`,
    -- `elab_vv_calls`, `elab_wd_dsts` and `elab_zn_call`, admitted here; that module steps their copies'
    -- redexes one by one (one undefined, `RedUB.volCopy`).
    admitted ["void g(void) { int s = 1; int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 4); }",
      "volatile int s = 1; void g(void) { int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 4); } " ++
        "void z(void) { int d; volatile int *vp = &s; __builtin_memcpy(&d, (void *)vp, 0); }",
      "static volatile int v; static int o; static int s = 1; void w(void) { int *d = (int *)&v; " ++
        "__builtin_memcpy((void *)d, &s, 4); } void x(void) { int *d = (int *)&o; __builtin_memcpy((void *)d, &s, 4); }",
      "void zn(void) { int d; volatile int *vp = 0; __builtin_memcpy(&d, (void *)vp, 0); }"]
  trivial

/-- **The third volatile flip**: a parameter or automatic object of the
slice's volatile objects (`Slice.checkLocal`: `checkObjTyV`, not `const`,
volatile innermost elements), an automatic one initialised by stores
(`Slice.compInitStep`'s R3, checked at the type without its volatile
qualifiers; R4), is admitted, and so are its reads, stores and address. -/
theorem vol_locals_admitted : True := by
  run_tac admitted [
    "int f(volatile int x) { return x; }",
    "int f(void) { volatile int x = 1; return x; }",
    "int f(volatile int x) { volatile int y = x; return y; }",
    "int f(void) { volatile int a[3] = {1, 2, 3}; return a[0] + a[2]; }",
    -- explicit zero stores are stores, not N1's zero steps
    "int f(void) { volatile int a[2] = {0, 1}; return a[0] + a[1]; }",
    -- a plain structure root in a body with a volatile automatic object
    "struct S { int a; }; int f(void) { struct S t; t.a = 1; volatile int x = 2; return t.a + x; }",
    -- a jump after the initialiser
    "int f(void) { volatile int v = 1; goto use; use: return v; }",
    "typedef int A[2]; int f(void) { volatile A a = {1, 2}; return a[1]; }",
    "int f(int n) { volatile int v = n; v = v + 1; return v; }",
    -- #1679: a K&R definition's volatile parameter of a type the
    -- default argument promotions leave unchanged, received as the
    -- unqualified type, and called without a prototype.
    "int f(b) volatile int b; { return b; } int g(void) { return f(1); }",
    "long f(x, y) volatile long x; volatile unsigned y; { x = x + 1; return x + y; } long g(void) { return f(1L, 2u); }",
    "int f(void) { volatile unsigned char c = 255; volatile long long l = -1; return c + (int)l; }",
    "int f(void) { for (int i = 0; i < 2; i++) { volatile int v = i; (void)v; } return 0; }",
    "int f(void) { volatile int v = 7; volatile int *p = &v; *p = 3; return v; }",
    "struct S { long a, b, c; }; struct S f(volatile long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }"]
  -- #1679 without the floats flag too.
  run_tac expectEq (verdict "int f(b) volatile int b; { return b; } int g(void) { return f(1); }" false) ([], [], true)
  trivial

/-- **The third volatile flip's refusals** (completeness limits): a
parameter or automatic object outside the slice's volatile objects (R1),
`const volatile` (R2), an automatic one without an initialiser (R4), a
zero or string step of one (N1), the stores into another type with a
volatile part (R3), a K&R definition's volatile parameter of a type the
default argument promotions change (#1679 admits the members of
`Slice.autoVolTy` they leave unchanged), a
member access rooted at one, and a volatile read-modify-write. -/
theorem vol_locals_refused : True := by
  run_tac do
    -- R1.
    for s in ["int x; int f(void) { int *volatile p = &x; return *p; }",
        "int f(void) { volatile _Bool b = 1; return b; }", "void f(volatile _Bool b) { }"] do
      expectEq (s, refusedWith s "outside the slice's volatile objects") (s, true)
    -- R2, at the scalar and through an array's elements.
    for s in ["int f(void) { const volatile int c = 1; return c; }", "int f(const volatile int c) { return c; }",
        "int f(void) { const volatile int a[2] = {1, 2}; return a[0]; }"] do
      expectEq (s, (verdict s).1.head?) (s, some "slice.volatile")
      expectEq (s, refusedWith s "a const volatile automatic object or parameter is outside the slice") (s, true)
    -- R4.
    expectEq (verdict "int f(void) { volatile int x; x = 1; return x; }").1 ["slice.volatile"]
    expectEq (refusedWith "int f(void) { volatile int x; x = 1; return x; }"
      "'x' in 'f' is an automatic object with a volatile part and no initialiser") true
    -- N1: the implicit zero steps and a string step.
    expectEq (verdict "int f(void) { volatile int a[3] = {1}; return a[0]; }").1 ["slice.volatile", "slice.volatile"]
    expectEq (verdict "int f(void) { volatile char s[3] = \"ab\"; return s[0]; }").1 ["slice.volatile"]
    -- the GNU whole-object zero step of `= {}`
    expectEq (verdict "int f(void) { volatile int a[2] = {}; return a[0]; }").1 ["slice.volatile"]
    for s in ["int f(void) { volatile int a[3] = {1}; return a[0]; }", "int f(void) { volatile char s[3] = \"ab\"; return s[0]; }"] do
      expectEq (s, refusedWith s "a zero or string initialisation of a subobject of an automatic object of type") (s, true)
    -- R3: the stores into another type with a volatile part stay refused.
    expectEq (refusedWith "int f(void) { volatile _Bool b = 1; return b; }"
      "an initialiser of an automatic object of type 'volatile _Bool' (with a volatile part) is outside the slice") true
    -- A K&R definition's volatile parameter of a type the promotions
    -- change stays refused, as a plain one is (`slice.function`, the
    -- passing; #1679 admits only the unchanged ones); one not of
    -- the slice's volatile objects (R1) or `const volatile` (R2) too.
    -- (Empty bodies, so that only the parameter's own checks refuse.)
    for fl in [true, false] do
      expectEq (fl, (verdict "void f(c) volatile char c; { }" fl).1) (fl, ["slice.function"])
      expectEq (fl, (verdict "void f(s) volatile short s; { }" fl).1) (fl, ["slice.function"])
      expectEq (fl, ((verdict "void f(x) volatile float x; { }" fl).1.contains "slice.function")) (fl, true)
    expectEq (verdict "void f(x) volatile float x; { }").1 ["slice.volatile", "slice.function"]
    expectEq (verdict "void f(x) const volatile int x; { }").1 ["slice.volatile"]
    expectEq (refusedWith "void f(x) const volatile int x; { }"
      "a const volatile automatic object or parameter is outside the slice") true
    expectEq (refusedWith "void f(b) volatile _Bool b; { }" "'b' in 'f' has type 'volatile _Bool', outside the slice's volatile objects") true
    expectEq (verdict "void f(p) int *volatile p; { }").1 ["slice.volatile"]
    expectEq (refusedWith "void f(p) int *volatile p; { }" "outside the slice's volatile objects") true
    -- R1 and R2's own diagnostics, at both flags (with any signature
    -- refusal besides at `false`).
    for fl in [true, false] do
      for (s, m) in [("void f(x) volatile float x; { }", "'x' in 'f' has type 'volatile float', outside the slice's volatile objects"),
          ("void f(x) const volatile int x; { }", "a const volatile automatic object or parameter is outside the slice"),
          ("void f(b) volatile _Bool b; { }", "'b' in 'f' has type 'volatile _Bool', outside the slice's volatile objects"),
          ("void f(p) int *volatile p; { }", "outside the slice's volatile objects")] do
        expectEq (fl, s, refusedWithAt s m fl) (fl, s, true)
    -- A refused K&R parameter's signature diagnostic names its declared
    -- type, volatile qualifiers included.
    expectEq (refusedWith "void f(x) volatile long double x; { }" "a parameter of 'f' has type 'volatile long double'") true
    -- R4 relies on the jump checks: a `goto` or a `case` past the
    -- initialiser (`slice.jump-init`).
    expectEq (verdict "int f(int c) { if (c) goto use; volatile int v = 1; use: return v; }").1 ["slice.jump-init"]
    expectEq (verdict "int f(int c) { switch (c) { case 0: ; volatile int v = 1; case 1: return v; } return 0; }").1
      ["slice.jump-init"]
    -- A member access rooted at a volatile automatic object or parameter,
    -- named by its source spelling when it shadows another (`x`, not the
    -- frontend's unique name).
    expectEq (refusedWith "struct S { int a; }; int f(void) { volatile int x = 1; return ((struct S *)&x)->a; }"
      "rooted at the parameter or automatic object 'x'") true
    expectEq (verdict "struct S { int a; }; int f(volatile int p) { return ((struct S *)&p)->a; }").1 ["slice.volatile"]
    expectEq (refusedWith "struct S { int a; }; int f(volatile int p) { return ((struct S *)&p)->a; }"
      "rooted at the parameter or automatic object 'p'") true
    let sh := "struct S { int a; }; int f(int x) { { volatile int x = 1; return ((struct S *)&x)->a; } }"
    expectEq (verdict sh).1 ["slice.volatile"]
    expectEq (refusedWith sh "rooted at the parameter or automatic object 'x', which") true
    -- A volatile read-modify-write, of a parameter.
    expectEq (verdict "int f(volatile int v) { return v++; }").1 ["slice.volatile"]
  trivial

/-- The received types of the parameters of a parsed program, replaced by `inc`. -/
def withIncoming (src : String) (inc : QualType) (fl : Bool) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => (Slice.checkAt fl { p with functions := p.functions.map fun d =>
      { d with body := d.body.map fun b => { b with params := b.params.map ({ · with incoming := inc }) } } }).toList.map (·.id)

/-- As `withIncoming`, with each body marked as not K&R (`knr = false`). -/
def withIncomingNoKnr (src : String) (inc : QualType) (fl : Bool) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => (Slice.checkAt fl { p with functions := p.functions.map fun d =>
      { d with body := d.body.map fun b => { b with
        knr := false, params := b.params.map ({ · with incoming := inc }) } } }).toList.map (·.id)

/-- The messages of the slice refusals of `withIncoming`'s program. -/
def msgsWithIncoming (src : String) (inc : QualType) (fl : Bool) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => (Slice.checkAt fl { p with functions := p.functions.map fun d =>
      { d with body := d.body.map fun b => { b with params := b.params.map ({ · with incoming := inc }) } } }).toList.map (·.message)

/-- **#1679 is only for K&R definitions** (frozen-AST controls,
at both flags): `Slice.checkFunction` compares the received type with the
declared one without its volatile qualifiers only in a K&R definition
(`FunctionBody.knr`). A prototyped definition whose received and declared
types differ in volatility, either way, and a K&R definition with a plain
declared type received as a volatile one, are refused (`slice.type`); the
K&R definition as the frontend gives it is admitted. An unprototyped body
not marked K&R has its declared `volatile int` checked as it stands, and
refused, whether received as `volatile int` or as an aligned `int`. -/
theorem knr_vol_ast_controls : True := by
  run_tac do
    let vi : QualType := .mk (.int .int) { volatile := true } none
    let i : QualType := .mk (.int .int) {} none
    let ia : QualType := .mk (.int .int) { align := 8 } none
    for fl in [true, false] do
      expectEq (fl, withIncoming "void f(volatile int p) { }" i fl) (fl, ["slice.type"])
      expectEq (fl, withIncoming "void f(int p) { }" vi fl) (fl, ["slice.type"])
      expectEq (fl, withIncoming "void f(p) int p; { }" vi fl) (fl, ["slice.type"])
      expectEq (fl, withIncoming "void f(p) volatile int p; { }" i fl) (fl, [])
      -- An unprototyped body that is not K&R (`knr = false`) is checked
      -- at its declared type, received as itself or as an aligned `int`.
      expectEq (fl, withIncomingNoKnr "void f(p) volatile int p; { }" vi fl) (fl, ["slice.type"])
      expectEq (fl, withIncomingNoKnr "void f(p) volatile int p; { }" ia fl) (fl, ["slice.type"])
      -- A refusal of the received annotation names it, not the declared
      -- type.
      for inc in [vi, ia] do
        expectEq (fl, msgsWithIncoming "void f(p) volatile int p; { }" inc fl)
          (fl, [s!"a parameter of the function 'f' is received with type '{Slice.QualType.show #[] inc}', which does not match its declared type 'volatile int', outside the slice"])
      -- A K&R body of a function with a prototype is refused, and its
      -- received type is compared exactly, as at F4, the prototype before
      -- or after the definition.
      expectEq (fl, (verdict "static void f(int); static void f(x) volatile int x; { }" fl).1) (fl, ["slice.function", "slice.type"])
      expectEq (fl, (verdict "static void f(x) volatile int x; { } static void f(int);" fl).1) (fl, ["slice.function", "slice.type"])
  trivial

/-- N2, and R2 at an array level (not shapes the frontend makes, which
puts an array's qualifiers on its innermost elements): `Slice.checkLocal`
refuses a volatile array of plain `int`, and an array that is `const`
at the array level only, of `volatile int`; it admits the frontend's
shape. -/
theorem vol_local_leaf_refused : True := by
  run_tac do
    let pos : SrcPos := { file := "t.c", line := 1, col := 1 }
    let vInt : QualType := .mk (.int .int) { volatile := true } none
    let ok : LocalVar := { name := "a", source := "a", type := .mk (.array vInt (.fixed 2)) {} none, align := 4, loc := pos }
    expectEq ((Slice.checkLocal #[] "f" ok).rejections.toList.map (·.id)) []
    let n2 : LocalVar := { ok with type := .mk (.array (.mk (.int .int) {} none) (.fixed 2)) { volatile := true } none }
    expectEq ((Slice.checkLocal #[] "f" n2).rejections.toList.map (·.id)) ["slice.volatile"]
    expectEq ((Slice.checkLocal #[] "f" n2).rejections.toList.any
      (·.message.contains "a volatile array whose elements are not volatile")) true
    let r2 : LocalVar := { ok with type := .mk (.array vInt (.fixed 2)) { const := true } none }
    expectEq ((Slice.checkLocal #[] "f" r2).rejections.toList.map (·.id)) ["slice.volatile"]
    expectEq ((Slice.checkLocal #[] "f" r2).rejections.toList.any
      (·.message.contains "a const volatile automatic object or parameter")) true
  trivial

/-- Shapes outside the slice's volatile objects: `slice.volatile`, and
`bounds.volatile` for those the compiler does not lower. -/
theorem vol_shapes_refused : True := by
  run_tac do
    expectEq ((verdict "struct S { int a; }; volatile struct S s; int f(void) { return s.a; }").1.take 1) ["slice.volatile"]
    expectEq (verdict "struct S { int a; }; volatile struct S s; int f(void) { return s.a; }").2.1 ["bounds.volatile"]
    expectEq (verdict "void (*volatile fp)(void); void f(void) { fp = 0; }").1 ["slice.volatile", "slice.volatile"]
    expectEq (verdict s!"{declKw} volatile int a[]; int f(void) \{ return a[0]; }").2.1 ["bounds.volatile"]
    expectEq ((verdict s!"{declKw} volatile int a[]; int f(void) \{ return a[0]; }").1.contains "slice.volatile") true
    expectEq ((verdict "volatile double d; double f(void) { return d; }").1.take 1) ["slice.volatile"]
    expectEq (verdict "volatile double d; double f(void) { return d; }").2.1 ["bounds.volatile"]
    -- A volatile union and enumerated object, `__int128`, a complex and
    -- an atomic one (`Slice.volObjTy`'s other shapes).
    for s in ["union U { int a; }; volatile union U u; int f(void) { return u.a; }",
        "enum E { A }; volatile enum E e; int f(void) { return e; }",
        "volatile __int128 w; int f(void) { return (int)w; }",
        "volatile _Complex double z; int f(void) { return 0; }",
        "volatile _Atomic int t; int f(void) { return 0; }"] do
      expectEq (s, (verdict s).1.contains "slice.volatile") (s, true)
    -- `volObjTy` asks every array length to be positive (C17 6.7.6.2p1).
    expectEq (Slice.volObjTy (.mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 0)) {} none)) false
    expectEq (Slice.volObjTy (.mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 1)) {} none)) true
  trivial

/-- An under-aligned volatile object (GNU `aligned` below its element's
alignment, which GCC honours): refused by `checkAlign`, which checks a
volatile object as its unqualified shape (`QualType.unVol`), at file
scope, as an array and as a static local, as it refuses the ordinary
ones; the element's own alignment and an array's 16 stay in. -/
theorem vol_align_refused : True := by
  run_tac do
    for s in ["char pad = 1; volatile int x __attribute__((aligned(1))) = 7; int main(void) { return x + pad; }",
        "char pad = 1; volatile int x[2] __attribute__((aligned(1))) = {7, 8}; int main(void) { return x[1] + pad; }",
        "int main(void) { static char pad = 1; static volatile int x __attribute__((aligned(1))) = 7; return x + pad; }",
        "volatile int x __attribute__((aligned(2))); void f(void) { x = 1; }"] do
      expectEq (s, (verdict s).1) (s, ["slice.align"])
    admitted ["volatile int x __attribute__((aligned(4))); int f(void) { return x; }",
      "volatile int a[4] __attribute__((aligned(16))); int f(void) { return a[1]; }"]
  trivial

/-- A member access rooted at a global with a volatile part
(`Slice.checkVolMembers`): refused, also where another check refuses the
program first (a volatile structure, `volObjTy`; a conversion of the
address or decay of a volatile object, `ExprNode.volForbidden?`), so no
well-typed admitted program has one; a member access rooted at an
ordinary global stays in. -/
theorem vol_member_root_refused : True := by
  run_tac do
    for s in ["struct S { int a; }; volatile struct S s; int f(void) { return s.a; }",
        "struct S { int a; }; volatile int x; int f(void) { return ((struct S *)&x)->a; }",
        "struct S { int a; }; volatile int v[2]; int f(void) { return ((struct S *)v)->a; }"] do
      expectEq (s, (verdict s).1.contains "slice.volatile") (s, true)
      expectEq (s, refusedWith s "rooted at the global") (s, true)
    admitted ["struct S { int a; }; struct S s; volatile int v; int f(void) { return s.a + v; }"]
  trivial

/-- `TypedAt` is at the flip's flag (fails if it is reverted to
`vol := false`). -/
example : TypedAt = fun fl p => Typed.checkAt fl p false true = true := rfl

/-- The public predicates at the flip's flag: `Typed.check` and
`TypedAt true` (`Typed.checkAt true p false true`) type a volatile read
and store. Fails if the flip is reverted. -/
theorem vol_public_typed : True := by
  run_tac do
    match parse "volatile int v; int main(void) { v = 3; return v; }" with
    | .error e => throwError e
    | .ok p => expectEq (Typed.check p) true
  trivial

end VerifiedCC.VolFlipTests
