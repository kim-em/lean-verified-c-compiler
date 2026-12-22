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
  scalars, `_Bool` among them, fixed arrays of them), at file scope, `extern`, and as a static local;
  their reads and stores; a volatile array's elements, through its decay
  and pointer arithmetic on it (`Slice.volDecay`), in one and two
  dimensions; a volatile read as a right operand or as the designator of
  an ordinary read-modify-write; a read-modify-write that `sizeof` does
  not evaluate.
* **Refused, completeness limits** (#1190 (a), the C-SEMANTICS volatile
  row): a read-modify-write of a volatile lvalue (`Typed.node'`,
  `Slice.ExprNode.volForbidden?`); the address of an object with a
  volatile part; a conversion of a pointer to one, to another pointer
  (cast or implicit) or to an integer, as a call's argument, a stored
  value, a `__builtin_memcpy` operand or a returned value, and every
  object, parameter or result of a pointer-to-volatile type; an automatic
  object or parameter with a volatile part and its initialiser
  (`Slice.checkLocal`, `Slice.compInitStep`); a volatile pointer object
  (`Slice.volObjTy`: read after its pointee died, or assigned a dangling
  pointer, it would have no volatile access in the semantics); a
  volatile structure, a volatile pointer to a function, an array of unknown length, a volatile
  floating object (`slice.volatile`, and `bounds.volatile` for the shapes
  the compiler does not lower).

Each theorem is the named test of mutations of `scripts/mutation_check.py`
(docs/design/MUTATIONS.md). This module imports no proof, so that a
mutant the proofs would also reject is still killed by its named test. -/

namespace VerifiedCC.VolFlipTests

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
      Typed.checkAt true p false true)

/-- Whether a slice refusal of a program has a message containing `m`. -/
def refusedWith (src m : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => (Slice.checkAt true p).toList.any (·.message.contains m)

/-- Every program is admitted: no slice or bounds refusal, and typed. -/
def admitted (srcs : List String) : Lean.Elab.Tactic.TacticM Unit :=
  for s in srcs do expectEq (s, verdict s) (s, ([], [], true))

/-- The admitted objects and accesses. -/
theorem vol_objects_admitted : True := by
  run_tac admitted [
    "volatile int x; int f(void) { x = 1; return x; }",
    "extern volatile int x; int f(void) { x = 0; return x; }",
    "volatile int a[2]; int f(int i) { a[i] = 3; return a[0] + *(a + 1); }",
    "volatile unsigned char m[2][3]; int f(void) { m[1][2] = 1; return m[0][1]; }",
    "volatile int a[2][2]; int f(void) { return *a[1]; }",
    "volatile _Bool b; int f(void) { b = 1; return b; }",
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

/-- The address of an object with a volatile part: refused by the slice
and by `Typed.node'`'s `addrOf`. -/
theorem vol_addr_refused : True := by
  run_tac do
    expectEq (verdict "volatile int x; void f(void) { (void)&x; }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int x; int *f(void) { return (int *)&x; }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; void f(void) { (void)&a[0]; }") (["slice.volatile"], [], false)
    -- Refused as the address of a volatile object, not only as its use (a
    -- parent refuses the pointer as its operand first; a statement's
    -- value has no parent).
    for s in ["volatile int x; void f(void) { &x; }", "volatile int a[2]; void f(void) { &a[0]; }"] do
      expectEq (s, refusedWith s "the address of an object with a volatile part") (s, true)
  trivial

/-- A volatile array's decay converted, to another pointer (cast or
implicit) or to an integer, wherever the value goes: refused by the
slice (`ExprNode.volForbidden?`, `checkMemcpyPtr`) and by `Typed.node'`'s
conversions. -/
theorem vol_decay_conv_refused : True := by
  run_tac do
    expectEq (verdict "volatile int a[2]; void g(int *); void f(void) { g((int *)a); }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; void g(void *); void f(void) { g((void *)a); }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; void *p; void f(void) { p = (void *)a; }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; int *f(void) { return (int *)a; }") (["slice.volatile"], [], false)
    -- An implicit, qualifier-preserving conversion (C17 6.3.2.3p2, 6.5.2.2p7).
    expectEq (verdict "void g(const volatile void *); volatile int a[2]; void f(void) { g(a); }").1.head?
      (some "slice.volatile")
    expectEq (verdict "volatile int a[2]; long f(void) { return (long)a; }") (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; int b[2]; void f(void) { __builtin_memcpy(b, (const void *)a, 4); }")
      (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2]; int b[2]; void f(void) { __builtin_memcpy((void *)a, b, 4); }")
      (["slice.volatile"], [], false)
    expectEq (verdict "volatile int a[2][2]; int (*f(void))[2] { return (int (*)[2])a; }") (["slice.volatile"], [], false)
  trivial

/-- A volatile array's decay used as an operand other than indexed (the
operand of `*` or the pointer operand of pointer arithmetic): refused by
the slice (`ExprNode.volForbidden?`). As a statement's controlling
expression it is admitted (`vol_objects_admitted`). -/
theorem vol_decay_uses_refused : True := by
  run_tac do
    for s in ["volatile int a[2]; int f(void) { return !a; }",
        "volatile int a[2]; int f(void) { return a && 1; }",
        "volatile int a[2]; int f(void) { return a ? 1 : 2; }",
        "volatile int a[2]; int f(void) { return 1 && a; }",
        "volatile int a[2]; int f(void) { return 0 || a; }",
        "volatile int a[2]; int c; void f(void) { c ? a : a; }",
        "volatile int a[2]; void f(void) { (void)a; }",
        "volatile int a[2]; int f(void) { return (a, 1); }",
        "volatile int a[2]; int f(void) { return a == a; }",
        "volatile int a[2]; long f(int i) { return a - (a + i); }",
        "volatile int a[2]; int f(void) { return a < a + 1; }"] do
      expectEq (s, (verdict s).1) (s, ["slice.volatile"])
  trivial

/-- A pointer to a volatile object kept as a value (a parameter's,
a result's type): refused by the
slice's types (`CType.slice?` admits no volatile pointee). -/
theorem vol_ptr_types_refused : True := by
  run_tac do
    expectEq (verdict "volatile int a[2]; void g(volatile int *); void f(void) { g(a); }").1
      ["slice.volatile"]
    expectEq (verdict "volatile int a[2]; volatile int *f(void) { return a; }").1 ["slice.type"]
    expectEq (verdict "volatile int *p; int f(void) { return *p; }").1 ["slice.type", "slice.volatile"]
    expectEq (verdict "volatile int *volatile q; int f(void) { return *q; }").1.head? (some "slice.volatile")
    expectEq (verdict "volatile int *volatile q; int f(void) { return 0; }").1 ["slice.volatile"]
  trivial

/-- A conversion to a pointer to a volatile object, of an ordinary
object's address: refused by the slice's types and by `Typed.node'`'s
`pointerToPointer` (its result's pointee). -/
theorem vol_to_volptr_refused : True := by
  run_tac do
    expectEq (verdict "int f(void) { int x = 1; return *(volatile int *)&x; }") (["slice.type"], [], false)
  trivial

/-- An automatic object or a parameter with a volatile part, and an
initialiser of one: refused by the slice (`checkLocal`, `compInitStep`). -/
theorem vol_locals_refused : True := by
  run_tac do
    expectEq (verdict "int f(void) { volatile int x; x = 1; return x; }").1 ["slice.volatile"]
    expectEq (verdict "int f(volatile int x) { return x; }").1 ["slice.volatile"]
    expectEq (verdict "int f(void) { volatile int x = 1; return x; }").1 ["slice.volatile", "slice.volatile"]
    expectEq (verdict "int f(void) { volatile char s[3] = \"ab\"; return s[0]; }").1
      ["slice.volatile", "slice.volatile"]
    expectEq (verdict "int f(volatile int v) { return v++; }").1 ["slice.volatile", "slice.volatile"]
  trivial

/-- Shapes outside the slice's volatile objects: `slice.volatile`, and
`bounds.volatile` for those the compiler does not lower. -/
theorem vol_shapes_refused : True := by
  run_tac do
    expectEq ((verdict "struct S { int a; }; volatile struct S s; int f(void) { return s.a; }").1.take 1) ["slice.volatile"]
    expectEq (verdict "struct S { int a; }; volatile struct S s; int f(void) { return s.a; }").2.1 ["bounds.volatile"]
    expectEq (verdict "void (*volatile fp)(void); void f(void) { fp = 0; }").1 ["slice.volatile", "slice.volatile"]
    expectEq (verdict "extern volatile int a[]; int f(void) { return a[0]; }").2.1 ["bounds.volatile"]
    expectEq ((verdict "extern volatile int a[]; int f(void) { return a[0]; }").1.contains "slice.volatile") true
    expectEq ((verdict "volatile double d; double f(void) { return d; }").1.take 1) ["slice.volatile"]
    expectEq (verdict "volatile double d; double f(void) { return d; }").2.1 ["bounds.volatile"]
  trivial

end VerifiedCC.VolFlipTests
