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
  and pointer arithmetic on it (`Slice.volDecay`), in one and two
  dimensions; a volatile read as a right operand or as the index of the
  designator of an ordinary read-modify-write (`a[v]++`, where `a[v]` is
  ordinary); a read-modify-write that `sizeof` does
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

Most theorems are the named tests of mutations of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md); `vol_ptr_types_refused`,
`vol_shapes_refused` and `vol_public_typed` are regressions with no
mutation row. This module imports no proof, so that a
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
`long double`, a complex, enumerated or atomic type, a GNU alignment)
has its own diagnostic, which the tracker
credits. A type the slice admits without them adds none. -/
theorem vol_rest_reported : True := by
  run_tac do
    for (s, m) in [("volatile __int128 v;", "has type '__int128', outside the slice"),
        ("volatile long double v;", "has type 'long double', outside the slice"),
        ("volatile _Complex double v;", "has type 'double _Complex', outside the slice"),
        ("enum E { A }; volatile enum E v;", "has type 'an enumerated type', outside the slice"),
        ("volatile _Atomic int v;", "has type '_Atomic int', outside the slice"),
        ("typedef int I __attribute__((aligned(8))); volatile I v;", "has type 'aligned(8) int', outside the slice"),
        ("void f(void) { volatile long double v; }", "'v' in 'f' has type 'long double', outside the slice")] do
      expectEq (s, (verdict s).1) (s, ["slice.volatile", "slice.type"])
      expectEq (s, refusedWith s m) (s, true)
    -- The initialiser of an automatic one: its step's diagnostics too.
    expectEq (verdict "void f(void) { volatile long double v[1] = {}; }").1
      ["slice.volatile", "slice.type", "slice.volatile", "slice.init"]
    -- An array of arrays' initialiser steps (a `.store` and a `.string`),
    -- refused as an ordinary one's too.
    expectEq (verdict "void f(void) { volatile int a[2][2] = {{1}}; }").1
      ["slice.volatile", "slice.volatile", "slice.init", "slice.volatile", "slice.init", "slice.volatile", "slice.init"]
    expectEq (refusedWith "void f(void) { volatile int a[2][2] = {{1}}; }" "an initialiser of an array of arrays is outside the slice") true
    expectEq (verdict "void f(void) { volatile char a[2][4] = {\"ab\", \"cd\"}; }").1
      ["slice.volatile", "slice.volatile", "slice.init", "slice.volatile", "slice.init"]
    expectEq (refusedWith "void f(void) { volatile char a[2][4] = {\"ab\", \"cd\"}; }" "a string initialiser into or through an array of arrays is outside the slice") true
    -- Controls: the type without its qualifiers is the slice's, so the
    -- volatile refusals are the only ones.
    -- A pointer to a variadic function is the slice's since fn-ptr F3d.
    for (s, ids) in [("void (*volatile p)(void);", ["slice.volatile"]), ("void (*volatile p)(int, ...);", ["slice.volatile"]), ("volatile _Bool m[2][3];", ["slice.volatile"]),
        ("int x; int *volatile p = &x;", ["slice.volatile"]), ("void f(void) { volatile int x; }", ["slice.volatile"]),
        ("void f(void) { volatile int x = 1; }", ["slice.volatile", "slice.volatile"])] do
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
    -- The pointer type itself, its volatile qualifier removed, is
    -- refused too (`Slice.volRestTy`).
    expectEq (verdict "volatile int *volatile q; int f(void) { return 0; }").1 ["slice.volatile", "slice.type"]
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
