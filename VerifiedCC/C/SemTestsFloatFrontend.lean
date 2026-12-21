/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Mixed floating arithmetic at the frontend boundary

The usual arithmetic conversions of floating operands (C11 6.3.1.8) are
the frontend's: it wraps each converted operand in a `.usualArith`
conversion to the common type, and gives the operator the common kind.
The semantics converts by `Conv` (`intToFlt`, `fltToFlt`) and computes in
that kind (`Red.farith`, `Red.cmpFlt`). These tests run the pinned
frontend on

```c
float x = 16777216.0f;   /* 2^24 */
x + 1 == x               /* float: 2^24 + 1 rounds to 2^24, so 1 */
x + 1.0 != x             /* double: 2^24 + 1 is exact, so 1 */
```

and check the shape of the two expressions: `1` converted from `int` to
`float` and the `+` and `==` in `float`, and in the second, `x`
converted from `float` to `double` on both sides and the `+` and `!=` in
`double`. `SemTestsFloat` has the semantics' side of each step
(`mixed_float_conv`, `farith_float_steps`, `cmpFlt_float_eq`,
`mixed_double`). A `float` argument of a call without a prototype is
promoted to `double` by a `.defaultArgPromotion` conversion
(`frontend_promote_float`; `SemTestsFloat.promote_float` converts it).
The K&R definition `int g(x) float x; { return 0; }` is elaborated
with type `int ()` and a `float` parameter received as a `double`
(`frontend_knr_float_def`). With `int g(double);` visible, `g(1)`
converts its argument to `double` (`frontend_knr_float_proto`), and
`int g(float);` is rejected as incompatible
(`frontend_knr_float_proto_float`).
`f4607182418800017408` is `1.0`'s bit pattern. The
checks run in the interpreter when the file is elaborated (`run_tac`),
so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsFloatFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def tyName : CType → String
  | .float .float => "float"
  | .float .double => "double"
  | .int .int => "int"
  | .int .bool => "_Bool"
  | _ => "?"

/-- The last component of a qualified name. -/
def short (s : String) : String := (s.splitOn ".").getLast!

/-- The shape of an expression: its operators with their kinds, its
conversions with their result types, its constants, its calls' arguments,
and its variables' reads (`x`). -/
partial def shape (e : Ast.Expr) : String :=
  match e.node with
  | .var _ => "x"
  | .intConst v => s!"{v}"
  | .floatConst (.binary32 b) => s!"f{b.toNat}"
  | .floatConst (.binary64 b) => s!"f{b.toNat}"
  | .floatConst _ => "f?"
  | .conv .lvalue x _ _ _ => s!"lv({shape x})"
  | .conv .usualArith x _ _ _ => s!"ua({shape x}):{tyName e.ty.ty}"
  | .conv k x _ _ _ => s!"{short (reprStr k)}({shape x}):{tyName e.ty.ty}"
  | .call _ args _ _ => s!"call({", ".intercalate (args.toList.map shape)})"
  | .arith op k a b _ => s!"{short (reprStr op)}.{short (reprStr k)}({shape a}, {shape b})"
  | .cmp op k a b _ => s!"{short (reprStr op)}.{short (reprStr k)}({shape a}, {shape b})"
  | _ => "?"

/-- The shape of the expression `f` returns. -/
def retShape (src : String) : Except String String :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? fun | .ret (some e) => some e | _ => none with
      | some e => .ok (shape e)
      | none => .error "no return"
    | _ => .error "no function f with a block body"

def expectShape (src want : String) : TacticM Unit :=
  match retShape src with
  | .ok s => unless s == want do throwError m!"got {s}, want {want}"
  | .error e => throwError m!"{e}"

/-- `x + 1 == x` for a `float x`: `1` becomes a `float` and the sum and
comparison are in `float`. -/
theorem frontend_mixed_float : True := by
  run_tac do
    expectShape "int f(void) { float x = 16777216.0f; return x + 1 == x; }"
      "eq.float(add.float(lv(x), ua(1):float), lv(x))"
  trivial

/-- `x + 1.0 != x`: `x` becomes a `double` on both sides, and the sum and
comparison are in `double`. -/
theorem frontend_mixed_double : True := by
  run_tac do
    expectShape "int f(void) { float x = 16777216.0f; return x + 1.0 != x; }"
      "ne.double(add.double(ua(lv(x)):double, f4607182418800017408), ua(lv(x)):double)"
  trivial

/-- `g(x)` for a `float x` and `int g();` (no prototype): `x` becomes a
`double` by a `.defaultArgPromotion` conversion (C11 6.5.2.2p6), which
`SemTestsFloat.promote_float` converts exactly. -/
theorem frontend_promote_float : True := by
  run_tac do
    expectShape "int g(); int f(void) { float x = 16777216.0f; return g(x); }"
      "call(defaultArgPromotion(lv(x)):double)"
  trivial

/-- `(_Bool)x` for a `double x` is a `.toBool` conversion (C11 6.3.1.2),
(then converted to `int` for the `return`, as by assignment),
which `SemTestsFloat.conv_toBool_values` evaluates. -/
theorem frontend_toBool : True := by
  run_tac do
    expectShape "int f(void) { double x = 0.5; return (_Bool)x; }"
      "assign(toBool(lv(x)):_Bool):int"
  trivial

/-- The flat initialiser of the global `x`. -/
def flatOf (src : String) : Except String (List DataItem) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.globals.toList.find? (·.name == "x") with
    | some { init := some i, .. } => .ok i.flat.toList
    | _ => .error "no initialised x"

/-- **`static float x = -0.0f;` is one binary32 item, `0x80000000`**: four
bytes with the sign bit set, not a `double`'s eight or `+0.0f`
(`SemTestsFloat.init_float_negzero` has its startup bytes). -/
theorem frontend_static_negzero : True := by
  run_tac do
    match flatOf "static float x = -0.0f; int f(void) { return 0; }" with
    | .ok items => unless items == [.float32 0x80000000] do throwError m!"items {repr items}"
    | .error e => throwError m!"{e}"
  trivial

/-- `int g(x) float x; { return 0; }`, the K&R definition of
`SemTestsVolatile.knrDecl`: type `int ()` (no prototype, no parameter
types, C17 6.7.6.3p14), an old-style body (`knr`) whose one parameter
`x` is a `float` received as a `double` (6.9.1p10), aligned to 4, and the
body `{ return 0; }`. `SemTestsVolatile.knr_float_bind_linked` binds it. -/
theorem frontend_knr_float_def : True := by
  run_tac do
    match parse "int g(x) float x; { return 0; }" with
    | .error e => throwError m!"rejected: {e}"
    | .ok p =>
      let some d := p.functions.toList.find? (fun (d : Ast.FunctionDecl) => d.name == "g")
        | throwError "no g"
      let .mk r ps v pr := d.type
      unless r.ty == .int .int && ps.isEmpty && !v && !pr do throwError m!"type {repr d.type}"
      let some b := d.body | throwError "no body"
      unless b.knr && b.locals.isEmpty do throwError "not an old-style body"
      match b.params.toList with
      | [q] =>
        unless q.var.name == "x" && q.var.type.ty == .float .float && q.incoming.ty == .float .double &&
            q.var.align == 4 do throwError m!"param {repr q.var.type} {repr q.incoming}"
      | _ => throwError "not one parameter"
      match b.body with
      | .block #[] #[.ret (some (.mk (.intConst 0) _ _ _))] => pure ()
      | s => throwError m!"body {repr s}"
  trivial

/-- With the prototype `int g(double);` visible, `g(1)` converts `1` to
`double` as if by assignment (C17 6.5.2.2p7), and the K&R definition's
`x` stays a `float` received as a `double` (6.9.1p10), so
`SemTestsVolatile.knr_float_internal_linked`'s prototyped call is the
one the frontend gives. -/
theorem frontend_knr_float_proto : True := by
  run_tac do
    let src := "int g(double); int g(x) float x; { return 0; } int f(void) { return g(1); }"
    expectShape src "call(assign(1):double)"
    match parse src with
    | .error e => throwError m!"rejected: {e}"
    | .ok p =>
      let some d := p.functions.toList.find? (fun (d : Ast.FunctionDecl) => d.name == "g")
        | throwError "no g"
      let some b := d.body | throwError "no body"
      match b.params.toList with
      | [q] =>
        unless b.knr && q.var.type.ty == .float .float && q.incoming.ty == .float .double do
          throwError m!"param {repr q.var.type} {repr q.incoming}"
      | _ => throwError "not one parameter"
  trivial

/-- `int g(float);` is not compatible with the K&R definition
`int g(x) float x; ...`: the promoted parameter is a `double`
(6.7.6.3p15), so the frontend rejects the pair. -/
theorem frontend_knr_float_proto_float : True := by
  run_tac do
    match parse "int g(float); int g(x) float x; { return 0; }" with
    | .error ids => unless ids == ["decl.conflicting-types"] do throwError m!"got {ids}"
    | .ok _ => throwError "accepted"
  trivial

end VerifiedCC.C.SemTestsFloatFrontend
