/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Skeleton.Ast

/-!
# The two-translation-unit fixture, hand-built

These values are hand translations of `tests/fixtures/two-unit/a.c` and
`b.c`, used while the frontend cannot yet parse the fixture (PLAN.md,
milestone 1). Keep them in step with the C files.
-/

namespace VerifiedCC.Skeleton.Fixture

open Expr Stmt

private def c (n : Int) : Expr := .const (Int32.ofInt n)
private def bin (op : BinOp) (a b : Expr) : Expr := .binop op a b

/-- `tests/fixtures/two-unit/a.c`. -/
def unitA : TransUnit where
  name := "a.c"
  globals := [
    { name := "table", count := 4, init := [10, 20, 30, 40] },
    { name := "total" }
  ]
  funcs := [
    { name := "print_int", params := ["n"], isStatic := true, returnsVoid := true,
      body := [
        ite (bin .lt (var "n") (c 0))
          [ expr (call "putchar" [c 45]),
            assignVar "n" (bin .sub (c 0) (var "n")) ] [],
        ite (bin .ge (var "n") (c 10))
          [ expr (call "print_int" [bin .div (var "n") (c 10)]) ] [],
        expr (call "putchar" [bin .add (c 48) (bin .mod (var "n") (c 10))])
      ] },
    { name := "main", params := [],
      body := [
        decl "i" (c 0),
        .while (bin .lt (var "i") (c 4))
          [ assignGlobal "total"
              (bin .add (global "total") (call "bump" [index "table" (var "i")])),
            assignVar "i" (bin .add (var "i") (c 1)) ],
        expr (call "print_int" [global "total"]),
        expr (call "putchar" [c 10]),
        expr (call "print_int" [global "counter"]),
        expr (call "putchar" [c 10]),
        expr (call "print_int" [bin .div (c (-7)) (c 2)]),
        expr (call "putchar" [c 10]),
        ret (some (bin .mod (global "counter") (c 256)))
      ] }
  ]

/-- `tests/fixtures/two-unit/b.c`. -/
def unitB : TransUnit where
  name := "b.c"
  globals := [
    { name := "counter", init := [5] },
    { name := "scale", init := [3], isStatic := true }
  ]
  funcs := [
    { name := "bump", params := ["x"],
      body := [
        assignGlobal "counter"
          (bin .add (global "counter") (bin .mul (var "x") (global "scale"))),
        ret (some (global "counter"))
      ] }
  ]

/-- `tests/fixtures/frontend-gate/a.c` (the fixture in `lean-c-frontend`'s
`docs/INTERFACE.md`). The conditional expression becomes an `if`. -/
def frontendGateA : TransUnit where
  name := "a.c"
  globals := []
  funcs := [
    { name := "main", params := [],
      body := [
        ite (bin .eq (call "add" [global "counter", c 2]) (c 42))
          [ret (some (c 0))] [ret (some (c 1))]
      ] }
  ]

/-- `tests/fixtures/frontend-gate/b.c`. -/
def frontendGateB : TransUnit where
  name := "b.c"
  globals := [{ name := "counter", init := [40] }]
  funcs := [
    { name := "add", params := ["a", "b"], body := [ret (some (bin .add (var "a") (var "b")))] }
  ]

/-- `tests/fixtures/asm-gate/a.c` (the program proposed in
`lean-x86-64-asm`'s request, issue #2). -/
def asmGateA : TransUnit where
  name := "a.c"
  globals := [{ name := "g", init := [42] }]
  funcs := [
    { name := "main", params := [],
      body := [ret (some (bin .sub (call "f" [global "g"]) (c 43)))] }
  ]

/-- `tests/fixtures/asm-gate/b.c`. -/
def asmGateB : TransUnit where
  name := "b.c"
  globals := []
  funcs := [
    { name := "f", params := ["x"], body := [ret (some (bin .add (var "x") (c 1)))] }
  ]

/-- The registry of hand-built units, selected with `lean-cc --fixture=NAME`.
Each name is `<directory under tests/fixtures>/<unit>`. -/
def registry : List (String × TransUnit) :=
  [("two-unit/a", unitA), ("two-unit/b", unitB),
   ("frontend-gate/a", frontendGateA), ("frontend-gate/b", frontendGateB),
   ("asm-gate/a", asmGateA), ("asm-gate/b", asmGateB)]

end VerifiedCC.Skeleton.Fixture
