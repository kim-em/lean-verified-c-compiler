/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Variadic functions at the frontend boundary

The semantics of variadic functions (docs/C-SEMANTICS.md, *Variadic
functions*) rests on the frontend for four things, which these tests
check on C source run through the pinned frontend:

* `__builtin_va_list` is `struct __va_list_tag [1]`, entry 0 of the
  composite table, with the psABI's layout (`vaListSize`, the members'
  offsets `VaListGet` and `vaListBytes` use);
* `va_start(ap, n)` is the builtin `vaStart` with the one operand `ap`
  (decayed to a pointer to the structure; `parmN` is dropped), `va_arg`
  the node `vaArg ap` of the type read, `va_end` and `va_copy` builtins
  of one and two operands, all evaluated as `kidsOf` says;
* a call's variadic arguments have the default argument promotions
  applied (6.5.2.2p7), `ConvKind.defaultArgPromotion`, so the semantics
  takes their types as the promoted ones (`vaArgsOf`);
* `va_start` outside a variadic function is rejected (diagnostic
  `expr.va-start`: the frontend's choice, as it is undefined, 7.16.1.4p4,
  not a constraint violation), which is why `Red.vaStart` asks a frame.

And the compiler's intake admits variadic definitions (varargs-defs PR
1a), but not one without a prototype (`slice.function`, and
`Typed.func`).

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsVarargsFrontend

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

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

def src : String :=
  "int f(int n, ...) { __builtin_va_list ap, aq; __builtin_va_start(ap, n); __builtin_va_copy(aq, ap); " ++
  "int x = __builtin_va_arg(ap, int); __builtin_va_end(aq); __builtin_va_end(ap); return x; } " ++
  "int g(void) { char c = 1; float y = 2; return f(1, c, 2L, (void *)0, y); }"

def withProgram {α : Type} (k : Ast.Program → Except String α) : Except String α :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => k p

/-- The statements of the block body of function `name`. -/
def stmtsOf (p : Ast.Program) (name : String) : Except String (List Stmt) :=
  match p.functions.toList.find? (fun (f : FunctionDecl) => f.name == name) with
  | some { body := some { body := .block _ ss, .. }, .. } => .ok ss.toList
  | _ => .error s!"no function {name} with a block body"

/-- The structure `__builtin_va_list` names: its size, alignment, and its
members' offsets and types. -/
def vaListShape (p : Ast.Program) : Except String (Nat × Nat × List (Nat × CType)) :=
  match p.composites[0]? with
  | some c => .ok (c.size, c.align, c.members.toList.map fun m => (m.offset, m.type.ty))
  | none => .error "no composite 0"

/-- **The `va_list` structure is the psABI's** (Figure 3.34): 24 bytes
(`vaListSize`), aligned to 8, `gp_offset` and `fp_offset` (`unsigned
int`) at 0 and 4, `overflow_arg_area` and `reg_save_area` (`void *`) at 8
and 16. -/
theorem frontend_va_list_layout : True := by
  run_tac do
    let vp : CType := .pointer (.mk .void {} none)
    expectOk (withProgram vaListShape)
      (vaListSize, 8, [(0, .int .uint), (4, .int .uint), (8, vp), (16, vp)])
  trivial

/-- A summary of the node of an expression statement or initialiser:
the builtin or `va_arg`, the number of operands `kidsOf` evaluates, and
whether each is `ap` (or `aq`) decayed to a pointer to the structure. -/
def nodeShape (e : Ast.Expr) : Option (String × Nat × Bool) :=
  let decayed (a : Ast.Expr) : Bool :=
    match a.node, a.ty.ty with
    | .conv .arrayDecay _ _ _ _, .pointer (.mk (.composite 0) _ _) => true
    | _, _ => false
  match e.node, kidsOf e.node with
  | .builtin .vaStart _ _ _, some ks => some ("vaStart", ks.length, ks.all decayed)
  | .builtin .vaCopy _ _ _, some ks => some ("vaCopy", ks.length, ks.all decayed)
  | .builtin .vaEnd _ _ _, some ks => some ("vaEnd", ks.length, ks.all decayed)
  | .vaArg _, some ks => some (s!"vaArg {repr e.ty.ty}", ks.length, ks.all decayed)
  | _, _ => none

def shapesOf (ss : List Stmt) : List (String × Nat × Bool) :=
  ss.filterMap fun
    | .expr e => nodeShape e
    | .init _ steps => match steps.toList with
      | [.store _ e] => nodeShape e
      | _ => none
    | _ => none

/-- **The macros' nodes:** `va_start` has the one operand `ap` (no
`parmN`), `va_copy` two, `va_end` one, `va_arg` one, of the type read;
each operand is the `va_list` decayed to a pointer to the structure, as
`Red.vaStart` ... `Red.vaArgSseOvf` take it. -/
theorem frontend_va_nodes : True := by
  run_tac do
    expectOk (withProgram fun p => (stmtsOf p "f").map shapesOf)
      [("vaStart", 1, true), ("vaCopy", 2, true), ("vaArg LeanCFrontend.Ast.CType.int (LeanCFrontend.IntKind.int)", 1, true),
        ("vaEnd", 1, true), ("vaEnd", 1, true)]
  trivial

/-- The call's function type (its number of parameters, variadic), and
its arguments' types and whether each is a default argument promotion. -/
def callShape (p : Ast.Program) : Except String (Nat × Bool × List (CType × Bool)) := do
  let ss ← stmtsOf p "g"
  let call? : Stmt → Option (Nat × Bool × List (CType × Bool)) := fun
    | .ret (some (.mk (.call _ args fty _) _ _ _)) =>
      some (fty.params.length, fty.variadic, args.toList.map fun a =>
        (a.ty.ty, match a.node with | .conv .defaultArgPromotion _ _ _ _ => true | _ => false))
    | _ => none
  match ss.findSome? call? with
  | some r => .ok r
  | none => .error "no call"

/-- **Variadic arguments are promoted** (6.5.2.2p7): the call's type has
the one parameter and is variadic; the `char` becomes `int` and the
`float` `double` by `defaultArgPromotion`; `long` and `void *` are
unchanged. The semantics takes the arguments past the parameters, with
these types, as the variadic ones (`CallStep.internalVa`, `vaArgsOf`). -/
theorem frontend_va_promotions : True := by
  run_tac do
    expectOk (withProgram callShape)
      (1, true, [(.int .int, false), (.int .int, true), (.int .long, false), (.pointer (.mk .void {} none), false),
        (.float .double, true)])
  trivial

/-- **A call of a variadic function is in the slice, typed at its call
type** (issue #687): for `int v(short, ...)` called with an `int` named argument and trailing `short`, `char` and `_Bool` ones
(`v(n, s, c, b)`), the frontend converts the named argument to `short`
(6.5.2.2p7, as if by assignment) and promotes the trailing ones to
`int` (each argument's own type checked); `Slice.callType` is then
`short, int, int, int`, not variadic, and the intake accepts the unit. -/
theorem frontend_va_call_type : True := by
  run_tac do
    let src := "int v(short, ...); int g(void) { int n = 1; short s = 1; char c = 2; _Bool b = 1; return v(n, s, c, b); }"
    match parse src with
    | .error ids => throwError m!"rejected by the frontend: {ids}"
    | .ok p =>
      let ss ← match stmtsOf p "g" with | .ok ss => pure ss | .error e => throwError e
      let call? : Stmt → Option (List CType × Bool × List (CType × Bool)) := fun
        | .ret (some (.mk (.call _ args fty _) _ _ _)) =>
          let ct := VerifiedCC.Frontend.Slice.callType fty args
          some (ct.params.map (·.ty), ct.variadic, args.toList.map fun a =>
            (a.ty.ty, match a.node with | .conv .defaultArgPromotion _ _ _ _ => true | _ => false))
        | _ => none
      match ss.findSome? call? with
      | none => throwError "no call"
      | some r =>
        unless r == ([.int .short, .int .int, .int .int, .int .int], false,
            [(.int .short, false), (.int .int, true), (.int .int, true), (.int .int, true)]) do
          throwError m!"got {repr r}"
      let ids := (VerifiedCC.Frontend.Slice.check p).toList.map (·.id)
      unless ids.isEmpty do throwError m!"intake ids {ids}"
  trivial

/-- **`va_start` outside a variadic function is rejected**: the
frontend's choice, since C11 makes it undefined (7.16.1.4p4: no
rightmost parameter before a `, ...`), not a constraint violation. -/
theorem frontend_va_start_nonvariadic : True := by
  run_tac do
    match parse "int f(int n) { __builtin_va_list ap; __builtin_va_start(ap, n); return 0; }" with
    | .error ids => unless ids.contains "expr.va-start" do throwError m!"rejected with {ids}"
    | .ok _ => throwError "accepted"
  trivial

/-- **The compiler's intake admits variadic definitions** (varargs-defs
PR 1a; `Slice.checkFunction`), and `Typed.func` types it, in each of
its arms (the floating and variable-length ones too): a definition with
no call, so that the verdict is the definition's. -/
theorem intake_admits_variadic : True := by
  run_tac do
    match parse "int f(int n, ...) { return n; }" with
    | .error ids => throwError m!"rejected by the frontend: {ids}"
    | .ok p =>
      let ids := (VerifiedCC.Frontend.Slice.check p).toList.map (·.id)
      unless ids.isEmpty do throwError m!"intake ids {ids}"
      let some f := p.functions.toList.find? (·.name == "f") | throwError "no f"
      let some b := f.body | throwError "f has no body"
      unless f.type.variadic && f.type.prototyped do throwError "not a variadic prototyped definition"
      for (fl, vla) in [(false, false), (true, false), (false, true), (true, true)] do
        unless VerifiedCC.Frontend.Typed.func Target.x86_64_linux p f b fl vla do
          throwError m!"Typed.func refuses at floats {fl}, vla {vla}"
  trivial

/-- **A variadic definition without a prototype is refused**, by the
intake (`Slice.checkFunction`, `slice.function`) and by each arm of
`Typed.func` (C17 6.7.6p1: a function declarator with an identifier
list has no ellipsis). No C source has one, so the declaration is
built: the K&R definition `int f(n) int n;`, accepted by both as it is
(the control), marked variadic. -/
theorem intake_refuses_variadic_unproto : True := by
  run_tac do
    match parse "int f(n) int n; { return n; } int g(void) { return f(1); }" with
    | .error ids => throwError m!"rejected by the frontend: {ids}"
    | .ok p =>
      let some i := p.functions.toList.findIdx? (·.name == "f") | throwError "no f"
      let f := p.functions[i]!
      let some b := f.body | throwError "f has no body"
      let mark : FunctionDecl → FunctionDecl := fun f =>
        { f with type := match f.type with | .mk r ps _ pr => .mk r ps true pr }
      let p' := { p with functions := p.functions.set! i (mark f) }
      let f' := p'.functions[i]!
      let typed := fun (q : Ast.Program) (d : FunctionDecl) (fl vla : Bool) =>
        VerifiedCC.Frontend.Typed.func Target.x86_64_linux q d b fl vla
      unless f.type.prototyped = false ∧ f'.type.variadic = true do throwError "not a K&R definition"
      let ids := (VerifiedCC.Frontend.Slice.check p).toList.map (·.id)
      unless ids.isEmpty do throwError m!"control: intake ids {ids}"
      unless typed p f false false && typed p f true false && typed p f false true && typed p f true true do
        throwError "control: Typed.func refuses"
      let msgs := (VerifiedCC.Frontend.Slice.check p').toList
      unless msgs.any (fun r => r.id == "slice.function" &&
          (r.message.splitOn "is a variadic definition without a prototype").length > 1) do
        throwError m!"marked: intake ids {msgs.map (·.id)}"
      if typed p' f' false false || typed p' f' true false || typed p' f' false true || typed p' f' true true then
        throwError "marked: Typed.func accepts"
  trivial

/-- **A variadic definition named `main` is refused**
(`Slice.checkFunction`, `slice.function`): C17 5.1.2.2.1p1 leaves the
form to the implementation, and closing does not boot it
(`SemTestsR3.va_main_not_booted`). Refused by C name, an external or a
static definition, and by assembler symbol (`entry` labelled `main`);
not a declaration without a body. The control, the same definition
under another name, is admitted. -/
theorem intake_refuses_variadic_main : True := by
  run_tac do
    let ids := fun (src : String) => do
      match parse src with
      | .error ids => throwError m!"rejected by the frontend: {ids}"
      | .ok p => pure ((VerifiedCC.Frontend.Slice.check p).toList.map fun r => (r.id, r.message))
    let refused := fun (r : List (String × String)) => r.any (fun (i, msg) => i == "slice.function" &&
        (msg.splitOn "is a variadic definition with the C name or symbol 'main', which the slice refuses for any variadic definition").length > 1)
    let c ← ids "int mainx(int argc, ...) { return argc - 1; }"
    unless c.isEmpty do throwError m!"control: intake {c}"
    -- The C name: an external definition, and a static one (no hosted
    -- entry, refused all the same).
    let r ← ids "int main(int argc, ...) { return argc - 1; }"
    unless refused r do throwError m!"main: intake {r}"
    let r ← ids "static int main(int argc, ...) { return argc - 1; } int g(void) { return main(1); }"
    unless refused r do throwError m!"static main: intake {r}"
    -- The assembler symbol: another C name whose symbol is `main`.
    let r ← ids "int entry(int argc, ...) __asm__(\"main\"); int entry(int argc, ...) { return argc - 1; }"
    unless refused r do throwError m!"entry __asm__(main): intake {r}"
    -- A declaration without a body is not refused by this check.
    let r ← ids "int main(int, ...); int g(void) { return main(1, 2); }"
    if refused r then throwError m!"declaration: intake {r}"
  trivial

/-- Seven named `long`s, then the variadic `long`s 8 and 9, using only
what `<stdarg.h>` expands to (`__builtin_va_*`): the last named one is
on the stack, and `aq`, a copy, is advanced before `ap`. -/
def src7 : String :=
  "int h(long a, long b, long c, long d, long e, long f, long g, ...) { __builtin_va_list ap, aq; " ++
  "__builtin_va_start(ap, g); __builtin_va_copy(aq, ap); long x = __builtin_va_arg(aq, long); " ++
  "long y = __builtin_va_arg(ap, long); __builtin_va_end(aq); __builtin_va_end(ap); return x == y; } " ++
  "int k(void) { return h(1, 2, 3, 4, 5, 6, 7, 8L, 9L); }"

/-- The named parameters' register and stack bytes (`vaFixed`), as
`CallStep.internalVa` computes them from the definition, and how many
arguments past the parameters the call passes. -/
def fixedOf (p : Ast.Program) : Except String (Option (Nat × Nat × Nat) × Nat) := do
  let some f := p.functions.toList.find? (fun (f : FunctionDecl) => f.name == "h") | .error "no h"
  let some body := f.body | .error "h has no body"
  let ss ← stmtsOf p "k"
  let n? : Stmt → Option Nat := fun
    | .ret (some (.mk (.call _ args fty _) _ _ _)) => some (args.size - fty.params.length)
    | _ => none
  let some n := ss.findSome? n? | .error "no call"
  .ok (vaFixed Target.x86_64_linux 0 48 0 (body.params.toList.map (·.incoming.ty.nonAtomic)), n)

/-- **Seven named integer parameters take the six registers and 8 bytes
of the stack** (`vaFixed` gives `gp_offset` 48 and the overflow cursor at
8, past the stack's `g`), as the parsed definition receives them, and
the call passes two variadic arguments; their placement there, and
`va_start`'s `overflow_arg_area` past `g`, are `fixed_gp`,
`vaListBytes_frame` and `layout_*` (`SemTestsVarargs`). -/
theorem frontend_va_seven_named : True := by
  run_tac do
    expectOk ((match parse src7 with
      | .error ids => .error s!"rejected: {ids}"
      | .ok p => .ok p) >>= fixedOf) (some (48, 48, 8), 2)
  trivial

end VerifiedCC.C.SemTestsVarargsFrontend
