/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import LeanCFrontend.Frontend
import VerifiedCC.Compile.Lower
import Lean.Elab.Tactic
import VerifiedCC.C.VolChecks

/-!
# Volatile accesses at the frontend boundary

The semantics makes one volatile read per lvalue conversion of a
volatile lvalue (`VolStep.load`; docs/PROFILE.md, *Volatile*). That a
discarded volatile lvalue is read (`v;`, as GCC reads it) therefore
rests on the frontend: it must give the expression statement `v;` an
lvalue conversion, not the bare lvalue, which `Step.discardL` would
discard without an access. These tests run the pinned frontend on C
source and count the lvalue conversions of volatile lvalues in the
statements of `f`:

* `v;`, `(void)v;` and `*p;` for `volatile int *p` each read once;
* `v, v;` reads twice (the comma's first operand is a void expression,
  6.5.17p2, and still an lvalue conversion);
* `v = 1;` reads nothing (the left operand of an assignment is not
  converted, 6.3.2.1p2), and `v = v;` reads once;
* a non-volatile `x;` has its conversion too, but it is not volatile.

They also check the initialisation steps the frontend emits for volatile
arrays: one zero step for `= {}`, the stores in list order for `{1, 2}`,
a store and a zero step for `{1}` in strict C17 (which rejects `= {}`, a
GNU extension in C17), and list order for designators
(`frontend_designators_list_order`; lean-c-frontend#166), which the
driver still refuses there (`Driver.VolInit`; issue #79), as it did while
the frontend gave layout order.

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsVolatileFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) (dialect : Dialect := Dialect.default) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := { dialect }
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The operands of a node, as the semantics evaluates them (`kidsOf`),
and the remaining operands of the sequenced operators. -/
def operands : ExprNode → List Ast.Expr
  | .logAnd a b | .logOr a b | .comma a b => [a, b]
  | .cond c t e => [c, t, e]
  | n => (kidsOf n).getD []

/-- The number of lvalue conversions of volatile lvalues in `e`. -/
partial def volReads (e : Ast.Expr) : Nat :=
  let here := match e.node with
    | .conv .lvalue x false false _ => if x.ty.quals.volatile then 1 else 0
    | _ => 0
  here + ((operands e.node).map volReads).sum

/-- The number of volatile reads of each expression statement of `f`. -/
def readsOf (src : String) : Except String (List Nat) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      .ok (ss.toList.filterMap fun | .expr e => some (volReads e) | _ => none)
    | _ => .error "no function f with a block body"

def expectOk {α : Type} [BEq α] [Repr α] (r : Except String α) (want : α) : TacticM Unit :=
  match r with
  | .ok a => unless a == want do throwError m!"got {repr a}, want {repr want}"
  | .error e => throwError m!"{e}"

/-- A discarded volatile lvalue is read: the frontend gives `v;`,
`(void)v;` and `*p;` an lvalue conversion each, and `v, v;` two. -/
theorem frontend_discarded_volatile_read : True := by
  run_tac do
    expectOk (readsOf "volatile int v; volatile int *p; void f(void) { v; (void)v; *p; v, v; }") [1, 1, 1, 2]
  trivial

/-- An assignment's left operand is not read; its right operand is. A
non-volatile object's conversion is not a volatile read. -/
theorem frontend_assign_reads : True := by
  run_tac do
    expectOk (readsOf "volatile int v; int x; void f(void) { v = 1; v = v; x; x = v; }") [0, 1, 0, 1]
  trivial

/-- The type and the initialisation steps of the first initialised
object of `f`. -/
def initOf (src : String) (dialect : Dialect := Dialect.default) : Except String (QualType × Array InitStep) :=
  match parse src dialect with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, locals, .. }, .. } =>
      match ss.toList.findSome? fun | .init x steps => some (x, steps) | _ => none with
      | some (x, steps) => match locals.toList.find? (·.name == x) with
        | some lv => .ok (lv.type, steps)
        | none => .error s!"no local {x}"
      | none => .error "no initialisation"
    | _ => .error "no function f with a block body"

/-- The subobject paths of initialisation steps, with their kinds. -/
def stepPaths (steps : Array InitStep) : List (Bool × List SubobjectStep) :=
  steps.toList.map fun
    | .store path _ => (true, path.toList)
    | .zero path => (false, path.toList)
    | .string path _ _ => (false, path.toList)

/-- The checks on the semantics' side of `volatile int a[2] = ...`: the
object is an array of two volatile `int` (`C.hasVolatile`), and
`C.Step.initZeroSplit` splits a zero step over it into its elements', of
volatile `int` (`C.subobject`). -/
def volArrOk (ty : QualType) : Bool :=
  C.hasVolatile ty && !ty.quals.volatile &&
  (match ty.ty with | .array q (.fixed 2) => q.quals.volatile && q.ty == .int .int | _ => false) &&
  (match C.subobject Target.x86_64_linux #[] #[] ty [.element 1] with
    | some (4, sty) => sty.quals.volatile && sty.ty == .int .int
    | _ => false)

/-- **`volatile int a[2] = {};` is one zero step over the whole array**
(`.zero #[]`), which `C.Step.initZeroSplit` splits into a volatile write
per element (`SemTestsVolatile.vol_zero_all_split`, `vol_zero_all_events`,
`vol_zero_all_in_order`, on these steps and this type). -/
theorem frontend_zero_all : True := by
  run_tac do
    match initOf "void f(void) { volatile int a[2] = {}; }" with
    | .error e => throwError m!"{e}"
    | .ok (ty, steps) =>
      unless volArrOk ty do throwError m!"type {repr ty}"
      unless stepPaths steps == [(false, [])] do throwError m!"steps {repr steps}"
  trivial

/-- **`volatile int a[2] = {1, 2};` stores `a[0]`, then `a[1]`**, the order
in which the semantics writes them (C11 6.7.9p19;
`SemTestsVolatile.vol_init_list_order`). -/
theorem frontend_init_list : True := by
  run_tac do
    match initOf "void f(void) { volatile int a[2] = {1, 2}; }" with
    | .error e => throwError m!"{e}"
    | .ok (ty, steps) =>
      unless volArrOk ty do throwError m!"type {repr ty}"
      unless stepPaths steps == [(true, [.element 0]), (true, [.element 1])] do
        throwError m!"steps {repr steps}"
  trivial

/-- Strict C17 (`-std=c17`, no GNU extensions; issue #79): `volatile int
a[2] = {1};` stores `a[0]`, then zeroes `a[1]` (6.7.9p21: a volatile
write of zero, `C.Step.initZeroVol`), and `= {}`, a GNU extension in C17
(an empty initialiser list is C23's, 6.7.10), is rejected by the
frontend itself (`parse`), and accepted in the default dialect. -/
theorem frontend_strict_partial : True := by
  run_tac do
    match initOf "void f(void) { volatile int a[2] = {1}; }" ⟨.c17, false⟩ with
    | .error e => throwError m!"{e}"
    | .ok (ty, steps) =>
      unless volArrOk ty do throwError m!"type {repr ty}"
      unless stepPaths steps == [(true, [.element 0]), (false, [.element 1])] do
        throwError m!"steps {repr steps}"
    match parse "void f(void) { volatile int a[2] = {}; }" ⟨.c17, false⟩ with
    | .error ids =>
      unless ids.contains "parse.empty-initializer" do
        throwError m!"strict C17 rejected an empty list without parse.empty-initializer: {ids}"
    | .ok _ => throwError m!"strict C17 accepted an empty list"
    match parse "void f(void) { volatile int a[2] = {}; }" with
    | .ok _ => pure ()
    | .error ids => throwError m!"the default dialect rejected an empty list: {ids}"
  trivial

/-- **The frontend orders designated initialisers by the list**
(issue #79; lean-c-frontend 63fa194, #166): `volatile int a[2] = { [1] =
2, [0] = 1 };` has its steps for `a[1]` first, in the list's order, in
which C17 6.7.9p19 orders the explicit initialisations (the evaluations
of the values are indeterminately sequenced, 6.7.9p23: in an unspecified
order, not interleaved). The driver still refuses
a designator in the initialiser of an automatic object whose type is
volatile-qualified or an array of such (`Driver.VolInit`,
`volatileHeld`; only in `Program.functions`): the pinned GCC can change
the order, width and number of the writes (for this `int` array, one
8-byte store; for `volatile long a[2]`, two stores), so its volatile
accesses differ from these writes, and the refusal keeps the compiler in
agreement with GCC (decision 43). -/
theorem frontend_designators_list_order : True := by
  run_tac do
    match initOf "void f(void) { volatile int a[2] = { [1] = 2, [0] = 1 }; }" with
    | .error e => throwError m!"{e}"
    | .ok (ty, steps) =>
      unless volArrOk ty do throwError m!"type {repr ty}"
      unless stepPaths steps == [(true, [.element 1]), (true, [.element 0])] do
        throwError m!"steps {repr steps}"
  trivial

/-- **Explicit and implicit volatile writes mixed** (issue #123):
`volatile int a[3] = { [0] = 1, [2] = 2 };` stores `a[0]`, zeroes `a[1]`
and stores `a[2]` (`SemTestsVolatile.vol_mixed_first`,
`vol_mixed_zero_first`), and `{ [2] = 3, [0] = 1 }` has them in the
list's order: `a[2]`, then `a[0]`, then the zero step of `a[1]`, which
comes right after the explicit step before it in layout (lean-c-frontend
63fa194, #166). -/
theorem frontend_mixed_designators : True := by
  run_tac do
    for (src, want) in [("void f(void) { volatile int a[3] = { [0] = 1, [2] = 2 }; }",
          [(true, [SubobjectStep.element 0]), (false, [.element 1]), (true, [.element 2])]),
        ("void f(void) { volatile int a[3] = { [2] = 3, [0] = 1 }; }",
          [(true, [.element 2]), (true, [.element 0]), (false, [.element 1])])] do
      match initOf src with
      | .error e => throwError m!"{e}"
      | .ok (ty, steps) =>
        unless C.hasVolatile ty && (match ty.ty with | .array q (.fixed 3) => q.quals.volatile | _ => false) do
          throwError m!"type {repr ty}"
        unless stepPaths steps == want do
          throwError m!"steps {repr steps}"
  trivial

/-! ### A cyclic table reaches no slot as volatile

No C program has a structure that contains itself (C17 6.7.2.1p3), but
the intake judges the frontend's table, and `Slice.checkComps` accepts
one whose member was made a by-value copy of its own structure. Its
local's slot must still have no volatile byte: an ordinary `v.x = 1` is
an access the C semantics defines (6.5.2.3p3: the member's own type), so
an all-bytes mask (`volTable`'s old fuel-out base) would make the
lowered `Lc` program's ordinary store (`IR.NoVolHit`) go wrong where the source does
not (#962). -/

/-- Make member 1 of composite 1 (`struct S`) a `struct S` at offset 0. -/
def cyc (p : Ast.Program) : Ast.Program :=
  { p with composites := p.composites.modify 1 fun d => { d with members := d.members.modify 1 fun m => { m with type := .mk (.composite 1) {} none, offset := 0 } } }

/-- The tag of composite 1, whether its member 1 is now a `struct S` at
offset 0 (the cycle was made), the intake's verdict, the lowered
slots' declared types' top-level volatile qualifiers, and whether every
bit of each slot's first 4 bytes (`x`'s) is checked not volatile in a
block of the slot's declared type (`Block.noVolAtB`, as `AllocSlots`
gives it), for `cyc` of the program. -/
def cycSlots (src : String) :
    Except String (Option (Option String) × Bool × Bool × List (List Bool) × List (List Bool)) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p =>
    let q := cyc p
    let cyclic := match q.composites[1]?.bind (·.members[1]?) with
      | some m => (match m.type.ty with | .composite 1 => true | _ => false) && m.offset == 0
      | none => false
    let ok := match VerifiedCC.Compile.sourceCheck q with | .ok _ => true | .error _ => false
    match VerifiedCC.Compile.lower q with
    | .ok u =>
      let noVol (f : VerifiedCC.IR.Lc.Func) (sl : VerifiedCC.IR.SlotDecl) : Bool :=
        let blk : VerifiedCC.C.Block :=
          { size := sl.size
            align := sl.align
            contents := fun _ => .undef
            alive := true
            addr := none
            exposed := false
            born := 0
            died := none
            kind := .object true
            owner := .unit
            ty := f.tables.declTy 0 sl.type }
        (List.range 4).all fun j => (List.range 8).all fun k => blk.noVolAtB j k
      .ok (q.composites[1]?.map (·.tag), cyclic, ok, u.funcs.map (fun f => f.slots.map (·.type.quals.volatile)),
        u.funcs.map fun f => f.slots.map (noVol f))
    | .error _ => .error "the lowering refused it"

/-- The table is cyclic, the intake accepts it, and the local `v` lowers
to a slot whose declared type is not volatile-qualified, none of the
bits of whose `x` is volatile, so `v.x = 1` is no volatile access. -/
theorem cyclic_table_slot_not_volatile : True := by
  run_tac do
    expectOk (cycSlots "struct S { unsigned x; unsigned y; }; void f(void) { struct S v; v.x = 1; }") (some (some "S"), true, true, [[false]], [[true]])
  trivial

end VerifiedCC.C.SemTestsVolatileFrontend
