/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Kraken.X64.PrintIntel
import VerifiedCC.Backend.X64.Frame
import VerifiedCC.Compile.Lower
import VerifiedCCSpec.Frontend.Typed
import LeanCFrontend.Frontend

/-! Unit tests of the integer slice's narrow ABI (issue #48) and of
`_Bool` (milestone 4). Each theorem is the named test of a mutation of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md). This module
imports no proof, so that a mutant the proofs would also reject is still
killed by its named test. -/

namespace VerifiedCC.BoolTests

open VerifiedCC.Backend.X64

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The code extending an outgoing argument of width `w` and signedness
`s` in `R` (`argExt`), printed. -/
def extOf (w : IR.Bits) (s : Bool) (R : Reg64) : List String :=
  (argExt ⟨w, s, default, false⟩ R).map toString

/-- Narrow call arguments are extended to 32 bits by their type (sign for
a signed type, zero for an unsigned one), as GCC and Clang callees may
expect (docs/PROFILE.md, *Integers*; tests/abi/narrow/ext.S checks it
against foreign callees); 32- and 64-bit arguments are passed as they
are. -/
theorem arg_ext_32 : True := by
  run_tac expectEq (extOf .b8 true .rdi) ["movsx edi, dil"]
  run_tac expectEq (extOf .b8 false .rsi) ["movzx esi, sil"]
  run_tac expectEq (extOf .b16 true .rdx) ["movsx edx, dx"]
  run_tac expectEq (extOf .b16 false .rcx) ["movzx ecx, cx"]
  run_tac expectEq (extOf .b32 true .r8) []
  run_tac expectEq (extOf .b64 false .r9) []
  trivial

/-! ### `_Bool` -/

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Frontend
def pos0 : SrcPos := ⟨"t.c", 0, 0, 0⟩

/-- Parse and elaborate a C source without preprocessing (as
`LowerTests.parse`). -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- The rejection identifiers of a C source, `[]` if it lowers, or
`["internal"]`. -/
def rejections (src : String) : List String :=
  match parse src with
  | .error e => [e]
  | .ok p => match lower p with
    | .error (.rejected rs) => (rs.map (·.id)).toList
    | .error (.internal ..) => ["internal"]
    | .ok _ => []

def intPtrTy : QualType := .mk (.pointer (.mk (.int .int) {} none)) {} none

/-- The local pointer `p` (slot 0), read. -/
def readP : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "p")) intPtrTy .lvalue pos0) false false []) intPtrTy .rvalue pos0

def ctxP : Lower.ECtx := { T := Target.x86_64_linux, P := default, slotOf := fun x => if x = "p" then some 0 else none }

def qt (k : IntKind) : QualType := .mk (.int k) {} none
def boolTy : QualType := qt .bool
def cst (z : Int) (k : IntKind := .int) : Ast.Expr := .mk (.intConst z) (qt k) .rvalue pos0
def toBoolOf (e : Ast.Expr) : Ast.Expr := .mk (.conv .toBool e false false []) boolTy .rvalue pos0

/-- Run the lowered code of `e` (its `set`s; anything else fails) and
read its result, with `p` (slot 0) holding the address of block 5 and a
pointer's truth (`ptrTruth`) being `truth` (0 for a null pointer). -/
def lowVal (e : Ast.Expr) (truth : Int := 1) : Option (Sty × C.Val) :=
  match (Lower.rvalue ctxP e).run {} with
  | .ok (some ⟨t, x⟩, st) =>
    let G : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 5 else none }
    let run := st.out.toList.foldlM (init := Cfg.Temps.init) fun ρ s =>
      match s with
      | .instr (.set (t := t') d v) => (v.eval G ρ).map fun w => ρ.set ⟨t', d⟩ w
      | .instr (.load (t := t') d _ _ _) => some (ρ.set ⟨t', d⟩ (.ptr (.blk 7 0 .whole)))
      | .instr (.ptrTruth d _) => some (ρ.set ⟨.cint, d⟩ (.int truth))
      | _ => none
    run.bind fun ρ => (x.eval G ρ).map fun v => (t, v)
  | _ => none

/-- **A conversion to `_Bool` gives 0 or 1** (C17 6.3.1.2), in the
unsigned byte: 0 only for 0, of a wide or negative integer and of a
pointer too (1 for a non-null pointer, 0 for a null one: the result is
the pointer's truth, not a constant). -/
theorem toBool_values : True := by
  run_tac expectEq (lowVal (toBoolOf (cst 0))) (some (.int .b8 false, .int 0))
  run_tac expectEq (lowVal (toBoolOf (cst 256))) (some (.int .b8 false, .int 1))
  run_tac expectEq (lowVal (toBoolOf (cst (-1)))) (some (.int .b8 false, .int 1))
  run_tac expectEq (lowVal (toBoolOf (cst 4294967296 .long))) (some (.int .b8 false, .int 1))
  run_tac expectEq (lowVal (toBoolOf readP)) (some (.int .b8 false, .int 1))
  run_tac expectEq (lowVal (toBoolOf readP) (truth := 0)) (some (.int .b8 false, .int 0))
  trivial

/-- **`_Bool` in the intake**: a conversion to it is `toBool` (from an
integer or a pointer), never an integer conversion or an identity; it is
promoted like the other narrow types. Compound assignment and `++`/`--`
of a `_Bool`, and definitions with a `_Bool` parameter, are outside the
slice (docs/C-SEMANTICS.md, *Known restrictions*). -/
theorem bool_intake : True := by
  run_tac expectEq (Slice.checkConv #[] pos0 .toBool (qt .int) boolTy).rejections.isEmpty true
  run_tac expectEq (Slice.checkConv #[] pos0 .toBool (.mk (.pointer (qt .int)) {} none) boolTy).rejections.isEmpty true
  run_tac expectEq (Slice.checkConv #[] pos0 .toBool (qt .int) (qt .int)).rejections.isEmpty false
  run_tac expectEq (Slice.checkConv #[] pos0 .assign (qt .int) boolTy).rejections.isEmpty false
  run_tac expectEq (Slice.checkConv #[] pos0 .cast boolTy boolTy).rejections.isEmpty false
  run_tac expectEq (Slice.checkConv #[] pos0 .intPromotion boolTy (qt .int)).rejections.isEmpty true
  run_tac expectEq (rejections "_Bool b; int f(void) { b = 3; return b + (_Bool)&b; }") []
  run_tac expectEq (rejections "_Bool b; void f(void) { b += 1; }") ["slice.expr"]
  run_tac expectEq (rejections "_Bool b; void f(void) { b--; }") ["slice.expr"]
  run_tac expectEq (rejections "int f(_Bool b) { return b; }") ["slice.type"]
  run_tac expectEq (rejections "_Bool g(_Bool b); int f(void) { return g(2); }") []
  trivial

/-- `Typed`'s `_Bool` facts: `toBool` gives a `_Bool` from a scalar, an
integer conversion never does, and no arithmetic is made in `_Bool`. -/
def tyY : Typed.Ctx := { P := default, vars := [] }

theorem bool_typed : True := by
  run_tac expectEq (Typed.expr tyY (toBoolOf (cst 3))) true
  run_tac expectEq (Typed.expr tyY (.mk (.conv .toBool (cst 3) false false []) (qt .int) .rvalue pos0)) false
  run_tac expectEq (Typed.expr tyY (.mk (.conv .assign (cst 3) false false []) boolTy .rvalue pos0)) false
  run_tac expectEq (Typed.arithOk (Typed.kindOf .bool) (some (.int .bool))) false
  run_tac expectEq (Typed.arithOk (Typed.kindOf .uchar) (some (.int .uchar))) true
  trivial

end VerifiedCC.BoolTests
