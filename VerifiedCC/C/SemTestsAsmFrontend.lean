/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Inline assembly at the frontend boundary

The semantics of an `asm` block (docs/C-SEMANTICS.md, *Inline assembly*)
reads the frontend's `Stmt.asm`: which outputs are register outputs
(`AsmItem.regOut`), which are read-write, whether the block clobbers
`"memory"` (`asmMemory`), and which inputs are lvalues (memory operands)
rather than rvalues. These tests run the pinned frontend on C source and
check those facts, and that it refuses `asm goto` and keeps a file-scope
`asm` in `Program.fileAsms`, the foreign code of the link.

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsAsmFrontend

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

/-- The first `asm` statement of the body of `f`. -/
def asmOf (src : String) : Except String (AsmInfo × Array Ast.Expr × Array Ast.Expr) :=
  match parse src with
  | .error ids => .error s!"rejected: {ids}"
  | .ok p => match p.functions.toList.find? (·.name == "f") with
    | some { body := some { body := .block _ ss, .. }, .. } =>
      match ss.toList.findSome? fun | .asm i o n => some (i, o, n) | _ => none with
      | some r => .ok r
      | none => .error "no asm statement"
    | _ => .error "no function f with a block body"

/-- The operands as the semantics sees them (`asmItems`, with placeholder
evaluations: `regOut`, `rw` and `output` do not depend on them), as
(output, read-write, register output) triples. The programs declare no
enumeration, so their enum table is empty. -/
def itemsOf (info : AsmInfo) (outs ins : Array Ast.Expr) : List (Bool × Bool × Bool) :=
  (asmItems info outs ins (List.replicate (outs.size + ins.size) (.loc (.blk 0 0 .whole) []))).map
    fun it => (it.output, it.rw, it.regOut Target.x86_64_linux #[])

def check (b : Bool) (msg : String) : TacticM Unit := unless b do throwError msg

/-- **`"+r"(x) : "r"(y)`**: a read-write register output, an lvalue, and
an rvalue input (the value of `y`); without `volatile` and with outputs,
the block is not volatile. -/
theorem frontend_rw_reg : True := by
  run_tac do
    match asmOf "int x, y; void f(void) { asm(\"addl %1, %0\" : \"+r\"(x) : \"r\"(y)); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, outs, ins) =>
      check (itemsOf info outs ins == [(true, true, true), (false, false, false)]) "items"
      check (outs.size == 1 && outs[0]!.cat == .lvalue) "output not an lvalue"
      check (ins.size == 1 && ins[0]!.cat == .rvalue) "input not an rvalue"
      check (!info.volatile && !info.basic && !asmMemory info) "flags"
  trivial

/-- **`"=m"(g)`** is a memory output, not a register output: the block
writes the object itself. -/
theorem frontend_mem_out : True := by
  run_tac do
    match asmOf "int g; void f(void) { asm volatile(\"movl $1, %0\" : \"=m\"(g)); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, outs, ins) =>
      check (itemsOf info outs ins == [(true, false, false)]) "items"
      check info.volatile "volatile"
  trivial

/-- **`"rm"` on an aggregate too large for a register** is the object
itself: as an input, the lvalue (a memory operand); as an output, a
memory output. On an `int`, `"rm"` is the value, and a register output. -/
theorem frontend_rm_aggregate : True := by
  run_tac do
    match asmOf "struct S { long a, b, c; } s; void f(void) { asm(\"\" :: \"rm\"(s)); }" with
    | .error e => throwError m!"{e}"
    | .ok (_, _, ins) => check (ins.size == 1 && ins[0]!.cat == .lvalue) "rm aggregate input"
    match asmOf "__int128 x; void f(void) { asm(\"\" :: \"rm\"(x)); }" with
    | .error e => throwError m!"{e}"
    | .ok (_, _, ins) => check (ins.size == 1 && ins[0]!.cat == .lvalue) "rm __int128 input"
    match asmOf "struct S { long a, b, c; } s; void f(void) { asm(\"\" : \"=rm\"(s)); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, outs, ins) => check (itemsOf info outs ins == [(true, false, false)]) "rm aggregate output"
    match asmOf "int x, y; void f(void) { asm(\"\" : \"=rm\"(x) : \"rm\"(y)); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, outs, ins) =>
      check (ins[0]!.cat == .rvalue && itemsOf info outs ins == [(true, false, true), (false, false, false)])
        "rm int"
  trivial

/-- **`"m"(x)` as an input is the lvalue `x`** (a memory operand the block
may read), and `"r"(x)` the value of `x`. -/
theorem frontend_mem_in : True := by
  run_tac do
    match asmOf "int x; void f(void) { asm(\"\" :: \"m\"(x), \"r\"(x)); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, outs, ins) =>
      check (outs.size == 0 && ins.size == 2) "operand count"
      check (ins[0]!.cat == .lvalue && ins[1]!.cat == .rvalue) "categories"
      -- No outputs: implicitly volatile (GCC manual, *Volatile*).
      check info.volatile "no outputs, not volatile"
  trivial

/-- **The `"memory"` clobber** sets `asmMemory`; `"cc"` and a register
clobber do not. -/
theorem frontend_memory_clobber : True := by
  run_tac do
    match asmOf "void f(void) { asm volatile(\"\" ::: \"memory\", \"cc\"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, _, _) => check (asmMemory info) "memory"
    match asmOf "void f(void) { asm volatile(\"\" ::: \"cc\", \"rax\"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, _, _) => check (!asmMemory info && info.clobbers.size == 2) "cc, rax"
  trivial

/-- **A basic `asm`** is volatile and has no operands and no clobbers;
the semantics runs it by `Step.asmS0`, with the permissions of a
`"memory"` block (`asmMemory`: GCC manual, *Basic Asm*). -/
theorem frontend_basic : True := by
  run_tac do
    match asmOf "void f(void) { asm(\"nop\"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, outs, ins) =>
      check (info.basic && info.volatile && outs.size == 0 && ins.size == 0 && info.clobbers.isEmpty &&
        asmMemory info) "basic"
  trivial

/-- **`"%memory"` is not `"memory"`**: the frontend records the `%`
(`percentClobbers`), and only the unprefixed spelling gives the block
the permissions of a memory clobber (`asmMemory`). -/
theorem frontend_percent_memory : True := by
  run_tac do
    match asmOf "void f(void) { asm volatile(\"\" ::: \"memory\"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, _, _) => check (asmMemory info && info.percentClobbers.isEmpty) "memory"
    match asmOf "void f(void) { asm volatile(\"\" ::: \"%memory\"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, _, _) =>
      check (!asmMemory info && info.clobbers == #["memory"] && info.percentClobbers == #[0]) "%memory"
  trivial

/-- **An empty basic `asm ("")`** has no shared-memory permissions
(`asmMemory`: GCC manual, *Basic Asm*, "non-empty assembler string"); a
template of one space has them. -/
theorem frontend_basic_empty : True := by
  run_tac do
    match asmOf "void f(void) { asm(\"\"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, _, _) => check (info.basic && !asmMemory info) "empty"
    match asmOf "void f(void) { asm(\" \"); }" with
    | .error e => throwError m!"{e}"
    | .ok (info, _, _) => check (info.basic && asmMemory info) "space"
  trivial

/-- **A bit-field operand** (`"=r"(p->a)` or `"r"(p->a)`, which GCC
accepts) is a `.bitField` lvalue: the output itself, and the input as
the operand of its lvalue conversion. The input reads the field
(`Red.bfLoad`); the output's designator has no step
(`SemTestsAsm.asm_bitfield_output_stuck`), so that block is stuck
(docs/C-SEMANTICS.md, *Inline assembly*). -/
theorem frontend_bitfield_operand : True := by
  run_tac do
    let src := "struct S { unsigned a : 3; unsigned b; } *p; void f(void) { asm(\"\" : \"=r\"(p->a)); }"
    match asmOf src with
    | .error e => throwError m!"{e}"
    | .ok (_, outs, ins) =>
      check (outs.size == 1 && ins.size == 0 &&
        (match outs[0]! with | .mk (.bitField ..) _ _ _ => true | _ => false)) "output"
    let src := "struct S { unsigned a : 3; unsigned b; } *p; void f(void) { asm(\"\" :: \"r\"(p->a)); }"
    match asmOf src with
    | .error e => throwError m!"{e}"
    | .ok (_, outs, ins) =>
      check (outs.size == 0 && ins.size == 1 && ins[0]!.cat == .rvalue &&
        (match ins[0]! with | .mk (.conv _ (.mk (.bitField ..) _ _ _) _ _ _) _ _ _ => true | _ => false)) "input"
  trivial

/-- **`asm goto` is refused** by the frontend (`unsupported.asm-goto`):
the semantics gives no block a label. -/
theorem frontend_asm_goto_refused : True := by
  run_tac do
    match parse "void f(void) { asm goto(\"jmp %l0\" :::: out); out: ; }" with
    | .error ids => check (ids.contains "unsupported.asm-goto") s!"{ids}"
    | .ok _ => throwError "asm goto accepted"
  trivial

/-- **A file-scope `asm`** is kept in `Program.fileAsms`, foreign code of
the link, and is not a statement of any function. -/
theorem frontend_file_asm : True := by
  run_tac do
    match parse "asm(\".globl h\\nh: ret\"); void f(void) { }" with
    | .error ids => throwError m!"rejected: {ids}"
    | .ok p => check (p.fileAsms.size == 1) s!"fileAsms {p.fileAsms.size}"
  trivial

end VerifiedCC.C.SemTestsAsmFrontend
