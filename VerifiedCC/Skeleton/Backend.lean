/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Skeleton.Ast

/-!
# Milestone-1 placeholder backend (UNVERIFIED)

The second permitted stand-in (PLAN.md, milestone 1): a naive code
generator that prints GNU assembler text (AT&T syntax) directly, until
`lean-x86-64-asm` provides building blocks, an encoder and a printer.
It exists only so that the test harnesses run end to end from day one.

It is unverified, it is not referenced by any theorem, and milestone 3
removes it. Its errors are ordinary `Except` failures and are not covered
by any totality claim.

Code shape: every value lives in `%eax`; operands of binary operators are
spilled to the machine stack; every parameter and local has a stack slot
below `%rbp`. Calls follow the System V AMD64 ABI for up to six `int`
arguments, keep `%rsp` 16-byte aligned at each call, and set `%al = 0`
so that calls to variadic external functions are also correct.
-/

namespace VerifiedCC.Skeleton.Backend

open VerifiedCC.Skeleton

/-- Argument registers, 32-bit views, in System V order. -/
def argRegs32 : List String := ["%edi", "%esi", "%edx", "%ecx", "%r8d", "%r9d"]

/-- 64-bit name of a System V argument register, by position. -/
def argReg64 : Nat → String
  | 0 => "%rdi" | 1 => "%rsi" | 2 => "%rdx" | 3 => "%rcx" | 4 => "%r8" | _ => "%r9"

structure St where
  /-- Emitted lines, in reverse. -/
  out : Array String := #[]
  /-- Next local label. -/
  label : Nat := 0
  /-- Outstanding 8-byte pushes since the frame was set up. -/
  depth : Nat := 0
  /-- Number of slots allocated so far. -/
  slots : Nat := 0

abbrev M := StateT St (Except String)

def emit (s : String) : M Unit := modify fun st => { st with out := st.out.push ("\t" ++ s) }
def emitLabel (l : String) : M Unit := modify fun st => { st with out := st.out.push (l ++ ":") }

def freshLabel (fn : String) : M String := do
  let st ← get
  set { st with label := st.label + 1 }
  return s!".L{fn}_{st.label}"

def push : M Unit := do emit "pushq %rax"; modify fun st => { st with depth := st.depth + 1 }
def pop (reg : String) : M Unit := do
  emit s!"popq {reg}"; modify fun st => { st with depth := st.depth - 1 }

def newSlot : M Int := do
  let st ← get
  set { st with slots := st.slots + 1 }
  return -8 * (Int.ofNat st.slots + 1)

/-- Variable environment: name to `%rbp` offset, innermost first. -/
abbrev Env := List (String × Int)

structure Ctx where
  fn : String
  /-- Names of objects with static storage duration that are arrays. -/
  arrays : List String
  /-- Label of the function epilogue. -/
  exitLabel : String

def lookupVar (env : Env) (x : String) : M Int :=
  match env.lookup x with
  | some off => pure off
  | none => throw s!"placeholder backend: unknown variable '{x}'"

def binopCode : BinOp → List String
  | .add => ["addl %ecx, %eax"]
  | .sub => ["subl %ecx, %eax"]
  | .mul => ["imull %ecx, %eax"]
  | .div => ["cltd", "idivl %ecx"]
  | .mod => ["cltd", "idivl %ecx", "movl %edx, %eax"]
  | .lt => cmp "setl" | .le => cmp "setle" | .gt => cmp "setg"
  | .ge => cmp "setge" | .eq => cmp "sete" | .ne => cmp "setne"
where cmp (set : String) := ["cmpl %ecx, %eax", s!"{set} %al", "movzbl %al, %eax"]

mutual
partial def genExpr (ctx : Ctx) (env : Env) : Expr → M Unit
  | .const v => emit s!"movl ${v.toInt}, %eax"
  | .var x => do let off ← lookupVar env x; emit s!"movl {off}(%rbp), %eax"
  | .global g => emit s!"movl {g}(%rip), %eax"
  | .index a i => do
      genExpr ctx env i
      emit "movslq %eax, %rax"
      emit s!"leaq {a}(%rip), %rcx"
      emit "movl (%rcx,%rax,4), %eax"
  | .binop op a b => do
      genExpr ctx env b
      push
      genExpr ctx env a
      pop "%rcx"
      for l in binopCode op do emit l
  | .call f args => genCall ctx env f args

partial def genCall (ctx : Ctx) (env : Env) (f : String) (args : List Expr) : M Unit := do
  if args.length > argRegs32.length then
    throw s!"placeholder backend: call to '{f}' with more than six arguments"
  for a in args do
    genExpr ctx env a
    push
  for i in (List.range args.length).reverse do
    pop (argReg64 i)
  let st ← get
  let pad := st.depth % 2 == 1
  if pad then emit "subq $8, %rsp"
  emit "xorl %eax, %eax"
  emit s!"call {f}@PLT"
  if pad then emit "addq $8, %rsp"
end

partial def genStmts (ctx : Ctx) (env : Env) : List Stmt → M Unit
  | [] => pure ()
  | s :: rest => do
    match s with
    | .decl x e => do
        genExpr ctx env e
        let off ← newSlot
        emit s!"movl %eax, {off}(%rbp)"
        genStmts ctx ((x, off) :: env) rest
        return
    | .assignVar x e => do
        genExpr ctx env e
        let off ← lookupVar env x
        emit s!"movl %eax, {off}(%rbp)"
    | .assignGlobal g e => do
        genExpr ctx env e
        emit s!"movl %eax, {g}(%rip)"
    | .expr e => genExpr ctx env e
    | .ite c t e => do
        let lElse ← freshLabel ctx.fn
        let lEnd ← freshLabel ctx.fn
        genExpr ctx env c
        emit "testl %eax, %eax"
        emit s!"je {lElse}"
        genStmts ctx env t
        emit s!"jmp {lEnd}"
        emitLabel lElse
        genStmts ctx env e
        emitLabel lEnd
    | .while c body => do
        let lTop ← freshLabel ctx.fn
        let lEnd ← freshLabel ctx.fn
        emitLabel lTop
        genExpr ctx env c
        emit "testl %eax, %eax"
        emit s!"je {lEnd}"
        genStmts ctx env body
        emit s!"jmp {lTop}"
        emitLabel lEnd
    | .ret e => do
        match e with
        | some e => genExpr ctx env e
        | none => pure ()
        emit s!"jmp {ctx.exitLabel}"
    genStmts ctx env rest

/-- Generate one function. The frame size is only known after the body,
so the body is generated first and the prologue is prepended. -/
def genFunc (arrays : List String) (f : Func) : Except String (Array String) := do
  if f.params.length > argRegs32.length then
    throw s!"placeholder backend: '{f.name}' has more than six parameters"
  let ctx : Ctx := { fn := f.name, arrays, exitLabel := s!".L{f.name}_exit" }
  let body : M Unit := do
    let mut env : Env := []
    let mut i := 0
    for p in f.params do
      let off ← newSlot
      emit s!"movl {argRegs32[i]!}, {off}(%rbp)"
      env := (p, off) :: env
      i := i + 1
    genStmts ctx env f.body
    -- Falling off the end: `main` returns 0 (C11 5.1.2.2.3); for other
    -- functions the value is unused by the fixture, so return 0 too.
    emit "xorl %eax, %eax"
  let ((), st) ← body.run {}
  let frame := (st.slots * 8 + 15) / 16 * 16
  let header : Array String :=
    (if f.isStatic then #[] else #[s!"\t.globl {f.name}"]) ++
    #[s!"\t.type {f.name}, @function", s!"{f.name}:",
      "\tpushq %rbp", "\tmovq %rsp, %rbp"] ++
    (if frame > 0 then #[s!"\tsubq ${frame}, %rsp"] else #[])
  let footer : Array String :=
    #[s!"{ctx.exitLabel}:", "\tleave", "\tret", s!"\t.size {f.name}, .-{f.name}"]
  return header ++ st.out ++ footer

def genGlobal (g : Global) : Array String :=
  let size := 4 * g.count
  let vis := if g.isStatic then #[] else #[s!"\t.globl {g.name}"]
  let common := vis ++ #[s!"\t.type {g.name}, @object", s!"\t.size {g.name}, {size}",
    "\t.p2align 2"]
  if g.init.isEmpty then
    #["\t.bss"] ++ common ++ #[s!"{g.name}:", s!"\t.zero {size}"]
  else
    let vals := g.init.map (fun v => s!"\t.long {v.toInt}")
    let pad := if g.init.length < g.count then #[s!"\t.zero {4 * (g.count - g.init.length)}"] else #[]
    #["\t.data"] ++ common ++ #[s!"{g.name}:"] ++ vals.toArray ++ pad

/-- Compile a translation unit to GNU assembler text. -/
def compileUnit (tu : TransUnit) : Except String String := do
  for g in tu.globals do
    if g.init.length > g.count then
      throw s!"placeholder backend: too many initialisers for '{g.name}'"
  let arrays := tu.globals.filter (·.count > 1) |>.map (·.name)
  let mut lines : Array String := #[s!"\t.file \"{tu.name}\""]
  for g in tu.globals do
    lines := lines ++ genGlobal g
  lines := lines.push "\t.text"
  for f in tu.funcs do
    lines := lines ++ (← genFunc arrays f)
  lines := lines.push "\t.section .note.GNU-stack,\"\",@progbits"
  return "\n".intercalate lines.toList ++ "\n"

end VerifiedCC.Skeleton.Backend
