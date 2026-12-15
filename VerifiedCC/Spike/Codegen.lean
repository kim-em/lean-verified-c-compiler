/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Kraken
import VerifiedCCSpec.Spike.Lang

/-!
# Spike code generation: flat-memory programs to x86-64

The simplest code generator that keeps the flat semantics' addresses: the
machine stack pointer equals the flat stack pointer at every statement
boundary, so stack objects have the same addresses on both sides.

Frame of a function `f` whose frame base is `B` (a multiple of 16; the
caller's stack pointer rounded down, or the environment's):

```
B - 8                    return address
B - 16 - 8 i             slot of the i-th variable (parameters first)
B - 16 - 8 (nv + j)      temporary j
B - overhead f           the flat stack pointer at entry
```

so `overhead f = 8 + 8 (nv + nt)`. Below that, `scope` objects are carved
by `sub rsp`; their sizes are static, so the offset from `rsp` to `B` is
known at every point, and so is `rsp mod 16`, which is padded to 0 before
each call.

Each new stack extent is probed (a one-byte read at the new `rsp`) so that
running out of stack faults in the guard, as the flat semantics does.
Expressions are evaluated into `rax` with `rcx` and temporaries. Only
caller-saved registers are written, so the callee-saved ones are preserved.

Every variable slot is zeroed at entry (the flat semantics starts locals
at 0). Branch targets are relative (`relTo`), as Kraken's `rel` expects.

Programs the generator does not handle are rejected: floating-point
operations (Kraken has no scalar SSE), more than six arguments, frames or
objects larger than the guard (`guardSize`), objects of size zero (the
flat semantics has no rule for them), internal calls to unknown functions
or with the wrong number of arguments (the flat machine is stuck there),
and label clashes.
-/

namespace VerifiedCC.Spike.Codegen

/-- The guard below the stack that the generated code assumes. -/
def guardSize : Nat := 4096

def blockAlign : Nat := VerifiedCC.Spike.blockAlign

def alignUp (n : Nat) : Nat := (n + blockAlign - 1) / blockAlign * blockAlign

/-! ### Variables and temporaries -/

def exprVars : Expr → List Var
  | .const _ => []
  | .var x => [x]
  | .binop _ a b => exprVars a ++ exprVars b

def stmtVars : Stmt → List Var
  | .skip => []
  | .assign x e => x :: exprVars e
  | .load x _ p => x :: exprVars p
  | .store _ p v => exprVars p ++ exprVars v
  | .ptrAdd x p k => x :: exprVars p ++ exprVars k
  | .ptrToInt x p | .intToPtr x p => x :: exprVars p
  | .ptrEq x p q => x :: exprVars p ++ exprVars q
  | .addrOf x _ => [x]
  | .fop x _ a b => x :: exprVars a ++ exprVars b
  | .scope x _ body => x :: stmtVars body
  | .call x _ args | .ext x _ args => x :: (args.map exprVars).flatten
  | .seq s₁ s₂ => stmtVars s₁ ++ stmtVars s₂
  | .ite c s₁ s₂ => exprVars c ++ stmtVars s₁ ++ stmtVars s₂
  | .loop c body => exprVars c ++ stmtVars body
  | .ret e => exprVars e

/-- Temporaries needed to evaluate an expression starting at temporary `d`. -/
def exprTemps : Expr → Nat
  | .const _ | .var _ => 0
  | .binop _ a b => max (exprTemps a) (1 + exprTemps b)

def stmtTemps : Stmt → Nat
  | .skip | .addrOf .. => 0
  | .assign _ e | .load _ _ e | .ptrToInt _ e | .intToPtr _ e | .ret e => exprTemps e
  | .store _ p v | .ptrAdd _ p v | .ptrEq _ p v | .fop _ _ p v =>
      max (exprTemps p) (1 + exprTemps v)
  | .scope _ _ body => stmtTemps body
  | .loop c body => max (exprTemps c) (stmtTemps body)
  | .call _ _ args | .ext _ _ args =>
      (args.zipIdx.map fun (a, i) => i + max 1 (exprTemps a)).foldl max 0
  | .seq s₁ s₂ => max (stmtTemps s₁) (stmtTemps s₂)
  | .ite c s₁ s₂ => max (exprTemps c) (max (stmtTemps s₁) (stmtTemps s₂))

/-- The frame layout of one function. -/
structure FrameInfo where
  slots : List Var
  temps : Nat

def FrameInfo.of (fn : Func) : FrameInfo :=
  { slots := (fn.params ++ stmtVars fn.body).eraseDups
    temps := stmtTemps fn.body + 1 }

def FrameInfo.overhead (fi : FrameInfo) : Nat := 8 + 8 * (fi.slots.length + fi.temps)


/-! ### Instructions -/

open Kraken (Directive) in
abbrev Code := List Directive

def i64 {w : Width} (op : Operation w) : Directive := .instr (.regular .W64 w op false)

/-- `[rsp + off]`. -/
def atRsp (off : Nat) : AddrExpr := { base := some (.reg .rsp), idx := none, disp := .int64 (Int64.ofNat off) }

def at0 (r : Reg64) : AddrExpr := { base := some (.reg r), idx := none, disp := .int64 0 }

def argRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Code generation context: the frame, and the bytes between `rsp` and
the frame's top slot area, i.e. `B - (overhead + depth) = rsp`. -/
structure Ctx where
  fi : FrameInfo
  depth : Nat
  globalAddr : String → Option Nat
  /-- The number of parameters of each function of the unit. -/
  arity : String → Option Nat

/-- Offset from `rsp` of the slot at index `i` (variables, then temporaries). -/
def Ctx.slotOff (c : Ctx) (i : Nat) : Nat := c.fi.overhead + c.depth - 16 - 8 * i

def Ctx.varOff (c : Ctx) (x : Var) : Except String Nat :=
  match c.fi.slots.idxOf? x with
  | some i => pure (c.slotOff i)
  | none => throw s!"codegen: no slot for {x}"

def Ctx.tempOff (c : Ctx) (j : Nat) : Nat := c.slotOff (c.fi.slots.length + j)

abbrev CG := StateT Nat (Except String)

def fresh : CG Label := do
  let n ← get; set (n + 1); pure s!".Lvcc{n}"

def movRaxImm (v : BitVec 64) : Directive := i64 (.mov (.reg Reg.rax) (.imm (.int64 (Int64.ofBitVec v))))
def loadRax (off : Nat) : Directive := i64 (.mov (.reg Reg.rax) (.mem (atRsp off)))
def storeRax (off : Nat) : Directive := i64 (.mov (.mem (atRsp off)) (.reg Reg.rax))

def binop : BinOp → Code
  | .add => [i64 (.add (.reg Reg.rax) (.reg Reg.rcx))]
  | .sub => [i64 (.sub (.reg Reg.rax) (.reg Reg.rcx))]
  | .mul => [i64 (.imul none (.reg Reg.rax) (.reg Reg.rcx))]
  | .and => [i64 (.and (.reg Reg.rax) (.reg Reg.rcx))]
  | .or => [i64 (.or (.reg Reg.rax) (.reg Reg.rcx))]
  | .xor => [i64 (.xor (.reg Reg.rax) (.reg Reg.rcx))]
  | .eq => [i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx)), i64 (w := .W8) (.setcc .z (.reg Reg.al)),
      i64 (.movzx (w' := .W8) (.reg Reg.rax) (.reg Reg.al))]
  | .ltu => [i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx)), i64 (w := .W8) (.setcc .c (.reg Reg.al)),
      i64 (.movzx (w' := .W8) (.reg Reg.rax) (.reg Reg.al))]

/-- Evaluate `e` into `rax`, using temporaries from `d` up. -/
def expr (c : Ctx) (d : Nat) : Expr → Except String Code
  | .const v => pure [movRaxImm v]
  | .var x => do pure [loadRax (← c.varOff x)]
  | .binop op a b => do
      let ca ← expr c d a
      let cb ← expr c (d + 1) b
      pure (ca ++ [storeRax (c.tempOff d)] ++ cb ++
        [i64 (.mov (.reg Reg.rcx) (.reg Reg.rax)), loadRax (c.tempOff d)] ++ binop op)

def assignRax (c : Ctx) (x : Var) : Except String Code := do pure [storeRax (← c.varOff x)]

/-- `sub rsp, n` and a probe at the new `rsp`. -/
def grow (n : Nat) : Code :=
  [i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n)))),
   i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))]

def shrink (n : Nat) : Code := [i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))]

/-- A branch target: Kraken's `rel c` jumps to the end of the instruction
plus `c`, so the target label is given relative to that. -/
def relTo (l : Label) : RelRegOrMem := .rel (.sub (.label l) .after_current_instruction)

/-- Evaluate the arguments from the `i`-th on into temporaries `i, i+1, …`. -/
def argsCode (c : Ctx) : Nat → List Expr → Except String Code
  | _, [] => pure []
  | i, a :: as => do pure ((← expr c i a) ++ [storeRax (c.tempOff i)] ++ (← argsCode c (i + 1) as))

/-- Load the first `n` argument registers from the temporaries. -/
def argLoads (c : Ctx) (n : Nat) : Code :=
  (argRegs.zip (List.range n)).map fun (r, i) => i64 (.mov (.reg (.low r .W64)) (.mem (atRsp (c.tempOff i))))

/-- Evaluate arguments into temporaries, then load the argument registers,
pad `rsp` to 16 and call `target`; the result goes to `x`. -/
def callSeq (c : Ctx) (x : Var) (target : Label) (args : List Expr) : Except String Code := do
  if args.length > 6 then throw "codegen: more than six arguments"
  let code ← argsCode c 0 args
  let pad := (c.fi.overhead + c.depth) % 16
  pure (code ++ argLoads c args.length ++
    (if pad = 0 then [] else [i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat pad))))]) ++
    [i64 (w := .W64) (.call (relTo target) false)] ++ (if pad = 0 then [] else shrink pad) ++
    (← assignRax c x))


def lift {α : Type} (e : Except String α) : CG α := StateT.lift e

/-- The return sequence: `rax` holds the value; pop the frame and return. -/
def retSeq (c : Ctx) : Code := shrink (c.fi.overhead - 8 + c.depth) ++ [i64 (w := .W64) .ret]

def stmt (c : Ctx) : Stmt → CG Code
  | .skip => pure []
  | .assign x e | .ptrToInt x e | .intToPtr x e => lift do pure ((← expr c 0 e) ++ (← assignRax c x))
  | .load x ch p => lift do
      let ld : Directive := match ch with
        | .u8 => i64 (.movzx (w' := .W8) (.reg Reg.rax) (.mem (at0 .rax)))
        | _ => i64 (.mov (.reg Reg.rax) (.mem (at0 .rax)))
      pure ((← expr c 0 p) ++ [ld] ++ (← assignRax c x))
  | .store ch p v => lift do
      let st : Directive := match ch with
        | .u8 => i64 (w := .W8) (.mov (.mem (at0 .rcx)) (.reg (.low .rax .W8)))
        | _ => i64 (.mov (.mem (at0 .rcx)) (.reg Reg.rax))
      pure ((← expr c 0 p) ++ [storeRax (c.tempOff 0)] ++ (← expr c 1 v) ++
        [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), st])
  | .ptrAdd x p k => lift do pure ((← expr c 0 (.binop .add p k)) ++ (← assignRax c x))
  | .ptrEq x p q => lift do pure ((← expr c 0 (.binop .eq p q)) ++ (← assignRax c x))
  | .addrOf x g => lift do
      match c.globalAddr g with
      | some a => pure ([movRaxImm (BitVec.ofNat 64 a)] ++ (← assignRax c x))
      | none => throw s!"codegen: unknown global {g}"
  | .fop .. => lift (throw "codegen: floating point is not supported (Kraken has no scalar SSE)")
  | .scope x n body => do
      let sz := alignUp n
      if n = 0 then lift (throw "codegen: object of size zero")
      if sz > guardSize then lift (throw "codegen: object larger than the guard")
      let c' := { c with depth := c.depth + sz }
      let cx ← lift ((do pure ([i64 (.mov (.reg Reg.rax) (.reg Reg.rsp))] ++ (← assignRax c' x))) : Except String Code)
      let cb ← stmt c' body
      pure (grow sz ++ cx ++ cb ++ shrink sz)
  | .call x f args => lift do
      if c.arity f ≠ some args.length then
        throw s!"codegen: call to {f}: unknown function or wrong number of arguments"
      callSeq c x f args
  | .ext x f args => lift (callSeq c x f args)
  | .seq s₁ s₂ => do pure ((← stmt c s₁) ++ (← stmt c s₂))
  | .ite e s₁ s₂ => do
      let lElse ← fresh; let lEnd ← fresh
      let ce ← lift (expr c 0 e)
      let c₁ ← stmt c s₁; let c₂ ← stmt c s₂
      pure (ce ++ [i64 (.test (.reg Reg.rax) (.reg Reg.rax)), i64 (w := .W64) (.jcc .z lElse)] ++ c₁ ++
        [i64 (w := .W64) (.jmp (relTo lEnd) false), .label lElse] ++ c₂ ++ [.label lEnd])
  | .loop e body => do
      let lTop ← fresh; let lEnd ← fresh
      let ce ← lift (expr c 0 e)
      let cb ← stmt c body
      pure ([.label lTop] ++ ce ++ [i64 (.test (.reg Reg.rax) (.reg Reg.rax)), i64 (w := .W64) (.jcc .z lEnd)] ++
        cb ++ [i64 (w := .W64) (.jmp (relTo lTop) false), .label lEnd])
  | .ret e => lift do pure ((← expr c 0 e) ++ retSeq c)

/-- Store parameters from their argument registers into their slots. -/
def paramStores (c : Ctx) : List (Var × Reg64) → Except String Code
  | [] => pure []
  | (p, r) :: ps => do
      pure (i64 (.mov (.mem (atRsp (← c.varOff p))) (.reg (.low r .W64))) :: (← paramStores c ps))

/-- Zero every variable slot (locals that are not parameters start at 0). -/
def zeroSlots (c : Ctx) : Code :=
  movRaxImm 0 :: (List.range c.fi.slots.length).map fun i => storeRax (c.slotOff i)

/-- A function: grow the frame (the return address is already pushed),
zero the variable slots, store the parameters, run the body, return 0 if
it falls off the end. -/
def func (globalAddr : String → Option Nat) (arity : String → Option Nat) (name : String) (fn : Func) :
    CG Code := do
  let fi := FrameInfo.of fn
  if fi.overhead > guardSize then lift (throw s!"codegen: frame of {name} larger than the guard")
  if fn.params.length > 6 then lift (throw s!"codegen: {name} has more than six parameters")
  let c : Ctx := { fi, depth := 0, globalAddr, arity }
  let params ← lift (paramStores c (fn.params.zip argRegs))
  let body ← stmt c fn.body
  pure ([.label name] ++ grow (fi.overhead - 8) ++ zeroSlots c ++ params ++ body ++ [movRaxImm 0] ++ retSeq c)

/-- The label of the return address the environment pushes. -/
def envRet : Label := "__vcc_env_ret"

/-- External functions called by a statement, with their argument counts. -/
def stmtExts : Stmt → List (String × Nat)
  | .ext _ f args => [(f, args.length)]
  | .scope _ _ b | .loop _ b => stmtExts b
  | .seq s₁ s₂ | .ite _ s₁ s₂ => stmtExts s₁ ++ stmtExts s₂
  | _ => []

/-- The output: code, then one one-byte stub per external function and one
for the environment's return address, so that each has an address of its own. -/
structure Output where
  code : Code
  externs : List (String × Nat)
  frame : String → Nat

def compile (P : Prog) (globalAddr : String → Option Nat) : Except String Output := do
  let names := P.funcs.map (·.1)
  let exts := (P.funcs.map fun (_, fn) => stmtExts fn.body).flatten.eraseDups
  let extNames := exts.map (·.1)
  if extNames.eraseDups.length ≠ exts.length then throw "codegen: external function called with different argument counts"
  if !(names ++ extNames ++ [envRet]).Nodup then throw "codegen: function names clash"
  if (names ++ extNames).any (fun n => n.startsWith ".L" || n.startsWith "__vcc") then
    throw "codegen: reserved label prefix"
  let arity : String → Option Nat := fun f => (P.funcs.lookup f).map (·.params.length)
  let (code, _) ← (P.funcs.mapM fun (n, fn) => func globalAddr arity n fn).run 0
  let stub (l : Label) : Code := [.label l, .byteArray ⟨#[0xCC]⟩]
  pure { code := code.flatten ++ (extNames.map stub).flatten ++ stub envRet
         externs := exts
         frame := fun f => match P.funcs.lookup f with
           | some fn => (FrameInfo.of fn).overhead
           | none => 0 }

end VerifiedCC.Spike.Codegen
