/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr.Sem

/-!
# Constant folding (M1)

docs/design/OPT.md, sections 3.2 and 8 (PR 1c). A middle-end pass (the
first when it landed; since M3-c-3b after slot promotion): every integer operator whose operands are constants, after their
own folding, is replaced by the constant it evaluates to, where it
evaluates (`Expr.eval`). An operator with an undefined case on its
constant operands (signed overflow, a division by zero, a shift count
out of range) is left as it is, so the pass removes no undefined
behaviour: a folded expression has the input's value in every context
(`Proof/Opt/Fold.lean`, `eval_foldE`). Floating operations are not
folded (their operands' integer subexpressions are).

The pass rewrites expressions in place (`mapFunc`): instructions,
branch conditions, edge arguments and returned values. It keeps every
instruction's and terminator's constructor and destinations, every
block, label, edge and header, and the type of each replaced
expression, so it keeps every slot and type the code declares, and
every reference: an operand it folds away is a literal, which names
none (`fold_refs`). Its proof is a lockstep simulation of the
rewritten code against its input (`Proof/Opt/ExprMap.lean`), for any
rewriter that keeps every expression's value.

A function counts as changed when the rewritten function is smaller
(`funcSize`, the number of expression nodes): a fold always replaces an
operator and its operands by one constant, and nothing else changes, so
a function with a fold is smaller and one without is its input.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.C (intArith intUnary cmpNum)

/-! ## Rewriting the expressions of code

`k` rewrites an expression of each type. -/

section
variable (k : (t : Sty) → Expr t → Expr t)

def mapArgs (args : List AExpr) : List AExpr := args.map fun a => ⟨a.1, k a.1 a.2⟩

def mapCallee : Callee → Callee
  | .direct f => .direct f
  | .indirect p => .indirect (k _ p)

def mapInstr : Instr → Instr
  | .set x e => .set x (k _ e)
  | .load x p al ch => .load x (k _ p) al ch
  | .store p v al => .store (k _ p) (k _ v) al
  | .init p v al => .init (k _ p) (k _ v) al
  | .ptrAdd x p n sc wh => .ptrAdd x (k _ p) (k _ n) sc wh
  | .ptrCmp x op p q => .ptrCmp x op (k _ p) (k _ q)
  | .ptrDiff x p q sc => .ptrDiff x (k _ p) (k _ q) sc
  | .ptrToInt x p => .ptrToInt x (k _ p)
  | .intToPtr x e => .intToPtr x (k _ e)
  | .ptrTruth x p => .ptrTruth x (k _ p)
  | .copy d s n pad => .copy (k _ d) (k _ s) n pad
  | .vaCopy d s => .vaCopy (k _ d) (k _ s)
  | .call dst f sig args => .call dst (mapCallee k f) sig (mapArgs k args)
  | .farith x op a b => .farith x op (k _ a) (k _ b)
  | .fconv x a => .fconv x (k _ a)
  | .vload x p al ch => .vload x (k _ p) al ch
  | .vstore p v al => .vstore (k _ p) (k _ v) al
  | .ptrAddDyn x p n sub st => .ptrAddDyn x (k _ p) (k _ n) sub (k _ st)
  | .ptrDiffDyn x p q st => .ptrDiffDyn x (k _ p) (k _ q) (k _ st)
  | .aload x p al o lk => .aload x (k _ p) al o lk
  | .astore p v al o => .astore (k _ p) (k _ v) al o
  | .armw op x p v al o lk => .armw op x (k _ p) (k _ v) al o lk
  | .afence o => .afence o
  | .asfence o => .asfence o
  | .vaStart p => .vaStart (k _ p)
  | .vaEnd p => .vaEnd (k _ p)
  | .vaArg x p fn => .vaArg x (k _ p) fn
  | .bfload x p bf sz => .bfload x (k _ p) bf sz
  | .bfstore p v bf sz ini => .bfstore (k _ p) (k _ v) bf sz ini

def mapInst : Inst → Inst
  | .op i => .op (mapInstr k i)
  | .alloc ss => .alloc ss
  | .free ss => .free ss
  | .dynAlloc s n dims => .dynAlloc s (k _ n) (dims.map (k _))
  | .alloca x n => .alloca x (k _ n)
  -- Quake Q5 PR C2-low-2a: left alone (the pipeline refuses them).
  | .callMem dst f sig n al args => .callMem dst f sig n al args
  | .endFull => .endFull

def mapEdge (e : Edge) : Edge := { e with args := mapArgs k e.args }

def mapTerm : Term → Term
  | .jump e => .jump (mapEdge k e)
  | .branch c t f => .branch (k _ c) (mapEdge k t) (mapEdge k f)
  | .ret v first => .ret (v.map fun a => ⟨a.1, k a.1 a.2⟩) first
  | .trap => .trap

def mapBlock (b : Block) : Block := { b with body := b.body.map (mapInst k), term := mapTerm k b.term }

/-- **A function with its expressions rewritten by `k`**: the same
header, labels and block parameters, and the same instruction and
terminator constructors and edge targets, with `k` applied to each
expression. -/
def mapFunc (f : Func) : Func := { f with blocks := f.blocks.map fun lb => (lb.1, mapBlock k lb.2) }

end

/-! ## Folding -/

/-- The value of an integer constant (`none` for any other expression). -/
def lit : {t : Sty} → Expr t → Option Int
  | _, .const (s := s) v => some (constVal s v)
  | _, _ => none

/-- The constant `r` of type `.int w s` if `r` is a value of the type
(as every defined result of an operator on literals of its operand
types is), else `d`. -/
def mkConst (w : Bits) (s : Bool) (r : Int) (d : Expr (.int w s)) : Expr (.int w s) :=
  if constVal s (BitVec.ofInt w.n r) = r then .const (BitVec.ofInt w.n r) else d

/-- **Fold the constant subexpressions of an expression**, innermost
first: an integer operator whose folded operands are constants, and whose
value on them is defined, becomes that value. -/
def foldE : (t : Sty) → Expr t → Expr t
  | _, .bin (w := w) (s := s) op a b =>
    let a := foldE _ a
    let b := foldE _ b
    match lit a, lit b with
    | some x, some y =>
      match intArith op.op s w.n x y with
      | some r => mkConst w s r (.bin op a b)
      | none => .bin op a b
    | _, _ => .bin op a b
  | _, .shift (w := w) (s := s) op a n =>
    let a := foldE _ a
    let n := foldE _ n
    match lit a, lit n with
    | some x, some y =>
      match intArith op.op s w.n x y with
      | some r => mkConst w s r (.shift op a n)
      | none => .shift op a n
    | _, _ => .shift op a n
  | _, .un (w := w) (s := s) op a =>
    let a := foldE _ a
    match lit a with
    | some x =>
      match intUnary op.op s w.n x with
      | some r => mkConst w s r (.un op a)
      | none => .un op a
    | none => .un op a
  | _, .cmp op a b =>
    let a := foldE _ a
    let b := foldE _ b
    match lit a, lit b with
    | some x, some y => mkConst .b32 true (if cmpNum op.op x y then 1 else 0) (.cmp op a b)
    | _, _ => .cmp op a b
  | _, .lnot a =>
    let a := foldE _ a
    match lit a with
    | some x => mkConst .b32 true (if x = 0 then 1 else 0) (.lnot a)
    | none => .lnot a
  | _, .conv (w' := w') (s' := s') a =>
    let a := foldE _ a
    match lit a with
    | some x => mkConst w' s' (convTo w' s' x) (.conv a)
    | none => .conv a
  | _, .fneg a => .fneg (foldE _ a)
  | _, .fcmp op a b => .fcmp op (foldE _ a) (foldE _ b)
  | _, .ftruth a => .ftruth (foldE _ a)
  | _, .itof a => .itof (foldE _ a)
  | _, .ftoi a => .ftoi (foldE _ a)
  | _, .temp x => .temp x
  | _, .const v => .const v
  | _, .sym g => .sym g
  | _, .slot s => .slot s
  | _, .null => .null
  | _, .fconst b => .fconst b

/-! ## The size of code -/

/-- The number of nodes of an expression. -/
def exprSize : {t : Sty} → Expr t → Nat
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b | _, .fcmp _ a b => exprSize a + exprSize b + 1
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => exprSize a + 1
  | _, .temp _ | _, .const _ | _, .sym _ | _, .slot _ | _, .null | _, .fconst _ => 1

def argsSize (args : List AExpr) : Nat := (args.map fun a => exprSize a.2).sum

def instrSize : Instr → Nat
  | .set _ e | .load _ e _ _ | .ptrToInt _ e | .intToPtr _ e | .ptrTruth _ e | .fconv _ e | .vload _ e _ _ => exprSize e
  | .store p v _ | .init p v _ | .vstore p v _ => exprSize p + exprSize v
  | .ptrAdd _ p n _ _ => exprSize p + exprSize n
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ _ | .vaCopy p q | .farith _ _ p q => exprSize p + exprSize q
  | .call _ (.direct _) _ args => argsSize args
  | .call _ (.indirect p) _ args => exprSize p + argsSize args
  | .ptrAddDyn _ p n _ st => exprSize p + exprSize n + exprSize st
  | .ptrDiffDyn _ p q st => exprSize p + exprSize q + exprSize st
  | .aload _ p _ _ _ => exprSize p
  | .astore p v _ _ | .armw _ _ p v _ _ _ => exprSize p + exprSize v
  | .afence _ | .asfence _ => 0
  | .vaStart p | .vaEnd p | .vaArg _ p _ => exprSize p
  | .bfload _ p _ _ => exprSize p
  | .bfstore p v _ _ _ => exprSize p + exprSize v

def instSize : Inst → Nat
  | .op i => instrSize i
  | .alloc _ | .free _ => 0
  | .dynAlloc _ n dims => exprSize n + (dims.map exprSize).sum
  | .alloca _ n => exprSize n
  -- Undercounts `callMem`'s operands; this cancels in the before/after comparisons (both sides keep them).
  | .callMem .. | .endFull => 0

def termSize : Term → Nat
  | .jump e => argsSize e.args
  | .branch c t f => exprSize c + argsSize t.args + argsSize f.args
  | .ret (some v) _ => exprSize v.2
  | .ret none _ | .trap => 0

/-- The number of expression nodes of a function's blocks. -/
def funcSize (f : Func) : Nat := (f.blocks.map fun lb => (lb.2.body.map instSize).sum + termSize lb.2.term).sum

/-- **A function folded** (`foldE` on every expression of its blocks). -/
def foldFunc (f : Func) : Func := mapFunc foldE f

end VerifiedCC.Compile.Opt
