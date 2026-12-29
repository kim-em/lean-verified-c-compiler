/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg

/-!
# The references of code

docs/design/OPT.md, section 2.1. The references a function's blocks
make (calls, symbols and slots named), which the contract's `refs` and
`imports` fields (`Proof/Opt/Pass.lean`) are stated over. They are on the
compiler's side of the import graph, so that a pass's code (the witness
plan, `Compile/Opt/Plan.lean`) can enumerate them without importing the
proofs, which import the schedule. The names stay in `Proof.Opt`, where
the contract states them.
-/

namespace VerifiedCC.Proof.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- A reference a unit's blocks make: a call, direct (`some f`) or
indirect (`none`), with its signature; a symbol named; a slot named,
with the function naming it. -/
inductive RefKey where
  | call (callee : Option SymRef) (sig : Sig)
  | sym (g : SymRef)
  | slot (fn : SymRef) (s : SlotId)
  deriving DecidableEq, Repr

/-- The references of an expression, its slots named by function `fn`. -/
def exprRefs (fn : SymRef) : {t : Sty} → Expr t → List RefKey
  | _, .temp _ => []
  | _, .const _ => []
  | _, .bin _ a b => exprRefs fn a ++ exprRefs fn b
  | _, .shift _ a n => exprRefs fn a ++ exprRefs fn n
  | _, .un _ a => exprRefs fn a
  | _, .cmp _ a b => exprRefs fn a ++ exprRefs fn b
  | _, .lnot a => exprRefs fn a
  | _, .conv a => exprRefs fn a
  | _, .sym g => [.sym g]
  | _, .slot s => [.slot fn s]
  | _, .null => []
  | _, .fconst _ => []
  | _, .fneg a => exprRefs fn a
  | _, .fcmp _ a b => exprRefs fn a ++ exprRefs fn b
  | _, .ftruth a => exprRefs fn a
  | _, .itof a => exprRefs fn a
  | _, .ftoi a => exprRefs fn a

/-- The references of an instruction. -/
def instrRefs (fn : SymRef) : Instr → List RefKey
  | .set _ e => exprRefs fn e
  | .load _ p _ _ => exprRefs fn p
  | .store p v _ => exprRefs fn p ++ exprRefs fn v
  | .init p v _ => exprRefs fn p ++ exprRefs fn v
  | .ptrAdd _ p k _ _ => exprRefs fn p ++ exprRefs fn k
  | .ptrCmp _ _ p q => exprRefs fn p ++ exprRefs fn q
  | .ptrDiff _ p q _ => exprRefs fn p ++ exprRefs fn q
  | .ptrToInt _ p => exprRefs fn p
  | .intToPtr _ e => exprRefs fn e
  | .ptrTruth _ p => exprRefs fn p
  | .copy d s _ _ | .vaCopy d s => exprRefs fn d ++ exprRefs fn s
  | .call _ (.direct f) sig args => .call (some f) sig :: args.flatMap fun a => exprRefs fn a.2
  | .call _ (.indirect p) sig args => .call none sig :: exprRefs fn p ++ args.flatMap fun a => exprRefs fn a.2
  | .farith _ _ a b => exprRefs fn a ++ exprRefs fn b
  | .fconv _ a => exprRefs fn a
  | .vload _ p _ _ => exprRefs fn p
  | .vstore p v _ => exprRefs fn p ++ exprRefs fn v
  | .ptrAddDyn _ p k _ st => exprRefs fn p ++ exprRefs fn k ++ exprRefs fn st
  | .ptrDiffDyn _ p q st => exprRefs fn p ++ exprRefs fn q ++ exprRefs fn st
  | .aload _ p _ _ _ => exprRefs fn p
  | .astore p v _ _ | .armw _ _ p v _ _ _ => exprRefs fn p ++ exprRefs fn v
  | .afence _ | .asfence _ => []
  | .vaStart p | .vaEnd p | .vaArg _ p _ => exprRefs fn p
  | .bfload _ p _ _ => exprRefs fn p
  | .bfstore p v _ _ _ => exprRefs fn p ++ exprRefs fn v

/-- The references of a block instruction: `alloc`, `free` and
`dynAlloc` name slots; `dynAlloc` and `alloca` their size's
references, and `dynAlloc` its dimensions'. -/
def instRefs (fn : SymRef) : Inst → List RefKey
  | .op i => instrRefs fn i
  | .alloc ss => ss.map (.slot fn)
  | .free ss => ss.map (.slot fn)
  | .dynAlloc s n dims => .slot fn s :: (exprRefs fn n ++ dims.flatMap (exprRefs fn))
  | .alloca _ n => exprRefs fn n
  | .callMem _ (.direct f) sig _ _ args => .call (some f) sig :: args.flatMap fun a => exprRefs fn a.2
  | .callMem _ (.indirect p) sig _ _ args => .call none sig :: exprRefs fn p ++ args.flatMap fun a => exprRefs fn a.2
  | .endFull => []

/-- The references of an edge's arguments. -/
def edgeRefs (fn : SymRef) (e : Edge) : List RefKey := e.args.flatMap fun a => exprRefs fn a.2

/-- The references of a terminator: return values, branch conditions,
edge arguments, and the slots a return frees first (milestone 9's
`first`, which orders the deaths). -/
def termRefs (fn : SymRef) : Term → List RefKey
  | .jump e => edgeRefs fn e
  | .branch c t f => exprRefs fn c ++ edgeRefs fn t ++ edgeRefs fn f
  | .ret (some v) first => exprRefs fn v.2 ++ first.map (.slot fn)
  | .ret none first => first.map (.slot fn)
  | .trap => []

/-- The references of a function's blocks. -/
def funcRefs (f : Func) : List RefKey :=
  f.blocks.flatMap fun lb => lb.2.body.flatMap (instRefs f.name) ++ termRefs f.name lb.2.term

end VerifiedCC.Proof.Opt
