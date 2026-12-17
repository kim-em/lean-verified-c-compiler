/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Proof.CStep.Plug

/-!
# The progress invariant

The invariant of the reachable states of `C.openLTS` for units of the
first slice (`SInv`), from which `C.progress` follows:

* **expressions** (`GE`, on source expressions; `GR`, on runtime ones):
  every local named is bound in the activation, every global resolves,
  every node is one of the slice (`NodeInSlice`) or a call, and every
  operand, evaluated or not, is too; the current full expression has no
  call hole and each suspended one exactly one (`RExpr.holes`); a full
  expression whose value is used, not discarded, is not a designator
  (`NotLv`);
* **statements** (`GoodS`), **continuations** (`GoodK`) and **expression
  contexts** (`GoodC`): the typing facts of `Typed`, scoping (`scS`)
  with the names in scope `B`, block names fresh for `B`, and the globals
  used by the unit, and every `goto` names a label of the function body;
  each `endBlock` of a continuation binds its names to its blocks, and
  the outermost is the parameters' block (`GoodK` of `.stop` is false:
  a statement state reaches `.stop` only as the end of a `null` body,
  which `SInv` allows on its own), the base `keptPart` builds on;
* **activations** (`ActOK`): every bound local's block exists, with the
  size of the local's type; the activation runs a definition of its unit
  (`defn`), and distinct locals have distinct blocks (`inj`);
* **memory** (`CStep.MInv`) and **scopes** (`ScopesOK`): the blocks the
  activations will free are distinct, alive, and the units'.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

/-! ### Expressions -/

/-- A node the semantics has a rule for, or undefinedness for: one of the
slice (`NodeInSlice`, whose redexes are then `RedInSlice`), a call with
no floating argument or result (whose rules are `CallStep` and
`Step.callUB`), or `__builtin_trap()`
(`Step.trap`). -/
def NodeOK (T : Target) (n : ExprNode) (ty : QualType) : Prop :=
  NodeInSlice T n ty ∨
    (∃ f args fty, n = .call f args fty ∧ (∀ x ∈ args.toList, isFltTy x.ty.ty = false) ∧
      (∀ x ∈ args.toList, ∀ c, x.ty.ty ≠ .composite c) ∧ isFltTy fty.ret.ty = false) ∨
    ∃ nm fe, n = .builtin .trap ⟨[]⟩ nm fe

/-- The operands a sequenced operator evaluates after its first (for
pointer arithmetic on a pointer to a variable length array, the element
size, after both operands: `Red.vmStride`). -/
def seqRest : ExprNode → List Ast.Expr
  | .logAnd _ b | .logOr _ b | .comma _ b => [b]
  | .cond _ t e => [t, e]
  | .vmPtrAdd _ _ sz _ | .vmPtrDiff _ _ sz | .vmPtrCompoundAssign _ _ sz _ | .vmPtrIncDec _ _ _ sz => [sz]
  | .vlaBoundExpr _ _ r => [r]
  | _ => []

/-- A source expression every part of which has a rule: locals bound in
`a`, globals resolved in `a`'s unit, nodes `NodeOK`. -/
inductive GE (L : Linked) (a : Act) : Ast.Expr → Prop
  | localVar {x ty cat loc} : (a.locals x).isSome → GE L a (.mk (.var (.local x)) ty cat loc)
  | globalVar {s ty cat loc} : (L.resolve a.unit s).isSome → GE L a (.mk (.var (.global s)) ty cat loc)
  | intConst {v ty cat loc} : GE L a (.mk (.intConst v) ty cat loc)
  | sizeofType {t v ty cat loc} : GE L a (.mk (.sizeofType t v) ty cat loc)
  | alignofType {t v ty cat loc} : GE L a (.mk (.alignofType t v) ty cat loc)
  | node {n ty cat loc es} : kidsOf n = some es → NodeOK L.target n ty → (∀ e ∈ es, GE L a e) →
      (∀ e ∈ seqRest n, GE L a e) → GE L a (.mk n ty cat loc)

/-- A runtime expression every part of which has a rule. -/
inductive GR (L : Linked) (a : Act) : RExpr → Prop
  | src {e} : GE L a e → GR L a (.src e)
  | val {v fp} : GR L a (.val v fp)
  | loc {p fp} : GR L a (.loc p fp)
  | hole {fp} : GR L a (.hole fp)
  | op {n ty kids} : NodeOK L.target n ty → (∀ e ∈ seqRest n, GE L a e) → (∀ k ∈ kids, GR L a k) →
      (∀ nm fe, n = .builtin .trap ⟨[]⟩ nm fe → kids = []) → GR L a (.op n ty kids)
  /-- A sequenced operator's remaining operand; not a compound literal's
  store being evaluated (`Red.litPick`), whose literal has no rule here. -/
  | seqd {n ty fp r} : (∀ x st, n ≠ .compoundLit x st) → GR L a r → GR L a (.seqd n ty fp r)
  | pend {st r} : GR L a r → GR L a (.pend st r)

/-- A runtime expression that does not evaluate to a designator: not a
designator, a variable, an indirection, a member access or a compound
literal. -/
def NotLv : RExpr → Prop
  | .loc _ _ => False
  | .src (.mk (.var _) _ _ _) => False
  | .src (.mk (.stringLit _) _ _ _) => False
  | .src (.mk (.deref _ _) _ _ _) => False
  | .op (.deref _ _) _ _ => False
  | .src (.mk (.member _ _ _) _ _ _) => False
  | .op (.member _ _ _) _ _ => False
  | .src (.mk (.complexPart _ _) _ _ _) => False
  | .op (.complexPart _ _) _ _ => False
  | .src (.mk (.compoundLit _ _) _ _ _) => False
  | .op (.compoundLit _ _) _ _ => False
  | .pend _ e => NotLv e
  | .seqd (.compoundLit _ _) _ _ _ => False
  -- A type name's bound before its `rest`, which may be an lvalue
  -- (`Red.vlaBoundLoc`; outside the slice, `slice.vla`).
  | .src (.mk (.vlaBoundExpr ..) _ _ _) => False
  | .op (.vlaBoundExpr ..) _ _ => False
  | .seqd (.vlaBoundExpr ..) _ _ _ => False
  | _ => True

/-! ### Statements, continuations and expression contexts -/

/-- The typing context of `Typed` for the activation's function in
unit `P`. -/
def ctxOf (P : Program) (a : Act) : Typed.Ctx :=
  { P, vars := a.body.params.toList.map (·.var) ++ a.body.locals.toList }

/-- The globals an initialisation step uses. -/
def stepRefs : InitStep → List String
  | .store _ e => exprRefs e
  | _ => []

/-- A statement of the activation `a` (of a function of unit `P`) with
the names `B` in scope. -/
def GoodS (P : Program) (a : Act) (B : List String) (s : Stmt) : Prop :=
  Typed.stmt (ctxOf P a) a.fn.type.ret s = true ∧ scS B s = true ∧ (∀ x ∈ Typed.blockVars s, x ∉ B) ∧
    (Typed.blockVars s).Nodup ∧ (∀ r ∈ stmtRefs s, r ∈ usedSyms P) ∧
    ∀ l ∈ Typed.gotoNames s, l ∈ Typed.labelNames a.body.body

/-- An initialisation step of an object of type `ty`. -/
def GoodStep (P : Program) (a : Act) (B : List String) (ty : QualType) (st : InitStep) : Prop :=
  Typed.initStep (ctxOf P a) ty st = true ∧ scStep B st = true ∧ ∀ r ∈ stepRefs st, r ∈ usedSyms P

/-- A continuation of the activation `a`, with the names `B` in scope at
its top. -/
def GoodK (P : Program) (a : Act) : List String → Cont → Prop
  | _, .stop => False
  | B, .seq rest k => (∀ s ∈ rest, GoodS P a B s) ∧ GoodK P a B k
  | B, .endBlock bs k => ∃ xs B', B = xs ++ B' ∧ (∀ x ∈ xs, ∃ b ∈ bs, a.locals x = some b) ∧
      ((k = .stop ∧ xs = a.body.params.toList.map (·.var.name) ∧ B' = [] ∧
          ∀ b ∈ bs, ∃ x ∈ xs, a.locals x = some b) ∨ GoodK P a B' k)
  | B, .loopWhile c body k => GoodS P a B (.while c body) ∧ GoodK P a B k
  | B, .initRest b ty steps k => (∀ st ∈ steps, GoodStep P a B ty st) ∧
      (∃ x lv, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧ lv.type = ty) ∧ GoodK P a B k
  | B, .loopDo body c k => GoodS P a B (.doWhile body c) ∧ GoodK P a B k
  | B, .loopFor cond step body i k => GoodS P a B (.for cond step body i) ∧ GoodK P a B k
  | B, .endSwitch k => GoodK P a B k
  | _, .stmtExpr .. => False

/-- An expression context of the activation `a`. -/
def GoodC (L : Linked) (P : Program) (a : Act) (B : List String) : ExprCont → Prop
  | .discard | .ret => True
  | .ite t e => GoodS P a B t ∧ GoodS P a B e
  | .whileCond c body => GoodS P a B (.while c body)
  | .init _ _ ty => (accessOf L.target ty).isSome ∧ ty.quals.volatile = false
  | .doCond body c => GoodS P a B (.doWhile body c)
  | .forCond cond step body i | .forStep cond step body i => GoodS P a B (.for cond step body i)
  | .switchCond body => GoodS P a B body
  | .stmtVal => False
  | .asmOp .. => False
  | .initBF .. => False
  -- Variable length arrays are outside the slice: no such context arises.
  | .vlaBound .. | .vlaAlloc .. => False

/-! ### Activations, frames and scopes -/

/-- The objects of the activation's function have sizes, and every local
the activation binds has a block of its type's size. -/
structure ActOK (L : Linked) (a : Act) (m : Mem) : Prop where
  sizes : ∀ v ∈ a.body.params.toList.map (·.var) ++ a.body.locals.toList,
    (objSize L.target (L.comps a.unit) v.type.ty).isSome
  bound : ∀ x b, a.locals x = some b → ∃ lv blk, a.localVar x = some lv ∧ m.blocks b = some blk ∧
    objSize L.target (L.comps a.unit) lv.type.ty = some blk.size
  /-- It runs a definition of the units. -/
  defn : ∃ sym, L.funDefIn a.unit sym = some (a.fn, a.body)
  /-- Distinct locals have distinct blocks. -/
  inj : ∀ x y b, a.locals x = some b → a.locals y = some b → x = y

/-- A suspended full expression, with one call hole. -/
def SuspOK (L : Linked) (m : Mem) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) : Prop :=
  ActOK L a m ∧ ∃ P B, L.units[a.unit]? = some P ∧ GR L a e ∧ e.holes = 1 ∧ (c = .discard ∨ NotLv e) ∧
    GoodC L P a B c ∧ GoodK P a B k

def FrameOK (L : Linked) (m : Mem) : Frame → Prop
  | .internal e c k a => SuspOK L m e c k a
  | .pending _ _ _ _ e c k a => SuspOK L m e c k a
  | .asm .. => False

/-- The blocks a suspended activation frees when it returns. -/
def Frame.scopes : Frame → List BlockId
  | .internal _ _ k _ | .pending _ _ _ _ _ _ k _ => k.scopes
  | .asm _ _ _ _ _ k _ => k.scopes

def stkScopes (stk : List Frame) : List BlockId := stk.flatMap Frame.scopes

/-- The blocks of scopes not yet left are distinct, alive, and the
units'. -/
def ScopesOK (m : Mem) (bs : List BlockId) : Prop :=
  bs.Nodup ∧ ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit

/-- The memory, scopes and suspended frames of a state. -/
def MemOK (L : Linked) (m : Mem) (cur : List BlockId) (stk : List Frame) : Prop :=
  MInv m ∧ ScopesOK m (cur ++ stkScopes stk) ∧ ∀ f ∈ stk, FrameOK L m f

/-! ### The invariant -/

/-- **The progress invariant.** -/
def SInv (L : Linked) : State → Prop
  | .stmt s k a stk m => MemOK L m k.scopes stk ∧ ActOK L a m ∧
      ∃ P B, L.units[a.unit]? = some P ∧ GoodS P a B s ∧ (GoodK P a B k ∨ (k = .stop ∧ s = .null))
  | .expr e c k a stk m => MemOK L m k.scopes stk ∧ ActOK L a m ∧
      ∃ P B, L.units[a.unit]? = some P ∧ GR L a e ∧ e.holes = 0 ∧ (c = .discard ∨ NotLv e) ∧
        GoodC L P a B c ∧ GoodK P a B k
  | .ret _ k a stk m => MemOK L m k.scopes stk ∧ isFltTy a.fn.type.ret.ty = false ∧ ∀ c, a.fn.type.ret.ty ≠ .composite c
  | .wait stk m => MemOK L m [] stk
  | .wrong | .envWrong | .halted | .trapped => True
  | .emit _ s => SInv L s

/-- The units: in the first slice, with the typing facts of `Typed` and
the scoping of `Scoped`, for the target of the slice. -/
structure Units (L : Linked) : Prop where
  target : L.target = Target.x86_64_linux
  typed : ∀ P ∈ L.units, Typed P
  scope : ∀ P ∈ L.units, Scoped P

end VerifiedCC.Proof.Progress
