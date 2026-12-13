/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Expr
import VerifiedCC.Sem.Behaviour

/-!
# Statements, calls, and the open semantics

The step relation of linked translation units interacting with an
environment (PLAN.md, *Open semantics*; docs/C-SEMANTICS.md), as a
labelled transition system in the sense of `VerifiedCC.Sem`:

* statements run with an explicit continuation (`Cont`), which records
  the remaining statements of each block, the blocks whose lifetimes end
  on leaving it, and the enclosing loops;
* a full expression is evaluated by `Red` steps at any evaluable
  position (`Plug`), and its value is then used as its context
  (`ExprCont`) says;
* a call to a function defined by one of the units suspends the caller's
  expression (with a `hole` for the result) and runs the callee; a call to
  a function of the environment is an `extCall` event, after which the
  environment has control (`State.wait`) until it returns (`extRet`),
  calls back (`callIn`), or terminates the process;
* while it has control, the environment may call any function shared
  with it, and read, write, allocate and free memory as `EnvOps` allows;
  external contracts (`EnvSpec`) restrict its responses to each external
  call. Breaking a contract leads to `envWrong` (`Sem.Beh.envBad`), not to
  undefined behaviour.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Sem

/-- What to do with the value of a full expression (C11 6.8p4: the end
of a full expression is a sequence point; its footprint is dropped). -/
inductive ExprCont where
  /-- An expression statement: discard the value (C11 6.8.3p2). -/
  | discard
  /-- The controlling expression of `if (c) t else e` (C11 6.8.4.1). -/
  | ite (t e : Stmt)
  /-- The controlling expression of `while (c) body` (C11 6.8.5.1). -/
  | whileCond (c : Ast.Expr) (body : Stmt)
  /-- The controlling expression of `do body while (c)` (C11 6.8.5.2). -/
  | doCond (body : Stmt) (c : Ast.Expr)
  /-- The controlling expression of `for (; cond; step) body` (C11 6.8.5.3). -/
  | forCond (cond step : Option Ast.Expr) (body : Stmt)
  /-- The step expression of a `for`, evaluated as a void expression. -/
  | forStep (cond step : Option Ast.Expr) (body : Stmt)
  /-- The value of `return e` (C11 6.8.6.4). -/
  | ret
  /-- An initialiser of the subobject at offset `off`, of type `ty`, of
  the automatic object `b` (C11 6.7.9p11, 6.8p3). -/
  | init (b : BlockId) (off : Nat) (ty : QualType)

/-- Statement continuations, within one activation. -/
inductive Cont where
  /-- The end of the function body. -/
  | stop
  /-- The remaining statements of a compound statement. -/
  | seq (rest : List Stmt) (k : Cont)
  /-- Leaving a block ends the lifetimes of its automatic objects (C11
  6.2.4p6), by any exit. -/
  | endBlock (bs : List BlockId) (k : Cont)
  /-- After the body of `while (c) body`. -/
  | loopWhile (c : Ast.Expr) (body : Stmt) (k : Cont)
  /-- After the body of `do body while (c)`. -/
  | loopDo (body : Stmt) (c : Ast.Expr) (k : Cont)
  /-- After the body of `for (; cond; step) body`. -/
  | loopFor (cond step : Option Ast.Expr) (body : Stmt) (k : Cont)
  /-- The remaining initialisation steps of the automatic object `b` of
  type `ty` (the frontend's `InitStep`s, of disjoint subobjects, taken in
  any order). -/
  | initRest (b : BlockId) (ty : QualType) (steps : List InitStep) (k : Cont)

/-- The blocks whose lifetimes end when the activation returns. -/
def Cont.scopes : Cont → List BlockId
  | .stop => []
  | .seq _ k | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ k | .initRest _ _ _ k => k.scopes
  | .endBlock bs k => bs ++ k.scopes

/-- `break` (C11 6.8.6.3): the blocks it leaves, and the continuation
after the innermost loop. -/
def Cont.breakOut : Cont → Option (List BlockId × Cont)
  | .stop => none
  | .seq _ k | .initRest _ _ _ k => k.breakOut
  | .endBlock bs k => k.breakOut.map fun (bs', k') => (bs ++ bs', k')
  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ k => some ([], k)

/-- `continue` (C11 6.8.6.2): the blocks it leaves, and the innermost
loop's continuation, as at the end of its body. -/
def Cont.continueAt : Cont → Option (List BlockId × Cont)
  | .stop => none
  | .seq _ k | .initRest _ _ _ k => k.continueAt
  | .endBlock bs k => k.continueAt.map fun (bs', k') => (bs ++ bs', k')
  | k@(.loopWhile ..) | k@(.loopDo ..) | k@(.loopFor ..) => some ([], k)

/-- The offset and type of the subobject at `path` of an object of type
`ty`. In the slice the only subobjects are the elements of a
one-dimensional array (C11 6.2.5p20, 6.5.2.1p2). -/
def subobject (T : Target) : QualType → List SubobjectStep → Option (Nat × QualType)
  | ty, [] => some (0, ty)
  | .mk (.array q (.fixed n)) _ _, [.element i] =>
      if i < n then (scalarSize T q.ty).map fun sz => (i * sz, q) else none
  | _, _ => none

/-- Call-stack frames. -/
inductive Frame where
  /-- A caller of the units, suspended in its full expression `e` (with a
  `hole` for the callee's value). -/
  | internal (e : RExpr) (c : ExprCont) (k : Cont) (a : Act)
  /-- An external call to `f` in progress, with its arguments, what has
  happened during it so far (for its contract), its return type, and the
  suspended caller. -/
  | pending (f : String) (args : List AbiVal) (hist : List Event) (ret : QualType)
      (e : RExpr) (c : ExprCont) (k : Cont) (a : Act)

inductive State where
  /-- Executing statement `s`. -/
  | stmt (s : Stmt) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- Evaluating a full expression. -/
  | expr (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- The activation returns `v`; the blocks of `k` are still alive. -/
  | ret (v : Val) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
  /-- The environment has control. -/
  | wait (stk : List Frame) (m : Mem)
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract. -/
  | envWrong
  /-- The process has terminated (`exit`, `abort`). -/
  | halted

/-- Record an event in the history of the innermost pending external
call, if any (for its contract). -/
def recordEv : List Frame → Event → List Frame
  | .pending f args hist rt e c k a :: stk, ev => .pending f args (hist ++ [ev]) rt e c k a :: stk
  | stk, _ => stk

/-- The response `ev` is allowed by the contract of the innermost
pending external call (any response is, when none is pending). -/
def ContractOK (E : EnvSpec) : List Frame → Event → Prop
  | .pending f args hist _ _ _ _ _ :: _, ev => (E.contract f).allowed args hist ev
  | _, _ => True

/-- The type `void`. -/
def isVoid : CType → Bool
  | .void => true
  | _ => false

/-- A value that may be passed to a function or returned from one: not
indeterminate, and, for a pointer, not to an object whose lifetime has
ended (C11 6.2.4p2 makes its value indeterminate). Passing any other is
undefined, an explicit restriction applied alike to internal calls and
returns and to the environment boundary (`ToAbi`; docs/C-SEMANTICS.md,
*Restrictions*). -/
def Passable (m : Mem) : Val → Prop
  | .ptr p => m.LivePtr (m.norm p)
  | v => ¬ v.Indet

/-- The values of evaluated operands, with their footprints. -/
def valsOf : List RExpr → Option (List Val × List Footprint)
  | [] => some ([], [])
  | .val v fp :: ks => (valsOf ks).map fun (vs, fps) => (v :: vs, fp :: fps)
  | _ => none

section Semantics

variable (L : Linked) (E : EnvSpec)

/-- Allocate the automatic objects `xs` of a block (C11 6.2.4p6: each
entry creates new instances, with indeterminate values, 6.7.9p10). An
object that no placement can hold is undefined, as an explicit
restriction of the supported domain ("object too large to place", the
spike's rule). -/
inductive AllocLocals : Act → Mem → List String → Act → Mem → List BlockId → Prop
  | nil {a m} : AllocLocals a m [] a m []
  | cons {a m x xs lv n a' m' bs} : a.localVar x = some lv → sizeOf L.target lv.type.ty = some n →
      (∃ pl, Mem.Consistent (m.alloc n lv.align).1 pl) →
      AllocLocals (a.bind x (m.alloc n lv.align).2) (m.alloc n lv.align).1 xs a' m' bs →
      AllocLocals a m (x :: xs) a' m' ((m.alloc n lv.align).2 :: bs)

/-- Allocate the parameters of a function and store the arguments in
them (C11 6.9.1p10: each parameter is an automatic object, assigned the
value of its argument on entry). -/
inductive BindParams : Act → Mem → List Param → List Val → Act → Mem → List BlockId → Prop
  | nil {a m} : BindParams a m [] [] a m []
  | cons {a m p ps v vs n c al m₂ a' m' bs} : sizeOf L.target p.var.type.ty = some n →
      accessOf L.target p.var.type = some (c, al) → (∃ pl, Mem.Consistent (m.alloc n p.var.align).1 pl) →
      (m.alloc n p.var.align).1.Store c al (.blk (m.alloc n p.var.align).2 0) v (m.alloc n p.var.align).2 0 m₂ →
      BindParams (a.bind p.var.name (m.alloc n p.var.align).2) m₂ ps vs a' m' bs →
      BindParams a m (p :: ps) (v :: vs) a' m' ((m.alloc n p.var.align).2 :: bs)

/-- The activation of a definition, before its parameters are bound. -/
def Act.start (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Act :=
  { unit := u, fn := d, body, locals := fun _ => none }

/-- A value returned to the environment, as an ABI value (`none` for a
`void` function). A non-`void` function that reached its closing `}`
returns no value (`.void`, `Step.nullStop`): the environment receives
bits of the right width that mean nothing, any of them (C11 6.9.1p12:
only a use of the value by the caller is undefined). -/
inductive ToAbiRet : Mem → CType → Val → Mem → Option AbiVal → Prop
  | void {m v} : ToAbiRet m .void v m none
  | val {m t v m' a} : ToAbi L.target m t v m' a → ToAbiRet m t v m' (some a)
  | missing {m t w} {a : BitVec w} : isVoid t = false → abiWidth L.target t = some w →
      ToAbiRet m t .void m (some (.mk w a))

/-- The value an external function returns, as a unit value. -/
inductive OfAbiRet : Mem → CType → Option AbiVal → Mem → Val → Prop
  | void {m} : OfAbiRet m .void none m .void
  | val {m t a m' v} : OfAbi L.target m t a m' v → OfAbiRet m t (some a) m' v

/-- A call from unit `u` through the function type `fty`, with arguments
of types `argTys` and values `vs`, to a function the environment defines,
of type `t` as unit `u'` (or, for a contract, `u`) declares it: the types are compatible (C11 6.5.2.2p9), and if `t` has a
prototype, the arguments agree with its parameters (6.5.2.2p6; implied
when `fty` has one too). -/
def ExtTypeOK (L : Linked) (u u' : Nat) (fty : FunType) (argTys : List CType) (vs : List Val) (t : FunType) :
    Prop :=
  L.CompatTy u' u (.function t) (.function fty) ∧
    (t.prototyped = true → ArgsOK L.target false t.variadic argTys (t.params.map (·.ty)) vs)

/-- A call node at an evaluable position of `e`, every operand
evaluated, and the callee resolved: a step into a function of the units,
or an external call. -/
inductive CallStep : RExpr → ExprCont → Cont → Act → List Frame → Mem → Option Event → State → Prop
  /-- A call to a function defined by one of the units (C11 6.5.2.2p4–10):
  the arguments are already converted to the parameter types (or, for a
  call without a prototype, promoted); the call's function type must be
  compatible with the definition's (6.5.2.2p9, `Linked.CompatTy`), and the
  arguments must agree with the parameters as the definition receives
  them (6.5.2.2p6, `ArgsOK`); the callee's parameters are allocated and
  assigned. Passing an indeterminate value, or a pointer to an object
  whose lifetime has ended, is undefined (`Passable`, an explicit
  restriction: docs/C-SEMANTICS.md, *Restrictions*). -/
  | internal {e c k a stk m fn args fty ty kids e' p vs fps b blk u sym d body a' m' bs} :
      Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      L.funDefIn u sym = some (d, body) → L.CompatTy u a.unit (.function d.type) (.function fty) →
      ArgsOK L.target (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty)) vs →
      (∀ v ∈ vs, Passable m v) →
      BindParams L (Act.start u d body) m body.params.toList vs a' m' bs →
      CallStep e c k a stk m none (.stmt body.body (.endBlock bs .stop) a' (.internal e' c k a :: stk) m')
  /-- A call to a function of the environment: the call's function type
  must be compatible with the function's type, which is compatible with
  every declaration of it (6.5.2.2p9, 6.2.7p2): with each declaration in
  the units and the type its contract gives, if any (`ExtTypeOK`); the
  precondition of its contract must hold (otherwise undefined); the
  arguments become ABI values (exposing the blocks of pointers),
  everything reachable from them is shared (`ExposeClosure`), and the
  environment has control. -/
  | external {e c k a stk m fn args fty ty kids e' p vs fps b blk sym m₁ abis m₂} :
      Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      (∀ d ∈ L.funDecls ⟨none, sym⟩, ExtTypeOK L a.unit d.1 fty (args.toList.map (·.ty.ty)) vs d.2.type) →
      (∀ t, (E.contract sym).type = some t → ExtTypeOK L a.unit a.unit fty (args.toList.map (·.ty.ty)) vs t) →
      (E.contract sym).pre vs m →
      ToAbiList L.target m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ →
      CallStep e c k a stk m (some (.extCall sym abis)) (.wait (.pending sym abis [] fty.ret e' c k a :: stk) m₂)

/-- The function `f` that the environment may call: a live function
block of the units, shared with the environment (exported, or its
address escaped), with a prototyped, non-variadic definition. -/
def CallInTarget (m : Mem) (f : String) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : Prop :=
  ∃ b blk, m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.kind = .function (some u) f ∧
    L.funDefIn u f = some (d, body) ∧ d.type.prototyped ∧ d.type.variadic = false

/-- The environment broke its contract with event `ev`. -/
def EnvViolation (stk : List Frame) (m : Mem) : Event → Prop
  | .extRet r ops => (∀ f args hist rt e c k a stk', stk ≠ .pending f args hist rt e c k a :: stk') ∨
      m.EnvBadOps ops ∨ ¬ ContractOK E stk (.extRet r ops) ∨
      ∃ f args hist rt e c k a stk' m₁, stk = .pending f args hist rt e c k a :: stk' ∧ m.EnvOps ops m₁ ∧
        ¬ ∃ m₂ v, OfAbiRet L m₁ rt.ty r m₂ v
  | .callIn f args ops => m.EnvBadOps ops ∨ ¬ ContractOK E stk (.callIn f args ops) ∨
      (¬ ∃ u d body, CallInTarget L m f u d body) ∨
      ∃ u d body m₁, CallInTarget L m f u d body ∧ m.EnvOps ops m₁ ∧
        ¬ ∃ m₂ vs, OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs
  | ev@(.exit _) | ev@.abort => ¬ ContractOK E stk ev
  | _ => False

/-- The step relation. -/
inductive Step : State → Option Event → State → Prop
  -- Statements.
  | nullSeq {s rest k a stk m} : Step (.stmt .null (.seq (s :: rest) k) a stk m) none (.stmt s (.seq rest k) a stk m)
  | nullSeqEnd {k a stk m} : Step (.stmt .null (.seq [] k) a stk m) none (.stmt .null k a stk m)
  | nullEnd {bs k a stk m} : Step (.stmt .null (.endBlock bs k) a stk m) none (.stmt .null k a stk (m.freeAll bs))
  | nullWhile {c body k a stk m} : Step (.stmt .null (.loopWhile c body k) a stk m) none
      (.stmt (.while c body) k a stk m)
  | nullDo {body c k a stk m} : Step (.stmt .null (.loopDo body c k) a stk m) none
      (.expr (.src c) (.doCond body c) k a stk m)
  | nullForStep {cond e body k a stk m} : Step (.stmt .null (.loopFor cond (some e) body k) a stk m) none
      (.expr (.src e) (.forStep cond (some e) body) k a stk m)
  | nullFor {cond body k a stk m} : Step (.stmt .null (.loopFor cond none body k) a stk m) none
      (.stmt (.for cond none body) k a stk m)
  /-- Reaching the `}` that ends a function returns (C11 6.9.1p12) no
  value (`.void`), also from a non-`void` function: the call is defined,
  and only a use of its value by the caller is undefined, as any use of
  `.void` other than discarding it is (no rule converts, stores, tests,
  passes or returns it). (`main` is given an explicit `return 0` by the
  frontend, 5.1.2.2.3.) -/
  | nullStop {a stk m} : Step (.stmt .null .stop a stk m) none (.ret .void .stop a stk m)
  | exprS {e k a stk m} : Step (.stmt (.expr e) k a stk m) none (.expr (.src e) .discard k a stk m)
  /-- Entering a block allocates its automatic objects (C11 6.2.4p6). -/
  | block {xs body k a stk m a' m' bs} : AllocLocals L a m xs.toList a' m' bs →
      Step (.stmt (.block xs body) k a stk m) none (.stmt .null (.seq body.toList (.endBlock bs k)) a' stk m')
  /-- A block whose objects cannot be placed (explicit restriction). -/
  | blockUB {xs body k a stk m} :
      (∀ x ∈ xs.toList, ∃ lv, a.localVar x = some lv ∧ (sizeOf L.target lv.type.ty).isSome) →
      (¬ ∃ a' m' bs, AllocLocals L a m xs.toList a' m' bs) → Step (.stmt (.block xs body) k a stk m) none .wrong
  /-- The initialisation of an automatic object at its declaration (C11
  6.8p3, 6.7.9): its steps, which initialise disjoint subobjects. The
  evaluations of an initialiser list are indeterminately sequenced
  (6.7.9p23), so the steps are taken in any order, each value stored into
  its own subobject (`initStore`, `initZero`). -/
  | initS {x steps k a stk m b lv} : a.locals x = some b → a.localVar x = some lv →
      Step (.stmt (.init x steps) k a stk m) none (.stmt .null (.initRest b lv.type steps.toList k) a stk m)
  | initNil {b ty k a stk m} : Step (.stmt .null (.initRest b ty [] k) a stk m) none (.stmt .null k a stk m)
  /-- Evaluate any remaining initialiser, then store its value into its
  subobject. -/
  | initStore {b ty steps i path e k a stk m off sty} : steps[i]? = some (.store path e) →
      subobject L.target ty path.toList = some (off, sty) →
      Step (.stmt .null (.initRest b ty steps k) a stk m) none
        (.expr (.src e) (.init b off sty) (.initRest b ty (steps.eraseIdx i) k) a stk m)
  /-- Zero initialisation of a subobject (C11 6.7.9p10): every byte
  zero, which is arithmetic zero and, on this target, the null pointer
  (psABI: the null pointer is all zero bits). -/
  | initZero {b ty steps i path k a stk m off sty n blk} : steps[i]? = some (.zero path) →
      subobject L.target ty path.toList = some (off, sty) →
      sizeOf L.target sty.ty = some n → m.blocks b = some blk → blk.alive → off + n ≤ blk.size →
      Step (.stmt .null (.initRest b ty steps k) a stk m) none
        (.stmt .null (.initRest b ty (steps.eraseIdx i) k) a stk
          (m.update b (Mem.setBytes blk off (List.replicate n (.int 0)))))
  | iteS {c t e k a stk m} : Step (.stmt (.ite c t e) k a stk m) none (.expr (.src c) (.ite t e) k a stk m)
  | whileS {c body k a stk m} : Step (.stmt (.while c body) k a stk m) none
      (.expr (.src c) (.whileCond c body) k a stk m)
  | doS {body c k a stk m} : Step (.stmt (.doWhile body c) k a stk m) none (.stmt body (.loopDo body c k) a stk m)
  | forS {c step body k a stk m} : Step (.stmt (.for (some c) step body) k a stk m) none
      (.expr (.src c) (.forCond (some c) step body) k a stk m)
  /-- An omitted condition of a `for` is a nonzero constant (C11 6.8.5.3p2). -/
  | forNone {step body k a stk m} : Step (.stmt (.for none step body) k a stk m) none
      (.stmt body (.loopFor none step body k) a stk m)
  | breakS {k a stk m bs k'} : k.breakOut = some (bs, k') →
      Step (.stmt .break k a stk m) none (.stmt .null k' a stk (m.freeAll bs))
  | continueS {k a stk m bs k'} : k.continueAt = some (bs, k') →
      Step (.stmt .continue k a stk m) none (.stmt .null k' a stk (m.freeAll bs))
  | retNone {k a stk m} : Step (.stmt (.ret none) k a stk m) none (.ret .void k a stk m)
  | retSome {e k a stk m} : Step (.stmt (.ret (some e)) k a stk m) none (.expr (.src e) .ret k a stk m)
  -- Expressions.
  /-- One redex step, at any evaluable position. -/
  | exprStep {e r r' e' c k a stk m m'} : Plug e r r' e' → Red ⟨L, a⟩ r m r' m' →
      Step (.expr e c k a stk m) none (.expr e' c k a stk m')
  /-- A redex of the slice with no step is undefined (see each `Red` rule). -/
  | exprUB {e r r' e' c k a stk m} : Plug e r r' e' → RedInSlice L.target r →
      (¬ ∃ r'' m', Red ⟨L, a⟩ r m r'' m') → Step (.expr e c k a stk m) none .wrong
  | call {e c k a stk m l s} : CallStep L E e c k a stk m l s → Step (.expr e c k a stk m) l s
  /-- A call whose operands are evaluated but which cannot be made is
  undefined: the callee is not a live function (C11 6.5.2.2p1, 6.3.2.3p8),
  its type is not compatible with the function's or the arguments do not
  agree with the parameters (6.5.2.2p6, p9), an argument is indeterminate
  or a dangling pointer (explicit restriction), the contract's
  precondition fails (the library's clause), or the parameters cannot be
  placed (explicit restriction). -/
  | callUB {e fn args fty ty kids r' e' c k a stk m} : Plug e (.op (.call fn args fty) ty kids) r' e' →
      (∀ k ∈ kids, k.done.isSome) → (¬ ∃ l s, CallStep L E e c k a stk m l s) →
      Step (.expr e c k a stk m) none .wrong
  -- Full expressions.
  | discardV {v fp k a stk m} : Step (.expr (.val v fp) .discard k a stk m) none (.stmt .null k a stk m)
  | discardL {p fp k a stk m} : Step (.expr (.loc p fp) .discard k a stk m) none (.stmt .null k a stk m)
  | iteV {v fp t e k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.ite t e) k a stk m) none (.stmt (if b then t else e) k a stk m)
  | whileV {v fp c body k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.whileCond c body) k a stk m) none
        (if b then .stmt body (.loopWhile c body k) a stk m else .stmt .null k a stk m)
  | doV {v fp body c k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.doCond body c) k a stk m) none
        (if b then .stmt (.doWhile body c) k a stk m else .stmt .null k a stk m)
  | forV {v fp cond step body k a stk m b} : truth m v = some b →
      Step (.expr (.val v fp) (.forCond cond step body) k a stk m) none
        (if b then .stmt body (.loopFor cond step body k) a stk m else .stmt .null k a stk m)
  | forStepV {v fp cond step body k a stk m} :
      Step (.expr (.val v fp) (.forStep cond step body) k a stk m) none (.stmt (.for cond step body) k a stk m)
  /-- Branching on an indeterminate value, or on a pointer to a dead
  object (C11 6.2.4p2), is undefined. -/
  | condUB {v fp c k a stk m} :
      ((∃ t e, c = .ite t e) ∨ (∃ c' b, c = .whileCond c' b) ∨ (∃ b c', c = .doCond b c') ∨
        ∃ x y z, c = .forCond x y z) → truth m v = none →
      Step (.expr (.val v fp) c k a stk m) none .wrong
  /-- `return e` (C11 6.8.6.4). Returning the missing value of a call
  that reached the `}` of a non-`void` function uses it (6.9.1p12), so
  it is undefined (`retMissingUB`). -/
  | retV {v fp k a stk m} : (v = .void → isVoid a.fn.type.ret.ty = true) →
      Step (.expr (.val v fp) .ret k a stk m) none (.ret v k a stk m)
  | retMissingUB {fp k a stk m} : isVoid a.fn.type.ret.ty = false →
      Step (.expr (.val .void fp) .ret k a stk m) none .wrong
  | initV {v fp b off ty k a stk m c al m'} : accessOf L.target ty = some (c, al) →
      m.Store c al (.blk b off) v b off m' →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none (.stmt .null k a stk m')
  /-- An initialiser whose value cannot be stored is undefined (the
  missing value of a call, 6.9.1p12; the cases of `Mem.Store`). -/
  | initUB {v fp b off ty k a stk m c al} : accessOf L.target ty = some (c, al) →
      (¬ ∃ m', m.Store c al (.blk b off) v b off m') →
      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong
  -- Returns.
  /-- Returning into a caller of the units: the value is checked while
  the activation's objects are alive (`Passable`), then they die (a
  pointer to one of them is now dangling, C11 6.2.4p2), and the value
  fills the caller's hole. The call's operands were evaluated before the
  sequence point before the call (6.5.2.2p10), so their accesses are
  settled. -/
  | retInternal {v k a e c k' a' stk m fp e'} : Passable m v → Plug e (.hole fp) (.val v fp.settle) e' →
      Step (.ret v k a (.internal e c k' a' :: stk) m) none (.expr e' c k' a' stk (m.freeAll k.scopes))
  /-- Returning an indeterminate value, or a pointer to an object whose
  lifetime had already ended, into the units is undefined (explicit
  restriction, as for arguments). -/
  | retIndetUB {v k a e c k' a' stk m} : ¬ Passable m v →
      Step (.ret v k a (.internal e c k' a' :: stk) m) none .wrong
  /-- Returning to the environment: the value becomes an ABI value while
  the activation's objects are alive, then they die, and what the
  environment can reach is shared (the spike's `retTop` and `retOut`). -/
  | retOut {v k a stk m m₁ r m₃} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      ToAbiRet L m a.fn.type.ret.ty v m₁ r → (m₁.freeAll k.scopes).ExposeClosure [v] m₃ →
      Step (.ret v k a stk m) (some (.retOut r)) (.wait (recordEv stk (.retOut r)) m₃)
  /-- Returning an indeterminate value to the environment is undefined
  (explicit restriction). -/
  | retOutUB {v k a stk m} : (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
      (¬ ∃ m₁ r, ToAbiRet L m a.fn.type.ret.ty v m₁ r) → Step (.ret v k a stk m) none .wrong
  -- The environment.
  /-- The innermost external call returns, after the environment's
  operations, as its contract allows. -/
  | extRet {f args hist rt e c k a stk m r ops m₁ m₂ v fp e'} :
      (E.contract f).allowed args hist (.extRet r ops) → m.EnvOps ops m₁ →
      OfAbiRet L m₁ rt.ty r m₂ v → Plug e (.hole fp) (.val v fp.settle) e' →
      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops)) (.expr e' c k a stk m₂)
  /-- The environment calls a function shared with it, at the top level
  or as a callback during an external call. -/
  | callIn {stk m f args ops u d body m₁ m₂ vs a' m₃ bs} : ContractOK E stk (.callIn f args ops) →
      CallInTarget L m f u d body → m.EnvOps ops m₁ →
      OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs →
      BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs →
      Step (.wait stk m) (some (.callIn f args ops))
        (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops)) m₃)
  /-- A callback whose parameters cannot be placed (explicit restriction). -/
  | callInUB {stk m f args ops u d body m₁ m₂ vs} : ContractOK E stk (.callIn f args ops) →
      CallInTarget L m f u d body → m.EnvOps ops m₁ →
      OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs →
      (¬ ∃ a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs) →
      Step (.wait stk m) none .wrong
  /-- The environment terminates the process (`exit`, `abort`), as the
  contract of the pending call (if any) allows. -/
  | exit {stk m s} : ContractOK E stk (.exit s) → Step (.wait stk m) (some (.exit s)) .halted
  | abort {stk m} : ContractOK E stk .abort → Step (.wait stk m) (some .abort) .halted
  /-- During an external call, the environment may compute without
  interacting, for ever (so a call that never returns diverges). -/
  | envIdle {f args hist rt e c k a stk m} :
      Step (.wait (.pending f args hist rt e c k a :: stk) m) none (.wait (.pending f args hist rt e c k a :: stk) m)
  /-- The environment broke its contract. -/
  | envBad {stk m ev} : EnvViolation L E stk m ev → Step (.wait stk m) (some ev) .envWrong

end Semantics

/-- The open semantics of linked units `L` in an environment specified
by `E`. The units are quiescent, and may stop, when the environment has
control and no external call is pending; a terminated process is final
too. -/
def openLTS (L : Linked) (E : EnvSpec) : LTS State Event where
  step := Step L E
  final := fun | .wait [] _ => True | .halted => True | _ => False
  ub := fun | .wrong => True | _ => False
  envBad := fun | .envWrong => True | _ => False

/-- The initial states of the open semantics, for units that link
(`Linked.WF`): a startup memory, with the environment in control, or
undefined behaviour if an address in a static initialiser is outside its
object (`InitAddrsOK`). -/
def openInit (L : Linked) (s : State) : Prop :=
  L.WF ∧ ∃ m, InitMem L m ∧ ((InitAddrsOK L m ∧ s = .wait [] m) ∨ (¬ InitAddrsOK L m ∧ s = .wrong))

end VerifiedCC.C
