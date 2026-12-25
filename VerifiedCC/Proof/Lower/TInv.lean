/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprInstr
import VerifiedCC.Proof.CStep.RetMem
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.Proof.Lower.SEStep
import VerifiedCC.Proof.Progress.VolEntry
import VerifiedCC.Proof.Progress.Goto

/-!
# The typing invariant of C's states

The simulation's C states have the typing facts of `Typed` (`TInv`):
the code a C state still runs (its statement, or its expression's source
parts, `TR`, and what is done with the expression's value, `TypedC`), its
statement continuation (`TypedK`), and each suspended caller's
(`TypedF`), in the typing context of their function (`actY`: the
function's unit, parameters and locals) at its result type. C's catch-up
on operands with no lowered code needs them (`CatchUp.lean`: the range of
an integer constant; `Combined.lean`: a compound assignment's
conversions; `SimVoid.lean`: a `void` operand has no result).

* `tinv_entry`: entering a definition of the units (whose `Typed` check
  holds, `Progress.UnitsAt.typed`), the body and the continuation
  `endBlock bs stop` are typed.
* `TInv.rstep`, `TInv.rstar`: C's redex steps keep it (`RStepA.tr`).

At `mem := true` (`TInvM`) a full expression may also be a call
returned in memory at statement position (`Typed.memStmt`, `MemRAt`,
`MemETAt`), as may a suspended caller (`TypedFAt`).

All of it is indexed by four flags: `fl` (the floats slice), `vl`
(`vla`), `vo` (`vol`) and `mem` (`TInvM ps fl vl vo mem`, `TypedKAt`,
`TypedCAt`, `ExprTAt`, `TypedFAt`: `Typed`'s facts and `TRAt` at the
flags, for units with `Typed.checkAt fl P vl vo false false mem`).
`TInvAt` is `TInvM` at `mem := false`. At `vla := true` the units are
checked at `vol := false` and the body at `mem := false`, hence
`hvv : vl = true → vo = false` on the entry lemmas and `TInvAt.cstep`,
and also `hvm : vl = true → mem = false` on `TInvM.cstep`. `TypedK`,
`TypedC`, `ExprT`, `TypedF` and `TInv` are the instances with every flag
`false`. At `vla := true` (VLA PR 2b-ii) the bound statement and the
variably-modified declarations are typed. The VLA storage statements
(`vlaAlloc`, `vlaFree`, `vlaExit`) and the expressions `vlaBoundExpr`
and `__builtin_alloca` are excluded by the progress invariant at the
same flags (`Progress.SInvAt ⟨fl, vo, vl, mem⟩`, its guard
`Progress.Stmt.hasVlaStore`).

The statements' half of its preservation is with the statement steps;
a `switch`'s jump to its `case` or `default` label is typed along the
path to it (`TPath`, `enter_typed`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep

/-- The typing context of the function of activation `a`, of unit `P`
(as `Typed.func` has it). -/
def actY (P : Program) (a : C.Act) : Typed.Ctx :=
  { T := Target.x86_64_linux, P, vars := a.body.params.toList.map (·.var) ++ a.body.locals.toList }

/-- The type of an `if`'s or a loop's controlling expression that
`Typed.stmt` asks at the flag: one of the slice's integer and pointer
types (`isScalar`), or with `floats` also `float` and `double` with the
slice's qualifiers (`isFlt`). All are C17 scalar types (6.2.5p21; 6.8.4.1p1, 6.8.5p2); a
`switch` takes an integer one (6.8.4.2p1). -/
def condTy (es : Array EnumInfo) : Bool → Ast.Expr → (vol : Bool := false) → Bool
  | false, c, vo => Typed.isScalar es c vo
  | true, c, vo => Typed.isScalar es c vo || Typed.isFlt c

/-- The step of an initialisation slot (`C.InitSlot`): a held value's is
its store. -/
def slotStep : C.InitSlot → InitStep
  | .step s => s
  | .held path e _ _ => .store path e

/-- A statement continuation with the typing facts of `Typed`, in
context `Y`, of a function of result type `ret`; `Typed`'s at the flags
`fl` (floats), `vl` (`vla`), `vo` (`vol`) and `mem` (the statements it
holds). -/
def TypedKAt (Y : Typed.Ctx) (ret : QualType) (fl : Bool) (vl : Bool) (vo : Bool) (mem : Bool) : C.Cont → Prop
  | .stop => True
  | .seq rest k => Typed.stmtList Y ret rest fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem k
  | .endBlock _ k => TypedKAt Y ret fl vl vo mem k
  | .loopWhile c body k =>
      Typed.expr Y c fl vl vo = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret body fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem k
  | .loopDo body c k => Typed.stmt Y ret (.doWhile body c) fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem k
  | .loopFor cond step body i k => Typed.stmt Y ret (.for cond step body i) fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem k
  | .endSwitch k => TypedKAt Y ret fl vl vo mem k
  | .initRest _ ty steps k => (∀ st ∈ steps, Typed.initStep Y ty st fl vl vo = true) ∧ TypedKAt Y ret fl vl vo mem k
  -- A statement expression at statement position (`Progress.SEHole`):
  -- its statements are in the `seq` above, typed there.
  | .stmtExpr bs v _ e c k => bs = [] ∧ v = none ∧ c = .discard ∧ Progress.SEHole e ∧ TypedKAt Y ret fl vl vo mem k
  | .initSlots _ ty slots k => (∀ sl ∈ slots, Typed.initStep Y ty (slotStep sl) fl vl vo = true) ∧ TypedKAt Y ret fl vl vo mem k

/-- `TypedKAt` at `fl`, `vl`, `vo` and `mem` all `false`. -/
abbrev TypedK (Y : Typed.Ctx) (ret : QualType) := TypedKAt Y ret false false false false

/-- What is done with the value of the full expression `e`, with the
typing facts of `Typed`. For `return e`, `Typed`'s check of the
`return` statement (a value of the function's result type) while `e` is
still unevaluated (`.src`): what ties the lowered result to the
function's lowered result type when the expression starts (`RetR`).
`Typed`'s at the flags `fl`, `vl`, `vo` and `mem` (the branch and loop
bodies it holds). -/
def TypedCAt (Y : Typed.Ctx) (ret : QualType) (fl : Bool) (vl : Bool) (vo : Bool) (mem : Bool) (e : C.RExpr) : C.ExprCont → Prop
  | .discard | .init .. | .initBF .. => True
  | .ret => ∀ e₀, e = .src e₀ → Typed.stmt Y ret (.ret (some e₀)) fl vl vo false false mem = true
  | .ite t e => Typed.stmt Y ret t fl vl vo false false mem = true ∧ Typed.stmt Y ret e fl vl vo false false mem = true
  | .whileCond c body => Typed.expr Y c fl vl vo = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret body fl vl vo false false mem = true
  | .doCond body c => Typed.stmt Y ret (.doWhile body c) fl vl vo false false mem = true
  | .forCond cond step body i | .forStep cond step body i => Typed.stmt Y ret (.for cond step body i) fl vl vo false false mem = true
  | .switchCond body => Typed.stmt Y ret body fl vl vo false false mem = true
  | .stmtVal => False
  | .asmOp .. => False
  -- The bound and allocation size of a variable length array: typed at
  -- `vla := true` only.
  | .vlaBound .. | .vlaAlloc .. => vl = true
  -- The temporaries of a call returned in memory are `MemETAt`'s, at
  -- statement position (`Typed.memStmt`), not a typed expression's.
  | .tmps .. => False
  | .initHold _ ty pre path e' post => (∀ sl ∈ pre ++ post, Typed.initStep Y ty (slotStep sl) fl vl vo = true) ∧
      Typed.initStep Y ty (.store path e') fl vl vo = true

/-- `TypedCAt` at `fl`, `vl`, `vo` and `mem` all `false`. -/
abbrev TypedC (Y : Typed.Ctx) (ret : QualType) := TypedCAt Y ret false false false false

/-- A property of the typing context of activation `a`, in its unit. -/
def ActT (ps : List Program) (a : C.Act) (f : Typed.Ctx → QualType → Prop) : Prop :=
  ∃ P, ps[a.unit]? = some P ∧ f (actY P a) a.fn.type.ret

/-- A full expression in mid-evaluation, its use and its continuation,
typed (at the flags `fl`, `vl` and `vo`; `mem` is passed to its value
context and its continuation). -/
def ExprTAt (ps : List Program) (fl : Bool) (vl : Bool) (vo : Bool) (mem : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) : Prop :=
  ActT ps a fun Y ret => TRAt Y fl vl vo e ∧ TypedCAt Y ret fl vl vo mem e c ∧ TypedKAt Y ret fl vl vo mem k

/-- `ExprTAt` at `fl`, `vl`, `vo` and `mem` all `false`. -/
abbrev ExprT (ps : List Program) := ExprTAt ps false false false false

/-- The full expression of a statement expression at statement position
(`Frontend.Stmt.voidStmtExpr?`), before its statements (`Progress.SEPre`,
of a typed statement) or after them (`SEPost`), its value discarded: it
is not typed as an expression (`TRAt`), as the statement expression node
is not one of `Typed.expr`'s. -/
def SETAt (ps : List Program) (fl : Bool) (vl : Bool) (vo : Bool) (mem : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) : Prop :=
  c = .discard ∧ ActT ps a fun Y ret => TypedKAt Y ret fl vl vo mem k ∧
    ((∃ E body, Progress.SEPre E e ∧ Stmt.voidStmtExpr? (.expr E) = some body ∧ Typed.stmt Y ret (.expr E) fl vl vo false false mem = true) ∨
      SEPost e)

theorem not_srcT_stmtExpr {fl vl vo : Bool} {Y : Typed.Ctx} {xs b v ty c l} :
    ¬ SrcTAt Y fl vl vo (.mk (.stmtExpr xs b v) ty c l) := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.nodeF]

theorem not_srcT_convSE {fl vl vo : Bool} {Y : Typed.Ctx} {xs b v ty c l sty sc sl cst fe rp} :
    ¬ SrcTAt Y fl vl vo (.mk (.conv .toVoid (.mk (.stmtExpr xs b v) sty sc sl) cst fe rp) ty c l) := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.nodeF]

theorem not_srcT_commaSE {fl vl vo : Bool} {Y : Typed.Ctx} {xs b v ty c l sty sc sl a} :
    ¬ SrcTAt Y fl vl vo (.mk (.comma a (.mk (.stmtExpr xs b v) sty sc sl)) ty c l) := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.nodeF]

/-- The full expression of a statement expression at statement position
before its statements is not typed as an expression. -/
theorem not_TR_sePre {fl vl vo : Bool} {Y : Typed.Ctx} {E : Ast.Expr} {body : Array Stmt} {e : C.RExpr}
    (hp : Progress.SEPre E e) (hv : Stmt.voidStmtExpr? (.expr E) = some body) (ht : TRAt Y fl vl vo e) : False := by
  rcases view_shape hv with ⟨ty, cat, loc, rfl⟩ | ⟨sty, scat, sloc, cst, fe, rp, ty, cat, loc, rfl⟩ |
    ⟨t, v, zty, zc, zl, cst, fe, rp, lty, lc, ll, sty, scat, sloc, ty, cat, loc, rfl⟩
  all_goals cases hp
  all_goals cases ht
  all_goals first
    | exact not_srcT_stmtExpr ‹_›
    | exact not_srcT_convSE ‹_›
    | exact not_srcT_commaSE ‹_›
    | (obtain ⟨_, _, h⟩ := ‹∃ _ _, _›; first | exact not_srcT_convSE h | exact not_srcT_commaSE h)

/-- The stages of a full expression that calls a function whose result
is returned in memory at statement position (`Typed.memStmt`, Quake Q5
PR C2-low-1b): `f(args)` or `l = f(args)`. What each constructor keeps:
- `callSrc`: a call of `Typed.memCallOk`, not yet started;
- `callOp`: a call of `Typed.memCallOk` whose callee and arguments are
  typed (`TRAt`);
- `assignSrc`: an assignment of `Typed.memStmt`, not yet started;
- `assignOp`: an assignment whose designator `l` is typed (`SrcTAt`, kept
  for the copy's access once its operand is a location), its operand
  typed (`TRAt`), `l` not volatile at top level and of a structure or
  union type the slice copies (`Slice.copyOk`), whose source operand is
  a call, and whose second operand is of `MemRAt`, the call evaluating
  or already returned;
- `pend`: a store left pending by an operand, around a `MemRAt`;
- `tr`: any expression of `TRAt` whose root is no longer `.src`, not
  only a stage of these statements.
The intended sequence: `callSrc`, its unfolding to `callOp`, the call's
hole (`.hole`, through `tr`) and its value (`.val`); for the assignment,
`assignSrc`, `assignOp` around the call's stages, then the copy into `l`
(`Red.assignAgg`) and its value (`tr`). -/
inductive MemRAt (Y : Typed.Ctx) (fl : Bool) (vo : Bool) : C.RExpr → Prop
  | callSrc {fn args fty gen ty c l} : Typed.memCallOk Y fn args fty ty fl vo false false = true →
      MemRAt Y fl vo (.src (.mk (.call fn args fty gen) ty c l))
  | callOp {fn args fty gen ty kids} : Typed.memCallOk Y fn args fty ty fl vo false false = true →
      (∀ k ∈ kids, TRAt Y fl false vo k) → MemRAt Y fl vo (.op (.call fn args fty gen) ty kids)
  | assignSrc {l r ty c loc} : Typed.memStmt Y (.mk (.assign l r) ty c loc) fl vo false false = true →
      MemRAt Y fl vo (.src (.mk (.assign l r) ty c loc))
  | assignOp {l r ty kl kc} : l.ty.quals.volatile = false →
      (∃ k, l.ty.ty = .composite k ∧ Slice.copyOk Y.P.composites Y.P.enums k = true) → SrcTAt Y fl false vo l →
      (∃ fn args fty gen rty rc rl, r = .mk (.call fn args fty gen) rty rc rl) →
      TRAt Y fl false vo kl → MemRAt Y fl vo kc → MemRAt Y fl vo (.op (.assign l r) ty [kl, kc])
  | pend {st e} : MemRAt Y fl vo e → MemRAt Y fl vo (.pend st e)
  | tr {e} : TRAt Y fl false vo e → (∀ e₀, e ≠ .src e₀) → MemRAt Y fl vo e

/-- A full expression of `MemRAt` at statement position, at `mem`: its
value is discarded (`.discard`), or discarded under temporaries
(`.tmps bs .discard`, any `bs`), at any stage. The temporaries' life is
fixed by the steps, not by this predicate: the call adds its result
object (`CallStep.internalMem`, `CallStep.externalMem`) and `Step.tmpsEnd`
frees them once the expression is done. -/
def MemETAt (ps : List Program) (fl : Bool) (vo : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) : Prop :=
  (c = .discard ∨ ∃ bs, c = .tmps bs .discard) ∧ ActT ps a fun Y ret => TypedKAt Y ret fl false vo true k ∧ MemRAt Y fl vo e

/-- A suspended caller, typed (`ExprTAt`, at the flags `fl`, `vl`, `vo`
and `mem`); at `mem := true`, also one of `MemETAt` (which fixes
`vla := false`), such as a caller suspended in a call returned in memory at
statement position. `MemETAt` says nothing of the callee's result class:
a scalar call suspended at a root `.hole` under `.discard` is of it too
(`MemRAt.tr`). -/
def TypedFAt (ps : List Program) (fl : Bool) (vl : Bool) (vo : Bool) (mem : Bool) : C.Frame → Prop
  | .internal e c k a | .pending _ _ _ _ e c k a =>
    match mem with
    | false => ExprTAt ps fl vl vo false e c k a
    | true => ExprTAt ps fl vl vo true e c k a ∨ MemETAt ps fl vo e c k a
  | .asm .. => False

/-- `TypedFAt` at `fl`, `vl`, `vo` and `mem` all `false`. -/
abbrev TypedF (ps : List Program) := TypedFAt ps false false false false

/-- **The typing invariant** of a C state, at the flags `fl`, `vl` and `vo` (`Typed`'s
facts at the flags, `TRAt`) and `mem` (calls returned in memory at
statement position, `MemETAt`): of the units with `Typed.checkAt` at
the flags, kept by every step (`TInvM.cstep`; at `vla := true` it asks
`vol := false` and `mem := false`). At `mem := false` the
expression arm omits the `MemETAt` disjunct (the `match`); a state may
still satisfy both, such as a discarded `.val` with a typed
continuation. -/
def TInvM (ps : List Program) (fl : Bool) (vl : Bool) (vo : Bool) (mem : Bool) : C.State → Prop
  | .stmt s k a stk _ => ActT ps a (fun Y ret => Typed.stmt Y ret s fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem k) ∧
      ∀ f ∈ stk, TypedFAt ps fl vl vo mem f
  | .expr e c k a stk _ =>
    (match mem with
      | false => ExprTAt ps fl vl vo false e c k a ∨ SETAt ps fl vl vo false e c k a
      | true => ExprTAt ps fl vl vo true e c k a ∨ SETAt ps fl vl vo true e c k a ∨ MemETAt ps fl vo e c k a) ∧
      ∀ f ∈ stk, TypedFAt ps fl vl vo mem f
  | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, TypedFAt ps fl vl vo mem f
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => TInvM ps fl vl vo mem s

/-- `TInvM` at `mem := false`: the typing invariant of the units checked
by `Typed.checkAt fl P vl vo false false`. -/
abbrev TInvAt (ps : List Program) (fl : Bool) (vl : Bool) (vo : Bool) := TInvM ps fl vl vo false

/-- The operand of a typed `return e;` of a function whose result is no
structure or union is of a slice or floating type, so no structure or
union either (`Typed.retMem` is of a structure result): `Lower.retMem`'s
lowering (`LowSAt.retMem`) is of no such statement. -/
theorem ret_notComp_of_typedAt {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vl vo mem : Bool}
    (h : Typed.stmt Y ret (.ret (some e)) fl vl vo false false mem = true) (hr : ∀ k, ret.ty ≠ .composite k) :
    ∀ k, e.ty.ty ≠ .composite k := by
  intro k hk
  have h1 : Slice.QualType.sliceAt? Y.P.enums vo e.ty = none := sliceAt_comp hk
  have h2 : Slice.QualType.flt? e.ty = none := by
    revert hk; generalize e.ty = q; obtain ⟨t, q, a⟩ := q
    intro hk; simp only [QualType.ty] at hk; subst hk; rfl
  have hs : ∀ v : Bool, (match v with | false => Slice.QualType.slice? Y.P.enums e.ty | true => Slice.QualType.sliceV? Y.P.enums e.ty) =
      Slice.QualType.sliceAt? Y.P.enums v e.ty := by intro v; cases v <;> rfl
  cases fl <;> cases vl <;> cases vo <;> cases mem <;>
    simp only [Typed.stmt, C.typed_retMem_of_notComp hr, Bool.or_false, Typed.tyOf, Typed.sameVal, hs, h1, h2,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h <;>
    (obtain ⟨⟨-, hx⟩, hy⟩ := h) <;>
    first
    | (rw [← hy] at hx; cases hx)
    | (obtain ⟨he, hf⟩ := hy
       have hf' : Slice.QualType.flt? ret = none := by
         revert hf; cases Slice.QualType.flt? ret <;> simp
       rw [← he, hf'] at hx; simp at hx)

/-- **The typing invariant** at `fl`, `vl` and `vo` all `false`: of the units with `Typed`. -/
abbrev TInv (ps : List Program) := TInvAt ps false false false

/-- The source part of a full expression C starts is typed. -/
theorem TInvAt.srcT {ps : List Program} {fl vl vo : Bool} {e : Ast.Expr} {c k a stk m}
    (h : TInvAt ps fl vl vo (.expr (.src e) c k a stk m)) (hv : Stmt.voidStmtExpr? (.expr e) = none) :
    ∃ P, ps[a.unit]? = some P ∧ SrcTAt (actY P a) fl vl vo e := by
  rcases h.1 with ⟨P, hP, hr, -⟩ | ⟨-, P, hP, -, ⟨E, body, hp, hv', -⟩ | hp⟩
  · cases hr with
    | src h => exact ⟨P, hP, h⟩
  · cases hp; rw [hv] at hv'; cases hv'
  · cases hp

/-- `TInvAt.srcT` at `fl`, `vl` and `vo` all `false`. -/
theorem TInv.srcT {ps : List Program} {e : Ast.Expr} {c k a stk m} (h : TInv ps (.expr (.src e) c k a stk m))
    (hv : Stmt.voidStmtExpr? (.expr e) = none) : ∃ P, ps[a.unit]? = some P ∧ SrcT (actY P a) e :=
  TInvAt.srcT h hv

/-! ### Entering a function -/

theorem find?_mem {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, l.find? p = some x → x ∈ l
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.find?_cons] at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (find?_mem h)

/-- A definition of a unit with `Typed.checkAt fl P vl vo false false mem` has its
typing facts (`Typed.func` at the same flags). -/
theorem typed_func {fl vl vo mem : Bool} {P : Program} (hP : Typed.checkAt fl P vl vo false false mem = true) {sym : String} {f : FunctionDecl}
    {b : FunctionBody} (hf : P.functions.toList.find? (·.symbol == sym) = some f) (hb : f.body = some b) :
    Typed.func Target.x86_64_linux P f b fl vl vo false false mem = true := by
  simp only [Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at hP
  have := hP.1.2 f (find?_mem hf)
  rw [hb] at this; exact this

/-- **Entering a definition**: its body, and the end of the function's
block (`endBlock bs stop`), are typed. -/
theorem tinv_entry {ps : List Program} [Profiles ps] {fl vl vo mem : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P vl vo false false mem = true)
    {u : Nat} {sym : String}
    {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) {a : C.Act}
    (hu : a.unit = u) (hfn : a.fn = d) (hb : a.body = body) (bs : List C.BlockId)
    (hvv : vl = true → vo = false := by simp) :
    ActT ps a fun Y ret => Typed.stmt Y ret body.body fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem (.endBlock bs .stop) := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      have hPm : P ∈ ps := List.mem_of_getElem? hP
      have h := typed_func (hT P hPm) hf hfb
      refine ⟨P, by rw [hu]; exact hP, ?_, trivial⟩
      subst hu hfn hb
      cases vl <;> cases vo <;> cases fl <;> simp only [Typed.func, Bool.and_eq_true] at h <;>
        first | exact absurd (hvv rfl) (by decide) | exact h.1.1.1.2 | (rw [Progress.stmt_vla_mem _ _ _ _ _ _ _ rfl]; exact h.1.1.1.2)

/-- A function of units with `Typed.checkAt fl P vl false false false mem`
(any `mem`) has no
volatile parameter: at `vla := false` by `Typed.func_noVolParamAt`, at
`vla := true` by `Progress.func_noVolParamV`. At `vol := true`
a call to a function with a volatile parameter enters it by `volEntry`
(`tinv_volEntry`). -/
theorem tinv_noVolParam {ps : List Program} [Profiles ps] {fl vl mem : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P vl false false false mem = true) {u : Nat} {sym : String}
    {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    C.hasVolParam body = false := by
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      have h := typed_func (hT P (List.mem_of_getElem? hP)) hf hfb
      cases vl
      · exact Typed.func_noVolParamAt h
      · exact Progress.func_noVolParamV h

/-- **Entering a definition with volatile parameters** (`C.volEntry`):
typed, with the end of the function's block. At `vol := false` there is
no such definition (`tinv_noVolParam`). -/
theorem tinv_volEntry {ps : List Program} [Profiles ps] {fl vl vo mem : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P vl vo false false mem = true)
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body))
    (hv : C.hasVolParam body = true) {a : C.Act} (hu : a.unit = u) (hfn : a.fn = d) (hb : a.body = body)
    (bs : List C.BlockId) (hvv : vl = true → vo = false := by simp) :
    ActT ps a fun Y ret => Typed.stmt Y ret (C.volEntry body) fl vl vo false false mem = true ∧ TypedKAt Y ret fl vl vo mem (.endBlock bs .stop) := by
  cases vo
  · rw [tinv_noVolParam hT hd] at hv; cases hv
  cases vl
  case true => exact absurd (hvv rfl) (by decide)
  unfold C.Linked.funDefIn at hd
  cases hP : ps[u]? with
  | none => simp [hP] at hd
  | some P =>
    simp only [hP] at hd
    cases hf : P.functions.toList.find? (·.symbol == sym) with
    | none => simp [hf] at hd
    | some f =>
      simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hd
      obtain ⟨b, hfb, rfl, rfl⟩ := hd
      have h := typed_func (hT P (List.mem_of_getElem? hP)) hf hfb
      refine ⟨P, by rw [hu]; exact hP, ?_, trivial⟩
      subst hu hfn hb
      exact Progress.volEntry_typed h

/-- `tinv_entry` and `tinv_volEntry`, for the statement a definition
is entered at (`CallStep.internalVa`). -/
theorem tinv_entryIf {ps : List Program} [Profiles ps] {fl vl vo mem : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P vl vo false false mem = true)
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body))
    {a : C.Act} (hu : a.unit = u) (hfn : a.fn = d) (hb : a.body = body) (bs : List C.BlockId)
    (hvv : vl = true → vo = false := by simp) :
    ActT ps a fun Y ret => Typed.stmt Y ret (if C.hasVolParam body then C.volEntry body else body.body) fl vl vo false false mem = true ∧
      TypedKAt Y ret fl vl vo mem (.endBlock bs .stop) := by
  cases hv : C.hasVolParam body
  · simpa only [Bool.false_eq_true, ↓reduceIte] using tinv_entry hT hd hu hfn hb bs hvv
  · simpa only [↓reduceIte] using tinv_volEntry hT hd hv hu hfn hb bs hvv

/-! ### C's redex steps -/

/-- An expression no longer unevaluated at its root. -/
def NotSrc (e : C.RExpr) : Prop := ∀ e₀, e ≠ .src e₀

/-- A redex step never leaves an unevaluated expression. -/
theorem red_notSrc {fl vl vo : Bool} {Y : Typed.Ctx} {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m')
    (hr : TRAt Y fl vl vo r) : NotSrc r' :=
  red_ne_src h hr

theorem plug_notSrc {e r r' e' : C.RExpr} (h : C.Plug e r r' e') (hr : NotSrc r') : NotSrc e' := by
  cases h with
  | here => exact hr
  | kid => intro _ h; cases h
  | seqd => intro _ h; cases h
  | pend => intro _ h; cases h

theorem plugRet_notSrc {e r r' e' : C.RExpr} (h : C.PlugRet e r r' e') (hr : NotSrc r') : NotSrc e' := by
  cases h with
  | here => exact hr
  | kid => intro _ h; cases h
  | seqd => intro _ h; cases h
  | pend => intro _ h; cases h

theorem RStepA.notSrc {fl vl vo : Bool} {Y : Typed.Ctx} {L : C.Linked} {a : C.Act} {e e' : C.RExpr} {m m' : C.Mem}
    (h : RStepA L a e m e' m') (ht : TRAt Y fl vl vo e) : NotSrc e' := by
  obtain ⟨_, _, hp, hr⟩ := h
  unfold C.PlugRed at hp
  split at hp
  · exact plugRet_notSrc hp (red_notSrc hr (plugRet_TR hp ht).1)
  · exact plug_notSrc hp (red_notSrc hr (plug_TR hp ht).1)

/-- What is done with an expression's value stays typed once the
expression is no longer unevaluated. -/
theorem TypedCAt.notSrc {Y : Typed.Ctx} {ret : QualType} {fl vl vo mem : Bool} {e e' : C.RExpr} {c : C.ExprCont}
    (h : TypedCAt Y ret fl vl vo mem e c) (he : NotSrc e') : TypedCAt Y ret fl vl vo mem e' c := by
  cases c <;> first | exact h | exact fun e₀ h₀ => absurd h₀ (he e₀) | exact h.elim

theorem TInvAt.rstep {ps : List Program} {fl vl vo : Bool} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInvAt ps fl vl vo (.expr e c k a stk m)) (hs : RStepA L a e m e' m') : TInvAt ps fl vl vo (.expr e' c k a stk m') := by
  obtain ⟨h, hf⟩ := h
  rcases h with ⟨P, hP, hr, hc, hk⟩ | ⟨rfl, P, hP, hk, ⟨E, body, hp, hv, ht⟩ | hp⟩
  · exact ⟨.inl ⟨P, hP, RStepA.tr hs hr, hc.notSrc (RStepA.notSrc hs hr), hk⟩, hf⟩
  · obtain ⟨_, _, hpl, hr⟩ := hs
    obtain ⟨rfl, hp', -⟩ := sePre_red hp hv (plugRed_plug (fun h => sePre_pos hp h) hpl) hr
    exact ⟨.inr ⟨rfl, P, hP, hk, .inl ⟨E, body, hp', hv, ht⟩⟩, hf⟩
  · obtain ⟨_, _, hpl, hr⟩ := hs
    obtain ⟨rfl, fp, rfl⟩ := sePost_red hp (plugRed_plug (fun h => sePost_pos hp h) hpl) hr
    exact ⟨.inl ⟨P, hP, .val, trivial, hk⟩, hf⟩

theorem TInvAt.rstar {ps : List Program} {fl vl vo : Bool} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInvAt ps fl vl vo (.expr e c k a stk m)) (hs : RStar L a e m e' m') : TInvAt ps fl vl vo (.expr e' c k a stk m') := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (h.rstep (RStep.toA h₁))

theorem TInv.rstep {ps : List Program} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInv ps (.expr e c k a stk m)) (hs : RStepA L a e m e' m') : TInv ps (.expr e' c k a stk m') :=
  TInvAt.rstep h hs

theorem TInv.rstar {ps : List Program} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInv ps (.expr e c k a stk m)) (hs : RStar L a e m e' m') : TInv ps (.expr e' c k a stk m') :=
  TInvAt.rstar h hs

end VerifiedCC.Proof.Lower
