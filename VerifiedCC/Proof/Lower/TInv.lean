/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprInstr
import VerifiedCC.Proof.CStep.RetMem
import VerifiedCC.Proof.Lower.Syms
import VerifiedCC.Proof.Lower.SEStep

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

All of it is indexed by the flag of the floats slice (`TInvAt ps fl`,
`TypedKAt`, `TypedCAt`, `ExprTAt`, `TypedFAt`: `Typed`'s facts and `TRAt`
at the flag, for units with `TypedAt fl`); the names without `At` are
the `false` instances.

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
types (`isScalar`), or with `floats` also unqualified `float` and `double`
(`isFlt`). All are C17 scalar types (6.2.5p21; 6.8.4.1p1, 6.8.5p2); a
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
context `Y`, of a function of result type `ret`; with `floats` (`fl`),
`Typed`'s at the flag. -/
def TypedKAt (Y : Typed.Ctx) (ret : QualType) (fl : Bool) (vo : Bool) : C.Cont → Prop
  | .stop => True
  | .seq rest k => Typed.stmtList Y ret rest fl false vo = true ∧ TypedKAt Y ret fl vo k
  | .endBlock _ k => TypedKAt Y ret fl vo k
  | .loopWhile c body k =>
      Typed.expr Y c fl false vo = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret body fl false vo = true ∧ TypedKAt Y ret fl vo k
  | .loopDo body c k => Typed.stmt Y ret (.doWhile body c) fl false vo = true ∧ TypedKAt Y ret fl vo k
  | .loopFor cond step body i k => Typed.stmt Y ret (.for cond step body i) fl false vo = true ∧ TypedKAt Y ret fl vo k
  | .endSwitch k => TypedKAt Y ret fl vo k
  | .initRest _ ty steps k => (∀ st ∈ steps, Typed.initStep Y ty st fl false vo = true) ∧ TypedKAt Y ret fl vo k
  -- A statement expression at statement position (`Progress.SEHole`):
  -- its statements are in the `seq` above, typed there.
  | .stmtExpr bs v _ e c k => bs = [] ∧ v = none ∧ c = .discard ∧ Progress.SEHole e ∧ TypedKAt Y ret fl vo k
  | .initSlots _ ty slots k => (∀ sl ∈ slots, Typed.initStep Y ty (slotStep sl) fl false vo = true) ∧ TypedKAt Y ret fl vo k

/-- `TypedKAt` without `floats`, at `vol := false`. -/
abbrev TypedK (Y : Typed.Ctx) (ret : QualType) := TypedKAt Y ret false false

/-- What is done with the value of the full expression `e`, with the
typing facts of `Typed`. For `return e`, `Typed`'s check of the
`return` statement (a value of the function's result type) while `e` is
still unevaluated (`.src`): what ties the lowered result to the
function's lowered result type when the expression starts (`RetR`).
With `floats` (`fl`), `Typed`'s at the flag. -/
def TypedCAt (Y : Typed.Ctx) (ret : QualType) (fl : Bool) (vo : Bool) (e : C.RExpr) : C.ExprCont → Prop
  | .discard | .init .. | .initBF .. => True
  | .ret => ∀ e₀, e = .src e₀ → Typed.stmt Y ret (.ret (some e₀)) fl false vo = true
  | .ite t e => Typed.stmt Y ret t fl false vo = true ∧ Typed.stmt Y ret e fl false vo = true
  | .whileCond c body => Typed.expr Y c fl false vo = true ∧ condTy Y.P.enums fl c vo = true ∧ Typed.stmt Y ret body fl false vo = true
  | .doCond body c => Typed.stmt Y ret (.doWhile body c) fl false vo = true
  | .forCond cond step body i | .forStep cond step body i => Typed.stmt Y ret (.for cond step body i) fl false vo = true
  | .switchCond body => Typed.stmt Y ret body fl false vo = true
  | .stmtVal => False
  | .asmOp .. => False
  -- Variable length arrays are outside the slice: no such context is typed.
  | .vlaBound .. | .vlaAlloc .. => False
  | .initHold _ ty pre path e' post => (∀ sl ∈ pre ++ post, Typed.initStep Y ty (slotStep sl) fl false vo = true) ∧
      Typed.initStep Y ty (.store path e') fl false vo = true

/-- `TypedCAt` without `floats`, at `vol := false`. -/
abbrev TypedC (Y : Typed.Ctx) (ret : QualType) := TypedCAt Y ret false false

/-- A property of the typing context of activation `a`, in its unit. -/
def ActT (ps : List Program) (a : C.Act) (f : Typed.Ctx → QualType → Prop) : Prop :=
  ∃ P, ps[a.unit]? = some P ∧ f (actY P a) a.fn.type.ret

/-- A full expression in mid-evaluation, its use and its continuation,
typed (at the flag `fl`). -/
def ExprTAt (ps : List Program) (fl : Bool) (vo : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) : Prop :=
  ActT ps a fun Y ret => TRAt Y fl vo e ∧ TypedCAt Y ret fl vo e c ∧ TypedKAt Y ret fl vo k

/-- `ExprTAt` without `floats`, at `vol := false`. -/
abbrev ExprT (ps : List Program) := ExprTAt ps false false

/-- The full expression of a statement expression at statement position
(`Frontend.Stmt.voidStmtExpr?`), before its statements (`Progress.SEPre`,
of a typed statement) or after them (`SEPost`), its value discarded: it
is not typed as an expression (`TRAt`), as the statement expression node
is not one of `Typed.expr`'s. -/
def SETAt (ps : List Program) (fl : Bool) (vo : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) : Prop :=
  c = .discard ∧ ActT ps a fun Y ret => TypedKAt Y ret fl vo k ∧
    ((∃ E body, Progress.SEPre E e ∧ Stmt.voidStmtExpr? (.expr E) = some body ∧ Typed.stmt Y ret (.expr E) fl false vo = true) ∨
      SEPost e)

theorem not_srcT_stmtExpr {fl vo : Bool} {Y : Typed.Ctx} {xs b v ty c l} :
    ¬ SrcTAt Y fl vo (.mk (.stmtExpr xs b v) ty c l) := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.nodeF]

theorem not_srcT_convSE {fl vo : Bool} {Y : Typed.Ctx} {xs b v ty c l sty sc sl cst fe rp} :
    ¬ SrcTAt Y fl vo (.mk (.conv .toVoid (.mk (.stmtExpr xs b v) sty sc sl) cst fe rp) ty c l) := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.nodeF]

theorem not_srcT_commaSE {fl vo : Bool} {Y : Typed.Ctx} {xs b v ty c l sty sc sl a} :
    ¬ SrcTAt Y fl vo (.mk (.comma a (.mk (.stmtExpr xs b v) sty sc sl)) ty c l) := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.nodeF]

/-- The full expression of a statement expression at statement position
before its statements is not typed as an expression. -/
theorem not_TR_sePre {fl vo : Bool} {Y : Typed.Ctx} {E : Ast.Expr} {body : Array Stmt} {e : C.RExpr}
    (hp : Progress.SEPre E e) (hv : Stmt.voidStmtExpr? (.expr E) = some body) (ht : TRAt Y fl vo e) : False := by
  rcases view_shape hv with ⟨ty, cat, loc, rfl⟩ | ⟨sty, scat, sloc, cst, fe, rp, ty, cat, loc, rfl⟩ |
    ⟨t, v, zty, zc, zl, cst, fe, rp, lty, lc, ll, sty, scat, sloc, ty, cat, loc, rfl⟩
  all_goals cases hp
  all_goals cases ht
  all_goals first
    | exact not_srcT_stmtExpr ‹_›
    | exact not_srcT_convSE ‹_›
    | exact not_srcT_commaSE ‹_›
    | (obtain ⟨_, _, h⟩ := ‹∃ _ _, _›; first | exact not_srcT_convSE h | exact not_srcT_commaSE h)

/-- A suspended caller, typed (at the flag `fl`). -/
def TypedFAt (ps : List Program) (fl : Bool) (vo : Bool) : C.Frame → Prop
  | .internal e c k a | .pending _ _ _ _ e c k a => ExprTAt ps fl vo e c k a
  | .asm .. => False

/-- `TypedFAt` without `floats`, at `vol := false`. -/
abbrev TypedF (ps : List Program) := TypedFAt ps false false

/-- **The typing invariant** of a C state, at the flag `fl` (`Typed`'s
facts at the flag, `TRAt`): of the units with `TypedAt fl`
(`TInvAt.cstep`). -/
def TInvAt (ps : List Program) (fl : Bool) (vo : Bool) : C.State → Prop
  | .stmt s k a stk _ => ActT ps a (fun Y ret => Typed.stmt Y ret s fl false vo = true ∧ TypedKAt Y ret fl vo k) ∧
      ∀ f ∈ stk, TypedFAt ps fl vo f
  | .expr e c k a stk _ => (ExprTAt ps fl vo e c k a ∨ SETAt ps fl vo e c k a) ∧ ∀ f ∈ stk, TypedFAt ps fl vo f
  | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, TypedFAt ps fl vo f
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => TInvAt ps fl vo s

/-- The operand of a typed `return e;` of a function whose result is no
structure or union is of a slice or floating type, so no structure or
union either (`Typed.retMem` is of a structure result): `Lower.retMem`'s
lowering (`LowSAt.retMem`) is of no such statement. -/
theorem ret_notComp_of_typedAt {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vl vo : Bool}
    (h : Typed.stmt Y ret (.ret (some e)) fl vl vo = true) (hr : ∀ k, ret.ty ≠ .composite k) :
    ∀ k, e.ty.ty ≠ .composite k := by
  intro k hk
  have h1 : Slice.QualType.sliceAt? Y.P.enums vo e.ty = none := sliceAt_comp hk
  have h2 : Slice.QualType.flt? e.ty = none := by
    revert hk; generalize e.ty = q; obtain ⟨t, q, a⟩ := q
    intro hk; simp only [QualType.ty] at hk; subst hk; rfl
  have hs : ∀ v : Bool, (match v with | false => Slice.QualType.slice? Y.P.enums e.ty | true => Slice.QualType.sliceV? Y.P.enums e.ty) =
      Slice.QualType.sliceAt? Y.P.enums v e.ty := by intro v; cases v <;> rfl
  cases fl <;> cases vl <;> cases vo <;>
    simp only [Typed.stmt, C.typed_retMem_of_notComp hr, Bool.or_false, Typed.tyOf, Typed.sameVal, hs, h1, h2,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h <;>
    (obtain ⟨⟨-, hx⟩, hy⟩ := h) <;>
    first
    | (rw [← hy] at hx; cases hx)
    | (obtain ⟨he, hf⟩ := hy
       have hf' : Slice.QualType.flt? ret = none := by
         revert hf; cases Slice.QualType.flt? ret <;> simp
       rw [← he, hf'] at hx; simp at hx)

/-- **The typing invariant** without `floats`: of the units with `Typed`, at `vol := false`. -/
abbrev TInv (ps : List Program) := TInvAt ps false false

/-- The source part of a full expression C starts is typed. -/
theorem TInvAt.srcT {ps : List Program} {fl vo : Bool} {e : Ast.Expr} {c k a stk m}
    (h : TInvAt ps fl vo (.expr (.src e) c k a stk m)) (hv : Stmt.voidStmtExpr? (.expr e) = none) :
    ∃ P, ps[a.unit]? = some P ∧ SrcTAt (actY P a) fl vo e := by
  rcases h.1 with ⟨P, hP, hr, -⟩ | ⟨-, P, hP, -, ⟨E, body, hp, hv', -⟩ | hp⟩
  · cases hr with
    | src h => exact ⟨P, hP, h⟩
  · cases hp; rw [hv] at hv'; cases hv'
  · cases hp

/-- `TInvAt.srcT` without `floats`. -/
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

/-- A definition of a unit with `Typed.checkAt` at the flags `fl` and
`vo` (`TypedAt fl` at `vo := false`) has its typing facts. -/
theorem typed_func {fl vo : Bool} {P : Program} (hP : Typed.checkAt fl P false vo = true) {sym : String} {f : FunctionDecl}
    {b : FunctionBody} (hf : P.functions.toList.find? (·.symbol == sym) = some f) (hb : f.body = some b) :
    Typed.func Target.x86_64_linux P f b fl false vo = true := by
  simp only [Typed.checkAt, Bool.and_eq_true, List.all_eq_true] at hP
  have := hP.1.2 f (find?_mem hf)
  rw [hb] at this; exact this

/-- **Entering a definition**: its body, and the end of the function's
block (`endBlock bs stop`), are typed. -/
theorem tinv_entry {ps : List Program} [Profiles ps] {fl vo : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P false vo = true)
    {u : Nat} {sym : String}
    {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) {a : C.Act}
    (hu : a.unit = u) (hfn : a.fn = d) (hb : a.body = body) (bs : List C.BlockId) :
    ActT ps a fun Y ret => Typed.stmt Y ret body.body fl false vo = true ∧ TypedKAt Y ret fl vo (.endBlock bs .stop) := by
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
      cases fl <;> simp only [Typed.func, Bool.and_eq_true] at h <;> exact h.1.1.1.2

/-- A function of units with `Typed` has no volatile parameter: a
reliance at `vol := false` (`Typed.func_noVolParamAt`). At `vol := true`
a call to a function with a volatile parameter enters it by `volEntry`
(`tinv_volEntry`). -/
theorem tinv_noVolParam {ps : List Program} [Profiles ps] {fl : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P false false = true) {u : Nat} {sym : String}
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
      exact Typed.func_noVolParamAt (typed_func (hT P (List.mem_of_getElem? hP)) hf hfb)

/-! ### Entering a function with volatile parameters -/

theorem find?_name_of_nodup {v : LocalVar} :
    ∀ {l : List LocalVar}, (l.map (·.name)).Nodup → v ∈ l → l.find? (·.name == v.name) = some v
  | [], _, hv => nomatch hv
  | w :: l, hn, hv => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · have hne : (w.name == v.name) = false := by
        simp only [beq_eq_false_iff_ne]; rintro h; exact hn.1 ⟨v, hv, h.symm⟩
      simp only [List.find?_cons, hne]; exact find?_name_of_nodup hn.2 hv

theorem stmtList_append {X : Typed.Ctx} {ret : QualType} {fl vl vo : Bool} :
    ∀ {a b : List Stmt}, Typed.stmtList X ret (a ++ b) fl vl vo = (Typed.stmtList X ret a fl vl vo && Typed.stmtList X ret b fl vl vo)
  | [], _ => by simp [Typed.stmtList]
  | s :: a, b => by
    simp only [List.cons_append, Typed.stmtList, stmtList_append (a := a), Bool.and_assoc]

theorem sigTyOk_true_isSome {es : Array EnumInfo} {q : QualType} (h : Typed.sigTyOk es q true = true) :
    (Slice.QualType.sliceV? es q).isSome = true := by
  simp only [Typed.sigTyOk, Bool.and_eq_true] at h; exact h.2

/-- The facts of `Typed.func` at `vol := true` that the entry of a
function with volatile parameters (`C.volEntry`) reads. -/
theorem func_volFacts {T : Target} {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl : Bool}
    (h : Typed.func T P f b fl false true = true) :
    ((b.params.toList.map (·.var) ++ b.locals.toList).map (·.name)).Nodup ∧
      (∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList, (C.objSize T P.composites P.enums v.type.ty).isSome = true) ∧
      ∀ p ∈ b.params.toList, (Slice.QualType.sliceV? P.enums p.var.type).isSome = true ∨ (Slice.QualType.flt? p.var.type).isSome = true := by
  cases fl <;> simp only [Typed.func, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  · exact ⟨h.1.1.1.1.1.1.1.1.1.2, fun v hv => (h.1.1.1.1.1.1.1.1.2 v hv).1.1, fun p hp => .inl (sigTyOk_true_isSome (h.1.1.1.1.1.1.1.2 p hp))⟩
  · exact ⟨h.1.1.1.1.1.1.1.1.1.1.2, fun v hv => (h.1.1.1.1.1.1.1.1.1.2 v hv).1.1, fun p hp => (h.1.1.1.1.1.1.1.1.2 p hp).imp_left sigTyOk_true_isSome⟩

theorem flt?_volatile {q : QualType} (h : q.quals.volatile = true) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.quals] at h
  unfold Slice.QualType.flt?
  split <;> simp_all [Slice.sliceQuals]

theorem stmtList_of_forall {X : Typed.Ctx} {ret : QualType} {fl vl vo : Bool} :
    ∀ {l : List Stmt}, (∀ s ∈ l, Typed.stmt X ret s fl vl vo = true) → Typed.stmtList X ret l fl vl vo = true
  | [], _ => by simp [Typed.stmtList]
  | s :: l, h => by
    simp only [Typed.stmtList, Bool.and_eq_true]
    exact ⟨h s (by simp), stmtList_of_forall fun s' hs' => h s' (List.mem_cons_of_mem _ hs')⟩

/-- A volatile parameter's read on entry (`C.paramRead`) is typed at
`vol := true`, of the parameter's slice type, and not floating. -/
theorem paramRead_typed {X : Typed.Ctx} {fl : Bool} {p : Param} {τ : Slice.Ty}
    (hx : X.varTy p.var.name = some p.var.type) (hs : Slice.QualType.sliceV? X.P.enums p.var.type = some τ) :
    Typed.expr X (C.paramRead p) fl false true = true ∧ Typed.tyOf X.P.enums (C.paramRead p) true = some τ ∧
      Slice.QualType.flt? (C.paramRead p).ty = none := by
  obtain ⟨t, qs, w, hq, ht⟩ := sliceV_ty hs
  have hqs : Slice.sliceQualsAt true qs = true := by
    have h' := hs; rw [hq] at h'; simp only [Slice.QualType.sliceV?] at h'
    split at h'
    · exact sliceQualsAt_true_of ‹_›
    · cases h'
  obtain ⟨⟨x, src, ty, rest⟩, inc⟩ := p
  simp only at hq hx; subst hq
  simp only [Slice.sliceQualsAt, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hqs
  rcases ctype_sliceV ht with ⟨k, -, (rfl | ⟨e, rfl, he⟩), rfl⟩ | ⟨q', τ', rfl, rfl⟩ <;>
    cases fl <;> simp_all [C.paramRead, Typed.expr, Typed.node', Typed.lvalue, Typed.isScalar, Typed.tyOf,
      Slice.QualType.sliceV?, Slice.sliceQualsAt, Typed.fltNode, Typed.isFlt, Typed.fltOf, Slice.QualType.flt?,
      QualType.ty, QualType.quals, QualType.written, Expr.ty]

/-- **The entry of a function with volatile parameters** (`C.volEntry`:
each volatile parameter's initialisation from its binding, then the body)
is typed at `vol := true` when the function is. -/
theorem volEntry_typed {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl : Bool}
    (h : Typed.func Target.x86_64_linux P f b fl false true = true) :
    Typed.stmt { T := Target.x86_64_linux, P, vars := b.params.toList.map (·.var) ++ b.locals.toList } f.type.ret
      (C.volEntry b) fl false true = true := by
  have hb : Typed.stmt { T := Target.x86_64_linux, P, vars := b.params.toList.map (·.var) ++ b.locals.toList }
      f.type.ret b.body fl false true = true := by
    cases fl <;> simp only [Typed.func, Bool.and_eq_true] at h <;> exact h.1.1.1.2
  obtain ⟨hn, hsz, hp⟩ := func_volFacts h
  unfold C.volEntry
  simp only [Typed.stmt, List.all_nil, Bool.true_and]
  rw [show ∀ (l : List Stmt) (s : Stmt), l.toArray.push s = (l ++ [s]).toArray from fun l s => by simp]
  simp only [Typed.stmts, stmtList_append, Bool.and_eq_true]
  refine ⟨stmtList_of_forall fun s hs => ?_, by simp only [Typed.stmtList, hb, Bool.and_true]⟩
  obtain ⟨p, hpm, hps⟩ := List.mem_filterMap.1 hs
  split at hps
  · rename_i hv
    cases hps
    have hmem : p.var ∈ b.params.toList.map (·.var) ++ b.locals.toList :=
      List.mem_append_left _ (List.mem_map_of_mem hpm)
    have hx : Typed.Ctx.varTy { T := Target.x86_64_linux, P, vars := b.params.toList.map (·.var) ++ b.locals.toList }
        p.var.name = some p.var.type := by
      simp only [Typed.Ctx.varTy, find?_name_of_nodup hn hmem, Option.map_some]
    have hsv : (Slice.QualType.sliceV? P.enums p.var.type).isSome = true := by
      rcases hp p hpm with h' | h'
      · exact h'
      · rw [flt?_volatile hv] at h'; cases h'
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hsv
    obtain ⟨hte, hty, hfl⟩ := paramRead_typed (fl := fl) hx hτ
    obtain ⟨t, qs, w, hq, ht⟩ := sliceV_ty hτ
    have hhc : C.holdsComp p.var.type.ty = false := by
      rw [hq]; rcases ctype_sliceV ht with ⟨k, -, (rfl | ⟨e, rfl, -⟩), -⟩ | ⟨q', -, rfl, -⟩ <;> rfl
    obtain ⟨N, hN⟩ := Option.isSome_iff_exists.1 (hsz _ hmem)
    have hty' : Slice.QualType.sliceV? P.enums (C.paramRead p).ty = some τ := hty
    cases fl <;>
      simp [Typed.stmt, hx, C.initPre, hhc, Typed.initStep, C.subobject, hτ, hte, hty', Typed.fits, hN,
        Typed.sameVal, hfl, flt?_volatile hv, Typed.tyOf]
  · cases hps

/-- **Entering a definition with volatile parameters** (`C.volEntry`):
typed, with the end of the function's block. At `vol := false` there is
no such definition (`tinv_noVolParam`). -/
theorem tinv_volEntry {ps : List Program} [Profiles ps] {fl vo : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P false vo = true)
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body))
    (hv : C.hasVolParam body = true) {a : C.Act} (hu : a.unit = u) (hfn : a.fn = d) (hb : a.body = body)
    (bs : List C.BlockId) :
    ActT ps a fun Y ret => Typed.stmt Y ret (C.volEntry body) fl false vo = true ∧ TypedKAt Y ret fl vo (.endBlock bs .stop) := by
  cases vo
  · rw [tinv_noVolParam hT hd] at hv; cases hv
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
      exact volEntry_typed h

/-- `tinv_entry` and `tinv_volEntry`, for the statement a definition
is entered at (`CallStep.internalVa`). -/
theorem tinv_entryIf {ps : List Program} [Profiles ps] {fl vo : Bool} (hT : ∀ P ∈ ps, Typed.checkAt fl P false vo = true)
    {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body))
    {a : C.Act} (hu : a.unit = u) (hfn : a.fn = d) (hb : a.body = body) (bs : List C.BlockId) :
    ActT ps a fun Y ret => Typed.stmt Y ret (if C.hasVolParam body then C.volEntry body else body.body) fl false vo = true ∧
      TypedKAt Y ret fl vo (.endBlock bs .stop) := by
  cases hv : C.hasVolParam body
  · simpa only [Bool.false_eq_true, ↓reduceIte] using tinv_entry hT hd hu hfn hb bs
  · simpa only [↓reduceIte] using tinv_volEntry hT hd hv hu hfn hb bs

/-! ### C's redex steps -/

/-- An expression no longer unevaluated at its root. -/
def NotSrc (e : C.RExpr) : Prop := ∀ e₀, e ≠ .src e₀

/-- A redex step never leaves an unevaluated expression. -/
theorem red_notSrc {fl vo : Bool} {Y : Typed.Ctx} {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m')
    (hr : TRAt Y fl vo r) : NotSrc r' :=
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

theorem RStepA.notSrc {fl vo : Bool} {Y : Typed.Ctx} {L : C.Linked} {a : C.Act} {e e' : C.RExpr} {m m' : C.Mem}
    (h : RStepA L a e m e' m') (ht : TRAt Y fl vo e) : NotSrc e' := by
  obtain ⟨_, _, hp, hr⟩ := h
  unfold C.PlugRed at hp
  split at hp
  · exact plugRet_notSrc hp (red_notSrc hr (plugRet_TR hp ht).1)
  · exact plug_notSrc hp (red_notSrc hr (plug_TR hp ht).1)

/-- What is done with an expression's value stays typed once the
expression is no longer unevaluated. -/
theorem TypedCAt.notSrc {Y : Typed.Ctx} {ret : QualType} {fl vo : Bool} {e e' : C.RExpr} {c : C.ExprCont}
    (h : TypedCAt Y ret fl vo e c) (he : NotSrc e') : TypedCAt Y ret fl vo e' c := by
  cases c <;> first | exact h | exact fun e₀ h₀ => absurd h₀ (he e₀)

theorem TInvAt.rstep {ps : List Program} {fl vo : Bool} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInvAt ps fl vo (.expr e c k a stk m)) (hs : RStepA L a e m e' m') : TInvAt ps fl vo (.expr e' c k a stk m') := by
  obtain ⟨h, hf⟩ := h
  rcases h with ⟨P, hP, hr, hc, hk⟩ | ⟨rfl, P, hP, hk, ⟨E, body, hp, hv, ht⟩ | hp⟩
  · exact ⟨.inl ⟨P, hP, RStepA.tr hs hr, hc.notSrc (RStepA.notSrc hs hr), hk⟩, hf⟩
  · obtain ⟨_, _, hpl, hr⟩ := hs
    obtain ⟨rfl, hp', -⟩ := sePre_red hp hv (plugRed_plug (fun h => sePre_pos hp h) hpl) hr
    exact ⟨.inr ⟨rfl, P, hP, hk, .inl ⟨E, body, hp', hv, ht⟩⟩, hf⟩
  · obtain ⟨_, _, hpl, hr⟩ := hs
    obtain ⟨rfl, fp, rfl⟩ := sePost_red hp (plugRed_plug (fun h => sePost_pos hp h) hpl) hr
    exact ⟨.inl ⟨P, hP, .val, trivial, hk⟩, hf⟩

theorem TInvAt.rstar {ps : List Program} {fl vo : Bool} {L : C.Linked} {e e' : C.RExpr} {c k a stk m m'}
    (h : TInvAt ps fl vo (.expr e c k a stk m)) (hs : RStar L a e m e' m') : TInvAt ps fl vo (.expr e' c k a stk m') := by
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
