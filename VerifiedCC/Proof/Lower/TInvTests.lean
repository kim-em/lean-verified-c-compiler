/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the typing invariant at the flag

Regressions for `TInvAt` with the floats slice (`fl = true`):

- a floating controlling expression has `condTy true` but not
  `condTy false` (C17 6.8.4.1p1, 6.8.5p2: a scalar type);
- `while (1.0) ;`'s continuation is typed at `true` and not at `false`,
  and the `while` step hands the condition its typing (`stmt_while`);
- `return 1.0;` of a `double` function is typed at `true`
  (`TypedCAt … .ret`), not at `false`;
- entering `double f(void) { return 1.0; }`, whose unit has
  `TypedAt true` (`Typed`, since #692's S3b) but not `TypedAt false`
  (`LowerTests.typed_check_pin`), gives
  its body the typing at `true` (`tinv_entry`);
- a state of the full expression `-1.0` has `TInvAt` at `fl := true`,
  `vl := false` (for each `vo`) but not `TInv`, and its unfolding
  (`Red.unfold`) keeps it (`TInvAt.rstep`), with the operand `1.0` typed
  at those flags;
- every C step from the waiting state of that unit, a call in from the
  environment among them, keeps `TInvAt` at `fl := true`, `vl := false`
  (`TInvAt.cstep`), and the
  body state the call enters has no `TInv`;
- `void f(volatile int p) { }` is typed at `vol := true` and not at
  `vol := false`, and its entry (`C.volEntry`, the parameter's
  initialisation from its binding) is typed at `vol := true`
  (`Progress.volEntry_typed`, `tinv_volEntry`), and every step from the waiting
  state of its unit, the call in among them, keeps `TInvAt` at
  `vol := true` (`TInvAt.cstep`);
- the initialisation context of a `volatile int` object is `GoodCAt` at
  `vol := true` and not at `vol := false`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.TInvTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests

/-- The tests' units are at today's profile (`C.Profile.base`). -/
scoped instance (ps : List Program) : Profiles ps := { profile := fun _ => C.Profile.base }

/-- A floating condition is a controlling expression only with the flag. -/
example : condTy #[] true oneD = true ∧ condTy #[] false oneD = false := by decide

/-- `while (1.0) ;` as a continuation: typed at `true`, not at `false`. -/
example {vo : Bool} : TypedKAt ctxPv voidTy ⟨true, vo, false, false, false⟩ (.loopWhile oneD .null .stop) := by
  cases vo <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

example : ¬ TypedK ctxPv voidTy (.loopWhile oneD .null .stop) := fun h => by
  have h₁ : Typed.expr ctxPv oneD = true := h.1
  revert h₁; decide

/-- The condition and body of a typed `while (1.0) ;` are typed at the
flag (`stmt_while`, which `TInvAt.cstep`'s `while` step uses), its
condition floating. -/
example {vo : Bool} : TypedCAt ctxPv voidTy ⟨true, vo, false, false, false⟩ (.src oneD) (.whileCond oneD .null) :=
  stmt_while (fl := true) (by cases vo <;> decide +kernel)

/-- `return 1.0;` in a `double` function: what is done with the value is
typed at `true`, and the `return` is refused at `false`. -/
example {vo : Bool} : TypedCAt ctxPv dblTy ⟨true, vo, false, false, false⟩ (.src oneD) .ret := by
  intro e₀ h; cases h; cases vo <;> decide +kernel

example : Typed.stmt ctxPv dblTy (.ret (some oneD)) = false := by decide +kernel

/-- `dblUnit` has the typing facts at `true`. -/
theorem dblUnit_typedAt : ∀ P ∈ [dblUnit], TypedAt true P := by
  intro P hP
  simp only [List.mem_singleton] at hP; subst hP
  exact congrArg Prod.snd typed_check_pin

/-- The unit is typed at `true` at either `vol` flag: it has no volatile
object. -/
theorem dblUnit_checkAt {vo : Bool} : ∀ P ∈ [dblUnit], Typed.checkAt true P false vo = true := by
  intro P hP
  simp only [List.mem_singleton] at hP; subst hP
  cases vo
  · decide +kernel
  · exact dblUnit_typedAt _ (by simp)

/-- Entering `double f(void) { return 1.0; }`: its unit has the typing
facts at `true` only, and its body is typed at `true`, at either `vol`
flag. -/
example {vo : Bool} {a : C.Act} (hu : a.unit = 0) (hf : a.fn = dblFn) (hb : a.body = jumpBody (.block #[] #[.ret (some oneD)])) :
    ActT [dblUnit] a fun Y ret => Typed.stmt Y ret (.block #[] #[.ret (some oneD)]) true false vo = true ∧
      TypedKAt Y ret ⟨true, vo, false, false, false⟩ (.endBlock [] .stop) := by
  have hd : (srcL [dblUnit]).funDefIn 0 dblFn.symbol = some (dblFn, jumpBody (.block #[] #[.ret (some oneD)])) := by
    simp [C.Linked.funDefIn, dblUnit, dblFn]
  exact tinv_entry (F := ⟨true, vo, false, false, false⟩) dblUnit_checkAt hd hu hf hb []

/-- The same unit is `Typed` (`Typed.check` is `checkAt true`), and not
typed off the floats slice. -/
example : Typed dblUnit ∧ ¬ TypedAt false dblUnit := by
  have h := typed_check_pin
  simp only [Prod.mk.injEq] at h
  exact ⟨h.2, fun h' => by unfold TypedAt at h'; rw [h.1] at h'; cases h'⟩

/-! ### A redex step of a state typed only at `true` -/

/-- `-1.0`, a `double`. -/
def negOne : Ast.Expr := .mk (.unary .neg .double oneD) dblTy .rvalue pos0

/-- An activation of `double f(void) { return 1.0; }`. -/
def dblAct : C.Act :=
  { unit := 0, fn := dblFn, body := jumpBody (.block #[] #[.ret (some oneD)]), locals := fun _ => none, va := none }

/-- The full expression `-1.0`, unevaluated, of `dblAct`, discarded:
typed at `true`, not at `false`. -/
theorem negOne_tinv {vo : Bool} (m : C.Mem) : TInvAt [dblUnit] ⟨true, vo, false, false, false⟩ (.expr (.src negOne) .discard .stop dblAct [] m) :=
  ⟨.inl ⟨dblUnit, rfl, .src (.inl (by cases vo <;> decide)), trivial, trivial⟩, fun _ h => nomatch h⟩

example (m : C.Mem) : ¬ TInv [dblUnit] (.expr (.src negOne) .discard .stop dblAct [] m) := by
  rintro ⟨⟨P, hP, ht, -⟩ | ⟨-, P, -, -, ⟨E, body, hp, hv, -⟩ | hp⟩, -⟩
  rotate_left
  · cases hp; simp [Stmt.voidStmtExpr?, negOne] at hv
  · cases hp
  cases hP
  cases ht with
  | src h =>
    rcases h with h | h | h | ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨⟨⟩, -⟩
    all_goals first | (revert h; decide) | cases h

/-- Unfolding `-1.0` (`Red.unfold`) keeps the invariant at `true`
(`TInvAt.rstep`): the floating operand `1.0`, still unevaluated, keeps
its typing at the flag. -/
example {vo : Bool} {L : C.Linked} (m : C.Mem) :
    TInvAt [dblUnit] ⟨true, vo, false, false, false⟩ (.expr (.op (.unary .neg .double oneD) dblTy [.src oneD]) .discard .stop dblAct [] m) := by
  have hr : C.Red ⟨L, dblAct⟩ (.src negOne) m (.op (.unary .neg .double oneD) dblTy ([oneD].map .src)) m :=
    .unfold rfl
  refine TInvAt.rstep (negOne_tinv m) (L := L) ⟨_, _, ?_, hr⟩
  unfold C.PlugRed; split <;> exact .here

/-- `dblUnit`'s definition returns no result in memory (`C.retInMem`). -/
theorem dblUnit_retInMem : ∀ P ∈ [dblUnit], ∀ d ∈ P.functions.toList, ∀ b, d.body = some b →
    C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false := fun P hP d hd b hb => by
  simp only [List.mem_singleton] at hP; subst hP
  have hd' : d = dblFn := by simpa [dblUnit] using hd
  subst hd'
  decide +kernel

/-! ### A call in from the environment, through `TInvAt.cstep` -/

/-- Every C step from the waiting state of `dblUnit`, a call in from the
environment among them (`Step.callIn`), keeps the invariant at `true`
(`TInvAt.cstep`), for a source state with `SInvAt ⟨true, vo, false, false, false⟩`. -/
example {vo : Bool} {E : C.EnvSpec} {log : List C.Event} {m : C.Mem} {l} {s' : C.State}
    (hsi : Progress.SInvAt ⟨true, vo, false, false, false⟩ (srcL [dblUnit]) (.wait [] m)) (h : C.Step (srcL [dblUnit]) E log (.wait [] m) l s') :
    TInvAt [dblUnit] ⟨true, vo, false, false, false⟩ s' :=
  TInvAt.cstep dblUnit_checkAt h hsi fun _ h => nomatch h

/-- The state a call in to `f` enters, its body at the start, has the
invariant only at `true`: without the flag `return 1.0;` is untyped. -/
example {a' : C.Act} (hu : a'.unit = 0) (hf : a'.fn = dblFn)
    (hb : a'.body = jumpBody (.block #[] #[.ret (some oneD)])) {bs stk m} :
    ¬ TInv [dblUnit] (.stmt (.block #[] #[.ret (some oneD)]) (.endBlock bs .stop) a' stk m) := by
  rintro ⟨⟨P, hP, h, -⟩, -⟩
  rw [hu] at hP; cases hP
  have he : actY dblUnit a' = actY dblUnit dblAct := by simp [actY, hb, dblAct]
  rw [he, hf] at h; revert h; decide +kernel

/-! ### Entering a function with a volatile parameter, at `vol := true` -/

/-- `void f(volatile int p) { }`: its parameter is volatile, its function
type's parameter unqualified. -/
def volParam : Param :=
  { var := { name := "p", type := .mk (.int .int) { volatile := true } none, align := 4, loc := pos0 },
    incoming := intTy }

def volBody : FunctionBody := { params := #[volParam], locals := #[], body := .block #[] #[] }

def volFn : FunctionDecl :=
  { constFn with type := Ast.FunType.mk voidTy [intTy] false true, body := some volBody }

def volUnit : Ast.Program := { (default : Ast.Program) with functions := #[volFn] }

/-- The unit is typed at `vol := true`, and not at `vol := false`
(`Typed.func_noVolParamAt`). -/
theorem volUnit_checkAt : (Typed.checkAt false volUnit false true, Typed.checkAt false volUnit) = (true, false) := by
  decide +kernel

/-- Its entry (`C.volEntry`: the parameter's initialisation from its
binding, then the body) is typed at `vol := true` (`Progress.volEntry_typed`). -/
example : Typed.stmt { T := Target.x86_64_linux, P := volUnit, vars := [volParam.var] } volFn.type.ret
    (C.volEntry volBody) false false true = true := by
  have h : Typed.func Target.x86_64_linux volUnit volFn volBody false false true = true := by decide +kernel
  simpa [volBody] using Progress.volEntry_typed h

/-- Entering `f` (`tinv_volEntry`), from the unit's typing at
`vol := true`, gives an activation of `f` its entry's typing. -/
example {a : C.Act} (hu : a.unit = 0) (hfn : a.fn = volFn) (hb : a.body = volBody) (bs : List C.BlockId) :
    ActT [volUnit] a fun Y ret =>
      Typed.stmt Y ret (C.volEntry volBody) false false true = true ∧ TypedKAt Y ret ⟨false, true, false, false, false⟩ (.endBlock bs .stop) := by
  have hd : (srcL [volUnit]).funDefIn 0 "f" = some (volFn, volBody) := by
    simp [C.Linked.funDefIn, volUnit, volFn, constFn]
  exact tinv_volEntry (ps := [volUnit]) (F := ⟨false, true, false, false, false⟩) (fun P hP => by simp at hP; subst hP; exact (Prod.mk.inj volUnit_checkAt).1)
    hd (by decide) hu hfn hb bs

/-- The unit's typing at `vol := true`, for each of its programs. -/
theorem volUnit_typed : ∀ P ∈ [volUnit], Typed.checkAt false P false true = true := fun P hP => by
  simp at hP; subst hP; exact (Prod.mk.inj volUnit_checkAt).1

/-- Every C step from the waiting state of `volUnit`, its call in to `f`
(`Step.callInVol`, entering `C.volEntry`) among them, keeps the invariant
at `vol := true` (`TInvAt.cstep`), for a source state with `SInvAt` at
`vol := true`. -/
example {E : C.EnvSpec} {log : List C.Event} {m : C.Mem} {l} {s' : C.State}
    (hsi : Progress.SInvAt ⟨false, true, false, false, false⟩ (srcL [volUnit]) (.wait [] m)) (h : C.Step (srcL [volUnit]) E log (.wait [] m) l s') :
    TInvAt [volUnit] ⟨false, true, false, false, false⟩ s' :=
  TInvAt.cstep volUnit_typed h hsi fun _ h => nomatch h

/-- The initialisation context of a `volatile int` automatic object
(`Step.initVol`) is good (`GoodCAt`) at `vol := true`, and not at
`vol := false`. -/
example {L : C.Linked} (hT : L.target = Target.x86_64_linux) {P : Program} {a : C.Act} {B : List String}
    {b : C.BlockId} {x : String} {lv : LocalVar} (hx : x ∈ B) (hb : a.locals x = some b)
    (hlv : a.localVar x = some lv) (hty : lv.type = volParam.var.type) :
    Progress.GoodCAt ⟨false, true, false, false, false⟩ L P a B (.init b 0 volParam.var.type) ∧
      ¬ Progress.GoodCAt ⟨false, false, false, false, false⟩ L P a B (.init b 0 volParam.var.type) := by
  refine ⟨⟨by rw [hT]; rfl, fun _ h => by simp [volParam, C.IsCplx, QualType.ty] at h,
    x, lv, [], hx, hb, hlv, by rw [hty]; rfl⟩, fun h => ?_⟩
  have h2 : volParam.var.type.quals.volatile = false := h.2.1
  revert h2; decide

/-- `volatile double _Complex`. -/
def vcplxTy : QualType := .mk (.complex .double) { volatile := true } none

/-- The initialisation context of a `volatile double _Complex` object is
not good at `vol := true`, though the type has an access: the guard
`¬ IsCplx` refuses it (no `Step.initVol` event for a complex value). -/
example {L : C.Linked} (hT : L.target = Target.x86_64_linux) {P : Program} {a : C.Act} {B : List String}
    {b : C.BlockId} {off : Nat} :
    (C.accessOf L.target (L.enums a.unit) vcplxTy).isSome = true ∧ ¬ Progress.GoodCAt ⟨false, true, false, false, false⟩ L P a B (.init b off vcplxTy) := by
  refine ⟨by rw [hT]; rfl, fun h => ?_⟩
  exact h.2.1 rfl (by rw [hT]; simp only [vcplxTy, QualType.ty, C.IsCplx]; decide)

end VerifiedCC.Proof.Lower.TInvTests
