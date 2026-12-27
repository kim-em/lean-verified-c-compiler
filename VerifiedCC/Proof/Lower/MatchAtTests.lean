/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMatch
import VerifiedCC.Proof.Lower.TInvTests

/-!
# Tests of the statement relations and the expression match at the flag

Regressions for the relations of the lowering of statements, and of the
start of a full expression, with the floats slice (`fl = true`):

- an initialiser stores to a `double` subobject only with the flag
  (`initTy`, as `Typed.initStep`);
- a floating condition has a truth value only at the flag (`CondRAt.flt`),
  so `if (1.0) ;` is a full-expression relation (`FullRAt .ite`) only at
  `true`;
- `double f(void) { return 1.0; }` lowers only at the flag, and its
  body is then described by `LowSAt true` (`func_inv`, through
  `stmt_inv` at the flag);
- `return 1.0;` of that function starts a full expression that matches
  at the flag (`exprMatch_start`), its lowered result of the function's
  floating result type (`retR_start`);
- `double d = 1;` in an `int` function lowers to the store of a
  floating value only at the flag, and its use is `FullRAt true .init`,
  never `FullR`;
- a `while` on a floating condition decided at `0.5` runs the body and
  at `-0.0` leaves the loop (`DecRAt.whileCond`, C17 6.8.5p4);
- `const double` lowers at the flag and its initialiser's value is
  admitted (`initTy`, since #870); `volatile double` lowers but no
  initialiser of it is related;
- the end of a `while (1.0)` body is related at the flag
  (`LowKAt.loopWhile`);
- `exprMatchAt true` is the match at `true` before and after a call, and
  resumes after one; a combined redex at `true` is a `MidMAt true`
  match.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.MatchAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests VerifiedCC.Proof.Lower.TInvTests

/-- An initialiser of a `double` subobject is one the slice stores only
with the flag. -/
example : initTy #[] true dblTy = true ∧ initTy #[] false dblTy = false := by decide

/-- The lowering relates a floating value to the integer it branches on
only at the flag (C gives it a truth value at either, `C.truth`). -/
example {f : C.FFmt} {x : Expr (.flt f)} {n cc cv n'} : ¬ CondR ⟨.flt f, x⟩ n cc cv n' := nofun

/-- The context of `dblFn`'s body. -/
abbrev dblX : SCtx := funcCtx Target.x86_64_linux dblUnit dblAct.body

/-- `if (1.0) ;` at the end of the body: its condition's use is a
full-expression relation at the flag, the lowered `ite` on the floating
truth value (`ftruth`). -/
example {G : Cfg.Ctx} {rt : Option Sty} {x : Expr (.flt .f64)} {n : Nat} :
    FullRAt true G rt dblX (.ite .null .null) .stop (some ⟨.flt .f64, x⟩) n
      ([] ++ [.ite (Expr.ftruth x) .skip .skip] ++ []) .stop :=
  .ite .flt .null .null (.stop rfl rfl)

/-- `dblFn` lowers at the flag and not without it. -/
theorem dbl_lowers :
    (match Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true with | .ok _ => true | .error _ => false,
      match Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body with | .ok _ => true | .error _ => false) =
      (true, false) := by
  decide +kernel

theorem dbl_fn : ∃ fn, Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn := by
  have h := congrArg Prod.fst dbl_lowers
  simp only at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

/-- Its lowered body is described at the flag, and its result type is
`double`'s. -/
example {fn : Lc.Func} (h : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn) :
    (∃ n, LowSAt true dblX dblAct.body.body 0 fn.body n) ∧ fn.sig.ret = some (.flt .f64) := by
  obtain ⟨-, hsig, -, -, n, hb⟩ := func_inv h (by decide)
  refine ⟨⟨n, hb.noVol (by decide)⟩, ?_⟩
  have : sigOf? dblUnit.enums Target.x86_64_linux (Frontend.Slice.defType dblFn dblAct.body) true = some { params := [], ret := some (.flt .f64) } := by decide
  rw [this] at hsig; rw [← Option.some.inj hsig]

/-- An activation of the lowering at the flag of `dblFn`, related to
`dblAct` (`ActRAt true`): it has no objects. -/
theorem dbl_actR {fn : Lc.Func} (h : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn)
    (us : List Lc.Unit) (ρ : Cfg.Temps) (σ : Slots) :
    ActRAt true [dblUnit] us dblUnit dblAct { unit := 0, fn, slots := σ, temps := ρ } where
  prog := rfl
  unit := rfl
  fn := h
  slots := fun x s hx => by simp [funcCtx, funcVars, dblAct, jumpBody] at hx
  ok := ⟨fun x _ s hx => by simp [funcCtx, funcVars, dblAct, jumpBody] at hx,
    fun x s _ hx => by simp [funcCtx, funcVars, dblAct, jumpBody] at hx⟩
  va := rfl
  res := by decide
  resVal := fun _ h => by cases h
  tmps := rfl

/-- `return 1.0;` typed at the flag. -/
theorem ret_tinv {vo : Bool} (m : C.Mem) : TInvAt [dblUnit] ⟨true, vo, false, false, false⟩ (.expr (.src oneD) .ret .stop dblAct [] m) :=
  ⟨.inl ⟨dblUnit, rfl, .src (.inl (by cases vo <;> decide)), fun e₀ h => by cases h; cases vo <;> decide +kernel, trivial⟩, fun _ h => nomatch h⟩

/-- **`return 1.0;` starts a full expression that matches at the flag**
(`exprMatch_start`): the code of `1.0`, then the lowered `ret`, whose
result is of `double`'s lowered type (`retR_start`). Either `vo`
supplies the invariant. -/
example {vo : Bool} {fn : Lc.Func} (h : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn)
    {us : List Lc.Unit} {ρ : Cfg.Temps} {σ : Slots} {m : C.Mem} {n code r n₁}
    (hl : LowRAt dblX.E true oneD n code r n₁) :
    FullMAt true us dblX (.src oneD) .ret .stop m (code ++ [.ret r]) .stop
      { unit := 0, fn, slots := σ, temps := ρ } ∧ r.map (·.1) = some (.flt .f64) := by
  have hA := dbl_actR h us ρ σ
  refine ⟨exprMatch_start hA rfl (ret_tinv (vo := vo) m) (.ret (fun _ h => nomatch h) hl (.stop rfl rfl)), ?_⟩
  have hr := retR_start hA rfl (ret_tinv (vo := vo) m) (fun _ h => nomatch h) hl
  have : sigOf? dblUnit.enums Target.x86_64_linux (Frontend.Slice.defType dblFn dblAct.body) true = some { params := [], ret := some (.flt .f64) } := by decide
  have hsig := (func_inv h (by decide)).2.1
  rw [this] at hsig
  exact hr.1.trans (by show fn.sig.ret = _; rw [← Option.some.inj hsig])

/-! ### A floating initialiser -/

/- `double d = 1;` in an `int` function: at the flag the converted
operand (`itof`) is stored by an `init` of `double`'s lowered type;
without it the lowering refuses the object's type. The function's
result is an `int`, so the refusal is the initialiser's. -/
#guard typedAt "int f(void) { double d = 1; return !d; }" = some (false, true)
#guard bodyTagsF "int f(void) { double d = 1; return !d; }" "f" =
  ["scope [0]", "set itof", "init VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64)",
   "load VerifiedCC.IR.Sty.flt (VerifiedCC.C.FFmt.f64) char", "set lnot", "ret value", "end"]
#guard bodyTagsAny "int f(void) { double d = 1; return !d; }" "f" =
  ["VerifiedCC.Compile.CompileError.internal \"lower\" \"a type outside the lowering's scalar types\""]

/-- The use of an initialiser of a `double` object at the flag: its
address, then the store of the floating value (`FullRAt.init`). -/
example {G : Cfg.Ctx} {rt : Option Sty} {b : C.BlockId} {v : Expr (.flt .f64)} {n : Nat} (hb : G.slot 0 = some b) :
    FullRAt true G rt dblX (.init b 0 dblTy) (.initRest b dblTy [] .stop) (some ⟨.flt .f64, v⟩) n
      ([] ++ [.instr (.init (.slot 0) v 8)] ++ (([] : List St).flatMap flatS ++ [])) .stop :=
  .init hb (by decide) (by decide) .zero (LowIsAt.nil (n := n)) (.stop rfl rfl) (by decide) (by decide)

/-- Without the flag no initialiser of a `double` object is related. -/
example {G : Cfg.Ctx} {rt : Option Sty} {X : SCtx} (hT : X.E.T = Target.x86_64_linux) {b off ty₀ rest k}
    {v : Expr (.flt .f64)} {n tail B} :
    ¬ FullR G rt X (.init b off dblTy) (.initRest b ty₀ rest k) (some ⟨.flt .f64, v⟩) n tail B := by
  intro h
  cases h with
  | init _ ht => rw [hT] at ht; simp [styOf?, dblTy, QualType.ty, CType.nonAtomic] at ht

/-- `const double`, an initialised subobject `Typed.initStep` admits since
#870 (`flt?` takes the slice's qualifiers, `sliceQuals`). -/
def cDblTy : Ast.QualType := .mk (.float .double) { const := true } none

/-- `volatile double`, refused as an initialised subobject by
`Typed.initStep` (`sliceQuals` excludes `volatile`, #1004); the
lowering refuses its initialisation too (`initI`: a volatile floating
access is outside `volOk`). -/
def vDblTy : Ast.QualType := .mk (.float .double) { volatile := true } none

/-- The match's guard, `initTy`, independently of the scalar lowering: at
the flag `const double` lowers (`styOf?`) and is admitted; `volatile
double` lowers, but no initialiser's value of that type is related
(`FullRAt.init`). -/
example : styOf? #[] Target.x86_64_linux cDblTy.ty true = some (.flt .f64) ∧ initTy #[] true cDblTy = true ∧
    styOf? #[] Target.x86_64_linux vDblTy.ty true = some (.flt .f64) ∧ initTy #[] true vDblTy = false := by decide

example {G : Cfg.Ctx} {rt : Option Sty} {X : SCtx} {b off ty₀ rest k} {v : Expr (.flt .f64)} {n tail B} :
    ¬ FullRAt true G rt X (.init b off vDblTy) (.initRest b ty₀ rest k) (some ⟨.flt .f64, v⟩) n tail B := by
  intro h
  cases h with
  | init _ _ _ _ _ _ hi =>
    revert hi; simp [initTy, vDblTy, VerifiedCC.Frontend.Typed.atomBase, CType.nonAtomic, QualType.ty, VerifiedCC.Frontend.Slice.QualType.sliceV?, VerifiedCC.Frontend.Slice.QualType.flt?, VerifiedCC.Frontend.Slice.CType.sliceV?]; decide

/-! ### A decided floating loop condition -/

/-- `0.5` and `-0.0` as C values: true and false (C17 6.8.5p4: the loop
runs while the controlling expression compares unequal to 0). -/
theorem half_truth (m : C.Mem) : C.truth m (.f64 0x3FE0000000000000) = some true := by
  simp only [C.truth, C.fltTruth]; decide +kernel

theorem negZero_truth (m : C.Mem) : C.truth m (.f64 0x8000000000000000) = some false := by
  simp only [C.truth, C.fltTruth]; decide +kernel

/-- `while (c) ;` with the floating condition decided true: the match
runs the body's `block` after the test's `skip` (`DecRAt.whileCond`). -/
example {us : List Lc.Unit} {a' : Lc.Act} {m : C.Mem} {fp} {n₀ code n b n₂} {K : Lc.Cont} {x : Expr (.flt .f64)}
    (hl : LowRAt dblX.E true oneD n₀ code (some ⟨.flt .f64, x⟩) n) (hb : LowSAt true dblX.loopBody .null n b n₂)
    (hk : LowKAt true dblX .stop (kflat K).1 (kflat K).2) :
    FullMAt true us dblX.loopBody (.val (.f64 0x3FE0000000000000) fp) (.whileCond oneD .null) .stop m [.block b]
      (.loop (.seq (.seq (seqList (code ++ [])) (testIte ⟨.b32, true, .ftruth x⟩)) (.block b)) K) a' :=
  .inr (.inl ⟨_, _, true, rfl, half_truth m, .whileCond hl .flt hb hk⟩)

/-- Decided false, at `-0.0`: the match leaves the loop (`exit 0`). -/
example {us : List Lc.Unit} {a' : Lc.Act} {m : C.Mem} {fp} {n₀ code n b n₂} {K : Lc.Cont} {x : Expr (.flt .f64)}
    (hl : LowRAt dblX.E true oneD n₀ code (some ⟨.flt .f64, x⟩) n) (hb : LowSAt true dblX.loopBody .null n b n₂)
    (hk : LowKAt true dblX .stop (kflat K).1 (kflat K).2) :
    FullMAt true us dblX.loopBody (.val (.f64 0x8000000000000000) fp) (.whileCond oneD .null) .stop m [.exit 0, .block b]
      (.loop (.seq (.seq (seqList (code ++ [])) (testIte ⟨.b32, true, .ftruth x⟩)) (.block b)) K) a' :=
  .inr (.inl ⟨_, _, false, rfl, negZero_truth m, .whileCond hl .flt hb hk⟩)

/-- The end of the body of `while (1.0) ;`: the continuation runs the
next iteration's test on the floating truth value (`LowKAt.loopWhile`,
`TestSAt` at the flag). -/
example {n code n₁} {x : Expr (.flt .f64)} (hl : LowRAt dblX.E true oneD n code (some ⟨.flt .f64, x⟩) n₁) :
    LowKAt true dblX.loopBody (.loopWhile oneD .null .stop) []
      (.block (.loop (.seq (.seq (seqList (code ++ [])) (.ite (Expr.ftruth x) .skip (.exit 0))) (.block .skip)) .stop)) :=
  .loopWhile (.stop rfl rfl) (.mk (.mk hl .flt)) .null rfl

/-! ### The expression match at the flag -/

/-- `exprMatchAt true`'s current match is one of its three cases:
`FullMAt true` with `MemEq`, `MidMAt true`, or `InitVolMAt true`. -/
example {us : List Lc.Unit} {X : SCtx} {e c k a m mL code B a'} :
    (exprMatchAt true us).cur X e c k a m mL code B a' ↔
      (FullMAt true us X e c k m code B a' ∧ C.Mem.MemEq m mL) ∨ MidMAt true us X e c k m mL code B a' ∨
        InitVolMAt true us X e c k m mL code B a' :=
  Iff.rfl

/-- Its suspended match after a call: whatever value fits the
destination fills the call's hole, and the result is `FullMAt true`. -/
example {us : List Lc.Unit} {X : SCtx} {e c k a dst code B a'} :
    (exprMatchAt true us).susp X e c k a dst code B a' ↔
      ∀ fp e' v m, C.PlugRet e (.hole fp) (.val v fp.settleCall) e' → DstOK dst v →
        FullMAt true us X e' c k m code B (a'.setDst dst v) :=
  Iff.rfl

/-- A combined redex between its lowered load and store, at the flag
(`MidHAt … true`, as the floating ones are), is a `MidMAt true` match:
the redex at the top, its own code, then the full expression's use. -/
example {us : List Lc.Unit} {X : SCtx} {h : C.RExpr} {c k m mL B a'} {ρ₀ n₀ cs r₀ n₀'}
    (hh : MidHAt (a'.ctx us) ρ₀ m X.E.P.enums X.E.P.composites true h n₀ a'.temps mL cs r₀ n₀')
    (hf : FullRAt true (a'.ctx us) a'.fn.sig.ret X c k r₀ n₀' [] B) :
    MidMAt true us X h c k m mL (cs ++ []) B a' :=
  ⟨n₀, cs ++ [], r₀, n₀', [], ⟨fun x => x, h, ρ₀, n₀, cs, r₀, n₀', [], CStep.IsCtx.id, rfl, rfl, hh,
    fun _ _ _ _ hk _ => by simpa using hk⟩, by simp, hf⟩

example (us : List Lc.Unit) : ResumesExt (exprMatchAt true us) ∧ ResumesInt (exprMatchAt true us) :=
  ⟨exprMatch_resumesExt us, exprMatch_resumesInt us⟩

end VerifiedCC.Proof.Lower.MatchAtTests
