/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwnMore
import VerifiedCC.Proof.Lower.ExprFlt
import VerifiedCC.Proof.Lower.ExprMidEnterAll
import VerifiedCC.Proof.Lower.ExprMidEnterBf
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.C.OpaqueFacts

/-!
# Tests of the match with the flag on

Regressions for `MRAt`'s floating constructors and `ArgsTy`, and for
catching up and decomposing with the flag, which the executable tests of
the lowering (`LowerTests.lean`) do not reach:

- a floating compound assignment's match has the result the lowering
  stores back, the temporary of the conversion to the object's type, not
  the value it loaded (C17 6.5.16p3: the value of the left operand after
  the assignment);
- with the flag, an argument of a `double` expression must be a binary64
  value (`FltOk`; `ValOk` says nothing of a floating type), so a binary32
  value that the prototype's conversion should have widened (C17
  6.5.2.2p7) does not match, in `ArgsTy` and in the call match itself;
- `x++` of a floating object has the value loaded, `++x` the value stored
  (C17 6.5.2.4p2, 6.5.3.1p2);
- `x && y` of floating operands: the branch tests `ftruth x` (`CondRAt.flt`)
  and the result is `ftruth y` (`TruthRAt.flt`), an `int` (C17 6.5.13);
- a `float` and a `double` constant, which the lowering gives no code,
  are caught up on: C evaluates each to the lowered constant's bit
  pattern, of its format (`fconst_cu`; C17 6.4.4.2p5);
- `-x` of a floating operand whose code has run is a head whose own code
  is the `fneg`, and it matches as the node (`OwnAt.toMR`);
- `-x` of a floating object `x` whose load has not run decomposes at the
  load, with the `fneg` after it (`dec_fneg`);
- the condition `ftruth x` of a floating `x` is C's truth value: `-0.0`
  is false and a NaN true (C17 6.3.1.2, 6.8.4.1p2; `eval_ftruth`);
- `x && y` with `x` a floating `-0.0` takes C's `Red.logAndL` to `0`
  without evaluating `y`, and matches the lowered `set` of 0 (C17
  6.5.13p4; `ite_logAnd` from `ready_ftruth`); through the head's code,
  the `ite` on `ftruth x` leaves only that `set` (`head_of_readyD` with
  `CondRAt.flt`);
- `(double)5ul` matches as `itof` of the unsigned lowered operand, and
  not of a signed one (`MRAt.fltConv` carries the operand's `ValOk`);
- a floating value converted to `unsigned char` is the lowering's
  `ftoi` of the type's width and signedness (`fltToInt_S`), and
  `(unsigned char)300.0` is undefined in both (C17 6.3.1.4p1);
- in a floating compound assignment, the lowered conversion back is C's
  (`lcv_conv`): `2.5` to `int` is `2`; and `3e9` has none to `int` in C
  either (`conv_lcv`), the `RedUB.fcompoundBack` of `int i = 0; i += 3e9;`
  (C17 6.3.1.4p1); the conversion of `16777217` to `float` rounds to
  `16777216` in both (6.3.1.4p2);
- the stages of `int i = 0; i += y` with `y` a signalling NaN take
  either of the sums C permits: a sum of `+0.0` reaches the store, which
  is C's step to `0` (`Red.fcompound`), and a quiet-NaN sum leaves the
  `ftoi` back with no step, so the redex is undefined (`fcompStage_stuck`,
  `RedUB.fcompoundBack`; C17 6.3.1.4p1);
- `float x = 0x1p24f; x += -16777217.0;` goes from the lowered load to
  the store through the flag-indexed interfaces (`enter_fcompound`,
  `MidHAt.step`, the `fconv` both ways): the sum is the `double` `-1.0`,
  converted back to `-1.0f`, C's value and the lowered result
  (6.5.16.2p3); narrowing the right operand first would give `+0.0f`.
  The same path for `int i = 3; i += 2.5;` takes the `itof` and the
  `ftoi` to `5`. Both require C's step, of a redex that is not undefined
  (`¬ Wrongs`);
- `d += (d = 3.0, 4.0)` is undefined at the load: the read conflicts with
  the right operand's write (`fcompound_load`; C17 6.5p2);
- `double d = 0.0; d += y` with `y` a signalling NaN goes through the
  same path for either permitted sum, `+0.0` or a quiet NaN: C's step
  is to the sum the `farith` chose (`fcomp_nan_path`);
- `float d = 0.0f; d--;` goes through `enter_fincDec` and `MidHAt.step`:
  the store stores `-1.0f`, and C's step is to the loaded `+0.0f`;
  `double d = 0.0; ++d;` the same way to the stored `1.0`; and when that
  store has no step (as of a read-only object, C17 6.7.3p6), C's redex
  goes wrong (`Wrongs`);
- in a synthetic redex whose left operand's footprint holds an
  unsettled write of the object, the lowered store has a step while C's
  redex is `RedWrong` (C17 6.5p2, `WriteClash`);
- with `double d = 0.0;`, the lowered store of `d++` stores `1.0`, and
  is C's step to the loaded `+0.0` (`fincStage_store`; C17 6.5.2.4p2,
  6.5.3.1p2);
- the heads at the flag: a `double` load and a floating `-x` are heads
  with `HeadOKAt true` through `own_headOK`, and `StepParts`' head parts
  hold at `true`; a floating conversion's own code starts with its
  instruction (`OwnAt.headOf`); `d = v` of a `double` is C's
  `Red.assign`, storing the lowered value, with that value as its result
  (C17 6.5.16p3), and through `own_headOK` its store advances to a match
  of the stored value; the copy of a `double` `?:`'s chosen value
  advances to a match of the node's temporary (6.5.15p4); synthetic redexes `(int)x` of a `double` `x`, and a
  `double` comparison, whose operands caught up to integer values go
  wrong (C17 6.3.1.4p1, 6.5.8p3; `conv_flt_wrongs`, `cmp_nonInt_wrongs`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.MatchTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.Lower

/-- A floating compound assignment matches with the stored temporary
`n₂ + 3` as its result. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {op ak lv rv ct tc fc ty kl kr n cl a n₁ cr f er n₂ tl al o y z fe}
    (hl : MLAt X G ρ m true kl n cl a n₁) (hr : MRAt X G ρ m true kr n₁ cr (some ⟨.flt f, er⟩) n₂)
    (hs : Seq2 cl kr) (h₁ : styOf? X.P.enums X.T lv.ty.ty true = some tl) (h₂ : styOf? X.P.enums X.T ct.ty true = some (.flt f))
    (h₃ : lv.ty.ty ≠ .int .bool) (h₄ : C.alignOf X.T X.P.enums lv.ty.ty = some al) (h₅ : C.arithFltOf X.T ak = some f)
    (h₆ : fbinOf op = some o) (hy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) y)
    (hz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) z) :
    MRAt X G ρ m true (.op (.compoundAssign op ak lv rv ct tc fc fe) ty [kl, kr]) n
      (cl ++ cr ++ [.instr (.load (⟨n₂⟩ : Temp tl) a al (readKind X.T X.P.enums lv.ty)), y,
        .instr (.farith ⟨n₂ + 2⟩ o (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), z,
        .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp tl)) al)])
      (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4) :=
  .fcompound hl hr hs h₁ h₂ h₃ h₄ h₅ h₆ hy hz

/-- An unqualified `double`. -/
def dblQ : QualType := .mk (.float .double) {} none

/-- An expression of type `double`. -/
def dblE : Ast.Expr := .mk (.floatConst (.binary64 0)) dblQ default default

/-- With the flag, a binary64 argument of a `double` expression has its type. -/
example  {es : Array EnumInfo}: ArgsTy es true [dblE] [⟨.flt .f64, .temp ⟨0⟩⟩] := by
  show Pw (fun (e : Ast.Expr) (v : AExpr) => ValOkAt es true e.ty (some v) ∧ FltOk es e.ty (some v)) _ _
  have hs : Frontend.Slice.QualType.sliceV? es dblQ = none := rfl
  exact .cons ⟨(fun τ hτ => by change Frontend.Slice.QualType.sliceV? es dblQ = some τ at hτ; rw [hs] at hτ; cases hτ),
    fltOk_styOf (ty := dblQ) rfl _⟩ .nil

/-- A binary32 argument of a `double` expression does not. -/
theorem f32_notDbl {es : Array EnumInfo} : ¬ ArgsTy es true [dblE] [⟨.flt .f32, .temp ⟨0⟩⟩] := by
  intro h
  cases h with
  | cons h _ =>
    obtain ⟨v, hv, hs⟩ := h.2 .double (by decide)
    cases hv
    nomatch hs

/-- The argument types of a call's match. -/
theorem call_argsTy {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl fn args fty gen ty kf ks n code r n'}
    (h : MRAt X G ρ m fl (.op (.call fn args fty gen) ty (kf :: ks)) n code r n') :
    ∃ pre dst callee sig vs, code = pre ++ [.instr (.call dst callee sig vs)] ∧ ArgsTy X.P.enums fl args.toList vs := by
  cases h with
  | callVoid _ _ _ _ _ hty _ => exact ⟨_, _, _, _, _, rfl, hty⟩
  | callVal _ _ _ _ _ hty _ => exact ⟨_, _, _, _, _, rfl, hty⟩

/-- With the flag, no call of a `double` argument matches code passing a
binary32 value: both call constructors ask for `ArgsTy true`. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fn fty gen ty kf ks n pre dst callee sig r n'}
    (h : MRAt X G ρ m true (.op (.call fn #[dblE] fty gen) ty (kf :: ks)) n
      (pre ++ [.instr (.call dst callee sig [⟨.flt .f32, .temp ⟨0⟩⟩])]) r n') : False := by
  obtain ⟨pre', dst', callee', sig', vs, hc, hty⟩ := call_argsTy h
  have hl := congrArg List.getLast? hc
  simp at hl
  obtain ⟨-, -, -, rfl⟩ := hl
  exact f32_notDbl hty

/-- `x++` of a floating object: the value loaded, `n₁`. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {inc lv ak ct ty kl n cl a n₁ f al fe}
    (hl : MLAt X G ρ m true kl n cl a n₁) (h₁ : styOf? X.P.enums X.T lv.ty.ty true = some (.flt f))
    (h₂ : styOf? X.P.enums X.T ct.ty true = some (.flt f)) (h₃ : C.alignOf X.T X.P.enums lv.ty.ty = some al)
    (h₄ : C.arithFltOf X.T ak = some f) :
    MRAt X G ρ m true (.op (.incDec false inc lv ak ct fe) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.flt f)) a al (readKind X.T X.P.enums lv.ty)),
        .instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp ⟨n₁⟩) (fltOneE f)),
        .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)])
      (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 2) :=
  .fincDec hl h₁ h₂ h₃ h₄

/-- `++x` of a floating object: the value stored, `n₁ + 1`. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {inc lv ak ct ty kl n cl a n₁ f al fe}
    (hl : MLAt X G ρ m true kl n cl a n₁) (h₁ : styOf? X.P.enums X.T lv.ty.ty true = some (.flt f))
    (h₂ : styOf? X.P.enums X.T ct.ty true = some (.flt f)) (h₃ : C.alignOf X.T X.P.enums lv.ty.ty = some al)
    (h₄ : C.arithFltOf X.T ak = some f) :
    MRAt X G ρ m true (.op (.incDec true inc lv ak ct fe) ty [kl]) n
      (cl ++ [.instr (.load (⟨n₁⟩ : Temp (.flt f)) a al (readKind X.T X.P.enums lv.ty)),
        .instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp ⟨n₁⟩) (fltOneE f)),
        .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)])
      (some ⟨.flt f, .temp ⟨n₁ + 1⟩⟩) (n₁ + 2) :=
  .fincDec hl h₁ h₂ h₃ h₄

/-- `x && y` of floating operands, `x` evaluated: the `ite` on `ftruth x`,
and in its true branch `y`'s code and its truth value `ftruth y` set into
the result temporary. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {a b ty ka n ca f x n₁ cb f' y n₃}
    (ha : MRAt X G ρ m true ka n ca (some ⟨.flt f, x⟩) n₁) (hb : LowRAt X true b (n₁ + 1) cb (some ⟨.flt f', y⟩) n₃) :
    MRAt X G ρ m true (.op (.logAnd a b) ty [ka]) n
      (ca ++ [] ++ [.ite (.ftruth x) (seqList (cb ++ [.instr (.set (⟨n₁⟩ : Temp .cint) (.ftruth y))]))
        (.instr (.set (⟨n₁⟩ : Temp .cint) (constOf .b32 true 0)))])
      (some ⟨.cint, .temp ⟨n₁⟩⟩) n₃ :=
  .logAnd ha .flt hb .flt

/-- An unqualified `float`. -/
def fltQ : QualType := .mk (.float .float) {} none

/-- A `double` constant, `1.0`: C evaluates it to its bit pattern, the
value of the lowered `fconst`, a binary64 value of the lowered type. -/
example {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    (hT : L.target = Target.x86_64_linux) :
    CU L a G ρ (.src (.mk (.floatConst (.binary64 0x3FF0000000000000)) dblQ default default)) m
      (some ⟨.flt .f64, .fconst (f := .f64) 0x3FF0000000000000⟩) :=
  fconst_cu (es := #[]) hT rfl rfl rfl

/-- A `float` constant, `1.0f`: the same, a binary32 value. -/
example {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    (hT : L.target = Target.x86_64_linux) :
    CU L a G ρ (.src (.mk (.floatConst (.binary32 0x3F800000)) fltQ default default)) m
      (some ⟨.flt .f32, .fconst (f := .f32) 0x3F800000⟩) :=
  fconst_cu (es := #[]) hT rfl rfl rfl

/-- `-x` of a floating operand whose code has run: the head's own code is
the `fneg` into the next temporary, and the head matches as the node. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {ak e ty k n f x n₁}
    (h : MRAt X G ρ m true k n [] (some ⟨.flt f, x⟩) n₁) (hk : C.arithFltOf X.T ak = some f) :
    MRAt X G ρ m true (.op (.unary .neg ak e) ty [k]) n [.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))]
      (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  OwnAt.toMR (.fneg h hk)

/-- `-x` of a floating object `x` whose designator is evaluated but whose
load has not run: the decomposition's head is the load, and the `fneg`
follows it. -/
example {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {vo : Bool} {ak e ty x xty kl n p n₁ f al cf fe}
    (hl : MLAt X G ρ m true kl n [] p n₁) (hs : styOf? X.P.enums X.T xty.ty true = some (.flt f))
    (hal : C.alignOf X.T X.P.enums x.ty.ty = some al) (hv : x.ty.quals.volatile = false) (hk : C.arithFltOf X.T ak = some f)
    (hen : convKind X x cf = .entry → ∃ s, p = .slot s)
    (hg : Progress.GR L a (.op (.unary .neg ak e) ty [.op (.conv .lvalue x cf fe []) xty [kl]]))
    (ht : TRAt Y ⟨true, vo, false, false, false⟩ (.op (.unary .neg ak e) ty [.op (.conv .lvalue x cf fe []) xty [kl]]) false) :
    DecompAt L a X G Y ρ m ⟨true, vo, false, false, false⟩ (.op (.unary .neg ak e) ty [.op (.conv .lvalue x cf fe []) xty [kl]]) n
      ([] ++ [.instr (.load (⟨n₁⟩ : Temp (.flt f)) p al (convKind X x cf))] ++
        [.instr (.set (⟨n₁ + 1⟩ : Temp (.flt f)) (.fneg (.temp ⟨n₁⟩)))])
      (MRPAt X G true n (some ⟨.flt f, .temp ⟨n₁ + 1⟩⟩) (n₁ + 2)) false :=
  dec_fneg (MRAt.load hl hs hal hv hen) hk (fun _ hg' ht' => DecompAt.own (.load hl hs hal hv hen) hg' ht') hg ht

/-- `ftruth` of `-0.0` is 0, C's truth value of `-0.0`, false. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    (Expr.ftruth (.fconst (f := .f64) 0x8000000000000000)).eval G ρ = some (.int 0) ∧
      C.truth m (.f64 0x8000000000000000) = some false := by
  have h : C.truth m (.f64 0x8000000000000000) = some false := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨eval_ftruth (G := G) (ρ := ρ) ⟨rfl, by simp [TyOK]⟩ h, h⟩

/-- `ftruth` of a quiet NaN is 1, C's truth value of a NaN, true. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    (Expr.ftruth (.fconst (f := .f64) 0x7FF8000000000000)).eval G ρ = some (.int 1) ∧
      C.truth m (.f64 0x7FF8000000000000) = some true := by
  have h : C.truth m (.f64 0x7FF8000000000000) = some true := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨eval_ftruth (G := G) (ρ := ρ) ⟨rfl, by simp [TyOK]⟩ h, h⟩

/-- A `double` to `unsigned char` is the lowering's `ftoi` to the
unsigned byte. -/
example (v : C.Val) : C.fltToInt Target.x86_64_linux .uchar .f64 v = fltToIntS .b8 false .f64 v :=
  fltToInt_S rfl rfl _ _

/-- `(unsigned char)300.0` is undefined, and `(unsigned char)255.5` is
255. -/
example : fltToIntS .b8 false .f64 (.f64 0x4072C00000000000) = none ∧
    fltToIntS .b8 false .f64 (.f64 0x406FF00000000000) = some 255 := by decide +kernel

/-- `x && y` with `x` a floating `-0.0`, ready: C's `Red.logAndL` gives
`0`, `y` not evaluated (C17 6.5.13p4), and the lowered `ite`'s false
branch, the `set` of 0, matches it. -/
example {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m m₀ : C.Mem}
    {x y : Ast.Expr} {ty : QualType} {fp : C.Footprint} {e : Expr (.flt .f64)} {n n₂ n₃ cb vb sb}
    (hv : ValR G ρ (.f64 0x8000000000000000) (some ⟨.flt .f64, e⟩)) (hn : n ≤ n₂)
    (hy : LowRAt X true y (n₂ + 1) cb (some vb) n₃) (hsb : TruthRAt ⟨n₂⟩ true vb sb) :
    C.Red ⟨L, a⟩ (.op (.logAnd x y) ty [.val (.f64 0x8000000000000000) fp]) m (.val (.int 0) fp.settle) m ∧
      MRAt X G ρ m₀ true (.val (.int 0) fp.settle) n [.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0))]
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃ := by
  have h : C.truth m (.f64 0x8000000000000000) = some false := by unfold C.truth; dsimp only; decide +kernel
  exact ite_logAnd (ready_ftruth hv h) hn hy hsb (eval_ftruth hv h) rfl

/-- The same through the head's lowered code: `x && y` with `x` a
floating `-0.0` whose code has run has no condition code (`CondRAt.flt`),
and the step of its `ite` on `ftruth x` leaves only the `set` of 0, the
right operand's code `cb` not run (`head_of_readyD`). -/
example {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {x y : Ast.Expr} {ty : QualType} {fp : C.Footprint} {e : Expr (.flt .f64)} {n n₂ n₃ cb vb sb}
    (hv : ValR G ρ (.f64 0x8000000000000000) (some ⟨.flt .f64, e⟩)) (he : ReadsBelow n₂ e) (hn : n ≤ n₂)
    (hy : LowRAt X true y (n₂ + 1) cb (some vb) n₃) (hsb : TruthRAt ⟨n₂⟩ true vb sb) :
    AdvAt X L a G true ρ (.op (.logAnd x y) ty [.val (.f64 0x8000000000000000) fp]) m m n
      [.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0))] (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃ := by
  have h : C.truth m (.f64 0x8000000000000000) = some false := by unfold C.truth; dsimp only; decide +kernel
  have hd := head_of_readyD (L := L) (a := a) (nd := .logAnd x y) (ty := ty) (ka := .val (.f64 0x8000000000000000) fp) (rr := some ⟨.cint, .temp ⟨n₂⟩⟩)
    (n' := n₃) (s := .ite (.ftruth e) (seqList (cb ++ [sb]))
      (.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0)))) (rest := [])
    trivial (MRAt.val (m := m) hv (.some he) hn) .flt (.inl ⟨_, _, .refl, hv⟩) rfl
    (fun w fp hr hn => logAnd_ready hr hn hy hsb) (fun _ w fp hr hn => .logAndReady hr hn hy hsb)
  simpa [flatS] using hd.1 ρ m _ (.ite (eval_ftruth hv h) rfl)

/-- An unqualified `unsigned long`. -/
def ulongQ : QualType := .mk (.int .ulong) {} none

/-- The constant `5ul`, a typed `unsigned long` value. -/
def five : Ast.Expr := .mk (.intConst 5) ulongQ .rvalue default

/-- `(double)5ul` with its operand lowered unsigned matches as `itof`. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} (hT : X.T = Target.x86_64_linux) {fp n}
    (hv : ValR G ρ (.int 5) (some ⟨.int .b64 false, constOf .b64 false 5⟩)) :
    MRAt X G ρ m true (.op (.conv .cast five false false []) dblQ [.val (.int 5) fp]) n
      [.instr (.set (⟨n⟩ : Temp (.flt .f64)) (.itof (constOf .b64 false 5)))] (some ⟨.flt .f64, .temp ⟨n⟩⟩) (n + 1) :=
  .fltConv (.inr (.inr (.inr (.inr rfl)))) (.val hv (.some .const) (Nat.le_refl _)) (by rw [hT]; rfl)
    (fun h => by cases h) .itof ⟨fun τ hτ => ⟨_, rfl, by cases hτ; rfl⟩, fun k hk => by cases hk⟩

/-- `(double)5ul` with its operand lowered signed does not match: the
conversion's match asks the operand's `ValOk`, of the unsigned type. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {k : C.RExpr} {n r n'}
    {x : Expr (.int .b64 true)} :
    ¬ MRAt X G ρ m true (.op (.conv .cast five false false []) dblQ [k]) n
      [.instr (.set (⟨n⟩ : Temp (.flt .f64)) (.itof x))] r n' := by
  intro h
  generalize hc : [Lc.Stmt.instr (.set (⟨n⟩ : Temp (.flt .f64)) (.itof x))] = c at h
  cases h with
  | fltConv _ _ _ _ hst hv =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [List.singleton_eq_append_iff] using hc
    cases hst
    obtain ⟨_, h₁, h₂⟩ := hv.1 (.int .ulong) rfl
    cases h₁; cases h₂
  | convInt _ _ hs | convPtr _ _ hs =>
    simp only [dblQ, QualType.ty, styOf?, Option.map_eq_some_iff] at hs
    obtain ⟨_, -, h⟩ := hs; cases h

/-! ### The floating combined redexes' conversions -/

/-- `2.5` converts back to `int` as `2`, in C as in the lowered `ftoi`. -/
example (m : C.Mem) :
    C.Conv Target.x86_64_linux default m .assign (.float .double) (.int .int) (.f64 0x4004000000000000) m (.int 2) :=
  lcv_conv (t₁ := .flt .f64) (t₂ := .int .b32 true) (by decide) (by decide) (fun h => by cases h)
    (fun h => by cases h) (.inl rfl) (.ftoi (by decide +kernel))

/-- `3e9` has no conversion back to `int` in C (`int i = 0; i += 3e9;`), as
the lowered `ftoi` has no value. -/
example (m : C.Mem) : ¬ ∃ m' v,
    C.Conv Target.x86_64_linux default m .assign (.float .double) (.int .int) (.f64 0x41E65A0BC0000000) m' v := by
  rintro ⟨m', v, h⟩
  obtain ⟨-, hv⟩ := conv_lcv (FltConvR.ftoi (x := (.temp ⟨0⟩ : Expr (.flt .f64))) (w := .b32) (s := true) (n := 1))
    (by decide) (by decide) (fun h => by cases h) (fun h => by cases h) (.inr rfl) h
  cases hv with
  | ftoi hr =>
    have h0 : fltToIntS .b32 true .f64 (.f64 0x41E65A0BC0000000) = none := by decide +kernel
    rw [h0] at hr; cases hr

/-- `16777217` converts to `float` as `16777216` (rounded to nearest),
in C as in the lowered `itof`. -/
example (m : C.Mem) :
    C.Conv Target.x86_64_linux default m .usualArith (.int .int) (.float .float) (.int 16777217) m (.f32 0x4B800000) := by
  have h : intToFltS true .f32 16777217 = .f32 0x4B800000 := by decide +kernel
  rw [← h]
  exact lcv_conv (t₁ := .int .b32 true) (t₂ := .flt .f32) (by decide) (by decide) (fun h => by cases h)
    (fun h => by cases h) (.inr ⟨rfl, _, rfl⟩) .itof

/-! ### The floating combined redexes' stages -/

section FStages
open VerifiedCC.Proof.CStep

variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {a : Expr .ptr} {al : Nat}
  {er : Expr (.flt .f64)} {l r : Ast.Expr} {ct ty : QualType} {tc fc : ConvKind} {fe : Bool}
  {p : C.Ptr} {f₁ f₂ fp : C.Footprint} {m m₁ : C.Mem} {b : C.BlockId} {off : Nat} {k : ArithKind}

/-- A signalling NaN and the default quiet NaN, of binary64. -/
def sNaN64 : BitVec 64 := 0x7FF0000000000001
def qNaN64 : BitVec 64 := 0x7FF8000000000000

/-- `int i = 0; i += y`'s conversions, the loaded `i` in temporary 0:
`itof` of it into temporary 1, `ftoi` of the sum (temporary 2) into
temporary 3. -/
abbrev icy : St := .instr (.set (⟨1⟩ : Temp (.flt .f64)) (.itof (.temp (⟨0⟩ : Temp (.int .b32 true)))))
abbrev icz : St := .instr (.set (⟨3⟩ : Temp (.int .b32 true)) (.ftoi (.temp (⟨2⟩ : Temp (.flt .f64)))))

theorem itof_zero : LCv (.int .b32 true) (.flt .f64) (.int 0) (.f64 0) := by
  have h : intToFltS true .f64 0 = .f64 0 := by decide +kernel
  rw [← h]; exact .itof

/-- `int i = 0; i += y` with `y` a signalling NaN, when the sum the
`farith` chose is `+0.0` (a result `BinPermitted` allows of a NaN
operand), with no operand footprint and the C store of `i` possible: the
stages reach the store, whose value is `0`, and the lowered store is
C's step to `0` (`Red.fcompound`, through `lcv_conv`). The redex is also
undefined, by the quiet-NaN choice below, so this checks the step
itself rather than `fcompStage_store`'s disjunction. -/
example (hty : FCompTy L.target (L.enums A.unit) k .add l ct tc fc (.int .b32 true) .f64 .add) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf (.int .b32 true), al))
    (hl : m.LoadV (Cfg.chunkOf (.int .b32 true)) al p b off m₁ (.int 0))
    (hst₀ : ∃ m', m₁.Store (Cfg.chunkOf (.int .b32 true)) al p (.int 0) b off m')
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow 0 a) {ρ'' : Cfg.Temps} {m₄ : C.Mem}
    (hs : InstrStep G ((((fcT₁ ρ 0 (.int .b32 true) (.int 0)).set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0)).set
      ⟨.flt .f64, ⟨2⟩⟩ (.f64 0)).set ⟨.int .b32 true, ⟨3⟩⟩ (.int 0)) (.store a (.temp (⟨3⟩ : Temp (.int .b32 true))) al) m₁ ρ'' m₄) :
    C.Red ⟨L, A⟩ (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 sNaN64) []) m
        (.val (.int 0) ([] ++ [] ++ [⟨false, b, off, 4, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩,
          ⟨true, b, off, 4, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩])) m₄ := by
  have hst : FCompStage ρ 0 a al (.int .b32 true) .add er icy icz (.f64 sNaN64) (.int 0)
      (fcompSets 0 a al (.int .b32 true) .add er icy icz).tail.tail.tail _ :=
    .s₄ (zv := .f64 0) (zv' := .int 0) itof_zero (.f64 rfl (by decide +kernel)) (.ftoi (by decide +kernel))
  have hnc : C.CompoundNoConflict [] ⟨false, b, off, (Cfg.chunkOf (.int .b32 true)).size, false, false,
      C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩ [] :=
    ⟨fun i j f g _ hf hg ⟨_, hx, _, hy, _⟩ => by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all, fun ⟨_, _, _, hy, _⟩ => by simp at hy⟩
  cases hs with
  | store hp he hst' =>
    rw [← eval_agree (fcompStage_agree hst) _ hra, ha] at hp; cases hp
    simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
    subst he
    obtain ⟨m', hs'⟩ := hst₀
    obtain ⟨rfl, rfl⟩ := store_resolve hs' hst'
    exact C.Red.fcompound (a := .f64 0) (z := .f64 0) hv hacc hnc hl
      (lcv_conv hty.slP hty.scP hty.nbl hty.nbc (.inr ⟨hty.htc, _, rfl⟩) itof_zero) hty.kind
      (.f64 rfl (by decide +kernel))
      (lcv_conv hty.scP hty.slP hty.nbc hty.nbl (.inl hty.back) (.ftoi (by decide +kernel))) hst'
      (by simp [C.WriteClash])
/-- The other choice: the sum is a quiet NaN. The `ftoi` back to `int`
has no step, so the redex is undefined (`fcompStage_stuck`, by
`RedUB.fcompoundBack`). Under C17 6.3.1.4p1 a NaN has no integral part
that can be represented, so its conversion is undefined, this profile
not claiming Annex F (`docs/design/FLOATS.md`). -/
example (hty : FCompTy L.target (L.enums A.unit) k .add l ct tc fc (.int .b32 true) .f64 .add)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hnv : IR.NoVolHit m b off (Cfg.chunkOf (.int .b32 true)).size)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf (.int .b32 true), al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int .b32 true)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩ f₂)
    (hl : m.LoadV (Cfg.chunkOf (.int .b32 true)) al p b off m₁ (.int 0))
    (hrd : ReadsBelow 0 er) (hy : er.eval G ρ = some (.f64 sNaN64))
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow 0 a) :
    C.RedWrong ⟨L, A⟩ (fcompRedex .add k l r ct tc fc fe ty p f₁ (.f64 sNaN64) f₂) m := by
  have hst : FCompStage ρ 0 a al (.int .b32 true) .add er icy icz (.f64 sNaN64) (.int 0)
      (fcompSets 0 a al (.int .b32 true) .add er icy icz).tail.tail _ :=
    .s₃ (zv := .f64 qNaN64) itof_zero (.f64 rfl (by decide +kernel))
  refine fcompStage_stuck hty hw hpos hv hacc hnc hl .itof .ftoi hrd hy ha hra hst rfl ?_ (hnv.keep (VolKeep.loadV hl))
  rintro ⟨_, _, h⟩
  cases h with
  | set he =>
    have h0 : fltToIntS .b32 true .f64 (.f64 qNaN64) = none := by decide +kernel
    simp only [Expr.eval, Cfg.Temps.set, ite_true] at he
    simp [h0] at he

/-- `float x = 0x1p24f; x += -16777217.0;`'s conversions, the loaded `x`
in temporary 0: `fconv` of it to `double` into temporary 1, `fconv` of
the sum (temporary 2) back to `float` into temporary 3. -/
abbrev fcy : St := .instr (.fconv (⟨1⟩ : Temp (.flt .f64)) (.temp (⟨0⟩ : Temp (.flt .f32))))
abbrev fcz : St := .instr (.fconv (⟨3⟩ : Temp (.flt .f32)) (.temp (⟨2⟩ : Temp (.flt .f64))))

/-- `0x1p24f`, `-16777217.0`, `0x1p24`, `-1.0`, `-1.0f`. -/
def two24f' : BitVec 32 := 0x4B800000
def mtwo24p1 : BitVec 64 := 0xC170000010000000
def two24d : BitVec 64 := 0x4170000000000000
def mone64 : BitVec 64 := 0xBFF0000000000000
def mone32 : BitVec 32 := 0xBF800000

/-- An expression that reads no temporary has its value in any temporaries. -/
theorem evalB0 {t : Sty} {e : Expr t} {v : C.Val} (hrd : ReadsBelow 0 e) (he : e.eval G ρ = some v)
    (ρ' : Cfg.Temps) : e.eval G ρ' = some v := by
  rw [← eval_agree (fun _ h => absurd h (Nat.not_lt_zero _)) _ hrd]; exact he

/-- **`float x = 0x1p24f; x += -16777217.0;`, from the lowered load to
the store, through the flag-indexed interfaces**: the load enters
`MidHAt true` (`enter_fcompound`, `EnterOK`); `MidHAt.step` carries the
match through the `fconv` to `double`, the `farith` (the sum computed in
`double`, 6.5.16.2p3, 6.3.1.8p1: `-1.0`) and the `fconv` back; at the
store C's redex steps to `-1.0f`, the lowered result in temporary 3
(`ValR`). Converting the right operand to `float` first would round it
to `-0x1p24f` and give `+0.0f`. The interfaces conclude a C step or
undefined behaviour; of a C redex that is not undefined (`¬ Wrongs`, as
the C semantics decides: `RedUB.placed` ranges over every placement of
`m`'s blocks), the path is required to reach the store with C's step to
`-1.0f`. -/
example (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 mtwo24p1) []) m)
    (hty : FCompTy Target.x86_64_linux (L.enums A.unit) k .add l ct tc fc (.flt .f32) .f64 .add) (hv : l.ty.quals.volatile = false)
    (hal : C.alignOf Target.x86_64_linux (L.enums A.unit) l.ty.ty = some al) (hrd : ReadsBelow 0 er) (hra : ReadsBelow 0 a)
    (hq : a.eval G ρ = some (.ptr p)) (hy : ValR G ρ (.f64 mtwo24p1) (some ⟨.flt .f64, er⟩)) {mL : C.Mem}
    (hm : C.Mem.MemEq m mL) {ρ₁ : Cfg.Temps} {mL₁ mL₄ : C.Mem}
    (hdef : ¬ Wrongs L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 mtwo24p1) []) m)
    (hld : InstrStep G ρ (.load (⟨0⟩ : Temp (.flt .f32)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) mL ρ₁ mL₁)
    (hx : ρ₁ ⟨.flt .f32, ⟨0⟩⟩ = .f32 two24f')
    (hs : InstrStep G (((ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 two24d)).set ⟨.flt .f64, ⟨0 + 2⟩⟩ (.f64 mone64)).set
      ⟨.flt .f32, ⟨0 + 3⟩⟩ (.f32 mone32)) (.store a (.temp (⟨0 + 3⟩ : Temp (.flt .f32))) al) mL₁
      (((ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 two24d)).set ⟨.flt .f64, ⟨0 + 2⟩⟩ (.f64 mone64)).set
        ⟨.flt .f32, ⟨0 + 3⟩⟩ (.f32 mone32)) mL₄) :
    ∃ h', RStar L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 mtwo24p1) []) m h' m ∧
      ∃ fp mC', C.Red ⟨L, A⟩ h' m (.val (.f32 mone32) fp) mC' ∧ C.Mem.MemEq mC' mL₄ := by
  have hE : EnterOK L A G ρ m mL true (L.enums A.unit) (L.comps A.unit) (.load (⟨0⟩ : Temp (.flt .f32)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) 0
      (fcompSets 0 a al (.flt .f32) .add er fcy fcz) (some ⟨.flt .f32, .temp ⟨0 + 3⟩⟩) (0 + 4)
      (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 mtwo24p1) []) :=
    enter_fcompound rfl hT hty hv hal .fconv .fconv hrd hra (Nat.le_refl _) hq hy hm hva
  rcases hE.1 ρ₁ mL₁ hld with hwr | ⟨h', hrs, hM₁⟩
  · exact absurd hwr hdef
  have hnw : ¬ C.RedWrong ⟨L, A⟩ h' m := fun hu => hdef ⟨fun x => x, h', m, IsCtx.id, hrs, .inl hu⟩
  refine ⟨h', hrs, ?_⟩
  -- the `fconv` to `double`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₁).1 _ _
      (.fconv (v := .f32 two24f') (by simp [Expr.eval, hx]) (.f32f64 (a := two24f') (r := two24d) (by decide +kernel)))
    with ⟨-, hM₂⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the `farith`, in `double`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₂).1 _ _
      (.farith (va := .f64 two24d) (vb := .f64 mtwo24p1) (r := .f64 mone64) (by simp [Expr.eval, Cfg.Temps.set])
        (evalB0 hrd hy.1 _) (.f64 rfl (by decide +kernel)))
    with ⟨-, hM₃⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the `fconv` back to `float`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₃).1 _ _
      (.fconv (v := .f64 mone64) (by simp [Expr.eval, Cfg.Temps.set])
        (.f64f32 (a := mone64) (r := mone32) (by decide +kernel)))
    with ⟨-, hM₄⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the store
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₄).1 _ _ hs with ⟨h, -⟩ | ⟨v, fp, mC', hr, hmC, hd, -⟩ | hu
  · simp at h
  · obtain ⟨-, hve, -⟩ := hd.resolve_right (by simp [BfReadBack])
    simp [Expr.eval, Cfg.Temps.set] at hve
    subst hve; exact ⟨fp, mC', hr, hmC⟩
  · exact absurd hu hnw

/-- `3`, `2.5`, `3.0`, `5.5`. -/
def two5d : BitVec 64 := 0x4004000000000000
def three64 : BitVec 64 := 0x4008000000000000
def five5d : BitVec 64 := 0x4016000000000000

theorem itof_three : LCv (.int .b32 true) (.flt .f64) (.int 3) (.f64 three64) := by
  have h : intToFltS true .f64 3 = .f64 three64 := by decide +kernel
  rw [← h]; exact .itof

/-- **`int i = 3; i += 2.5;`, from the lowered load to the store**: the
same path with an integer lvalue, through the `itof` to `double`
(`3.0`), the `farith` (`5.5`) and the `ftoi` back (`5`, truncated, C17
6.3.1.4p1): of a C redex that is not undefined, C's step to `5`. -/
example (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 two5d) []) m)
    (hty : FCompTy Target.x86_64_linux (L.enums A.unit) k .add l ct tc fc (.int .b32 true) .f64 .add)
    (hv : l.ty.quals.volatile = false) (hal : C.alignOf Target.x86_64_linux (L.enums A.unit) l.ty.ty = some al)
    (hrd : ReadsBelow 0 er) (hra : ReadsBelow 0 a) (hq : a.eval G ρ = some (.ptr p))
    (hy : ValR G ρ (.f64 two5d) (some ⟨.flt .f64, er⟩)) {mL : C.Mem} (hm : C.Mem.MemEq m mL)
    {ρ₁ : Cfg.Temps} {mL₁ mL₄ : C.Mem}
    (hdef : ¬ Wrongs L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 two5d) []) m)
    (hld : InstrStep G ρ (.load (⟨0⟩ : Temp (.int .b32 true)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) mL ρ₁ mL₁)
    (hx : ρ₁ ⟨.int .b32 true, ⟨0⟩⟩ = .int 3)
    (hs : InstrStep G (((ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 three64)).set ⟨.flt .f64, ⟨0 + 2⟩⟩ (.f64 five5d)).set
      ⟨.int .b32 true, ⟨0 + 3⟩⟩ (.int 5)) (.store a (.temp (⟨0 + 3⟩ : Temp (.int .b32 true))) al) mL₁
      (((ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 three64)).set ⟨.flt .f64, ⟨0 + 2⟩⟩ (.f64 five5d)).set
        ⟨.int .b32 true, ⟨0 + 3⟩⟩ (.int 5)) mL₄) :
    ∃ h', RStar L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 two5d) []) m h' m ∧
      ∃ fp mC', C.Red ⟨L, A⟩ h' m (.val (.int 5) fp) mC' ∧ C.Mem.MemEq mC' mL₄ := by
  have hE : EnterOK L A G ρ m mL true (L.enums A.unit) (L.comps A.unit) (.load (⟨0⟩ : Temp (.int .b32 true)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) 0
      (fcompSets 0 a al (.int .b32 true) .add er icy icz) (some ⟨.int .b32 true, .temp ⟨0 + 3⟩⟩) (0 + 4)
      (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 two5d) []) :=
    enter_fcompound rfl hT hty hv hal .itof .ftoi hrd hra (Nat.le_refl _) hq hy hm hva
  rcases hE.1 ρ₁ mL₁ hld with hwr | ⟨h', hrs, hM₁⟩
  · exact absurd hwr hdef
  have hnw : ¬ C.RedWrong ⟨L, A⟩ h' m := fun hu => hdef ⟨fun x => x, h', m, IsCtx.id, hrs, .inl hu⟩
  refine ⟨h', hrs, ?_⟩
  -- the `itof` to `double`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₁).1 _ _ (fltConvR_of_lcv .itof (by rw [hx]; exact itof_three))
    with ⟨-, hM₂⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the `farith`, in `double`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₂).1 _ _
      (.farith (va := .f64 three64) (vb := .f64 two5d) (r := .f64 five5d) (by simp [Expr.eval, Cfg.Temps.set])
        (evalB0 hrd hy.1 _) (.f64 rfl (by decide +kernel)))
    with ⟨-, hM₃⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the `ftoi` back to `int`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₃).1 _ _
      (fltConvR_of_lcv (v := .int 5) .ftoi (by simp [Cfg.Temps.set]; exact .ftoi (by decide +kernel)))
    with ⟨-, hM₄⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the store
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₄).1 _ _ hs with ⟨h, -⟩ | ⟨v, fp, mC', hr, hmC, hd, -⟩ | hu
  · simp at h
  · obtain ⟨-, hve, -⟩ := hd.resolve_right (by simp [BfReadBack])
    simp [Expr.eval, Cfg.Temps.set] at hve
    subst hve; exact ⟨fp, mC', hr, hmC⟩
  · exact absurd hu hnw

/-- **The load-time conflict check**: `d += (d = 3.0, 4.0)` with `d` a
`double`. The right operand's write of `d` is sequenced within it by the
comma (settled), but not with the compound assignment's read of `d`, so
the read conflicts with it (C17 6.5p2, 6.5.16.2p3; `CompoundNoConflict`):
the lowered load succeeds, and the redex is undefined
(`fcompound_load`, the check `enter_fcompound` makes). -/
example (hty : FCompTy L.target (L.enums A.unit) k .add l ct tc fc (.flt .f64) .f64 .add) (hrt : C.rootedLv l = true)
    (hal : C.alignOf L.target (L.enums A.unit) l.ty.ty = some al) (hv : l.ty.quals.volatile = false)
    (ha : a.eval G ρ = some (.ptr p)) {ρ₁ : Cfg.Temps} {m₁' : C.Mem} {x₀ : C.Val}
    (hl₀ : m.LoadV (.flt .f64) al p b off m₁' x₀)
    (hld : InstrStep G ρ (.load (⟨0⟩ : Temp (.flt .f64)) a al (readKind L.target (L.enums A.unit) l.ty)) m ρ₁ m₁) :
    C.RedWrong ⟨L, A⟩ (fcompRedex .add k l r ct tc fc fe ty p []
      (.f64 0x4010000000000000) [⟨true, b, off, 8, true, false, C.MemberRepr m b off l, .plain⟩]) m := by
  obtain ⟨b', off', x, -, -, hl, hnc | hu⟩ := fcompound_load (L := L) (A := A) (r := r) (fe := fe) (ty := ty)
    (f₁ := []) (f₂ := [⟨true, b, off, 8, true, false, C.MemberRepr m b off l, .plain⟩]) (yv := .f64 0x4010000000000000)
    rfl rfl hty (by simp) hal
    (fun _ he => by obtain ⟨_, hk, -⟩ := styOf_flt_inv hty.sl; rw [he] at hk; cases hk) hv ha hld
  · exfalso
    obtain ⟨hb, ho⟩ := loadV_resolve hl₀ hl
    exact hnc.2 ⟨_, List.mem_singleton_self _, ⟨true, b, off, 8, true, false, C.MemberRepr m b off l, .plain⟩, by simp, by
      simp [C.Touch.Same, hb, ho, Cfg.chunkOf, C.Chunk.size, C.FFmt.bytes, C.touchKindAt_of_rooted hrt, C.touchKind,
        C.Chunk.isCplx, C.TouchKind.isOpaque]
      try (split <;> (try split at *) <;> simp_all), by simp⟩
  · exact hu
/-- A conversion from `double` to `double` keeps its operand. -/
theorem cv64 (a : BitVec 64) : IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 a a := by
  simp only [IEEEFloat.C.ConvertPermitted, IEEEFloat.C.ConvertPermittedBy, ↓reduceDIte]; rfl

/-- `double d = 0.0; d += y;`'s conversions, both `double` to `double`. -/
abbrev dcy : St := .instr (.fconv (⟨1⟩ : Temp (.flt .f64)) (.temp (⟨0⟩ : Temp (.flt .f64))))
abbrev dcz : St := .instr (.fconv (⟨3⟩ : Temp (.flt .f64)) (.temp (⟨2⟩ : Temp (.flt .f64))))

/-- **`double d = 0.0; d += y;` with `y` a signalling NaN, through
`enter_fcompound` and `MidHAt.step`, for any sum `z` the `farith`
chose** (a result `BinPermitted` allows; the conversions from `double`
to `double` keep their operand, `cv64`): of a C redex that is not undefined, C's step is to
`z`, the stored value and the lowered result. -/
theorem fcomp_nan_path {z : BitVec 64}
    (hz : X86Float.C.Double.BinPermitted IEEEFloat.C.BinOp.add (.ofBits 0) (.ofBits sNaN64) (.ofBits z))
    (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 sNaN64) []) m)
    (hty : FCompTy Target.x86_64_linux (L.enums A.unit) k .add l ct tc fc (.flt .f64) .f64 .add) (hv : l.ty.quals.volatile = false)
    (hal : C.alignOf Target.x86_64_linux (L.enums A.unit) l.ty.ty = some al) (hrd : ReadsBelow 0 er) (hra : ReadsBelow 0 a)
    (hq : a.eval G ρ = some (.ptr p)) (hy : ValR G ρ (.f64 sNaN64) (some ⟨.flt .f64, er⟩)) {mL : C.Mem}
    (hm : C.Mem.MemEq m mL) {ρ₁ : Cfg.Temps} {mL₁ mL₄ : C.Mem}
    (hdef : ¬ Wrongs L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 sNaN64) []) m)
    (hld : InstrStep G ρ (.load (⟨0⟩ : Temp (.flt .f64)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) mL ρ₁ mL₁)
    (hx : ρ₁ ⟨.flt .f64, ⟨0⟩⟩ = .f64 0)
    (hs : InstrStep G (((ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 0)).set ⟨.flt .f64, ⟨0 + 2⟩⟩ (.f64 z)).set
      ⟨.flt .f64, ⟨0 + 3⟩⟩ (.f64 z)) (.store a (.temp (⟨0 + 3⟩ : Temp (.flt .f64))) al) mL₁
      (((ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 0)).set ⟨.flt .f64, ⟨0 + 2⟩⟩ (.f64 z)).set
        ⟨.flt .f64, ⟨0 + 3⟩⟩ (.f64 z)) mL₄) :
    ∃ h', RStar L A (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 sNaN64) []) m h' m ∧
      ∃ fp mC', C.Red ⟨L, A⟩ h' m (.val (.f64 z) fp) mC' ∧ C.Mem.MemEq mC' mL₄ := by
  have hE : EnterOK L A G ρ m mL true (L.enums A.unit) (L.comps A.unit) (.load (⟨0⟩ : Temp (.flt .f64)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) 0
      (fcompSets 0 a al (.flt .f64) .add er dcy dcz) (some ⟨.flt .f64, .temp ⟨0 + 3⟩⟩) (0 + 4)
      (fcompRedex .add k l r ct tc fc fe ty p [] (.f64 sNaN64) []) :=
    enter_fcompound rfl hT hty hv hal .fconv .fconv hrd hra (Nat.le_refl _) hq hy hm hva
  rcases hE.1 ρ₁ mL₁ hld with hwr | ⟨h', hrs, hM₁⟩
  · exact absurd hwr hdef
  have hnw : ¬ C.RedWrong ⟨L, A⟩ h' m := fun hu => hdef ⟨fun x => x, h', m, IsCtx.id, hrs, .inl hu⟩
  refine ⟨h', hrs, ?_⟩
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₁).1 _ _
      (.fconv (v := .f64 0) (by simp [Expr.eval, hx]) (.f64f64 (a := (0 : BitVec 64)) (r := (0 : BitVec 64)) (cv64 _)))
    with ⟨-, hM₂⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₂).1 _ _
      (.farith (va := .f64 0) (vb := .f64 sNaN64) (r := .f64 z) (by simp [Expr.eval, Cfg.Temps.set])
        (evalB0 hrd hy.1 _) (.f64 rfl hz))
    with ⟨-, hM₃⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₃).1 _ _
      (.fconv (v := .f64 z) (by simp [Expr.eval, Cfg.Temps.set]) (.f64f64 (a := z) (r := z) (cv64 _)))
    with ⟨-, hM₄⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₄).1 _ _ hs with ⟨h, -⟩ | ⟨v, fp, mC', hr, hmC, hd, -⟩ | hu
  · simp at h
  · obtain ⟨-, hve, -⟩ := hd.resolve_right (by simp [BfReadBack])
    simp [Expr.eval, Cfg.Temps.set] at hve
    subst hve; exact ⟨fp, mC', hr, hmC⟩
  · exact absurd hu hnw

/-- Both choices are permitted: the sum `+0.0` and the quiet NaN; so
`fcomp_nan_path` applies to each, and the step it requires is to the sum
chosen. -/
example : X86Float.C.Double.BinPermitted IEEEFloat.C.BinOp.add (.ofBits 0) (.ofBits sNaN64) (.ofBits 0) ∧
    X86Float.C.Double.BinPermitted IEEEFloat.C.BinOp.add (.ofBits 0) (.ofBits sNaN64) (.ofBits qNaN64) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **A lowered store that clashes with an unsettled write of an operand
is undefined in C** (C17 6.5p2): a synthetic redex of `i += y`, `y` being
`+0.0`, whose left operand's footprint holds an unsettled write of `i`.
Plain `i` as the left operand writes nothing; a left operand whose
evaluation stores to `i` would leave such a write. The operands do not
conflict at the load (`CompoundNoConflict`), the lowered store has a
step, and the redex has none (`Red.fcompound` asks `¬ WriteClash`), so it
is `RedWrong`. -/
example (hty : FCompTy L.target (L.enums A.unit) k .add l ct tc fc (.int .b32 true) .f64 .add) (hrt : C.rootedLv l = true)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf (.int .b32 true), al))
    (hl : m.LoadV (Cfg.chunkOf (.int .b32 true)) al p b off m₁ (.int 0))
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow 0 a) {ρ'' : Cfg.Temps} {m₄ : C.Mem}
    (hs : InstrStep G ((((fcT₁ ρ 0 (.int .b32 true) (.int 0)).set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0)).set
      ⟨.flt .f64, ⟨2⟩⟩ (.f64 0)).set ⟨.int .b32 true, ⟨3⟩⟩ (.int 0)) (.store a (.temp (⟨3⟩ : Temp (.int .b32 true))) al) m₁ ρ'' m₄) :
    C.RedWrong ⟨L, A⟩ (fcompRedex .add k l r ct tc fc fe ty p [⟨true, b, off, 4, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩]
      (.f64 0) []) m := by
  have hnc : C.CompoundNoConflict [⟨true, b, off, 4, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩]
      ⟨false, b, off, (Cfg.chunkOf (.int .b32 true)).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf (.int .b32 true)) l⟩ [] := by
    refine ⟨fun i j f g hij hf hg hcf => ?_, fun ⟨_, _, _, hy, _⟩ => by simp at hy⟩
    obtain ⟨_, hx, _, hy, _⟩ := hcf
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all
  have hst : FCompStage ρ 0 a al (.int .b32 true) .add er icy icz (.f64 0) (.int 0)
      (fcompSets 0 a al (.int .b32 true) .add er icy icz).tail.tail.tail _ :=
    .s₄ (zv := .f64 0) (zv' := .int 0) itof_zero (.f64 rfl (by decide +kernel)) (.ftoi (by decide +kernel))
  rcases fcompStage_store hty hw hpos hv hacc hnc hl .itof .ftoi ha hra hst rfl hs with ⟨-, _, -, hr⟩ | hu
  · exfalso
    generalize hR : C.RExpr.val _ _ = R at hr
    cases hr with
    | defer => cases hR
    | pendLift => cases hR
    | compoundRead => cases hR
    | fcompound _ hacc' _ hl' _ _ _ _ _ hwc =>
      rw [hacc] at hacc'; cases hacc'
      obtain ⟨hb, ho⟩ := loadV_resolve hl hl'
      exact hwc ⟨_, List.mem_append_left _ (List.mem_singleton_self _), rfl, rfl, by
        simp [C.Touch.Same, hb, ho, Cfg.chunkOf, C.Chunk.size, Bits.bytes, Bits.n, C.touchKind_isOpaque, -C.TouchKind.isOpaque,
          C.touchKindAt_of_rooted hrt]⟩
  · exact hu

/-- `double d = 0.0;`: `d++` adds `1.0`, in temporary 1. -/
theorem finc_zero : FIncStage ρ 0 a al .f64 true (.f64 0) (fincSets 0 a al .f64 true).tail
    ((ρ.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0)).set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x3FF0000000000000)) :=
  .s₂ (.f64 rfl (by decide +kernel))

/-- `d++` with `d` at `+0.0`: the lowered store stores `1.0`, and it is
C's step to the loaded `+0.0` (C17 6.5.2.4p2), or the redex is
undefined. -/
example (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (.flt .f64, al)) (hk : C.arithFltOf L.target k = some .f64)
    (hs : C.FltIncDecInSlice L.target k l.ty.ty ct.ty) (hl : m.LoadV (.flt .f64) al p b off m₁ (.f64 0))
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow 0 a) {ρ'' : Cfg.Temps} {m₂ : C.Mem}
    (hst : InstrStep G ((ρ.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0)).set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x3FF0000000000000))
      (.store a (.temp (⟨1⟩ : Temp (.flt .f64))) al) m₁ ρ'' m₂) :
    (Expr.temp (⟨1⟩ : Temp (.flt .f64))).eval G
        ((ρ.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0)).set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x3FF0000000000000)) =
          some (.f64 0x3FF0000000000000) ∧
      (C.Red ⟨L, A⟩ (.op (.incDec false true l k ct fe) ty [.loc p fp]) m
        (.val (.f64 0) (fp ++ [⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (.flt .f64) l⟩,
          ⟨true, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (.flt .f64) l⟩])) m₂ ∨
      C.RedWrong ⟨L, A⟩ (.op (.incDec false true l k ct fe) ty [.loc p fp]) m) := by
  refine ⟨by simp [Expr.eval, Cfg.Temps.set], ?_⟩
  rcases fincStage_store (pre := false) hw hpos hv hacc hk hs hl ha hra finc_zero rfl hst with
    ⟨-, v, ⟨hve, -⟩, hr⟩ | hu
  · simp [Expr.eval, Cfg.Temps.set] at hve
    subst hve; exact .inl hr
  · exact .inr hu

/-- **`double d = 0.0; ++d;`, from the lowered load to the store**:
through `enter_fincDec` and `MidHAt.step`, the `farith` adds `1.0`; of a
C redex that is not undefined (empty footprint), C's step is to the
stored `1.0` (C17 6.5.3.1p2), the lowered result in temporary 1. -/
example (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A (.op (.incDec true true l k ct fe) ty [.loc p []]) m)
    (hv : l.ty.quals.volatile = false) (hacc : C.accessOf Target.x86_64_linux (L.enums A.unit) l.ty = some (.flt .f64, al))
    (hk : C.arithFltOf Target.x86_64_linux k = some .f64)
    (hs : C.FltIncDecInSlice Target.x86_64_linux k l.ty.ty ct.ty) (hra : ReadsBelow 0 a)
    (hq : a.eval G ρ = some (.ptr p)) {mL : C.Mem} (hm : C.Mem.MemEq m mL) {ρ₁ : Cfg.Temps} {mL₁ mL₂ : C.Mem}
    (hdef : ¬ Wrongs L A (.op (.incDec true true l k ct fe) ty [.loc p []]) m)
    (hld : InstrStep G ρ (.load (⟨0⟩ : Temp (.flt .f64)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) mL ρ₁ mL₁)
    (hx : ρ₁ ⟨.flt .f64, ⟨0⟩⟩ = .f64 0)
    (hst : InstrStep G (ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 0x3FF0000000000000))
      (.store a (.temp (⟨0 + 1⟩ : Temp (.flt .f64))) al) mL₁ (ρ₁.set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 0x3FF0000000000000)) mL₂) :
    ∃ h', RStar L A (.op (.incDec true true l k ct fe) ty [.loc p []]) m h' m ∧
      ∃ fp mC', C.Red ⟨L, A⟩ h' m (.val (.f64 0x3FF0000000000000) fp) mC' ∧ C.Mem.MemEq mC' mL₂ := by
  have hE : EnterOK L A G ρ m mL true (L.enums A.unit) (L.comps A.unit) (.load (⟨0⟩ : Temp (.flt .f64)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) 0 (fincSets 0 a al .f64 true)
      (some (if true then ⟨.flt .f64, .temp ⟨0 + 1⟩⟩ else ⟨.flt .f64, .temp ⟨0⟩⟩)) (0 + 2)
      (.op (.incDec true true l k ct fe) ty [.loc p []]) :=
    enter_fincDec rfl hT hv hacc hk hs hra (Nat.le_refl _) hq hm hva
  rcases hE.1 ρ₁ mL₁ hld with hwr | ⟨h', hrs, hM₁⟩
  · exact absurd hwr hdef
  have hnw : ¬ C.RedWrong ⟨L, A⟩ h' m := fun hu => hdef ⟨fun x => x, h', m, IsCtx.id, hrs, .inl hu⟩
  refine ⟨h', hrs, ?_⟩
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₁).1 _ _
      (.farith (va := .f64 0) (vb := C.fltOne .f64) (r := .f64 0x3FF0000000000000) (by simp [Expr.eval, hx])
        (fltOneE_eval .f64) (.f64 rfl (by decide +kernel)))
    with ⟨-, hM₂⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₂).1 _ _ hst with ⟨h, -⟩ | ⟨v, fp, mC', hr, hmC, hd, -⟩ | hu
  · simp at h
  · obtain ⟨-, hve, -⟩ := hd.resolve_right (by simp [BfReadBack])
    simp [Expr.eval, Cfg.Temps.set] at hve
    subst hve; exact ⟨fp, mC', hr, hmC⟩
  · exact absurd hu hnw

/-- **A floating `++` whose lowered store has no step is undefined**: of
`double d = 0.0; ++d;`, at the stage after the `farith` (the loaded `0.0`
in temporary 0, the sum `1.0` in temporary 1), where the store of `1.0`
fails (as for a read-only object designated by a non-`const` lvalue, C17
6.7.3p7), `MidHAt.step`'s no-step branch makes C's redex go wrong. The
stage is built directly (`FIncStage.s₂`), so the conclusion comes from
the stuck store, not from an earlier step's undefined-behaviour arm. -/
example (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A (.op (.incDec true true l k ct fe) ty [.loc p fp]) m)
    (hv : l.ty.quals.volatile = false) (hacc : C.accessOf Target.x86_64_linux (L.enums A.unit) l.ty = some (.flt .f64, al))
    (hk : C.arithFltOf Target.x86_64_linux k = some .f64)
    (hs : C.FltIncDecInSlice Target.x86_64_linux k l.ty.ty ct.ty) (hra : ReadsBelow 0 a)
    (hl : m.LoadV (.flt .f64) al p b off m₁ (.f64 0))
    (hq : a.eval G ρ = some (.ptr p)) {mL : C.Mem} (hm : C.Mem.MemEq m₁ mL)
    (hn : ¬ ∃ ρ' mL', InstrStep G
      ((ρ.set ⟨.flt .f64, ⟨0⟩⟩ (.f64 0)).set ⟨.flt .f64, ⟨0 + 1⟩⟩ (.f64 0x3FF0000000000000))
      (.store a (.temp (⟨0 + 1⟩ : Temp (.flt .f64))) al) mL ρ' mL') :
    C.RedWrong ⟨L, A⟩ (.op (.incDec true true l k ct fe) ty [.loc p fp]) m :=
  (MidHAt.step (rest := []) hT hw hpos hva (.fincDec (n₀ := 0) hv hacc hk hs hl hq hra (Nat.le_refl _)
    (.s₂ (.f64 rfl (by decide +kernel))) hm)).2 hn

/-- **`float d = 0.0f; d--;`, from the lowered load to the store**: the
load enters `MidHAt true` (`enter_fincDec`); `MidHAt.step` takes the
`farith` subtracting `1.0f` (`-1.0f`, in temporary 1, which the store
stores); and of a C redex that is not undefined, C's step is to the
loaded `+0.0f` (C17 6.5.2.4p2), the lowered result in temporary 0. -/
example (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A (.op (.incDec false false l k ct fe) ty [.loc p []]) m)
    (hv : l.ty.quals.volatile = false) (hacc : C.accessOf Target.x86_64_linux (L.enums A.unit) l.ty = some (.flt .f32, al))
    (hk : C.arithFltOf Target.x86_64_linux k = some .f32)
    (hs : C.FltIncDecInSlice Target.x86_64_linux k l.ty.ty ct.ty) (hra : ReadsBelow 0 a)
    (hq : a.eval G ρ = some (.ptr p)) {mL : C.Mem} (hm : C.Mem.MemEq m mL) {ρ₁ : Cfg.Temps} {mL₁ mL₂ : C.Mem}
    (hdef : ¬ Wrongs L A (.op (.incDec false false l k ct fe) ty [.loc p []]) m)
    (hld : InstrStep G ρ (.load (⟨0⟩ : Temp (.flt .f32)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) mL ρ₁ mL₁)
    (hx : ρ₁ ⟨.flt .f32, ⟨0⟩⟩ = .f32 0)
    (hst : InstrStep G (ρ₁.set ⟨.flt .f32, ⟨0 + 1⟩⟩ (.f32 mone32)) (.store a (.temp (⟨0 + 1⟩ : Temp (.flt .f32))) al)
      mL₁ (ρ₁.set ⟨.flt .f32, ⟨0 + 1⟩⟩ (.f32 mone32)) mL₂) :
    (Expr.temp (⟨0 + 1⟩ : Temp (.flt .f32))).eval G (ρ₁.set ⟨.flt .f32, ⟨0 + 1⟩⟩ (.f32 mone32)) =
        some (.f32 mone32) ∧
      ∃ h', RStar L A (.op (.incDec false false l k ct fe) ty [.loc p []]) m h' m ∧
        ∃ fp mC', C.Red ⟨L, A⟩ h' m (.val (.f32 0) fp) mC' ∧ C.Mem.MemEq mC' mL₂ := by
  refine ⟨by simp [Expr.eval, Cfg.Temps.set], ?_⟩
  have hE : EnterOK L A G ρ m mL true (L.enums A.unit) (L.comps A.unit) (.load (⟨0⟩ : Temp (.flt .f32)) a al (readKind Target.x86_64_linux (L.enums A.unit) l.ty)) 0 (fincSets 0 a al .f32 false)
      (some (if false then ⟨.flt .f32, .temp ⟨0 + 1⟩⟩ else ⟨.flt .f32, .temp ⟨0⟩⟩)) (0 + 2)
      (.op (.incDec false false l k ct fe) ty [.loc p []]) :=
    enter_fincDec rfl hT hv hacc hk hs hra (Nat.le_refl _) hq hm hva
  rcases hE.1 ρ₁ mL₁ hld with hwr | ⟨h', hrs, hM₁⟩
  · exact absurd hwr hdef
  have hnw : ¬ C.RedWrong ⟨L, A⟩ h' m := fun hu => hdef ⟨fun x => x, h', m, IsCtx.id, hrs, .inl hu⟩
  refine ⟨h', hrs, ?_⟩
  -- the `farith`, subtracting `1.0f`
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₁).1 _ _
      (.farith (va := .f32 0) (vb := C.fltOne .f32) (r := .f32 mone32) (by simp [Expr.eval, hx])
        (fltOneE_eval .f32) (.f32 rfl (by decide +kernel)))
    with ⟨-, hM₂⟩ | ⟨_, _, _, _, _, h, -⟩ | hu
  rotate_left; · simp [BfReadBack] at h
  · exact absurd hu hnw
  -- the store
  rcases (MidHAt.step hT hw hpos (hva.star hrs) hM₂).1 _ _ hst with ⟨h, -⟩ | ⟨v, fp, mC', hr, hmC, hd, -⟩ | hu
  · simp at h
  · obtain ⟨-, hve, -⟩ := hd.resolve_right (by simp [BfReadBack])
    simp [Expr.eval, Cfg.Temps.set, hx] at hve
    subst hve; exact ⟨fp, mC', hr, hmC⟩
  · exact absurd hu hnw

end FStages

/-! ### The heads at the flag -/

section HeadsAt
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

/-- An unqualified `int`. -/
def intQ : QualType := .mk (.int .int) {} none

/-- A `double` load whose designator's code has run is a head at the
flag (`own_headOK`): each step of its `load` either advances in
`MRAt true` or makes C go wrong (as when the read conflicts with an
unsettled write in the designator's footprint, C17 6.5p2), and a `load`
with no step makes C go wrong. -/
example {vo : Bool} (hP : StepParts) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ : Cfg.Temps} {m : C.Mem} {e ty k n p n₁ al cf fe}
    (henv : NodeEnv X G L a (.op (.conv .lvalue e cf fe []) ty [k]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GR L a (.op (.conv .lvalue e cf fe []) ty [k]))
    (ht : TRAt Y ⟨true, vo, false, false, false⟩ (.op (.conv .lvalue e cf fe []) ty [k]) false) (hl : MLAt X G ρ m true k n [] p n₁)
    (hs : styOf? X.P.enums X.T ty.ty true = some (.flt .f64)) (hal : C.alignOf X.T X.P.enums e.ty.ty = some al)
    (hv : e.ty.quals.volatile = false) (hen : convKind X e cf = .entry → ∃ s, p = .slot s) :
    HeadOKAt L a X G ρ m true (.op (.conv .lvalue e cf fe []) ty [k]) n
      (.instr (.load (⟨n₁⟩ : Temp (.flt .f64)) p al (convKind X e cf))) [] (some ⟨.flt .f64, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  own_headOK hP henv hE hg ht (.load hl hs hal hv hen) id (by simp)

/-- `-x` of a floating operand whose code has run is a head at the flag
through `own_headOK` (`head_fneg`). -/
example {vo : Bool} (hP : StepParts) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ : Cfg.Temps} {m : C.Mem} {ak e ty k n f x n₁}
    (henv : NodeEnv X G L a (.op (.unary .neg ak e) ty [k]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GR L a (.op (.unary .neg ak e) ty [k])) (ht : TRAt Y ⟨true, vo, false, false, false⟩ (.op (.unary .neg ak e) ty [k]) false)
    (h : MRAt X G ρ m true k n [] (some ⟨.flt f, x⟩) n₁) (hk : C.arithFltOf X.T ak = some f) :
    HeadOKAt L a X G ρ m true (.op (.unary .neg ak e) ty [k]) n
      (.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))) [] (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  own_headOK hP henv hE hg ht (.fneg h hk) id (by simp)

/-- A bit-field load whose designator's code has run is a head at
`bf := true` through `own_headOK` (`head_bfload`, BF-4b-iii-a-2), given
its volatile condition (`BfLoadVolOK`: for each pointer C's operand `k`
settles to in the same memory that the lowered pointer evaluates to, and
each successful `C.BFAt` resolution of it, the field's bytes have no
volatile bit, or C has the access undefined, `RedUB.volBitField`). -/
example {vo am mem fl cf fe : Bool} (hP : StepPartsAt false true) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx}
    {Y : Frontend.Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {rp ty x c' i bty c₀ l₀ k n p n₁ bo sz w s}
    (henv : NodeEnv X G L a (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [k]]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a true (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [k]]) true)
    (hl : MLAt X G ρ m fl k n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hv : BfLoadVolOK L a G ρ m x c' i k p bo) :
    HeadOKAt L a X G ρ m fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]])
      n (.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)) [] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  own_headOK hP henv hE hg ht (.bfload hl hb) id (by simp)
    (hbfv := by intros; rename_i hk hs; cases hk; cases hs; exact hv) (hbfa := by intros; rename_i hk _; cases hk)

/-- The same head where each resolution touches a volatile object
(`C.BFTouch`): the condition's second disjunct, so that C has the access
undefined (`RedUB.volBitField`), not the bytes' `NoVolHit`. -/
example {vo am mem fl cf fe : Bool} (hP : StepPartsAt false true) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx}
    {Y : Frontend.Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {rp ty x c' i bty c₀ l₀ k n p n₁ bo sz w s}
    (henv : NodeEnv X G L a (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [k]]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a true (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [k]]) true)
    (hl : MLAt X G ρ m fl k n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hvt : ∀ q b o, p.eval G ρ = some (.ptr q) → C.BFAt (L.comps a.unit) m c' i q bo b o →
      ∃ blk, m.blocks b = some blk ∧ C.BFTouch ⟨L, a⟩ x c' i blk bo o) :
    HeadOKAt L a X G ρ m fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]])
      n (.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)) [] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) :=
  own_headOK hP henv hE hg ht (.bfload hl hb) id (by simp)
    (hbfv := by intros; rename_i hk hs; cases hk; cases hs; exact fun q _ b o _ hq hat => .inr (hvt q b o hq hat))
    (hbfa := by intros; rename_i hk _; cases hk)

/-- An interface check: a bit-field store whose operands' code has run
is a head at `bf := true` through `own_headOK` (`head_bfassign`,
BF-4b-iii-b), given its volatile condition and that its value is no
indeterminate one (ledger 236's, temporary). `HeadOKAt` allows either
outcome of a `bfstore` step: C's `Red.bfAssign`, its read-back still to
run, or `Wrongs` (a value out of the field's range from a floating
conversion, say); the outcomes themselves are BF-4b-iii-d's fixtures. -/
example {vo am mem fl : Bool} (hP : StepPartsAt false true) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx}
    {Y : Frontend.Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {rv ty x c' i bty c₀ l₀ kl kr n p n₁ n₂ bo sz w s}
    {v : Expr (.int w s)}
    (henv : NodeEnv X G L a (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
      [.op (.bitField x c' i) bty [kl], kr]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a true (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
      [.op (.bitField x c' i) bty [kl], kr]) true)
    (hl : MLAt X G ρ m fl kl n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ [] (some ⟨.int w s, v⟩) n₂)
    (hv : BfLoadVolOK L a G ρ m x c' i kl p bo) (hni : ∀ u f, RStar L a kr m (.val u f) m → C.bfIndetVal u = false) :
    HeadOKAt L a X G ρ m fl (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr])
      n (.instr (.bfstore p v bo sz false)) [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)]
      (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1) :=
  own_headOK hP henv hE hg ht (.bfassign hl hb hr) id (by simp)
    (hbfv := by intros; rename_i hk _; cases hk)
    (hbfa := by intros; rename_i hk hs; cases hk; cases hs; exact ⟨hv, hni⟩)

/-- An interface check: a read-back still to run (`OwnAt.valBfRead`) is a
head through `own_headOK` (`head_valBfRead`), given the constructor's
premises as assumptions (`hst`: every step of the `bfload` keeps the
memory and leaves the value in the result temporary `y`; `hex`: it has
one), not derived from a write. The result temporary is any `y`, not
only the `bfload`'s own `x` (a postfix `++`/`--`, BF-4b-iii-c-2). -/
example {vo am mem fl bf : Bool} (hP : StepPartsAt false bf) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx}
    {Y : Frontend.Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {v fp n x y n' p bo sz w s}
    (henv : NodeEnv X G L a (.val v fp) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.val v fp)) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.val v fp) bf)
    (hst : ∀ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) p bo sz) m ρ' m' →
      m' = m ∧ (Expr.temp (⟨y⟩ : Temp (.int w s))).eval G ρ' = some v)
    (hex : ∃ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) p bo sz) m ρ' m') (hty : TyOK (.int w s) v)
    (hx : n ≤ x) (hx' : x < n') (hy : y < n') :
    HeadOKAt L a X G ρ m fl (.val v fp) n (.instr (.bfload (⟨x⟩ : Temp (.int w s)) p bo sz)) []
      (some ⟨.int w s, .temp ⟨y⟩⟩) n' :=
  own_headOK hP henv hE hg ht (.valBfRead hst hex hty hx hx' hy) id (by simp)
    (hbfv := by intros; rename_i hk _; cases hk) (hbfa := by intros; rename_i hk _; cases hk)


/-- `OwnAt.bfcompound`'s code is the `bfload` `enter_bfcompound` steps,
then the stages' (`compSetsW` with `bfFin`, the code `BfMidH.compound`
holds), with `BfMidH.compound`'s result and temporary bound
(BF-4b-iii-c-1): the constructor itself is typed at them, so a change to
its code, result or bound fails here. -/
example {fl : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n a n₁ vr n₂ bf sz w s wc sc er}
    (hl : MLAt X G ρ m fl kl n [] a n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ [] (some vr) n₂) (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc))
    (hk : KindR k (.int wc sc)) (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩) :
    OwnAt X G ρ m fl (.op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty
        [.op (.bitField x c' i) bty [kl], kr]) n
      (.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) a bf sz) :: compSetsW n₂ (wl := w) (sl := s) er (bfFin n₂ a bf sz w s))
      (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5) :=
  .bfcompound hl hb hr h₂ hk har

/-- The same for `++`/`--`: `OwnAt.bfincDec`'s code is the `bfload`
`enter_bfincDec` steps, then the stages' with `incEr`'s arithmetic, with
`BfMidH.incDec`'s result and bound, for either `inc` and `pre`. -/
example {fl pre inc : Bool} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}
    {k ct fe ty x c' i bty c₀ l₀ kl n a n₁ bf sz w s wc sc}
    (hl : MLAt X G ρ m fl kl n [] a n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bf, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc)) :
    OwnAt X G ρ m fl (.op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty
        [.op (.bitField x c' i) bty [kl]]) n
      (.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) a bf sz) ::
        compSetsW n₁ (wl := w) (sl := s) (incEr inc n₁ wc sc) (bfFin n₁ a bf sz w s))
      (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5) :=
  .bfincDec hl hb h₂ hk

/-- A head part of `StepParts` at `bf := true`: the `&&`/`||`/`?:` heads
(`cond_headsAt`) with the invariant and the typing at `bf := true`. -/
example {vo am mem : Bool} (hP : StepParts) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ : Cfg.Temps} {m : C.Mem} {k n s rest r n'} (henv : NodeEnv X G L a k m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a true k) (ht : TRAt Y ⟨true, vo, false, am, mem⟩ k true) (h : CondHeadAt X G ρ m true k n (s :: rest) r n') :
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' → AdvAt X L a G true ρ' k m m' n (flatS s' ++ rest) r n') ∧
      (CodeStuck G ρ m s → Wrongs L a k m) :=
  hP.cond true henv hE hg ht h

/-- The head parts of `StepParts` are at either flag: the overflow
builtins' own code at `true`. -/
example (hP : StepParts) : HeadStepsAt true (fun X G ρ m => OvfHeadAt X G ρ m true) := hP.ovf true

/-- A synthetic redex `(int)x` of a `double` `x` whose operand caught up
to an integer value (no source program gives one: a `double` operand
evaluates to a `double`): C's conversion from a floating type takes a
floating value (C17 6.3.1.4p1), so it has no rule and goes wrong. This
is how `head_convInt` handles an integer conversion head facing the
floating typing at the flag. -/
example {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {k : C.RExpr}
    {v : Expr (.int .b32 true)} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .cast dblE false false []) intQ)
    (hk : CU L a G ρ k m (some ⟨.int .b32 true, v⟩)) :
    Wrongs L a (.op (.conv .cast dblE false false []) intQ [k]) m :=
  conv_flt_wrongs (.inr (.inr (.inr (.inr rfl)))) hn rfl (.inl rfl) hk

/-- A synthetic `double` comparison whose operands caught up to integer
values goes wrong: by the comparison's kind the usual arithmetic
conversions (C17 6.5.8p3, 6.5.9p4) have already made both operands
`double`, so integer values left in the redex have no rule. No source
program gives one; `head_cmpInt` uses this at the flag. -/
example {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {op x y ty ka kb} {ea eb : Expr (.int .b32 true)}
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op .double x y false) ty)
    (ha : CU L a G ρ ka m (some ⟨.int .b32 true, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.int .b32 true, eb⟩)) :
    Wrongs L a (.op (.cmp op .double x y false) ty [ka, kb]) m :=
  cmp_nonInt_wrongs (by decide) rfl hn ha hb

/-- A floating conversion at the flag is a head whose own code starts
with an instruction (`OwnAt.headOf`): `(int)x` of a `double`, its
`ftoi`. -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {e : Ast.Expr} {ty : QualType} {k n x n₁}
    {cf fe : Bool} (h : MRAt X G ρ m true k n [] (some ⟨.flt .f64, x⟩) n₁) (hs : styOf? X.P.enums X.T ty.ty true = some (.int .b32 true))
    (hnb : ty.ty ≠ .int .bool) (hv : ValOkAt X.P.enums true e.ty (some ⟨.flt .f64, x⟩) ∧ FltOk X.P.enums e.ty (some ⟨.flt .f64, x⟩)) :
    HeadOf [.instr (.set (⟨n₁⟩ : Temp (.int .b32 true)) (.ftoi x))] := by
  rcases OwnAt.headOf (.fltConv (cf := cf) (fe := fe) (rp := []) (.inr (.inr (.inr (.inr rfl)))) h hs hnb .ftoi hv) with
    h | ⟨_, _, _, hk, _⟩ | ⟨_, hc, hv, -⟩ | ⟨hat, _⟩
  · exact h
  · cases hk
  · cases hc; cases hv
  · cases hat

/-- A volatile `int` read, its lvalue's code run (`OwnAt.vload`): its
own code is the one `vload` into the node's temporary, classified as a
volatile head (`VolHead`, not `HeadOf`), and the match's result is that
temporary (C17 6.3.2.1p2, 5.1.2.3p6). -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {e : Ast.Expr} {ty : QualType} {k n a n₁ al}
    {cf fe : Bool} {rp} (hl : MLAt X G ρ m true k n [] a n₁) (hs : styOf? X.P.enums X.T ty.ty true = some (.int .b32 true))
    (hal : C.alignOf X.T X.P.enums e.ty.ty = some al) (hv : e.ty.quals.volatile = true)
    (hk : volOk (.int .b32 true) (readKind X.T X.P.enums e.ty) = true) :
    VolHead (.op (.conv .lvalue e cf fe rp) ty [k])
        [.instr (.vload (⟨n₁⟩ : Temp (.int .b32 true)) a al (readKind X.T X.P.enums e.ty))] ∧
      MRAt X G ρ m true (.op (.conv .lvalue e cf fe rp) ty [k]) n
        [.instr (.vload (⟨n₁⟩ : Temp (.int .b32 true)) a al (readKind X.T X.P.enums e.ty))]
        (some ⟨.int .b32 true, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have ho : OwnAt X G ρ m true _ _ _ _ _ := .vload (cf := cf) (fe := fe) (rp := rp) hl hs hal hv hk
  refine ⟨?_, ho.toMR⟩
  rcases ho.headOf with h | ⟨_, _, _, hk', _⟩ | h | ⟨hat, _⟩
  · simp [HeadOf, CodeHead, Cfg.isVol] at h
  · cases hk'
  · exact h
  · cases hat

/-- A volatile `int` assignment, both operands' code run
(`OwnAt.vstore`): its own code is the one `vstore` of the right
operand's value, a volatile head (`VolHead`), and the match's result
is that value, the assignment's value (C17 6.5.16p3). -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {lv rv : Ast.Expr} {ty : QualType}
    {kl kr n a n₁ v n₂ al} (hl : MLAt X G ρ m true kl n [] a n₁)
    (hs : styOf? X.P.enums X.T lv.ty.ty true = some (.int .b32 true))
    (hr : MRAt X G ρ m true kr n₁ [] (some ⟨.int .b32 true, v⟩) n₂) (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al)
    (hv : lv.ty.quals.volatile = true) (hk : volOk (.int .b32 true) (readKind X.T X.P.enums lv.ty) = true) :
    VolHead (.op (.assign lv rv) ty [kl, kr]) [.instr (.vstore a v al)] ∧
      MRAt X G ρ m true (.op (.assign lv rv) ty [kl, kr]) n [.instr (.vstore a v al)]
        (some ⟨.int .b32 true, v⟩) n₂ := by
  have ho : OwnAt X G ρ m true (.op (.assign lv rv) ty [kl, kr]) _ _ _ _ := .vstore hl hs hr hal hv hk
  refine ⟨?_, ho.toMR⟩
  rcases ho.headOf with h | ⟨_, _, _, hk', _⟩ | h | ⟨hat, _⟩
  · simp [HeadOf, CodeHead, Cfg.isVol] at h
  · cases hk'
  · exact h
  · cases hat

/-- `d = v` of a `double` `d`, its operands evaluated with no access
between them: the lowered `store` is C's `Red.assign` to the same
memory, so C stores the lowered value, and the assignment's value is
that value (C17 6.5.16p3). The access is the floating type's
(`flt_access`). -/
example {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {lv rv : Ast.Expr}
    {ty : QualType} {q : C.Ptr} {pa : Expr .ptr} {v : Expr (.flt .f64)} {x : C.Val} {al : Nat}
    (hvol : lv.ty.quals.volatile = false) (hq : lv.ty.ty = .float .double)
    (hs : styOf? (L.enums a.unit) L.target lv.ty.ty true = some (.flt .f64)) (hal : C.alignOf L.target (L.enums a.unit) lv.ty.ty = some al)
    (hp : pa.eval G ρ = some (.ptr q)) (hx : v.eval G ρ = some x) (hst : InstrStep G ρ (.store pa v al) m ρ' m') :
    ρ' = ρ ∧ ∃ fp, C.Red ⟨L, a⟩ (.op (.assign lv rv) ty [.loc q [], .val x []]) m (.val x fp) m' := by
  cases hst with
  | store hp' he hst' =>
    rw [hp] at hp'; cases hp'
    rw [hx] at he; cases he
    refine ⟨rfl, _, .assign hvol (flt_access hq hs hal) ?_ hst' ?_⟩
    · intro i j f g _ hf hg
      have hf' : f = [] := by
        rcases i with _ | _ | i <;> simp at hf <;> first | exact hf | exact hf.symm
      subst hf'; simp [C.Conflict]
    · simp [C.WriteClash]

/-- `d = v` of a `double` `d`, both operands' code run, through
`own_headOK` at the flag: each step of the lowered `store` advances to a
match whose result is the stored value `v` (C17 6.5.16p3), or C goes
wrong. -/
example {vo : Bool} (hP : StepParts) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {lv rv ty kl kr n p n₁ v n₂ al}
    (henv : NodeEnv X G L a (.op (.assign lv rv) ty [kl, kr]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GR L a (.op (.assign lv rv) ty [kl, kr])) (ht : TRAt Y ⟨true, vo, false, false, false⟩ (.op (.assign lv rv) ty [kl, kr]) false)
    (hl : MLAt X G ρ m true kl n [] p n₁) (hs : styOf? X.P.enums X.T lv.ty.ty true = some (.flt .f64))
    (hr : MRAt X G ρ m true kr n₁ [] (some ⟨.flt .f64, v⟩) n₂) (hal : C.alignOf X.T X.P.enums lv.ty.ty = some al)
    (hv : lv.ty.quals.volatile = false) (hst : InstrStep G ρ (.store p v al) m ρ' m') :
    AdvAt X L a G true ρ' (.op (.assign lv rv) ty [kl, kr]) m m' n [] (some ⟨.flt .f64, v⟩) n₂ := by
  simpa [flatS] using (own_headOK hP henv hE hg ht (.assign hl hs hr hal hv) id (by simp)).1 ρ' m' _ (.instr hst)

/-- The copy of a `double` `?:`'s chosen operand's value into the node's
temporary, through `own_headOK` at the flag: the `set` advances to a
match whose result is that temporary, holding C's chosen value (C17
6.5.15p4), or C goes wrong. -/
example {vo : Bool} (hP : StepParts) {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {cnd x y ty fp kb n n₂ n₅ eb n₃ n₄}
    (henv : NodeEnv X G L a (.seqd (.cond cnd x y) ty fp kb) m) (hE : X.P.enums = Y.P.enums)
    (hg : GR L a (.seqd (.cond cnd x y) ty fp kb)) (ht : TRAt Y ⟨true, vo, false, false, false⟩ (.seqd (.cond cnd x y) ty fp kb) false)
    (hvd : ty.ty ≠ .void) (hn : n ≤ n₂) (h₂₅ : n₂ < n₅) (h₃₄ : n₃ ≤ n₄)
    (hb : MRAt X G ρ m true kb n₅ [] (some ⟨.flt .f64, eb⟩) n₃)
    (hst : InstrStep G ρ (.set (⟨n₂⟩ : Temp (.flt .f64)) eb) m ρ' m') :
    AdvAt X L a G true ρ' (.seqd (.cond cnd x y) ty fp kb) m m' n [] (some ⟨.flt .f64, .temp ⟨n₂⟩⟩) n₄ := by
  simpa [flatS] using
    (own_headOK hP henv hE hg ht (.condValRight hvd hn h₂₅ h₃₄ hb) id (by simp)).1 ρ' m' _ (.instr hst)

/-! ### BF-4b-iii-c-2: the bit-field stage in the expression match

Interface checks only; the concrete fixtures are BF-4b-iii-d's. -/

/-- An interface check: a bit-field stage (`BfMidH`) is a stage of the
expression match at either flag (`MidHAt.bf`), at the units' structures
and unions `cs`. -/
example {G : Cfg.Ctx} {ρ₀ ρ : Cfg.Temps} {m mL : C.Mem} {es : Array EnumInfo} {cs : Array Composite} {fl : Bool}
    {h : C.RExpr} {n₀ n₀' : Nat} {code : List St} {r₀ : Option AExpr}
    (hb : BfMidH G ρ₀ m Target.x86_64_linux es cs h n₀ ρ mL code r₀ n₀') :
    MidHAt G ρ₀ m es cs fl h n₀ ρ mL code r₀ n₀' :=
  .bf hb

/-- An interface check: C's combined step with a read-back still to run
(`BfReadBack`) is `MidOut`'s done case, its code not empty. -/
example {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ₀ ρ' : Cfg.Temps} {m mL' mC' : C.Mem} {fl : Bool} {hd : C.RExpr}
    {n₀ n₀' : Nat} {rest : List St} {r₀ : Option AExpr} {v : C.Val} {fp : C.Footprint}
    (hred : C.Red ⟨L, A⟩ hd m (.val v fp) mC') (hm : C.Mem.MemEq mC' mL') (hb : BfReadBack G ρ' mC' v rest r₀ n₀ n₀')
    (hrb : RB n₀' r₀) (hle : n₀ ≤ n₀') (hag : AgreeBelow n₀ ρ₀ ρ') :
    MidOut L A G ρ₀ m fl hd n₀ ρ' mL' rest r₀ n₀' :=
  .inr (.inl ⟨v, fp, mC', hred, hm, .inr hb, hrb, hle, hag⟩)

/-- An interface check: a postfix `++`/`--`'s read-back, in the shape its
stage leaves it (the read-back `bfload` into `n₁ + 4`, the value in the
first `bfload`'s temporary `n₁`), is an operand match
(`MRAt.valBfRead` at a result temporary other than the `bfload`'s). -/
example {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {fl : Bool} {v : C.Val} {fp : C.Footprint}
    {n₁ : Nat} {a : Expr .ptr} {bf : BitFieldLayout} {sz : Nat} {w : Bits} {s : Bool}
    (hst : ∀ ρ' m', InstrStep G ρ (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz) m ρ' m' →
      m' = m ∧ (Expr.temp (⟨n₁⟩ : Temp (.int w s))).eval G ρ' = some v)
    (hex : ∃ ρ' m', InstrStep G ρ (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz) m ρ' m') (hty : TyOK (.int w s) v) :
    MRAt X G ρ m fl (.val v fp) n₁ [.instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz)]
      (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 5) :=
  (show BfReadBack G ρ m v _ _ n₁ (n₁ + 5) from
    ⟨_, _, _, _, _, _, _, rfl, rfl, hst, hex, hty, by omega, by omega, by omega⟩).mrat

/-- No stage of the expression match, without the floats slice, has a
lone `bfload` left: a bit-field stage leaves it only after its `bfstore`,
where `MidOut` is its done case (`BfMidH.step`). -/
theorem midHAt_not_readBack {G : Cfg.Ctx} {ρ₀ ρ : Cfg.Temps} {m mL : C.Mem} {es : Array EnumInfo}
    {cs : Array Composite} {hd : C.RExpr} {n₀ n₀' : Nat} {r₀ : Option AExpr} {x : Nat} {w : Bits} {s : Bool}
    {a : Expr .ptr} {bf : BitFieldLayout} {sz : Nat}
    (h : MidHAt G ρ₀ m es cs false hd n₀ ρ mL [.instr (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz)] r₀ n₀') : False := by
  cases h with
  | compound _ _ _ _ _ _ _ _ _ _ _ hs => cases hs
  | incDec _ _ _ _ _ _ _ hs => cases hs
  | ptrCompound _ _ _ _ _ _ _ _ _ hend =>
    obtain ⟨pre, he⟩ := hend
    cases pre with
    | nil => simp at he
    | cons _ pre => cases pre <;> simp at he
  | ptrIncDec _ _ _ _ _ _ _ _ hend =>
    obtain ⟨pre, he⟩ := hend
    cases pre with
    | nil => simp at he
    | cons _ pre => cases pre <;> simp at he
  | bf hb =>
    cases hb with
    | compound _ _ _ _ _ _ _ _ _ _ _ _ _ hs => cases hs
    | incDec _ _ _ _ _ _ _ _ _ _ hs => cases hs

/-- An interface check: from a bit-field stage at its `bfstore` (its code
the `bfstore` and the read-back `bfload`), a step of the `bfstore` where
C's redex does not go wrong is C's combined step, with the read-back
still to run, its result temporary that of `r₀` (`BfMidH.step`,
`MidOut`'s done case with `BfReadBack`). -/
example {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ₀ ρ ρ' : Cfg.Temps} {m mL mL' : C.Mem} {hd : C.RExpr}
    {n₀ n₀' : Nat} {r₀ : Option AExpr} {i : Instr} {x : Nat} {w : Bits} {s : Bool} {a : Expr .ptr}
    {bf : BitFieldLayout} {sz : Nat} (hT : L.target = Target.x86_64_linux)
    (hb : BfMidH G ρ₀ m Target.x86_64_linux (L.enums A.unit) (L.comps A.unit) hd n₀ ρ mL
      [.instr i, .instr (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz)] r₀ n₀')
    (hs : InstrStep G ρ i mL ρ' mL') (hnw : ¬ C.RedWrong ⟨L, A⟩ hd m) :
    ∃ v fp mC', C.Red ⟨L, A⟩ hd m (.val v fp) mC' ∧ C.Mem.MemEq mC' mL' ∧
      BfReadBack G ρ' mC' v [.instr (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz)] r₀ n₀ n₀' := by
  rcases (hb.step (fl := false) hT).1 _ _ hs with ⟨-, hM⟩ | ⟨v, fp, mC', hr, hm, hd', -⟩ | hw
  · exact (midHAt_not_readBack hM).elim
  · exact ⟨v, fp, mC', hr, hm, hd'.resolve_left (by simp)⟩
  · exact absurd hw hnw

/-- An interface check: `own_enter` at `bf := true` on a bit-field
`++`/`--` (`OwnAt.bfincDec`): a step of its lowered `bfload` begins the
stage (after C catches up on the designator) with the three `set`s, the
`bfstore` and the read-back left, the result the read-back's temporary
`n₁ + 4` for a prefix operator and the `bfload`'s `n₁` for a postfix one,
the temporaries ending at `n₁ + 5`; or C goes wrong. A `bfload` with no
step makes C go wrong. Given the volatile condition at that `bfload`. -/
example {am mem fl vo : Bool} {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ : Cfg.Temps} {m mL : C.Mem} {pre inc k ct fe ty x c' i bty c₀ l₀ kl n p n₁ bo sz w s wc sc} {h : C.RExpr}
    (hh : h = .op (.incDec pre inc (.mk (.bitField x c' i) bty c₀ l₀) k ct fe) ty [.op (.bitField x c' i) bty [kl]])
    (hAt : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (hcs : L.comps a.unit = X.P.composites)
    (hT : L.target = Target.x86_64_linux) (hg : GRAt L a true h) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ h true)
    (hl : MLAt X G ρ m fl kl n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc))
    (hm : C.Mem.MemEq m mL) (hw : C.MInv m) (hva : VolAccAt L a h m) (hvol : BfLoadVolOK L a G ρ m x c' i kl p bo) :
    (∀ ρ' mL', InstrStep G ρ (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz) mL ρ' mL' →
      Ent L a h m (fun h' => MidHAt G ρ m X.P.enums X.P.composites fl h' n ρ' mL'
        (compSetsW n₁ (wl := w) (sl := s) (incEr inc n₁ wc sc) (bfFin n₁ p bo sz w s))
        (some (if pre then ⟨.int w s, .temp ⟨n₁ + 4⟩⟩ else ⟨.int w s, .temp ⟨n₁⟩⟩)) (n₁ + 5))) ∧
    ((¬ ∃ ρ' mL', InstrStep G ρ (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz) mL ρ' mL') → Wrongs L a h m) := by
  subst hh
  obtain ⟨i₀, rest, hc, -, -, -, -, hst, hstk⟩ := own_enter (bf := true) hAt hE hcs hT hg ht (.bfincDec hl hb h₂ hk)
    trivial hm hw hva (hbfv := by intros; rename_i hh hc; cases hh; cases hc; exact hvol)
  simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨hst, hstk⟩

/-- An interface check: `own_enter` at `bf := true` on a bit-field
compound assignment in an integer computation type (`OwnAt.bfcompound`):
a step of its lowered `bfload` begins the stage (after C catches up on
the designator and the right operand) with the three `set`s, the
`bfstore` and the read-back left, the result the read-back's temporary
`n₂ + 4`, the temporaries ending at `n₂ + 5`; or C goes wrong. A `bfload`
with no step makes C go wrong. No premise about the right operand beyond
its match. -/
example {am mem fl vo : Bool} {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Frontend.Typed.Ctx}
    {ρ : Cfg.Temps} {m mL : C.Mem} {op k rv ct tc fc fe ty x c' i bty c₀ l₀ kl kr n p n₁ vr n₂ bo sz w s wc sc er}
    {h : C.RExpr}
    (hh : h = .op (.compoundAssign op k (.mk (.bitField x c' i) bty c₀ l₀) rv ct tc fc fe) ty
      [.op (.bitField x c' i) bty [kl], kr])
    (hAt : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (hcs : L.comps a.unit = X.P.composites)
    (hT : L.target = Target.x86_64_linux) (hg : GRAt L a true h) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ h true)
    (hl : MLAt X G ρ m fl kl n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ [] (some vr) n₂)
    (h₂ : styOf? X.P.enums X.T ct.ty fl = some (.int wc sc)) (hk : KindR k (.int wc sc))
    (har : ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩)
    (hm : C.Mem.MemEq m mL) (hw : C.MInv m) (hva : VolAccAt L a h m) (hvol : BfLoadVolOK L a G ρ m x c' i kl p bo) :
    (∀ ρ' mL', InstrStep G ρ (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz) mL ρ' mL' →
      Ent L a h m (fun h' => MidHAt G ρ m X.P.enums X.P.composites fl h' n ρ' mL'
        (compSetsW n₂ (wl := w) (sl := s) er (bfFin n₂ p bo sz w s))
        (some ⟨.int w s, .temp ⟨n₂ + 4⟩⟩) (n₂ + 5))) ∧
    ((¬ ∃ ρ' mL', InstrStep G ρ (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz) mL ρ' mL') → Wrongs L a h m) := by
  subst hh
  obtain ⟨i₀, rest, hc, -, -, -, -, hst, hstk⟩ := own_enter (bf := true) hAt hE hcs hT hg ht
    (.bfcompound hl hb hr h₂ hk har) trivial hm hw hva (hbfv := by intros; rename_i hh hc; cases hh; cases hc; exact hvol)
  simp only [List.cons.injEq, Lc.Stmt.instr.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  exact ⟨hst, hstk⟩

end HeadsAt

end VerifiedCC.Proof.Lower.MatchTests
