/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprVlaMod
import VerifiedCC.Proof.Lower.CombinedVla
import VerifiedCC.Proof.Lower.TInvVlaTests

/-!
# Tests of the expression simulation's VLA parts

VLA PR 2c-i (docs/design/VLA.md, section 10, row 2), on the fixtures of
the progress invariant's tests (`Progress.VlaGETests`):

- `sizeof(int[b])` (`vlaSz`), whose size operand is the constant `4`
  and which lowers to no code of its own (`LowRAt.vlaSizeof`): its
  `LowRAt.catchUp` instance at `vla := true` holds (`CU`, which admits
  either catching up to the lowered constant's value or going wrong);
  at `vla := false` it is not typed (`vlaSz_srcT`), so the catch-up
  does not apply;
- C's steps from `sizeof(int[b])` to the value `4`, with the memory
  unchanged, exist concretely: its unfolding, the constant and
  `Red.vlaSizeof`;
- (2c-ii-a) the bound expression `b = 3, 0` (`vbx`, on
  `Progress.VlaProgressTests`' unit), once its bound is stored and its
  `rest` is a value: its `MRAt.catchUp` instance at `vla := true` holds
  (`MRAt.vlaBoundRight`, `CU.vlaBoundR`); at `vla := false` it is not
  typed;
- the no-held-read premise of `MRAt.vmPtrCompoundSz` holds with the size
  started and fails at the held stage (`C.heldRead`);
- C starts the element size of `p += 1` and `p++` concretely
  (`Red.vmCompoundStride`, `Red.vmIncDecStride`);
- (2c-ii-b) on `vbAct`'s real hidden bound object (`vb_localVar`), a
  bound of `0`, `-1` or `2 ^ 64` goes wrong (`vlaBound_wrong`); the
  positivity and range premises of `vlaBound_init` hold for `3` and
  `2 ^ 64 - 1` (arithmetic only); and the displacement identity of the
  lowered `++`/`--` (`incDec_disp`, arithmetic only).

Owner: the VLA lane (2c-i, 2c-ii).
-/

namespace VerifiedCC.Proof.Lower.ExprVlaTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress.VlaGETests

/-- The context of `VlaGETests`' expressions. -/
private def Yw : Typed.Ctx := Progress.ctxOf wUnit aW

private def ulQ : QualType := .mk (.int .ulong) {} none

/-- `sizeof(int[b])` lowers to its size operand's constant. -/
theorem vlaSz_low {X : Lower.ECtx} (hs : styOf? X.P.enums X.T ulQ.ty false = some (.int .b64 false)) :
    LowRAt X false vlaSz 0 [] (some ⟨.int .b64 false, constOf .b64 false 4⟩) 0 :=
  .vlaSizeof (.intConst hs)

/-- **The catch-up on `sizeof(int[b])` applies at `vla := true`**: C catches
up to the lowered constant's value or goes wrong (`CU`). -/
theorem vlaSz_cu {X : Lower.ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} (hA : AtomR X G LW aW)
    (hE : X.P.enums = Yw.P.enums) (hs : styOf? X.P.enums X.T ulQ.ty false = some (.int .b64 false)) :
    CU LW aW G ρ (.src vlaSz) m (some ⟨.int .b64 false, constOf .b64 false 4⟩) :=
  LowRAt.catchUp (F := ⟨false, false, true, false, false⟩) hA hE (vlaSz_low hs) rfl ge_vlaSz
    (TInvVlaTests.vlaSz_srcT.1 : SrcTAt Yw ⟨false, false, true, false, false⟩ vlaSz false)

/-- Not at `vla := false`: `sizeof(int[b])` is not typed there. -/
example : ¬ SrcTAt Yw ⟨false, false, false, false, false⟩ vlaSz false := TInvVlaTests.vlaSz_srcT.2

/-- C's steps from `sizeof(int[b])` to `4`: the unfolding, the constant,
and `Red.vlaSizeof`. -/
example {m : C.Mem} : RStar LW aW (.src vlaSz) m (.val (.int 4) []) m :=
  .step (.red (C.Red.vmUnfold rfl)) <|
    ((RStar.step (.red C.Red.intConst) .refl).ctx (isCtx_one _ _)).trans
      (.step (.red C.Red.vlaSizeof) .refl)

/-- The public catch-up holds at an abstract flag record: no relation
between `va`, `vo`, `fl` and `am` is assumed. -/
example {X : Lower.ECtx} {Y : Typed.Ctx} {G : Cfg.Ctx} {L : C.Linked} {a : C.Act} {ρ : Cfg.Temps} {m : C.Mem}
    {F : Progress.Flags} {e : Ast.Expr} {n n' : Nat} {r : Option AExpr} (hA : AtomR X G L a)
    (hE : X.P.enums = Y.P.enums) (h : LowRAt X F.fl e n [] r n') (hg : Progress.GE L a e) (ht : SrcTAt Y F e false) :
    CU L a G ρ (.src e) m r :=
  LowRAt.catchUp hA hE h rfl hg ht

/-! ### VLA PR 2c-ii-a -/

private def posB : SrcPos := { file := "t.c", line := 1, col := 1 }
private def intB : QualType := .mk (.int .int) {} none

/-- `b = 3, 0`'s bound expression, as in `TInvVlaTests`. -/
private def vbx : Ast.Expr :=
  .mk (.vlaBoundExpr "b" (.mk (.intConst 3) ulQ .rvalue posB) (.mk (.intConst 0) intB .rvalue posB)) intB .rvalue posB

private theorem vbx_srcT : SrcTAt (actY Progress.VlaProgressTests.vbUnit Progress.VlaProgressTests.vbAct)
    ⟨false, false, true, false, false⟩ vbx false :=
  .inl (by decide +kernel)

/-- **The catch-up on a stored bound's `rest` applies at `vla := true`**
(`MRAt.vlaBoundRight`, `CU.vlaBoundR`): once the bound is stored and
`rest` is a value whose code has run, C catches up to it or goes wrong.
`rest`'s match may start at a later temporary than the node's (`n ≤ n₁`:
the bound's code ran in between). -/
theorem vbx_cu {X : Lower.ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m m₀ : C.Mem} {L : C.Linked} {a : C.Act}
    {v : C.Val} {fp fp' : C.Footprint} {r : Option AExpr} {n n₁ : Nat} (hA : AtomR X G L a)
    (hE : X.P.enums = (actY Progress.VlaProgressTests.vbUnit Progress.VlaProgressTests.vbAct).P.enums)
    (hv : ValR G ρ v r) (hr : RB n₁ r) (hn : n ≤ n₁) :
    CU L a G ρ (.seqd (.vlaBoundExpr "b" (.mk (.intConst 3) ulQ .rvalue posB) (.mk (.intConst 0) intB .rvalue posB))
      intB fp (.val v fp')) m r :=
  MRAt.catchUp (m₀ := m₀) (F := ⟨false, false, true, false, false⟩) hA hE
    (MRAt.vlaBoundRight (n := n) hn (MRAt.val hv hr (Nat.le_refl n₁))) rfl
    (.seqd (fun _ _ h => by cases h) .val) (.seqd ⟨_, _, vbx_srcT⟩ .val)

/-- Not at `vla := false`: the bound expression is not typed there. -/
example : ¬ SrcTAt (actY Progress.VlaProgressTests.vbUnit Progress.VlaProgressTests.vbAct)
    ⟨false, false, false, false, false⟩ vbx false :=
  not_srcT_vlaBound

/-- The premise of `MRAt.vmPtrCompoundSz` that no read is held excludes
exactly the held stages: with the size started or computed it holds,
and with the held bytes as the third operand (`Red.compoundRead`) or
before the size (`Red.vmCompoundStrideHeld`'s four operands) it fails. -/
example {lv i sz : Ast.Expr} {sub : Bool} {p : C.Ptr} {f₁ f₂ f₃ : C.Footprint} {y : C.Val} {bs : List C.AByte}
    {z : Int} {k : C.RExpr} :
    C.heldRead (.vmPtrCompoundAssign lv i sz sub) [.loc p f₁, .val y f₂, .src sz] = false ∧
      C.heldRead (.vmPtrCompoundAssign lv i sz sub) [.loc p f₁, .val y f₂, .val (.int z) f₃] = false ∧
      C.heldRead (.vmPtrCompoundAssign lv i sz sub) [.loc p f₁, .val y f₂, .val (.agg bs) []] = true ∧
      C.heldRead (.vmPtrCompoundAssign lv i sz sub) [.loc p f₁, .val y f₂, .val (.agg bs) [], k] = true := by
  simp [C.heldRead, C.compoundLhs]

/-- C starts the element size of `p += 1` (`Red.vmCompoundStride`) and of
`p++` (`Red.vmIncDecStride`) once their operands are evaluated. -/
example {m : C.Mem} {p : C.Ptr} {f₁ f₂ : C.Footprint} :
    RStar LW aW (.op vmCAdd.node vmCAdd.ty [.loc p f₁, .val (.int 1) f₂]) m
      (.op vmCAdd.node vmCAdd.ty [.loc p f₁, .val (.int 1) f₂, .src (.mk (.intConst 4) ulQ .rvalue posB)]) m :=
  .step (.red (C.Red.vmCompoundStride rfl rfl)) .refl

example {m : C.Mem} {p : C.Ptr} {f : C.Footprint} :
    RStar LW aW (.op vmInc.node vmInc.ty [.loc p f]) m
      (.op vmInc.node vmInc.ty [.loc p f, .src (.mk (.intConst 4) ulQ .rvalue posB)]) m :=
  .step (.red (C.Red.vmIncDecStride rfl)) .refl

/-! ### VLA PR 2c-ii-b -/

open Progress.VlaProgressTests in
/-- `vbAct`'s hidden bound object `b` is `bVar`, a `size_t`. -/
theorem vb_localVar : vbAct.localVar "b" = some bVar ∧ bVar.type.ty = .int .ulong :=
  ⟨by simp [C.Act.localVar, vbAct, vbBody, bVar], rfl⟩

open Progress.VlaProgressTests in
/-- On `vbAct`'s real bound object, a bound of `0`, of `-1` (which the
lowered `init` would convert to `SIZE_MAX`) and of `2 ^ 64` (which
`size_t` cannot hold, a restriction of the model) are undefined: C17
6.7.6.2p5 for the first two; `Red.vlaBoundL` has no step and the redex
goes wrong. -/
example {m : C.Mem} {sz rest : Ast.Expr} {ty : QualType} {fp : C.Footprint} :
    C.RedWrong ⟨LV, vbAct⟩ (.op (.vlaBoundExpr "b" sz rest) ty [.val (.int 0) fp]) m ∧
      C.RedWrong ⟨LV, vbAct⟩ (.op (.vlaBoundExpr "b" sz rest) ty [.val (.int (-1)) fp]) m ∧
      C.RedWrong ⟨LV, vbAct⟩ (.op (.vlaBoundExpr "b" sz rest) ty [.val (.int (2 ^ 64)) fp]) m :=
  ⟨vlaBound_wrong vb_localVar.1 vb_localVar.2 (by simp),
    vlaBound_wrong vb_localVar.1 vb_localVar.2 (by simp),
    vlaBound_wrong vb_localVar.1 vb_localVar.2 (by decide)⟩

/-- The positivity and range premises of `vlaBound_init` (arithmetic
only): `vbx`'s `3` and `2 ^ 64 - 1` meet them, `2 ^ 64` does not. -/
example : (0 < (3 : Int) ∧ C.InRange LW.target .ulong 3) ∧
    C.InRange LW.target .ulong (2 ^ 64 - 1) ∧ ¬ C.InRange LW.target .ulong (2 ^ 64) := by decide

/-- The displacement identity of `++`/`--` (arithmetic only): the
lowered `ptrAddDyn`'s `sub := !inc` by one is C's `+1`/`-1`. -/
example : (if (!true) = true then (-1 : Int) else 1) * 12 = 12 ∧ (if (!false) = true then (-1 : Int) else 1) * 12 = -12 ∧
    (if true then (1 : Int) else -1) * 12 = (if (!true) = true then -1 else 1) * 12 ∧
    (if false then (1 : Int) else -1) * 12 = (if (!false) = true then -1 else 1) * 12 :=
  ⟨rfl, rfl, incDec_disp true 12, incDec_disp false 12⟩

end VerifiedCC.Proof.Lower.ExprVlaTests
