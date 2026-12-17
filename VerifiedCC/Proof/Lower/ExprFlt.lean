/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwn
import VerifiedCC.Proof.Lower.Frame
import VerifiedCC.Proof.Lower.ExprStuck
import VerifiedCC.Bridge.Expr

/-!
# The floating nodes' own steps

The floats slice's heads (`OwnAt` at `true`) whose own code is one
instruction: `-x` (`fneg`), the floating arithmetic (`farith`), the
floating comparisons (`fcmp`) and the conversions involving a floating
type (`itof`, `ftoi`, `fconv`; `FltConvR`). Each step of the instruction
is C's rule for the node (`Red.fneg`, `Red.farith`, `Red.cmpFlt`,
`Red.conv` with `Conv.intToFlt`, `Conv.fltToInt`, `Conv.fltToFlt`) or C
goes wrong; an instruction with no step makes C go wrong (`HeadOKAt` at
`true`).

The floating arithmetic and conversions between floating formats are
nondeterministic in both semantics (`C.FltArith`, `C.FltConv`): the
lowered instruction's choice is one C permits, so C takes the same.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-! ### Floating values of a format -/

theorem tyOK_fltVal (f : C.FFmt) (b : BitVec f.bits) : TyOK (.flt f) (fltVal f b) := by
  cases f <;> simp [TyOK, fltVal]

theorem tyOK_fltNeg {f : C.FFmt} {v r : C.Val} (h : C.fltNeg f v = some r) : TyOK (.flt f) r := by
  cases f <;> cases v <;> simp [C.fltNeg] at h <;> subst h <;> simp [TyOK]

theorem tyOK_fltArith {f : C.FFmt} {o : ArithOp} {x y r : C.Val} (h : C.FltArith f o x y r) : TyOK (.flt f) r := by
  cases h <;> simp [TyOK]

theorem tyOK_fltConv {f f' : C.FFmt} {v r : C.Val} (h : C.FltConv f f' v r) : TyOK (.flt f') r := by
  cases h <;> simp [TyOK]

theorem tyOK_intToFltS (s : Bool) (f : C.FFmt) (z : Int) : TyOK (.flt f) (intToFltS s f z) := by
  cases f <;> simp [TyOK, intToFltS]

/-- A value of a floating type is no complex value. -/
theorem tyOK_flt_cplxRe {f : C.FFmt} {v re : C.Val} (h : TyOK (.flt f) v) (hre : C.cplxRe v = some re) : False := by
  cases v <;> simp [C.cplxRe] at hre <;> simp [TyOK] at h

/-- A value of a floating type is of one format. -/
theorem fmt_eq {f f' : C.FFmt} {v : C.Val} (h : TyOK (.flt f) v) (h' : isFltOf f' v = true) : f = f' := by
  cases f' <;> cases v <;> simp [isFltOf] at h' <;> simp [TyOK] at h <;> exact h

theorem fltConv_src {f f' : C.FFmt} {v r : C.Val} (h : C.FltConv f f' v r) : isFltOf f v = true := by
  cases h <;> rfl

theorem fltToInt_src {T : Target} {k : IntKind} {f : C.FFmt} {v : C.Val} {r : Int} (h : C.fltToInt T k f v = some r) :
    isFltOf f v = true := by
  cases f <;> cases v <;> first | rfl | simp [C.fltToInt] at h

theorem fltArith_src {f : C.FFmt} {o : ArithOp} {x y r : C.Val} (h : C.FltArith f o x y r) :
    isFltOf f x = true ∧ isFltOf f y = true := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem fbinOf_op {op : ArithOp} {o : FBin} (h : fbinOf op = some o) : o.op = op := by
  cases op <;> simp [fbinOf] at h <;> subst h <;> rfl

/-- The C conversion of an integer of kind `k` to a format is the
lowering's of its signedness. -/
theorem intToFlt_S {T : Target} {k : IntKind} {s : Bool} (hs : s = T.isSigned k) (f : C.FFmt) (z : Int) :
    C.intToFlt T k f z = intToFltS s f z := by
  subst hs; cases f <;> rfl

/-- The C conversion of a floating value to an integer kind is the
lowering's of its width and signedness. -/
theorem fltToInt_S {T : Target} {k : IntKind} {w : Bits} {s : Bool} (hw : w.n = T.intWidth k) (hs : s = T.isSigned k)
    (f : C.FFmt) (v : C.Val) : C.fltToInt T k f v = fltToIntS w s f v := by
  subst hs
  have h1 : T.intMin k = w.min (T.isSigned k) := by simp [Target.intMin, Bits.min, hw]
  have h2 : T.intMax k = w.max (T.isSigned k) := by simp [Target.intMax, Bits.max, hw]
  cases f <;> cases v <;> simp [C.fltToInt, fltToIntS, h1, h2]

theorem bits_n_le (w : Bits) : w.n ≤ 64 := by cases w <;> decide

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}

/-! ### `-x` -/

/-- **`-x` on a floating operand**: the lowered `set` of `fneg` is C's
`Red.fneg`. -/
theorem step_fneg {ak : ArithKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {f : C.FFmt} {x : Expr (.flt f)}
    {n₁ : Nat} (hka : C.arithFltOf L.target ak = some f) (hk : CU L a G ρ k m (some ⟨.flt f, x⟩))
    (hr : ReadsBelow n₁ x) (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x)) m ρ' m') :
    CUm L a G ρ' (.op (.unary .neg ak e) ty [k]) m m' (some ⟨.flt f, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.flt f, ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun v fp hv => ?_
    have h₁ := hv.1
    rw [← eval_agree hag _ hr] at h₁
    simp only [Expr.eval, h₁, Option.bind_some] at he
    exact CUm.red (.fneg hka he) (valR_set (tyOK_fltNeg he))

/-- **`-x` with no lowered step**: C's `Red.fneg` would give it one. -/
theorem step_fneg_stuck {ak : ArithKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {f : C.FFmt} {x : Expr (.flt f)}
    {n₁ : Nat} (hn : C.NodeInSlice L.target (.unary .neg ak e) ty) (hka : C.arithFltOf L.target ak = some f)
    (hk : CU L a G ρ k m (some ⟨.flt f, x⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x)) m ρ' m') :
    Wrongs L a (.op (.unary .neg ak e) ty [k]) m := by
  refine Wrongs.op1 hk fun v fp hv => Wrongs.of_nored (inSlice1 rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | unary => exact hv.2.2.1 _ rfl
  | cneg hf => cases ak <;> simp [C.arithFltOf] at hka <;> simp [C.cplxArithOf] at hf
  | fneg hf hneg =>
    rw [hka] at hf; cases hf
    exact h ⟨_, _, .set (by simp only [Expr.eval, hv.1, Option.bind_some]; exact hneg)⟩

/-! ### Floating arithmetic -/

/-- **Floating arithmetic**: the lowered `farith`'s result is one C's
`Red.farith` permits, unless the operands' accesses conflict
(undefined). -/
theorem step_farith {fe : Bool} {op : ArithOp} {ak : ArithKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr}
    {f : C.FFmt} {ea eb : Expr (.flt f)} {o : FBin} {n₂ : Nat} (hn : C.NodeInSlice L.target (.arith op ak x y fe) ty)
    (hka : C.arithFltOf L.target ak = some f) (ho : fbinOf op = some o)
    (ha : CU L a G ρ ka m (some ⟨.flt f, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.flt f, eb⟩))
    (hra : ReadsBelow n₂ ea) (hrb : ReadsBelow n₂ eb) (h : InstrStep G ρ (.farith ⟨n₂⟩ o ea eb) m ρ' m') :
    CUm L a G ρ' (.op (.arith op ak x y fe) ty [ka, kb]) m m' (some ⟨.flt f, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @farith _ _ _ _ _ _ va vb r hea heb hfa =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.flt f, ⟨n₂⟩⟩ r) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra, hea] at hx'; cases hx'
    rw [← eval_agree hag _ hrb, heb] at hy'; cases hy'
    rw [fbinOf_op ho] at hfa
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.farith hka hnc hfa) (valR_set (tyOK_fltArith hfa))
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | arith _ hnc' => exact hnc hnc'
      | farith _ hnc' => exact hnc hnc'
      | carith hf => cases ak <;> simp [C.arithFltOf] at hka <;> simp [C.cplxArithOf] at hf

/-- **Floating arithmetic with no lowered step**: the operands are not
both of the format, and C's `Red.farith` has no rule either. -/
theorem step_farith_stuck {fe : Bool} {op : ArithOp} {ak : ArithKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr}
    {f : C.FFmt} {ea eb : Expr (.flt f)} {o : FBin} {n₂ : Nat} (hn : C.NodeInSlice L.target (.arith op ak x y fe) ty)
    (hka : C.arithFltOf L.target ak = some f) (ho : fbinOf op = some o)
    (ha : CU L a G ρ ka m (some ⟨.flt f, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.flt f, eb⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.farith ⟨n₂⟩ o ea eb) m ρ' m') :
    Wrongs L a (.op (.arith op ak x y fe) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | arith => exact hx.2.2.1 _ rfl
  | carith hf => cases ak <;> simp [C.arithFltOf] at hka <;> simp [C.cplxArithOf] at hf
  | farith hf _ hfa =>
    rw [hka] at hf; cases hf
    rw [← fbinOf_op ho] at hfa
    exact h ⟨_, _, .farith hx.1 hy.1 hfa⟩

/-! ### Floating comparisons -/

/-- **A floating comparison**: the lowered `set` of `fcmp` is C's
`Red.cmpFlt`, unless the operands' accesses conflict. -/
theorem step_fcmp {fe : Bool} {op : CmpOp} {ck : CmpKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr}
    {f : C.FFmt} {ea eb : Expr (.flt f)} {n₂ : Nat} (hn : C.NodeInSlice L.target (.cmp op ck x y fe) ty)
    (hck : C.cmpFltOf L.target ck = some f)
    (ha : CU L a G ρ ka m (some ⟨.flt f, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.flt f, eb⟩))
    (hra : ReadsBelow n₂ ea) (hrb : ReadsBelow n₂ eb)
    (h : InstrStep G ρ (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb)) m ρ' m') :
    CUm L a G ρ' (.op (.cmp op ck x y fe) ty [ka, kb]) m m' (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra] at hx'
    rw [← eval_agree hag _ hrb] at hy'
    simp only [Expr.eval, hx', hy', cmpOf_op, Option.map_eq_some_iff] at he
    obtain ⟨t, ht, rfl⟩ := he
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.cmpFlt hck hnc ht) (valR_set (TyOK.int (intFits_ite _ _ _)))
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | cmpFlt _ hnc' => exact hnc hnc'
      | cmpInt _ hnc' => exact hnc hnc'
      | ptrEq _ hnc' => exact hnc hnc'
      | ptrRel _ hnc' => exact hnc hnc'
      | cmpNullptr _ _ _ _ _ _ hnc' => exact hnc hnc'
      | cmpCplx _ hf => cases ck <;> simp [C.cmpFltOf] at hck <;> simp [C.cmpCplxOf] at hf

/-- **A floating comparison with no lowered step**: the operands are not
both of the format, and C's `Red.cmpFlt` has no rule either. -/
theorem step_fcmp_stuck {fe : Bool} {op : CmpOp} {ck : CmpKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr}
    {f : C.FFmt} {ea eb : Expr (.flt f)} {n₂ : Nat} (hn : C.NodeInSlice L.target (.cmp op ck x y fe) ty)
    (hck : C.cmpFltOf L.target ck = some f)
    (ha : CU L a G ρ ka m (some ⟨.flt f, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.flt f, eb⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb)) m ρ' m') :
    Wrongs L a (.op (.cmp op ck x y fe) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | cmpFlt hf _ ht =>
    rw [hck] at hf; cases hf
    exact h ⟨_, _, .set (by simp only [Expr.eval, hx.1, hy.1, cmpOf_op, ht]; rfl)⟩
  | cmpInt => exact hx.2.2.1 _ rfl
  | ptrEq => exact hx.2.1 _ rfl
  | ptrRel => exact hx.2.1 _ rfl
  | cmpNullptr _ _ _ hx₀ =>
    cases xv <;> first | exact hx.2.2.1 _ rfl | exact hx.2.1 _ rfl | simp [C.NullVal] at hx₀
  | cmpCplx _ hf => cases ck <;> simp [C.cmpFltOf] at hck <;> simp [C.cmpCplxOf] at hf

/-! ### Conversions involving a floating type -/

/-- **An integer to a floating type**: the lowered `itof` is C's
`Conv.intToFlt`, the operand's lowered signedness its type's. -/
theorem step_itof {cf fe : Bool} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {x : Expr (.int w s)} {f : C.FFmt} {k₁ : IntKind} {n₁ : Nat}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (.conv ck e cf fe) ty)
    (hs : styOf? L.target ty.ty true = some (.flt f)) (he : e.ty.ty = .int k₁) (hsg : s = L.target.isSigned k₁)
    (h64 : L.target.intWidth k₁ ≤ 64) (hk : CU L a G ρ k m (some ⟨.int w s, x⟩)) (hr : ReadsBelow n₁ x)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.flt f)) (.itof x)) m ρ' m') :
    CUm L a G ρ' (.op (.conv ck e cf fe) ty [k]) m m' (some ⟨.flt f, .temp ⟨n₁⟩⟩) := by
  obtain ⟨fk, hfk, hff⟩ := styOf_flt_inv hs
  cases h with
  | @set _ _ _ val _ hev =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.flt f, ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun v fp hv => ?_
    have h₁ := hv.1
    rw [← eval_agree hag _ hr] at h₁
    cases v with
    | int z =>
      simp only [Expr.eval, h₁, IR.asInt, Option.some.injEq] at hev
      subst hev
      by_cases hc : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.conv ck e cf fe) ty [.val (.int z) fp]) m r' m''
      · obtain ⟨r', m'', hred⟩ := hc
        have hred' := hred
        cases hred with
        | conv hc =>
          rw [he, hfk] at hc
          cases hc with
          | intToFlt hk' hsrc hw hdst hf' hres =>
            cases hsrc; cases hdst; rw [hff] at hf'; cases hf'
            subst hres
            rw [intToFlt_S hsg] at hred'
            exact CUm.red hred' (valR_set (tyOK_intToFltS _ _ _))
          | wideToFlt _ hsrc hw => cases hsrc; exact absurd (show L.target.intWidth k₁ > 64 from hw) (by omega)
          | _ => simp_all
        | convEnumFlt _ hen => rw [he, hfk] at hen; simp [C.enumFltConvTys] at hen
      · exact CUm.wrong (inSlice1 rfl hn) hc
    | _ => simp [Expr.eval, h₁, IR.asInt] at hev

/-- **An integer to a floating type with no lowered step**: the operand
is no integer, and C's conversion has no rule either. -/
theorem step_itof_stuck {cf fe : Bool} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {x : Expr (.int w s)} {f : C.FFmt} {k₁ : IntKind} {n₁ : Nat}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (.conv ck e cf fe) ty)
    (hs : styOf? L.target ty.ty true = some (.flt f)) (he : e.ty.ty = .int k₁)
    (hk : CU L a G ρ k m (some ⟨.int w s, x⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₁⟩ : Temp (.flt f)) (.itof x)) m ρ' m') :
    Wrongs L a (.op (.conv ck e cf fe) ty [k]) m := by
  obtain ⟨fk, hfk, -⟩ := styOf_flt_inv hs
  refine Wrongs.op1 hk fun v fp hv => ?_
  cases v with
  | int z => exact absurd ⟨_, _, .set (by simp only [Expr.eval, hv.1, IR.asInt]; rfl)⟩ h
  | _ =>
    refine Wrongs.of_nored (inSlice1 rfl hn) ?_
    rintro ⟨r', m'', hred⟩
    cases hred with
    | conv hc => rw [he, hfk] at hc; cases hc <;> simp_all
    | convEnumFlt _ hen => rw [he, hfk] at hen; simp [C.enumFltConvTys] at hen
    | _ => simp_all

/-- **A floating value to an integer type**: the lowered `ftoi` is C's
`Conv.fltToInt`, of the type's width and signedness. -/
theorem step_ftoi {cf fe : Bool} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {f : C.FFmt}
    {x : Expr (.flt f)} {w s} {n₁ : Nat} 
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (.conv ck e cf fe) ty)
    (hs : styOf? L.target ty.ty true = some (.int w s)) (hnb : ty.ty ≠ .int .bool)
    (hk : CU L a G ρ k m (some ⟨.flt f, x⟩)) (hr : ReadsBelow n₁ x)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w s)) (.ftoi x)) m ρ' m') :
    CUm L a G ρ' (.op (.conv ck e cf fe) ty [k]) m m' (some ⟨.int w s, .temp ⟨n₁⟩⟩) := by
  have hs' := styOf?_unflag hs (fun _ h => by cases h)
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs'
  rw [hk₂] at hs' hnb
  obtain ⟨-, hw, hsg⟩ := styOf_int hs' (fun h => hnb (by rw [h]))
  cases h with
  | @set _ _ _ val _ hev =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w s, ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun v fp hv => ?_
    have h₁ := hv.1
    rw [← eval_agree hag _ hr] at h₁
    simp only [Expr.eval, h₁, Option.map_eq_some_iff] at hev
    obtain ⟨z, hz, rfl⟩ := hev
    by_cases hc : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.conv ck e cf fe) ty [.val v fp]) m r' m''
    · obtain ⟨r', m'', hred⟩ := hc
      have hred' := hred
      cases hred with
      | conv hc =>
        rw [hk₂] at hc
        cases hc with
        | fltToInt _ _ _ hdst _ _ hres =>
          cases hdst
          cases fmt_eq hv.2 (fltToInt_src hres)
          rw [fltToInt_S hw hsg, hz] at hres; cases hres
          exact CUm.red hred' (valR_set (TyOK.int (Bridge.fltToIntS_fits hz)))
        | fltToWide _ _ _ hdst hw' =>
          cases hdst; exact absurd (show L.target.intWidth k₂ > 64 from hw') (by have := bits_n_le w; omega)
        | _ => first | exact (hv.2.2.1 _ rfl).elim | exact (hv.2.1 _ rfl).elim | exact (tyOK_flt_cplxRe hv.2 (by assumption)).elim | simp_all
      | convEnumFlt _ hen => rw [hk₂] at hen; simp [C.enumFltConvTys] at hen
      | castAgg _ h₂ => rw [hk₂] at h₂; cases h₂
    · exact CUm.wrong (inSlice1 rfl hn) hc

/-- **A floating value to an integer type with no lowered step**: the
operand is no value of the format; or it is a NaN or an infinity, which
has no integer truncation; or it is finite and its truncation is out of
the type's range (undefined, C17 6.3.1.4p1). C's conversion has no rule
either. -/
theorem step_ftoi_stuck {cf fe : Bool} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {f : C.FFmt}
    {x : Expr (.flt f)} {w s} {n₁ : Nat} 
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (.conv ck e cf fe) ty)
    (hs : styOf? L.target ty.ty true = some (.int w s)) (hnb : ty.ty ≠ .int .bool)
    (hk : CU L a G ρ k m (some ⟨.flt f, x⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w s)) (.ftoi x)) m ρ' m') :
    Wrongs L a (.op (.conv ck e cf fe) ty [k]) m := by
  have hs' := styOf?_unflag hs (fun _ h => by cases h)
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs'
  rw [hk₂] at hs' hnb
  obtain ⟨-, hw, hsg⟩ := styOf_int hs' (fun h => hnb (by rw [h]))
  refine Wrongs.op1 hk fun v fp hv => Wrongs.of_nored (inSlice1 rfl hn) ?_
  rintro ⟨r', m'', hred⟩
  cases hred with
  | conv hc =>
    rw [hk₂] at hc
    cases hc with
    | fltToInt _ _ _ hdst _ _ hres =>
      cases hdst
      cases fmt_eq hv.2 (fltToInt_src hres)
      rw [fltToInt_S hw hsg] at hres
      exact h ⟨_, _, .set (by simp only [Expr.eval, hv.1, hres]; rfl)⟩
    | fltToWide _ _ _ hdst hw' =>
      cases hdst; exact absurd (show L.target.intWidth k₂ > 64 from hw') (by have := bits_n_le w; omega)
    | _ => first | exact (hv.2.2.1 _ rfl).elim | exact (hv.2.1 _ rfl).elim | exact (tyOK_flt_cplxRe hv.2 (by assumption)).elim | simp_all
  | convEnumFlt _ hen => rw [hk₂] at hen; simp [C.enumFltConvTys] at hen
  | castAgg _ h₂ => rw [hk₂] at h₂; cases h₂

/-- **Between floating formats**: the lowered `fconv`'s result is one
C's `Conv.fltToFlt` permits. -/
theorem step_fconv {cf fe : Bool} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {f f' : C.FFmt}
    {x : Expr (.flt f)} {n₁ : Nat} 
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (.conv ck e cf fe) ty)
    (hs : styOf? L.target ty.ty true = some (.flt f'))
    (hk : CU L a G ρ k m (some ⟨.flt f, x⟩)) (hr : ReadsBelow n₁ x)
    (h : InstrStep G ρ (.fconv (⟨n₁⟩ : Temp (.flt f')) x) m ρ' m') :
    CUm L a G ρ' (.op (.conv ck e cf fe) ty [k]) m m' (some ⟨.flt f', .temp ⟨n₁⟩⟩) := by
  obtain ⟨fk, hfk, hff⟩ := styOf_flt_inv hs
  cases h with
  | @fconv _ _ _ _ _ xv r hx hfc =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.flt f', ⟨n₁⟩⟩ r) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun v fp hv => ?_
    have h₁ := hv.1
    rw [← eval_agree hag _ hr, hx] at h₁; cases h₁
    by_cases hc : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.conv ck e cf fe) ty [.val xv fp]) m r' m''
    · obtain ⟨r', m'', hred⟩ := hc
      cases hred with
      | conv hc =>
        cases hc with
        | fltToFlt hk' hsrc hf₁ hdst hf₂ hfc' =>
          cases fmt_eq hv.2 (fltConv_src hfc')
          rw [hfk] at hdst; cases hdst; rw [hff] at hf₂; cases hf₂
          exact CUm.red (.conv (.fltToFlt hk' hsrc hf₁ hfk hff hfc)) (valR_set (tyOK_fltConv hfc))
        | _ => first | exact (hv.2.2.1 _ rfl).elim | exact (hv.2.1 _ rfl).elim | exact (tyOK_flt_cplxRe hv.2 (by assumption)).elim | simp_all
      | convEnumFlt _ hen hc =>
        rw [hfk] at hen; simp only [C.enumFltConvTys] at hen
        split at hen
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hen
          obtain ⟨_, -, rfl, rfl⟩ := hen
          cases hc <;> first | exact (hv.2.2.1 _ rfl).elim | simp_all
        all_goals first | simp_all | simp at hen
      | castAgg _ h₂ => rw [hfk] at h₂; cases h₂
    · exact CUm.wrong (inSlice1 rfl hn) hc

/-- **Between floating formats with no lowered step**: the operand is no
value of its format, and C's conversion has no rule either. -/
theorem step_fconv_stuck {cf fe : Bool} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {f f' : C.FFmt}
    {x : Expr (.flt f)} {n₁ : Nat} 
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (.conv ck e cf fe) ty)
    (hs : styOf? L.target ty.ty true = some (.flt f'))
    (hk : CU L a G ρ k m (some ⟨.flt f, x⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.fconv (⟨n₁⟩ : Temp (.flt f')) x) m ρ' m') :
    Wrongs L a (.op (.conv ck e cf fe) ty [k]) m := by
  obtain ⟨fk, hfk, hff⟩ := styOf_flt_inv hs
  refine Wrongs.op1 hk fun v fp hv => Wrongs.of_nored (inSlice1 rfl hn) ?_
  rintro ⟨r', m'', hred⟩
  cases hred with
  | conv hc =>
    cases hc with
    | fltToFlt hk' hsrc hf₁ hdst hf₂ hfc' =>
      cases fmt_eq hv.2 (fltConv_src hfc')
      rw [hfk] at hdst; cases hdst; rw [hff] at hf₂; cases hf₂
      exact h ⟨_, _, .fconv hv.1 hfc'⟩
    | _ => first | exact (hv.2.2.1 _ rfl).elim | exact (hv.2.1 _ rfl).elim | exact (tyOK_flt_cplxRe hv.2 (by assumption)).elim | simp_all
  | convEnumFlt _ hen hc =>
    rw [hfk] at hen; simp only [C.enumFltConvTys] at hen
    split at hen
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hen
      obtain ⟨_, -, rfl, rfl⟩ := hen
      cases hc <;> first | exact hv.2.2.1 _ rfl | simp_all
    all_goals first | simp_all | simp at hen
  | castAgg _ h₂ => rw [hfk] at h₂; cases h₂

/-! ### The operand types of the floating conversions -/

/-- The operand of a typed conversion at the flag is of an integer slice
type or of a floating type. -/
theorem conv_src_ty {Y : Typed.Ctx} {ck e cf fe ty c l}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : SrcTAt Y true (.mk (.conv ck e cf fe) ty c l)) :
    (∃ ik, Slice.QualType.slice? e.ty = some (.int ik)) ∨ ∃ fk, Slice.QualType.flt? e.ty = some fk := by
  cases hfl : Slice.QualType.flt? e.ty with
  | some fk => exact .inr ⟨fk, rfl⟩
  | none =>
    left
    have key : (∀ τ, Slice.QualType.slice? e.ty = some τ → ∀ ik, τ ≠ .int ik) → False := by
      intro hn
      have hi : Typed.isIntTy e = false := by
        simp only [Typed.isIntTy, Typed.qIsIntTy]
        split
        · rename_i ik h'; exact absurd rfl (hn _ h' ik)
        · rfl
      have hc : Slice.fltConvOk ck e.ty ty = false := by
        simp only [Slice.fltConvOk, hfl, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.and_eq_false_iff]
        left; left
        split
        · rename_i ik h'; exact absurd rfl (hn _ h' ik)
        · rfl
      rcases h with h | h | h <;> rcases hck with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (simp [Typed.lvalue] at h; done)
        | (simp [Typed.callee] at h; done)
        | (simp only [Typed.expr, Typed.fltNode] at h
           cases hx : (Typed.isFlt e || (Slice.QualType.flt? ty).isSome) <;> simp_all [Typed.nodeF, Typed.node'])
    exact Classical.byContradiction fun hne => key fun τ hτ ik he => hne ⟨ik, he ▸ hτ⟩

/-- **The operand of `itof`**: an integer type of at most 64 bits, of
the lowered operand's signedness. -/
theorem itof_src {Y : Typed.Ctx} {ck e cf fe ty c l w s} {x : Expr (.int w s)}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (h : SrcTAt Y true (.mk (.conv ck e cf fe) ty c l))
    (hv : ValOk e.ty (some ⟨.int w s, x⟩) ∧ FltOk e.ty (some ⟨.int w s, x⟩)) :
    ∃ k₁, e.ty.ty = .int k₁ ∧ s = Target.x86_64_linux.isSigned k₁ ∧ Target.x86_64_linux.intWidth k₁ ≤ 64 := by
  rcases conv_src_ty hck h with ⟨ik, hik⟩ | ⟨fk, hfk⟩
  · obtain ⟨_, ⟨⟩, hst⟩ := hv.1 _ hik
    have hs := styOf?_slice hik
    obtain ⟨t, qs, w', he, -, ht⟩ := slice_ty hik
    rcases ctype_slice ht with ⟨k, -, rfl, hτ⟩ | ⟨q', τ', -, hτ⟩
    · cases hτ
      rw [he] at hs ⊢
      simp only [sty] at hst hs
      cases hst
      obtain ⟨-, hw, -⟩ := styOf_int_size hs
      refine ⟨ik, rfl, rfl, ?_⟩
      have h64 := bits_n_le (kbits ik)
      by_cases hb : ik = .bool
      · subst hb; decide
      · rw [intWidth_of_ne hb (styOf_notBits hs)]; omega
    · cases hτ
  · obtain ⟨_, ⟨⟩, hst⟩ := hv.2 _ hfk
    rw [flt?_ty hfk] at hst
    simp [styOf?] at hst

/-! ### The floating heads -/

section
variable (hA : AtomR X G L a)
include hA

theorem head_fneg {ak e ty k n f x n₁} (hg : GR L a (.op (.unary .neg ak e) ty [k]))
    (ht : TRAt Y true (.op (.unary .neg ak e) ty [k])) (h : MRAt X G ρ m true k n [] (some ⟨.flt f, x⟩) n₁)
    (hk : C.arithFltOf X.T ak = some f) :
    HeadOKAt L a X G ρ m true (.op (.unary .neg ak e) ty [k]) n
      (.instr (.set (⟨n₁⟩ : Temp (.flt f)) (.fneg x))) [] (some ⟨.flt f, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hka : C.arithFltOf L.target ak = some f := by rw [hA.LT, ← hA.T]; exact hk
  exact HeadOKAt.instr rfl (fun ρ' m' hi => step_fneg hka hcu (hb.2.2 _ rfl) hi) (rb_temp (by omega)) (by omega)
    (step_fneg_stuck hn hka hcu)

theorem head_farith {fe : Bool} {op ak x y ty ka kb n f ea n₁ eb n₂ o}
    (hg : GR L a (.op (.arith op ak x y fe) ty [ka, kb])) (ht : TRAt Y true (.op (.arith op ak x y fe) ty [ka, kb]))
    (ha : MRAt X G ρ m true ka n [] (some ⟨.flt f, ea⟩) n₁) (hb : MRAt X G ρ m true kb n₁ [] (some ⟨.flt f, eb⟩) n₂)
    (hk : C.arithFltOf X.T ak = some f) (ho : fbinOf op = some o) :
    HeadOKAt L a X G ρ m true (.op (.arith op ak x y fe) ty [ka, kb]) n (.instr (.farith ⟨n₂⟩ o ea eb)) []
      (some ⟨.flt f, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hka : C.arithFltOf L.target ak = some f := by rw [hA.LT, ← hA.T]; exact hk
  exact HeadOKAt.instr rfl
    (fun ρ' m' hi => step_farith hn hka ho hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_farith_stuck hn hka ho hca hcb)

theorem head_fcmp {fe : Bool} {op ck x y ty ka kb n f ea n₁ eb n₂}
    (hg : GR L a (.op (.cmp op ck x y fe) ty [ka, kb])) (ht : TRAt Y true (.op (.cmp op ck x y fe) ty [ka, kb]))
    (ha : MRAt X G ρ m true ka n [] (some ⟨.flt f, ea⟩) n₁) (hb : MRAt X G ρ m true kb n₁ [] (some ⟨.flt f, eb⟩) n₂)
    (hk : C.cmpFltOf X.T ck = some f) :
    HeadOKAt L a X G ρ m true (.op (.cmp op ck x y fe) ty [ka, kb]) n
      (.instr (.set (⟨n₂⟩ : Temp .cint) (.fcmp (cmpOf op) ea eb))) [] (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MRAt.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MRAt.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MRAt.bounds ha; have bb := MRAt.bounds hb
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hck : C.cmpFltOf L.target ck = some f := by rw [hA.LT, ← hA.T]; exact hk
  exact HeadOKAt.instr rfl
    (fun ρ' m' hi => step_fcmp hn hck hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_fcmp_stuck hn hck hca hcb)

theorem head_fltConv {cf fe : Bool} {ck e ty k n v n₁ t st}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hg : GR L a (.op (.conv ck e cf fe) ty [k])) (ht : TRAt Y true (.op (.conv ck e cf fe) ty [k]))
    (h : MRAt X G ρ m true k n [] (some v) n₁) (hs : styOf? X.T ty.ty true = some t) (hnb : ty.ty ≠ .int .bool)
    (hst : FltConvR v t n₁ st) (hv : ValOk e.ty (some v) ∧ FltOk e.ty (some v)) :
    HeadOKAt L a X G ρ m true (.op (.conv ck e cf fe) ty [k]) n st [] (some ⟨t, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MRAt.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MRAt.bounds h
  have hn := nis_of_gr hg (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hs' : styOf? L.target ty.ty true = some t := by rw [hA.LT, ← hA.T]; exact hs
  cases hst with
  | itof =>
    obtain ⟨⟨c, l, hsrc⟩, -⟩ := tr_op ht
    obtain ⟨k₁, he, hsg, h64⟩ := itof_src hck hsrc hv
    rw [← hA.LT] at hsg h64
    exact HeadOKAt.instr rfl (fun ρ' m' hi => step_itof hck hn hs' he hsg h64 hcu (hb.2.2 _ rfl) hi)
      (rb_temp (by omega)) (by omega) (step_itof_stuck hck hn hs' he hcu)
  | ftoi =>
    exact HeadOKAt.instr rfl (fun ρ' m' hi => step_ftoi hck hn hs' hnb hcu (hb.2.2 _ rfl) hi)
      (rb_temp (by omega)) (by omega) (step_ftoi_stuck hck hn hs' hnb hcu)
  | fconv =>
    exact HeadOKAt.instr rfl (fun ρ' m' hi => step_fconv hck hn hs' hcu (hb.2.2 _ rfl) hi)
      (rb_temp (by omega)) (by omega) (step_fconv_stuck hck hn hs' hcu)

end

end

end VerifiedCC.Proof.Lower
