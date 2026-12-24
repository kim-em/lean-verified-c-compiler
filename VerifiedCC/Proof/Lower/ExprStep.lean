/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.VolAccess

/-!
# Step lemmas: a node's own instruction

When the lowered code of a node's operands has run, the node's own
instruction runs, and C evaluates the node: it catches up on the
operands (`CU`), then takes the node's redex. Each lemma here takes the
operands' catch-up in the temporaries before the instruction, and gives
either the node's catch-up in the temporaries after it (`CU`: C reaches
a value of the instruction's result, the memory unchanged, or goes
wrong), or, when the instruction has no step, that C goes wrong
(`Wrongs`).

Done: integer conversions (`step_convInt`, `step_convInt_stuck`) and
integer arithmetic (`step_arith`, `step_arith_stuck`); the nodes whose
instruction may change the memory are `ExprInstr.lean`. Not yet here:
`ptrToInt` and `ptrDiff`, the stuck forms of the `ExprInstr` lemmas, and
the induction over `MR` that finds the instruction's node and rebuilds
the match around it (lifting through `IsCtx`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m : C.Mem}

/-- A catch-up is kept by temporaries that agree below what its result
reads. -/
theorem CU.agree {k : C.RExpr} {r : Option AExpr} {hi : Nat} (h : CU L a G ρ k m r) (hr : RB hi r)
    (ha : AgreeBelow hi ρ ρ') : CU L a G ρ' k m r := by
  rcases h with ⟨v, fp, hs, hv⟩ | hw
  · exact .inl ⟨v, fp, hs, hv.agree ha hr⟩
  · exact .inr hw

/-- An operand that C evaluates to a value of no step is undefined. -/
theorem Wrongs.of_nored {x : C.RExpr} (hs : C.RedInSlice L.target (L.enums a.unit) x) (hn : ¬ ∃ r' m', C.Red ⟨L, a⟩ x m r' m') :
    Wrongs L a x m := ⟨fun x => x, x, m, IsCtx.id, .refl, .inl (.inl ⟨hs, hn⟩)⟩

/-- An undefined redex goes wrong. -/
theorem Wrongs.of_ub {x : C.RExpr} (h : C.RedUB ⟨L, a⟩ x m) : Wrongs L a x m :=
  ⟨fun x => x, x, m, IsCtx.id, .refl, .inl (.inr h)⟩

/-! ### Integer conversions -/

/-- **An integer conversion**, between integer or enumerated types (their
integer kinds, `C.intKindIn`): the lowered `set` of `conv v` is C's
`Conv.int`. -/
theorem step_convIntK {es : Array EnumInfo} {cf fe : Bool} {rp} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s w' s'}
    {v : Expr (.int w s)} {n₁ : Nat} {k₂ : IntKind} {m' : C.Mem} {T : Target} (hT : L.target = T) (hck : IntConv ck)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv ck e cf fe rp) ty)
    (hei : ∃ k₁, C.intKindIn (L.enums a.unit) e.ty.ty = some k₁) (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂)
    (hs : styOf? es T (.int k₂) = some (.int w' s'))
    (hnb : k₂ ≠ .bool) (hk : CU L a G ρ k m (some ⟨.int w s, v⟩)) (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v)) m ρ' m') :
    m' = m ∧ CU L a G ρ' (.op (.conv ck e cf fe rp) ty [k]) m (some ⟨.int w' s', .temp ⟨n₁⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w' s', ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CU.node1 hn (hk.agree (.some hr) hag) fun x fp r' m'' hx hred => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr] at h₁
    simp only [Expr.eval, h₁] at he
    cases hred with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      obtain ⟨k₁, hk₁⟩ := hei
      obtain ⟨xi, rfl, rfl, rfl⟩ := conv_intKind_inv hck (by rw [prog_enums]; exact hk₁) (by rw [prog_enums]; exact hty) hc
      simp only [IR.asInt, Option.some.injEq] at he
      subst he
      refine ⟨rfl, _, _, rfl, ?_, ?_⟩
      · rw [eval_temp_set, convTo_convInt (hT ▸ hs) hnb]
      · have := intFits_convTo w' s' xi
        rw [convTo_convInt (hT ▸ hs) hnb] at this
        exact TyOK.int this
    | castAgg _ hty' => rw [hty'] at hty; simp [C.intKindIn] at hty
    | convQualImplicit hq => rcases hck with h | h | h | h | h <;> cases h

/-- An integer conversion, between integer or enumerated types, with no
lowered step: the operand is no integer, and C's conversion has no rule
either. -/
theorem step_convIntK_stuck {cf fe : Bool} {rp} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s w' s'}
    {v : Expr (.int w s)} {n₁ : Nat} {k₂ : IntKind} (hck : IntConv ck)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv ck e cf fe rp) ty)
    (hei : ∃ k₁, C.intKindIn (L.enums a.unit) e.ty.ty = some k₁) (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v)) m ρ' m') :
    Wrongs L a (.op (.conv ck e cf fe rp) ty [k]) m := by
  rcases hk with ⟨x, fp, hs, hx⟩ | hw
  · refine Wrongs.pre (hs.ctx (isCtx_one _ _)) (Wrongs.of_nored (inSlice1 rfl hn) ?_)
    rintro ⟨r', m', hred⟩
    cases hred with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      obtain ⟨k₁, hk₁⟩ := hei
      obtain ⟨xi, rfl, -, -⟩ := conv_intKind_inv hck (by rw [prog_enums]; exact hk₁) (by rw [prog_enums]; exact hty) hc
      exact h ⟨_, _, .set (v := .int (convTo w' s' xi)) (by simp [Expr.eval, hx.1, IR.asInt])⟩
    | castAgg _ hty' => rw [hty'] at hty; simp [C.intKindIn] at hty
    | convQualImplicit hq => rcases hck with h | h | h | h | h <;> cases h
  · exact hw.ctx (isCtx_one _ _)

/-- **An integer conversion**: the lowered `set` of `conv v` is C's
`Conv.int`. -/
theorem step_convInt {es : Array EnumInfo} {cf fe : Bool} {rp} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s w' s'}
    {v : Expr (.int w s)} {n₁ : Nat} {k₂ : IntKind} {m' : C.Mem} {T : Target} (hT : L.target = T) (hck : IntConv ck)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv ck e cf fe rp) ty) (hei : ∃ k₁, e.ty.ty = .int k₁) (hty : ty.ty = .int k₂) (hs : styOf? es T (.int k₂) = some (.int w' s'))
    (hnb : k₂ ≠ .bool) (hk : CU L a G ρ k m (some ⟨.int w s, v⟩)) (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v)) m ρ' m') :
    m' = m ∧ CU L a G ρ' (.op (.conv ck e cf fe rp) ty [k]) m (some ⟨.int w' s', .temp ⟨n₁⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w' s', ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CU.node1 hn (hk.agree (.some hr) hag) fun x fp r' m'' hx hred => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr] at h₁
    simp only [Expr.eval, h₁] at he
    cases hred with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      obtain ⟨k₁, hk₁⟩ := hei
      rw [hk₁, hty] at hc
      obtain ⟨xi, rfl, rfl, rfl⟩ := conv_int_inv hck hc
      simp only [IR.asInt, Option.some.injEq] at he
      subst he
      refine ⟨rfl, _, _, rfl, ?_, ?_⟩
      · rw [eval_temp_set, convTo_convInt (hT ▸ hs) hnb]
      · have := intFits_convTo w' s' xi
        rw [convTo_convInt (hT ▸ hs) hnb] at this
        exact TyOK.int this
    | castAgg _ hty' => rw [hty] at hty'; cases hty'
    | convQualImplicit hq => obtain ⟨k₁, hk₁⟩ := hei; rw [hk₁, hty] at hq; simp [C.qualsOnly] at hq

/-- An integer conversion with no lowered step: the operand is no
integer, and C's conversion has no rule either. -/
theorem step_convInt_stuck {cf fe : Bool} {rp} {ck : ConvKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s w' s'}
    {v : Expr (.int w s)} {n₁ : Nat} {k₂ : IntKind} (hck : IntConv ck)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv ck e cf fe rp) ty) (hei : ∃ k₁, e.ty.ty = .int k₁) (hty : ty.ty = .int k₂)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v)) m ρ' m') :
    Wrongs L a (.op (.conv ck e cf fe rp) ty [k]) m := by
  rcases hk with ⟨x, fp, hs, hx⟩ | hw
  · refine Wrongs.pre (hs.ctx (isCtx_one _ _)) (Wrongs.of_nored (inSlice1 rfl hn) ?_)
    rintro ⟨r', m', hred⟩
    cases hred with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      obtain ⟨k₁, hk₁⟩ := hei
      rw [hk₁, hty] at hc
      obtain ⟨xi, rfl, -, -⟩ := conv_int_inv hck hc
      exact h ⟨_, _, .set (v := .int (convTo w' s' xi)) (by simp [Expr.eval, hx.1, IR.asInt])⟩
    | castAgg _ hty' => rw [hty] at hty'; cases hty'
    | convQualImplicit hq => obtain ⟨k₁, hk₁⟩ := hei; rw [hk₁, hty] at hq; simp [C.qualsOnly] at hq
  · exact hw.ctx (isCtx_one _ _)

/-! ### Integer arithmetic -/

theorem isCtx_two_left (n : ExprNode) (ty : QualType) (y : C.RExpr) : IsCtx (fun x => C.RExpr.op n ty [x, y]) := by
  have := IsCtx.kid n ty (kids := [C.RExpr.hole [], y]) (i := 0) (by simp)
  simpa using this

theorem isCtx_two_right (n : ExprNode) (ty : QualType) (x : C.RExpr) : IsCtx (fun y => C.RExpr.op n ty [x, y]) := by
  have := IsCtx.kid n ty (kids := [x, C.RExpr.hole []]) (i := 1) (by simp)
  simpa using this

/-- Two operands, once both are values. -/
theorem CU.op2 {n ty ka kb ra rb r} (ha : CU L a G ρ ka m ra) (hb : CU L a G ρ kb m rb)
    (h : ∀ x fx y fy, ValR G ρ x ra → ValR G ρ y rb → CU L a G ρ (.op n ty [.val x fx, .val y fy]) m r) :
    CU L a G ρ (.op n ty [ka, kb]) m r := by
  rcases ha with ⟨x, fx, hsa, hx⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact CU.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h x fx y fy hx hy)
    · exact .inr (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inr (hw.ctx (isCtx_two_left n ty kb))

theorem Wrongs.op2 {n ty ka kb ra rb} (ha : CU L a G ρ ka m ra) (hb : CU L a G ρ kb m rb)
    (h : ∀ x fx y fy, ValR G ρ x ra → ValR G ρ y rb → Wrongs L a (.op n ty [.val x fx, .val y fy]) m) :
    Wrongs L a (.op n ty [ka, kb]) m := by
  rcases ha with ⟨x, fx, hsa, hx⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact Wrongs.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h x fx y fy hx hy)
    · exact Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _))
  · exact hw.ctx (isCtx_two_left n ty kb)

theorem inSlice2 {n ty} {x y : C.RExpr} (hx : x.done.isSome) (hy : y.done.isSome) (hn : C.NodeInSlice L.target (L.enums a.unit) n ty) :
    C.RedInSlice L.target (L.enums a.unit) (.op n ty [x, y]) := ⟨by simp_all, hn⟩

/-- **Integer arithmetic**: the lowered `set` of the operator is C's
`Red.arith`, unless the operands' accesses conflict (undefined). -/
theorem step_arith {fe : Bool} {op : ArithOp} {ak : ArithKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr}
    {va vb r : AExpr} {n₂ : Nat} {m' : C.Mem} (hn : C.NodeInSlice L.target (L.enums a.unit) (.arith op ak x y fe) ty)
    (hka : KindR ak va.1) (har : ArithR op va vb r)
    (ha : CU L a G ρ ka m (some va)) (hb : CU L a G ρ kb m (some vb)) (hra : ReadsBelow n₂ va.2)
    (hrb : ReadsBelow n₂ vb.2) (h : InstrStep G ρ (.set (⟨n₂⟩ : Temp r.1) r.2) m ρ' m') :
    m' = m ∧ CU L a G ρ' (.op (.arith op ak x y fe) ty [ka, kb]) m (some ⟨r.1, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨r.1, ⟨n₂⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CU.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    refine CU.of_red (inSlice2 rfl rfl hn) fun r' m'' hred => ?_
    cases hred with
    | vmStride hk => simp [C.vmStride] at hk
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | @arith _ _ _ _ _ _ xi yi _ _ _ s w z hk _ hi =>
      have hx' := hx.1; have hy' := hy.1
      rw [← eval_agree hag _ hra] at hx'
      rw [← eval_agree hag _ hrb] at hy'
      obtain ⟨w₀, s₀, h₁, h₂, h₃⟩ := arithR_eval har hx' hy'
      rw [h₁] at hka
      rw [kindR_arith hka] at hk; cases hk
      rw [h₃, hi] at he
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      refine ⟨rfl, _, _, rfl, by rw [eval_temp_set], ?_⟩
      rw [h₂]; exact TyOK.int (arithR_fits har h₁ hx.2 hy.2 hi)
    | farith hf => cases har <;> (cases hka <;> simp [C.arithFltOf] at hf)
    | carith hf => cases har <;> (cases hka <;> simp [C.cplxArithOf] at hf)

/-- Integer arithmetic with no lowered step: C's redex has none either. -/
theorem step_arith_stuck {fe : Bool} {op : ArithOp} {ak : ArithKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr}
    {va vb r : AExpr} {n₂ : Nat} (hn : C.NodeInSlice L.target (L.enums a.unit) (.arith op ak x y fe) ty)
    (hka : KindR ak va.1) (har : ArithR op va vb r)
    (ha : CU L a G ρ ka m (some va)) (hb : CU L a G ρ kb m (some vb))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₂⟩ : Temp r.1) r.2) m ρ' m') :
    Wrongs L a (.op (.arith op ak x y fe) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  rintro ⟨r', m'', hred⟩
  cases hred with
  | vmStride hk => simp [C.vmStride] at hk
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | @arith _ _ _ _ _ _ xi yi _ _ _ s w z hk _ hi =>
    obtain ⟨w₀, s₀, h₁, -, h₃⟩ := arithR_eval har hx.1 hy.1
    rw [h₁] at hka
    rw [kindR_arith hka] at hk; cases hk
    rw [hi] at h₃
    exact h ⟨_, _, .set h₃⟩
  | farith hf => cases har <;> (cases hka <;> simp [C.arithFltOf] at hf)
  | carith hf => cases har <;> (cases hka <;> simp [C.cplxArithOf] at hf)

end

end VerifiedCC.Proof.Lower
