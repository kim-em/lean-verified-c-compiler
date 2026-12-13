/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStep

/-!
# Step lemmas: a node's own instruction, continued

The nodes whose instruction may change the memory (a load commits the
read, a pointer comparison records its outcome, a conversion between
pointers and integers exposes or bumps, a store writes): C catches up on
the operands, with its memory unchanged, then takes the node's redex,
from the memory before the instruction to the one after it (`CUm`). The
lowered step supplies the facts that C's rule needs (the C rule is
constructed, not inverted, so that a nondeterministic rule, as
`Red.ptrEq`, takes the lowered outcome); a premise of the C rule the
lowered step does not give (no conflict between the operands' accesses,
no clash of a store with an unsettled write) is decided, and its failure
makes the redex undefined.

Here: loads (`step_load`), `-`/`~` (`step_unary`), integer comparisons
(`step_cmpInt`), pointer comparisons (`step_ptrEq`, `step_ptrRel`),
integer to pointer (`step_intToPtr`) and assignment (`step_assign`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}

/-- C evaluates `k` from memory `m` to a value of the lowered result `r`
in memory `m'`, or goes wrong on the way. -/
def CUm (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (k : C.RExpr) (m m' : C.Mem) (r : Option AExpr) :
    Prop :=
  (∃ v fp, RStar L a k m (.val v fp) m' ∧ ValR G ρ v r) ∨ Wrongs L a k m

theorem CUm.of_cu {k : C.RExpr} {r : Option AExpr} (h : CU L a G ρ k m r) : CUm L a G ρ k m m r := h

/-- A redex step to a value of the result. -/
theorem CUm.red {x : C.RExpr} {v : C.Val} {fp : C.Footprint} {r : Option AExpr}
    (hs : C.Red ⟨L, a⟩ x m (.val v fp) m') (hv : ValR G ρ v r) : CUm L a G ρ x m m' r :=
  .inl ⟨v, fp, .single (RStep.red hs), hv⟩

theorem CUm.wrong {x : C.RExpr} {r : Option AExpr} (hs : C.RedInSlice L.target x)
    (hn : ¬ ∃ r' m'', C.Red ⟨L, a⟩ x m r' m'') : CUm L a G ρ x m m' r :=
  .inr (Wrongs.of_nored hs hn)

theorem CUm.pre {k k₁ : C.RExpr} {r : Option AExpr} (h : RStar L a k m k₁ m) :
    CUm L a G ρ k₁ m m' r → CUm L a G ρ k m m' r
  | .inl ⟨v, fp, hs, hv⟩ => .inl ⟨v, fp, h.trans hs, hv⟩
  | .inr hw => .inr (hw.pre h)

/-- A node with one operand, once the operand is a value. -/
theorem CUm.op1 {n ty k r₁ r} (hk : CU L a G ρ k m r₁)
    (h : ∀ v fp, ValR G ρ v r₁ → CUm L a G ρ (.op n ty [.val v fp]) m m' r) : CUm L a G ρ (.op n ty [k]) m m' r := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact CUm.pre (hs.ctx (isCtx_one n ty)) (h v fp hv)
  · exact .inr (hw.ctx (isCtx_one n ty))

/-- A node with one designator operand, once it is a location. -/
theorem CUm.op1L {n ty k p r} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → CUm L a G ρ (.op n ty [.loc q fp]) m m' r) :
    CUm L a G ρ (.op n ty [k]) m m' r := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact CUm.pre (hs.ctx (isCtx_one n ty)) (h q fp hq)
  · exact .inr (hw.ctx (isCtx_one n ty))

/-- Two operands, once both are values. -/
theorem CUm.op2 {n ty ka kb ra rb r} (ha : CU L a G ρ ka m ra) (hb : CU L a G ρ kb m rb)
    (h : ∀ x fx y fy, ValR G ρ x ra → ValR G ρ y rb → CUm L a G ρ (.op n ty [.val x fx, .val y fy]) m m' r) :
    CUm L a G ρ (.op n ty [ka, kb]) m m' r := by
  rcases ha with ⟨x, fx, hsa, hx⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact CUm.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h x fx y fy hx hy)
    · exact .inr (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inr (hw.ctx (isCtx_two_left n ty kb))

/-- A designator and a value. -/
theorem CUm.op2L {n ty ka kb pa rb r} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, pa.eval G ρ = some (.ptr q) → ValR G ρ y rb →
      CUm L a G ρ (.op n ty [.loc q fx, .val y fy]) m m' r) :
    CUm L a G ρ (.op n ty [ka, kb]) m m' r := by
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact CUm.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h q fx y fy hq hy)
    · exact .inr (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inr (hw.ctx (isCtx_two_left n ty kb))

theorem CUL.agree {k : C.RExpr} {p : Expr .ptr} {hi : Nat} (h : CUL L a G ρ k m p) (hr : ReadsBelow hi p)
    (ha : AgreeBelow hi ρ ρ') : CUL L a G ρ' k m p := by
  rcases h with ⟨q, fp, hs, hq⟩ | hw
  · exact .inl ⟨q, fp, hs, by rw [← eval_agree ha _ hr]; exact hq⟩
  · exact .inr hw

/-- A value loaded at a lowered type has the shape of the type. -/
theorem load_tyOK {t : Sty} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (h : m.Load (Cfg.chunkOf t) al q b off m' v) : TyOK t v := by
  cases h with
  | mk _ _ hd =>
    cases t with
    | int w s =>
      intro p hp
      simp only [Cfg.chunkOf] at hd
      cases hd with
      | int => cases hp
      | indet => split at hp <;> cases hp
    | ptr =>
      intro z hz
      simp only [Cfg.chunkOf] at hd
      cases hd with
      | ptrWhole => cases hz
      | ptrInts => cases hz
      | ptrIndet => cases hz
      | indet h₁ => exact absurd rfl h₁

theorem valR_set {t : Sty} {x : Nat} {v : C.Val} (ht : TyOK t v) :
    ValR G (ρ.set ⟨t, ⟨x⟩⟩ v) v (some ⟨t, .temp ⟨x⟩⟩) := ⟨eval_temp_set, ht⟩

/-! ### Loads -/

/-- **A load**: the lowered `load` of the address is C's lvalue
conversion. -/
theorem step_load {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {t : Sty} {n₁ al : Nat} {pa : Expr .ptr}
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target e.ty = some (Cfg.chunkOf t, al))
    (hk : CUL L a G ρ k m pa) (hr : ReadsBelow n₁ pa)
    (h : InstrStep G ρ (.load (⟨n₁⟩ : Temp t) pa al) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue e) ty [k]) m m' (some ⟨t, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @load _ _ _ _ _ q b off _ v hp hl =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    refine CUm.op1L (CUL.agree hk hr hag) fun q' fp hq => ?_
    rw [← eval_agree hag _ hr, hp] at hq; cases hq
    exact CUm.red (.load hv hacc hl) (valR_set (load_tyOK hl))

/-! ### `-` and `~` -/

/-- **`-e`, `~e`**: the lowered `set` is C's `Red.unary`. -/
theorem step_unary {op : UnaryArith} {ak : ArithKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {v : Expr (.int w s)} {n₁ : Nat} (hka : KindR ak (.int w s)) (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v)) m ρ' m') :
    m' = m ∧ CUm L a G ρ' (.op (.unary op ak e) ty [k]) m m (some ⟨.int w s, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w s, ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun x fp hx => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr] at h₁
    simp only [Expr.eval, h₁] at he
    cases x with
    | int xi =>
      simp only [IR.asInt, Option.map_eq_some_iff] at he
      obtain ⟨z, hz, rfl⟩ := he
      have hop : (match op with | .neg => IntUn.neg | .bitNot => .not).op = op := by cases op <;> rfl
      rw [hop] at hz
      exact CUm.red (.unary (kindR_arith hka) hz) (valR_set fun _ h => by cases h)
    | _ => simp [IR.asInt] at he

/-! ### Comparisons -/

/-- **An integer comparison**: the lowered `set` is C's `Red.cmpInt`,
unless the operands' accesses conflict (undefined). -/
theorem step_cmpInt {op : CmpOp} {ck : CmpKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {w s}
    {ea eb : Expr (.int w s)} {n₂ : Nat} (hck : C.cmpIsInt ck = true) (hn : C.NodeInSlice L.target (.cmp op ck x y) ty)
    (ha : CU L a G ρ ka m (some ⟨.int w s, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.int w s, eb⟩))
    (hra : ReadsBelow n₂ ea) (hrb : ReadsBelow n₂ eb)
    (h : InstrStep G ρ (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb)) m ρ' m') :
    m' = m ∧ CUm L a G ρ' (.op (.cmp op ck x y) ty [ka, kb]) m m (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra] at hx'
    rw [← eval_agree hag _ hrb] at hy'
    simp only [Expr.eval, hx', hy'] at he
    cases xv with
    | int xi =>
      cases yv with
      | int yi =>
        simp only [IR.asInt, Option.some.injEq] at he
        subst he
        by_cases hnc : C.NoConflict [fx, fy]
        · have hop : (cmpOf op).op = op := by cases op <;> rfl
          rw [hop]
          exact CUm.red (.cmpInt hck hnc) (valR_set fun _ h => by cases h)
        · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
          rintro ⟨r', m'', hr⟩
          cases hr with
          | cmpInt _ hnc' => exact hnc hnc'
      | _ => simp [IR.asInt] at he
    | _ => simp [IR.asInt] at he

theorem cmpOf_op (op : CmpOp) : (cmpOf op).op = op := by cases op <;> rfl

/-- **Pointer equality**: the lowered `ptrCmp` is C's `Red.ptrEq` with
the lowered outcome, unless the operands' accesses conflict. -/
theorem step_ptrEq {op : CmpOp} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr} {n₂ : Nat}
    (hop : op = .eq ∨ op = .ne) (hn : C.NodeInSlice L.target (.cmp op .pointer x y) ty)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (hra : ReadsBelow n₂ pa) (hrb : ReadsBelow n₂ pb)
    (h : InstrStep G ρ (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb) m ρ' m') :
    CUm L a G ρ' (.op (.cmp op .pointer x y) ty [ka, kb]) m m' (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @ptrEq _ _ _ _ _ pv qv r _ hp hq he =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩ (.int (if r = (cmpOf op == .eq) then 1 else 0))) :=
      agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra, hp] at hx'; cases hx'
    rw [← eval_agree hag _ hrb, hq] at hy'; cases hy'
    have hb' : (cmpOf op == .eq) = (op == .eq) := by cases op <;> rfl
    rw [hb']
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.ptrEq hop hnc he) (valR_set fun _ h => by cases h)
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | ptrEq _ hnc' => exact hnc hnc'
      | ptrRel _ hnc' => exact hnc hnc'
  | ptrRel hop' =>
    exfalso
    rcases hop with rfl | rfl <;> simp [cmpOf] at hop'

/-- **A relational pointer comparison**: the lowered `ptrCmp` is C's
`Red.ptrRel`, unless the operands' accesses conflict. -/
theorem step_ptrRel {op : CmpOp} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr} {n₂ : Nat}
    (hop : op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge) (hn : C.NodeInSlice L.target (.cmp op .pointer x y) ty)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (hra : ReadsBelow n₂ pa) (hrb : ReadsBelow n₂ pb)
    (h : InstrStep G ρ (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb) m ρ' m') :
    CUm L a G ρ' (.op (.cmp op .pointer x y) ty [ka, kb]) m m' (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | ptrEq hop' =>
    exfalso
    rcases hop with rfl | rfl | rfl | rfl <;> simp [cmpOf] at hop'
  | @ptrRel _ _ _ _ _ pv qv _ _ o₁ o₂ _ hp hq he =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩
        (.int (if C.cmpNum (cmpOf op).op (o₁ : Int) (o₂ : Int) then 1 else 0))) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra, hp] at hx'; cases hx'
    rw [← eval_agree hag _ hrb, hq] at hy'; cases hy'
    rw [cmpOf_op]
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.ptrRel hop hnc he) (valR_set fun _ h => by cases h)
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | ptrEq _ hnc' => exact hnc hnc'
      | ptrRel _ hnc' => exact hnc hnc'

/-! ### Integer to pointer -/

/-- **An integer to pointer conversion** to a pointer to an object type:
the lowered `intToPtr` is C's `Conv.intToPtr`. -/
theorem step_intToPtr {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s} {v : Expr (.int w s)} {n₁ : Nat}
    {q : QualType} (hty : ty.ty = .pointer q) (hq : ∀ f, q.ty ≠ .function f)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩)) (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.intToPtr ⟨n₁⟩ v) m ρ' m') :
    CUm L a G ρ' (.op (.conv .intToPointer e) ty [k]) m m' (some ⟨.ptr, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @intToPtr _ _ _ _ _ z p he hp =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.ptr, ⟨n₁⟩⟩ (.ptr p)) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun x fp hx => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr, he] at h₁; cases h₁
    exact CUm.red (.conv (.intToPtr hty hq hp)) (valR_set fun _ h => by cases h)

/-! ### Assignment -/

/-- **An assignment**: the lowered `store` is C's `Red.assign`, unless
the operands' accesses conflict or the store clashes with an unsettled
write (undefined). The value is the stored one. -/
theorem step_assign {lv rv : Ast.Expr} {ty : QualType} {kl kr : C.RExpr} {t : Sty} {pa : Expr .ptr} {v : Expr t}
    {al : Nat} (hv : lv.ty.quals.volatile = false) (hacc : C.accessOf L.target lv.ty = some (Cfg.chunkOf t, al))
    (hkl : CUL L a G ρ kl m pa) (hkr : CU L a G ρ kr m (some ⟨t, v⟩))
    (h : InstrStep G ρ (.store pa v al) m ρ' m') :
    ρ' = ρ ∧ CUm L a G ρ (.op (.assign lv rv) ty [kl, kr]) m m' (some ⟨t, v⟩) := by
  cases h with
  | @store _ _ _ _ _ q x b off _ hp he hst =>
    refine ⟨rfl, CUm.op2L hkl hkr fun q' fx y fy hq hy => ?_⟩
    rw [hp] at hq; cases hq
    have hy' := hy.1
    rw [he] at hy'; cases hy'
    have hn : C.NodeInSlice L.target (.assign lv rv) ty := ⟨hv, by rw [hacc]; rfl⟩
    by_cases hc : C.NoConflict [fx, fy] ∧ ¬ C.WriteClash (fx ++ fy) ⟨true, b, off, (Cfg.chunkOf t).size, false⟩
    · exact CUm.red (.assign hv hacc hc.1 hst hc.2) ⟨he, hy.2⟩
    · refine CUm.wrong ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl, hn⟩ ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | assign _ hacc' hnc' hst' hwc' =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl⟩ := store_resolve hst hst'
        exact hc ⟨hnc', hwc'⟩

end

end VerifiedCC.Proof.Lower
