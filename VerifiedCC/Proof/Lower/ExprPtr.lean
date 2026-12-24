/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprInstr

/-!
# Step lemmas: pointer to integer, pointer difference

The lowered `ptrToInt` and `ptrDiff` against C's `Conv.ptrToInt` and
`Red.ptrDiff`. The C semantics checks the result's range at the C type
(`C.InRange`), the lowered code at the lowered type (`Sty.IntFits`,
`FitsSigned 64` for `ptrdiff_t`): they agree (`inRange_iff_intFits`,
`inRange_offset`).

* `step_ptrToInt`, `step_ptrDiff`: the lowered instruction is C's redex.
* `step_ptrToInt_stuck`, `step_ptrDiff_stuck`: when the lowered
  instruction has no step, C goes wrong (for `ptrToInt` either it has no
  rule, or some placement puts the address out of range,
  `RedUB.ptrToIntRange`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}

/-- **Pointer to integer**: the lowered `ptrToInt` is C's
`Conv.ptrToInt`, the result in range of the C type as of the lowered
one. -/
theorem step_ptrToInt {es : Array EnumInfo} {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {p : Expr .ptr} {n₁ : Nat} {w s} {k₂ : IntKind}
    (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂) (hs : styOf? es L.target (.int k₂) = some (.int w s)) (hnb : k₂ ≠ .bool)
    (hk : CU L a G ρ k m (some ⟨.ptr, p⟩)) (hr : ReadsBelow n₁ p)
    (h : InstrStep G ρ (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p) m ρ' m') :
    CUm L a G ρ' (.op (.conv .pointerToInt e cf fe rp) ty [k]) m m' (some ⟨.int w s, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @ptrToInt _ _ _ _ _ pv _ ad hp hl hpi hall =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w s, ⟨n₁⟩⟩ (.int ad.toNat)) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun x fp hx => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr, hp] at h₁; cases h₁
    have hf := hall _ _ hpi
    exact CUm.red (.conv (.ptrToInt (by rw [prog_enums]; exact hty) hnb hl hpi ((inRange_iff_intFits hs hnb _).2 hf))) (valR_set (TyOK.int hf))

/-- Pointer to integer with no lowered step: C has no rule, or some
placement puts the address out of range of the type (undefined). -/
theorem step_ptrToInt_stuck {es : Array EnumInfo} {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {p : Expr .ptr} {n₁ : Nat} {w s}
    {k₂ : IntKind} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .pointerToInt e cf fe rp) ty) (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂)
    (hs : styOf? es L.target (.int k₂) = some (.int w s)) (hnb : k₂ ≠ .bool) (hk : CU L a G ρ k m (some ⟨.ptr, p⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p) m ρ' m') :
    Wrongs L a (.op (.conv .pointerToInt e cf fe rp) ty [k]) m := by
  rcases hk with ⟨x, fp, hsx, hx⟩ | hw
  · refine Wrongs.pre (hsx.ctx (isCtx_one _ _)) ⟨fun x => x, _, m, IsCtx.id, .refl, ?_⟩
    by_cases hr : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.conv .pointerToInt e cf fe rp) ty [.val x fp]) m r' m''
    · obtain ⟨r', m'', hr⟩ := hr
      cases hr with
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | conv hc =>
        cases hc with
        | @ptrToInt _ _ k₃ pv m₃ ad hd _ hl hpi _ =>
          rw [prog_enums, hty] at hd; cases hd
          by_cases hall : ∀ m₄ a₄, m.PtrToInt (m.norm pv) m₄ a₄ → Sty.IntFits w s a₄.toNat
          · exact absurd ⟨_, _, .ptrToInt hx.1 hl hpi hall⟩ h
          · obtain ⟨m₄, a₄, h₄, hnf⟩ : ∃ m₄ a₄, m.PtrToInt (m.norm pv) m₄ a₄ ∧ ¬ Sty.IntFits w s a₄.toNat := by
              apply Classical.byContradiction; intro hc; apply hall; intro m₄ a₄ h₄
              exact Classical.byContradiction fun hn => hc ⟨m₄, a₄, h₄, hn⟩
            exact .inl (.inr (.ptrToIntRange hty hnb hl h₄ fun hin => hnf ((inRange_iff_intFits hs hnb _).1 hin)))
        | _ => simp_all [C.intKindIn, prog_enums]
    · exact .inl (.inl ⟨inSlice1 rfl hn, hr⟩)
  · exact hw.ctx (isCtx_one _ _)

/-- **Pointer difference**: the lowered `ptrDiff` is C's `Red.ptrDiff`,
the result in range of `ptrdiff_t`, unless the operands' accesses
conflict. -/
theorem step_ptrDiff {es : Array EnumInfo} {x y : Ast.Expr} {sz : Nat} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr} {n₂ : Nat}
    {k₂ : IntKind} (hn : C.NodeInSlice L.target (L.enums a.unit) (.ptrDiff x y sz) ty) (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂)
    (hs : styOf? es L.target (.int k₂) = some .offset)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (hra : ReadsBelow n₂ pa) (hrb : ReadsBelow n₂ pb)
    (h : InstrStep G ρ (.ptrDiff ⟨n₂⟩ pa pb sz) m ρ' m') :
    CUm L a G ρ' (.op (.ptrDiff x y sz) ty [ka, kb]) m m' (some ⟨.offset, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @ptrDiff _ _ _ _ pv qv _ _ _ o₁ o₂ hp hq he hsz hmod hfit =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.offset, ⟨n₂⟩⟩ (.int (((o₁ : Int) - o₂) / sz))) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra, hp] at hx'; cases hx'
    rw [← eval_agree hag _ hrb, hq] at hy'; cases hy'
    by_cases hti : ty.ty = .int k₂
    rotate_left
    · -- An enumerated result type: C's `ptrDiff` has none.
      refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | vmStride hk => simp [C.vmStride] at hk
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | ptrDiff _ _ _ _ hty' _ => rw [hty'] at hty; simp [C.intKindIn] at hty; exact hti (by rw [hty', hty])
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.ptrDiff hnc he hsz hmod hti ((inRange_offset hs _).2 hfit))
        (valR_set (TyOK.int (by simpa [Sty.IntFits, Bits.n] using hfit)))
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | vmStride hk => simp [C.vmStride] at hk
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | ptrDiff hnc' => exact hnc hnc'

/-- Pointer difference with no lowered step: C's redex has none either. -/
theorem step_ptrDiff_stuck {es : Array EnumInfo} {x y : Ast.Expr} {sz : Nat} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr}
    {n₂ : Nat} {k₂ : IntKind} (hn : C.NodeInSlice L.target (L.enums a.unit) (.ptrDiff x y sz) ty) (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂)
    (hs : styOf? es L.target (.int k₂) = some .offset)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.ptrDiff ⟨n₂⟩ pa pb sz) m ρ' m') :
    Wrongs L a (.op (.ptrDiff x y sz) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | vmStride hk => simp [C.vmStride] at hk
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrDiff _ he hsz hmod hty' hin =>
    rw [hty'] at hty; simp [C.intKindIn] at hty; subst hty
    exact h ⟨_, _, .ptrDiff hx.1 hy.1 he hsz hmod ((inRange_offset hs _).1 hin)⟩

end

end VerifiedCC.Proof.Lower
