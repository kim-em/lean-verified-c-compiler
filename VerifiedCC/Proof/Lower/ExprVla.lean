/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprPtr

/-!
# Step lemmas: the variably modified nodes

Milestone 9, PR 2c-i (docs/design/VLA.md, section 10): the lowered code
of `sizeof` of a variable length array type and of pointer arithmetic on
a pointer to one, against C's rules at `vla := true`.

* `MRAt.vmPtrAdd_stride`, `MRAt.vmPtrDiff_stride` (a `Red` step and the
  new `MRAt`): once both operands are values, C starts the element size
  (`Red.vmStride`, the third operand still `.src sz`) and the match
  moves to the stage with three operands, with the same lowered code.
* `step_vmPtrAdd`, `step_vmPtrDiff` (`CUm`): once the third operand has
  caught up to the element size's value, the lowered `ptrAddDyn` is C's
  `Red.vmPtrAdd` on the completed redex, and `ptrDiffDyn` is
  `Red.vmPtrDiff` where C has a step. C goes wrong where the operands'
  accesses conflict (C17 6.5p2), and, for the difference, where
  corresponding bounds known to the model differ (`SameVmSize`: the
  pointee types are not compatible, C17 6.5.6p3 with 6.7.6.2p6; the
  difference itself is 6.5.6p9), which `ptrDiffDyn` does not check.
  Catch-up on the third operand may itself go wrong (`Wrongs`).
* `step_vmPtrAdd_stuck`, `step_vmPtrDiff_stuck` (no step): when the
  lowered instruction has no step at the completed redex, C's redex has
  none either.

The decomposition at `vla := true`, which will use them, is VLA PR
2c-iv; `MRAt.decomp` still dismisses these constructors at
`va = false`.

Owner: the VLA lane (2c-i).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}

/-- The third operand's position is an evaluation context. -/
theorem isCtx_three_right (n : ExprNode) (ty : QualType) (x y : C.RExpr) :
    IsCtx (fun z => C.RExpr.op n ty [x, y, z]) := by
  have := IsCtx.kid n ty (kids := [x, y, C.RExpr.hole []]) (i := 2) (by simp)
  simpa using this

theorem inSlice3 {n ty} {x y z : C.RExpr} (hx : x.done.isSome) (hy : y.done.isSome) (hz : z.done.isSome)
    (hn : C.NodeInSlice L.target (L.enums a.unit) n ty) :
    C.RedInSlice L.target (L.enums a.unit) (.op n ty [x, y, z]) := ⟨by simp_all, hn⟩

/-- A node whose two first operands are values and whose third C
evaluates: the node once the third is a value too. -/
theorem CUm.op3 {n ty v₁ f₁ v₂ f₂ k r₃ r} (hk : CU L a G ρ k m r₃)
    (h : ∀ v fp, ValR G ρ v r₃ → CUm L a G ρ (.op n ty [.val v₁ f₁, .val v₂ f₂, .val v fp]) m m' r) :
    CUm L a G ρ (.op n ty [.val v₁ f₁, .val v₂ f₂, k]) m m' r := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact CUm.pre (hs.ctx (isCtx_three_right n ty _ _)) (h v fp hv)
  · exact .inr (hw.ctx (isCtx_three_right n ty _ _))

theorem Wrongs.op3 {n ty v₁ f₁ v₂ f₂ k r₃} (hk : CU L a G ρ k m r₃)
    (h : ∀ v fp, ValR G ρ v r₃ → Wrongs L a (.op n ty [.val v₁ f₁, .val v₂ f₂, .val v fp]) m) :
    Wrongs L a (.op n ty [.val v₁ f₁, .val v₂ f₂, k]) m := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact Wrongs.pre (hs.ctx (isCtx_three_right n ty _ _)) (h v fp hv)
  · exact hw.ctx (isCtx_three_right n ty _ _)

/-- **The element size of pointer arithmetic is started** once both
operands of `vmPtrAdd` are values and their code has run: C's
`Red.vmStride` appends the size, unevaluated, as the third operand, and
the match is `MRAt.vmPtrAddSz`, with the same code. -/
theorem MRAt.vmPtrAdd_stride {X : ECtx} {fl : Bool} {p i sz : Ast.Expr} {sub : Bool} {ty : QualType}
    {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint} {n n₁ n₂ n₃ : Nat} {vp : Expr .ptr} {w s} {ei : Expr (.int w s)}
    {cs : List St} {es : Expr .size}
    (ha : MRAt X G ρ m fl (.val v₁ f₁) n [] (some ⟨.ptr, vp⟩) n₁)
    (hb : MRAt X G ρ m fl (.val v₂ f₂) n₁ [] (some ⟨.int w s, ei⟩) n₂)
    (hs : LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃) :
    C.Red ⟨L, a⟩ (.op (.vmPtrAdd p i sz sub) ty [.val v₁ f₁, .val v₂ f₂]) m
        (.op (.vmPtrAdd p i sz sub) ty [.val v₁ f₁, .val v₂ f₂, .src sz]) m ∧
      MRAt X G ρ m fl (.op (.vmPtrAdd p i sz sub) ty [.val v₁ f₁, .val v₂ f₂, .src sz]) n
        (cs ++ [.instr (.ptrAddDyn ⟨n₃⟩ vp ei sub es)]) (some ⟨.ptr, .temp ⟨n₃⟩⟩) (n₃ + 1) :=
  ⟨.vmStride rfl, .vmPtrAddSz ha hb (.src hs)⟩

/-- The same for `vmPtrDiff` (`MRAt.vmPtrDiffSz`). -/
theorem MRAt.vmPtrDiff_stride {X : ECtx} {fl : Bool} {x y sz : Ast.Expr} {ty : QualType}
    {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint} {n n₁ n₂ n₃ : Nat} {pa pb : Expr .ptr}
    {cs : List St} {es : Expr .size}
    (ha : MRAt X G ρ m fl (.val v₁ f₁) n [] (some ⟨.ptr, pa⟩) n₁)
    (hb : MRAt X G ρ m fl (.val v₂ f₂) n₁ [] (some ⟨.ptr, pb⟩) n₂)
    (hs : LowRAt X fl sz n₂ cs (some ⟨.size, es⟩) n₃) (ht : styOf? X.P.enums X.T ty.ty fl = some .offset) :
    C.Red ⟨L, a⟩ (.op (.vmPtrDiff x y sz) ty [.val v₁ f₁, .val v₂ f₂]) m
        (.op (.vmPtrDiff x y sz) ty [.val v₁ f₁, .val v₂ f₂, .src sz]) m ∧
      MRAt X G ρ m fl (.op (.vmPtrDiff x y sz) ty [.val v₁ f₁, .val v₂ f₂, .src sz]) n
        (cs ++ [.instr (.ptrDiffDyn ⟨n₃⟩ pa pb es)]) (some ⟨.offset, .temp ⟨n₃⟩⟩) (n₃ + 1) :=
  ⟨.vmStride rfl, .vmPtrDiffSz ha hb (.src hs) ht⟩

/-- **Pointer arithmetic on a pointer to a variable length array**: once
both operands are values and C evaluates the element size, the lowered
`ptrAddDyn` is C's `Red.vmPtrAdd`, with the same scaled displacement and
the same commitment of an ambiguous pointer (`Mem.commitAdd`). C goes
wrong if the operands' accesses conflict (C17 6.5p2); Lc does not check
footprints, so only the arithmetic and the memory update agree. -/
theorem step_vmPtrAdd {p i e : Ast.Expr} {sub : Bool} {ty : QualType} {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint}
    {ks : C.RExpr} {vp : Expr .ptr} {w s} {ei : Expr (.int w s)} {es : Expr .size} {n₃ : Nat}
    (hv₁ : vp.eval G ρ = some v₁) (hv₂ : ei.eval G ρ = some v₂) (hs : CU L a G ρ ks m (some ⟨.size, es⟩))
    (hr : ReadsBelow n₃ es)
    (h : InstrStep G ρ (.ptrAddDyn ⟨n₃⟩ vp ei sub es) m ρ' m') :
    CUm L a G ρ' (.op (.vmPtrAdd p i e sub) ty [.val v₁ f₁, .val v₂ f₂, ks]) m m' (some ⟨.ptr, .temp ⟨n₃⟩⟩) := by
  cases h with
  | @ptrAddDyn _ _ _ _ _ _ _ _ q n sz q' hp hk hst hadd =>
    rw [hv₁] at hp; cases hp
    rw [hv₂] at hk; cases hk
    have hag : AgreeBelow n₃ ρ (ρ.set ⟨.ptr, ⟨n₃⟩⟩ (.ptr q')) := agree_set (Nat.le_refl _) _
    refine CUm.op3 (hs.agree (.some hr) hag) fun v fp hv => ?_
    have h₃ := hv.1
    rw [← eval_agree hag _ hr, hst] at h₃; cases h₃
    by_cases hnc : C.NoConflict [f₁, f₂]
    · exact CUm.red (.vmPtrAdd hnc hadd) (valR_set (fun _ h => by cases h))
    · refine CUm.wrong (inSlice3 rfl rfl rfl trivial) ?_
      rintro ⟨r', m'', hr'⟩
      cases hr' with
      | vmPtrAdd hnc' => exact hnc hnc'
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)

/-- Pointer arithmetic on a pointer to a variable length array with no
lowered step: C's redex has none either. The model's `PtrAdd` premise
fails: the base is not a valid pointer (for instance null), or the
result is outside the object in either direction and not one past its
end (C17 6.5.6p7-p8: undefined). -/
theorem step_vmPtrAdd_stuck {p i e : Ast.Expr} {sub : Bool} {ty : QualType} {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint}
    {ks : C.RExpr} {vp : Expr .ptr} {w s} {ei : Expr (.int w s)} {es : Expr .size} {n₃ : Nat}
    (hv₁ : vp.eval G ρ = some v₁) (hv₂ : ei.eval G ρ = some v₂) (hs : CU L a G ρ ks m (some ⟨.size, es⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.ptrAddDyn ⟨n₃⟩ vp ei sub es) m ρ' m') :
    Wrongs L a (.op (.vmPtrAdd p i e sub) ty [.val v₁ f₁, .val v₂ f₂, ks]) m := by
  refine Wrongs.op3 hs fun v fp hv => Wrongs.of_nored (inSlice3 rfl rfl rfl trivial) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | vmPtrAdd _ hadd => exact h ⟨_, _, .ptrAddDyn hv₁ hv₂ hv.1 hadd⟩
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundDrop hl => simp [C.compoundLhs] at hl

/-- **Pointer difference of pointers to a variable length array**: once
both operands are values and C evaluates the element size, the lowered
`ptrDiffDyn` is C's `Red.vmPtrDiff`, with the result in range of
`ptrdiff_t`. C goes wrong if the operands' accesses conflict (C17 6.5p2),
or if corresponding bounds of the two pointee types known to the model
differ (`SameVmSize`, through `SameShape`, which compares bounds where
both are known and recurses into function return types but not their
parameters: the types are not compatible, C17 6.5.6p3 with 6.7.6.2p6;
the difference is 6.5.6p9), which `ptrDiffDyn` does not check: its
pointer values and its one stride carry no saved bounds. -/
theorem step_vmPtrDiff {es' : Array EnumInfo} {x y e : Ast.Expr} {ty : QualType} {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint}
    {ks : C.RExpr} {pa pb : Expr .ptr} {es : Expr .size} {n₃ : Nat} {k₂ : IntKind}
    (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂) (hst : styOf? es' L.target (.int k₂) = some .offset)
    (hv₁ : pa.eval G ρ = some v₁) (hv₂ : pb.eval G ρ = some v₂) (hs : CU L a G ρ ks m (some ⟨.size, es⟩))
    (hr : ReadsBelow n₃ es)
    (h : InstrStep G ρ (.ptrDiffDyn ⟨n₃⟩ pa pb es) m ρ' m') :
    CUm L a G ρ' (.op (.vmPtrDiff x y e) ty [.val v₁ f₁, .val v₂ f₂, ks]) m m' (some ⟨.offset, .temp ⟨n₃⟩⟩) := by
  cases h with
  | @ptrDiffDyn _ _ _ _ _ pv qv _ _ sz o₁ o₂ hp hq hs' he hsz hmod hfit =>
    rw [hv₁] at hp; cases hp
    rw [hv₂] at hq; cases hq
    have hag : AgreeBelow n₃ ρ (ρ.set ⟨.offset, ⟨n₃⟩⟩ (.int (((o₁ : Int) - o₂) / sz))) := agree_set (Nat.le_refl _) _
    refine CUm.op3 (hs.agree (.some hr) hag) fun v fp hv => ?_
    have h₃ := hv.1
    rw [← eval_agree hag _ hr, hs'] at h₃; cases h₃
    have hno : ¬ C.NoConflict [f₁, f₂] ∨ ¬ ty.ty = .int k₂ ∨ ¬ C.SameVmSize ⟨L, a⟩ m x.ty.ty y.ty.ty →
        CUm L a G (ρ.set ⟨.offset, ⟨n₃⟩⟩ (.int (((o₁ : Int) - o₂) / sz)))
          (.op (.vmPtrDiff x y e) ty [.val (.ptr pv) f₁, .val (.ptr qv) f₂, .val (.int sz) fp]) m m'
          (some ⟨.offset, .temp ⟨n₃⟩⟩) := fun hn => by
      refine CUm.wrong (inSlice3 rfl rfl rfl trivial) ?_
      rintro ⟨r', m'', hr'⟩
      cases hr' with
      | vmPtrDiff hnc _ _ _ hty' _ hsame =>
        rcases hn with hn | hn | hn
        · exact hn hnc
        · rw [hty'] at hty; simp [C.intKindIn] at hty; exact hn (by rw [hty', hty])
        · exact hn hsame
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    by_cases hnc : C.NoConflict [f₁, f₂]
    · by_cases hti : ty.ty = .int k₂
      · by_cases hsame : C.SameVmSize ⟨L, a⟩ m x.ty.ty y.ty.ty
        · exact CUm.red (.vmPtrDiff hnc he hsz hmod hti ((inRange_offset hst _).2 hfit) hsame)
            (valR_set (TyOK.int (by simpa [Sty.IntFits, Bits.n] using hfit)))
        · exact hno (.inr (.inr hsame))
      · exact hno (.inr (.inl hti))
    · exact hno (.inl hnc)

/-- Pointer difference of pointers to a variable length array with no
lowered step: C's redex has none either (C17 6.5.6p9): the pointers are
not into one object, the model's stride is not positive (a wrapped zero
stride is a model case), the byte distance is not a multiple of it, or
the element difference is not representable in `ptrdiff_t`. -/
theorem step_vmPtrDiff_stuck {es' : Array EnumInfo} {x y e : Ast.Expr} {ty : QualType} {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint}
    {ks : C.RExpr} {pa pb : Expr .ptr} {es : Expr .size} {n₃ : Nat} {k₂ : IntKind}
    (hty : C.intKindIn (L.enums a.unit) ty.ty = some k₂) (hst : styOf? es' L.target (.int k₂) = some .offset)
    (hv₁ : pa.eval G ρ = some v₁) (hv₂ : pb.eval G ρ = some v₂) (hs : CU L a G ρ ks m (some ⟨.size, es⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.ptrDiffDyn ⟨n₃⟩ pa pb es) m ρ' m') :
    Wrongs L a (.op (.vmPtrDiff x y e) ty [.val v₁ f₁, .val v₂ f₂, ks]) m := by
  refine Wrongs.op3 hs fun v fp hv => Wrongs.of_nored (inSlice3 rfl rfl rfl trivial) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | vmPtrDiff _ he hsz hmod hty' hin _ =>
    rw [hty'] at hty; simp [C.intKindIn] at hty; subst hty
    exact h ⟨_, _, .ptrDiffDyn hv₁ hv₂ hv.1 he hsz hmod ((inRange_offset hst _).1 hin)⟩
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundDrop hl => simp [C.compoundLhs] at hl

end

end VerifiedCC.Proof.Lower
