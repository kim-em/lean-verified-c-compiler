/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprIte

/-!
# The offset conversion and negation of pointer arithmetic

`StepPartsAt.ptrConv`, at either flag, as `ptrConv_headsAt`.

* The conversion of the index to `ptrdiff_t` (`PtrConvHeadAt.conv`): C
  catches up on both operands. The index has any integer type (`Typed`,
  the index's `ValOk`). If it or its negation does not fit `ptrdiff_t`
  (only a 64-bit index can fail to), C goes wrong: at the
  positive element size `Typed` asks for, `Mem.PtrAdd` has no result
  (`ptrAdd_wrongs_big`). Otherwise the conversion keeps it: the node is
  at its tail (`MRAt.ptrAddTail`), the negation or the `ptrAdd` next. With
  no lowered step the index is no integer, and C's `Red.ptrAdd` has no
  rule.
* The negation (`PtrConvHeadAt.neg`) of an index whose negation fits: the
  `ptrAdd` is next, C does not step.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {bf : Bool}

/-- Pointer arithmetic on values other than a pointer and an integer has
no rule. -/
theorem ptrAdd_wrongs_of {p i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {pv yv : C.Val}
    {f₁ f₂ : C.Footprint} (h : (∀ q, pv ≠ .ptr q) ∨ ∀ z, yv ≠ .int z) :
    Wrongs L a (.op (.ptrAdd p i sz sub) ty [.val pv f₁, .val yv f₂]) m := by
  refine Wrongs.of_nored (inSlice2 rfl rfl trivial) ?_
  rintro ⟨r', m', hr⟩
  cases hr with
  | ptrAdd => rcases h with h | h <;> exact h _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => simp_all [C.vmStride]

/-- Pointer arithmetic by an index that does not fit `ptrdiff_t`, at a
positive element size, has no rule: it moves the pointer out of every
object (`ptrAdd_none_of_not_offFits`). -/
theorem ptrAdd_wrongs_big {p i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {q : C.Ptr} {z : Int}
    {f₁ f₂ : C.Footprint} (hw : C.MInv m) (hsz : 0 < sz) (hz : ¬ OffFits z) :
    Wrongs L a (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int z) f₂]) m := by
  refine Wrongs.of_nored (inSlice2 rfl rfl trivial) ?_
  rintro ⟨r', m', hr⟩
  cases hr with
  | ptrAdd _ h => exact ptrAdd_none_of_not_offFits hw sub hz hsz h
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | _ => simp_all [C.vmStride]

/-- The value of the integer conversion of a value. -/
theorem eval_conv_inv {w s w' s'} {e : Expr (.int w s)} {v : C.Val}
    (h : (Expr.conv (w' := w') (s' := s') e).eval G ρ = some v) :
    ∃ z, e.eval G ρ = some (.int z) ∧ v = .int (convTo w' s' z) := by
  simp only [Expr.eval] at h
  split at h
  · rename_i z hz
    cases h
    cases he : e.eval G ρ with
    | none => rw [he] at hz; cases hz
    | some u =>
      rw [he] at hz
      cases u <;> simp [IR.asInt] at hz
      subst hz; exact ⟨_, rfl, rfl⟩
  · cases h

/-- **The offset conversion.** -/
theorem ptrConv_conv {am mem : Bool} {fl : Bool} {vo : Bool} {Y : Typed.Ctx} {p i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType}
    {kp ki : C.RExpr} {n n₁ n₂ n₃ : Nat} {vp : Expr .ptr} {vi : AExpr} {cx : List St} {x : Expr .ptr}
    {s : St} {rest : List St}
    (henv : NodeEnv X G L a (.op (.ptrAdd p i sz sub) ty [kp, ki]) m) (hE : X.P.enums = Y.P.enums)
    (hg : GRAt L a bf (.op (.ptrAdd p i sz sub) ty [kp, ki]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.ptrAdd p i sz sub) ty [kp, ki]) bf)
    (hmp : MRAt X G ρ m fl kp n [] (some ⟨.ptr, vp⟩) n₁) (hmi : MRAt X G ρ m fl ki n₁ [] (some vi) n₂)
    (hx : PtrAddR vp sz vi sub n₂ cx x n₃) (hvi : ValOkAt X.P.enums true i.ty (some vi)) (hc : s :: rest = cx) :
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.ptrAdd p i sz sub) ty [kp, ki]) m m' n (flatS s' ++ rest) (some ⟨.ptr, x⟩) n₃) ∧
    (CodeStuck G ρ m s → Wrongs L a (.op (.ptrAdd p i sz sub) ty [kp, ki]) m) := by
  have hgp := (gr_op hg).2.2 kp (by simp)
  have hgi := (gr_op hg).2.2 ki (by simp)
  have htp := (tr_op ht).2 kp (by simp)
  have hti := (tr_op ht).2 ki (by simp)
  obtain ⟨c, l, hsrc⟩ := (tr_op ht).1

  have hcp : CU L a G ρ kp m (some ⟨.ptr, vp⟩) := MRAt.catchUp henv.atom hE hmp rfl hgp htp
  have hci : CU L a G ρ ki m (some vi) := MRAt.catchUp henv.atom hE hmi rfl hgi hti
  obtain ⟨hn₁, -, hrp⟩ := MRAt.bounds hmp
  obtain ⟨hn₂, -, hri⟩ := MRAt.bounds hmi
  have hrp' : ReadsBelow n₁ vp := hrp _ rfl
  obtain ⟨w, sg, ek, rfl⟩ : ∃ w sg ek, vi = ⟨.int w sg, ek⟩ := by cases hx <;> exact ⟨_, _, _, rfl⟩
  have hri' : ReadsBelow n₂ ek := hri _ rfl
  have hsz := ptrAdd_sz hsrc
  -- The conversion and its tail.
  have hcode : cx = .instr (.set (⟨n₂⟩ : Temp .offset) (.conv ek)) :: rest ∧
      (∀ j : Int, C.FitsSigned 64 j → C.FitsSigned 64 (-j) →
        ∀ q, vp.eval G (ρ.set ⟨.offset, ⟨n₂⟩⟩ (.int j)) = some (.ptr q) →
        PtrTail G (ρ.set ⟨.offset, ⟨n₂⟩⟩ (.int j)) vp sz j sub rest x ∧ n₂ ≤ n₃ ∧ WritesIn n₂ n₃ rest ∧
          ReadsBelow n₃ x) := by
    cases hx with
    | add =>
      simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, fun j _ _ q _ => ⟨.last (by simpa using eval_temp_set), by omega,
        .instr (by simp [Instr.dst]), .temp (by omega)⟩⟩
    | sub =>
      simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
      exact ⟨rfl, fun j _ hf q _ => ⟨.neg rfl eval_temp_set hf, by omega,
        (WritesIn.instr (by simp [Instr.dst])).append (.instr (by simp [Instr.dst])), .temp (by omega)⟩⟩
  obtain ⟨hcx, htail⟩ := hcode
  rw [hcx] at hc
  simp only [List.cons.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  refine ⟨fun ρ' m' s' h => ?_, fun h => ?_⟩
  · cases h with
    | instr hi =>
      cases hi with
      | @set _ _ _ v _ he =>
        obtain ⟨z, hz, rfl⟩ := eval_conv_inv he
        rcases hcp with ⟨pv, f₁, hs₁, hv₁⟩ | hw
        rotate_left
        · exact .inl (hw.ctx (isCtx_two_left _ _ ki))
        rcases hci with ⟨yv, f₂, hs₂, hv₂⟩ | hw
        rotate_left
        · exact .inl (Wrongs.pre (hs₁.ctx (isCtx_two_left _ _ ki)) (hw.ctx (isCtx_two_right _ _ _)))
        have hpre := (hs₁.ctx (isCtx_two_left (.ptrAdd p i sz sub) ty ki)).trans
          (hs₂.ctx (isCtx_two_right (.ptrAdd p i sz sub) ty _))
        obtain ⟨hyv, hty⟩ := hv₂
        change ek.eval G ρ = some yv at hyv
        rw [hz] at hyv
        cases hyv
        cases pv with
        | ptr q =>
          by_cases hf : OffFits z
          rotate_left
          · exact .inl ((ptrAdd_wrongs_big henv.minv hsz hf).pre hpre)
          simp only [flatS, List.nil_append]
          simp only [convTo_b64 hf.1]
          have hag : AgreeBelow n₁ ρ (ρ.set ⟨.offset, ⟨n₂⟩⟩ (.int z)) := agree_set hn₂ _
          have hvp : vp.eval G (ρ.set ⟨.offset, ⟨n₂⟩⟩ (.int z)) = some (.ptr q) := by
            rw [← eval_agree hag _ hrp']; exact hv₁.1
          obtain ⟨hpt, hn₃, hw, hxr⟩ := htail z hf.1 hf.2 q hvp
          exact .inr ⟨_, hpre.toB, .ptrAddTail hvp hn₁ hrp' hpt (by omega) (hw.mono hn₂ (Nat.le_refl _)) hxr⟩
        | _ => exact .inl ((ptrAdd_wrongs_of (.inl fun _ h => by cases h)).pre hpre)
  · obtain ⟨-, hno⟩ := h
    replace hno := hno.of_not_va rfl
    refine Wrongs.op2 hcp hci fun pv f₁ yv f₂ _ hv₂ => ptrAdd_wrongs_of (.inr fun z hz => ?_)
    subst hz
    exact hno ⟨_, _, .set (v := .int (convTo .b64 true z)) (by simp [Expr.eval, hv₂.1, IR.asInt])⟩

/-- **The negation of the offset.** -/
theorem ptrConv_neg {fl : Bool} {p i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {q : C.Ptr} {f₁ f₂ : C.Footprint}
    {j : Int} {n n₀ n₃ o x : Nat} {vp : Expr .ptr} {s : St} {rest : List St}
    (hv : vp.eval G ρ = some (.ptr q)) (h₀ : n ≤ n₀) (hr : ReadsBelow n₀ vp) (hsub : sub = true)
    (ho : (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int j)) (hf : C.FitsSigned 64 (-j)) (hn : n₀ ≤ n₃)
    (hw : WritesIn n₀ n₃ [.instr (.set (⟨o + 1⟩ : Temp .offset) (.un .neg (.temp ⟨o⟩))),
        .instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o + 1⟩) sz none)])
    (hxr : ReadsBelow n₃ (.temp (⟨x⟩ : Temp .ptr)))
    (hc : s :: rest = [.instr (.set (⟨o + 1⟩ : Temp .offset) (.un .neg (.temp ⟨o⟩))),
        .instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o + 1⟩) sz none)]) :
    (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' →
      AdvAt X L a G fl ρ' (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) m m' n
        (flatS s' ++ rest) (some ⟨.ptr, .temp ⟨x⟩⟩) n₃) ∧
    (CodeStuck G ρ m s → Wrongs L a (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) m) := by
  simp only [List.cons.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hneg : (Expr.un .neg (.temp (⟨o⟩ : Temp .offset))).eval G ρ = some (.int (-j)) := by
    have : C.FitsSigned Bits.b64.n (-j) := hf
    simp only [Expr.eval] at ho ⊢
    simp only [ho]
    simp [IR.asInt, IntUn.op, C.intUnary, C.checkS, this]
  have hwo := hw (.instr (.set (⟨o + 1⟩ : Temp .offset) (.un .neg (.temp ⟨o⟩)))) (by simp) (o + 1)
    (by simp [stWrites, Instr.dst])
  refine ⟨fun ρ' m' s' h => ?_, fun h => ?_⟩
  · cases h with
    | instr hi =>
      cases hi with
      | set he =>
        rw [hneg] at he; cases he
        subst hsub
        have hag : AgreeBelow n₀ ρ (ρ.set ⟨.offset, ⟨o + 1⟩⟩ (.int (-j))) := agree_set hwo.1 _
        refine .inr ⟨_, RStar.toB .refl, .ptrAddTail (by rw [← eval_agree hag _ hr]; exact hv) h₀ hr
          (.last (by simpa using eval_temp_set)) hn ?_ hxr⟩
        exact fun c hc' => hw c (List.mem_cons_of_mem _ hc')
  · exact absurd ⟨_, _, .set hneg⟩ (h.2.of_not_va rfl)

end

/-- **The offset conversion and negation of pointer arithmetic**, at
either flag. -/
theorem ptrConv_headsAt (fl : Bool) : HeadStepsAt fl (fun X G ρ m => PtrConvHeadAt X G ρ m fl) := by
  intro bf vo am mem L a X G Y ρ m k n s rest r n' henv hE hg ht hh
  generalize hc : s :: rest = code at hh
  cases hh with
  | conv hmp hmi hx hvi => exact ptrConv_conv henv hE hg ht hmp hmi hx hvi hc
  | neg hv h₀ hr hsub ho hf hn hw hxr => exact ptrConv_neg hv h₀ hr hsub ho hf hn hw hxr hc

end VerifiedCC.Proof.Lower
