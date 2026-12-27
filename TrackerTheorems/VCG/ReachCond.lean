/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStmt

/-!
# Reach statement rules: conditions (`VerifiedCCLogic/Cond.lean`)

A condition `condVal` recognizes (the comparisons it computes, pointer
equality where `Mem.PtrEq` determines it, `ptrEqVal`, `&&`, `||`, `!`, and its
`pureVal` fallback; not every comparison C17 defines) is evaluated in
memories that only add placement constraints (`Observed`), which keep
every block, so `I` holds along it (`Kept.of_blocks`).

* `reach_CE`, `reach_cond`: a condition runs to its value.
* `reach_testC`: a condition's test, split on its value.
* `reach_whileC`, `reach_iteC`, `reach_forC`, `reach_retC`, and their
  `_auto` forms.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- A memory with the same blocks, and a next block id at least as
large, keeps every block. -/
theorem Kept.of_blocks {K : BlockId → Prop} {m m' : Mem} (h : m'.blocks = m.blocks) (hn : m.next ≤ m'.next) :
    Kept K m m' :=
  ⟨fun b blk' hb => .inr ⟨blk', by rw [← h]; exact hb, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩,
    fun b blk hb => ⟨blk, by rw [h]; exact hb⟩, hn⟩

/-- An observed memory keeps every block. -/
theorem Observed.kept {K : BlockId → Prop} {m m' : Mem} (h : Observed m m') : Kept K m m' :=
  Kept.of_blocks h.blocks (Nat.le_of_eq h.next.symm)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **A partly evaluated condition** runs to its value (`exec_CE`), in an
observed memory. -/
theorem reach_CE (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : NotAsm c) (hv : (condVal ⟨L, a⟩ m e).isSome) {r : RExpr} {m' : Mem} (ho : Observed m m')
    (h : CE ⟨L, a⟩ m' e r) (hI : I (.expr r c k a stk m', log))
    (hk : ∀ s, CondOut L a m e c k stk s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (.expr r c k a stk m', log) := by
  refine reach_exprInv hIK (s₀ := .expr r c k a stk m') rfl (fun r m' => Observed m m' ∧ CE ⟨L, a⟩ m' e r) Wc
    ?_ ?_ ?_ hI ?_ r m' ⟨ho, h⟩
  · rintro r m'' ⟨ho', -⟩; exact Kept.of_blocks ((Observed.blocks ho').trans (Observed.blocks ho).symm)
      (Nat.le_of_eq ((Observed.next ho').trans (Observed.next ho).symm).symm)
  · rintro r m' ⟨-, h⟩ hd; exact step_CE_exists h hd
  · rintro r m' ⟨ho, h⟩ hd l s hs
    obtain ⟨hl, r', m'', rfl, ho', h', hw⟩ := step_CE h hd hc hs
    exact ⟨hl, r', m'', rfl, ⟨Observed.trans ho ho', h'⟩, hw⟩
  · rintro r m' ⟨ho, h⟩ hd hI'
    obtain ⟨v, fp', hv', hf, rfl⟩ := h.done_val hd (by rw [Observed.condVal_eq ho]; exact hv)
    exact hk _ ⟨m', v, fp', ho, by rw [← Observed.condVal_eq ho]; exact hv', hf, rfl⟩ hI'

/-- **A condition** from the source (`exec_cond`). -/
theorem reach_cond (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : NotAsm c) (hv : (condVal ⟨L, a⟩ m e).isSome) (hI : I (.expr (.src e) c k a stk m, log))
    (hk : ∀ s, CondOut L a m e c k stk s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (.expr (.src e) c k a stk m, log) :=
  reach_CE hIK hc hv (.refl m) (.src hv) hI hk

/-- **A condition's test**: from a state whose only successor evaluates
`e` in the same memory, to the value's only successor, `s₁ m'` or
`s₂ m'` as the value is nonzero or zero, in the observed memory `m'`. -/
theorem reach_testC (hIK : IKeep I K) {e : Ast.Expr} {cn : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {s : State} {s₁ s₂ : Mem → State} {x : Int} (hc : NotAsm cn) (hv : condVal ⟨L, a⟩ m e = some x)
    (h₀ : Only L E log s (.expr (.src e) cn k a stk m)) (hs : memOf s = some m)
    (hV : ∀ fp m', Only L E log (.expr (.val (.int x) fp) cn k a stk m') (if x ≠ 0 then s₁ m' else s₂ m'))
    (h₁ : ∀ m', memOf (s₁ m') = some m') (h₂ : ∀ m', memOf (s₂ m') = some m') (hI : I (s, log))
    (ht : ∀ m', Observed m m' → x ≠ 0 → I (s₁ m', log) → Reach (openLTS L E) I W Q (s₁ m', log))
    (hf : ∀ m', Observed m m' → x = 0 → I (s₂ m', log) → Reach (openLTS L E) I W Q (s₂ m', log)) :
    Reach (openLTS L E) I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_cond hIK hc (by simp [hv]) hI₀ ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩ hI₁
  rw [hv] at hv'; cases hv'
  refine Only.reachSame hIK (hV fp m') rfl (by split <;> first | exact h₁ m' | exact h₂ m') hI₁ fun hI₂ => ?_
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI₂ ⊢; exact hf m' ho hx hI₂
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI₂ ⊢; exact ht m' ho hx hI₂

/-- **A `while` loop's test** of a condition, split on its value. -/
theorem reach_whileC (hIK : IKeep I K) {c : Ast.Expr} {body k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m c = some x)
    (hI : I (.stmt (.while c body) k a stk m, log))
    (ht : ∀ m', Observed m m' → x ≠ 0 → I (.stmt body (.loopWhile c body k) a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile c body k) a stk m', log))
    (hf : ∀ m', Observed m m' → x = 0 → I (.stmt .null k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while c body) k a stk m, log) :=
  reach_testC hIK (s₁ := fun m' => .stmt body (.loopWhile c body k) a stk m') (s₂ := fun m' => .stmt .null k a stk m')
    notAsm_whileCond hv only_whileS rfl (fun _ _ => only_whileV) (fun _ => rfl) (fun _ => rfl) hI ht hf

/-- **An `if` statement** on a condition, split on its value. -/
theorem reach_iteC (hIK : IKeep I K) {c : Ast.Expr} {t e : Stmt} {k a stk m} {x : Int}
    (hv : condVal ⟨L, a⟩ m c = some x) (hI : I (.stmt (.ite c t e) k a stk m, log))
    (ht : ∀ m', Observed m m' → x ≠ 0 → I (.stmt t k a stk m', log) → Reach (openLTS L E) I W Q (.stmt t k a stk m', log))
    (hf : ∀ m', Observed m m' → x = 0 → I (.stmt e k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt e k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k a stk m, log) := by
  refine reach_testC hIK (s₁ := fun m' => .stmt t k a stk m') (s₂ := fun m' => .stmt e k a stk m') notAsm_ite hv
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => ?_) (fun _ => rfl) (fun _ => rfl) hI ht hf
  have := only_iteV (L := L) (E := E) (log := log) (x := x) (fp := ‹_›) (t := t) (e := e) (k := k) (a := a)
    (stk := stk) (m := ‹_›)
  by_cases hx : x = 0 <;> simp_all

/-- **A `for` loop's test** of a condition, split on its value. -/
theorem reach_forC (hIK : IKeep I K) {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit} {k a stk m}
    {x : Int} (hv : condVal ⟨L, a⟩ m c = some x) (hI : I (.stmt (.for (some c) st body i) k a stk m, log))
    (ht : ∀ m', Observed m m' → x ≠ 0 → I (.stmt body (.loopFor (some c) st body i k) a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) st body i k) a stk m', log))
    (hf : ∀ m', Observed m m' → x = 0 → I (.stmt .null k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) st body i) k a stk m, log) :=
  reach_testC hIK (s₁ := fun m' => .stmt body (.loopFor (some c) st body i k) a stk m')
    (s₂ := fun m' => .stmt .null k a stk m') notAsm_forCond hv only_forS rfl (fun _ _ => only_forV) (fun _ => rfl)
    (fun _ => rfl) hI ht hf

/-- **`return e`** of a condition. -/
theorem reach_retC (hIK : IKeep I K) {e : Ast.Expr} {k a stk m} {x : Int} (hv : condVal ⟨L, a⟩ m e = some x)
    (hI : I (.stmt (.ret (some e)) k a stk m, log))
    (h : ∀ m', Observed m m' → I (.ret (.int x) k a stk m', log) → Reach (openLTS L E) I W Q (.ret (.int x) k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some e)) k a stk m, log) := by
  refine Only.reachSame hIK only_retSome rfl rfl hI fun hI₀ => reach_cond hIK notAsm_ret (by simp [hv]) hI₀ ?_
  rintro _ ⟨m', v, fp, ho, hv', -, rfl⟩ hI₁
  rw [hv] at hv'; cases hv'
  exact Only.reachSame hIK only_retV rfl rfl hI₁ (h m' ho)

theorem reach_whileC_auto (hIK : IKeep I K) {c : Ast.Expr} {body k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome)
    (hI : I (.stmt (.while c body) k a stk m, log))
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → I (.stmt body (.loopWhile c body k) a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile c body k) a stk m', log))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → I (.stmt .null k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while c body) k a stk m, log) :=
  reach_whileC hIK (condVal_cvalOf hv) hI ht hf

theorem reach_iteC_auto (hIK : IKeep I K) {c : Ast.Expr} {t e : Stmt} {k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome)
    (hI : I (.stmt (.ite c t e) k a stk m, log))
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → I (.stmt t k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt t k a stk m', log))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → I (.stmt e k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt e k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k a stk m, log) :=
  reach_iteC hIK (condVal_cvalOf hv) hI ht hf

theorem reach_forC_auto (hIK : IKeep I K) {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt} {i : ForInit}
    {k a stk m} (hv : (condVal ⟨L, a⟩ m c).isSome) (hI : I (.stmt (.for (some c) st body i) k a stk m, log))
    (ht : ∀ m', Observed m m' → cvalOf L a m c ≠ 0 → I (.stmt body (.loopFor (some c) st body i k) a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) st body i k) a stk m', log))
    (hf : ∀ m', Observed m m' → cvalOf L a m c = 0 → I (.stmt .null k a stk m', log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) st body i) k a stk m, log) :=
  reach_forC hIK (condVal_cvalOf hv) hI ht hf

theorem reach_retC_auto (hIK : IKeep I K) {e : Ast.Expr} {k a stk m} (hv : (condVal ⟨L, a⟩ m e).isSome)
    (hI : I (.stmt (.ret (some e)) k a stk m, log))
    (h : ∀ m', Observed m m' → I (.ret (.int (cvalOf L a m e)) k a stk m', log) →
      Reach (openLTS L E) I W Q (.ret (.int (cvalOf L a m e)) k a stk m', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some e)) k a stk m, log) :=
  reach_retC hIK (condVal_cvalOf hv) hI h

end

end VerifiedCC.Logic.VCG
