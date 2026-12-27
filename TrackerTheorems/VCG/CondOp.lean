/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsgCmp

/-!
# Statements whose condition is an operand (`OpReach`)

`reach_whileC`, `reach_iteC` and `reach_forC` (`ReachCond.lean`) take a condition that
`condVal` computes in the statement's memory: no call, no store. naugraph.c:80,
`while ((pos = nextelement(pg,M,pos)) >= 0)`, has both: its condition is an operand
(`OpReach`, `OpReach.asgCallCmp`) whose value comes with the store into `pos` still pending
or made. These rules take the condition as an `OpReach` and split on its value:

* the statement steps to its condition, from the source with the empty wrapper
  (`only_whileS`, `Step.iteS`, `only_forS`);
* every run of the condition reaches its integer value `z` with stores `ps` pending (`P z ps`),
  or stays in `W`, as `OpReach` says;
* the stores still pending at the full expression's end are made, in any order, before the
  value is used (`reach_firePends`; C17 6.5.16p3, 6.8p4: the end of a full expression is a
  sequence point), giving the memory `M₁` (`PendsFired ps M' M₁`);
* the value is tested (`only_whileV`, `only_iteV`, `only_forV`): `z ≠ 0` runs the body (under
  `.loopWhile` / `.loopFor`) or the `then` branch, `z = 0` leaves the loop (`.stmt .null k`)
  or runs the `else` branch, in `M₁`.

`reach_testOp` is the shared form; `reach_whileOp`, `reach_iteOp`, `reach_forOp` its three
instances. The stores the condition leaves pending must be live and unprotected
(`hPL`: `PendsLive`, `PendsOut K`), as `reach_firePends` needs.

Over the frame, `reach_vcg_whileOp`, `reach_vcg_iteOp`, `reach_vcg_forOp`: the stores the
condition leaves pending are into the frame's slots (`PendsFr`, as `reach_vcg_andP` takes
them), which gives `hPL` (`PendsFr.live`). The frame after the condition is whatever `P`
records (as `OpReach.vcg_nest` and `AsgP` put it there); the stores' effect on it is the
caller's (`AsgP.fired`, `FrB.store` for an assignment to an `int` slot).

With the empty wrapper, `OpReach`'s two wrappers (`w` and `w.settleCall`) are both `[]`, and
`[]` has no pending frame (`Wrap.PendFree.nil`), so no case of `OpReach` is excluded.

Limits: the condition's value is an integer (`OpReach` gives `.int z`); a condition of pointer
type, tested against null (C17 6.8.4.1p2, 6.8.5p4), is not covered. A `for` with no condition
(`for (;;)`) has none to evaluate and is not of this shape.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {k : Cont} {stk : List Frame} {m : Mem} {C : Ast.Expr} {Pre : Mem → List Event → Prop}
  {P : Int → List PendStore → Mem → List Event → Prop}

/-- **A statement's test of an operand** (module documentation): from a state whose only
successor evaluates `C` from the source in the same memory, under the expression continuation
`cn`, to the value's only successor, `s₁ M₁` or `s₂ M₁` as the value `z` is nonzero or zero,
`M₁` the memory once the stores `ps` the operand left pending are made. -/
theorem reach_testOp (hIK : IKeep I K) {cn : ExprCont} {s : State} {s₁ s₂ : Mem → State} (hc : NotAsm cn)
    (hstk : Internal stk) (hO : OpReach L E I W Q a C Pre P) (hpre : Pre m log)
    (hPL : ∀ z ps M log', P z ps M log' → PendsLive ps M ∧ PendsOut K ps)
    (h₀ : Only L E log s (.expr (.src C) cn k a stk m)) (hs : memOf s = some m)
    (hV : ∀ z fp M log', Only L E log' (.expr (.val (.int z) fp) cn k a stk M) (if z ≠ 0 then s₁ M else s₂ M))
    (h₁ : ∀ M, memOf (s₁ M) = some M) (h₂ : ∀ M, memOf (s₂ M) = some M) (hI : I (s, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 → I (s₁ M₁, log') →
      Reach (openLTS L E) I W Q (s₁ M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 → I (s₂ M₁, log') →
      Reach (openLTS L E) I W Q (s₂ M₁, log')) :
    Reach (openLTS L E) I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => ?_
  refine hO [] cn k stk m log hc hstk Wrap.PendFree.nil hpre hI₀ ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hp hI'
  have hP₀ : Wrap.PendIn [] ps w' := by rcases hw₁ with rfl | rfl <;> exact hP
  obtain ⟨hlv, hko⟩ := hPL _ _ _ _ hp
  refine reach_firePends hIK hlv hko hc (fun M₁ hpf hI₁ => ?_) hP₀ hI'
  refine Only.reachSame hIK (hV z fp M₁ log') rfl (by split <;> first | exact h₁ M₁ | exact h₂ M₁) hI₁
    fun hI₂ => ?_
  by_cases hz : z = 0
  · simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte] at hI₂ ⊢; exact hf _ _ _ _ _ hp hpf hz hI₂
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte] at hI₂ ⊢; exact ht _ _ _ _ _ hp hpf hz hI₂

/-- **`while (C) body`, `C` an operand** (`reach_testOp`). -/
theorem reach_whileOp (hIK : IKeep I K) {body : Stmt} (hstk : Internal stk) (hO : OpReach L E I W Q a C Pre P)
    (hpre : Pre m log) (hPL : ∀ z ps M log', P z ps M log' → PendsLive ps M ∧ PendsOut K ps)
    (hI : I (.stmt (.while C body) k a stk m, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 →
      I (.stmt body (.loopWhile C body k) a stk M₁, log') →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile C body k) a stk M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 →
      I (.stmt .null k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt .null k a stk M₁, log')) :
    Reach (openLTS L E) I W Q (.stmt (.while C body) k a stk m, log) :=
  reach_testOp hIK (s₁ := fun M => .stmt body (.loopWhile C body k) a stk M) (s₂ := fun M => .stmt .null k a stk M)
    notAsm_whileCond hstk hO hpre hPL only_whileS rfl (fun _ _ _ _ => only_whileV) (fun _ => rfl) (fun _ => rfl)
    hI ht hf

/-- **`if (C) t else e`, `C` an operand** (`reach_testOp`). -/
theorem reach_iteOp (hIK : IKeep I K) {t e : Stmt} (hstk : Internal stk) (hO : OpReach L E I W Q a C Pre P)
    (hpre : Pre m log) (hPL : ∀ z ps M log', P z ps M log' → PendsLive ps M ∧ PendsOut K ps)
    (hI : I (.stmt (.ite C t e) k a stk m, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 →
      I (.stmt t k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt t k a stk M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 →
      I (.stmt e k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt e k a stk M₁, log')) :
    Reach (openLTS L E) I W Q (.stmt (.ite C t e) k a stk m, log) := by
  refine reach_testOp hIK (s₁ := fun M => .stmt t k a stk M) (s₂ := fun M => .stmt e k a stk M) notAsm_ite hstk hO
    hpre hPL ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun z fp M log' => ?_) (fun _ => rfl)
    (fun _ => rfl) hI ht hf
  have := only_iteV (L := L) (E := E) (log := log') (x := z) (fp := fp) (t := t) (e := e) (k := k) (a := a)
    (stk := stk) (m := M)
  by_cases hz : z = 0 <;> simp_all

/-- **`for (i; C; st) body`, `C` an operand** (`reach_testOp`). -/
theorem reach_forOp (hIK : IKeep I K) {st : Option Ast.Expr} {body : Stmt} {i : ForInit} (hstk : Internal stk)
    (hO : OpReach L E I W Q a C Pre P) (hpre : Pre m log)
    (hPL : ∀ z ps M log', P z ps M log' → PendsLive ps M ∧ PendsOut K ps)
    (hI : I (.stmt (.for (some C) st body i) k a stk m, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 →
      I (.stmt body (.loopFor (some C) st body i k) a stk M₁, log') →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some C) st body i k) a stk M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 →
      I (.stmt .null k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt .null k a stk M₁, log')) :
    Reach (openLTS L E) I W Q (.stmt (.for (some C) st body i) k a stk m, log) :=
  reach_testOp hIK (s₁ := fun M => .stmt body (.loopFor (some C) st body i k) a stk M)
    (s₂ := fun M => .stmt .null k a stk M) notAsm_forCond hstk hO hpre hPL only_forS rfl
    (fun _ _ _ _ => only_forV) (fun _ => rfl) (fun _ => rfl) hI ht hf

/-! ### Over the frame -/

/-- **`while (C) body` over the frame** (`reach_whileOp`): the stores `C` leaves pending are
into the frame's slots (`PendsFr`). -/
theorem reach_vcg_whileOp (hIK : IKeep I K) {body : Stmt} (hstk : Internal stk)
    (hO : OpReach L E I W Q a C Pre P) (hpre : Pre m log)
    (hPF : ∀ z ps M log', P z ps M log' → PendsFr L a K ps M)
    (hI : I (.stmt (.while C body) k a stk m, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 →
      I (.stmt body (.loopWhile C body k) a stk M₁, log') →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile C body k) a stk M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 →
      I (.stmt .null k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt .null k a stk M₁, log')) :
    Reach (openLTS L E) I W Q (.stmt (.while C body) k a stk m, log) :=
  reach_whileOp hIK hstk hO hpre (fun z ps M log' h => (hPF z ps M log' h).live) hI ht hf

/-- **`if (C) t else e` over the frame** (`reach_iteOp`). -/
theorem reach_vcg_iteOp (hIK : IKeep I K) {t e : Stmt} (hstk : Internal stk)
    (hO : OpReach L E I W Q a C Pre P) (hpre : Pre m log)
    (hPF : ∀ z ps M log', P z ps M log' → PendsFr L a K ps M)
    (hI : I (.stmt (.ite C t e) k a stk m, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 →
      I (.stmt t k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt t k a stk M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 →
      I (.stmt e k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt e k a stk M₁, log')) :
    Reach (openLTS L E) I W Q (.stmt (.ite C t e) k a stk m, log) :=
  reach_iteOp hIK hstk hO hpre (fun z ps M log' h => (hPF z ps M log' h).live) hI ht hf

/-- **`for (i; C; st) body` over the frame** (`reach_forOp`). -/
theorem reach_vcg_forOp (hIK : IKeep I K) {st : Option Ast.Expr} {body : Stmt} {i : ForInit}
    (hstk : Internal stk) (hO : OpReach L E I W Q a C Pre P) (hpre : Pre m log)
    (hPF : ∀ z ps M log', P z ps M log' → PendsFr L a K ps M)
    (hI : I (.stmt (.for (some C) st body i) k a stk m, log))
    (ht : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z ≠ 0 →
      I (.stmt body (.loopFor (some C) st body i k) a stk M₁, log') →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some C) st body i k) a stk M₁, log'))
    (hf : ∀ z ps M' log' M₁, P z ps M' log' → PendsFired ps M' M₁ → z = 0 →
      I (.stmt .null k a stk M₁, log') → Reach (openLTS L E) I W Q (.stmt .null k a stk M₁, log')) :
    Reach (openLTS L E) I W Q (.stmt (.for (some C) st body i) k a stk m, log) :=
  reach_forOp hIK hstk hO hpre (fun z ps M log' h => (hPF z ps M log' h).live) hI ht hf

end

end VerifiedCC.Logic.VCG
