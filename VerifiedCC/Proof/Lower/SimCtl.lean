/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchCont

/-!
# Step lemmas: control

The steps of the lowered code that leave or end a statement, against
the C semantics' steps, in the terms of `LowK`: `exit` for `break` and
`continue` (`break_step`, `continue_step`), the end of a block's `scope`
(`endBlock_step`), the end of the function body (`stop_step`), and the
end of the body of a `while` (`loopWhile_step`: the lowered code's
`skipBlock`, `skipLoop`, then the C semantics' `nullWhile` to the loop
statement again, which `LowS.while` relates to the lowered loop).

Each lemma takes the target's step from the state the match relation
relates to the C state, and gives the target's resulting state, the C
step (or steps) and the match of the results. Activations, frames and
memory are unchanged, or changed the same way (`Mem.freeAll` of the same
blocks).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

variable {us : List Lc.Unit} {E : C.EnvSpec} {log log' : List C.Event} {L : C.Linked}

/-- `break`: the lowered `exit d` and the C `break` leave the same
blocks; the results match as the end of a statement. -/
theorem break_step {X : SCtx} {k : C.Cont} {K : Lc.Cont} {d : Nat} (hd : X.brk = some d)
    (hk : LowK X k (kflat K).1 (kflat K).2) {a : C.Act} {stk : List C.Frame} {a' : Lc.Act}
    {stk' : List Lc.Frame} {m : C.Mem} {l t} (h : Lc.Step us E log (.stmt (.exit d) K a' stk' m) l t) :
    l = none ∧ ∃ bs k' K' X', t = .stmt .skip K' a' stk' (m.freeAll bs) ∧
      C.Step L E log' (.stmt .break k a stk m) none (.stmt .null k' a stk (m.freeAll bs)) ∧
      LowK X' k' (kflat K').1 (kflat K').2 ∧ X'.E = X.E ∧ X'.vars = X.vars := by
  obtain ⟨bs, k', K', X', h₁, h₂, h₃⟩ := lowK_break hk hd
  cases h with
  | exit he =>
    rw [exitOut_kflat, h₂] at he; cases he
    exact ⟨rfl, bs, k', K', X', rfl, .breakS h₁, h₃⟩

/-- `continue`: the lowered `exit d` and the C `continue` leave the same
blocks. The C result is the end of the loop's body, which matches the
lowered code at the end of the `block` around the body, one
`skipBlock` before the target's result. -/
theorem continue_step {X : SCtx} {k : C.Cont} {K : Lc.Cont} {d : Nat} (hd : X.cont = some d)
    (hk : LowK X k (kflat K).1 (kflat K).2) {a : C.Act} {stk : List C.Frame} {a' : Lc.Act}
    {stk' : List Lc.Frame} {m : C.Mem} {l t} (h : Lc.Step us E log (.stmt (.exit d) K a' stk' m) l t) :
    l = none ∧ ∃ bs k' K' X', t = .stmt .skip K' a' stk' (m.freeAll bs) ∧
      C.Step L E log' (.stmt .continue k a stk m) none (.stmt .null k' a stk (m.freeAll bs)) ∧
      LowK X' k' [] (.block K') ∧ LoopK k' ∧ X'.E = X.E ∧ X'.vars = X.vars := by
  obtain ⟨bs, k', K', X', h₁, h₂, h₃⟩ := lowK_continue hk hd
  cases h with
  | exit he =>
    rw [exitOut_kflat, h₂] at he; cases he
    exact ⟨rfl, bs, k', K', X', rfl, .continueS h₁, h₃⟩

/-- The end of a block: the lowered `scope` and the C block free the
same blocks. -/
theorem endBlock_step {X : SCtx} {bs : List Spike.BlockId} {k : C.Cont} {K : Lc.Cont}
    (hk : LowK X (.endBlock bs k) [] (.scope bs K)) {a : C.Act} {stk : List C.Frame} {a' : Lc.Act}
    {stk' : List Lc.Frame} {m : C.Mem} {l t} (h : Lc.Step us E log (.stmt .skip (.scope bs K) a' stk' m) l t) :
    l = none ∧ t = .stmt .skip K a' stk' (m.freeAll bs) ∧
      C.Step L E log' (.stmt .null (.endBlock bs k) a stk m) none (.stmt .null k a stk (m.freeAll bs)) ∧
      LowK X k (kflat K).1 (kflat K).2 := by
  cases h
  cases hk with
  | endBlock hk => exact ⟨rfl, rfl, .nullEnd, hk⟩

/-- The end of the function body returns no value, in both. -/
theorem stop_step {a : C.Act} {stk : List C.Frame} {a' : Lc.Act} {stk' : List Lc.Frame} {m : C.Mem} {l t}
    (h : Lc.Step us E log (.stmt .skip .stop a' stk' m) l t) :
    l = none ∧ t = .ret .void .stop a' stk' m ∧
      C.Step L E log' (.stmt .null .stop a stk m) none (.ret .void .stop a stk m) := by
  cases h
  exact ⟨rfl, rfl, .nullStop⟩

/-- The end of the body of `while (c) body`: the lowered code leaves the
`block` around the body (a stuttering step) and starts the next
iteration of its `loop`; the C semantics runs the `while` statement
again, which is lowered to that `loop`. -/
theorem loopWhile_skipBlock {X : SCtx} {c : Ast.Expr} {body : Stmt} {k : C.Cont} {B : Lc.Cont}
    (hk : LowK X (.loopWhile c body k) [] B) {a' : Lc.Act} {stk' : List Lc.Frame} {m : C.Mem} {l t}
    (h : Lc.Step us E log (.stmt .skip B a' stk' m) l t) :
    l = none ∧ ∃ K₀ L' K, B = .block K₀ ∧ kflat K₀ = ([], .loop L' K) ∧ t = .stmt .skip K₀ a' stk' m ∧
      meas .skip K₀ < meas .skip B := by
  cases hk with
  | loopWhile _ _ _ hK₀ =>
    cases h
    exact ⟨rfl, _, _, _, rfl, hK₀, rfl, meas_skipBlock _⟩

theorem loopWhile_step {X : SCtx} {c : Ast.Expr} {body : Stmt} {k : C.Cont} {L' : St} {K : Lc.Cont}
    {K₀ : Lc.Cont} (hk : LowK X (.loopWhile c body k) [] (.block K₀)) (hK₀ : kflat K₀ = ([], .loop L' K)) {a : C.Act} {stk : List C.Frame}
    {a' : Lc.Act} {stk' : List Lc.Frame} {m : C.Mem} {l t}
    (h : Lc.Step us E log (.stmt .skip (.loop L' K) a' stk' m) l t) :
    l = none ∧ t = .stmt (.loop L') K a' stk' m ∧
      C.Step L E log' (.stmt .null (.loopWhile c body k) a stk m) none (.stmt (.while c body) k a stk m) ∧
      ∃ X₀ n n', LowS X₀ (.while c body) n (.loop L') n' ∧ LowK X₀ k (kflat K).1 (kflat K).2 := by
  cases hk with
  | loopWhile hk ht hb hK₁ =>
    rw [hK₀] at hK₁; cases hK₁
    cases h
    exact ⟨rfl, rfl, .nullWhile, _, _, _, .while ht hb, hk⟩

end VerifiedCC.Proof.Lower
