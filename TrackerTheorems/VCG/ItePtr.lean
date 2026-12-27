/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachPtrStmt
import TrackerTheorems.VCG.FrameObs
import TrackerTheorems.VCG.HeapPtr

/-!
# `if (p)`: a bare pointer as the whole condition

`if (p) t else e` with `p` a pure pointer expression (`ptrVal`): the
condition evaluates silently to its pointer `q` (`reach_ptr`), and the
`if` takes the branch `truth` gives it, `Mem.ptrTruth` of `Mem.norm q`
(C17 6.8.4.1p2: the branch is taken if the condition compares unequal to
0). This closes the `if` half of #1154 (`condVal` keeps no bare pointer;
`while (p)` and `for (…; p; …)` are still open).

* `truth_null`: the null pointer (`.addr 0`) is false.
* `truth_blk`: a pointer into a live block is true.
* `truth_heapPtr`: a pointer to the start of a live block `b`
  (`HeapPtr`: the block pointer as memory reads it, or `malloc`'s
  ambiguity `.amb b₁ b i` with no recorded choice) is true, whether or
  not the lower candidate `b₁` is live: `Mem.norm` gives the ambiguity
  itself, or `b`'s block pointer, and `Mem.ptrTruth` asks only the upper
  candidate's liveness.
* `reach_itePtr`, `reach_vcg_itePtr`: the rule, bare and over the frame
  (which the evaluation leaves as it is).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The truth of a pointer -/

theorem truth_null (m : Mem) : truth m (.ptr (.addr 0)) = some false := by
  simp [truth, Mem.norm, Mem.ptrTruth]

theorem truth_blk {m : Mem} {b : BlockId} {o : Nat} {s : PtrSub} (h : m.isAlive b) :
    truth m (.ptr (.blk b o s)) = some true := by
  simp [truth, Mem.norm, Mem.ptrTruth, aliveB_iff.mpr h]

/-- **A pointer to the start of a live block is true** (module
documentation). -/
theorem truth_heapPtr {m : Mem} {q : Ptr} {b : BlockId} (hq : HeapPtr m q b) (hb : m.isAlive b) :
    truth m (.ptr q) = some true := by
  rcases hq with hn | ⟨-, b₁, i, -, rfl, hc⟩
  · simp only [truth]; rw [hn]; simp [Mem.ptrTruth, aliveB_iff.mpr hb]
  · simp only [truth, Mem.norm, hc, aliveB_iff.mpr hb, ite_true]
    split <;> simp [Mem.ptrTruth, aliveB_iff.mpr hb]

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

theorem only_iteVal {m : Mem} {v : Val} {b : Bool} (h : truth m v = some b) {fp t e k a stk} :
    Only L E log (.expr (.val v fp) (.ite t e) k a stk m) (.stmt (if b then t else e) k a stk m) := by
  refine ⟨.iteV h, ?_⟩
  intro l s hs
  cases hs
  all_goals first | (exfalso; val_generic) | skip
  rename_i b' hb
  rw [h] at hb; cases hb
  exact ⟨rfl, rfl⟩

/-- **`if (p) t else e`** of a pure pointer expression `p` of pointer `q`,
`truth` giving `b`: the branch `b` picks, in the same memory. -/
theorem reach_itePtr (hIK : IKeep I K) {c : Ast.Expr} {t e : Stmt} {k a stk m} {q : Ptr} {b : Bool}
    (hv : ptrVal ⟨L, a⟩ m c = some q) (htr : truth m (.ptr q) = some b) (hI : I (.stmt (.ite c t e) k a stk m, log))
    (h : I (.stmt (if b then t else e) k a stk m, log) →
      Reach (openLTS L E) I W Q (.stmt (if b then t else e) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k a stk m, log) := by
  refine Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_ptr hIK notAsm_ite (by simp [hv]) hI₀ ?_
  rintro _ ⟨q', fp, hq', -, rfl⟩ hI₁
  rw [hv] at hq'; cases hq'
  exact Only.reachSame hIK (only_iteVal htr) rfl rfl hI₁ h

/-- **`if (p) t else e` over the frame** (`reach_itePtr`): the frame and
the protected blocks' bound hold in the branch. -/
theorem reach_vcg_itePtr {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont}
    {stk : List Frame} (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {t e : Stmt} {q : Ptr} {b : Bool}
    (hv : ptrVal ⟨L, A⟩ M c = some q) (htr : truth M (.ptr q) = some b) (hI : I (.stmt (.ite c t e) k A stk M, log))
    (h : FrB heap L m₀ A S M → I (.stmt (if b then t else e) k A stk M, log) →
      Reach (openLTS L E) I W Q (.stmt (if b then t else e) k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k A stk M, log) :=
  reach_itePtr hIK hv htr hI (h hF)

end

end VerifiedCC.Logic.VCG
