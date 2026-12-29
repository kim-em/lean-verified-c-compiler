/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed

/-!
# The typing at `mem` admits what it admits without

`Typed.checkAt` at `mem := true` types every program it types at
`mem := false`: the flag only adds the memory statements (`Typed.memStmt`)
at expression-statement position, as an alternative when `vla := false`.

Owner: Quake Q5 PR C2-low-1b-iii-B.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

/-- **A statement typed without `mem` is typed with it.** -/
theorem stmt_mem (X : Typed.Ctx) (ret : QualType) :
    ∀ s fl vl vo atom bf, Typed.stmt X ret s fl vl vo atom bf false = true → Typed.stmt X ret s fl vl vo atom bf true = true := by
  intro s fl vl vo atom bf
  apply Typed.stmt.induct X
    (motive1 := fun s fl vl vo atom bf _ =>
      Typed.stmt X ret s fl vl vo atom bf false = true → Typed.stmt X ret s fl vl vo atom bf true = true)
    (motive2 := fun ss fl vl vo atom bf _ =>
      Typed.stmts X ret ss fl vl vo atom bf false = true → Typed.stmts X ret ss fl vl vo atom bf true = true)
    (motive3 := fun ss fl vl vo atom bf _ =>
      Typed.stmtList X ret ss fl vl vo atom bf false = true → Typed.stmtList X ret ss fl vl vo atom bf true = true)
  case mem => exact false
  all_goals (intros; try simp_all [Typed.stmt, Typed.stmts, Typed.stmtList])
  all_goals first
    | (rename_i h; exact h.2)
    | (rename_i ha; unfold Typed.stmt at ha ⊢; exact ha)
    | (rename_i ih ha; unfold Typed.stmt at ha ⊢; simp only [Bool.and_eq_true] at ha ⊢; exact ⟨ha.1, ih ha.2⟩)
    | (rename_i ha; revert ha; split <;> simp_all)

/-- **A definition typed without `mem` is typed with it** (`stmt_mem`). -/
theorem func_mem {T : LeanCFrontend.Target} {P : Program} {f : FunctionDecl} {b : FunctionBody} {fl vl vo atom bf : Bool}
    (h : Typed.func T P f b fl vl vo atom bf false = true) : Typed.func T P f b fl vl vo atom bf true = true := by
  cases fl <;> cases vl
  all_goals
    first
    | exact h
    | (unfold Typed.func at h ⊢
       simp only [Bool.and_eq_true] at h ⊢
       exact ⟨⟨⟨⟨h.1.1.1.1, stmt_mem _ _ _ _ _ _ _ _ h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩)

/-- **A unit typed without `mem` is typed with it** (`func_mem`). -/
theorem checkAt_mem {fl : Bool} {p : Program} {vl vo atom bf : Bool}
    (h : Typed.checkAt fl p vl vo atom bf false = true) : ∀ mem, Typed.checkAt fl p vl vo atom bf mem = true
  | false => h
  | true => by
    unfold Typed.checkAt at h ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, fun f hf => ?_⟩, h.2⟩
    have := h.1.2 f hf
    revert this
    split
    · exact func_mem
    · exact id

end VerifiedCC.Proof.Lower
