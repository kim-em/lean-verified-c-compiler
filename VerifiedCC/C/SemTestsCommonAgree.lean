/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCommon
import VerifiedCC.C.ObjDefs

/-!
# Which common definition is kept does not matter

The units of VerifiedCC/C/SemTestsCommon.lean with two common `int c;`:
the definition `Linked.objDefs` does not keep would give the same
startup block (`Linked.commonDefs_agree`). A separate file, as
SemTestsCommon.lean must not import VerifiedCC/C/ObjDefs.lean.
-/

namespace VerifiedCC.C.SemTestsCommonAgree

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTestsCommon

/-- **The kept definition does not matter**: the two common definitions
have one alignment, one size (4), the same initial bytes (zeros) and the
same volatile bytes (none), so the block `InitBlock.objUnit` makes of
the kept one is the one it would make of the other. -/
theorem common_choice_irrelevant :
    (0, gc).2.align = (1, gc).2.align ∧ ∃ n, n = 4 ∧
      initBytes LC2 0 gc n = some (List.replicate n (.int 0)) ∧
      initBytes LC2 1 gc n = some (List.replicate n (.int 0)) ∧
      volRanges LC2.target (LC2.comps 0) (LC2.enums 0) n gc.type = volRanges LC2.target (LC2.comps 1) (LC2.enums 1) n gc.type := by
  obtain ⟨-, -, hal, n, hn, -, hb, hb', hv⟩ := Linked.commonDefs_agree common_wf
    (by rw [common_syms]; exact List.mem_singleton_self _)
    (d := (0, gc)) (d' := (1, gc)) (by rw [common_decls]; simp) (by rw [common_decls]; simp) rfl rfl
  have h4 : objSize LC2.target (LC2.comps 0) (LC2.enums 0) gc.type.ty = some 4 := by decide
  rw [h4] at hn; cases hn
  exact ⟨hal, 4, rfl, hb, hb', hv⟩

end VerifiedCC.C.SemTestsCommonAgree
