/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.Typed1

/-!
# The conjuncts of `Typed1.check`, by name

Named accessors of `Typed1`'s conjuncts, for the proofs, so that a new
conjunct does not move every proof's projections. They are in their own
module, apart from the trusted check, so that a mutation of the check
(scripts/mutation_check.py) is not caught here, before its named test.
-/

namespace VerifiedCC.Frontend

section
open CFrontend CFrontend.Ast
variable {p : Program}

theorem Typed1.defsNodup (h : Typed1 p) :
    (p.functions.toList.filterMap fun f => if f.body.isSome then some f.symbol else none).Nodup := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.1
theorem Typed1.funcsNodup (h : Typed1 p) : (p.functions.toList.map (·.symbol)).Nodup := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1.2
theorem Typed1.globalSize (h : Typed1 p) :
    ∀ g ∈ p.globals.toList, (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true →
      (C.sizeOf Target.x86_64_linux g.type.ty).any (0 < ·) = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact fun g hg hk => h.1.1.1.2 g ⟨hg, hk⟩
theorem Typed1.funcs (h : Typed1 p) : ∀ f ∈ p.functions.toList, (match f.body with
    | some b => Typed1.func Target.x86_64_linux p f b
    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped) = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.1.2
theorem Typed1.usedDecls (h : Typed1 p) : Typed1.usedDeclsOk p = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true] at h; exact h.1.2
theorem Typed1.aligns (h : Typed1 p) : Typed1.alignPow2 p = true := by
  simp only [Typed1, Typed1.check, Bool.and_eq_true] at h; exact h.2
end

end VerifiedCC.Frontend
