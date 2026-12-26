/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Spec

/-!
# Recursion by a measure

The specifications of a family of functions `i : ι` (unit `u i`'s
function `d i` with body `b i`), which may call each other and
themselves, all hold if each holds of the calls whose measure `μ i args m`
is a given `n`, assuming every member's specification of the calls of
smaller measure (`SilentSpec.rec`, `OpenSpec.rec`). The call rules
(`TrackerTheorems/VCG/CallStmt.lean`, `CallAsg.lean`) take a callee's
specification as a hypothesis, so a recursive call is proved with the
hypothesis of smaller measure; mutual recursion is a family with more than
one member (nauty's `firstpathnode0` and `othernode0`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {ι : Sort _} {u : ι → Nat} {d : ι → FunctionDecl} {b : ι → FunctionBody}

/-- **Silent specifications by a measure** (module documentation). -/
theorem SilentSpec.rec {Pre : ι → List Val → Mem → Prop} {Post : ι → List Val → Mem → Val → Mem → Prop}
    (μ : ι → List Val → Mem → Nat)
    (h : ∀ i n, (∀ j, SilentSpec L E (u j) (d j) (b j) (fun args m => Pre j args m ∧ μ j args m < n) (Post j)) →
      SilentSpec L E (u i) (d i) (b i) (fun args m => Pre i args m ∧ μ i args m = n) (Post i)) :
    ∀ i, SilentSpec L E (u i) (d i) (b i) (Pre i) (Post i) := by
  have key : ∀ n i, SilentSpec L E (u i) (d i) (b i) (fun args m => Pre i args m ∧ μ i args m < n) (Post i) := by
    intro n
    induction n with
    | zero => intro i log Q m stk args _ hp; exact absurd hp.2 (Nat.not_lt_zero _)
    | succ n ih =>
      intro i log Q m stk args hm hp hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp.2 with hlt | heq
      · exact ih i log Q m stk args hm ⟨hp.1, hlt⟩ hk
      · exact h i n ih log Q m stk args hm ⟨hp.1, heq⟩ hk
  intro i log Q m stk args hm hp hk
  exact key (μ i args m + 1) i log Q m stk args hm ⟨hp, Nat.lt_succ_self _⟩ hk

/-- **Open specifications by a measure** (module documentation), the
measure also of the trace. -/
theorem OpenSpec.rec {I W : State × List Event → Prop}
    {Pre : ι → List Event → List Val → Mem → Prop}
    {Post : ι → List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (μ : ι → List Event → List Val → Mem → Nat)
    (h : ∀ i n, (∀ j, OpenSpec L E I W (u j) (d j) (b j) (fun log args m => Pre j log args m ∧ μ j log args m < n)
        (Post j)) →
      OpenSpec L E I W (u i) (d i) (b i) (fun log args m => Pre i log args m ∧ μ i log args m = n) (Post i)) :
    ∀ i, OpenSpec L E I W (u i) (d i) (b i) (Pre i) (Post i) := by
  have key : ∀ n i, OpenSpec L E I W (u i) (d i) (b i) (fun log args m => Pre i log args m ∧ μ i log args m < n)
      (Post i) := by
    intro n
    induction n with
    | zero => intro i log Q m stk args _ _ _ hp; exact absurd hp.2 (Nat.not_lt_zero _)
    | succ n ih =>
      intro i log Q m stk args hs hI hm hp hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp.2 with hlt | heq
      · exact ih i log Q m stk args hs hI hm ⟨hp.1, hlt⟩ hk
      · exact h i n ih log Q m stk args hs hI hm ⟨hp.1, heq⟩ hk
  intro i log Q m stk args hs hI hm hp hk
  exact key (μ i log args m + 1) i log Q m stk args hs hI hm ⟨hp, Nat.lt_succ_self _⟩ hk
end

end VerifiedCC.Logic.VCG
