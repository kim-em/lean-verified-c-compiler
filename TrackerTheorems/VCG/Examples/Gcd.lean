/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.Gcdkr.Gcd

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Gcdkr

c_body gcdB := gBody.body

/-- The parameters' scope. -/
abbrev gS (b : BlockId) (x y : Nat) : List Scope :=
  [⟨b, 2, [⟨"a", b, .int 8 false 8, .int x⟩, ⟨"b", b + 1, .int 8 false 8, .int y⟩]⟩]

theorem gcdSpecV {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux) : GcdSpec L E u := by
  intro Q x y hx hy m log stk hok hk
  obtain ⟨p, hp⟩ := gcdB.eq
  rw [hp]
  c_vcg
  c_loop (fun (a : Nat × Nat) A M => SameFn (gAct u m.next) A ∧ Fr L m A (gS m.next a.1 a.2) M ∧
    a.1 < 2 ^ 64 ∧ a.2 < 2 ^ 64 ∧ Nat.gcd a.1 a.2 = Nat.gcd x y) (fun a => a.2) (x, y)
  case start => exact ⟨SameFn.refl _, hF, hx, hy, rfl⟩
  case pass =>
    clear hF
    rintro ⟨x', y'⟩ A M ⟨hA, hF, hx', hy', hg⟩ ih
    c_enter
    · exact ih (y', x' % y') _ _ ⟨hA.bindFrom _ _, ‹_›, hy', Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx',
        by rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hg⟩ (Nat.mod_lt _ (by omega))
    · subst h
      obtain ⟨hkp, hok'⟩ := hF.ret (k := .seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop)))
        (by simp [Cont.scopes, scopes])
      simp only [Nat.gcd_zero_right] at hg
      exact hg ▸ hk _ _ _ hA.fn hkp hok'

end VerifiedCC.Logic.VCG.Examples
