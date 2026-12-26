/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG
import TrackerTheorems.VCG.Examples.Gcd

/-!
# `gcd` on the frame that may call the environment's heap

`Examples/ReachGcd.lean`'s proof on `FrB true`: the entry by
`reach_vcg_entryH` (`c_rule`), then the same `c_vcg`, `c_loop` and
`c_enter`, every rule generic in the frame's mode; the return gives
`KeepsH` of the caller's memory (`FrB.ret`). A regression test that the
statement rules and the tactics run on the heap mode's frame.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Gcdkr
  TrackerTheorems.Run

theorem gcdReachH {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) (x y : Nat) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) (m : Mem) (log : List Event) (stk : List Frame) (hok : MemOK m) (hK : ∀ b, K b → b < m.next)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = gDecl → KeepsH m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      I (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log) →
      Reach (openLTS L E) I W Q (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log))
    (hI : I (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log)) :
    Reach (openLTS L E) I W Q
      (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log) := by
  obtain ⟨p, hp⟩ := gcdB.eq
  rw [hp] at hI ⊢
  c_rule reach_vcg_entryH (u := u) (hok := hok)
  c_vcg
  c_loop (fun (a : Nat × Nat) A M => SameFn (gAct u m.next) A ∧ FrB true L m A (gS m.next a.1 a.2) M ∧
    a.1 < 2 ^ 64 ∧ a.2 < 2 ^ 64 ∧ Nat.gcd a.1 a.2 = Nat.gcd x y) (fun a => a.2) (x, y)
  case start => exact ⟨SameFn.refl _, hF, hx, hy, rfl⟩
  case pass =>
    clear hF
    rintro ⟨x', y'⟩ A M ⟨hA, hF, hx', hy', hg⟩ hI ih
    c_enter
    · exact ih (y', x' % y') _ _ ⟨hA.bindFrom _ _, ‹_›, hy', Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx',
        by rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hg⟩ (Nat.mod_lt _ (by omega)) ‹_›
    · subst h
      obtain ⟨hkp, hok'⟩ := hF.ret (k := .seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop)))
        (by simp [Cont.scopes, scopes])
      simp only [Nat.gcd_zero_right] at hg
      exact hg ▸ hk _ _ _ hA.fn (KeepsB.true_iff.mp hkp) hok' (hg ▸ ‹_›)

end VerifiedCC.Logic.VCG.Examples
