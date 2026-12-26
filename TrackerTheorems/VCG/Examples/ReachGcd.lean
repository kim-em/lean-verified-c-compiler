/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG
import TrackerTheorems.VCG.Examples.Gcd

/-!
# `gcd` under a state invariant, by `c_vcg` on `Reach`

`Examples/Gcd.lean`'s proof, for `Reach` on the open semantics under an
invariant `I` kept by the changes of memory that keep the protected
blocks `K`, every protected block below the caller's memory's `next`.
The same tactics run: `c_vcg` applies the Reach rules, `c_loop` cuts with
`reach_vcg_loop`, `c_enter` enters by `reach_while`.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Gcdkr
  TrackerTheorems.Run

theorem gcdReach {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) (x y : Nat) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) (m : Mem) (log : List Event) (stk : List Frame) (hok : MemOK m) (hK : ∀ b, K b → b < m.next)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = gDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      I (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log) →
      Reach (openLTS L E) I W Q (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log))
    (hI : I (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log)) :
    Reach (openLTS L E) I W Q
      (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log) := by
  obtain ⟨p, hp⟩ := gcdB.eq
  rw [hp] at hI ⊢
  c_vcg
  c_loop (fun (a : Nat × Nat) A M => SameFn (gAct u m.next) A ∧ Fr L m A (gS m.next a.1 a.2) M ∧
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
      exact hg ▸ hk _ _ _ hA.fn hkp hok' (hg ▸ ‹_›)

/-- The same proof with an invariant of the trace too (`lg = log`): a
regression test that `c_loop` selects `reach_vcg_loopT` for a four-argument
invariant, the pass and its `ih` taking the trace. -/
theorem gcdReachT {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) (x y : Nat) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) (m : Mem) (log : List Event) (stk : List Frame) (hok : MemOK m) (hK : ∀ b, K b → b < m.next)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = gDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      I (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log) →
      Reach (openLTS L E) I W Q (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log))
    (hI : I (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log)) :
    Reach (openLTS L E) I W Q
      (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log) := by
  obtain ⟨p, hp⟩ := gcdB.eq
  rw [hp] at hI ⊢
  c_vcg
  c_loop (fun (a : Nat × Nat) A M (lg : List Event) => SameFn (gAct u m.next) A ∧ Fr L m A (gS m.next a.1 a.2) M ∧
    a.1 < 2 ^ 64 ∧ a.2 < 2 ^ 64 ∧ Nat.gcd a.1 a.2 = Nat.gcd x y ∧ lg = log) (fun a => a.2) (x, y)
  case start => exact ⟨SameFn.refl _, hF, hx, hy, rfl, rfl⟩
  case pass =>
    clear hF
    rintro ⟨x', y'⟩ A M lg ⟨hA, hF, hx', hy', hg, rfl⟩ hI ih
    c_enter
    · exact ih (y', x' % y') _ _ _ ⟨hA.bindFrom _ _, ‹_›, hy', Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx',
        by rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hg, rfl⟩ (Nat.mod_lt _ (by omega)) ‹_›
    · subst h
      obtain ⟨hkp, hok'⟩ := hF.ret (k := .seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop)))
        (by simp [Cont.scopes, scopes])
      simp only [Nat.gcd_zero_right] at hg
      exact hg ▸ hk _ _ _ hA.fn hkp hok' (hg ▸ ‹_›)

end VerifiedCC.Logic.VCG.Examples
