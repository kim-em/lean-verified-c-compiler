/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Statements
import TrackerTheorems.Env
import TrackerTheorems.Run
import VerifiedCC.Proof.CallSpec.TopLevel

/-!
# From the derivations' environment to the world's

The programs' derivations are proved in `Common.env A` (`TrackerTheorems/Env.lean`),
whose contracts and image area are those of the world `{}`'s environment
`envOf {} S syms A` (`envOf_eq`): the two differ only in the top-level
caller. The C semantics reads the top-level caller only while nothing is
pending (`VerifiedCC.Proof.CallSpec.step_tl_of_ne`), so a derivation
whose waiting states are never at the top level is one in either
(`Reach.tl`). And an external call the semantics can make (`ExtCallAt`)
is a step labelled with its function's name (`ExtCallAt.step`).
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run TrackerTheorems.Common
  VerifiedCC.Proof.CallSpec

theorem ofName?_name_eq {f : String} {fn : LibFn} (h : LibFn.ofName? f = some fn) : fn.name = f := by
  have := List.find?_some h
  simpa using this

/-- The world `{}`'s contracts are `env`'s. -/
theorem envOf_contract (S : Linked) (syms : String → Nat) (A : Nat → Prop) (f : String) :
    (envOf {} S syms A).contract f = (env A).contract f := by
  simp only [envOf, env]
  by_cases hf : f = "putchar"
  · subst hf; rfl
  · simp only [hf, ↓reduceIte]
    cases h : LibFn.ofName? f with
    | none => rfl
    | some fn =>
      have hn := ofName?_name_eq h
      have hne : fn ≠ .putchar := fun e => hf (by rw [← hn, e]; rfl)
      simp only [Option.bind_some, LibFn.contract?]
      split
      · rename_i hm
        simp only [List.mem_singleton] at hm
        exact absurd hm hne
      · rfl

/-- **The world `{}`'s environment is `env A` with the address-fixed
top-level caller.** -/
theorem envOf_eq (S : Linked) (syms : String → Nat) (A : Nat → Prop) :
    envOf {} S syms A = envWith (env A).contract (env A).asm A (Libc.hostedTopAt (syms "main")) := by
  have : (envOf {} S syms A).contract = (env A).contract := funext (envOf_contract S syms A)
  rw [← this]; rfl

theorem env_eq (A : Nat → Prop) : env A = envWith (env A).contract (env A).asm A Libc.hostedTop := rfl

section
variable {L : Linked} {c : String → Contract} {a : LeanCFrontend.Ast.AsmInfo → AsmContract} {i : Nat → Prop}
  {t₁ t₂ : List Event → SharedView → SharedView → Event → Prop}

/-- **A derivation whose waiting states are not at the top level is one
for every top-level caller.** -/
theorem Reach.tl {I W Q : State × List Event → Prop} (hW : ∀ s, W s → ∀ m, s.1 ≠ .wait [] m)
    {s : State × List Event} (h : Reach (openLTS L (envWith c a i t₁)) I W Q s) :
    Reach (openLTS L (envWith c a i t₂)) I W Q s := by
  induction h with
  | done hq => exact .done hq
  | @wait s hw hi hu _ ih =>
    exact .wait hw hi hu fun l s' hs hn he =>
      ih l s' ⟨step_tl_of_ne (fun m hm => hW s hw m hm) hs.1, hs.2⟩ hn he
  | @step s hi hu hf he ht hfl hex _ ih =>
    have hne : ∀ m, s.1 ≠ .wait [] m := fun m hm => hf (by
      rcases s with ⟨s, lg⟩; simp only at hm; subst hm; simp [openLTS])
    obtain ⟨l, s', hs⟩ := hex
    exact .step hi hu hf he ht hfl ⟨l, s', step_tl_of_ne hne hs.1, hs.2⟩ fun l s' hs =>
      ih l s' ⟨step_tl_of_ne hne hs.1, hs.2⟩

end

/-- **An external call is a step**, labelled with the function's name
(with any layout witness: `0`). -/
theorem ExtCallAt.step {L : Linked} {E : EnvSpec} {c : State × List Event} {cs : CallSite}
    (h : ExtCallAt L E c cs) :
    ∃ abis stk m, (openLTS L E).step c (some (.extCall cs.sym abis 0)) (.wait stk m, c.2 ++ [.extCall cs.sym abis 0]) := by
  cases h with
  | mk hconf hrmw hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm =>
    exact ⟨_, _, _, .call hconf (.external hp hv hnc hn hb hal hk hx hna hva hpre hta hlen hxc hrs hrm (sp := 0)) hrmw, rfl⟩

end TrackerTheorems.Top
