/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbState

/-!
# The statement-level simulation of a real state by its view

Evaluation positions (`Plug`) of related expressions are related, and a
redex's step plugs back into related expressions.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {K : List Nat} {M M' : Mem}

theorem ERels.get {ks ksv : List RExpr} (h : ERels K M ks ksv) :
    ∀ {i : Nat} {k : RExpr}, ks[i]? = some k → ∃ kv, ksv[i]? = some kv ∧ ERel K M k kv := by
  intro i k hk
  induction ks generalizing ksv i with
  | nil => simp at hk
  | cons e es ih =>
    cases h with
    | cons he hs =>
      cases i with
      | zero => simp at hk; subst hk; exact ⟨_, rfl, he⟩
      | succ i => exact ih hs (by simpa using hk)

theorem ERels.length {ks ksv : List RExpr} (h : ERels K M ks ksv) : ksv.length = ks.length := by
  induction ks generalizing ksv with
  | nil => cases h; rfl
  | cons e es ih => cases h with | cons _ hs => simp [ih hs]

theorem ERels.set (hk : PKeep K M M') {ks ksv : List RExpr} (h : ERels K M ks ksv) {k kv : RExpr}
    (he : ERel K M' k kv) : ∀ i, ERels K M' (ks.set i k) (ksv.set i kv) := by
  induction ks generalizing ksv with
  | nil => intro i; cases h; exact .nil
  | cons e es ih =>
    cases h with
    | cons he' hs =>
      intro i
      cases i with
      | zero => exact .cons he (hs.pkeep hk)
      | succ i => exact .cons (he'.pkeep hk) (ih hs i)

/-- **An evaluation position of related expressions** (`Plug`): the view's
redex there is related, and a related step's result plugs back into
related expressions. -/
theorem ERel.plug {e r r' e' : RExpr} (hp : Plug e r r' e') :
    ∀ {ev}, ERel K M e ev → ∃ rv, ERel K M r rv ∧
      ∀ {M' rv'}, PKeep K M M' → ERel K M' r' rv' → ∃ ev', Plug ev rv rv' ev' ∧ ERel K M' e' ev' := by
  induction hp with
  | here => intro ev h; exact ⟨ev, h, fun _ h' => ⟨_, .here, h'⟩⟩
  | @kid n ty kids i k r r' k' hi _ ih =>
    intro ev h
    cases h with
    | op _ _ hs =>
      obtain ⟨kv, hkv, hk⟩ := hs.get hi
      obtain ⟨rv, hr, hback⟩ := ih hk
      refine ⟨rv, hr, fun hM h' => ?_⟩
      obtain ⟨kv', hp', hk'⟩ := hback hM h'
      exact ⟨_, .kid hkv hp', .op n ty (hs.set hM hk' i)⟩
  | @seqd n ty fp e r r' e' _ ih =>
    intro ev h
    cases h with
    | seqd _ _ _ he =>
      obtain ⟨rv, hr, hback⟩ := ih he
      refine ⟨rv, hr, fun hM h' => ?_⟩
      obtain ⟨ev', hp', he'⟩ := hback hM h'
      exact ⟨_, .seqd hp', .seqd n ty fp he'⟩
  | @pend st e r r' e' _ ih =>
    intro ev h
    cases h with
    | pend hs he =>
      obtain ⟨rv, hr, hback⟩ := ih he
      refine ⟨rv, hr, fun hM h' => ?_⟩
      obtain ⟨ev', hp', he'⟩ := hback hM h'
      exact ⟨_, .pend hp', .pend (hs.pkeep hM) he'⟩

end

end VerifiedCC.Logic.VCG
