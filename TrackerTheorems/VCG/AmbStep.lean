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
open TrackerTheorems.Run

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

/-! ### A return with no frames ends the derivation -/

/-- The states a return with no frames goes to: the environment's,
refused, undefined, or the environment's violation. -/
def RetEnd (s : State) : Prop :=
  (∃ m, s = .wait [] m) ∨ s = .refused ∨ s = .wrong ∨ s = .envWrong

theorem retEnd_of_step {L : Linked} {E : EnvSpec} {log : List Event} {v : Val} {k : Cont} {a : Act} {m : Mem}
    {l : Option Event} {s' : State} (h : Step L E log (.ret v k a [] m) l s') : RetEnd s' := by
  cases h <;> first
    | exact .inl ⟨_, rfl⟩
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr rfl))

/-- No derivation goes on from where a return with no frames goes, when
the derivation waits nowhere and ends only at returns. -/
theorem not_reach_retEnd {L : Linked} {E : EnvSpec} {I Q : State × List Event → Prop}
    (hQ : ∀ c, Q c → ∃ v k a stk m, c.1 = .ret v k a stk m) {c : State × List Event} (he : RetEnd c.1)
    (h : Reach (openLTS L E) I (fun _ => False) Q c) : False := by
  cases h with
  | done hq =>
    obtain ⟨v, k, a, stk, m, hc⟩ := hQ _ hq
    rcases he with ⟨m', he⟩ | he | he | he <;> rw [hc] at he <;> cases he
  | wait hw => exact hw
  | step _ hu hf hb _ hfl =>
    obtain ⟨c₁, c₂⟩ := c
    rcases he with ⟨m', he⟩ | he | he | he <;> simp only at he <;> subst he
    · exact hf trivial
    · exact hfl trivial
    · exact hu trivial
    · exact hb trivial

/-- **A view at a return with no frames has no derivation that steps**:
every successor ends the run. -/
theorem ret_nil_no_step {L : Linked} {E : EnvSpec} {I Q : State × List Event → Prop}
    (hQ : ∀ c, Q c → ∃ v k a stk m, c.1 = .ret v k a stk m) {v : Val} {k : Cont} {a : Act} {m : Mem}
    {log : List Event}
    (hall : ∀ l c', (openLTS L E).step (.ret v k a [] m, log) l c' → Reach (openLTS L E) I (fun _ => False) Q c')
    {l : Option Event} {c' : State × List Event} (hs : (openLTS L E).step (.ret v k a [] m, log) l c') : False :=
  not_reach_retEnd hQ (retEnd_of_step hs.1) (hall l c' hs)

/-! ### States of the fragment -/

/-- A statement continuation of the fragment. -/
def ContOK : Cont → Bool
  | .stop => true
  | .seq rest k => sfragList rest && ContOK k
  | .endBlock _ k => ContOK k
  | .loopWhile c body k => ExprOK c && sfragOK body && ContOK k
  | .loopDo body c k => sfragOK body && ExprOK c && ContOK k
  | .loopFor c st body _ k => OptOK c && OptOK st && sfragOK body && ContOK k
  | .initRest _ _ steps k => steps.all InitOK && ContOK k
  | _ => false

/-- An expression continuation of the fragment. -/
def ECOK : ExprCont → Bool
  | .discard | .ret | .init .. => true
  | .ite t e => sfragOK t && sfragOK e
  | .whileCond c body => ExprOK c && sfragOK body
  | .doCond body c => sfragOK body && ExprOK c
  | .forCond c st body _ | .forStep c st body _ => OptOK c && OptOK st && sfragOK body
  | .tmps _ c => ECOK c
  | _ => false

/-- A state of the fragment. -/
def SFragS : State → Prop
  | .stmt s k _ _ _ => sfragOK s = true ∧ ContOK k = true
  | .expr e c k _ _ _ => rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true
  | .ret _ k _ _ _ => ContOK k = true
  | _ => True

end VerifiedCC.Logic.VCG
