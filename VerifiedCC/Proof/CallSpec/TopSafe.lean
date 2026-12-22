/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CallSpec.Nest

/-!
# Safety at the top level from the entries' total correctness (#240 S2)

`top_safe`: an execution of the open semantics from a waiting state with
the empty stack reaches no undefined behaviour if every call in that the
contract permits at a reachable top-level waiting state (empty stack)
has a total-correctness proof (`CallInTotal`), and no step to undefined
behaviour reachable from the start is the environment's placement
fallback (`EnvPlaceStep`).

Between calls in, a top-level waiting state steps only to a call in, to
a terminated state or to `.envWrong` (`top_step`); undefined behaviour
there is the environment's placement fallback (or a call in whose
parameters cannot be placed, which `CallInTotal.safe` excludes).
Inside a call, `CallInTotal.safe` classifies every step to undefined
behaviour before the matching return (`invDepth_none_split`: the first
`retOut` at relative depth zero) as the placement fallback, which the
second premise excludes. The matching `retOut` itself reaches a waiting
state (`retOut_wait`) with the empty stack (`Nest`, `nest_wait_zero`),
from which the argument repeats on a shorter trace.
-/

namespace VerifiedCC.Proof.CallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

theorem star_snoc_inv {σ ε : Type} {S : LTS σ ε} {a c : σ} {t : List ε} (h : Star S a t c) :
    (a = c ∧ t = []) ∨ ∃ t₁ b l, Star S a t₁ b ∧ S.step b l c ∧ t = t₁ ++ l.toList := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @step a b c l tr hs _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨t₁, b', l', h₁, h₂, rfl⟩
    · exact ⟨[], a, l, .refl _, hs, by simp⟩
    · exact ⟨l.toList ++ t₁, b', l', .step hs h₁, h₂, by simp⟩

theorem star_event_split {σ ε : Type} {S : LTS σ ε} {a c : σ} {u v : List ε} {e : ε}
    (h : Star S a (u ++ e :: v) c) : ∃ b₀ b, Star S a u b₀ ∧ S.step b₀ (some e) b ∧ Star S b v c := by
  generalize ht : u ++ e :: v = t at h
  induction h generalizing u with
  | refl => simp at ht
  | @step a b c l tr hs hr ih =>
    cases l with
    | none =>
      obtain ⟨b₀, b', h₁, h₂, h₃⟩ := ih (by simpa using ht)
      exact ⟨b₀, b', by simpa using Star.step hs h₁, h₂, h₃⟩
    | some e' =>
      cases u with
      | nil =>
        simp only [List.nil_append, Option.toList, List.singleton_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        exact ⟨a, b, .refl _, hs, hr⟩
      | cons x u' =>
        simp only [List.cons_append, Option.toList, List.cons.injEq] at ht
        obtain ⟨rfl, ht⟩ := ht
        obtain ⟨b₀, b', h₁, h₂, h₃⟩ := ih ht
        exact ⟨b₀, b', by simpa using Star.step hs h₁, h₂, h₃⟩

variable {L : Linked} {E : EnvSpec}

/-- The open semantics' configuration records the trace. -/
theorem star_log {c c' : State × List Event} {t : List Event} (h : Star (openLTS L E) c t c') : c'.2 = c.2 ++ t := by
  induction h with
  | refl => simp
  | step hs _ ih => rw [ih, hs.2, List.append_assoc]

/-- A terminated state, or undefined behaviour, has no step. -/
theorem star_stop {c c' : State × List Event} {t : List Event} (h : Star (openLTS L E) c t c')
    (hc : c.1 = .halted ∨ c.1 = .envWrong ∨ c.1 = .trapped ∨ c.1 = .wrong) : c'.1 = c.1 := by
  cases h with
  | refl => rfl
  | step hs _ =>
    exfalso
    have h1 := hs.1
    rcases hc with hc | hc | hc | hc <;> (rw [hc] at h1; cases h1)

/-- **The steps of a top-level waiting state**: a call in that the
contract permits, a termination, the environment's violation, or its
placement fallback. (The `.trapped` disjunct over-approximates: no step
from `.wait []` traps.) -/
theorem top_step {log : List Event} {m : Mem} {l : Option Event} {s' : State} (h : Step L E log (.wait [] m) l s') :
    (∃ fa args ops lo top, l = some (.callIn fa args ops lo top) ∧
      ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ContractOK L E log m₁ [] (.callIn fa args ops lo top)) ∨
    s' = .halted ∨ s' = .envWrong ∨ s' = .trapped ∨ (s' = .wrong ∧ EnvPlaceStep E (.wait [] m, log) l) := by
  cases h
  case callIn => exact .inl ⟨_, _, _, _, _, rfl, _, ‹_›, ‹_›⟩
  case callInVol => exact .inl ⟨_, _, _, _, _, rfl, _, ‹_›, ‹_›⟩
  case callInUB => exact .inl ⟨_, _, _, _, _, rfl, _, ‹_›, ‹_›⟩
  case envPlaceUB => exact .inr (.inr (.inr (.inr ⟨rfl, _, _, _, _, rfl, rfl, ‹_›, ‹_›, ‹_›⟩)))
  all_goals simp

/-- **Safety at the top level** (module documentation). -/
theorem top_safe {c₀ : State × List Event}
    (hT : ∀ t w m fa args ops lo top, Star (openLTS L E) c₀ t w → w.1 = .wait [] m →
      (∃ m₁, m.EnvOps (E.area w.2) ops m₁ ∧ ContractOK L E w.2 m₁ [] (.callIn fa args ops lo top)) →
      ∃ spec, CallInTotal L E spec [] m w.2 fa args ops lo top)
    (hP : ∀ t c l c', Star (openLTS L E) c₀ t c → (openLTS L E).step c l c' → (openLTS L E).ub c' →
      ¬ EnvPlaceStep E c l)
    {t₀ : List Event} {w : State × List Event} {m : Mem} (h₀ : Star (openLTS L E) c₀ t₀ w) (hw : w.1 = .wait [] m)
    {t : List Event} {c : State × List Event} (h : Star (openLTS L E) w t c) : ¬ (openLTS L E).ub c := by
  suffices H : ∀ n t₀ (w : State × List Event) m t c, t.length < n → Star (openLTS L E) c₀ t₀ w →
      w.1 = .wait [] m → Star (openLTS L E) w t c → ¬ (openLTS L E).ub c from H _ t₀ w m t c (Nat.lt_succ_self _) h₀ hw h
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hl; omega
  | succ n ih =>
    intro t₀ w m t c hl h₀ hw h
    obtain ⟨ws, wl⟩ := w
    simp only at hw
    subst hw
    cases h with
    | refl => simp [openLTS]
    | @step _ s' _ l tr hs hr =>
      rcases top_step hs.1 with ⟨fa, args, ops, lo, top, rfl, hok⟩ | he | he | he | ⟨he, hpl⟩
      · obtain ⟨spec, T⟩ := hT t₀ _ m fa args ops lo top h₀ rfl hok
        have hfull : Star (openLTS L E) (.wait [] m, wl) (.callIn fa args ops lo top :: tr) c := Star.step hs hr
        by_cases hin : invDepth 0 tr = none
        · obtain ⟨u, r, sn, v, rfl, hu⟩ := invDepth_none_split hin
          obtain ⟨b₀, b, h₁, h₂, h₃⟩ := star_event_split (u := .callIn fa args ops lo top :: u) hfull
          have hn₁ := nest_star h₁ (d := 0) ⟨rfl, trivial⟩
          have hd : adjs 0 (.callIn fa args ops lo top :: u) = 1 := by
            simp only [adjs, adj]; simpa using adjs_of_invDepth hu 1
          rw [hd] at hn₁
          have hn₂ := nest_step h₂.1 hn₁
          obtain ⟨stk, m', hb⟩ := retOut_wait h₂.1 hn₁
          rw [hb] at hn₂
          have hs0 := nest_wait_zero hn₂
          subst hs0
          refine ih _ b m' v c ?_ (h₀.trans (h₁.trans (Star.step h₂ (.refl _)))) hb h₃
          simp at hl; omega
        · intro hub
          rcases star_snoc_inv hfull with ⟨_, h'⟩ | ⟨t₁, b, l', h₁, h₂, he⟩
          · simp at h'
          · exact hP _ b l' c (h₀.trans h₁) h₂ hub (T.safe t₁ b l' c h₁ h₂ ⟨tr, he.symm, hin⟩ hub)
      · simp [openLTS, star_stop hr (by simp [he]), he]
      · simp [openLTS, star_stop hr (by simp [he]), he]
      · simp [openLTS, star_stop hr (by simp [he]), he]
      · exact absurd hpl (hP t₀ _ l s' h₀ hs (by simp [openLTS, he]))

/-- **Safety from a top-level start.** -/
theorem safe_of_top {c₀ : State × List Event} {m₀ : Mem} (hc : c₀.1 = .wait [] m₀)
    (hT : ∀ t w m fa args ops lo top, Star (openLTS L E) c₀ t w → w.1 = .wait [] m →
      (∃ m₁, m.EnvOps (E.area w.2) ops m₁ ∧ ContractOK L E w.2 m₁ [] (.callIn fa args ops lo top)) →
      ∃ spec, CallInTotal L E spec [] m w.2 fa args ops lo top)
    (hP : ∀ t c l c', Star (openLTS L E) c₀ t c → (openLTS L E).step c l c' → (openLTS L E).ub c' →
      ¬ EnvPlaceStep E c l) :
    Safe (openLTS L E) c₀ := by
  intro tr hb
  cases hb with
  | ub hs hu => exact top_safe hT hP (.refl _) hc hs hu

/-- **The entries' total correctness from `CImplements`**: at a
top-level waiting state reachable from `c₀`, a permitted call in that
names a symbol with a specification at its address, meeting its
precondition and admission condition, has the specification's
`CallInTotal`, if every specified symbol is `CImplements`, from a `Good`
start, with a well-formed memory (`MInv`) at each reachable top-level
waiting state. -/
theorem total_of_cImplements {c₀ : State × List Event} {specs : Sym → Option CallSpec}
    (hspecs : ∀ sym spec, specs sym = some spec → CImplements L E sym spec) (hg : Good c₀.1)
    (hM : ∀ t w m, Star (openLTS L E) c₀ t w → w.1 = .wait [] m → MInv m)
    (hA : ∀ t w m fa args ops lo top, Star (openLTS L E) c₀ t w → w.1 = .wait [] m →
      (∃ m₁, m.EnvOps (E.area w.2) ops m₁ ∧ ContractOK L E w.2 m₁ [] (.callIn fa args ops lo top)) →
      ∃ sym spec, specs sym = some spec ∧ SymAddr L E m ops sym fa ∧
        spec.pre ⟨Event.eraseLog (m.histView w.2), args, ops, m.sharedView, m.lastView⟩ ∧
        CallAdmits L E m fa args ops) :
    ∀ t w m fa args ops lo top, Star (openLTS L E) c₀ t w → w.1 = .wait [] m →
      (∃ m₁, m.EnvOps (E.area w.2) ops m₁ ∧ ContractOK L E w.2 m₁ [] (.callIn fa args ops lo top)) →
      ∃ spec, CallInTotal L E spec [] m w.2 fa args ops lo top := by
  intro t w m fa args ops lo top h hw hok
  obtain ⟨sym, spec, hs, ha, hpre, hadm⟩ := hA t w m fa args ops lo top h hw hok
  have hgw := good_star h hg
  rw [hw] at hgw
  exact ⟨spec, (hspecs sym spec hs [] m w.2 fa args ops lo top trivial (hM t w m h hw)
    (fun _ he => envClosed_envOps he (hgw trivial)) ha hok hpre hadm).1⟩

end VerifiedCC.Proof.CallSpec
