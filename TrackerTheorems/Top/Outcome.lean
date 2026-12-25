/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Top
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Common

/-!
# From a derivation of the run to the property of every behaviour

For any link and environment, a derivation from the start (the empty
trace) whose waiting states are pending (`CallW`: the state waits in a
pending call, and the trace ends inside a call of a function of
`W.libc`, after its partial responses; the two are not tied to the same
call) or at the top level (the environment in control, nothing
pending), and whose ends are the final state `.halted`, gives no
undefined behaviour, and every behaviour a property `T` that the
derivation's states give (`beh_of_reach`): a finite behaviour ends at a
state of the derivation, so at an end (`.term`, read off the end), or
waiting at the top level (the environment stopped, `.term`), or with a
step to `envWrong` from a waiting state (a breach, with an event,
`.envBad`); an infinite one stays for ever in a pending call (the
environment idling, `.diverge`), since a silent step at the top level
does not exist and every step adds at most one event. The plans of the
run (`TrackerTheorems/Top/Plan.lean`) instantiate it.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run TrackerTheorems.Common

/-- **A state waiting in a pending call, the trace ending inside a call
of a function of `W.libc`** (`Pending`: its `extCall` and then only its
partial responses, `envStep`s). The frame and the trace are not tied to
the same call here: `beh_of_reach` needs only that the state waits and
the trace is pending. -/
def CallW (W : World) (c : State × List Event) : Prop :=
  (∃ f args hist rt e c' k a stk m, c.1 = .wait (.pending f args hist rt e c' k a :: stk) m) ∧ Pending W c.2

section
variable {L : Linked} {E : EnvSpec}

/-- No silent step from a waiting state ends at `envWrong`: the
environment breaks its contract with an event. -/
theorem envWrong_labelled {log : List Event} {stk : List Frame} {m : Mem}
    (h : Step L E log (.wait stk m) none .envWrong) : False := by
  cases h

/-- The trace of a silent infinite execution stays that of its start. -/
theorem silent_log {c : State × List Event} (x : InfExec (openLTS L E) c) (hsil : ∀ n, x.lbl n = none) :
    ∀ n, (x.st n).2 = c.2 := by
  intro n
  induction n with
  | zero => rw [x.start]
  | succ n ih => rw [(x.steps n).2, hsil n, ih]; simp

theorem length_traceUpTo_le {c : State × List Event} (x : InfExec (openLTS L E) c) (k : Nat) :
    (x.traceUpTo k).length ≤ k := by
  induction k with
  | zero => simp [InfExec.traceUpTo]
  | succ k ih => have := x.length_traceUpTo_succ_le k; omega

theorem halted_no_step {q : State × List Event} {l : Option Event} {c : State × List Event} (hq : q.1 = .halted) :
    ¬ (openLTS L E).step q l c := by
  rcases q with ⟨s, lg⟩
  simp only at hq; subst hq
  rintro ⟨h, -⟩; cases h

theorem top_no_silent {c c' : State × List Event} {m : Mem} (h : c.1 = .wait [] m) :
    ¬ (openLTS L E).step c none c' := by
  rcases c with ⟨s, lg⟩
  simp only at h; subst h
  rintro ⟨h, -⟩; cases h

theorem callW_not_final {W : World} {c : State × List Event} (h : CallW W c) : ¬ (openLTS L E).final c := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ := h
  simp only at h; subst h
  simp [openLTS]

theorem callW_step {W : World} {c : State × List Event} (h : CallW W c) : (openLTS L E).step c none c := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ := h
  simp only at h; subst h
  exact ⟨.envIdle, by simp⟩

/-- **The behaviours of a derivation of the run** (module
documentation): from the start, with the empty trace, a derivation whose
waiting states are pending (`CallW W`) or at the top level (`hW`) and
whose ends are `.halted` (`hQ'`) gives no undefined behaviour, and every
behaviour has the property `T`: a behaviour that ends at an end or at a
waiting state at the top level has it (`hend`, `htop`), a breach of the
environment's contract after the trace of a waiting state of the
derivation (`henv`), and an idling for ever in a pending call of the
derivation (`hdiv`). -/
theorem beh_of_reach {W : World} {I Wt Q : State × List Event → Prop} {T : Beh Event → Prop}
    (hW : ∀ c, Wt c → CallW W c ∨ ∃ m, c.1 = .wait [] m) (hQ' : ∀ c, Q c → c.1 = .halted)
    (hend : ∀ c, Q c → T (.term c.2)) (htop : ∀ c m, Wt c → c.1 = .wait [] m → T (.term c.2))
    (henv : ∀ c e, Wt c → I c → T (.envBad (c.2 ++ [e]))) (hdiv : ∀ c, Wt c → CallW W c → I c → T (.diverge c.2))
    {c₀ : State × List Event} (hc₀ : c₀.2 = []) (h : Reach (openLTS L E) I Wt Q c₀) :
    Safe (openLTS L E) c₀ ∧ ∀ b, Behaves (openLTS L E) c₀ b → T b := by
  have hbad : ∀ s₁ l s₂, (openLTS L E).envBad s₁ → ¬ (openLTS L E).step s₁ l s₂ :=
    fun _ _ _ hb => envBad_no_step hb
  have hQ : ∀ q l s', Q q → ¬ (openLTS L E).step q l s' := fun _ _ _ hq => halted_no_step (hQ' _ hq)
  have hlog : ∀ {tr s'}, Star (openLTS L E) c₀ tr s' → s'.2 = tr := fun hst => by rw [star_log hst, hc₀]; simp
  have hwait : ∀ {c}, Wt c → ∃ stk m, c.1 = .wait stk m := fun {c} hw => by
    rcases hW c hw with ⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ | ⟨m, h⟩
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h⟩
  -- The ends a derivation's state is not.
  have hends : ∀ {s'}, Reach (openLTS L E) I Wt Q s' →
      ¬ (openLTS L E).ub s' ∧ ¬ (openLTS L E).envBad s' ∧ ¬ (openLTS L E).trap s' ∧ ¬ (openLTS L E).fault s' := by
    intro s' hR
    cases hR with
    | done hq =>
      have hs := hQ' _ hq
      rcases s' with ⟨s, lg⟩; simp only at hs; subst hs; simp [openLTS]
    | wait hw =>
      obtain ⟨stk, m, hs⟩ := hwait hw
      rcases s' with ⟨s, lg⟩; simp only at hs; subst hs; simp [openLTS]
    | step _ hu _ he ht hfl => exact ⟨hu, he, ht, hfl⟩
  have henv' : ∀ {s'}, (openLTS L E).envBad s' →
      ¬ (openLTS L E).final s' ∧ ¬ (openLTS L E).ub s' ∧ ¬ (openLTS L E).trap s' ∧ ¬ (openLTS L E).fault s' := by
    intro s' he
    rcases s' with ⟨s, lg⟩
    cases s <;> simp [openLTS] at he ⊢
  have hsafe : Safe (openLTS L E) c₀ := by
    intro tr hb
    cases hb with
    | ub hst hu =>
      rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
      · exact (hends hR).1 hu
      · exact (henv' he).2.1 hu
  refine ⟨hsafe, fun b hb => ?_⟩
  cases hb with
  | @term tr s' hst hfin =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq => exact hlog hst ▸ hend _ hq
      | wait hw =>
        rcases hW _ hw with hc | ⟨m, hm⟩
        · exact absurd hfin (callW_not_final hc)
        · exact hlog hst ▸ htop _ _ hw hm
      | step _ _ hnf => exact absurd hfin hnf
    · exact absurd hfin (henv' he).1
  | ub hst hu => exact absurd (Behaves.ub hst hu) (hsafe _)
  | @envBad tr s' hst he =>
    rcases Reach.star hbad hQ h hst with hR | ⟨tr₁, s₁, l, e, h₁, hw₁, hi₁, hs₁, -⟩
    · exact absurd he (hends hR).2.1
    · rcases s' with ⟨s, lg⟩
      have hs : s = .envWrong := by cases s <;> simp [openLTS] at he ⊢
      subst hs
      obtain ⟨stk, m, hsw⟩ := hwait hw₁
      rcases s₁ with ⟨s₁, lg₁⟩
      simp only at hsw; subst hsw
      cases l with
      | none => exact (envWrong_labelled hs₁.1).elim
      | some ev =>
        have := henv _ ev hw₁ hi₁
        have hl : lg₁ = tr₁ := hlog h₁
        simp only [hl] at this
        simpa [e] using this
  | fault hst hf =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · exact absurd hf (hends hR).2.2.2
    · exact absurd hf (henv' he).2.2.2
  | trap hst ht =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · exact absurd ht (hends hR).2.2.1
    · exact absurd ht (henv' he).2.2.1
  | @stuck tr s' hst hstk =>
    obtain ⟨hnf, -, -, hne, -, hns⟩ := hstk
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq =>
        have hs := hQ' _ hq
        rcases s' with ⟨s, lg⟩; simp only at hs; subst hs; simp [openLTS] at hnf
      | wait hw =>
        rcases hW _ hw with hc | ⟨m, hm⟩
        · exact (hns _ _ (callW_step hc)).elim
        · rcases s' with ⟨s, lg⟩; simp only at hm; subst hm; simp [openLTS] at hnf
      | step _ _ _ _ _ _ hex => obtain ⟨l, s'', hs⟩ := hex; exact (hns _ _ hs).elim
    · exact (hne he).elim
  | @diverge tr s' hst x hsil =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · rcases Reach.inf hbad hR x with ⟨n, hq⟩ | ⟨n, hw, hi, hc⟩
      · exact absurd (x.steps n) (hQ _ _ _ hq)
      · have hs := x.steps n
        rw [hsil n, show n + 1 = n + 1 + 0 from rfl] at hs
        rcases hW _ hw with hcw | ⟨m, hm⟩
        · have hl : (x.st n).2 = tr := by rw [silent_log x hsil n, hlog hst]
          exact hl ▸ hdiv _ hw hcw hi
        · exact absurd hs (top_no_silent hm)
    · exact absurd (x.start ▸ x.steps 0) (hbad _ _ _ he)
  | @react tr x hx =>
    rcases Reach.inf hbad h x with ⟨n, hq⟩ | ⟨n, -, -, hc⟩
    · exact absurd (x.steps n) (hQ _ _ _ hq)
    · obtain ⟨k, hk⟩ := hx (n + 1)
      have hlen := congrArg List.length hk
      rw [streamTake_length] at hlen
      by_cases hkn : n ≤ k
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
        rw [traceUpTo_const x hc j] at hlen
        have := length_traceUpTo_le x n; omega
      · have := length_traceUpTo_le x k; omega

end

/-- A state waiting in a call of `putchar` waits in a pending call of
the library of a world that has `putchar`. -/
theorem putW_callW {W : World} (hW : LibFn.putchar ∈ W.libc) {c : State × List Event} (h : PutW c) : CallW W c := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hs, -⟩, p, cv, sp, hp⟩ := h
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, hs⟩, p, "putchar", _, _, [], by simpa using hp, ⟨.putchar, hW, rfl⟩, by simp⟩

end TrackerTheorems.Top
