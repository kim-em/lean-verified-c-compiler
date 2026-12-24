/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Top
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Common

/-!
# From a derivation of the run to the outcome of every behaviour

For any link and environment, and a program meant to write `out`: the
states a derivation of the run passes (`Run.Reach` with the invariant
`RunPrefix {} out`) wait at the top level (`TopW`: before the call in, or
after `main` returned 0) or in a call of `putchar` (`PutW`), together
`WaitS`, and it ends at `Done` (the final state `.halted` after the run,
`Common.Run`). From the start, with the empty trace, such a derivation
gives no undefined behaviour, and every behaviour the outcome
`Common.Outcome {} out` (`outcome_of_reach`): a finite one ends at a
state of the derivation, so at `Done`, or waiting at the top level
(the environment stopped), or with a step to `envWrong` from a waiting
state (a breach, with an event); an infinite one stays for ever in a
call of `putchar` (the environment idling), since a silent step at the
top level does not exist and every step adds at most one event.

In any world `W` (`outcome_of_reachAt`): the waiting states are at the
top level (`TopAt`) or pending (`CallW`: the state waits in a pending
call, and the trace ends inside a call of a function of `W.libc`, after
its partial responses; the two are not tied to the same call), and the derivation ends at `W`'s run (`DoneAt`); every
behaviour then has the outcome `Common.Outcome W out`. The `putchar`
form is its corollary.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run TrackerTheorems.Common

variable (out : String)

/-- **A state waiting at the top level**, the environment in control
and nothing pending: before `main` is called in, or after it returned 0. -/
def TopW (c : State × List Event) : Prop :=
  (∃ m, c.1 = .wait [] m) ∧ (c.2 = [] ∨ Returned {} out c.2)

/-- The waiting states of the derivation: at the top level, or in a call
of `putchar`. -/
def WaitS (c : State × List Event) : Prop := PutW c ∨ TopW out c

/-- The end of the run: the modeled final state `.halted`, after a trace
that is the run (`Run`, ending with the `.exit 0` response). -/
def Done (c : State × List Event) : Prop := c.1 = .halted ∧ Run {} out c.2

/-! ### Any world -/

/-- **A state waiting at the top level** in the world `W`: as `TopW`,
with the empty trace (before the call in) or after a return of `W`'s
run. -/
def TopAt (W : World) (c : State × List Event) : Prop :=
  (∃ m, c.1 = .wait [] m) ∧ (c.2 = [] ∨ Returned W out c.2)

/-- **A state waiting in a pending call, the trace ending inside a call
of a function of `W.libc`** (`Pending`: its `extCall` and then only its
partial responses, `envStep`s). The frame and the trace are not tied to
the same call here: `outcome_of_reachAt` needs only that the state
waits and the trace is pending. -/
def CallW (W : World) (c : State × List Event) : Prop :=
  (∃ f args hist rt e c' k a stk m, c.1 = .wait (.pending f args hist rt e c' k a :: stk) m) ∧ Pending W c.2

/-- The waiting states of a derivation in the world `W`: at the top
level, or pending (`CallW`: the trace, not the frame, is checked
against `W.libc`). -/
def WaitAt (W : World) (c : State × List Event) : Prop := CallW W c ∨ TopAt out W c

/-- The end of the run in the world `W`. -/
def DoneAt (W : World) (c : State × List Event) : Prop := c.1 = .halted ∧ Run W out c.2

section
variable {out} {L : Linked} {E : EnvSpec}

theorem done_no_step {q : State × List Event} {l : Option Event} {c : State × List Event} (hq : Done out q) :
    ¬ (openLTS L E).step q l c := by
  rcases q with ⟨s, lg⟩
  obtain ⟨hs, -⟩ := hq
  simp only at hs; subst hs
  rintro ⟨h, -⟩; cases h

/-- No silent step from a waiting state ends at `envWrong`: the
environment breaks its contract with an event. -/
theorem envWrong_labelled {log : List Event} {stk : List Frame} {m : Mem}
    (h : Step L E log (.wait stk m) none .envWrong) : False := by
  cases h

theorem top_no_silent {c c' : State × List Event} (h : TopW out c) : ¬ (openLTS L E).step c none c' := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨m, hm⟩, -⟩ := h
  simp only at hm; subst hm
  rintro ⟨h, -⟩; cases h

theorem waitS_state {c : State × List Event} (h : WaitS out c) : ∃ stk m, c.1 = .wait stk m := by
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, h, -⟩, -⟩ | ⟨⟨m, h⟩, -⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

theorem putW_not_final {c : State × List Event} (h : PutW c) : ¬ (openLTS L E).final c := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, h, -⟩, -⟩ := h
  simp only at h; subst h
  simp [openLTS]

theorem putW_step {c : State × List Event} (h : PutW c) : (openLTS L E).step c none c := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, h, -⟩, -⟩ := h
  simp only at h; subst h
  exact ⟨.envIdle, by simp⟩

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

theorem doneAt_no_step {W : World} {q : State × List Event} {l : Option Event} {c : State × List Event}
    (hq : DoneAt out W q) : ¬ (openLTS L E).step q l c := by
  rcases q with ⟨s, lg⟩
  obtain ⟨hs, -⟩ := hq
  simp only at hs; subst hs
  rintro ⟨h, -⟩; cases h

theorem topAt_no_silent {W : World} {c c' : State × List Event} (h : TopAt out W c) :
    ¬ (openLTS L E).step c none c' := by
  rcases c with ⟨s, lg⟩
  obtain ⟨⟨m, hm⟩, -⟩ := h
  simp only at hm; subst hm
  rintro ⟨h, -⟩; cases h

theorem waitAt_state {W : World} {c : State × List Event} (h : WaitAt out W c) : ∃ stk m, c.1 = .wait stk m := by
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ | ⟨⟨m, h⟩, -⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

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

/-- **The behaviours of a derivation of the run, in any world**: from
the start, with the empty trace, a derivation whose waiting states are
at the top level or pending with the trace inside a call of `W.libc`
(`WaitAt`), keeping a
prefix of `W`'s run, and ending at its end (`DoneAt`), gives no
undefined behaviour, and every behaviour has the outcome
`Outcome W out`. -/
theorem outcome_of_reachAt {W : World} {c₀ : State × List Event} (hc₀ : c₀.2 = [])
    (h : Reach (openLTS L E) (fun c => RunPrefix W out c.2) (WaitAt out W) (DoneAt out W) c₀) :
    Safe (openLTS L E) c₀ ∧ ∀ b, Behaves (openLTS L E) c₀ b → Outcome W out b := by
  have hbad : ∀ s₁ l s₂, (openLTS L E).envBad s₁ → ¬ (openLTS L E).step s₁ l s₂ :=
    fun _ _ _ hb => envBad_no_step hb
  have hQ : ∀ q l s', DoneAt out W q → ¬ (openLTS L E).step q l s' := fun _ _ _ hq => doneAt_no_step hq
  have hlog : ∀ {tr s'}, Star (openLTS L E) c₀ tr s' → s'.2 = tr := fun hst => by rw [star_log hst, hc₀]; simp
  -- The ends a derivation's state is not.
  have hends : ∀ {s'}, Reach (openLTS L E) (fun c => RunPrefix W out c.2) (WaitAt out W) (DoneAt out W) s' →
      ¬ (openLTS L E).ub s' ∧ ¬ (openLTS L E).envBad s' ∧ ¬ (openLTS L E).trap s' ∧ ¬ (openLTS L E).fault s' := by
    intro s' hR
    cases hR with
    | done hq =>
      rcases s' with ⟨s, lg⟩; obtain ⟨hs, -⟩ := hq; simp only at hs; subst hs; simp [openLTS]
    | wait hw =>
      obtain ⟨stk, m, hs⟩ := waitAt_state hw
      rcases s' with ⟨s, lg⟩; simp only at hs; subst hs; simp [openLTS]
    | step _ hu _ he ht hfl => exact ⟨hu, he, ht, hfl⟩
  have henv : ∀ {s'}, (openLTS L E).envBad s' →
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
      · exact (henv he).2.1 hu
  refine ⟨hsafe, fun b hb => ?_⟩
  cases hb with
  | @term tr s' hst hfin =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq => exact .inl (hlog hst ▸ hq.2)
      | wait hw =>
        rcases hw with hw | ⟨-, hw⟩
        · exact absurd hfin (callW_not_final hw)
        · rw [hlog hst] at hw; exact .inr hw
      | step _ _ hnf => exact absurd hfin hnf
    · exact absurd hfin (henv he).1
  | ub hst hu => exact absurd (Behaves.ub hst hu) (hsafe _)
  | @envBad tr s' hst he =>
    rcases Reach.star hbad hQ h hst with hR | ⟨tr₁, s₁, l, e, h₁, hw₁, hi₁, hs₁, -⟩
    · exact absurd he (hends hR).2.1
    · rcases s' with ⟨s, lg⟩
      have hs : s = .envWrong := by cases s <;> simp [openLTS] at he ⊢
      subst hs
      obtain ⟨stk, m, hsw⟩ := waitAt_state hw₁
      rcases s₁ with ⟨s₁, lg₁⟩
      simp only at hsw; subst hsw
      cases l with
      | none => exact (envWrong_labelled hs₁.1).elim
      | some ev => exact ⟨tr₁, ev, by simpa using e, hlog h₁ ▸ hi₁⟩
  | fault hst hf =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · exact absurd hf (hends hR).2.2.2
    · exact absurd hf (henv he).2.2.2
  | trap hst ht =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · exact absurd ht (hends hR).2.2.1
    · exact absurd ht (henv he).2.2.1
  | @stuck tr s' hst hstk =>
    obtain ⟨hnf, -, -, hne, -, hns⟩ := hstk
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · cases hR with
      | done hq =>
        rcases s' with ⟨s, lg⟩; obtain ⟨hs, -⟩ := hq; simp only at hs; subst hs; simp [openLTS] at hnf
      | wait hw =>
        rcases hw with hw | hw
        · exact hns _ _ (callW_step hw)
        · rcases s' with ⟨s, lg⟩; obtain ⟨⟨m, hm⟩, -⟩ := hw; simp only at hm; subst hm; simp [openLTS] at hnf
      | step _ _ _ _ _ _ hex => obtain ⟨l, s'', hs⟩ := hex; exact hns _ _ hs
    · exact hne he
  | @diverge tr s' hst x hsil =>
    rcases Reach.star hbad hQ h hst with hR | ⟨-, -, -, -, -, -, -, -, he⟩
    · rcases Reach.inf hbad hR x with ⟨n, hq⟩ | ⟨n, hw, hi, hc⟩
      · exact absurd (x.steps n) (hQ _ _ _ hq)
      · have hs := x.steps n
        rw [hsil n, show n + 1 = n + 1 + 0 from rfl] at hs
        rcases hw with hw | hw
        · have hl : (x.st n).2 = tr := by rw [silent_log x hsil n, hlog hst]
          rw [hl] at hi
          exact ⟨hl ▸ hw.2, hi⟩
        · exact absurd hs (topAt_no_silent hw)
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

/-- A state waiting in a call of `putchar` waits in a pending call of
the default world's library. -/
theorem putW_callW {c : State × List Event} (h : PutW c) : CallW {} c := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hs, -⟩, p, cv, sp, hp⟩ := h
  exact ⟨⟨_, _, _, _, _, _, _, _, _, _, hs⟩, p, "putchar", _, _, [], by simpa using hp, ⟨.putchar, by simp, rfl⟩, by simp⟩

/-- **The behaviours of a derivation of the run** (module
documentation): from the start, with the empty trace, no undefined
behaviour, and every behaviour has the outcome `Outcome {} out`. -/
theorem outcome_of_reach {c₀ : State × List Event} (hc₀ : c₀.2 = [])
    (h : Reach (openLTS L E) (fun c => RunPrefix {} out c.2) (WaitS out) (Done out) c₀) :
    Safe (openLTS L E) c₀ ∧ ∀ b, Behaves (openLTS L E) c₀ b → Outcome {} out b :=
  outcome_of_reachAt hc₀ ((h.weaken (fun _ h => h) fun _ hw => hw.imp putW_callW id).mono fun _ h => h)

end

end TrackerTheorems.Top
