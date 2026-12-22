/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import TrackerTheorems.Run

/-!
# `Exec` in the open semantics, with events

`Reach` (`TrackerTheorems.Run`) on the open semantics (`openLTS`), with
an invariant of the trace (`fun c => P c.2`): a silent segment proved
with `Exec` is a derivation (`Exec.reach`), and so is a step to the only
successor (`Only.reach`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.Sem TrackerTheorems.Run

variable {L : Linked} {E : EnvSpec}

/-- A state with a silent step is none of the ends of the open
semantics. -/
theorem silent_node {log : List Event} {s s' : State} (h : Step L E log s none s') (log' : List Event) :
    ¬ (openLTS L E).ub (s, log') ∧ ¬ (openLTS L E).final (s, log') ∧ ¬ (openLTS L E).envBad (s, log') ∧
      ¬ (openLTS L E).trap (s, log') ∧ ¬ (openLTS L E).fault (s, log') := by
  cases s with
  | wrong => cases h
  | envWrong => cases h
  | halted => cases h
  | trapped => cases h
  | refused => cases h
  | wait stk m =>
    cases stk with
    | nil => cases h
    | cons f stk => simp [openLTS]
  | _ => simp [openLTS]

/-- An `envBad` state has no step. -/
theorem envBad_no_step {c : State × List Event} {l : Option Event} {c' : State × List Event}
    (hb : (openLTS L E).envBad c) : ¬ (openLTS L E).step c l c' := by
  rcases c with ⟨s, lg⟩
  rintro ⟨hs, -⟩
  cases s <;> simp [openLTS] at hb
  cases hs

/-- **A silent segment** (`Exec`) is a derivation, through states with
the trace `log`. -/
theorem Exec.reach {P : List Event → Prop} {W Q : State × List Event → Prop} {R : State → Prop}
    {log : List Event} {s : State} (h : Exec L E log R s) (hP : P log)
    (hk : ∀ t, R t → Reach (openLTS L E) (fun c => P c.2) W Q (t, log)) :
    Reach (openLTS L E) (fun c => P c.2) W Q (s, log) := by
  induction h with
  | done hr => exact hk _ hr
  | @step s hp hl hn ih =>
    obtain ⟨s', hs'⟩ := hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := silent_node hs' log
    refine .step hP h1 h2 h3 h4 h5 ⟨none, (s', log), hs', by simp⟩ fun l c hs => ?_
    obtain ⟨hs, hc⟩ := hs
    have := hl _ _ hs; subst this
    rcases c with ⟨t, lg⟩
    simp only [Option.toList_none, List.append_nil] at hc; subst hc
    exact ih t hs

/-- A step to the only successor. -/
theorem Only.reach {P : List Event → Prop} {W Q : State × List Event → Prop} {log : List Event} {s s' : State}
    (h : Only L E log s s') (hP : P log) (hk : Reach (openLTS L E) (fun c => P c.2) W Q (s', log)) :
    Reach (openLTS L E) (fun c => P c.2) W Q (s, log) :=
  Exec.reach (R := (· = s')) (Exec.det h.1 h.2 (.done rfl)) hP fun _ ht => ht ▸ hk

/-- **A rule of `Exec`** used to a given successor: a rule that proves
`Exec Q s` from `Exec Q s'` for every `Q`, as most of #241's do. -/
theorem reach_of_rule {P : List Event → Prop} {W Q : State × List Event → Prop} {log : List Event} {s s' : State}
    (rule : Exec L E log (· = s') s' → Exec L E log (· = s') s) (hP : P log)
    (hk : Reach (openLTS L E) (fun c => P c.2) W Q (s', log)) :
    Reach (openLTS L E) (fun c => P c.2) W Q (s, log) :=
  Exec.reach (rule (.done rfl)) hP fun _ ht => ht ▸ hk

end VerifiedCC.Logic
