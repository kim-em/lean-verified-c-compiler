/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.InvStep
import VerifiedCC.Proof.Lower.Statement

/-!
# The assembly of `Lower.correct`

The backward simulation from the lowered units' `Lc.lts` to the C units'
`C.openLTS`, with the overall relation `RelAt fl` (`Rel.lean`), from its step
lemmas:

* `RelAt.reach`: a target step that every matching C state with the
  invariants reaches (`ReachAt fl`, `ExprFacts.lean`) is matched as
  `Sem.BSim.step` asks; the invariants of the C state reached are those
  of the matching state, along C's steps (`InvAt.star`);
* `Matched.reach`: the step lemmas of the environment and of returns
  (`wait_step`, `ret_step`, which give one C step, `MatchedAt fl`) reach,
  at the flag `fl`;
* the expression match's facts are `ExprFactsAt fl`; the simulation
  itself is `bsimAt` and `Lower.correct` is `correctAt`
  (`StmtAt.lean`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec}
variable {bf : Bool}

theorem star_log {L : C.Linked} {s s' : C.State × List C.Event} {tr} (h : Star (C.openLTS L E) s tr s') :
    s'.2 = s.2 ++ tr := by
  induction h with
  | refl => simp
  | step hs _ ih => rw [ih, hs.2, List.append_assoc]

theorem SilentBad.prepend {L : C.Linked} {s s₁ : C.State × List C.Event} (h : Star (C.openLTS L E) s [] s₁)
    (hb : SilentBad (C.openLTS L E) s₁) : SilentBad (C.openLTS L E) s := by
  obtain ⟨s₂, h₂, hb⟩ := hb
  exact ⟨s₂, by simpa using h.trans h₂, hb⟩

/-- A silent prefix keeps what a target step reaches. -/
theorem Reach.prepend {fl : Bool} {i : Nat} {s s₁ : C.State × List C.Event} {l t'}
    (h : Star (C.openLTS (srcL ps) E) s [] s₁) (hr : ReachAt fl EM ps us E i s₁ l t') : ReachAt fl EM ps us E i s l t' := by
  rcases hr with hb | ⟨i', s', hp | ⟨hp, hi⟩, hr⟩
  · exact .inl (SilentBad.prepend h hb)
  · exact .inr ⟨i', s', .inl (by simpa using h.trans_plus hp), hr⟩
  · exact .inr ⟨i', s', .inr ⟨by simpa using h.trans hp, hi⟩, hr⟩

/-- **From what a target step reaches to the simulation's step.** -/
theorem RelAt.reach {am : Bool} {fl : Bool} {vo : Bool} (hO : ObjsPos ps) (hNV : ObjsVolOK ps) (hU : Progress.UnitsAt ⟨fl, vo, false, am, false⟩ (srcL ps) bf) {i : Nat} {t : Lc.State} {log : List C.Event}
    {s : C.State × List C.Event} {l : Option C.Event} {t' : Lc.State} (h : RelAt EM ps us ⟨fl, vo, false, am, false⟩ bf E i (t, log) s)
    (hres' : LcRes t → LcRes t')
    (hm : ∀ s₁, Star (C.openLTS (srcL ps) E) s [] (s₁, log) → MSAt EM ps us fl i t s₁ → InvAt ⟨fl, vo, false, am, false⟩ ps s₁ bf →
      LcRes t → ReachAt fl EM ps us E i (s₁, log) l t') :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ i' s', RelAt EM ps us ⟨fl, vo, false, am, false⟩ bf E i' (t', log ++ l.toList) s' ∧
      (Plus (C.openLTS (srcL ps) E) s l.toList s' ∨ (Star (C.openLTS (srcL ps) E) s l.toList s' ∧ i' < i)) := by
  obtain ⟨sC, slog⟩ := s
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv, hlr⟩⟩ := h
  · exact .inl hb
  dsimp only at hlog; subst hlog
  have hr₀ := hm s₁ hs hms hinv hlr
  rcases hr₀ with hb | ⟨i', s', hp₀, hr⟩
  · exact .inl (SilentBad.prepend hs hb)
  have hst₀ : Star (C.openLTS (srcL ps) E) (s₁, log) l.toList s' := by
    rcases hp₀ with hp | ⟨hp, -⟩
    · exact hp.star
    · exact hp
  have hl' : s'.2 = log ++ l.toList := star_log hst₀
  have hp : Plus (C.openLTS (srcL ps) E) (sC, log) l.toList s' ∨
      (Star (C.openLTS (srcL ps) E) (sC, log) l.toList s' ∧ i' < i) := by
    rcases hp₀ with hp | ⟨hp, hi⟩
    · exact .inl (by simpa using hs.trans_plus hp)
    · exact .inr ⟨by simpa using hs.trans hp, hi⟩
  refine .inr ⟨i', s', ⟨hl'.symm, ?_⟩, hp⟩
  rcases hr with hms' | hb
  · exact .inr ⟨s'.1, .refl _, hms', InvAt.star hU hO hNV hst₀ hinv, hres' hlr⟩
  · exact .inl hb

/-- The step lemmas of one C step reach. -/
theorem Matched.reach {am mem : Bool} {fl : Bool} {vo : Bool} {i : Nat} {log : List C.Event} {s₁ : C.State} {l : Option C.Event} {t' : Lc.State}
    (h : MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ bf E log s₁ l t') : ReachAt fl EM ps us E i (s₁, log) l t' := by
  obtain ⟨s', hst, hr⟩ := h
  have hp : Plus (C.openLTS (srcL ps) E) (s₁, log) l.toList (s', log ++ l.toList) := by
    simpa using Plus.step (L := C.openLTS (srcL ps) E) (s' := (s', log ++ l.toList)) (l := l) ⟨hst, rfl⟩ (.refl _)
  rcases hr with rfl | rfl | ⟨i', hms, -⟩
  · exact .inr ⟨i, _, .inl hp, .inr (silentBad_wrong _)⟩
  · exact .inr ⟨i, _, .inl hp, .inr (silentBad_envWrong _)⟩
  · exact .inr ⟨i', _, .inl hp, .inl hms⟩

/-! ### What remains, and the simulation -/

theorem notCall_or {S : St} : NotCall S ∨ ∃ dst f sig args, S = .instr (.call dst f sig args) := by
  cases S with
  | instr i =>
    cases i with
    | call dst f sig args => exact .inr ⟨_, _, _, _, rfl⟩
    | _ => exact .inl fun _ h => by cases h; rfl
  | _ => exact .inl fun _ h => by cases h

end VerifiedCC.Proof.Lower
