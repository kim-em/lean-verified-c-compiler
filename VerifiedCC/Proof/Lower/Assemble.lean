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
* the steps of a target state matched to a C statement, and of a call
  instruction ready in C, and the target's progress, are `StmtFacts`;
  the expression match's are `ExprFacts`; the facts of the first slice
  that the step lemmas take are `SliceFacts`;
* `bsim`: the simulation; `correct_of_facts`: `CorrectStatement` by
  `Sem.BSim.refines`, from the initial states (the environment in
  control of the startup memory, related with index `0`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec}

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
theorem RelAt.reach {fl : Bool} (hS : SettingAt fl ps us) {i : Nat} {t : Lc.State} {log : List C.Event}
    {s : C.State × List C.Event} {l : Option C.Event} {t' : Lc.State} (h : RelAt EM ps us fl E i (t, log) s)
    (hm : ∀ s₁, MSAt EM ps us fl i t s₁ → InvAt fl ps s₁ → ReachAt fl EM ps us E i (s₁, log) l t') :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ i' s', RelAt EM ps us fl E i' (t', log ++ l.toList) s' ∧
      (Plus (C.openLTS (srcL ps) E) s l.toList s' ∨ (Star (C.openLTS (srcL ps) E) s l.toList s' ∧ i' < i)) := by
  obtain ⟨sC, slog⟩ := s
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv⟩⟩ := h
  · exact .inl hb
  dsimp only at hlog; subst hlog
  have hr₀ := hm s₁ hms hinv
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
  · exact .inr ⟨s'.1, .refl _, hms', InvAt.star hS.units hS.objs hst₀ hinv⟩
  · exact .inl hb

/-- The step lemmas of one C step reach. -/
theorem Matched.reach {fl : Bool} {i : Nat} {log : List C.Event} {s₁ : C.State} {l : Option C.Event} {t' : Lc.State}
    (h : MatchedAt EM ps us fl E log s₁ l t') : ReachAt fl EM ps us E i (s₁, log) l t' := by
  obtain ⟨s', hst, hr⟩ := h
  have hp : Plus (C.openLTS (srcL ps) E) (s₁, log) l.toList (s', log ++ l.toList) := by
    simpa using Plus.step (L := C.openLTS (srcL ps) E) (s' := (s', log ++ l.toList)) (l := l) ⟨hst, rfl⟩ (.refl _)
  rcases hr with rfl | rfl | ⟨i', hms, -⟩
  · exact .inr ⟨i, _, .inl hp, .inr (silentBad_wrong _)⟩
  · exact .inr ⟨i, _, .inl hp, .inr (silentBad_envWrong _)⟩
  · exact .inr ⟨i', _, .inl hp, .inl hms⟩

/-! ### What remains, and the simulation -/

/-- **The statement-side step lemmas** for the expression match of `F`:
the steps of a target state matched to a C statement; a call
instruction, once C has its operands ready (`CallReady`); the target's
progress at related states. -/
structure StmtFacts (F : ExprFacts) : Prop where
  stmt : ∀ {ps us} [Profiles ps], Setting ps us → ∀ {E log i S K a' stk' m' s k a stk m l t'},
    MS (F.EM ps us) ps us i (.stmt S K a' stk' m') (.stmt s k a stk m) → Inv ps (.stmt s k a stk m) →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → Reach (F.EM ps us) ps us E i (.stmt s k a stk m, log) l t'
  call : ∀ {ps us} [Profiles ps], Setting ps us → ∀ {E log i dst f sig args K a' stk' m' e c k a stk m l t'},
    MS (F.EM ps us) ps us i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m) →
    Inv ps (.expr e c k a stk m) → CallReady (F.EM ps us) ps us E log dst f sig args K a' m' e c k a stk m →
    Lc.Step us E log (.stmt (.instr (.call dst f sig args)) K a' stk' m') l t' →
    Reach (F.EM ps us) ps us E i (.expr e c k a stk m, log) l t'
  progress : ∀ {ps us} [Profiles ps], Setting ps us → ∀ {E i t s}, Rel (F.EM ps us) ps us E i t s → ¬ (Lc.lts us E).final t →
    SilentBad (C.openLTS (srcL ps) E) s ∨ (∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).Stuck s') ∨
      (Lc.lts us E).trap t ∨ ∃ l t', (Lc.lts us E).step t l t'

/-- **The facts of the first slice** the step lemmas take: from the
units' lowering, `Typed` and `Scoped`, the definitions' facts
(`DefsOK`, `RetsOK`, `ObjsPos`), and the positive sizes of the startup
memory's objects. -/
structure SliceFacts : Prop where
  setting : ∀ {ps us} [Profiles ps], ps.mapM lower = .ok us → (∀ p ∈ ps, Frontend.Typed p ∧ Proof.Progress.Scoped p) →
    DefsOK ps ∧ RetsOK ps ∧ ObjsPos ps
  init : ∀ {ps us m₀} [Profiles ps], ps.mapM lower = .ok us → (∀ p ∈ ps, Frontend.Typed p ∧ Proof.Progress.Scoped p) →
    C.InitMem (srcL ps) m₀ → ObjPos m₀

theorem notCall_or {S : St} : NotCall S ∨ ∃ dst f sig args, S = .instr (.call dst f sig args) := by
  cases S with
  | instr i =>
    cases i with
    | call dst f sig args => exact .inr ⟨_, _, _, _, rfl⟩
    | _ => exact .inl fun _ h => by cases h; rfl
  | _ => exact .inl fun _ h => by cases h

/-- The steps of a matching state. -/
theorem ms_reach (F : ExprFacts) (G : StmtFacts F) (hS : Setting ps us) {E : C.EnvSpec} {log i t s₁ l t'}
    (hms : MS (F.EM ps us) ps us i t s₁) (hinv : Inv ps s₁) (h : Lc.Step us E log t l t') :
    Reach (F.EM ps us) ps us E i (s₁, log) l t' := by
  cases hms with
  | stmt hA hX hV hs hi hstk hd => exact G.stmt hS (.stmt hA hX hV hs hi hstk hd) hinv h
  | @expr e c k a stk m S K a' stk' m' P X hA hX hV hc hi hstk hd =>
    have hms := MS.expr (EM := F.EM ps us) (ps := ps) (us := us) hA hX hV hc hi hstk hd
    rcases notCall_or (S := S) with hn | ⟨dst, f, sig, args, rfl⟩
    · rcases F.step hS hms hinv hn h with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, -⟩
      · exact hr
      · obtain ⟨c₂, l₂⟩ := s₂
        dsimp only at he hms₂; subst he
        have hl₂ : l₂ = log := by simpa using star_log hs₂
        subst hl₂
        exact Reach.prepend hs₂ (G.stmt hS hms₂ (InvAt.star hS.units hS.objs hs₂ hinv) h)
    · rcases F.call hS hms hinv with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, -⟩
      · exact G.call hS hms hinv hr h
      · obtain ⟨c₂, l₂⟩ := s₂
        dsimp only at he hms₂; subst he
        have hl₂ : l₂ = log := by simpa using star_log hs₂
        subst hl₂
        exact Reach.prepend hs₂ (G.stmt hS hms₂ (InvAt.star hS.units hS.objs hs₂ hinv) h)
  | ret hA hk hrv hstk hd hm =>
    exact Matched.reach (ret_step (i := i) hS.units hS.rets (F.resumesInt ps us) (.ret hA hk hrv hstk hd hm) hinv h)
  | wait hstk hd hm =>
    exact Matched.reach (wait_step (i := i) hS.units hS.lower hS.defs (F.resumesExt ps us) (.wait hstk hd hm) hinv h)
  | halted => cases h
  | trapped => cases h

/-- **The backward simulation.** -/
def bsim (F : ExprFacts) (G : StmtFacts F) (hS : Setting ps us) (E : C.EnvSpec) :
    BSim (Lc.lts us E) (C.openLTS (srcL ps) E) where
  R := Rel (F.EM ps us) ps us E
  final := fun h hf => RelAt.final h hf
  ub := fun h hu => RelAt.ub h hu
  envBad := fun h hu => RelAt.envBad h hu
  trap := fun h ht => RelAt.trap h ht
  progress := fun h hf => by
    rcases G.progress hS h hf with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  step := fun {i t s l t'} h hst => by
    obtain ⟨t, log⟩ := t
    obtain ⟨t₁, log₁⟩ := t'
    obtain ⟨hst, hl⟩ := hst
    dsimp only at hst hl; subst hl
    exact RelAt.reach hS h fun s₁ hms hinv => ms_reach F G hS hms hinv hst

/-- **`Lower.correct`**, from the expression match's facts, the
statement-side step lemmas and the first slice's facts. -/
theorem correct_of_facts (F : ExprFacts) (G : StmtFacts F) (H : SliceFacts) : CorrectStatement := by
  intro ps _ lcs E m₀ hl ht hwf hm
  obtain ⟨hD, hR, hO⟩ := H.setting hl ht
  have hU : Progress.Units (srcL ps) :=
    ⟨rfl, fun P hP => (ht P hP).1, fun P hP => (ht P hP).2⟩
  have hS : Setting ps lcs := ⟨hl, hU, hD, hR, hO, hwf⟩
  refine (bsim F G hS E).refines (i := 0) ?_
  refine ⟨rfl, .inr ⟨.wait [] m₀, .refl _, .wait .nil (fun _ => trivial) (MemEq.refl _), ?_⟩⟩
  exact ⟨Progress.sInv_init hm, fun m h => (by cases h; exact (H.init (m₀ := { m₀ with constraints := [] }) hl ht hm.1 : CStep.ObjPos _)), (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun m h => by cases h; exact (funBlocks_init hm.1 : FunBlocks _ { m₀ with constraints := [] })⟩

end VerifiedCC.Proof.Lower
