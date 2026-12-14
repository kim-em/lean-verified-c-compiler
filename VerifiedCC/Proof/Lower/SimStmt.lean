/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Assemble

/-!
# Step lemmas: statements, the common part

The steps of the lowered code from a state matched to a C statement
(`MS.stmt`), in the terms of `StR`:

* the target's stuttering steps (`seq`, `skip` before a `seq`) keep the
  code it runs (`cfg`), so the same C state matches, with a smaller index
  (`stmt_stutter`);
* otherwise the target is at an atom of its code, or at `skip` before a
  boundary (`atom_cfg`);
* reaching from a C step, or from no C step with a smaller index
  (`reach_step`, `reach_stay`), and from C's silent steps first
  (`Reach.prepend`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec}

/-- `.void` is a value of every lowered result type. -/
theorem retVal_void : ∀ rt, RetVal rt .void
  | none => rfl
  | some (.int _ _) => by simp [RetVal, TyOK]
  | some .ptr => by simp [RetVal, TyOK]

/-- One silent C step. -/
theorem cstar1 {s s₁ : C.State} {log : List C.Event} (h : C.Step (srcL ps) E log s none s₁) :
    Star (C.openLTS (srcL ps) E) (s, log) [] (s₁, log) := by
  simpa using Star.single (L := C.openLTS (srcL ps) E) (a := (s, log)) (b := (s₁, log)) (l := none) ⟨h, by simp⟩

/-- A C step with the target's label to a matching state. -/
theorem reach_step {i i' : Nat} {log : List C.Event} {s s₁ : C.State} {l : Option C.Event} {t' : Lc.State}
    (h : C.Step (srcL ps) E log s l s₁) (hms : MS EM ps us i' t' s₁) : Reach EM ps us E i (s, log) l t' := by
  refine .inr ⟨i', (s₁, log ++ l.toList), .inl ?_, .inl hms⟩
  simpa using Plus.step (L := C.openLTS (srcL ps) E) (s' := (s₁, log ++ l.toList)) (l := l) ⟨h, rfl⟩ (.refl _)

/-- A C step with the target's label to undefined behaviour. -/
theorem reach_wrong {i : Nat} {log : List C.Event} {s : C.State} {l : Option C.Event} {t' : Lc.State}
    (h : C.Step (srcL ps) E log s l .wrong) : Reach EM ps us E i (s, log) l t' := by
  refine .inr ⟨i, (.wrong, log ++ l.toList), .inl ?_, .inr (silentBad_wrong _)⟩
  simpa using Plus.step (L := C.openLTS (srcL ps) E) (s' := (.wrong, log ++ l.toList)) (l := l) ⟨h, rfl⟩ (.refl _)

/-- No C step, a smaller index. -/
theorem reach_stay {i i' : Nat} {log : List C.Event} {s : C.State} {t' : Lc.State}
    (hms : MS EM ps us i' t' s) (hi : i' < i) : Reach EM ps us E i (s, log) none t' :=
  .inr ⟨i', (s, log), .inr ⟨.refl _, hi⟩, .inl hms⟩

/-- The relation of statements reads the target's code only through
`cfg`. -/
theorem StR.cfg {G ρ X s k m S K m' S' K'} (h : StR G ρ X s k m S K m') (hc : cfg S' K' = cfg S K) :
    StR G ρ X s k m S' K' m' := by
  cases h with
  | run h1 h2 h3 h4 => exact .run h1 h2 (hc.trans h3) h4
  | ahead h1 h2 h3 h4 => exact .ahead h1 h2 (hc.trans h3) h4
  | enter h1 h2 h3 h4 => exact .enter h1 h2 (hc.trans h3) h4
  | init h1 h2 h3 h4 h5 => exact .init h1 h2 h3 (hc.trans h4) h5
  | zero h1 h2 h3 h4 h5 => exact .zero h1 h2 h3 (hc.trans h4) h5

/-- A stuttering step of the target. -/
def Stutter (S : St) (K : Lc.Cont) : Prop := (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')

/-- **The target's stuttering steps** are matched by no C step. -/
theorem stmt_stutter {i S K a' stk' m' s k a stk m log l t'}
    (hms : MS EM ps us i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') (hs : Stutter S K) :
    l = none ∧ Reach EM ps us E i (.stmt s k a stk m, log) l t' := by
  obtain ⟨rfl, S', K', rfl, hc, hm⟩ := stutter_cfg h hs
  refine ⟨rfl, ?_⟩
  cases hms with
  | stmt hA hX hV hst hi hstk hd => exact reach_stay (.stmt hA hX hV (hst.cfg hc) (Nat.le_refl _) hstk hd) (by omega)

/-- **The target at an atom of its code**, or at `skip` before a
boundary. -/
theorem atom_cfg {S : St} {K : Lc.Cont} (hn : ¬ Stutter S K) :
    (S = .skip ∧ Boundary K ∧ cfg S K = ([], K)) ∨
      (S ≠ .skip ∧ (∀ a b, S ≠ .seq a b) ∧ cfg S K = (S :: (kflat K).1, (kflat K).2)) := by
  by_cases hS : S = .skip
  · subst hS
    have hb : Boundary K := by
      cases K with
      | seq s k' => exact absurd (.inr ⟨rfl, s, k', rfl⟩) hn
      | _ => trivial
    refine .inl ⟨rfl, hb, ?_⟩
    simp [cfg, flatS, kflat_of_boundary hb]
  · have hq : ∀ a b, S ≠ .seq a b := fun a b he => hn (.inl ⟨a, b, he⟩)
    refine .inr ⟨hS, hq, ?_⟩
    have : flatS S = [S] := by
      cases S with
      | skip => exact absurd rfl hS
      | seq a b => exact absurd rfl (hq a b)
      | _ => rfl
    simp [cfg, this]

end VerifiedCC.Proof.Lower
