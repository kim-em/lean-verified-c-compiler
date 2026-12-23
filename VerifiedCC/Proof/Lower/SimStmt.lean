/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Assemble

/-!
# Step lemmas: statements, the common part

The steps of the lowered code from a state matched to a C statement
(`MSAt.stmt`), in the terms of `StRAt fl`:

* the target's stuttering steps (`seq`, `skip` before a `seq`) keep the
  code it runs (`cfg`), so the same C state matches, with a smaller index
  (`stmt_stutter`);
* otherwise the target is at an atom of its code, or at `skip` before a
  boundary (`atom_cfg`);
* reaching from a C step, or from no C step with a smaller index
  (`reach_step`, `reach_stay`), and from C's silent steps first
  (`Reach.prepend`).

The statement step lemmas here and in `SimStmt*.lean` are at the flag
`fl` of the lowering, of the relations at that flag (`MSAt`, `StRAt`,
`InvAt fl`, `ReachAt fl`); `StmtAt.lean` puts them together at `true`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}

/-- `.void` is a value of every lowered result type. -/
theorem retVal_void : ∀ rt, RetVal rt .void
  | none => rfl
  | some (.int _ _) => by simp [RetVal, TyOK]
  | some .ptr => by simp [RetVal, TyOK]
  | some (.flt _) => by simp [RetVal, TyOK]

/-- One silent C step. -/
theorem cstar1 {s s₁ : C.State} {log : List C.Event} (h : C.Step (srcL ps) E log s none s₁) :
    Star (C.openLTS (srcL ps) E) (s, log) [] (s₁, log) := by
  simpa using Star.single (L := C.openLTS (srcL ps) E) (a := (s, log)) (b := (s₁, log)) (l := none) ⟨h, by simp⟩

/-- A C step with the target's label to a matching state. -/
theorem reach_step {i i' : Nat} {log : List C.Event} {s s₁ : C.State} {l : Option C.Event} {t' : Lc.State}
    (h : C.Step (srcL ps) E log s l s₁) (hms : MSAt EM ps us fl i' t' s₁) : ReachAt fl EM ps us E i (s, log) l t' := by
  refine .inr ⟨i', (s₁, log ++ l.toList), .inl ?_, .inl hms⟩
  simpa using Plus.step (L := C.openLTS (srcL ps) E) (s' := (s₁, log ++ l.toList)) (l := l) ⟨h, rfl⟩ (.refl _)

/-- A C step with the target's label to undefined behaviour. -/
theorem reach_wrong {i : Nat} {log : List C.Event} {s : C.State} {l : Option C.Event} {t' : Lc.State}
    (h : C.Step (srcL ps) E log s l .wrong) : ReachAt fl EM ps us E i (s, log) l t' := by
  refine .inr ⟨i, (.wrong, log ++ l.toList), .inl ?_, .inr (silentBad_wrong _)⟩
  simpa using Plus.step (L := C.openLTS (srcL ps) E) (s' := (.wrong, log ++ l.toList)) (l := l) ⟨h, rfl⟩ (.refl _)

/-- No C step, a smaller index. -/
theorem reach_stay {i i' : Nat} {log : List C.Event} {s : C.State} {t' : Lc.State}
    (hms : MSAt EM ps us fl i' t' s) (hi : i' < i) : ReachAt fl EM ps us E i (s, log) none t' :=
  .inr ⟨i', (s, log), .inr ⟨.refl _, hi⟩, .inl hms⟩

/-- **A refusal of the target** is matched by no C step, at any positive
index (`MSAt.refused` matches every C state, at the index `0`). -/
theorem reach_refused {i : Nat} {log : List C.Event} {s : C.State} (hi : 0 < i) :
    ReachAt fl EM ps us E i (s, log) none .refused :=
  reach_stay .refused hi

/-- A refusal of the target is matched by silent C steps, at every index. -/
theorem reach_refused_plus {i : Nat} {log : List C.Event} {s : C.State} {s' : C.State × List C.Event}
    (h : Plus (C.openLTS (srcL ps) E) (s, log) [] s') : ReachAt fl EM ps us E i (s, log) none .refused :=
  .inr ⟨0, s', .inl h, .inl .refused⟩

/-- **A step of the loop of a zero initialisation** still to run
(`StRAt.zeroS`, `ZeroRunS.step`) is matched by no C step, with the smaller
fuel as the index. -/
theorem zeroS_next {i N S K a' stk' m' b ty steps k a stk m log l t' P X s n₀ sts n₁ L B tgt}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hb : (a'.ctx us).slot s = some b) (his : LowIsAt fl X s ty steps n₀ sts n₁) (hk : LowKAt fl X k L B)
    (htgt : tgt = (sts.flatMap flatS ++ L, B))
    (hform : ∀ (us' : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
        a.ctx us' = a'.ctx us → a.temps = a'.temps → ∀ l t, Lc.Step us' E log (.stmt S K a stk m') l t →
          l = none ∧ ∃ S' K' ρ' mL', t = .stmt S' K' { a with temps := ρ' } stk mL')
    (hnext : ∀ (us' : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
        a.ctx us' = a'.ctx us → a.temps = a'.temps → ∀ l S' K' ρ' mL',
          Lc.Step us' E log (.stmt S K a stk m') l (.stmt S' K' { a with temps := ρ' } stk mL') →
          ZeroRunS (a'.ctx us) tgt m N S' K' ρ' mL')
    (hN : N + 1 ≤ i) (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hr : ActRes a'.fn a'.temps S K) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    l = none ∧ ReachAt fl EM ps us E i (.stmt .null (.initRest b ty steps k) a stk m, log) l t' := by
  subst htgt
  obtain ⟨rfl, S', K', ρ', mL', rfl⟩ := hform us E log a' stk' rfl rfl _ _ h
  have hz := hnext us E log a' stk' rfl rfl _ _ _ _ _ h
  exact ⟨rfl, reach_stay (.stmt (hA.temps ρ' (hA.stepStk_resTemp hr h)) hX hV (.zeroS hb his hk hz (Nat.le_refl _)) hz.meas_le hstk hd)
    (by omega)⟩

/-- **The steps of the entry of a definition whose result is returned in
memory** (`MSAt.entry`) are matched by no C step: the sequence leads to
the load (with `.seq bd Kb` as continuation), and the load, which reads
the result object's address into `resTemp` and keeps the memory, to
`.skip` in `.seq bd Kb`, already in the body's relation (`MSAt.stmt`),
each at a smaller index. -/
theorem entry_reach {i S K a' stk' m' s k a stk m log l t' P X p sl al bd Kb}
    (hp : a.resDest = some p) (hA : ActRAt fl ps us P a { a' with temps := a'.temps.set ⟨.ptr, resTemp⟩ (.ptr p) })
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hst : StRAt fl (a'.ctx us) (a'.temps.set ⟨.ptr, resTemp⟩ (.ptr p)) X (meas .skip (.seq bd Kb)) s k m .skip (.seq bd Kb) m')
    (hb : a'.fn.body = .seq (.instr (.load resTemp (.slot sl) al .plain)) bd)
    (hS : (S = a'.fn.body ∧ K = Kb) ∨ (S = .instr (.load resTemp (.slot sl) al .plain) ∧ K = .seq bd Kb))
    (hex : ∃ ρ' m'', InstrStep (a'.ctx us) a'.temps (.load resTemp (.slot sl) al .plain) m' ρ' m'')
    (huq : ∀ ρ' m'', InstrStep (a'.ctx us) a'.temps (.load resTemp (.slot sl) al .plain) m' ρ' m'' →
      ρ' = a'.temps.set ⟨.ptr, resTemp⟩ (.ptr p) ∧ m'' = m')
    (hi : meas S K ≤ i) (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    l = none ∧ ReachAt fl EM ps us E i (.stmt s k a stk m, log) l t' := by
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hb] at h hi
    cases h with
    | seq =>
      refine ⟨rfl, reach_stay (.entry hp hA hX hV hst hb (.inr ⟨rfl, rfl⟩) hex huq (Nat.le_refl _) hstk hd) ?_⟩
      simp only [meas, stSize, kSize] at hi ⊢; omega
  · cases h with
    | instr hl =>
      obtain ⟨rfl, rfl⟩ := huq _ _ hl
      refine ⟨rfl, reach_stay (.stmt hA hX hV hst (Nat.le_refl _) hstk hd) ?_⟩
      simp only [meas, stSize, kSize] at hi ⊢; omega
    | instrUB _ _ hno => exact absurd hex hno
    | vaArgPlacedUB hva => cases hva
    | vol hv => cases hv
    | volUB hv => cases hv
    | call hc => cases hc
    | callUB hc => cases hc

/-- A stuttering step of the target. -/
def Stutter (S : St) (K : Lc.Cont) : Prop := (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')

/-- **The target's stuttering steps** are matched by no C step: the
relation reads the target's code only through `cfg`, but for the loop of
a zero initialisation (`StRAt.zeroS`), whose run covers every step. -/
theorem stmt_stutter {i S K a' stk' m' s k a stk m log l t'}
    (hms : MSAt EM ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m)) (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') (hs : Stutter S K) :
    l = none ∧ ReachAt fl EM ps us E i (.stmt s k a stk m, log) l t' := by
  have hsc := stutter_cfg h hs
  cases hms with
  | entry hp hA hX hV hst hb hS hex huq hi hstk hd => exact entry_reach hp hA hX hV hst hb hS hex huq hi hstk hd h
  | stmt hA hX hV hst hi hstk hd =>
    cases hst with
    | zeroS hb his hk hz hN =>
      cases hz with
      | step _ _ hform hnext => exact zeroS_next hA hX hV hb his hk rfl hform hnext hN hstk hd hlr.1 h
      | done hc' hm' _ =>
        obtain ⟨rfl, S', K', rfl, hc, hm⟩ := hsc
        exact ⟨rfl, reach_stay (.stmt hA hX hV (.init hb his hk (hc.trans hc') hm') (Nat.le_refl _) hstk hd)
          (by omega)⟩
    | run h1 h2 h3 h4 =>
      obtain ⟨rfl, S', K', rfl, hc, hm⟩ := hsc
      exact ⟨rfl, reach_stay (.stmt hA hX hV (.run h1 h2 (hc.trans h3) h4) (Nat.le_refl _) hstk hd) (by omega)⟩
    | ahead h1 h2 h3 h4 =>
      obtain ⟨rfl, S', K', rfl, hc, hm⟩ := hsc
      exact ⟨rfl, reach_stay (.stmt hA hX hV (.ahead h1 h2 (hc.trans h3) h4) (Nat.le_refl _) hstk hd) (by omega)⟩
    | enter h1 h2 h3 h4 =>
      obtain ⟨rfl, S', K', rfl, hc, hm⟩ := hsc
      exact ⟨rfl, reach_stay (.stmt hA hX hV (.enter h1 h2 (hc.trans h3) h4) (Nat.le_refl _) hstk hd) (by omega)⟩
    | init h1 h2 h3 h4 h5 =>
      obtain ⟨rfl, S', K', rfl, hc, hm⟩ := hsc
      exact ⟨rfl, reach_stay (.stmt hA hX hV (.init h1 h2 h3 (hc.trans h4) h5) (Nat.le_refl _) hstk hd) (by omega)⟩
    | zero h1 h2 h3 h4 h5 =>
      obtain ⟨rfl, S', K', rfl, hc, hm⟩ := hsc
      exact ⟨rfl, reach_stay (.stmt hA hX hV (.zero h1 h2 h3 (hc.trans h4) h5) (Nat.le_refl _) hstk hd) (by omega)⟩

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
