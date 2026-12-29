/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmt
import VerifiedCC.Proof.Lower.SEMatch

/-!
# Step lemmas: statements, the end of a statement

The steps from a C statement state at `null` (a statement has ended),
related by `StRAt.run` or `StRAt.ahead`: the end of the function body
(`nullStop`), of a compound statement's statement (`nullSeq`,
`nullSeqEnd`, C's silent steps, then the step lemmas of the next
statement: `StmtIH`), of a block (`nullEnd`), of a loop's body (the
target's `skipBlock`, to `StRAt.ahead`; what follows is in
`SimStmtExpr.lean`, `null_ahead`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}
variable {bf : Bool}

/-- The statement step lemmas, for the C states of measure below `n`. -/
def StmtIHAt (F : Progress.Flags) (bf : Bool) (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) (n : Nat) : Prop :=
  ∀ {log i S K a' stk' m' s k a stk m l t'}, CMeas (.stmt s k a stk m) < n →
    MSAt EM ps us F.fl i (.stmt S K a' stk' m') (.stmt s k a stk m) → InvAt F ps (.stmt s k a stk m) bf →
    (bf = true → BfSafeFrom (srcL ps) E (.stmt s k a stk m, log)) → LcRes (.stmt S K a' stk' m') →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → ReachAt F.fl EM ps us E i (.stmt s k a stk m, log) l t'

/-- `StmtIHAt` without the floats slice. -/
abbrev StmtIH := StmtIHAt ⟨false, false, false, false, false⟩ false

/-- C's silent step to a statement state of smaller measure that matches
the same target state. -/
theorem StmtIHAt.via {am : Bool} {vo : Bool} {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf EM ps us E n) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {log i S K a' stk' m' s₀ s k a stk m l t'}
    (hst : C.Step (srcL ps) E log s₀ none (.stmt s k a stk m)) (hlt : CMeas (.stmt s k a stk m) < n)
    (hms : MSAt EM ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps s₀ bf) (hbs : bf = true → BfSafeFrom (srcL ps) E (s₀, log))
    (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') : ReachAt fl EM ps us E i (s₀, log) l t' :=
  Reach.prepend (cstar1 hst) (IH hlt hms (InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv) (fun hb => (hbs hb).star (cstar1 hst)) hlr h)

/-- `StmtIHAt.via` without the floats slice. -/
theorem StmtIH.via {n : Nat} (IH : StmtIH EM ps us E n) (hS : Setting ps us) {log i S K a' stk' m' s₀ s k a stk m l t'}
    (hst : C.Step (srcL ps) E log s₀ none (.stmt s k a stk m)) (hlt : CMeas (.stmt s k a stk m) < n)
    (hms : MS EM ps us i (.stmt S K a' stk' m') (.stmt s k a stk m)) (hinv : Inv ps s₀)
    (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') : Reach EM ps us E i (s₀, log) l t' :=
  StmtIHAt.via IH hS hst hlt hms hinv nofun hlr h

theorem skip_of_cfg_nil {S : St} {K B : Lc.Cont} (hn : ¬ Stutter S K) (h : cfg S K = ([], B)) : S = .skip ∧ K = B := by
  rcases atom_cfg hn with ⟨rfl, -, hc⟩ | ⟨-, -, hc⟩ <;> rw [hc] at h
  · cases h; exact ⟨rfl, rfl⟩
  · simp at h

theorem head_of_cfg {S a : St} {K B : Lc.Cont} {L : List St} (hn : ¬ Stutter S K) (h : cfg S K = (a :: L, B)) :
    S = a ∧ kflat K = (L, B) := by
  rcases atom_cfg hn with ⟨rfl, -, hc⟩ | ⟨-, -, hc⟩ <;> rw [hc] at h
  · simp at h
  · simp only [Prod.mk.injEq, List.cons.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    exact ⟨rfl, by rw [← h1, ← h2]⟩

theorem cfg_atom {a : St} (ha : flatS a = [a]) (K : Lc.Cont) : cfg a K = (a :: (kflat K).1, (kflat K).2) := by
  simp [cfg, ha]

theorem cfg_skip (K : Lc.Cont) : cfg .skip K = kflat K := by simp [cfg, flatS]

/-- The continuations of a statement state of C, in the slice: no `do`
or `for` loop. -/
theorem InvAt.goodK {am mem : Bool} {vo : Bool} {s k a stk m} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt s k a stk m) bf) :
    ∃ P B, Progress.GoodSAt ⟨fl, vo, false, am, mem⟩ P a B s bf ∧ (Progress.GoodKAt ⟨fl, vo, false, am, mem⟩ P a B k bf ∨ (k = .stop ∧ s = .null)) := by
  obtain ⟨-, -, P, B, -, hs, hk⟩ := hinv.sinv
  exact ⟨P, B, hs, hk⟩

/-- `InvAt.goodK` without the floats slice. -/
theorem Inv.goodK {s k a stk m} (hinv : Inv ps (.stmt s k a stk m)) :
    ∃ P B, Progress.GoodS P a B s ∧ (Progress.GoodK P a B k ∨ (k = .stop ∧ s = .null)) :=
  InvAt.goodK hinv

theorem goodK_seq {am mem : Bool} {vo : Bool} {P a B rest k} (h : Progress.GoodKAt ⟨fl, vo, false, am, mem⟩ P a B (.seq rest k) bf) : Progress.GoodKAt ⟨fl, vo, false, am, mem⟩ P a B k bf := h.2

/-- **The end of a statement**, related by `StRAt.run`. -/
theorem null_run {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf EM ps us E n)
    {i S K a' stk' m' k a stk m log l t' P X L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (L, B)) (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt EM ps us fl stk stk')
    (hd : DstChain a'.fn.sig.ret stk') (hlt : CMeas (.stmt .null k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt .null k a stk m), log))
    (hn : ¬ Stutter S K) (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt .null k a stk m, log) l t' := by
  cases hk with
  | stop _ _ =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_step .nullStop (.ret (i := 0) hA rfl (retVal_void _) hstk hd hm (.inr rfl))
  | @seq _ rest k' n₀ sts n₁ L' _ hsl hk' =>
    cases hsl with
    | nil =>
      refine IH.via hS (s := .null) (k := k') .nullSeqEnd ?_ (.stmt hA hX hV (.run (LowSAt.null (n := 0)) hk' (by simpa [flatS] using hc) hm) hi
        hstk hd) hinv hbs hlr h
      simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega
    | @cons _ s₁ rest' _ st₁ n₂ sts' _ hs₁ hsl' =>
      refine IH.via hS (s := s₁) (k := .seq rest' k') .nullSeq ?_
        (.stmt hA hX hV (.run hs₁ (.seq hsl' hk') (by simpa using hc) hm) hi hstk hd) hinv hbs hlr h
      simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega
  | @endBlock _ bs k' K₀ hk' =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_step .nullEnd (.stmt (i := meas .skip K₀) hA hX hV (.run (LowSAt.null (n := 0)) hk' (by simp [cfg_skip, flatS]) (hm.freeAll bs).2)
      (Nat.le_refl _) hstk hd)
  | @loopWhile _ _ _ _ _ _ _ _ _ _ K₀ hk' ht hb hK₀ =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_stay (.stmt hA hX hV (.ahead (.loopWhile hk' ht hb hK₀) trivial (cfg_skip _) hm) (Nat.le_refl _) hstk hd)
      (by have := meas_skipBlock K₀; omega)
  | @loopDo _ _ _ _ _ _ _ _ _ _ K₀ hk' hb ht hK₀ =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_stay (.stmt hA hX hV (.ahead (.loopDo hk' hb ht hK₀) trivial (cfg_skip _) hm) (Nat.le_refl _) hstk hd)
      (by have := meas_skipBlock K₀; omega)
  | @loopForTest _ _ _ _ _ _ _ _ _ _ _ _ _ K₀ _ hk' ht hb hs hK₀ =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_stay (.stmt hA hX hV (.ahead (.loopForTest hk' ht hb hs hK₀) trivial (cfg_skip _) hm) (Nat.le_refl _)
      hstk hd) (by have := meas_skipBlock K₀; omega)
  | @loopForNone _ _ _ _ _ _ _ _ _ _ K₀ _ hk' hb hs hK₀ =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_stay (.stmt hA hX hV (.ahead (.loopForNone hk' hb hs hK₀) trivial (cfg_skip _) hm) (Nat.le_refl _)
      hstk hd) (by have := meas_skipBlock K₀; omega)
  | @endSwitch X₀ k' K₀ hk' =>
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_step .nullSwitch (.stmt (i := meas .skip K₀) (X := X₀) hA hX hV (.run (LowSAt.null (n := 0)) hk'
      (by simp [cfg_skip, flatS]) hm) (Nat.le_refl _) hstk hd)
  | @stmtExpr _ body e k' _ _ hk' =>
    -- The end of a statement expression at statement position: C ends
    -- it silently (`seEnd_run`), at the same target state.
    obtain ⟨_, _, _, _, _, _, hgk⟩ := hinv.sinv
    have hh : Progress.SEHole e := by
      rcases hgk with hgk | ⟨h, -⟩
      · exact hgk.2.2.2.1
      · cases h
    rcases seEnd_run (L := srcL ps) (E := E) (a'.ctx us) a'.temps (body := body) (k := k') (a := a) (stk := stk) (m := m)
      (log := log) hh with hs | hb
    · refine Reach.prepend hs (IH ?_ (.stmt hA hX hV (.run (LowSAt.null (n := 0)) hk' (by simpa [flatS] using hc) hm) hi
        hstk hd) (InvAt.star hS.units hS.objs hS.novol hs hinv) (fun hb => (hbs hb).star hs) hlr h)
      simp only [CMeas, kMeas] at hlt ⊢; omega
    · exact .inl hb

end VerifiedCC.Proof.Lower
