/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.MainCalls
import TrackerTheorems.Logic.CallCond

/-!
# `main`'s first loop

    for (i = 0; i < 10; i++) {
      print_uint((unsigned long)rand_seeded(0, 0));
      putchar(i == 9 ? '\n' : ' ');
    }

By induction on the passes left (`loop1_spec`), with `MInv` for the
state `iter j 1` (the generator's state after `j` calls from 1), `sum`
holding 0 and `i` holding `j`, and the calls of `putchar` for the first
`j` pieces made (`pieces j`). Each pass:

* the call of `rand_seeded(0, 0)` steps the state, and `print_uint`
  makes the calls of `putchar` for its value in decimal
  (`reach_puRand`);
* `putchar` is called with the separator (`exec_call1Cond`, then
  `reach_pcReady`): a newline after the last value, a space otherwise;
* then `i++`.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The first loop, at the positions `P` of `mainBody_body`. -/
abbrev for1 (rT rP puT puP pcT pcP : QualType) (P : List SrcPos) : Stmt :=
  .for (some (condI 10 P[5]! P[6]! P[7]! P[8]!)) (some (stepI P[9]! P[10]!))
    (.block #[] #[
      .expr (puCall puT P[11]! puP P[12]! (castR #[cI 0 P[13]!, cU0 P[14]! P[15]!] rT P[16]! rP P[17]! P[18]! P[19]!)
        P[20]!),
      .expr (pcCall pcT P[21]! pcP P[22]! (sepE P[23]! P[24]! P[25]! P[26]! P[27]! P[28]! P[29]!) P[30]!)])
    .expr

theorem pieces_prefix {j n : Nat} (h : j ≤ n) : ∃ rest, pieces n = pieces j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ piece n, by rw [pieces_succ, hr, List.append_assoc]⟩

theorem sep_arg (j : Nat) :
    charArg (if j = 9 then '\n' else ' ') = BitVec.ofInt 32 (if j = 9 then 10 else 32) := by
  split <;> decide

section
variable {L : Linked} {E : EnvSpec} {u bp bc br bn : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {rT rP puT puP pcT pcP : QualType} {l : List SrcPos}

/-- **`main`'s first loop**, after `j` passes, makes the calls of
`putchar` for the rest of the first line, or the environment idles or
breaks its contract during one; then the continuation `hk` goes on, with
`next` holding `iter 10 1` and `i` holding 10. -/
theorem loop1_spec (hLp : PLink L E u bp bc) (hLr : RandLink L u br bn) (hrs : RandSpec L E u bn)
    (hW : ∀ c, PutW c → W c) (log₀ : List Event) (hP : ∀ p, WritesPre firstLine p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes firstLine evs → MInv L E u bp bc br bn b (iter 10 1) 0 10 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n j, j + n = 10 → ∀ M evs, MInv L E u bp bc br bn b (iter j 1) 0 j M → Writes (pieces j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (for1 rT rP puT puP pcT pcP l) K (mA u b) [] M, log₀ ++ evs) := by
  have hT := hLp.target
  haveI := hLp.pre
  intro n
  induction n with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = 10 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_condI hT hi.ci 10 _ _ _ _) (fun h1 => by simp at h1) (fun _ => h))
      hP₀ (hk evs M hw hi)
  | succ n ih =>
    intro j hj M evs hi hw
    have hj9 : j ≤ 9 := by omega
    obtain ⟨rest, hrest⟩ := pieces_prefix (show j + 1 ≤ 10 by omega)
    rw [pieces_succ j] at hrest
    have hPl : ∀ p, WritesPre (piece j) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [firstLine, hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], piece j, [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_condI hT hi.ci 10 _ _ _ _) (fun _ => h)
      (fun h0 => by simp [show (j : Int) < 10 by omega] at h0)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    have hpiece : piece j = decimal (value (iter (j + 1) 1)) ++ [if j = 9 then '\n' else ' '] := by rw [piece]
    -- `print_uint((unsigned long)rand_seeded(0, 0));`
    refine reach_puRand hLp hLr hrs hW hi (iter_lt j 1 (by decide)) (r := 0) (sd := 0) (by decide) (by decide)
      (by decide) (y := iter (j + 1) 1) (by simp [seedOf, iter]) (pv_args0 hT _ _ _) (args0_ty _ _ _)
      (fun p hp => hPl p (hpiece ▸ hp.append _)) fun evs₁ M₁ hw₁ hi₁ => ?_
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hpiece ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(i == 9 ? '\n' : ' ');`
    refine only_exprS.reach hPa ?_
    have hok : CondOK (mX L u b) M₁ (.mk (.cmp .eq (.signed 32) (lvI l[23]! l[24]!) (cI 9 l[25]!) false) tInt .rvalue
        l[26]!) (cI 10 l[27]!) (cI 32 l[28]!) tInt ((if j = 9 then 1 else 0 : Int) != 0) (if j = 9 then 10 else 32) :=
      ⟨⟨_, pv_eq9 hT hi₁.ci _ _ _ _, rfl⟩, by by_cases h : j = 9 <;> simp [h] <;> rfl, ⟨.int, rfl⟩⟩
    refine Exec.reach (exec_call1Cond notAsm_discard (refBlock_global_m hLp.resolvePc) hok _ .src) hPa ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    refine reach_pcReady hLp hW hi₁ rfl (sep_arg j) hfa
      (fun p hp => by rw [List.append_assoc]; exact hPl _ (hpiece ▸ hp.prepend hw₁)) fun evs₂ M₂ hw₂ hi₂ => ?_
    have hw' : Writes (pieces (j + 1)) (evs ++ (evs₁ ++ evs₂)) := by
      rw [pieces_succ, hpiece]; exact hw.append (hw₁.append hw₂)
    have hPb : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
      have := hPl _ (hpiece ▸ WritesPre.done (hw₁.append hw₂))
      simpa only [List.append_assoc] using this
    -- `i++`
    have hinc : Inc (mX L u b) M₂ (.mk (.var (.local "i")) tInt .lvalue l[9]!) true (.signed 32) tInt (b + 1) 4 true 4
        (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, l[9]!, rfl, refBlock_i, rfl, declVol_i, access_int hT, rfl⟩, hi₂.ci,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))) hPb ?_
    have hc1 : convInt L.target .int ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by
      rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl
    rw [hc1]
    have := ih (j + 1) (by omega) _ _ (hi₂.storeI (i' := j + 1) (by omega)) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

end TrackerTheorems.Lcg
