/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.MainFacts

/-!
# `main`'s loops

    for (i = 0; i < 20; i++) {
      print_ulong(v);
      putchar(i == 19 ? '\n' : ' ');
      v = v * 7 + 1;
    }
    for (i = 0; i < 100000; i++)
      sum += (unsigned long)i * (unsigned long)i;

The first, by induction on the passes left (`loop1_spec`), with `MInv`
for `v` holding `val j`, `sum` 0 and `i` `j`, the calls of `putchar` for
the first `j` pieces made (`pieces j`): `print_ulong(v)` makes the
calls for `val j` in decimal (`reach_puReady`), `putchar` is called
with the separator (`exec_call1Cond`, `reach_pcReady`), and `v` takes
the next value. The second makes no call, a silent segment
(`loop2_spec`), with `sum` holding `sumSq j`, which stays below `2 ^ 64`
(`sumSq_lt`), so the `unsigned long` sum does not wrap.
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The first loop, at the positions `P` of `mainBody_body`. -/
abbrev for1 (puT puP pcT pcP : QualType) (P : List SrcPos) : Stmt :=
  .for (some (condI 20 P[7]! P[8]! P[9]! P[10]!)) (some (stepI P[11]! P[12]!)) (body1 puT puP pcT pcP (P.drop 13))
    .expr

/-- The second loop, at the positions `P` of `mainBody_body`. -/
abbrev for2 (P : List SrcPos) : Stmt :=
  .for (some (condI 100000 P[41]! P[42]! P[43]! P[44]!)) (some (stepI P[45]! P[46]!)) (.expr (sumAdd (P.drop 47)))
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
    charArg (if j = 19 then '\n' else ' ') = BitVec.ofInt 32 (if j = 19 then 10 else 32) := by
  split <;> decide

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {b : BlockId}

theorem inc_i {M : Mem} {x s j : Nat} (h : MInv L E u bB bL bP bc bn bp b x s j M) (hj : j < 100000) (l : SrcPos) :
    Inc ⟨L, mA u b⟩ M (.mk (.var (.local "i")) tInt .lvalue l) true (.signed 32) tInt (b + 2) 4 true 4
      (j : Int) ((j : Int) + 1) .int :=
  ⟨⟨.local "i", tInt, l, rfl, refBlock_i, rfl, rfl, access_int h.target, rfl⟩, h.ci,
    ⟨.int, true, 32, rfl, rfl, by
      rw [convInt_int h.target (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩

theorem conv_succ (hT : L.target = Target.x86_64_linux) {j : Nat} (hj : j < 100000) :
    convInt L.target .int ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by
  rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl

variable {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {puT puP pcT pcP : QualType}
  {l : List SrcPos}

/-- **`main`'s first loop**, after `j` passes, makes the calls of
`putchar` for the rest of the first line, or the environment idles or
breaks its contract during one; then the continuation `hk` goes on, with
`v` holding `val 20` and `i` holding 20. -/
theorem loop1_spec (hL : DLink L E u bB bL bP bc bn bp) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (hP : ∀ p, WritesPre firstLine p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes firstLine evs → MInv L E u bB bL bP bc bn bp b (val 20) 0 20 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n j, j + n = 20 → ∀ M evs, MInv L E u bB bL bP bc bn bp b (val j) 0 j M → Writes (pieces j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt (for1 puT puP pcT pcP l) K (mA u b) [] M, log₀ ++ evs) := by
  have hT := hL.target
  haveI := hL.pre
  intro n
  induction n with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = 20 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_condI hT hi.ci 20 _ _ _ _) (fun h1 => by simp at h1) (fun _ => h))
      hP₀ (hk evs M hw hi)
  | succ n ih =>
    intro j hj M evs hi hw
    have hj19 : j ≤ 19 := by omega
    obtain ⟨rest, hrest⟩ := pieces_prefix (show j + 1 ≤ 20 by omega)
    rw [pieces_succ j] at hrest
    have hPl : ∀ p, WritesPre (piece j) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [firstLine, hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], piece j, [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_condI hT hi.ci 20 _ _ _ _) (fun _ => h)
      (fun h0 => by simp [show (j : Int) < 20 by omega] at h0)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `print_ulong(v);`
    refine only_exprS.reach hP₀ ?_
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hL.rPu)
      (pv_rdLoc (by simp) refBlock_v (access_ulong hT) rfl hi.cv _ _) _ .src) hP₀ ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    refine reach_puReady hL hW hi rfl (val_lt j) hfa (fun p hp => hPl p (hp.append _)) fun evs₁ M₁ hw₁ hi₁ => ?_
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ ((WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(i == 19 ? '\n' : ' ');`
    refine only_exprS.reach hPa ?_
    have hok : CondOK ⟨L, mA u b⟩ M₁ (.mk (.cmp .eq (.signed 32) (rdL "i" tInt (l.drop 13 |>.drop 7)[0]!
        (l.drop 13 |>.drop 7)[1]!) (cI 19 (l.drop 13 |>.drop 7)[2]!) false) tInt .rvalue (l.drop 13 |>.drop 7)[3]!)
        (cI 10 (l.drop 13 |>.drop 7)[4]!) (cI 32 (l.drop 13 |>.drop 7)[5]!) tInt
        ((if j = 19 then 1 else 0 : Int) != 0) (if j = 19 then 10 else 32) :=
      ⟨⟨_, pv_eq19 hT hi₁.ci _ _ _ _, rfl⟩, by by_cases h : j = 19 <;> simp [h] <;> rfl, ⟨.int, rfl⟩⟩
    refine Exec.reach (exec_call1Cond notAsm_discard (refBlock_global_m hL.rPc) hok _ .src) hPa ?_
    rintro _ ⟨fpa', hfa', rfl⟩
    refine reach_pcReady hL hW hi₁ rfl (sep_arg j) hfa'
      (fun p hp => by rw [List.append_assoc]; exact hPl _ (hp.prepend hw₁)) fun evs₂ M₂ hw₂ hi₂ => ?_
    have hw' : Writes (pieces (j + 1)) (evs ++ (evs₁ ++ evs₂)) := by
      rw [pieces_succ, piece]; exact hw.append (hw₁.append hw₂)
    have hPb : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
      have := hPl _ (WritesPre.done (hw₁.append hw₂))
      simpa only [List.append_assoc] using this
    refine reach_of_rule exec_nullSeq hPb ?_
    -- `v = v * 7 + 1;`
    refine reach_of_rule (exec_assignStmt ⟨⟨.local "v", tULong, _, rfl, refBlock_v, rfl, rfl, access_ulong hT⟩,
      cellAt_of_cellVal hi₂.cv, pv_nextV hT hi₂.cv _⟩) hPb ?_
    have hi₃ := hi₂.storeV (x' := val (j + 1)) (val_lt _)
    -- `i++`
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec (inc_i hi₃ (by omega) _) h)))
      hPb ?_
    rw [conv_succ hT (by omega)]
    have := ih (j + 1) (by omega) _ _ (hi₃.storeI (i' := j + 1) (by omega)) hw'
    simp only [List.append_assoc] at this ⊢; exact this

/-- **`main`'s second loop**, after `j` passes, makes the rest of them
and reaches the continuation (`hk`) with `sum` holding `sumSq 100000`
and `i` holding 100000. -/
theorem loop2_spec {log : List Event} {stk : List Frame} {Q : State → Prop} {x : Nat}
    (hT : L.target = Target.x86_64_linux)
    (hk : ∀ M, MInv L E u bB bL bP bc bn bp b x (sumSq 100000) 100000 M →
      Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n j, j + n = 100000 → ∀ M, MInv L E u bB bL bP bc bn bp b x (sumSq j) j M →
      Exec L E log Q (.stmt (for2 l) K (mA u b) stk M) := by
  intro n
  induction n with
  | zero =>
    intro j hj M hi
    obtain rfl : j = 100000 := by omega
    exact exec_for (pv_condI hT hi.ci 100000 _ _ _ _) (fun h1 => by simp at h1) fun _ => hk M hi
  | succ n ih =>
    intro j hj M hi
    have hj' : j < 100000 := by omega
    refine exec_for (pv_condI hT hi.ci 100000 _ _ _ _) (fun _ => ?_)
      (fun h0 => by simp [show (j : Int) < 100000 by omega] at h0)
    have hs₀ := sumSq_lt (show j ≤ 100000 by omega)
    have hs₁ := sumSq_lt (show j + 1 ≤ 100000 by omega)
    have hcpd : Cpd ⟨L, mA u b⟩ M (.mk (.var (.local "sum")) tULong .lvalue (l.drop 47)[0]!)
        (.mk (.arith .mul (.unsigned 64) (castI (l.drop 47)[1]! (l.drop 47)[2]! (l.drop 47)[3]!)
          (castI (l.drop 47)[4]! (l.drop 47)[5]! (l.drop 47)[6]!) false) tULong .rvalue (l.drop 47)[7]!)
        .add (.unsigned 64) tULong .usualArith .assign (b + 1) 8 false 8 ((sumSq j : Nat) : Int) ((j * j : Nat) : Int)
        ((sumSq (j + 1) : Nat) : Int) .ulong :=
      ⟨⟨.local "sum", tULong, _, rfl, refBlock_sum, rfl, rfl, access_ulong hT, rfl⟩, hi.cs, pv_sq hT hj' hi.ci _,
        ⟨rfl, rfl⟩, ⟨.ulong, false, 64, rfl, rfl, by
          rw [convInt_ulong hT (by omega) (by omega), intArith_add_unsigned]
          have e : ((sumSq (j + 1) : Nat) : Int) = ((sumSq j : Nat) : Int) + ((j * j : Nat) : Int) := by
            simp only [sumSq]; push_cast; rfl
          rw [e, Int.emod_eq_of_lt (by omega) (by rw [← e]; exact_mod_cast hs₁)]⟩⟩
    refine exec_compoundStmt hcpd ?_
    rw [convInt_ulong hT (by omega) (by exact_mod_cast hs₁)]
    have hi₁ := hi.storeS hs₁
    refine exec_nullForIncDec (inc_i hi₁ hj' _) ?_
    rw [conv_succ hT hj']
    exact ih (j + 1) (by omega) _ (hi₁.storeI (i' := j + 1) (by omega))
end

end TrackerTheorems.Digits
