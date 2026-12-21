/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.MainCalls
import TrackerTheorems.Isqrt.Output
import TrackerTheorems.Logic.CompoundCallN

/-!
# `main`'s loops

    for (n = 1; n <= 1000000000000UL; n *= 10) {
      print_ulong(isqrt(n));
      putchar(n == 1000000000000UL ? '\n' : ' ');
    }
    for (n = 0; n < 1000000; n++)
      sum += isqrt(n);

* `line_spec`, the first loop, by induction on the passes left: with
  `n` holding `10 ^ k`, `k ≤ 13`, the calls of `putchar` for the first
  `k` entries made (`line0 k`). A pass, for `k ≤ 12`, writes
  `isqrtN (10 ^ k)` in decimal (`reach_puIsqrt`; `10 ^ k < 2 ^ 63`) and
  the separator (`reach_sep`: `10 ^ k` is `10 ^ 12` exactly when
  `k = 12`), then `n *= 10` stores `10 ^ (k + 1)`, below `2 ^ 64`, so with
  no wrap (C17 6.2.5p9). At `k = 13` the test fails.
* `sum_spec`, the second loop, which makes no call of `putchar`, so is a
  silent segment (`Exec`), by induction on the passes left: with `n`
  holding `k` and `sum` holding `sumTo k`; the compound assignment,
  whose right operand is the call (`exec_cpdCallR`, with `isqrtCallee`),
  adds `isqrtN k` without wrapping, since the sum is at most `k * k`
  (`sumTo_lt`). The sum is never evaluated: it is `sumTo 1000000`,
  whatever its value.
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem pow_le_top {k : Nat} (hk : k ≤ 12) : 10 ^ k ≤ 1000000000000 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) (by decide)

/-- The separator after `10 ^ k`: a newline exactly when `k = 12`. -/
theorem sep_eq {k : Nat} (hk : k ≤ 12) :
    (if 10 ^ k = 1000000000000 then '\n' else ' ') = if k = 12 then '\n' else ' ' := by
  by_cases e : k = 12
  · subst e; rfl
  · have : 10 ^ k < 10 ^ 12 := Nat.pow_lt_pow_right (by decide) (by omega)
    simp only [show 10 ^ k ≠ 1000000000000 by omega, e, ↓reduceIte]

section
variable {L : Linked} {E : EnvSpec} {u bp bc bi N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {puT puP pcT pcP iT iP : QualType} {lt lm lp li lq ls : List SrcPos}

/-- **The first loop**, after `k` passes, makes the calls of `putchar`
for the rest of `line0 13`; then the continuation `hk` goes on. -/
theorem line_spec (hL : MLink L E u bp bc bi N) (hW : ∀ c, PutW c → W c) {s : Nat} (log₀ : List Event)
    (hP : ∀ p, WritesPre (line0 13) p → P (log₀ ++ p))
    (hk : ∀ evs M n, Writes (line0 13) evs → MInv L E u bp bc bi N b n s M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ r k, k + r = 13 → ∀ M evs, MInv L E u bp bc bi N b (10 ^ k) s M → Writes (line0 k) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (for1 puT puP pcT pcP iT iP lt lm lp li lq ls) K (mA u b) [] M, log₀ ++ evs) := by
  have hT := hL.pl.target
  haveI := hL.pl.pre
  intro r
  induction r with
  | zero =>
    intro k hk' M evs hi hw
    obtain rfl : k = 13 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_leTop hT hi.cn lt)
      (fun h1 => by simp at h1) (fun _ => h)) hP₀ (hk evs M _ hw hi)
  | succ r ih =>
    intro k hk' M evs hi hw
    have hk12 : k ≤ 12 := by omega
    have hle := pow_le_top hk12
    obtain ⟨rest, hrest⟩ := line0_prefix (show k + 1 ≤ 13 by omega)
    rw [show line0 (k + 1) = line0 k ++ entry k from rfl] at hrest
    have hPl : ∀ p, WritesPre (entry k) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by
      simpa using hPl [] ⟨[], entry k, [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_leTop hT hi.cn lt) (fun _ => h)
      (fun h0 => by simp [hle] at h0)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `print_ulong(isqrt(n));`
    have hentry : entry k = decimal (isqrtN (10 ^ k)) ++ [if 10 ^ k = 1000000000000 then '\n' else ' '] := by
      rw [entry, sep_eq hk12]
    refine reach_puIsqrt hL hW hi (by omega) (fun p hp => hPl p (hentry ▸ hp.append _)) fun evs₁ M₁ hw₁ hi₁ => ?_
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hentry ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(n == 1000000000000UL ? '\n' : ' ');`
    refine reach_sep hL hW hi₁ (fun p hp => by rw [List.append_assoc]; exact hPl _ (hentry ▸ hp.prepend hw₁))
      fun evs₂ M₂ hw₂ hi₂ => ?_
    have hw' : Writes (line0 (k + 1)) (evs ++ (evs₁ ++ evs₂)) := by
      rw [line0, hentry]; exact hw.append (hw₁.append hw₂)
    have hPb : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
      have := hPl _ (hentry ▸ WritesPre.done (hw₁.append hw₂))
      simpa only [List.append_assoc] using this
    -- `n *= 10`
    have h10 : 10 ^ k * 10 < 2 ^ 64 := by omega
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForCompound (mulM hi₂ h10 lm) h))) hPb ?_
    rw [convInt_nat hT h10]
    have := ih (k + 1) (by omega) _ _
      (hi₂.store hL.lt (k := 0) (by decide) (v := 10 ^ k * 10) h10 (by rw [Nat.pow_succ]; rfl)) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bp bc bi N : Nat} {b : BlockId} {stk : List Frame}
  {K : Cont} {Q : State → Prop} {iT iP : QualType} {lt lc ls li : List SrcPos}

/-- **The second loop**, after `k` passes, makes the rest of them and
reaches the continuation (`hk`) with `n` holding 1000000 and `sum`
holding `sumTo 1000000`. -/
theorem sum_spec [E.PreTrue] (hL : MLink L E u bp bc bi N)
    (hk : ∀ M, MInv L E u bp bc bi N b 1000000 (sumTo 1000000) M → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ r k, k + r = 1000000 → ∀ M, MInv L E u bp bc bi N b k (sumTo k) M →
      Exec L E log Q (.stmt (for2 iT iP lt lc ls li) K (mA u b) stk M) := by
  have hT := hL.pl.target
  intro r
  induction r with
  | zero =>
    intro k hk' M hi
    obtain rfl : k = 1000000 := by omega
    exact exec_for (pv_ltM hT hi.cn _) (fun h1 => by simp at h1) fun _ => hk M hi
  | succ r ih =>
    intro k hk' M hi
    refine exec_for (pv_ltM hT hi.cn _) (fun _ => ?_) (fun h0 => by simp [show k < 1000000 by omega] at h0)
    -- `sum += isqrt(n);`
    refine only_exprS.exec ?_
    have hs₁ : sumTo (k + 1) < 2 ^ 64 := sumTo_lt (by omega)
    have hs₀ : sumTo k < 2 ^ 64 := sumTo_lt (by omega)
    have hcs := isqrtCallee hL.il E log (a := mA u b) rfl (n := k) (by omega)
      (es := #[rdU "n" li[2]! li[3]!]) (args_ty _ _ _)
    have hcpd : CpdV (mX L u b) M (lvU "sum" ls[0]!) .add (.unsigned 64) tULong .usualArith .assign (b + 1) 8 false 8
        ((sumTo k : Nat) : Int) ((isqrtN k : Nat) : Int) ((sumTo (k + 1) : Nat) : Int) .ulong :=
      ⟨⟨.local "sum", tULong, ls[0]!, rfl, mA_sum u b, rfl, declVol_mA (by simp [mNames]), access_ulong hT, rfl⟩,
        hi.cs, ⟨rfl, rfl⟩, ⟨.ulong, false, 64, rfl, rfl, by
          rw [convInt_ulong hT (by omega) (by omega)]
          show some (wrapU 64 _) = _
          have heq : sumTo (k + 1) = sumTo k + isqrtN k := rfl
          rw [heq] at hs₁
          rw [wrapU_of_lt (by omega) (by omega), heq]
          push_cast; rfl⟩⟩
    refine (exec_cpdCallR notAsm_discard hcs.toR hi.ib hi.ok hcpd
      (fun M' hk' => hk'.old _ (by have := hi.next; bomega)) (refBlock_global_m hL.il.resolve)
      (argVals_n hT hi.cn _ _)).bind ?_
    rintro _ ⟨M₁, fp, hk₁, hok₁, rfl⟩
    rw [convInt_nat hT hs₁]
    have hi₁ := (hi.keeps hk₁ hok₁).store hL.lt (k := 1) (by decide) hs₁ rfl
    refine only_discardV.exec ?_
    -- `n++`
    have hinc := incM hi₁ (show k + 1 < 2 ^ 64 by omega) lc[0]!
    refine exec_nullForIncDec hinc ?_
    rw [convInt_succ hT (show k + 1 < 2 ^ 64 by omega)]
    exact ih (k + 1) (by omega) _ (hi₁.store hL.lt (k := 0) (by decide) (v := k + 1) (by omega) rfl)
end

end TrackerTheorems.Isqrt
