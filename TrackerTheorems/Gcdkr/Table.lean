/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.MainCalls
import TrackerTheorems.Gcdkr.Output

/-!
# `main`'s first loop: the table

    for (i = 1; i <= 12; i++) {
      for (j = 1; j <= 12; j++) {
        print_ulong(gcd(i, j));
        putchar(j == 12 ? '\n' : ' ');
      }
    }

By induction on the passes left, for the inner loop (`row_spec`: `i`
holding `r`, `j` holding `k + 1`, the calls of `putchar` for the first
`k` entries of row `r` made, `rowText r k`) and for the outer
(`table_spec`: `i` holding `r + 1`, the first `r` rows made, `table r`).
Each inner pass writes `gcd(i, j)` in decimal (`reach_puGcd`) and the
separator (`reach_sep`), then `j++`; each outer pass sets `j` to 1, runs
the inner loop, then `i++`.
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {P : List Event → Prop}

/-- The traces of a write in progress, from those of `T`'s: `T` is
`pre ++ seg ++ rest`, `pre` written in the trace so far. -/
theorem pre_seg {T : List Char} {log₀ : List Event} (hP : ∀ p, WritesPre T p → P (log₀ ++ p))
    {pre seg rest : List Char} (h : T = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs)
    (hlog : log = log₀ ++ evs) : ∀ p, WritesPre seg p → P (log ++ p) := fun p hp => by
  rw [hlog, List.append_assoc]; exact hP _ (h ▸ (hp.append rest).prepend hw)

/-- The trace so far is allowed. -/
theorem pre_nil {T : List Char} {log₀ : List Event} (hP : ∀ p, WritesPre T p → P (log₀ ++ p))
    {pre seg rest : List Char} (h : T = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs)
    (hlog : log = log₀ ++ evs) : P log := by
  simpa using pre_seg hP h hw hlog [] ⟨[], seg, [], (List.nil_append _).symm, .nil, .inl rfl⟩
end

theorem rowText_prefix (r : Nat) {k n : Nat} (h : k ≤ n) : ∃ rest, rowText r n = rowText r k ++ rest := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : k = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ entry r (n + 1), by rw [rowText, hr, List.append_assoc]⟩

theorem table_prefix {k n : Nat} (h : k ≤ n) : ∃ rest, table n = table k ++ rest := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : k = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ rowText (n + 1) 12, by rw [table, hr, List.append_assoc]⟩

section
variable {L : Linked} {E : EnvSpec} {u bp bc bg bl N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {puT puP pcT pcP gT gP : QualType} {lp lg lq ls lj li : List SrcPos}

/-- **The inner loop**, for row `r`, after `k` passes, makes the calls of
`putchar` for the rest of the row; then the continuation `hk` goes on,
with `j` holding 13. -/
theorem row_spec (hL : MLink L E u bp bc bg bl N) (hW : ∀ c, PutW c → W c) {r l s : Nat} (hr : r ≤ 12)
    (log₀ : List Event) (hP : ∀ p, WritesPre (rowText r 12) p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes (rowText r 12) evs → MInv L E u bp bc bg bl N b r 13 l s M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n k, k + n = 12 → ∀ M evs, MInv L E u bp bc bg bl N b r (k + 1) l s M → Writes (rowText r k) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forS "j" 12 (cellS puT puP pcT pcP gT gP lp lg lq ls) lj) K (mA u b) [] M, log₀ ++ evs) := by
  have hT := hL.pl.target
  haveI := hL.pl.pre
  intro n
  induction n with
  | zero =>
    intro k hk' M evs hi hw
    obtain rfl : k = 12 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_leS hT (by simp [mNames]) (mA_j u b) hi.cj (by decide) (by decide) _)
      (fun h1 => by simp at h1) (fun _ => h)) hP₀ (hk evs M hw hi)
  | succ n ih =>
    intro k hk' M evs hi hw
    obtain ⟨rest, hrest⟩ := rowText_prefix r (show k + 1 ≤ 12 by omega)
    rw [show rowText r (k + 1) = rowText r k ++ entry r (k + 1) from rfl] at hrest
    have hPl : ∀ p, WritesPre (entry r (k + 1)) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by
      simpa using hPl [] ⟨[], entry r (k + 1), [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_leS hT (by simp [mNames]) (mA_j u b) hi.cj (by decide) (by decide) _)
      (fun _ => h) (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `print_ulong(gcd(i, j));`
    refine reach_puGcd hL hW hi (by omega) (by omega) (fun p hp => hPl p (hp.append _)) fun evs₁ M₁ hw₁ hi₁ => ?_
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ ((WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(j == 12 ? '\n' : ' ');`
    refine reach_sep hL hW hi₁ (fun p hp => by rw [List.append_assoc]; exact hPl _ (hp.prepend hw₁))
      fun evs₂ M₂ hw₂ hi₂ => ?_
    have hw' : Writes (rowText r (k + 1)) (evs ++ (evs₁ ++ evs₂)) := by
      rw [rowText, entry]; exact hw.append (hw₁.append hw₂)
    have hPb : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
      have := hPl _ (WritesPre.done (hw₁.append hw₂))
      simpa only [List.append_assoc] using this
    -- `j++`
    have hinc := incM hi₂ (x := "j") (n := 1) rfl hi₂.cj (show k + 1 + 1 < 2 ^ 64 by omega) lj[9]!
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))) hPb ?_
    rw [convInt_succ hT (show k + 1 + 1 < 2 ^ 64 by omega)]
    have := ih (k + 1) (by omega) _ _ (hi₂.store hL.lt (k := 1) (by decide) (v := k + 1 + 1) (by omega) rfl) hw'
    simp only [List.append_assoc] at this ⊢; exact this

/-- **The outer loop**, after `r` passes, makes the calls of `putchar`
for the rest of the table; then the continuation `hk` goes on, with `i`
holding 13. -/
theorem table_spec (hL : MLink L E u bp bc bg bl N) (hW : ∀ c, PutW c → W c) {l s : Nat} (log₀ : List Event)
    (hP : ∀ p, WritesPre (table 12) p → P (log₀ ++ p))
    (hk : ∀ evs M j, Writes (table 12) evs → MInv L E u bp bc bg bl N b 13 j l s M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n r, r + n = 12 → ∀ M j evs, MInv L E u bp bc bg bl N b (r + 1) j l s M → Writes (table r) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forS "i" 12 (.block #[] #[loopS "j" 12 (cellS puT puP pcT pcP gT gP lp lg lq ls) lj]) li) K (mA u b)
          [] M, log₀ ++ evs) := by
  have hT := hL.pl.target
  haveI := hL.pl.pre
  intro n
  induction n with
  | zero =>
    intro r hr M j evs hi hw
    obtain rfl : r = 12 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_leS hT (by simp [mNames]) (mA_i u b) hi.ci (by decide) (by decide) _)
      (fun h1 => by simp at h1) (fun _ => h)) hP₀ (hk evs M j hw hi)
  | succ n ih =>
    intro r hr M j evs hi hw
    obtain ⟨rest, hrest⟩ := table_prefix (show r + 1 ≤ 12 by omega)
    rw [show table (r + 1) = table r ++ rowText (r + 1) 12 from rfl] at hrest
    have hPl : ∀ p, WritesPre (rowText (r + 1) 12) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by
      simpa using hPl [] ⟨[], rowText (r + 1) 12, [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_leS hT (by simp [mNames]) (mA_i u b) hi.ci (by decide) (by decide) _)
      (fun _ => h) (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `j = 1;`
    refine reach_of_rule (exec_assignStmt (asgM hi (x := "j") (n := 1) rfl (by decide) (k := 1) (by decide)
      (by decide) [lj[0]!, lj[1]!, lj[2]!, lj[3]!])) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    have hi₁ := hi.store hL.lt (k := 1) (by decide) (v := 1) (by decide) rfl
    -- The inner loop.
    rw [show log₀ ++ evs = log₀ ++ evs ++ ([] : List Event) from (List.append_nil _).symm]
    refine row_spec hL hW (r := r + 1) (by omega) (log₀ ++ evs) hPl (fun evs₁ M₁ hw₁ hi₁' => ?_) 12 0 rfl _ [] hi₁
      .nil
    have hw' : Writes (table (r + 1)) (evs ++ evs₁) := by rw [table]; exact hw.append hw₁
    have hPb : P (log₀ ++ evs ++ evs₁) := hPl _ (WritesPre.done hw₁)
    -- `i++`
    have hinc := incM hi₁' (x := "i") (n := 0) rfl hi₁'.ci (show r + 1 + 1 < 2 ^ 64 by omega) li[9]!
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeqEnd (exec_nullEnd
      (exec_nullForIncDec hinc h))))) hPb ?_
    rw [convInt_succ hT (show r + 1 + 1 < 2 ^ 64 by omega)]
    have := ih (r + 1) (by omega) _ _ _ (hi₁'.store hL.lt (k := 0) (by decide) (v := r + 1 + 1) (by omega) rfl) hw'
    simp only [List.append_assoc, Nat.add_zero] at this ⊢; exact this
end

end TrackerTheorems.Gcdkr
