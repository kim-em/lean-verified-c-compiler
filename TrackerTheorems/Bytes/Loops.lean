/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.MainCalls
import TrackerTheorems.Bytes.Output
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.CompoundCallN

/-!
# `main`'s loops

    for (k = 0; k < 8; k++) {
      print_hex(fnv1a(k));
      putchar(k == 7 ? '\n' : ' ');
    }
    for (k = 0; k < 200000; k++)
      acc ^= fnv1a(k * 2654435761UL);

By induction on the passes left: the first (`hash_spec`), with `k`
holding `j`, has made the calls of `putchar` for `hashes j`; the second
(`acc_spec`), silent, with `k` holding `j`, leaves `accTo j` in `acc`:
the compound assignment, whose right operand is the call
(`exec_cpdCallR`, with `fnCallee`), takes the exclusive-or with
`fnv (j * 2654435761 mod 2 ^ 64)` (C17 6.2.5p9, 6.5.12). `accTo 200000`
is never evaluated.
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem accTo_lt : ∀ n, accTo n < 2 ^ 32
  | 0 => by decide
  | n + 1 => Nat.xor_lt_two_pow (accTo_lt n) (fnv_lt _)

theorem hashes_prefix' {j n : Nat} (h : j ≤ n) : ∃ rest, hashes n = hashes j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ (hex8 (fnv n) ++ [if n = 7 then '\n' else ' ']), by
        rw [hashes_succ_eq, hr, List.append_assoc]⟩

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh bf N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {fT fP pT pP pcT pcP : QualType} {lp lf lk lq ls lc li : List SrcPos}

/-- **The first loop**, after `j` passes, makes the calls of `putchar` for
the rest of the hashes; then the continuation `hk` goes on, with `k`
holding 8. -/
theorem hash_spec (hL : MLink L E u bp bc bh bf N) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (hP : ∀ p, WritesPre (hashes 8) p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes (hashes 8) evs → MInv L E u bp bc bh bf N b 0 8 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n j, j + n = 8 → ∀ M evs, MInv L E u bp bc bh bf N b 0 j M → Writes (hashes j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (.for (some (ltK 8 lc)) (some (incK li)) (hashS fT fP pT pP pcT pcP lp lf lk lq ls) .expr) K
          (mA u b) [] M, log₀ ++ evs) := by
  have hT := hL.ph.hex.target
  haveI := hL.ph.hex.pre
  intro n
  induction n with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = 8 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_ltK hT hi.ck (by decide) (by decide) _)
      (fun h1 => by simp at h1) (fun _ => h)) hP₀ (hk evs M hw hi)
  | succ n ih =>
    intro j hj M evs hi hw
    obtain ⟨rest, hrest⟩ := hashes_prefix' (show j + 1 ≤ 8 by omega)
    rw [hashes_succ_eq j] at hrest
    have hPl : ∀ p, WritesPre (hex8 (fnv j) ++ [if j = 7 then '\n' else ' ']) p → P (log₀ ++ evs ++ p) :=
      fun p hp => by
        rw [List.append_assoc]; refine hP _ ?_
        rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by
      simpa using hPl [] ⟨[], _, [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_ltK hT hi.ck (by decide) (by decide) _)
      (fun _ => h) (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `print_hex(fnv1a(k));`
    refine reach_phFn hL hW hi (by omega) (fun p hp => hPl p (hp.append _)) fun evs₁ M₁ hw₁ hi₁ => ?_
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ ((WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(k == 7 ? '\n' : ' ');`
    refine reach_sep hL hW hi₁ (fun p hp => by rw [List.append_assoc]; exact hPl _ (hp.prepend hw₁))
      fun evs₂ M₂ hw₂ hi₂ => ?_
    have hw' : Writes (hashes (j + 1)) (evs ++ (evs₁ ++ evs₂)) := by
      rw [hashes_succ_eq j]; exact hw.append (hw₁.append hw₂)
    have hPb : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
      have := hPl _ (WritesPre.done (hw₁.append hw₂))
      simpa only [List.append_assoc] using this
    -- `k++`
    have hinc := incKM hi₂ (show j + 1 < 2 ^ 64 by omega) li
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))) hPb ?_
    rw [convInt_succK hT (show j + 1 < 2 ^ 64 by omega)]
    have := ih (j + 1) (by omega) _ _ (hi₂.storeK hL.lt (v := j + 1) (by omega)) hw'
    simp only [List.append_assoc] at this ⊢; exact this

/-- **The second loop**, after `j` passes, makes the rest of them,
silently, and reaches the continuation (`hk`) with `k` holding 200000
and `acc` holding `accTo 200000`. -/
theorem acc_spec (hL : MLink L E u bp bc bh bf N) {log : List Event} {Q : State → Prop} {stk : List Frame}
    {la : List SrcPos}
    (hk : ∀ M, MInv L E u bp bc bh bf N b (accTo 200000) 200000 M → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n j, j + n = 200000 → ∀ M, MInv L E u bp bc bh bf N b (accTo j) j M →
      Exec L E log Q (.stmt (.for (some (ltK 200000 lc)) (some (incK li)) (accS fT fP la lf lk) .expr) K (mA u b)
        stk M) := by
  have hT := hL.ph.hex.target
  haveI := hL.ph.hex.pre
  intro n
  induction n with
  | zero =>
    intro j hj M hi
    obtain rfl : j = 200000 := by omega
    exact exec_for (pv_ltK hT hi.ck (by decide) (by decide) _) (fun h1 => by simp at h1) fun _ => hk M hi
  | succ n ih =>
    intro j hj M hi
    refine exec_for (pv_ltK hT hi.ck (by decide) (by decide) _) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    -- `acc ^= fnv1a(k * 2654435761UL);`
    refine only_exprS.exec ?_
    have hkey : (j * 2654435761) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hcs := fnCallee hL.fl E log (a := mA u b) rfl hkey (es := #[keyE lk]) rfl
    have ha32 := accTo_lt j
    have hf32 := fnv_lt ((j * 2654435761) % 2 ^ 64)
    have hcpd : CpdV (mX L u b) M (lvV "acc" tU la[0]!) .bitXor (.unsigned 32) tU .usualArith .assign b 4 false 4
        (accTo j : Int) ((fnv ((j * 2654435761) % 2 ^ 64) : Nat) : Int) ((accTo (j + 1) : Nat) : Int) .uint :=
      ⟨⟨.local "acc", tU, la[0]!, rfl, mA_acc, rfl, declVol_mA (.inl rfl), access_tU hT, rfl⟩, hi.ca, ⟨rfl, rfl⟩,
        ⟨.uint, false, 32, rfl, rfl, by
          rw [convInt_uint hT (by omega) (by omega)]; exact intArith_bitXor_u32 ha32 hf32⟩⟩
    refine (exec_cpdCallR notAsm_discard hcs.toR hi.fb hi.ok hcpd
      (fun M' hk' => hk'.old _ (by have := hi.next; bomega)) (refBlock_global_m hL.fl.resolve)
      (by simp only [argVals, argVal, pv_keyE hT hi.ck])).bind ?_
    rintro _ ⟨M₁, fp, hk₁, hok₁, rfl⟩
    have hn32 := accTo_lt (j + 1)
    rw [convInt_uint hT (by omega) (by omega)]
    have hi₁ := (hi.keeps hk₁ hok₁).storeA hL.lt hn32
    refine only_discardV.exec ?_
    -- `k++`
    have hinc := incKM hi₁ (show j + 1 < 2 ^ 64 by omega) li
    refine exec_nullForIncDec hinc ?_
    rw [convInt_succK hT (show j + 1 < 2 ^ 64 by omega)]
    exact ih (j + 1) (by omega) _ (hi₁.storeK hL.lt (v := j + 1) (by omega))
end

end TrackerTheorems.Bytes
