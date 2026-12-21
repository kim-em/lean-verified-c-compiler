/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.MainCalls
import TrackerTheorems.Gcdkr.Output
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.CompoundCallN

/-!
# `main`'s second and third loops

    for (i = 1; i <= 40; i++)
      l = lcm(l, i);
    for (i = 1; i <= 3000; i++)
      for (j = 1; j <= 300; j++)
        sum += gcd(i, j);

They make no call of `putchar`, so each is a silent segment (`Exec`).

* `lcm_spec`, by induction on the passes left: with `i` holding `r + 1`,
  `l` holds `lcmTo r`; the call `lcm(l, i)` (`exec_asgCallV`, with
  `lcmCallee`) returns `Nat.lcm (lcmTo r) (r + 1)`, which is
  `lcmTo (r + 1)`, below `2 ^ 64` for `r < 40` (`lcmTo_lt`).
* `sumRow_spec` and `sum_spec`, the inner and outer loops: with `i`
  holding `r + 1` and `j` holding `k + 1`, `sum` holds
  `gcdSum 300 r + rowSum (r + 1) k`; the compound assignment, whose right
  operand is the call (`exec_cpdCallR`, with `gcdCallee`), adds
  `Nat.gcd (r + 1) (k + 1)` without wrapping, since the sum of 900000
  terms each at most 300 is below `2 ^ 64` (`sum_lt`). The sum is never
  evaluated: it is `gcdSum 300 3000`, whatever its value.
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The sum so far is below `2 ^ 64`. -/
theorem sum_lt {r k : Nat} (hr : r < 3000) (hk : k ≤ 300) : gcdSum 300 r + rowSum (r + 1) k < 2 ^ 64 := by
  have h1 := gcdSum_le 300 r
  have h2 := rowSum_le (r + 1) k
  have h3 : r * (300 * 300) ≤ 3000 * (300 * 300) := Nat.mul_le_mul_right _ (by omega)
  have h4 : k * k ≤ 300 * 300 := Nat.mul_le_mul hk hk
  omega

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bp bc bg bl N : Nat} {b : BlockId} {stk : List Frame}
  {K : Cont} {Q : State → Prop} {lT lP gT gP : QualType} {la lc ls lg lj li : List SrcPos}

/-- **The `lcm` loop**, after `r` passes, makes the rest of them and
reaches the continuation (`hk`) with `i` holding 41 and `l` holding
`lcmTo 40`. -/
theorem lcm_spec [E.PreTrue] (hL : MLink L E u bp bc bg bl N) {j s : Nat}
    (hk : ∀ M, MInv L E u bp bc bg bl N b 41 j (lcmTo 40) s M → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n r, r + n = 40 → ∀ M, MInv L E u bp bc bg bl N b (r + 1) j (lcmTo r) s M →
      Exec L E log Q (.stmt (forS "i" 40 (lcmS lT lP la lc) li) K (mA u b) stk M) := by
  have hT := hL.pl.target
  intro n
  induction n with
  | zero =>
    intro r hr M hi
    obtain rfl : r = 40 := by omega
    exact exec_for (pv_leS hT (by simp [mNames]) (mA_i u b) hi.ci (by decide) (by decide) _)
      (fun h1 => by simp at h1) fun _ => hk M hi
  | succ n ih =>
    intro r hr M hi
    refine exec_for (pv_leS hT (by simp [mNames]) (mA_i u b) hi.ci (by decide) (by decide) _) (fun _ => ?_)
      (fun h0 => by simp at h0; omega)
    -- `l = lcm(l, i);`
    refine only_exprS.exec ?_
    have hl₁ : lcmTo (r + 1) < 2 ^ 64 := lcmTo_lt (by omega)
    have hcs := lcmCallee (E := E) hL.gl log (a := mA u b) rfl (x := lcmTo r) (y := r + 1)
      (lcmTo_lt (by omega)) (by omega) (lcmTo_pos r) hl₁ (es := #[rdU "l" lc[2]! lc[3]!, rdU "i" lc[4]! lc[5]!])
      (args_ty _ _ _ _ _ _)
    have hasg : AsgVar (mX L u b) M (lvU "l" la[0]!) (b + 2) 8 false 8 :=
      ⟨⟨.local "l", tULong, la[0]!, rfl, mA_l u b, rfl, declVol_mA (by simp [mNames]), access_ulong hT⟩,
        cellAt_of_cellVal hi.cl⟩
    refine (exec_asgCallV notAsm_discard hcs (fun M' hk' _ => hi.gb.keeps hi.ok.fresh hk') hi.ok
      (fun x b' h => hi.refBlock_lt hL.globals h) hasg (refBlock_global_m hL.gl.lResolve)
      (argVals_li hT hi.cl hi.ci lc)).bind ?_
    rintro _ ⟨M₁, fp, hk₁, hok₁, rfl⟩
    have hi₁ := (hi.keeps hk₁ hok₁).store hL.lt (k := 2) (by decide) (v := lcmTo (r + 1)) hl₁ rfl
    refine only_discardV.exec ?_
    -- `i++`
    have hinc := incM hi₁ (x := "i") (n := 0) rfl hi₁.ci (show r + 1 + 1 < 2 ^ 64 by omega) li[9]!
    refine exec_nullForIncDec hinc ?_
    rw [convInt_succ hT (show r + 1 + 1 < 2 ^ 64 by omega)]
    exact ih (r + 1) (by omega) _ (hi₁.store hL.lt (k := 0) (by decide) (v := r + 1 + 1) (by omega) rfl)

/-- **The inner sum loop**, for `i` holding `r + 1`, after `k` passes,
makes the rest of them and reaches the continuation (`hk`) with `j`
holding 301 and `sum` holding `gcdSum 300 (r + 1)`. -/
theorem sumRow_spec [E.PreTrue] (hL : MLink L E u bp bc bg bl N) {r x : Nat} (hr : r < 3000)
    (hk : ∀ M, MInv L E u bp bc bg bl N b (r + 1) 301 x (gcdSum 300 (r + 1)) M →
      Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n k, k + n = 300 → ∀ M, MInv L E u bp bc bg bl N b (r + 1) (k + 1) x (gcdSum 300 r + rowSum (r + 1) k) M →
      Exec L E log Q (.stmt (forS "j" 300 (sumS gT gP ls lg) lj) K (mA u b) stk M) := by
  have hT := hL.pl.target
  intro n
  induction n with
  | zero =>
    intro k hk' M hi
    obtain rfl : k = 300 := by omega
    exact exec_for (pv_leS hT (by simp [mNames]) (mA_j u b) hi.cj (by decide) (by decide) _)
      (fun h1 => by simp at h1) fun _ => hk M hi
  | succ n ih =>
    intro k hk' M hi
    refine exec_for (pv_leS hT (by simp [mNames]) (mA_j u b) hi.cj (by decide) (by decide) _) (fun _ => ?_)
      (fun h0 => by simp at h0; omega)
    -- `sum += gcd(i, j);`
    refine only_exprS.exec ?_
    have hs₁ := sum_lt hr (show k + 1 ≤ 300 by omega)
    have hcs := gcdCallee hL.gl E log (a := mA u b) rfl (x := r + 1) (y := k + 1) (by omega) (by omega)
      (es := #[rdU "i" lg[2]! lg[3]!, rdU "j" lg[4]! lg[5]!]) (args_ty _ _ _ _ _ _)
    have hcpd : CpdV (mX L u b) M (lvU "sum" ls[0]!) .add (.unsigned 64) tULong .usualArith .assign (b + 3) 8 false 8
        ((gcdSum 300 r + rowSum (r + 1) k : Nat) : Int) ((Nat.gcd (r + 1) (k + 1) : Nat) : Int)
        ((gcdSum 300 r + rowSum (r + 1) (k + 1) : Nat) : Int) .ulong :=
      ⟨⟨.local "sum", tULong, ls[0]!, rfl, mA_sum u b, rfl, declVol_mA (by simp [mNames]), access_ulong hT, rfl⟩,
        hi.cs, ⟨rfl, rfl⟩, ⟨.ulong, false, 64, rfl, rfl, by
          have hs₀ := sum_lt hr (show k ≤ 300 by omega)
          rw [convInt_ulong hT (by omega) (by omega)]
          show some (wrapU 64 _) = _
          have heq : rowSum (r + 1) (k + 1) = rowSum (r + 1) k + Nat.gcd (r + 1) (k + 1) := rfl
          rw [heq] at hs₁
          rw [wrapU_of_lt (by omega) (by omega), heq]
          push_cast
          rw [Int.add_assoc]⟩⟩
    refine (exec_cpdCallR notAsm_discard hcs.toR hi.gb hi.ok hcpd
      (fun M' hk' => hk'.old _ (by have := hi.next; bomega)) (refBlock_global_m hL.gl.gResolve)
      (argVals_ij hT hi.ci hi.cj lg)).bind ?_
    rintro _ ⟨M₁, fp, hk₁, hok₁, rfl⟩
    rw [convInt_ulong hT (by omega) (by omega)]
    have hi₁ := (hi.keeps hk₁ hok₁).store hL.lt (k := 3) (by decide) hs₁ rfl
    refine only_discardV.exec ?_
    -- `j++`
    have hinc := incM hi₁ (x := "j") (n := 1) rfl hi₁.cj (show k + 1 + 1 < 2 ^ 64 by omega) lj[9]!
    refine exec_nullForIncDec hinc ?_
    rw [convInt_succ hT (show k + 1 + 1 < 2 ^ 64 by omega)]
    exact ih (k + 1) (by omega) _ (hi₁.store hL.lt (k := 1) (by decide) (v := k + 1 + 1) (by omega) rfl)

/-- **The outer sum loop**, after `r` passes, makes the rest of them and
reaches the continuation (`hk`) with `i` holding 3001 and `sum` holding
`gcdSum 300 3000`. -/
theorem sum_spec [E.PreTrue] (hL : MLink L E u bp bc bg bl N) {x : Nat} {lj' : List SrcPos}
    (hk : ∀ M j, MInv L E u bp bc bg bl N b 3001 j x (gcdSum 300 3000) M → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n r, r + n = 3000 → ∀ M j, MInv L E u bp bc bg bl N b (r + 1) j x (gcdSum 300 r) M →
      Exec L E log Q (.stmt (forS "i" 3000 (loopS "j" 300 (sumS gT gP ls lg) lj') li) K (mA u b) stk M) := by
  have hT := hL.pl.target
  intro n
  induction n with
  | zero =>
    intro r hr M j hi
    obtain rfl : r = 3000 := by omega
    exact exec_for (pv_leS hT (by simp [mNames]) (mA_i u b) hi.ci (by decide) (by decide) _)
      (fun h1 => by simp at h1) fun _ => hk M j hi
  | succ n ih =>
    intro r hr M j hi
    refine exec_for (pv_leS hT (by simp [mNames]) (mA_i u b) hi.ci (by decide) (by decide) _) (fun _ => ?_)
      (fun h0 => by simp at h0; omega)
    refine exec_block_nil (exec_nullSeq ?_)
    -- `j = 1;`
    refine exec_assignStmt (asgM hi (x := "j") (n := 1) rfl (by decide) (k := 1) (by decide) (by decide)
      [lj'[0]!, lj'[1]!, lj'[2]!, lj'[3]!]) (exec_nullSeq ?_)
    have hi₁ := hi.store hL.lt (k := 1) (by decide) (v := 1) (by decide) rfl
    refine sumRow_spec hL (r := r) (by omega) (fun M₁ hi₁' => ?_) 300 0 rfl _ (by simpa [rowSum] using hi₁)
    -- `i++`
    have hinc := incM hi₁' (x := "i") (n := 0) rfl hi₁'.ci (show r + 1 + 1 < 2 ^ 64 by omega) li[9]!
    refine exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc ?_))
    rw [convInt_succ hT (show r + 1 + 1 < 2 ^ 64 by omega)]
    exact ih (r + 1) (by omega) _ _ (hi₁'.store hL.lt (k := 0) (by decide) (v := r + 1 + 1) (by omega) rfl)
end

end TrackerTheorems.Gcdkr
