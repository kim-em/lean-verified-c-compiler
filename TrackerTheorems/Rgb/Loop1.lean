/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.MainInv

/-!
# `main`'s first loop writes the first line

    for (a = 0; a <= 255; a += 51) {
      print_rgb(blend(255, 128, 0, 0, 64, 255, a));
      putchar(a == 255 ? '\n' : ' ');
    }

After `j` passes, `a` holds `51 j` and the calls of `putchar` for the
first `j` pieces of the line are made (`out1 j`). The loop runs by
induction on the passes left (`loop1_spec`). In each pass:

* the call of `blend` inside `print_rgb`'s argument runs silently
  (`exec_call1Call`, with `blend` as the callee, `blendCallee`);
* `print_rgb` makes the calls of `putchar` for the blend's text
  (`PrintSpec`);
* `putchar` is called with the separator (`exec_call1Cond`, then
  `reach_putchar`);
* then `a += 51`.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The separator after the blend at weight `a`. -/
abbrev sepCh (a : Nat) : Char := if a = 255 then '\n' else ' '

/-- The first line's piece for pass `i`: the blend at weight `51 i`,
then its separator. -/
def seg1 (i : Nat) : List Char := rgbText (blend 255 128 0 0 64 255 (51 * i)) ++ [sepCh (51 * i)]

/-- The first `j` pieces of the first line. -/
def out1 (j : Nat) : List Char := (List.range j).flatMap seg1

theorem out1_succ (j : Nat) : out1 (j + 1) = out1 j ++ seg1 j := by
  simp [out1, List.range_succ, List.flatMap_append]

theorem out1_prefix {j n : Nat} (h : j ≤ n) : ∃ rest, out1 n = out1 j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ seg1 n, by rw [out1_succ, hr, List.append_assoc]⟩

theorem blend_lt (r1 g1 b1 r2 g2 b2 alpha : Nat) : blend r1 g1 b1 r2 g2 b2 alpha < 2 ^ 32 := by
  unfold blend
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (by unfold u32; omega) (by unfold u32; omega)) (chan_lt _ _ _)

theorem line0_eq : line0 = out1 6 := by rfl

theorem sepCh_arg (a : Nat) : charArg (sepCh a) = BitVec.ofInt 32 (if a = 255 then 10 else 32) := by
  unfold sepCh; split <;> decide

section
variable {L : Linked} {E : EnvSpec} {u bb bp bc bh N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {pT' pP bT bP cT cP : QualType} {l₁ l₂ lp lb lq lc : List SrcPos}

/-- **`main`'s first loop**, after `j` passes, makes the calls of
`putchar` for the rest of the first line, or the environment idles or
breaks its contract during one; then the continuation `hk` goes on,
with `a` holding 306. -/
theorem loop1_spec (hL : Link L u bb N) (hLp : PrLink L E u bp bc bh) (hp : PrintSpec L E u bp bc bh)
    (hlt : ∀ b', b' ∈ [bb, bp, bc, bh] → b' < N) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (hP : ∀ p, WritesPre (out1 6) p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes (out1 6) evs → RInv L E u bb bp bc bh N b 306 0 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n j, j + n = 6 → ∀ M evs, RInv L E u bb bp bc bh N b (51 * j) 0 M → Writes (out1 j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (for1 pT' pP bT bP cT cP l₁ l₂ lp lb lq lc) K (mA u b) [] M, log₀ ++ evs) := by
  haveI := hLp.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  intro n
  induction n with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = 6 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_cond1 hT hi.ca l₁) (fun h1 => by simp at h1) (fun _ => h)) hP₀
      (hk evs M hw hi)
  | succ n ih =>
    intro j hj M evs hi hw
    have hj5 : j ≤ 5 := by omega
    obtain ⟨rest, hrest⟩ := out1_prefix (show j + 1 ≤ 6 by omega)
    rw [out1_succ j] at hrest
    have hPl : ∀ p, WritesPre (seg1 j) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], seg1 j, [], rfl, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_cond1 hT hi.ca l₁) (fun _ => h)
      (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `print_rgb(blend(255, 128, 0, 0, 64, 255, a));`
    refine only_exprS.reach hP₀ ?_
    have hargs : ∀ x ∈ [255, 128, 0, 0, 64, 255, 51 * j], x < 2 ^ 32 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hcs := blendCallee hL E (log₀ ++ evs) (a := mA u b) rfl hargs (es := blend1Args lb) rfl
    have hbl : ∀ M', Keeps M M' → MemOK M' → BlendBlock u bb M' := fun M' hk' _ => by
      obtain ⟨blk, hb, ha, hkd⟩ := hi.bl
      exact ⟨blk, hk'.blocks_of hi.ok.fresh hb, ha, hkd⟩
    refine Exec.reach (exec_call1Call notAsm_discard hcs hbl hi.ok
      (show refBlock (mX L u b) (.global "print_rgb" none) = some bp from hLp.resolve)
      (show refBlock (mX L u b) (.global "blend" none) = some bb from hL.resolve) (pv_blend1 hT hi.ca lb)) hP₀ ?_
    rintro _ ⟨M₁, fpa, hk₁, hok₁, hfa, rfl⟩
    have hi₁ := hi.keeps hk₁ hok₁
    have hbv := blend_lt 255 128 0 0 64 255 (51 * j)
    refine reach_ready1_internal notAsm_discard (pr_callsInternal hLp hi₁.pb)
      ⟨_, pr_callStep hLp rfl hok₁ hi₁.pb rfl hbv hfa⟩ hP₀ fun st hs => ?_
    rw [pr_callStep_inv hLp hi₁.pb hbv hs]
    have hseg : seg1 j = rgbText (blend 255 128 0 0 64 255 (51 * j)) ++ [sepCh (51 * j)] := rfl
    refine hp hW _ hbv M₁ (log₀ ++ evs) _ hok₁ hi₁.ext hi₁.pb (fun p hp' => hPl p (hseg ▸ hp'.append _))
      fun evs₁ M₂ a' hw₁ hfn hk₂ hok₂ hext₂ => ?_
    have hi₂ := hi₁.keepsE hk₂ hok₂ hext₂
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hseg ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule (fun h => exec_retVoid (by rw [hfn]; rfl) (by rw [hfn]; exact prDecl_noreturn L) h) hPa ?_
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(a == 255 ? '\n' : ' ');`
    refine only_exprS.reach hPa ?_
    obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩, -⟩ := hi₂.pb
    have hok : CondOK (mX L u b) M₂ (.mk (.cmp .eq (.unsigned 32) (rdU "a" lc[0]! lc[1]!)
        (cvI .usualArith 255 lc[2]! lc[3]!) false) tI .rvalue lc[4]!) (.mk (.intConst 10) tI .rvalue lc[5]!)
        (.mk (.intConst 32) tI .rvalue lc[6]!) tI ((if 51 * j = 255 then 1 else 0 : Int) != 0)
        (if 51 * j = 255 then 10 else 32) :=
      ⟨⟨_, pv_sepC hT hi₂.ca lc, rfl⟩, by split <;> simp_all [pureVal], ⟨.int, rfl⟩⟩
    refine Exec.reach (exec_call1Cond notAsm_discard
      (show refBlock (mX L u b) (.global "putchar" none) = some bc from hLp.resolvePc) hok _ .src) hPa ?_
    rintro _ ⟨fpa', -, rfl⟩
    refine reach_putchar hW hLp.contract hLp.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi₂.ext.callOK hd₀ rfl _) hok₂.envClosed hok₂.sharedResolved hPa ?_ ?_
    · intro sp
      rw [List.append_assoc, ← sepCh_arg]
      exact hPl _ (hseg ▸ WritesPre.call hw₁)
    intro sp hh t' knr rv ops hx hr
    rw [← sepCh_arg] at hr ⊢
    have hw' : Writes (out1 (j + 1)) (evs ++ (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg (sepCh (51 * j)))] sp,
        .extRet (some (.mk 32 rv)) ops])) := by
      rw [out1_succ, hseg]; exact hw.append (hw₁.append (Writes.single hr))
    have hi₃ := hi₂.recordExt hx
    have hPb : P (log₀ ++ evs ++ evs₁ ++ [.extCall "putchar" [.mk 32 (charArg (sepCh (51 * j)))] sp,
        .extRet (some (.mk 32 rv)) ops]) := by
      have := hPl _ (hseg ▸ WritesPre.done (hw₁.append (Writes.single (sp := sp) hr)))
      simpa only [List.append_assoc] using this
    -- `a += 51`
    have hcpd : Cpd (mX L u b) (M₂.recordExt "putchar" hh (ExtCallOK.record hx)) (lvU "a" l₂[0]!) (cvI .usualArith 51 l₂[1]! l₂[2]!)
        .add (.unsigned 32) tU .usualArith .assign b 4 false 4 ((51 * j : Nat) : Int) 51 ((51 * j : Nat) + 51 : Int)
        .uint :=
      ⟨⟨.local "a", tU, l₂[0]!, rfl, mA_a u b, rfl, declVol_mA (.inl rfl), access_tU hT, rfl⟩, hi₃.ca,
        pv_cvI hT (k := .usualArith) rfl (by decide) (by decide) _ _, ⟨rfl, rfl⟩, ⟨.uint, false, 32, rfl, rfl, by
          simp only [convInt, hT]
          show some ((((51 * j : Nat) : Int) % 2 ^ 32 + 51) % 2 ^ 32) = some (((51 * j : Nat) : Int) + 51)
          congr 1; omega⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeqEnd (exec_nullEnd (exec_nullForCompound hcpd h))))
      hPb ?_
    have hc1 : convInt L.target .uint (((51 * j : Nat) : Int) + 51) = ((51 * (j + 1) : Nat) : Int) := by
      simp only [convInt, hT]
      show (((51 * j : Nat) : Int) + 51) % 2 ^ 32 = _
      push_cast; omega
    rw [hc1]
    have := ih (j + 1) (by omega) _ _ (hi₃.storeA hlt (x' := 51 * (j + 1)) (by omega)) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

end TrackerTheorems.Rgb
