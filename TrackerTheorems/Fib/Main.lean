/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.MainFacts

/-!
# `main` writes `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` that write `output` (`fib 0`, …, `fib 38` in decimal, one per
line) and reaches its `return 0` (`main_spec`). Its loop runs by
induction on the iterations left (`loop_spec`); each iteration is the
call `print_ulong((unsigned long)fib(i))` (`exec_puCall`, `pu_spec`),
then `putchar('\n')`, then `i++`.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bf bp bc N : Nat} {bi : BlockId}
  {P : List Event → Prop} {W Q : State × List Event → Prop}
  {fnT pT gnT gT hnT hT' : QualType} {l lc : List SrcPos} {a b c d e f g s t : SrcPos} {K2 : Cont}

/-- The loop's statement. -/
abbrev forS (fnT pT gnT gT hnT hT' : QualType) (l lc : List SrcPos) (a b c d e f g s t : SrcPos) : Stmt :=
  .for (some (condI lc)) (some (stepI s t)) (loopBody fnT pT gnT gT hnT hT' l a b c d e f g) .expr

/-- **`main`'s loop**, from `i = j`, writes the lines `j` to 38. -/
theorem loop_spec (hL : Link L u bf N) (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (hP : ∀ p, WritesPre (outL 39) p → P (log₀ ++ p))
    (hk : ∀ evs m, Writes (outL 39) evs → LInv L E u bf bp bc N bi 39 m →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null (.seq [] K2) (mainAct u bi) [] m, log₀ ++ evs)) :
    ∀ n j, j + n = 39 → ∀ m evs, LInv L E u bf bp bc N bi j m → Writes (outL j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forS fnT pT gnT gT hnT hT' l lc a b c d e f g s t) (.seq [] K2) (mainAct u bi) [] m, log₀ ++ evs) := by
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  intro n
  induction n with
  | zero =>
    intro j hj m evs hi hw
    obtain rfl : j = 39 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    refine reach_of_rule (fun h => exec_for (pureVal_condI hT hi.cell lc) (fun h1 => by simp at h1)
      (fun _ => h)) hP₀ (hk evs m hw hi)
  | succ n ih =>
    intro j hj m evs hi hw
    have hj38 : j ≤ 38 := by omega
    obtain ⟨rest, hrest⟩ := outL_prefix (show j + 1 ≤ 39 by omega)
    rw [outL_succ j] at hrest
    -- The traces of this iteration's write in progress.
    have hPl : ∀ p, WritesPre (lineL j) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], lineL j, [], rfl, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pureVal_condI hT hi.cell lc) (fun _ => h)
      (fun h0 => by simp [hj38] at h0)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    refine only_exprS.reach hP₀ ?_
    refine Exec.reach (exec_puCall (gnT := gnT) (gT := gT) (a := a) (b := b) (c := c) (fnT := fnT) (pT := pT) (l := l)
      hL hLp.resolve hj38 hi.ok hi.cell hi.bi_lt hi.fb hi.hN) hP₀ ?_
    rintro _ ⟨m₁, fpa, hfa, hk₁, hok₁, rfl⟩
    have hi₁ := hi.keeps (KeepsE.of_keeps hk₁) hok₁ (hi.ext.of_ext hk₁.ext)
    have hfj : (fib j : Int) < 2 ^ 64 := fib_lt_ulong hj38
    refine reach_ready1_internal notAsm_discard hfa (pu_callsInternal hLp hi₁.pb)
      ⟨_, pu_callStep hLp rfl hok₁ hi₁.pb rfl (by omega) hfj hfa⟩ hP₀ fun st hs => ?_
    rw [pu_callStep_inv hLp hi₁.pb (by omega) hfj hs]
    have hlj : lineL j = digits (fib j) ++ ['\n'] := rfl
    refine pu_spec hLp hW (fib j) (by exact_mod_cast hfj) m₁ (log₀ ++ evs) _ hok₁ hi₁.ext hi₁.pb
      (fun p hp => hPl p (hlj ▸ hp.append _)) fun evs₁ m₂ hw₁ hk₂ hok₂ hext₂ => ?_
    have hi₂ := hi₁.keeps hk₂ hok₂ hext₂
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hlj ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule (fun h => exec_retVoid (puDecl_noreturn L) h) hPa ?_
    refine reach_of_rule exec_nullSeq hPa ?_
    refine only_exprS.reach hPa ?_
    obtain ⟨-, blkc, hbc, halc, hkc⟩ := hi₂.pb
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_mglobal hLp.resolvePc) (v := 10) rfl _ .src) hPa ?_
    rintro _ ⟨fpa', hfa', rfl⟩
    refine reach_putchar hW hLp.contract hLp.noret notAsm_discard hfa' ⟨blkc, hbc, halc, hkc⟩ rfl (scalar_int hT)
      (signed_int hT) rfl (by rw [hT]; rfl) (hi₂.ext.callOK hd₀ rfl _) hok₂.envClosed hPa ?_ ?_
    · rw [List.append_assoc, ← charArg_nl]
      exact hPl _ (hlj ▸ WritesPre.call hw₁)
    intro h t' knr rv ops hx hr
    rw [← charArg_nl] at hr ⊢
    have hw' : Writes (outL (j + 1)) (evs ++ (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg '\n')],
        .extRet (some (.mk 32 rv)) ops])) := by
      rw [outL_succ, hlj]; exact hw.append (hw₁.append (Writes.single hr))
    have hi₃ := hi₂.bindExt hx
    have hPb : P (log₀ ++ evs ++ evs₁ ++ [.extCall "putchar" [.mk 32 (charArg '\n')], .extRet (some (.mk 32 rv)) ops]) := by
      have := hPl _ (WritesPre.done (hlj ▸ hw₁.append (Writes.single hr)))
      simpa only [List.append_assoc] using this
    have hj1 : -2 ^ 31 ≤ (j : Int) + 1 := by omega
    have hj2 : (j : Int) + 1 < 2 ^ 31 := by omega
    have hinc : Inc (mCtx L u bi) (m₂.bindExt "putchar" h t' knr) (.mk (.var (.local "i")) tInt .lvalue s) true
        (.signed 32) tInt bi 4 true 4 (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, s, rfl, refBlock_i, rfl, declVol_i, access_int hT, rfl⟩, hi₃.cell,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))))
      hPb ?_
    rw [convInt_int hT hj1 hj2]
    have := ih (j + 1) (by omega) _ _ (hi₃.incr hj38) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

end TrackerTheorems.Fib
