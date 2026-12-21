/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainInv
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.Internal

/-!
# The calls of `print_uint` and `putchar` in `main`'s body, and the print loop

Each from a memory with `MInv`, in an activation of `main`'s body
(`MA`), back to the statement's end with `MInv`:

* a ready call of `print_uint` with the argument `v` makes the calls of
  `putchar` for `v` in decimal (`reach_puReadyM`, by `pu_spec`);
* a ready call of `putchar` with the code of `ch` makes the call for
  `ch` (`reach_pcReadyM`, by `reach_putchar`).

The print loop

    for (i = 0; i < 10; i++) {
      print_uint(heap[i * (N / 10)].key);
      putchar(i == 9 ? '\n' : ' ');
    }

makes the calls for line 0 (`print_loop`), by induction on the passes
left, with `i` holding `j` and the calls for the first `j` pieces made
(`pieces j`): pass `j` prints the key of the sorted record `500 j`
(`mpv_printArg`), then the separator (`exec_call1Cond`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bp bc bs bh : Nat} {b : BlockId} {A : Act} {x sr sm : Nat} {i : Int}
  {n : Option Int} {a : Arr} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `print_uint`** (module documentation). -/
theorem reach_puReadyM (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hA : MA u b A)
    (hi : MInv L E u bp bc bs bh b x sr sm i n a M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .ulong) {v : Nat}
    (hv : v < 2 ^ 64) {fpa : Footprint} (hfa : Reads fpa) (hP : ∀ p, WritesPre (decimal v) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal v) evs → MInv L E u bp bc bs bh b x sr sm i n a M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K A [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (puReady t lv pT lf e bp (v : Int) fpa) .discard K A [] M, log) := by
  haveI := hLp.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal v, [], rfl, .nil, .inl rfl⟩
  have h0 : (0 : Int) ≤ v := by omega
  have h1 : (v : Int) < 2 ^ 64 := by exact_mod_cast hv
  refine reach_ready1_internal notAsm_discard hfa (pu_callsInternal hLp hi.pb)
    ⟨_, pu_callStep hLp hA.unit hi.ok hi.pb he h0 h1 hfa⟩ hP₀ fun st hs => ?_
  rw [pu_callStep_inv hLp hi.pb h0 h1 hs]
  refine pu_spec hLp hW v hv M log _ hi.ok hi.ext hi.pb hP fun evs M₂ hw hk₂ hok₂ hext₂ => ?_
  exact reach_of_rule (fun h => exec_retVoid (puDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs M₂ hw (hi.keepsE hk₂ hok₂ hext₂))

/-- **A ready call of `putchar`** (module documentation). -/
theorem reach_pcReadyM (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hA : MA u b A)
    (hi : MInv L E u bp bc bs bh b x sr sm i n a M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int}
    {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w) {fpa : Footprint} (hfa : Reads fpa)
    (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → MInv L E u bp bc bs bh b x sr sm i n a M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K A [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (ready1 (.global "putchar" none) t lv pT lf e pcFty false tInt bc w fpa) .discard K A [] M, log) := by
  haveI := hLp.pre
  have hT := hi.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  obtain ⟨-, blkc, hbc, halc, hkc⟩ := hi.pb
  have hP₀ : P log := by simpa using hP [] ⟨[], [ch], [], rfl, .nil, .inl rfl⟩
  have hok : ∃ h t' knr, ExtCallOK L E M A.unit "putchar" pcFty [e.ty.ty] [.int w] h t' knr := by
    rw [he, hA.unit]; exact hi.ext.callOK hd₀ rfl _
  refine reach_putchar hW hLp.contract hLp.noret notAsm_discard hfa ⟨blkc, hbc, halc, hkc⟩ he (scalar_int hT)
    (signed_int hT) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he, hA.unit] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw)) (hk _ _ hw (hi.bindExt hx))
end

theorem pieces_prefix {j m : Nat} (h : j ≤ m) : ∃ rest, pieces m = pieces j ++ rest := by
  induction m with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ m ih =>
    by_cases e : j = m + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ piece m, by rw [pieces_succ, hr, List.append_assoc]⟩

theorem sep_arg (j : Nat) :
    charArg (if j = 9 then '\n' else ' ') = BitVec.ofInt 32 (if j = 9 then 10 else 32) := by
  split <;> decide

section
variable {L : Linked} {E : EnvSpec} {u bp bc bs bh : Nat} {b : BlockId} {A : Act} {x sr sm : Nat}
  {n : Option Int} {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont}
  {puT puP pcT pcP : QualType} {lc : List SrcPos} {l₁ l₂ : SrcPos} {lx lh : List SrcPos} {lv : SrcPos}
  {lp ls lq : List SrcPos}

/-- **`main`'s print loop**, after `j` passes, makes the calls of
`putchar` for the rest of line 0, or the environment idles or breaks its
contract during one; then the continuation `hk` goes on, with `i`
holding 10. -/
theorem print_loop (hLp : PLink L E u bp bc) (hL : SiftLink L u bs bh) (hA : MA u b A) (hW : ∀ c, PutW c → W c)
    (log₀ : List Event) (hP : ∀ p, WritesPre line0 p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes line0 evs → MInv L E u bp bc bs bh b x sr sm 10 n sorted M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K A [] M, log₀ ++ evs)) :
    ∀ k j : Nat, j + k = 10 → ∀ M evs, MInv L E u bp bc bs bh b x sr sm j n sorted M → Writes (pieces j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (printFor puT puP pcT pcP lc l₁ l₂ lx lh lv lp ls lq) K A [] M, log₀ ++ evs) := by
  have hT := hLp.target
  haveI := hLp.pre
  intro k
  induction k with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = 10 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (mpv_cmpI hT hA .lt (.inl rfl) hA.i hi.ci 10 _)
      (fun h1 => absurd (cmp10_eq (cmpNum_lt_f (show ¬ (((10 : Nat) : Int) < 10) by omega))) h1) (fun _ => h))
      hP₀ (hk evs M hw hi)
  | succ k ih =>
    intro j hj M evs hi hw
    have hj9 : j ≤ 9 := by omega
    obtain ⟨rest, hrest⟩ := pieces_prefix (show j + 1 ≤ 10 by omega)
    rw [pieces_succ j] at hrest
    have hPl : ∀ p, WritesPre (piece j) p → P (log₀ ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [line0, hrest, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], piece j, [], (List.nil_append _).symm, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (mpv_cmpI hT hA .lt (.inl rfl) hA.i hi.ci 10 _) (fun _ => h)
      (fun h0 => absurd h0 (cmp10_ne (cmpNum_lt_t (show (j : Int) < 10 by omega))))) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    have hpiece : piece j = decimal (sorted (j * 500)).1 ++ [if j = 9 then '\n' else ' '] := rfl
    -- `print_uint(heap[i * (N / 10)].key);`
    have hkey := sorted_key_lt (j * 500) (by omega)
    refine only_exprS.reach hP₀ ?_
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hA hLp.resolve)
      (mpv_printArg hL hA hi.hh hi.fits hi.ci (by omega) lx lh lv) _ .src) hP₀ ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    refine reach_puReadyM hLp hW hA hi rfl (v := (sorted (j * 500)).1) (by omega) hfa
      (fun p hp => hPl p (hpiece ▸ hp.append _)) fun evs₁ M₁ hw₁ hi₁ => ?_
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hpiece ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar(i == 9 ? '\n' : ' ');`
    refine only_exprS.reach hPa ?_
    have hok : CondOK ⟨L, A⟩ M₁ (cmpI .eq "i" 9 [ls[0]!, ls[1]!, ls[2]!, ls[3]!]) (cI 10 ls[4]!) (cI 32 ls[5]!) tInt
        ((if cmpNum .eq (j : Int) 9 then (1 : Int) else 0) != 0) (if j = 9 then 10 else 32) := by
      refine ⟨⟨_, mpv_cmpI hT hA .eq (.inl rfl) hA.i hi₁.ci 9 _, rfl⟩, ?_, ⟨.int, rfl⟩⟩
      by_cases h : j = 9
      · have : cmpNum .eq (j : Int) 9 = true := by simp [cmpNum, h]
        simp only [this, h, ↓reduceIte]; rfl
      · have : cmpNum .eq (j : Int) 9 = false := by simp [cmpNum]; omega
        simp only [this, h, ↓reduceIte]; rfl
    refine Exec.reach (exec_call1Cond notAsm_discard (refBlock_global_m hA hLp.resolvePc) hok _ .src) hPa ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    refine reach_pcReadyM hLp hW hA hi₁ rfl (sep_arg j) hfa
      (fun p hp => by rw [List.append_assoc]; exact hPl _ (hpiece ▸ hp.prepend hw₁)) fun evs₂ M₂ hw₂ hi₂ => ?_
    have hw' : Writes (pieces (j + 1)) (evs ++ (evs₁ ++ evs₂)) := by
      rw [pieces_succ, hpiece]; exact hw.append (hw₁.append hw₂)
    have hPb : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
      have := hPl _ (hpiece ▸ WritesPre.done (hw₁.append hw₂))
      simpa only [List.append_assoc] using this
    -- `i++`
    have hinc : Inc ⟨L, A⟩ M₂ (.mk (.var (.local "i")) tInt .lvalue l₁) true (.signed 32) tInt (b + 3) 4 true 4
        (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, l₁, rfl, hA.i, rfl, hA.declVol (by simp), access_int hT, rfl⟩, hi₂.ci,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))) hPb ?_
    have hc1 : convInt L.target .int ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by
      rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl
    rw [hc1]
    have := ih (j + 1) (by omega) _ _ (hi₂.storeI (i' := ((j + 1 : Nat) : Int)) (by omega) (by omega)) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

end TrackerTheorems.Heapsort
