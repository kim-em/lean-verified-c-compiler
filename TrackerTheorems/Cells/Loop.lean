/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.MainInv
import TrackerTheorems.Cells.PrintCall
import TrackerTheorems.Cells.SumCall
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.CallCond

/-!
# `main`'s loops

The first loop links the pool's cells, silently:

    for (i = 0; i < N - 1; i++) {
      pool[i].is_link = 1;
      pool[i].v.next = &pool[i + 1];
    }

After `j` passes, `i` holds `j` and cells `0` to `j - 1` each link to
the next (`Links`); the loop runs by induction on the passes left
(`loop1_spec`).

The second loop makes the calls of `putchar` for the output:

    for (i = 0; i < N; i += 9) {
      print_long(sum_chain(&pool[i]));
      putchar('\n');
    }

After `k` passes, `i` holds `9 k`, the pool still holds the chain
(`Chain`), and the calls of `putchar` for the lines of the chains from
cells `0, 9, …, 9 (k - 1)` are made (`out2 k`). In each pass:

* the call of `sum_chain` inside `print_long`'s argument runs silently
  and returns `chainSum (9 k)` (`exec_call1Call`, with `sum_chain` as
  the callee, `sumCallee`);
* `print_long` makes the calls of `putchar` for its decimal text
  (`PrintSpec`);
* `putchar('\n')` (`reach_putchar`);
* then `i += 9`.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The first loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bpool bs bp bc N : Nat} {b : BlockId} {stk : List Frame}
  {K : Cont} {Q : State → Prop} {lc ln ls la lra lb lrb li l' : List SrcPos} {a₁ a₂ b₁ : SrcPos}

/-- **`main`'s first loop**, after `j` passes, makes the rest of them
and reaches the continuation (`hk`) with `i` holding 63 and cells 0 to
62 linked. -/
theorem loop1_spec (hL : MainLink L E u bpool bs bp bc N)
    (hk : ∀ M, CInv L E u bpool bs bp bc N b 63 M → Links bpool M 63 →
      Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n (j : Nat), j + n = 63 → ∀ M, CInv L E u bpool bs bp bc N b (j : Int) M → Links bpool M j →
      Exec L E log Q (.stmt (for1 lc ln ls la lra lb lrb li l' a₁ a₂ b₁) K (mA u b) stk M) := by
  have hT := hL.pl.target
  have hpr : L.prog u = program := by simp [Linked.prog, hL.unit]
  have hcm : L.comps u = program.composites := by simp [Linked.comps, hL.unit]
  have hr : refBlock (mX L u b) (.global "pool" none) = some bpool := hL.resolvePool
  intro n
  induction n with
  | zero =>
    intro j hj M hi hl
    obtain rfl : j = 63 := by omega
    exact exec_for (pv_cond1 hT hi.ci lc ln) (fun h1 => by simp at h1) fun _ => hk M hi hl
  | succ n ih =>
    intro j hj M hi hl
    have hj63 : j < 63 := by omega
    refine exec_for (pv_cond1 hT hi.ci lc ln) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    refine exec_block_nil (exec_nullSeq ?_)
    -- `pool[i].is_link = 1;`
    have he := pv_rdI (u := u) hT hi.ci lra[0]! lra[1]!
    have hs₁ : SlotAt M bpool (16 * j) 4 4 :=
      hi.pool.slot (by decide) (by decide) ⟨4 * j, by omega⟩ (by decide) (by omega)
    have ha₁ := asgL_int (rhs := cI 1 a₁) (v := 1) (loc_isLinkE hT hpr hcm hr hi.pool he (by omega) la)
      (volFree_isLinkE hL.unit _ _ la) rfl (access_tI' hT) hs₁ rfl
    refine exec_assignLStmt ha₁ (exec_nullSeq ?_)
    -- `pool[i].v.next = &pool[i + 1];`
    generalize hM₁ : setMem M bpool (16 * j) ((bytesOfInt 4 1).map VerifiedCC.C.AByte.int) = M₁
    have hi₁ : CInv L E u bpool bs bp bc N b j M₁ := hM₁ ▸ hi.setPool _ _
    have he₁ := pv_rdI (u := u) hT hi₁.ci lrb[0]! lrb[1]!
    have he₂ : pureVal (mX L u b) M₁ (i1E li) = some ((j + 1 : Nat) : Int) := by
      rw [pv_i1E hT hi₁.ci (by omega) (by omega)]; push_cast; rfl
    have hs₂ : SlotAt M₁ bpool (16 * j + 8) 8 8 :=
      hi₁.pool.slot (by decide) (by decide) ⟨2 * j + 1, by omega⟩ (by decide) (by omega)
    have ha₂ := asgL_ptr (loc_nextE hT hpr hcm hr hi₁.pool he₁ (by omega) lb) (volFree_nextE hL.unit _ _ lb) rfl
      (access_tPC hT) hs₂ (ptrVal_addrE hT hpr hr hi₁.pool he₂ (by omega) l')
    refine exec_assignLStmt ha₂ (exec_nullSeqEnd (exec_nullEnd ?_))
    -- `i++`
    generalize hM₂ : setMem M₁ bpool (16 * j + 8) (ptrFrags (.blk bpool (16 * (j + 1)) .whole)) = M₂
    have hi₂ : CInv L E u bpool bs bp bc N b j M₂ := hM₂ ▸ hi₁.setPool _ _
    have hinc : Inc (mX L u b) M₂ (lvI ls[0]!) true (.signed 32) tI b 4 true 4 (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tI, ls[0]!, rfl, mA_i u b, rfl, declVol_mA, access_tI' hT, rfl⟩, hi₂.ci,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by omega, by omega⟩⟩⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_int hT (by omega) (by omega)]
    have hl₂ : Links bpool M₂ (j + 1) := by
      rw [← hM₂, ← hM₁]; exact hl.step hi.pool hj63
    have hne : b ≠ bpool := by have := hi.glob bpool (by simp); have := hi.hN; bomega
    refine ih (j + 1) (by omega) _ ?_ (hl₂.of_blocks (storeMem_blocks_ne hne.symm))
    have := hi₂.storeI (x' := ((j + 1 : Nat) : Int)) (by simp only [Fits, ↓reduceIte]; omega)
    push_cast at this; exact this
end

/-! ### The second loop -/

/-- The first `k` lines (for `k ≤ 8`): those of the chains from cells
`0, 9, …, 9 (k - 1)`. For `k > 8` it goes on past the loop's last
start, 63. -/
def out2 (k : Nat) : List Char := (((List.range k).map (· * 9)).map line).flatten

theorem out2_succ (k : Nat) : out2 (k + 1) = out2 k ++ line (k * 9) := by
  simp [out2, List.range_succ]

theorem output_eq_out2 : output = out2 8 := rfl

theorem out2_prefix {j n : Nat} (h : j ≤ n) : ∃ rest, out2 n = out2 j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ line (n * 9), by rw [out2_succ, hr, List.append_assoc]⟩

theorem chainSum_lt (i : Nat) : chainSum i < 2 ^ 63 := by unfold chainSum; omega

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

section
variable {L : Linked} {E : EnvSpec} {u bpool bs bp bc N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {pT pP sT sP cT cP : QualType}
  {lc ls lp lps lpr lpa lnl : List SrcPos}

/-- **`main`'s second loop**, after `k` passes, makes the calls of
`putchar` for the rest of the output, or the environment idles for ever
or breaks its contract during one; when all eight passes complete, the
continuation `hk` goes on, with `i` holding 72. -/
theorem loop2_spec (hL : MainLink L E u bpool bs bp bc N) (hp : PrintSpec L E u bp bc) (hS : SumSpec L E u bpool)
    (hW : ∀ c, PutW c → W c) (log₀ : List Event) (hP : ∀ p, WritesPre (out2 8) p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes (out2 8) evs → CInv L E u bpool bs bp bc N b 72 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ n k, k + n = 8 → ∀ M evs, CInv L E u bpool bs bp bc N b (9 * k : Nat) M → Chain bpool M →
      Writes (out2 k) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (for2 pT pP sT sP cT cP lc ls lp lps lpr lpa lnl) K (mA u b) [] M, log₀ ++ evs) := by
  haveI := hL.pl.pre
  have hT := hL.pl.target
  have hpr : L.prog u = program := by simp [Linked.prog, hL.unit]
  have hr : refBlock (mX L u b) (.global "pool" none) = some bpool := hL.resolvePool
  obtain ⟨d₀, hd₀⟩ := hL.pl.d₀
  intro n
  induction n with
  | zero =>
    intro k hk' M evs hi hch hw
    obtain rfl : k = 8 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (pv_cond2 hT hi.ci lc) (fun h1 => by simp at h1) (fun _ => h)) hP₀
      (hk evs M hw hi)
  | succ n ih =>
    intro k hk' M evs hi hch hw
    have hk7 : k ≤ 7 := by omega
    obtain ⟨rest, hrest⟩ := out2_prefix (show k + 1 ≤ 8 by omega)
    rw [out2_succ k] at hrest
    have hPl : ∀ p, WritesPre (line (k * 9)) p → P (log₀ ++ evs ++ p) := fun p hp' => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp'.append rest).prepend hw
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], line (k * 9), [], rfl, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (pv_cond2 hT hi.ci lc) (fun _ => h)
      (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `print_long(sum_chain(&pool[i]));`
    refine only_exprS.reach hP₀ ?_
    have hcs := sumCallee hL.sum hS (log₀ ++ evs) (a := mA u b) rfl (i := k * 9) (by omega) (es := sumArgs lpr lpa) rfl
    have hsi : SumInv u bs bpool M := ⟨hi.sb, hi.pool, hch⟩
    have hbs : bs < M.next := by have := hi.glob bs (by simp); have := hi.hN; have := hi.next; bomega
    have hI : ∀ M', Keeps M M' → MemOK M' → SumInv u bs bpool M' := fun M' hk₁ _ =>
      hsi.keeps hbs hi.pool_lt hk₁
    have he : pureVal (mX L u b) M (rdI lpr[0]! lpr[1]!) = some ((k * 9 : Nat) : Int) := by
      rw [pv_rdI hT hi.ci]; congr 1; push_cast; omega
    have hv : argVals (mX L u b) M (sumArgs lpr lpa).toList = some [.ptr (.blk bpool (16 * (k * 9)) .whole)] := by
      have n₁ : pureVal (mX L u b) M (addrE (rdI lpr[0]! lpr[1]!) lpa) = none := by simp [pureVal]
      simp only [argVals, argVal, n₁, ptrVal_addrE hT hpr hr hi.pool he (by omega) lpa]
      rfl
    refine Exec.reach (exec_call1Call notAsm_discard hcs hI hi.ok
      (show refBlock (mX L u b) (.global "print_long" none) = some bp from hL.pl.resolve)
      (show refBlock (mX L u b) (.global "sum_chain" none) = some bs from hL.sum.resolve) hv) hP₀ ?_
    rintro _ ⟨M₁, fpa, hk₁, hok₁, hfa, rfl⟩
    have hi₁ := hi.keeps hk₁ hok₁
    have hch₁ : Chain bpool M₁ := hch.of_blocks (hi.pool_keepsE (KeepsE.of_keeps hk₁))
    have h0 : -2 ^ 63 ≤ ((chainSum (k * 9) : Nat) : Int) := by omega
    have h1 : ((chainSum (k * 9) : Nat) : Int) < 2 ^ 63 := by have := chainSum_lt (k * 9); omega
    refine reach_ready1_internal notAsm_discard (pl_callsInternal hL.pl hi₁.pb)
      ⟨_, pl_callStep hL.pl rfl hok₁ hi₁.pb rfl h0 h1 hfa⟩ hP₀ fun st hs => ?_
    rw [pl_callStep_inv hL.pl hi₁.pb h0 h1 hs]
    have hline : line (k * 9) = decimal (chainSum (k * 9)) ++ ['\n'] := rfl
    refine hp hW _ (chainSum_lt _) M₁ (log₀ ++ evs) _ hok₁ hi₁.ext hi₁.pb (fun p hp' => hPl p (hline ▸ hp'.append _))
      fun evs₁ M₂ a' hw₁ hfn hk₂ hok₂ hext₂ => ?_
    have hi₂ := hi₁.keepsE hk₂ hok₂ hext₂
    have hch₂ : Chain bpool M₂ := hch₁.of_blocks (hi₁.pool_keepsE hk₂)
    have hPa : P (log₀ ++ evs ++ evs₁) := hPl _ (hline ▸ (WritesPre.done hw₁).append _)
    refine reach_of_rule (fun h => exec_retVoid (by rw [hfn]; rfl) (by rw [hfn]; exact plDecl_noreturn L) h) hPa ?_
    refine reach_of_rule exec_nullSeq hPa ?_
    -- `putchar('\n');`
    refine only_exprS.reach hPa ?_
    obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩⟩ := hi₂.pb
    refine Exec.reach (exec_call1 notAsm_discard
      (show refBlock (mX L u b) (.global "putchar" none) = some bc from hL.pl.resolvePc) (v := 10) rfl _ .src)
      hPa ?_
    rintro _ ⟨fpa', -, rfl⟩
    refine reach_putchar hW hL.pl.contract hL.pl.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi₂.ext.callOK hd₀ rfl _) hok₂.envClosed hok₂.sharedResolved hPa ?_ ?_
    · intro sp
      rw [List.append_assoc, ← charArg_nl]
      exact hPl _ (hline ▸ WritesPre.call hw₁)
    intro sp hh t' knr rv ops hx hr'
    rw [← charArg_nl] at hr' ⊢
    have hw' : Writes (out2 (k + 1)) (evs ++ (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp,
        .extRet (some (.mk 32 rv)) ops])) := by
      rw [out2_succ, hline]; exact hw.append (hw₁.append (Writes.single hr'))
    have hi₃ := hi₂.recordExt hx
    have hPb : P (log₀ ++ evs ++ evs₁ ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp,
        .extRet (some (.mk 32 rv)) ops]) := by
      have := hPl _ (hline ▸ WritesPre.done (hw₁.append (Writes.single (sp := sp) hr')))
      simpa only [List.append_assoc] using this
    -- `i += 9`
    have hx0 : ((9 * k : Nat) : Int) + 9 < 2 ^ 31 := by omega
    have hcpd : Cpd (mX L u b) (M₂.recordExt "putchar" hh (ExtCallOK.record hx)) (lvI ls[0]!) (cI 9 ls[1]!) .add (.signed 32) tI
        .usualArith .assign b 4 true 4 ((9 * k : Nat) : Int) 9 (((9 * k : Nat) : Int) + 9) .int :=
      ⟨⟨.local "i", tI, ls[0]!, rfl, mA_i u b, rfl, declVol_mA, access_tI' hT, rfl⟩, hi₃.ci, rfl, ⟨rfl, rfl⟩,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by omega, by omega⟩⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeqEnd (exec_nullEnd (exec_nullForCompound hcpd h))))
      hPb ?_
    rw [convInt_int hT (by omega) (by omega)]
    have hi₄ := hi₃.storeI (x' := ((9 * (k + 1) : Nat) : Int)) (by simp only [Fits, ↓reduceIte]; omega)
    have hch₄ : Chain bpool (storeMem (M₂.recordExt "putchar" hh (ExtCallOK.record hx)) b 4 ((9 * (k + 1) : Nat) : Int)) := by
      have hne : b ≠ bpool := by have := hi.glob bpool (by simp); have := hi.hN; bomega
      exact hch₂.of_blocks (by rw [storeMem_blocks_ne hne.symm]; rfl)
    have := ih (k + 1) (by omega) _ _ hi₄ hch₄ hw'
    rw [show (((9 * k : Nat) : Int) + 9) = ((9 * (k + 1) : Nat) : Int) by push_cast; omega]
    simp only [List.append_assoc] at this ⊢; exact this
end

end TrackerTheorems.Cells
