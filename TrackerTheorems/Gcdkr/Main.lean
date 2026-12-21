/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.MainStart
import TrackerTheorems.Gcdkr.Table
import TrackerTheorems.Gcdkr.Loops

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `i`, `j`, `l` and `sum` are allocated, `i` and `j` of indeterminate
  value, `l` set to 1 and `sum` to 0 (`MainStart.lean`);
* the first loop writes the table (`table_spec`), its first pass made
  here, since `j` is set only in it;
* the second loop leaves `lcmTo 40` in `l`, silently (`lcm_spec`);
* the third leaves `gcdSum 300 3000` in `sum`, silently (`sum_spec`);
* `print_ulong(l)`, `putchar('\n')`, `print_ulong(sum)` and
  `putchar('\n')` write the last two lines (`reach_puReady`,
  `reach_pcReady`), then `return 0`.

The sum is named `S` in the proof, so that no term of it is evaluated.
-/

namespace TrackerTheorems.Gcdkr

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

section
variable {L : Linked} {E : EnvSpec} {u bp bc bg bl N : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, the blocks of `print_ulong`,
`putchar`, `gcd` and `lcm` live, and the globals' blocks below
`N ≤ m₀.next`), with the traces of those calls in progress allowed
(`P`) and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), each having returned as the contract allows, from
which the continuation goes on. -/
theorem main_spec (hL : MLink L E u bp bc bg bl N) (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem)
    (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀) (hpb₀ : PBlocks u bp bc m₀) (hgb₀ : GBlocks u bg bl m₀)
    (hN₀ : N ≤ m₀.next) (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  have hLp := hL.pl
  haveI := hLp.pre
  have hT := hLp.target
  -- The sum, named.
  obtain ⟨S, hS⟩ : ∃ S, gcdSum 300 3000 = S := ⟨_, rfl⟩
  have hSlt : S < 2 ^ 64 := by rw [← hS]; have := gcdSum_le 300 3000; omega
  have hout : output = table 12 ++ (decimal (lcmTo 40) ++ ['\n'] ++ (decimal S ++ ['\n'])) := by
    rw [output, hS, List.append_assoc]
  obtain ⟨puT, puP, pcT, pcP, gT, gP, lT, lP, l, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  refine reach_of_rule (exec_block (allocLocals_main hT hok₀)) hP₀ ?_
  have h₀ := mPre_alloc (u := u) hT hok₀
  generalize mAlloc L u m₀ = M₀ at h₀ ⊢
  -- `unsigned long i, j, l = 1, sum = 0;`
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (mA_i u m₀.next) (mA_localVar u m₀.next (x := "i") (by simp [mNames]))
    (by rw [mLV_type (by simp [mNames])]; rfl) (by rw [mLV_type (by simp [mNames]), hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₁, hr₁, rfl⟩
  have h₁ := h₀.reset (k := 0) (by decide) rfl hr₁
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (mA_j u m₀.next) (mA_localVar u m₀.next (x := "j") (by simp [mNames]))
    (by rw [mLV_type (by simp [mNames])]; rfl) (by rw [mLV_type (by simp [mNames]), hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₂, hr₂, rfl⟩
  have h₂ := h₁.reset (k := 1) (by decide) rfl hr₂
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_of_rule (exec_initInt (mA_l u m₀.next) (mA_localVar u m₀.next (x := "l") (by simp [mNames]))
    (mLV_int hT (by simp [mNames])) (h₂.cell 2 (by decide)) (pv_cS hT (k := 1) (by decide) (by decide) _ _)) hP₀ ?_
  have h₃ := h₂.store (k := 2) (by decide) (v := 1) (by decide)
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_of_rule (exec_initInt (mA_sum u m₀.next) (mA_localVar u m₀.next (x := "sum") (by simp [mNames]))
    (mLV_int hT (by simp [mNames])) (h₃.cell 3 (by decide)) (pv_cS hT (k := 0) (by decide) (by decide) _ _)) hP₀ ?_
  have h₄ := h₃.store (k := 3) (by decide) (v := 0) (by decide)
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- The table: `i = 1`, then its first pass.
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (asgP hT h₄ (x := "i") (n := 0) rfl (by decide) (k := 1) (by decide)
    (by decide) [l[2]![0]!, l[2]![1]!, l[2]![2]!, l[2]![3]!])) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have h₅ := h₄.store (k := 0) (by decide) (v := 1) (by decide)
  refine reach_of_rule (fun h => exec_for (pv_leS hT (by simp [mNames]) (mA_i u m₀.next) (h₅.val 0 (by decide) 1 rfl)
    (by decide) (by decide) _) (fun _ => h) (fun h0 => by simp at h0)) hP₀ ?_
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (asgP hT h₅ (x := "j") (n := 1) rfl (by decide) (k := 1) (by decide)
    (by decide) [l[3]![0]!, l[3]![1]!, l[3]![2]!, l[3]![3]!])) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hi₁ := (h₅.store (k := 1) (by decide) (v := 1) (by decide)).toMInv (E := E) (bp := bp) (bc := bc) (bg := bg)
    (bl := bl) (N := N) (i := 1) (j := 1) (l := 1) (s := 0) hok₀ hT hext₀ hpb₀ hgb₀ hN₀
    (fun k hk => by rcases k with _ | _ | _ | _ | k <;> first | rfl | omega)
  have ht1 : table 1 = rowText 1 12 := List.nil_append _
  obtain ⟨rest, hrest⟩ := table_prefix (show 1 ≤ 12 by omega)
  have hPt : ∀ p, WritesPre (table 12) p → P (log₀ ++ p) := fun p hp => hP p (by rw [hout]; exact hp.append _)
  have hPl : ∀ p, WritesPre (rowText 1 12) p → P (log₀ ++ p) := fun p hp =>
    hPt p (by rw [hrest, ht1]; exact hp.append rest)
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine row_spec hL hW (r := 1) (by omega) log₀ hPl (fun evs₁ M₁ hw₁ hi₁' => ?_) 12 0 rfl _ [] hi₁ .nil
  have hPb : P (log₀ ++ evs₁) := hPl _ (WritesPre.done hw₁)
  have hinc := incM hi₁' (x := "i") (n := 0) rfl hi₁'.ci (show 1 + 1 < 2 ^ 64 by omega) l[2]![9]!
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeqEnd (exec_nullEnd
    (exec_nullForIncDec hinc h))))) hPb ?_
  rw [convInt_succ hT (show 1 + 1 < 2 ^ 64 by omega)]
  -- The rest of the table.
  refine table_spec hL hW log₀ hPt (fun evs₂ M₂ j₂ hw₂ hi₂ => ?_) 11 1 rfl _ _ _
    (hi₁'.store hL.lt (k := 0) (by decide) (v := 1 + 1) (by omega) rfl) (ht1 ▸ hw₁)
  have hPc : P (log₀ ++ evs₂) := pre_nil hP hout hw₂ rfl
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  -- `for (i = 1; i <= 40; i++) l = lcm(l, i);`
  refine reach_of_rule exec_block_nil hPc (reach_of_rule exec_nullSeq hPc ?_)
  refine reach_of_rule (exec_assignStmt (asgM hi₂ (x := "i") (n := 0) rfl (by decide) (k := 1) (by decide)
    (by decide) [l[8]![0]!, l[8]![1]!, l[8]![2]!, l[8]![3]!])) hPc (reach_of_rule exec_nullSeq hPc ?_)
  have hi₃ := hi₂.store hL.lt (k := 0) (by decide) (v := 1) (by decide) (i' := 1) (j' := j₂) (l' := 1) (s' := 0) rfl
  refine Exec.reach (lcm_spec hL (Q := fun st => ∃ M', st = .stmt .null _ (mA u m₀.next) [] M' ∧
      MInv L E u bp bc bg bl N m₀.next 41 j₂ (lcmTo 40) 0 M')
    (fun M' hi' => .done ⟨M', rfl, hi'⟩) 40 0 rfl _ hi₃) hPc ?_
  rintro _ ⟨M₄, rfl, hi₄⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  -- `for (i = 1; i <= 3000; i++) for (j = 1; j <= 300; j++) sum += gcd(i, j);`
  refine reach_of_rule exec_block_nil hPc (reach_of_rule exec_nullSeq hPc ?_)
  refine reach_of_rule (exec_assignStmt (asgM hi₄ (x := "i") (n := 0) rfl (by decide) (k := 1) (by decide)
    (by decide) [l[11]![0]!, l[11]![1]!, l[11]![2]!, l[11]![3]!])) hPc (reach_of_rule exec_nullSeq hPc ?_)
  have hi₅ := hi₄.store hL.lt (k := 0) (by decide) (v := 1) (by decide) (i' := 1) (j' := j₂) (l' := lcmTo 40)
    (s' := 0) rfl
  refine Exec.reach (sum_spec hL (Q := fun st => ∃ M' j', st = .stmt .null _ (mA u m₀.next) [] M' ∧
      MInv L E u bp bc bg bl N m₀.next 3001 j' (lcmTo 40) (gcdSum 300 3000) M')
    (fun M' j' hi' => .done ⟨M', j', rfl, hi'⟩) 3000 0 rfl _ _ hi₅) hPc ?_
  rintro _ ⟨M₆, j₆, rfl, hi₆⟩
  rw [hS] at hi₆
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  have h₂' : output = table 12 ++ (decimal (lcmTo 40) ++ (['\n'] ++ (decimal S ++ ['\n']))) := by
    rw [hout]; simp only [List.append_assoc]
  have h₃' : output = (table 12 ++ decimal (lcmTo 40)) ++ (['\n'] ++ (decimal S ++ ['\n'])) := by
    rw [hout]; simp only [List.append_assoc]
  have h₄' : output = (table 12 ++ decimal (lcmTo 40) ++ ['\n']) ++ (decimal S ++ ['\n']) := by
    rw [hout]; simp only [List.append_assoc]
  have h₅' : output = (table 12 ++ decimal (lcmTo 40) ++ ['\n'] ++ decimal S) ++ (['\n'] ++ []) := by
    rw [hout]; simp only [List.append_assoc, List.append_nil]
  -- `print_ulong(l);`
  refine only_exprS.reach hPc ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolve)
    (pv_rdM hT (by simp [mNames]) (mA_l u m₀.next) hi₆.cl _ _) _ .src) hPc ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_puReady hLp hW hi₆ rfl (lcmTo_lt (Nat.le_refl _)) hfa (pre_seg hP h₂' hw₂ rfl)
    fun evs₃ M₇ hw₃ hi₇ => ?_
  have hw₂₃ : Writes (table 12 ++ decimal (lcmTo 40)) (evs₂ ++ evs₃) := hw₂.append hw₃
  have hl₃ : log₀ ++ evs₂ ++ evs₃ = log₀ ++ (evs₂ ++ evs₃) := List.append_assoc _ _ _
  have hPd := pre_nil hP h₃' hw₂₃ hl₃
  refine reach_of_rule exec_nullSeq hPd ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPd ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolvePc) (v := 10) rfl _ .src) hPd ?_
  rintro _ ⟨fpa', hfa', rfl⟩
  refine reach_pcReady hLp hW hi₇ rfl charArg_nl hfa' (pre_seg hP h₃' hw₂₃ hl₃) fun evs₄ M₈ hw₄ hi₈ => ?_
  have hw₂₄ : Writes (table 12 ++ decimal (lcmTo 40) ++ ['\n']) (evs₂ ++ evs₃ ++ evs₄) := hw₂₃.append hw₄
  have hl₄ : log₀ ++ evs₂ ++ evs₃ ++ evs₄ = log₀ ++ (evs₂ ++ evs₃ ++ evs₄) := by simp only [List.append_assoc]
  have hPe := pre_nil hP h₄' hw₂₄ hl₄
  refine reach_of_rule exec_nullSeq hPe ?_
  -- `print_ulong(sum);`
  refine only_exprS.reach hPe ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolve)
    (pv_rdM hT (by simp [mNames]) (mA_sum u m₀.next) hi₈.cs _ _) _ .src) hPe ?_
  rintro _ ⟨fpa'', hfa'', rfl⟩
  refine reach_puReady hLp hW hi₈ rfl hSlt hfa'' (pre_seg hP h₄' hw₂₄ hl₄) fun evs₅ M₉ hw₅ hi₉ => ?_
  have hw₂₅ := hw₂₄.append hw₅
  have hl₅ : log₀ ++ evs₂ ++ evs₃ ++ evs₄ ++ evs₅ = log₀ ++ (evs₂ ++ evs₃ ++ evs₄ ++ evs₅) := by
    simp only [List.append_assoc]
  have hPf := pre_nil hP h₅' hw₂₅ hl₅
  refine reach_of_rule exec_nullSeq hPf ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPf ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolvePc) (v := 10) rfl _ .src) hPf ?_
  rintro _ ⟨fpa₃, hfa₃, rfl⟩
  refine reach_pcReady hLp hW hi₉ rfl charArg_nl hfa₃ (pre_seg hP h₅' hw₂₅ hl₅) fun evs₆ M₁₀ hw₆ hi₁₀ => ?_
  have hw : Writes output (evs₂ ++ evs₃ ++ evs₄ ++ evs₅ ++ evs₆) := by
    rw [hout]; have := hw₂₅.append hw₆; simpa only [List.append_assoc] using this
  have hPg := hP _ (WritesPre.done hw)
  -- `return 0;`
  have halive : ∀ k, k < 4 → M₁₀.isAlive (m₀.next + k) := fun k hk => by
    obtain ⟨blk, hb, ha, -⟩ := hi₁₀.blk k hk; exact ⟨blk, hb, ha⟩
  have hfree : MemOK (M₁₀.freeAll [m₀.next, m₀.next + 1, m₀.next + 2, m₀.next + 3]) :=
    hi₁₀.ok.freeAll_alive (by simp) fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact halive 0 (by decide)
      · exact halive 1 (by decide)
      · exact halive 2 (by decide)
      · exact halive 3 (by decide)
  have hfin := hk _ _ (.seq [.ret (some (cI 0 l[24]![0]!))]
    (.endBlock [m₀.next, m₀.next + 1, m₀.next + 2, m₀.next + 3] (.endBlock [] .stop))) (mA u m₀.next) hw rfl rfl
    (by simpa [Cont.scopes] using hfree)
  simp only [List.append_assoc] at hPg hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPg hfin
end

end TrackerTheorems.Gcdkr
