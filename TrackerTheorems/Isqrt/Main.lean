/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.MainStart
import TrackerTheorems.Isqrt.Loops

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `n` and `sum` are allocated, `n` of indeterminate value and `sum` set
  to 0 (`MainStart.lean`);
* `n = 1`, then the first loop writes `line0 13` (`line_spec`);
* `n = 0`, then the second loop leaves `sumTo 1000000` in `sum`,
  silently (`sum_spec`);
* `print_ulong(sum)` and `putchar('\n')` write the last line
  (`reach_puReady`, `reach_pcReady`), then `return 0`.

The sum is named `S` in the proof, so that no term of it is evaluated.
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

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

section
variable {L : Linked} {E : EnvSpec} {u bp bc bi N : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, the blocks of `print_ulong`,
`putchar` and `isqrt` live, and the globals' blocks below
`N ≤ m₀.next`), with the traces of those calls in progress allowed
(`P`) and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), each having returned as the contract allows, from
which the continuation goes on. -/
theorem main_spec (hL : MLink L E u bp bc bi N) (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem)
    (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀) (hpb₀ : PBlocks u bp bc m₀) (hib₀ : IBlock u bi m₀)
    (hN₀ : N ≤ m₀.next) (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  have hLp := hL.pl
  haveI := hLp.pre
  have hT := hLp.target
  -- The sum, named.
  obtain ⟨S, hS⟩ : ∃ S, sumTo 1000000 = S := ⟨_, rfl⟩
  have hSlt : S < 2 ^ 64 := by rw [← hS]; exact sumTo_lt (Nat.le_refl _)
  have hout : output = line0 13 ++ (decimal S ++ ['\n']) := by rw [output, hS]
  obtain ⟨puT, puP, pcT, pcP, iT, iP, l, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  refine reach_of_rule (exec_block (allocLocals_main hT hok₀)) hP₀ ?_
  have h₀ := mPre_alloc (u := u) hT hok₀
  generalize mAlloc L u m₀ = M₀ at h₀ ⊢
  -- `unsigned long n, sum = 0;`
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (mA_n u m₀.next) (mA_localVar u m₀.next (x := "n") (by simp [mNames]))
    (by rw [mLV_type (by simp [mNames])]; rfl) (by rw [mLV_type (by simp [mNames]), hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₁, hr₁, rfl⟩
  have h₁ := h₀.reset (k := 0) (by decide) rfl hr₁
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_of_rule (exec_initInt (mA_sum u m₀.next) (mA_localVar u m₀.next (x := "sum") (by simp [mNames]))
    (mLV_int hT (by simp [mNames])) (h₁.cell 1 (by decide)) (pv_cS hT (k := 0) (by decide) (by decide) _ _)) hP₀ ?_
  have h₂ := h₁.store (k := 1) (by decide) (v := 0) (by decide)
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- The first loop: `n = 1`, then its passes.
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (asgP hT h₂ (x := "n") (n := 0) rfl (by decide) (k := 1) (by decide)
    (by decide) [l[1]![0]!, l[1]![1]!, l[1]![2]!, l[1]![3]!])) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hi₁ := (h₂.store (k := 0) (by decide) (v := 1) (by decide)).toMInv (E := E) (bp := bp) (bc := bc) (bi := bi)
    (N := N) (n := 10 ^ 0) (s := 0) hok₀ hT hext₀ hpb₀ hib₀ hN₀
    (fun k hk => by rcases k with _ | _ | k <;> first | rfl | omega)
  have hPt : ∀ p, WritesPre (line0 13) p → P (log₀ ++ p) := fun p hp => hP p (by rw [hout]; exact hp.append _)
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine line_spec hL hW log₀ hPt (fun evs₁ M₁ n₁ hw₁ hi₁' => ?_) 13 0 rfl _ [] hi₁ .nil
  have hPc : P (log₀ ++ evs₁) := pre_nil hP hout hw₁ rfl
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  -- The second loop: `n = 0`, then its passes, silent.
  refine reach_of_rule exec_block_nil hPc (reach_of_rule exec_nullSeq hPc ?_)
  refine reach_of_rule (exec_assignStmt (asgM hi₁' (x := "n") (j := 0) rfl (by decide) (k := 0) (by decide)
    (by decide) [l[8]![0]!, l[8]![1]!, l[8]![2]!, l[8]![3]!])) hPc (reach_of_rule exec_nullSeq hPc ?_)
  have hi₂ := hi₁'.store hL.lt (k := 0) (by decide) (v := 0) (by decide) (n' := 0) (s' := sumTo 0) rfl
  refine Exec.reach (sum_spec hL (Q := fun st => ∃ M', st = .stmt .null _ (mA u m₀.next) [] M' ∧
      MInv L E u bp bc bi N m₀.next 1000000 (sumTo 1000000) M')
    (fun M' hi' => .done ⟨M', rfl, hi'⟩) 1000000 0 rfl _ hi₂) hPc ?_
  rintro _ ⟨M₄, rfl, hi₄⟩
  rw [hS] at hi₄
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  have h₂' : output = line0 13 ++ (decimal S ++ (['\n'] ++ [])) := by rw [hout, List.append_nil]
  have h₃' : output = (line0 13 ++ decimal S) ++ (['\n'] ++ []) := by
    rw [hout]; simp only [List.append_assoc, List.append_nil]
  -- `print_ulong(sum);`
  refine only_exprS.reach hPc ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolve)
    (pv_rdM hT (by simp [mNames]) (mA_sum u m₀.next) hi₄.cs _ _) _ .src) hPc ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_puReady hLp hW hi₄ rfl hSlt hfa (pre_seg hP h₂' hw₁ rfl) fun evs₃ M₇ hw₃ hi₇ => ?_
  have hw₁₃ : Writes (line0 13 ++ decimal S) (evs₁ ++ evs₃) := hw₁.append hw₃
  have hl₃ : log₀ ++ evs₁ ++ evs₃ = log₀ ++ (evs₁ ++ evs₃) := List.append_assoc _ _ _
  have hPd := pre_nil hP h₃' hw₁₃ hl₃
  refine reach_of_rule exec_nullSeq hPd ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPd ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolvePc) (v := 10) rfl _ .src) hPd ?_
  rintro _ ⟨fpa', hfa', rfl⟩
  refine reach_pcReady hLp hW hi₇ rfl charArg_nl hfa' (pre_seg hP h₃' hw₁₃ hl₃) fun evs₄ M₈ hw₄ hi₈ => ?_
  have hw : Writes output (evs₁ ++ evs₃ ++ evs₄) := by
    rw [hout]; have := hw₁₃.append hw₄; simpa only [List.append_assoc] using this
  have hPg := hP _ (WritesPre.done hw)
  -- `return 0;`
  have halive : ∀ k, k < 2 → M₈.isAlive (m₀.next + k) := fun k hk => by
    obtain ⟨blk, hb, ha, -⟩ := hi₈.blk k hk; exact ⟨blk, hb, ha⟩
  have hfree : MemOK (M₈.freeAll [m₀.next, m₀.next + 1]) :=
    hi₈.ok.freeAll_alive (by simp) fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact halive 0 (by decide)
      · exact halive 1 (by decide)
  have hfin := hk _ _ (.seq [.ret (some (cI 0 l[18]![0]!))]
    (.endBlock [m₀.next, m₀.next + 1] (.endBlock [] .stop))) (mA u m₀.next) hw rfl rfl
    (by simpa [Cont.scopes] using hfree)
  simp only [List.append_assoc] at hPg hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPg hfin
end

end TrackerTheorems.Isqrt
