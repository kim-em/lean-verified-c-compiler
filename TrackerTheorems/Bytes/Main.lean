/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.Loops

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `acc` and `k` are allocated, `acc` set to 0, `k` of indeterminate
  value (C17 6.2.4p6, 6.7.9p10);
* the first loop writes the hashes of 0 to 7 (`hash_spec`);
* the second leaves `accTo 200000` in `acc`, silently (`acc_spec`);
* `print_hex(acc)` and `putchar('\n')` write the last line
  (`reach_phReady`, `reach_pcReady`), then `return 0`.

`accTo 200000` is named `A` in the proof, so that it is never evaluated.
-/

namespace TrackerTheorems.Bytes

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

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh bf N : Nat}

/-- **`MInv` from the frame**: the locals pushed on `m₀`, holding `x`
and `k`. -/
theorem MInv.ofPushed {m₀ M : Mem} {x k : Nat} (hT : L.target = Target.x86_64_linux) (hp : Pushed m₀ M 2)
    (hok : MemOK M) (hok₀ : MemOK m₀) (hext : ExtInv L E u pcFty m₀) (hpb : PhBlocks u bp bc bh m₀)
    (hfb : FBlock u bf m₀) (hN : N ≤ m₀.next) (ha : cellVal M m₀.next 4 false 4 = some (x : Int))
    (hk : cellVal M (m₀.next + 1) 8 false 8 = some (k : Int)) : MInv L E u bp bc bh bf N m₀.next x k M where
  target := hT
  ok := hok
  ext := hext.of_ext hp.ext
  pb := hpb.of_old hok₀.fresh hp.old
  fb := by
    obtain ⟨blk, hb, hal, hkd⟩ := hfb
    have hlt : bf < m₀.next := Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at hb; cases hb
    exact ⟨blk, by rw [hp.old _ hlt, hb], hal, hkd⟩
  hN := hN
  next := by rw [hp.next]; bomega
  ca := ha
  ck := hk
  blk i hi := by
    obtain ⟨blk, hb, hs, -, -⟩ := hp.new (m₀.next + i) (by bomega) (by bomega)
    have hc : ∃ n, CellAt M (m₀.next + i) n n := by
      match i, hi with
      | 0, _ => exact ⟨4, cellAt_of_cellVal ha⟩
      | 1, _ => exact ⟨8, cellAt_of_cellVal hk⟩
    obtain ⟨n, blk', hb', hc'⟩ := hc
    rw [hb] at hb'; cases hb'
    exact ⟨blk, hb, hc'.2.1, hs⟩

variable {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, the blocks of `print_hex`,
`putchar`, `hex` and `fnv1a` live, `hex` holding the digits, and the
globals' blocks below `N ≤ m₀.next`), with the traces of those calls in
progress allowed (`P`) and every state waiting in a call of `putchar`
allowed (`W`), a derivation of `Reach` from its entry to its `return 0`,
the calls made (`Writes output`), from which the continuation goes on. -/
theorem main_spec (hL : MLink L E u bp bc bh bf N) (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem)
    (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀) (hpb₀ : PhBlocks u bp bc bh m₀) (hfb₀ : FBlock u bf m₀)
    (hN₀ : N ≤ m₀.next) (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  have hH := hL.ph.hex
  haveI := hH.pre
  have hT := hH.target
  -- The last hash, named.
  obtain ⟨A, hA⟩ : ∃ A, accTo 200000 = A := ⟨_, rfl⟩
  have hA32 : A < 2 ^ 32 := hA ▸ accTo_lt _
  have hout : output = hashes 8 ++ (hex8 A ++ ['\n']) := by rw [output, hA]
  obtain ⟨fT, fP, pT, pP, pcT, pcP, l, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  -- `unsigned acc = 0; unsigned long k;`
  have hloc : ∀ x ∈ ["acc", "k"], ∃ lv n al, (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 4, 4, rfl, (mLV_acc_int hT).obj.local _ _⟩
    · exact ⟨_, 8, 8, rfl, (mLV_k_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hcA : CellAt M₁ m₀.next 4 4 := by simpa using hc₁ 0 (by decide) rfl ((mLV_acc_int hT).obj.local _ _)
  have hcK : CellAt M₁ (m₀.next + 1) 8 8 := by simpa using hc₁ 1 (by decide) rfl ((mLV_k_int hT).obj.local _ _)
  have hpriv : ∀ {X : Mem}, Pushed m₀ X 2 → ∀ i, i < 2 → ∀ blk, X.blocks (m₀.next + i) = some blk →
      blk.shared = false := by
    intro X hX i hi blk hb
    obtain ⟨blk', hb', hs, -⟩ := hX.new (m₀.next + i) (by bomega) (by bomega)
    rw [hb'] at hb; cases hb; exact hs
  refine reach_of_rule exec_nullSeq hP₀ ?_
  have hv0 : pureVal (mX L u m₀.next) M₁ (.mk (.conv .assign (cI 0 l[0]![0]!) false false []) tU .rvalue l[0]![1]!) =
      some 0 := by
    rw [pv_convInt (kd := .uint) (by decide) rfl rfl rfl rfl, convInt_uint hT (by decide) (by decide)]
  refine reach_of_rule (exec_initInt mA_acc mA_lvAcc (mLV_acc_int hT) hcA hv0) hP₀ ?_
  have hp₂ : Pushed m₀ (storeMem M₁ m₀.next 4 0) 2 := hp₁.store (b := m₀.next) (Nat.le_refl _) 4 _
  have hok₂ : MemOK (storeMem M₁ m₀.next 4 0) := hok₁.storeMem (hpriv hp₁ 0 (by decide)) 4 _
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post mA_k mA_lvK rfl (by rw [mLV_k_type, hT]; rfl)) hP₀ ?_
  rintro _ ⟨R, hR, rfl⟩
  have hpR : Pushed m₀ R 2 := hp₂.resetOf (b := m₀.next + 1) (by bomega) hR
  have hokR : MemOK R := hok₂.resetOf (hpriv hp₂ 1 (by decide)) hR
  have hcKR : CellAt R (m₀.next + 1) 8 8 := resetOf_cellAt hR (cellAt_storeMem_ne (by bomega) hcK)
  have hcAR : cellVal R m₀.next 4 false 4 = some ((0 : Nat) : Int) := by
    rw [resetOf_cellVal_ne hR (by bomega), cellVal_storeMem' hcA, (mLV_acc_int hT).wrap (by simp [Fits])]; rfl
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `for (k = 0; k < 8; k++) { … }`
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (asgK hT hcKR [l[1]![0]!, l[1]![1]!, l[1]![2]!])) hP₀
    (reach_of_rule exec_nullSeq hP₀ ?_)
  have hi₀ : MInv L E u bp bc bh bf N m₀.next 0 0 (storeMem R (m₀.next + 1) 8 0) :=
    MInv.ofPushed hT (hpR.store (by bomega) 8 _) (hokR.storeMem (hpriv hpR 1 (by decide)) 8 _) hok₀ hext₀ hpb₀
      hfb₀ hN₀ (by rw [cellVal_storeMem_ne (by bomega)]; exact hcAR)
      (by rw [cellVal_storeMem' hcKR, (mLV_k_int hT).wrap (by simp [Fits])]; rfl)
  have hPh : ∀ p, WritesPre (hashes 8) p → P (log₀ ++ p) := fun p hp => hP p (by rw [hout]; exact hp.append _)
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine hash_spec hL hW log₀ hPh (fun evs₁ M₂ hw₁ hi₂ => ?_) 8 0 rfl _ [] hi₀ .nil
  have hPc : P (log₀ ++ evs₁) := pre_nil hP hout hw₁ rfl
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  -- `for (k = 0; k < 200000; k++) acc ^= fnv1a(k * 2654435761UL);`
  refine reach_of_rule exec_block_nil hPc (reach_of_rule exec_nullSeq hPc ?_)
  refine reach_of_rule (exec_assignStmt (asgK hT (cellAt_of_cellVal hi₂.ck) [l[9]![0]!, l[9]![1]!, l[9]![2]!])) hPc
    (reach_of_rule exec_nullSeq hPc ?_)
  have hi₃ := hi₂.storeK hL.lt (v := 0) (by decide)
  refine Exec.reach (acc_spec hL (Q := fun st => ∃ M', st = .stmt .null _ (mA u m₀.next) [] M' ∧
      MInv L E u bp bc bh bf N m₀.next (accTo 200000) 200000 M')
    (fun M' hi' => .done ⟨M', rfl, hi'⟩) 200000 0 rfl _ hi₃) hPc ?_
  rintro _ ⟨M₄, rfl, hi₄⟩
  rw [hA] at hi₄
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  -- `print_hex(acc);`
  refine only_exprS.reach hPc ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hL.ph.resolve) (pv_rdA hT hi₄.ca _ _) _ .src)
    hPc ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_phReady hL hW hi₄ rfl hA32 hfa (pre_seg hP hout hw₁ rfl) fun evs₂ M₅ hw₂ hi₅ => ?_
  have hw₁₂ : Writes (hashes 8 ++ hex8 A) (evs₁ ++ evs₂) := hw₁.append hw₂
  have h₃ : output = (hashes 8 ++ hex8 A) ++ (['\n'] ++ []) := by
    rw [hout]; simp only [List.append_assoc, List.append_nil]
  have hl₂ : log₀ ++ evs₁ ++ evs₂ = log₀ ++ (evs₁ ++ evs₂) := List.append_assoc _ _ _
  have hPd := pre_nil hP h₃ hw₁₂ hl₂
  refine reach_of_rule exec_nullSeq hPd ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPd ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hH.resolvePc) (v := 10) rfl _ .src) hPd ?_
  rintro _ ⟨fpa', -, rfl⟩
  refine reach_pcReady hL hW hi₅ rfl charArg_nl (pre_seg hP h₃ hw₁₂ hl₂) fun evs₃ M₆ hw₃ hi₆ => ?_
  have hw : Writes output (evs₁ ++ evs₂ ++ evs₃) := by
    rw [hout]; have := hw₁₂.append hw₃; simpa only [List.append_assoc] using this
  have hPg := hP _ (WritesPre.done hw)
  -- `return 0;`
  have hfree : MemOK (M₆.freeAll (List.range' m₀.next 2)) :=
    hi₆.ok.freeAll_alive List.nodup_range' fun c hc => by
      simp only [List.mem_range'_1] at hc
      obtain ⟨blk, hb, ha, -⟩ := hi₆.blk (c - m₀.next) (by bomega)
      rw [show m₀.next + (c - m₀.next) = c by bomega] at hb
      exact ⟨blk, hb, ha⟩
  have hfin := hk _ _ (.seq [.ret (some (cI 0 l[20]![0]!))] (.endBlock (List.range' m₀.next 2) (.endBlock [] .stop)))
    (mA u m₀.next) hw rfl rfl (by simpa [Cont.scopes] using hfree)
  simp only [List.append_assoc] at hPg hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPg hfin
end

end TrackerTheorems.Bytes
