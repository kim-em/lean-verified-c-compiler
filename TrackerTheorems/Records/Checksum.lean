/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.CkFacts
import TrackerTheorems.Logic.CastCall
import TrackerTheorems.Logic.PushedE

/-!
# `checksum` returns the checksum of the caller's records

From its entry for the call `checksum(recs, 6)`, with `recs` the start
of an array of the 6 records (`RecBlock`) and `bytes_of`'s block live,
`checksum` returns `sumTo 6`, silently, the caller's memory kept once
its frame dies (`ckSpec`). The proof is by a loop invariant
(`ck_loop`, by induction on the passes left): after `j` passes the
memory `M` is the entry memory with the blocks of `s` and `i` pushed
(`F`, `Pushed`), then kept (`Keeps F M`): `s` holding `sumTo j`, `i`
holding `j` (`CkFrame`). A pass declares `b` and `r` (`allocLocals_memOK`),
calls `bytes_of(&recs[i])`, which returns its argument
(`castCallee`), converts it back, `(const struct rec *)b`, aligned for
`struct rec` (`ptrVal_castB`), reads record `i`'s members through it and
stores `step (sumTo j) (key j) (val j) = sumTo (j + 1)` in `s`
(`pureVal_stepE`); at the end of its block `b` and `r` die
(`Keeps.callN`), and `i++`.
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The entry -/

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem ckArgs_fit (bd : BlockId) : ArgsFit L.target ckBody.params.toList [.ptr (.blk bd 0 .whole), .int 6] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := ckBody_params
  rw [he, hT]; exact .ptr h₁ (.int h₂ (by simp [Fits]) .nil)

/-- The facts of the entry memory the proof uses. -/
theorem ckEntry_facts (m : Mem) (bd : BlockId) :
    Pushed m (ckEntry L u m bd) 2 ∧ (ckEntry L u m bd).next = m.next + 2 ∧
      ptrCellAt (ckEntry L u m bd) m.next 0 8 = some (.blk bd 0 .whole) ∧
      cellVal (ckEntry L u m bd) (m.next + 1) 4 true 4 = some 6 := by
  have hf := ckArgs_fit hT bd
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_⟩
  · simpa using (pushArgs_ptr (dt := L.declTy u) hf m 0 (by simp) rfl).1
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := ckBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.ptr (.blk bd 0 .whole), .int 6] := he ▸ hf
    have h₂' : IntParam L.target p₂ 4 true := hT ▸ h₂
    have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := 6) rfl (n := 4) (sg := true) h₂'
    simp only [ckEntry, he]
    simpa using this
end

/-! ### The loop's invariant -/

/-- **The memory of `checksum`'s loop after `j` passes**, from the
caller's `m`: the two blocks of `s` and `i` pushed onto the entry memory
(`F`), then kept (`Keeps F M`: every block present in `M` allocated
after `F` is dead: the loop body's `b` and `r` of earlier passes and
the frames of the nested calls of `bytes_of`),
the memory sound, `s` holding `sumTo j` and `i` holding `j`. -/
structure CkFrame (L : Linked) (u : Nat) (m : Mem) (bd : BlockId) (j : Nat) (F M : Mem) : Prop where
  pushed : Pushed (ckEntry L u m bd) F 2
  keeps : Keeps F M
  ok : MemOK M
  cs : cellVal F (m.next + 2) 4 false 4 = some (sumTo j : Int)
  ci : cellVal F (m.next + 3) 4 true 4 = some (j : Int)

section
variable {L : Linked} {u : Nat} {m : Mem} {bd : BlockId} {j : Nat} {F M : Mem} (hT : L.target = Target.x86_64_linux)

include hT in
theorem CkFrame.fnext (h : CkFrame L u m bd j F M) : F.next = m.next + 4 := by
  rw [h.pushed.next, (ckEntry_facts (u := u) hT m bd).2.1]
include hT in
theorem CkFrame.frame (h : CkFrame L u m bd j F M) {c : BlockId} (hc : c < m.next + 4) : M.blocks c = F.blocks c :=
  h.keeps.old c (by rw [h.fnext hT]; exact hc)
include hT in
theorem CkFrame.entry (h : CkFrame L u m bd j F M) {c : BlockId} (hc : c < m.next + 2) :
    M.blocks c = (ckEntry L u m bd).blocks c := by
  rw [h.frame hT (c := c) (Nat.lt_of_lt_of_le hc (Nat.add_le_add_left (by decide) _)), h.pushed.old c (by rw [(ckEntry_facts (u := u) hT m bd).2.1]; exact hc)]
include hT in
theorem CkFrame.old (h : CkFrame L u m bd j F M) {c : BlockId} (hc : c < m.next) : M.blocks c = m.blocks c := by
  rw [h.entry hT (c := c) (Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)), (ckEntry_facts (u := u) hT m bd).1.old c hc]
include hT in
theorem CkFrame.next_le (h : CkFrame L u m bd j F M) : m.next + 4 ≤ M.next := by
  have := h.keeps.next_le; rw [h.fnext hT] at this; exact this
include hT in
theorem CkFrame.priv (h : CkFrame L u m bd j F M) {c : BlockId} (h1 : m.next + 2 ≤ c) (h2 : c < m.next + 4) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c (by rw [(ckEntry_facts (u := u) hT m bd).2.1]; exact h1)
    (by rw [(ckEntry_facts (u := u) hT m bd).2.1]; omega)
  rw [h.frame hT h2, hb'] at hb; cases hb; exact hs
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hA : CkA u b A)
include hT hA

theorem pureVal_ltN {j : Nat} (hi : cellVal M (b + 3) 4 true 4 = some (j : Int))
    (hn : cellVal M (b + 1) 4 true 4 = some 6) (lc : List SrcPos) :
    pureVal ⟨L, A⟩ M (ltI (rdV "n" tI lc[3]! lc[4]!) lc) = some (if (j : Int) < 6 then 1 else 0) := by
  have hri : pureVal ⟨L, A⟩ M (rdV "i" tI lc[0]! lc[1]!) = some (j : Int) :=
    pureVal_rdInt rfl (hA.declVol (by simp)) (by simp [refBlock, hA.i]) (access_tI hT) hi
  have hrn : pureVal ⟨L, A⟩ M (rdV "n" tI lc[3]! lc[4]!) = some 6 :=
    pureVal_rdInt rfl (hA.declVol (by simp)) (by simp [refBlock, hA.n]) (access_tI hT) hn
  rw [pureVal, hri, hrn]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {u bb : Nat}

/-- **`checksum`'s loop**, after `j` passes, makes the rest, then the
continuation `hk` goes on from the memory after 6. -/
theorem ck_loop (hL : CkLink L u bb) {m : Mem} {bd : BlockId} (hok : MemOK m) (hbo : BoBlock u bb m)
    (hD : RecBlock bd m) {stk : List Frame} {K : Cont} {lc li : List SrcPos} {bT bP : QualType}
    {lb lw lx lk lv : List SrcPos} {f₁ f₂ : Bool} {a c : SrcPos}
    (hk : ∀ A F M, CkA u m.next A → CkFrame L u m bd 6 F M → Exec L E log Q (.stmt .null K A stk M)) :
    ∀ n j, j + n = 6 → ∀ A F M, CkA u m.next A → CkFrame L u m bd j F M →
      Exec L E log Q (.stmt (ckLoop lc li bT bP lb lw lx lk lv f₁ f₂ a c) K A stk M) := by
  have hT := hL.target
  obtain ⟨hE, hEn, hEd, hEn6⟩ := ckEntry_facts (u := u) hT m bd
  have hfr : ∀ {c' blk}, m.blocks c' = some blk → c' < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  obtain ⟨⟨blkD, hbD, hokD⟩, hwD⟩ := hD
  obtain ⟨blkB, hbB, haB, hkB⟩ := hbo
  have hbdl : bd < m.next := hfr hbD
  have hbbl : bb < m.next := hfr hbB
  intro n
  induction n with
  | zero =>
    intro j hj A F M hA hF
    obtain rfl : j = 6 := by omega
    have hi : cellVal M (m.next + 3) 4 true 4 = some ((6 : Nat) : Int) := by
      rw [cellVal_eqB (hF.frame hT (c := m.next + 3) (by bomega)), hF.ci]
    have hn : cellVal M (m.next + 1) 4 true 4 = some 6 := by
      rw [cellVal_eqB (hF.entry hT (c := m.next + 1) (by bomega)), hEn6]
    exact exec_for (pureVal_ltN hT hA hi hn lc) (fun h1 => by simp at h1) (fun _ => hk A F M hA hF)
  | succ n ih =>
    intro j hj A F M hA hF
    have hj6 : j < 6 := by omega
    have hi : cellVal M (m.next + 3) 4 true 4 = some (j : Int) := by
      rw [cellVal_eqB (hF.frame hT (c := m.next + 3) (by bomega)), hF.ci]
    have hn : cellVal M (m.next + 1) 4 true 4 = some 6 := by
      rw [cellVal_eqB (hF.entry hT (c := m.next + 1) (by bomega)), hEn6]
    refine exec_for (pureVal_ltN hT hA hi hn lc) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    -- The body's block: `b` and `r` allocated.
    have hloc : ∀ x ∈ ["b", "r"], ∃ lv n al, A.localVar x = some lv ∧ LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv n al := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨_, 8, 8, hA.lv_eq (by simp), (ckLV_b_ptr hT).obj.local _ _⟩
      · exact ⟨_, 8, 8, hA.lv_eq (by simp), (ckLV_r_ptr hT).obj.local _ _⟩
    obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hF.ok
    have hcb₁ : CellAt M₁ M.next 8 8 := by
      simpa using hc₁ 0 (by decide) (hA.lv_eq (by simp)) ((ckLV_b_ptr hT).obj.local _ _)
    have hcw₁ : CellAt M₁ (M.next + 1) 8 8 := by
      simpa using hc₁ 1 (by decide) (hA.lv_eq (by simp)) ((ckLV_r_ptr hT).obj.local _ _)
    refine exec_block hal (exec_nullSeq ?_)
    have hnl : m.next + 4 ≤ M.next := hF.next_le hT
    have hM₁n : M₁.next = M.next + 2 := hp₁.next
    have hold₁ : ∀ c', c' < M.next → M₁.blocks c' = M.blocks c' := hp₁.old
    have hA' := hA.inner M.next
    -- `const unsigned char *b = bytes_of(&recs[i]);`
    have hcs := castCallee (E := E) hL.castFn log hA'.unit (bf := bb) (b := bd) (o := 8 * j)
      (es := #[elemP lb]) rfl
    have hI : ∀ M', Keeps M₁ M' → MemOK M' → CastArg L u "bytes_of" bb bd (8 * j) tcUC M' := by
      intro M' hk' _
      have e1 : ∀ c', c' < m.next → M'.blocks c' = m.blocks c' := fun c' hc' => by
        rw [hk'.old c' (by bomega), hold₁ c' (by bomega), hF.old hT hc']
      have ha1 : ptrAlign L.target (L.prog u) tcUC = 1 := by rw [hT]; rfl
      exact ⟨⟨blkB, by rw [e1 _ hbbl, hbB], haB, hkB⟩, blkD, by rw [e1 _ hbdl, hbD], hokD.2.1,
        by rw [ha1]; exact Nat.one_dvd _, .inl (by rw [ha1]; exact Nat.one_dvd _)⟩
    have hdM₁ : ptrCellAt M₁ m.next 0 8 = some (.blk bd 0 .whole) := by
      rw [ptrCellAt_eqB (hold₁ _ (by bomega)), ptrCellAt_eqB (hF.entry hT (by bomega)), hEd]
    have hiM₁ : cellVal M₁ (m.next + 3) 4 true 4 = some (j : Int) := by
      rw [cellVal_eqB (hold₁ _ (by bomega)), hi]
    have hDM₁ : CellAt M₁ bd 48 16 :=
      ⟨blkD, by rw [hold₁ _ (by bomega), hF.old hT hbdl, hbD], hokD⟩
    refine exec_initPtrCall hcs hI hok₁ ckIAct_b (hA'.lv_eq (by simp)) (ckLV_b_ptr hT) hcb₁
      (by rw [hM₁n]; bomega) (by simp [refBlock, hA.unit, hL.resolveBo])
      (argVals_elemP hT hA hdM₁ hiM₁ hj6 hDM₁ lb) fun M₂ hk₂ hok₂ => ?_
    -- `const struct rec *r = (const struct rec *)b;`
    have hold₂ : ∀ c', c' < M.next + 2 → M₂.blocks c' = M₁.blocks c' := fun c' hc' =>
      hk₂.old c' (by rw [hM₁n]; exact hc')
    have hqb : ptrCellAt (storePtrMem M₂ M.next 0 (.blk bd (8 * j) .whole)) M.next 0 8 = some (.blk bd (8 * j) .whole) :=
      ptrCellAt_storePtrMem (cellAt_eqB (hold₂ _ (by bomega)) hcb₁).readAt (.blk bd (8 * j) .whole)
    have hcw₃ : CellAt (storePtrMem M₂ M.next 0 (.blk bd (8 * j) .whole)) (M.next + 1) 8 8 :=
      cellAt_eqB (by rw [setMem_blocks_ne (by bomega), hold₂ _ (by bomega)]) hcw₁
    have hold₃ : ∀ c', c' < M.next → (storePtrMem M₂ M.next 0 (.blk bd (8 * j) .whole)).blocks c' = M.blocks c' := fun c' hc' => by
      rw [setMem_blocks_ne (by bomega), hold₂ _ (by bomega), hold₁ _ hc']
    have hDM₃ : CellAt (storePtrMem M₂ M.next 0 (.blk bd (8 * j) .whole)) bd 48 16 :=
      ⟨blkD, by rw [hold₃ _ (by bomega), hF.old hT hbdl, hbD], hokD⟩
    refine exec_nullSeq (exec_initPtrVar ckIAct_r (hA'.lv_eq (by simp)) (ckLV_r_ptr hT) hcw₃
      (ptrVal_castB hT hA hL.prog hqb hDM₃ lw f₁ f₂) (exec_nullSeq ?_))
    -- `s = (s << 7 | s >> 25) ^ (r->key * 31u + r->val);`
    generalize hM₄ : storePtrMem (storePtrMem M₂ M.next 0 (.blk bd (8 * j) .whole)) (M.next + 1) 0
      (.blk bd (8 * j) .whole) = M₄
    have hold₄ : ∀ c', c' < M.next → M₄.blocks c' = M.blocks c' := fun c' hc' => by
      rw [← hM₄, setMem_blocks_ne (by bomega), hold₃ _ hc']
    have hsM₄ : cellVal M₄ (m.next + 2) 4 false 4 = some (sumTo j : Int) := by
      rw [cellVal_eqB (hold₄ _ (by bomega)), cellVal_eqB (hF.frame hT (by bomega)), hF.cs]
    have hwM₄ : ptrCellAt M₄ (M.next + 1) 0 8 = some (.blk bd (8 * j) .whole) := by
      rw [← hM₄]; exact ptrCellAt_storePtrMem hcw₃.readAt _
    have hbM₄ : M₄.blocks bd = some blkD := by rw [hold₄ _ (by bomega), hF.old hT hbdl, hbD]
    have hkM₄ : cellValAt M₄ bd (8 * j) 4 false 4 = some (key j : Int) := by
      rw [cellValAt_eqB (hold₄ _ (by bomega)), cellValAt_eqB (hF.old hT hbdl)]; exact (hwD j hj6).1
    have hvM₄ : cellValAt M₄ bd (8 * j + 4) 4 false 4 = some (val j : Int) := by
      rw [cellValAt_eqB (hold₄ _ (by bomega)), cellValAt_eqB (hF.old hT hbdl)]; exact (hwD j hj6).2
    have hcsM₄ : CellAt M₄ (m.next + 2) 4 4 :=
      cellAt_eqB ((hold₄ _ (by bomega)).trans (hF.frame hT (by bomega))) (cellAt_of_cellVal hF.cs)
    have hst := pureVal_stepE hT hL.comps hA (c := M.next) hsM₄ (sumTo_lt j) hwM₄ hbM₄ hokD.2.1
      (by simp [Block.isObject, hokD.2.2.1]) (by have := hokD.2.2.2.1; omega) hkM₄ hvM₄ lx lk lv
    rw [← sumTo_succ] at hst
    refine exec_assignStmt ⟨⟨.local "s", tU, a, rfl, by simp [refBlock, hA'.s], rfl, hA'.declVol (by simp),
      access_tU hT⟩, hcsM₄, hst⟩ (exec_nullSeqEnd (exec_nullEnd ?_))
    -- The block ends: `b` and `r` die.
    generalize hv : ((sumTo (j + 1) : Nat) : Int) = v at *
    have hPX : Pushed (storeMem M (m.next + 2) 4 v) (storeMem (storePtrMem (storePtrMem M₁ M.next 0
        (.blk bd (8 * j) .whole)) (M.next + 1) 0 (.blk bd (8 * j) .whole)) (m.next + 2) 4 v) 2 :=
      Pushed.storeMem ((hp₁.setNew (Nat.le_refl _) _ _).setNew (by bomega) _ _) (by bomega) 4 v
    have hKX : Keeps (storeMem (storePtrMem (storePtrMem M₁ M.next 0 (.blk bd (8 * j) .whole)) (M.next + 1) 0
        (.blk bd (8 * j) .whole)) (m.next + 2) 4 v) (storeMem M₄ (m.next + 2) 4 v) := by
      rw [← hM₄]
      exact Keeps.storeMem (Keeps.setMem (Keeps.setMem hk₂ (by bomega) _ _) (by simp; bomega) _ _) (by simp; bomega) 4 v
    have hshS : ∀ blk, M.blocks (m.next + 2) = some blk → blk.shared = false := hF.priv hT (by bomega) (by bomega)
    have hokS : MemOK (storeMem M (m.next + 2) 4 v) := hF.ok.storeMem hshS 4 v
    have hnS : (storeMem M (m.next + 2) 4 v).next = M.next := storeMem_next
    have hpriv : ∀ c', M.next ≤ c' → c' < M.next + 2 → ∀ blk, M₂.blocks c' = some blk → blk.shared = false := by
      intro c' h1 h2 blk hb
      obtain ⟨blk', hb', hs, -⟩ := hp₁.new c' h1 h2
      rw [hold₂ _ h2, hb'] at hb; cases hb; exact hs
    have hok₄ : MemOK M₄ := by
      rw [← hM₄]
      refine (hok₂.setMem (hpriv _ (Nat.le_refl _) (by bomega)) _ _).setMem (fun blk hb => ?_) _ _
      rw [setMem_blocks_ne (by bomega)] at hb; exact hpriv _ (by bomega) (by bomega) blk hb
    have hok₅ : MemOK (storeMem M₄ (m.next + 2) 4 v) := hok₄.storeMem (fun blk hb => by
      rw [hold₄ _ (by bomega)] at hb; exact hshS blk hb) 4 v
    obtain ⟨pl₅, hpl₅⟩ := hok₅.minv.consistent
    have hK₆ := Keeps.callN hokS.fresh hPX hKX
    have hC₆ := Keeps.callN_consistent hPX hKX hpl₅
    rw [hnS] at hK₆ hC₆
    have hok₆ := hokS.keeps hK₆ ⟨_, hC₆⟩
    generalize hM₆ : (storeMem M₄ (m.next + 2) 4 v).freeAll (List.range' M.next 2) = M₆ at hK₆ hok₆
    have hold₆ : ∀ c', c' < M.next → M₆.blocks c' = (storeMem M (m.next + 2) 4 v).blocks c' := fun c' hc' =>
      hK₆.old c' (by rw [hnS]; exact hc')
    -- `i++`
    have hiM₆ : cellVal M₆ (m.next + 3) 4 true 4 = some (j : Int) := by
      rw [cellVal_eqB (hold₆ _ (by bomega)), cellVal_storeMem_ne (by bomega), hi]
    have hinc : Inc ⟨L, ckIAct A M.next⟩ M₆ (lvV "i" tI li[0]!) true (.signed 32) tI (m.next + 3) 4 true 4 j
        (j + 1) .int :=
      ⟨⟨.local "i", tI, li[0]!, rfl, by simp [refBlock, hA'.i], rfl, hA'.declVol (by simp), access_tI hT, rfl⟩, hiM₆,
        .int, true, 32, rfl, rfl, by rw [convInt_int hT (by bomega) (by bomega)]; exact intArith_add_signed ⟨by bomega, by bomega⟩⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_int hT (by bomega) (by bomega)]
    -- The invariant after the pass.
    have hciF : CellAt (storeMem F (m.next + 2) 4 v) (m.next + 3) 4 4 :=
      cellAt_storeMem_ne (by bomega) (cellAt_of_cellVal hF.ci)
    refine ih (j + 1) (by bomega) _ (storeMem (storeMem F (m.next + 2) 4 v) (m.next + 3) 4 ((j : Int) + 1)) _ hA' ?_
    have hFn := hF.fnext hT
    refine ⟨(hF.pushed.store (by rw [hEn]; bomega) 4 v).store (by rw [hEn]; bomega) 4 _, ?_, ?_, ?_, ?_⟩
    · exact Keeps.storeMem ((Keeps.storeMem hF.keeps (by bomega) 4 v).trans hK₆) (by rw [storeMem_next]; bomega) 4 _
    · exact hok₆.storeMem (fun blk hb => by
        rw [hold₆ _ (by bomega), storeMem_blocks_ne (by bomega)] at hb; exact hF.priv hT (by bomega) (by bomega) blk hb) 4 _
    · rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem' (cellAt_of_cellVal hF.cs), ← hv,
        (ckLV_s_int hT).wrap (fits_unsigned (by simpa using sumTo_lt (j + 1)))]
    · rw [cellVal_storeMem' hciF, (ckLV_i_int hT).wrap (by simp only [Fits, ↓reduceIte]; bomega)]
      push_cast; rfl
end

/-! ### The body -/

section
variable {L : Linked} {u : Nat} {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- `0` converted to `unsigned` by assignment: `unsigned s = 0;`. -/
theorem pureVal_cvU0 (l₀ l₁ : SrcPos) :
    pureVal ⟨L, A⟩ M (.mk (.conv .assign (cI 0 l₀) false false []) tU .rvalue l₁) = some 0 := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [convInt_uint hT (by decide) (by decide)]
end

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {u bb : Nat}

/-- **`checksum(recs, 6)` reaches its return of `sumTo 6`**: from its
entry, with the caller's memory `m` sound, `bytes_of`'s block live and
`recs` the start of the caller's 6 records with the contents `main`
writes (`RecBlock`, which the proof assumes; other contents, all zeros
say, can give another sum), the body reaches its `return` of `sumTo 6`
(C17 6.8.6.4p3), silently, and the continuation `hk` is given that
return state, with the memory after its scopes are freed sound and
keeping the caller's (C17 6.2.4p2; the model frees the body's locals
`s` and `i` first, then the two parameters' blocks); `ckCallee` resumes
the caller from it (`exec_retInternal`). -/
theorem ckSpec (hL : CkLink L u bb) {m : Mem} {bd : BlockId} (hok : MemOK m) (hbo : BoBlock u bb m)
    (hD : RecBlock bd m) {stk : List Frame}
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = ckDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int ((sumTo 6 : Nat) : Int)) k a' stk m₂)) :
    Exec L E log Q (.stmt ckBody.body (.endBlock (List.range' m.next 2) .stop) (ckAct u m.next) stk (ckEntry L u m bd)) := by
  have hT := hL.target
  obtain ⟨hE, hEn, -, -⟩ := ckEntry_facts (u := u) hT m bd
  have hokE : MemOK (ckEntry L u m bd) := MemOK.pushArgs (ckArgs_fit hT bd) hok
  obtain ⟨l₀, l₁, lz, lc, li, bT, bP, lb, lw, lx, lk, lv, f₁, f₂, a, c, r₁, r₂, hbody⟩ := ckBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["s", "i"], ∃ lv n al, (ckAct u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (ckAct u m.next).unit) (L.enums (ckAct u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 4, 4, rfl, (ckLV_s_int hT).obj.local _ _⟩
    · exact ⟨_, 4, 4, rfl, (ckLV_i_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal ?_
  have hA : CkA u m.next (ckBAct u m.next) := ckA_start
  have hcs₁ : CellAt M₁ (m.next + 2) 4 4 := by
    simpa using hc₁ 0 (by decide) rfl ((ckLV_s_int hT).obj.local _ _)
  have hci₁ : CellAt M₁ (m.next + 3) 4 4 := by
    have := hc₁ 1 (by decide) rfl ((ckLV_i_int hT).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hpriv : ∀ {X : Mem}, Pushed (ckEntry L u m bd) X 2 → ∀ c', m.next + 2 ≤ c' → c' < m.next + 4 →
      ∀ blk, X.blocks c' = some blk → blk.shared = false := by
    intro X hX c' h1 h2 blk hb
    obtain ⟨blk', hb', hs, -⟩ := hX.new c' (by rw [hEn]; exact h1) (by rw [hEn]; bomega)
    rw [hb'] at hb; cases hb; exact hs
  -- `unsigned s = 0;`
  refine exec_nullSeq (exec_initInt hA.s (hA.lv_eq (by simp)) (ckLV_s_int hT) hcs₁ (pureVal_cvU0 hT l₀ l₁) ?_)
  have hp₂ : Pushed (ckEntry L u m bd) (storeMem M₁ (m.next + 2) 4 0) 2 := hp₁.store (by rw [hEn]; bomega) 4 0
  have hok₂ : MemOK (storeMem M₁ (m.next + 2) 4 0) := hok₁.storeMem (hpriv hp₁ _ (by bomega) (by bomega)) 4 0
  -- `int i;`
  refine exec_nullSeq (exec_initNone (n := 4) hA.i (hA.lv_eq (by simp)) rfl (by rw [hT]; rfl) fun R hR => ?_)
  have hpR : Pushed (ckEntry L u m bd) R 2 := hp₂.resetOf (by rw [hEn]; bomega) hR
  have hokR : MemOK R := hok₂.resetOf (hpriv hp₂ _ (by bomega) (by bomega)) hR
  have hciR : CellAt R (m.next + 3) 4 4 := resetOf_cellAt hR (cellAt_storeMem_ne (by bomega) hci₁)
  -- `for (i = 0; ...)`
  refine exec_nullSeq (exec_block_nil (exec_nullSeq ?_))
  have hasg : Asg ⟨L, ckBAct u m.next⟩ R (lvV "i" tI lz[0]!) (cI 0 lz[1]!) (m.next + 3) 4 true 4 0 :=
    ⟨⟨.local "i", tI, lz[0]!, rfl, by simp [refBlock, hA.i], rfl, hA.declVol (by simp), access_tI hT⟩, hciR,
      by simp [pureVal]⟩
  refine exec_assignStmt hasg (exec_nullSeq ?_)
  have hp₀ : Pushed (ckEntry L u m bd) (storeMem R (m.next + 3) 4 0) 2 := hpR.store (by rw [hEn]; bomega) 4 0
  have hok₀ : MemOK (storeMem R (m.next + 3) 4 0) := hokR.storeMem (hpriv hpR _ (by bomega) (by bomega)) 4 0
  have hF₀ : CkFrame L u m bd 0 (storeMem R (m.next + 3) 4 0) (storeMem R (m.next + 3) 4 0) := by
    refine ⟨hp₀, Keeps.refl hok₀.fresh, hok₀, ?_, ?_⟩
    · rw [cellVal_storeMem_ne (by bomega), resetOf_cellVal_ne hR (by bomega), cellVal_storeMem' hcs₁,
        (ckLV_s_int hT).wrap (by simp [Fits])]
      rfl
    · rw [cellVal_storeMem' hciR, (ckLV_i_int hT).wrap (by simp [Fits])]
      rfl
  refine ck_loop hL hok hbo hD (fun A F M hA' hF => ?_) 6 0 rfl _ _ _ hA hF₀
  -- `return s;`
  refine exec_nullSeqEnd (exec_nullEnd (exec_nullSeq ?_))
  have e₀ : M.freeAll [] = M := rfl
  rw [e₀]
  have hs6 : cellVal M (m.next + 2) 4 false 4 = some ((sumTo 6 : Nat) : Int) := by
    rw [cellVal_eqB (hF.frame hT (c := m.next + 2) (by bomega)), hF.cs]
  have hret : pureVal ⟨L, A⟩ M (rdV "s" tU r₁ r₂) = some ((sumTo 6 : Nat) : Int) :=
    pureVal_rdInt rfl (hA'.declVol (by simp)) (by simp [refBlock, hA'.s]) (access_tU hT) hs6
  refine exec_ret hret ?_
  -- The frame dies.
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' (m.next + 2) ["s", "i"].length)
      (.endBlock (List.range' m.next 2) .stop))).scopes =
      (M'.freeAll (List.range' (ckEntry L u m bd).next 2)).freeAll (List.range' m.next 2) := fun M' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, hEn, List.length_cons, List.length_nil]
  have hK := Keeps.frame hok.fresh hokE.fresh hE hF.pushed hF.keeps
  obtain ⟨pl, hpl⟩ := hF.ok.minv.consistent
  have hC := Keeps.frame_consistent hokE.fresh hE hF.pushed hF.keeps hpl
  refine hk _ M A hA'.fn ?_ ?_
  · rw [hsc]; exact hK
  · rw [hsc]; exact hok.keeps hK ⟨_, hC⟩
end

end TrackerTheorems.Records
