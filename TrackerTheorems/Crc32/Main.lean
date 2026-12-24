/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.MainInv

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, `main`'s body declares `i` (C17 6.8.2, 6.7.9p10: no
initialiser, so no store), calls `make_table()`, which fills `table`
(`exec_mtCall`), calls `print_hex(crc32((const unsigned char *)check, 9))`
(`crCallee`, `reach_phReady`), fills `buf` (`fill_loop`), calls
`print_hex(crc32(buf, sizeof buf))`, and returns 0 (`main_spec`). The
two `print_hex` calls make the calls of `putchar` for `output`, whose
second CRC the proof names (`crcBytes bufBytes`) and never evaluates.
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `output` is the texts of the two calls of `print_hex`. -/
theorem output_eq : output = phText (crcBytes checkBytes) ++ phText (crcBytes bufBytes) := by
  simp [output, phText]

/-- **What `main` needs of the memory at its entry**: no definition of
`putchar` fixed but one the calls may fix; the blocks of `putchar`,
`print_hex`, `crc32` and `make_table` live; `hex` holding the digits;
`table` and `buf` writable arrays; `check` holding the bytes of
`"123456789"`, its ten bytes passing the decay's check; the globals'
blocks below the next block id. -/
structure MPre (L : Linked) (E : EnvSpec) (u : Nat) (I : Ids) (m : Mem) : Prop where
  ext : ExtInv L E u pcFty m
  pc : PcBlock I.pc m
  ph : PhBlock u I.ph m
  cr : CrBlock u I.cr m
  mt : MtBlock u I.mt m
  hex : hxTable I.hex m
  tbl : ArrBlk I.tbl 1024 m
  buf : ArrBlk I.buf 65536 m
  ck : Bytes1 I.chk checkBytes m
  ckd : ∃ blk, m.blocks I.chk = some blk ∧ DecayOK blk 10 1
  hN : I.n ≤ m.next

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`print_hex(crc32(…));`**, the call of `crc32` on the `bs.length`
bytes `bs` at the start of the block `bp`: the calls of `putchar` for
`phText (crcBytes bs)`, `MInv` kept. -/
theorem reach_phCrc (hL : CLink L E u I) (hW : ∀ c, PutW c → W c) {b : BlockId} {M : Mem}
    (hi : MInv L E u I b M) {bp : BlockId} {bs : List Nat} (hn : bs.length < 2 ^ 64)
    (hbs : ∀ M', Keeps M M' → Bytes1 bp bs M') {es : Array Ast.Expr}
    (hty : es.toList.map (·.ty.ty) = [tPcUC.ty, .int .ulong])
    (hv : argVals ⟨L, mA u b⟩ M es.toList = some [.ptr (.blk bp 0 .whole), .int (bs.length : Int)])
    {pT pP cT cP : QualType} {q₁ q₂ q₃ c₁ c₂ c₃ : SrcPos} {K : Cont} {log : List Event}
    (hP : ∀ p, WritesPre (phText (crcBytes bs)) p → P (log ++ p))
    (hk : ∀ evs M', Writes (phText (crcBytes bs)) evs → MInv L E u I b M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (call1E (.global "print_hex" none) pT q₁ pP q₂
        (callNE (.global "crc32" none) cT c₁ cP c₂ es crcFty false tU .rvalue c₃) phFty false tVoid .rvalue q₃))
        K (mA u b) [] M, log) := by
  haveI := hL.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], _, [], rfl, .nil, .inl rfl⟩
  refine only_exprS.reach hP₀ ?_
  have hcs := crCallee hL log (a := mA u b) rfl (bp := bp) (bs := bs) hn hty
  refine Exec.reach (exec_call1Call notAsm_discard hcs
    (fun M' hk' hok' => ⟨(hi.keeps hL hk' hok').gb.cr, (hi.keeps hL hk' hok').gb.tbl, (hi.keeps hL hk' hok').gb.tto,
      hbs M' hk'⟩) hi.ok
    (show refBlock ⟨L, mA u b⟩ (.global "print_hex" none) = some I.ph from hL.rPh)
    (show refBlock ⟨L, mA u b⟩ (.global "crc32" none) = some I.cr from hL.rCr) hv) hP₀ ?_
  rintro _ ⟨M₁, fpa, hk₁, hok₁, hfa, rfl⟩
  have hi₁ := hi.keeps hL hk₁ hok₁
  exact reach_phReady hL hW rfl rfl (crcBytes_lt bs) hfa hi₁.ok hi₁.ext hi₁.gb.pc hi₁.gb.hex hi₁.gb.ph hP
    fun evs m₂ hw hk₂ hok₂ hext₂ => hk evs m₂ hw (hi₁.keepsE hL hk₂ hok₂ hext₂)
end

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} {P : List Event → Prop} {W Q : State × List Event → Prop}

open Common in
/-- **`main`'s body makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀`, sound and with `MPre`, with the
traces of those calls in progress allowed (`P`) and every state waiting
in a call of `putchar` allowed (`W`), every execution reaches its
`return 0`, the calls made (`Writes output`), each having returned as the
contract allows, from which the continuation goes on, or ends allowed. -/
theorem main_spec (hL : CLink L E u I) (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀)
    (hpre : MPre L E u I m₀) (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨mT, mP, m₁, m₂, m₃, pT, pP, cT, cP, q₁, q₂, q₃, c₁, c₂, c₃, lk, g₁, g₂, l₉, lz, lc, li, lf, vm, f₁, f₂,
    r₁, r₂, r₃, s₁, s₂, s₃, lb, h₁, h₂, vm', ls, t₁, t₂, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  have hN := hpre.hN
  have hlt := hL.ids_lt
  -- The block: `i`'s block `m₀.next`.
  have hloc : ∀ x ∈ ["i"], ∃ lv n al, (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) (L.enums (Act.start u mainDecl mainBody).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, 8, 8, mPA_i, (mLVi_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hck₁ : CellAt M₁ m₀.next 8 8 := by simpa using hc₁ 0 (by decide) mPA_i ((mLVi_int hT).obj.local _ _)
  -- `unsigned long i;`
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 8) (mA_i (u := u) (b := m₀.next)) mA_lvi rfl (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R, hR, rfl⟩
  have hpR : Pushed m₀ R 1 := hp₁.resetOf (b := m₀.next) (Nat.le_refl _) hR
  have hnewR := hpR.new m₀.next (Nat.le_refl _) (by bomega)
  have hokR : MemOK R := hok₁.resetOf (fun blk hb => by
    obtain ⟨blk', hb', hs, -⟩ := hp₁.new m₀.next (Nat.le_refl _) (by simp)
    rw [hb] at hb'; cases hb'; exact hs) hR
  have hckR : CellAt R m₀.next 8 8 := resetOf_cellAt hR hck₁
  have holdR : ∀ c, c < m₀.next → R.blocks c = m₀.blocks c := hpR.old
  -- `make_table();`
  refine reach_of_rule exec_nullSeq hP₀ ?_
  have htR : ArrBlk I.tbl 1024 R := hpre.tbl.of_blocks (holdR _ (by have := hlt I.tbl (by simp); bomega))
  have hmR : MtBlock u I.mt R := by
    obtain ⟨blk, hb, hr⟩ := hpre.mt
    exact ⟨blk, (holdR _ (by have := hL.globals _ _ hL.rMt; bomega)).trans hb, hr⟩
  refine Exec.reach (exec_mtCall hL (Q := fun st => ∃ M, Keeps (tblMem I.tbl R 256) M ∧ MemOK M ∧
      st = .stmt .null _ (mA u m₀.next) [] M) (a := mA u m₀.next) rfl hokR (by have := hlt I.tbl (by simp); rw [hpR.next]; bomega)
    htR hmR (fun M hk' hok' => .done ⟨M, hk', hok', rfl⟩)) hP₀ ?_
  rintro _ ⟨M₂, hk₂, hok₂, rfl⟩
  have hold₂ : ∀ c, c < m₀.next + 1 → M₂.blocks c = (tblMem I.tbl R 256).blocks c := fun c hc =>
    hk₂.old c (by rw [tblMem_next, hpR.next]; exact hc)
  have hold₂' : ∀ c, c < m₀.next → c ≠ I.tbl → M₂.blocks c = m₀.blocks c := fun c hc hne => by
    rw [hold₂ c (by bomega), tblMem_blocks_ne hne, holdR c hc]
  have hg : ∀ c ∈ [I.pc, I.ph, I.cr, I.hex, I.chk], M₂.blocks c = m₀.blocks c := by
    intro c hc
    have hc' : c ∈ [I.pc, I.ph, I.cr, I.hex, I.tbl, I.chk, I.buf] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with h | h | h | h | h <;> simp [h]
    have := hlt c hc'
    exact hold₂' c (by bomega) (hL.tblNe c hc)
  have hbt : M₂.blocks I.tbl = (tblMem I.tbl R 256).blocks I.tbl := hold₂ _ (by have := hlt I.tbl (by simp); bomega)
  have hbne : I.buf ≠ I.tbl := fun e => hL.bufNe I.tbl (by simp) e.symm
  have hi₂ : MInv L E u I m₀.next M₂ := {
    ok := hok₂
    ext := hpre.ext.of_ext (by rw [hk₂.ext, tblMem_extCalls, resetOf_extCalls hR, hp₁.ext])
    gb := {
      pc := by obtain ⟨blk, hb, hr⟩ := hpre.pc; exact ⟨blk, (hg _ (by simp)).trans hb, hr⟩
      ph := by obtain ⟨blk, hb, hr⟩ := hpre.ph; exact ⟨blk, (hg _ (by simp)).trans hb, hr⟩
      cr := by obtain ⟨blk, hb, hr⟩ := hpre.cr; exact ⟨blk, (hg _ (by simp)).trans hb, hr⟩
      hex := hpre.hex.of_blocks (hg _ (by simp))
      tbl := (htR.tblMem 256).of_blocks hbt
      tto := (tblTo_tblMem htR 256 (Nat.le_refl _)).of_blocks hbt
      ck := hpre.ck.of_blocks (hg _ (by simp))
      ckd := by obtain ⟨blk, hb, hr⟩ := hpre.ckd; exact ⟨blk, (hg _ (by simp)).trans hb, hr⟩ }
    buf := hpre.buf.of_blocks (hold₂' _ (by have := hlt I.buf (by simp); bomega) hbne)
    hN := hN
    next := by have := hk₂.next_le; rw [tblMem_next, hpR.next] at this; bomega
    ci := by
      obtain ⟨blk, hb, hr⟩ := hckR
      have hne' : m₀.next ≠ I.tbl := by have := hlt I.tbl (by simp); bomega
      exact ⟨blk, by rw [hold₂ _ (by bomega), tblMem_blocks_ne hne']; exact hb, hr⟩
    iblk := by
      obtain ⟨blk, hb, hs, -⟩ := hnewR
      have hne' : m₀.next ≠ I.tbl := by have := hlt I.tbl (by simp); bomega
      exact ⟨blk, by rw [hold₂ _ (by bomega), tblMem_blocks_ne hne']; exact hb, hs⟩ }
  -- `print_hex(crc32((const unsigned char *)check, 9));`
  rw [output_eq] at hP
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_phCrc hL hW hi₂ (by decide) (fun M' hk' => hi₂.gb.ck.of_blocks (hk'.old _ (by
      have := hlt I.chk (by simp); have := hi₂.next; bomega))) rfl
    (argVals_ck hT hL.rChk hi₂.gb.ckd lk g₁ g₂ l₉) (fun p hp => hP p (hp.append _)) fun evs₁ M₃ hw₁ hi₃ => ?_
  have hP₁ : P (log₀ ++ evs₁) := by simpa using hP _ ((WritesPre.done hw₁).append _)
  -- `{ i = 0; for (; i < sizeof buf; i++) buf[i] = …; }`
  refine reach_of_rule exec_nullSeq hP₁ ?_
  refine reach_of_rule exec_block_nil hP₁ (reach_of_rule exec_nullSeq hP₁ ?_)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tUL, lz[2]!, rfl, mA_i, rfl, mA_declVol,
    access_tUL hT⟩, hi₃.ci, pv_cAsUL hT (by decide) (by decide) _ _⟩) hP₁ (reach_of_rule exec_nullSeq hP₁ ?_)
  refine Exec.reach (fill_loop hL (Q := fun st => ∃ M, st = .stmt .null _ (mA u m₀.next) [] M ∧
      MInv L E u I m₀.next M ∧ Bytes1 I.buf bufBytes M) (fun M hi hb => .done ⟨M, rfl, hi, hb⟩) 65536 0 rfl _
    (hi₃.store hL 0) (by rw [cellVal_storeMem' hi₃.ci]; rfl) (fun k hk => absurd hk (Nat.not_lt_zero _))) hP₁ ?_
  rintro _ ⟨M₄, rfl, hi₄, hb₄⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₁ ?_
  -- `print_hex(crc32(buf, sizeof buf));`
  refine reach_phCrc hL hW hi₄ (by rw [bufBytes_length]; decide) (fun M' hk' => hb₄.of_blocks (hk'.old _ (by
      have := hlt I.buf (by simp); have := hi₄.hN; have := hi₄.next; bomega))) rfl
    (argVals_buf hT hL.rBuf hi₄.buf lb h₁ h₂ vm' ls)
    (fun p hp => by rw [List.append_assoc]; exact hP _ (hp.prepend hw₁)) fun evs₂ M₅ hw₂ hi₅ => ?_
  have hw : Writes output (evs₁ ++ evs₂) := by rw [output_eq]; exact hw₁.append hw₂
  have hPg : P (log₀ ++ (evs₁ ++ evs₂)) := by rw [← output_eq] at hP; exact hP _ (WritesPre.done hw)
  -- `return 0;`
  have hfree : MemOK (M₅.freeAll [m₀.next]) :=
    hi₅.ok.freeAll_alive (by simp) fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      obtain ⟨blk, hb, hr⟩ := hi₅.ci; exact ⟨blk, hb, hr.2.1⟩
  have hfin := hk _ _ (.seq [.ret (some (cI 0 t₂))] (.endBlock [m₀.next] (.endBlock [] .stop))) (mA u m₀.next) hw
    rfl rfl (by simpa [Cont.scopes] using hfree)
  rw [List.append_assoc]
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPg hfin
end

end TrackerTheorems.Crc32
