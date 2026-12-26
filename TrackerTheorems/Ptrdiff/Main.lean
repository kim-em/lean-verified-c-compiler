/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.Loop

/-!
# `main` makes the calls of `putchar` for `output`

`main_spec : MainSpecOK`: from its entry, every execution of `main`'s
body makes the calls of `putchar` for `output` and reaches its
`return 0`, or the environment, in control during a call of `putchar`,
idles there for ever or breaks its contract. The steps:

* `end` and `v` are allocated (`allocLocals_main`);
* `int *end = table + 12;` stores the one-past pointer in `end`
  (`exec_initPtr`, `ptrVal_endE`); `int v;` leaves `v`'s bytes as they
  are or indeterminate; `v = 0;`;
* the loop passes `output` to `putchar` (`loop_spec`);
* `return 0`.
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

/-- `main`'s locals allocated, `end` at `M.next` and `v` after it. -/
theorem allocLocals_main {M : Mem} (hpl₁ : ∃ pl, Consistent (lAlloc L u "end" 8 M).1 pl)
    (hpl₂ : ∃ pl, Consistent (lAlloc L u "v" 4 (lAlloc L u "end" 8 M).1).1 pl) :
    AllocLocals L (Act.start u mainDecl mainBody) M ["end", "v"] (mA u M.next)
      (lAlloc L u "v" 4 (lAlloc L u "end" 8 M).1).1 [M.next, M.next + 1] := by
  have h : AllocLocals L (Act.start u mainDecl mainBody) M ["end", "v"]
      (((Act.start u mainDecl mainBody).bind "end" (lAlloc L u "end" 8 M).2).bind "v"
        (lAlloc L u "v" 4 (lAlloc L u "end" 8 M).1).2)
      (lAlloc L u "v" 4 (lAlloc L u "end" 8 M).1).1
      [(lAlloc L u "end" 8 M).2, (lAlloc L u "v" 4 (lAlloc L u "end" 8 M).1).2] :=
    AllocLocals.cons (mLV_eq u (.inl rfl)) (by rw [mLV_end, hT]; rfl) hpl₁
      (AllocLocals.cons (mLV_eq u (.inr (.inl rfl))) (by rw [mLV_v, hT]; rfl) hpl₂ .nil)
  rw [lAlloc_next, lAlloc_next, lAlloc_next'] at h
  exact h
end

/-- **`main` makes the calls of `putchar` for `output`** (`MainSpec`,
module documentation), given `print_long`'s and `find`'s
specifications. -/
theorem main_spec : MainSpecOK := by
  intro L E u bt bf bp bc N hL hp hf P W Q hW log₀ m₀ hok₀ hext₀ hpb₀ hfb₀ htb₀ hN₀ hP hk
  haveI := hL.pl.pre
  have hT := hL.pl.target
  have hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N := by
    intro b' hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    · exact hL.globals _ _ hL.resolveTable
    · exact hL.globals _ _ hL.fd.resolve
    · exact hL.globals _ _ hL.pl.resolve
    · exact hL.globals _ _ hL.pl.resolvePc
  obtain ⟨fT, fP, cT, cP, pT, pP, le, lz, lc, lst, la, lf, ld, ld', lsp, lnl, lp, ls, r₁, r₂, hbody⟩ :=
    mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], rfl, .nil, .inl rfl⟩
  -- The block: `end` and `v` allocated.
  have hok₁ : MemOK (lAlloc L u "end" 8 m₀).1 := lAlloc_memOK hT (.inl ⟨rfl, rfl⟩) hok₀
  have hok₂ : MemOK (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1 := lAlloc_memOK hT (.inr (.inl ⟨rfl, rfl⟩)) hok₁
  refine reach_of_rule (exec_block (allocLocals_main hT hok₁.minv.consistent hok₂.minv.consistent)) hP₀ ?_
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  have hn₁ := lAlloc_next' (L := L) (u := u) "end" 8 m₀
  have hold₂ : ∀ c, c < m₀.next → (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1.blocks c = m₀.blocks c :=
    fun c hc => by rw [lAlloc_blocks_ne _ (by rw [hn₁]; bomega), lAlloc_blocks_ne _ (by bomega)]
  have hnx₂ : (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1.next = m₀.next + 2 := by
    rw [lAlloc_next', hn₁]
  have hext₂ : (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1.extCalls = m₀.extCalls := rfl
  have hcellE : CellAt (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1 m₀.next 8 8 := by
    obtain ⟨blk, hb, hok'⟩ := lAlloc_cellAt (L := L) (u := u) hT (.inl ⟨rfl, rfl⟩) m₀
    exact ⟨blk, by rw [lAlloc_blocks_ne _ (by rw [hn₁]; bomega), hb], hok'⟩
  have hcellV : CellAt (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1 (m₀.next + 1) 4 4 := by
    have := lAlloc_cellAt (L := L) (u := u) hT (.inr (.inl ⟨rfl, rfl⟩)) (lAlloc L u "end" 8 m₀).1
    rwa [hn₁] at this
  obtain ⟨blkE, hbE, haE, hsE⟩ : ∃ blk, (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1.blocks m₀.next = some blk ∧
      blk.alive = true ∧ blk.shared = false := by
    obtain ⟨blk, hb, ha, hs⟩ := lAlloc_blk (L := L) (u := u) hT (.inl ⟨rfl, rfl⟩) m₀
    exact ⟨blk, by rw [lAlloc_blocks_ne _ (by rw [hn₁]; bomega), hb], ha, hs⟩
  obtain ⟨blkV, hbV, haV, hsV⟩ : ∃ blk, (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1.blocks (m₀.next + 1) =
      some blk ∧ blk.alive = true ∧ blk.shared = false := by
    have := lAlloc_blk (L := L) (u := u) hT (.inr (.inl ⟨rfl, rfl⟩)) (lAlloc L u "end" 8 m₀).1
    rwa [hn₁] at this
  generalize (lAlloc L u "v" 4 (lAlloc L u "end" 8 m₀).1).1 = M₂ at hok₂ hold₂ hnx₂ hext₂ hcellE hcellV hbE hbV
  generalize hb : m₀.next = b at hN₀ hfr hold₂ hnx₂ hcellE hcellV hbE hbV
  have htb₂ : TableBlock bt M₂ := by
    obtain ⟨blk, hb', hrest⟩ := htb₀; exact ⟨blk, by rw [hold₂ _ (hb ▸ hfr hb'), hb'], hrest⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int *end = table + 12;`
  refine reach_of_rule (fun h => exec_initPtr (.inl rfl) (mA_end u b) (mA_localVar u b (.inl rfl)) (by rw [mLV_end]; rfl)
    (by rw [mLV_end]; rfl) (by rw [mLV_end]; exact access_tP hT) (by rw [mLV_end]; rfl) hcellE.readAt
    (ptrVal_endE hT (refBlock_global hL.resolveTable) htb₂ le) h) hP₀ ?_
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int v;`
  refine Exec.reach (exec_initNone_post (mA_v u b) (mA_localVar u b (.inr (.inl rfl))) (by rw [mLV_v]; rfl)
    (by rw [mLV_v, hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₃, hr, rfl⟩
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `v = 0;`
  have hbE' : (storePtrMem M₂ b 0 (.blk bt 48 .whole)).blocks (b + 1) = M₂.blocks (b + 1) := setMem_blocks_ne (by bomega)
  have hcellV₃ : CellAt M₃ (b + 1) 4 4 := resetOf_cellAt hr (cellAt_setMem hcellV)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "v", tI, lz[0]!, rfl, mA_v u b, rfl,
    declVol_mA (.inr (.inl rfl)), access_tI hT⟩, hcellV₃, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- The loop's memory at its start.
  have hokE : MemOK (storePtrMem M₂ b 0 (.blk bt 48 .whole)) :=
    hok₂.setMem (fun blk h => by rw [hbE] at h; cases h; exact hsE) _ _
  have hok₃ : MemOK M₃ := hokE.resetOf (fun blk h => by rw [hbE', hbV] at h; cases h; exact hsV) hr
  obtain ⟨blkV₃, hbV₃, haV₃, hsV₃⟩ := resetOf_flags hr (by rw [hbE']; exact hbV)
  have hok₄ : MemOK (storeMem M₃ (b + 1) 4 0) :=
    hok₃.storeMem (fun blk h => by rw [hbV₃] at h; cases h; rw [hsV₃, hsV]) 4 0
  obtain ⟨blkV₄, hbV₄, haV₄, hsV₄⟩ := storeMem_flags hbV₃ 4 0
  have hlow : ∀ c, c ≠ b → c ≠ b + 1 → (storeMem M₃ (b + 1) 4 0).blocks c = M₂.blocks c := fun c h₁ h₂ => by
    rw [storeMem_blocks_ne h₂, resetOf_blocks_ne hr h₂, setMem_blocks_ne h₁]
  have hglob : ∀ c, c < N → (storeMem M₃ (b + 1) 4 0).blocks c = m₀.blocks c := fun c hc => by
    rw [hlow c (by bomega) (by bomega), hold₂ c (by bomega)]
  obtain ⟨⟨blk₁, hb₁, ha₁, hk₁⟩, blk₂, hb₂, ha₂, hk₂⟩ := hpb₀
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := hfb₀
  obtain ⟨blk₄, hb₄, hrest₄⟩ := htb₀
  have hEb : (storeMem M₃ (b + 1) 4 0).blocks b = (storePtrMem M₂ b 0 (.blk bt 48 .whole)).blocks b := by
    rw [storeMem_blocks_ne (by bomega), resetOf_blocks_ne hr (by bomega)]
  obtain ⟨blkE', hbE'', haE', -⟩ := setMem_flags hbE 0 (ptrFrags (.blk bt 48 .whole))
  have hi₀ : MInv L E u bt bf bp bc N b 0 (storeMem M₃ (b + 1) 4 0) := {
    target := hT
    ok := hok₄
    ext := hext₀.of_ext (by rw [storeMem_extCalls', resetOf_extCalls hr, setMem_extCalls, hext₂])
    pb := ⟨⟨blk₁, by rw [hglob _ (hlt bp (by simp)), hb₁], ha₁, hk₁⟩,
      blk₂, by rw [hglob _ (hlt bc (by simp)), hb₂], ha₂, hk₂⟩
    fb := ⟨blk₃, by rw [hglob _ (hlt bf (by simp)), hb₃], ha₃, hk₃⟩
    tb := ⟨blk₄, by rw [hglob _ (hlt bt (by simp)), hb₄], hrest₄⟩
    hN := hN₀
    next := by rw [storeMem_next, resetOf_next hr, setMem_next, hnx₂]; bomega
    ce := by rw [ptrCellAt_of_blocks hEb]; exact ptrCellAt_storePtrMem hcellE.readAt _
    eblk := ⟨blkE', by rw [hEb, hbE''], haE'.trans haE⟩
    cv := by rw [cellVal_storeMem' hcellV₃, (mLV_v_int hT).wrap (by simp only [Fits, ↓reduceIte]; omega)]
    vblk := ⟨blkV₄, hbV₄, haV₄.trans (haV₃.trans haV), hsV₄.trans (hsV₃.trans hsV)⟩ }
  -- The loop, then `return 0;`.
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop_spec hL hp hf hlt hW log₀ (fun p hp' => hP p hp') (fun evs M a ha hw hi => ?_) 10 0 rfl _ [] (mA u b)
    (.inl rfl) hi₀ .nil
  have hPc : P (log₀ ++ evs) := hP _ (WritesPre.done hw)
  obtain ⟨blkE₅, hbE₅, haE₅⟩ := hi.eblk
  obtain ⟨blkV₅, hbV₅, haV₅, -⟩ := hi.vblk
  have hfin := hk evs M (.seq [ret0 r₂] (.endBlock [b, b + 1] (.endBlock [] .stop))) a hw ha.fn ha.resDest
    (by simpa [Cont.scopes] using hi.ok.freeAll_two hbE₅ haE₅ hbV₅ haV₅ (by bomega))
  exact reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq (exec_ret rfl h)))) hPc hfin

end TrackerTheorems.Ptrdiff
