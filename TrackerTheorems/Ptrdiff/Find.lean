/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.FindSpec
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Logic.PushedE

/-!
# `find` returns the pointer to `v`'s first occurrence

`find`'s specification, `FindSpec`, holds of every link with `FdLink`
(`findSpecOK`). The proof is by a loop invariant (`fd_loop`), by
induction on the iterations left, `scan v - i`: before the `i`-th test
of `while (p != end && *p != v) p++;`, for `i ≤ scan v`, the memory is
observed (`Observed`: the comparisons `p != end` record placement
constraints, nothing else) from a frame `S` (`FdFrame`), the caller's
memory with `find`'s three parameter cells pushed (`Pushed`), sound, whose `p` cell
holds the pointer `4 * i` bytes into `table`'s block, the other two
cells holding `end` and `v` as at the entry. The elements before `i`
differ from `v` (`Output.lean`'s `scan` is the first index of `v`, or
12), so the test is 1 for `i < scan v`, and `p++` moves `p` to `i + 1`
(a store to the frame's `p` cell, which keeps the invariant); at
`i = scan v` the test is 0 (the end, or `*p == v`), and `return p;`
returns the pointer `4 * scan v` bytes on. At the return the frame's
three blocks die and the caller's memory is kept but for the
observations (`KeepsP`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **`find`'s entry memory is sound** when the caller's is and its
pointer arguments' ambiguities may join it (`AmbJoin`; none for block
pointers). -/
theorem memOK_fdEntry {L : Linked} {u : Nat} {m : Mem} (h : MemOK m) (p q : Ptr) {v : Int} (hv : Fits true 4 v)
    (hpq : AmbJoin m (ValsAmb [.ptr p, .ptr q, .int v]) := by amb_none) :
    MemOK (fdEntry L u m p q v) := MemOK.pushArgs (fdArgs_fit rfl hv) h hpq

/-! ### The activation -/

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem fdAct_p : (fdAct u b).locals "p" = some b := by simp [Act.bind, bindFrom]
theorem fdAct_end : (fdAct u b).locals "end" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem fdAct_v : (fdAct u b).locals "v" = some (b + 2) := by simp [Act.bind, bindFrom]
theorem fdAct_fn : (fdAct u b).fn = fdDecl := by rfl

theorem fd_declVol_p : declVol ⟨L, fdAct u b⟩ (.local "p") = false := by
  simp [declVol, Act.localVar, Act.bind, bindFrom]; rfl
theorem fd_declVol_end : declVol ⟨L, fdAct u b⟩ (.local "end") = false := by
  simp [declVol, Act.localVar, Act.bind, bindFrom]; rfl
theorem fd_declVol_v : declVol ⟨L, fdAct u b⟩ (.local "v") = false := by
  simp [declVol, Act.localVar, Act.bind, bindFrom]; rfl

end

/-! ### The test's values -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux) {u : Nat} {b : BlockId} {M : Mem}
include hT

/-- A pointer parameter, read whole. -/
theorem fd_rdP {x : String} {bx : BlockId} (hbx : (fdAct u b).locals x = some bx)
    (hd : declVol ⟨L, fdAct u b⟩ (.local x) = false) {q : Ptr} (hq : ptrCellAt M bx 0 8 = some q) (l₁ l₂ : SrcPos) :
    ptrVal ⟨L, fdAct u b⟩ M (rdP x l₁ l₂) = some q := by
  have ht : ptrTy tP = true := rfl
  simp [ptrVal, readPtr, ht, hd, refBlock, hbx, access_tP hT, hq]

/-- `v`, read. -/
theorem fd_rdV {v : Int} (hv : cellVal M (b + 2) 4 true 4 = some v) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, fdAct u b⟩ M (rdV l₁ l₂) = some v := by
  have h := readVal_eq (X := ⟨L, fdAct u b⟩) (m := M) (t := tI) rfl fd_declVol_v
    (show refBlock ⟨L, fdAct u b⟩ (.local "v") = some (b + 2) by simp [refBlock, fdAct_v]) (access_tI hT)
  rw [hv] at h
  exact h

/-- `p != end` for two pointers into one live block: their offsets
differ. -/
theorem fd_neEnd {bt o oe : Nat} (hp : ptrCellAt M b 0 8 = some (.blk bt o .whole))
    (he : ptrCellAt M (b + 1) 0 8 = some (.blk bt oe .whole)) (hal : M.isAlive bt) (l : List SrcPos) :
    condVal ⟨L, fdAct u b⟩ M (neEnd l) = some (if o = oe then 0 else 1) := by
  have hl : M.aliveB bt = true := aliveB_iff.mpr hal
  have hne : (CmpOp.ne == CmpOp.eq) = false := rfl
  simp only [condVal, fd_rdP hT fdAct_p fd_declVol_p hp, fd_rdP hT fdAct_end fd_declVol_end he, ptrEqVal_blk_self, hl]
  by_cases h : o = oe <;> simp [h, hne, hl]

/-- `*p != v`. -/
theorem fd_neV {bt o : Nat} {x v : Int} (hp : ptrCellAt M b 0 8 = some (.blk bt o .whole))
    (hx : cellValAt M bt o 4 true 4 = some x) (hv : cellVal M (b + 2) 4 true 4 = some v) (l : List SrcPos) :
    pureVal ⟨L, fdAct u b⟩ M (neV l) = some (if x = v then 0 else 1) := by
  have hti : intTy tI = true := rfl
  have hs : pureVal ⟨L, fdAct u b⟩ M (rdStar l) = some x := by
    rw [rdStar, pureVal.eq_3]
    simp [volFree, namedObj, ptrObj, fd_rdP hT fdAct_p fd_declVol_p hp, access_tI hT, hx, hti]
  have hr := fd_rdV (u := u) hT hv l[4]! l[5]!
  rw [neV, pureVal.eq_7]
  simp only [Ast.Expr.ty, rdStar, hti, cmpIsInt, Bool.and_self, ↓reduceIte]
  rw [← rdStar, hs, hr]
  by_cases h : x = v <;> simp [h, cmpNum]

/-- **The loop's test**: 0 at the end, else whether `*p` is not `v`
(`*p` is read only before the end). -/
theorem fd_cond {bt o oe : Nat} {x v : Int} (hp : ptrCellAt M b 0 8 = some (.blk bt o .whole))
    (he : ptrCellAt M (b + 1) 0 8 = some (.blk bt oe .whole)) (hal : M.isAlive bt)
    (hx : o ≠ oe → cellValAt M bt o 4 true 4 = some x) (hv : cellVal M (b + 2) 4 true 4 = some v)
    (l₁ l₂ : List SrcPos) (l : SrcPos) :
    condVal ⟨L, fdAct u b⟩ M (fdCond l₁ l₂ l) = some (if o = oe then 0 else if x = v then 0 else 1) := by
  have hn := fd_neEnd (u := u) hT hp he hal l₁
  have e : condVal ⟨L, fdAct u b⟩ M (fdCond l₁ l₂ l) =
      (match opTruth M (neEnd l₁).ty (condVal ⟨L, fdAct u b⟩ M (neEnd l₁)) (ptrVal ⟨L, fdAct u b⟩ M (neEnd l₁)) with
      | some x => if x = 0 then some 0 else
        (opTruth M (neV l₂).ty (condVal ⟨L, fdAct u b⟩ M (neV l₂)) (ptrVal ⟨L, fdAct u b⟩ M (neV l₂))).map
          fun y => if y = 0 then 0 else 1
      | none => none) := by rfl
  rw [e, hn, opTruth_some]
  by_cases h : o = oe
  · simp [h]
  · rw [condVal_of_pureVal (fd_neV (u := u) hT hp (hx h) hv l₂), opTruth_some]
    by_cases h' : x = v <;> simp [h, h']

end

/-! ### The table -/

/-- The elements before `scan v` differ from `v`. -/
theorem table_lt_scan {v : Int} {i : Nat} (h : i < scan v) : table.getD i 0 ≠ v := by
  have hl : i < table.length := Nat.lt_of_lt_of_le h (scan_le v)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  intro e
  have := List.not_of_lt_findIdx h
  simp [e] at this

/-- The element at `scan v`, if any, is `v`. -/
theorem table_scan {v : Int} (h : scan v < 12) : table.getD (scan v) 0 = v := by
  unfold scan at h ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  simpa using List.findIdx_getElem (xs := table) (p := (· == v)) (w := h)

/-- `table`'s block, where its block is as it was. -/
theorem TableBlock.of_blocks {bt : BlockId} {m m' : Mem} (h : TableBlock bt m) (e : m'.blocks bt = m.blocks bt) :
    TableBlock bt m' := by
  obtain ⟨blk, hb, h'⟩ := h
  exact ⟨blk, e.trans hb, h'⟩

theorem TableBlock.isAlive {bt : BlockId} {m : Mem} (h : TableBlock bt m) : m.isAlive bt := by
  obtain ⟨blk, hb, hin, -⟩ := h
  exact ⟨blk, hb, hin.alive⟩

/-! ### The invariant -/

/-- **`find`'s frame at the `i`-th test**: the caller's `m` with the
three parameter cells pushed (`Pushed`), sound, alive, the `p` cell a
slot holding the pointer `4 * i` bytes into `table`'s block `bt`, the
`end` cell holding the pointer 48 bytes on and the `v` cell `v`. -/
structure FdFrame (m : Mem) (bt : BlockId) (v : Int) (i : Nat) (S : Mem) : Prop where
  pushed : Pushed m S 3
  ok : MemOK S
  alive : ∀ c, m.next ≤ c → c < m.next + 3 → S.isAlive c
  pVal : ptrCellAt S m.next 0 8 = some (.blk bt (4 * i) .whole)
  pSlot : SlotAt S m.next 0 8 8
  eVal : ptrCellAt S (m.next + 1) 0 8 = some (.blk bt 48 .whole)
  vVal : cellVal S (m.next + 2) 4 true 4 = some v

section
variable {m : Mem} {bt : BlockId} {v : Int}

/-- **The frame at the entry**, `p` at the table's start. -/
theorem FdFrame.entry {L : Linked} {u : Nat} (hok : MemOK m) (hv : Fits true 4 v) :
    FdFrame m bt v 0 (fdEntry L u m (.blk bt 0 .whole) (.blk bt 48 .whole) v) := by
  have hF := findFrame_fdEntry (L := L) (u := u) hok (.blk bt 0 .whole) (.blk bt 48 .whole) hv
  have hargs := fdArgs_fit (p := .blk bt 0 .whole) (q := .blk bt 48 .whole) rfl hv
  refine ⟨pushArgs_pushed hargs m, memOK_fdEntry hok _ _ hv, ?_, by simpa using hF.pVal,
    slotAt_of_cellAt hF.pCell, hF.eVal, hF.vVal⟩
  intro c h1 h2
  have hc : c = m.next ∨ c = m.next + 1 ∨ c = m.next + 2 := by bomega
  rcases hc with rfl | rfl | rfl
  · obtain ⟨blk, hb, hc⟩ := hF.pCell; exact ⟨blk, hb, hc.2.1⟩
  · obtain ⟨blk, hb, hc⟩ := hF.eCell; exact ⟨blk, hb, hc.2.1⟩
  · obtain ⟨blk, hb, hc⟩ := cellAt_of_cellVal hF.vVal; exact ⟨blk, hb, hc.2.1⟩

/-- The table's block in the frame is the caller's. -/
theorem FdFrame.blocks_bt {i : Nat} {S : Mem} (h : FdFrame m bt v i S) (hok : MemOK m) (ht : TableBlock bt m) :
    S.blocks bt = m.blocks bt := by
  obtain ⟨blk, hb, -⟩ := ht
  have hlt : bt < m.next := Nat.lt_of_not_le fun hle => by rw [hok.fresh bt hle] at hb; cases hb
  exact h.pushed.old bt hlt

/-- **Storing the next pointer** keeps the frame, `p` one element on
(the store `p++` makes; the loop's proof shows `i < 12` before it). -/
theorem FdFrame.step {i : Nat} {S : Mem} (h : FdFrame m bt v i S) :
    FdFrame m bt v (i + 1) (storePtrMem S m.next 0 (.blk bt (4 * (i + 1)) .whole)) := by
  obtain ⟨blk, hb, -, -⟩ := h.pSlot
  have hne1 : m.next + 1 ≠ m.next := by bomega
  have hne2 : m.next + 2 ≠ m.next := by bomega
  have hset : storePtrMem S m.next 0 (.blk bt (4 * (i + 1)) .whole) =
      S.update m.next (Mem.setBytes blk 0 (ptrFrags (.blk bt (4 * (i + 1)) .whole))) := by
    simp [VerifiedCC.Logic.setMem, hb]
  refine ⟨?_, ?_, fun c h1 h2 => isAlive_setMem (h.alive c h1 h2), ptrCellAt_storePtrMem h.pSlot.readAt _,
    slotAt_setMem h.pSlot, by rw [ptrCellAt_setMem_ne hne1]; exact h.eVal,
    by rw [cellVal_setMem_ne hne2]; exact h.vVal⟩
  · rw [hset]; exact h.pushed.update (Nat.le_refl _) hb rfl rfl rfl
  · refine h.ok.setMem (fun blk' hb' => ?_) _ _
    obtain ⟨blk₀, hb₀, hs, -⟩ := h.pushed.new m.next (Nat.le_refl _) (by bomega)
    rw [hb'] at hb₀; cases hb₀; exact hs

end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {m : Mem} {bt : BlockId}
  {v : Int} {k : Cont} {stk : List Frame}

/-- **The test at the `i`-th iteration**, `i ≤ scan v`: 1 before
`scan v`, 0 at it. -/
theorem fd_test (hT : L.target = Target.x86_64_linux) (hok : MemOK m) (ht : TableBlock bt m) {i : Nat} {S M : Mem}
    (hS : FdFrame m bt v i S) (ho : Observed S M) (hi : i ≤ scan v) (l₁ l₂ : List SrcPos) (l : SrcPos) :
    condVal ⟨L, fdAct u m.next⟩ M (fdCond l₁ l₂ l) = some (if i < scan v then 1 else 0) := by
  have htM : TableBlock bt M := ht.of_blocks ((congrFun ho.blocks bt).trans (hS.blocks_bt hok ht))
  have h12 := scan_le v
  rw [fd_cond hT ((ho.ptrCellAt_eq _ _ _).trans hS.pVal) ((ho.ptrCellAt_eq _ _ _).trans hS.eVal) htM.isAlive
    (x := table.getD i 0) (fun hne => htM.cellValAt (by omega)) ((ho.cellVal_eq _ _ _ _).trans hS.vVal)]
  by_cases hlt : i < scan v
  · simp only [hlt, ↓reduceIte, show 4 * i ≠ 48 by omega, table_lt_scan hlt]
  · have e : i = scan v := by omega
    subst e
    by_cases h : scan v = 12
    · simp [h]
    · simp only [table_scan (by omega : scan v < 12), show 4 * scan v ≠ 48 by omega, ↓reduceIte, hlt]

/-- **The loop** (module documentation): from the `i`-th test, with
`j = scan v - i` iterations left, the loop ends in an observed memory of
the frame at `scan v`. -/
theorem fd_loop (hT : L.target = Target.x86_64_linux) (hok : MemOK m) (ht : TableBlock bt m)
    (l₁ l₂ : List SrcPos) (l a c : SrcPos)
    (hexit : ∀ S M, FdFrame m bt v (scan v) S → Observed S M →
      Exec L E log Q (.stmt .null k (fdAct u m.next) stk M)) :
    ∀ j i, i + j = scan v → ∀ S M, FdFrame m bt v i S → Observed S M →
      Exec L E log Q (.stmt (.while (fdCond l₁ l₂ l) (incP a c)) k (fdAct u m.next) stk M) := by
  intro j
  induction j with
  | zero =>
    intro i hij S M hS ho
    have e : i = scan v := by omega
    subst e
    refine exec_whileC (fd_test hT hok ht hS ho (Nat.le_refl _) l₁ l₂ l) (fun _ _ h => by simp at h)
      (fun M' ho' _ => hexit S M' hS (ho.trans ho'))
  | succ j ih =>
    intro i hij S M hS ho
    have hlt : i < scan v := by omega
    have h12 := scan_le v
    refine exec_whileC (fd_test hT hok ht hS ho (by omega) l₁ l₂ l) (fun M' ho' _ => ?_)
      (fun _ _ h => by simp [hlt] at h)
    have ho₂ := ho.trans ho'
    obtain ⟨blk, hb, hin, hk, -, -⟩ := ht.of_blocks ((congrFun ho₂.blocks bt).trans (hS.blocks_bt hok ht))
    have hpi : PInc ⟨L, fdAct u m.next⟩ M' (.mk (.var (.local "p")) tP .lvalue a) true 4 m.next 8
        (.blk bt (4 * i) .whole) (.blk bt (4 * (i + 1)) .whole) := by
      refine ⟨⟨.local "p", tP, a, rfl, by simp [refBlock, fdAct_p], fd_declVol_p, rfl, access_tP hT⟩,
        (ho₂.ptrCellAt_eq _ _ _).trans hS.pVal, ho₂.slotAt hS.pSlot, ?_⟩
      have hsz := hin.size
      simp [addPtr, hb, hin.alive, Block.isObject, hk, hsz, incBy]
      omega
    refine exec_ptrIncDecStmt hpi (exec_nullWhile ?_)
    exact ih (i + 1) (by omega) _ _ hS.step (Observed.setMem ho₂ _ _ _)
end

/-! ### The specification -/

/-- **`find`'s specification holds** of a link with `FdLink`: from its
entry, `find(table, table + 12, v)` returns the pointer `4 * scan v`
bytes into `table`'s block, the caller's memory kept but for
observations once the frame dies. -/
theorem findSpec {L : Linked} {E : EnvSpec} {u bf bt : Nat} (hL : FdLink L u bf) : FindSpec L E u bt := by
  intro Q v m log stk hok hv ht hk
  have hT := hL.target
  obtain ⟨l₁, l₂, l, a, c, d, e, hbody⟩ := fdBody_body
  rw [hbody]
  refine exec_block_nil (exec_nullSeq ?_)
  refine fd_loop hT hok ht l₁ l₂ l a c (fun S M hS ho => ?_) (scan v) 0 (by omega) _ _ (FdFrame.entry hok hv)
    (Observed.refl _)
  refine exec_nullSeq (exec_retPtr (fd_rdP hT fdAct_p fd_declVol_p ((ho.ptrCellAt_eq _ _ _).trans hS.pVal) d e) ?_)
  have hsc : (Cont.seq [] (.endBlock [] (.endBlock (List.range' m.next 3) .stop))).scopes =
      List.range' m.next 3 := by simp [Cont.scopes]
  refine hk _ M _ fdAct_fn ?_ ?_ ?_
  · exact (ht.of_blocks ((congrFun ho.blocks bt).trans (hS.blocks_bt hok ht))).isAlive
  · rw [hsc]; unfold KeepsP; rw [← freeAll_setCons]
    have e1 : ({ M with constraints := m.constraints } : Mem) = S := by
      have hc : S.constraints = m.constraints := by
        have := congrArg Mem.constraints hS.pushed.rest; simpa using this
      rw [← hc]; exact ho.rest
    rw [e1]; exact Keeps.callN hok.fresh hS.pushed (Keeps.refl hS.ok.fresh)
  · rw [hsc]
    refine MemOK.freeAll_alive (hS.ok.observed ho) List.nodup_range' fun c hc => ?_
    simp only [List.mem_range'] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact (ho.isAlive_iff _).mpr (hS.alive _ (by bomega) (by bomega))

/-- **`find`'s specification holds** of every link with `FdLink`, in
every environment (`FindSpecOK`). -/
theorem findSpecOK : FindSpecOK := fun hL => findSpec hL

end TrackerTheorems.Ptrdiff
