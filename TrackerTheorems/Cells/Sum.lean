/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.SumSpec
import TrackerTheorems.Cells.PrintFacts
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Call

/-!
# `sum_chain` returns the chain's sum

`sum_chain`'s specification, `SumSpec`, holds of every link with
`SumLink` (`sumSpecOK`). The proof is by a loop invariant (`sum_loop`),
by induction on the iterations left, `63 - j`: before the test of
`while (c->is_link)` with `c` at cell `j`, `i ≤ j ≤ 63`, the memory is
the caller's `m` with the parameter's block (`c`'s cell, at `m.next`)
pushed, then the block of `s` (at `m.next + 1`), each written since
(`SFrame`: `Pushed` twice, with a placement below a stack slot,
`CallSlot`), `c`'s cell holding the pointer to cell `j` and `s`'s
holding `j - i`. Cell `j < 63` links on (`Chain`), so the test is 1, and
`s += 1; c = c->v.next;` move to `j + 1` (a store to `s`'s cell, a
`long`, then the pointer `&pool[j + 1]` read from `c->v.next` stored to
`c`'s, `asgL_ptr`); at `j = 63` the test is 0, and `return s * 1000 +
c->v.num;` returns `(63 - i) * 1000 + 42 = chainSum i`. At the return
the frame's two blocks die and the caller's memory is kept
(`Keeps.frame`), with a placement (`Keeps.frame_consistent`), so sound
(`MemOK.keeps`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The activation -/

/-- `sum_chain`'s local `s`. -/
def sVar : LocalVar := ((Act.start 0 sumDecl sumBody).localVar "s").get!

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem sAct_localVar_s : (sAct u b).localVar "s" = some sVar := by rfl
theorem sBodyAct_localVar_s : (sBodyAct u b).localVar "s" = some sVar := by rfl
theorem sBodyAct_c : (sBodyAct u b).locals "c" = some b := by simp [Act.bind, bindFrom]
theorem sBodyAct_s : (sBodyAct u b).locals "s" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem sBodyAct_fn : (sBodyAct u b).fn = sumDecl := by rfl
theorem sBodyAct_unit : (sBodyAct u b).unit = u := by rfl
theorem sDeclVol_c : declVol ⟨L, sBodyAct u b⟩ (.local "c") = false := by rfl
theorem sDeclVol_s : declVol ⟨L, sBodyAct u b⟩ (.local "s") = false := by rfl

theorem sVar_int (hT : L.target = Target.x86_64_linux) : IntVar L.target sVar 8 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem access_tPC {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tPC = some (.ptr, 8) := by
  rw [hT]; rfl

theorem access_tI' {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl

end

/-! ### The values -/

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem volFree_isLink (l : List SrcPos) :
    volFree ⟨L, sBodyAct u b⟩ (.mk (.member (starC l) 10 0) tI .lvalue l[3]!) = true := by
  simp [volFree, namedObj, ptrObj]

theorem volFree_member11 (l : List SrcPos) (i : Nat) (t : QualType) :
    volFree ⟨L, sBodyAct u b⟩ (.mk (.member (vC l) 11 i) t .lvalue l[4]!) = true := by
  simp [volFree, namedObj, ptrObj]

end

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

/-- An `int` constant `v` converted to `long` (by assignment, or by the
usual arithmetic conversions). -/
theorem pv_cvL {a : Act} {k : ConvKind} (hk : k = .assign ∨ k = .usualArith) {v : Int} (h0 : -2 ^ 31 ≤ v)
    (h1 : v < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, a⟩ M (.mk (.conv k (.mk (.intConst v) tI .rvalue l₁) false false []) tL .rvalue l₂) = some v := by
  rcases hk with rfl | rfl <;>
  · simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [convInt_long hT (by omega) (by omega)]

/-- `c`, read. -/
theorem pv_rdC {q : Ptr} (hq : ptrCellAt M b 0 8 = some q) (l₁ l₂ : SrcPos) :
    ptrVal ⟨L, sBodyAct u b⟩ M (rdC l₁ l₂) = some q := by
  have ht : ptrTy tPC = true := rfl
  simp [ptrVal, readPtr, ht, sDeclVol_c, refBlock, sBodyAct_c, access_tPC hT, hq]

/-- `s`, read. -/
theorem pv_rdS {x : Int} (hx : cellVal M (b + 1) 8 true 8 = some x) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, sBodyAct u b⟩ M (rdS l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl sDeclVol_s (show refBlock ⟨L, sBodyAct u b⟩ (.local "s") = some (b + 1) from sBodyAct_s)
    (access_tL hT), hx]

variable {bp : BlockId} {j : Nat} (hc : L.comps u = program.composites) (hp : PoolBlock bp M) (hj : j < 64)
  (hq : ptrCellAt M b 0 8 = some (.blk bp (16 * j) .whole))
include hc hp hj hq

omit hc hp hj in
theorem loc_starC (l : List SrcPos) : locVal ⟨L, sBodyAct u b⟩ M (starC l) = some (.blk bp (16 * j) .whole) := by
  rw [starC, locVal_deref, pv_rdC hT hq]

/-- **`c->is_link`**, of cell `j`. -/
theorem pv_isLinkC (l : List SrcPos) :
    pureVal ⟨L, sBodyAct u b⟩ M (isLinkC l) = cellValAt M bp (16 * j) 4 true 4 := by
  have hl : locVal ⟨L, sBodyAct u b⟩ M (.mk (.member (starC l) 10 0) tI .lvalue l[3]!) = some (.blk bp (16 * j) .whole) := by
    rw [locVal_member, loc_starC hT hq]
    exact memberPtr_isLink (a := sBodyAct u b) hc hp hj
  exact pureVal_memberInt rfl (volFree_isLink (u := u) (b := b) l) hl (access_tI' hT)

theorem loc_vC (l : List SrcPos) : locVal ⟨L, sBodyAct u b⟩ M (vC l) = some (.blk bp (16 * j + 8) .whole) := by
  rw [vC, locVal_member, loc_starC hT hq]
  exact memberPtr_v (a := sBodyAct u b) hc hp hj

/-- **`c->v.next`**, of cell `j`. -/
theorem pv_nextC (l : List SrcPos) :
    ptrVal ⟨L, sBodyAct u b⟩ M (nextC l) = ptrCellAt M bp (16 * j + 8) 8 := by
  have hl : locVal ⟨L, sBodyAct u b⟩ M (.mk (.member (vC l) 11 1) tPC .lvalue l[4]!) =
      some (.blk bp (16 * j + 8) .whole) := by
    rw [locVal_member, loc_vC hT hc hp hj hq]
    exact memberPtr_next (a := sBodyAct u b) hc hp (j := j) hj
  exact ptrVal_memberPtr rfl (volFree_member11 (u := u) (b := b) l 1 tPC) hl (access_tPC hT)

/-- **`c->v.num`**, of cell `j`. -/
theorem pv_numC (l : List SrcPos) :
    pureVal ⟨L, sBodyAct u b⟩ M (numC l) = cellValAt M bp (16 * j + 8) 8 true 8 := by
  have hl : locVal ⟨L, sBodyAct u b⟩ M (.mk (.member (vC l) 11 0) tL .lvalue l[4]!) =
      some (.blk bp (16 * j + 8) .whole) := by
    rw [locVal_member, loc_vC hT hc hp hj hq]
    exact memberPtr_num (a := sBodyAct u b) hc hp (j := j) hj
  exact pureVal_memberInt rfl (volFree_member11 (u := u) (b := b) l 0 tL) hl (access_tL hT)

end

/-! ### The frame -/

/-- **`sum_chain`'s frame at the test with `c` at cell `j`** (module
documentation): the caller's `m` with the parameter's block pushed
(`E`, written since), then `s`'s block (`M`), with a placement below a
stack slot; `c`'s cell a slot holding the pointer to cell `j`, and `s`'s
cell holding `j - i`. -/
def SFrame (m : Mem) (bp : BlockId) (i j : Nat) (M : Mem) : Prop :=
  ∃ E pl X, Pushed m E 1 ∧ Pushed E M 1 ∧ VerifiedCC.Logic.Mem.Fresh E ∧ CallSlot M pl X ∧
    ptrCellAt M m.next 0 8 = some (.blk bp (16 * j) .whole) ∧ SlotAt M m.next 0 8 8 ∧ CellAt M (m.next + 1) 8 8 ∧
    cellVal M (m.next + 1) 8 true 8 = some ((j : Int) - i)

theorem slotAt_of_blocks {m m' : Mem} {b : BlockId} {off n al : Nat} (h : SlotAt m b off n al)
    (e : m'.blocks b = m.blocks b) : SlotAt m' b off n al := by
  obtain ⟨blk, hb, h'⟩ := h; exact ⟨blk, e.trans hb, h'⟩

theorem cellAt_of_blocks {m m' : Mem} {b : BlockId} {n al : Nat} (h : CellAt m b n al)
    (e : m'.blocks b = m.blocks b) : CellAt m' b n al := by
  obtain ⟨blk, hb, h'⟩ := h; exact ⟨blk, e.trans hb, h'⟩

section
variable {m : Mem} {bp : BlockId} {i j : Nat} {M : Mem}

/-- The caller's blocks are as they were. -/
theorem SFrame.old (h : SFrame m bp i j M) {b : BlockId} (hb : b < m.next) : M.blocks b = m.blocks b := by
  obtain ⟨E, pl, X, hE, hM, -⟩ := h
  rw [hM.old b (by rw [hE.next]; bomega), hE.old b hb]

/-- **A pass of the loop**: `s` set to `j - i + 1`, then `c` to the
pointer to cell `j + 1`. -/
theorem SFrame.step (h : SFrame m bp i j M) (hj : j < 63) (hi : i ≤ 63) :
    SFrame m bp i (j + 1) (VerifiedCC.Logic.setMem (storeMem M (m.next + 1) 8 ((j : Int) - i + 1)) m.next 0
      (ptrFrags (.blk bp (16 * (j + 1)) .whole))) := by
  obtain ⟨E, pl, X, hE, hM, hfE, hs, hq, hsl, hcs, hcv⟩ := h
  have hEn : E.next = m.next + 1 := by rw [hE.next]
  have hne : m.next ≠ m.next + 1 := by bomega
  have hM₁ : Pushed E (storeMem M (m.next + 1) 8 ((j : Int) - i + 1)) 1 := hM.store (by bomega) _ _
  have hsl₁ : SlotAt (storeMem M (m.next + 1) 8 ((j : Int) - i + 1)) m.next 0 8 8 := by
    rw [storeMem_eq_setMem]; exact slotAt_setMem hsl
  refine ⟨VerifiedCC.Logic.setMem E m.next 0 (ptrFrags (.blk bp (16 * (j + 1)) .whole)), pl, X,
    hE.setNew (Nat.le_refl _) _ _, hM₁.setMem (by bomega) _ _, fresh_setMem hfE _ _ _, (hs.store _ _ _).setMem _ _ _,
    ptrCellAt_storePtrMem hsl₁.readAt _, slotAt_setMem hsl₁, cellAt_setMem (cellAt_storeMem hcs), ?_⟩
  rw [cellVal_setMem_ne (Ne.symm hne), cellVal_storeMem' hcs, wrapInt_signed (by omega) (by omega) (by decide)]
  push_cast; congr 1; omega

end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bs : Nat} {m : Mem} {bp : BlockId}
  {i : Nat} {K : Cont} {stk : List Frame}

/-- **The loop** (module documentation): from the test with `c` at cell
`j`, with `n = 63 - j` iterations left, the loop ends with `c` at cell
63. -/
theorem sum_loop (hL : SumLink L u bs) (hbp : bp < m.next) (hpool : PoolBlock bp m) (hch : Chain bp m) (hi : i ≤ 63)
    (lc li ln : List SrcPos) (a b : SrcPos)
    (hexit : ∀ M, SFrame m bp i 63 M → Exec L E log Q (.stmt .null K (sBodyAct u m.next) stk M)) :
    ∀ n j, j + n = 63 → i ≤ j → ∀ M, SFrame m bp i j M →
      Exec L E log Q (.stmt (.while (isLinkC lc) (.block #[] #[incS li, stepC ln a b])) K (sBodyAct u m.next) stk M) := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro j hj hij M hM
    obtain rfl : j = 63 := by omega
    obtain ⟨E', pl, X, -, -, -, -, hq, -⟩ := id hM
    have hpM : PoolBlock bp M := hpool.of_blocks (hM.old hbp)
    have hv := (pv_isLinkC hT hL.comps hpM (by decide) hq lc).trans
      ((cellValAt_of_blocks (hM.old hbp) _ _ _ _).trans hch.2.1)
    exact exec_while hv (fun h => absurd rfl h) (fun _ => hexit M hM)
  | succ n ih =>
    intro j hj hij M hM
    have hj63 : j < 63 := by omega
    obtain ⟨E', pl, X, hE, hMp, hfE, hs, hq, hsl, hcs, hcv⟩ := id hM
    have hpM : PoolBlock bp M := hpool.of_blocks (hM.old hbp)
    obtain ⟨hl1, hl2⟩ := hch.1 j hj63
    have hv := (pv_isLinkC hT hL.comps hpM (by omega) hq lc).trans
      ((cellValAt_of_blocks (hM.old hbp) _ _ _ _).trans hl1)
    refine exec_while hv (fun _ => ?_) (fun h => absurd h (by decide))
    refine exec_block_nil (exec_nullSeq ?_)
    -- `s += 1;`
    have hx0 : -2 ^ 63 ≤ (j : Int) - i := by omega
    have hx1 : (j : Int) - i < 2 ^ 63 := by omega
    have hcpd : Cpd ⟨L, sBodyAct u m.next⟩ M (lvS li[0]!) (cL 1 li[1]! li[2]!) .add (.signed 64) tL .usualArith .assign
        (m.next + 1) 8 true 8 ((j : Int) - i) 1 ((j : Int) - i + 1) .long :=
      ⟨⟨.local "s", tL, li[0]!, rfl, sBodyAct_s, rfl, sDeclVol_s, access_tL hT, rfl⟩, hcv,
        pv_cvL hT (.inr rfl) (by decide) (by decide) _ _, ⟨rfl, rfl⟩,
        ⟨.long, true, 64, rfl, rfl, by
          rw [convInt_long hT hx0 hx1]; exact intArith_add_signed ⟨by omega, by omega⟩⟩⟩
    refine exec_compoundStmt hcpd ?_
    rw [convInt_long hT (by omega) (by omega)]
    refine exec_nullSeq ?_
    -- `c = c->v.next;`
    have hne : bp ≠ m.next + 1 := by bomega
    have hb₁ : (storeMem M (m.next + 1) 8 ((j : Int) - i + 1)).blocks bp = m.blocks bp := by
      rw [storeMem_blocks_ne hne, hM.old hbp]
    have hq₁ : ptrCellAt (storeMem M (m.next + 1) 8 ((j : Int) - i + 1)) m.next 0 8 = some (.blk bp (16 * j) .whole) := by
      rw [ptrCellAt_storeMem_ne (by bomega)]; exact hq
    have hsl₁ : SlotAt (storeMem M (m.next + 1) 8 ((j : Int) - i + 1)) m.next 0 8 8 := by
      rw [storeMem_eq_setMem]; exact slotAt_setMem hsl
    have hr := (pv_nextC hT hL.comps (hpool.of_blocks hb₁) (by omega) hq₁ ln).trans
      ((ptrCellAt_of_blocks' hb₁ _ _).trans hl2)
    have hasg := asgL_ptr (X := ⟨L, sBodyAct u m.next⟩) (lhs := .mk (.var (.local "c")) tPC .lvalue a)
      (locVal_var (show refBlock ⟨L, sBodyAct u m.next⟩ (.local "c") = some m.next from sBodyAct_c)) rfl rfl
      (access_tPC hT) hsl₁ hr
    refine exec_assignLStmt hasg (exec_nullSeqEnd (exec_nullEnd (exec_nullWhile ?_)))
    exact ih (j + 1) (by omega) (by omega) _ (hM.step hj63 hi)
end

/-! ### The specification -/

section
variable {L : Linked} {E : EnvSpec} {u bs bp : Nat}

/-- **`sum_chain`'s specification holds** of a link with `SumLink`: from
its entry, `sum_chain(&pool[i])` returns `chainSum i`, the caller's
memory kept once the frame dies. -/
theorem sumSpec (hL : SumLink L u bs) : SumSpec L E u bp := by
  intro Q i hi m log stk hok hpool hch hk
  have hT := hL.target
  have hbp : bp < m.next := by
    obtain ⟨blk, hb, -⟩ := hpool
    exact Nat.lt_of_not_le fun h => by rw [hok.fresh bp h] at hb; cases hb
  obtain ⟨p₁, hps, hpp⟩ := sumBody_params
  have hargs : ArgsFit L.target sumBody.params.toList [.ptr (.blk bp (16 * i) .whole)] := by
    rw [hps, hT]; exact .ptr hpp .nil
  have hp₀ := pushArgs_pushed (dt := L.declTy u) hargs m
  have hn₀ : (sEntry L u m (.blk bp (16 * i) .whole)).next = m.next + 1 := pushArgs_next hargs m
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  obtain ⟨pl₀, hs₀, -⟩ := hs.pushArgs (dt := L.declTy u) hargs
  obtain ⟨hq₀, hsl₀⟩ := pushArgs_ptr (dt := L.declTy u) hargs m 0 (by simp) rfl
  obtain ⟨l₀, l₁, lc, li, ln, lr, lrn, a, b, hbody⟩ := sumBody_body
  rw [hbody]
  obtain ⟨m₁, hal, hp₁, hc₁, pl₁, hs₁, -⟩ := allocLocals_objs (L := L) (xs := ["s"]) (a := sAct u m.next)
    (fun x hx => ⟨sVar, 8, by simp at hx; subst hx; exact sAct_localVar_s, (sVar_int hT).obj⟩) hs₀
  rw [hn₀] at hal hc₁
  refine exec_block hal ?_
  have hcs₁ : CellAt m₁ (m.next + 1) 8 8 := by
    simpa using hc₁ 0 (by decide) sAct_localVar_s (sVar_int hT).obj
  refine exec_nullSeq (exec_initInt sBodyAct_s sBodyAct_localVar_s (sVar_int hT) hcs₁
    (pv_cvL hT (.inl rfl) (by decide) (by decide) l₀ l₁) ?_)
  -- The frame at the first test.
  have hlt₀ : m.next < (sEntry L u m (.blk bp (16 * i) .whole)).next := by rw [hn₀]; bomega
  have hF : SFrame m bp i i (storeMem m₁ (m.next + 1) 8 0) := by
    refine ⟨sEntry L u m (.blk bp (16 * i) .whole), pl₁, _, hp₀, hp₁.store (by rw [hn₀]; bomega) _ _, hs₀.fresh,
      hs₁.store _ _ _, ?_, ?_, cellAt_storeMem hcs₁, ?_⟩
    · rw [ptrCellAt_storeMem_ne (by bomega), ptrCellAt_of_blocks' (hp₁.old _ hlt₀)]; simpa using hq₀
    · rw [storeMem_eq_setMem]; exact slotAt_setMem (slotAt_of_blocks (by simpa using hsl₀) (hp₁.old _ hlt₀))
    · rw [cellVal_storeMem' hcs₁, (sVar_int hT).wrap (by simp only [Fits, ↓reduceIte]; omega)]; simp
  refine exec_nullSeq (sum_loop hL hbp hpool hch hi lc li ln a b (fun M hM => ?_) (63 - i) i (by omega)
    (Nat.le_refl _) _ hF)
  -- `return s * 1000 + c->v.num;`
  obtain ⟨E', pl', X', hE, hMp, hfE, hs', hq, -, -, hcv⟩ := id hM
  have hpM : PoolBlock bp M := hpool.of_blocks (hM.old hbp)
  have hnum := (pv_numC hT hL.comps hpM (by decide) hq lrn).trans
    ((cellValAt_of_blocks (hM.old hbp) _ _ _ _).trans hch.2.2)
  have hx0 : -2 ^ 63 ≤ ((63 : Nat) : Int) - i := by omega
  have hx1 : ((63 : Nat) : Int) - i < 2 ^ 63 := by omega
  have hmul : pureVal ⟨L, sBodyAct u m.next⟩ M
      (.mk (.arith .mul (.signed 64) (rdS lr[0]! lr[1]!) (cL 1000 lr[2]! lr[3]!) false) tL .rvalue lr[4]!) =
      some ((((63 : Nat) : Int) - i) * 1000) := by
    rw [pureVal, pv_rdS hT hcv, pv_cvL hT (.inr rfl) (by decide) (by decide)]
    simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf]
    simp (config := { decide := true }) only [↓reduceIte]
    exact intArith_mul_signed ⟨by omega, by omega⟩
  have hret : pureVal ⟨L, sBodyAct u m.next⟩ M (retE lr lrn) = some ((chainSum i : Nat) : Int) := by
    rw [retE, pureVal, hmul, hnum]
    simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [intArith_add_signed ⟨by omega, by omega⟩]
    congr 1; simp only [chainSum]; omega
  refine exec_nullSeq (exec_ret hret ?_)
  -- The frame's blocks die.
  have hEn : E'.next = m.next + 1 := by rw [hE.next]
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' (m.next + 1) ["s"].length)
      (.endBlock (List.range' m.next 1) .stop))).scopes =
      (M'.freeAll (List.range' E'.next 1)).freeAll (List.range' m.next 1) := fun M' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, hEn, List.length_singleton]
  have hK := Keeps.frame hok.fresh hfE hE hMp (Keeps.refl hs'.fresh)
  have hC := Keeps.frame_consistent hfE hE hMp (Keeps.refl hs'.fresh) hs'.cons
  refine hk _ M _ sBodyAct_fn ?_ ?_
  · rw [hsc]; exact hK
  · rw [hsc]; exact hok.keeps hK ⟨_, hC⟩
end

/-- **`sum_chain`'s specification holds** of every link with `SumLink`,
in every environment (`SumSpecOK`). -/
theorem sumSpecOK : SumSpecOK := fun hL => sumSpec hL

end TrackerTheorems.Cells
