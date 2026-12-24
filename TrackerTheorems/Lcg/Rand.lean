/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.RandSpec
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.MemOK

/-!
# `rand_seeded` returns the next value

`rand_seeded`'s specification, `RandSpec`, holds of every link with
`RandLink` (`randSpecOK`). The body has no loop: from the entry memory
(the caller's `m` with the two parameter cells pushed, `Pushed`), the
test of `reseed` (`r`, `pv_reseed`) picks the store of `seed` into
`next`'s cell, or nothing; then `next` holds `x' = seedOf r s x`, and
`next = next * 1103515245UL + 12345UL;` stores `step x'` (`pv_stepE`:
`unsigned long` arithmetic wraps modulo `2 ^ 64`, C17 6.2.5p9); the
`return` gives `value (step x')` (`pv_valE`, the cast to `int` of a value
below 32768, C17 6.3.1.3p1). The stores into `next` overwrite each other
(`storeMem_storeMem`) and commute with the push (`Pushed.storeMem`), so at
the return, once the parameters' blocks die (`Keeps.callN`), the memory
keeps the caller's with `step x'` stored into `next`.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b bn : BlockId} {m : Mem}

/-- `rand_seeded`'s context, its parameters at `b` and `b + 1`. -/
abbrev rCtx (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, rAct u b⟩

theorem refBlock_reseed : refBlock (rCtx L u b) (.local "reseed") = some b := by simp [refBlock, bindFrom, Act.bind]
theorem refBlock_seed : refBlock (rCtx L u b) (.local "seed") = some (b + 1) := by
  simp [refBlock, bindFrom, Act.bind]
theorem refBlock_next (h : L.resolve u "next.rand_seeded.0" = some bn) : refBlock (rCtx L u b) (.global "next.rand_seeded.0" none) = some bn := h

theorem declVol_reseed : declVol (rCtx L u b) (.local "reseed") = false := by rfl
theorem declVol_seed : declVol (rCtx L u b) (.local "seed") = false := by rfl
theorem declVol_next (h : L.units[u]? = some program) : declVol (rCtx L u b) (.global "next.rand_seeded.0" none) = false := by
  simp only [declVol]
  show (match L.units[u]? with
    | some P => (P.globals.toList.find? (·.symbol == "next.rand_seeded.0")).any (·.type.quals.volatile)
    | none => true) = false
  rw [h]; rfl

theorem step_int (x : Nat) : ((x : Int) * 1103515245 % 2 ^ 64 + 12345) % 2 ^ 64 = ((step x : Nat) : Int) := by
  unfold step; omega

variable (hT : L.target = Target.x86_64_linux)
include hT

theorem access_ulong' {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tULong = some (.int 8 false, 8) := access_ulong hT

theorem pv_reseed {r : Int} (hc : cellVal m b 4 true 4 = some r) (l : List SrcPos) :
    pureVal (rCtx L u b) m (.mk (.conv .lvalue (.mk (.var (.local "reseed")) tInt .lvalue l[0]!) false false []) tInt
      .rvalue l[1]!) = some r := by
  simp only [pureVal]
  rw [readVal_eq rfl declVol_reseed refBlock_reseed (access_int hT), hc]

theorem pv_seed {s : Nat} (hs : s < 2 ^ 32) (hc : cellVal m (b + 1) 4 false 4 = some (s : Int)) (l : List SrcPos) :
    pureVal (rCtx L u b) m (.mk (.conv .assign (.mk (.conv .lvalue (.mk (.var (.local "seed")) tUInt .lvalue l[3]!)
      false false []) tUInt .rvalue l[4]!) false false []) tULong .rvalue l[5]!) = some (s : Int) := by
  have h₁ : pureVal (rCtx L u b) m (.mk (.conv .lvalue (.mk (.var (.local "seed")) tUInt .lvalue l[3]!) false false [])
      tUInt .rvalue l[4]!) = some (s : Int) := by
    simp only [pureVal]
    rw [readVal_eq rfl declVol_seed refBlock_seed (access_uint hT), hc]
  rw [pureVal, h₁]
  · simp only [intConvKind, intTy_tUInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
    show some (convInt L.target .ulong _) = _
    rw [convInt_ulong hT (by omega) (by omega)]
  all_goals (intros; simp_all)

theorem pv_rdNext (hrn : L.resolve u "next.rand_seeded.0" = some bn) (hu : L.units[u]? = some program) {x : Nat}
    (hc : cellVal m bn 8 false 8 = some (x : Int)) (l₁ l₂ : SrcPos) :
    pureVal (rCtx L u b) m (rdNext l₁ l₂) = some (x : Int) := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_next hu) (refBlock_next hrn) (access_ulong hT), hc]

theorem pv_stepE (hrn : L.resolve u "next.rand_seeded.0" = some bn) (hu : L.units[u]? = some program) {x : Nat}
    (hc : cellVal m bn 8 false 8 = some (x : Int)) (l : List SrcPos) :
    pureVal (rCtx L u b) m (stepE l) = some ((step x : Nat) : Int) := by
  have hmul : pureVal (rCtx L u b) m (.mk (.arith .mul (.unsigned 64) (rdNext l[0]! l[1]!) (cUL 1103515245 l[2]!) false)
      tULong .rvalue l[3]!) = some ((x : Int) * 1103515245 % 2 ^ 64) := by
    rw [pureVal, pv_rdNext hT hrn hu hc]
    simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte, pureVal]
    exact intArith_mul_unsigned
  rw [stepE, pureVal, hmul]
  simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte, pureVal]
  rw [intArith_add_unsigned, step_int x]

theorem pv_valE (hrn : L.resolve u "next.rand_seeded.0" = some bn) (hu : L.units[u]? = some program) {y : Nat}
    (hc : cellVal m bn 8 false 8 = some (y : Int)) (l : List SrcPos) :
    pureVal (rCtx L u b) m (valE l) = some ((value y : Nat) : Int) := by
  have hrem : pureVal (rCtx L u b) m (.mk (.arith .rem (.unsigned 64)
      (.mk (.arith .div (.unsigned 64) (rdNext l[0]! l[1]!) (cUL 65536 l[2]!) false) tULong .rvalue l[3]!)
      (cUL 32768 l[4]!) false) tULong .rvalue l[5]!) = some ((value y : Nat) : Int) := by
    have hdiv : pureVal (rCtx L u b) m (.mk (.arith .div (.unsigned 64) (rdNext l[0]! l[1]!) (cUL 65536 l[2]!) false)
        tULong .rvalue l[3]!) = some ((y : Int) / 65536) := by
      rw [pureVal, pv_rdNext hT hrn hu hc]
      simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte, pureVal]
      exact intArith_div_unsigned (by decide)
    rw [pureVal, hdiv]
    simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte, pureVal]
    rw [intArith_rem_unsigned (by decide)]
    unfold value; congr 1
  have hv := value_lt y
  rw [valE, pureVal, hrem]
  · simp only [intConvKind, intTy_tULong, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
    show some (convInt L.target .int _) = _
    rw [convInt_int hT (by omega) (by omega)]
  all_goals (intros; simp_all)
end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} {u br bn : Nat}

theorem rArgs_fit (hT : L.target = Target.x86_64_linux) {r : Int} {s : Nat} (hr₀ : -2 ^ 31 ≤ r) (hr₁ : r < 2 ^ 31)
    (hs : s < 2 ^ 32) : ArgsFit L.target rBody.params.toList [.int r, .int (s : Int)] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := rBody_params
  rw [he, hT]
  exact .int h₁ (by simp only [Fits, ↓reduceIte]; omega) (.int h₂ (fits_unsigned (by simpa using hs)) .nil)

/-- **`rand_seeded`'s specification holds** of a link with `RandLink`:
from its entry, `rand_seeded(r, s)` returns `value (step x')`, the
caller's memory kept with `step x'` stored into `next`. -/
theorem randSpec (hL : RandLink L u br bn) : RandSpec L E u bn := by
  intro Q r s x hr₀ hr₁ hs hx m log stk hok hnc hk
  have hT := hL.target
  obtain ⟨hcx, blkn, hbn, hshn⟩ := hnc
  have hbn' : bn < m.next := Nat.lt_of_not_le fun h => by rw [hok.fresh bn h] at hbn; cases hbn
  have hf := rArgs_fit hT hr₀ hr₁ hs
  have hp₀ := pushArgs_pushed (dt := L.declTy u) hf m
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := rBody_params
  have hf' : ArgsFit L.target [p₁, p₂] [.int r, .int (s : Int)] := he ▸ hf
  have hcr : cellVal (rEntry L u m r s) m.next 4 true 4 = some r := by
    have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := r) rfl (n := 4) (sg := true) (hT ▸ h₁)
    simp only [rEntry, he]; simpa using this
  have hcs : cellVal (rEntry L u m r s) (m.next + 1) 4 false 4 = some (s : Int) := by
    have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := (s : Int)) rfl (n := 4) (sg := false) (hT ▸ h₂)
    simp only [rEntry, he]; simpa using this
  have hcn : cellVal (rEntry L u m r s) bn 8 false 8 = some (x : Int) := by
    rw [pushArgs_cellVal_lt hf hbn']; exact hcx
  have hbnE : (rEntry L u m r s).blocks bn = some blkn := by rw [pushArgs_blocks_lt hf hbn']; exact hbn
  obtain ⟨pl, X, hsl, -⟩ := CallSlot.of_memOK hok
  obtain ⟨pl₀, hsl₀, -⟩ := hsl.pushArgs hf
  have hcell : CellAt (rEntry L u m r s) bn 8 8 := cellAt_of_cellVal hcn
  have hasg : ∀ {M : Mem} {rhs : Ast.Expr} {v : Int} (l : SrcPos), CellAt M bn 8 8 →
      pureVal (rCtx L u m.next) M rhs = some v → Asg (rCtx L u m.next) M (lvNext l) rhs bn 8 false 8 v :=
    fun l hc hv => ⟨⟨.global "next.rand_seeded.0" none, tULong, l, rfl, refBlock_next hL.resolveNext, rfl, declVol_next hL.unit,
      access_ulong hT⟩, hc, hv⟩
  obtain ⟨l₁, l₂, ls, l₃, hbody⟩ := rBody_body
  rw [hbody]
  refine exec_block_nil (exec_nullSeq ?_)
  -- After the test: `next` holds `x' = seedOf r s x`.
  have rest : ∀ M, (M = rEntry L u m r s ∨ M = storeMem (rEntry L u m r s) bn 8 (s : Int)) →
      cellVal M bn 8 false 8 = some ((seedOf r s x : Nat) : Int) →
      Exec L E log Q (.stmt .null (.seq [stepS l₂ ls, .ret (some (valE l₃))]
        (.endBlock [] (.endBlock (List.range' m.next 2) .stop))) (rAct u m.next) stk M) := by
    intro M hM hcM
    have hcellM : CellAt M bn 8 8 := cellAt_of_cellVal hcM
    refine exec_nullSeq (exec_assignStmt (hasg l₂[0]! hcellM (pv_stepE hT hL.resolveNext hL.unit hcM ls))
      (exec_nullSeq ?_))
    have hc' : cellVal (storeMem M bn 8 ((step (seedOf r s x) : Nat) : Int)) bn 8 false 8 =
        some ((step (seedOf r s x) : Nat) : Int) := by
      rw [cellVal_storeMem' hcellM]
      have := step_lt (seedOf r s x)
      generalize step (seedOf r s x) = y at this ⊢
      simp only [wrapInt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      rw [BitVec.toNat_ofInt]; omega
    refine exec_ret (pv_valE hT hL.resolveNext hL.unit hc' l₃) ?_
    have hM' : storeMem M bn 8 ((step (seedOf r s x) : Nat) : Int) =
        storeMem (rEntry L u m r s) bn 8 ((step (seedOf r s x) : Nat) : Int) := by
      rcases hM with rfl | rfl
      · rfl
      · exact storeMem_storeMem _ _ _ _ _
    rw [hM']
    -- The parameters' blocks die.
    obtain ⟨v, hv⟩ : ∃ v : Int, ((step (seedOf r s x) : Nat) : Int) = v := ⟨_, rfl⟩
    rw [hv] at hk ⊢
    have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock [] (.endBlock (List.range' m.next 2) .stop))).scopes =
        M'.freeAll (List.range' (storeMem m bn 8 v).next 2) := fun M' => by
      simp [Cont.scopes, storeMem_next]
    have hp' : Pushed (storeMem m bn 8 v) (storeMem (rEntry L u m r s) bn 8 v) 2 := hp₀.storeMem hbn' 8 v
    have hfr : VerifiedCC.Logic.Mem.Fresh (storeMem (rEntry L u m r s) bn 8 v) := fresh_storeMem hsl₀.fresh _ _ _
    have hK := Keeps.callN (fresh_storeMem hok.fresh _ _ _) hp' (Keeps.refl hfr)
    have hC := Keeps.callN_consistent hp' (Keeps.refl hfr) (consistent_storeMem hsl₀.cons bn 8 v)
    refine hk _ _ _ rfl ?_ ?_
    · rw [hsc]; exact hK
    · rw [hsc]
      exact (hok.storeMem (fun blk h => by rw [hbn] at h; cases h; exact hshn) 8 v).keeps hK ⟨_, hC⟩
  refine exec_ite (pv_reseed hT hcr l₁) (fun hr => ?_) (fun hr => ?_)
  · refine exec_assignStmt (hasg l₁[2]! hcell (pv_seed hT hs hcs l₁)) (rest _ (.inr rfl) ?_)
    rw [cellVal_storeMem' hcell]
    rw [show seedOf r s x = s from ite_eq_right hr]
    simp only [wrapInt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [BitVec.toNat_ofInt]; omega
  · refine rest _ (.inl rfl) ?_
    rw [show seedOf r s x = x from ite_eq_left hr]; exact hcn
end

/-- **`rand_seeded`'s specification holds** of every link with
`RandLink`, in every environment (`RandSpecOK`). -/
theorem randSpecOK : RandSpecOK := fun hL => randSpec hL

end TrackerTheorems.Lcg
