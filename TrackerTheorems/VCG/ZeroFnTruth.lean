/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtr
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.Changes

/-!
# The truth of a null function pointer: `if (lv)`

nauty.c:274 tests `if (options->userrefproc)`, the truth of a function
pointer member (C17 6.8.4.1p2: the branch is taken when the controlling
expression compares unequal to 0). canonio's options leave that member
`NULL`: its static initialiser (`DEFAULTOPTIONS_GRAPH`) lays it down as
eight integer zero bytes, at offset 40 of the options block. The rule
covers two forms of `NULL`: all-zero integer bytes, and a stored null
pointer's eight intact fragments. Other bytes that also decode as null
(say a null pointer's fragments with one byte rewritten as zero through
an `unsigned char` lvalue) are not covered. Read as a function pointer, both are the null pointer
`.addr 0` (`ptrCellAt`, or `load_zeroFn` under `NoZeroAddr`). Its truth
is false (`truth`, `Mem.ptrTruth`), and taking it observes nothing, so the
`else` branch runs in the same memory.

* `step_ZL`, `reach_zeroRd`: the read of `lv` (the forms `ZL`), silent,
  to `.ptr (.addr 0)`, with the memory unchanged;
* `only_iteNull`: `if` on the null pointer takes its `else` branch;
* `reach_iteZeroT`: `if (lv) t else e` for `lv` over zero bytes (`ZFn`);
* `zeroCell_of_cellsAt`: an 8-byte cell whose `cellValAt` is the unsigned
  integer 0 (`CellsAt _ _ _ 8 false [0]`: eight `.int` bytes, read
  unsigned) holds integer zero bytes (`ZeroCell`);
* `reach_ptrRd`: a pointer expression whose value `ptrVal` computes runs
  silently to it, under a `NotAsm` continuation;
* `reach_vcg_iteNullFnT`: over the frame, `lv`'s cell either a stored
  null pointer (`PtrAt _ _ _ (.addr 0)`) or such a zero cell. The `else`
  branch runs at the same memory.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The read -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool} {rp : List ConvKind}
  {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} {c : ExprCont} {k : Cont} {stk : List Frame}

/-- **The steps of the read of `lv`**: silent, each to a form of `ZL`
with less work, the memory unchanged. -/
theorem step_ZL (hz : ZFn ⟨L, a⟩ m lv b off al) {r : RExpr} (h : ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r)
    (hd : r.done = none) (hc : NotAsm c) {l : Option Event} {st : State}
    (hs : Step L E log (.expr r c k a stk m) l st) :
    l = none ∧ ∃ r', st = .expr r' c k a stk m ∧ ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r' ∧ zlW lv r' < zlW lv r := by
  obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert_at hz hp)
    (fun _ _ _ hp => h.inert_ret hz hp) (not_exprConflict_of_reads h.reads) hd hc hs
  obtain ⟨rfl, h', hlt⟩ := h.plug_red hz hp hred
  exact ⟨rfl, r', rfl, h', hlt⟩

/-- **The value of `lv`**: it runs silently to the null pointer, the
memory unchanged. -/
theorem reach_zeroRd (hIK : IKeep I K) (hz : ZFn ⟨L, a⟩ m lv b off al) (hc : NotAsm c)
    (hI : I (.expr (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) c k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.ptr (.addr 0)) fp) c k a stk m, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr (.addr 0)) fp) c k a stk m, log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) c k a stk m) rfl
    (fun r m' => ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r ∧ m' = m) (zlW lv) ?_ ?_ ?_ hI ?_ _ _ ⟨.src, rfl⟩
  · rintro r m' ⟨-, rfl⟩; exact Kept.refl _
  · rintro r m' ⟨h, rfl⟩ hd
    obtain ⟨r₀, x, r', m'', hp, hbi, hred⟩ := h.progress hz hd
    exact step_of_red (not_exprConflict_of_reads h.reads) hbi hp hred
  · rintro r m' ⟨h, rfl⟩ hd l s hs
    obtain ⟨hl, r', rfl, h', hlt⟩ := step_ZL hz h hd hc hs
    exact ⟨hl, r', _, rfl, ⟨h', rfl⟩, hlt⟩
  · rintro r m' ⟨h, rfl⟩ hd hI'
    cases h with
    | val => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **`if` on a pointer whose truth is false takes its `else` branch**,
in the same memory: nothing is observed. -/
theorem only_itePtrF {q : Ptr} (hq : truth m (.ptr q) = some false) {fp : Footprint} {t e : Stmt} :
    Only L E log (.expr (.val (.ptr q) fp) (.ite t e) k a stk m) (.stmt e k a stk m) := by
  refine ⟨?_, ?_⟩
  · have := Step.iteV (L := L) (E := E) (log := log) (fp := fp) (t := t) (e := e) (k := k) (a := a)
      (stk := stk) (m := m) (v := .ptr q) (b := false) hq
    simpa using this
  · intro l s hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    rename_i b hb
    rw [hq] at hb; cases hb
    simp

/-- **`if` on the null pointer takes its `else` branch**: its truth is
false (`Mem.ptrTruth`). -/
theorem only_iteNull {fp : Footprint} {t e : Stmt} :
    Only L E log (.expr (.val (.ptr (.addr 0)) fp) (.ite t e) k a stk m) (.stmt e k a stk m) :=
  only_itePtrF (by simp [truth, Mem.norm, Mem.ptrTruth])

/-- **`if (lv) t else e`, `lv` over zero bytes** (`ZFn`): the `else`
branch, in the same memory. -/
theorem reach_iteZeroT (hIK : IKeep I K) (hz : ZFn ⟨L, a⟩ m lv b off al) {t e : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) t e) k a stk m, log))
    (hf : I (.stmt e k a stk m, log) → Reach (openLTS L E) I W Q (.stmt e k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc) t e) k a stk m, log) := by
  refine Only.reachSame hIK (s' := .expr (.src (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) (.ite t e) k a stk m)
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ => ?_
  exact reach_zeroRd hIK hz notAsm_ite hI₀ fun fp hI₁ => Only.reachSame hIK only_iteNull rfl rfl hI₁ hf

end

/-! ### Cells whose `cellValAt` is the integer 0 -/

/-- Bytes (any number of them) whose unsigned value is 0 are all zero. -/
theorem natOfBytes_eq_zero {bs : List (BitVec 8)} (h : natOfBytes bs = 0) : bs = List.replicate bs.length 0 := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    simp only [natOfBytes] at h
    have hx : x.toNat = 0 := by omega
    have hr : natOfBytes bs = 0 := by
      rcases Nat.eq_zero_or_pos (natOfBytes bs) with h0 | h0
      · exact h0
      · omega
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq]
    exact ⟨BitVec.eq_of_toNat_eq (by simpa using hx), ih hr⟩

theorem intsOf_eq_map {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    bs = ints.map .int := by
  induction bs generalizing ints with
  | nil => simp [intsOf] at h; subst h; rfl
  | cons x bs ih =>
    cases x with
    | int v =>
      simp only [intsOf] at h
      cases e : intsOf bs with
      | none => rw [e] at h; cases h
      | some ints' => rw [e] at h; cases h; simp [ih e]
    | _ => simp [intsOf] at h

/-- **An 8-byte cell whose `cellValAt` is the unsigned integer 0 holds
integer zero bytes** (`ZeroCell`): `cellValAt` reads only `.int` bytes
(`intsOf`), and their unsigned value is 0 only if each is 0. -/
theorem zeroCell_of_cellsAt {m : Mem} {b : BlockId} {off : Nat} (h : CellsAt m b off 8 false [0]) :
    ZeroCell m b off 8 := by
  have hc := h.2 0 (by simp)
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hc
  obtain ⟨blk, ints, hb, hok, e, hv⟩ := cellValAt_some hc
  simp only [intOfBytes, Bool.false_eq_true, ↓reduceIte] at hv
  have hz : natOfBytes ints = 0 := by omega
  have hm := intsOf_eq_map e
  have hl : ints.length = 8 := by
    have := congrArg List.length hm; simp [Mem.getBytes] at this; omega
  refine ⟨blk, hb, hok, ?_⟩
  rw [hm, natOfBytes_eq_zero hz, hl]; simp

/-! ### Over the frame -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {e : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos} {b off : Nat} {cst fe : Bool}
  {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos}

/-- A pointer expression whose value `ptrVal` computes runs silently to
it, under a `NotAsm` continuation, the memory unchanged. -/
theorem reach_ptrRd (hIK : IKeep I K) {a : Act} {m : Mem} {x : Ast.Expr} {cn : ExprCont} (hc : NotAsm cn) {q : Ptr}
    (hq : ptrVal ⟨L, a⟩ m x = some q) (hI : I (.expr (.src x) cn k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.ptr q) fp) cn k a stk m, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr q) fp) cn k a stk m, log)) :
    Reach (openLTS L E) I W Q (.expr (.src x) cn k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src x) cn k a stk m) rfl (fun r m' => m' = m ∧ PE ⟨L, a⟩ m x r)
    VerifiedCC.Logic.W ?_ ?_ ?_ hI ?_ _ m ⟨rfl, .src (good_of_ptrVal hq)⟩
  · rintro r m' ⟨rfl, -⟩; exact Kept.refl _
  · rintro r m' ⟨rfl, h⟩ hd; exact step_PE_exists h hd
  · rintro r m' ⟨rfl, h⟩ hd l s hs
    obtain ⟨hl, r', rfl, h', hw⟩ := step_PE h hd hc hs
    exact ⟨hl, r', m', rfl, ⟨rfl, h'⟩, hw⟩
  · rintro r m' ⟨rfl, h⟩ hd hI'
    obtain ⟨q', fp, hq', -, rfl⟩ := h.done_ptr hd (by simp [hq])
    rw [hq] at hq'; cases hq'
    exact hk _ hI'

/-- **`if (e.i) t else e'` over the frame, `e.i` a non-volatile function
pointer member holding `NULL`** (nauty.c:274, `if (options->userrefproc)`):
its cell either a stored null pointer (`PtrAt _ _ _ (.addr 0)`) or an
8-byte cell whose `cellValAt` is the unsigned integer 0
(`CellsAt _ _ _ 8 false [0]`, as an initialiser of zero bytes leaves it).
Both ask the cell readable at alignment 8 in a block that
`blockVolFree` passes (`ReadOK`), a check of the block's recorded type:
so a member of a declared structure that also holds a `volatile` member
is outside the rule. The `else` branch runs at
the same memory `M`; the frame is the caller's `hF`, unchanged, which
gives `NoZeroAddr` (`MemOK`) for the zero-byte read. -/
theorem reach_vcg_iteNullFnT (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hty : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.fnPtr, 8))
    (hvf : volFree ⟨L, A⟩ (.mk (.member e c i) t .lvalue l) = true)
    {ps : PtrSub}
    (hloc : locVal ⟨L, A⟩ M (.mk (.member e c i) t .lvalue l) = some (.blk b off ps))
    (hnull : PtrAt M b off (.addr 0) ∨ CellsAt M b off 8 false [0]) {s₁ s₂ : Stmt}
    (hI : I (.stmt (.ite (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) cst fe rp) zty zcat zloc) s₁ s₂)
      k A stk M, log))
    (hf : I (.stmt s₂ k A stk M, log) → Reach (openLTS L E) I W Q (.stmt s₂ k A stk M, log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) cst fe rp) zty zcat zloc) s₁ s₂)
        k A stk M, log) := by
  rcases hnull with hp | hz
  · refine Only.reachSame hIK
      (s' := .expr (.src (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) cst fe rp) zty zcat zloc)) (.ite s₁ s₂)
        k A stk M) ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ => ?_
    exact reach_ptrRd hIK notAsm_ite (pv_memberPtr hloc hty hvf hacc (.inr rfl) hp) hI₀
      fun fp hI₁ => Only.reachSame hIK only_iteNull rfl rfl hI₁ hf
  · have hzf : ZFn ⟨L, A⟩ M (.mk (.member e c i) t .lvalue l) b off 8 :=
      ⟨hty, hacc, hvf, good_of_locVal hloc, ⟨ps, hloc⟩, zeroCell_of_cellsAt hz, hF.base.ok.noZeroAddr⟩
    exact reach_iteZeroT hIK hzf hI hf

end

end VerifiedCC.Logic.VCG
