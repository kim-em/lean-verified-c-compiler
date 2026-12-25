/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprPtr
import VerifiedCC.Proof.Lower.PathTyped

/-!
# Step lemmas: the stuck forms of a node's own instruction

When the lowered instruction of a node that `ExprInstr.lean` handles
has no step, C goes wrong at the node: either C catches up on the
operands and the redex has no rule, or a rule's step would give the
lowered instruction its step. Loads, `-`/`~`, integer comparisons,
pointer comparisons, integer to pointer and assignment are covered
(`step_load_stuck`, …).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- A designator operand, once it is a location, with no rule. -/
theorem Wrongs.op1L {n ty k p} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → Wrongs L a (.op n ty [.loc q fp]) m) :
    Wrongs L a (.op n ty [k]) m := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact Wrongs.pre (hs.ctx (isCtx_one n ty)) (h q fp hq)
  · exact hw.ctx (isCtx_one n ty)

theorem Wrongs.op1 {n ty k r} (hk : CU L a G ρ k m r)
    (h : ∀ v fp, ValR G ρ v r → Wrongs L a (.op n ty [.val v fp]) m) : Wrongs L a (.op n ty [k]) m := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact Wrongs.pre (hs.ctx (isCtx_one n ty)) (h v fp hv)
  · exact hw.ctx (isCtx_one n ty)

theorem Wrongs.op2L {n ty ka kb pa rb} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, pa.eval G ρ = some (.ptr q) → ValR G ρ y rb → Wrongs L a (.op n ty [.loc q fx, .val y fy]) m) :
    Wrongs L a (.op n ty [ka, kb]) m := by
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact Wrongs.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h q fx y fy hq hy)
    · exact Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _))
  · exact hw.ctx (isCtx_two_left n ty kb)

/-- `Wrongs.op1L`, the continuation given C's steps to the location
(for `VolAccAt.star`). -/
theorem Wrongs.op1Ls {n ty k p} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → RStar L a (.op n ty [k]) m (.op n ty [.loc q fp]) m →
      Wrongs L a (.op n ty [.loc q fp]) m) :
    Wrongs L a (.op n ty [k]) m := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact Wrongs.pre (hs.ctx (isCtx_one n ty)) (h q fp hq (hs.ctx (isCtx_one n ty)))
  · exact hw.ctx (isCtx_one n ty)

/-- `Wrongs.op2L`, the continuation given C's steps to the operands'
results (for `VolAccAt.star`). -/
theorem Wrongs.op2Ls {n ty ka kb pa rb} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, pa.eval G ρ = some (.ptr q) → ValR G ρ y rb →
      RStar L a (.op n ty [ka, kb]) m (.op n ty [.loc q fx, .val y fy]) m →
      Wrongs L a (.op n ty [.loc q fx, .val y fy]) m) :
    Wrongs L a (.op n ty [ka, kb]) m := by
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · have hs := (hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))
      exact Wrongs.pre hs (h q fx y fy hq hy hs)
    · exact Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _))
  · exact hw.ctx (isCtx_two_left n ty kb)

/-- **A load with no lowered step**: C's `Red.load` would give it one. -/
theorem step_load_stuck {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {t : Sty} {n₁ al : Nat} {pa : Expr .ptr}
    {c : C.Chunk} (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (c, al)) (hcr : ChunkR c t)
    (hk : CUL L a G ρ k m pa) (h : ¬ ∃ ρ' m', InstrStep G ρ (.load (⟨n₁⟩ : Temp t) pa al (readKind L.target (L.enums a.unit) e.ty)) m ρ' m')
    (hne : ∀ q fp, ¬ C.EntryRead ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]))
    (hva : VolAccAt L a (.op (.conv .lvalue e cf fe rp) ty [k]) m) : Wrongs L a (.op (.conv .lvalue e cf fe rp) ty [k]) m := by
  refine Wrongs.op1Ls hk fun q fp hq hs => ?_
  have hin := inSlice1 (L := L) (n := .conv .lvalue e cf fe rp) (ty := ty) (k := .loc q fp) rfl ⟨hv, by rw [hacc]; rfl⟩
  by_cases hu : C.RedUB ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]) m
  · exact Wrongs.of_ub hu
  refine Wrongs.of_nored hin ?_
  refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m'' hr hnp => ?_)
  cases hr with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc' hl =>
    rw [hacc] at hacc'; cases hacc'
    exact h ⟨_, _, .load hq (hcr.loadAt hacc hl) (.of_noVolHit (readKind_ne_entry _ _ _) (hcr.size ▸ (hva.star hs).here (.scalar rfl hv (hne q fp) hacc (resolve_of_loadV hl) hin) hu))⟩
  | loadNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
  | loadAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc

/-- **An `entry` load of a slot with no lowered step**: then C's
conversion goes wrong (`Wrongs`), since any `Red.load` of it would supply
the missing lowered step. An `entry` load reads as C's lvalue conversion does
(`Mem.LoadV` at the chunk, `IR.LoadAt`), and `IR.LoadOk` asks of it only
that its block be a slot's, which the slot's address gives. -/
theorem step_loadEntry_stuck {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {t : Sty} {n₁ al : Nat}
    {s : SlotId} (hv : e.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (Cfg.chunkOf t, al))
    (hk : CUL L a G ρ k m (.slot s)) (h : ¬ ∃ ρ' m', InstrStep G ρ (.load (⟨n₁⟩ : Temp t) (.slot s) al .entry) m ρ' m') :
    Wrongs L a (.op (.conv .lvalue e cf fe rp) ty [k]) m := by
  refine Wrongs.op1Ls hk fun q fp hq _ => ?_
  have hin := inSlice1 (L := L) (n := .conv .lvalue e cf fe rp) (ty := ty) (k := .loc q fp) rfl ⟨hv, by rw [hacc]; rfl⟩
  by_cases hu : C.RedUB ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]) m
  · exact Wrongs.of_ub hu
  refine Wrongs.of_nored hin ?_
  refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m'' hr hnp => ?_)
  cases hr with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc' hl =>
    rw [hacc] at hacc'; cases hacc'
    cases hs : G.slot s with
    | none => simp [Expr.eval, hs] at hq
    | some b =>
      have hq' : q = .blk b 0 .whole := by simp [Expr.eval, hs] at hq; exact hq.symm
      subst hq'
      have hr := resolve_of_loadV hl
      simp only [C.Mem.norm] at hr
      cases hr
      exact h ⟨_, _, .load hq hl ⟨s, hs⟩⟩
  | loadNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
  | loadAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc

/-- **`-e`, `~e` with no lowered step**: C's `Red.unary` would give it
one. -/
theorem step_unary_stuck {op : UnaryArith} {ak : ArithKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {v : Expr (.int w s)} {n₁ : Nat} (hn : C.NodeInSlice L.target (L.enums a.unit) (.unary op ak e) ty) (hka : KindR ak (.int w s))
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ
      (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v)) m ρ' m') :
    Wrongs L a (.op (.unary op ak e) ty [k]) m := by
  refine Wrongs.op1 hk fun x fp hx => Wrongs.of_nored (inSlice1 rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | @unary _ _ _ _ xi _ _ _ _ r hk' hz =>
    rw [kindR_arith hka] at hk'; cases hk'
    cases op <;> exact h ⟨_, _, .set (v := .int r) (by simp only [Expr.eval, hx.1, IR.asInt]; exact congrArg (Option.map _) hz)⟩
  | fneg hf => cases hka <;> simp [C.arithFltOf] at hf
  | cneg hf => cases hka <;> simp [C.cplxArithOf] at hf

/-- **An integer comparison with no lowered step**: the operands are not
both integers, and C's redex has no rule either. -/
theorem step_cmpInt_stuck {fe : Bool} {op : CmpOp} {ck : CmpKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {w s}
    {ea eb : Expr (.int w s)} {n₂ : Nat} (hck : C.cmpIsInt ck = true) (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op ck x y fe) ty)
    (ha : CU L a G ρ ka m (some ⟨.int w s, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.int w s, eb⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb)) m ρ' m') :
    Wrongs L a (.op (.cmp op ck x y fe) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | vmStride hk => simp_all [C.vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | @cmpInt _ _ _ _ _ _ xi yi =>
    exact h ⟨_, _, .set (v := .int (if C.cmpNum op xi yi then 1 else 0))
      (by simp [Expr.eval, hx.1, hy.1, IR.asInt, cmpOf_op])⟩
  | ptrEq => simp [C.cmpIsInt] at hck
  | ptrRel => simp [C.cmpIsInt] at hck
  | cmpFlt hf => cases ck <;> simp [C.cmpIsInt] at hck <;> simp [C.cmpFltOf] at hf
  | cmpCplx _ hf => cases ck <;> simp [C.cmpIsInt] at hck <;> simp [C.cmpCplxOf] at hf
  | cmpNullptr => simp [C.cmpIsInt] at hck

/-- **A pointer comparison with no lowered step**: C's `Red.ptrEq` or
`Red.ptrRel` would give it one. -/
theorem step_cmpPtr_stuck {fe : Bool} {op : CmpOp} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr}
    {n₂ : Nat} (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op .pointer x y fe) ty)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb) m ρ' m') :
    Wrongs L a (.op (.cmp op .pointer x y fe) ty [ka, kb]) m := by
  refine Wrongs.op2 ha hb fun xv fx yv fy hx hy => Wrongs.of_nored (inSlice2 rfl rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | vmStride hk => simp_all [C.vmStride]
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | cmpInt hck => simp [C.cmpIsInt] at hck
  | ptrEq hop _ he =>
    have hb' : (cmpOf op == .eq) = (op == .eq) := by cases op <;> rfl
    have hop' : cmpOf op = .eq ∨ cmpOf op = .ne := by rcases hop with rfl | rfl <;> simp [cmpOf]
    exact h ⟨_, _, .ptrEq hop' hx.1 hy.1 he⟩
  | ptrRel hop _ he =>
    have hop' : cmpOf op = .lt ∨ cmpOf op = .gt ∨ cmpOf op = .le ∨ cmpOf op = .ge := by
      rcases hop with rfl | rfl | rfl | rfl <;> simp [cmpOf]
    exact h ⟨_, _, .ptrRel hop' hx.1 hy.1 he⟩
  | cmpFlt hf => simp [C.cmpFltOf] at hf
  | cmpCplx _ hf => simp [C.cmpCplxOf] at hf
  | cmpNullptr _ _ _ _ _ h0 =>
    rcases h0 with rfl | rfl
    · exact hx.2 0 rfl
    · exact hy.2 0 rfl

/-- **An integer to pointer conversion with no lowered step**: C's
`Conv.intToPtr` would give it one. -/
theorem step_intToPtr_stuck {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s} {v : Expr (.int w s)} {n₁ : Nat}
    {q : QualType} (hty : ty.ty = .pointer q) (hq : ∀ f, q.ty ≠ .function f)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .intToPointer e cf fe rp) ty) (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.intToPtr ⟨n₁⟩ v) m ρ' m') :
    Wrongs L a (.op (.conv .intToPointer e cf fe rp) ty [k]) m := by
  refine Wrongs.op1 hk fun x fp hx => Wrongs.of_nored (inSlice1 rfl hn) ?_
  rintro ⟨r', m'', hr⟩
  cases hr with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc =>
    cases hc with
    | intToPtr _ _ hp => exact h ⟨_, _, .intToPtr hx.1 hp⟩
    | intToFunPtr hty' hf' _ =>
      rw [hty] at hty'; cases hty'
      exact hq _ hf'
    | _ => simp_all

/-- **An assignment with no lowered step**: C's `Red.assign` would give
it one. -/
theorem step_assign_stuck {lv rv : Ast.Expr} {ty : QualType} {kl kr : C.RExpr} {t : Sty} {pa : Expr .ptr}
    {v : Expr t} {al : Nat} {c : C.Chunk} (hv : lv.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums a.unit) lv.ty = some (c, al)) (hcr : ChunkR c t)
    (hkl : CUL L a G ρ kl m pa) (hkr : CU L a G ρ kr m (some ⟨t, v⟩))
    (h : ¬ ∃ ρ' m', InstrStep G ρ (.store pa v al) m ρ' m')
    (hva : VolAccAt L a (.op (.assign lv rv) ty [kl, kr]) m) :
    Wrongs L a (.op (.assign lv rv) ty [kl, kr]) m := by
  refine Wrongs.op2Ls hkl hkr fun q fx y fy hq hy hs => ?_
  have hin : C.RedInSlice L.target (L.enums a.unit) (.op (.assign lv rv) ty [.loc q fx, .val y fy]) :=
    ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl,
      hv, by rw [hacc]; rfl⟩
  by_cases hu : C.RedUB ⟨L, a⟩ (.op (.assign lv rv) ty [.loc q fx, .val y fy]) m
  · exact Wrongs.of_ub hu
  refine Wrongs.of_nored hin ?_
  refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m'' hr hnp => ?_)
  cases hr with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
  | assign _ hacc' _ hst _ =>
    rw [hacc] at hacc'; cases hacc'
    exact h ⟨_, _, .store hq hy.1 (hcr.store_iff.1 hst)
      (hcr.size ▸ (hva.star hs).here (.scalar rfl hv (by simp [C.EntryRead]) hacc (resolve_of_store hst) hin) hu)⟩
  | assignNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
  | assignAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc

end

end VerifiedCC.Proof.Lower
