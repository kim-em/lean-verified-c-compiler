/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.RdAsgCmp
import TrackerTheorems.VCG.Examples.AsgCmpSched
import TrackerTheorems.VCG.PermsetRules

/-!
A schedule of `(x = (*I₁ op *I₂)) cmp R` (`RdAsgCmp.lean`, naugraph.c:269
and 280) that the engine's forms (`RAC.F`) must cover: both pointer
increments' stores deferred (`Red.defer`) and lifted out of the reads, the
arithmetic and the assignment (`Red.pendLift`); the assignment's store
deferred and the three lifted past the comparison; `R` evaluated to its
value with all three pending; the comparison made under them; and the
stores fired in the order assignment, `I₂`, `I₁`, the reverse of the order
`RAC.ap` composes them in. Each step is a step of the machine (`CStep`:
a non-builtin redex `Plug`ged back in an expression with no unsequenced
conflict, `CStep.step`), got from a plugged redex step (`PStep`) at a
form (`racStep`, `racRun`); every state reached from a form is one, and
the memory the schedule ends in is the one of the
engine's final form (`sched`). The schedule is for operands whose
increments commit nothing (`mC m = m`: block pointers, or ambiguities
already committed or whose step is by zero); an uncommitted source,
whose commit is made at the increment's step, is not scheduled here.

`predec` is the read engine (`PIncRd.lean`) at `*--p`, the read the whole
expression: the word read is the one the decremented pointer designates
(4, not the 9 at the old pointer), and `p`'s slot, once the store is
made, reads back the decremented pointer.
-/

namespace VerifiedCC.Logic.VCG.Examples.RdAsgCmpSched

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run
open AsgCmpSched (PStep CStep)

/-- Plugged redex steps (`PStep`), with their memories. -/
inductive PRun (X : Ctx) : RExpr → Mem → RExpr → Mem → Prop
  | refl {k M} : PRun X k M k M
  | tail {k M k₁ M₁ k₂ M₂} : PRun X k M k₁ M₁ → PStep X k₁ M₁ k₂ M₂ → PRun X k M k₂ M₂

/-- **Steps of the machine** (`CStep`, `CStep.step`), with their memories. -/
inductive Run (X : Ctx) : RExpr → Mem → RExpr → Mem → Prop
  | refl {k M} : Run X k M k M
  | tail {k M k₁ M₁ k₂ M₂} : Run X k M k₁ M₁ → CStep X k₁ M₁ k₂ M₂ → Run X k M k₂ M₂

section
variable {X : Ctx}

theorem PRun.one {k k' : RExpr} {M M' : Mem} (h : PStep X k M k' M') : PRun X k M k' M' := .tail .refl h

theorem PRun.trans {k k₁ k₂ : RExpr} {M M₁ M₂ : Mem} (h : PRun X k M k₁ M₁) (h' : PRun X k₁ M₁ k₂ M₂) :
    PRun X k M k₂ M₂ := by
  induction h' with
  | refl => exact h
  | tail _ hs ih => exact ih.tail hs

/-- A context steps with its hole. -/
theorem PRun.map (f : RExpr → RExpr) (hf : ∀ {k M k' M'}, PStep X k M k' M' → PStep X (f k) M (f k') M')
    {k k' : RExpr} {M M' : Mem} (h : PRun X k M k' M') : PRun X (f k) M (f k') M' := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (hf hs)

theorem cs_here {k k' : RExpr} {M M' : Mem} (h : Red X k M k' M') (hb : k.isBuiltin = false := by rfl) :
    PStep X k M k' M' := ⟨_, _, .here, hb, h⟩

theorem cs_k0 {n : ExprNode} {ty : QualType} {k k' k₁ : RExpr} {M M' : Mem} (h : PStep X k M k' M') :
    PStep X (.op n ty [k, k₁]) M (.op n ty [k', k₁]) M' := by
  obtain ⟨r₀, x, hp, hb, hr⟩ := h; exact ⟨r₀, x, .kid (i := 0) rfl hp, hb, hr⟩

theorem cs_k1 {n : ExprNode} {ty : QualType} {k k' k₀ : RExpr} {M M' : Mem} (h : PStep X k M k' M') :
    PStep X (.op n ty [k₀, k]) M (.op n ty [k₀, k']) M' := by
  obtain ⟨r₀, x, hp, hb, hr⟩ := h; exact ⟨r₀, x, .kid (i := 1) rfl hp, hb, hr⟩

theorem cs_u {n : ExprNode} {ty : QualType} {k k' : RExpr} {M M' : Mem} (h : PStep X k M k' M') :
    PStep X (.op n ty [k]) M (.op n ty [k']) M' := by
  obtain ⟨r₀, x, hp, hb, hr⟩ := h; exact ⟨r₀, x, .kid (i := 0) rfl hp, hb, hr⟩

theorem cs_p {st : PendStore} {k k' : RExpr} {M M' : Mem} (h : PStep X k M k' M') :
    PStep X (.pend st k) M (.pend st k') M' := by
  obtain ⟨r₀, x, hp, hb, hr⟩ := h; exact ⟨r₀, x, .pend hp, hb, hr⟩

/-- A pending store of the first operand lifted past a binary node. -/
theorem cs_lift0 {n : ExprNode} (hn : liftThrough n = true) {ty : QualType} {st : PendStore} {k k₁ : RExpr}
    {M : Mem} (hb : (RExpr.op n ty [.pend st k, k₁]).isBuiltin = false := by rfl) : PStep X (.op n ty [.pend st k, k₁]) M (.pend st (.op n ty [k, k₁])) M :=
  cs_here (Red.pendLift (kids := [.pend st k, k₁]) (i := 0) hn rfl) hb

/-- A pending store of the second operand lifted past a binary node. -/
theorem cs_lift1 {n : ExprNode} (hn : liftThrough n = true) {ty : QualType} {st : PendStore} {k k₀ : RExpr}
    {M : Mem} (hb : (RExpr.op n ty [k₀, .pend st k]).isBuiltin = false := by rfl) : PStep X (.op n ty [k₀, .pend st k]) M (.pend st (.op n ty [k₀, k])) M :=
  cs_here (Red.pendLift (kids := [k₀, .pend st k]) (i := 1) hn rfl) hb

/-- A pending store lifted past a unary node. -/
theorem cs_liftU {n : ExprNode} (hn : liftThrough n = true) {ty : QualType} {st : PendStore} {k : RExpr}
    {M : Mem} (hb : (RExpr.op n ty [.pend st k]).isBuiltin = false := by rfl) : PStep X (.op n ty [.pend st k]) M (.pend st (.op n ty [k])) M :=
  cs_here (Red.pendLift (kids := [.pend st k]) (i := 0) hn rfl) hb

theorem pstep_done {k k' : RExpr} {M M' : Mem} (h : PStep X k M k' M') : k.done = none := by
  obtain ⟨r₀, x, hp, -, hr⟩ := h
  cases k with
  | val v fp => obtain ⟨rfl, -⟩ := plug_val hp; cases hr
  | loc p fp => obtain ⟨rfl, -⟩ := plug_loc hp; cases hr
  | _ => rfl

/-- **Plugged redex steps are steps of the machine** from a form of an
invariant `F` whose forms have no unsequenced conflict and which the
steps keep. -/
theorem PRun.conv {F : RExpr → Mem → Prop} (hnc : ∀ {k M}, F k M → k.done = none → ¬ ExprConflict k)
    (hst : ∀ {k M k' M'}, F k M → PStep X k M k' M' → F k' M') {k k' : RExpr} {M M' : Mem}
    (h : PRun X k M k' M') (hF : F k M) : Run X k M k' M' ∧ F k' M' := by
  induction h with
  | refl => exact ⟨.refl, hF⟩
  | tail _ hs ih =>
    obtain ⟨hr, hF'⟩ := ih
    exact ⟨hr.tail ⟨hnc hF' (pstep_done hs), hs⟩, hst hF' hs⟩

end

/-- A pointer increment's node, its operand evaluated, has a step that
defers its store. -/
theorem PIncA.defer_exists {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}
    (h : PIncA X m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {kk : RExpr} (hl : PE X m lhs kk)
    (hd : kk.done.isSome) : ∃ st e m', Red X (.op (.ptrIncDec pre inc lhs sz) ty [kk]) m (.pend st e) m' := by
  have hc := h.cell
  have hs := h.slot
  have hpa := h.addR _ .refl
  obtain ⟨rr, t, l, rfl, hb, hdv, htv, ha⟩ := h.var
  obtain ⟨b', hb', rfl⟩ := hl.var_done hd
  rw [hb] at hb'; cases hb'
  have hst : Red X (.op (.ptrIncDec pre inc (.mk (.var rr) t .lvalue l) sz) ty [.loc (.blk b 0 .whole) []]) m _ _ :=
    .ptrIncDec (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
      (loadV_ptrCellAt (.inl rfl) hc) hpa (store_ptrCell (slotAt_commitAdd.2 hs) _)
      (not_writeClash_reads reads_nil _)
  obtain ⟨blk, hbk, -⟩ := hs
  have hbk' : (m.commitAdd q (incBy inc sz)).blocks b = some blk := by rw [blocks_commitAdd]; exact hbk
  refine ⟨_, _, _, .defer (t := ⟨true, b, 0, 8, false, false, MemberRepr m b 0 (.mk (.var rr) t .lvalue l),
    touchKindAt m b 0 .ptr (.mk (.var rr) t .lvalue l)⟩) rfl (fun c hc' => ?_) hst (by simp) rfl hbk
    (setMem_blocks_self hbk') rfl⟩
  simp [Ast.Expr.ty] at hc'
  simp [hc', accessOf, chunkOf] at ha

/-- The firing of a pointer increment's pending store. -/
theorem red_iP {X : Ctx} {M : Mem} {b al : Nat} (hs : SlotAt M b 0 8 al) {w : Ptr} {e r' : RExpr} {M' : Mem}
    (hred : Red X (.pend (ptrIncPend b w) e) M r' M') : r' = e ∧ M' = storePtrMem M b 0 w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -, -⟩ := hs
    simp only [ptrIncPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', ptrIncPend]⟩

/-- The assignment's node, `x`'s cell and the value evaluated, has a step
that defers its store. -/
theorem AsgX.defer_exists {X : Ctx} {lhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} (h : AsgX X lhs b n s al)
    {M : Mem} (hc : CellAt M b n al) {rhs : Ast.Expr} {ty : QualType} {v : Int} {f₂ : Footprint}
    (hf : ∀ t ∈ f₂, t.write = true → t.blk ≠ b) :
    ∃ st e M', Red X (.op (.assign lhs rhs) ty [.loc (.blk b 0 .whole) [], .val (.int v) f₂]) M (.pend st e) M' := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  have hst : Red X (.op (.assign (.mk (.var r) t .lvalue l) rhs) ty [.loc (.blk b 0 .whole) [], .val (.int v) f₂]) M
      _ _ :=
    .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
      (noConflict_pair not_conflict_nil_left not_conflict_nil_right) (store_cell hc v)
      (not_writeClash_of fun x hx hw => by simpa using hf x (by simpa using hx) hw)
  obtain ⟨blk, hbk, -⟩ := hc
  have hbk₂ : (storeMem M b n v).blocks b = some (Mem.setBytes blk 0 ((bytesOfInt n v).map AByte.int)) := by
    simp [storeMem, hbk, Mem.update]
  exact ⟨_, _, _, .defer (t := ⟨true, b, 0, (Chunk.int n s).size, false, false, MemberRepr M b 0 (.mk (.var r) t .lvalue l),
    touchKindAt M b 0 (.int n s) (.mk (.var r) t .lvalue l)⟩) rfl (fun c => by simp [Ast.Expr.ty, htk]) hst (by simp)
    rfl hbk hbk₂ rfl⟩

/-! ### A read `*I` -/

section
variable {L : Linked} {a : Act} {m : Mem}

/-- `I`'s node, its operand evaluated. -/
abbrev iN (P : PRd) : RExpr := .op (.ptrIncDec P.pre P.inc P.lv P.sz) P.tyI [.loc (.blk P.bx 0 .whole) []]
/-- `*I`'s node. -/
abbrev dn (P : PRd) (k : RExpr) : RExpr := .op (.deref P.I P.sb) P.tL [k]
/-- The read's node. -/
abbrev rn (P : PRd) (k : RExpr) : RExpr := .op P.nL P.tC [k]

/-- **The read with `I`'s store pending**: deferred, lifted past `*`, the
dereference made, lifted past the read, and the object read; for an
increment that commits nothing (`hc : P.mC m = m`). -/
theorem runRd {P : PRd} (hP : P.OK L a) (hM : P.Mf m .pre) (hc : P.mC m = m) :
    ∃ fp, BlkIn P.bx fp ∧ PRun ⟨L, a⟩ (rn P (dn P (iN P))) m (.pend P.iP (.val (.int P.c) (fp ++ [P.touch m]))) m := by
  have h := hP.pincA hM
  have hl : PE ⟨L, a⟩ m P.lv (.loc (.blk P.bx 0 .whole) []) := hP.pe (.inr rfl)
  obtain ⟨st, e, m', hdef⟩ := PIncA.defer_exists (pre := P.pre) (ty := P.tyI) h hl rfl
  obtain ⟨fp, -, he, -⟩ | ⟨fp, hf, he, hm⟩ := h.red_node hl hdef
  · cases he
  rw [he, hm, show m.commitAdd P.q (incBy P.inc P.sz) = m from hc] at hdef
  have s₁ : PStep ⟨L, a⟩ (rn P (dn P (iN P))) m (rn P (dn P (.pend P.iP (.val (.ptr P.vI) fp)))) m :=
    cs_u (cs_u (cs_here hdef))
  have s₂ : PStep ⟨L, a⟩ (rn P (dn P (.pend P.iP (.val (.ptr P.vI) fp)))) m
      (rn P (.pend P.iP (dn P (.val (.ptr P.vI) fp)))) m := cs_u (cs_liftU rfl)
  have s₃ : PStep ⟨L, a⟩ (rn P (.pend P.iP (dn P (.val (.ptr P.vI) fp)))) m
      (rn P (.pend P.iP (.loc P.vI fp))) m := cs_u (cs_p (cs_here .deref))
  have s₄ : PStep ⟨L, a⟩ (rn P (.pend P.iP (.loc P.vI fp))) m (.pend P.iP (rn P (.loc P.vI fp))) m := cs_liftU rfl
  have hrd : ReadsAs m P.vI P.t := by have := (hM.src rfl).readsAs; rwa [hc] at this
  have hld : Red ⟨L, a⟩ (rn P (.loc P.vI fp)) m _ m :=
    .load hP.tvol hP.acc ((loadV_readsAs hrd).2 (loadV_cellAt hM.cell)) (not_writeClash_wat hf.wat hP.ne)
  obtain ⟨-, fp', he', hr', -⟩ := red_readRd hP hM.cell (by simp) (fun _ => ⟨fp, rfl, hf, hrd⟩) (by simp) hld
  cases he'
  rw [hr'] at hld
  exact ⟨fp, hf, ((((PRun.one s₁).tail s₂).tail s₃).tail s₄).tail (cs_p (cs_here hld))⟩

end

/-! ### The schedule -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : RAC}

/-- `x`'s cell. -/
abbrev xl (S : RAC) : RExpr := .loc (.blk S.bx 0 .whole) []
/-- The arithmetic's node. -/
abbrev ar (S : RAC) (k₁ k₂ : RExpr) : RExpr := .op S.nB S.tyB [k₁, k₂]
/-- The assignment's node. -/
abbrev asn (S : RAC) (k : RExpr) : RExpr := .op S.nA S.tyA [xl S, k]
/-- The comparison's node. -/
abbrev cm (S : RAC) (k kR : RExpr) : RExpr := .op S.nE S.ty [k, kR]
/-- Under the three pending stores, `I₁`'s outermost. -/
abbrev p3 (S : RAC) (k : RExpr) : RExpr := .pend S.S₁.iP (.pend S.S₂.iP (.pend S.aP k))

/-- The start: the comparison's node over the assignment's, `x`'s cell
and both increments' operands evaluated, `R` its source. -/
abbrev k₀ (S : RAC) : RExpr :=
  cm S (asn S (ar S (rn S.S₁ (dn S.S₁ (iN S.S₁))) (rn S.S₂ (dn S.S₂ (iN S.S₂))))) (.src S.R)

variable (hS : S.OK L a m)
include hS

/-- **A plugged redex step from a form is a step of the machine**, to a
form. -/
theorem racStep {k k' : RExpr} {M M' : Mem} (hF : RAC.F L a m S k M) (h : PStep ⟨L, a⟩ k M k' M') :
    CStep ⟨L, a⟩ k M k' M' ∧ RAC.F L a m S k' M' := by
  have hd := pstep_done h
  obtain ⟨r₀, x, hp, hb, hr⟩ := h
  exact ⟨⟨hS.forms.nc hF hd, r₀, x, hp, hb, hr⟩, (hS.forms.step hF hd hp hr).1⟩

/-- **Plugged redex steps from a form are steps of the machine**, every
state a form. -/
theorem racRun {k k' : RExpr} {M M' : Mem} (h : PRun ⟨L, a⟩ k M k' M') (hF : RAC.F L a m S k M) :
    Run ⟨L, a⟩ k M k' M' ∧ RAC.F L a m S k' M' :=
  PRun.conv (fun hF hd => hS.forms.nc hF hd) (fun hF hs => (racStep hS hF hs).2) h hF

theorem k₀_F : RAC.F L a m S (k₀ S) m :=
  ⟨.pre, .pre, .pre, .node (.node (.inr rfl) (.node (.node (.node (.node (.inr rfl))))
    (.node (.node (.node (.inr rfl)))))) (.src (.inl (by simp [hS.rv]))) ⟨.src, .src, .src⟩,
    (RAC.ap_pre (S := S)).symm⟩

/-- `R` runs to its value, its forms avoiding the three written blocks. -/
theorem runR : ∀ (w : Nat) {kR : RExpr}, W kR < w → PE ⟨L, a⟩ m S.R kR → S.Av kR →
    ∃ fR, PRun ⟨L, a⟩ kR m (.val (.int S.y) fR) m ∧ Reads fR ∧ S.Av (.val (.int S.y) fR)
  | 0, _, hw, _, _ => absurd hw (Nat.not_lt_zero _)
  | w + 1, kR, hw, hR, ⟨h₁, h₂, hx⟩ => by
    cases hd : kR.done with
    | some f =>
      obtain ⟨v, f', hv, hf, rfl⟩ := hR.done_val (by simp [hd]) (by simp [hS.rv])
      rw [hS.rv] at hv; cases hv
      exact ⟨f', .refl, hf, h₁, h₂, hx⟩
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hR hd
      obtain ⟨-, hR', h₁', hw'⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.av₁ h₁ hp hred
      obtain ⟨-, -, h₂', -⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.av₂ h₂ hp hred
      obtain ⟨-, -, hx', -⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avx hx hp hred
      obtain ⟨fR, hrun, hf, hav⟩ := runR w (by omega) hR' ⟨h₁', h₂', hx'⟩
      exact ⟨fR, (PRun.one ⟨r₀, x, hp, he₀.not_builtin, hred⟩).trans hrun, hf, hav⟩

/-- **The schedule** (module documentation): to the three stores pending
over the comparison's node, `R` still its source; `R`'s value; the
comparison's value; then the assignment's store fired, `I₂`'s, and `I₁`'s
last, each a step, the memory in the end the engine's (`RAC.ap`, all three
made) and the state a form; for operands whose increments commit
nothing (`hc₁`, `hc₂`). -/
theorem sched (hc₁ : S.S₁.mC m = m) (hc₂ : S.S₂.mC m = m) : ∃ f fR,
    Run ⟨L, a⟩ (k₀ S) m (p3 S (cm S (.val (.int S.v) f) (.src S.R))) m ∧
    Run ⟨L, a⟩ (p3 S (cm S (.val (.int S.v) f) (.src S.R))) m (p3 S (cm S (.val (.int S.v) f) (.val (.int S.y) fR))) m ∧
    CStep ⟨L, a⟩ (p3 S (cm S (.val (.int S.v) f) (.val (.int S.y) fR))) m (p3 S (.val (.int S.z) (f ++ fR))) m ∧
    CStep ⟨L, a⟩ (p3 S (.val (.int S.z) (f ++ fR))) m
      (.pend S.S₁.iP (.pend S.S₂.iP (.val (.int S.z) (f ++ fR)))) (S.mA m) ∧
    CStep ⟨L, a⟩ (.pend S.S₁.iP (.pend S.S₂.iP (.val (.int S.z) (f ++ fR)))) (S.mA m)
      (.pend S.S₁.iP (.val (.int S.z) (f ++ fR))) (S.S₂.mS (S.mA m)) ∧
    CStep ⟨L, a⟩ (.pend S.S₁.iP (.val (.int S.z) (f ++ fR))) (S.S₂.mS (S.mA m))
      (.val (.int S.z) (f ++ fR)) (S.S₁.mS (S.S₂.mS (S.mA m))) ∧
    S.S₁.mS (S.S₂.mS (S.mA m)) = S.ap m .out .out .out ∧
    RAC.F L a m S (.val (.int S.z) (f ++ fR)) (S.S₁.mS (S.S₂.mS (S.mA m))) := by
  -- the reads, each with its increment's store pending, lifted past the arithmetic
  obtain ⟨fp₁, hf₁, r₁⟩ := runRd hS.r₁ hS.m₁ hc₁
  obtain ⟨fp₂, hf₂, r₂⟩ := runRd hS.r₂ hS.m₂ hc₂
  have hapc : ∀ {s₁ s₂ : PSt}, S.apc m s₁ s₂ = m := by
    intro s₁ s₂; unfold RAC.apc cmt; split <;> split <;> simp only [hc₁, hc₂]
  let c₁ : RExpr := .val (.int S.S₁.c) (fp₁ ++ [S.S₁.touch m])
  let c₂ : RExpr := .val (.int S.S₂.c) (fp₂ ++ [S.S₂.touch m])
  have u₁ := PRun.map (fun k => cm S (asn S (ar S k (rn S.S₂ (dn S.S₂ (iN S.S₂))))) (.src S.R))
    (fun h => cs_k0 (cs_k1 (cs_k0 h))) r₁
  have l₁ : PStep ⟨L, a⟩ (cm S (asn S (ar S (.pend S.S₁.iP c₁) (rn S.S₂ (dn S.S₂ (iN S.S₂))))) (.src S.R)) m
      (cm S (asn S (.pend S.S₁.iP (ar S c₁ (rn S.S₂ (dn S.S₂ (iN S.S₂)))))) (.src S.R)) m :=
    cs_k0 (cs_k1 (cs_lift0 rfl))
  have u₂ := PRun.map (fun k => cm S (asn S (.pend S.S₁.iP (ar S c₁ k))) (.src S.R))
    (fun h => cs_k0 (cs_k1 (cs_p (cs_k1 h)))) r₂
  have l₂ : PStep ⟨L, a⟩ (cm S (asn S (.pend S.S₁.iP (ar S c₁ (.pend S.S₂.iP c₂)))) (.src S.R)) m
      (cm S (asn S (.pend S.S₁.iP (.pend S.S₂.iP (ar S c₁ c₂)))) (.src S.R)) m :=
    cs_k0 (cs_k1 (cs_p (cs_lift1 rfl)))
  -- the arithmetic, under both
  have hnc := noConflict_pair (hS.nc₁₂ (tIn_touch hf₁ m) (tIn_touch hf₂ m)) (hS.nc₂₁ (tIn_touch hf₂ m) (tIn_touch hf₁ m))
  obtain ⟨sg, w, hsw, har⟩ := hS.ar
  have a₁ : PStep ⟨L, a⟩ (cm S (asn S (.pend S.S₁.iP (.pend S.S₂.iP (ar S c₁ c₂)))) (.src S.R)) m
      (cm S (asn S (.pend S.S₁.iP (.pend S.S₂.iP (.val (.int S.v) ((fp₁ ++ [S.S₁.touch m]) ++
        (fp₂ ++ [S.S₂.touch m])))))) (.src S.R)) m :=
    cs_k0 (cs_k1 (cs_p (cs_p (cs_here (.arith hsw hnc har)))))
  -- both lifted past the assignment
  let fB : Footprint := (fp₁ ++ [S.S₁.touch m]) ++ (fp₂ ++ [S.S₂.touch m])
  have l₃ : PStep ⟨L, a⟩ (cm S (asn S (.pend S.S₁.iP (.pend S.S₂.iP (.val (.int S.v) fB)))) (.src S.R)) m
      (cm S (.pend S.S₁.iP (asn S (.pend S.S₂.iP (.val (.int S.v) fB)))) (.src S.R)) m := cs_k0 (cs_lift1 rfl)
  have l₄ : PStep ⟨L, a⟩ (cm S (.pend S.S₁.iP (asn S (.pend S.S₂.iP (.val (.int S.v) fB)))) (.src S.R)) m
      (cm S (.pend S.S₁.iP (.pend S.S₂.iP (asn S (.val (.int S.v) fB)))) (.src S.R)) m := cs_k0 (cs_p (cs_lift1 rfl))
  -- the assignment's store deferred
  have hfB : TW S.W₂ S.Rd fB :=
    TW.append ((tIn_touch hf₁ m).tw (.inl rfl) (.inl rfl)) ((tIn_touch hf₂ m).tw (.inr rfl) (.inr rfl))
  have hwx : ∀ t ∈ fB, t.write = true → t.blk ≠ S.bx := by
    intro t ht hw
    rcases hfB t ht with (e | e) | ⟨-, hw'⟩
    · rw [e]; exact hS.b₁x
    · rw [e]; exact hS.b₂x
    · simp [hw] at hw'
  obtain ⟨st, e, M', hd⟩ := AsgX.defer_exists (rhs := S.B) (ty := S.tyA) (v := S.v) hS.asg hS.cell hwx
  rcases hS.asg.red_node hS.cell (.inr rfl) hd with ⟨he, -⟩ | ⟨he, hm⟩
  · cases he
  rw [he, hm] at hd
  let fA : Footprint := fB ++ [asgTouch S.lhs S.bx S.nx S.sx]
  have d₁ : PStep ⟨L, a⟩ (cm S (.pend S.S₁.iP (.pend S.S₂.iP (asn S (.val (.int S.v) fB)))) (.src S.R)) m
      (cm S (.pend S.S₁.iP (.pend S.S₂.iP (.pend S.aP (.val (.int S.v) fA)))) (.src S.R)) m :=
    cs_k0 (cs_p (cs_p (cs_here hd)))
  -- the three lifted past the comparison
  have l₅ : PStep ⟨L, a⟩ (cm S (.pend S.S₁.iP (.pend S.S₂.iP (.pend S.aP (.val (.int S.v) fA)))) (.src S.R)) m
      (.pend S.S₁.iP (cm S (.pend S.S₂.iP (.pend S.aP (.val (.int S.v) fA))) (.src S.R))) m := cs_lift0 rfl
  have l₆ : PStep ⟨L, a⟩ (.pend S.S₁.iP (cm S (.pend S.S₂.iP (.pend S.aP (.val (.int S.v) fA))) (.src S.R))) m
      (.pend S.S₁.iP (.pend S.S₂.iP (cm S (.pend S.aP (.val (.int S.v) fA)) (.src S.R)))) m := cs_p (cs_lift0 rfl)
  have l₇ : PStep ⟨L, a⟩ (.pend S.S₁.iP (.pend S.S₂.iP (cm S (.pend S.aP (.val (.int S.v) fA)) (.src S.R)))) m
      (p3 S (cm S (.val (.int S.v) fA) (.src S.R))) m := cs_p (cs_p (cs_lift0 rfl))
  have run₁ : PRun ⟨L, a⟩ (k₀ S) m (p3 S (cm S (.val (.int S.v) fA) (.src S.R))) m :=
    (((((((((u₁.tail l₁).trans u₂).tail l₂).tail a₁).tail l₃).tail l₄).tail d₁).tail l₅).tail l₆).tail l₇
  -- `R`, all three pending
  obtain ⟨fR, hrun, hfR, hav⟩ := runR hS (W (.src S.R) + 1) (Nat.lt_succ_self _) (.src (.inl (by simp [hS.rv])))
    ⟨.src, .src, .src⟩
  have run₂ : PRun ⟨L, a⟩ (p3 S (cm S (.val (.int S.v) fA) (.src S.R))) m
      (p3 S (cm S (.val (.int S.v) fA) (.val (.int S.y) fR))) m :=
    PRun.map (fun k => p3 S (cm S (.val (.int S.v) fA) k)) (fun h => cs_p (cs_p (cs_p (cs_k1 h)))) hrun
  -- the comparison under them
  have hTW : TW S.W₃ S.Rd fA := by
    refine TW.append (hfB.mono (fun _ h => .inl h) (fun _ h => h)) ?_
    intro t ht
    simp at ht
    subst ht
    exact .inl (.inr rfl)
  obtain ⟨n₁, n₂⟩ := not_conflict_w₃ hTW hfR (fun t ht => hav.not_w₃ (by simpa [RExpr.touched] using ht))
  have c₃ : PStep ⟨L, a⟩ (p3 S (cm S (.val (.int S.v) fA) (.val (.int S.y) fR))) m
      (p3 S (.val (.int S.z) (fA ++ fR))) m :=
    cs_p (cs_p (cs_p (cs_here (.cmpInt hS.kc (noConflict_pair n₁ n₂)))))
  -- the assignment's store fired first
  have hfa : Red ⟨L, a⟩ (.pend S.aP (.val (.int S.z) (fA ++ fR))) m (.val (.int S.z) (fA ++ fR)) (S.mA m) := by
    obtain ⟨blk, hb, hok⟩ := hS.cell
    have h := Red.pendFire (X := ⟨L, a⟩) (st := S.aP) (e := .val (.int S.z) (fA ++ fR)) (by simpa [asgPend] using hb)
      hok.2.1
    obtain ⟨-, hm⟩ := red_asgPend hS.cell h
    rwa [hm] at h
  -- then `I₂`'s
  have hm₁ : S.Mf (S.mA m) .inn .inn := by
    have := hS.mf (s₁ := .inn) (s₂ := .inn) (sa := .out)
    simpa [RAC.ap, hapc, cnd] using this
  have hf₂' : Red ⟨L, a⟩ (.pend S.S₂.iP (.val (.int S.z) (fA ++ fR))) (S.mA m) (.val (.int S.z) (fA ++ fR))
      (S.S₂.mS (S.mA m)) := by
    obtain ⟨blk, hb, hok, -⟩ := hm₁.r₂.slot (by decide)
    have h := Red.pendFire (X := ⟨L, a⟩) (st := S.S₂.iP) (e := .val (.int S.z) (fA ++ fR))
      (by simpa [ptrIncPend] using hb) hok.2.1
    obtain ⟨-, hm⟩ := red_iP (hm₁.r₂.slot (by decide)) h
    rwa [hm] at h
  -- and `I₁`'s last
  have hm₂ : S.Mf (S.S₂.mS (S.mA m)) .inn .out := by
    have := hS.mf (s₁ := .inn) (s₂ := .out) (sa := .out)
    have e : S.ap m .inn .out .out = S.S₂.mS (S.mA m) := by simp [RAC.ap, hapc, cnd]; exact (hS.c₂x m).symm
    rwa [e] at this
  have hf₁' : Red ⟨L, a⟩ (.pend S.S₁.iP (.val (.int S.z) (fA ++ fR))) (S.S₂.mS (S.mA m)) (.val (.int S.z) (fA ++ fR))
      (S.S₁.mS (S.S₂.mS (S.mA m))) := by
    obtain ⟨blk, hb, hok, -⟩ := hm₂.r₁.slot (by decide)
    have h := Red.pendFire (X := ⟨L, a⟩) (st := S.S₁.iP) (e := .val (.int S.z) (fA ++ fR))
      (by simpa [ptrIncPend] using hb) hok.2.1
    obtain ⟨-, hm⟩ := red_iP (hm₂.r₁.slot (by decide)) h
    rwa [hm] at h
  have f₁ : PStep ⟨L, a⟩ (p3 S (.val (.int S.z) (fA ++ fR))) m
      (.pend S.S₁.iP (.pend S.S₂.iP (.val (.int S.z) (fA ++ fR)))) (S.mA m) := cs_p (cs_p (cs_here hfa))
  have f₂ : PStep ⟨L, a⟩ (.pend S.S₁.iP (.pend S.S₂.iP (.val (.int S.z) (fA ++ fR)))) (S.mA m)
      (.pend S.S₁.iP (.val (.int S.z) (fA ++ fR))) (S.S₂.mS (S.mA m)) := cs_p (cs_here hf₂')
  have f₃ : PStep ⟨L, a⟩ (.pend S.S₁.iP (.val (.int S.z) (fA ++ fR))) (S.S₂.mS (S.mA m))
      (.val (.int S.z) (fA ++ fR)) (S.S₁.mS (S.S₂.mS (S.mA m))) := cs_here hf₁'
  have hap : S.S₁.mS (S.S₂.mS (S.mA m)) = S.ap m .out .out .out := by
    simp only [RAC.ap, hapc, cnd_out]
    rw [hS.c₂x, hS.c₁x, hS.c₁₂]
  obtain ⟨R₁, F₁⟩ := racRun hS run₁ (k₀_F hS)
  obtain ⟨R₂, F₂⟩ := racRun hS run₂ F₁
  obtain ⟨C₃, F₃⟩ := racStep hS F₂ c₃
  obtain ⟨C₄, F₄⟩ := racStep hS F₃ f₁
  obtain ⟨C₅, F₅⟩ := racStep hS F₄ f₂
  obtain ⟨C₆, F₆⟩ := racStep hS F₅ f₃
  exact ⟨fA, fR, R₁, R₂, C₃, C₄, C₅, C₆, hap, F₆⟩

end

/-! ### `*--p` -/

section
variable {L : Linked} {E : EnvSpec} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {s : Slot} {bo : BlockId}

/-- `*--p`, read, `p` a local of pointer type `tP` at slot `s`, moving
from byte 16 to byte 8 of block `bo`, the word there `c`. -/
abbrev rdDec (tP tW : QualType) (l : SrcPos) (s : Slot) (bo : BlockId) (c : Int) : PRd where
  lv := .mk (.var (.local "p")) tP .lvalue l
  pre := true
  inc := false
  sz := 8
  tyI := tP
  catI := .rvalue
  locI := l
  sb := false
  tL := tW
  lL := l
  cst := false
  fe := false
  rp := []
  tC := tW
  catC := .rvalue
  lC := l
  bx := s.b
  al := 8
  q := .blk bo 16 .whole
  q' := .blk bo 8 .whole
  bo := bo
  off := 8
  n := 8
  sg := false
  alR := 8
  c := c

/-- **`*--p` over the words `{1, 4, 9}`, `p` at the 9**: the read, with
the decrement's store deferred, gives 4, the word at the decremented
pointer; the store fired leaves `p`'s slot holding the decremented
pointer, byte 8. -/
theorem predec (hF : Fr L m₀ A Sc M) {tP tW : QualType} {l : SrcPos} (hl : look Sc "p" = some s)
    (hlay : s.lay = .ptr) (hlo : LayOK L A tP .ptr) (hvt : tP.quals.volatile = false) (hv : s.v = .ptr (.blk bo 16 .whole))
    (hbo : bo < m₀.next) (hW : IntsAt M bo 0 8 false 3 (fun j => if j = 0 then 1 else if j = 1 then 4 else 9))
    (htv : tW.quals.volatile = false) (htk : ∃ k, tW.ty = .int k)
    (hacc : accessOf L.target (L.enums A.unit) tW = some (.int 8 false, 8))
    (hvf : volFree ⟨L, A⟩ (rdDec tP tW l s bo 4).Lx = true) :
    ∃ fp, Run ⟨L, A⟩ (rn (rdDec tP tW l s bo 4) (dn (rdDec tP tW l s bo 4) (iN (rdDec tP tW l s bo 4)))) M
        (.pend (ptrIncPend s.b (.blk bo 8 .whole)) (.val (.int 4) fp)) M ∧
      CStep ⟨L, A⟩ (.pend (ptrIncPend s.b (.blk bo 8 .whole)) (.val (.int 4) fp)) M (.val (.int 4) fp)
        (storePtrMem M s.b 0 (.blk bo 8 .whole)) ∧
      ptrCellAt (storePtrMem M s.b 0 (.blk bo 8 .whole)) s.b 0 8 = some (.blk bo 8 .whole) := by
  have g := hF.slot_ge (lookL_mem hl).1
  have hP : (rdDec tP tW l s bo 4).OK L A := {
    var := hF.prdVar hl hlo hvt l
    ne := show bo ≠ s.b by bomega
    vol := hvf
    tvol := htv
    tint := htk
    acc := hacc }
  obtain ⟨-, ⟨blk, hbk, hal, hobj, hsz⟩, hval⟩ := hW
  have hM : (rdDec tP tW l s bo 4).Mf M .pre :=
    hF.prdMf hl hlay rfl rfl hv (by simpa using hval 1 (by decide))
      (PRd.Src.of_addPtr rfl (addPtr_dec (o := 8) (sz := 8) hbk hal hobj (by omega)) rfl rfl)
  obtain ⟨fp, -, hrun⟩ := runRd hP hM (PRd.mC_blk rfl M)
  obtain ⟨b', hb', hok, -⟩ := hM.slot (by decide)
  have hfire := Red.pendFire (X := ⟨L, A⟩) (st := ptrIncPend s.b (.blk bo 8 .whole))
    (e := .val (.int 4) (fp ++ [(rdDec tP tW l s bo 4).touch M])) (by simpa [ptrIncPend] using hb') hok.2.1
  obtain ⟨-, hm⟩ := red_iP (hM.slot (by decide)) hfire
  rw [hm] at hfire
  -- the read's forms (`RRd`), its facts in each memory, give the machine's steps
  let P := rdDec tP tW l s bo 4
  have hst : ∀ {k M₁ k' M₂}, (∃ st, RRd P k st ∧ P.Mf M₁ st) → PStep ⟨L, A⟩ k M₁ k' M₂ →
      ∃ st, RRd P k' st ∧ P.Mf M₂ st := by
    rintro k M₁ k' M₂ ⟨st, h, hM₁⟩ ⟨r₀, x, hp, -, hr⟩
    obtain ⟨st', h', hadv, -⟩ := RRd.step hP 3 h hM₁ hp hr
    cases hadv with
    | same => exact ⟨_, h', hM₁⟩
    | defer => exact ⟨_, h', hM₁.commit (by decide)⟩
    | made => exact ⟨_, h', PRd.Mf.setMem (hM₁.commit (s := .out) (by decide)) hP.ne (fun h => absurd rfl h)⟩
    | fire => exact ⟨_, h', PRd.Mf.setMem (hM₁.out (by decide)) hP.ne (fun h => absurd rfl h)⟩
  obtain ⟨hrun', _, hF', -⟩ := PRun.conv (F := fun k M₁ => ∃ st, RRd P k st ∧ P.Mf M₁ st)
    (fun ⟨_, h, _⟩ _ => h.nc) hst hrun ⟨_, .node (.node (.node (.inr rfl))), hM⟩
  exact ⟨_, hrun', ⟨hF'.nc, cs_here hfire⟩, ptrCellAt_storePtrMem (hM.slot (by decide)).readAt _⟩

end

end VerifiedCC.Logic.VCG.Examples.RdAsgCmpSched
