/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AsgCmpV
import TrackerTheorems.VCG.Examples.NautyConds

/-!
A schedule of `A op R` (`AsgCmpV.lean`) that the engine's forms (`AF`)
must cover: the assignment's store deferred (`Red.defer`), lifted past
the comparison's node (`Red.pendLift`, which needs `.cmp` in
`liftThrough`), `R` evaluated to its value with the store still pending,
the comparison made under the store, and the store fired last
(`Red.pendFire`). Each step is a step of the machine (`CStep`, a
non-builtin redex `Plug`ged back in an expression with no unsequenced
conflict, as `Step.exprStep` makes it: `CStep.step`), and each state
reached is a form (`AF.step`). `sched` is the schedule for an
assignment to an integer variable (`Asg`) and an `R` meeting `ACmp.OK`'s
premises (pure, its loads avoiding the assigned block, `LoadsAvoid`, and
its values agreeing across the store, `ValsAgree`); `run422`:
naugraph.c:422's comparison's right operand (`NautyConds.zero422`, the checked-in
tree's: `0` converted to `unsigned long`) takes at least two steps under
the pending store.
-/

namespace VerifiedCC.Logic.VCG.Examples.AsgCmpSched

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- A redex of the expression `k` (not a builtin) steps in memory `M`,
plugged back. -/
def PStep (X : Ctx) (k : RExpr) (M : Mem) (k' : RExpr) (M' : Mem) : Prop :=
  ∃ r₀ x, Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ M x M'

/-- **A step of the whole expression `k`**: a plugged redex step
(`PStep`) of an expression with no unsequenced conflict, as
`Step.exprStep` makes it (`CStep.step`). -/
def CStep (X : Ctx) (k : RExpr) (M : Mem) (k' : RExpr) (M' : Mem) : Prop :=
  ¬ ExprConflict k ∧ PStep X k M k' M'

/-- **A `CStep` is a step of the machine**, in any continuation. -/
theorem CStep.step {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {k k' : RExpr} {M M' : Mem}
    (h : CStep ⟨L, a⟩ k M k' M') {c : ExprCont} {kc : Cont} {stk : List Frame} :
    Step L E log (.expr k c kc a stk M) none (.expr k' c kc a stk M') := by
  obtain ⟨hnc, r₀, x, hp, hb, hr⟩ := h
  exact .exprStep hnc (by unfold PlugRed; simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hp) hr

section
variable {L : Linked} {a : Act} {m : Mem} {S : ACmp}

/-- The comparison's node over `A`'s value `v` and `R`'s form `kR`, under
`A`'s pending store. -/
abbrev lifted (S : ACmp) (fp : Footprint) (kR : RExpr) : RExpr :=
  .pend S.aP (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.val (.int S.v) fp, kR])

/-- `R` runs from `kR` to `kR'` in `n` steps under `A`'s pending store,
each a step of the whole expression (`CStep`) in the memory before the store,
each state reached a form (`AF`). -/
inductive PendRun (L : Linked) (a : Act) (m : Mem) (S : ACmp) (fp : Footprint) : RExpr → RExpr → Nat → Prop
  | refl {kR} : PendRun L a m S fp kR kR 0
  | step {kR kR₁ kR₂ n} : CStep ⟨L, a⟩ (lifted S fp kR) m (lifted S fp kR₁) m → AF L a m S (lifted S fp kR₁) m →
      PendRun L a m S fp kR₁ kR₂ n → PendRun L a m S fp kR kR₂ (n + 1)

theorem afStep (hS : S.OK L a m) {k k' : RExpr} {M M' : Mem} (h : AF L a m S k M)
    (hs : PStep ⟨L, a⟩ k M k' M') : AF L a m S k' M' := by
  obtain ⟨r₀, x, hp, -, hr⟩ := hs; exact (h.step hS hp hr).1

/-- **`R` runs to its value under the pending store**, taking at least one
step when its form is not a value. -/
theorem runR (hS : S.OK L a m) {fp : Footprint} (hf : WAt S.bx fp) :
    ∀ (w : Nat) {kR : RExpr}, W kR < w → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      ∃ fR n, PendRun L a m S fp kR (.val (.int S.y) fR) n ∧ PE ⟨L, a⟩ m S.R (.val (.int S.y) fR) ∧
        TAvoid S.bx (.val (.int S.y) fR) ∧ (kR.done = none → 0 < n)
  | 0, _, hw, _, _ => absurd hw (Nat.not_lt_zero _)
  | w + 1, kR, hw, hR, ht => by
    cases hd : kR.done with
    | some f =>
      obtain ⟨rfl, -⟩ := hS.r_done hR hd
      exact ⟨f, 0, .refl, hR, ht, fun h => by simp at h⟩
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hR hd
      obtain ⟨-, hR', ht', hw'⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR ht hp hred
      have hs : PStep ⟨L, a⟩ (lifted S fp kR) m (lifted S fp r') m :=
        ⟨r₀, x, .pend (.kid (i := 1) rfl hp), he₀.not_builtin, hred⟩
      obtain ⟨fR, n, hrun, hRv, htv, -⟩ := runR hS hf w (by omega) hR' ht'
      exact ⟨fR, n + 1, .step ⟨(AF.lift hf hR ht).nc, hs⟩ (afStep hS (.lift hf hR ht) hs) hrun, hRv, htv,
        fun _ => by omega⟩

/-- The assignment's node, its operands evaluated, has a step that defers
its store (`Red.defer`). -/
theorem Asg.defer_exists {X : Ctx} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : Asg X m lhs rhs b n s al v) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl) (hr : PE X m rhs kr)
    (hdl : kl.done.isSome) (hdr : kr.done.isSome) :
    ∃ st e m', Red X (.op (.assign lhs rhs) ty [kl, kr]) m (.pend st e) m' := by
  have hv := h.val
  have hc := h.cell
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h.var
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨x, f₂, hx, hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  rw [hv] at hx; cases hx
  have hst : Red X (.op (.assign (.mk (.var r) t .lvalue l) rhs) ty [.loc (.blk b 0 .whole) [], .val (.int v) f₂]) m
      (.val (.int v) _) (storeMem m b n v) :=
    .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
      (noConflict_reads (by simp [reads_nil, hf])) (store_cell hc v) (not_writeClash_reads (by simpa using hf) _)
  obtain ⟨blk, hbk, -⟩ := hc
  have hbk₂ : (storeMem m b n v).blocks b = some (Mem.setBytes blk 0 ((bytesOfInt n v).map AByte.int)) := by
    simp [storeMem, hbk, Mem.update]
  exact ⟨_, _, _, .defer rfl (fun c => by simp [Ast.Expr.ty, htk]) hst (by simp; rfl) rfl hbk hbk₂ rfl⟩

/-- **The schedule**: from the comparison's node over the assignment's
node (its operands evaluated) and `R`'s source, the store is deferred,
lifted past the comparison, `R` runs to its value (at least one step)
with the store pending, the comparison is made under the store, and the
store is fired (`Red.pendFire` at the variable's cell, not `AsgOK`'s
`xpend`), to the comparison's value in the memory after the store
(`storeMem`); every state a form. -/
theorem sched (hS : S.OK L a m) {n : Nat} {s : Bool} {al : Nat} (ha : Asg ⟨L, a⟩ m S.lhs S.rhs S.bx n s al S.v)
    (hP : S.aP = asgPend S.bx n S.v) {kl kr : RExpr} (hl : PE ⟨L, a⟩ m S.lhs kl) (hr : PE ⟨L, a⟩ m S.rhs kr) (hdl : kl.done.isSome)
    (hdr : kr.done.isSome) :
    ∃ fp fR nR,
      CStep ⟨L, a⟩ (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.op (.assign S.lhs S.rhs) S.tyA [kl, kr], .src S.R]) m
        (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.pend S.aP (.val (.int S.v) fp), .src S.R]) m ∧
      AF L a m S (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.pend S.aP (.val (.int S.v) fp), .src S.R]) m ∧
      CStep ⟨L, a⟩ (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.pend S.aP (.val (.int S.v) fp), .src S.R]) m
        (lifted S fp (.src S.R)) m ∧
      AF L a m S (lifted S fp (.src S.R)) m ∧
      PendRun L a m S fp (.src S.R) (.val (.int S.y) fR) nR ∧ 0 < nR ∧
      CStep ⟨L, a⟩ (lifted S fp (.val (.int S.y) fR)) m (.pend S.aP (.val (.int S.z) (fp ++ fR))) m ∧
      AF L a m S (.pend S.aP (.val (.int S.z) (fp ++ fR))) m ∧
      CStep ⟨L, a⟩ (.pend S.aP (.val (.int S.z) (fp ++ fR))) m (.val (.int S.z) (fp ++ fR))
        (storeMem m S.bx n S.v) ∧
      AF L a m S (.val (.int S.z) (fp ++ fR)) (storeMem m S.bx n S.v) := by
  have hgR : Good ⟨L, a⟩ m S.R := .inl (by simp [hS.rv])
  have h₀ : AF L a m S (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.op (.assign S.lhs S.rhs) S.tyA [kl, kr], .src S.R])
      m := .node (.node hl hr) (.src hgR) TAvoid.src
  -- the store deferred
  obtain ⟨st, e, m', hdef⟩ := Asg.defer_exists (ty := S.tyA) ha hl hr hdl hdr
  obtain ⟨fp, -, he, -⟩ | ⟨fp, hf, he, hm⟩ := hS.asg.rnode hl hr hdef
  · cases he
  rw [he, hm] at hdef
  have p₁ : PStep ⟨L, a⟩ (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.op (.assign S.lhs S.rhs) S.tyA [kl, kr], .src S.R])
      m (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.pend S.aP (.val (.int S.v) fp), .src S.R]) m :=
    ⟨_, _, .kid (i := 0) rfl .here, rfl, hdef⟩
  have s₁ : CStep ⟨L, a⟩ _ m _ m := ⟨h₀.nc, p₁⟩
  have h₁ := afStep hS h₀ p₁
  -- lifted past the comparison
  have s₂ : CStep ⟨L, a⟩ (.op (.cmp S.o S.kc S.A S.R S.fe') S.ty [.pend S.aP (.val (.int S.v) fp), .src S.R]) m
      (lifted S fp (.src S.R)) m :=
    ⟨h₁.nc, _, _, .here, rfl, Red.pendLift (n := .cmp S.o S.kc S.A S.R S.fe') (ty := S.ty)
      (kids := [.pend S.aP (.val (.int S.v) fp), .src S.R]) (i := 0) rfl rfl⟩
  have h₂ := afStep hS h₁ s₂.2
  -- `R` under the pending store
  obtain ⟨fR, nR, hrun, hRv, htv, hpos⟩ := runR hS hf (W (.src S.R) + 1) (Nat.lt_succ_self _) (.src hgR) TAvoid.src
  -- the comparison under the store
  obtain ⟨c₁, c₂⟩ := hRv.not_conflict htv hf
  have s₃ : CStep ⟨L, a⟩ (lifted S fp (.val (.int S.y) fR)) m (.pend S.aP (.val (.int S.z) (fp ++ fR))) m :=
    ⟨(AF.lift hf hRv htv).nc, _, _, .pend .here, rfl, .cmpInt hS.kc (noConflict_pair c₂ c₁)⟩
  have h₃ := afStep hS (.lift hf hRv htv) s₃.2
  -- the store fired (`Red.pendFire` at the variable's cell)
  have hfire : Red ⟨L, a⟩ (.pend S.aP (.val (.int S.z) (fp ++ fR))) m (.val (.int S.z) (fp ++ fR))
      (storeMem m S.bx n S.v) := by
    rw [hP]
    obtain ⟨blk, hb, hok⟩ := ha.cell
    have h := Red.pendFire (X := ⟨L, a⟩) (st := asgPend S.bx n S.v) (e := .val (.int S.z) (fp ++ fR))
      (by simpa [asgPend] using hb) hok.2.1
    obtain ⟨-, hm⟩ := VCG.Asg.red_pendE ha h
    rwa [hm] at h
  have s₄ : CStep ⟨L, a⟩ (.pend S.aP (.val (.int S.z) (fp ++ fR))) m (.val (.int S.z) (fp ++ fR))
      (storeMem m S.bx n S.v) :=
    ⟨h₃.nc, _, _, .here, rfl, hfire⟩
  exact ⟨fp, fR, nR, s₁, h₁, s₂, h₂, hrun, hpos rfl, s₃, h₃, s₄, afStep hS h₃ s₄.2⟩

/-- **naugraph.c:422's `R` under the pending store** (`zero422`): its
source unfolds to the conversion's node, which is no value, and runs on
to its value: at least two steps, the store pending throughout. -/
theorem run422 (hS : S.OK L a m) (hR0 : S.R = NautyConds.zero422) {fp : Footprint} (hf : WAt S.bx fp) :
    ∃ fR n, PendRun L a m S fp (.src S.R) (.val (.int S.y) fR) n ∧ 2 ≤ n := by
  have hgR : Good ⟨L, a⟩ m S.R := .inl (by simp [hS.rv])
  have hu : Red ⟨L, a⟩ (.src S.R) m (.op (.conv .usualArith (.mk (.intConst 0) NautyConds.tI .rvalue
      (NautyConds.ng 422 51 12087)) false false []) NautyConds.tUL
      [.src (.mk (.intConst 0) NautyConds.tI .rvalue (NautyConds.ng 422 51 12087))]) m := by
    rw [hR0]; unfold NautyConds.zero422; exact Red.unfold (es := [_]) rfl
  obtain ⟨-, hR', ht', -⟩ := PE.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR (.src hgR) TAvoid.src .here hu
  have hs : PStep ⟨L, a⟩ (lifted S fp (.src S.R)) m (lifted S fp _) m :=
    ⟨_, _, .pend (.kid (i := 1) rfl .here), rfl, hu⟩
  obtain ⟨fR, n, hrun, -, -, hpos⟩ := runR hS hf _ (Nat.lt_succ_self _) hR' ht'
  exact ⟨fR, n + 1, .step ⟨(AF.lift hf (.src hgR) TAvoid.src).nc, hs⟩
    (afStep hS (.lift hf (.src hgR) TAvoid.src) hs) hrun, by have := hpos rfl; omega⟩

end

end VerifiedCC.Logic.VCG.Examples.AsgCmpSched
