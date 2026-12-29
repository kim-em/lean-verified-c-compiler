/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallNest

/-!
# `(x = f(..)) op B` under a wrapper

* `OpReach.asgCallCmp`: `(x = f(..)) op B` is an operand (`OpReach`) under any wrapper with no
  pending store, `f` with an open specification returning an integer `z`, `x` an integer
  variable (`AsgVar`, at the call and at every return memory), `op` a comparison and `B` a pure
  operand. Its value compares `z` with `B`'s value `y`. The store of `z` to `x` is a pending
  store (`Red.defer`, C17 6.5.16p3: the side effect is sequenced after the value computation of
  the operands only), so it is still pending at the end (`ps = [asgPend bx n z]`, memory the
  return memory `Mr`) or made (`ps = []`, `PendsFired [asgPend bx n z] Mr M'`).
  `asgPend_fired`: the store's memory is `storeMem Mr bx n z`, and `x` reads back as
  `wrapInt sg n z` there.
* `reach_acEnter` (before the call, `ACPre`) and `reach_acPost` (after it, `ACF`): the two phases.
  After the return, the run may evaluate `B`, make the assignment (which leaves its store
  pending, `Red.defer`), fire the store (`Red.pendFire`) and lift it over the wrapper's frames
  (`Wrap.frame_red`), in any order the semantics allows.
* `OpReach.asgPureCmp`: `(x = R) op B`, `R` pure, the same with no call (`AKF.asrc`, the
  assignment still a source, and `ARV`, its right operand partly evaluated). In `(x = 1) >= y` the
  store may lift out of the comparison and fire before `y` is read.
* `OpReach.orChain`, `OpReach.andChain`: left-nested chains of `||` and `&&` (`orChain`,
  `andChain`) whose operands may each make a call and leave a store pending, operand `i` run
  from a memory where the caller's invariant `Inv i` holds, `Inv (i + 1)` given back by its
  deciding result once its stores fire (`PendsFired.append`).
* Over the frame (`FrB`): `FrB.asgVar` (an integer slot's variable is an assignment target),
  `reach_vcg_andP`, `reach_vcg_orP`, the twins of `reach_vcg_andG`/
  `reach_vcg_orG` for operands that may leave stores pending, each into a slot of a frame whose
  entry memory is above every protected block (`PendsFr`). Such a store is live and unprotected
  (`PendsFr.live`), and so are the stores the result leaves pending (`PendsLive.perm_after`,
  `PendsOut.perm_after`), so the result is an operand of `reach_andG`/`reach_orG` in turn.

The comparison's value compares `z` itself, not `x`'s value after the store: `Red.assign`
returns the right operand's value. C17 6.5.16p3 says the value of an assignment is that of the
left operand after the assignment, which is `z` converted to `x`'s type; the shape covered
here has the call as the assignment's right operand directly, and the frontend inserts a
conversion node there whenever the types of `x` and `f`'s result differ, so a shape with a
narrowing conversion (`char c; (c = f()) op k`, `f` returning `int`) has a `conv` node between
the assignment and the call and is not this shape (`ConvEx.conv_inserted` in
`Examples/CallNest.lean`).

## Limits

Only the left form `(x = f(..)) op B` is covered: `B op (x = f(..))` is not.

`B` is pure (`PE`, so it has no call and no assignment). Its value `y` is that at the call's
memory `m₀` (`pureVal`), its loads avoid `x`'s cell (`LoadsAvoid`; without it
`(x = f()) >= x` reads `x` unsequenced with the store, and the comparison has no step), and its
values are the same in the return memory and after the store (`ValsAgree`, as `B` may be
evaluated before the call, after it, or after the store).

The comparison's operator is any integer comparison (`cmpIsInt`); `x = f(..)` under another
operator (`(x = f(..)) + 1`) is not covered.

Chains: `OpReach.orChain`/`OpReach.andChain` take an invariant per position (`Inv i`), which
the caller builds from the previous operand's result; their result (`OrCR`, `AndCR`) says which
operand gave the deciding value only through that operand's `Inv i` (that the operands before
it gave `0`, resp. nonzero, is what the caller's `Inv i` records, not a clause of `OrCR`). A
call's facts after an earlier call: `CallOK.transport` moves them from the first call's memory
(the callee and arguments the same); the callee's precondition is taken as an argument part and
a memory part depending only on the blocks below the frame's entry memory (`MemBelow`,
`MemBelow.after`).

naugraph.c:206-208 is `fix206G` in `Examples/CallNest.lean` (`fix206Next` its frontend shape); its `D1`, nauty's
`(split1 = hint, ISELEMENT(active,split1))`, a comma with an assignment, is an operand by
`OpReach.asgComma` (`CallComma.lean`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Pending frames over any term -/

theorem Wrap.pm_free : ∀ {w : Wrap}, w.PendFree → w.pm = 0
  | [], _ => rfl
  | f :: w, h => by
    have := Wrap.pm_free h.tail
    cases f with
    | pend st => exact absurd rfl (h.head st)
    | _ => simpa [Wrap.pm] using this

theorem Wrap.PendIn.nil_inv {w V : Wrap} (h : Wrap.PendIn w [] V) : V = w := by
  generalize hps : ([] : List PendStore) = ps at h
  induction h with
  | nil => rfl
  | pend st _ _ => cases hps
  | lift f _ _ ih => rw [ih hps]

theorem Wrap.PendIn.pm_one {w V : Wrap} {st : PendStore} (h : Wrap.PendIn w [st] V) (hw : w.PendFree) :
    V.pm ≤ w.length + 1 := by
  generalize hps : [st] = ps at h
  induction h with
  | nil => cases hps
  | pend st' h' _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps
    rw [h'.nil_inv]; simp [Wrap.pm, Wrap.pm_free hw]
  | lift f hf h' ih =>
    have := ih hw.tail hps
    cases f with
    | pend st'' => exact absurd rfl (hw.head st'')
    | _ => simp [Wrap.pm]; omega

/-- No conflict is added by a wrapper with pending frames: its nodes have one kid. -/
theorem Wrap.not_conflict_any (V : Wrap) {r : RExpr} (h : ¬ ExprConflict r) : ¬ ExprConflict (V.plug r) := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  rcases V.plug_split hp with ⟨V₁, g, V₂, -, he, -⟩ | ⟨r'', hp', -⟩
  · cases g <;> simp only [WFrame.fill] at he <;> cases he <;>
      (obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
       rw [List.getElem?_eq_some_iff] at hi hj
       obtain ⟨hi, -⟩ := hi; obtain ⟨hj, -⟩ := hj
       simp at hi hj; omega)
  · exact h ⟨n, ty, kids, _, _, hp', hc⟩

/-- The frame positions of a wrapper with live pending frames are inert. -/
theorem pendsIn_inert {L : Linked} {a : Act} {w : Wrap} (hwf : w.PendFree) {r : RExpr} (hd : r.done = none)
    {M : Mem} {V : Wrap} {ps : List PendStore} (hP : Wrap.PendIn w ps V) (hlv : PendsLive ps M) {V₁ : Wrap}
    {h : WFrame} {V₂ : Wrap} (he : V = V₁ ++ h :: V₂) : Inert L a M (h.fill (V₁.plug r)) := by
  by_cases hh : h.NoPend
  · exact WFrame.inert_fill hh (Wrap.plug_done V₁ hd)
  · obtain ⟨st, rfl⟩ : ∃ st, h = .pend st := by simpa [WFrame.NoPend] using hh
    subst he
    obtain ⟨i, hi, -⟩ := Wrap.PendIn.fire V₁ hwf hP
    obtain ⟨blk, hb, ha⟩ := hlv st (List.mem_of_getElem? hi)
    exact inert_pend hb ha

/-- **A step at a frame of a wrapper with pending frames**, over a term not done: a pending
store lifted over a frame that lets it, or fired. -/
theorem Wrap.frame_red {X : Ctx} {w : Wrap} (hwf : w.PendFree) {r : RExpr} (hd : r.done = none) (hn : NotPend r)
    {V : Wrap} {ps : List PendStore} (hP : Wrap.PendIn w ps V) {V₁ : Wrap} {h : WFrame} {V₂ : Wrap}
    (he : V = V₁ ++ h :: V₂) {x : RExpr} {M M' : Mem} (hr : Red X (h.fill (V₁.plug r)) M x M') :
    (∃ V', Wrap.PendIn w ps V' ∧ V'.pm < V.pm ∧ V₂.plug x = V'.plug r ∧ M' = M) ∨
    (∃ i st blk V', ps[i]? = some st ∧ M.blocks st.blk = some blk ∧ blk.alive ∧
      Wrap.PendIn w (ps.eraseIdx i) V' ∧ V'.pm < V.pm ∧ V₂.plug x = V'.plug r ∧
      M' = M.update st.blk (Mem.setBytes blk st.off st.bytes)) := by
  subst he
  by_cases hh : h.NoPend
  · rcases List.eq_nil_or_concat V₁ with rfl | ⟨V₀, h₀, rfl⟩
    · exact (WFrame.red_fill hh hd hn hr).elim
    · rw [List.concat_eq_append] at hP hr ⊢
      rw [Wrap.plug_append] at hr
      by_cases hh₀ : h₀.NoPend
      · exact (WFrame.red_fill hh (WFrame.fill_done _ _) (WFrame.fill_notPend hh₀ _) hr).elim
      · obtain ⟨st, rfl⟩ : ∃ st, h₀ = .pend st := by simpa [WFrame.NoPend] using hh₀
        obtain ⟨hl, rfl, rfl⟩ := WFrame.red_fill_pend hh hr
        refine .inl ⟨V₀ ++ h :: .pend st :: V₂, Wrap.PendIn.liftOver hl hh V₀ hwf (by simpa using hP), ?_, ?_, rfl⟩
        · have := Wrap.pm_lift hh st V₂ V₀
          simpa using this
        · rw [Wrap.plug_append]; rfl
  · obtain ⟨st, rfl⟩ : ∃ st, h = .pend st := by simpa [WFrame.NoPend] using hh
    simp only [WFrame.fill] at hr
    cases hr with
    | pendFire hb ha =>
      obtain ⟨i, hi, hP'⟩ := Wrap.PendIn.fire V₁ hwf hP
      exact .inr ⟨i, st, _, V₁ ++ V₂, hi, hb, ha, hP', Wrap.pm_fire V₁ st V₂, (Wrap.plug_append _ _ _).symm, rfl⟩

/-! ### The assignment's store, made or deferred, with its footprint -/

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat} {v : Int}

/-- **The steps of the node** (`AsgVar.red_node`), with the footprint of the value: reads,
and the write of `b`. -/
theorem AsgVar.red_node_wat (h : AsgVar X m lhs b n s al) {ty : QualType} {kl kr : RExpr} (hl : PE X m lhs kl)
    (hr : RhsV v kr) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) m r' m') :
    (∃ fp, WAt b fp ∧ r' = .val (.int v) fp ∧ m' = storeMem m b n v) ∨
      (∃ fp, WAt b fp ∧ r' = .pend (asgPend b n v) (.val (.int v) fp) ∧ m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, hl', hd⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', wat_of_last hl' rfl hd, rfl, rfl⟩
  | .pend st e, hred =>
    have hred' := hred
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast =>
      obtain ⟨-, -, hl', hd⟩ := h.red_val hl hr hin
      rcases h.red_node hl hr hred' with ⟨fp, he, -⟩ | ⟨fp, he, hm⟩
      · cases he
      · have hfp : fp₀ = fp := by injection he with _ h2; injection h2
        subst hfp
        exact .inr ⟨fp₀, wat_of_last hl' rfl hd, he, hm⟩
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact absurd hl PE.not_pend
      | 1, hk => simp at hk; exact (hr.1 _ _ hk).elim
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .op _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- The firing of the assignment's pending store is the store into the cell. -/
theorem asgPend_update {blk : Block} (hb : m.blocks b = some blk) :
    m.update (asgPend b n v).blk (Mem.setBytes blk (asgPend b n v).off (asgPend b n v).bytes) = storeMem m b n v := by
  simp [storeMem, hb, asgPend]

/-- **The deferred store, once fired, is the store of `v`**, and the cell then reads back
`wrapInt s n v` (`cellVal_storeMem'`), `v` itself when it is representable. -/
theorem asgPend_fired {M M' : Mem} (hp : PendsFired [asgPend b n v] M M') (hc : CellAt M b n al) :
    M' = storeMem M b n v ∧ cellVal M' b n s al = some (wrapInt s n v) := by
  have : M' = storeMem M b n v := by
    cases hp with
    | fire i st hi hb _ hp' =>
      match i, hi with
      | 0, hi =>
        simp at hi; subst hi
        rw [← asgPend_update (b := b) (n := n) (v := v) hb]; simpa using hp'.nil_eq
  exact ⟨this, this ▸ cellVal_storeMem' hc v⟩

/-- The readback, for a representable value. -/
theorem asgPend_fired_eq {M M' : Mem} (hp : PendsFired [asgPend b n v] M M') (hc : CellAt M b n al)
    (hw : wrapInt s n v = v) : cellVal M' b n s al = some v := by
  rw [← hw]; exact (asgPend_fired hp hc).2

end

theorem rhsV_val {z : Int} {fp : Footprint} (hf : Reads fp) : RhsV z (.val (.int z) fp) :=
  ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩

theorem Wrap.PendIn.mem_pend {w V : Wrap} {st : PendStore} {ps : List PendStore} (h : Wrap.PendIn w (st :: ps) V) :
    WFrame.pend st ∈ V := by
  generalize hq : st :: ps = qs at h
  induction h with
  | nil => cases hq
  | pend st' _ _ => obtain ⟨rfl, rfl⟩ := List.cons.inj hq; simp
  | lift f _ _ ih => exact List.mem_cons_of_mem _ (ih hq)

/-! ### After the return: the forms -/

/-- The syntax and numbers of `(x = f(..)) op B` after the call returned `z`: `lhs` is `x`
(cell `bx`, `n` bytes), `rhs` the call (a label here), `A` the assignment (a label), `y`
`B`'s value. -/
structure ACallCmp where
  lhs : Ast.Expr
  rhs : Ast.Expr
  ty : QualType
  o : CmpOp
  kc : CmpKind
  A : Ast.Expr
  B : Ast.Expr
  fe : Bool
  tyc : QualType
  bx : Nat
  n : Nat
  sg : Bool
  al : Nat
  z : Int
  y : Int

namespace ACallCmp
variable (S : ACallCmp)
/-- The deferred store of `z`. -/
abbrev st : PendStore := asgPend S.bx S.n S.z
/-- The comparison node. -/
abbrev nd : ExprNode := .cmp S.o S.kc S.A S.B S.fe
/-- The memory after the store. -/
abbrev mS (M : Mem) : Mem := storeMem M S.bx S.n S.z
/-- The comparison's value. -/
abbrev r : Int := cmpRes S.o S.z S.y
end ACallCmp

/-- **What the steps after the return need**, in the return memory `Mr`. -/
structure ACallCmp.OK (L : Linked) (a : Act) (m₀ Mr : Mem) (S : ACallCmp) : Prop where
  kc : cmpIsInt S.kc
  lv : AsgVar ⟨L, a⟩ Mr S.lhs S.bx S.n S.sg S.al
  yv : pureVal ⟨L, a⟩ m₀ S.B = some S.y
  av : LoadsAvoid ⟨L, a⟩ m₀ S.bx S.B
  agR : ∀ e₀, Sub e₀ S.B → ValsAgree ⟨L, a⟩ Mr m₀ e₀
  agF : ∀ e₀, Sub e₀ S.B → ValsAgree ⟨L, a⟩ (S.mS Mr) m₀ e₀

/-- **The assignment's right operand, its value `z`**: the call's value, or a pure operand of
value `z` partly evaluated. -/
def ARV (L : Linked) (a : Act) (M : Mem) (S : ACallCmp) (kr : RExpr) : Prop :=
  (∃ fp, kr = .val (.int S.z) fp ∧ Reads fp) ∨ (PE ⟨L, a⟩ M S.rhs kr ∧ pureVal ⟨L, a⟩ M S.rhs = some S.z)

theorem ARV.rhsV {L : Linked} {a : Act} {M : Mem} {S : ACallCmp} {kr : RExpr} (h : ARV L a M S kr) :
    RhsV S.z kr := by
  rcases h with ⟨fp, rfl, hf⟩ | ⟨hpe, hv⟩
  · exact rhsV_val hf
  · refine ⟨fun st e he => PE.not_pend (he ▸ hpe), fun f hd => ?_⟩
    obtain ⟨v, f', hv', hf, rfl⟩ := hpe.done_val (by simp [hd]) (by simp [hv])
    rw [hv] at hv'; cases hv'
    simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem ARV.reads {L : Linked} {a : Act} {M : Mem} {S : ACallCmp} {kr : RExpr} (h : ARV L a M S kr) :
    Reads kr.touched := by
  rcases h with ⟨fp, rfl, hf⟩ | ⟨hpe, -⟩
  · simpa [RExpr.touched] using hf
  · exact hpe.reads

section
variable (L : Linked) (a : Act) (m₀ Mr : Mem) (S : ACallCmp) (V : Wrap)

/-- **The assignment after the return**, with the wrapper `V'` it leaves: the node (`x` partly
evaluated), the pending store over the value, the value with the store lifted out into `V'`,
or the value with the store made. -/
inductive AKF : Wrap → RExpr → Mem → Prop
  | asrc {cA lA} : S.A = .mk (.assign S.lhs S.rhs) S.ty cA lA → Good ⟨L, a⟩ Mr S.rhs →
      pureVal ⟨L, a⟩ Mr S.rhs = some S.z → AKF V (.src S.A) Mr
  | node {kl kr} : PE ⟨L, a⟩ Mr S.lhs kl → ARV L a Mr S kr →
      AKF V (.op (.assign S.lhs S.rhs) S.ty [kl, kr]) Mr
  | pend {fp} : WAt S.bx fp → AKF V (.pend S.st (.val (.int S.z) fp)) Mr
  | lift {V' fp} : Wrap.PendIn V [S.st] V' → WAt S.bx fp → AKF V' (.val (.int S.z) fp) Mr
  | fired {fp} : WAt S.bx fp → AKF V (.val (.int S.z) fp) (S.mS Mr)

/-- **The comparison after the return**: the assignment's form and `B` partly evaluated. -/
def ACF (V' : Wrap) (k : RExpr) (M : Mem) : Prop :=
  ∃ kA kb, k = .op S.nd S.tyc [kA, kb] ∧ AKF L a Mr S V V' kA M ∧ PE ⟨L, a⟩ m₀ S.B kb ∧ TAvoid S.bx kb

end

/-- The work left in the assignment's form. -/
def akW (N : Nat) (V' : Wrap) : RExpr → Nat
  | .src (.mk (.assign l r) _ _ _) => μ (.src l) + μ (.src r) + 2 * N + 2
  | .op _ _ [kl, kr] => μ kl + μ kr + 2 * N + 1
  | .pend _ _ => 2 * N
  | _ => V'.pm

/-- The work left. -/
def acW (N : Nat) (V' : Wrap) : RExpr → Nat
  | .op _ _ [kA, kb] => W kb + akW N V' kA
  | _ => 0

section
variable {L : Linked} {a : Act} {m₀ Mr : Mem} {S : ACallCmp} {V : Wrap}

theorem AKF.inM {V' : Wrap} {k : RExpr} {M : Mem} (h : AKF L a Mr S V V' k M) : M = Mr ∨ M = S.mS Mr := by
  cases h <;> simp

theorem AKF.wat {V' : Wrap} {k : RExpr} {M : Mem} (h : AKF L a Mr S V V' k M) : WAt S.bx k.touched := by
  cases h with
  | asrc => intro t ht; simp [RExpr.touched] at ht
  | node hl hf =>
    simpa [RExpr.touched, touchedList] using wat_append (bx := S.bx) (wat_reads hl.reads) (wat_reads hf.reads)
  | pend hf | lift _ hf | fired hf => simpa [RExpr.touched] using hf

theorem AKF.nc {V' : Wrap} {k : RExpr} {M : Mem} (h : AKF L a Mr S V V' k M) : ¬ ExprConflict k := by
  cases h with
  | asrc => exact not_exprConflict_src
  | node hl hf => exact not_exprConflict_of_reads (by
      simpa [RExpr.touched, touchedList] using reads_append hl.reads hf.reads)
  | pend => exact not_exprConflict_pend
  | lift | fired => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

variable (hS : S.OK L a m₀ Mr)
include hS

theorem ACallCmp.OK.ag {M : Mem} (hM : M = Mr ∨ M = S.mS Mr) : ∀ e₀, Sub e₀ S.B → ValsAgree ⟨L, a⟩ M m₀ e₀ := by
  rcases hM with rfl | rfl
  · exact hS.agR
  · exact hS.agF

/-- The value of `B`, once done. -/
theorem ACallCmp.OK.r_done {kb : RExpr} (hb : PE ⟨L, a⟩ m₀ S.B kb) {fp : Footprint} (hd : kb.done = some fp) :
    kb = .val (.int S.y) fp ∧ Reads fp := by
  obtain ⟨v, f, hv, hf, rfl⟩ := hb.done_val (by simp [hd]) (by simp [hS.yv])
  rw [hS.yv] at hv; cases hv
  simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

/-- The stores the wrapper holds: none, or the assignment's, live and unprotected. -/
theorem AKF.pendIn {K : BlockId → Prop} (hkx : ¬ K S.bx) {V' : Wrap} {k : RExpr} {M : Mem}
    (h : AKF L a Mr S V V' k M) :
    ∃ ps, Wrap.PendIn V ps V' ∧ PendsLive ps M ∧ PendsOut K ps ∧ (ps = [] ∨ ps = [S.st]) := by
  cases h with
  | lift hP _ =>
    obtain ⟨blk, hb, hok⟩ := hS.lv.cell
    refine ⟨_, hP, fun st hm => ?_, fun st hm => ?_, .inr rfl⟩
    · simp at hm; subst hm; exact ⟨blk, by simpa [asgPend] using hb, hok.2.1⟩
    · simp at hm; subst hm; exact hkx
  | _ => exact ⟨[], .nil _, by simp [PendsLive], by simp [PendsOut], .inl rfl⟩

theorem ACF.inert_node {V' : Wrap} {kA kb : RExpr} {M : Mem} (hA : AKF L a Mr S V V' kA M)
    (hb : PE ⟨L, a⟩ m₀ S.B kb) (hta : TAvoid S.bx kb) : Inert L a M (.op S.nd S.tyc [kA, kb]) :=
  inert_cmpV hS.kc fun f₁ f₂ hd₁ hd₂ => by
    have hw := hA.wat
    cases hA with
    | asrc | node | pend => simp [RExpr.done] at hd₁
    | lift _ hf | fired hf =>
      simp [RExpr.done] at hd₁; subst hd₁
      obtain ⟨h₁, h₂⟩ := hb.not_conflict hta hf
      obtain ⟨rfl, -⟩ := hS.r_done hb hd₂
      exact ⟨_, _, rfl, rfl, noConflict_pair h₂ h₁⟩

omit hS in
theorem ACF.nc {V' : Wrap} {k : RExpr} {M : Mem} (h : ACF L a m₀ Mr S V V' k M) : ¬ ExprConflict k := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  obtain ⟨h₁, h₂⟩ := hb.not_conflict hta hA.wat
  exact not_exprConflict_two hA.nc hb.not_exprConflict (not_kidsConflict_pair h₂ h₁)

theorem ACF.inert {V' : Wrap} {k r₀ x k' : RExpr} {M : Mem} (h : ACF L a m₀ Mr S V V' k M)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  have hag := hS.ag hA.inM
  rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
  · exact ACF.inert_node hS hA hb hta
  · cases hA with
    | asrc hA =>
      obtain ⟨rfl, -⟩ := plug_src hp'
      exact inert_src (by rw [hA]; intros; simp)
    | node hl hf =>
      rcases plug_pair hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩ | ⟨_, hp'', -⟩
      · exact hS.lv.inert_node hl hf.rhsV
      · obtain ⟨_, he₀, -⟩ := plug_PE hp'' hl; exact he₀.inert
      · rcases hf with ⟨_, rfl, -⟩ | ⟨hpe, -⟩
        · obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
        · obtain ⟨_, he₀, -⟩ := plug_PE hp'' hpe; exact he₀.inert
    | pend =>
      cases hp' with
      | here => exact hS.lv.asg.inert_pend
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
    | lift | fired => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  · exact hb.inert_agree hag hp'

theorem ACF.inertRet {V' : Wrap} {k r₀ x k' : RExpr} {M : Mem} (h : ACF L a m₀ Mr S V V' k M)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  have hag := hS.ag hA.inM
  rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
  · exact ACF.inert_node hS hA hb hta
  · cases hA with
    | asrc hA =>
      obtain ⟨rfl, -⟩ := plugRet_src hp'
      exact inert_src (by rw [hA]; intros; simp)
    | node hl hf =>
      rcases plugRet_pair hp' with rfl | ⟨_, hp''⟩ | ⟨_, hp''⟩
      · exact hS.lv.inert_node hl hf.rhsV
      · obtain ⟨_, he₀⟩ := plugRet_PE hp'' hl; exact he₀.inert
      · rcases hf with ⟨_, rfl, -⟩ | ⟨hpe, -⟩
        · obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val
        · obtain ⟨_, he₀⟩ := plugRet_PE hp'' hpe; exact he₀.inert
    | pend =>
      cases hp' with
      | here => exact hS.lv.asg.inert_pend
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val
    | lift | fired => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  · exact hb.inertRet_agree hag hp'

theorem ACF.exists {V' : Wrap} {k : RExpr} {M : Mem} (h : ACF L a m₀ Mr S V V' k M) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  have hag := hS.ag hA.inM
  obtain ⟨blk, hbk, hok⟩ := hS.lv.cell
  cases hA with
  | asrc hA =>
    refine ⟨_, .op (.assign S.lhs S.rhs) S.ty [.src S.lhs, .src S.rhs], _, Mr, .kid (i := 0) rfl .here, ?_, rfl⟩
    rw [hA]; exact Red.unfold (n := .assign S.lhs S.rhs) rfl
  | @node kl kr hl hf =>
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl hp), hred, he₀.not_builtin⟩
    | some _ =>
      cases hdr : kr.done with
      | none =>
        rcases hf with ⟨_, rfl, -⟩ | ⟨hpe, -⟩
        · simp [RExpr.done] at hdr
        · obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdr
          exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 1) rfl hp), hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨r', m'', hred⟩ := hS.lv.red_exists (ty := S.ty) (rhs := S.rhs) hl hf.rhsV (by simp [hdl])
          (by simp [hdr]) hS.lv.cell
        exact ⟨_, _, _, _, .kid (i := 0) rfl .here, hred, rfl⟩
  | pend =>
    exact ⟨_, _, _, _, .kid (i := 0) rfl .here, .pendFire (by simpa [asgPend] using hbk) hok.2.1, rfl⟩
  | lift _ hf | fired hf =>
    cases hdb : kb.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hb.agree hag) hdb
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
    | some f =>
      obtain ⟨rfl, -⟩ := hS.r_done hb hdb
      obtain ⟨h₁, h₂⟩ := hb.not_conflict hta hf
      exact ⟨_, _, _, _, .here, .cmpInt hS.kc (noConflict_pair h₂ h₁), rfl⟩

/-- **A step of the comparison after the return**: it keeps its forms (the store lifted out
leaves it under one more pending frame) and lowers `acW`, or it gives the comparison's value. -/
theorem ACF.step (hV : V.PendFree) {V' : Wrap} {k r₀ x k' : RExpr} {M M' : Mem} (h : ACF L a m₀ Mr S V V' k M)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    (M' = M ∨ (M = Mr ∧ M' = S.mS Mr)) ∧
    ((∃ V'' k'', V'.plug k' = V''.plug k'' ∧ ACF L a m₀ Mr S V V'' k'' M' ∧
        acW (V.length + 2) V'' k'' < acW (V.length + 2) V' k) ∨
     (∃ fp, k' = .val (.int S.r) fp ∧ M' = M ∧ ((Wrap.PendIn V [S.st] V' ∧ M = Mr) ∨ (V' = V ∧ M = S.mS Mr)))) := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  have hag := hS.ag hA.inM
  have hbp : ∀ st e, kb ≠ .pend st e := fun _ _ he => by subst he; exact hb.not_pend
  have hpm := Wrap.pm_free hV
  rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kb', hp', rfl⟩
  · cases hA with
    | asrc | node => obtain ⟨st, e, he, -⟩ := red_cmpNode hS.kc rfl hbp hred; cases he
    | pend hf =>
      obtain ⟨st, e, he, rfl, rfl⟩ := red_cmpNode hS.kc rfl hbp hred
      cases he
      refine ⟨.inl rfl, .inl ⟨.pend S.st :: V, _, rfl, ⟨_, _, rfl, .lift (.pend _ (.nil V)) hf, hb, hta⟩, ?_⟩⟩
      simp [acW, akW, Wrap.pm, hpm]; omega
    | lift hP hf =>
      obtain ⟨rfl, y', fR, rfl, rfl⟩ := red_cmpV hS.kc hbp hred
      obtain ⟨he, -⟩ := hS.r_done hb rfl
      cases he
      exact ⟨.inl rfl, .inr ⟨_, rfl, rfl, .inl ⟨hP, rfl⟩⟩⟩
    | fired hf =>
      obtain ⟨rfl, y', fR, rfl, rfl⟩ := red_cmpV hS.kc hbp hred
      obtain ⟨he, -⟩ := hS.r_done hb rfl
      cases he
      exact ⟨.inl rfl, .inr ⟨_, rfl, rfl, .inr ⟨rfl, rfl⟩⟩⟩
  · cases hA with
    | asrc hA hg hv =>
      have hgood : Good ⟨L, a⟩ Mr S.lhs := by
        obtain ⟨r, t, l, he, hb, -⟩ := hS.lv.var
        rw [he]; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
      obtain ⟨rfl, rfl⟩ := plug_src hp'
      rw [hA] at hred
      cases hred with
      | unfold hk' =>
        simp [kidsOf] at hk'; subst hk'
        refine ⟨.inl rfl, .inl ⟨V, _, rfl, ⟨_, _, rfl, .node (.src hgood) (.inr ⟨.src hg, hv⟩), hb, hta⟩, ?_⟩⟩
        rw [hA]; simp [acW, akW]
      | vmUnfold hk' => simp [vmKids] at hk'
    | node hl hf =>
      rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kl', hp'', rfl⟩ | ⟨kr', hp'', rfl⟩
      · rcases AsgVar.red_node_wat hS.lv hl hf.rhsV hred with ⟨fp, hw, rfl, rfl⟩ | ⟨fp, hw, rfl, rfl⟩
        · refine ⟨.inr ⟨rfl, rfl⟩, .inl ⟨V, _, rfl, ⟨_, _, rfl, .fired hw, hb, hta⟩, ?_⟩⟩
          simp [acW, akW, hpm]
        · refine ⟨.inl rfl, .inl ⟨V, _, rfl, ⟨_, _, rfl, .pend hw, hb, hta⟩, ?_⟩⟩
          simp [acW, akW]; omega
      · obtain ⟨rfl, hl', hlt⟩ := pe_plug_red hl hp'' hred
        refine ⟨.inl rfl, .inl ⟨V, _, rfl, ⟨_, _, rfl, .node hl' hf, hb, hta⟩, ?_⟩⟩
        simp [acW, akW]; omega
      · rcases hf with ⟨_, rfl, -⟩ | ⟨hpe, hv⟩
        · obtain ⟨rfl, -⟩ := plug_val hp''; cases hred
        · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp'' hred
          refine ⟨.inl rfl, .inl ⟨V, _, rfl, ⟨_, _, rfl, .node hl (.inr ⟨hpe', hv⟩), hb, hta⟩, ?_⟩⟩
          simp [acW, akW]; omega
    | pend hf =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := hS.lv.asg.red_pend hS.lv.cell rfl hred
        refine ⟨.inr ⟨rfl, rfl⟩, .inl ⟨V, _, rfl, ⟨_, _, rfl, .fired hf, hb, hta⟩, ?_⟩⟩
        simp [acW, akW, hpm]
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred
    | lift | fired => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  · obtain ⟨rfl, hb', hta', hw⟩ := hb.step_agree hag hS.av hta hp' hred
    refine ⟨.inl rfl, .inl ⟨V', _, rfl, ⟨_, _, rfl, hA, hb', hta'⟩, ?_⟩⟩
    simp [acW]; omega

omit hS in
/-- The store lifted further out: the form is kept, `acW` follows the pending frames. -/
theorem ACF.repend (hV : V.PendFree) {V' V'' : Wrap} {k : RExpr} {M : Mem} (h : ACF L a m₀ Mr S V V' k M)
    {ps : List PendStore} (hP : Wrap.PendIn V ps V') (hps : ps = [] ∨ ps = [S.st]) (hP' : Wrap.PendIn V ps V'')
    (hlt : V''.pm < V'.pm) :
    ACF L a m₀ Mr S V V'' k M ∧ acW (V.length + 2) V'' k < acW (V.length + 2) V' k := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  rcases hps with rfl | rfl
  · rw [hP.nil_inv, hP'.nil_inv] at hlt; omega
  · cases hA with
    | lift _ hf => exact ⟨⟨_, _, rfl, .lift hP' hf, hb, hta⟩, by simp [acW, akW]; omega⟩
    | _ => exact absurd hP.mem_pend (hV _)

omit hS in
/-- The store fired out of the wrapper. -/
theorem ACF.fire (hV : V.PendFree) {V' : Wrap} {k : RExpr} {M : Mem} (h : ACF L a m₀ Mr S V V' k M)
    (hP : Wrap.PendIn V [S.st] V') (hlt : V.pm < V'.pm) :
    M = Mr ∧ ACF L a m₀ Mr S V V k (S.mS Mr) ∧ acW (V.length + 2) V k < acW (V.length + 2) V' k := by
  obtain ⟨kA, kb, rfl, hA, hb, hta⟩ := h
  cases hA with
  | lift _ hf => exact ⟨rfl, ⟨_, _, rfl, .fired hf, hb, hta⟩, by simp [acW, akW]; omega⟩
  | _ => exact absurd hP.mem_pend (hV _)

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}
  {m₀ Mr : Mem} {S : ACallCmp}

/-- **After the return**: every run of the comparison, its call returned `z` in `Mr`, under
the wrapper `V`, reaches its value `S.r`, with the store still pending in `V'` (in `Mr`) or made
(in `S.mS Mr`). -/
theorem reach_acPost (hIK : IKeep I K) (hS : S.OK L a m₀ Mr) (hkx : ¬ K S.bx) {V : Wrap} (hV : V.PendFree)
    {c : ExprCont} {kk : Cont} {stk : List Frame} {log : List Event} (hc : NotAsm c)
    (hfin : ∀ V' M fp, ((Wrap.PendIn V [S.st] V' ∧ M = Mr) ∨ (V' = V ∧ M = S.mS Mr)) →
      I (.expr (V'.plug (.val (.int S.r) fp)) c kk a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (V'.plug (.val (.int S.r) fp)) c kk a stk M, log)) :
    ∀ V' k M, ACF L a m₀ Mr S V V' k M → I (.expr (V'.plug k) c kk a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (V'.plug k) c kk a stk M, log) := by
  intro V' k
  induction hμ : acW (V.length + 2) V' k using Nat.strongRecOn generalizing V' k with
  | _ N ih =>
  intro M h hI
  obtain ⟨kA, kb, hk, hA, -⟩ := id h
  obtain ⟨ps, hP, hlv, hko, hps⟩ := hA.pendIn hS hkx
  have hd : k.done = none := by rw [hk]; rfl
  have hn : NotPend k := by rw [hk]; simp [NotPend]
  have hnc := V'.not_conflict_any (h.nc)
  have hin : ∀ r₀ x r', Plug (V'.plug k) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plug_split _ hp with ⟨V₁, g, V₂, he, rfl, -⟩ | ⟨r'', hp', -⟩
    · exact pendsIn_inert hV hd hP hlv he
    · exact h.inert hS hp'
  have hinR : ∀ r₀ x r', PlugRet (V'.plug k) r₀ x r' → Inert L a M r₀ := by
    intro r₀ x r' hp
    rcases Wrap.plugRet_split _ hp with ⟨V₁, g, V₂, he, rfl⟩ | ⟨r'', hp'⟩
    · exact pendsIn_inert hV hd hP hlv he
    · exact h.inertRet hS hp'
  have hd' := Wrap.plug_done V' hd
  have hex : ∃ s', Step L E log (.expr (V'.plug k) c kk a stk M) none s' := by
    obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS
    exact step_of_red hnc hb (V'.plug_lift hp) hred
  refine reach_silent hI hex (fun l s hs => (step_inert hin hinR hnc hd' hc hs).1) fun s hs => ?_
  obtain ⟨-, r₀, x, r', m', hp, hr, rfl⟩ := step_inert hin hinR hnc hd' hc hs
  rcases Wrap.plug_split _ hp with ⟨V₁, g, V₂, he, rfl, rfl⟩ | ⟨r'', hp', rfl⟩
  · rcases Wrap.frame_red hV hd hn hP he hr with ⟨V'', hP'', hlt, heq, rfl⟩ |
      ⟨i, st, blk, V'', hi, hb, ha, hP'', hlt, heq, rfl⟩
    · rw [heq]
      obtain ⟨h', hlt'⟩ := h.repend hV hP hps hP'' hlt
      exact ih _ (hμ ▸ hlt') V'' k rfl _ h' (hIK.same rfl rfl hI)
    · rw [heq]
      rcases hps with rfl | rfl
      · simp at hi
      · match i, hi with
        | 0, hi =>
          simp at hi; subst hi
          have hV'' : V'' = V := (show Wrap.PendIn V [] V'' by simpa using hP'').nil_inv
          subst V''
          obtain ⟨hM, h', hlt'⟩ := h.fire hV hP hlt
          have hI' := hIK _ (.expr (V.plug k) c kk a stk _) log _ _ rfl rfl (kept_fire hb hkx) hI
            (HeapSame.update_same (blk' := Mem.setBytes _ _ _) hb rfl rfl rfl rfl).ok
          rw [asgPend_update (b := S.bx) (n := S.n) (v := S.z) hb, hM] at hI' ⊢
          exact ih _ (hμ ▸ hlt') V k rfl _ h' hI'
  · rcases h.step hS hV hp' hr with ⟨hmem, ⟨V'', k'', heq, h', hlt⟩ | ⟨fp, rfl, rfl, hcase⟩⟩
    · rw [heq]
      have hkept : Kept K M m' := by
        rcases hmem with h1 | ⟨h1, h2⟩
        · rw [h1]; exact Kept.refl _
        · rw [h1, h2]; exact Kept.storeMem hkx _ _
      have hhs : HeapSame M m' := by
        rcases hmem with h1 | ⟨h1, h2⟩
        · rw [h1]; exact HeapSame.refl _
        · rw [h1, h2]; exact HeapSame.storeMem _ _ _ _
      exact ih _ (hμ ▸ hlt) V'' k'' rfl m' h' (hIK _ _ log M m' rfl rfl hkept hI hhs.ok)
    · exact hfin V' _ fp hcase (hIK.same rfl rfl hI)
end

/-! ### Before the call -/

section
variable (X : Ctx) (m : Mem) (lhs f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (tyg : QualType)
  (catg : ValueCat) (lg : SrcPos) (bg : BlockId) (ty : QualType) (cat : ValueCat) (loc : SrcPos)
  (o : CmpOp) (kc : CmpKind) (B : Ast.Expr) (fe : Bool) (tyc : QualType) (catc : ValueCat) (lc : SrcPos) (bx : Nat)

/-- The comparison `(x = f(..)) op B`. -/
abbrev acE : Ast.Expr :=
  .mk (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc catc lc

/-- **The comparison before the call**: its source, or its node over the assignment before the
call (`AsgPre`) and `B` partly evaluated, its accesses off `bx`. -/
inductive ACPre : RExpr → Prop
  | src : ACPre (.src (acE lhs f es fty gen tyg catg lg ty cat loc o kc B fe tyc catc lc))
  | node {kA kb} : AsgPre X m lhs f es fty gen tyg catg lg bg ty cat loc kA → PE X m B kb → TAvoid bx kb →
      ACPre (.op (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc [kA, kb])
end

/-- The work left before the call. -/
def acPW : RExpr → Nat
  | .src (.mk (.cmp _ _ A B _) _ _ _) => μa (.src A) + μ (.src B) + 2
  | .op _ _ [kA, kb] => μa kA + μ kb + 1
  | _ => 0

theorem WFrame.fill_inj (f : WFrame) {r r' : RExpr} (h : f.fill r = f.fill r') : r = r' := by
  cases f <;> simp [WFrame.fill] at h <;> exact h

theorem Wrap.plug_inj : ∀ (w : Wrap) {r r' : RExpr}, w.plug r = w.plug r' → r = r'
  | [], _, _, h => h
  | f :: w, _, _, h => f.fill_inj (Wrap.plug_inj w h)

open Classical in
/-- `acPW` of the term a wrapper holds. -/
noncomputable def acPWw (w : Wrap) (r : RExpr) : Nat :=
  if h : ∃ k, r = w.plug k then acPW h.choose else 0

theorem acPWw_plug (w : Wrap) (k : RExpr) : acPWw w (w.plug k) = acPW k := by
  have h : ∃ k', w.plug k = w.plug k' := ⟨k, rfl⟩
  simp only [acPWw, h, dite_true]
  rw [← w.plug_inj h.choose_spec]

section
variable {L : Linked} {a : Act} {m₀ : Mem} {lhs f B : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {o : CmpOp} {kc : CmpKind} {fe : Bool} {tyc : QualType} {catc : ValueCat} {lc : SrcPos} {bx : Nat} {vs : List Val}
  {n : Nat} {sg : Bool} {al : Nat}

theorem ACPre.done {k : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) : k.done = none := by
  cases h <;> rfl

theorem ACPre.notPend {k : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) : NotPend k := by
  cases h <;> simp [NotPend]

theorem AsgPre.reads {X : Ctx} {k : RExpr} (h : AsgPre X m₀ lhs f es fty gen tyg catg lg bg ty cat loc k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hpe hop => simpa [RExpr.touched, touchedList] using reads_append hpe.reads hop.reads

theorem ACPre.reads {k : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | node hA hb _ => simpa [RExpr.touched, touchedList] using reads_append hA.reads hb.reads

theorem ACPre.rmwOpen {k : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) :
    k.rmwOpen = false := by
  cases h with
  | src => rfl
  | node hA hb _ =>
    cases hA with
    | src => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hb.rmwOpen]
    | node hpe hop =>
      have hro := hop.rmwOpen
      simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hro, hb.rmwOpen]

/-- The only ready call is the call. -/
theorem ACPre.pos {k : RExpr} (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) :
    ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
      (∀ kd ∈ kids, kd.done.isSome) → ∃ fn'' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
        RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn'' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
  intro fn args fty' gen' ty' kids y e' hp hkd
  cases h with
  | src => cases (plug_src hp).1
  | node hA hb _ =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · cases hA with
      | src => cases (plug_src hp₁).1
      | node hpe hop => exact asg_pos hpe hop hv _ _ _ _ _ _ _ _ hp₁ hkd
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hb; cases he₀

theorem ACPre.inert (hkc : cmpIsInt kc) (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) {k r₀ x k' : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k)
    (hp : Plug k r₀ x k') : InertOrCall L a m₀ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact .inl (inert_src (by intros; simp))
  | node hA hb _ =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · exact .inl (inert_cmpV hkc fun f₁ f₂ hd₁ _ => by cases hA <;> simp [RExpr.done] at hd₁)
    · cases hA with
      | src => obtain ⟨rfl, -⟩ := plug_src hp₁; exact .inl (inert_src (by intros; simp))
      | @node kl kr hpe hop =>
        have hrd : Redexes L a m₀ (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
          .op (.inl (hlv.inert_node hpe (hop.rhsV 0))) (fun k hk' => by
            simp at hk'; rcases hk' with rfl | rfl
            · exact .pe hpe
            · exact hop.redexes)
        exact hrd.plug _ _ _ hp₁
    · obtain ⟨_, he₀, -⟩ := plug_PE hp₁ hb; exact .inl he₀.inert

theorem ACPre.inertRet (hkc : cmpIsInt kc) (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) {k r₀ x k' : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k)
    (hp : PlugRet k r₀ x k') : InertOrCall L a m₀ r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact .inl (inert_src (by intros; simp))
  | node hA hb _ =>
    rcases plugRet_pair hp with rfl | ⟨k₁, hp₁⟩ | ⟨k₁, hp₁⟩
    · exact .inl (inert_cmpV hkc fun f₁ f₂ hd₁ _ => by cases hA <;> simp [RExpr.done] at hd₁)
    · cases hA with
      | src => obtain ⟨rfl, -⟩ := plugRet_src hp₁; exact .inl (inert_src (by intros; simp))
      | @node kl kr hpe hop =>
        have hrd : Redexes L a m₀ (.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, kr]) :=
          .op (.inl (hlv.inert_node hpe (hop.rhsV 0))) (fun k hk' => by
            simp at hk'; rcases hk' with rfl | rfl
            · exact .pe hpe
            · exact hop.redexes)
        exact hrd.plugRet _ _ _ hp₁
    · obtain ⟨_, he₀⟩ := plugRet_PE hp₁ hb; exact .inl he₀.inert

/-- Before the call, there is a step inside, or the call is ready. -/
theorem ACPre.progress (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) {k : RExpr} (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m₀ x m₀) ∨
      ∃ fpf kas x k', Reads fpf ∧ ArgVals kas vs ∧ Plug k (readyG f es fty gen tyg bg fpf kas) x k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | node hA hb _ =>
    cases hA with
    | src => exact .inl ⟨_, _, _, .kid (i := 0) rfl .here, rfl, .unfold rfl⟩
    | @node kl kr hpe hop =>
      cases hdl : kl.done with
      | none =>
        obtain ⟨r₀, y, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hpe hdl
        exact .inl ⟨_, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl hp), he₀.not_builtin, hred⟩
      | some _ =>
        rcases hop.progress hv with ⟨r₀, y, r', hp, hb', hred⟩ | ⟨fpf, kas, hrf, hav, rfl⟩
        · exact .inl ⟨_, _, _, .kid (i := 0) rfl (.kid (i := 1) rfl hp), hb', hred⟩
        · exact .inr ⟨fpf, kas, .hole [], _, hrf, hav, .kid (i := 0) rfl (.kid (i := 1) rfl .here)⟩

/-- **A step before the call** keeps the forms and lowers `acPW`. -/
theorem ACPre.step (hkc : cmpIsInt kc) (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f))
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hBv : (pureVal ⟨L, a⟩ m₀ B).isSome)
    (hav : LoadsAvoid ⟨L, a⟩ m₀ bx B) {k r₀ x k' : RExpr} {M' : Mem}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k)
    (hp : Plug k r₀ x k') (hin : Inert L a m₀ r₀) (hred : Red ⟨L, a⟩ r₀ m₀ x M') :
    M' = m₀ ∧ ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k' ∧
      acPW k' < acPW k := by
  have hgood : Good ⟨L, a⟩ m₀ lhs := by
    obtain ⟨r, t, l, he, hb, -⟩ := hlv.var
    subst he; exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨es', hk, rfl, rfl⟩ := red_src_spine (n := .cmp _ _ _ _ _) trivial hred
    simp [kidsOf] at hk; subst hk
    exact ⟨rfl, .node .src (.src (.inl hBv)) TAvoid.src, by simp [acPW]⟩
  | node hA hb hta =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨st, e, he, -⟩ := red_cmpNode hkc (by cases hA <;> rfl)
        (fun _ _ he => by subst he; exact hb.not_pend) hred
      cases hA <;> cases he
    · cases hA with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src hp'
        cases hred with
        | unfold hk' =>
          simp [kidsOf] at hk'; subst hk'
          exact ⟨rfl, .node (.node (.src hgood) .src) hb hta, by simp [acPW, μa, μ, μl, esz]⟩
        | vmUnfold hk' => simp [vmKids] at hk'
      | @node kl kr hpe hop =>
        rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kl', hp'', rfl⟩ | ⟨kr', hp'', rfl⟩
        · have := red_assign_rdone (fun _ _ h => PE.not_pend (h ▸ hpe)) (hop.rhsV 0).1 hred
          simp [hop.done] at this
        · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp'' hred
          exact ⟨rfl, .node (.node hpe' hop) hb hta, by simp only [acPW, μa, μl]; omega⟩
        · have hin' : Inert L a m₀ r₀ := hin
          obtain ⟨rfl, hc', hlt⟩ := hop.step hfs hv hp'' hin' hred
          exact ⟨rfl, .node (.node hpe hc') hb hta, by simp only [acPW, μa, μl] at hlt ⊢; omega⟩
    · obtain ⟨rfl, hb', hlt⟩ := pe_plug_red hb hp' hred
      exact ⟨rfl, .node hA hb' (red_PE_avoid hb hta hav hp' hred), by simp only [acPW]; omega⟩

/-- At the call, the caller's expression is the node with `x` partly evaluated and a hole. -/
theorem ACPre.enter (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) {k : RExpr}
    (h : ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k)
    {fn gen' ty' fpf kas f' e'} (hav : ArgVals kas vs)
    (hp : Plug k (.op (.call fn es fty gen') ty' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)) (.hole f') e') :
    ∃ kl kb, PE ⟨L, a⟩ m₀ lhs kl ∧ PE ⟨L, a⟩ m₀ B kb ∧ TAvoid bx kb ∧
      e' = .op (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc
        [.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .hole f'], kb] := by
  cases h with
  | src => cases (plug_src hp).1
  | @node kA kb hA hb hta =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · cases hA with
      | src => cases (plug_src hp₁).1
      | @node kl kr hpe hop =>
        refine ⟨kl, kb, hpe, hb, hta, ?_⟩
        rcases plug_pair hp₁ with ⟨he, -⟩ | ⟨k₂, hp₂, -⟩ | ⟨k₂, hp₂, rfl⟩
        · cases he
        · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₂ hpe; cases he₀
        · obtain ⟨-, fpf', kas', -, hav', rfl⟩ := hop.call_pos hv hp₂ (fun kd hkd => by
            simp at hkd; rcases hkd with rfl | hkd
            · simp [RExpr.done]
            · exact hav.done kd hkd)
          rcases readyG_plug hav' hp₂ with ⟨-, rfl⟩ | ⟨_, _, he⟩
          · rfl
          · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hb; cases he₀

end

section
variable {L : Linked} {E : EnvSpec} {I W : State × List Event → Prop} {K : BlockId → Prop} {a : Act} {m₀ : Mem}
  {lhs f B : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {o : CmpOp} {kc : CmpKind} {fe : Bool} {tyc : QualType} {catc : ValueCat} {lc : SrcPos} {bx : Nat} {vs : List Val}
  {n : Nat} {sg : Bool} {al : Nat} {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}

/-- **Before the call**: every run of `(x = f(..)) op B` under the wrapper reaches the callee's
entry, the caller's expression the node with `x` and `B` partly evaluated and a hole. -/
theorem reach_acEnter {w : Wrap} {c : ExprCont} {kk : Cont} {stk : List Frame} {log : List Event}
    (hc : NotAsm c) (hw : w.PendFree) (hkc : cmpIsInt kc) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al) (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f))
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs) (hBv : (pureVal ⟨L, a⟩ m₀ B).isSome)
    (hav : LoadsAvoid ⟨L, a⟩ m₀ bx B) (hIK : IKeep I K)
    (hI : I (.expr (w.plug (.src (acE lhs f es fty gen tyg catg lg ty cat loc o kc B fe tyc catc lc))) c kk a stk m₀, log)) :
    Reach (openLTS L E) I W (fun c' => ∃ kl kb fp, PE ⟨L, a⟩ m₀ lhs kl ∧ PE ⟨L, a⟩ m₀ B kb ∧ TAvoid bx kb ∧
        Reads fp ∧ c' = (entryState L u d b m₀ vs (.internal (w.plug (.op (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc
          [.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .hole fp], kb])) c kk a :: stk), log))
      (.expr (w.plug (.src (acE lhs f es fty gen tyg catg lg ty cat loc o kc B fe tyc catc lc))) c kk a stk m₀, log) := by
  refine reach_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M r => M = m₀ ∧ ∃ k, r = w.plug k ∧
      ACPre ⟨L, a⟩ m₀ lhs f es fty gen tyg catg lg bg ty cat loc o kc B fe tyc catc lc bx k) (acPWw w) hc
    ?_ ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨rfl, _, rfl, .src⟩
  · rintro M r ⟨rfl, k, rfl, -⟩
    exact hIK.same rfl rfl hI
  · rintro M r ⟨rfl, k, rfl, h⟩ hd
    simp [Wrap.plug_done w h.done] at hd
  · rintro M r ⟨rfl, k, rfl, h⟩ hd
    have hnc := w.not_conflict hw h.done h.notPend (not_exprConflict_of_reads h.reads)
    have hpos : ∀ fn args fty' gen' ty' kids x e', Plug (w.plug k) (.op (.call fn args fty' gen') ty' kids) x e' →
        (∀ kd ∈ kids, kd.done.isSome) → ∃ fn'' gen'' ty'' fpf kas, Reads fpf ∧ ArgVals kas vs ∧
          RExpr.op (.call fn args fty' gen') ty' kids = .op (.call fn'' es fty gen'') ty'' (.val (.ptr (.blk bg 0 .whole)) fpf :: kas) := by
      intro fn args fty' gen' ty' kids y e' hp hkd
      rcases w.plug_inv hw h.done h.notPend hp with ⟨f', k₁, hf, he, -, -⟩ | ⟨r'', hp', -⟩
      · cases f' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
      · exact h.pos hv _ _ _ _ _ _ _ _ hp' hkd
    refine ⟨preOK_of_pos hk.fn hpos, fun r₀ x r' hp => ?_, fun r₀ x r' hp => ?_, hnc, ?_⟩
    · rcases w.plug_inv hw h.done h.notPend hp with ⟨f', k₁, hf, rfl, hk₁, -⟩ | ⟨r'', hp', -⟩
      · exact .inl (WFrame.inert_fill hf hk₁)
      · exact h.inert hkc hlv hp'
    · rcases w.plugRet_inv hw h.done h.notPend hp with ⟨f', k₁, hf, rfl, hk₁, -⟩ | ⟨r'', hp', -⟩
      · exact .inl (WFrame.inert_fill hf hk₁)
      · exact h.inertRet hkc hlv hp'
    · intro fn args fty' gen' ty' kids y e' hp hkd' _
      obtain ⟨fn'', gen'', ty'', fpf, kas, hrf, hav, he⟩ := hpos _ _ _ _ _ _ _ _ hp hkd'
      rw [he] at hp
      obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf hp hav
      exact ⟨none, s, hs'⟩
  · rintro M r ⟨rfl, k, rfl, h⟩ hd
    have hnc := w.not_conflict hw h.done h.notPend (not_exprConflict_of_reads h.reads)
    rcases h.progress hv with ⟨r₀, x, k', hp, hb, hr⟩ | ⟨fpf, kas, x, k', hrf, hav, hp⟩
    · exact step_of_red hnc hb (w.plug_lift hp) hr
    · obtain ⟨s, hs'⟩ := hk.callee.callStep hk.fit hk.agree hk.ok hk.fn hk.pass hrf (w.plug_lift hp) hav
      exact ⟨s, .call hnc hs' (w.plug_rmwOpen hw h.rmwOpen)⟩
  · rintro M r ⟨rfl, k, rfl, h⟩ hd r₀ y r' m' hp hin hred
    obtain ⟨r'', hp', rfl⟩ := w.red_inv hw h.done h.notPend hp hred
    obtain ⟨rfl, h', hlt⟩ := h.step hkc hlv hfs hv hBv hav hp' hin hred
    exact ⟨⟨rfl, _, rfl, h'⟩, by rw [acPWw_plug, acPWw_plug]; exact hlt⟩
  · rintro M r ⟨rfl, k, rfl, h⟩ hd l' s hcs'
    obtain ⟨rfl, fn, gen', ty', fpf, kas, f', e', hrf, hav, hp, hfr, rfl⟩ :=
      hk.callee.enter hk.fit hk.fn (fun fn args fty' gen' ty' kids y e' hp hkd => by
        rcases w.plug_inv hw h.done h.notPend hp with ⟨f', k₁, hf, he, -, -⟩ | ⟨r'', hp', -⟩
        · cases f' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
        · exact h.pos hv _ _ _ _ _ _ _ _ hp' hkd) hcs'
    rcases w.plug_inv hw h.done h.notPend hp with ⟨f'', k₁, hf, he, -, -⟩ | ⟨r'', hp', rfl⟩
    · cases f'' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
    obtain ⟨kl, kb, hpe, hb, hta, rfl⟩ := h.enter hv hav hp'
    exact ⟨rfl, .done (.inl ⟨kl, kb, f', hpe, hb, hta, hfr, rfl⟩)⟩

end

/-! ### The leaf -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act} {m₀ : Mem}
  {lhs f B : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool}
  {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {o : CmpOp} {kc : CmpKind} {fe : Bool} {tyc : QualType} {catc : ValueCat} {lc : SrcPos} {bx : Nat} {vs : List Val}
  {n : Nat} {sg : Bool} {al : Nat} {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}
  {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- **`(x = f(..)) op B` is an operand** (`OpReach`), `f` with an open specification returning
an integer `z`, `x` an integer variable whose cell is `bx` (`AsgVar`, at the call and at every
sound return memory), `B` a pure operand with value `y` at `m₀` whose reads avoid `bx` and whose values
the call and the store keep. The comparison's value is that of `z` (the assignment's value,
`Red.assign`) with `y`; the store of `z` is still pending (`ps = [asgPend bx n z]`, in the return
memory `Mr`) or made (`PendsFired`, its memory `storeMem Mr bx n z`, `asgPend_fired`). -/
theorem OpReach.asgCallCmp (hIK : IKeep I K) {log₀ : List Event} {y : Int} (hkc : cmpIsInt kc)
    (hS : OpenSpec L E I W u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bx)
    (hpre : Pre log₀ vs m₀) (hint : ∀ w log' M, Post log₀ vs m₀ w log' M → MemOK M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al)
    (hlvR : ∀ w log' M, Post log₀ vs m₀ w log' M → MemOK M → AsgVar ⟨L, a⟩ M lhs bx n sg al)
    (hBv : pureVal ⟨L, a⟩ m₀ B = some y) (hav : LoadsAvoid ⟨L, a⟩ m₀ bx B)
    (hag : ∀ z log' M, Post log₀ vs m₀ (.int z) log' M → MemOK M →
      (∀ e₀, Sub e₀ B → ValsAgree ⟨L, a⟩ M m₀ e₀) ∧ ∀ e₀, Sub e₀ B → ValsAgree ⟨L, a⟩ (storeMem M bx n z) m₀ e₀) :
    OpReach L E I W Q a (acE lhs f es fty gen tyg catg lg ty cat loc o kc B fe tyc catc lc)
      (fun M log => M = m₀ ∧ log = log₀) fun r ps M' log' => ∃ Mr z, Post log₀ vs m₀ (.int z) log' Mr ∧ MemOK Mr ∧
        r = (if cmpNum o z y then 1 else 0) ∧
        ((ps = [asgPend bx n z] ∧ M' = Mr) ∨ (ps = [] ∧ PendsFired [asgPend bx n z] Mr M')) := by
  intro w c kk stk M log hc hstk hw ⟨hM, hl⟩ hI hcont
  subst M log
  refine (reach_acEnter hc hw hkc hk hlv hfs hv (by rw [hBv]; rfl) hav hIK hI).bind ?_
  rintro _ ⟨kl, kb, fp, hpe, hb, hta, hfp, rfl⟩
  refine hS log₀ Q m₀ _ vs hstk (hIK _ _ log₀ m₀ _ rfl rfl (Kept.pushArgs hk.fit hk.ok.fresh hK) hI) hk.ok hpre
    fun k' m₂ a' w' log' hI' hfn hu hok₂ hpo => ?_
  obtain ⟨z, rfl⟩ := hint _ _ _ hpo hok₂
  have hcore : PlugRet (.op (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc
      [.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .hole fp], kb]) (.hole fp)
      (.val (.int z) fp.settleCall)
      (.op (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc
      [.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp.settleCall], kb]) :=
    .kid (i := 0) rfl (.kid (i := 1) rfl .here)
  refine reach_retInternal (by rw [hfn, hu]; exact hk.callee.retMem) ((ScalarVal.int z).passable _)
    (by rw [hfn]; exact hk.callee.noreturn) ⟨fp, _, w.plugRet_lift hcore⟩ hI' fun fp' e' hpr => ?_
  rcases w.plugRet_inv hw rfl (by simp [NotPend]) hpr with ⟨f', k₀, hf, he, -, -⟩ | ⟨r'', hp', rfl⟩
  · cases f' <;> first | exact (hf _ rfl).elim | simp [WFrame.fill] at he
  obtain rfl : r'' = .op (.cmp o kc (asgGE lhs f es fty gen tyg catg lg ty cat loc) B fe) tyc
      [.op (.assign lhs (callGE f es fty gen tyg catg lg)) ty [kl, .val (.int z) fp.settleCall], kb] := by
    rcases plugRet_pair_eq hp' with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, -⟩
    · cases he
    · rw [plugRet_asgHole hpe hpr₁]
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₂ hb; cases he₀
  let S : ACallCmp := ⟨lhs, callGE f es fty gen tyg catg lg, ty, o, kc, asgGE lhs f es fty gen tyg catg lg ty cat loc,
    B, fe, tyc, bx, n, sg, al, z, y⟩
  have hlvR' := hlvR _ _ _ hpo hok₂
  have hSo : S.OK L a m₀ (m₂.freeAll k'.scopes) :=
    ⟨hkc, hlvR', hBv, hav, (hag _ _ _ hpo hok₂).1, (hag _ _ _ hpo hok₂).2⟩
  refine reach_acPost (S := S) hIK hSo hkx hw.settleCall hc ?_ w.settleCall _ _
    ⟨_, _, rfl, .node (asgVar_pe_mem hlv hpe) (.inl ⟨_, rfl, reads_settleCall hfp⟩), hb, hta⟩
    (hIK _ _ log' m₂ _ rfl rfl (Kept.freeAll m₂ _) hI')
  rintro V' M₃ fp₃ (⟨hP, rfl⟩ | ⟨rfl, rfl⟩) hI₃
  · exact hcont _ _ V' (.inr rfl) hP _ fp₃ _ log' ⟨_, z, hpo, hok₂, rfl, .inl ⟨rfl, rfl⟩⟩ hI₃
  · obtain ⟨blk, hbk, hokc⟩ := hlvR'.cell
    refine hcont _ [] _ (.inr rfl) (.nil _) _ fp₃ _ log' ⟨_, z, hpo, hok₂, rfl, .inr ⟨rfl, ?_⟩⟩ hI₃
    refine .fire 0 _ rfl (by simpa [asgPend] using hbk) hokc.2.1 ?_
    rw [asgPend_update (b := bx) (n := n) (v := z) hbk]
    exact .nil _

end

/-! ### `&&` and `||` over the frame, stores pending into the frame's slots -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **The stores `ps` are into the frame's slots**: a frame holds over `M`, its entry memory
above every protected block, and each store's block is one of its slots'. -/
def PendsFr (L : Linked) (a : Act) (K : BlockId → Prop) (ps : List PendStore) (M : Mem) : Prop :=
  ∃ m₀' S', FrB true L m₀' a S' M ∧ (∀ b, K b → b < m₀'.next) ∧ ∀ st ∈ ps, ∃ s ∈ flat S', st.blk = s.b

/-- Stores into the frame's slots are live (the slots are) and unprotected (the slots are pushed
after the entry memory, `FrB.slot_ge`). -/
theorem PendsFr.live {ps : List PendStore} {M : Mem} (h : PendsFr L a K ps M) : PendsLive ps M ∧ PendsOut K ps := by
  obtain ⟨m₀', S', hF, hK, hs⟩ := h
  refine ⟨fun st hm => ?_, fun st hm hk => ?_⟩
  · obtain ⟨s, hsm, he⟩ := hs st hm
    obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hsm
    rw [he]; exact (hF.base.chain.live hck h1 h2).1
  · obtain ⟨s, hsm, he⟩ := hs st hm
    have := hF.slot_ge hsm
    have := hK _ hk
    rw [he] at this
    bomega

theorem PendsFr.nil {M : Mem} {m₀' : Mem} {S' : List Scope} (hF : FrB true L m₀' a S' M)
    (hK : ∀ b, K b → b < m₀'.next) : PendsFr L a K [] M := ⟨m₀', S', hF, hK, by simp⟩

/-- **`A && B` over the frame, stores pending** (`reach_andG`): the operands' pending stores are
into the frame's slots (`PendsFr`); the stores the result leaves pending are live and
unprotected, so it is an operand of `reach_andG`/`reach_orG` in turn. -/
theorem reach_vcg_andP {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {Pre : Mem → List Event → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hIK : IKeep I K)
    (hA : OpReach L E I W Q a A Pre PA)
    (hAF : ∀ z ps M log, PA z ps M log → PendsFr L a K ps M)
    (hB : ∀ z ps M log M₁, PA z ps M log → PendsFired ps M M₁ → z ≠ 0 →
      OpReach L E I W Q a B (fun M' log' => M' = M₁ ∧ log' = log) (PB M₁ log))
    (hBF : ∀ M₁ log₁ y psB MB log', PB M₁ log₁ y psB MB log' → PendsFr L a K psB MB) :
    OpReach L E I W Q a (.mk (.logAnd A B) ty cat l) Pre fun r ps' M' log' =>
      (PendsLive ps' M' ∧ PendsOut K ps') ∧
      ((∃ ps M, PA 0 ps M log' ∧ PendsFired ps M M' ∧ ps' = [] ∧ r = 0) ∨
      ∃ z ps M M₁ log₁ y psB MB psf, PA z ps M log₁ ∧ PendsFired ps M M₁ ∧ z ≠ 0 ∧
        PB M₁ log₁ y psB MB log' ∧ psB.Perm (psf ++ ps') ∧ PendsFired psf MB M' ∧
        r = if y ≠ 0 then 1 else 0) := by
  refine (reach_andG (PB := PB) hIK hA (fun z ps M log h => (hAF z ps M log h).live) hB
    (fun M₁ log₁ y psB MB log' h => (hBF M₁ log₁ y psB MB log' h).live)).mono ?_
  rintro r ps' M' log' h
  refine ⟨?_, h⟩
  rcases h with ⟨_, _, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, psB, MB, psf, -, -, -, hPB, hperm, hpf, -⟩
  · exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · obtain ⟨hl, ho⟩ := (hBF _ _ _ _ _ _ hPB).live
    exact ⟨hl.perm_after hperm hpf, ho.perm_after hperm⟩

/-- **`A || B` over the frame, stores pending** (`reach_orG`). -/
theorem reach_vcg_orP {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {Pre : Mem → List Event → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hIK : IKeep I K)
    (hA : OpReach L E I W Q a A Pre PA)
    (hAF : ∀ z ps M log, PA z ps M log → PendsFr L a K ps M)
    (hB : ∀ ps M log M₁, PA 0 ps M log → PendsFired ps M M₁ →
      OpReach L E I W Q a B (fun M' log' => M' = M₁ ∧ log' = log) (PB M₁ log))
    (hBF : ∀ M₁ log₁ y psB MB log', PB M₁ log₁ y psB MB log' → PendsFr L a K psB MB) :
    OpReach L E I W Q a (.mk (.logOr A B) ty cat l) Pre fun r ps' M' log' =>
      (PendsLive ps' M' ∧ PendsOut K ps') ∧
      ((∃ z ps M, PA z ps M log' ∧ PendsFired ps M M' ∧ z ≠ 0 ∧ ps' = [] ∧ r = 1) ∨
      ∃ ps M M₁ log₁ y psB MB psf, PA 0 ps M log₁ ∧ PendsFired ps M M₁ ∧ PB M₁ log₁ y psB MB log' ∧
        psB.Perm (psf ++ ps') ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0) := by
  refine (reach_orG (PB := PB) hIK hA (fun z ps M log h => (hAF z ps M log h).live) hB
    (fun M₁ log₁ y psB MB log' h => (hBF M₁ log₁ y psB MB log' h).live)).mono ?_
  rintro r ps' M' log' h
  refine ⟨?_, h⟩
  rcases h with ⟨_, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, psB, MB, psf, -, -, hPB, hperm, hpf, -⟩
  · exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · obtain ⟨hl, ho⟩ := (hBF _ _ _ _ _ _ hPB).live
    exact ⟨hl.perm_after hperm hpf, ho.perm_after hperm⟩
end

/-! ### `(x = R) op B`, `R` pure -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act} {m₀ : Mem}

/-- **`(x = R) op B` is an operand** (`OpReach`), `R` and `B` pure, `R` of value `z` and `B` of
value `y` at `m₀`, `x` an integer variable whose cell is `bx` (`AsgVar`), `B`'s loads avoiding
`bx` and its values kept by the store. Its value compares `z` with `y`; the store of `z` is still
pending at the end (memory `m₀`) or made (`PendsFired`). `B` may be evaluated in any part
before, between or after the assignment and the store: in `(x = C) >= y` the store may lift out
of the comparison before `y` is read. -/
theorem OpReach.asgPureCmp (hIK : IKeep I K) {lhs R B : Ast.Expr} {ty tyc : QualType} {cat catc : ValueCat}
    {loc lc : SrcPos} {o : CmpOp} {kc : CmpKind} {fe : Bool} {bx n : Nat} {sg : Bool} {al : Nat} {y z : Int}
    {log₀ : List Event} (hkc : cmpIsInt kc) (hkx : ¬ K bx) (hlv : AsgVar ⟨L, a⟩ m₀ lhs bx n sg al)
    (hRv : pureVal ⟨L, a⟩ m₀ R = some z) (hBv : pureVal ⟨L, a⟩ m₀ B = some y) (hav : LoadsAvoid ⟨L, a⟩ m₀ bx B)
    (hag : ∀ e₀, Sub e₀ B → ValsAgree ⟨L, a⟩ (storeMem m₀ bx n z) m₀ e₀) :
    OpReach L E I W Q a (.mk (.cmp o kc (.mk (.assign lhs R) ty cat loc) B fe) tyc catc lc)
      (fun M log => M = m₀ ∧ log = log₀) fun r ps M' log' => log' = log₀ ∧
        r = (if cmpNum o z y then 1 else 0) ∧
        ((ps = [asgPend bx n z] ∧ M' = m₀) ∨ (ps = [] ∧ PendsFired [asgPend bx n z] m₀ M')) := by
  intro w c kk stk M log hc hstk hw ⟨hM, hl⟩ hI hcont
  subst M log
  let S : ACallCmp := ⟨lhs, R, ty, o, kc, .mk (.assign lhs R) ty cat loc, B, fe, tyc, bx, n, sg, al, z, y⟩
  have hSo : S.OK L a m₀ m₀ := ⟨hkc, hlv, hBv, hav, fun _ _ => ⟨rfl, rfl, rfl⟩, hag⟩
  have hst : ∀ xs body v ty' cat' loc', (Ast.Expr.mk (.cmp o kc (.mk (.assign lhs R) ty cat loc) B fe) tyc catc lc) ≠
      .mk (.stmtExpr xs body v) ty' cat' loc' := by intros; simp
  refine reach_wsteps hw hc rfl (by simp [NotPend]) (fun r₀ x r' hp => ?_) (fun r₀ x r' hp => ?_)
    not_exprConflict_src ⟨_, _, _, _, .here, rfl, Red.unfold (n := .cmp o kc (.mk (.assign lhs R) ty cat loc) B fe) rfl⟩
    hI fun r₀ x r' m' hp hr => ?_
  · obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src hst
  · obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src hst
  obtain ⟨rfl, rfl⟩ := plug_src hp
  obtain ⟨es', hk, rfl, hm⟩ := red_src_spine (n := .cmp _ _ _ _ _) trivial hr
  subst m'
  simp [kidsOf] at hk; subst hk
  refine reach_acPost (S := S) hIK hSo hkx hw hc ?_ w _ _
    ⟨_, _, rfl, .asrc rfl (.inl (show (pureVal ⟨L, a⟩ m₀ R).isSome by rw [hRv]; rfl)) hRv,
      .src (.inl (show (pureVal ⟨L, a⟩ m₀ B).isSome by rw [hBv]; rfl)), TAvoid.src⟩
    (hIK.same rfl rfl hI)
  rintro V' M₃ fp₃ (⟨hP, rfl⟩ | ⟨rfl, rfl⟩) hI₃
  · exact hcont _ _ V' (.inl rfl) hP _ fp₃ _ log₀ ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ hI₃
  · obtain ⟨blk, hbk, hokc⟩ := hlv.cell
    refine hcont _ [] _ (.inl rfl) (.nil _) _ fp₃ _ log₀ ⟨rfl, rfl, .inr ⟨rfl, ?_⟩⟩ hI₃
    refine .fire 0 _ rfl (by simpa [asgPend] using hbk) hokc.2.1 ?_
    rw [asgPend_update (b := bx) (n := n) (v := z) hbk]
    exact .nil _
end

/-! ### The frame's integer slots as assignment targets -/

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **An integer slot's variable is an assignment target** (`AsgVar`). -/
theorem FrB.asgVar (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat}
    {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al))
    {l : SrcPos} : AsgVar ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) s.b n sg al :=
  have h := hF.asg hl hlay hlo (rhs := constE 0) (v := 0) rfl
  ⟨h.var, h.cell⟩

/-- The slot named `x` after its value is updated. -/
theorem look_upd_self {S : List Scope} {x : String} {s : Slot} {v : SV} (h : look S x = some s) :
    look (upd S x v) x = some { s with v := v } := by
  have hx := (lookL_mem h).2
  unfold look at *; rw [flat_upd]; unfold lookL updL at *
  rw [List.find?_map]
  have : ((fun t : Slot => t.x == x) ∘ fun t : Slot => if t.x = x then { t with v := v } else t) =
      fun t => t.x == x := by
    funext t; by_cases ht : t.x = x <;> simp [ht]
  rw [this, h]; simp [hx]

/-- **A store into a slot is into the frame's slots** (`PendsFr`). -/
theorem FrB.pendsFr {K : BlockId → Prop} (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) {x : String}
    {s : Slot} (hl : look S x = some s) (n : Nat) (v : Int) : PendsFr L A K [asgPend s.b n v] M :=
  ⟨m₀, S, hF, hK, by simpa [asgPend] using ⟨s, (lookL_mem hl).1, rfl⟩⟩
end

/-! ### Chains of `||` and `&&` -/

/-- Firing `psf` then `ps'` fires `psf ++ ps'`. -/
theorem PendsFired.append {psf ps' : List PendStore} {M M' M₂ : Mem} (h : PendsFired psf M M')
    (h' : PendsFired ps' M' M₂) : PendsFired (psf ++ ps') M M₂ := by
  induction h with
  | nil => simpa using h'
  | @fire qs M M' blk i st hi hb ha _ ih =>
    have hlt : i < qs.length := (List.getElem?_eq_some_iff.mp hi).1
    refine .fire i st (by rw [List.getElem?_append_left hlt]; exact hi) hb ha ?_
    rw [List.eraseIdx_append_of_lt_length hlt]
    exact ih h'

/-- The stores `psB` of an operand, of which `psf` fired and `ps'` are left: firing `ps'` too
fires `psB`. -/
theorem PendsFired.perm_append {psB psf ps' : List PendStore} {M M' M₂ : Mem} (hp : psB.Perm (psf ++ ps'))
    (h : PendsFired psf M M') (h' : PendsFired ps' M' M₂) : PendsFired psB M M₂ :=
  (h.append h').perm hp

/-- **A left-nested chain of `||`**: `((A || B₁) || B₂) ..`. -/
def orChain : Ast.Expr → List (Ast.Expr × QualType × ValueCat × SrcPos) → Ast.Expr
  | A, [] => A
  | A, (B, ty, cat, l) :: Ds => orChain (.mk (.logOr A B) ty cat l) Ds

/-- **A left-nested chain of `&&`**. -/
def andChain : Ast.Expr → List (Ast.Expr × QualType × ValueCat × SrcPos) → Ast.Expr
  | A, [] => A
  | A, (B, ty, cat, l) :: Ds => andChain (.mk (.logAnd A B) ty cat l) Ds

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **The result of an `||` chain of `n` operands** under the invariants `Inv i` (operand `i`
runs from a memory where `Inv i` holds), the operands' results `P i`: the stores left pending
are live and unprotected; at `0`, `Inv n` holds once they fire; otherwise an operand `i` gave a
nonzero value from a memory where `Inv i` held, at the chain's final trace, its stores `ps₀` the
ones fired since (`psf`, from its memory to the chain's) and the ones left (`ps`). -/
def OrCR (K : BlockId → Prop) (Inv : Nat → Mem → List Event → Prop)
    (P : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop) (n : Nat) :
    Int → List PendStore → Mem → List Event → Prop := fun r ps M' lg' =>
  (PendsLive ps M' ∧ PendsOut K ps) ∧ (r = 0 → ∀ M₁, PendsFired ps M' M₁ → Inv n M₁ lg') ∧
    (r ≠ 0 → ∃ i < n, ∃ M lg z ps₀ M₀ psf, Inv i M lg ∧ P i M lg z ps₀ M₀ lg' ∧ z ≠ 0 ∧
      ps₀.Perm (psf ++ ps) ∧ PendsFired psf M₀ M')

/-- **The result of an `&&` chain**: at a nonzero value, `Inv n` holds once the stores left
pending fire; at `0`, an operand `i` gave `0` from a memory where `Inv i` held, at the chain's
final trace, with its stores' history as in `OrCR`. -/
def AndCR (K : BlockId → Prop) (Inv : Nat → Mem → List Event → Prop)
    (P : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop) (n : Nat) :
    Int → List PendStore → Mem → List Event → Prop := fun r ps M' lg' =>
  (PendsLive ps M' ∧ PendsOut K ps) ∧ (r ≠ 0 → ∀ M₁, PendsFired ps M' M₁ → Inv n M₁ lg') ∧
    (r = 0 → ∃ i < n, ∃ M lg ps₀ M₀ psf, Inv i M lg ∧ P i M lg 0 ps₀ M₀ lg' ∧
      ps₀.Perm (psf ++ ps) ∧ PendsFired psf M₀ M')

theorem orChain_aux (hIK : IKeep I K) {Inv : Nat → Mem → List Event → Prop}
    {P : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop} {n : Nat}
    (hFr : ∀ i M lg r ps M' lg', i < n → Inv i M lg → P i M lg r ps M' lg' → PendsFr L a K ps M')
    (hInv : ∀ i M lg ps M' lg' M₁, i < n → Inv i M lg → P i M lg 0 ps M' lg' → PendsFired ps M' M₁ →
      Inv (i + 1) M₁ lg') :
    ∀ (Ds : List (Ast.Expr × QualType × ValueCat × SrcPos)) (k : Nat) (A : Ast.Expr)
      (QA : Mem → List Event → Int → List PendStore → Mem → List Event → Prop),
      k + 1 + Ds.length = n →
      (∀ j D, (Ds.map (·.1))[j]? = some D → ∀ M lg, Inv (k + 1 + j) M lg →
        OpReach L E I W Q a D (fun M' lg' => M' = M ∧ lg' = lg) (P (k + 1 + j) M lg)) →
      (∀ M lg, Inv 0 M lg → OpReach L E I W Q a A (fun M' lg' => M' = M ∧ lg' = lg) (QA M lg)) →
      (∀ M lg r ps M' lg', Inv 0 M lg → QA M lg r ps M' lg' → OrCR K Inv P (k + 1) r ps M' lg') →
      ∀ M lg, Inv 0 M lg → OpReach L E I W Q a (orChain A Ds) (fun M' lg' => M' = M ∧ lg' = lg)
        (OrCR K Inv P n) := by
  intro Ds
  induction Ds with
  | nil =>
    intro k A QA hn _ hA hQ M lg hM
    simp at hn; subst hn
    exact (hA M lg hM).mono fun r ps M' lg' h => hQ M lg r ps M' lg' hM h
  | cons x Ds ih =>
    obtain ⟨B, ty, cat, l⟩ := x
    intro k A QA hn hDs hA hQ
    have hkn : k + 1 < n := by simp at hn; omega
    have hB := hDs 0 B rfl
    simp only [Nat.add_zero] at hB
    refine ih (k + 1) (.mk (.logOr A B) ty cat l) (fun _ _ => OrCR K Inv P (k + 1 + 1))
      (by simp at hn ⊢; omega) (fun j D hj => by
        have := hDs (j + 1) D (by simpa using hj)
        rwa [show k + 1 + (j + 1) = k + 1 + 1 + j by omega] at this)
      (fun M lg hM => ?_) (fun _ _ _ _ _ _ _ h => h)
    refine (reach_orG (PB := fun M₁ lg₁ y psB MB lg' => Inv (k + 1) M₁ lg₁ ∧ P (k + 1) M₁ lg₁ y psB MB lg') hIK
      (hA M lg hM)
      (fun z ps M' lg' h => (hQ M lg z ps M' lg' hM h).1)
      (fun ps M₀ lg₀ M₁ hq hpf => by
        have hI₁ := (hQ M lg 0 ps M₀ lg₀ hM hq).2.1 rfl M₁ hpf
        exact (hB M₁ lg₀ hI₁).mono fun _ _ _ _ h => ⟨hI₁, h⟩)
      (fun M₁ lg₁ y psB MB lg' h => (hFr _ M₁ lg₁ y psB MB lg' hkn h.1 h.2).live)).mono ?_
    rintro r ps' M' lg' (⟨z, ps, M₀, hq, hpf₀, hz, rfl, rfl⟩ |
      ⟨ps, M₀, M₁, lg₁, y, psB, MB, psf, -, -, ⟨hI₁, hPB⟩, hperm, hpf, rfl⟩)
    · refine ⟨⟨by simp [PendsLive], by simp [PendsOut]⟩, fun h => absurd h (by decide), fun _ => ?_⟩
      obtain ⟨i, hi, Mi, lgi, zi, psi, Mi₀, psfi, hIi, hPi, hzi, hpermi, hpfi⟩ :=
        (hQ M lg z ps M₀ lg' hM hq).2.2 hz
      exact ⟨i, by omega, Mi, lgi, zi, psi, Mi₀, psfi ++ ps, hIi, hPi, hzi, by simpa using hpermi,
        hpfi.append hpf₀⟩
    · obtain ⟨hl, ho⟩ := (hFr _ M₁ lg₁ y psB MB lg' hkn hI₁ hPB).live
      refine ⟨⟨hl.perm_after hperm hpf, ho.perm_after hperm⟩, fun hr M₂ hpf' => ?_, fun hr => ?_⟩
      · rcases Classical.em (y = 0) with hy | hy
        · subst hy
          exact hInv _ M₁ lg₁ psB MB lg' M₂ hkn hI₁ hPB (hpf.perm_append hperm hpf')
        · simp [hy] at hr
      · have hy : y ≠ 0 := by intro hy; simp [hy] at hr
        exact ⟨k + 1, by omega, M₁, lg₁, y, psB, MB, psf, hI₁, hPB, hy, hperm, hpf⟩

/-- **A chain of `||`** (`reach_orG`), `n = Ds.length + 1` operands. Operand `i` is any
`OpReach` from a memory where the invariant `Inv i` holds (`hD`), leaves its stores pending
into the frame's slots (`hFr`), and at `0` gives `Inv (i + 1)` once its stores fire (`hInv`):
the next operand runs from there. An operand that makes a call takes its call's facts from its
`Inv i`, so from the previous operand's result, not from every memory. -/
theorem OpReach.orChain (hIK : IKeep I K) {Inv : Nat → Mem → List Event → Prop}
    {P : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop} {A : Ast.Expr}
    {Ds : List (Ast.Expr × QualType × ValueCat × SrcPos)}
    (hD : ∀ i D, (A :: Ds.map (·.1))[i]? = some D → ∀ M lg, Inv i M lg →
      OpReach L E I W Q a D (fun M' lg' => M' = M ∧ lg' = lg) (P i M lg))
    (hFr : ∀ i M lg r ps M' lg', i < Ds.length + 1 → Inv i M lg → P i M lg r ps M' lg' → PendsFr L a K ps M')
    (hInv : ∀ i M lg ps M' lg' M₁, i < Ds.length + 1 → Inv i M lg → P i M lg 0 ps M' lg' →
      PendsFired ps M' M₁ → Inv (i + 1) M₁ lg') :
    ∀ M lg, Inv 0 M lg → OpReach L E I W Q a (orChain A Ds) (fun M' lg' => M' = M ∧ lg' = lg)
      (OrCR K Inv P (Ds.length + 1)) := by
  refine orChain_aux hIK hFr hInv Ds 0 A (P 0) (by omega) (fun j D hj => ?_) (hD 0 A rfl)
    fun M lg r ps M' lg' hM h => ⟨(hFr 0 M lg r ps M' lg' (by omega) hM h).live, fun hr M₁ hpf => ?_, fun hr => ?_⟩
  · rw [show 0 + 1 + j = j + 1 by omega]; exact hD (j + 1) D (by simpa using hj)
  · subst hr; exact hInv 0 M lg ps M' lg' M₁ (by omega) hM h hpf
  · exact ⟨0, by omega, M, lg, r, ps, M', [], hM, h, hr, by simp, .nil _⟩

theorem andChain_aux (hIK : IKeep I K) {Inv : Nat → Mem → List Event → Prop}
    {P : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop} {n : Nat}
    (hFr : ∀ i M lg r ps M' lg', i < n → Inv i M lg → P i M lg r ps M' lg' → PendsFr L a K ps M')
    (hInv : ∀ i M lg z ps M' lg' M₁, i < n → Inv i M lg → P i M lg z ps M' lg' → z ≠ 0 →
      PendsFired ps M' M₁ → Inv (i + 1) M₁ lg') :
    ∀ (Ds : List (Ast.Expr × QualType × ValueCat × SrcPos)) (k : Nat) (A : Ast.Expr)
      (QA : Mem → List Event → Int → List PendStore → Mem → List Event → Prop),
      k + 1 + Ds.length = n →
      (∀ j D, (Ds.map (·.1))[j]? = some D → ∀ M lg, Inv (k + 1 + j) M lg →
        OpReach L E I W Q a D (fun M' lg' => M' = M ∧ lg' = lg) (P (k + 1 + j) M lg)) →
      (∀ M lg, Inv 0 M lg → OpReach L E I W Q a A (fun M' lg' => M' = M ∧ lg' = lg) (QA M lg)) →
      (∀ M lg r ps M' lg', Inv 0 M lg → QA M lg r ps M' lg' → AndCR K Inv P (k + 1) r ps M' lg') →
      ∀ M lg, Inv 0 M lg → OpReach L E I W Q a (andChain A Ds) (fun M' lg' => M' = M ∧ lg' = lg)
        (AndCR K Inv P n) := by
  intro Ds
  induction Ds with
  | nil =>
    intro k A QA hn _ hA hQ M lg hM
    simp at hn; subst hn
    exact (hA M lg hM).mono fun r ps M' lg' h => hQ M lg r ps M' lg' hM h
  | cons x Ds ih =>
    obtain ⟨B, ty, cat, l⟩ := x
    intro k A QA hn hDs hA hQ
    have hkn : k + 1 < n := by simp at hn; omega
    have hB := hDs 0 B rfl
    simp only [Nat.add_zero] at hB
    refine ih (k + 1) (.mk (.logAnd A B) ty cat l) (fun _ _ => AndCR K Inv P (k + 1 + 1))
      (by simp at hn ⊢; omega) (fun j D hj => by
        have := hDs (j + 1) D (by simpa using hj)
        rwa [show k + 1 + (j + 1) = k + 1 + 1 + j by omega] at this)
      (fun M lg hM => ?_) (fun _ _ _ _ _ _ _ h => h)
    refine (reach_andG (PB := fun M₁ lg₁ y psB MB lg' => Inv (k + 1) M₁ lg₁ ∧ P (k + 1) M₁ lg₁ y psB MB lg') hIK
      (hA M lg hM)
      (fun z ps M' lg' h => (hQ M lg z ps M' lg' hM h).1)
      (fun z ps M₀ lg₀ M₁ hq hpf hz => by
        have hI₁ := (hQ M lg z ps M₀ lg₀ hM hq).2.1 hz M₁ hpf
        exact (hB M₁ lg₀ hI₁).mono fun _ _ _ _ h => ⟨hI₁, h⟩)
      (fun M₁ lg₁ y psB MB lg' h => (hFr _ M₁ lg₁ y psB MB lg' hkn h.1 h.2).live)).mono ?_
    rintro r ps' M' lg' (⟨ps, M₀, hq, hpf₀, rfl, rfl⟩ |
      ⟨z, ps, M₀, M₁, lg₁, y, psB, MB, psf, -, -, -, ⟨hI₁, hPB⟩, hperm, hpf, rfl⟩)
    · refine ⟨⟨by simp [PendsLive], by simp [PendsOut]⟩, fun h => absurd rfl h, fun _ => ?_⟩
      obtain ⟨i, hi, Mi, lgi, psi, Mi₀, psfi, hIi, hPi, hpermi, hpfi⟩ := (hQ M lg 0 ps M₀ lg' hM hq).2.2 rfl
      exact ⟨i, by omega, Mi, lgi, psi, Mi₀, psfi ++ ps, hIi, hPi, by simpa using hpermi, hpfi.append hpf₀⟩
    · obtain ⟨hl, ho⟩ := (hFr _ M₁ lg₁ y psB MB lg' hkn hI₁ hPB).live
      refine ⟨⟨hl.perm_after hperm hpf, ho.perm_after hperm⟩, fun hr M₂ hpf' => ?_, fun hr => ?_⟩
      · have hy : y ≠ 0 := by intro hy; simp [hy] at hr
        exact hInv _ M₁ lg₁ y psB MB lg' M₂ hkn hI₁ hPB hy (hpf.perm_append hperm hpf')
      · rcases Classical.em (y = 0) with hy | hy
        · subst hy
          exact ⟨k + 1, by omega, M₁, lg₁, psB, MB, psf, hI₁, hPB, hperm, hpf⟩
        · simp [hy] at hr

/-- **A chain of `&&`** (`reach_andG`): the same, the next operand running after a nonzero
value. -/
theorem OpReach.andChain (hIK : IKeep I K) {Inv : Nat → Mem → List Event → Prop}
    {P : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop} {A : Ast.Expr}
    {Ds : List (Ast.Expr × QualType × ValueCat × SrcPos)}
    (hD : ∀ i D, (A :: Ds.map (·.1))[i]? = some D → ∀ M lg, Inv i M lg →
      OpReach L E I W Q a D (fun M' lg' => M' = M ∧ lg' = lg) (P i M lg))
    (hFr : ∀ i M lg r ps M' lg', i < Ds.length + 1 → Inv i M lg → P i M lg r ps M' lg' → PendsFr L a K ps M')
    (hInv : ∀ i M lg z ps M' lg' M₁, i < Ds.length + 1 → Inv i M lg → P i M lg z ps M' lg' → z ≠ 0 →
      PendsFired ps M' M₁ → Inv (i + 1) M₁ lg') :
    ∀ M lg, Inv 0 M lg → OpReach L E I W Q a (andChain A Ds) (fun M' lg' => M' = M ∧ lg' = lg)
      (AndCR K Inv P (Ds.length + 1)) := by
  refine andChain_aux hIK hFr hInv Ds 0 A (P 0) (by omega) (fun j D hj => ?_) (hD 0 A rfl)
    fun M lg r ps M' lg' hM h => ⟨(hFr 0 M lg r ps M' lg' (by omega) hM h).live, fun hr M₁ hpf => ?_, fun hr => ?_⟩
  · rw [show 0 + 1 + j = j + 1 by omega]; exact hD (j + 1) D (by simpa using hj)
  · exact hInv 0 M lg r ps M' lg' M₁ (by omega) hM h hr hpf
  · subst hr; exact ⟨0, by omega, M, lg, ps, M', [], hM, h, by simp, .nil _⟩
end

/-! ### The facts of a call after the previous one -/

/-- **A call's facts in a later memory**: the callee and the arguments as before, the memory
sound, the designated function's block as it was, the arguments passable there. -/
theorem CallOK.transport {L : Linked} {a : Act} {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}
    {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val} {m m' : Mem}
    (h : CallOK L a u sym d b fty bg es vs m) (hok : MemOK m') (hb : m'.blocks bg = m.blocks bg)
    (hp : ∀ v ∈ vs, Passable m' v) : CallOK L a u sym d b fty bg es vs m' :=
  ⟨h.callee, h.fit, h.agree, hok, by obtain ⟨blk, h1, h2⟩ := h.fn; exact ⟨blk, hb.trans h1, h2⟩, hp⟩

/-- **A memory fact that depends only on the blocks below `m₀'.next`** (the frame's entry
memory): a callee's precondition's memory part that a call keeping the caller's memory and a
store into a slot of the frame keep. -/
def MemBelow (PM : Mem → Prop) (m₀' : Mem) : Prop :=
  ∀ M M', PM M → (∀ b, b < m₀'.next → M'.blocks b = M.blocks b) → PM M'

theorem memBelow_of_blocks {PM : Mem → Prop} {m₀' : Mem} {b : BlockId} (hb : b < m₀'.next)
    (h : ∀ M M', PM M → M'.blocks b = M.blocks b → PM M') : MemBelow PM m₀' :=
  fun M M' hP he => h M M' hP (he b hb)

theorem MemBelow.and {PM PM' : Mem → Prop} {m₀' : Mem} (h : MemBelow PM m₀') (h' : MemBelow PM' m₀') :
    MemBelow (fun M => PM M ∧ PM' M) m₀' :=
  fun M M' hP he => ⟨h M M' hP.1 he, h' M M' hP.2 he⟩

theorem MemBelow.const {p : Prop} {m₀' : Mem} : MemBelow (fun _ => p) m₀' := fun _ _ h _ => h

/-- **Kept by a call and a store into the frame**: a call keeping the caller's memory (`KeepsOn`)
from `M`, above the entry memory, then a store into a block at or above the entry memory's
`next`. -/
theorem MemBelow.after {PM : Mem → Prop} {m₀' M Mr : Mem} (h : MemBelow PM m₀') (hP : PM M)
    (hle : m₀'.next ≤ M.next) {cs : List PlaceCon} (hk : KeepsOn M Mr [] cs) {bx n : Nat} {z : Int}
    (hbx : m₀'.next ≤ bx) : PM (storeMem Mr bx n z) :=
  h M _ hP fun b hb => by
    rw [storeMem_blocks_ne (by intro he; subst he; bomega)]
    exact hk.old b (by bomega) (by simp)

end VerifiedCC.Logic.VCG
