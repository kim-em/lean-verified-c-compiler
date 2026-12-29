/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbUp
import TrackerTheorems.VCG.IncLt
import TrackerTheorems.VCG.HeapDest

/-!
# `++pa[i]` through an uncommitted ambiguity

`++*(pa + i);` (the shape of `++bucket[v1]` in naugraph.c's `bestcell`; there `bucket` is
already committed when the site runs, see `Examples/IncLAmb.lean`), `pa`'s value an ambiguous
`malloc` result `.amb b₁ b₂ j .whole` (`AmbUp.lean`), its class `j` uncommitted. The pure
layer refuses such a pointer (`addPtr`), so `IncL` does not hold of the lvalue in the
memory before the step. The commit alone does not give it either (the moved pointer may be one
past the end): `IncUp` takes `IncL` in the memory after the commit as a premise, with its own
access and arithmetic facts.

* `IncL.forms`: the forms of `++`/`--` through an lvalue (`ISL`), as `Inc.forms`.
* `AddUp`: `pa + i`'s facts, the offset `y * sz` positive (`AsgUp`'s, without the
  assignment's); `AddUp.red_add`, `AddUp.red_add_exists`, `AddUp.inert_add`: the addition's
  node, which commits the class to `b₂`.
* `IncUp`, `IUF`, `IncUp.forms`, `reach_incLAmb`: the evaluation, the lvalue before its
  addition fires in the first memory (`DPre`), then `ISL` in the memory after the commit.
* `reach_vcg_incLAmb`: over the frame, into a destination (`HeapDest`: a block of the
  environment's heap, or one below the entry memory's `next`), the commit made at both its ends
  (`FrB.commit`) and the store at both (`FrB.setMemDest`), with the choices-only fact
  (`FrB.commit_choices`) and the class committed to `b₂`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The forms of `++` through an lvalue -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType}
  {b off n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}

/-- **The forms of `++`/`--` through an lvalue** (`ISL`). -/
theorem _root_.VerifiedCC.Logic.IncL.forms (ha : IncL ⟨L, a⟩ m lhs inc k ct b off n s al x r kl) {pre fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} :
    Forms L a (ISL ⟨L, a⟩ m pre inc lhs k ct fe ty cat loc b off n (incVal L.target pre kl x r)
      (convInt L.target kl r)) (incW lhs) where
  nc := by
    intro e M h hd
    cases h with
    | src => exact not_exprConflict_src
    | node hl => exact not_exprConflict_single hl
    | pend => exact not_exprConflict_pend
    | done => simp [RExpr.done] at hd
  inert := by
    intro e M h hd r₀ x' r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | node hl =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
    | pend =>
      cases hp with
      | here => exact slot_inert_pend ha.slot
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  inertRet := by
    intro e M h hd r₀ x' r' hp
    cases h with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | node hl =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact ha.inert_node hl
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
    | pend =>
      cases hp with
      | here => exact slot_inert_pend ha.slot
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    | done => simp [RExpr.done] at hd
  step := by
    intro e M h hd r₀ x' r' M' hp hred
    cases h with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.node (.src (good_of_locVal ha.loc)), by simp [incW, Wl, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @node kk hl =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
      · rcases ha.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [incW]⟩
        · exact ⟨.pend, by simp [incW]⟩
      · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
        obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
        have := plug_W hp' hw
        exact ⟨.node (back hx), by simp [incW, Wl]; omega⟩
    | pend =>
      cases hp with
      | here =>
        obtain ⟨rfl, rfl⟩ := slot_red_pend ha.slot hred
        exact ⟨.done, by simp [incW]⟩
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
    | done => simp [RExpr.done] at hd
  ex := by
    intro e M h hd
    cases h with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @node kk hl =>
      cases hdl : kk.done with
      | none =>
        obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
        exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        obtain ⟨_, _, _, hred⟩ := ha.red_exists (pre := pre) (fe := fe) (ty := ty) hl (by simp [hdl]) ha.slot ha.cell
        exact ⟨_, _, _, _, .here, hred, rfl⟩
    | pend =>
      obtain ⟨blk, hb, hok, -⟩ := ha.slot
      exact ⟨_, _, _, _, .here, .pendFire (by simpa [cpdLPend] using hb) hok.2.1, rfl⟩
    | done => simp [RExpr.done] at hd

end

/-! ### The addition -/

/-- **`pa + i`, `pa` an uncommitted ambiguity moved up**: `pa`'s value is `.amb b₁ b₂ j s`,
its class `j` uncommitted; `i`'s value `y` scaled by `sz` is a positive offset, up to and
including one past the end, of the live object `b₂`; the moved pointer is
`.blk b₂ (y * sz) s`. -/
structure AddUp (X : Ctx) (m : Mem) (pa i : Ast.Expr) (sz : Nat) (q : Ptr) (y : Int) (q' : Ptr) : Prop where
  pv : ptrVal X m pa = some q
  iv : pureVal X m i = some y
  amb : ∃ b₁ b₂ j s blk, q = .amb b₁ b₂ j s ∧ m.choiceOf j = none ∧ m.blocks b₂ = some blk ∧ blk.alive = true ∧
    blk.isObject = true ∧ 0 < y * sz ∧ y * sz ≤ blk.size ∧ q' = .blk b₂ (y * sz).toNat s

section
variable {L : Linked} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int} {q' : Ptr}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos}

theorem AddUp.ptrVal₁ (h : AddUp ⟨L, a⟩ m pa i sz q y q') :
    ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc) = some q' := by
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb, hal, hob, hk, hks, rfl⟩ := h.amb
  have hLE := liveLE_commit m (.amb b₁ b₂ j s) true
  have hp₁ := (vals_liveLE_all (X := ⟨L, a⟩) hLE).2.2 _ _ h.pv
  have hi₁ := (vals_liveLE_all (X := ⟨L, a⟩) hLE).1 _ _ h.iv
  have hc : (m.commit (.amb b₁ b₂ j s) true).choiceOf j = some true := PtrTo.choiceOf_commit_self hj
  have hb₁ : (m.commit (.amb b₁ b₂ j s) true).blocks b₂ = some blk := by rw [PtrTo.commit_blocks]; exact hb
  simp only [ptrVal, hp₁, hi₁, Bool.false_eq_true, ↓reduceIte]
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr, hb₁]
  rw [ite_eq_left (by refine ⟨hal, hob, Nat.zero_le _, ?_, ?_⟩ <;> simp <;> omega)]
  simp

/-- Before the addition fires, the addition is one partly evaluated in the memory after the
commit. -/
theorem AddUp.pe₁ (h : AddUp ⟨L, a⟩ m pa i sz q y q') {kr : RExpr} (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) :
    PE ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc) kr := by
  have hv : (ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc)).isSome := by simp [h.ptrVal₁]
  cases hu with
  | src => exact .src (.inr (.inr (.inl hv)))
  | node ha hi => exact .ptrAdd hv (ha.liveLE (liveLE_commit m q true)) (hi.liveLE (liveLE_commit m q true))

/-- **The steps of the addition's node** in the first memory: the commit, to the moved
pointer. -/
theorem AddUp.red_add (h : AddUp ⟨L, a⟩ m pa i sz q y q') {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) {r' : RExpr} {m' : Mem}
    (hr : Red ⟨L, a⟩ (.op (.ptrAdd pa i sz false) rty [ka, ki]) m r' m') :
    m' = m.commit q true ∧ ∃ fp, r' = .val (.ptr q') fp ∧ Reads fp := by
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb, hal, hob, hk, hks, rfl⟩ := h.amb
  cases hr
  case ptrAdd =>
    rename_i q₀ n₀ f₁ f₂ p' _ hpa
    obtain ⟨hq', hf₁⟩ := ha.ptr_inv
    obtain ⟨hn', hf₂⟩ := hi.int_inv
    rw [h.pv] at hq'; cases hq'
    rw [h.iv] at hn'; cases hn'
    simp only [Bool.false_eq_true, ↓reduceIte] at hpa ⊢
    obtain rfl := ptrAdd_ambUp_inv hj hb hal hk hpa
    refine ⟨?_, _, rfl, reads_append hf₁ hf₂⟩
    simp [Mem.commitAdd, show y * (sz : Int) ≠ 0 by omega, show (0 : Int) < y * sz from hk]
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride]
  all_goals exact (getElem_pair_pend ha hi ‹_›).elim

/-- The addition's node has a step in any memory whose blocks read as `m`'s (`ShapeLE`)
with the same choices, when its operands are done. -/
theorem AddUp.red_add_exists (h : AddUp ⟨L, a⟩ m pa i sz q y q') {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) (hda : ka.done.isSome) (hdi : ki.done.isSome) {m₁ : Mem}
    (hsh : ∀ b', ShapeLE m₁ m b')
    (hch : m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep) :
    ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd pa i sz false) rty [ka, ki]) m₁ r' m' := by
  obtain ⟨b₁, b₂, j, s, blk, rfl, hj, hb, hal, hob, hk, hks, rfl⟩ := h.amb
  obtain ⟨q₀, fa, hq₀, hfa, rfl⟩ := ha.done_ptr hda (by simp [h.pv])
  obtain ⟨n₀, fi, hn₀, hfi, rfl⟩ := hi.done_val hdi (by simp [h.iv])
  rw [h.pv] at hq₀; cases hq₀
  rw [h.iv] at hn₀; cases hn₀
  have hj₁ : m₁.choiceOf j = none := by simp only [Mem.choiceOf, hch.1, hch.2]; exact hj
  rcases (hsh b₂).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, -, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hal₁ : blk₁.alive = true := by rw [e3]; exact hal
    have hob₁ : blk₁.isObject = true := by simpa [Block.isObject, e4] using hob
    exact ⟨_, _, .ptrAdd (p' := .blk b₂ (y * sz).toNat s) (noConflict_reads (by simp [hfa, hfi]))
      (by simpa using ptrAdd_ambUp_exists hj₁ h₁ hal₁ hob₁ hk (by rw [e1]; exact hks))⟩

/-- **The addition's node is inert** in the first memory. -/
theorem AddUp.inert_add (h : AddUp ⟨L, a⟩ m pa i sz q y q') {ka ki : RExpr} (ha : PE ⟨L, a⟩ m pa ka)
    (hi : PE ⟨L, a⟩ m i ki) : Inert L a m (.op (.ptrAdd pa i sz false) rty [ka, ki]) :=
  have hI := (PE.ptrAdd (cat := .rvalue) (loc := default)
    (by simp [h.ptrVal₁ (rty := rty) (rcat := .rvalue) (rloc := default)])
    (ha.liveLE (liveLE_commit m q true)) (hi.liveLE (liveLE_commit m q true))).inert
  { hI with
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn =>
        exact hn (h.red_add_exists ha hi (hs.1 _ (by simp)) (hs.1 _ (by simp)) (shapeLE_revealMore hrm)
          (choice_revealMore hrm))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | nullptrAccess hn => cases ka <;> cases ki <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volObj hacc => simp [accessed] at hacc
      | volAgg hacc => simp [accessed] at hacc
      | volBitField hba => simp [bfAccessed] at hba
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => h.red_add_exists ha hi (hs.1 _ (by simp)) (hs.1 _ (by simp)) (fun _ => .refl _ _) ⟨rfl, rfl⟩ }

end

/-! ### `*(pa + i)` before the addition fires -/

/-- The lvalue `*(pa + i)`. -/
abbrev dLhs (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos) (sb : Bool)
    (lty : QualType) (lloc : SrcPos) : Ast.Expr :=
  .mk (.deref (upR pa i sz rty rcat rloc) sb) lty .lvalue lloc

/-- The lvalue `*(pa + i)` before the addition fires, in the first memory. -/
inductive DPre (X : Ctx) (m : Mem) (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos)
    (sb : Bool) (lty : QualType) (lloc : SrcPos) : RExpr → Prop
  | src : DPre X m pa i sz rty rcat rloc sb lty lloc (.src (dLhs pa i sz rty rcat rloc sb lty lloc))
  | node {kr} : UPre X m pa i sz rty rcat rloc kr →
      DPre X m pa i sz rty rcat rloc sb lty lloc (.op (.deref (upR pa i sz rty rcat rloc) sb) lty [kr])

section
variable {L : Linked} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int} {q' : Ptr}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}

theorem DPre.not_done {kk : RExpr} (h : DPre ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc kk) : kk.done = none := by
  cases h <;> rfl

theorem DPre.not_pend {kk : RExpr} (h : DPre ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc kk) :
    ∀ st e, kk ≠ .pend st e := by
  cases h <;> intros <;> simp

/-- Before the addition fires, the lvalue is one partly evaluated in the memory after the
commit. -/
theorem AddUp.dpe₁ (h : AddUp ⟨L, a⟩ m pa i sz q y q') {kk : RExpr}
    (hk : DPre ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc kk) :
    PE ⟨L, a⟩ (m.commit q true) (dLhs pa i sz rty rcat rloc sb lty lloc) kk := by
  have hv : (ptrVal ⟨L, a⟩ (m.commit q true) (upR pa i sz rty rcat rloc)).isSome := by simp [h.ptrVal₁]
  cases hk with
  | src => exact .src (good_of_locVal (q := q') (by simp only [locVal]; exact h.ptrVal₁))
  | node hu => exact .deref hv (h.pe₁ hu)

/-- A step of an increment or dereference node over one operand that is neither a pending store
nor a bit-field node has the operand done. -/
theorem red_single_done {X : Ctx} {nd : ExprNode} {ty : QualType} {kk r' : RExpr} {m₀ m' : Mem}
    (hp : ∀ st e, kk ≠ .pend st e) (hbf : ∀ x c i bty ks, kk ≠ .op (.bitField x c i) bty ks) (hred : Red X (.op nd ty [kk]) m₀ r' m')
    (hnd : (∃ pre inc l k ct fe, nd = .incDec pre inc l k ct fe) ∨ ∃ e sb, nd = .deref e sb) :
    kk.done.isSome := by
  generalize he : RExpr.op nd ty [kk] = e at hred
  induction hred generalizing kk with
  | defer _ _ _ _ _ _ _ _ ih => exact ih hp hbf he
  | @pendLift n ty' kids i' st k' m _ hk =>
    cases he
    match i', hk with
    | 0, hk => cases hk; exact absurd rfl (hp _ _)
  | _ =>
    first
    | (cases he; done)
    | (cases he; simp_all [RExpr.done]; done)
    | (cases he; exact absurd rfl (hbf _ _ _ _ _))
    | (cases he; rcases hnd with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h)

/-- **The deref node is inert** in the first memory before the addition fires. -/
theorem AddUp.inert_deref (h : AddUp ⟨L, a⟩ m pa i sz q y q') {kr : RExpr}
    (hu : UPre ⟨L, a⟩ m pa i sz rty rcat rloc kr) :
    Inert L a m (.op (.deref (upR pa i sz rty rcat rloc) sb) lty [kr]) :=
  have hI := (PE.deref (sb := sb) (t := lty) (l := default)
    (by simp [h.ptrVal₁ (rty := rty) (rcat := rcat) (rloc := rloc)]) (h.pe₁ hu)).inert
  have hnd : ¬ kr.done.isSome := by simp [hu.not_done]
  { hI with
    notUB := by
      intro hu'
      cases hu' with
      | placed _ hs _ => exact hnd (hs.1 _ (by simp))
      | picked _ _ _ hs _ => exact hnd (hs.1 _ (by simp))
      | bitField _ hbf _ => cases hbf
      | _ => cases hu <;> simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
    slice := fun hs => absurd (hs.1 _ (by simp)) hnd }

end

/-! ### The increment -/

/-- **`++*(pa + i)`, `pa` an uncommitted ambiguity moved up**: the addition's facts
(`AddUp`), the moved pointer `.blk b₂ off .whole`, and the increment's (`IncL`) in the memory
after the commit. -/
structure IncUp (X : Ctx) (m : Mem) (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos)
    (sb : Bool) (lty : QualType) (lloc : SrcPos) (q : Ptr) (y : Int) (inc : Bool) (k : ArithKind) (ct : QualType)
    (b off n : Nat) (s : Bool) (al : Nat) (x r : Int) (kl : IntKind) : Prop where
  add : AddUp X m pa i sz q y (.blk b off .whole)
  post : IncL X (m.commit q true) (dLhs pa i sz rty rcat rloc sb lty lloc) inc k ct b off n s al x r kl

/-- **The forms of the evaluation**: the source, the node with its operand before the
addition fires, all in `m`; then `ISL` in `m₁`, the memory after the commit. -/
inductive IUF (X : Ctx) (m m₁ : Mem) (pa i : Ast.Expr) (sz : Nat) (rty : QualType) (rcat : ValueCat) (rloc : SrcPos)
    (sb : Bool) (lty : QualType) (lloc : SrcPos) (pre inc : Bool) (k : ArithKind) (ct : QualType) (fe : Bool)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b off n : Nat) (v w : Int) : RExpr → Mem → Prop
  | src : IUF X m m₁ pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b off n v w
      (.src (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty cat loc)) m
  | pre {kk} : DPre X m pa i sz rty rcat rloc sb lty lloc kk →
      IUF X m m₁ pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b off n v w
        (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty [kk]) m
  | post {e M} : ISL X m₁ pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe ty cat loc b off n v w e M →
      IUF X m m₁ pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b off n v w e M

section
variable {L : Linked} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}
  {inc : Bool} {k : ArithKind} {ct : QualType} {b off n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}
  {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **The increment's node is inert** in the first memory before the addition fires. -/
theorem IncUp.inert_pre (h : IncUp ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc k ct b off n s al x r kl)
    {kk : RExpr} (hk : DPre ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc kk) :
    Inert L a m (.op (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) k ct fe) ty [kk]) :=
  have hI := h.post.inert_node (pre := pre) (fe := fe) (ty := ty) (h.add.dpe₁ hk)
  have hnd : ¬ kk.done.isSome := by simp [hk.not_done]
  { hI with
    notUB := by
      intro hu'
      cases hu' with
      | placed _ hs _ => exact hnd (hs.1 _ (by simp))
      | picked _ hrc _ =>
        obtain ⟨_, _, _, _, hrt, -⟩ := hrc
        cases hk <;> simp [readTarget] at hrt
      | volObj hacc => cases hk <;> simp [accessed] at hacc
      | volAgg hacc => cases hk <;> simp [accessed] at hacc
      | nullptrAccess hn => cases hk <;> simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf; cases hk
      | volBitField hba => exact bfAccessed_incDec_PE (h.add.dpe₁ hk) hba
      | volVa hva => cases hk <;> simp [vaAccessed] at hva
    slice := fun hs => absurd (hs.1 _ (by simp)) hnd }

/-- **The forms of the evaluation** (`IUF`). -/
theorem IncUp.forms (h : IncUp ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc k ct b off n s al x r kl) :
    Forms L a (IUF ⟨L, a⟩ m (m.commit q true) pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b off n
      (incVal L.target pre kl x r) (convInt L.target kl r)) (incW (dLhs pa i sz rty rcat rloc sb lty lloc)) where
  nc := by
    intro e M hF hd
    cases hF with
    | src => exact not_exprConflict_src
    | pre hk => exact not_exprConflict_single (h.add.dpe₁ hk)
    | post h' => exact (h.post.forms).nc h' hd
  inert := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
    | pre hk =>
      rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
      · exact h.inert_pre hk
      · cases hk with
        | src => obtain ⟨rfl, -⟩ := plug_src hp'; exact inert_src (by intros; simp)
        | node hu =>
          rcases plug_single hp' with ⟨rfl, -⟩ | ⟨_, hp'', -⟩
          · exact h.add.inert_deref hu
          · cases hu with
            | src => obtain ⟨rfl, -⟩ := plug_src hp''; exact inert_src (by intros; simp)
            | node ha hi =>
              rcases plug_pair hp'' with ⟨rfl, -⟩ | ⟨_, hp₃, -⟩ | ⟨_, hp₃, -⟩
              · exact h.add.inert_add ha hi
              · obtain ⟨_, he₀, -⟩ := plug_PE hp₃ ha; exact he₀.inert
              · obtain ⟨_, he₀, -⟩ := plug_PE hp₃ hi; exact he₀.inert
    | post h' => exact (h.post.forms).inert h' hd hp
  inertRet := by
    intro e M hF hd r₀ x' r' hp
    cases hF with
    | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
    | pre hk =>
      rcases plugRet_single hp with rfl | ⟨_, hp'⟩
      · exact h.inert_pre hk
      · cases hk with
        | src => obtain ⟨rfl, -⟩ := plugRet_src hp'; exact inert_src (by intros; simp)
        | node hu =>
          rcases plugRet_single hp' with rfl | ⟨_, hp''⟩
          · exact h.add.inert_deref hu
          · cases hu with
            | src => obtain ⟨rfl, -⟩ := plugRet_src hp''; exact inert_src (by intros; simp)
            | node ha hi =>
              rcases plugRet_pair hp'' with rfl | ⟨_, hp₃⟩ | ⟨_, hp₃⟩
              · exact h.add.inert_add ha hi
              · obtain ⟨_, he₀⟩ := plugRet_PE hp₃ ha; exact he₀.inert
              · obtain ⟨_, he₀⟩ := plugRet_PE hp₃ hi; exact he₀.inert
    | post h' => exact (h.post.forms).inertRet h' hd hp
  step := by
    intro e M hF hd r₀ x r' M' hp hred
    cases hF with
    | src =>
      obtain ⟨rfl, rfl⟩ := plug_src hp
      cases hred with
      | unfold hk =>
        simp [kidsOf] at hk; subst hk
        exact ⟨.pre .src, by simp [incW, Wl, W]⟩
      | vmUnfold hk => simp [vmKids] at hk
    | @pre kk hk =>
      rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp', rfl⟩
      · exact absurd (red_single_done hk.not_pend (by cases hk <;> simp) hred (.inl ⟨_, _, _, _, _, _, rfl⟩)) (by simp [hk.not_done])
      · cases hk with
        | src =>
          obtain ⟨rfl, rfl⟩ := plug_src hp'
          cases hred with
          | unfold hk =>
            simp [kidsOf] at hk; subst hk
            exact ⟨.pre (.node .src), by simp [incW, Wl, W, ew]⟩
          | vmUnfold hk => simp [vmKids] at hk
        | @node kr hu =>
          rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨kr', hp'', rfl⟩
          · exact absurd (red_single_done hu.not_pend (by cases hu <;> simp) hred (.inr ⟨_, _, rfl⟩)) (by simp [hu.not_done])
          · cases hu with
            | src =>
              obtain ⟨rfl, rfl⟩ := plug_src hp''
              cases hred with
              | unfold hk =>
                simp [kidsOf] at hk; subst hk
                exact ⟨.pre (.node (.node (.src (.inr (.inr (.inl (by simp [h.add.pv])))))
                  (.src (.inl (by simp [h.add.iv]))))), by simp [incW, Wl, W, ew]⟩
              | vmUnfold hk => simp [vmKids] at hk
            | @node ka ki ha hi =>
              rcases plug_pair hp'' with ⟨rfl, rfl⟩ | ⟨ka', hp₃, rfl⟩ | ⟨ki', hp₃, rfl⟩
              · obtain ⟨rfl, fp, rfl, hfp⟩ := h.add.red_add ha hi hred
                exact ⟨.post (.node (.deref (by simp [h.add.ptrVal₁]) (.ptr h.add.ptrVal₁ hfp))),
                  by simp [incW, Wl, W]⟩
              · obtain ⟨e₀, he₀, back⟩ := plug_PE hp₃ ha
                obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
                have := plug_W hp₃ hw
                exact ⟨.pre (.node (.node (back hx) hi)), by simp [incW, Wl, W]; omega⟩
              · obtain ⟨e₀, he₀, back⟩ := plug_PE hp₃ hi
                obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
                have := plug_W hp₃ hw
                exact ⟨.pre (.node (.node ha (back hx))), by simp [incW, Wl, W]; omega⟩
    | post h' =>
      obtain ⟨h'', hw⟩ := (h.post.forms).step h' hd hp hred
      exact ⟨.post h'', hw⟩
  ex := by
    intro e M hF hd
    cases hF with
    | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
    | @pre kk hk =>
      cases hk with
      | src => exact ⟨_, _, _, _, .kid (i := 0) rfl .here, .unfold rfl, rfl⟩
      | @node kr hu =>
        cases hu with
        | src => exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl .here), .unfold rfl, rfl⟩
        | @node ka ki ha hi =>
          cases hda : ka.done with
          | none =>
            obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red ha hda
            exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl hp)), hred,
              he₀.not_builtin⟩
          | some _ =>
            cases hdi : ki.done with
            | none =>
              obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hi hdi
              exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl hp)), hred,
                he₀.not_builtin⟩
            | some _ =>
              obtain ⟨r', m', hred⟩ := h.add.red_add_exists (rty := rty) ha hi (by simp [hda]) (by simp [hdi])
                (fun _ => .refl _ _) ⟨rfl, rfl⟩
              exact ⟨_, _, _, _, .kid (i := 0) rfl (.kid (i := 0) rfl .here), hred, rfl⟩
    | post h' => exact (h.post.forms).ex h' hd

/-- The done forms: the expression's value `v`, and the bytes of `w` (the new value, which for a
postfix increment differs from `v`) stored in the memory after the commit. -/
theorem IUF.done_inv {m₁ : Mem} {v w : Int} {e : RExpr} {M : Mem}
    (h : IUF ⟨L, a⟩ m m₁ pa i sz rty rcat rloc sb lty lloc pre inc k ct fe ty cat loc b off n v w e M)
    (hd : e.done.isSome) : ∃ fp, e = .val (.int v) fp ∧ M = setMem m₁ b off (cpdLBytes n w) := by
  cases h with
  | post h' =>
    cases h' with
    | done => exact ⟨_, rfl, rfl⟩
    | _ => simp [RExpr.done] at hd
  | _ => simp [RExpr.done] at hd

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {a : Act} {m : Mem} {pa i : Ast.Expr} {sz : Nat} {q : Ptr} {y : Int}
  {rty : QualType} {rcat : ValueCat} {rloc : SrcPos} {sb : Bool} {lty : QualType} {lloc : SrcPos}
  {inc : Bool} {kd : ArithKind} {ct : QualType} {b off n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}
  {pre fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame}

/-- **`++*(pa + i);` with `pa` an uncommitted ambiguity moved up** (`IncUp`) evaluates
silently, the class committed and the new value's bytes written, into a block not
protected. -/
theorem reach_incLAmb (hIK : IKeep I K)
    (h : IncUp ⟨L, a⟩ m pa i sz rty rcat rloc sb lty lloc q y inc kd ct b off n s al x r kl) (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k a
      stk m, log))
    (hk : I (.stmt .null k a stk (setMem (m.commit q true) b off (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k a stk (setMem (m.commit q true) b off (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k a stk m,
        log) :=
  reach_formsStmt hIK (h.forms (pre := pre) (fe := fe) (ty := ty) (cat := cat) (loc := loc)) .src
    (fun _ _ hF hd => by obtain ⟨fp, rfl, -⟩ := hF.done_inv hd; exact ⟨_, _, rfl⟩)
    (fun _ _ hF => by
      have e : (m.commit q true).blocks = m.blocks := PtrTo.commit_blocks m q true
      have hc : Kept K m (m.commit q true) :=
        ⟨fun b blk' hb => .inr ⟨blk', by rw [← e]; exact hb, rfl, fun _ => rfl⟩,
          fun b blk hb => ⟨blk, by rw [e]; exact hb⟩, Nat.le_of_eq (commit_next m q true).symm⟩
      cases hF with
      | post h' =>
        cases h' with
        | done => exact Kept.trans hc (Kept.setMem hK _ _)
        | _ => exact hc
      | _ => exact Kept.refl _)
    hI (fun _ _ hF hd hI' => by obtain ⟨fp, rfl, rfl⟩ := hF.done_inv hd; exact hk hI')

variable {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **`++*(pa + i);` into a destination block, `pa` an uncommitted ambiguity moved up** (the
shape of `++bucket[v1];` with the class not yet committed and `v1 > 0`; module documentation):
`b` a block of the environment's heap or one below the entry memory's `next` (`HeapDest`). The
continuation gets the frame after the commit, made at both its ends, and the store
(`FrB.setMemDest`); the choices-only fact for the memory just before the store
(`FrB.commit_choices`: the committed memories are `M` and `m₀` with one new choice table `f`
that keeps `m₀`'s recorded choices); and the class committed to its upper block. -/
theorem reach_vcg_incLAmb (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (h : IncUp ⟨L, A⟩ M pa i sz rty rcat rloc sb lty lloc q y inc kd ct b off n s al x r kl) (hd : HeapDest m₀ M b)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k A
      stk M, log))
    (hc : FrB heap L (VerifiedCC.Logic.setMem (m₀.commit q true) b off (cpdLBytes n (convInt L.target kl r))) A S
        (VerifiedCC.Logic.setMem (M.commit q true) b off (cpdLBytes n (convInt L.target kl r))) →
      (∃ f, M.commit q true = { M with ambChoice := f } ∧ m₀.commit q true = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      (∀ b', K b' → b' < (m₀.commit q true).next) →
      (∃ b₁ j, q = .amb b₁ b j .whole ∧
        (VerifiedCC.Logic.setMem (M.commit q true) b off (cpdLBytes n (convInt L.target kl r))).choiceOf j =
          some true) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem (M.commit q true) b off (cpdLBytes n (convInt L.target kl r))),
        log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem (M.commit q true) b off (cpdLBytes n (convInt L.target kl r))),
          log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.incDec pre inc (dLhs pa i sz rty rcat rloc sb lty lloc) kd ct fe) ty cat loc)) k A stk M,
        log) := by
  obtain ⟨b₁, b₂, j, ps, blk, rfl, hj, -, -, -, -, -, he⟩ := h.add.amb
  cases he
  refine reach_incLAmb hIK h hKb hI fun hI' => hc
    ((hF.commit _ true).setMemDest (hd.congr (PtrTo.commit_blocks M _ true) (commit_next m₀ _ true)) _ _)
    (hF.commit_choices _ true) (by simpa [commit_next] using hK)
    ⟨b₁, j, rfl, by rw [setMem_choiceOf]; exact PtrTo.choiceOf_commit_self hj⟩ hI'

end

end VerifiedCC.Logic.VCG
