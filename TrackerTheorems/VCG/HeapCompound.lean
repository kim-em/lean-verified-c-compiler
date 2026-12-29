/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.Logic.CompoundCall

/-!
# Compound assignments whose right operand may read through heap pointers

`x op= e;` (C17 6.5.16.2) for a non-volatile integer variable `x`, as
`reach_compoundStmt`'s, with `e` of the fragment (`HFrag`), which may
read through the pointer cells `E` (bestcell's, naugraph.c:584,
`setword1 |= workset[i] & gp[i];` with `gp` a row pointer derived from
the heap-allocated graph `g`; the rule also admits cells whose pointer
is still an unresolved ambiguity, which on bestcell's path is already
settled). The node's steps are those of `VerifiedCCLogic.Compound`'s,
for a right operand given by its value (`CpdV`, `RV`,
`TrackerTheorems.Logic.CompoundCall`): `e` runs in the real memory, its
tree related (`RRel`) to a partly evaluated tree of the view (`hview`),
as `reach_assignH`'s operands do, so its value, once done, is the view's
`y` (an integer is related only to itself, `RRel.rv`), it is never
pending and has no call ready (`RRel.not_callReadyIn`). Its steps may
commit a cell's ambiguity (`MStep`), which changes no block, so `x`'s
cell holds `x₀` in every memory satisfying `HInv` (`HInv.blocks`).

The invariant of the evaluation is `CSH`, `CS`'s forms with the right
operand related to the view's and the memory one satisfying `HInv` (a
superset of the memories a run reaches: `HInv` also admits commits the
right operand does not make): the source; the node, `x` not yet located
or located at its block; optionally the node with the read of `x` made
early and held (`Red.compoundRead`); optionally the store deferred
(`Red.defer`); the value, in such a memory with the store applied.

* `reach_compoundH`, `reach_compoundHStmt`: the expression and the
  statement.
* `reach_vcg_compoundHSlot`: `x op= e;` for an integer slot `x`, the
  frame carried (`reach_vcg_compoundSlot`'s heap twin, as
  `reach_vcg_assignHInt` is `reach_vcg_assignInt`'s).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {E : List HCell}

/-- A related tree has no call ready: the fragment has no call. -/
theorem RRel.not_callReadyIn {r rv : RExpr} (h : RRel E r rv) : ¬ CallReadyIn r := by
  rintro (⟨f, args, fty, gen, ty, kids, x, e', hp, -⟩ | ⟨b, args, nm, fe, ty, kids, x, e', -, hp, -⟩) <;>
  · obtain ⟨rv₀, h₀, -⟩ := h.plugE hp
    cases h₀ with | op hn _ => exact not_hnode hn (fun _ _ hf => by cases hf)

/-- **A related right operand of integer value `y` in the view** is one
whose value, once done, is `y` (`RV`). -/
theorem RRel.rv {X : Ctx} {V : Mem} {rhs : Ast.Expr} {kr kv : RExpr} {y : Int} (hrel : RRel E kr kv)
    (hpv : PE X V rhs kv) (hy : pureVal X V rhs = some y) : RV kr y where
  done fp hd := by
    have hdv : kv.done = some fp := by rw [← hrel.done_eq]; exact hd
    obtain ⟨v, fp', hv, hf, rfl⟩ := hpv.done_val (by simp [hdv]) (by simp [hy])
    rw [hy] at hv; cases hv
    cases hrel with
    | val _ =>
      simp only [RExpr.done, Option.some.injEq] at hdv
      subst hdv
      exact ⟨rfl, hf⟩
  notPend _ _ := hrel.not_pend
  notReady := hrel.not_callReadyIn

end

/-- **`lhs op= rhs` with `rhs` of the fragment, possibly reading through
the cells `E` of `m₀`**: `lhs` a non-volatile integer variable whose
cell `b` holds `x` in `m₀` (`CpdV`), `rhs` of value `y` in the view. -/
structure CpdH (X : Ctx) (m₀ : Mem) (E : List HCell) (lhs rhs : Ast.Expr) (o : ArithOp) (k : ArithKind)
    (ct : QualType) (tc fc : ConvKind) (b n : Nat) (s : Bool) (al : Nat) (x y z : Int) (kl : IntKind) : Prop where
  cpd : CpdV X m₀ lhs o k ct tc fc b n s al x y z kl
  cells : HCells m₀ E
  frag : HFrag rhs
  val : pureVal X (hview m₀ E) rhs = some y

section
variable {X : Ctx} {m₀ : Mem} {lhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
  {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

/-- The variable, not yet located or located, is partly evaluated in any
memory. -/
theorem _root_.VerifiedCC.Logic.CpdV.lhs_PE_of (h : CpdV X m₀ lhs o k ct tc fc b n s al x y z kl) {kl' : RExpr}
    (hk : kl' = .src lhs ∨ kl' = .loc (.blk b 0 .whole) []) {m : Mem} : PE X m lhs kl' := by
  obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var
  rcases hk with rfl | rfl
  · exact .src (.inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩))
  · exact .loc hb

/-- The variable partly evaluated is not yet located or located. -/
theorem _root_.VerifiedCC.Logic.CpdV.lhs_form (h : CpdV X m₀ lhs o k ct tc fc b n s al x y z kl) {kl' : RExpr} {m : Mem}
    (hl : PE X m lhs kl') : kl' = .src lhs ∨ kl' = .loc (.blk b 0 .whole) [] := by
  obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var
  rcases hl.var_cases with h | ⟨b', hb', rfl⟩
  · exact .inl h
  · rw [hb] at hb'; cases hb'; exact .inr rfl

end

/-! ### The forms of the evaluation -/

/-- The forms of a compound assignment's evaluation, of node `nd`
(`.compoundAssign`), storing `w` into cell `b` of `n` bytes, its right
operand related to the view's: the forms before the store require
`HInv` of their memory, and `done` applies the store to a memory
satisfying it. -/
inductive CSH (L : Linked) (a : Act) (m₀ : Mem) (E : List HCell) (nd : ExprNode) (lhs rhs : Ast.Expr)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b n : Nat) (w : Int) : RExpr → Mem → Prop
  | src : CSH L a m₀ E nd lhs rhs ty cat loc b n w (.src (.mk nd ty cat loc)) m₀
  | node {m kl kr kv} : HInv m₀ E m → (kl = .src lhs ∨ kl = .loc (.blk b 0 .whole) []) → RRel E kr kv →
      PE ⟨L, a⟩ (hview m₀ E) rhs kv → CSH L a m₀ E nd lhs rhs ty cat loc b n w (.op nd ty [kl, kr]) m
  | held {m kr kv blk} : HInv m₀ E m → RRel E kr kv → PE ⟨L, a⟩ (hview m₀ E) rhs kv → m₀.blocks b = some blk →
      CSH L a m₀ E nd lhs rhs ty cat loc b n w
        (.op nd ty [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m
  | pend {m fp} : HInv m₀ E m → CSH L a m₀ E nd lhs rhs ty cat loc b n w (.pend (incPend b n w) (.val (.int w) fp)) m
  | done {m fp} : HInv m₀ E m → CSH L a m₀ E nd lhs rhs ty cat loc b n w (.val (.int w) fp) (storeMem m b n w)

section
variable {L : Linked} {a : Act} {m₀ : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind}
  {ct : QualType} {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem not_exprConflict_cpdH {m : Mem} {nd : ExprNode} {ty : QualType} {kl kr kv : RExpr}
    (hl : PE ⟨L, a⟩ m lhs kl) (hrel : RRel E kr kv) (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv) :
    ¬ ExprConflict (.op nd ty [kl, kr]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [kl, kr], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hl.reads
      · exact hrel.reads hpv
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hrel.not_exprConflict hpv ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_heldH {nd : ExprNode} {ty : QualType} {p : Ptr} {kr kv : RExpr} {v : Val}
    (hrel : RRel E kr kv) (hpv : PE ⟨L, a⟩ (hview m₀ E) rhs kv) :
    ¬ ExprConflict (.op nd ty [.loc p [], kr, .val v []]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_triple hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨kr', hp', -⟩ | ⟨_, hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [.loc p [], kr, .val v []], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl | rfl
      · exact reads_nil
      · exact hrel.reads hpv
      · exact reads_nil
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · cases (plug_loc hp').1
  · exact hrel.not_exprConflict hpv ⟨n', ty', kids, _, _, hp', hc⟩
  · cases (plug_val hp').1

/-- **The steps of the evaluation.** -/
theorem step_CSH {E' : EnvSpec} {log : List Event} (ha : CpdH ⟨L, a⟩ m₀ E lhs rhs o k ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : CSH L a m₀ E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n (convInt L.target kl z) e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E' log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      CSH L a m₀ E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n (convInt L.target kl z) e' m'' ∧
      cpdW lhs rhs e' < cpdW lhs rhs e := by
  cases h with
  | src =>
    have hin : Inert L a m₀ (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) :=
      inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hr : Good ⟨L, a⟩ (hview m₀ E) rhs := .inl (by simp [ha.val])
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.refl m₀ E) (.inl rfl) (.src ha.frag) (.src hr), by simp [cpdW, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node m kl' kr kv hI hk hrel hpv =>
    have hcv := ha.cpd.of_blocks (M := m') (by rw [hI.blocks])
    have hl : PE ⟨L, a⟩ m' lhs kl' := ha.cpd.lhs_PE_of hk
    have hr : RV kr y := hrel.rv hpv ha.val
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) r₀ x r' →
        Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hcv.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · exact hrel.inert_at ha.cells hI hpv hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) r₀ x r' →
        Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hcv.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · exact hrel.inert_ret ha.cells hI hpv hp'
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ :=
      step_inert hpos hposr (not_exprConflict_cpdH hl hrel hpv) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases hcv.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ | ⟨blk, hb, rfl, rfl⟩
      · exact ⟨.done hI, by simp [cpdW]⟩
      · exact ⟨.pend hI, by simp [cpdW]⟩
      · exact ⟨.held hI hrel hpv (by rw [← hI.blocks]; exact hb), by simp [cpdW]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hI (ha.cpd.lhs_form (back hx)) hrel hpv, by simp [cpdW]; omega⟩
    · obtain ⟨kv', hpv', hrel', hlt, hI'⟩ := hrel.step ha.cells hI hpv hp' hred
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      exact ⟨.node hI' hk hrel' hpv', by simp [cpdW]; omega⟩
  | @held m kr kv blk hI hrel hpv hb =>
    have hcv := ha.cpd.of_blocks (M := m') (by rw [hI.blocks])
    have hr : RV kr y := hrel.rv hpv ha.val
    have hb' : m'.blocks b = some blk := by rw [hI.blocks]; exact hb
    have hlp := hcv.lhs_PE
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hcv.inert_held hr hb'
      · obtain ⟨rfl, -⟩ := plug_loc hp'; exact hlp.inert
      · exact hrel.inert_at ha.cells hI hpv hp'
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) r₀ x r' → Inert L a m' r₀ := by
      intro r₀ x r' hp
      rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hcv.inert_held hr hb'
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; exact hlp.inert
      · exact hrel.inert_ret ha.cells hI hpv hp'
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_heldH hrel hpv) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · rcases hcv.red_held hr hb' hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done hI, by simp [cpdW]⟩
      · exact ⟨.pend hI, by simp [cpdW]⟩
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
    · obtain ⟨kv', hpv', hrel', hlt, hI'⟩ := hrel.step ha.cells hI hpv hp' hred
      have h₁ := hrel.W_eq
      have h₂ := hrel'.W_eq
      exact ⟨.held hI' hrel' hpv' hb, by simp [cpdW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @pend m fp hI =>
    have hcv := ha.cpd.of_blocks (M := m') (by rw [hI.blocks])
    have hpos : ∀ r₀ x₀ r', Plug (.pend (incPend b n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m' r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact hcv.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (incPend b n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m' r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact hcv.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hcv.red_pend hred
      exact ⟨.done hI, by simp [cpdW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_CSH_exists {E' : EnvSpec} {log : List Event}
    (ha : CpdH ⟨L, a⟩ m₀ E lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {e : RExpr} {m' : Mem} {w : Int}
    (h : CSH L a m₀ E (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n w e m') (hd : e.done = none)
    {c : ExprCont} {kc : Cont} {stk : List Frame} : ∃ st, Step L E' log (.expr e c kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node m kl' kr kv hI hk hrel hpv =>
    have hcv := ha.cpd.of_blocks (M := m') (by rw [hI.blocks])
    have hl : PE ⟨L, a⟩ m' lhs kl' := ha.cpd.lhs_PE_of hk
    have hr : RV kr y := hrel.rv hpv ha.val
    have hnc := not_exprConflict_cpdH (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty) hl hrel hpv
    cases hdl : kl'.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrel.exists_red ha.cells hI hpv hdr
        exact step_of_red hnc hb (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨_, _, _, hred⟩ := hcv.red_exists (rhs := rhs) (fe := fe) (ty := ty) hl hr (by simp [hdl])
          (by simp [hdr]) hcv.cell
        exact step_of_red hnc rfl .here hred
  | @held m kr kv blk hI hrel hpv hb =>
    have hcv := ha.cpd.of_blocks (M := m') (by rw [hI.blocks])
    have hr : RV kr y := hrel.rv hpv ha.val
    have hb' : m'.blocks b = some blk := by rw [hI.blocks]; exact hb
    have hnc := not_exprConflict_heldH (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty)
      (p := .blk b 0 .whole) (v := .agg (Mem.getBytes blk 0 n)) hrel hpv
    cases hdr : kr.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hbi, hred⟩ := hrel.exists_red ha.cells hI hpv hdr
      exact step_of_red hnc hbi (.kid (i := 1) rfl hp) hred
    | some _ =>
      obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellVal_some hcv.cell
      rw [hb'] at hb₀; cases hb₀
      obtain ⟨_, _, hred⟩ := hcv.red_exists_held (rhs := rhs) (fe := fe) (ty := ty) (bs := Mem.getBytes blk 0 n) hr
        (by simp [hdr]) (by simp [Mem.getBytes]) (by simp [hi, hx]) ⟨_, hb', hok⟩
      exact step_of_red hnc rfl .here hred
  | @pend m fp hI =>
    have hcv := ha.cpd.of_blocks (M := m') (by rw [hI.blocks])
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hcv.cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [incPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end

/-! ### The Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {M : Mem} {E : List HCell} {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

/-- **A compound assignment whose right operand is of the fragment,
possibly reading through heap pointers**, evaluates silently to the
value it stores, `w := convInt L.target kl z`: execution keeps `HInv`
until the store, and the continuation `hk` runs at `storeMem M' b n w`
for every pre-store memory `M'` satisfying `HInv` (not only those a run
reaches). -/
theorem reach_compoundH (hIK : IKeep I K) (ha : CpdH ⟨L, a⟩ M E lhs rhs o kd ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) c kc a stk M, log))
    (hk : ∀ M' fp, HInv M E M' → I (.expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem M' b n (convInt L.target kl z)), log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem M' b n (convInt L.target kl z)), log)) :
    Reach (openLTS L E') I W Q
      (.expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) c kc a stk M, log) := by
  refine reach_exprInv hIK
    (s₀ := .expr (.src (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) c kc a stk M) rfl
    (CSH L a M E (.compoundAssign o kd lhs rhs ct tc fc fe) lhs rhs ty cat loc b n (convInt L.target kl z))
    (cpdW lhs rhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h
    cases h with
    | src => exact Kept.refl _
    | node hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | held hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | pend hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | done hI' =>
      rw [storeMem_eq_setMem]
      exact Kept.blocks_congr (setMem_blocks_congr hI'.blocks b 0 _) (by rw [setMem_next, setMem_next, hI'.next])
        (Kept.setMem hK _ _)
  · intro r m' h hd; exact step_CSH_exists ha h hd
  · intro r m' h hd l st hs; exact step_CSH ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done hI'' => exact hk _ _ hI'' hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement** `lhs op= rhs;`. -/
theorem reach_compoundHStmt (hIK : IKeep I K) (ha : CpdH ⟨L, a⟩ M E lhs rhs o kd ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame} (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk M, log))
    (h : ∀ M', HInv M E M' → I (.stmt .null k a stk (storeMem M' b n (convInt L.target kl z)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k a stk (storeMem M' b n (convInt L.target kl z)), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k a stk M, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_compoundH hIK ha notAsm_discard hK hI₀ fun M' _ hI' hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h M' hI')

end

/-! ### For a local's slot, the frame carried -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x op= e;`** for an integer slot `x` and `e` of the fragment
reading through the heap pointer cells `E` (`setword1 |= workset[i] &
gp[i];`): the old value `z` converted to the computation type (`hzc`),
combined with the view's value `y` of `e` (`har`), the result converted
to `x`'s type (`hrc`) and wrapped (`hw`) is the slot's new value; the
frame is carried with an entry memory of the same choices
(`FrB.heapInv`), and the pre-store memory `M₁` is constrained by `HInv`
(`reach_vcg_compoundSlot`'s heap twin). The continuation is handed `HInv`
itself, so once `HInv` carries the raw `ambChoice` monotonicity
(`ChoiceMono`, #1841; beyond the class-level `choiceOf` monotonicity
`HInv.frame` gives), which `FrB.choice` transfers to the framed entry
memories, no separate conjunct relating the entry memory's choices is
needed. -/
theorem reach_vcg_compoundHSlot (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int}
    (hv : s.v = .int z) {t : QualType} {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind}
    (hkl : t.ty = .int kl) {rhs : Ast.Expr} {E : List HCell} (hE : HCells M E) (hf : HFrag rhs) {o : ArithOp}
    {kd : ArithKind} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat}
    (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w)) (htc : intConvKind tc = true)
    (hfc : intConvKind fc = true) {y : Int} (hy : pureVal ⟨L, A⟩ (hview M E) rhs = some y) {z' : Int}
    (hzc : convInt L.target kc z = z') {r : Int} (har : intArith o sg' w z' y = some r) {r' : Int}
    (hrc : convInt L.target kl r = r') {v' : Int} (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd (.mk (.var (.local x)) t .lvalue l) rhs ct tc fc fe) ty cat loc))
      k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      FrB heap L m₀' A (upd S x (.int v')) (storeMem M₁ s.b n r') →
      I (.stmt .null k A stk (storeMem M₁ s.b n r'), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storeMem M₁ s.b n r'), log)) :
    Reach (openLTS L E') I W Q
      (.stmt (.expr (.mk (.compoundAssign o kd (.mk (.var (.local x)) t .lvalue l) rhs ct tc fc fe) ty cat loc))
        k A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have ha : CpdH ⟨L, A⟩ M E (.mk (.var (.local s.x)) t .lvalue l) rhs o kd ct tc fc s.b n sg al z y r kl :=
    ⟨⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, ⟨htc, hfc⟩, kc, sg', w, hct, hkd, har⟩,
      hE, hf, hy⟩
  refine reach_compoundHStmt hIK ha hnk hI fun M₁ hI₁ hI' => ?_
  obtain ⟨m₀', hF', hm, hn, -⟩ := hF.heapInv hI₁
  exact h m₀' M₁ hF' hm hn hI₁ (hw ▸ hF'.store hl hlay (convInt L.target kl r)) hI'

end

end VerifiedCC.Logic.VCG
