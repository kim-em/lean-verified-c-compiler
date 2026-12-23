/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncDec

/-!
# Compound assignment to an integer variable

`x op= e` (C17 6.5.16.2) for a non-volatile integer variable `x` of a
frontend type `.int k` other than `_Bool` (`intTy`; not an enumerated
type) whose object is a cell holding `x₀` (`cellVal`), an integer
computation type, integer conversions to it and back (`intConvKind`),
and a pure right operand `e` with value `y` (`pureVal`), against
`Red.compound`: `x₀` converted to the computation type is combined with
`y` by `intArith`, which `Cpd` asks to have a result: it has none on
signed overflow of `+`, `-`, `*`, `/` (C17 6.5p5), a division or
remainder by zero (6.5.5p5), a signed `%` whose quotient is not
representable (`INT_MIN % -1`, 6.5.5p6) or a shift count negative or not below the
width (6.5.7p3); a signed `<<` whose result is not representable has
one, GCC's (docs/C-SEMANTICS.md, `c17-137`). The result is converted
back to `x`'s type and stored. It
evaluates silently to the stored value, and the memory is `storeMem`
(`exec_compound`).

On the way it passes through the forms of `CS`: the source, the node
with its operands partly evaluated (`PE`), the node with the read of
`x` made early and held (`Red.compoundRead`, a third operand, while `e`
is still evaluated; the compound then steps as if the cell held the
bytes read, `Red.compoundHeld`, which are the cell's own: `e` writes
nothing), and, if the store is deferred (`Red.defer`), the pending
store over the value. `e` has no call, so a held read is never given
up (`Red.compoundDrop`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- A compound assignment `lhs op= rhs` with arithmetic `k` in the
computation type `ct`, conversions `tc` to it and `fc` back: `lhs` is a
non-volatile integer variable of kind `kl` with cell `b` holding `x`,
`rhs` is pure with value `y`, and the arithmetic gives `z` (stored as
`convInt T kl z`). -/
structure Cpd (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (o : ArithOp) (k : ArithKind) (ct : QualType)
    (tc fc : ConvKind) (b n : Nat) (s : Bool) (al : Nat) (x y z : Int) (kl : IntKind) : Prop where
  var : ∃ rr t l, lhs = .mk (.var rr) t .lvalue l ∧ refBlock X rr = some b ∧ intTy t = true ∧ declVol X rr = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ t.ty = .int kl
  cell : cellVal m b n s al = some x
  val : pureVal X m rhs = some y
  conv : intConvKind tc = true ∧ intConvKind fc = true
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧
    intArith o sg w (convInt X.L.target kc x) y = some z

/-- The forms of a compound assignment's evaluation, of node `nd`
(`.compoundAssign`), storing `w` into cell `b` of `n` bytes. -/
inductive CS (X : Ctx) (m : Mem) (nd : ExprNode) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b n : Nat) (w : Int) : RExpr → Mem → Prop
  | src : CS X m nd lhs rhs ty cat loc b n w (.src (.mk nd ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr → CS X m nd lhs rhs ty cat loc b n w (.op nd ty [kl, kr]) m
  | held {kr blk} : PE X m rhs kr → m.blocks b = some blk →
      CS X m nd lhs rhs ty cat loc b n w (.op nd ty [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m
  | pend {fp} : CS X m nd lhs rhs ty cat loc b n w (.pend (incPend b n w) (.val (.int w) fp)) m
  | done {fp} : CS X m nd lhs rhs ty cat loc b n w (.val (.int w) fp) (storeMem m b n w)

/-- The work left. -/
def cpdW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew rhs + 4
  | .op _ _ [kl, kr] => W kl + W kr + 3
  | .op _ _ [_, kr, _] => W kr + 2
  | .pend _ _ => 1
  | _ => 0

/-! ### Memory facts -/

/-- Putting a block's own bytes back leaves the memory as it is. -/
theorem update_setBytes_getBytes {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (n : Nat) :
    m.update b (Mem.setBytes blk 0 (Mem.getBytes blk 0 n)) = m := by
  have hblk : Mem.setBytes blk 0 (Mem.getBytes blk 0 n) = blk := by
    cases blk
    simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
    funext j
    simp only [Mem.getBytes, List.length_map, List.length_range]
    split
    · rename_i hj
      have hj2 : j < n := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj2]
    · rfl
  simp only [Mem.update, hblk]
  cases m
  simp only [Mem.mk.injEq, and_true]
  funext b'
  split
  · subst b'; exact hb.symm
  · rfl

/-- A cell with `n` bytes written at offset 0 reads them. -/
theorem cellVal_update_setBytes {m : Mem} {b : BlockId} {blk : Block} {n : Nat} {s : Bool} {al : Nat}
    (hok : CellOK blk n al) {bs : List AByte} (hl : bs.length = n) :
    cellVal (m.update b (Mem.setBytes blk 0 bs)) b n s al = (intsOf bs).map (intOfBytes s) := by
  have hok' : CellOK (Mem.setBytes blk 0 bs) n al := by simpa [CellOK, Mem.setBytes, blockConstFree, blockVolFree] using hok
  have hg := getBytes_setBytes blk bs
  rw [hl] at hg
  simp [cellVal, Mem.update, hok', hg]

/-- An integer conversion between integer types. -/
theorem conv_int_inv {T : Target} {P : Program} {m : Mem} {k : ConvKind} {k₁ k₂ : IntKind} {v : Int} {m' : Mem}
    {v' : Val} (hk : intConvKind k = true) (h : Conv T P m k (.int k₁) (.int k₂) (.int v) m' v') :
    m' = m ∧ v' = .int (convInt T k₂ v) := by
  cases h <;> simp_all [intConvKind, intKindIn]

theorem conv_int {T : Target} {P : Program} {m : Mem} {k : ConvKind} {k₁ k₂ : IntKind} (hk : intConvKind k = true)
    (v : Int) : Conv T P m k (.int k₁) (.int k₂) (.int v) m (.int (convInt T k₂ v)) :=
  .int (by revert hk; cases k <;> simp [intConvKind]) rfl rfl

/-- A partly evaluated expression has no call ready. -/
theorem PE.not_callReadyIn {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ CallReadyIn r := by
  rintro (⟨f, args, fty, gen, ty, kids, x, e', hp, -⟩ | ⟨b, args, nm, fe, ty, kids, x, e', -, hp, -⟩) <;>
  · obtain ⟨e₀, he₀, -⟩ := plug_PE hp h
    cases he₀

/-! ### Positions -/

theorem plug_triple {nd : ExprNode} {ty : QualType} {k₀ k₁ k₂ r₀ x r' : RExpr}
    (h : Plug (.op nd ty [k₀, k₁, k₂]) r₀ x r') :
    (r₀ = .op nd ty [k₀, k₁, k₂] ∧ r' = x) ∨ (∃ k', Plug k₀ r₀ x k' ∧ r' = .op nd ty [k', k₁, k₂]) ∨
      (∃ k', Plug k₁ r₀ x k' ∧ r' = .op nd ty [k₀, k', k₂]) ∨ (∃ k', Plug k₂ r₀ x k' ∧ r' = .op nd ty [k₀, k₁, k']) := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp, rfl⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp, rfl⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp, rfl⟩))

theorem plugRet_triple {nd : ExprNode} {ty : QualType} {k₀ k₁ k₂ r₀ x r' : RExpr}
    (h : PlugRet (.op nd ty [k₀, k₁, k₂]) r₀ x r') :
    r₀ = .op nd ty [k₀, k₁, k₂] ∨ (∃ k', PlugRet k₀ r₀ x k') ∨ (∃ k', PlugRet k₁ r₀ x k') ∨
      (∃ k', PlugRet k₂ r₀ x k') := by
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact .inr (.inl ⟨_, hp⟩)
    | 1, hk => simp at hk; subst hk; exact .inr (.inr (.inl ⟨_, hp⟩))
    | 2, hk => simp at hk; subst hk; exact .inr (.inr (.inr ⟨_, hp⟩))

theorem plug_loc {p : Ptr} {fp : Footprint} {r₀ x r' : RExpr} (h : Plug (.loc p fp) r₀ x r') :
    r₀ = .loc p fp ∧ r' = x := by cases h; exact ⟨rfl, rfl⟩

theorem plugRet_loc {p : Ptr} {fp : Footprint} {r₀ x r' : RExpr} (h : PlugRet (.loc p fp) r₀ x r') :
    r₀ = .loc p fp ∧ r' = x := by cases h; exact ⟨rfl, rfl⟩

theorem getElem_triple_pend {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {kr r : RExpr} {v : Val} {i : Nat}
    {st : PendStore} (hr : PE X m e kr) (h : [.loc p [], kr, .val v []][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h
  | 1, h => simp at h; subst h; exact hr.not_pend
  | 2, h => simp at h

theorem not_exprConflict_pair {L : Linked} {a : Act} {m : Mem} {nd : ExprNode} {lhs rhs : Ast.Expr} {ty : QualType}
    {kl kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kl) (hr : PE ⟨L, a⟩ m rhs kr) : ¬ ExprConflict (.op nd ty [kl, kr]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨kr', hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [kl, kr], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact hl.reads
      · exact hr.reads
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · exact hr.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_held {L : Linked} {a : Act} {m : Mem} {nd : ExprNode} {rhs : Ast.Expr} {ty : QualType}
    {p : Ptr} {kr : RExpr} {v : Val} (hr : PE ⟨L, a⟩ m rhs kr) :
    ¬ ExprConflict (.op nd ty [.loc p [], kr, .val v []]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_triple hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨kr', hp', -⟩ | ⟨_, hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [.loc p [], kr, .val v []], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl | rfl
      · exact reads_nil
      · exact hr.reads
      · exact reads_nil
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · cases (plug_loc hp').1
  · exact hr.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · cases (plug_val hp').1

/-! ### The steps of the node -/

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
  {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem Cpd.lhs_PE (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) : PE X m lhs (.loc (.blk b 0 .whole) []) := by
  obtain ⟨rr, t, l, rfl, hb, -⟩ := h.var
  exact .loc hb

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem Cpd.red_val (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType} {kl' kr : RExpr}
    (hl : PE X m lhs kl') (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = storeMem m b n (convInt X.L.target kl z) ∧
      fp'.getLast? = some (incTouch lhs b n s) := by
  have hcell := h.cell
  have hv := h.val
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  cases hred
  case compound =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    have hc₁ := ‹Conv _ _ _ tc _ _ _ _ _›
    have hc₂ := ‹Conv _ _ _ fc _ _ _ _ _›
    simp only [Ast.Expr.ty] at hacc hc₁ hc₂
    rw [ha] at hacc; cases hacc
    obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb''; cases hb''; cases hkk
    obtain ⟨y', f₂, hy', hf, hkr⟩ := hr.done_val (by simp [RExpr.done]) (by simp [hv])
    cases hkr
    rw [hv] at hy'; cases hy'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_inv hcell hload
    rw [htk, hct] at hc₁ hc₂
    obtain ⟨rfl, hx⟩ := conv_int_inv htc hc₁
    cases hx
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨rfl, rfl⟩ := conv_int_inv hfc hc₂
    obtain ⟨-, -, rfl⟩ := store_cell_inv (cellAt_of_cellVal hcell) hst
    exact ⟨rfl, rfl, by simp [incTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]⟩
  case fcompound => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (cases hl; done)

/-- The node with its operands evaluated has a step, in any memory where
the cell holds `x`. -/
theorem Cpd.red_exists (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) (hdl : kl'.done.isSome) (hdr : kr.done.isSome)
    {m₁ : Mem} (hc : cellVal m₁ b n s al = some x) :
    ∃ v fp m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m₁ (.val v fp) m' := by
  have hv := h.val
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  obtain ⟨b', hb', rfl⟩ := hl.var_done hdl
  rw [hb] at hb'; cases hb'
  obtain ⟨y', f₂, hy', hf, rfl⟩ := hr.done_val hdr (by simp [hv])
  rw [hv] at hy'; cases hy'
  have hrd : Reads [(⟨false, b, 0, (Chunk.int n s).size, false, false, lvRepr (.mk (.var rr) t .lvalue l),
      touchKind (.int n s) (.mk (.var rr) t .lvalue l)⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf t (List.mem_filter.mp ht).1
  have hc₁ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc (Ast.Expr.mk (.var rr) t .lvalue l).ty.ty ct.ty (.int x) m₁
      (.int (convInt X.L.target kc x)) := by
    simp only [Ast.Expr.ty]; rw [htk, hct]; exact conv_int htc x
  have hc₂ : Conv X.L.target (X.L.prog X.act.unit) m₁ fc ct.ty (Ast.Expr.mk (.var rr) t .lvalue l).ty.ty (.int z) m₁
      (.int (convInt X.L.target kl z)) := by
    simp only [Ast.Expr.ty]; rw [htk, hct]; exact conv_int hfc z
  exact ⟨_, _, _, .compound (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha)
    ⟨noConflict_reads (by simp [reads_nil, hf]), conflict_reads hrd hrf⟩ (loadV_cell hc) hc₁ hk har hc₂
    (store_cell (cellAt_of_cellVal hc) _) (not_writeClash_reads (by simpa using hf) _)⟩

/-- The node with its read held has a step, in any memory where the cell
is one, when the bytes held are those of `x`. -/
theorem Cpd.red_exists_held (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : PE X m rhs kr) (hdr : kr.done.isSome) {bs : List AByte} (hl : bs.length = n)
    (hbs : (intsOf bs).map (intOfBytes s) = some x) {m₁ : Mem} (hc : CellAt m₁ b n al) :
    ∃ r' m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr, .val (.agg bs) []])
      m₁ r' m' := by
  obtain ⟨blk, hb, hok⟩ := hc
  obtain ⟨rr, t, l, rfl, -, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨y', f₂, -, -, rfl⟩ := hr.done_val hdr (by simp [h.val])
  have hc' := cellVal_update_setBytes (s := s) (m := m₁) (b := b) hok hl
  rw [hbs] at hc'
  obtain ⟨v, fp, m', hred⟩ := h.red_exists (fe := fe) (ty := ty) h.lhs_PE hr (by simp [RExpr.done]) (by simp [RExpr.done])
    hc'
  exact ⟨_, m', Red.compoundHeld (l := Ast.Expr.mk (.var rr) t .lvalue l) (p := .blk b 0 .whole) (off := 0) rfl (by simpa [Ast.Expr.ty] using ha)
    (by simpa [Mem.norm, Chunk.size] using resolve_cell hb hok) hb hred⟩

/-- The step of the node with its read held that makes a value. -/
theorem Cpd.red_val_held (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint}
    {m' : Mem} (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = storeMem m b n (convInt X.L.target kl z) ∧
      fp'.getLast? = some (incTouch lhs b n s) := by
  obtain ⟨rr, t, l, rfl, -, hit, hdv, ha, htk⟩ := h.var
  cases hred with
  | compoundHeld hl' ha' hres hb' hin =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes hb] at hin
    exact h.red_val h.lhs_PE hr hin

/-- **The steps of the node**: the store, made or deferred, or the read
made early and held. -/
theorem Cpd.red_node (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧ m' = storeMem m b n (convInt X.L.target kl z)) ∨
      (∃ fp, r' = .pend (incPend b n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) ∨
      (∃ blk, m.blocks b = some blk ∧
        r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b 0 .whole) [], kr,
          .val (.agg (Mem.getBytes blk 0 n)) []] ∧ m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val hl hr hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val hl hr hin
      rw [hl'] at hlast
      cases hlast
      refine .inr (.inl ⟨fp₀, ?_, ?_⟩)
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [incPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend hl hr hk)
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hm₀ := ‹_ = m›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨b'', hb'', hkk⟩ := hl.var_done (by simp [RExpr.done])
      rw [hb] at hb''; cases hb''; cases hkk
      simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_inv h.cell hload
      simp only [heldBytes, Option.some.injEq, Chunk.size] at hheld
      subst hheld
      exact .inr (.inr ⟨_, hblk, rfl, rfl⟩)
    all_goals first
      | (cases hl; done)
      | (simp [vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (cases hl; done) | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The steps of the node with its read held**: the store, made or
deferred. -/
theorem Cpd.red_held (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧ m' = storeMem m b n (convInt X.L.target kl z)) ∨
      (∃ fp, r' = .pend (incPend b n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) := by
  have hcell := cellAt_of_cellVal h.cell
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val_held hr hb hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val_held hr hb hin
      rw [hl'] at hlast
      cases hlast
      refine .inr ⟨fp₀, ?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int).length = n := by
          simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n (convInt X.L.target kl z)).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [incPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hcell
        simp only [incTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | pendLift _ hk => exact (getElem_triple_pend hr hk).elim
  | .op _ _ _, hred =>
    cases hred
    case compoundDrop => exact (hr.not_callReadyIn ‹_›).elim
    all_goals first
      | (simp [compoundLhs, vmStride] at *; done)
      | skip
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .seqd _ _ _ _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)
  | .hole _, hred => cases hred <;> (first | (simp [compoundLhs, vmStride] at *; done) | skip)

/-- **The node is not undefined.** -/
theorem Cpd.not_redUB (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m := by
  have hcell := h.cell
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (by rw [cellVal_revealMore hrm]; exact hcell)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    rcases hl.var_cases with rfl | ⟨b'', hb'', rfl⟩
    · simp [readTarget] at hrt
    rw [hb] at hb''; cases hb''
    cases kr <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    have hc := hcell
    rw [← cellVal_revealMore hrm] at hc
    obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellVal_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      obtain ⟨x', hx'⟩ := cellVal_byte hc hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
      rw [Nat.zero_add, hx'] at hu; cases hu
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl.var_cases with rfl | ⟨b', hb', rfl⟩
    · simp [accessed] at hacc
    rw [hb] at hb'; cases hb'
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.1 hvt
  | fcompoundBack hfs =>
    obtain ⟨-, ⟨fk, f, hct', -⟩, -⟩ := hfs
    rw [hct] at hct'; cases hct'
  | nullptrAccess hn =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [NullptrRedex] at hn
  | bfFcompoundBack => cases hl
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [bfAccessed] at hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_cell (by rw [cellVal_revealMore hrm]; exact hcell)⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain ⟨b', hb', hkk⟩ := hl.var_done (by simp [RExpr.done])
    rw [hb] at hb'; cases hb'; cases hkk
    simp only [volAccessOf, Ast.Expr.ty, htk', ha, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_inv hcell hload
    obtain ⟨blk', hbk, hok'⟩ := cellAt_of_cellVal hcell
    rw [hbk] at hblk; cases hblk
    exact not_volTouch (by simpa using namedObj_var hdv) hok'.2.2.2.2.2.2.1 hvt
  | volAgg hacc _ _ htc =>
    rcases hl.var_cases with rfl | ⟨_, _, rfl⟩
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk'] at htc
  | volVa hva => rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem Cpd.not_redUB_held (h : Cpd X m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : PE X m rhs kr) {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) m := by
  have hcell := h.cell
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellVal_some hcell
  rw [hb] at hb₀; cases hb₀
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hr (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      (cellAt_revealMore hrm ⟨_, hb, hok⟩))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hl' ha' hres hb' hu' =>
    obtain ⟨rr, t, l, rfl, -, hit, hdv, ha, htk⟩ := h.var
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes hb] at hu'
    exact h.not_redUB h.lhs_PE hr hu'

end

/-! ### The steps of the evaluation -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem Cpd.inert_node (h : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kl') (hr : PE ⟨L, a⟩ m rhs kr) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) := by
  obtain ⟨rr, t, l, rfl, hb, hit, hdv, ha, htk⟩ := h.var
  obtain ⟨ik, htk', hkb, htv⟩ := intTy_ty hit
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all [Ast.Expr.ty]
    notVolRMWRedex := by
      rcases hl.var_cases with rfl | ⟨_, _, rfl⟩ <;> cases kr <;> simp [VolRMWRedex, Ast.Expr.ty, htv]
    notUB := h.not_redUB hl hr
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.cell
      exact ⟨_, _, hred⟩ }

theorem Cpd.inert_held (h : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl) {fe : Bool} {ty : QualType}
    {kr : RExpr} (hr : PE ⟨L, a⟩ m rhs kr) {blk : Block} (hb : m.blocks b = some blk) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) := by
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellVal_some h.cell
  rw [hb] at hb₀; cases hb₀
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB_held hr hb
    slice := fun hs => h.red_exists_held hr (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      ⟨_, hb, hok⟩ }

theorem Cpd.inert_pend (h : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl) {w : Int} {e : RExpr} :
    Inert L a m (.pend (incPend b n w) e) := by
  have hc := cellAt_of_cellVal h.cell
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (incPend b n w) e) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [incPend] using hb) hok.2.1⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm hc))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hc }

theorem Cpd.red_pend (h : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl) {w : Int} {e r' : RExpr} {m' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (incPend b n w) e) m r' m') : r' = e ∧ m' = storeMem m b n w := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := cellAt_of_cellVal h.cell
    simp only [incPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', incPend]⟩

/-- **The steps of a compound assignment's evaluation.** -/
theorem step_CS {E : EnvSpec} {log : List Event} (ha : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : CS ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n (convInt L.target kl z) e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      CS ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n (convInt L.target kl z) e' m'' ∧
      cpdW lhs rhs e' < cpdW lhs rhs e := by
  cases h with
  | src =>
    have hin : Inert L a m (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) :=
      inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    have hl : Good ⟨L, a⟩ m lhs := by
      obtain ⟨rr, t, l, rfl, hb, -⟩ := ha.var
      exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
    have hr : Good ⟨L, a⟩ m rhs := .inl (by simp [ha.val])
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) (.src hr), by simp [cpdW, W]⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl' kr hl hr =>
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) r₀ x r' →
        Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_node hl hr
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_pair hl hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl'', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ | ⟨blk, hb, rfl, rfl⟩
      · exact ⟨.done, by simp [cpdW]⟩
      · exact ⟨.pend, by simp [cpdW]⟩
      · exact ⟨.held hr hb, by simp [cpdW]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hr, by simp [cpdW]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hl (back hx), by simp [cpdW]; omega⟩
  | @held kr blk hr hb =>
    have hlp := ha.lhs_PE
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_held hr hb
      · obtain ⟨rfl, -⟩ := plug_loc hp'; exact hlp.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b 0 .whole) [], kr, .val (.agg (Mem.getBytes blk 0 n)) []]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_held hr hb
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; exact hlp.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_held hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · rcases ha.red_held hr hb hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [cpdW]⟩
      · exact ⟨.pend, by simp [cpdW]⟩
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.held (back hx) hb, by simp [cpdW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @pend fp =>
    have hpos : ∀ r₀ x₀ r', Plug (.pend (incPend b n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (incPend b n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := ha.red_pend hred
      exact ⟨.done, by simp [cpdW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_CS_exists {E : EnvSpec} {log : List Event} (ha : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem} {w : Int}
    (h : CS ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n w e m') (hd : e.done = none)
    {c : ExprCont} {kc : Cont} {stk : List Frame} : ∃ st, Step L E log (.expr e c kc a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl' kr hl hr =>
    have hnc := not_exprConflict_pair (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty) hl hr
    cases hdl : kl'.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
        exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
      | some _ =>
        obtain ⟨_, _, _, hred⟩ := ha.red_exists (fe := fe) (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.cell
        exact step_of_red hnc rfl .here hred
  | @held kr blk hr hb =>
    have hnc := not_exprConflict_held (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty) (p := .blk b 0 .whole)
      (v := .agg (Mem.getBytes blk 0 n)) hr
    cases hdr : kr.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
      exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
    | some _ =>
      obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellVal_some ha.cell
      rw [hb] at hb₀; cases hb₀
      obtain ⟨_, _, hred⟩ := ha.red_exists_held (fe := fe) (ty := ty) (bs := Mem.getBytes blk 0 n) hr (by simp [hdr])
        (by simp [Mem.getBytes])
        (by simp [hi, hx]) ⟨_, hb, hok⟩
      exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal ha.cell
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [incPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **A compound assignment evaluates silently to the value it stores**:
the result `z` of the arithmetic converted back to the variable's type,
with the memory `storeMem`. -/
theorem exec_compound {E : EnvSpec} {log : List Event} (ha : Cpd ⟨L, a⟩ m lhs rhs o k ct tc fc b n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl z)))
      (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m) := by
  suffices key : ∀ e m', CS ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b n
      (convInt L.target kl z) e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (storeMem m b n (convInt L.target kl z))) (.expr e c kc a stk m') from key _ _ .src
  intro e
  induction hw : cpdW lhs rhs e using Nat.strongRecOn generalizing e with
  | ind w ih =>
    intro m' h
    cases hd : e.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_CS_exists ha h hd) (fun l st hs => (step_CS ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_CS ha h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

end

end VerifiedCC.Logic
