/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Compound
import VerifiedCCLogic.AssignLv

/-!
# Compound assignment through an lvalue

(Sketch; the definition is normative.) `lhs op= rhs` (C17 6.5.16.2) for
an lvalue `lhs` that `locVal` locates (a variable, `*p`, an array element
`a[i]`, a member `e.i` or `p->i`) at offset `off` of block `b`, of a
non-volatile integer type other than `_Bool` (`intTy`; not an enumerated
type), with no `volatile` object declaration found through named
variables (`volFree`), whose bytes are a writable slot (`SlotAt`) holding
the integer `x` (`cellValAt`), an integer computation type, integer
conversions to it and back (`intConvKind`), and a pure right operand with
value `y` (`pureVal`), against `Red.compound`. As `exec_compound` does
for a variable (`Cpd`), `x` converted to the computation type is combined
with `y` by `intArith`, which `CpdL` asks to have a result, and the
result is converted back to `lhs`'s type and stored. It evaluates silently
to the stored value `w`, and writes `w`'s bytes at the location
(`setMem m b off (cpdLBytes n w)`).

On the way it passes through the forms of `CSL`: the source, the node with
its operands partly evaluated (`PE`), the node with the read of `lhs`
made early and held (`Red.compoundRead`, once `lhs` is located, while
`rhs` is still evaluated; the bytes held are the slot's own, since `rhs`
writes nothing), and, if the store is deferred (`Red.defer`), the
pending store over the value.

* `exec_compoundL`: the evaluation, against `C.Step`;
* `exec_compoundLStmt`, `exec_nullForCompoundL`: the statement
  `lhs op= rhs;` and a `for` step.

What the slot reads back, and the rest of the block, are
`cellValAt_setMem_self` and `cellValAt_setMem_disjoint` (AssignLv).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The bytes stored: `w`'s `n` bytes. -/
def cpdLBytes (n : Nat) (w : Int) : List AByte := (bytesOfInt n w).map VerifiedCC.C.AByte.int

theorem cpdLBytes_length (n : Nat) (w : Int) : (cpdLBytes n w).length = n := by simp [cpdLBytes, bytesOfInt]

/-- **A compound assignment `lhs op= rhs` through an lvalue**, with
arithmetic `k` in the computation type `ct`, conversions `tc` to it and
`fc` back: `lhs` is located at offset `off` of block `b`, a non-volatile
integer slot of kind `kl` holding `x`, `rhs` is pure with value `y`, and
the arithmetic gives `z` (stored as `convInt T kl z`). -/
structure CpdL (X : Ctx) (m : Mem) (lhs rhs : Ast.Expr) (o : ArithOp) (k : ArithKind) (ct : QualType)
    (tc fc : ConvKind) (b off n : Nat) (s : Bool) (al : Nat) (x y z : Int) (kl : IntKind) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  ity : intTy lhs.ty = true
  kind : lhs.ty.ty = .int kl
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (.int n s, al)
  slot : SlotAt m b off n al
  cell : cellValAt m b off n s al = some x
  val : pureVal X m rhs = some y
  conv : intConvKind tc = true ∧ intConvKind fc = true
  arith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf k = some (sg, w) ∧
    intArith o sg w (convInt X.L.target kc x) y = some z

/-- The write of the compound assignment. -/
def cpdLTouch (m : Mem) (lhs : Ast.Expr) (b off n : Nat) (s : Bool) : Touch :=
  ⟨true, b, off, n, false, false, MemberRepr m b off lhs, touchKindAt m b off (.int n s) lhs⟩

/-- The pending store of the compound assignment (`Red.defer`, a
read-modify-write). -/
def cpdLPend (b off n : Nat) (w : Int) : PendStore := ⟨b, off, cpdLBytes n w, true⟩

/-- The forms of a compound assignment's evaluation, of node `nd`
(`.compoundAssign`), storing `w` into the slot at offset `off` of block
`b`, of `n` bytes. -/
inductive CSL (X : Ctx) (m : Mem) (nd : ExprNode) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b off n : Nat) (w : Int) : RExpr → Mem → Prop
  | src : CSL X m nd lhs rhs ty cat loc b off n w (.src (.mk nd ty cat loc)) m
  | node {kl kr} : PE X m lhs kl → PE X m rhs kr → CSL X m nd lhs rhs ty cat loc b off n w (.op nd ty [kl, kr]) m
  | held {f₁ kr blk} : PE X m lhs (.loc (.blk b off .whole) f₁) → PE X m rhs kr → m.blocks b = some blk →
      CSL X m nd lhs rhs ty cat loc b off n w
        (.op nd ty [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m
  | pend {fp} : CSL X m nd lhs rhs ty cat loc b off n w (.pend (cpdLPend b off n w) (.val (.int w) fp)) m
  | done {fp} : CSL X m nd lhs rhs ty cat loc b off n w (.val (.int w) fp) (setMem m b off (cpdLBytes n w))

/-- The work left. -/
def cpdLW (lhs rhs : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew rhs + 4
  | .op _ _ [kl, kr] => W kl + W kr + 3
  | .op _ _ [_, kr, _] => W kr + 2
  | .pend _ _ => 1
  | _ => 0

/-! ### Memory facts -/

/-- Putting a block's own bytes back at an offset leaves the memory as it
is. -/
theorem update_setBytes_getBytes_at {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (off n : Nat) (hn : off + n ≤ blk.size) : m.update b (Mem.setBytes blk off (Mem.getBytes blk off n)) = m := by
  have hblk : Mem.setBytes blk off (Mem.getBytes blk off n) = blk := by
    cases blk
    simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
    funext j
    simp only [Mem.getBytes, List.length_map, List.length_range]
    split
    · rename_i hj
      have hj2 : j - off < n := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj2]
      congr 1; omega
    · rfl
  simp only [Mem.update, hblk]
  cases m
  simp only [Mem.mk.injEq, and_true]
  funext b'
  split
  · subst b'; exact hb.symm
  · rfl

/-- A slot with `n` bytes written at its offset reads them. -/
theorem cellValAt_update_setBytes {m : Mem} {b : BlockId} {blk : Block} {off n : Nat} {s : Bool} {al : Nat}
    (hok : ReadOK blk off n al) {bs : List AByte} (hl : bs.length = n) :
    cellValAt (m.update b (Mem.setBytes blk off bs)) b off n s al = (intsOf bs).map (intOfBytes s) := by
  have hok' : ReadOK (Mem.setBytes blk off bs) off n al := by
    simpa [ReadOK, Block.isObject, Mem.setBytes, blockVolFree] using hok
  have hg := getBytes_setBytes_at blk off bs
  rw [hl] at hg
  simp [cellValAt, Mem.update, hok', hg]

/-- A slot stays one when bytes of its block are written. -/
theorem slotAt_update_setBytes {m : Mem} {b : BlockId} {blk : Block} {off n al : Nat}
    (hok : ReadOK blk off n al) (hw : blk.WritableBytes off n) (off' : Nat) (bs : List AByte) :
    SlotAt (m.update b (Mem.setBytes blk off' bs)) b off n al := by
  refine ⟨Mem.setBytes blk off' bs, by simp [Mem.update], ?_, ?_⟩
  · simpa [ReadOK, Block.isObject, Mem.setBytes, blockVolFree] using hok
  · simpa [Block.WritableBytes, Block.WritableAt, Mem.setBytes, Block.ConstAt, Block.isWritable] using hw

theorem cellValAt_reveal {m m' : Mem} {b a : Nat} (h : m.Reveal b m' a) (b' : BlockId) (off n : Nat) (s : Bool)
    (al : Nat) : cellValAt m' b' off n s al = cellValAt m b' off n s al := by
  cases h with
  | known => rfl
  | fresh hb _ _ _ =>
    by_cases hbb : b' = b
    · subst hbb; simp [cellValAt, Mem.update, hb, ReadOK, Block.isObject, blockVolFree, Mem.getBytes]
      first | rfl | exact if_congr Iff.rfl rfl rfl
    · simp [cellValAt, Mem.update, hbb]

theorem cellValAt_revealDead {m m' : Mem} {p : Ptr} (h : m.RevealDead p m') (b' : BlockId) (off n : Nat)
    (s : Bool) (al : Nat) : cellValAt m' b' off n s al = cellValAt m b' off n s al := by
  cases h with
  | @fresh b _ _ _ _ hb _ _ _ =>
    by_cases hbb : b' = b
    · subst hbb; simp [cellValAt, Mem.update, hb, ReadOK, Block.isObject, blockVolFree, Mem.getBytes]
      first | rfl | exact if_congr Iff.rfl rfl rfl
    · simp [cellValAt, Mem.update, hbb]
  | _ => rfl

/-- **Revealing addresses changes no integer object.** -/
theorem cellValAt_revealMore {m m' : Mem} (h : Mem.RevealMore m m') (b : BlockId) (off n : Nat) (s : Bool)
    (al : Nat) : cellValAt m' b off n s al = cellValAt m b off n s al := by
  induction h with
  | refl => rfl
  | step hr _ ih => rw [ih, cellValAt_reveal hr]
  | dead hr _ ih => rw [ih, cellValAt_revealDead hr]

/-! ### Positions -/

theorem getElem_triple_pendL {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {f : Footprint} {kr r : RExpr} {v : Val}
    {i : Nat} {st : PendStore} (hr : PE X m e kr) (h : [.loc p f, kr, .val v []][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h
  | 1, h => simp at h; subst h; exact hr.not_pend
  | 2, h => simp at h

theorem not_exprConflict_heldL {L : Linked} {a : Act} {m : Mem} {nd : ExprNode} {rhs : Ast.Expr} {ty : QualType}
    {p : Ptr} {f : Footprint} {kr : RExpr} {v : Val} (hf : Reads f) (hr : PE ⟨L, a⟩ m rhs kr) :
    ¬ ExprConflict (.op nd ty [.loc p f, kr, .val v []]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_triple hp with ⟨he, -⟩ | ⟨_, hp', -⟩ | ⟨kr', hp', -⟩ | ⟨_, hp', -⟩
  · cases he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hall : ∀ k ∈ [.loc p f, kr, .val v []], Reads k.touched := by
      intro k hk; simp at hk; rcases hk with rfl | rfl | rfl
      · exact hf
      · exact hr.reads
      · exact reads_nil
    exact conflict_reads (hall _ (List.mem_of_getElem? hi)) (hall _ (List.mem_of_getElem? hj)) hcf
  · cases (plug_loc hp').1
  · exact hr.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
  · cases (plug_val hp').1

/-- A compound assignment whose left operand is partly evaluated accesses
no bit-field. -/
theorem bfAccessed_compound_PE {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind}
    {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty : QualType} {k₁ k₂ : RExpr} {q}
    (hl : PE X m lhs k₁) (h : bfAccessed (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [k₁, k₂]) = some q) :
    False := by
  unfold bfAccessed at h
  split at h <;> (rename_i heq; simp only [RExpr.op.injEq, reduceCtorEq, false_and, and_false,
    ExprNode.compoundAssign.injEq, List.cons.injEq] at heq)
  · obtain ⟨-, -, rfl, -⟩ := heq; cases hl
  · cases h

/-! ### The steps of the node -/

section
variable {X : Ctx} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType} {tc fc : ConvKind}
  {b off n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem CpdL.lhs_done (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {kl' : RExpr} (hk : PE X m lhs kl')
    (hd : kl'.done.isSome) : ∃ fp, Reads fp ∧ kl' = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem CpdL.rhs_done (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {kr : RExpr} (hk : PE X m rhs kr)
    (hd : kr.done.isSome) : ∃ fp, Reads fp ∧ kr = .val (.int y) fp := by
  obtain ⟨v, fp, hv, hf, rfl⟩ := hk.done_val hd (by simp [h.val])
  rw [h.val] at hv; cases hv; exact ⟨fp, hf, rfl⟩

theorem CpdL.ty (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) :
    lhs.ty.quals.volatile = false ∧ kl ≠ .bool := by
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty h.ity
  rw [h.kind] at htk; cases htk
  exact ⟨htv, hkb⟩

/-- The value stored. -/
abbrev CpdL.w (_ : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) : Int := convInt X.L.target kl z

/-- **The step of the node with its operands evaluated that makes a
value**: the read, the arithmetic and the store. -/
theorem CpdL.red_val (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = setMem m b off (cpdLBytes n (convInt X.L.target kl z)) ∧
      fp'.getLast? = some (cpdLTouch m lhs b off n s) := by
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  cases hred
  case compound =>
    have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some _›
    have hload := ‹m.LoadV _ _ _ _ _ _ _›
    have hst := ‹Mem.Store _ _ _ _ _ _ _ _›
    have hk' := ‹arithIntOf k = _›
    have har' := ‹intArith _ _ _ _ _ = _›
    have hc₁ := ‹Conv _ _ _ tc _ _ _ _ _›
    have hc₂ := ‹Conv _ _ _ fc _ _ _ _ _›
    rw [h.acc] at hacc; cases hacc
    obtain ⟨f₁, hf₁, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨f₂, hf₂, hkr⟩ := h.rhs_done hr (by simp [RExpr.done])
    cases hkr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv h.cell hload
    rw [h.kind, hct] at hc₁ hc₂
    obtain ⟨rfl, hx⟩ := conv_int_inv htc hc₁
    cases hx
    rw [hk] at hk'; cases hk'
    rw [har] at har'; cases har'
    obtain ⟨rfl, rfl⟩ := conv_int_inv hfc hc₂
    obtain ⟨-, -, rfl⟩ := store_slot_inv (by simpa [Chunk.size] using h.slot) (encode_int n s _) hst
    exact ⟨rfl, rfl, by simp [cpdLTouch, Chunk.size]⟩
  case fcompound => cases k <;> simp_all [arithIntOf, arithFltOf]
  all_goals first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)

/-- The node with its operands evaluated has a step, in any memory where
the slot is one holding `x`. -/
theorem CpdL.red_exists (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) (hdl : kl'.done.isSome) (hdr : kr.done.isSome)
    {m₁ : Mem} (hs : SlotAt m₁ b off n al) (hc : cellValAt m₁ b off n s al = some x) :
    ∃ v fp m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m₁ (.val v fp) m' := by
  obtain ⟨htc, hfc⟩ := h.conv
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  obtain ⟨f₁, hf₁, rfl⟩ := h.lhs_done hl hdl
  obtain ⟨f₂, hf₂, rfl⟩ := h.rhs_done hr hdr
  have hrd : Reads [(⟨false, b, off, (Chunk.int n s).size, false, false, MemberRepr m₁ b off lhs,
      touchKindAt m₁ b off (.int n s) lhs⟩ : Touch)] := by
    intro t ht; simp at ht; subst ht; rfl
  have hrf : Reads (f₂.filter (·.byCall = false)) := fun t ht => hf₂ t (List.mem_filter.mp ht).1
  have hc₁ : Conv X.L.target (X.L.prog X.act.unit) m₁ tc lhs.ty.ty ct.ty (.int x) m₁
      (.int (convInt X.L.target kc x)) := by
    rw [h.kind, hct]; exact conv_int htc x
  have hc₂ : Conv X.L.target (X.L.prog X.act.unit) m₁ fc ct.ty lhs.ty.ty (.int z) m₁
      (.int (convInt X.L.target kl z)) := by
    rw [h.kind, hct]; exact conv_int hfc z
  exact ⟨_, _, _, .compound htv h.acc ⟨noConflict_reads (by simp [hf₁, hf₂]), conflict_reads hrd hrf⟩
    (loadV_cellAt hc) hc₁ hk har hc₂ (store_slot (by simpa [Chunk.size] using hs) (encode_int n s _))
    (not_writeClash_reads (reads_append hf₁ hf₂) _)⟩

/-- The node with its read held has a step, in any memory where the slot
is one, when the bytes held are those of `x`. -/
theorem CpdL.red_exists_held (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : PE X m rhs kr)
    (hdr : kr.done.isSome) {bs : List AByte} (hbl : bs.length = n) (hbs : (intsOf bs).map (intOfBytes s) = some x)
    {m₁ : Mem} (hs : SlotAt m₁ b off n al) :
    ∃ r' m', Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg bs) []]) m₁ r' m' := by
  obtain ⟨blk, hb, hok, hw⟩ := hs
  obtain ⟨y', f₂, -, -, rfl⟩ := hr.done_val hdr (by simp [h.val])
  have hc' := cellValAt_update_setBytes (s := s) (m := m₁) (b := b) hok hbl
  rw [hbs] at hc'
  obtain ⟨v, fp, m', hred⟩ := h.red_exists (fe := fe) (ty := ty) hl hr (by simp [RExpr.done])
    (by simp [RExpr.done]) (slotAt_update_setBytes hok hw off bs) hc'
  exact ⟨_, m', Red.compoundHeld (l := lhs) rfl h.acc
    (by simpa [Mem.norm, Chunk.size] using resolve_at (ps := .whole) hb hok) hb hred⟩

/-- The step of the node with its read held that makes a value. -/
theorem CpdL.red_val_held (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : PE X m rhs kr)
    {blk : Block} (hb : m.blocks b = some blk) {v' : Val} {fp' : Footprint}
    {m' : Mem} (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m (.val v' fp') m') :
    v' = .int (convInt X.L.target kl z) ∧ m' = setMem m b off (cpdLBytes n (convInt X.L.target kl z)) ∧
      fp'.getLast? = some (cpdLTouch m lhs b off n s) := by
  obtain ⟨blk₀, hb₀, hok, -⟩ := h.slot
  rw [hb] at hb₀; cases hb₀
  cases hred with
  | compoundHeld hl' ha' hres hb' hin =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes_at hb _ _ hok.2.2.2.1] at hin
    exact h.red_val hl hr hin

/-- The defer of a store whose step makes it. -/
theorem CpdL.defer_eq (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {blk₁ blk₂ : Block}
    (hb₁ : m.blocks (cpdLTouch m lhs b off n s).blk = some blk₁)
    (hb₂ : (setMem m b off (cpdLBytes n (convInt X.L.target kl z))).blocks (cpdLTouch m lhs b off n s).blk =
      some blk₂) :
    (⟨(cpdLTouch m lhs b off n s).blk, (cpdLTouch m lhs b off n s).off,
        Mem.getBytes blk₂ (cpdLTouch m lhs b off n s).off (cpdLTouch m lhs b off n s).size,
        true⟩ : PendStore) = cpdLPend b off n (convInt X.L.target kl z) ∧
      (setMem m b off (cpdLBytes n (convInt X.L.target kl z))).update (cpdLTouch m lhs b off n s).blk
        (Mem.setBytes blk₂ (cpdLTouch m lhs b off n s).off
          (Mem.getBytes blk₁ (cpdLTouch m lhs b off n s).off (cpdLTouch m lhs b off n s).size)) = m := by
  obtain ⟨blk, hb, -⟩ := h.slot
  simp only [cpdLTouch] at hb₁ hb₂ ⊢
  rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
  rw [setMem_blocks_self hb] at hb₂
  have hbe := Option.some.inj hb₂; subst hbe
  have hlen := cpdLBytes_length n (convInt X.L.target kl z)
  refine ⟨?_, ?_⟩
  · have := getBytes_setBytes_at blk off (cpdLBytes n (convInt X.L.target kl z))
    rw [hlen] at this
    simp [cpdLPend, this]
  · exact setMem_revert hb hlen

/-- **The steps of the node**: the store, made or deferred, or the read
made early and held. -/
theorem CpdL.red_node (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧
        m' = setMem m b off (cpdLBytes n (convInt X.L.target kl z))) ∨
      (∃ fp, r' = .pend (cpdLPend b off n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) ∨
      (∃ f₁ blk, kl' = .loc (.blk b off .whole) f₁ ∧ m.blocks b = some blk ∧
        r' = .op (.compoundAssign o k lhs rhs ct tc fc fe) ty [.loc (.blk b off .whole) f₁, kr,
          .val (.agg (Mem.getBytes blk off n)) []] ∧ m' = m) := by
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
      obtain ⟨he, hm⟩ := h.defer_eq hb₁ hb₂
      exact .inr (.inl ⟨fp₀, by simp only [rmwNode]; rw [he], hm⟩)
    | pendLift _ hk => exact absurd hk (fun hk => getElem_pair_pend hl hr hk)
  | .op _ _ _, hred =>
    cases hred
    case compoundRead =>
      have hl₀ := ‹compoundLhs _ = some _›
      have hacc := ‹accessOf _ _ _ = some _›
      have hload := ‹m.LoadV _ _ _ _ _ _ _›
      have hblk := ‹m.blocks _ = some _›
      have hheld := ‹heldBytes _ _ = some _›
      simp only [compoundLhs, Option.some.injEq] at hl₀
      subst hl₀
      obtain ⟨f₁, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
      cases hkl
      rw [h.acc] at hacc
      simp only [Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      obtain ⟨rfl, rfl, -, -⟩ := loadV_cellAt_inv h.cell hload
      simp only [heldBytes, Option.some.injEq, Chunk.size] at hheld
      subst hheld
      exact .inr (.inr ⟨_, _, rfl, hblk, rfl, rfl⟩)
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
theorem CpdL.red_held (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : PE X m rhs kr)
    {blk : Block} (hb : m.blocks b = some blk) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m r' m') :
    (∃ fp, r' = .val (.int (convInt X.L.target kl z)) fp ∧
        m' = setMem m b off (cpdLBytes n (convInt X.L.target kl z))) ∨
      (∃ fp, r' = .pend (cpdLPend b off n (convInt X.L.target kl z)) (.val (.int (convInt X.L.target kl z)) fp) ∧
        m' = m) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := h.red_val_held hl hr hb hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := h.red_val_held hl hr hb hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨he, hm⟩ := h.defer_eq hb₁ hb₂
      exact .inr ⟨fp₀, by simp only [rmwNode]; rw [he], hm⟩
    | pendLift _ hk => exact (getElem_triple_pendL hr hk).elim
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

/-- `kl` is the located left operand if it is a location. -/
theorem CpdL.loc_eq (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {kl' : RExpr} (hl : PE X m lhs kl')
    {p : Ptr} {f : Footprint} (he : kl' = .loc p f) : p = .blk b off .whole := by
  subst he
  obtain ⟨f₁, -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl; rfl

/-- **The node is not undefined.** -/
theorem CpdL.not_redUB (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE X m lhs kl') (hr : PE X m rhs kr) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) m := by
  have hcell := h.cell
  obtain ⟨kc, sg, w, hct, hk, har⟩ := h.arith
  obtain ⟨htv, -⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨v, fp, m', hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp))
      (slotAt_revealMore hrm h.slot) (by rw [cellValAt_revealMore hrm]; exact hcell)
    exact hn ⟨_, _, hred⟩
  | picked hrm hrc hpk =>
    obtain ⟨t', p, c', al', hrt, ha', -, hsz, hres⟩ := hrc
    cases kl' <;> cases kr <;> simp only [readTarget, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    obtain rfl := h.loc_eq hl rfl
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    have hc := hcell
    rw [← cellValAt_revealMore hrm] at hc
    obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
    cases hpk with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      rw [hblk] at hb₀; cases hb₀
      obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := i) (by simp only [Chunk.size] at hsz; omega)
      rw [hx'] at hu; cases hu
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    cases kl' <;> cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain rfl := h.loc_eq hl rfl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hb₁) hvt
  | fcompoundBack hfs =>
    obtain ⟨-, ⟨fk, f, hct', -⟩, -⟩ := hfs
    rw [hct] at hct'; cases hct'
  | nullptrAccess hn => cases kl' <;> cases kr <;> simp [NullptrRedex] at hn
  | bfFcompoundBack => cases hl
  | bitField _ hbf => cases hbf <;> cases hl
  | volBitField hba => exact bfAccessed_compound_PE hl hba
  | earlyRead hl' hvol hacc hsl hdn hok hrm hno =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain rfl := h.loc_eq hl rfl
    rw [h.acc] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact hno ⟨_, _, _, _, load_cellAt (by rw [cellValAt_revealMore hrm]; exact hcell)⟩
  | earlyVolObj hl' hvol hacc hsl hdn hok hload hblk hheld hvt =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    obtain rfl := h.loc_eq hl rfl
    obtain ⟨ik, htk', -, -⟩ := intTy_ty h.ity
    have hacc' := h.acc
    simp only [volAccessOf, htk'] at hacc
    rw [hacc'] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl, -, -⟩ := load_cellAt_inv hcell hload
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (h.slot.nonvol hblk) hvt
  | volAgg hacc _ _ htc =>
    cases kl' <;> cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [h.kind] at htc
  | volVa hva => cases kl' <;> cases kr <;> simp [vaAccessed] at hva

/-- **The node with its read held is not undefined.** -/
theorem CpdL.not_redUB_held (h : CpdL X m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE X m lhs (.loc (.blk b off .whole) f₁)) (hr : PE X m rhs kr)
    {blk : Block} (hb : m.blocks b = some blk) :
    ¬ RedUB X (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) m := by
  have hcell := h.cell
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some hcell
  rw [hb] at hb₀; cases hb₀
  intro hu
  cases hu with
  | placed hrm hs hn =>
    exact hn (h.red_exists_held hl hr (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      (slotAt_revealMore hrm h.slot))
  | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
  | volObj hacc => simp [accessed] at hacc
  | nullptrAccess hn => simp [NullptrRedex] at hn
  | bitField _ hbf => cases hbf
  | volBitField hba => simp [bfAccessed] at hba
  | volAgg hacc => simp [accessed] at hacc
  | volVa hva => simp [vaAccessed] at hva
  | held hl' ha' hres hb' hu' =>
    simp only [compoundLhs, Option.some.injEq] at hl'
    subst hl'
    rw [h.acc] at ha'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    rw [hb] at hb'; cases hb'
    rw [update_setBytes_getBytes_at hb _ _ hok.2.2.2.1] at hu'
    exact h.not_redUB hl hr hu'

end

/-! ### The steps of the evaluation -/

section
variable {L : Linked} {a : Act} {m : Mem} {lhs rhs : Ast.Expr} {o : ArithOp} {k : ArithKind} {ct : QualType}
  {tc fc : ConvKind} {b off n : Nat} {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind}

theorem CpdL.inert_node (h : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {kl' kr : RExpr} (hl : PE ⟨L, a⟩ m lhs kl') (hr : PE ⟨L, a⟩ m rhs kr) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty [kl', kr]) := by
  obtain ⟨htv, -⟩ := h.ty
  have hkd := h.kind
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by cases kl' <;> cases kr <;> simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h <;> simp_all
    notVolRMWRedex := by cases kl' <;> cases kr <;> simp [VolRMWRedex, htv]
    notUB := h.not_redUB hl hr
    slice := fun hs => by
      obtain ⟨_, _, _, hred⟩ := h.red_exists hl hr (hs.1 _ (by simp)) (hs.1 _ (by simp)) h.slot h.cell
      exact ⟨_, _, hred⟩ }

theorem CpdL.inert_held (h : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl) {fe : Bool} {ty : QualType}
    {f₁ : Footprint} {kr : RExpr} (hl : PE ⟨L, a⟩ m lhs (.loc (.blk b off .whole) f₁)) (hr : PE ⟨L, a⟩ m rhs kr)
    {blk : Block} (hb : m.blocks b = some blk) :
    Inert L a m (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
      [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) := by
  obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some h.cell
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
    notUB := h.not_redUB_held hl hr hb
    slice := fun hs => h.red_exists_held hl hr (hs.1 _ (by simp)) (by simp [Mem.getBytes]) (by simp [hi, hx])
      h.slot }

theorem CpdL.inert_pend (h : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl) {w : Int} {e : RExpr} :
    Inert L a m (.pend (cpdLPend b off n w) e) := by
  have hfire : ∀ m₁, SlotAt m₁ b off n al → ∃ r' m', Red ⟨L, a⟩ (.pend (cpdLPend b off n w) e) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [cpdLPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm h.slot))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h.slot }

theorem CpdL.red_pend (h : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl) {w : Int} {e r' : RExpr}
    {m' : Mem} (hred : Red ⟨L, a⟩ (.pend (cpdLPend b off n w) e) m r' m') :
    r' = e ∧ m' = setMem m b off (cpdLBytes n w) := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := h.slot
    simp only [cpdLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', cpdLPend]⟩

/-- **The steps of a compound assignment's evaluation.** -/
theorem step_CSL {E : EnvSpec} {log : List Event} (ha : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem}
    (h : CSL ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n (convInt L.target kl z) e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event}
    {st : State} (hs : Step L E log (.expr e c kc a stk m') l st) :
    l = none ∧ ∃ e' m'', st = .expr e' c kc a stk m'' ∧
      CSL ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n (convInt L.target kl z) e' m'' ∧
      cpdLW lhs rhs e' < cpdLW lhs rhs e := by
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
    have hl : Good ⟨L, a⟩ m lhs := good_of_locVal ha.loc
    have hr : Good ⟨L, a⟩ m rhs := .inl (by simp [ha.val])
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src hl) (.src hr), by simp [cpdLW, W]⟩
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
    · rcases ha.red_node hl hr hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩ | ⟨f₁, blk, rfl, hb, rfl, rfl⟩
      · exact ⟨.done, by simp [cpdLW]⟩
      · exact ⟨.pend, by simp [cpdLW]⟩
      · exact ⟨.held hl hr hb, by simp [cpdLW]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node (back hx) hr, by simp [cpdLW]; omega⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.node hl (back hx), by simp [cpdLW]; omega⟩
  | @held f₁ kr blk hl hr hb =>
    have hf₁ : Reads f₁ := by simpa [RExpr.touched] using hl.reads
    have hpos : ∀ r₀ x r', Plug (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plug_triple hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.inert_held hl hr hb
      · obtain ⟨rfl, -⟩ := plug_loc hp'; exact hl.inert
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.op (.compoundAssign o k lhs rhs ct tc fc fe) ty
        [.loc (.blk b off .whole) f₁, kr, .val (.agg (Mem.getBytes blk off n)) []]) r₀ x r' → Inert L a m r₀ := by
      intro r₀ x r' hp
      rcases plugRet_triple hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.inert_held hl hr hb
      · obtain ⟨rfl, -⟩ := plugRet_loc hp'; exact hl.inert
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hr; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x', r', m'', hp, hred, rfl⟩ := step_inert hpos hposr (not_exprConflict_heldL hf₁ hr) hd hc hs
    refine ⟨rfl, _, _, rfl, ?_⟩
    rcases plug_triple hp with ⟨rfl, rfl⟩ | ⟨_, hp', rfl⟩ | ⟨kr', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · rcases ha.red_held hl hr hb hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
      · exact ⟨.done, by simp [cpdLW]⟩
      · exact ⟨.pend, by simp [cpdLW]⟩
    · obtain ⟨rfl, -⟩ := plug_loc hp'; cases hred
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hr
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨.held hl (back hx) hb, by simp [cpdLW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @pend fp =>
    have hpos : ∀ r₀ x₀ r', Plug (.pend (cpdLPend b off n (convInt L.target kl z))
        (.val (.int (convInt L.target kl z)) fp)) r₀ x₀ r' → Inert L a m r₀ := by
      intro r₀ x₀ r' hp
      cases hp with
      | here => exact ha.inert_pend
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x₀ r', PlugRet (.pend (cpdLPend b off n (convInt L.target kl z))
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
      exact ⟨.done, by simp [cpdLW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_CSL_exists {E : EnvSpec} {log : List Event} (ha : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {e : RExpr} {m' : Mem} {w : Int}
    (h : CSL ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n w e m')
    (hd : e.done = none) {c : ExprCont} {kc : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr e c kc a stk m') none st := by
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
        obtain ⟨_, _, _, hred⟩ := ha.red_exists (fe := fe) (ty := ty) hl hr (by simp [hdl]) (by simp [hdr]) ha.slot
          ha.cell
        exact step_of_red hnc rfl .here hred
  | @held f₁ kr blk hl hr hb =>
    have hf₁ : Reads f₁ := by simpa [RExpr.touched] using hl.reads
    have hnc := not_exprConflict_heldL (nd := .compoundAssign o k lhs rhs ct tc fc fe) (ty := ty)
      (p := .blk b off .whole) (v := .agg (Mem.getBytes blk off n)) hf₁ hr
    cases hdr : kr.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hr hdr
      exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl hp) hred
    | some _ =>
      obtain ⟨blk₀, ints, hb₀, hok, hi, hx⟩ := cellValAt_some ha.cell
      rw [hb] at hb₀; cases hb₀
      obtain ⟨_, _, hred⟩ := ha.red_exists_held (fe := fe) (ty := ty) (bs := Mem.getBytes blk off n) hl hr
        (by simp [hdr]) (by simp [Mem.getBytes]) (by simp [hi, hx]) ha.slot
      exact step_of_red hnc rfl .here hred
  | pend =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [cpdLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

/-- **A compound assignment through an lvalue evaluates silently to the
value it stores**: the result `z` of the arithmetic converted back to the
left operand's type, with its bytes written at the location. -/
theorem exec_compoundL {E : EnvSpec} {log : List Event}
    (ha : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl)
    {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame}
    (hc : NotAsm c) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl z))))
      (.expr (.src (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) c kc a stk m) := by
  suffices key : ∀ e m', CSL ⟨L, a⟩ m (.compoundAssign o k lhs rhs ct tc fc fe) lhs rhs ty cat loc b off n
      (convInt L.target kl z) e m' →
      Exec L E log (fun st => ∃ fp, st = .expr (.val (.int (convInt L.target kl z)) fp) c kc a stk
        (setMem m b off (cpdLBytes n (convInt L.target kl z)))) (.expr e c kc a stk m') from key _ _ .src
  intro e
  induction hw : cpdLW lhs rhs e using Nat.strongRecOn generalizing e with
  | ind w ih =>
    intro m' h
    cases hd : e.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      refine .step (step_CSL_exists ha h hd) (fun l st hs => (step_CSL ha h hd hc hs).1) ?_
      intro st hs
      obtain ⟨-, e', m'', rfl, h', hw'⟩ := step_CSL ha h hd hc hs
      exact ih _ (hw ▸ hw') e' rfl m'' h'

variable {E : EnvSpec} {log : List Event} {Q : State → Prop}

/-- **A compound assignment statement through an lvalue** (`*s |= w;`,
`s[i] |= bit[j];`). -/
theorem exec_compoundLStmt {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {kc : Cont}
    {stk : List Frame} (ha : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl)
    (h : Exec L E log Q (.stmt .null kc a stk (setMem m b off (cpdLBytes n (convInt L.target kl z))))) :
    Exec L E log Q (.stmt (.expr (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) kc a stk m) :=
  only_exprS.exec <| (exec_compoundL ha notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

/-- **A `for` step that is a compound assignment through an lvalue**. -/
theorem exec_nullForCompoundL {cnd : Option Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {body : Stmt} {i : ForInit} {kc : Cont} {stk : List Frame}
    (ha : CpdL ⟨L, a⟩ m lhs rhs o k ct tc fc b off n s al x y z kl)
    (h : Exec L E log Q (.stmt (.for cnd (some (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) body i) kc
      a stk (setMem m b off (cpdLBytes n (convInt L.target kl z))))) :
    Exec L E log Q (.stmt .null (.loopFor cnd (some (.mk (.compoundAssign o k lhs rhs ct tc fc fe) ty cat loc)) body i
      kc) a stk m) :=
  exec_nullForStep (exec_compoundL ha notAsm_forStep) fun _ ⟨fp, he⟩ => ⟨_, fp, _, he, h⟩

end

end VerifiedCC.Logic
