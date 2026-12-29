/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapFrame
import VerifiedCCLogic.ExprStep

/-!
# The view of a memory in which heap pointers are literal

The pure layer (`pureVal`, `ptrVal`, `PE`) reads an ambiguous pointer
as itself. Its arithmetic (`addPtr`) takes only a literal `.blk` or an
ambiguity committed to its upper block, which it moves as its literal
(`litC`); `ptrRelVal` takes only literals, and `condVal` applies `litC`
to the operands before calling it. Equality (`eqOutcome`) compares an
ambiguous operand by `ptrEqVal` and only where that has no outcome by
the literals. A cell holding
an ambiguous pointer `q` with `PtrTo m q b off` (`HeapPtr.lean`) reads
as `q` itself, whose arithmetic `addPtr` refuses unless its class is
committed up. An `HCell` names such a cell: offset `so` of block
`sb` holds `q`, which points to offset `off` of `b`. The *view* of `m`
for a list of them (`hview m E`) writes each cell with the literal
`.blk b off .whole`, and leaves the classes' choices as `m` has them. In the view,
the pure layer evaluates the reads through those cells.

A real evaluation of an expression whose `PE` run succeeds in the view
is that run with some pointer leaves differing (`RRel`): where the view
has `.blk b off .whole`, the real run may have `q` (`LeafRel`), read
from the cell or, before any commit, `q + 0`.

* `hview`, `writeAll`: the view.
* `LeafRel`, `RRel`, `RRels`: real trees against view trees.
* `RRel.W`, `RRel.done_none`, `RRel.plug`: work, being done and plugging
  agree.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **A cell holding a heap pointer**: offset `so` of block `sb` holds
`q`, which points to offset `off` of `b`. -/
structure HCell where
  sb : BlockId
  so : Nat
  q : Ptr
  b : BlockId
  off : Nat

/-- The literal pointer the view puts in the cell. -/
def HCell.lit (c : HCell) : Ptr := .blk c.b c.off .whole

/-- Write each cell with its literal pointer. -/
def writeAll (m : Mem) : List HCell → Mem
  | [] => m
  | c :: E => writeAll (storePtrMem m c.sb c.so c.lit) E

/-- **The view** (module documentation). -/
def hview (m : Mem) (E : List HCell) : Mem := writeAll m E

/-- A real pointer leaf against the view's: the same, or a cell's
pointer where the view has its literal. -/
def LeafRel (E : List HCell) (p pv : Ptr) : Prop := p = pv ∨ ∃ c ∈ E, p = c.q ∧ pv = c.lit

theorem LeafRel.refl (E : List HCell) (p : Ptr) : LeafRel E p p := .inl rfl

/-- The conversions of the engine's fragment, to the type `ty`: lvalue
conversion, array decay, the integer conversions of an integer operand,
the `nullToPointer` tag, of any operand: the frontend's conversion of a
null pointer constant to a pointer type (C17 6.3.2.3p3), its only steps
`Conv.nullInt` and `Conv.nullPtr` (nauty's `NULL` is `((void *)0)`,
`nullToPointer` of `nullToPointer` of `0`, in the frozen tree), and two
conversions of a pointer that keep it: an identity cast (`castSameB`, the
step `Conv.castPtr`, C17 6.5.4p5), and a pointer-to-pointer conversion
that adds qualifiers (C17 6.3.2.3p2) or is from a pointer to `void`
(the model's `fromVoidPtr`, which also takes qualified `void` and puts no
condition on the destination; C17's rule is 6.3.2.3p1, docs/C-SEMANTICS.md
on `Conv.ptrToPtr`), or is to a pointer to `void` whose qualifiers ask
an alignment of at most 1 (nauty's implicit conversion of an argument
of `free` to `void *`, C17 6.5.2.2p7), the steps `Conv.ptrToPtr` and `Red.convQualImplicit`.

Any other pointer-to-pointer conversion justified only by the alignment
of the pointer (6.3.2.3p7, `Conv.ptrToPtr`'s third disjunct) is not in
the fragment: where the requirement exceeds 1, whether it is defined
depends on the pointer, and the real pointer (an ambiguous one, say) and
the view's (a cell's literal block pointer) may differ in it, so a step
of one need not be a step of the other. (Other conversions asking only
1, such as `int *` to `char *`, are defined at every pointer too, but
are left out.) A target of `void` with alignment at most 1 asks an alignment of
1 (`ptrAlign`), which every pointer has (`HConv.ptrToPtr`). -/
def HConv (k : ConvKind) (e : Ast.Expr) (ty : QualType) : Prop :=
  k = .lvalue ∨ k = .arrayDecay ∨ (intConvKind k = true ∧ ∃ ik, e.ty.ty = .int ik) ∨ k = .nullToPointer ∨
    (k = .cast ∧ castSameB e.ty.ty ty.ty = true) ∨
    (k = .pointerToPointer ∧ ∃ q, ty.ty = .pointer q ∧ (addsQuals e.ty.ty q = true ∨ fromVoidPtr e.ty.ty = true)) ∨
    (k = .pointerToPointer ∧ ∃ q, ty.ty = .pointer q ∧ q.ty = .void ∧ q.quals.align ≤ 1)

/-- A pointer to `void` whose qualifiers ask an alignment of at most 1
asks an alignment of 1 (`rowAlign` falls back to 1 for `void`). -/
theorem ptrAlign_void_le {T : Target} {P : Program} {q : QualType} (hv : q.ty = .void) (hal : q.quals.align ≤ 1) :
    ptrAlign T P q = 1 := by
  simp only [ptrAlign, rowAlign, hv, objAlign, scalarAlign, LeanCFrontend.Check.alignOfTy]
  simp
  omega

/-- A pointer-to-pointer conversion of the fragment is defined at every
pointer: it adds qualifiers, is from `void *`, or asks an alignment of 1. -/
theorem HConv.ptrToPtr {e : Ast.Expr} {ty : QualType} (hc : HConv .pointerToPointer e ty) :
    ∃ q, ty.ty = .pointer q ∧ ∀ (T : Target) (P : Program) (m : Mem) (p : Ptr),
      fromVoidPtr e.ty.ty = true ∨ addsQuals e.ty.ty q = true ∨ m.Aligned (m.norm p) (ptrAlign T P q) := by
  rcases hc with hc | hc | ⟨hc, -⟩ | hc | ⟨hc, -⟩ | ⟨-, q, hq, hc⟩ | ⟨-, q, hq, hv, hal⟩
  · cases hc
  · cases hc
  · simp [intConvKind] at hc
  · cases hc
  · cases hc
  · exact ⟨q, hq, fun _ _ _ _ => hc.elim (fun h => .inr (.inl h)) .inl⟩
  · exact ⟨q, hq, fun _ _ _ _ => .inr (.inr fun _ _ => by rw [ptrAlign_void_le hv hal, Nat.mod_one])⟩

/-- **The expressions of the engine's fragment**: integer constants,
variables, lvalue conversions, array decay, integer conversions,
arithmetic, comparisons, unary operators, `!`, pointer arithmetic, `*`,
members and `&`, `nullToPointer` conversions, and the conversions of a
pointer that keep it and are defined at every pointer (`HConv`). (No pointer difference, other pointer
cast or conversion, or string literal.) -/
inductive HFrag : Ast.Expr → Prop
  | intConst {v ty cat loc} : HFrag (.mk (.intConst v) ty cat loc)
  | var {r ty cat loc} : HFrag (.mk (.var r) ty cat loc)
  | conv {k e cst fe rp ty cat loc} : HConv k e ty → HFrag e → HFrag (.mk (.conv k e cst fe rp) ty cat loc)
  | arith {o k a b fe ty cat loc} : HFrag a → HFrag b → HFrag (.mk (.arith o k a b fe) ty cat loc)
  | cmp {o k a b fe ty cat loc} : HFrag a → HFrag b → HFrag (.mk (.cmp o k a b fe) ty cat loc)
  | unary {op k a ty cat loc} : HFrag a → HFrag (.mk (.unary op k a) ty cat loc)
  | logNot {a ty cat loc} : HFrag a → HFrag (.mk (.logNot a) ty cat loc)
  | ptrAdd {a i sz sub ty cat loc} : HFrag a → HFrag i → HFrag (.mk (.ptrAdd a i sz sub) ty cat loc)
  | deref {p sb ty cat loc} : HFrag p → HFrag (.mk (.deref p sb) ty cat loc)
  | member {e c i ty cat loc} : HFrag e → HFrag (.mk (.member e c i) ty cat loc)
  | addrOf {e ty cat loc} : HFrag e → HFrag (.mk (.addrOf e) ty cat loc)

/-- **A node of the fragment**, with its operands. -/
def HNode (n : ExprNode) (ty : QualType) : Prop := ∃ cat loc, HFrag (.mk n ty cat loc)

mutual
/-- **A real tree against a view tree**: the same, but for pointer leaves
related by `LeafRel`. -/
inductive RRel (E : List HCell) : RExpr → RExpr → Prop
  | src {e : Ast.Expr} : HFrag e → RRel E (.src e) (.src e)
  | val {v : Val} {fp : Footprint} : (∀ p, v ≠ .ptr p) → RRel E (.val v fp) (.val v fp)
  | ptr {p pv : Ptr} {fp : Footprint} : LeafRel E p pv → RRel E (.val (.ptr p) fp) (.val (.ptr pv) fp)
  | loc {p pv : Ptr} {fp : Footprint} : LeafRel E p pv → RRel E (.loc p fp) (.loc pv fp)
  | op {n : ExprNode} {ty : QualType} {ks ks' : List RExpr} : HNode n ty → RRels E ks ks' → RRel E (.op n ty ks) (.op n ty ks')

/-- `RRel` kid by kid. -/
inductive RRels (E : List HCell) : List RExpr → List RExpr → Prop
  | nil : RRels E [] []
  | cons {k k' : RExpr} {ks ks' : List RExpr} : RRel E k k' → RRels E ks ks' → RRels E (k :: ks) (k' :: ks')
end

theorem RRel.val' {E : List HCell} {v : Val} {fp : Footprint} : RRel E (.val v fp) (.val v fp) := by
  cases v with
  | ptr p => exact .ptr (.refl E p)
  | _ => exact .val (by simp)

section
variable {E : List HCell}

mutual
theorem RRel.W_eq : ∀ {r r' : RExpr}, RRel E r r' → W r = W r'
  | _, _, .src _ => rfl
  | _, _, .val _ => rfl
  | _, _, .ptr _ => rfl
  | _, _, .loc _ => rfl
  | _, _, .op _ h => by simp only [W, RRels.Wl_eq h]

theorem RRels.Wl_eq : ∀ {ks ks' : List RExpr}, RRels E ks ks' → Wl ks = Wl ks'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [Wl, RRel.W_eq h, RRels.Wl_eq hs]
end

theorem RRel.done_eq {r r' : RExpr} (h : RRel E r r') : r.done = r'.done := by
  cases h <;> rfl

theorem RRels.length_eq : ∀ {ks ks' : List RExpr}, RRels E ks ks' → ks.length = ks'.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [hs.length_eq]

theorem RRels.get : ∀ {ks ks' : List RExpr}, RRels E ks ks' → ∀ {i : Nat} {k : RExpr}, ks[i]? = some k →
    ∃ k', ks'[i]? = some k' ∧ RRel E k k'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h hs, 0, _, hk => by simp at hk; subst hk; exact ⟨_, rfl, h⟩
  | _, _, .cons _ hs, i + 1, _, hk => by simpa using hs.get (i := i) (by simpa using hk)

theorem RRels.get' : ∀ {ks ks' : List RExpr}, RRels E ks ks' → ∀ {i : Nat} {k' : RExpr}, ks'[i]? = some k' →
    ∃ k, ks[i]? = some k ∧ RRel E k k'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons h hs, 0, _, hk => by simp at hk; subst hk; exact ⟨_, rfl, h⟩
  | _, _, .cons _ hs, i + 1, _, hk => by simpa using hs.get' (i := i) (by simpa using hk)

theorem RRels.set : ∀ {ks ks' : List RExpr}, RRels E ks ks' → ∀ (i : Nat) {k k' : RExpr}, RRel E k k' →
    RRels E (ks.set i k) (ks'.set i k')
  | _, _, .nil, _, _, _, _ => by simpa using RRels.nil
  | _, _, .cons _ hs, 0, _, _, hk => by simpa using RRels.cons hk hs
  | _, _, .cons h hs, i + 1, _, _, hk => by simpa using RRels.cons h (hs.set i hk)

/-- **Plugging, real to view**: the redex the real tree plugs has a view
twin, and plugging related results gives related trees. -/
theorem RRel.plug {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') : ∀ {rv : RExpr}, RRel E r rv →
    ∃ rv₀, RRel E r₀ rv₀ ∧ ∀ {xv : RExpr}, RRel E x xv → ∃ rv', Plug rv rv₀ xv rv' ∧ RRel E r' rv' := by
  induction hp with
  | here => intro rv h; exact ⟨rv, h, fun hx => ⟨_, .here, hx⟩⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro rv h
    cases h with
    | op hn hs =>
      obtain ⟨kv, hkv, hrel⟩ := hs.get hk
      obtain ⟨rv₀, h₀, back⟩ := ih hrel
      exact ⟨rv₀, h₀, fun hx => by
        obtain ⟨kv', hp', hr'⟩ := back hx
        exact ⟨_, .kid hkv hp', .op hn (hs.set i hr')⟩⟩
  | seqd _ _ => intro rv h; cases h
  | pend _ _ => intro rv h; cases h

/-- **Plugging, view to real.** -/
theorem RRel.plug' {rv rv₀ xv rv' : RExpr} (hp : Plug rv rv₀ xv rv') : ∀ {r : RExpr}, RRel E r rv →
    ∃ r₀, RRel E r₀ rv₀ ∧ ∀ {x : RExpr}, RRel E x xv → ∃ r', Plug r r₀ x r' ∧ RRel E r' rv' := by
  induction hp with
  | here => intro r h; exact ⟨r, h, fun hx => ⟨_, .here, hx⟩⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro r h
    cases h with
    | op hn hs =>
      obtain ⟨kr, hkr, hrel⟩ := hs.get' hk
      obtain ⟨r₀', h₀, back⟩ := ih hrel
      exact ⟨r₀', h₀, fun hx => by
        obtain ⟨kr', hp', hr'⟩ := back hx
        exact ⟨_, .kid hkr hp', .op hn (hs.set i hr')⟩⟩
  | seqd _ _ => intro r h; cases h
  | pend _ _ => intro r h; cases h

end

/-! ### The view's memory -/

/-- The view's byte `j` of block `x`, over the original byte `o`: the
fragment of the last cell covering it, if any. -/
def wb : List HCell → BlockId → Nat → AByte → AByte
  | [], _, _, o => o
  | c :: E, x, j, o => wb E x j (if x = c.sb ∧ c.so ≤ j ∧ j < c.so + 8 then .frag c.lit (j - c.so) else o)

/-- The view's block `x`. -/
def wblk (E : List HCell) (x : BlockId) (blk : Block) : Block :=
  { blk with contents := fun j => wb E x j (blk.contents j) }

theorem wb_cases : ∀ (E : List HCell) (x : BlockId) (j : Nat) (o : AByte),
    ((∀ c ∈ E, ¬ (x = c.sb ∧ c.so ≤ j ∧ j < c.so + 8)) ∧ wb E x j o = o) ∨
      ∃ c ∈ E, (x = c.sb ∧ c.so ≤ j ∧ j < c.so + 8) ∧ wb E x j o = .frag c.lit (j - c.so)
  | [], _, _, _ => .inl ⟨by simp, rfl⟩
  | c :: E, x, j, o => by
    rcases wb_cases E x j (if x = c.sb ∧ c.so ≤ j ∧ j < c.so + 8 then .frag c.lit (j - c.so) else o) with
      ⟨hn, he⟩ | ⟨d, hd, hcov, he⟩
    · by_cases hc : x = c.sb ∧ c.so ≤ j ∧ j < c.so + 8
      · exact .inr ⟨c, by simp, hc, by simp only [wb]; rw [he]; simp [hc]⟩
      · refine .inl ⟨?_, by simp only [wb]; rw [he]; simp [hc]⟩
        intro d hd; rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · exact hn d hd
    · exact .inr ⟨d, List.mem_cons_of_mem _ hd, hcov, he⟩

theorem commit_eq (m : Mem) (p : Ptr) (c : Bool) : m.commit p c = { m with ambChoice := (m.commit p c).ambChoice } := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem setBytes_ptrFrags_wblk (c : HCell) (E : List HCell) (blk : Block) :
    wblk E c.sb (Mem.setBytes blk c.so (ptrFrags c.lit)) = wblk (c :: E) c.sb blk := by
  simp only [wblk, Mem.setBytes, wb]
  congr 1
  funext j
  congr 1
  by_cases h : c.so ≤ j ∧ j < c.so + 8
  · have : j - c.so < 8 := by omega
    simp [h, ptrFrags, List.getD_eq_getElem?_getD, this]
  · simp [h, ptrFrags_length]

theorem writeAll_eq : ∀ (m : Mem) (E : List HCell),
    writeAll m E = { m with blocks := fun x => (m.blocks x).map (wblk E x) }
  | m, [] => by
    have : ∀ x, (m.blocks x).map (wblk [] x) = m.blocks x := fun x => by
      cases m.blocks x <;> simp [wblk, wb]
    simp only [writeAll, this]
  | m, c :: E => by
    simp only [writeAll]
    rw [writeAll_eq _ E]
    simp only [storePtrMem, setMem]
    split
    · rename_i blk hb
      simp only [Mem.update]
      congr 1
      funext x
      by_cases hx : x = c.sb
      · subst hx; simp [hb, setBytes_ptrFrags_wblk]
      · simp only [hx, ite_false]
        cases h : m.blocks x <;> simp [wblk, wb, hx]
    · rename_i hb
      congr 1
      funext x
      by_cases hx : x = c.sb
      · subst hx
        simp [hb]
      · cases h : m.blocks x <;> simp [wblk, wb, hx]

/-- The view makes no choice: it only writes the cells. -/
theorem hview_choiceOf (m : Mem) (E : List HCell) (i : Nat) : (hview m E).choiceOf i = m.choiceOf i := by
  unfold hview; rw [writeAll_eq]; rfl

theorem hview_blocks (m : Mem) (E : List HCell) (x : BlockId) :
    (hview m E).blocks x = (m.blocks x).map (wblk E x) := by
  unfold hview; rw [writeAll_eq]

theorem readOK_wblk {E : List HCell} {x : BlockId} {blk : Block} {o n al : Nat} :
    ReadOK (wblk E x blk) o n al ↔ ReadOK blk o n al := by
  simp [ReadOK, BlkAligned, wblk, Block.isObject, blockVolFree]

theorem getBytes_wblk (E : List HCell) (x : BlockId) (blk : Block) (o n : Nat) :
    Mem.getBytes (wblk E x blk) o n = (List.range n).map fun i => wb E x (o + i) (blk.contents (o + i)) := rfl

/-- **An integer read in the view is the same read in `m`.** -/
theorem cellValAt_hview {m : Mem} {E : List HCell} {x : BlockId} {o n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt (hview m E) x o n s al = some v) : cellValAt m x o n s al = some v := by
  obtain ⟨blk', ints, hb', hok, hints, rfl⟩ := cellValAt_some h
  rw [hview_blocks] at hb'
  obtain ⟨blk, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  have heq : Mem.getBytes (wblk E x blk) o n = Mem.getBytes blk o n := by
    rw [getBytes_wblk]
    apply List.map_congr_left
    intro i hi
    rcases wb_cases E x (o + i) (blk.contents (o + i)) with ⟨-, he⟩ | ⟨c, -, -, he⟩
    · exact he
    · exfalso
      obtain ⟨y, hy⟩ := intsOf_mem hints (wb E x (o + i) (blk.contents (o + i)))
        (by rw [getBytes_wblk]; exact List.mem_map.mpr ⟨i, hi, rfl⟩)
      rw [he] at hy; cases hy
  simp only [cellValAt, hb, readOK_wblk.mp hok, ↓reduceIte, ← heq, hints, Option.map_some]

theorem wholePtr_eq {bs : List AByte} {p : Ptr} (h : Mem.wholePtr bs = some p) :
    bs = (List.range 8).map (fun i => (.frag p i : AByte)) := by
  unfold Mem.wholePtr at h
  split at h
  · split at h
    · rename_i q _ _ heq; cases h; exact heq
    · cases h
  · cases h

/-- **A pointer read in the view**: the same read in `m`, or exactly a
cell's, whose literal the view reads where `m` has the cell's pointer. -/
theorem ptrCellAt_hview {m : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt m c.sb c.so 8 = some c.q)
    {x : BlockId} {o al : Nat} {p : Ptr} (h : ptrCellAt (hview m E) x o al = some p) :
    ptrCellAt m x o al = some p ∨ ∃ c ∈ E, x = c.sb ∧ o = c.so ∧ p = c.lit ∧ ptrCellAt m x o al = some c.q := by
  obtain ⟨blk', hb', hok, hw⟩ := ptrCellAt_some h
  rw [hview_blocks] at hb'
  obtain ⟨blk, hb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  have hbs := wholePtr_eq hw
  rw [getBytes_wblk] at hbs
  have hi : ∀ i, i < 8 → wb E x (o + i) (blk.contents (o + i)) = .frag p i := by
    intro i hi
    have := congrArg (fun l => l[i]?) hbs
    simpa [hi] using this
  by_cases hex : ¬ ∃ i, i < 8 ∧ ∃ c ∈ E, x = c.sb ∧ c.so ≤ o + i ∧ o + i < c.so + 8
  · have hall : ∀ i, i < 8 → ∀ c ∈ E, ¬ (x = c.sb ∧ c.so ≤ o + i ∧ o + i < c.so + 8) :=
      fun i hi c hc hcov => hex ⟨i, hi, c, hc, hcov⟩
    left
    have heq : Mem.getBytes (wblk E x blk) o 8 = Mem.getBytes blk o 8 := by
      rw [getBytes_wblk]
      apply List.map_congr_left
      intro i hi'
      rcases wb_cases E x (o + i) (blk.contents (o + i)) with ⟨-, he⟩ | ⟨c, hc, hcov, -⟩
      · exact he
      · exact absurd hcov (hall i (by simpa using hi') c hc)
    simp only [ptrCellAt, hb, readOK_wblk.mp hok, ↓reduceIte, ← heq, hw]
  · right
    obtain ⟨i, hi8, c₀, hc₀, hcov₀⟩ := Classical.not_not.mp hex
    rcases wb_cases E x (o + i) (blk.contents (o + i)) with ⟨hn, -⟩ | ⟨c, hc, ⟨rfl, h1, h2⟩, he⟩
    · exact absurd hcov₀ (hn c₀ hc₀)
    · rw [hi i hi8] at he
      simp only [AByte.frag.injEq] at he
      obtain ⟨rfl, hk⟩ := he
      have hso : o = c.so := by omega
      subst hso
      refine ⟨c, hc, rfl, rfl, rfl, ?_⟩
      obtain ⟨blk₂, hb₂, -, hw₂⟩ := ptrCellAt_some (hE c hc)
      rw [hb] at hb₂; cases hb₂
      simp only [ptrCellAt, hb, readOK_wblk.mp hok, ↓reduceIte, hw₂]


/-! ### Reads through a heap pointer -/

theorem cellValAt_commit (m : Mem) (p : Ptr) (cb : Bool) (x : BlockId) (o n : Nat) (s : Bool) (al : Nat) :
    cellValAt (m.commit p cb) x o n s al = cellValAt m x o n s al := by
  simp only [cellValAt, PtrTo.commit_blocks]

theorem ptrCellAt_commit (m : Mem) (p : Ptr) (cb : Bool) (x : BlockId) (o al : Nat) :
    ptrCellAt (m.commit p cb) x o al = ptrCellAt m x o al := by
  simp only [ptrCellAt, PtrTo.commit_blocks]

/-- **A read through `q` is a read at its block in the committed memory.** -/
theorem PtrTo.load_blk {m : Mem} {q : Ptr} {b off : Nat} {c : Chunk} {al : Nat} {b' : BlockId} {off' : Nat}
    {m₁ : Mem} {v : Val} (h : PtrTo m q b off) (hb : m.aliveB b = true) (hl : m.Load c al q b' off' m₁ v)
    {blk : Block} (hbk : m.blocks b = some blk) (hok : ReadOK blk off c.size al) (ps : PtrSub) :
    b' = b ∧ off' = off ∧ (m.commit q true).Load c al (.blk b off ps) b off m₁ v := by
  obtain ⟨rfl, rfl, blk', hb', hd⟩ := h.load_inv hb hl
  rw [hbk] at hb'; cases hb'
  refine ⟨rfl, rfl, .mk (resolve_at (by rw [PtrTo.commit_blocks]; exact hbk) hok) (by rw [PtrTo.commit_blocks]; exact hbk) ?_⟩
  simpa [Mem.commit] using hd

/-- **An integer read through `q` of a cell with an integer**: the
value, the memory after the commit of `q`. -/
theorem PtrTo.loadV_cellAt_inv {m : Mem} {q : Ptr} {b off n : Nat} {s : Bool} {al : Nat} {x : Int}
    (h : PtrTo m q b off) (hc : cellValAt m b off n s al = some x) {b' : BlockId} {off' : Nat} {m₁ : Mem} {v : Val}
    (hl : m.LoadV (.int n s) al q b' off' m₁ v) : b' = b ∧ off' = off ∧ m₁ = m.commit q true ∧ v = .int x := by
  obtain ⟨blk, ints, hbk, hok, -, -⟩ := cellValAt_some hc
  have hb : m.aliveB b = true := by simp [Mem.aliveB, hbk, hok.2.1]
  have hc' : cellValAt (m.commit q true) b off n s al = some x := by rw [cellValAt_commit]; exact hc
  have key : ∀ {m₂ v₂ b₂ off₂}, m.Load (.int n s) al q b₂ off₂ m₂ v₂ →
      b₂ = b ∧ off₂ = off ∧ m₂ = m.commit q true ∧ v₂ = .int x := by
    intro m₂ v₂ b₂ off₂ hl₂
    obtain ⟨rfl, rfl, hl'⟩ := h.load_blk hb hl₂ hbk (by simpa [Chunk.size] using hok) .whole
    exact load_cellAt_inv hc' hl'
  cases hl with
  | char hch =>
    cases hch with
    | load hl₀ _ => exact key hl₀
    | regLike hl₀ => exact absurd (key hl₀).2.2.2 (by simp)
    | undef hl₀ => exact absurd (key hl₀).2.2.2 (by simp)
    | pick hl₀ => exact absurd (key hl₀).2.2.2 (by simp)
  | wide _ hl₀ hx hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := key hl₀
    cases hp with
    | mk hb₀ _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨y, hy⟩ := cellValAt_byte hc hb₀ (i := i) (by simpa [hx, Chunk.size] using hi)
      rw [hy] at hu; cases hu
  | other _ hl₀ => exact key hl₀

/-- **The integer read through `q`** exists. -/
theorem PtrTo.loadV_cellAt {m : Mem} {q : Ptr} {b off n : Nat} {s : Bool} {al : Nat} {x : Int}
    (h : PtrTo m q b off) (hc : cellValAt m b off n s al = some x) :
    m.LoadV (.int n s) al q b off (m.commit q true) (.int x) := by
  obtain ⟨blk, ints, hbk, hok, hi, rfl⟩ := cellValAt_some hc
  refine Mem.LoadV.ofLoad (.mk (h.resolve hbk hok.2.1 hok.2.2.1 (by simpa [Chunk.size] using hok.2.2.2.1)
    (BlkAligned.aligned hbk hok.2.2.2.2.1 hok.2.2.2.2.2.1)) hbk ?_) (by simp)
  have hl := load_cellAt (m := m.commit q true) (ps := .whole) (by rw [cellValAt_commit]; exact hc)
  cases hl with
  | mk _ hb' hd =>
    rw [PtrTo.commit_blocks, hbk] at hb'; cases hb'
    simpa [Mem.commit] using hd

/-- **A pointer read through `q` of a cell with a whole pointer.** -/
theorem PtrTo.loadV_ptrCellAt_inv {m : Mem} {q : Ptr} {b off al : Nat} {p : Ptr} {c : Chunk}
    (h : PtrTo m q b off) (hch : c = .ptr ∨ c = .fnPtr) (hc : ptrCellAt m b off al = some p)
    {b' : BlockId} {off' : Nat} {m₁ : Mem} {v : Val}
    (hl : m.LoadV c al q b' off' m₁ v) : b' = b ∧ off' = off ∧ m₁ = m.commit q true ∧ v = .ptr p := by
  obtain ⟨blk, hbk, hok, hw⟩ := ptrCellAt_some hc
  have hb : m.aliveB b = true := by simp [Mem.aliveB, hbk, hok.2.1]
  have hsz : c.size = 8 := by rcases hch with rfl | rfl <;> rfl
  have hc' : ptrCellAt (m.commit q true) b off al = some p := by rw [ptrCellAt_commit]; exact hc
  have key : ∀ {m₂ v₂ b₂ off₂}, m.Load c al q b₂ off₂ m₂ v₂ →
      b₂ = b ∧ off₂ = off ∧ m₂ = m.commit q true ∧ v₂ = .ptr p := by
    intro m₂ v₂ b₂ off₂ hl₂
    obtain ⟨rfl, rfl, hl'⟩ := h.load_blk hb hl₂ hbk (by rw [hsz]; exact hok) .whole
    exact load_ptrCellAt_inv hch hc' hl'
  cases hl with
  | char => rcases hch with hch | hch <;> cases hch
  | wide _ hl₀ hx hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := key hl₀
    cases hp with
    | mk hb₀ _ _ hex =>
      rw [hbk] at hb₀; cases hb₀
      obtain ⟨i, hi, hu⟩ := hex
      rw [hx] at hi
      exact absurd hu (wholePtr_getBytes_ne_undef hw (by omega))
  | other _ hl₀ => exact key hl₀

theorem PtrTo.loadV_ptrCellAt {m : Mem} {q : Ptr} {b off al : Nat} {p : Ptr} {c : Chunk}
    (h : PtrTo m q b off) (hch : c = .ptr ∨ c = .fnPtr) (hc : ptrCellAt m b off al = some p) :
    m.LoadV c al q b off (m.commit q true) (.ptr p) := by
  obtain ⟨blk, hbk, hok, -⟩ := ptrCellAt_some hc
  have hsz : c.size = 8 := by rcases hch with rfl | rfl <;> rfl
  refine Mem.LoadV.ofLoad (.mk (h.resolve hbk hok.2.1 hok.2.2.1 (by rw [hsz]; exact hok.2.2.2.1)
    (BlkAligned.aligned hbk hok.2.2.2.2.1 hok.2.2.2.2.2.1)) hbk ?_) (by simp)
  have hl := load_ptrCellAt (m := m.commit q true) (ps := .whole) hch (by rw [ptrCellAt_commit]; exact hc)
  cases hl with
  | mk _ hb' hd =>
    rw [PtrTo.commit_blocks, hbk] at hb'; cases hb'
    simpa [Mem.commit] using hd

end VerifiedCC.Logic.VCG
