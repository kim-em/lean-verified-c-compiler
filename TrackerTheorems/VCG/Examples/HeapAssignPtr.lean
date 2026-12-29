/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.HeapAssignPtr

/-!
# `tcnode_parent->next = tcnode_this;` and `tcnode_this->next = NULL;`

* `put580_eq`, `put581_eq`: nauty.c:580 and :581, in the frontend's tree of nauty
  (`TrackerTheorems.NautyCanonIO.nauty`, function 521, `firstpathnode0`; its body's
  statement 12, an `if` whose `then` branch is a block, its statements 1 and 2). Each stores
  into member 0 (`next`) of `tcnode` (composite 50) through a local pointer: at :580 through
  `tcnode_parent`, the value `tcnode_this`; at :581 through `tcnode_this`, the value `NULL`,
  in the frozen tree `nullToPointer` of `nullToPointer` of `0` (`nullE`). The types and source positions are free, except that a variable
  and its conversion share one position, and so do `0` and its two conversions.
* `hfrag580l`, `hfrag580r`, `hfrag581r`: those operands are in the heap view's fragment
  (`HFrag`); :581's through its `nullToPointer` conversions.
* `ptrVal581`: the view reads :581's right operand as the null pointer, in any memory, when
  both conversions' types are pointer types (as in the frozen tree).
* `hst581`: `reach_vcg_assignHPtrAt`'s `hst` for :581: the null pointer names no block.
* `hst580`: `hst` for :580 when the view reads `tcnode_this` as the pointer `MallocRet` names
  (at a sound memory `Mr` after the call) and the blocks shared with an address at `Mr` still
  are at the store (`KeepsPlaced`); a cell may hold an ambiguous pointer whose literal the view
  reads, and `hcq` gives such cells' pointers the same property: `MallocRet.shareable`,
  `LeafRel.storeOK`.
* `fix580`, `fix581`: `reach_vcg_assignHHeapPtr` on those statements, the fragment, value and
  `hst` premises discharged by the facts above; the location, slot and heap-block premises
  are left to the caller.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapAssignPtrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `x` read as an rvalue: its lvalue conversion, at the variable's position. -/
abbrev rdLocal (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `x->f`, member `i` of composite `c`, through the local pointer `x`. -/
abbrev memberL (x : String) (t dt mt : QualType) (l l₀ l'' : SrcPos) (c : CompositeId) (i : Nat) : Ast.Expr :=
  .mk (.member (.mk (.deref (rdLocal x t l) false) dt .lvalue l₀) c i) mt .lvalue l''

/-- nauty.c:581's `NULL` in the frozen tree: `0`, converted (`nullToPointer`) to `void *`
and then to the destination's pointer type. (A `NULL` defined as `0` would be one
conversion, C17 7.19p3, 6.3.2.3p3.) -/
abbrev nullE (ti vt pt : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .nullToPointer (.mk (.conv .nullToPointer (.mk (.intConst 0) ti .rvalue l) true false []) vt .rvalue l)
    false false []) pt .rvalue l

/-- Statement `j` of the `then` block of statement 12 of `firstpathnode0` in the frontend's
tree of nauty (module documentation). -/
def tcStmt (j : Nat) : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[521]? with
  | some d => if d.symbol = "firstpathnode0" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[12]? with
          | some (Stmt.ite _ (Stmt.block _ ts) _) => ts[j]?
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:580 is `tcnode_parent->next = tcnode_this;`**, on line 580. -/
theorem put580_eq : ∃ (t dt mt t' : QualType) (l l₀ l'' lr : SrcPos) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos),
    tcStmt 1 = some (.expr (.mk (.assign (memberL "tcnode_parent" t dt mt l l₀ l'' 50 0)
      (rdLocal "tcnode_this" t' lr)) ty cat loc)) ∧ loc.line = 580 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:581 is `tcnode_this->next = NULL;`**, on line 581. -/
theorem put581_eq : ∃ (t dt mt ti vt pt : QualType) (l l₀ l'' lz : SrcPos) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos),
    tcStmt 2 = some (.expr (.mk (.assign (memberL "tcnode_this" t dt mt l l₀ l'' 50 0) (nullE ti vt pt lz))
      ty cat loc)) ∧ loc.line = 581 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩

theorem hfrag580l {x : String} {t dt mt : QualType} {l l₀ l'' : SrcPos} {c : CompositeId} {i : Nat} :
    HFrag (memberL x t dt mt l l₀ l'' c i) :=
  .member (.deref (.conv (.inl rfl) .var))

theorem hfrag580r {x : String} {t : QualType} {l : SrcPos} : HFrag (rdLocal x t l) :=
  .conv (.inl rfl) .var

theorem hfrag581r {ti vt pt : QualType} {l : SrcPos} : HFrag (nullE ti vt pt l) :=
  .conv (.inr (.inr (.inr (.inl rfl)))) (.conv (.inr (.inr (.inr (.inl rfl)))) .intConst)

/-- The view reads `NULL` as the null pointer, in any memory, for pointer types `vt`, `pt`. -/
theorem ptrVal581 {X : Ctx} {m : Mem} {ti vt pt : QualType} {l : SrcPos} {qv qp : QualType}
    (hvt : vt.ty = .pointer qv) (hpt : pt.ty = .pointer qp) :
    VerifiedCC.Logic.ptrVal X m (nullE ti vt pt l) = some (.addr 0) := by
  simp [VerifiedCC.Logic.ptrVal, VerifiedCC.Logic.pureVal, ptrDst, hvt, hpt]

/-- **`hst` for :581**: no pointer related to the null pointer names a block. -/
theorem hst581 {M : Mem} {E : List HCell} {b : BlockId} :
    ∀ q, LeafRel E q (.addr 0) → StoreOK M b (ptrFrags q) :=
  LeafRel.storeOK (by rintro b₀ (⟨_, _, h⟩ | ⟨_, _, _, _, h, -⟩) <;> cases h)
    (fun c _ e => by simp [HCell.lit] at e)

/-- **`hst` for :580** (module documentation): the view reads `tcnode_this` as the pointer
`MallocRet` names, and `hcq` covers the cells whose literal that is. -/
theorem hst580 {L : Linked} {A : Act} {M m₁ Mr : Mem} {E : List HCell} {t : QualType} {l : SrcPos}
    {hh : Nat} {c : ExtCall} {n p : BitVec 64} {q : Ptr} {b : BlockId}
    (_hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (rdLocal "tcnode_this" t l) = some q)
    (hm : MallocRet m₁ hh c n p (.ptr q) Mr) (hok : MemOK Mr) (hkp : KeepsPlaced Mr M)
    (hcq : ∀ c ∈ E, q = c.lit → ∀ b₀, PtrBlock c.q b₀ → SharedPlaced M b₀) :
    ∀ q', LeafRel E q' q → StoreOK M b (ptrFrags q') :=
  LeafRel.storeOK (fun b₀ hb₀ => hkp b₀ (MallocRet.shareable hok hm b₀ hb₀)) hcq

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **nauty.c:580 by `reach_vcg_assignHHeapPtr`**: `tcnode_parent` pointing into a heap
block, `tcnode_this` read by the view as what `malloc` returned (`hst580`). -/
theorem fix580 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {E : List HCell} (hE : HCells M E)
    {t dt mt t' : QualType} {l l₀ l'' lr : SrcPos} {lp : Ptr}
    (hloc : locVal ⟨L, A⟩ (hview M E) (memberL "tcnode_parent" t dt mt l l₀ l'' 50 0) = some lp)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) lp = .blk b off .whole)
    (hvol : volFree ⟨L, A⟩ (memberL "tcnode_parent" t dt mt l l₀ l'' 50 0) = true) {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) mt = some (.ptr, al)) (hpt : ptrTy mt = true)
    (hs : SlotAt M b off 8 al) (hh : HeapBlock M b) {q : Ptr}
    (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (rdLocal "tcnode_this" t' lr) = some q)
    {m₁ Mr : Mem} {hh' : Nat} {c : ExtCall} {n p : BitVec 64} (hm : MallocRet m₁ hh' c n p (.ptr q) Mr)
    (hok : MemOK Mr) (hkp : KeepsPlaced Mr M)
    (hcq : ∀ c ∈ E, q = c.lit → ∀ b₀, PtrBlock c.q b₀ → SharedPlaced M b₀) {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (memberL "tcnode_parent" t dt mt l l₀ l'' 50 0)
      (rdLocal "tcnode_this" t' lr)) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q', FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q' q →
      FrB heap L (setMem m₀' b off (ptrFrags q')) A S (setMem M₁ b off (ptrFrags q')) →
      (∀ b', K b' → b' < (setMem m₀' b off (ptrFrags q')).next) →
      I (.stmt .null k A stk (setMem M₁ b off (ptrFrags q')), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem M₁ b off (ptrFrags q')), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (memberL "tcnode_parent" t dt mt l l₀ l'' 50 0)
      (rdLocal "tcnode_this" t' lr)) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignHHeapPtr hIK hF hE hfrag580l hloc hlit hvol hacc hpt hs hh hfrag580r hv
    (hst580 hv hm hok hkp hcq) hKb hK hI h

/-- **nauty.c:581 by `reach_vcg_assignHHeapPtr`**: `tcnode_this` pointing into a heap
block, the value `NULL` (`ptrVal581`, `hst581`). -/
theorem fix581 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {E : List HCell} (hE : HCells M E)
    {t dt mt ti vt pt : QualType} {l l₀ l'' lz : SrcPos} {lp : Ptr}
    (hloc : locVal ⟨L, A⟩ (hview M E) (memberL "tcnode_this" t dt mt l l₀ l'' 50 0) = some lp)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) lp = .blk b off .whole)
    (hvol : volFree ⟨L, A⟩ (memberL "tcnode_this" t dt mt l l₀ l'' 50 0) = true) {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) mt = some (.ptr, al)) (hpt : ptrTy mt = true)
    (hs : SlotAt M b off 8 al) (hh : HeapBlock M b) {qv qp : QualType} (hvt : vt.ty = .pointer qv)
    (hpt' : pt.ty = .pointer qp) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (memberL "tcnode_this" t dt mt l l₀ l'' 50 0) (nullE ti vt pt lz))
      ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q', FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q' (.addr 0) →
      FrB heap L (setMem m₀' b off (ptrFrags q')) A S (setMem M₁ b off (ptrFrags q')) →
      (∀ b', K b' → b' < (setMem m₀' b off (ptrFrags q')).next) →
      I (.stmt .null k A stk (setMem M₁ b off (ptrFrags q')), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem M₁ b off (ptrFrags q')), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (memberL "tcnode_this" t dt mt l l₀ l'' 50 0)
      (nullE ti vt pt lz)) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignHHeapPtr hIK hF hE hfrag580l hloc hlit hvol hacc hpt hs hh hfrag581r
    (ptrVal581 hvt hpt') hst581 hKb hK hI h

end

end VerifiedCC.Logic.VCG.Examples.HeapAssignPtrEx
