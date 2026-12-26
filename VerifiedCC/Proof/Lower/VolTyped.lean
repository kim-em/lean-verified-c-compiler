/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Progress.Inv

/-!
# `Typed` admits no access through a volatile lvalue (for now)

Volatile part (c), c-2a-iii: the lowering makes an access through a
volatile-qualified lvalue a volatile access (`LowRAt.vload`, `vassign`,
`vcompound`, `vptrCompound`, `vincDec`, `vptrIncDec`). `Typed` types
every value through `Slice.QualType.slice?` or `Slice.QualType.flt?`,
whose qualifiers (`Slice.sliceQuals`) are never `volatile`, so a typed
expression has none of those nodes at `vol := false`
(`typed_not_volNode`). `GEAt`, at either `bf`, has no volatile read-modify-write
(`ge_not_volRMWNode`) until iii-3 (refused at `vol := true` before
then).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- A node that accesses an object through a volatile lvalue: its lvalue
conversion, assignment, compound assignment or `++`/`--`. -/
def VolNode : ExprNode → Prop
  | .conv .lvalue e _ _ _ => e.ty.quals.volatile = true
  | .assign l _ | .compoundAssign _ _ l .. | .incDec _ _ l .. | .ptrCompoundAssign l .. | .ptrIncDec _ _ l _ =>
      l.ty.quals.volatile = true
  | _ => False

/-- A type the slice or the floats slice has a value of is not volatile. -/
theorem qual_nonvol {es : Array EnumInfo} {q : QualType}
    (h : (Slice.QualType.slice? es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) :
    q.quals.volatile = false := by
  obtain ⟨t, qs, w⟩ := q
  rcases h with h | h
  · simp only [Slice.QualType.slice?] at h
    split at h
    · rename_i hq; simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1.1
    · cases h
  · unfold Slice.QualType.flt? at h
    split at h <;> (try split at h) <;> simp_all [Slice.sliceQuals, QualType.quals]

theorem scalar_nonvol {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isScalar es e = true) : e.ty.quals.volatile = false :=
  qual_nonvol (.inl h)

theorem flt_nonvol {e : Ast.Expr} (h : Typed.isFlt e = true) : e.ty.quals.volatile = false :=
  qual_nonvol (es := #[]) (.inr h)

theorem intTy_nonvol {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isIntTy es e = true) : e.ty.quals.volatile = false := by
  obtain ⟨_, hk⟩ := intTy_of h; exact slice_nonvol hk

theorem ptr_nonvol {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isPtr es e = true) : e.ty.quals.volatile = false := by
  obtain ⟨_, hk⟩ := ptr_of h; exact slice_nonvol hk

/-- **A typed expression accesses no object through a volatile lvalue.** -/
theorem typed_not_volNode {Y : Typed.Ctx} {fl am bf : Bool} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (h : Typed.expr Y (.mk n ty c l) fl false false am bf = true) (hv : VolNode n) : False := by
  cases n with
  | conv k e cf fe rp =>
    cases k <;> simp only [VolNode] at hv
    cases fl <;> cases bf
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
      rw [scalar_nonvol h.1.2] at hv; cases hv
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
      rw [scalar_nonvol h.1.2] at hv; cases hv
    all_goals
      simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h
        rw [flt_nonvol h.1.2] at hv; cases hv
      · simp only [Typed.node', Bool.and_eq_true] at h
        rw [scalar_nonvol h.1.2] at hv; cases hv
  | assign lv rv =>
    simp only [VolNode] at hv
    have hag : ∀ {fl'}, Typed.node' Y ty (.assign lv rv) fl' false false am bf = true → False := fun h => by
      cases bf <;> (
        simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.2 with h | h
        · rw [scalar_nonvol h.1.1.1] at hv; cases hv
        · unfold Typed.aggAssignOk at h
          split at h
          · split at h
            · simp only [Bool.and_eq_true] at h
              rw [(aggAssignShape_nonvol h.1.2).1] at hv; cases hv
            · cases h
          · cases h)
    cases fl
    · exact hag h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h
        rw [flt_nonvol h.1.1.1.2] at hv; cases hv
      · exact hag h
  | compoundAssign op k lv rv ct c₁ c₂ fe =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.compoundAssign op k lv rv ct c₁ c₂ fe) fl' false false am bf = true → False := fun h => by
      cases bf <;> (
        simp only [Typed.node', Bool.and_eq_true] at h
        rw [intTy_nonvol h.1.1.1.1.1.1.1.2] at hv; cases hv)
    cases fl
    · exact hn h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.1.1.1.1.1.2 with h' | h'
        · rw [intTy_nonvol h'.1] at hv; cases hv
        · rw [flt_nonvol h'] at hv; cases hv
      · exact hn h
  | incDec pre inc lv k ct fe =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.incDec pre inc lv k ct fe) fl' false false am bf = true → False := fun h => by
      cases bf <;> (
        simp only [Typed.node', Bool.and_eq_true] at h
        rw [intTy_nonvol h.1.1.1.1.2] at hv; cases hv)
    cases fl
    · exact hn h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h
        rw [flt_nonvol h.1.1.1.2] at hv; cases hv
      · exact hn h
  | ptrCompoundAssign lv i sz sub =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.ptrCompoundAssign lv i sz sub) fl' false false am bf = true → False := fun h => by
      cases bf <;> (
        simp only [Typed.node', Bool.and_eq_true] at h
        rw [ptr_nonvol h.1.1.1.1.1.2] at hv; cases hv)
    cases fl
    · exact hn h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte] at h; exact hn h
  | ptrIncDec pre inc lv sz =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.ptrIncDec pre inc lv sz) fl' false false am bf = true → False := fun h => by
      cases bf <;> (
        simp only [Typed.node', Bool.and_eq_true] at h
        rw [ptr_nonvol h.1.1.2] at hv; cases hv)
    cases fl
    · exact hn h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte] at h; exact hn h
  | _ => simp only [VolNode] at hv

/-- A node that reads and writes an object through a volatile lvalue: its
compound assignment or `++`/`--` (`C.VolRMW`). -/
def VolRMWNode : ExprNode → Prop
  | .compoundAssign _ _ l .. | .incDec _ _ l .. | .ptrCompoundAssign l .. | .ptrIncDec _ _ l _ =>
      l.ty.quals.volatile = true
  | _ => False

/-- **Nor is a volatile read-modify-write a node of an expression every
part of which has a rule** (`GEAt`, at either `bf`: `C.NodeInSlice` asks a non-volatile
lvalue of each, and `NodeOK`'s `VolOK` is a load or an assignment). A
volatile load or assignment is one (iii-2b); a read-modify-write is
admitted by iii-3. -/
theorem ge_not_volRMWNode {L : C.Linked} {a : C.Act} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos}
    {bf : Bool} (h : Progress.GEAt L a bf (.mk n ty c l)) (hv : VolRMWNode n) : False := by
  cases h with
  | node _ hn _ _ =>
    unfold VolRMWNode at hv
    split at hv
    all_goals first
      | exact hv.elim
      | rcases hn with hn | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h⟩ | hn | hn | hn
        · simp only [C.NodeInSlice, hv] at hn; exact Bool.noConfusion hn.1
        · cases h
        · cases h
        · simp [Progress.AggOK, hv] at hn
        · simp [Progress.VolOK] at hn
        · simp [Progress.AtomOK] at hn
  | vm hk => cases n <;> simp [C.vmKids, VolRMWNode] at hk hv
  | _ => simp [VolRMWNode] at hv

end VerifiedCC.Proof.Lower
