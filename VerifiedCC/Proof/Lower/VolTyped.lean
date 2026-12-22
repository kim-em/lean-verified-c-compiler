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
expression has none of those nodes (`typed_not_volNode`): the proofs
that take `Typed` dismiss those constructors with it until `Typed`
admits volatile lvalues behind a flag (c-2a-iii's PR iii-0).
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
theorem qual_nonvol {q : QualType}
    (h : (Slice.QualType.slice? q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) :
    q.quals.volatile = false := by
  obtain ⟨t, qs, w⟩ := q
  rcases h with h | h
  · simp only [Slice.QualType.slice?] at h
    split at h
    · rename_i hq; simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1.1
    · cases h
  · unfold Slice.QualType.flt? at h
    split at h <;> (try split at h) <;> simp_all [Slice.sliceQuals, QualType.quals]

theorem scalar_nonvol {e : Ast.Expr} (h : Typed.isScalar e = true) : e.ty.quals.volatile = false :=
  qual_nonvol (.inl h)

theorem flt_nonvol {e : Ast.Expr} (h : Typed.isFlt e = true) : e.ty.quals.volatile = false :=
  qual_nonvol (.inr h)

theorem intTy_nonvol {e : Ast.Expr} (h : Typed.isIntTy e = true) : e.ty.quals.volatile = false := by
  obtain ⟨_, hk⟩ := intTy_of h; exact slice_nonvol hk

theorem ptr_nonvol {e : Ast.Expr} (h : Typed.isPtr e = true) : e.ty.quals.volatile = false := by
  obtain ⟨_, hk⟩ := ptr_of h; exact slice_nonvol hk

/-- **A typed expression accesses no object through a volatile lvalue.** -/
theorem typed_not_volNode {Y : Typed.Ctx} {fl : Bool} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (h : Typed.expr Y (.mk n ty c l) fl = true) (hv : VolNode n) : False := by
  cases n with
  | conv k e cf fe rp =>
    cases k <;> simp only [VolNode] at hv
    cases fl
    · simp only [Typed.expr, Typed.node', Bool.and_eq_true] at h
      rw [scalar_nonvol h.1.2] at hv; cases hv
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h
        rw [flt_nonvol h.1.2] at hv; cases hv
      · simp only [Typed.node', Bool.and_eq_true] at h
        rw [scalar_nonvol h.1.2] at hv; cases hv
  | assign lv rv =>
    simp only [VolNode] at hv
    have hag : ∀ {fl'}, Typed.node' Y ty (.assign lv rv) fl' = true → False := fun h => by
      simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.2 with h | h
      · rw [scalar_nonvol h.1.1.1] at hv; cases hv
      · unfold Typed.aggAssignOk at h
        split at h
        · split at h
          · simp only [Bool.and_eq_true] at h
            rw [(aggAssignShape_nonvol h.1.2).1] at hv; cases hv
          · cases h
        · cases h
    cases fl
    · exact hag h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h
        rw [flt_nonvol h.1.1.1.2] at hv; cases hv
      · exact hag h
  | compoundAssign op k lv rv ct c₁ c₂ fe =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.compoundAssign op k lv rv ct c₁ c₂ fe) fl' = true → False := fun h => by
      simp only [Typed.node', Bool.and_eq_true] at h
      rw [intTy_nonvol h.1.1.1.1.1.1.2] at hv; cases hv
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
    have hn : ∀ {fl'}, Typed.node' Y ty (.incDec pre inc lv k ct fe) fl' = true → False := fun h => by
      simp only [Typed.node', Bool.and_eq_true] at h
      rw [intTy_nonvol h.1.1.1.2] at hv; cases hv
    cases fl
    · exact hn h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true] at h
        rw [flt_nonvol h.1.1.1.2] at hv; cases hv
      · exact hn h
  | ptrCompoundAssign lv i sz sub =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.ptrCompoundAssign lv i sz sub) fl' = true → False := fun h => by
      simp only [Typed.node', Bool.and_eq_true] at h
      rw [ptr_nonvol h.1.1.1.1.1.2] at hv; cases hv
    cases fl
    · exact hn h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte] at h; exact hn h
  | ptrIncDec pre inc lv sz =>
    simp only [VolNode] at hv
    have hn : ∀ {fl'}, Typed.node' Y ty (.ptrIncDec pre inc lv sz) fl' = true → False := fun h => by
      simp only [Typed.node', Bool.and_eq_true] at h
      rw [ptr_nonvol h.1.1.2] at hv; cases hv
    cases fl
    · exact hn h
    · simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte] at h; exact hn h
  | _ => simp only [VolNode] at hv

/-- **Nor does an expression every part of which has a rule** (`GE`:
`C.NodeInSlice` and `AggOK` ask a non-volatile lvalue of each). -/
theorem ge_not_volNode {L : C.Linked} {a : C.Act} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (h : Progress.GE L a (.mk n ty c l)) (hv : VolNode n) : False := by
  cases h with
  | node _ hn _ _ =>
    unfold VolNode at hv
    split at hv
    all_goals first
      | exact hv.elim
      | rcases hn with hn | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h⟩ | hn
        · simp only [C.NodeInSlice, hv] at hn; exact Bool.noConfusion hn.1
        · cases h
        · cases h
        · simp [Progress.AggOK, hv] at hn
  | _ => simp [VolNode] at hv

end VerifiedCC.Proof.Lower
