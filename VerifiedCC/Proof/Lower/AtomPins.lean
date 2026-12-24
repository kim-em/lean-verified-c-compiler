/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code

/-!
# The atomic nodes are outside `Typed`, until A5-2

docs/design/ATOMICS.md, PR A5-1: the lowering emits the atomic
operations (`LowRAt.aload`, `astore`, `axchg`, `armwOld`, `armwNew`,
`afence`, `asfence`), but `Typed` has no rule for an atomic node at any
flag, so every proof that takes the typing of the lowered expression
dismisses them here (`typed_atomic`). Each such site is a pin, labelled
`-- atom: generalised by A5-k` with the PR that makes it real, and listed
in ATOMICS.md; A5-2 adds `Typed`'s `atom` flag.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

/-- The atomic nodes (their value forms and the others alike). -/
def AtomNode : ExprNode → Prop
  | .atomicLoad .. | .atomicStore .. | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange ..
  | .atomicFence _ | .atomicSignalFence _ => True
  | _ => False

/-- `Typed` refuses every atomic node, at every flag (before A5-2). -/
theorem typed_node'_atomic {Y : Typed.Ctx} {ty : QualType} {n : ExprNode} {fl vl vo : Bool} (hn : AtomNode n) :
    Typed.node' Y ty n fl vl vo = false := by
  cases n <;> simp only [AtomNode] at hn <;> cases fl <;> cases vl <;> simp [Typed.node']

theorem typed_nodeF_atomic {Y : Typed.Ctx} {ty : QualType} {n : ExprNode} {vl vo : Bool} (hn : AtomNode n) :
    Typed.nodeF Y ty n vl vo = false := by
  cases n <;> simp only [AtomNode] at hn <;> simp [Typed.nodeF]

/-- **No typed atomic node** (before A5-2): the typing of an expression
whose node is atomic fails, at every flag. -/
theorem typed_atomic {Y : Typed.Ctx} {n : ExprNode} {ty c l} {fl vl vo : Bool} (hn : AtomNode n)
    (h : Typed.expr Y (.mk n ty c l) fl vl vo = true) : False := by
  cases fl
  · simp [Typed.expr, typed_node'_atomic hn] at h
  · simp only [Typed.expr] at h
    split at h
    · simp [typed_nodeF_atomic hn] at h
    · simp [typed_node'_atomic hn] at h

/-! ### `_Atomic` types outside the slice's views

An `_Atomic` subobject is initialised at its non-atomic type
(`Lower.initStep`); a slice type or a floating type of the slice is never
atomic, so there the non-atomic type is the type itself. -/

theorem notAtomic_of_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    q.ty.isAtomic = false := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> try rfl
  cases vo <;> simp [Slice.QualType.sliceAt?, Slice.QualType.slice?, Slice.CType.slice?, Slice.QualType.sliceV?,
    Slice.CType.sliceV?] at h

theorem notAtomic_of_flt {q : QualType} {k} (h : Slice.QualType.flt? q = some k) : q.ty.isAtomic = false := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> first | rfl | simp [Slice.QualType.flt?] at h

theorem nonAtomic_eq {t : CType} (h : t.isAtomic = false) : t.nonAtomic = t := by
  cases t <;> first | rfl | simp [CType.isAtomic] at h

theorem qual_nonAtomic {q : QualType} (h : q.ty.isAtomic = false) : QualType.mk q.ty.nonAtomic q.quals q.written = q := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> first | rfl | simp [CType.isAtomic, QualType.ty] at h

/-- Dismiss the case of an atomic node by its typing hypothesis `h` (a
`Typed.expr`, `Typed.node'` or `Typed.nodeF` fact, unfolded or not): a pin
until A5-2. -/
macro "atom_untyped " h:ident : tactic =>
  `(tactic| (exfalso; first
    | exact typed_atomic (by trivial) $h:ident
    | (rw [typed_node'_atomic (by trivial)] at $h:ident; cases $h:ident)
    | (split at $h:ident <;> first
        | (rw [typed_nodeF_atomic (by trivial)] at $h:ident; cases $h:ident)
        | (rw [typed_node'_atomic (by trivial)] at $h:ident; cases $h:ident))))

end VerifiedCC.Proof.Lower
