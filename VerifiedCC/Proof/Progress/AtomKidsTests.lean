/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.C.SemTestsVolatile

/-!
# Tests of the atomic operations of the progress invariant (A5-3)

Concrete atomic operations admitted by `NodeOK` (`AtomOK`): a load and a
store of `_Atomic int x`. Their operands start as source expressions of
the shape `GEAt.node` and `GRAt.op` ask (`AtomKids`); replacing an operand
as a `Red` step does keeps the shape (`AtomKids.set`, checked here on
given replacements, not on `Red` witnesses); once both are evaluated the
operation is an `AtomicRedex`, the redex of `Step.atomic`,
`Step.atomicVol`, `Step.atomicUB`, `Step.atomicVolUB` and
`Step.atomicHitUB`
(`AtomOK.atomicRedex`). A compare-exchange, a volatile read-modify-write
and an atomic operation in the right operand of a compound assignment
whose read is held (`HeldOK`) are not admitted.
-/

namespace VerifiedCC.Proof.Progress.AtomKidsTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsVolatile (T intTy)

/-- `_Atomic int`. -/
def aIntTy : QualType := .mk (.atomic (.int .int) 4 4) {} none

/-- `x`, an `_Atomic int` lvalue. -/
def xa : Ast.Expr := .mk (.var (.local "x")) aIntTy .lvalue default

/-- `5`. -/
def five : Ast.Expr := .mk (.intConst 5) intTy .rvalue default

/-- The value-form load `__atomic_load_n(&x, __ATOMIC_SEQ_CST)`. -/
def load : ExprNode := .atomicLoad xa .seqCst false

/-- The value-form store `__atomic_store_n(&x, 5, __ATOMIC_SEQ_CST)`. -/
def store : ExprNode := .atomicStore xa five .seqCst false

theorem load_atomOK : AtomOK T #[] load := by
  show (atomicAccessOf T #[] aIntTy).isSome = true; decide

theorem store_atomOK : AtomOK T #[] store := by
  show (atomicAccessOf T #[] aIntTy).isSome = true; decide

/-- A volatile object's read-modify-write is no `AtomOK` (`atomicAccessNV`). -/
theorem rmw_vol_not_atomOK :
    ¬ AtomOK T #[] (.atomicRMW (.ptrAdd 1 false) (.mk (.var (.local "x")) (.mk (.atomic (.int .int) 4 4) { volatile := true } none) .lvalue default) five true .seqCst) := by
  intro h; simp only [AtomOK, atomicAccessNV] at h; exact absurd h.1 (by decide)

/-- Nor a compare-exchange. -/
theorem cas_not_atomOK : ¬ AtomOK T #[] (.atomicCompareExchange xa xa five false .seqCst .seqCst false false) := by
  simp [AtomOK]

/-! ### The operands' shape -/

theorem load_kids₀ : AtomKids load [.src xa] := IsLv.src .var

theorem load_kids₁ : AtomKids load [.loc (.blk 0 0 .whole) []] := by
  simpa using AtomKids.set (i := 0) load_kids₀ rfl (fun _ => .loc) (fun h => nomatch h)

theorem store_kids₀ : AtomKids store [.src xa, .src five] := ⟨IsLv.src .var, trivial⟩

/-- The shape is not any pair: a value in the object's slot, or a
designator in the value's, is not `AtomKids`. -/
theorem store_kids_wrong :
    ¬ AtomKids store [.val (.int 0) [], .val (.int 5) []] ∧ ¬ AtomKids store [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) []] := by
  exact ⟨fun h => (nomatch h.1), fun h => h.2⟩

theorem store_kids₂ : AtomKids store [.loc (.blk 0 0 .whole) [], .val (.int 5) []] := by
  have h₁ : AtomKids store [.loc (.blk 0 0 .whole) [], .src five] := by
    simpa using AtomKids.set (i := 0) store_kids₀ rfl (fun _ => .loc) (fun h => nomatch h)
  simpa using AtomKids.set (i := 1) h₁ rfl (fun h => nomatch h) (fun _ => by simp [NotLv])

/-! ### The redexes -/

theorem load_redex : AtomicRedex T #[] (.op load intTy [.loc (.blk 0 0 .whole) []]) :=
  (load_atomOK.atomicRedex load_kids₁ (by simp [RExpr.done])).1

theorem store_redex : AtomicRedex T #[] (.op store (.mk .void {} none) [.loc (.blk 0 0 .whole) [], .val (.int 5) []]) :=
  (store_atomOK.atomicRedex store_kids₂ (by simp [RExpr.done])).1

/-! ### A held compound read

An atomic operation is not `earlyOk` (`AtomOK.not_earlyOk`), so the
right operand of a compound assignment whose read is held (`HeldOK`'s
first shape) holds none. -/

theorem load_not_earlyOk : (RExpr.op load intTy [.loc (.blk 0 0 .whole) []]).earlyOk true = false :=
  load_atomOK.not_earlyOk true

end VerifiedCC.Proof.Progress.AtomKidsTests
