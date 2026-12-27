/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Frontend.CopyFacts

/-!
# `copyTyOk` is structural and keeps its equations

`Slice.copyTyOk` was defined by well-founded recursion on `(fuel, sizeOf t)`,
which the kernel does not reduce: `decide +kernel` on a unit's intake check
(`Slice.check`, `Typed.checkAt`) got stuck at the first structure
assignment (nauty.c:272, `dispatch = *(options->dispatch);`, through
`Slice.checkAggAssign` and `Typed`'s `.assign` case, `Slice.copyOk`). It is now
structural (on the fuel, then on the type, through `Slice.copyTyAt`).

* `copyTyOk_eq_wf`: the structural definition is the earlier one, kept
  here as `copyTyOkWF`, on every input.
* The defining equations, as theorems about the new definition, are
  `Slice.copyTyOk_int` and the rest (VerifiedCC/Frontend/CopyFacts.lean).
* The kernel reduces it: `CopyTyKernelTests` (which imports only the
  specification, so that a mutation of `copyTyOk` reaches its tests).
-/

namespace VerifiedCC.Frontend.CopyTyOkTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice

/-- The earlier, well-founded definition of `copyTyOk`. -/
def copyTyOkWF (cs : Array Composite) (es : Array EnumInfo) : Nat → CType → Bool
  | _, .int _ | _, .pointer _ | _, .float .float | _, .float .double => true
  | _, .enum e => (enumSliceKind? es e).isSome
  | fuel, .array (.mk t q _) (.fixed n) => decide (0 < n) && !q.volatile && copyTyOkWF cs es fuel t
  | fuel + 1, .composite c =>
    match cs[c]? with
    | some d =>
      !d.isUnion && d.complete && !d.hasFlexibleArray && decide (d.size ≤ maxCopySize) &&
        d.members.all (fun mb => mb.bitField.isNone && !mb.type.quals.volatile &&
          (VerifiedCC.C.layoutSize Target.x86_64_linux cs es mb.type.ty).isSome && copyTyOkWF cs es fuel mb.type.ty)
    | none => false
  | _, _ => false
termination_by fuel t => (fuel, sizeOf t)

/-- **The structural `copyTyOk` is the well-founded one.** -/
theorem copyTyOk_eq_wf (cs : Array Composite) (es : Array EnumInfo) :
    ∀ fuel t, copyTyOk cs es fuel t = copyTyOkWF cs es fuel t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t
    induction h : sizeOf t using Nat.strongRecOn generalizing t with
    | ind k ih =>
      subst h
      cases t with
      | array q len =>
        obtain ⟨t', qs, w⟩ := q
        cases len with
        | fixed m =>
          rw [copyTyOk_array_fixed, copyTyOkWF, ih (sizeOf t') (by simp; omega) t' rfl]
        | _ => simp [copyTyOkWF]
      | float k => cases k <;> simp [copyTyOkWF]
      | _ => simp [copyTyOkWF]
  | succ fuel ihf =>
    intro t
    induction h : sizeOf t using Nat.strongRecOn generalizing t with
    | ind k ih =>
      subst h
      cases t with
      | array q len =>
        obtain ⟨t', qs, w⟩ := q
        cases len with
        | fixed m =>
          rw [copyTyOk_array_fixed, copyTyOkWF, ih (sizeOf t') (by simp; omega) t' rfl]
        | _ => simp [copyTyOkWF]
      | composite c =>
        rw [copyTyOk_composite_succ, copyTyOkWF]
        cases cs[c]? <;> simp only [ihf]
      | float k => cases k <;> simp [copyTyOkWF]
      | _ => simp [copyTyOkWF]

/-- info: 'VerifiedCC.Frontend.CopyTyOkTests.copyTyOk_eq_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copyTyOk_eq_wf

end VerifiedCC.Frontend.CopyTyOkTests
