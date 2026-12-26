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
* `kernel_dispatch`: the kernel decides `copyOk` on a structure of the shape
  of nauty's `dispatchvec` (composite 41: function pointers), at the
  table's last index, nested in another structure, and through an array.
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

/-! ## The kernel reduces it -/

def ptrTy : QualType := .mk (.pointer (.mk .void {} none)) {} none
def intTy : QualType := .mk (.int .int) {} none

/-- A structure of three pointers, as nauty's `dispatchvec` (of function
pointers) is. -/
def dispatchLike : Composite :=
  { tag := some "dispatchvec", isUnion := false, size := 24, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := ptrTy, offset := 0, align := 8 },
      { name := some "b", type := ptrTy, offset := 8, align := 8 },
      { name := some "c", type := ptrTy, offset := 16, align := 8 }] }

/-- A structure holding `dispatchLike` (entry 41) and an array of two ints. -/
def holder : Composite :=
  { tag := some "holder", isUnion := false, size := 32, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "d", type := .mk (.composite 41) {} none, offset := 0, align := 8 },
      { name := some "x", type := .mk (.array intTy (.fixed 2)) {} none, offset := 24, align := 4 }] }

/-- A table of 43 entries: 0 to 40 placeholders, 41 `dispatchLike`, 42 `holder`. -/
def table : Array Composite := (Array.replicate 41 { dispatchLike with tag := none }).push dispatchLike |>.push holder

theorem kernel_dispatch : copyTyOk table #[] (table.size + 1) (.composite 41) = true := by decide +kernel

theorem kernel_holder : copyTyOk table #[] (table.size + 1) (.composite 42) = true := by decide +kernel

/-- With no fuel for the nested structure, `holder` is refused. -/
theorem kernel_holder_short : copyTyOk table #[] 1 (.composite 42) = false := by decide +kernel

/-- An empty structure, which only the fuel check refuses at no fuel. -/
def emptyComp : Composite :=
  { tag := some "e", isUnion := false, size := 0, align := 1, complete := true,
    hasFlexibleArray := false, packed := false, members := #[] }

/-- With no fuel left, a structure is refused, even one with no member to
check (the `noFuel` arm; mutation `agg-b-copy-nofuel`). -/
theorem kernel_nofuel : copyTyOk #[emptyComp] #[] 0 (.composite 0) = false := by decide +kernel

/-- A volatile array element is refused. -/
theorem kernel_volatile : copyTyOk table #[] 1
    (.array (.mk (.int .int) { volatile := true } none) (.fixed 2)) = false := by decide +kernel

end VerifiedCC.Frontend.CopyTyOkTests
