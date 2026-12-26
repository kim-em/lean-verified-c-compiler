/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# The kernel reduces `copyTyOk` and `copyOk`

`decide +kernel` tests of `Slice.copyTyOk` (structural since its
well-founded definition got the kernel stuck: CopyTyOkTests) and of
`Slice.copyOk`. This module imports only the specification, so that a
mutation of `copyTyOk` reaches these tests (`agg-b-copy-nofuel`,
`kernel_nofuel`) without first breaking a proof about it.

The table `table` has 44 entries: 0 to 40 placeholders, 41
`dispatchLike` (a reduced form of nauty's `dispatchvec`, which is 11
function pointers: here three, the pointer arm of `copyTyOk`), 42 `holder`
(entry 41 as a member, and an array of two `int`), 43 `arrHolder` (an array
of two entry 41).

* `kernel_copyOk`: `copyOk` at entry 41.
* `kernel_dispatch`, `kernel_holder`, `kernel_arrHolder`: `copyTyOk` at
  entries 41, 42 and 43 with the fuel `copyOk` gives.
* `kernel_arr_fuel1`, `kernel_arr_fuel0`: an array of entry 41 at fuel 1
  (admitted) and 0 (refused).
* `kernel_arr2_fuel1`, `kernel_arr2_fuel0`: two levels of array of entry
  41 at fuel 1 (admitted) and 0 (refused).
* `kernel_enum_uchar`, `kernel_enum_bool`: an enumeration compatible with
  `unsigned char` (admitted) and one with `bool` (refused).
* `kernel_holder_short`: entry 42 at fuel 1, refused (its member entry 41 is
  met at fuel 0).
* `kernel_nofuel`: an empty structure at fuel 0, refused (only the
  `noFuel` arm refuses it).
* `kernel_volatile`: an array of volatile `int`, refused.
-/

namespace VerifiedCC.Frontend.CopyTyKernelTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice

def intTy : QualType := .mk (.int .int) {} none

/-- A pointer to a function `int (void)`. -/
def fnPtrTy : QualType := .mk (.pointer (.mk (.function (.mk intTy [] false true)) {} none)) {} none

/-- Three function pointers, at offsets 0, 8 and 16. -/
def dispatchLike : Composite :=
  { tag := some "dispatchvec", isUnion := false, size := 24, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := fnPtrTy, offset := 0, align := 8 },
      { name := some "b", type := fnPtrTy, offset := 8, align := 8 },
      { name := some "c", type := fnPtrTy, offset := 16, align := 8 }] }

/-- Entry 41 as a member, and an array of two `int`. -/
def holder : Composite :=
  { tag := some "holder", isUnion := false, size := 32, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "d", type := .mk (.composite 41) {} none, offset := 0, align := 8 },
      { name := some "x", type := .mk (.array intTy (.fixed 2)) {} none, offset := 24, align := 4 }] }

/-- An array of two entry 41. -/
def arrTy : QualType := .mk (.array (.mk (.composite 41) {} none) (.fixed 2)) {} none

def arrHolder : Composite :=
  { tag := some "arrHolder", isUnion := false, size := 48, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "ds", type := arrTy, offset := 0, align := 8 }] }

def table : Array Composite :=
  (Array.replicate 41 { dispatchLike with tag := none }).push dispatchLike |>.push holder |>.push arrHolder

theorem kernel_copyOk : copyOk table #[] 41 = true := by decide +kernel

theorem kernel_dispatch : copyTyOk table #[] (table.size + 1) (.composite 41) = true := by decide +kernel

theorem kernel_holder : copyTyOk table #[] (table.size + 1) (.composite 42) = true := by decide +kernel

theorem kernel_arrHolder : copyTyOk table #[] (table.size + 1) (.composite 43) = true := by decide +kernel

theorem kernel_arr_fuel1 : copyTyOk table #[] 1 (.array (.mk (.composite 41) {} none) (.fixed 2)) = true := by
  decide +kernel

theorem kernel_arr_fuel0 : copyTyOk table #[] 0 (.array (.mk (.composite 41) {} none) (.fixed 2)) = false := by
  decide +kernel

theorem kernel_holder_short : copyTyOk table #[] 1 (.composite 42) = false := by decide +kernel

/-- Two levels of fixed array of entry 41 (`copyTyAtQ` twice before the
structure): admitted at fuel 1, refused at fuel 0. -/
def arr2Ty : CType := .array (.mk (.array (.mk (.composite 41) {} none) (.fixed 2)) {} none) (.fixed 3)

theorem kernel_arr2_fuel1 : copyTyOk table #[] 1 arr2Ty = true := by decide +kernel

theorem kernel_arr2_fuel0 : copyTyOk table #[] 0 arr2Ty = false := by decide +kernel

/-- A complete enumeration compatible with `unsigned char` (a kind of the
slice), and one compatible with `bool` (refused, `enumSliceKind?`). -/
def enums : Array EnumInfo :=
  #[{ tag := some "u", compatible := .uchar, fixedUnderlying := true, enumerators := #[("A", 0)], complete := true },
    { tag := some "b", compatible := .bool, fixedUnderlying := true, enumerators := #[("B", 0)], complete := true }]

theorem kernel_enum_uchar : copyTyOk #[] enums 0 (.enum 0) = true := by decide +kernel

theorem kernel_enum_bool : copyTyOk #[] enums 0 (.enum 1) = false := by decide +kernel

/-- An empty structure, which only the fuel check refuses at no fuel. -/
def emptyComp : Composite :=
  { tag := some "e", isUnion := false, size := 0, align := 1, complete := true,
    hasFlexibleArray := false, packed := false, members := #[] }

/-- With no fuel left, a structure is refused, even one with no member to
check (the `noFuel` arm; mutation `agg-b-copy-nofuel`). -/
theorem kernel_nofuel : copyTyOk #[emptyComp] #[] 0 (.composite 0) = false := by decide +kernel

/-- An array of volatile `int` is refused. -/
theorem kernel_volatile : copyTyOk table #[] 1
    (.array (.mk (.int .int) { volatile := true } none) (.fixed 2)) = false := by decide +kernel

end VerifiedCC.Frontend.CopyTyKernelTests
