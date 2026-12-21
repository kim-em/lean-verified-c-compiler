/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.StartMem
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# The startup class at its edges

`Common.StartupClass` refuses, each for its own clause: an object the
units declare and use but none defines (`env_object_refused`); an
exported object whose initialiser holds a pointer to a block
(`exported_pointer_refused`); an object one byte over `startStride`
(`over_stride_refused`), an alignment above it (`over_align_refused`)
and a string literal one byte over it (`over_stride_string_refused`).
An object of exactly `startStride` bytes and an alignment of exactly
`startStride` are admitted (`at_stride_admitted`, `at_align_admitted`).
-/

namespace TrackerTheorems.Top.StartupClassTest

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTests
  VerifiedCC.C.SemTestsLinkAttrs TrackerTheorems.Common

/-- A declaration of `int counter` with external linkage and no
initialiser, used by `main`, defined by no unit. -/
def LEnv : Linked := LOf [unitA]

theorem env_object_refused : ¬ StartupClass LEnv := fun h =>
  h.1 ⟨none, "counter"⟩ (by decide) (by decide) (by decide)

/-- `static int w; int *p = &w;` -/
def wDef : GlobalVar := gv "w" .internal .definition
def pTy : QualType := .mk (.pointer intTy) default none
def pInit : GlobalInit := { typed := .zero, flat := #[.addr "w" 0] }
def pDef : GlobalVar := { gv "p" .external .definition with type := pTy, align := 8, init := some pInit }
def LPtr : Linked := LOf [unitOf #[wDef, pDef] #[]]

theorem exported_pointer_refused : ¬ StartupClass LPtr := by
  intro h
  have h2 := h.2.1 ⟨none, "p"⟩ (by decide) rfl (0, pDef)
    (by rw [show LPtr.objDefs ⟨none, "p"⟩ = [(0, pDef)] from rfl]; exact List.mem_singleton_self _) 8
  have hall : (initBytes LPtr 0 pDef 8).map (·.all notFrag) = some false := by decide
  cases hb : initBytes LPtr 0 pDef 8 with
  | none => rw [hb] at hall; cases hall
  | some bs =>
    rw [hb] at hall
    simp only [Option.map_some, Option.some.injEq, List.all_eq_false] at hall
    obtain ⟨x, hx, hn⟩ := hall
    cases x with
    | frag p i => exact h2 bs (by decide) hb _ hx p i rfl
    | _ => simp [notFrag] at hn

/-- `static char a[n];` -/
def charTy : QualType := .mk (.int .char) default none
def arrTy (n : Nat) : QualType := .mk (.array charTy (.fixed n)) default none
def arr (n : Nat) : GlobalVar := { gv "a" .internal .tentative with type := arrTy n, align := 1 }
def LArr (n : Nat) : Linked := LOf [unitOf #[arr n] #[]]

theorem over_stride_refused : ¬ StartupClass (LArr (startStride + 1)) := fun h =>
  absurd (h.2.2.1 ⟨some 0, "a"⟩ (by decide) (0, arr (startStride + 1))
    (by rw [show (LArr (startStride + 1)).objDefs ⟨some 0, "a"⟩ = [(0, arr (startStride + 1))] from rfl]
        exact List.mem_singleton_self _) (startStride + 1) (by decide)).1
    (by decide)

theorem at_stride_admitted : StartupClass (LArr startStride) :=
  startupClass_of_check (by decide)

/-- `static _Alignas(a) char b;` -/
def aligned (a : Nat) : GlobalVar := { gv "b" .internal .tentative with type := charTy, align := a }
def LAl (a : Nat) : Linked := LOf [unitOf #[aligned a] #[]]

/-- An alignment greater than the stride is refused. -/
theorem over_align_refused : ¬ StartupClass (LAl (2 * startStride)) := fun h =>
  absurd (h.2.2.1 ⟨some 0, "b"⟩ (by decide) (0, aligned (2 * startStride))
    (by rw [show (LAl (2 * startStride)).objDefs ⟨some 0, "b"⟩ = [(0, aligned (2 * startStride))] from rfl]
        exact List.mem_singleton_self _) 1 (by decide)).2 (by decide)

/-- An alignment equal to the stride is admitted. -/
theorem at_align_admitted : StartupClass (LAl startStride) :=
  startupClass_of_check (by decide)

/-- A unit with the string literal `s` of `n` code units of `char`. -/
def strUnit (n : Nat) : Program :=
  { unitOf #[] #[] with strings := #[{ symbol := "s", elem := .char, units := Array.replicate n 0 }] }

/-- A string literal one byte over the stride is refused. -/
theorem over_stride_string_refused : ¬ StartupClass (LOf [strUnit (startStride + 1)]) := by
  intro h
  have := (h.2.2.2.1 (0, { symbol := "s", elem := .char, units := Array.replicate (startStride + 1) 0 })
    (by simp [Linked.strs, LOf, strUnit])).1
  simp only [Array.size_replicate] at this
  revert this; decide

end TrackerTheorems.Top.StartupClassTest
