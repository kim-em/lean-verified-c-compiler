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
(`exported_pointer_refused`); and an object one byte over `startStride`
(`over_stride_refused`). An object of exactly `startStride` bytes is
admitted (`at_stride_admitted`).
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

end TrackerTheorems.Top.StartupClassTest
