/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.LinkBridge
import VerifiedCC.C.SemTestsCallSpecBase

/-!
# `CImplementsFrom.link`, worked (#913)

`int h(void) { return 7; }` (unit `unitH`, `LH`) proved through the
bridge (`BodyRetOK`), then linked with a second unit defining
`int g(void)` (`gF`, whose body loops; the added units' bodies are not
asked to avoid calls, only `L`'s): `h` keeps its specification in
`[unitH, unitG]`, relative to `EnvClosed` and the slot bound `NB 1`.
-/

namespace VerifiedCC.Logic.LinkExample

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.CallIn VerifiedCC.Logic.Link
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-- The added unit: `g` alone. -/
def unitG : Program := { unitH with functions := #[gF] }

/-- `LH` with `unitG` after `unitH`. -/
def LHG2 : Linked := { LH with units := [unitH, unitG] }

/-- `h`'s symbol. -/
def hSym : Sym := ⟨none, "h"⟩

/-- `h` returns 7, and does not end the process or trap. -/
def sevenSpec : CallSpec where
  pre _ := True
  post _ r _ _ := r = some seven
  ends _ _ := False
  trap _ _ := False

theorem h_body (E : EnvSpec) : BodyRetOK LH E sevenSpec 0 hF hBody 4 := by
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs _ _ _ _ _ _ _ _ _ _ _ _ hb
  cases hb
  exact exec_ret (x := 7) rfl (.done ⟨7, _, rfl, rfl, fun _ _ _ _ => rfl⟩)

theorem h_retFacts : RetFacts LH (Act.start 0 hF hBody) 4 := by
  refine ⟨rfl, ?_, .int, rfl, rfl⟩
  have : LH.funDecls ⟨none, "h"⟩ = [(0, hF)] := rfl
  simp [Linked.NoreturnFn, Act.start, this, hF, fd]

theorem lh_noCalls : LH.NoCalls := by
  intro P hP f hf b hb
  simp only [LH, List.mem_singleton] at hP
  subst hP
  simp only [unitH, List.mem_singleton] at hf
  subst hf
  simp only [hF, fd, Option.some.injEq] at hb
  subst hb
  rfl

theorem lh_extends (E : EnvSpec) : Extends E LH LHG2 where
  target := rfl
  profile := rfl
  pre := ⟨[unitG], rfl⟩
  resolve u hu n := by
    obtain rfl : u = 0 := by simp [LH] at hu; omega
    by_cases hn : n = "h"
    · subst hn; rfl
    · have h1 : declLinkage unitH n = none := by
        simp [declLinkage, unitH, hF, fd, Ne.symm hn]
      simp only [Linked.resolve, LHG2, LH, List.getElem?_cons_zero, h1]
      rfl
  strBlock u hu n := by
    obtain rfl : u = 0 := by simp [LH] at hu; omega
    rfl
  noreturn s _ := by
    rintro ⟨⟨u, d⟩, hd, hn⟩
    obtain ⟨P, hP, hdP, -⟩ := mem_funDecls.1 hd
    simp only [LHG2] at hP
    match u, hP with
    | 0, hP =>
      cases hP; simp only [unitH, List.mem_singleton] at hdP; subst hdP; simp [hF, fd] at hn
    | 1, hP =>
      cases hP; simp only [unitG, List.mem_singleton] at hdP; subst hdP; simp [gF, fd] at hn
    | _ + 2, hP => simp at hP

/-- **`h` keeps `sevenSpec` once `unitG` is linked after it.** -/
theorem h_seven_linked (E : EnvSpec) :
    CImplementsFrom LHG2 E (fun m => m.EnvClosed ∧ NB 1 m) hSym sevenSpec :=
  CImplementsFrom.link_ret (lh_extends E) lh_noCalls rfl rfl h_retFacts (h_body E)

end VerifiedCC.Logic.LinkExample
