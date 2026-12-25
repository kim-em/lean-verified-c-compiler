/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Theorems
import VerifiedCC.Proof.Lower.TInvTests

/-!
# Progress for a unit with a volatile parameter (c-2a-iii-2d-2a)

Since c-2a-iii-2d-2a, source progress (`C.progress_units`, and the
composition's `Main.ProgressUnits`, proved by `Main.progressUnits`) has
no premise that no subobject of a parameter or an automatic object is
volatile (restated here as `OldAutoNoVol`, the form Progress once
required and has deleted). This file instantiates both on
`void f(volatile int p) { }` (`vu`), a unit with `Typed`, `Scoped`,
`IncomingOK` and `MemResOK`, which is not `OldAutoNoVol`: its parameter is
itself a volatile subobject, at the empty path (`vu_not_autoNoVol`). So
the interfaces really are independent of the old premise, before the
third flip's intake admits such a unit.

The parameter's received type is its declared type, `volatile int`
(`vp`), as the frontend gives it for a prototyped definition
(`LocalFlipTests.parsedObjs`). With an unqualified received type `int`
(`TInvTests.volParam`, hand-built; the received type of a K&R definition
`void f(p) volatile int p; { }`), `IncomingOK` fails:
`Slice.QualType.slice?` types `int` and refuses `volatile int`
(`volParam_not_incomingOK`). So the third flip has to restate
`IncomingOK` only for volatile parameters of K&R definitions, which the
slice admits (`Slice.checkFunction`, its K&R check) when their
parameters pass `Slice.checkSigTy`: that check of a K&R parameter's
declared type refuses `volatile int` today independently, and the flip
has to admit it there too for such a definition to reach `IncomingOK`
(the received type the frontend gives it is pinned by
`LocalFlipTests`' K&R guard).

Owner: lane A.
-/

namespace VerifiedCC.ProgressVolTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower.TInvTests

/-- The parameter `volatile int p`, received as `volatile int`. -/
def vp : Param := { volParam with incoming := volParam.var.type }

def vb : FunctionBody := { volBody with params := #[vp] }

def vf : FunctionDecl := { volFn with body := some vb }

/-- `void f(volatile int p) { }`. -/
def vu : Ast.Program := { volUnit with functions := #[vf] }

theorem vu_typed : Frontend.Typed vu := by decide +kernel

theorem vu_scoped : Proof.Progress.Scoped vu := by decide +kernel

theorem vu_incomingOK : Proof.Progress.IncomingOK vu := by
  intro d hd b hb p hp
  have hd' : d = vf := by simpa [vu] using hd
  subst hd'
  simp only [vf, Option.some.injEq] at hb; subst hb
  have hp' : p = vp := by simpa [vb] using hp
  subst hp'
  exact ⟨rfl, rfl, rfl⟩

theorem vu_memResOK : Proof.Progress.MemResOK Target.x86_64_linux vu := fun d hd b hb hr => by
  have hd' : d = vf := by simpa [vu] using hd
  subst hd'
  exact absurd hr (by decide +kernel)

/-- The premise source progress no longer has, restated locally: no
subobject of a parameter or an automatic object of a unit's definitions
is `volatile`. -/
def OldAutoNoVol (T : Target) (P : Ast.Program) : Prop :=
  ∀ d ∈ P.functions.toList, ∀ b, d.body = some b → ∀ v ∈ b.params.toList.map (·.var) ++ b.locals.toList,
    ∀ path off sty, C.subobject T P.composites P.enums v.type path = some (off, sty) → sty.quals.volatile = false

/-- **`vu` is not `OldAutoNoVol`**: the parameter, at the empty path, is a
volatile subobject of itself. -/
theorem vu_not_autoNoVol : ¬ OldAutoNoVol Target.x86_64_linux vu := fun h => by
  have := h vf (by simp [vu]) vb rfl vp.var (by simp [vb]) [] 0 vp.var.type rfl
  cases this

/-- With a hand-built unqualified received type (`volParam`, as a K&R
definition's), the unit is not `IncomingOK`. -/
theorem volParam_not_incomingOK : ¬ Proof.Progress.IncomingOK volUnit := fun h => by
  have := (h volFn (by simp [volUnit]) volBody rfl volParam (by simp [volBody])).1
  revert this; decide +kernel

/-- **`C.progress_units` for `vu`**, at any profiles. -/
example (E : C.EnvSpec) (profile : Nat → C.Profile) (m₀ : C.Mem)
    (h₀ : Proof.Progress.InitMemUpTo { target := Target.x86_64_linux, profile, units := [vu] } m₀) (tr : List C.Event) :
    ¬ Sem.Behaves (C.openLTS { target := Target.x86_64_linux, profile, units := [vu] } E) (.wait [] m₀, []) (.stuck tr) :=
  C.progress_units E [((), vu)] profile m₀ (by simpa using vu_typed) (by simpa using vu_scoped)
    (by simpa using vu_incomingOK) (by simpa using vu_memResOK) h₀ tr

/-- **`Main.progressUnits` for `vu`**, at the source the link resolves. -/
example (E : C.EnvSpec) (o : Compile.Opts) (foreign : List Target.Link.Component) (m₀ : C.Mem)
    (h₀ : Proof.Progress.InitMemUpTo (Main.srcAt .x86_64_linux [(o, vu)] foreign) m₀) (tr : List C.Event) :
    ¬ Sem.Behaves (C.openLTS (Main.srcAt .x86_64_linux [(o, vu)] foreign) E) (.wait [] m₀, []) (.stuck tr) :=
  Main.progressUnits E [(o, vu)] foreign m₀ (by simpa using vu_typed) (by simpa using vu_scoped)
    (by simpa using vu_incomingOK) (by simpa using vu_memResOK) h₀ tr

end VerifiedCC.ProgressVolTests
