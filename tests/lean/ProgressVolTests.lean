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
(`LocalFlipTests.parsedObjs`). A K&R definition `void f(p) volatile int
p; { }` receives it as unqualified `int` (the received type the frontend
gives it is pinned by `LocalFlipTests`' K&R guard). Since #1679,
`IncomingOK` compares the received type, as recorded, with the declared
type without its volatile qualifiers (`Slice.QualType.unVol`), in a K&R
definition only (`FunctionBody.knr`), as `Slice.checkFunction` does; a
K&R declared `volatile int` received as `volatile int` still does not
match. So that unit is `IncomingOK` too (`ku_incomingOK`, on the hand-built `TInvTests.volParam`
in a K&R body without a prototype, `ku`), and both interfaces are
instantiated on it.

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

/-- `void f(p) volatile int p; { }`: a K&R definition (`knr`, no
prototype) whose volatile parameter is received as unqualified `int`
(`volParam`). -/
def kb : FunctionBody := { volBody with knr := true }

def kf : FunctionDecl := { volFn with type := Ast.FunType.mk volFn.type.ret [] false false, body := some kb }

def ku : Ast.Program := { volUnit with functions := #[kf] }

theorem ku_typed : Frontend.Typed ku := by decide +kernel

theorem ku_scoped : Proof.Progress.Scoped ku := by decide +kernel

/-- **#1679**: with the unqualified received type, the unit is
`IncomingOK`, compared without `volatile` (`Slice.QualType.unVol`); it
would not be at the types themselves (`Slice.QualType.slice?` types
`int` and refuses `volatile int`). -/
theorem ku_incomingOK : Proof.Progress.IncomingOK ku := by
  intro d hd b hb p hp
  have hd' : d = kf := by simpa [ku] using hd
  subst hd'
  simp only [kf, Option.some.injEq] at hb; subst hb
  have hp' : p = volParam := by simpa [kb, volBody] using hp
  subst hp'
  refine ⟨by decide +kernel, by decide +kernel, rfl⟩

example : Slice.QualType.slice? #[] volParam.incoming ≠ Slice.QualType.slice? #[] volParam.var.type := by
  decide +kernel

/-- The negative controls: the normalisation is for K&R definitions of
functions without a prototype only. A prototyped definition with the
hand-built unqualified received type (`volUnit`) is not `IncomingOK`,
and neither is the K&R body under a function type with a prototype
(`kpu`, which the slice refuses outright). -/
theorem volParam_not_incomingOK : ¬ Proof.Progress.IncomingOK volUnit := fun h => by
  have := (h volFn (by simp [volUnit]) volBody rfl volParam (by simp [volBody])).1
  revert this; decide +kernel

def kpu : Ast.Program := { volUnit with functions := #[{ volFn with body := some kb }] }

theorem kpu_not_incomingOK : ¬ Proof.Progress.IncomingOK kpu := fun h => by
  have := (h { volFn with body := some kb } (by simp [kpu]) kb rfl volParam (by simp [kb, volBody])).1
  revert this; decide +kernel

theorem ku_memResOK : Proof.Progress.MemResOK Target.x86_64_linux ku := fun d hd b hb hr => by
  have hd' : d = kf := by simpa [ku] using hd
  subst hd'
  exact absurd hr (by decide +kernel)

/-- **`C.progress_units` for `ku`**, the K&R unit, at any profiles. -/
example (E : C.EnvSpec) (profile : Nat → C.Profile) (m₀ : C.Mem)
    (h₀ : Proof.Progress.InitMemUpTo { target := Target.x86_64_linux, profile, units := [ku] } m₀) (tr : List C.Event) :
    ¬ Sem.Behaves (C.openLTS { target := Target.x86_64_linux, profile, units := [ku] } E) (.wait [] m₀, []) (.stuck tr) :=
  C.progress_units E [((), ku)] profile m₀ (by simpa using ku_typed) (by simpa using ku_scoped)
    (by simpa using ku_incomingOK) (by simpa using ku_memResOK) h₀ tr

/-- **`Main.progressUnits` for `ku`**. -/
example (E : C.EnvSpec) (o : Compile.Opts) (foreign : List Target.Link.Component) (m₀ : C.Mem)
    (h₀ : Proof.Progress.InitMemUpTo (Main.srcAt .x86_64_linux [(o, ku)] foreign) m₀) (tr : List C.Event) :
    ¬ Sem.Behaves (C.openLTS (Main.srcAt .x86_64_linux [(o, ku)] foreign) E) (.wait [] m₀, []) (.stuck tr) :=
  Main.progressUnits E [(o, ku)] foreign m₀ (by simpa using ku_typed) (by simpa using ku_scoped)
    (by simpa using ku_incomingOK) (by simpa using ku_memResOK) h₀ tr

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
