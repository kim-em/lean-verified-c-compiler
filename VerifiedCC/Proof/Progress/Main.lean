/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Step

/-!
# Progress of the source semantics for the first slice

`C.progress`: linked units satisfying `UnitsAt ⟨fl, vo, false⟩` (see it: the linked
target, `TypedAt fl` at either flag of the floats slice, `Scoped`, the
parameters' received types (`incoming`, and up to typedef names and
qualifiers `incomingTy`), the result facts of definitions returning in
memory (`memRes`))
never get stuck in the open semantics from
a startup memory. Every reachable state satisfies
the invariants (`SJInvAt.star`, `sjInv_init`), and every state satisfying
them is final, undefined behaviour, an environment violation or a trap,
or has a step (`SInvAt.progress`).

`progress_units` is for the units linked at `Target.x86_64_linux`, at
any profiles (the composition gives each unit its own, its edition
among them), from `(.wait [] m₀, [])` for an `m₀`
with `InitMemUpTo` (`InitMem` once the recorded placement comparisons are
cleared, and a placement consistent with them; see it). `Main.progressUnits` proves lane G's
`Main.ProgressUnits`, the form with `Typed`, `Scoped`, `IncomingOK`
and `MemResOK`, at the source the link resolves (`srcAt`), from
`progress` itself (`Proof.Lower.unitsAt_srcAt`), and `ProgressStatement.of_units`
lifts that to `ProgressStatement`.
`progress_units` and `ProgressUnits` have the hypotheses `Typed`,
`Scoped`, `IncomingOK` and `MemResOK` of each unit (see them;
`IncomingOK`, from `InSlice`'s `Slice.checkFunction`, gives a variadic
definition's named parameters a `va_list` layout; `MemResOK`, from
`InSlice`'s `Slice.retMemDefOk`, the results returned in memory a layout,
a size, an alignment, no volatile part (`VolIn`, which the aggregate load
of `return x;` checks) and `Slice.copyTyOk` (which the lowered copy's
padding mask needs). Progress has no blanket exclusion of volatile
parameters or automatic objects (only `IncomingOK`'s received-type
condition, which a volatile parameter received unqualified, as a K&R
definition's is, fails; `ProgressVolTests`): the entry of a function with volatile parameters
(`C.volEntry`, chosen by `hasVolParam`) and a volatile object's
initialisation (`Step.initVol`, whose volatility and non-complex facts
`GoodCAt`'s `.init` context carries from the typing) keep its
invariant. `InSlice` alone does not require a variable to be used inside its
scope (`ScopeTests.checkGap` checks such an AST), and the C semantics
has no rule for such a use (`Red.localVar` needs the binding; see
`Frontend/Scoped.lean`). `Typed` now checks
scoping itself (`Typed.stmtScoped`) and, with `InSlice`, implies
`Scoped` (`WellTyped.scoped_of_typed`); both stay hypotheses here.

Owner: lane A.
-/

namespace VerifiedCC.C

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Frontend VerifiedCC.Proof.Progress

/-- **Progress** of linked units of the first slice, at either flag of
the floats slice, from a startup memory up to recorded placement facts
(`InitMemUpTo`, the statements' pinned initial memory). -/
theorem progress {fl vo : Bool} (E : EnvSpec) (L : Linked) (hU : UnitsAt ⟨fl, vo, false⟩ L) {m₀ : Mem} (h₀ : InitMemUpTo L m₀) (tr : List Event) :
    ¬ Behaves (openLTS L E) (.wait [] m₀, []) (.stuck tr) := by
  intro hb
  cases hb with
  | @stuck _ s₁ hst hstk =>
    obtain ⟨hf, hu, hfa, he, ht, hn⟩ := hstk
    have hi := SJRInvAt.star hU hst ⟨(sjInv_init (fl := fl) (vo := vo) h₀).1, (sjInv_init (fl := fl) (vo := vo) h₀).2, trivial⟩
    rcases hi.1.progress (E := E) (log := s₁.2) hU hi.2.1 hi.2.2 (by simp) with h | h | h | h | h | ⟨l, s', h⟩
    · exact hf h
    · exact hu h
    · exact he h
    · exact ht h
    · exact hfa h
    · exact hn l (s', s₁.2 ++ l.toList) ⟨h, rfl⟩

/-- **Progress** for the linked program of a list of units (with their
options of any type), with no commons' rewrite (lane G's
`ProgressStatement` is at `srcAt`, from `progress`), with
`Typed`, `Scoped`, `IncomingOK` and `MemResOK` of each unit as hypotheses, at every assignment of
profiles to the units (`profile`; the composition gives the units' own,
so that a link of units of different editions is covered). -/
theorem progress_units {α : Type} (E : EnvSpec) (units : List (α × Ast.Program)) (profile : Nat → Profile) (m₀ : Mem)
    (ht : ∀ u ∈ units, Typed u.2) (hs : ∀ u ∈ units, Scoped u.2) (hi : ∀ u ∈ units, IncomingOK u.2)
    (hmr : ∀ u ∈ units, MemResOK Target.x86_64_linux u.2)
    (h₀ : InitMemUpTo { target := Target.x86_64_linux, profile, units := units.map (·.2) } m₀) (tr : List Event) :
    ¬ Behaves (openLTS { target := Target.x86_64_linux, profile, units := units.map (·.2) } E) (.wait [] m₀, []) (.stuck tr) := by
  refine progress (fl := true) (vo := true) E _ ⟨rfl, fun P hP => ?_, fun P hP => ?_, fun P hP d hd b hb p hp => ?_,
    fun P hP => ?_, fun P hP d hd b hb p hp => ?_⟩ h₀ tr
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hP
    exact ht u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hP
    exact hs u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hP
    exact ⟨(hi u hu d hd b hb p hp).1, fun _ => (hi u hu d hd b hb p hp).2.1⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hP
    exact hmr u hu
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hP
    exact (hi u hu d hd b hb p hp).2.2

end VerifiedCC.C
