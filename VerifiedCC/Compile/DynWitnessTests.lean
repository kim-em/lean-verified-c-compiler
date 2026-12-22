/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.DynLinkTests

/-!
# Theorem 2D's premises hold together (draft evidence, partial)

One two-image program, written as an AST in Lean, for which the kernel
proves the outer premises of `Main.RefinesDynAt`, those before its
conclusion's `∃ L'`, other than `DynLinkedFrom` (`witness_premises`):
`ldso` among the library's foreign components, `DynNamesFresh`,
`DynNoInlineOnly`, `ImagesOK`, `PreHandoffFree`, `OnlyLoaderNames` and
the well-formed admitted resolution. The premises inside the
conclusion (the environment conditions on `dlopen` and `dlsym`,
`Open.LinkLoaded` and the footprint) are not proved here. The program:

* the executable: `int f(void) { return 1; }` and `int main(void) {
  return 0; }`, exporting `f` and `main`, with a foreign component
  holding the environment's return label (`stC`);
* the library: `int f(void) { return 2; }`, exporting `f`, with a foreign
  loader component (`ldC`, the premise's `ldso`).

Both images define and export `f`, so the library's `f` loses: the
admission (`ImagesOK`) and the resolution are not the trivial ones of a
single image.

Proved in the kernel: `ldso` is among the library's foreign components,
`DynNamesFresh`, `DynNoInlineOnly`, `PreHandoffFree` and
`OnlyLoaderNames`, each by its own proof, and `ImagesOK` and the
well-formed admitted resolution (`∃ L', ResolvesIn … L' ∧ L'.WF`), the
two results of `DynPremiseChecks.dynSrcOK_sound`, whose check the kernel
evaluates (`decide +kernel`).

Not proved in the kernel: `DynLinkedFrom compileObj`, which needs each
unit's compile to succeed. The kernel does not reduce `compileObj` (on
`int f(void) { return 2; }`, `decide +kernel` gets stuck at its result).
`witness_premises` takes the evaluated link as a hypothesis (`dynLink …
= some P`, sound by `DynLinkTests.dynLink_sound`), and `witness_links`
evaluates it in `run_tac`. So the conjunction of the premises is
inhabited up to that one evaluation. Nothing here is about the
conclusion's universal clause: not its antecedents (the environment
conditions, `Open.LinkLoaded` and the footprint), nor what it then
asserts (a `DynImageStart` state and the refinement, about a trace).

`ldso_exempt` exercises the `ldso` exemption of `OnlyLoaderNames` on a
variant library whose loader component names a listed object; the
witness itself is unchanged.
-/

namespace VerifiedCC.Compile.DynWitnessTests

open VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsR1 VerifiedCC.Target.Link
  VerifiedCC.Target.LinkTests VerifiedCC.Compile.DynLinkTests

/-- The executable's foreign component: the environment's return label. -/
def stC : Component :=
  { relro := [], foreign := true, pieces := [opaquePiece .text 0x400800 16 [(envRetL, 0)]],
    defs := [{ name := envRetL }] }

/-- The library's foreign loader component (`ldso`): opaque code. -/
def ldC : Component :=
  { relro := [], foreign := true, pieces := [opaquePiece .text 0x7f0000002000 16 [("_dlstart", 0)]],
    defs := [{ name := "_dlstart" }] }

/-- The executable: `f` returning `1` and `main` returning `0`. -/
def wExe : Main.DynImage :=
  { units := [(opts "e0", unitOf #[] #[fDef 1 false, mainFd mainRet0])], bases := [[0x401000]],
    foreign := [stC], exports := ["f", "main"] }

/-- The library: `f` returning `2`. -/
def wLib : Main.DynImage :=
  { units := [(opts "l0", unitOf #[] #[fDef 2 false])], bases := [[0x7f0000000000]], foreign := [ldC],
    exports := ["f"] }

/-- The environment's return label, as the joint link spells it (the
executable defines it and does not export it). -/
def wRet : Label := wExe.ren 0 envRetL

theorem w_ldso : ∀ c ∈ [ldC], c ∈ wLib.foreign := by
  intro c hc; simpa [wLib] using hc

theorem w_fresh : Main.DynNamesFresh wExe wLib := by
  unfold Main.DynNamesFresh; decide +kernel

theorem w_noInline : Main.DynNoInlineOnly wExe wLib := by
  unfold Main.DynNoInlineOnly
  decide +kernel

theorem w_prehandoff : Main.PreHandoffFree wExe := by
  unfold Main.PreHandoffFree; decide +kernel

theorem w_onlyLoader : Main.OnlyLoaderNames wExe wLib [ldC] := by
  intro c hc hn s _ hm
  simp only [wExe, wLib, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl
  · have : ∀ s ∈ loaderDataObjs, s ∉ stC.mentions ++ stC.extSyms ++ stC.defs.map (·.name) := by
      decide +kernel
    exact this s ‹_› hm
  · exact hn (List.mem_singleton_self _)

/-- **The source premises' check holds**, evaluated by the kernel. -/
theorem w_src : DynPremiseChecks.dynSrcOK T wExe wLib = true := by decide +kernel

/-- **The outer premises of `Main.RefinesDynAt` on one program**, for
the process `P` that `dynLink` computes: those before the conclusion's
`∃ L'`, with `DynLinkedFrom` from the evaluated link. Not the
environment conditions, `Open.LinkLoaded` or the footprint, which are
antecedents inside the conclusion. -/
theorem witness_premises {P : Linked} (h : dynLink wExe wLib wRet = some P) :
    (∀ c ∈ [ldC], c ∈ wLib.foreign) ∧
    Main.DynLinkedFrom compileObj wExe wLib wRet P ∧ Main.DynNamesFresh wExe wLib ∧
    Main.DynNoInlineOnly wExe wLib ∧
    (Main.srcOf T (Main.dynUnits wExe wLib)).ImagesOK (Main.dynImages wExe wLib) (Main.dynEnv wExe wLib) ∧
    Main.PreHandoffFree wExe ∧ Main.OnlyLoaderNames wExe wLib [ldC] ∧
    (∃ L', (Main.srcOf T (Main.dynUnits wExe wLib)).ResolvesIn (Main.dynImages wExe wLib)
      (Main.dynEnv wExe wLib) L' ∧ L'.WF) :=
  ⟨w_ldso, dynLink_sound h, w_fresh, w_noInline, (DynPremiseChecks.dynSrcOK_sound w_src).1, w_prehandoff, w_onlyLoader,
    (DynPremiseChecks.dynSrcOK_sound w_src).2⟩

/-- **The program links** (`dynLink … = some P`, evaluated): the
hypothesis of `witness_premises`. The library's `f` is demoted and the
executable's is strong, and the link has no layout or image error. -/
theorem witness_links : True := by
  run_tac do
    let some P := dynLink wExe wLib wRet | throwError "dynLink: none"
    expectEq (P.wfErrors, P.imageErrors) ([], [])
    let oE ← wExe.units.mapM fun u => compile u.1.unitTag u.2
    let oL ← wLib.units.mapM fun u => compile u.1.unitTag u.2
    let cs := jointComps wExe wLib oE oL
    expectEq (cs.zipIdx.flatMap fun (c, j) => (c.defs.filter (·.name == "f")).map fun d => (j, d.weak))
      [(0, false), (2, true)]
  trivial

/-! ## The premises read a foreign component's external names

A foreign component's pieces are opaque, so after a successful link its
`mentions` and `refs` are empty and its references survive only in
`extSyms`, its input object's undefined non-local symbols. -/

/-- A foreign component of `libc.so` with one external name `s` and no
pieces. -/
def extOnly (s : Label) : Component := { relro := [], foreign := true, pieces := [], defs := [], extSyms := [s] }

/-- **`OnlyLoaderNames` refuses a foreign component that names `__libc`
only in its external names.** -/
theorem extSyms_loaderName_refused :
    ¬ Main.OnlyLoaderNames wExe { wLib with foreign := extOnly "__libc" :: wLib.foreign } [ldC] := by
  intro h
  refine h (extOnly "__libc") (by simp) ?_ "__libc" (by decide) (by simp [extOnly])
  intro hm
  simp only [List.mem_singleton] at hm
  have := congrArg Component.extSyms hm
  simp [extOnly, ldC] at this

/-- **A section bound named only in a foreign component's external names
asks for the bounds** (`dynEnv.bounds`), and without that name it does
not. -/
theorem extSyms_bounds :
    (Main.dynEnv wExe { wLib with foreign := extOnly "__start_hooks" :: wLib.foreign }).bounds "hooks" = true ∧
      (Main.dynEnv wExe wLib).bounds "hooks" = false := by
  decide +kernel

/-! ## The loader's exemption -/

/-- A variant of the loader component that names the listed `__libc`
among its external names. -/
def ldC' : Component := { ldC with extSyms := ["__libc"] }

/-- The library with `ldC'` as its foreign component. -/
def wLib' : Main.DynImage := { wLib with foreign := [ldC'] }

/-- **The `ldso` exemption is what admits the loader's name**:
`OnlyLoaderNames` holds with `ldC'` as `ldso` and fails with no `ldso`,
since `ldC'` names `__libc` in its external names. -/
theorem ldso_exempt : Main.OnlyLoaderNames wExe wLib' [ldC'] ∧ ¬ Main.OnlyLoaderNames wExe wLib' [] := by
  refine ⟨?_, ?_⟩
  · intro c hc hn s _ hm
    simp only [wExe, wLib', List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · have : ∀ s ∈ loaderDataObjs, s ∉ stC.mentions ++ stC.extSyms ++ stC.defs.map (·.name) := by
        decide +kernel
      exact this s ‹_› hm
    · exact hn (List.mem_singleton_self _)
  · intro h
    exact h ldC' (by simp [wLib']) (by simp) "__libc" (by decide) (by simp [ldC', ldC])

/-! ## A weak tie between a foreign and a checked definition is refused -/

/-- A component (`foreign` as given) with one weak definition of `f`. -/
def weakF (foreign : Bool) : Component :=
  { relro := [], foreign, pieces := [], defs := [{ name := "f", weak := true }] }

/-- **`imageOwnOK` refuses a weak `f` both in a foreign component and in
one of our units** (Theorem 2D review, round 3, P2.2): `ld` may keep the
foreign one where the joint link and the source keep ours. A weak `f` in
only one of the two kinds, and two foreign weak `f`, are admitted. -/
theorem weak_tie_refused :
    imageOwnOK [weakF false, weakF true] = false ∧ imageOwnOK [weakF true, weakF false] = false ∧
      imageOwnOK [weakF false] = true ∧ imageOwnOK [weakF true, weakF true] = true := by
  decide +kernel

end VerifiedCC.Compile.DynWitnessTests
