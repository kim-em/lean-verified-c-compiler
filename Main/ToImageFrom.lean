/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.ToImage
import VerifiedCC.Proof.CallSpec.InvReach

/-!
# The invariant-relative `CImplements.toImage` for `Compile.compileObj` (#240 S4)

`compile_toImageFrom : ToImageFromStatement Compile.compileObj`: as
`compile_toImage` (`Main/ToImage.lean`), for proofs `C.CImplementsFrom`
relative to an invariant `Inv`. The statement adds premises: the
pinned startup memory's `Inv`, `EnvKeeps`, and `EntriesSpecified`, which
also covers the callbacks that no specification names. The proof's
difference is where the entries' premise "every outcome of the call's
operations satisfies `Inv`" comes from. For `CImplements`
(`Inv = Mem.EnvClosed`) the semantics keeps it (`good_star` for the
waiting memory, `envClosed_envOps` for the outcomes). Here `inv_reach`
(`VerifiedCC/Proof/CallSpec/InvReach.lean`) gives `Inv` at every
reachable waiting configuration where a callback is admissible, from the
statement's premises:

* at the start, the pinned startup memory's `Inv`;
* after an environment step (`envStep`), `EnvKeeps`;
* after a handoff (an external call, or an `asmStep` that hands over
  memory) or a return inside an invocation, the `KeepsInv` of the
  innermost invocation open just before it. That entry is specified
  (`EntriesSpecified`) and admitted at a shorter trace, so
  `CImplementsFrom` applies to it.

`EnvKeeps` then gives every outcome of a permitted call in's operations
`Inv` (`entry_from`). With that, the entries' facts (`EntryFacts`) and
the source's safety follow as for `compile_toImage`, and `image_case`
gives the second half of `ImageGuarantee`.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.CallSpec

/-- **The source facts at a start matching the image**, under
`ToImageFromStatement`'s premises: the start is a top-level waiting
state, the source is safe from it, and its entries' facts hold. -/
theorem from_facts {prof : Link.Profile} {E : C.EnvSpec} {units : List (Opts × Ast.Program)}
    {bases : List (List Nat)} {commons : List (_root_.Label × Nat)} {foreign : List Link.Component}
    {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState} {specs : C.Sym → Option C.CallSpec} {Inv : C.Mem → Prop}
    (hL : LinkedFrom compileObj units bases commons foreign envRet L prof) (hwf : (srcOf .x86_64_linux units).WF)
    (hld : Open.LinkLoaded L st (ifaceOfSrc .x86_64_linux units) s₀ prof)
    (hin : ∀ u ∈ units, Intake u.2)
    (hspecs : ∀ sym spec, specs sym = some spec → C.CImplementsFrom (srcOf .x86_64_linux units) E Inv sym spec)
    (hI : ∀ m, C.InitMem (srcOf .x86_64_linux units) m → ImageMem units (srcOf .x86_64_linux units) L s₀ m →
      Inv (pin units (srcOf .x86_64_linux units) L m))
    (hK : EnvKeeps units foreign E L s₀ Inv) (hES : EntriesSpecified units foreign E L s₀ specs)
    (hsd : StartupDefined units foreign L s₀) (had : Admits units foreign E L s₀ specs)
    (hnp : NoEnvPlaceUB units foreign E L s₀)
    {c₀ : C.State × List C.Event} (hc : ImageStart units (srcOf .x86_64_linux units) L s₀ c₀) :
    (∃ m₀, c₀.1 = .wait [] m₀) ∧ Safe (C.openLTS (srcOf .x86_64_linux units) E) c₀ ∧ EntryFacts units E specs c₀ := by
  have hsa := srcAt_of_linkedFrom hL .x86_64_linux
  simp only [EnvKeeps, EntriesSpecified, StartupDefined, Admits, PermittedCallIn, NoEnvPlaceUB, hsa]
    at hK hES hsd had hnp
  obtain ⟨-, hlog, m₀, hm, hi, h1⟩ := id hc
  replace h1 : c₀.1 = .wait [] (pin units (srcOf .x86_64_linux units) L m₀) := by
    rcases h1 with ⟨-, h1⟩ | ⟨hnok, -⟩
    · exact h1
    · exact absurd (hsd m₀ hm hi) hnok
  obtain ⟨pl, hpl⟩ := pin_consistent hL hwf hld hm hi
  have hS : Proof.Progress.SInvAt true true (srcOf .x86_64_linux units) c₀.1 := by
    rw [h1]; exact Proof.Progress.sInv_init (initMemUpTo_pin hm hpl)
  have hM : ∀ t w stk m, Star (C.openLTS (srcOf .x86_64_linux units) E) c₀ t w → w.1 = .wait stk m → C.MInv m := by
    intro t w stk m h hw
    have := Proof.Progress.SInvAt.star (unitsAt_of_intake hin) h hS
    rw [hw] at this
    exact this.1
  have hK' : EnvKeepsFrom (srcOf .x86_64_linux units) E Inv c₀ := fun t stk m h hi => hK c₀ stk m t hc h hi
  have hA' : AdmitsFrom (srcOf .x86_64_linux units) E specs c₀ := fun t stk m fa args ops lo top h hok =>
    ⟨(had _ _ _ _ _ _ _ _ ⟨c₀, hc, h, hok⟩).1, hES _ _ _ _ _ _ _ _ ⟨c₀, hc, h, hok⟩⟩
  have hinv := inv_reach hspecs hM hK' hA' h1 hlog (hI m₀ hm hi) (by rw [h1]; exact fun _ => envClosed_pin hm)
  refine ⟨⟨_, h1⟩, safe_of_top h1 ?_ ?_, ?_⟩
  · intro t w m fa args ops lo top h hw hok
    have hl := star_log h
    rw [hlog, List.nil_append] at hl
    have hw' : w = (.wait [] m, t) := Prod.ext hw hl
    subst hw'
    obtain ⟨sym, spec, hs, ha⟩ := (hA' t [] m fa args ops lo top h hok).2
    exact ⟨spec, (entry_from hspecs hM hK' hA' h1 h (hinv t _ [] m h rfl trivial) hok sym spec hs ha).1⟩
  · exact fun t c l c' h hs hu => hnp c₀ t c l c' hc h hs hu
  · intro ts c c' fa args ops lo top h hs
    have hn := nest_star h (d := 0) (by rw [h1]; exact ⟨rfl, trivial⟩)
    obtain ⟨stk, m, hcw⟩ := callIn_wait hs.1 hn
    have hl := star_log h
    rw [hlog, List.nil_append] at hl
    have hceq : c = (.wait stk m, ts) := Prod.ext hcw hl
    subst hceq
    rcases callIn_step_cases' hs.1 with hok | hw | hw
    · right; right
      have hcs : C.CallerStack stk := hn.2
      have hiv := hinv ts _ stk m h rfl (admissible_of_contractOK hcs hok.choose_spec.2)
      exact ⟨stk, m, rfl, fun sym spec hs ha => (entry_from hspecs hM hK' hA' h1 h hiv hok sym spec hs ha).1,
        fun _ => (hA' ts stk m fa args ops lo top h hok).2⟩
    · exact .inl hw
    · exact .inr (.inl hw)

/-- **The invariant-relative `CImplements.toImage` for
`Compile.compileObj`** (#240). -/
theorem compile_toImageFrom : ToImageFromStatement Compile.compileObj := by
  intro prof E units bases commons foreign envRet L st s₀ specs Inv hL hwf
  have hsa := srcAt_of_linkedFrom hL .x86_64_linux
  intro F hld hA hin hspecs hI hK hES hsd had hnp
  simp only [F] at hld hA
  rw [hsa] at hwf hld hspecs hI
  have hf := fun c₀ (hc : ImageStart units (srcOf .x86_64_linux units) L s₀ c₀) =>
    from_facts hL hwf hld hin hspecs hI hK hES hsd had hnp hc
  obtain ⟨c₀, hc, hperm⟩ := compile_safe prof E units bases commons foreign envRet L st s₀ hL (hsa ▸ hwf)
    (by rw [hsa]; exact hld) hA (by rw [hsa]; exact fun c₀ hc => (hf c₀ hc).2.1)
  unfold ImageGuarantee
  rw [hsa] at hc hperm ⊢
  refine ⟨c₀, hc, hperm, fun bt hbt tp pc d lo top ops hpre => ?_⟩
  obtain ⟨bs, hbs, hP⟩ := hperm bt hbt
  obtain ⟨⟨m₀, h1⟩, hsafe, hent⟩ := hf c₀ hc
  exact image_case hsa h1 hent hsafe hbs hP hpre

end VerifiedCC.Main
