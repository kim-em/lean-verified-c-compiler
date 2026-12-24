/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.PinConsistent
import VerifiedCCSpec.ImageGuarantee
import VerifiedCC.Proof.CallSpec.TopSafe
import VerifiedCC.Proof.Lower.CommonsProgress

/-!
# The source is safe under `CImplements.toImage`'s premises (#240 S2)

`image_safe`: under the premises of `ToImageStatement` for
`Compile.compileObj`, every source start matching the image
(`ImageStart`) is `Safe`. The start is no undefined behaviour
(`StartupDefined`), and its memory is `EnvClosed` (as
`startupEstablishes_envClosed`: the pins record placement facts only).
Each permitted top-level call in names a specified symbol whose
precondition and admission condition it meets (`Admits`), and the
entry's other premises hold there: the empty stack is a caller stack,
the memory is well formed (`MInv`, from the progress invariant
`SInvAt`, whose units' facts `Intake` gives and whose start the
consistent placement of the pins, `pin_consistent`, gives), and the
outcomes of the environment's operations are `EnvClosed` (`good_star`,
`envClosed_envOps`). So `CImplements` gives each such entry's
`CallInTotal`, and `top_safe` the rest, with `NoEnvPlaceUB`.
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.CallSpec

/-- The units' facts that the progress invariant needs, from `Intake`,
at the linked source (`Proof.Lower.unitsAt_srcAt`). -/
theorem unitsAt_of_intake {units : List (Opts × Ast.Program)} (foreign : List Link.Component)
    (hin : ∀ u ∈ units, Intake u.2) :
    Proof.Progress.UnitsAt true true (srcAt .x86_64_linux units foreign) :=
  Proof.Lower.unitsAt_srcAt units foreign (fun u hu => (hin u hu).2.1) (fun u hu => (hin u hu).2.2)
    (fun u hu => Proof.Lower.SliceCheck.incomingOK_of_inSlice (hin u hu).1)
    (fun u hu => Proof.Lower.SliceCheck.memRes_of_check (hin u hu).1)
    (fun u hu => Proof.Lower.autoNoVol_of_inSlice (hin u hu).1)

/-- A startup memory is `EnvClosed`, and so is its pinned memory: the
pins are placement facts, which `EnvClosed` does not read. -/
theorem envClosed_pin {units : List (Opts × Ast.Program)} {S : C.Linked} {L : Link.Linked} {m : C.Mem}
    (hm : C.InitMem S m) : (pin units S L m).EnvClosed := by
  intro b blk hr hb
  change C.Mem.Reachable m [] b at hr
  change m.blocks b = some blk at hb
  rw [hm.sharedIff b blk hb]
  obtain ⟨_, ⟨y, hy, hye⟩ | ⟨_, hv, _⟩ | ⟨b', blk', i, hb', _, hs', hi, hw⟩⟩ := hr
  · rw [hb] at hy; cases hy; rw [← hm.sharedIff b blk hb, ← hm.exposedShared b blk hb]; exact hye
  · simp at hv
  · exact .word ((hm.sharedIff b' blk' hb').1 hs') hb' hi hw

/-- **The source is safe** from every start matching the image, under
`ToImageStatement`'s premises for `Compile.compileObj`. -/
theorem image_safe {prof : Link.Profile} {E : C.EnvSpec} {units : List (Opts × Ast.Program)}
    {bases : List (List Nat)} {commons : List (_root_.Label × Nat)} {foreign : List Link.Component}
    {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState} {specs : C.Sym → Option C.CallSpec}
    (hL : LinkedFrom compileObj units bases commons foreign envRet L prof) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hin : ∀ u ∈ units, Intake u.2)
    (hspecs : ∀ sym spec, specs sym = some spec → C.CImplements (srcAt .x86_64_linux units foreign) E sym spec)
    (hsd : StartupDefined units foreign L s₀) (had : Admits units foreign E L s₀ specs)
    (hnp : NoEnvPlaceUB units foreign E L s₀)
    {c₀ : C.State × List C.Event} (hc : ImageStart units (srcAt .x86_64_linux units foreign) L s₀ c₀) :
    Safe (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ := by
  simp only [StartupDefined, Admits, PermittedCallIn, NoEnvPlaceUB] at hsd had hnp
  have hc' := hc
  obtain ⟨-, hlog, m, hm, hi, h1⟩ := hc'
  replace h1 : c₀.1 = .wait [] (pin units (srcAt .x86_64_linux units foreign) L m) := by
    rcases h1 with ⟨-, h1⟩ | ⟨hnok, -⟩
    · exact h1
    · exact absurd (hsd m hm hi) hnok
  obtain ⟨pl, hpl⟩ := pin_consistent hL hwf hld hm hi
  have hU := unitsAt_of_intake foreign hin
  have hS : Proof.Progress.SInvAt true true (srcAt .x86_64_linux units foreign) c₀.1 := by
    rw [h1]; exact Proof.Progress.sInv_init (initMemUpTo_pin hm hpl)
  refine safe_of_top h1 (total_of_cImplements hspecs ?_ ?_ ?_) ?_
  · rw [h1]; exact fun _ => envClosed_pin hm
  · intro t w m' h hw
    have := Proof.Progress.SInvAt.star hU h hS
    rw [hw] at this
    exact this.1
  · intro t w m' fa args ops lo top h hw hok
    have hl := star_log h
    rw [hlog, List.nil_append] at hl
    have hw' : w = (.wait [] m', w.2) := Prod.ext hw rfl
    obtain ⟨hpre, hsym⟩ := had _ _ _ _ _ _ _ _ ⟨c₀, hc, by rw [← hw', hl]; exact h, hok⟩
    obtain ⟨sym, spec, hs, ha⟩ := hsym rfl
    exact ⟨sym, spec, hs, ha, hpre sym spec hs ha⟩
  · exact fun t c l c' h hs hu => hnp c₀ t c l c' hc h hs hu

end VerifiedCC.Main
