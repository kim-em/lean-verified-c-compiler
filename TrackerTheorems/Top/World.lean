/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Realize

/-!
# The full descriptions, in any world

`GFacts.c_run : CSpecOf units W R.Tgt` and `GFacts.machine_run : MachineSpecOf units W
R.Tgt`, from a program's facts `GFacts units W R`
(`TrackerTheorems/Top/Program.lean`, whose module documentation gives
the proof's outline), with the fact not vacuous by `realizable`
(`TrackerTheorems/Top/Realize.lean`). For the plan `Plan.says W Pt`
the property is `Says W Pt`; the `putchar` rows' entry point is
`TrackerTheorems/Top/Full.lean`.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common VerifiedCC.Proof.CallSpec

variable {units : List Ast.Program} {W : World} {R : Plan W} (F : GFacts units W R)
include F

/-! ### The full descriptions -/

/-- **The full description**: the link is well formed, the world fits,
the fact is not vacuous (`realizable`), no undefined behaviour, the
library calls are the world's, and every behaviour has the plan's
property, from every startup the statement admits (for a program that
may expose a block, one with `StartHeadroom`). -/
theorem GFacts.c_run : CSpecOf units W R.Tgt := by
  intro os ho
  refine ⟨F.wf os ho, F.worldFits os ho, realizable F os ho, fun A c₀ syms hi hsy hhd => ?_⟩
  obtain ⟨_, hlog, m, hm, hst⟩ := hi
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    have hR := reach_init F.toGBase ho (A := A) (syms := syms) hm (cs := m.constraints)
      (fun c hc => by rw [hm.constraints] at hc; cases hc) (fun c hc => by rw [hm.constraints] at hc; cases hc)
      hm.placed hsy (fun h => hhd h m rfl)
    have ⟨hsafe, hb'⟩ := R.beh rfl hR
    exact ⟨hsafe, callsOK_of_reach (F.clauses os ho syms) hR, hb'⟩
  · exact absurd (F.startupOK os ho m) hno

omit F in
/-- The image's placement facts name only the startup blocks of the
symbols. -/
theorem pins_below {us : List (Compile.Opts × Ast.Program)} (L : VerifiedCC.Target.Link.Linked) :
    ∀ c ∈ pins us (srcOf Target.x86_64_linux us) L,
      PtrBelow ((srcOf Target.x86_64_linux us).syms.length + (srcOf Target.x86_64_linux us).strs.length) c.p ∧
        PtrBelow ((srcOf Target.x86_64_linux us).syms.length + (srcOf Target.x86_64_linux us).strs.length) c.q := by
  intro c hc
  unfold pins at hc
  obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨l, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨a, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  have hlt := (List.mem_zipIdx hsb).2.1
  rw [Linked.statics_length] at hlt
  refine ⟨?_, trivial⟩
  show b < (srcOf Target.x86_64_linux us).syms.length + (srcOf Target.x86_64_linux us).strs.length
  omega

omit F in
/-- The image's placement facts name no ambiguity: each pins a block to an
address. -/
theorem pins_noAmb {us : List (Compile.Opts × Ast.Program)} {S : C.Linked} (L : VerifiedCC.Target.Link.Linked) :
    ConsNoAmb (pins us S L) := by
  intro c hc b₁ b₂ j
  unfold pins at hc
  obtain ⟨⟨s, b⟩, -, hc⟩ := List.mem_filterMap.1 hc
  obtain ⟨l, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨a, -, hc⟩ := Option.bind_eq_some_iff.1 hc
  cases hc
  exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

omit F in
open VerifiedCC.Target in
/-- **Each name the world needs has its block at the link's address of
its label** in the image's start: the startup memory reveals it (it is
exported), and the image places each revealed block at its label's
address (`ImageMem`). -/
theorem symsAt_of_imageStart {os : List Compile.Opts}
    (hnames : ∀ s ∈ W.names, (⟨none, s⟩ : Sym) ∈ (linkOf units os).syms)
    {L : Link.Linked} {s₀ : MachineState} {c₀ : C.State × List C.Event}
    (hs : ImageStart (os.zip units) (linkOf units os) L s₀ c₀) :
    SymsAt (linkOf units os) W c₀ (fun s => (Open.addrNat L s).getD 0) := by
  obtain ⟨-, -, m, hm, hi, hst⟩ := hs
  intro m' hm' s hs'
  have hmem := hnames s hs'
  have hc : c₀.1 = .wait [] (pin (os.zip units) (linkOf units os) L m) := by
    rcases hst with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · rw [h] at hm'; cases hm'
  rw [hc] at hm'; cases hm'
  obtain ⟨b, hb⟩ := List.getElem?_of_mem hmem
  obtain ⟨blk, hblk, -, -, -, -⟩ := hm.blocks b _ hb
  have hsh : blk.shared = true := (hm.sharedIff b blk hblk).2 (.sym hb rfl (Linked.loaderDataOf_nil rfl _))
  have hrev := hm.revealed b blk hblk
  rw [hsh] at hrev
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hrev
  have hst : (linkOf units os).statics[b]? = some ⟨none, s⟩ := by
    unfold Linked.statics; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb
  obtain ⟨l, hl, hal⟩ := hi.2.1 b _ blk a hst hblk ha
  simp only [imageLabel, Option.some.injEq] at hl; subst hl
  exact ⟨b, blk, hb, hblk, by rw [ha]; show some a = some ((Open.addrNat L s).getD 0); rw [hal]; rfl⟩

open VerifiedCC.Target in
/-- **From every initial state matching the loaded image**, no undefined
behaviour, the library calls are the world's, and every behaviour has
the plan's property. -/
theorem image_outcome {os : List Compile.Opts} (ho : UnitOpts os units) {bases : List (List Nat)}
    {commons : List (Label × Nat)} {foreign : List Link.Component} {envRet : Label} {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState}
    {A : Nat → Prop} {c₀ : C.State × List C.Event} {prof : Link.Profile}
    (hL : LinkedFrom Compile.compileObj (os.zip units) bases commons foreign envRet L prof)
    (hld : Open.LinkLoaded L st (ifaceOfSrc Target.x86_64_linux (os.zip units)) s₀ prof)
    (hs : ImageStart (os.zip units) (linkOf units os) L s₀ c₀) :
    Safe (C.openLTS (linkOf units os) (envOf W (linkOf units os) (fun s => (Open.addrNat L s).getD 0) A)) c₀ ∧
      CallsOK (linkOf units os) W (fun s => (Open.addrNat L s).getD 0) A c₀ ∧
      ∀ b, Behaves (C.openLTS (linkOf units os) (envOf W (linkOf units os) (fun s => (Open.addrNat L s).getD 0) A)) c₀ b →
        R.Tgt b := by
  have hsy := symsAt_of_imageStart (names_mem (F.worldFits os ho)) hs
  -- The units have no common definition: the source the link resolves is
  -- `linkOf` (`srcAt_eq_srcOf`).
  have h : srcAt Target.x86_64_linux (os.zip units) foreign = linkOf units os :=
    (srcAt_eq_srcOf foreign fun u hu => F.noCommon u.2 (List.of_mem_zip hu).2).2
  have hI : ifaceAt Target.x86_64_linux (os.zip units) foreign = ifaceOfSrc Target.x86_64_linux (os.zip units) := by
    unfold ifaceAt ifaceOfSrc; rw [h]
  have hld' : Open.LinkLoaded L st (ifaceAt Target.x86_64_linux (os.zip units) foreign) s₀ prof := hI ▸ hld
  have hH := imageStart_headroom hL hld' (h ▸ (F.worldFits os ho).2.2.1) (h ▸ hs)
  obtain ⟨hwf, hlog, m, hm, hi, hst⟩ := hs
  rcases hst with ⟨-, hs⟩ | ⟨hno, -⟩
  · rcases c₀ with ⟨s, lg⟩
    simp only at hs hlog; subst hs; subst hlog
    have hcs : ∀ c ∈ pins (os.zip units) (linkOf units os) L ++ m.constraints,
        PtrBelow F.blocks c.p ∧ PtrBelow F.blocks c.q := by
      intro c hc
      rw [hm.constraints, List.append_nil] at hc
      rw [← F.blocks_eq os ho]
      exact pins_below L c hc
    have hca : ConsNoAmb (pins (os.zip units) (linkOf units os) L ++ m.constraints) := by
      intro c hc
      rw [hm.constraints, List.append_nil] at hc
      exact pins_noAmb L c hc
    have hR := reach_init F.toGBase ho (A := A) (syms := fun s => (Open.addrNat L s).getD 0) hm hcs hca
      (by have := Main.pin_consistent hL (h ▸ hwf) hld' (h ▸ hm) (h ▸ hi); rwa [h] at this) hsy (fun _ => hH _ rfl)
    have ⟨hsafe, hb'⟩ := R.beh rfl hR
    exact ⟨hsafe, callsOK_of_reach (F.clauses os ho _) hR, hb'⟩
  · exact absurd (F.startupOK os ho _) hno

open VerifiedCC.Target in
/-- **The full description, for the machine code**: as `MachineSpecOf`,
with the plan's property for the fact. -/
theorem GFacts.machine_run : MachineSpecOf units W R.Tgt := by
  intro os prof bases commons foreign envRet L st s₀ A ho hL
  have h : srcAt Target.x86_64_linux (os.zip units) foreign = linkOf units os :=
    (srcAt_eq_srcOf foreign fun u hu => F.noCommon u.2 (List.of_mem_zip hu).2).2
  intro S F' hld hfp
  simp only [S, F', h] at hld hfp ⊢
  have hs := compile_safe prof (envOf W (linkOf units os) (fun s => (Open.addrNat L s).getD 0) A) (os.zip units)
    bases commons foreign envRet L st s₀ hL (h ▸ F.wf os ho)
  simp only [h] at hs
  obtain ⟨c₀, hst, hb⟩ := hs hld hfp fun _ hc => (image_outcome F ho hL hld hc).1
  refine ⟨c₀, hst, (image_outcome F ho hL hld hst).2.1, fun bt hbt => ?_⟩
  obtain ⟨bs, hbs, hrel⟩ := hb bt hbt
  exact ⟨bs, hbs, (image_outcome F ho hL hld hst).2.2 bs hbs, hrel⟩

end TrackerTheorems.Top
