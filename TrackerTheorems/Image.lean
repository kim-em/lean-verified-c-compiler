/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.StartMem
import Main.Compose

/-!
# The image's placement of the startup blocks is consistent

The machine-code corollaries apply `Main.compile_safe`, whose premise asks
`Safe` of every initial state matching the loaded image
(`Main.ImageStart`): the environment in control of `pin m` (or undefined
behaviour from startup), for every startup memory `m` that matches the
image (`C.InitMem`, `Main.ImageMem`). `pin m` records that each static
block is at its label's address in the link (`Main.pins`). A program
that allocates (a call's parameter, a block's local) needs a consistent
placement of its memory (`C.AllocLocals`, `C.BindParams`; otherwise
`Step.blockUB`, `Step.callUB`), so it is safe from `pin m` only if the
recorded placement is consistent.

`pin_consistent` proves it is, for every link of the compiled objects
(`Main.LinkedFrom` with `Compile.compileObj`) that is loaded
(`Open.LinkLoaded`), of units whose source links
(`(srcOf … units).WF`), and every such `m`: each static block goes at its
symbol's address in the compiler's layout (`X64.Emit.layout`), which is
its label's address in the link (`Main.symAddr_label`); the layout is
well formed (`Main.StartBuild.premises_facts`), so the addresses are
nonzero, below the bound, aligned for the blocks and disjoint. The
compiler's own proof shows this only of the startup memory it builds
(`Main.StartBuild.startMemPiece`); the blocks of any other `m` have the
sizes its symbols' declarations give (`Main.startSize`), which the
layout places just as well.
-/

namespace TrackerTheorems.Image

open LeanCFrontend VerifiedCC VerifiedCC.C VerifiedCC.Main VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR
  VerifiedCC.Backend

/-- **The image's placement of the startup blocks is consistent**: for a
link of the compiled units, loaded, and a startup memory `m` of the
source that matches the image, `pin m` (the initial memory of
`Main.ImageStart`) has a consistent placement. -/
theorem pin_consistent {units : List (Opts × Ast.Program)} {bases : List (List Nat)}
    {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked} {st : Link.Linked.Stack}
    {s₀ : MachineState} {m : C.Mem} {prof : Link.Profile}
    (hL : LinkedFrom compileObj units bases foreign envRet L prof) (hwf : (srcOf .x86_64_linux units).WF)
    (hld : Open.LinkLoaded L st (ifaceOf .x86_64_linux units) s₀ prof)
    (hm : C.InitMem (srcOf .x86_64_linux units) m) (hi : ImageMem .x86_64_linux units L s₀ m) :
    ∃ pl, C.Mem.Consistent (pin .x86_64_linux units L m) pl := by
  obtain ⟨objs, hc, hb, hbsa, hf, hl⟩ := linkedFromObj_of hL
  have hbs := fun i o b h1 h2 => (hbsa i o b h1 h2).1
  have hal : BasesAligned objs bases := fun i o b h1 h2 => (hbsa i o b h1 h2).2
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hc
  have hP : StartPremises prof units lcs objs bases foreign envRet L st s₀ := ⟨hp, hb, hbs, hal, hf, hl, hwf, hld⟩
  obtain ⟨hlw, -, hWF⟩ := StartBuild.premises_facts hP
  have hsyms : (srcOf .x86_64_linux units).syms = IR.Cfg.syms (lcs.map middle) := by
    rw [Compile.syms_middle, Compile.Linearise.syms_linearise, Proof.Lower.lower_syms (T := Target.x86_64_linux) hlw]; rfl
  have hnd : (srcOf .x86_64_linux units).syms.Nodup := hsyms ▸ Bridge.syms_nodup _
  -- The address of a symbol of the startup memory, its size the block's.
  have haddr : ∀ (b : Nat) s blk, (srcOf .x86_64_linux units).syms[b]? = some s → m.blocks b = some blk →
      ∃ a, (X64.Emit.layout L objs st).symAddr s = some a ∧ 0 < a ∧ a + blk.size ≤ C.Mem.addrBound ∧
        a % blk.align = 0 ∧ (∀ a', blk.addr = some a' → a = a') ∧ blk.alive = true ∧ blk.died = none ∧
        blk.born = 0 ∧ (s, blk.size) ∈ Bridge.symsOf (lcs.map middle) := by
    intro b s blk hs hbk
    obtain ⟨blk', hbk', hib, hal', hbo, hdi⟩ := hm.blocks b s hs
    rw [hbk] at hbk'; cases hbk'
    have hsm := List.mem_of_getElem? hs
    have hsz := startSize prof units lcs objs bases foreign envRet L st s₀ hP s hsm blk hib
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hWF.symAddr s _ hsz (hsyms ▸ hsm))
    obtain ⟨h1, h2, -⟩ := hWF.sym s _ a hsz ha
    have halg := StartBuild.startAlign_of hlw hWF
      (fun s hs hdefs d hd a ha => (StartBuild.declsFit_env hld.declsFit hwf hs hdefs hd objs st a ha).1) s hsm blk hib a ha
    refine ⟨a, ha, h1, h2, halg, fun a' ha' => ?_, hal', hdi, hbo, hsz⟩
    have hs' : (srcOf .x86_64_linux units).statics[b]? = some s := by rw [statics_eq hp]; exact hs
    obtain ⟨l, hl', hla⟩ := hi.2.1 b s blk a' hs' hbk ha'
    obtain ⟨l'', hl'', hla''⟩ := symAddr_label hp ha
    rw [hl'] at hl''; cases hl''
    rw [hla] at hla''; cases hla''; rfl
  -- Every block of `m` is a symbol's.
  have hsymOf : ∀ (b : Nat) blk, m.blocks b = some blk → ∃ s, (srcOf .x86_64_linux units).syms[b]? = some s := by
    intro b blk hbk
    have hlt : b < m.next := by
      refine Nat.lt_of_not_le fun h => ?_
      rw [hm.noOther b h] at hbk; cases hbk
    rw [hi.1, statics_eq hp] at hlt
    exact ⟨_, List.getElem?_eq_getElem hlt⟩
  let pl : C.BlockId → Nat := fun b =>
    match (srcOf .x86_64_linux units).syms[b]? with
    | some s => ((X64.Emit.layout L objs st).symAddr s).getD 1
    | none => 1
  have hpl : ∀ (b : Nat) s a, (srcOf .x86_64_linux units).syms[b]? = some s →
      (X64.Emit.layout L objs st).symAddr s = some a → pl b = a := by
    intro b s a hs ha; simp only [pl, hs, ha, Option.getD_some]
  refine ⟨pl, ⟨fun b blk hbk => ?_, fun b b' blk blk' hne hbk hbk' _ _ => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨s, hs⟩ := hsymOf b blk hbk
    obtain ⟨a, ha, h0, hB, hA, hR, -⟩ := haddr b s blk hs hbk
    rw [hpl b s a hs ha]
    exact ⟨hA, h0, Block.fits_of_le hA h0 hB hR, hR⟩
  · obtain ⟨s, hs⟩ := hsymOf b blk hbk
    obtain ⟨s', hs'⟩ := hsymOf b' blk' hbk'
    obtain ⟨a, ha, -, -, -, -, -, -, -, hz⟩ := haddr b s blk hs hbk
    obtain ⟨a', ha', -, -, -, -, -, -, -, hz'⟩ := haddr b' s' blk' hs' hbk'
    have hss : s ≠ s' := by
      intro e; subst e
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hs
      exact hne (hnd.eq_of_getElem?_eq hlt (hs.trans hs'.symm))
    have hd := hWF.disjoint s _ s' _ a a' hz hz' hss ha ha'
    unfold Bridge.Meets at hd
    rw [hpl b s a hs ha, hpl b' s' a' hs' ha']
    omega
  · rcases List.mem_append.1 hc with hc | hc
    · unfold pins at hc
      obtain ⟨⟨s, b⟩, hsb, hc⟩ := List.mem_filterMap.1 hc
      obtain ⟨l, hl', hc⟩ := Option.bind_eq_some_iff.1 hc
      obtain ⟨a, ha, hc⟩ := Option.bind_eq_some_iff.1 hc
      cases hc
      have hsb' : (srcOf .x86_64_linux units).syms[b]? = some s := by
        rw [← statics_eq hp]; exact List.mem_zipIdx_iff_getElem?.1 hsb
      obtain ⟨blk, hbk, -⟩ := hm.blocks b s hsb'
      obtain ⟨a', ha', -⟩ := haddr b s blk hsb' hbk
      obtain ⟨l'', hl'', hla''⟩ := symAddr_label hp ha'
      rw [hl'] at hl''; cases hl''
      rw [ha] at hla''; cases hla''
      have hlt : a < 2 ^ 64 := by
        unfold Open.addrNat at ha
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 ha
        exact x.toBitVec.isLt
      simp only [C.Mem.locOf, hpl b s a hsb' ha', Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        decide_true]
    · rw [hm.constraints] at hc; cases hc

end TrackerTheorems.Image
