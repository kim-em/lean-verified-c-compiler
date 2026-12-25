/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Theorems

/-!
# The pinned startup memory has a consistent placement (issue #733)

An initial state of `ImageStart units S L` is undefined behaviour from
startup (`.wrong`, when a static initialiser is undefined,
`C.StartupOK`), or starts the linked source `S` it is given at
`pin units S L m`: a startup memory `m` of `S` that matches the image
(`C.InitMem`, `ImageMem`), with the image's placement of its blocks
recorded (`pins`). The statements give it `S := srcAt T units foreign`,
the source the link resolves, and so does this file. A proof of the safety premise of the
safe-program corollary (`compile_safe`) that reasons about placement
needs this memory to have a consistent placement (`C.Mem.Consistent`).
Without one, the source's rules that ask for a consistent placement
fail: an allocation of an automatic object, for example, is then
undefined. Both theorems hold only under the corollary's own premises:
the compiler `Compile.compileObj`, the target x86-64 Linux, and the link
hypotheses (`LinkedFrom`, `C.Linked.WF`, the loader assumption
`Open.LinkLoaded`). Under them, `pin_placed` takes, in addition, a
startup memory `m` that matches the image (`C.InitMem`, `ImageMem`)
and gives a placement consistent with `pin`'s memory of it and bounded
(`C.Mem.Bounded`: every block below `Mem.addrBound`), and
`pin_consistent` the consistency alone; and for
every initial state that `ImageStart` admits, `imageStart_consistent`
gives the disjunction: `.wrong`, or `.wait [] m'` with `m'` placed
consistently. Neither is a fact about `ImageStart` alone.
-/

-- The chain is generic in the schedule: no proof here may unfold it.
attribute [local irreducible] VerifiedCC.Compile.Opt.schedule

namespace VerifiedCC.Main

variable {prof : VerifiedCC.Target.Link.Profile}

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.IR VerifiedCC.Backend

/-- A startup memory of the units' shape (`Bridge.StartMem`) under a
well-formed layout whose profile's address bound is within the C
memory's (`FL.prof.addrBound ≤ C.Mem.addrBound`) is placed consistently: each block at its symbol's
address in the layout. This is `Bridge.startMem_inv`'s placement part,
and needs no data image. -/
theorem _root_.VerifiedCC.Bridge.StartMem.consistent {gs : List IR.Cfg.Unit} {FL : Bridge.FlatLayout}
    {m : C.Mem} (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ C.Mem.addrBound) (hm : Bridge.StartMem gs FL m) :
    C.Mem.Consistent m (fun b => (Bridge.startTa gs FL b).getD 0) := by
  have addr : ∀ b blk, m.blocks b = some blk → ∃ s a, Bridge.symAt gs b = some s ∧
      Bridge.StartBlock gs FL s blk ∧ FL.symAddr s = some a ∧ Bridge.startTa gs FL b = some a := by
    intro b blk hb
    obtain ⟨s, hs, hS⟩ := Bridge.symAt_of_block hm hb
    have hmem : s ∈ IR.Cfg.syms gs := by
      obtain ⟨hb', e⟩ := List.getElem?_eq_some_iff.1 hs; exact e ▸ List.getElem_mem hb'
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hwf.symAddr s blk.size hS.size hmem)
    exact ⟨s, a, hs, hS, ha, by rw [Bridge.startTa_eq hs, ha]⟩
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨s, a, -, hS, ha, hta⟩ := addr b blk hb
    obtain ⟨hpos, hlt, -⟩ := hwf.sym s blk.size a hS.size ha
    simp only [hta, Option.getD_some]
    refine C.Block.placed_of_le (hS.align a ha) hpos (Nat.le_trans hlt hab) fun a' h' => ?_
    have := hS.revealed a' h'; rw [ha] at this; cases this; rfl
  · obtain ⟨s, a, hs, hS, ha, hta⟩ := addr b blk hb
    obtain ⟨s', a', hs', hS', ha', hta'⟩ := addr b' blk' hb'
    have hss : s ≠ s' := fun e => hne (Bridge.symAt_inj hs (e ▸ hs'))
    have := hwf.disjoint s blk.size s' blk'.size a a' hS.size hS'.size hss ha ha'
    simp only [hta, hta', Option.getD_some]
    unfold Bridge.Meets at this; omega
  · obtain ⟨b, a, rfl, hta, hlt⟩ := hm.constraints c hc
    simp [C.Mem.locOf, hta, Nat.mod_eq_of_lt hlt]

/-- The same placement is below the address-space bound
(`C.Mem.Bounded`), given the same agreement of the bounds: each block ends
at or below `C.Mem.addrBound` (`2 ^ 47`). -/
theorem _root_.VerifiedCC.Bridge.StartMem.bounded {gs : List IR.Cfg.Unit} {FL : Bridge.FlatLayout}
    {m : C.Mem} (hwf : FL.WF gs) (hab : FL.prof.addrBound ≤ C.Mem.addrBound) (hm : Bridge.StartMem gs FL m) :
    C.Mem.Bounded m (fun b => (Bridge.startTa gs FL b).getD 0) := by
  intro b blk hb
  obtain ⟨s, hs, hS⟩ := Bridge.symAt_of_block hm hb
  have hmem : s ∈ IR.Cfg.syms gs := by
    obtain ⟨hb', e⟩ := List.getElem?_eq_some_iff.1 hs; exact e ▸ List.getElem_mem hb'
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hwf.symAddr s blk.size hS.size hmem)
  obtain ⟨-, hlt, -⟩ := hwf.sym s blk.size a hS.size ha
  simp only [Bridge.startTa_eq hs, ha, Option.getD_some]
  exact Nat.le_trans hlt hab

/-- **The pinned startup memory has a consistent placement below the
address-space bound** (`C.Mem.Bounded`), under `pin_consistent`'s
premises: the same placement, each block at its label's address in the
link, which is below `2 ^ 47`. -/
theorem pin_placed {units : List (Opts × Ast.Program)} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack}
    {s₀ : MachineState} {m : C.Mem}
    (hL : LinkedFrom compileObj units bases commons foreign envRet L prof) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hm : C.InitMem (srcAt .x86_64_linux units foreign) m) (hi : ImageMem units (srcAt .x86_64_linux units foreign) L s₀ m) :
    ∃ pl, C.Mem.Consistent (pin units (srcAt .x86_64_linux units foreign) L m) pl ∧
      C.Mem.Bounded (pin units (srcAt .x86_64_linux units foreign) L m) pl := by
  obtain ⟨objs, hc, hb, hbsa, hf, hl⟩ := linkedFromObj_of hL
  have hbs := fun i o b h1 h2 => (hbsa i o b h1 h2).1
  have hal : BasesAligned objs bases := fun i o b h1 h2 => (hbsa i o b h1 h2).2
  obtain ⟨lcs, hp⟩ := pipeline_of_compile hc
  have he := (emit_of_pipeline hp).1
  have hlen := (emit_of_pipeline hp).2
  have hos := OneStrong.oneStrong_of_link hp hb hl
  have hI := iface_lower units foreign lcs objs hp hwf
  have hlo := linkOut_of_pipeline hp hf hl
  have hga := Proof.Emit.globalAlign_of he hlen hb hbs hal hlo hld hI (commEnv_lower hp hos hwf)
  have hWF := layout_wf hp hb hbs hlo hld (Proof.Emit.layoutGaps_of he hlen hb hbs hf hlo hld hI (commEnv_lower hp hos hwf) hga (vols_in hp hb hbs hf hl hwf hld hos))
  have hlw : (units.map (·.2)).mapM lower = .ok lcs := by rw [List.mapM_map]; exact hp.1
  -- A revealed address is the layout's: every startup block's symbol (a
  -- symbol or a string literal, `C.Linked.statics`) has a layout address,
  -- which is its label's address in the link.
  have hrev : ∀ b s blk a, (srcAt .x86_64_linux units foreign).statics[b]? = some s → m.blocks b = some blk →
      blk.addr = some a → (X64.Emit.layout L objs st (ifaceAt .x86_64_linux units foreign)).symAddr s = some a := by
    intro b s blk a hbs' hblk ha
    have hmem : s ∈ IR.Cfg.syms (middles (units.map (·.1)) lcs) := by rw [syms_at hlw]; exact List.mem_of_getElem? hbs'
    obtain ⟨n, hn⟩ : ∃ n, (s, n) ∈ Bridge.symsOf (middles (units.map (·.1)) lcs) := by
      cases hsy : (srcAt .x86_64_linux units foreign).syms[b]? with
      | some s' =>
        rw [Proof.Lower.statics_getElem?_syms hsy] at hbs'; cases hbs'
        obtain ⟨blk', -, hib, -⟩ := hm.blocks b s hsy
        exact ⟨_, startSize_at hlw hwf s (List.mem_of_getElem? hsy) blk' hib⟩
      | none =>
        rw [Proof.Lower.statics_lit hsy] at hbs'
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hbs'
        exact ⟨_, lit_symsOf_at hlw (List.mem_of_getElem? hx)⟩
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (hWF.symAddr s n hn hmem)
    obtain ⟨l', hl', hla'⟩ := symAddr_label hp ha'
    obtain ⟨l, hl0, hla⟩ := hi.2.1 b s blk a hbs' hblk ha
    rw [hl0] at hl'; cases hl'
    rw [hla] at hla'; cases hla'
    exact ha'
  have hnext : m.next = (srcAt .x86_64_linux units foreign).statics.length := hi.1
  have hsm := startMem_of hlw hwf (funcSymsUnique_at hp hwf) hga hm hnext hrev
    (vols_correspond hp hb hbs hf hl hwf hld hos hm (volsCovered hwf)) (vols_cover hp hwf hm)
  exact ⟨_, Bridge.StartMem.consistent hWF (Nat.le_refl _) (startMem_pin hp hWF hsm),
    Bridge.StartMem.bounded hWF (Nat.le_refl _) (startMem_pin hp hWF hsm)⟩

/-- **The pinned startup memory has a consistent placement** (issue
#733). Under the premises of the main theorems for the compiler
`Compile.compileObj` at x86-64 Linux (`LinkedFrom`, `C.Linked.WF`, the
loader assumption `Open.LinkLoaded`), every startup memory `m` that
matches the image (`C.InitMem`, `ImageMem`) has a placement consistent
with `pin units (srcAt .x86_64_linux units foreign) L m`, the memory of `ImageStart`'s
defined initial states (those with `C.StartupOK`): each block at its
label's address in the link. This holds for the revealed blocks and for
the unrevealed ones alike (the internal statics, functions and string
literals that the environment cannot reach at startup, `C.ExportReach`;
a literal passed to `puts`, say, becomes reachable later).

The lemma is stated for `compileObj` and not for an arbitrary
`Compiler` because the link premises do not establish that the extents
of the units' own source blocks are pairwise disjoint: of the object
extents, `declsFit` and `objsFit` check the foreign objects' only
(`declsFit` also checks the foreign functions, and that every label our
pieces mention resolves). A compiler that put two ordinary internal
statics at one address would link, and the pins would then be
inconsistent. For `compileObj`, a source block's size is its lowered
symbol's (`startSize_at` for a symbol's block, `lit_symsOf_at` for a string
literal's), emission gives the symbol its label and its place in its
section, the placed link gives the label its address, and the layout
gives the extents (`layout_wf`): distinct symbols at disjoint, aligned,
positive addresses below `2 ^ 47`. -/
theorem pin_consistent {units : List (Opts × Ast.Program)} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack}
    {s₀ : MachineState} {m : C.Mem}
    (hL : LinkedFrom compileObj units bases commons foreign envRet L prof) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hm : C.InitMem (srcAt .x86_64_linux units foreign) m) (hi : ImageMem units (srcAt .x86_64_linux units foreign) L s₀ m) :
    ∃ pl, C.Mem.Consistent (pin units (srcAt .x86_64_linux units foreign) L m) pl :=
  (pin_placed hL hwf hld hm hi).imp fun _ h => h.1

/-- **Every initial state of `ImageStart` is undefined behaviour from
startup or has a consistent placement**, under the premises of the main
theorems for `Compile.compileObj` at x86-64 Linux (`pin_consistent`). -/
theorem imageStart_consistent {units : List (Opts × Ast.Program)} {bases : List (List Nat)}
    {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
    {st : Link.Linked.Stack}
    {s₀ : MachineState} {c₀ : C.State × List C.Event}
    (hL : LinkedFrom compileObj units bases commons foreign envRet L prof) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hc : ImageStart units (srcAt .x86_64_linux units foreign) L s₀ c₀) :
    c₀.1 = .wrong ∨ ∃ m, c₀.1 = .wait [] m ∧ ∃ pl, C.Mem.Consistent m pl := by
  obtain ⟨-, -, m, hm, hi, ⟨-, h⟩ | ⟨-, h⟩⟩ := hc
  · exact .inr ⟨_, h, pin_consistent hL hwf hld hm hi⟩
  · exact .inl h

/-- `imageStart_consistent` combines with the corollary: `compile_safe`
is stated of `srcAt T units foreign`, the source this file's theorems
take, under the same premises. A safety argument for the
initial states of `ImageStart` may assume their disjunction: it still
has to rule out the `.wrong` starts (an undefined static initialiser),
and may use a consistent placement for the `.wait [] m` starts. -/
example (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState)
    (hL : LinkedFrom compileObj units bases commons foreign envRet L prof) (hwf : (srcAt .x86_64_linux units foreign).WF)
    (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hA : ∀ x, Open.footprint L st (ifaceAt .x86_64_linux units foreign) x → E.imageArea x)
    (hsafe : ∀ c₀, ImageStart units (srcAt .x86_64_linux units foreign) L s₀ c₀ →
      (c₀.1 = .wrong ∨ ∃ m, c₀.1 = .wait [] m ∧ ∃ pl, C.Mem.Consistent m pl) →
      Safe (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀) :
    ∃ c₀, ImageStart units (srcAt .x86_64_linux units foreign) L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceAt .x86_64_linux units foreign))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ bs ∧
          (bt.SameBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel (ifaceAt .x86_64_linux units foreign) L st) tt tr ∧ bs.HasPrefix tr) :=
  compile_safe prof E units bases commons foreign envRet L st s₀ hL hwf hld hA
    fun c₀ hc => hsafe c₀ hc (imageStart_consistent hL hwf hld hc)

end VerifiedCC.Main
