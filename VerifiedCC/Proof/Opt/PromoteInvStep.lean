/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteInv

/-!
# Slot promotion's invariant: the memory fields kept by a step (M3-c-2b)

docs/design/OPT.md, section 3.3 (M3). Of `Promote.Inv`
(`Proof/Opt/PromoteInv.lean`):

* `slot_inst` is kept by every step (`slot_inst_step`): a candidate's
  instance after a step is either one before it, whose block keeps its
  allocation's attributes (`Bridge.LiveOwner.OwnK`, which every step
  to a running or waiting state gives the memory, `step_ownK`;
  `Block.attrs`; after a terminal step there is no activation), or a
  block the step's
  `alloc` takes (`allocSlots_inst`: the slot's declared size, alignment
  and type, a writable object of the units', no loader mark), or a
  parameter candidate's that the step entering its function binds
  (`bind_inst`, `bindParams_inst`: the same attributes);
* `live_below` holds wherever `Bridge.LiveOwner.LO` does (`live_below_of_lo`),
  so in every reachable state (`LiveOwner.lo_star`).
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Bridge (frameAct memOf liveOf stkLive)
open VerifiedCC.Bridge.LiveOwner (OwnK)
open VerifiedCC.Proof.Opt.Priv (actsOf candSlots Running)

section
variable {gs : List Cfg.Unit} {E : EnvSpec}

/-- **A step keeps the memory's blocks below the old `next` and their
attributes** (`OwnK`, `Block.attrs`), unless it ends the execution. -/
theorem step_ownK {log : List Event} {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s') :
    ¬ Running s' ∨ OwnK (memOf s) (memOf s') := by
  open Bridge.LiveOwner in
  cases hs with
  | op _ _ hx => exact .inr (OwnK.instr hx)
  | vol _ _ hx => exact .inr (OwnK.vinstr hx)
  | atomVol _ _ hx => exact .inr (OwnK.avinstr hx)
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp hva _ =>
      obtain ⟨hk, hg⟩ := VerifiedCC.Bridge.LiveOwner.bindParams hbp
      exact .inr (hk.trans (VerifiedCC.Bridge.LiveOwner.vaEntry hva hg).1)
    | external _ _ _ _ _ _ _ hta _ hec hrs =>
      exact .inr (((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).trans (OwnK.ofEq rfl rfl))
    | placeRefused => exact .inl id
  | callMem hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      exact .inr ((OwnK.alloc_eq hal).trans (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1)
    | @external _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      exact .inr ((((((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).trans (OwnK.alloc_eq hal)).trans
        (OwnK.ofGrow (Bridge.reveal_grow hrv))).trans
        (OwnK.update (blk' := { blkT with shared := true }) hbt rfl)).trans (OwnK.ofGrow (Bridge.Grow.pushView _)))
    | _ => exact .inl id
  | endFull => exact .inr (OwnK.freeAll _ _)
  | alloc hal => exact .inr (VerifiedCC.Bridge.LiveOwner.allocSlots hal).1
  | free => exact .inr (OwnK.freeAll _ _)
  | dynAlloc => exact .inr (OwnK.alloc _ _ _ _ _ _)
  | alloca => exact .inr (OwnK.alloc _ _ _ _ _ _)
  | jump => exact .inr (OwnK.refl _)
  | branch => exact .inr (OwnK.refl _)
  | retInternal => exact .inr (OwnK.freeAll _ _)
  | retOut _ _ hta hec hrs =>
    exact .inr ((((OwnK.retPrep hta).trans (OwnK.freeAll _ _)).trans
      (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans (Bridge.revealShared_grow hrs)))).trans (OwnK.ofEq rfl rfl))
  | extRet hops hor => exact .inr (((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).trans (OwnK.ofEq rfl rfl))
  | callIn _ _ hops hoa hbp _ =>
    exact .inr (((OwnK.envOps hops).trans (OwnK.ofAbiList hoa)).trans (VerifiedCC.Bridge.LiveOwner.bindParams hbp).1)
  | envIdle => exact .inr (OwnK.refl _)
  | envStep hops => exact .inr (OwnK.envOps hops)
  | _ => exact .inl id

end

/-- `SlotInst` through a memory relation keeping the block (`OwnK`), for
an activation of the same function and unit. -/
theorem SlotInst.ownK {m m' : Mem} {a a' : Cfg.Act} {s : SlotId} {b : BlockId} (hk : OwnK m m') (hb : b < m.next)
    (hfn : a.fn = a'.fn) (hu : a.unit = a'.unit) (h : SlotInst m a s b) : SlotInst m' a' s b := by
  obtain ⟨d, blk, hd, hblk, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨blk', hblk', ha⟩ := hk.kept b blk hb hblk
  simp only [C.Block.attrs, Prod.mk.injEq] at ha
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ha
  refine ⟨d, blk', hfn ▸ hd, hblk', e1.trans h1, e2.trans h2, ?_, e4.trans h4, e5.trans h5, e6.trans h6⟩
  rw [e3, h3, hfn, hu]

/-- **An allocation of slots gives each a block with its allocation's
attributes**, for a block at or above the old `next`, given that the
incoming slots map below it. -/
theorem allocSlots_inst {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs)
    (hσ : ∀ s bb, σ s = some bb → bb < m.next) :
    ∀ s bb, σ' s = some bb → m.next ≤ bb → ∃ d blk, f.slotDecl s = some d ∧ m'.blocks bb = some blk ∧
      blk.size = d.size ∧ blk.align = d.align ∧ blk.ty = f.tables.declTy u d.type ∧ blk.kind = .object true ∧
      blk.owner = .unit ∧ blk.loaderData = none := by
  induction h with
  | nil => exact fun s bb h hle => absurd (hσ s bb h) (Nat.not_lt.mpr hle)
  | @cons σ m s ss d σ' m' bs hd _ hrest ih =>
    intro s' bb hs' hle
    have hσ₁ : ∀ s₀ bb, setSlot σ s (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).2
        s₀ = some bb → bb < (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).1.next := by
      intro s₀ bb₀ h₀
      rcases Priv.setSlot_some h₀ with ⟨-, rfl⟩ | ⟨-, h₀⟩
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hσ s₀ bb₀ h₀)
    by_cases hlt : (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).1.next ≤ bb
    · exact ih hσ₁ s' bb hs' hlt
    · have hn1 : (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).1.next =
          m.next + 1 := rfl
      have hbb : bb = m.next := by
        rw [hn1] at hlt
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt)) hle
      subst hbb
      rcases (Priv.allocSlots_slots hrest).2.1 s' _ hs' with h₁ | ⟨h₁, -⟩
      · rcases Priv.setSlot_some h₁ with ⟨rfl, -⟩ | ⟨-, h₁⟩
        · obtain ⟨hk, -⟩ := VerifiedCC.Bridge.LiveOwner.allocSlots hrest
          have hnew : ∃ nb, (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit
              d.regLike).1.blocks m.next = some nb ∧ nb.size = d.size ∧ nb.align = d.align ∧
              nb.ty = f.tables.declTy u d.type ∧ nb.kind = .object true ∧ nb.owner = .unit ∧ nb.loaderData = none :=
            ⟨{ size := d.size, align := d.align, contents := fun _ => .undef, alive := true, addr := none,
                exposed := false, born := m.clock, died := none, kind := .object true, owner := .unit,
                ty := f.tables.declTy u d.type, eff := fun _ => none, regLike := d.regLike },
              by simp [Mem.alloc, Mem.update], rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨nb, hnb, n1, n2, n3, n4, n5, n6⟩ := hnew
          obtain ⟨blk', hblk', ha⟩ := hk.kept m.next nb (by rw [hn1]; exact Nat.lt_succ_self _) hnb
          simp only [C.Block.attrs, Prod.mk.injEq] at ha
          obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ha
          exact ⟨d, blk', hd, hblk', e1.trans n1, e2.trans n2, e3.trans n3, e4.trans n4, e5.trans n5, e6.trans n6⟩
        · exact absurd (hσ s' _ h₁) (Nat.lt_irrefl _)
      · rw [hn1] at h₁; exact absurd h₁ (Nat.not_succ_le_self _)

/-- **A binding gives each bound slot a block with its allocation's
attributes** (as `allocSlots_inst`), for a block at or above the old
`next`, given that the incoming slots map below it. -/
theorem bindParams_inst {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) (hσ : ∀ s bb, σ s = some bb → bb < m.next) :
    ∀ s bb, σ' s = some bb → m.next ≤ bb → ∃ d blk, f.slotDecl s = some d ∧ m'.blocks bb = some blk ∧
      blk.size = d.size ∧ blk.align = d.align ∧ blk.ty = f.tables.declTy u d.type ∧ blk.kind = .object true ∧
      blk.owner = .unit ∧ blk.loaderData = none := by
  induction h with
  | nil => exact fun s bb h hle => absurd (hσ s bb h) (Nat.not_lt.mpr hle)
  | @cons σ m s t ps v vs d m₂ σ' m' bs hd _ hI hrest ih =>
    intro s' bb hs' hle
    have hn₂ := (OwnK.initialise hI).next
    have hn1 : (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).1.next =
        m.next + 1 := rfl
    rw [hn1] at hn₂
    have hσ₁ : ∀ s₀ bb, setSlot σ s (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2
        s₀ = some bb → bb < m₂.next := by
      intro s₀ bb₀ h₀
      rcases Priv.setSlot_some h₀ with ⟨-, rfl⟩ | ⟨-, h₀⟩
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn₂
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (hσ s₀ bb₀ h₀)) hn₂
    by_cases hlt : m₂.next ≤ bb
    · exact ih hσ₁ s' bb hs' hlt
    · rcases (Priv.bindParams_slots hrest).2 s' _ hs' with h₁ | ⟨-, h₁, -⟩
      · rcases Priv.setSlot_some h₁ with ⟨rfl, rfl⟩ | ⟨-, h₁⟩
        · have hnew : ∃ nb, (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit
              false).1.blocks m.next = some nb ∧ nb.size = d.size ∧ nb.align = d.align ∧
              nb.ty = f.tables.declTy u d.type ∧ nb.kind = .object true ∧ nb.owner = .unit ∧ nb.loaderData = none :=
            ⟨{ size := d.size, align := d.align, contents := fun _ => .undef, alive := true, addr := none,
                exposed := false, born := m.clock, died := none, kind := .object true, owner := .unit,
                ty := f.tables.declTy u d.type, eff := fun _ => none, regLike := false },
              by simp [Mem.alloc, Mem.update], rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨nb, hnb, n1, n2, n3, n4, n5, n6⟩ := hnew
          have hk := (OwnK.initialise hI).trans (VerifiedCC.Bridge.LiveOwner.bindParams hrest).1
          obtain ⟨blk', hblk', ha⟩ := hk.kept m.next nb (by rw [hn1]; exact Nat.lt_succ_self _) hnb
          simp only [C.Block.attrs, Prod.mk.injEq] at ha
          obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ha
          exact ⟨d, blk', hd, hblk', e1.trans n1, e2.trans n2, e3.trans n3, e4.trans n4, e5.trans n5, e6.trans n6⟩
        · exact absurd (hσ s' _ h₁) (Nat.not_lt.mpr hle)
      · exact absurd h₁ hlt

section
variable {gs : List Cfg.Unit} {E : EnvSpec} {n₀ : Nat}

/-- A slot instance of an activation of a state with `Priv.Inv` is below
its `next`. -/
theorem slot_below {S : Cfg.State} (hP : Priv.Inv n₀ S) {a : Cfg.Act} (ha : a ∈ actsOf S) {s : SlotId}
    {b : BlockId} (hs : a.slots s = some b) : b < (memOf S).next :=
  Nat.lt_of_not_le fun hle => (hP.fresh b (hP.slots a ha s b hs) hle).2 a ha |>.slots s hs

/-- **A parameter's new instance has its allocation's attributes**: the
step entering its function binds it (`bindParams_inst`), and a variadic
entry keeps the block (`OwnK`). -/
theorem bind_inst {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hP : Priv.Inv n₀ s) (hE : Priv.Enters s s') {a' : Cfg.Act}
    (ha' : a' ∈ actsOf s') {sl : SlotId} {b : BlockId} (hb : a'.slots sl = some b) (hle : (memOf s).next ≤ b) :
    SlotInst (memOf s') a' sl b := by
  obtain ⟨body, term, a₁, stk, m', rfl, hE⟩ := hE
  rcases hE with ⟨dst, g, sig, args, body₀, term₀, a₀, stk₀, m₀, rfl, hstk⟩ |
    ⟨dst, g, sig, n, al, args, bt, body₀, term₀, a₀, stk₀, m₀, rfl, hstk⟩ | ⟨stk₀, m₀, ev, rfl, hstk⟩
  · have hoth : a' = a₁ := by
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rfl
      · subst hstk
        simp only [List.map_cons, List.mem_cons] at ha'
        rcases ha' with rfl | ha'
        · exact absurd (slot_below hP (S := .run _ _ a' stk₀ m₀) List.mem_cons_self hb) (Nat.not_lt.mpr hle)
        · exact absurd (slot_below hP (S := .run _ _ a₀ stk₀ m₀) (List.mem_cons_of_mem _ ha') hb)
            (Nat.not_lt.mpr hle)
    subst hoth
    cases hs with
    | call hcs =>
      cases hcs with
      | internal _ _ _ _ _ _ _ _ _ hbp hva _ =>
        obtain ⟨d, blk, hd, hblk, h1, h2, h3, h4, h5, h6⟩ :=
          bindParams_inst hbp (fun _ _ h => by cases h) sl b hb hle
        have hk := (VerifiedCC.Bridge.LiveOwner.vaEntry hva (VerifiedCC.Bridge.LiveOwner.bindParams hbp).2).1
        have hlt : b < _ := (Priv.bindParams_slots hbp).2 sl b hb |>.elim (fun h => by cases h) (·.2.2)
        obtain ⟨blk', hblk', ha⟩ := hk.kept b blk hlt hblk
        simp only [C.Block.attrs, Prod.mk.injEq] at ha
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ha
        exact ⟨d, blk', hd, hblk', e1.trans h1, e2.trans h2, e3.trans h3, e4.trans h4, e5.trans h5, e6.trans h6⟩
    | op hcl => exact absurd hcl (by simp [VerifiedCC.IR.Cfg.isCall])
    | vol hv => simp [VerifiedCC.IR.Cfg.isVol] at hv
    | atomVol hv => simp [Instr.isAtomic] at hv
  · have hoth : a' = a₁ := by
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rfl
      · subst hstk
        simp only [List.map_cons, List.mem_cons] at ha'
        rcases ha' with rfl | ha'
        · exact absurd (slot_below hP (S := .run _ _ a₀ stk₀ m₀) List.mem_cons_self hb) (Nat.not_lt.mpr hle)
        · exact absurd (slot_below hP (S := .run _ _ a₀ stk₀ m₀) (List.mem_cons_of_mem _ ha') hb)
            (Nat.not_lt.mpr hle)
    subst hoth
    cases hs with
    | callMem hcs =>
      cases hcs with
      | internal _ _ _ _ _ _ _ _ _ _ _ _ hbp _ =>
        have hle' := (Priv.bindParams_slots hbp).2 sl b hb |>.elim (fun h => by cases h) (·.2.1)
        exact bindParams_inst hbp (fun _ _ h => by cases h) sl b hb hle'
  · have hoth : a' = a₁ := by
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · rfl
      · subst hstk
        rw [Priv.frameAct_recordEv] at ha'
        exact absurd (slot_below hP (S := .wait stk₀ m₀) ha' hb) (Nat.not_lt.mpr hle)
    subst hoth
    cases hs with
    | callIn _ _ hops hoa hbp _ _ =>
      have hle' := (Priv.bindParams_slots hbp).2 sl b hb |>.elim (fun h => by cases h) (·.2.1)
      exact bindParams_inst hbp (fun _ _ h => by cases h) sl b hb hle'
    | extRet =>
      have := congrArg List.length hstk
      simp [Priv.length_recordEv'] at this

/-- **A step keeps `slot_inst`.** -/
theorem slot_inst_step {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hP : Priv.Inv n₀ s)
    (hI : ∀ a ∈ actsOf s, ∀ sl ∈ candSlots a.fn, ∀ b, a.slots sl = some b → SlotInst (memOf s) a sl b) :
    ∀ a' ∈ actsOf s', ∀ sl ∈ candSlots a'.fn, ∀ b, a'.slots sl = some b → SlotInst (memOf s') a' sl b := by
  intro a' ha' sl hc b hb
  rcases step_ownK hs with hr | hk
  · rw [(Priv.term_of_not_running hr).1] at ha'; cases ha'
  rcases Priv.slots_step hs ha' hb with ⟨a, ha, hfn, hsl, hu⟩ | ⟨hle, hal⟩
  · exact (hI a ha sl (hfn ▸ hc) b hsl).ownK hk (slot_below hP ha hsl) hfn hu
  · rcases hal hc with ⟨ss, body, term, a, stk, m, rfl⟩ | hE
    · cases hs with
      | alloc hal' =>
        simp only [actsOf, List.mem_cons] at ha'
        rcases ha' with rfl | ha'
        · obtain ⟨d, blk, hd, hblk, h1⟩ := allocSlots_inst hal'
            (fun s bb h => slot_below hP (S := .run (.alloc ss :: body) term a stk m) List.mem_cons_self h) sl b hb hle
          exact ⟨d, blk, hd, hblk, h1⟩
        · have ha₀ : a' ∈ actsOf (.run (.alloc ss :: body) term a stk m) := List.mem_cons_of_mem _ ha'
          exact (hI a' ha₀ sl hc b hb).ownK hk (slot_below hP ha₀ hb) rfl rfl
      | allocUB => cases ha'
    · exact bind_inst hs hP hE ha' hb hle

/-- **`live_below` from the live instances' invariant** (`LO`). -/
theorem live_below_of_lo {S : Cfg.State} (h : Bridge.LiveOwner.LO S) :
    ∀ a ∈ actsOf S, ∀ b ∈ a.live, b < (memOf S).next := by
  intro a ha b hb
  refine (h b ?_).1
  cases S with
  | run body term a₀ stk m =>
    simp only [actsOf, List.mem_cons, List.mem_map] at ha
    simp only [liveOf, List.mem_append]
    rcases ha with rfl | ⟨fr, hfr, rfl⟩
    · exact .inl hb
    · exact .inr (List.mem_flatMap.mpr ⟨fr, hfr, hb⟩)
  | wait stk m =>
    simp only [actsOf, List.mem_map] at ha
    obtain ⟨fr, hfr, rfl⟩ := ha
    exact List.mem_flatMap.mpr ⟨fr, hfr, hb⟩
  | _ => cases ha

end

end VerifiedCC.Proof.Opt.Promote
