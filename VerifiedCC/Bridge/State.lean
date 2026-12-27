/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.VaArgSim
import VerifiedCC.IR.Cfg.Lts

/-!
# The memory bridge: the state relation

The flat states (`Cfg.flatLTS`) and the block states (`Cfg.ltsWith
IR.instrSem`: `Cfg.lts`, IR/Cfg/Lts.lean) are related by `StateRel`, for target
addresses `ta` of the blocks:

* the memories by `MemInv` (each live object's bytes are at its target
  address);
* every symbol's block is at the symbol's address (`SymRel`);
* activations by `ActRel`: same unit and function, related temporaries
  (`TempsRel`), each slot's current instance at the slot's address in the
  frame (`AddrRel`), each live instance an object of its slot's size;
* call stacks frame by frame (`StackRel`);
* **the stack and frame invariant** (`FrameInv`): no live object meets a
  reserved byte of the running activation or of a suspended one
  (`Avoids` the reserved bytes), no writable live object meets a
  read-only byte (`Avoids` the read-only bytes), and live blocks not yet
  revealed are in the memory the units own (`Covered`), so the
  environment's allocations avoid them.

`op_sim` is the simulation of an instruction other than a call or a
volatile access (a volatile access is `StepSlot`'s `opSim`'s, by
`vol_instr_sim`; a call is `StepCall`'s `callSim`'s), at the state level: a flat step of `.op i` is matched by the source's step, or
the source silently goes wrong.

`Correct` is the statement of `Bridge.correct` (COMPILER-ARCH.md 3.3),
with the premises the proof needs beyond `FL.WF` and `InitRel`:
function symbols are distinct across the units (`FuncSymsUnique`: the
environment calls in at an address, which the layout gives one symbol),
and an `alloc`
never names a slot whose current instance is live (`FreshAllocs`: the flat
machine places every instance of a slot at the same address; `Cfg.Ok`
does not ensure it, linearisation does).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

/-! ### Symbols, activations, call stacks -/

/-- A declared static slot's flat address is its frame offset's. -/
theorem FAct.slotAddr_decl {fa : FAct} {s : SlotId} {d : SlotDecl} (h : fa.fn.slotDecl s = some d) :
    fa.slotAddr s = slotAddrAt fa.fl fa.base s := by
  unfold Func.slotDecl at h
  have h2 : d.id = s := by simpa using List.find?_some h
  exact FAct.slotAddr_of_slots (List.any_eq_true.2 ⟨d, List.mem_of_find?_eq_some h, by simp [h2]⟩)

/-- Every symbol's block is at the symbol's address. -/
def SymRel (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) : Prop :=
  ∀ u, AddrRel ta m (Cfg.resolve gs u) fun g => FL.symAddr (Cfg.symOfRef u g)

/-- No block disappears and no dead block comes back to life. -/
def NoRevive (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ (blk'.alive = true → blk.alive = true)

theorem NoRevive.refl (m : Mem) : NoRevive m m := fun _ blk h => ⟨blk, h, id⟩

theorem NoRevive.trans {m₁ m₂ m₃ : Mem} (h₁ : NoRevive m₁ m₂) (h₂ : NoRevive m₂ m₃) : NoRevive m₁ m₃ := by
  intro b blk hb
  obtain ⟨blk₂, hb₂, r₂⟩ := h₁ b blk hb
  obtain ⟨blk₃, hb₃, r₃⟩ := h₂ b blk₂ hb₂
  exact ⟨blk₃, hb₃, fun h => r₂ (r₃ h)⟩

theorem NoRevive.ofKeeps {m m' : Mem} (h : Keeps m m') : NoRevive m m' := by
  intro b blk hb
  obtain ⟨blk', hb', -, -, e3, -⟩ := h.kept b blk hb
  exact ⟨blk', hb', fun hal => e3 ▸ hal⟩

theorem NoRevive.free (m : Mem) (b : BlockId) (blk : C.Block) : NoRevive m (m.free b blk) := by
  intro b' blk' hb'
  rw [free_blocks]
  by_cases e : b' = b
  · simp only [e, ↓reduceIte]; exact ⟨_, rfl, fun h => by cases h⟩
  · simp only [e, ↓reduceIte]; exact ⟨blk', hb', id⟩

theorem NoRevive.freeAll : ∀ (m : Mem) (bs : List BlockId), NoRevive m (m.freeAll bs)
  | m, [] => NoRevive.refl m
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · exact (NoRevive.free m b _).trans (NoRevive.freeAll _ bs)
    · exact NoRevive.freeAll m bs

/-- `b` is the register save area or the overflow area of a variadic
activation (`Cfg.Act.va`, varargs-defs 1a-ii). -/
def IsVaBlock (a : Cfg.Act) (b : BlockId) : Prop := ∃ vf, a.va = some vf ∧ (b = vf.reg ∨ b = vf.ovf)

/-- **The variadic areas of an activation** (varargs-defs 1a-ii): the
register save area `R` is a live object of `C.vaRegSaveSize` bytes at
the frame's offset `vaOff` (`Cfg.FAct.inVa`), the overflow area `O` a
live object of at most `argWindow` bytes at the frame base, the bottom of
the caller's outgoing area (`Cfg.FAct.inOut`, `VaOutAt`), and at least
the frame's `overflow_arg_area` offset (`VaFrame.ovfOff`); both are live
instances of the activation, and distinct. The function's variadic
offsets (`Func.va`) are the frame's (`VaEntry`), which the flat
`va_start` stores (`FAct.instr`, varargs-defs 1b-ii). -/
def VaAt (ta : TA) (m : Mem) (a : Cfg.Act) (fa : FAct) (vf : VaFrame) : Prop :=
  ∃ r blkR blkO, fa.fn.va = some (vf.gp, vf.fp, vf.ovfOff) ∧ fa.fl.vaOff = some r ∧
    m.blocks vf.reg = some blkR ∧ blkR.alive = true ∧ blkR.isObject = true ∧ blkR.size = vaRegSaveSize ∧
    ta vf.reg = some (fa.base - r) ∧
    m.blocks vf.ovf = some blkO ∧ blkO.alive = true ∧ blkO.isObject = true ∧
      (vf.ovfOff ≤ blkO.size ∧ blkO.size ≤ argWindow) ∧
    ta vf.ovf = some fa.base ∧ vf.reg ≠ vf.ovf ∧ vf.reg ∈ a.live ∧ vf.ovf ∈ a.live ∧
    (∀ s, a.slots s ≠ some vf.reg) ∧ (∀ s, a.slots s ≠ some vf.ovf)

/-- A source activation and a flat one. -/
structure ActRel (FL : FlatLayout) (ta : TA) (m : Mem) (a : Cfg.Act) (fa : FAct) : Prop where
  unit : fa.unit = a.unit
  fn : fa.fn = a.fn
  frame : FL.frame (Cfg.symOfRef a.unit a.fn.name) = some fa.fl ∧ fa.fl.WF FL.prof a.fn
  temps : TempsRel ta m a.temps fa.temps
  slots : AddrRel ta m a.slots fa.slotAddr
  /-- Each live instance is the current instance of a slot, a live object
  of the slot's size, or one of a variadic activation's areas. -/
  live : ∀ b ∈ a.live, (∃ s d blk, a.slots s = some b ∧ a.fn.slotDecl s = some d ∧ m.blocks b = some blk ∧
    blk.alive = true ∧ blk.isObject = true ∧ blk.size = d.size) ∨ IsVaBlock a b
  liveNodup : a.live.Nodup
  /-- A live current instance of a slot is one of the live instances: an
  instance leaves `a.live` only when it dies. -/
  slotLive : ∀ s b, a.slots s = some b → ∃ blk, m.blocks b = some blk ∧ (blk.alive = true → b ∈ a.live)
  /-- A variadic activation's areas (`VaAt`). -/
  va : ∀ vf, a.va = some vf → VaAt ta m a fa vf
  /-- A slot's live current instance (in `a.live`: `Cfg`'s `free` keeps
  the slot's mapping but drops its block from the list) is of the
  slot's declared type, in its function's tables and of its unit (`Cfg.AllocSlots`, `Cfg.BindParams`):
  the live frames' volatile bytes are those types' (`Cfg.FAct.volSlotB`;
  the third volatile flip). -/
  slotTy : ∀ b ∈ a.live, ∀ s d blk, a.slots s = some b → a.fn.slotDecl s = some d → m.blocks b = some blk →
    blk.ty = a.fn.tables.declTy a.unit d.type
  /-- A variadic activation's areas have no declared type (`IR.vaEntryMem`). -/
  vaTy : ∀ vf, a.va = some vf → ∀ b ∈ a.live, (b = vf.reg ∨ b = vf.ovf) → ∀ blk, m.blocks b = some blk →
    blk.ty = .untyped
  /-- No result object of a call whose result is returned in memory
(`Cfg.Act.tmps`; interim, as `StaticInst`, until Quake Q5 PR C2-low-3):
a return frees `Cfg.Act.retFrees`, the remaining cleanup list, alone
(`Cfg.Act.retAll_of_tmps`). -/
  tmps : a.tmps = []

/-- Each live instance of an activation is a live object. -/
theorem ActRel.live_obj {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct} (h : ActRel FL ta m a fa)
    {b : BlockId} (hb : b ∈ a.live) : ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true := by
  rcases h.live b hb with ⟨-, -, blk, -, -, h3, h4, h5, -⟩ | ⟨vf, hvf, hR | hO⟩
  · exact ⟨blk, h3, h4, h5⟩
  · subst hR
    obtain ⟨-, blkR, -, -, -, hR, hRa, hRo, -⟩ := h.va vf hvf
    exact ⟨blkR, hR, hRa, hRo⟩
  · subst hO
    obtain ⟨-, -, blkO, -, -, -, -, -, -, -, hO, hOa, hOo, -⟩ := h.va vf hvf
    exact ⟨blkO, hO, hOa, hOo⟩

/-- Call stacks, frame by frame. -/
inductive StackRel (FL : FlatLayout) (ta : TA) (m : Mem) : List Cfg.Frame → List FFrame → Prop
  | nil : StackRel FL ta m [] []
  | internal {dst body term a fa stk fstk} : ActRel FL ta m a fa → StackRel FL ta m stk fstk →
      StackRel FL ta m (.internal dst body term a :: stk) (.internal fa dst body term :: fstk)
  | pending {f args hist ret dst body term a fa stk fstk} : ActRel FL ta m a fa → StackRel FL ta m stk fstk →
      StackRel FL ta m (.pending f args hist ret dst body term a :: stk) (.pending fa dst (ret.map (·.ty)) f body term :: fstk)

/-- The memory the units own (`Owned`) or that lies in the stack: where
every live block whose address the source has not revealed lies
(`FrameInv.covered`). The environment may announce storage in the stack
outside the parts the units' calls in progress hold, which the
invariant tracks apart (`Inv.calls`, `StackOwn`). -/
def OwnedStk (gs : List Cfg.Unit) (FL : FlatLayout) (x : Nat) : Prop := Owned gs FL x ∨ (FL.stackLo ≤ x ∧ x < FL.top)

/-- The stack and frame invariant, for the reserved bytes `R` of the
current state. -/
structure FrameInv (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) (R : Nat → Bool) : Prop where
  reserved : Avoids ta m R fun _ => true
  readOnly : Avoids ta m (readOnlyB gs FL) wSel
  covered : Covered ta m (OwnedStk gs FL)
  /-- The layout's volatile bytes inside a live object are that object's
  volatile bytes (`VolAt`; volatile part (c), c-1c-ii-b). -/
  vol : VolAt ta m FL.volB
  /-- And every volatile bit of a live object is one of the layout's
  static volatile bytes, or a stack byte of a block that is no
  allocation of the environment (`VolCoverStk`; docs/design/ATOMICS.md,
  A5-1c-iii; the third volatile flip): with the stack's shape, one of
  the static or live frames' volatile bytes (`Bridge/FrameVol.lean`). -/
  cover : VolCoverStk FL ta m

/-- The frame invariant for fewer reserved bytes. -/
theorem FrameInv.mono_reserved {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {R R' : Nat → Bool}
    (h : FrameInv gs FL ta m R) (hR : ∀ x, R' x = true → R x = true) : FrameInv gs FL ta m R' := by
  refine ⟨fun b blk a i hb hal ho hs hta hi => ?_, h.readOnly, h.covered, h.vol, h.cover⟩
  cases h' : R' (a + i)
  · rfl
  · have := h.reserved b blk a i hb hal ho hs hta hi
    rw [hR _ h'] at this; cases this

/-- **The state relation.** -/
def StateRel (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) : FState → Cfg.State → Prop
  | .run fa body term fstk f, .run body' term' a stk m =>
      body = body' ∧ term = term' ∧ MemInv ta m f ∧ SymRel gs FL ta m ∧ ActRel FL ta m a fa ∧
        StackRel FL ta m stk fstk ∧ FrameInv gs FL ta m (accReserved FL fa fstk)
  | .wait fstk f _ _, .wait stk m =>
      MemInv ta m f ∧ SymRel gs FL ta m ∧ StackRel FL ta m stk fstk ∧ FrameInv gs FL ta m (envReserved FL fstk)
  | .halted, .halted => True
  | .trapped, .trapped => True
  | _, _ => False

/-! ### Monotonicity -/

theorem SymRel.ext {gs : List Cfg.Unit} {FL : FlatLayout} {ta ta' : TA} {m m' : Mem} (h : MemExt ta ta' m m')
    (hs : SymRel gs FL ta m) : SymRel gs FL ta' m' := fun u => (hs u).ext h

/-- An instruction's memory change keeps an activation's relation. -/
theorem Block.isObject_keeps {blk blk' : C.Block} (e : blk'.kind = blk.kind) (h : blk.isObject = true) :
    blk'.isObject = true := by
  unfold Block.isObject at h ⊢; rw [e]; exact h

theorem VaAt.keeps {ta : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct} {vf : VaFrame}
    (h : VaAt ta m a fa vf) (hk : Keeps m m') : VaAt ta m' a fa vf := by
  obtain ⟨r, blkR, blkO, hf, hr, hR, hRa, hRo, hRs, hRt, hO, hOa, hOo, hOs, hOt, hne, hRl, hOl, hRn, hOn⟩ := h
  obtain ⟨blkR', hR', e1, -, e3, e4, -, -⟩ := hk.kept _ _ hR
  obtain ⟨blkO', hO', f1, -, f3, f4, -, -⟩ := hk.kept _ _ hO
  exact ⟨r, blkR', blkO', hf, hr, hR', e3 ▸ hRa, Block.isObject_keeps e4 hRo, e1.trans hRs, hRt, hO', f3 ▸ hOa,
    Block.isObject_keeps f4 hOo, by rw [f1]; exact hOs, hOt, hne, hRl, hOl, hRn, hOn⟩

theorem ActRel.keeps {FL : FlatLayout} {ta : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (he : MemExt ta ta m m') (hk : Keeps m m') : ActRel FL ta m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by
    rcases h.live b hb with ⟨s, d, blk, hs, hd, hblk, hal, ho, hsz⟩ | hv
    · obtain ⟨blk', hb', e1, -, e3, e4, -, -⟩ := hk.kept b blk hblk
      exact .inl ⟨s, d, blk', hs, hd, hb', e3 ▸ hal, Block.isObject_keeps e4 ho, e1.trans hsz⟩
    · exact .inr hv
  liveNodup := h.liveNodup
  slotLive s b hs := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hs
    obtain ⟨blk₁, h₁, r⟩ := NoRevive.ofKeeps hk b blk hb
    exact ⟨blk₁, h₁, fun hal => hl (r hal)⟩
  va vf hv := (h.va vf hv).keeps hk
  slotTy b hl s d blk' hs hd hb' := by
    cases hb : m.blocks b with
    | none => rw [hk.gone b hb] at hb'; cases hb'
    | some blk => rw [hk.ty b blk blk' hb hb']; exact h.slotTy b hl s d blk hs hd hb
  vaTy vf hv b hl hr blk' hb' := by
    cases hb : m.blocks b with
    | none => rw [hk.gone b hb] at hb'; cases hb'
    | some blk => rw [hk.ty b blk blk' hb hb']; exact h.vaTy vf hv b hl hr blk hb
  tmps := h.tmps

theorem StackRel.keeps {FL : FlatLayout} {ta : TA} {m m' : Mem} (he : MemExt ta ta m m') (hk : Keeps m m') :
    ∀ {stk fstk}, StackRel FL ta m stk fstk → StackRel FL ta m' stk fstk
  | _, _, .nil => .nil
  | _, _, .internal ha hs => .internal (ha.keeps he hk) (StackRel.keeps he hk hs)
  | _, _, .pending ha hs => .pending (ha.keeps he hk) (StackRel.keeps he hk hs)

theorem Covered.keeps {O : Nat → Prop} {ta : TA} {m m' : Mem} (hc : Covered ta m O) (hk : Keeps m m') :
    Covered ta m' O := by
  intro b blk' a hb' hal hn hta i hi
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk₁, h₁, e1, -, e3, -, -, e6⟩ := hk.kept b blk hb
    rw [hb'] at h₁; cases h₁
    exact hc b blk a hb (e3 ▸ hal) (e6 hn) hta i (e1 ▸ hi)

theorem FrameInv.keeps {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m m' : Mem} {R : Nat → Bool}
    (h : FrameInv gs FL ta m R) (hk : Keeps m m') : FrameInv gs FL ta m' R :=
  ⟨h.reserved.keeps hk fun _ _ => rfl, h.readOnly.keeps hk fun _ _ => rfl, h.covered.keeps hk,
    VolAt.keeps h.vol hk fun _ _ => rfl, VolCoverStk.keeps h.cover hk fun _ _ => rfl⟩

/-! ### Instructions other than calls -/

theorem ActRel.addrSym {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (hs : SymRel gs FL ta m) : AddrRel ta m (a.ctx gs).sym (fa.symAddr FL) := by
  have e : fa.symAddr FL = fun g => FL.symAddr (Cfg.symOfRef a.unit g) := by
    funext g; simp only [FAct.symAddr, h.unit]
  rw [e]; exact hs a.unit

/-- What `va_start` reads of an activation (`VaTgts`), from `VaAt`. -/
theorem ActRel.vaTgts {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) : VaTgts ta m (a.ctx gs) fa := by
  intro vf hvf
  obtain ⟨r, blkR, blkO, hf, hr, hR, -, -, -, hRt, hO, -, -, hOs, hOt, -⟩ := h.va vf hvf
  exact ⟨r, hf, hr, ⟨blkO, fa.base, hO, hOt, hOs.1, rfl⟩, ⟨blkR, fa.base - r, hR, hRt, Nat.zero_le _, rfl⟩⟩

/-- **Instructions other than calls**, at the state level: a flat step of
`.op i` is matched by the source's step to a related state, or the source
silently goes wrong. -/
theorem op_sim {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} (E : EnvSpec) {fa : FAct} {i : Instr}
    {body : List Inst} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act} {stk : List Cfg.Frame}
    {m : Mem} {l : Option Event} {fs' : FState} {log : List Event}
    (hr : StateRel gs FL ta (.run fa (.op i :: body) term fstk f) (.run (.op i :: body) term a stk m))
    (hW : Avoids ta m (fun x => !writableB gs FL fa.heap x) wSel)
    (hWs : ∀ s b blk x, (a.ctx gs).slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → (!writableB gs FL fa.heap (x + i)) = false)
    (hVs : ∀ s b blk x, (a.ctx gs).slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → FL.volB (x + i) = false)
    (hVA : VolAt ta m (volAllB FL fa fstk)) (hflt : FL.prof.flt.OK)
    (hi : isCall i = false) (hv : isVol i = false) (hna : ∀ ev ρ' m', ¬ AtomVolInstrStep (a.ctx gs) a.temps i m ev ρ' m')
    (hstep : FStep gs FL (.run fa (.op i :: body) term fstk f) l fs') :
    Sem.SilentBad (Cfg.lts gs E) (.run (.op i :: body) term a stk m, log) ∨
      (l = none ∧ ∃ s', Step instrSem gs E log (.run (.op i :: body) term a stk m) none s' ∧
        StateRel gs FL ta fs' s') := by
  obtain ⟨-, -, hI, hsr, ha, hst, hfi⟩ := hr
  have hsym := ha.addrSym hsr
  have hslot : AddrRel ta m (a.ctx gs).slot fa.slotAddr := ha.slots
  have hρ : TempsRel ta m a.temps fa.temps := ha.temps
  have bad : (¬ ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m') →
      Sem.SilentBad (Cfg.lts gs E) (.run (.op i :: body) term a stk m, log) :=
    fun hex => ⟨(.wrong, log ++ []), Sem.Star.single (l := none) ⟨Step.opUB (R := instrSem) hi hv hex (fun ⟨_, _, _, _, h⟩ => hna _ _ _ h), rfl⟩,
      Or.inl trivial⟩
  have placed : ∀ {M}, i.isVaArg = true → C.Mem.RevealMore m M →
      (¬ ∃ ρ' m', InstrStep (a.ctx gs) a.temps i M ρ' m') →
      Sem.SilentBad (Cfg.lts gs E) (.run (.op i :: body) term a stk m, log) :=
    fun hva hrm hno => ⟨(.wrong, log ++ []),
      Sem.Star.single (l := none) ⟨Step.vaArgPlacedUB (R := instrSem) hva hrm hno, rfl⟩, Or.inl trivial⟩
  cases hstep with
  | instr hf =>
    rename_i temps f'
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      rcases instr_sim_rsv hI hsym hslot hρ hfi.reserved hfi.vol hVA hW hWs hVs ha.vaTgts hflt hs₁ with
        ⟨ρ', m', temps₂, f₂, heq, hs, hI', hext, hk, hρ'⟩ | ⟨hva, M, hrm, hno⟩
      rotate_left
      · exact .inl (placed hva hrm hno)
      rw [hf] at heq; cases heq
      have h0 := ha.keeps hext hk
      refine .inr ⟨rfl, _, Step.op (R := instrSem) hi hv hs, rfl, rfl, hI', hsr.ext hext,
        ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup, h0.slotLive, h0.va, h0.slotTy, h0.vaTy, h0.tmps⟩, hst.keeps hext hk, hfi.keeps hk⟩
    · exact .inl (bad hex)
  | instrWrong _ _ _ hf =>
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      rcases instr_sim_rsv hI hsym hslot hρ hfi.reserved hfi.vol hVA hW hWs hVs ha.vaTgts hflt hs₁ with
        ⟨_, _, _, _, heq, _⟩ | ⟨hva, M, hrm, hno⟩
      · rw [hf] at heq; cases heq
      · exact .inl (placed hva hrm hno)
    · exact .inl (bad hex)
  -- A flat hit: the source has no ordinary step (`instr_atomHit`), and no
  -- hit step either (`hna`), so it is undefined.
  | atomVol hh _ | atomVolWrong hh _ =>
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      rw [instr_atomHit hI hsym hslot hρ hVA hs₁] at hh; cases hh
    · exact .inl (bad hex)
  | call => simp [isCall] at hi
  | callWrong => simp [isCall] at hi
  | vol hv' => rw [hv] at hv'; cases hv'
  | volWrong hv' => rw [hv] at hv'; cases hv'
  | dynFault h => simp [FAct.dynSize] at h
  | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h

/-! ### The initial states -/

/-- The startup states are related. -/
theorem init_rel {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m₀ : Mem} {f₀ : FMem}
    (h : InitInv (genvOf gs) gs FL ta m₀ f₀) : StateRel gs FL ta (flatInit FL f₀) (.wait [] m₀) := by
  refine ⟨h.mem, fun u g b hb => ?_, .nil, ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_, h.covered.mono fun _ => .inl, h.vol, h.cover.stk⟩⟩
  · rw [resolve_eq_genvOf] at hb
    obtain ⟨hs, hta⟩ := h.sym _ b hb
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, ha, -⟩ := h.mem.placed b blk hblk
    exact ⟨blk, a, hblk, ha, by show FL.symAddr _ = _; rw [← hta, ha]⟩
  · intro b blk a i hb hal ho hw hta hi
    exact h.readOnly b blk a i hb hal ho hw hta hi

/-! ### The statement -/

/-- The units' function symbols are distinct (`symOfRef`: static
functions of different units with one name are distinct symbols). This
follows from `C.Linked.WF` and each unit's distinctness. -/
def FuncSymsUnique (gs : List Cfg.Unit) : Prop := ((funcsOf gs).map fun p => symOfRef p.1 p.2.name).Nodup

end VerifiedCC.Bridge
