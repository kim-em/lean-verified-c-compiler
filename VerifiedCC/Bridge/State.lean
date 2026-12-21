/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Instr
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

/-- A source activation and a flat one. -/
structure ActRel (FL : FlatLayout) (ta : TA) (m : Mem) (a : Cfg.Act) (fa : FAct) : Prop where
  unit : fa.unit = a.unit
  fn : fa.fn = a.fn
  frame : FL.frame (Cfg.symOfRef a.unit a.fn.name) = some fa.fl ∧ fa.fl.WF a.fn
  temps : TempsRel ta m a.temps fa.temps
  slots : AddrRel ta m a.slots fa.slotAddr
  /-- Each live instance is the current instance of a slot: a live object
  of the slot's size. -/
  live : ∀ b ∈ a.live, ∃ s d blk, a.slots s = some b ∧ a.fn.slotDecl s = some d ∧ m.blocks b = some blk ∧
    blk.alive = true ∧ blk.isObject = true ∧ blk.size = d.size
  liveNodup : a.live.Nodup
  /-- A live current instance of a slot is one of the live instances: an
  instance leaves `a.live` only when it dies. -/
  slotLive : ∀ s b, a.slots s = some b → ∃ blk, m.blocks b = some blk ∧ (blk.alive = true → b ∈ a.live)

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
  readOnly : Avoids ta m (readOnlyB gs FL) kindWritable
  covered : Covered ta m (OwnedStk gs FL)
  /-- The layout's volatile bytes inside a live object are that object's
  volatile bytes (`VolAt`; volatile part (c), c-1c-ii-b). -/
  vol : VolAt ta m FL.volB

/-- The frame invariant for fewer reserved bytes. -/
theorem FrameInv.mono_reserved {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {R R' : Nat → Bool}
    (h : FrameInv gs FL ta m R) (hR : ∀ x, R' x = true → R x = true) : FrameInv gs FL ta m R' := by
  refine ⟨fun b blk a i hb hal ho hs hta hi => ?_, h.readOnly, h.covered, h.vol⟩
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
theorem ActRel.keeps {FL : FlatLayout} {ta : TA} {m m' : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (he : MemExt ta ta m m') (hk : Keeps m m') : ActRel FL ta m' a fa where
  unit := h.unit
  fn := h.fn
  frame := h.frame
  temps := h.temps.ext he
  slots := h.slots.ext he
  live b hb := by
    obtain ⟨s, d, blk, hs, hd, hblk, hal, ho, hsz⟩ := h.live b hb
    obtain ⟨blk', hb', e1, -, e3, e4, -, -⟩ := hk.kept b blk hblk
    refine ⟨s, d, blk', hs, hd, hb', e3 ▸ hal, ?_, e1.trans hsz⟩
    unfold Block.isObject at ho ⊢; rw [e4]; exact ho
  liveNodup := h.liveNodup
  slotLive s b hs := by
    obtain ⟨blk, hb, hl⟩ := h.slotLive s b hs
    obtain ⟨blk₁, h₁, r⟩ := NoRevive.ofKeeps hk b blk hb
    exact ⟨blk₁, h₁, fun hal => hl (r hal)⟩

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
    VolAt.keeps h.vol hk fun _ _ => rfl⟩

/-! ### Instructions other than calls -/

theorem ActRel.addrSym {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (hs : SymRel gs FL ta m) : AddrRel ta m (a.ctx gs).sym (fa.symAddr FL) := by
  have e : fa.symAddr FL = fun g => FL.symAddr (Cfg.symOfRef a.unit g) := by
    funext g; simp only [FAct.symAddr, h.unit]
  rw [e]; exact hs a.unit

/-- **Instructions other than calls**, at the state level: a flat step of
`.op i` is matched by the source's step to a related state, or the source
silently goes wrong. -/
theorem op_sim {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} (E : EnvSpec) {fa : FAct} {i : Instr}
    {body : List Inst} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act} {stk : List Cfg.Frame}
    {m : Mem} {l : Option Event} {fs' : FState} {log : List Event}
    (hr : StateRel gs FL ta (.run fa (.op i :: body) term fstk f) (.run (.op i :: body) term a stk m))
    (hW : Avoids ta m (fun x => !writableB gs FL fa.heap x) kindWritable)
    (hWs : ∀ s b blk x, (a.ctx gs).slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → (!writableB gs FL fa.heap (x + i)) = false)
    (hi : isCall i = false) (hv : isVol i = false) (hat : i.isAtomic = false)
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
    fun hex => ⟨(.wrong, log ++ []), Sem.Star.single (l := none) ⟨Step.opUB (R := instrSem) hi hv hex, rfl⟩,
      Or.inl trivial⟩
  cases hstep with
  | instr hf =>
    rename_i temps f'
    rw [ordReserved_eq] at hf
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      obtain ⟨ρ', m', temps₂, f₂, heq, hs, hI', hext, hk, hρ'⟩ := instr_sim hI hsym hslot hρ hfi.reserved hfi.vol hW hWs hat hs₁
      rw [hf] at heq; cases heq
      have h0 := ha.keeps hext hk
      refine .inr ⟨rfl, _, Step.op (R := instrSem) hi hv hs, rfl, rfl, hI', hsr.ext hext,
        ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup, h0.slotLive⟩, hst.keeps hext hk, hfi.keeps hk⟩
    · exact .inl (bad hex)
  | instrWrong _ _ hf =>
    rw [ordReserved_eq] at hf
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      obtain ⟨_, _, _, _, heq, _⟩ := instr_sim hI hsym hslot hρ hfi.reserved hfi.vol hW hWs hat hs₁
      rw [hf] at heq; cases heq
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
  refine ⟨h.mem, fun u g b hb => ?_, .nil, ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_, h.covered.mono fun _ => .inl, h.vol⟩⟩
  · rw [resolve_eq_genvOf] at hb
    obtain ⟨hs, hta⟩ := h.sym _ b hb
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, ha, -⟩ := h.mem.placed b blk hblk
    exact ⟨blk, a, hblk, ha, by show FL.symAddr _ = _; rw [← hta, ha]⟩
  · intro b blk a i hb hal ho hw hta hi
    exact h.readOnly b blk a i hb hal ho (by rw [isWritable_eq]; exact hw) hta hi

/-! ### The statement -/

/-- The units' function symbols are distinct (`symOfRef`: static
functions of different units with one name are distinct symbols). This
follows from `C.Linked.WF` and each unit's distinctness. -/
def FuncSymsUnique (gs : List Cfg.Unit) : Prop := ((funcsOf gs).map fun p => symOfRef p.1 p.2.name).Nodup

end VerifiedCC.Bridge
