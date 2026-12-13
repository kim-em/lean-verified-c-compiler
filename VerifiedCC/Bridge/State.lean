/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Instr

/-!
# The memory bridge: the state relation

The flat states (`Cfg.flatLTS`) and the block states (`Cfg.ltsWith
IR.instrSem`, which is `Cfg.lts`) are related by `StateRel`, for target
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

`op_sim` is the simulation of an instruction other than a call, at the
state level: a flat step of `.op i` is matched by the source's step, or
the source silently goes wrong, or the instruction is a
`PtrToIntMisfit`.

`Correct` is the statement of `Bridge.correct` (COMPILER-ARCH.md 3.3),
with the premises the proof needs beyond `FL.WF` and `InitRel`:
function names are unique across the units (`FuncNamesUnique`: the link
check rules out duplicate labels, but static functions are qualified only
at emission, so it does not give this of `Cfg` names), and an `alloc`
never names a slot whose current instance is live (`FreshAllocs`: the flat
machine places every instance of a slot at the same address; `Cfg.Ok`
does not ensure it, linearisation does).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

/-! ### Symbols, activations, call stacks -/

/-- Every symbol's block is at the symbol's address. -/
def SymRel (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) : Prop :=
  ∀ u, AddrRel ta m (Cfg.resolve gs u) fun g => FL.symAddr (Cfg.symOfRef u g)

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

/-- Call stacks, frame by frame. -/
inductive StackRel (FL : FlatLayout) (ta : TA) (m : Mem) : List Cfg.Frame → List FFrame → Prop
  | nil : StackRel FL ta m [] []
  | internal {dst body term a fa stk fstk} : ActRel FL ta m a fa → StackRel FL ta m stk fstk →
      StackRel FL ta m (.internal dst body term a :: stk) (.internal fa dst body term :: fstk)
  | pending {f args hist ret dst body term a fa stk fstk} : ActRel FL ta m a fa → StackRel FL ta m stk fstk →
      StackRel FL ta m (.pending f args hist ret dst body term a :: stk) (.pending fa dst ret f body term :: fstk)

/-- The stack and frame invariant, for the reserved bytes `R` of the
current state. -/
structure FrameInv (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) (R : Nat → Bool) : Prop where
  reserved : Avoids ta m R fun _ => true
  readOnly : Avoids ta m (readOnlyB gs FL) kindWritable
  covered : Covered ta m (Owned gs FL)

/-- **The state relation.** -/
def StateRel (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) : FState → Cfg.State → Prop
  | .run fa body term fstk f, .run body' term' a stk m =>
      body = body' ∧ term = term' ∧ MemInv ta m f ∧ SymRel gs FL ta m ∧ ActRel FL ta m a fa ∧
        StackRel FL ta m stk fstk ∧ FrameInv gs FL ta m (runReserved fa fstk)
  | .wait fstk f _, .wait stk m =>
      MemInv ta m f ∧ SymRel gs FL ta m ∧ StackRel FL ta m stk fstk ∧ FrameInv gs FL ta m (stackReserved fstk)
  | .halted, .halted => True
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
  ⟨h.reserved.keeps hk fun _ _ => rfl, h.readOnly.keeps hk fun _ _ => rfl, h.covered.keeps hk⟩

/-! ### Instructions other than calls -/

theorem ActRel.addrSym {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m : Mem} {a : Cfg.Act} {fa : FAct}
    (h : ActRel FL ta m a fa) (hs : SymRel gs FL ta m) : AddrRel ta m (a.ctx gs).sym (fa.symAddr FL) := by
  have e : fa.symAddr FL = fun g => FL.symAddr (Cfg.symOfRef a.unit g) := by
    funext g; simp only [FAct.symAddr, h.unit]
  rw [e]; exact hs a.unit

/-- **Instructions other than calls**, at the state level: a flat step of
`.op i` is matched by the source's step to a related state, or the source
silently goes wrong, or `i` is a `PtrToIntMisfit`. -/
theorem op_sim {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} (E : EnvSpec) {fa : FAct} {i : Instr}
    {body : List Inst} {term : Term} {fstk : List FFrame} {f : FMem} {a : Cfg.Act} {stk : List Cfg.Frame}
    {m : Mem} {l : Option Event} {fs' : FState}
    (hr : StateRel gs FL ta (.run fa (.op i :: body) term fstk f) (.run (.op i :: body) term a stk m))
    (hi : isCall i = false) (hstep : FStep gs FL (.run fa (.op i :: body) term fstk f) l fs') :
    Sem.SilentBad (Cfg.ltsWith instrSem gs E) (.run (.op i :: body) term a stk m) ∨
      PtrToIntMisfit ta m (a.ctx gs) a.temps i ∨
      (l = none ∧ ∃ s', (Cfg.ltsWith instrSem gs E).step (.run (.op i :: body) term a stk m) none s' ∧
        StateRel gs FL ta fs' s') := by
  obtain ⟨-, -, hI, hsr, ha, hst, hfi⟩ := hr
  have hsym := ha.addrSym hsr
  have hslot : AddrRel ta m (a.ctx gs).slot fa.slotAddr := ha.slots
  have hρ : TempsRel ta m a.temps fa.temps := ha.temps
  have bad : (¬ ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m') →
      Sem.SilentBad (Cfg.ltsWith instrSem gs E) (.run (.op i :: body) term a stk m) :=
    fun hex => ⟨.wrong, Sem.Star.single (l := none) (Step.opUB (R := instrSem) hi hex), Or.inl trivial⟩
  cases hstep with
  | instr hf =>
    rename_i temps f'
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      rcases instr_sim hI hsym hslot hρ hfi.reserved hfi.readOnly hs₁ with hm | ⟨ρ', m', temps₂, f₂, heq, hs, hI', hext, hk, hρ'⟩
      · exact .inr (.inl hm)
      · rw [hf] at heq; cases heq
        have h0 := ha.keeps hext hk
        refine .inr (.inr ⟨rfl, _, Step.op (R := instrSem) hi hs, rfl, rfl, hI', hsr.ext hext,
          ⟨h0.unit, h0.fn, h0.frame, hρ', h0.slots, h0.live, h0.liveNodup⟩, hst.keeps hext hk, hfi.keeps hk⟩)
    · exact .inl (bad hex)
  | instrWrong _ hf =>
    by_cases hex : ∃ ρ' m', InstrStep (a.ctx gs) a.temps i m ρ' m'
    · obtain ⟨ρ₁, m₁, hs₁⟩ := hex
      rcases instr_sim hI hsym hslot hρ hfi.reserved hfi.readOnly hs₁ with hm | ⟨_, _, _, _, heq, _⟩
      · exact .inr (.inl hm)
      · rw [hf] at heq; cases heq
    · exact .inl (bad hex)
  | call => simp [isCall] at hi
  | callWrong => simp [isCall] at hi

/-! ### The initial states -/

/-- The block of each symbol: its index among the units' symbols (the
blocks `Cfg.resolve` names). -/
def genvOf (gs : List Cfg.Unit) (s : C.Sym) : Option BlockId :=
  if s ∈ Cfg.syms gs then some ((Cfg.syms gs).idxOf s) else none

theorem resolve_eq_genvOf (gs : List Cfg.Unit) (u : Nat) (r : SymRef) :
    Cfg.resolve gs u r = genvOf gs (Cfg.symOfRef u r) := rfl

/-- The startup states are related. -/
theorem init_rel {gs : List Cfg.Unit} {FL : FlatLayout} {ta : TA} {m₀ : Mem} {f₀ : FMem}
    (h : InitInv (genvOf gs) gs FL ta m₀ f₀) : StateRel gs FL ta (flatInit FL f₀) (.wait [] m₀) := by
  refine ⟨h.mem, fun u g b hb => ?_, .nil, ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, ?_, h.covered⟩⟩
  · rw [resolve_eq_genvOf] at hb
    obtain ⟨hs, hta⟩ := h.sym _ b hb
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨a, ha, -⟩ := h.mem.placed b blk hblk
    exact ⟨blk, a, hblk, ha, by show FL.symAddr _ = _; rw [← hta, ha]⟩
  · intro b blk a i hb hal ho hw hta hi
    exact h.readOnly b blk a i hb hal ho (by rw [isWritable_eq]; exact hw) hta hi

/-! ### The statement -/

/-- Function names are unique across the units (the flat machine finds
the function the environment calls in by name). -/
def FuncNamesUnique (gs : List Cfg.Unit) : Prop := ((funcsOf gs).map fun p => p.2.name.name).Nodup

/-- An `alloc` never names a slot whose current instance is live, in any
execution from `m₀` (the flat machine has one address per slot). -/
def FreshAllocs (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr ss body term a stk m, Sem.Star (Cfg.ltsWith instrSem gs E) (.wait [] m₀) tr
    (.run (.alloc ss :: body) term a stk m) → ∀ s ∈ ss, a.instances [s] = []

/-- Whether a pointer-to-integer conversion is representable does not
depend on the address the source chooses for the block it reveals, in
any execution from `m₀`. (It holds if `InstrStep.ptrToInt` requires the
result to be representable at every address the conversion may give;
see `PtrToIntMisfit`.) -/
def PtrToIntSafe (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr (w : Bits) (s : Bool) (x : Temp (.int w s)) p body term a stk m pv, Sem.Star (Cfg.ltsWith instrSem gs E)
    (.wait [] m₀) tr (.run (.op (.ptrToInt x p) :: body) term a stk m) →
    p.eval (a.ctx gs) a.temps = some (.ptr pv) →
    (∃ m' v, m.PtrToInt (m.norm pv) m' v ∧ Sty.IntFits w s v.toNat) →
    ∀ m' v, m.PtrToInt (m.norm pv) m' v → Sty.IntFits w s v.toNat

/-- **`Bridge.correct`** (the statement; COMPILER-ARCH.md 3.3): the flat
semantics refines the block semantics from related startup states. -/
def Correct (gs : List Cfg.Unit) (E : EnvSpec) : Prop :=
  ∀ (FL : FlatLayout) (m₀ : Mem) (f₀ : FMem), FL.WF gs → InitRel (genvOf gs) gs FL m₀ f₀ →
    FuncNamesUnique gs → FreshAllocs gs E m₀ → PtrToIntSafe gs E m₀ →
    Sem.Refines (flatLTS gs FL) (flatInit FL f₀) (Cfg.ltsWith instrSem gs E) (.wait [] m₀)

end VerifiedCC.Bridge
