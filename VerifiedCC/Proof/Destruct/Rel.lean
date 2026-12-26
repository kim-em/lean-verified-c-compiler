/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Shape

/-!
# The relation of destruction's simulation

docs/design/SSA.md, section 4. Registers are related when they agree
except at the function's scratch colour (`Agree`). A running activation
of the destructed function is related to one of the original
(`RunRel`), with an index, in one of two ways:

* **at a point of a block** (`body`): the original runs `code` of block
  `l` (`Pos`), and the destructed one runs `code` without its
  self-moves, followed by the block's `jmp` moves (`tailF`), then the
  destructed terminator (`dT`). So the original may be just before a run
  of erased self-moves, which it executes when the destructed function
  executes the next instruction. The index is the number of moves the
  terminator's edges can still run without the original moving
  (`idx`: a `jmp`'s moves; a branch's, on either edge, plus its entry
  into a split block);
* **during an edge** (`edge`): the original is at its terminator, which
  takes edge `e` (`Takes`), with registers `ρ`; the destructed function
  has run the first `k` moves of the edge's sequence on registers `ρ₀`
  that agree with `ρ`, and runs the rest, then jumps to the edge's
  target. The index is the number of moves left.

A suspended activation is related at the point after its call
(`SuspRel`). States are related when they have the same shape, memory
and environment fields, and related activations.
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct
open VerifiedCC.Proof.Alloc (Same)
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

/-- Registers that agree except at `f`'s scratch colour. -/
def Agree (f : Func) (ρ' ρ : Regs) : Prop := ∀ r, r ≠ scratch f → ρ' r = ρ r

/-- `code` then `term` is the rest of block `l`, `b`. -/
structure Pos (f : Func) (code : List Mx.Instr) (term : Term) (l : IR.Label) (b : Block) : Prop where
  blk : f.block l = some b
  body : ∃ pre, b.body = pre ++ code
  eterm : b.term = term

/-- The moves the destructed terminator may still run before the original
takes a step. -/
def idx (f : Func) : Term → Nat
  | .jmp e => (seqF f e).length
  | .br _ _ _ _ e₁ e₂ => (seqF f e₁).length + (seqF f e₂).length + 1
  | _ => 0

/-- The original's terminator `term` takes edge `e`, from activation `a`
on stack `stk` and memory `m`. -/
def Takes (FL : Bridge.FlatLayout) (a : Act) (stk : List Frame) (m : FMem) : Term → Edge → Prop
  | .jmp e, e' => e' = e
  | .br w c x y e₁ e₂, e' => ∃ v, readOp FL (ordReserved FL a stk) a m w y = .ok v ∧
      e' = if c.eval (low w (a.regs x)) (low w v) then e₁ else e₂
  | _, _ => False

variable (FL : Bridge.FlatLayout)

/-- Running activations, with the index. -/
inductive RunRel : Nat → Act → List Mx.Instr → Term → Act → List Mx.Instr → Term → List Frame → FMem → Prop
  | body {a' a : Act} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block} {stk : List Frame} {m : FMem} :
      Same a' a → a'.fn = func a.fn → a.fn.Ok → Agree a.fn a'.regs a.regs → Pos a.fn code term l b →
      RunRel (idx a.fn term) a' (dropSelf code ++ tailF a.fn term) (dT a.fn l term) a code term stk m
  | edge {a' a : Act} {term : Term} {l : IR.Label} {b : Block} {e : Edge} {k : Nat} {ρ₀ : Regs} {stk : List Frame}
      {m : FMem} :
      Same a' a → a'.fn = func a.fn → a.fn.Ok → Pos a.fn [] term l b → Takes FL a stk m term e →
      Agree a.fn ρ₀ a.regs → k ≤ (seqF a.fn e).length → a'.regs = runMoves ρ₀ ((seqF a.fn e).take k) →
      RunRel ((seqF a.fn e).length - k) a' ((emF a.fn e).drop k) (.jmp ⟨e.target, []⟩) a [] term stk m

/-- Suspended activations, at the point after a call. -/
structure SuspRel (a' : Act) (ret' : Option (Bits × Bool × Option VReg)) (rest' : List Mx.Instr) (term' : Term)
    (a : Act) (ret : Option (Bits × Bool × Option VReg)) (rest : List Mx.Instr) (term : Term) : Prop where
  same : Same a' a
  fn : a'.fn = func a.fn
  ok : a.fn.Ok
  regs : Agree a.fn a'.regs a.regs
  eret : ret' = ret
  pos : ∃ l b, Pos a.fn rest term l b ∧ rest' = dropSelf rest ++ tailF a.fn term ∧ term' = dT a.fn l term

inductive FrRel : Frame → Frame → Prop
  | internal {a' ret' rest' term' a ret rest term} : SuspRel a' ret' rest' term' a ret rest term →
      FrRel (.internal a' ret' rest' term') (.internal a ret rest term)
  | pending {a' ret' rest' term' a ret rest term} : SuspRel a' ret' rest' term' a ret rest term →
      FrRel (.pending a' ret' rest' term') (.pending a ret rest term)

inductive StkRel : List Frame → List Frame → Prop
  | nil : StkRel [] []
  | cons {f' f s' s} : FrRel f' f → StkRel s' s → StkRel (f' :: s') (f :: s)

inductive SR : Nat → State → State → Prop
  | run {i a' code' term' stk' a code term stk m} : RunRel FL i a' code' term' a code term stk m → StkRel stk' stk →
      SR i (.run a' code' term' stk' m) (.run a code term stk m)
  | wait {stk' stk m sp h} : StkRel stk' stk → SR 0 (.wait stk' m sp h) (.wait stk m sp h)
  | fault : SR 0 .fault .fault
  | wrong : SR 0 .wrong .wrong
  | envWrong : SR 0 .envWrong .envWrong
  | halted : SR 0 .halted .halted
  | trapped : SR 0 .trapped .trapped

/-! ### Activations -/

theorem same_with {a' a : Act} (h : Same a' a) (ρ' ρ : Regs) : Same { a' with regs := ρ' } { a with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, h.outSP, h.heap, h.slots, h.sig, h.va, h.vaOut, h.sp, h.dyn, h.tables⟩

theorem same_withVa {a' a : Act} (h : Same a' a) (n : Nat) : Same { a' with vaOut := n } { a with vaOut := n } :=
  ⟨h.unit, h.base, h.frame, h.outSP, h.heap, h.slots, h.sig, h.va, rfl, h.sp, h.dyn, h.tables⟩

theorem SuspRel.withVa {a' a : Act} {ret' ret : Option (Bits × Bool × Option VReg)} {rest' rest : List Mx.Instr}
    {term' term : Term} (h : SuspRel a' ret' rest' term' a ret rest term) (n : Nat) :
    SuspRel { a' with vaOut := n } ret' rest' term' { a with vaOut := n } ret rest term :=
  ⟨same_withVa h.same n, h.fn, h.ok, h.regs, h.eret, h.pos⟩

theorem same_ofFn {a' a : Act} (hfn : a'.fn = func a.fn) (hu : a'.unit = a.unit) (hb : a'.base = a.base)
    (hf : a'.frame = a.frame) (ho : a'.outSP = a.outSP) (hh : a'.heap = a.heap) (hv : a'.vaOut = a.vaOut)
    (hsp : a'.sp = a.sp) (hd : a'.dyn = a.dyn) : Same a' a :=
  ⟨hu, hb, hf, ho, hh, by rw [hfn]; rfl, by rw [hfn]; rfl, by rw [hfn]; rfl, hv, hsp, hd, by rw [hfn]; rfl⟩

theorem agree_refl (f : Func) (ρ : Regs) : Agree f ρ ρ := fun _ _ => rfl

theorem agree_set {f : Func} {ρ' ρ : Regs} (h : Agree f ρ' ρ) (d : VReg) (x : BitVec 64) :
    Agree f (ρ'.set d x) (ρ.set d x) := by
  intro r hr
  simp only [Regs.set]
  split
  · rfl
  · exact h r hr

theorem Pos.instr {f : Func} {i : Mx.Instr} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f (i :: code) term l b) : i ∈ b.body := by
  obtain ⟨pre, he⟩ := h.body
  rw [he]; exact List.mem_append_right _ List.mem_cons_self

theorem Pos.next {f : Func} {i : Mx.Instr} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f (i :: code) term l b) : Pos f code term l b := by
  obtain ⟨pre, he⟩ := h.body
  exact ⟨h.blk, ⟨pre ++ [i], by simp [he]⟩, h.eterm⟩

theorem Pos.drop {f : Func} {sl code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f (sl ++ code) term l b) : Pos f code term l b := by
  obtain ⟨pre, he⟩ := h.body
  exact ⟨h.blk, ⟨pre ++ sl, by simp [he]⟩, h.eterm⟩

theorem Pos.start {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : Pos f b.body b.term l b :=
  ⟨h, ⟨[], rfl⟩, rfl⟩

/-- A register an instruction of `f` names is not the scratch colour. -/
theorem Pos.reg {f : Func} {i : Mx.Instr} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f (i :: code) term l b) {v : VReg} (hv : v ∈ i.vregs) : v ≠ scratch f :=
  vregs_block h.blk (body_vregs h.instr hv)

theorem Pos.treg {f : Func} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f code term l b) {v : VReg} (hv : v ∈ term.vregs) : v ≠ scratch f :=
  vregs_block h.blk (term_vregs (h.eterm ▸ hv))

theorem Pos.uses {f : Func} {i : Mx.Instr} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f (i :: code) term l b) {ρ' ρ : Regs} (hr : Agree f ρ' ρ) : ∀ v ∈ i.uses, ρ' v = ρ v :=
  fun v hv => hr v (h.reg (uses_vregs hv))

theorem Pos.tuses {f : Func} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (h : Pos f code term l b) {ρ' ρ : Regs} (hr : Agree f ρ' ρ) : ∀ v ∈ term.uses, ρ' v = ρ v :=
  fun v hv => hr v (h.treg (term_uses_vregs hv))

/-! ### Stacks -/

theorem stkReserved_rel {stk' stk : List Frame} (h : StkRel stk' stk) : stkReserved stk' = stkReserved stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h => funext x; simp only [stkReserved]; rw [h.same.reserved, ih]
    | pending h => funext x; simp only [stkReserved]; rw [h.same.reserved, h.same.sp, ih]

theorem pendSps_rel {stk' stk : List Frame} (h : StkRel stk' stk) : pendSps stk' = pendSps stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h => exact ih
    | pending h => simp only [pendSps]; rw [h.same.sp, ih]

theorem chainBase_rel {stk' stk : List Frame} (h : StkRel stk' stk) :
    ∀ {a' a : Act}, a'.base = a.base → chainBase a' stk' = chainBase a stk := by
  induction h with
  | nil => intro a' a hb; exact hb
  | cons hf _ ih =>
    intro a' a hb
    cases hf with
    | internal h => exact ih h.same.base
    | pending h => exact hb

theorem envReserved_rel {FL : Bridge.FlatLayout} {stk' stk : List Frame} (h : StkRel stk' stk) :
    envReserved FL stk' = envReserved FL stk := by
  funext x; simp only [envReserved, stkReserved_rel h, pendSps_rel h]

theorem accReserved_rel {FL : Bridge.FlatLayout} {a' a : Act} {stk' stk : List Frame} (hs : Same a' a)
    (h : StkRel stk' stk) : accReserved FL a' stk' = accReserved FL a stk := by
  funext x; simp only [accReserved, hs.reserved, stkReserved_rel h, pendSps_rel h, hs.heap]

theorem stkVolB_rel {stk' stk : List Frame} (h : StkRel stk' stk) : stkVolB stk' = stkVolB stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h => funext x; simp only [stkVolB]; rw [h.same.volSlotB, ih]
    | pending h => funext x; simp only [stkVolB]; rw [h.same.volSlotB, ih]

theorem volByte_rel {FL : Bridge.FlatLayout} {a' a : Act} {stk' stk : List Frame} (hs : Same a' a)
    (h : StkRel stk' stk) : volByte FL a' stk' = volByte FL a stk := by
  funext x; simp only [volByte, hs.volSlotB, stkVolB_rel h]

theorem ordReserved_rel {FL : Bridge.FlatLayout} {a' a : Act} {stk' stk : List Frame} (hs : Same a' a)
    (h : StkRel stk' stk) : ordReserved FL a' stk' = ordReserved FL a stk := by
  funext x; simp only [ordReserved, accReserved_rel hs h]

theorem snapAt_rel {FL : Bridge.FlatLayout} {stk' stk : List Frame} (h : StkRel stk' stk) (sp : Nat) (hp : Bridge.Flat.Heap)
    (m : FMem) (sn : C.Snapshot) : SnapAt FL (.windows FL) stk' sp hp m sn = SnapAt FL (.windows FL) stk sp hp m sn := by
  unfold SnapAt; simp only [stkReserved_rel h, pendSps_rel h, EnvStack.windows_free_fn]

theorem envTop_rel {stk' stk : List Frame} (h : StkRel stk' stk) (sp : Nat) : envTop stk' sp = envTop stk sp := by
  cases h with
  | nil => rfl
  | cons hf _ => cases hf <;> rfl

theorem EnvSP_rel {stk' stk : List Frame} (h : StkRel stk' stk) : EnvSP FL (.windows FL) stk' = EnvSP FL (.windows FL) stk := by
  funext sp hp sp'; unfold EnvSP; simp only [EnvStack.windows_top]; rw [envTop_rel h]

theorem notInternal_rel {stk' stk : List Frame} (h : StkRel stk' stk) :
    (∀ c ret is t stk'', stk' ≠ .internal c ret is t :: stk'') ↔ (∀ c ret is t stk'', stk ≠ .internal c ret is t :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ => exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
    | pending _ => simp

variable (P : List Mx.Unit)

theorem envResp_rel {stk' stk : List Frame} (h : StkRel stk' stk) :
    EnvResp (P.map Destruct.unit) FL (.windows FL) stk' = EnvResp P FL (.windows FL) stk := by
  rw [EnvResp_unit]; funext sp m hp ops m'; unfold EnvResp; simp only [envReserved_rel h, EnvStack.windows_free_fn, pendSps_rel h]

theorem envRespBad_rel {stk' stk : List Frame} (h : StkRel stk' stk) :
    EnvRespBad (P.map Destruct.unit) FL (.windows FL) stk' = EnvRespBad P FL (.windows FL) stk := by
  rw [EnvRespBad_unit]; funext sp m hp ops; unfold EnvRespBad; simp only [envReserved_rel h, EnvStack.windows_free_fn, pendSps_rel h]

theorem envWrong_rel {stk' stk : List Frame} (h : StkRel stk' stk) (m : FMem) (sp : Nat) (hp : Bridge.Flat.Heap)
    (ev : C.Event) : EnvWrong (P.map Destruct.unit) FL (.windows FL) stk' m sp hp ev ↔ EnvWrong P FL (.windows FL) stk m sp hp ev := by
  cases ev with
  | extRet v ops =>
    simp only [EnvWrong]
    rw [envRespBad_rel FL P h]
    constructor
    · rintro ⟨a', r', rest', t', stk'', rfl, hfit, hb⟩
      cases h with
      | cons hf _ =>
        cases hf with
        | pending hs => exact ⟨_, _, _, _, _, rfl, by rw [hs.eret] at hfit; exact hfit, hb⟩
    · rintro ⟨a, r, rest, t, stk'', rfl, hfit, hb⟩
      cases h with
      | cons hf _ =>
        cases hf with
        | pending hs => exact ⟨_, _, _, _, _, rfl, by rw [hs.eret]; exact hfit, hb⟩
  | callIn fa args ops =>
    simp only [EnvWrong, CallInShape]
    rw [envResp_rel FL P h, envRespBad_rel FL P h, findByAddr_unit]
    cases findByAddr P FL fa with
    | none => simp
    | some p =>
      rcases p with ⟨u, fn⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
        false_or]
      refine and_congr ?_ ?_
      · constructor
        · rintro (⟨u', fn', ⟨rfl, rfl⟩, h2⟩ | ⟨u', fn', ⟨rfl, rfl⟩, h1, h2⟩)
          · exact .inl ⟨_, _, ⟨rfl, rfl⟩, h2⟩
          · exact .inr ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩
        · rintro (⟨u', fn', ⟨rfl, rfl⟩, h2⟩ | ⟨u', fn', ⟨rfl, rfl⟩, h1, h2⟩)
          · exact .inl ⟨_, _, ⟨rfl, rfl⟩, h2⟩
          · exact .inr ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩
      constructor
      · rintro (h1 | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩ | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩)
        · exact .inl h1
        · exact .inr (.inl ⟨u, fn, m', ⟨rfl, rfl⟩, hr, hb⟩)
        · exact .inr (.inr ⟨u, fn, m', ⟨rfl, rfl⟩, hr, hb⟩)
      · rintro (h1 | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩ | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩)
        · exact .inl h1
        · exact .inr (.inl ⟨u, func fn, m', ⟨rfl, rfl⟩, hr, hb⟩)
        · exact .inr (.inr ⟨u, func fn, m', ⟨rfl, rfl⟩, hr, hb⟩)
  | exit s ops => simp only [EnvWrong]; rw [envRespBad_rel FL P h]
  | abort ops => simp only [EnvWrong]; rw [envRespBad_rel FL P h]
  | envStep ops =>
    simp only [EnvWrong]
    rw [envRespBad_rel FL P h]
    constructor
    · rintro ⟨a', r', rest', t', stk'', rfl, hb⟩
      cases h with
      | cons hf _ => cases hf with | pending hs => exact ⟨_, _, _, _, _, rfl, hb⟩
    · rintro ⟨a, r, rest, t, stk'', rfl, hb⟩
      cases h with
      | cons hf _ => cases hf with | pending hs => exact ⟨_, _, _, _, _, rfl, hb⟩
  | extCall f args => simp [EnvWrong]
  | retOut v => simp [EnvWrong]
  | vol w x v => simp [EnvWrong]
  | volRMW x o v => simp [EnvWrong]
  | asm info ins => simp [EnvWrong]
  | asmRet outs ops l => simp [EnvWrong]
  | asmStep ops => simp [EnvWrong]
  | callInUncovered fa ops => simp [EnvWrong]
  | forbidden => simp [EnvWrong]

end VerifiedCC.Proof.Destruct
