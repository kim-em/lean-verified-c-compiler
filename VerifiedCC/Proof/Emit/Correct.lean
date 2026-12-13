/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqInstr
import VerifiedCC.Proof.Emit.Names
import VerifiedCC.Backend.X64.Mx.Sem
import VerifiedCC.Backend.X64.Emit

/-!
# The shape of `Emit.correct`

`Emit.correct` (COMPILER-ARCH.md, section 3.5; `Chain.emit_correct` in
`Main/Compose.lean`): the open process of the linked image of the emitted
units (`Open.lts`) refines `Mx.lts` of the selected units, under the flat
layout emission gives the image (`Emit.layout`).

This file reduces it to per-step obligations, and proves the reduction.

* **Big steps** (`Ev`). A step of `Mx` is a sequence of machine
  instructions. From a target state `t` related to a source state `s`,
  `Ev T S M s n t` says: every target step either completes a source
  step (the source takes a `Plus` with the same label to some `s'`, and
  the new target state is related to `s'` by `M`), or is silent and
  leaves the target either in a permitted fault or again in `Ev … s (n-1)`.
  The target makes progress unless it is final, and when it is final the
  source silently is. `refines_of_sim` turns "every `M`-related pair is
  `Ev` for some `n`, or the source silently goes wrong" (`Sim`) into
  `Refines`, through the repository's backward simulation (`BSim`,
  `BSim.refines`): the index is the bound on the remaining target steps
  of the current source step. The target's choices (Kraken's undefined
  flags, the environment's) need no determinism: `Ev` quantifies over
  every target step. The source's choices (`ArgsIn`, `ResultIn`,
  `FrameMem`: bits above a width, a returning frame's bytes) are made
  when the source step completes, after the target has run it.
* **The relation** (`Match`). A running source state matches a running
  target state at one of three boundaries of the emitted code
  (`BodyAt`: before the code of instruction `k` of block `l`, `k` the
  body's length for the terminator; `EntryAt`: at the function's label
  after a call in; `ContAt`: just after a call's `call` instruction, after
  an external call returned): the program counter at the placed code
  (`Placement`, from the link), `rsp` at the frame, every virtual
  register's home holding its value (`HomeIn`, as `HomeVal`), the frames
  and calls below (`Rest`/`Pend`: each frame's return address, saved
  registers, base, the environment's calls in and the pending external
  calls, with the callee-saved registers the environment must get back),
  and memory equal outside the reserved bytes and the environment's
  private ones (`MemAgree`). Waiting states match with the pending calls
  and the same memory; faults, halts match themselves; a source that has
  gone wrong matches anything.
* **The obligations** (`EmitSim`): one field per kind of source state
  (an instruction other than a call, a direct call, an indirect call,
  `jmp`, `br`, `ret`, the environment's turn). Each is the `Ev` of the
  matched pair; the cases with nothing to run (fault, halted, wrong) are
  proved here (`sim_of`).
* **The statement** (`EmitCorrectStatement`), in the shape of
  `Chain.emit_correct` without its `FlatLayout.WF` conjunct (stated of the
  `Cfg` units, which this statement does not mention), and its reduction to `EmitSim` (`correct_of_sims`).
  The initial states match (`init_match`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem

/-! ## Big steps and refinement -/

section Generic

variable {τ σ ε : Type} (T : LTS τ ε) (S : LTS σ ε) (M : τ → σ → Prop)

/-- The target, from `t`, runs one source step from `s` in at most `n`
steps (see the module documentation). -/
def Ev (s : σ) : Nat → τ → Prop
  | 0, _ => False
  | n + 1, t =>
      (T.final t → ∃ s', Star S s [] s' ∧ S.final s') ∧
      (¬ T.final t → (∃ l t', T.step t l t') ∨ T.fault t) ∧
      (∀ l t', T.step t l t' →
        (∃ s', Plus S s l.toList s' ∧ M t' s') ∨ (l = none ∧ (T.fault t' ∨ Ev s n t')))

/-- Every related pair runs a source step, unless the source silently
goes wrong. -/
def Sim : Prop := ∀ t s, M t s → SilentBad S s ∨ ∃ n, Ev T S M s n t

/-- What `refines_of_sim` needs of the target: no undefined behaviour or
contract violation of its own, and faults that are final in the sense of
having no step and not being final states. -/
structure Clean : Prop where
  noUb : ∀ t, ¬ T.ub t
  noEnvBad : ∀ t, ¬ T.envBad t
  faultFinal : ∀ t, T.fault t → ¬ T.final t
  faultStep : ∀ t, T.fault t → ∀ l t', ¬ T.step t l t'

variable {T S M}

/-- The backward simulation of a `Sim`. -/
def simOf (hc : Clean T) (hs : Sim T S M) : BSim T S where
  R i t s := SilentBad S s ∨ T.fault t ∨ Ev T S M s i t
  final := by
    intro i t s h hf
    rcases h with h | h | h
    · exact .inl h
    · exact absurd hf (hc.faultFinal _ h)
    · cases i with
      | zero => exact h.elim
      | succ n => exact .inr (h.1 hf)
  ub := by
    intro i t s _ hu
    exact absurd hu (hc.noUb _)
  envBad := by
    intro i t s _ he
    exact absurd he (hc.noEnvBad _)
  progress := by
    intro i t s h hnf
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · cases i with
      | zero => exact h.elim
      | succ n =>
        rcases h.2.1 hnf with ⟨l, t', h⟩ | h
        · exact .inr (.inr (.inr ⟨l, t', h⟩))
        · exact .inr (.inr (.inl h))
  step := by
    intro i t s l t' h hst
    rcases h with h | h | h
    · exact .inl h
    · exact absurd hst (hc.faultStep _ h l t')
    · cases i with
      | zero => exact h.elim
      | succ n =>
        rcases h.2.2 l t' hst with ⟨s', hp, hm⟩ | ⟨rfl, h'⟩
        · refine .inr ?_
          rcases hs t' s' hm with hb | ⟨n', he⟩
          · exact ⟨0, s', .inl hb, .inl hp⟩
          · exact ⟨n', s', .inr (.inr he), .inl hp⟩
        · refine .inr ⟨n, s, ?_, .inr ⟨Star.refl s, by omega⟩⟩
          rcases h' with h' | h'
          · exact .inr (.inl h')
          · exact .inr (.inr h')

theorem plus_one {L : LTS σ ε} {a b : σ} {l : Option ε} (h : L.step a l b) : Plus L a l.toList b := by
  simpa using Plus.step h (Star.refl b)

/-- **Refinement from big steps.** -/
theorem refines_of_sim (hc : Clean T) (hs : Sim T S M) {t : τ} {s : σ} (h : M t s) :
    Refines T t S s := by
  rcases hs t s h with hb | ⟨n, he⟩
  · exact (simOf hc hs).refines (i := 0) (Or.inl hb)
  · exact (simOf hc hs).refines (i := n) (Or.inr (Or.inr he))

end Generic

/-! ## The open process is clean -/

open VerifiedCC.Target in
theorem open_clean (I : Open.Image) : Clean (Open.lts I) where
  noUb _ h := h
  noEnvBad _ h := h
  faultFinal t h := by
    cases t <;> simp_all [Open.lts]
  faultStep t h l t' hs := by
    cases t <;> simp [Open.lts] at h
    cases hs

/-! ## The emission context -/

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

/-- Where the link placed the emitted code: executable indices (of
`I.base.exe.program`) of the code of instruction `k` of block `l` of
function `fi` of unit `u` (`k` the body's length: the terminator's code),
of a function's label, and of the code just after the `call` instruction
of the call that is instruction `k`. That the code emission gives each
is placed there (`PlacedAt`, `Runnable`) is the link's and emission's
placement lemma, owed by the obligations' proofs. -/
structure Placement where
  body : Nat → Nat → IR.Label → Nat → Nat
  entry : Nat → Nat → Nat
  cont : Nat → Nat → IR.Label → Nat → Nat

/-- Everything the relation refers to: the open process, the `Mx`
units, their options (unit tags), the flat layout, the placement. -/
structure ECtx where
  I : Open.Image
  P : List Mx.Unit
  opts : Nat → Opts
  FL : Bridge.FlatLayout
  pl : Placement

/-- The options of the `u`-th unit. -/
def optsOf (os : List Opts) (u : Nat) : Opts := os[u]?.getD default

/-- The source semantics. -/
def ECtx.src (E : ECtx) : LTS Mx.State C.Event := Mx.lts E.P E.FL

/-- The target semantics. -/
def ECtx.tgt (E : ECtx) : LTS Open.OState C.Event := Open.lts E.I

/-- The function's number in its unit (for its labels). -/
def fidx (E : ECtx) (a : Mx.Act) : Nat := ((E.P[a.unit]?).map fun un => un.funcs.idxOf a.fn).getD 0

/-- The address of executable index `k`. -/
def ECtx.addr (E : ECtx) (k : Nat) : Int64 := E.I.base.exe.addrOf k

/-- Emission's context of the activation's function (milestone 3:
`spillAll`). -/
def fctx (a : Mx.Act) : FCtx := { fr := Frame.ofFunc a.fn (spillAll a.fn), a := spillAll a.fn }

/-- The home of `v`, with registers `ρ`, memory `M` and stack pointer
`sp`, holds `x` (`HomeVal` with the registers and `rsp` given apart). -/
def HomeIn (c : FCtx) (ρ : Reg64 → BitVec 64) (M : DataMem) (sp : Nat) (v : Mx.VReg) (x : BitVec 64) : Prop :=
  match c.a.loc v with
  | .reg S => ρ S = x
  | .spill k => load64 M (sp + c.fr.spillOff k) = some x

theorem homeVal_iff (c : FCtx) (d : MachineData) (v : Mx.VReg) (x : BitVec 64) :
    HomeVal c d v x ↔ HomeIn c d.regs.get64 d.dmem (d.regs.get64 .rsp).toNat v x := Iff.rfl

/-- Every virtual register of the activation's function holds its value. -/
def ActHomes (a : Mx.Act) (ρ : Reg64 → BitVec 64) (M : DataMem) : Prop :=
  ∀ v ∈ a.fn.vregs, HomeIn (fctx a) ρ M a.sp v (a.regs v)

/-- The activation's frame lies in the stack, which ends below `2 ^ 64`. -/
def FrameIn (E : ECtx) (a : Mx.Act) : Prop :=
  E.I.base.stackLo ≤ a.sp ∧ a.frame.size ≤ a.base ∧ a.base ≤ E.I.base.top ∧ E.I.base.top ≤ 2 ^ 64

/-- The activation is of a function of its unit, with emission's frame,
at a 16-byte aligned base, in the stack. -/
def FrameOK (E : ECtx) (a : Mx.Act) : Prop :=
  (∃ un, E.P[a.unit]? = some un ∧ a.fn ∈ un.funcs) ∧
    a.frame = frameOf a.fn (spillAll a.fn) ∧ a.base % 16 = 0 ∧ FrameIn E a

/-- The registers of the activation's caller, as the epilogue will
restore them from the frame's save area: `ρ` elsewhere. -/
def callerView (a : Mx.Act) (ρ : Reg64 → BitVec 64) (M : DataMem) : Reg64 → BitVec 64 := fun r =>
  match (fctx a).fr.saves.lookup r with
  | some o => (load64 M (a.base - o)).getD 0
  | none => ρ r

/-- The callee-saved registers recorded by a pending call or a call in. -/
def savedView (sv : Saved) : Reg64 → BitVec 64
  | .rbx => sv.rbx.toBitVec
  | .rbp => sv.rbp.toBitVec
  | .r12 => sv.r12.toBitVec
  | .r13 => sv.r13.toBitVec
  | .r14 => sv.r14.toBitVec
  | .r15 => sv.r15.toBitVec
  | _ => 0

/-- `ρ` holds the callee-saved registers of `sv`. -/
def SavedAgree (sv : Saved) (ρ : Reg64 → BitVec 64) : Prop :=
  ∀ r ∈ allocatable, ρ r = savedView sv r

/-- Instruction `k` of block `l` of `c`'s function is a call with result
`ret`, after which `is` and `t` remain. -/
def CallSite (c : Mx.Act) (l : IR.Label) (k : Nat) (ret : Option (Bits × Mx.VReg)) (is : List Mx.Instr)
    (t : Mx.Term) : Prop :=
  ∃ b, c.fn.block l = some b ∧ is = b.body.drop (k + 1) ∧ t = b.term ∧
    ((∃ f args, b.body[k]? = some (.call f args ret)) ∨ ∃ g args, b.body[k]? = some (.callInd g args ret))

/-- The return address of the call at instruction `k` of block `l`. -/
def contAddr (E : ECtx) (c : Mx.Act) (l : IR.Label) (k : Nat) : BitVec 64 :=
  (E.addr (E.pl.cont c.unit (fidx E c) l k)).toBitVec

/-- Every return of the function returns a value of width `w`. -/
def RetW (a : Mx.Act) (w : Option Nat) : Prop :=
  ∀ l b v, a.fn.block l = some b → b.term = .ret v → w = v.map (·.1.n)

mutual
/-- Below the activation `a`, whose caller sees the registers `ρc`: its
frame's return address, and its caller (an internal call: the caller's
homes and what lies below it) or the environment (a call in: the
callee-saved registers and `rsp` to give back, the return address in
foreign code, the frame below the environment's stack pointer, the
pending calls below). -/
inductive Rest (E : ECtx) (M : DataMem) :
    Mx.Act → (Reg64 → BitVec 64) → List Mx.Frame → List Open.Ctl → Prop
  | internal {a ρc c ret is t stk ctl l k ra} :
      FrameOK E a → load64 M (a.base - 8) = some ra →
      CallSite c l k ret is t → ra = contAddr E c l k → a.base = Bridge.Flat.frameBase c.sp →
      ActHomes c ρc M → Rest E M c (callerView c ρc M) stk ctl →
      Rest E M a ρc (.internal c ret is t :: stk) ctl
  | env {a ρc stk ctl sv ra w} :
      FrameOK E a → load64 M (a.base - 8) = some ra →
      (∀ c ret is t stk', stk ≠ .internal c ret is t :: stk') →
      SavedAgree sv ρc → sv.rsp.toNat = a.base → a.outSP = Open.bound E.I ctl → RetW a w →
      Open.ForeignRet E.I ra → a.base ≤ a.outSP →
      Pend E M stk ctl →
      Rest E M a ρc stk (.env sv ra w :: ctl)
/-- The pending external calls and what lies below them. -/
inductive Pend (E : ECtx) (M : DataMem) : List Mx.Frame → List Open.Ctl → Prop
  | nil : Pend E M [] []
  | pending {c ret is t stk ctl l k g sv ra w} :
      FrameOK E c → CallSite c l k ret is t → ra = contAddr E c l k → sv.rsp.toNat + 8 = c.sp →
      w = ret.map (·.1.n) →
      ActHomes c (savedView sv) M → Rest E M c (callerView c (savedView sv) M) stk ctl →
      Pend E M (.pending c ret is t :: stk) (.ext g sv ra w :: ctl)
end

/-- Memory agrees outside the reserved bytes `R`. The environment's
private bytes (`Open.Private`) agree too: the source's environment makes
the same changes to them as the target's (lane D2's `Mx` change (a); until
it lands, the `extRet` and `callIn` obligations state it as a hypothesis,
`EnvPrivMirror`). The heap `h` is not used. -/
def MemAgree (E : ECtx) (h : Open.Heap) (R : Nat → Bool) (M : DataMem) (m : Mx.FMem) : Prop :=
  ∀ x, R x = false → byte M x = m x

/-- Before the code of instruction `k` of block `l`. -/
def BodyAt (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  s.pc = E.addr (E.pl.body a.unit (fidx E a) l k) ∧ (s.data.regs.get64 .rsp).toNat = a.sp ∧
    ActHomes a s.data.regs.get64 s.data.dmem ∧
    Rest E s.data.dmem a (callerView a s.data.regs.get64 s.data.dmem) stk ctl

/-- At the function's label, after a call in: the return address at
`rsp`, the parameters in the argument registers (zero-extended, as the
prologue stores them), every other home holding its value, the
callee-saved registers the caller's. -/
def EntryAt (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  k = 0 ∧ l = a.fn.entry ∧ s.pc = E.addr (E.pl.entry a.unit (fidx E a)) ∧
    (s.data.regs.get64 .rsp).toNat + 8 = a.base ∧
    (∀ (j : Nat) (p : Bits × Mx.VReg) (r : Reg64), a.fn.params[j]? = some p → Backend.X64.argRegs[j]? = some r →
      a.regs p.2 = Val.zext p.1 (s.data.regs.get64 r)) ∧
    (∀ v ∈ a.fn.vregs, (∀ p : Bits × Mx.VReg, p ∈ a.fn.params → p.2 ≠ v) →
      HomeIn (fctx a) s.data.regs.get64 s.data.dmem a.sp v (a.regs v)) ∧
    Rest E s.data.dmem a s.data.regs.get64 stk ctl

/-- Just after the `call` of instruction `k - 1`, its callee returned:
the result (zero-extended, as the code after the call stores it) in
`rax`, every other home holding its value. -/
def ContAt (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  ∃ k' ret is t, k = k' + 1 ∧ CallSite a l k' ret is t ∧ s.pc.toBitVec = contAddr E a l k' ∧
    (s.data.regs.get64 .rsp).toNat = a.sp ∧
    (∀ w r, ret = some (w, r) → a.regs r = Val.zext w (s.data.regs.get64 .rax)) ∧
    (∀ v ∈ a.fn.vregs, (∀ p : Bits × Mx.VReg, p ∈ ret → p.2 ≠ v) →
      HomeIn (fctx a) s.data.regs.get64 s.data.dmem a.sp v (a.regs v)) ∧
    Rest E s.data.dmem a (callerView a s.data.regs.get64 s.data.dmem) stk ctl

/-- **The simulation relation** of emission. -/
def Match (E : ECtx) : Open.OState → Mx.State → Prop
  | _, .wrong => True
  | _, .envWrong => True
  | .run s ctl h, .run a code term stk m =>
      s.data.df = false ∧
      MemAgree E h (fun x => a.reserved x || Mx.stkReserved stk x) s.data.dmem m ∧
      ∃ l b k, a.fn.block l = some b ∧ code = b.body.drop k ∧ term = b.term ∧ k ≤ b.body.length ∧
        (BodyAt E s a l k stk ctl ∨ EntryAt E s a l k stk ctl ∨ ContAt E s a l k stk ctl)
  | .wait s ctl h, .wait stk m sp =>
      Pend E s.data.dmem stk ctl ∧ MemAgree E h (Mx.stkReserved stk) s.data.dmem m ∧ sp = Open.bound E.I ctl
  | .fault, .fault => True
  | .halted, .halted => True
  | _, _ => False

/-- The source runs one step from `s`, matched from `t`, or silently goes
wrong. -/
def SimAt (E : ECtx) (t : Open.OState) (s : Mx.State) : Prop :=
  SilentBad E.src s ∨ ∃ n, Ev E.tgt E.src (Match E) s n t

/-! ## The obligations -/

/-- **The per-step obligations of `Emit.correct`**, one per kind of
source state (the remaining kinds are `sim_of`'s). -/
structure EmitSim (E : ECtx) : Prop where
  /-- An instruction other than a call (forks E: `SeqInstr.lean`). -/
  instr : ∀ s ctl h a i is term stk m, (∀ f args ret, i ≠ .call f args ret) →
    (∀ g args ret, i ≠ .callInd g args ret) →
    Match E (.run s ctl h) (.run a (i :: is) term stk m) → SimAt E (.run s ctl h) (.run a (i :: is) term stk m)
  /-- A direct call: internal (the callee's prologue, to its entry block),
  faulting in the guard, of the wrong widths, or external (to the
  foreign function's address, intercepted). -/
  call : ∀ s ctl h a f args ret is term stk m,
    Match E (.run s ctl h) (.run a (.call f args ret :: is) term stk m) →
    SimAt E (.run s ctl h) (.run a (.call f args ret :: is) term stk m)
  /-- An indirect call. -/
  callInd : ∀ s ctl h a g args ret is term stk m,
    Match E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m) →
    SimAt E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m)
  /-- `jmp` (fork F: `SeqTerm.lean`): the edge's moves and the jump. -/
  jmp : ∀ s ctl h a e stk m,
    Match E (.run s ctl h) (.run a [] (.jmp e) stk m) → SimAt E (.run s ctl h) (.run a [] (.jmp e) stk m)
  /-- `br` (fork F). -/
  br : ∀ s ctl h a w c x y e₁ e₂ stk m,
    Match E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) →
    SimAt E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m)
  /-- `ret`: the epilogue, then the caller's code after its call
  (`retInt`) or the environment's return address (`retOut`). -/
  ret : ∀ s ctl h a v stk m,
    Match E (.run s ctl h) (.run a [] (.ret v) stk m) → SimAt E (.run s ctl h) (.run a [] (.ret v) stk m)
  /-- The environment returns from the pending external call: the
source's `extRet` (its result's upper bits as the code after the call
will zero-extend them), to the continuation (`ContAt`). -/
  extRet : ∀ s g sv ra w ctl h stk m sp v ops t',
    Match E (.wait s (.ext g sv ra w :: ctl) h) (.wait stk m sp) →
    E.tgt.step (.wait s (.ext g sv ra w :: ctl) h) (some (.extRet v ops)) t' →
    ∃ s', Plus E.src (.wait stk m sp) [.extRet v ops] s' ∧ Match E t' s'
  /-- The environment calls in: the source's `callIn` (or its contract
  violation `envBad`), to the function's label (`EntryAt`). -/
  callIn : ∀ s ctl h stk m sp f args ops t',
    Match E (.wait s ctl h) (.wait stk m sp) →
    E.tgt.step (.wait s ctl h) (some (.callIn f args ops)) t' →
    ∃ s', Plus E.src (.wait stk m sp) [.callIn f args ops] s' ∧ Match E t' s'

/-! ## The cases with nothing to run -/

theorem silentBad_wrong (E : ECtx) : SilentBad E.src .wrong := ⟨_, .refl _, .inl trivial⟩

theorem silentBad_envWrong (E : ECtx) : SilentBad E.src .envWrong := ⟨_, .refl _, .inr trivial⟩

theorem simAt_fault (E : ECtx) : SimAt E .fault .fault := by
  refine Or.inr ⟨1, fun h => absurd h (by simp [ECtx.tgt, Open.lts]), fun _ => .inr trivial, ?_⟩
  intro l t' hs; cases hs

theorem simAt_halted (E : ECtx) : SimAt E .halted .halted := by
  refine Or.inr ⟨1, fun _ => ⟨_, .refl _, trivial⟩, fun h => absurd trivial h, ?_⟩
  intro l t' hs; cases hs

theorem pend_nil {E : ECtx} {M : DataMem} {stk : List Mx.Frame} (h : Pend E M stk []) : stk = [] := by
  cases h; rfl

theorem pend_ext {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {g sv ra w ctl}
    (h : Pend E M stk (.ext g sv ra w :: ctl)) : ∃ c ret is t stk', stk = .pending c ret is t :: stk' := by
  cases h; exact ⟨_, _, _, _, _, rfl⟩

/-- **The environment's turn**, from `extRet` and `callIn`: `exit`,
`abort` and `envIdle` are the source's own. -/
theorem simAt_wait {E : ECtx} (hs : EmitSim E) {s ctl h stk m sp}
    (hm : Match E (.wait s ctl h) (.wait stk m sp)) : SimAt E (.wait s ctl h) (.wait stk m sp) := by
  refine Or.inr ⟨1, ?_, ?_, ?_⟩
  · intro hf
    cases ctl with
    | nil => rw [pend_nil hm.1]; exact ⟨_, .refl _, trivial⟩
    | cons _ _ => exact absurd hf (by simp [ECtx.tgt, Open.lts])
  · intro _
    exact .inl ⟨_, _, Open.Step.exit (st := 0)⟩
  · intro l t' hst
    have hst' := hst
    cases hst with
    | extRet => exact .inl (hs.extRet _ _ _ _ _ _ _ _ _ _ _ _ _ hm hst')
    | callIn => exact .inl (hs.callIn _ _ _ _ _ _ _ _ _ _ hm hst')
    | exit => exact .inl ⟨.halted, plus_one (L := E.src) Mx.Step.exit, trivial⟩
    | abort => exact .inl ⟨.halted, plus_one (L := E.src) Mx.Step.abort, trivial⟩
    | envIdle =>
      obtain ⟨c, ret, is, t, stk', rfl⟩ := pend_ext hm.1
      exact .inl ⟨_, plus_one (L := E.src) Mx.Step.envIdle, hm⟩

/-- **The obligations give the big steps.** -/
theorem sim_of {E : ECtx} (hs : EmitSim E) : Sim E.tgt E.src (Match E) := by
  intro t s h
  cases s with
  | wrong => exact .inl (silentBad_wrong E)
  | envWrong => exact .inl (silentBad_envWrong E)
  | fault =>
    cases t <;> simp only [Match] at h
    exact simAt_fault E
  | halted =>
    cases t <;> simp only [Match] at h
    exact simAt_halted E
  | wait stk m sp =>
    cases t with
    | wait st ctl hp => exact simAt_wait hs h
    | _ => simp only [Match] at h
  | run a code term stk m =>
    cases t with
    | run st ctl hp =>
      cases code with
      | nil =>
        cases term with
        | jmp e => exact hs.jmp st ctl hp a e stk m h
        | br w c x y e₁ e₂ => exact hs.br st ctl hp a w c x y e₁ e₂ stk m h
        | ret v => exact hs.ret st ctl hp a v stk m h
      | cons i is =>
        cases i with
        | call f args ret => exact hs.call st ctl hp a f args ret is term stk m h
        | callInd g args ret => exact hs.callInd st ctl hp a g args ret is term stk m h
        | _ => exact hs.instr _ _ _ _ _ _ _ _ _ (by simp) (by simp) h
    | _ => simp only [Match] at h

/-! ## The initial states -/

/-- The flat memory of a machine state: its mapped bytes. -/
def flatOf (s : MachineState) : Mx.FMem := byte s.data.dmem

/-- The initial states match: the environment in control, nothing
pending, the same memory, the top of the stack. -/
theorem init_match (E : ECtx) (htop : E.FL.top = E.I.base.top) (s₀ : MachineState) :
    Match E (Open.init s₀) (Mx.init E.FL (flatOf s₀)) :=
  ⟨.nil, fun _ _ => rfl, htop⟩

/-- The context of a link of emitted units. -/
def ctxOf (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) (pl : Placement) : ECtx :=
  { I := Open.image L st F, P := ms, opts := optsOf os, FL := Emit.layout L objs st, pl }

/-- **`Emit.correct` from its obligations**, for one context. -/
theorem correct_of_sim {E : ECtx} (hs : EmitSim E) (htop : E.FL.top = E.I.base.top) (s₀ : MachineState) :
    Refines (Open.lts E.I) (Open.init s₀) (Mx.lts E.P E.FL) (Mx.init E.FL (flatOf s₀)) :=
  refines_of_sim (open_clean E.I) (sim_of hs) (init_match E htop s₀)

/-- The top of the stack of `Emit.layout` is the image's. -/
theorem ctx_top (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) (pl : Placement) : (ctxOf os ms objs L st F pl).FL.top = (ctxOf os ms objs L st F pl).I.base.top :=
  rfl

/-! ## The statement -/

/-- **`Emit.correct`, its statement** (`Chain.emit_correct` without the
`WF` conjunct, for the selected units `ms` with options `os`): the units
emit to `objs` (with `spillAll`), which, placed at `bases`, link with
foreign components into `L`, loaded with interface `F`; then the open
process of `L` refines `Mx.lts` of the units under `Emit.layout`, from
the loaded machine's memory and the layout's top of the stack. -/
def EmitCorrectStatement : Prop :=
  ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (bases : List (List Nat))
    (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) (s₀ : MachineState),
    (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs →
    os.length = ms.length → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
    Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
    Open.LinkLoaded L st F s₀ →
    Refines (Open.lts (Open.image L st F)) (Open.init s₀)
      (Mx.lts ms (Emit.layout L objs st)) (Mx.init (Emit.layout L objs st) (flatOf s₀))

/-- **The reduction**: `Emit.correct` follows from a placement with the
obligations for every link of emitted units. The obligations may assume
`WriteWZext` (`Proof/Emit/SeqInstr.lean`: `setW` zero-extends), which
`writeWZext` proves (lane D's 6a8cbd8). -/
theorem correct_of_sims (hw : WriteWZext)
    (h : WriteWZext → ∀ (os : List Opts) (ms : List Mx.Unit) (objs : List Obj) (bases : List (List Nat))
      (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked) (st : Link.Linked.Stack)
      (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 spillAll) = .ok objs →
      os.length = ms.length → bases.length = objs.length → (∀ c ∈ foreign, c.foreign = true) →
      Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L →
      Open.LinkLoaded L st F s₀ → ∃ pl, EmitSim (ctxOf os ms objs L st F pl)) :
    EmitCorrectStatement := by
  intro os ms objs bases foreign envRet L st F s₀ he hl hb hf hL hld
  obtain ⟨pl, hs⟩ := h hw os ms objs bases foreign envRet L st F s₀ he hl hb hf hL hld
  exact correct_of_sim hs (ctx_top os ms objs L st F pl) s₀

end VerifiedCC.Proof.Emit
