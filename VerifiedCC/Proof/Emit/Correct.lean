/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.SeqInstr
import VerifiedCC.Proof.Emit.ArgSrcs
import VerifiedCC.Proof.Emit.Names
import VerifiedCC.Backend.X64.Mx.Sem
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Proof.Emit.WfSim
import VerifiedCCSpec.Target.X64.Abi
import VerifiedCC.Proof.Emit.LinkOut

/-!
# The shape of `Emit.correct`

`Emit.correct` (COMPILER-ARCH.md, section 3.5; `emitCorrect` in
`Proof/Emit/Gaps.lean`, used by `Chain.refines` in `Main/Compose.lean`): the open process of the linked image of the emitted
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
  an external call returned, or just after a volatile load's access,
  before its result's store, `ContSite`): the program counter at the placed code
  (`Placement`, from the link), `rsp` at the frame, every virtual
  register's home holding its value (`HomeIn`, as `HomeVal`; at
  `EntryAt` the parameters are where the call put them, in argument
  registers or stack slots, and the prologue stores them into their
  homes; at `ContAt` every home but the destination's, if the call or
  volatile load has one: its result is in `rax` (or `%xmm0`), and
  `callRet` stores it into its home), the frames
  and calls below (`Rest`/`Pend`: each frame's return address, saved
  registers, base, the environment's calls in and the pending external
  calls, with the callee-saved registers the environment must get back),
  the source's live allocations of the environment as `HeapOK` relates
  them to the target's (the source forgets stack buffers, `heapDrop`),
  and memory equal outside the bytes a program access may not touch
  (`MemAgree` at `Mx.accReserved`; the environment's private bytes
  included). Waiting states match with the pending calls (`Pend`), the
  source's live allocations a sublist of the target's, the bound `sp` at
  `Open.bound`, and memory
  equal outside the bytes the environment may not touch
  (`Mx.envReserved`) but for the source's share of the stack (`ECtx.O`:
  the free stack below `sp` and the pending calls' argument windows,
  outside the source's live allocations), where only the mapping agrees
  (`WaitAgree`). Faults, halts and traps match as `Match` gives them (a
  running target about to fault in its prologue, `PFault`, matches a
  source fault); a source that has gone wrong (`.wrong`, `.envWrong`)
  matches anything.
* **The obligations** (`EmitSim`): one field per kind of source state
  (an instruction other than a call, a direct call, an indirect call,
  `jmp`, `br`, `ret`, the environment's turn). Each is the `Ev` of the
  matched pair; the cases with nothing to run (fault, halted, wrong) are
  proved here (`sim_of`).
* **The statement** (`EmitCorrectStatement`), in the shape of
  the former chain field `emit_correct` without its `FlatLayout.WF` conjunct (stated of the
  `Cfg` units, which this statement does not mention), and its reduction to `EmitSim` (`correct_of_sims`).
  The initial states match (`init_match`).
-/

namespace VerifiedCC.Proof.Emit

open scoped VerifiedCC.Backend.X64.Mx.FuncEq

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Sem

/-! ## Big steps and refinement -/

section Generic

variable {τ σ α ε : Type} (EM : α → List ε → Prop) (T : LTS τ α) (S : LTS σ ε) (M : τ → σ → Prop)

/-- The target, from `t`, runs one source step from `s` in at most `n`
steps (see the module documentation): each target step either completes
it, over a block of its label (`LblBy EM`), or has a label whose block
may be empty and leaves the target faulted or again running it. -/
def Ev (s : σ) : Nat → τ → Prop
  | 0, _ => False
  | n + 1, t =>
      (T.final t → ∃ s', Star S s [] s' ∧ S.final s') ∧
      (¬ T.final t → (∃ l t', T.step t l t') ∨ T.fault t) ∧
      (∀ l t', T.step t l t' →
        (∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s') ∨ (LblBy EM l [] ∧ (T.fault t' ∨ Ev s n t')))

/-- The target, from `t`, runs one source step from `s`, in finitely many
steps on every path (`Ev` without a bound: an inductive, so every run of
target steps that do not complete the source step is finite, but the
runs need not have a common bound). -/
inductive EvI (s : σ) : τ → Prop
  | intro {t : τ} : (T.final t → ∃ s', Star S s [] s' ∧ S.final s') →
      (¬ T.final t → (∃ l t', T.step t l t') ∨ T.fault t) →
      (∀ l t', T.step t l t' → ¬ (∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s') →
        ¬ (LblBy EM l [] ∧ T.fault t') → LblBy EM l []) →
      (∀ l t', T.step t l t' → ¬ (∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s') →
        ¬ (LblBy EM l [] ∧ T.fault t') → EvI s t') →
      EvI s t

variable {EM T S M}

theorem EvI.mk {s : σ} {t : τ} (h1 : T.final t → ∃ s', Star S s [] s' ∧ S.final s')
    (h2 : ¬ T.final t → (∃ l t', T.step t l t') ∨ T.fault t)
    (h3 : ∀ l t', T.step t l t' →
      (∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s') ∨ (LblBy EM l [] ∧ (T.fault t' ∨ EvI EM T S M s t'))) :
    EvI EM T S M s t := by
  refine .intro h1 h2 (fun l t' hs ha hb => ?_) (fun l t' hs ha hb => ?_)
  · rcases h3 l t' hs with h | ⟨hl, -⟩
    · exact absurd h ha
    · exact hl
  · rcases h3 l t' hs with h | ⟨hl, h | h⟩
    · exact absurd h ha
    · exact absurd ⟨hl, h⟩ hb
    · exact h

theorem EvI.final {s : σ} {t : τ} (h : EvI EM T S M s t) : T.final t → ∃ s', Star S s [] s' ∧ S.final s' := by
  cases h with | intro h1 _ _ _ => exact h1

theorem EvI.progress {s : σ} {t : τ} (h : EvI EM T S M s t) :
    ¬ T.final t → (∃ l t', T.step t l t') ∨ T.fault t := by
  cases h with | intro _ h2 _ _ => exact h2

theorem EvI.step {s : σ} {t : τ} (h : EvI EM T S M s t) : ∀ l t', T.step t l t' →
    (∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s') ∨ (LblBy EM l [] ∧ (T.fault t' ∨ EvI EM T S M s t')) := by
  cases h with
  | intro _ _ h3 h4 =>
    intro l t' hs
    by_cases ha : ∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s'
    · exact .inl ha
    · by_cases hb : LblBy EM l [] ∧ T.fault t'
      · exact .inr ⟨hb.1, .inl hb.2⟩
      · exact .inr ⟨h3 l t' hs ha hb, .inr (h4 l t' hs ha hb)⟩

/-- A bounded big step is one. -/
theorem Ev.evI {s : σ} : ∀ {n : Nat} {t : τ}, Ev EM T S M s n t → EvI EM T S M s t
  | 0, _, h => h.elim
  | n + 1, _, ⟨h1, h2, h3⟩ => EvI.mk h1 h2 fun l t' hs => by
    rcases h3 l t' hs with h | ⟨hl, h | h⟩
    · exact .inl h
    · exact .inr ⟨hl, .inl h⟩
    · exact .inr ⟨hl, .inr (Ev.evI h)⟩

variable (EM T S M)

/-- Every related pair whose target meets the invariant `Inv` runs a
source step, unless the source silently goes wrong or both have trapped. -/
def Sim (Inv : τ → Prop) : Prop :=
  ∀ t s, Inv t → M t s → SilentBad S s ∨ (T.trap t ∧ S.trap s) ∨ EvI EM T S M s t

/-- What `refines_of_sim` needs of the target: no undefined behaviour or
contract violation of its own, and faults that are final in the sense of
having no step and not being final states. -/
structure Clean : Prop where
  noUb : ∀ t, ¬ T.ub t
  noEnvBad : ∀ t, ¬ T.envBad t
  faultFinal : ∀ t, T.fault t → ¬ T.final t
  faultStep : ∀ t, T.fault t → ∀ l t', ¬ T.step t l t'
  faultTrap : ∀ t, T.fault t → ¬ T.trap t
  trapFinal : ∀ t, T.trap t → ¬ T.final t
  trapStep : ∀ t, T.trap t → ∀ l t', ¬ T.step t l t'

variable {EM T S M}

/-- The order of the backward simulation's index (a pair of states): a
target step, with a label whose block may be empty, inside a source
step's run that does not complete it. -/
def evLt (p q : τ × σ) : Prop :=
  p.2 = q.2 ∧ EvI EM T S M q.2 q.1 ∧
    ∃ l, LblBy EM l [] ∧ T.step q.1 l p.1 ∧ ¬ (∃ b s', LblBy EM l b ∧ Plus S q.2 b s' ∧ M p.1 s')

theorem evLt_wf (hfs : ∀ t, T.fault t → ∀ l t', ¬ T.step t l t') :
    WellFounded (evLt (EM := EM) (T := T) (S := S) (M := M)) := by
  have hno : ∀ t s, ¬ EvI EM T S M s t → Acc (evLt (EM := EM) (T := T) (S := S) (M := M)) (t, s) :=
    fun t s h => ⟨_, fun q hq => absurd hq.2.1 h⟩
  refine ⟨fun ⟨t, s⟩ => ?_⟩
  by_cases h : EvI EM T S M s t
  · induction h with
    | @intro t _ _ _ _ ih =>
      refine ⟨_, fun ⟨t', s'⟩ hlt => ?_⟩
      obtain ⟨rfl, -, l, hl, hst, hna⟩ := hlt
      by_cases hb : T.fault t'
      · exact ⟨_, fun q hq => by obtain ⟨-, -, l', -, hst', -⟩ := hq; exact absurd hst' (hfs t' hb _ _)⟩
      · exact ih l t' hst hna (fun h => hb h.2)
  · exact hno t s h

/-- The backward simulation of a `Sim` (with a target invariant `Inv`
kept by every step). -/
def simOf {Inv : τ → Prop} (hc : Clean T) (hInv : ∀ t l t', Inv t → T.step t l t' → Inv t')
    (hs : Sim EM T S M Inv) : BSimWBy EM T S (τ × σ) where
  lt := evLt (EM := EM) (T := T) (S := S) (M := M)
  wf := evLt_wf hc.faultStep
  R i t s := i = (t, s) ∧ Inv t ∧ (SilentBad S s ∨ T.fault t ∨ (T.trap t ∧ S.trap s) ∨ EvI EM T S M s t)
  final := by
    intro i t s h hf
    rcases h.2.2 with h' | h' | h' | h'
    · exact .inl h'
    · exact absurd hf (hc.faultFinal _ h')
    · exact absurd hf (hc.trapFinal _ h'.1)
    · exact .inr (h'.final hf)
  ub := by
    intro i t s _ hu
    exact absurd hu (hc.noUb _)
  envBad := by
    intro i t s _ he
    exact absurd he (hc.noEnvBad _)
  trap := by
    intro i t s h ht
    rcases h.2.2 with h' | h' | h' | h'
    · exact .inl h'
    · exact absurd ht (hc.faultTrap _ h')
    · exact .inr ⟨s, .refl s, h'.2⟩
    · rcases h'.progress (hc.trapFinal _ ht) with ⟨l, t', hs⟩ | hf
      · exact absurd hs (hc.trapStep _ ht l t')
      · exact absurd ht (hc.faultTrap _ hf)
  progress := by
    intro i t s h hnf
    rcases h.2.2 with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (.inl h'.1)))
    · rcases h'.progress hnf with ⟨l, t', h''⟩ | h''
      · exact .inr (.inr (.inr (.inr ⟨l, t', h''⟩)))
      · exact .inr (.inr (.inl h''))
  step := by
    intro i t s l t' h hst
    obtain ⟨rfl, hi, h⟩ := h
    have hi' := hInv t l t' hi hst
    have hnext : ∀ s', M t' s' → SilentBad S s' ∨ T.fault t' ∨ (T.trap t' ∧ S.trap s') ∨ EvI EM T S M s' t' :=
      fun s' hm => by
        rcases hs t' s' hi' hm with hb | he | he
        · exact .inl hb
        · exact .inr (.inr (.inl he))
        · exact .inr (.inr (.inr he))
    rcases h with h | h | h | h
    · exact .inl h
    · exact absurd hst (hc.faultStep _ h l t')
    · exact absurd hst (hc.trapStep _ h.1 l t')
    · rcases h.step l t' hst with ⟨b, s', hb, hp, hm⟩ | ⟨hl, h'⟩
      · exact .inr (.inr ⟨(t', s'), s', b, hb, ⟨rfl, hi', hnext s' hm⟩, .inl hp⟩)
      · by_cases ha : ∃ b s', LblBy EM l b ∧ Plus S s b s' ∧ M t' s'
        · obtain ⟨b, s', hb, hp, hm⟩ := ha
          exact .inr (.inr ⟨(t', s'), s', b, hb, ⟨rfl, hi', hnext s' hm⟩, .inl hp⟩)
        · refine .inr (.inr ⟨(t', s), s, [], hl, ⟨rfl, hi', ?_⟩, .inr ⟨Star.refl s, rfl, h, l, hl, hst, ha⟩⟩)
          rcases h' with h' | h'
          · exact .inr (.inl h')
          · exact .inr (.inr (.inr h'))

theorem plus_one {L : LTS σ ε} {a b : σ} {l : Option ε} (h : L.step a l b) : Plus L a l.toList b := by
  simpa using Plus.step h (Star.refl b)

/-- **Refinement through `EM` from big steps.** -/
theorem refines_of_sim {Inv : τ → Prop} (hc : Clean T) (hInv : ∀ t l t', Inv t → T.step t l t' → Inv t')
    (hs : Sim EM T S M Inv) {t : τ} {s : σ} (hi : Inv t) (h : M t s) : RefinesBy EM T t S s := by
  rcases hs t s hi h with hb | he | he
  · exact (simOf hc hInv hs).refines (i := (t, s)) ⟨rfl, hi, Or.inl hb⟩
  · exact (simOf hc hInv hs).refines (i := (t, s)) ⟨rfl, hi, Or.inr (Or.inr (Or.inl he))⟩
  · exact (simOf hc hInv hs).refines (i := (t, s)) ⟨rfl, hi, Or.inr (Or.inr (Or.inr he))⟩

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
  faultTrap t h := by
    cases t <;> simp_all [Open.lts]
  trapFinal t h := by
    cases t <;> simp_all [Open.lts]
  trapStep t h l t' hs := by
    cases t <;> simp [Open.lts] at h
    cases hs

/-! ## The emission context -/

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

/-- Where the link placed the emitted code: executable indices (of
`I.base.exe.program`) of the code of instruction `k` of block `l` of
function `fi` of unit `u` (`k` the body's length: the terminator's code),
of a function's code (its first entry label), and of the code just after the `call` instruction
of the call that is instruction `k` (or, for a volatile load there, just
after its access: where its `callRet` begins). That the code emission gives each
is placed there (`PlacedAt`, `ORunnable`) is the link's and emission's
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
  /-- The assignment emission used for each function (`emitUnit`'s
  `alloc`); the obligations' proofs assume it `Assignment.Valid`
  (`Placed.valid`). -/
  al : Mx.Func → Assignment
  /-- The link's symbol addresses, as the boundary relation reads them
  (`Abi.Ctx.addr`, `Open.addrNat`). -/
  abiAddr : String → Option Nat

/-- The options of the `u`-th unit. -/
def optsOf (os : List Opts) (u : Nat) : Opts := os[u]?.getD default

/-- The symbol references of the `u`-th unit's functions (`emitUnit`'s `funcNames`),
and `[]` when there is no `u`-th unit. -/
def fnsOf (ms : List Mx.Unit) (u : Nat) : List SymRef := ((ms[u]?).map funcNames).getD []

theorem fnsOf_of {ms : List Mx.Unit} {u : Nat} {un : Mx.Unit} (h : ms[u]? = some un) : fnsOf ms u = funcNames un := by
  simp [fnsOf, h]

/-- The environment's share of the stack in the source semantics
(`Mx.EnvStack.windows`): the free stack `[E.FL.stackLo, sp)` below the
wait state's bound and the pending calls' argument windows, outside the
source's live allocations. The open process's `Open.Scribble` has
`Open.FreeStack`, the bytes of `[E.I.base.stackLo, Open.envBound)`
outside the target's live recorded allocations. The bottoms agree
(`EnvAgree.stackLo`); the target's `envBound` may pass the wait state's
bound, by the innermost pending call's argument window, which is the
source's too; the source's allocations are a sublist of the target's
(the source forgets the environment's stack buffers where a resuming
chain's frames go, `Bridge.Flat.heapDrop`). `envMirror_windows` gets the
target's free stack inside the source's outside the reserved bytes, and
the bytes of the source's it leaves out not private to the target's
environment. -/
def ECtx.O (E : ECtx) : Mx.EnvStack := .windows E.FL

/-- The source semantics. -/
def ECtx.src (E : ECtx) : LTS Mx.State C.Event := Mx.lts E.P E.FL E.O

/-- The target semantics. -/
def ECtx.tgt (E : ECtx) : LTS Open.OState Abi.X64Event := Open.lts E.I

/-- The boundary relation's context of the emission proof: the link's
symbol addresses, and the layout's volatile ranges (`FlatLayout.vols`,
which `Emit.layout` takes from the link, `Open.volRangesOf`), so that the
source's ordinary accesses and the boundary refuse the same bytes. -/
def ECtx.X (E : ECtx) : Abi.Ctx := ⟨E.abiAddr, E.FL.vols⟩

/-- The boundary relation the emission proof's traces are compared
through (`Abi.EvMatch`). -/
def ECtx.EM (E : ECtx) : Abi.X64Event → List C.Event → Prop := Abi.EvMatch E.X

/-- The function's number in its unit (for its labels). -/
noncomputable def fidx (E : ECtx) (a : Mx.Act) : Nat := ((E.P[a.unit]?).map fun un => un.funcs.idxOf a.fn).getD 0

/-- The symbol references of the `u`-th unit's functions (`fnsOf`). -/
def ECtx.fns (E : ECtx) (u : Nat) : List SymRef := fnsOf E.P u

theorem ECtx.fns_of {E : ECtx} {u : Nat} {un : Mx.Unit} (h : E.P[u]? = some un) : E.fns u = funcNames un :=
  fnsOf_of h

/-- The address of executable index `k`. -/
def ECtx.addr (E : ECtx) (k : Nat) : Int64 := E.I.base.exe.addrOf k

/-- Emission's context of the activation's function: its frame and
assignment under the context's `al`. -/
def fctx (E : ECtx) (a : Mx.Act) : FCtx := { fr := Frame.ofFunc a.fn (E.al a.fn), a := E.al a.fn }

/-- The home of `v`, with registers `ρ`, memory `M` and stack pointer
`sp`, holds `x` (`HomeVal` with the registers and `rsp` given apart). -/
def HomeIn (c : FCtx) (ρ : Reg64 → BitVec 64) (M : DataMem) (sp : Nat) (v : Mx.VReg) (x : BitVec 64) : Prop :=
  match c.a.loc v with
  | .reg S => ρ S = x
  | .spill k => load64 M (sp + c.fr.spillOff k) = some x

theorem homeVal_iff (c : FCtx) (d : MachineData) (v : Mx.VReg) (x : BitVec 64) :
    HomeVal c d v x ↔ HomeIn c d.regs.get64 d.dmem (d.regs.get64 .rsp).toNat v x := Iff.rfl

/-- Every virtual register of the activation's function holds its value. -/
def ActHomes (E : ECtx) (a : Mx.Act) (ρ : Reg64 → BitVec 64) (M : DataMem) : Prop :=
  ∀ v ∈ a.fn.vregs, HomeIn (fctx E a) ρ M a.sp v (a.regs v)

/-- The activation's frame lies in the stack, which ends below `2 ^ 64`. -/
def FrameIn (E : ECtx) (a : Mx.Act) : Prop :=
  E.I.base.stackLo ≤ a.sp ∧ a.frame.size ≤ a.base ∧ a.base ≤ E.I.base.top ∧ E.I.base.top ≤ 2 ^ 64

/-- The activation is of a function of its unit, with emission's frame,
at a 16-byte aligned base, in the stack; the overflow area of the
variadic call it may be suspended at (`Mx.Act.vaOut`) lies in its
outgoing area. For a direct call (`.call`) the emission proof gets this
from `Mx.Step.callVaBad`, the added `.wrong` outcome it may choose for
a caller without `Mx.Func.callsVa` (which `callInt` would not
exclude); an indirect call (`.callInd`) gives the caller an outgoing
area whatever its mark (`Frame.callsOut`). The activation has no live
dynamic entry and its stack pointer is its static frame's floor
(`Mx.Act.SpStatic`): `emit` refuses every dynamic-stack instruction
(`Emit.NoDynForms`, through `Placed.noDyn`; docs/design/VLA.md section 10,
rows 4a and 5), so none runs in the emitted units. -/
def FrameOK (E : ECtx) (a : Mx.Act) : Prop :=
  (∃ un, E.P[a.unit]? = some un ∧ a.fn ∈ un.funcs) ∧
    a.frame = frameOf a.fn (E.al a.fn) ∧ (a.base % 16 = 0 ∧ a.vaOut ≤ outAreaOf a.fn ∧ a.SpStatic) ∧ FrameIn E a

/-- The stack pointer of an activation of the emitted units is its static
frame's floor. -/
theorem FrameOK.sp {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : a.sp = a.base - a.frame.size := h.2.2.1.2.2.1

/-- An activation of the emitted units has no live dynamic entry. -/
theorem FrameOK.dyn {E : ECtx} {a : Mx.Act} (h : FrameOK E a) : a.dyn = [] := h.2.2.1.2.2.2

/-- The context's assignment is valid (`Assignment.Valid`) for every
function of its units. -/
def AlValid (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs → (E.al f).Valid f

theorem AlValid.of {E : ECtx} (hV : AlValid E) {a : Mx.Act} (h : FrameOK E a) : (E.al a.fn).Valid a.fn := by
  obtain ⟨un, hu, hf⟩ := h.1
  exact hV _ _ _ hu hf

/-- The registers of the activation's caller, as the epilogue will
restore them from the frame's save area: `ρ` elsewhere. -/
def callerView (E : ECtx) (a : Mx.Act) (ρ : Reg64 → BitVec 64) (M : DataMem) : Reg64 → BitVec 64 := fun r =>
  match (fctx E a).fr.saves.lookup r with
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
def CallSite (c : Mx.Act) (l : IR.Label) (k : Nat) (ret : Option (Bits × Bool × Option Mx.VReg)) (is : List Mx.Instr)
    (t : Mx.Term) : Prop :=
  ∃ b, c.fn.block l = some b ∧ is = b.body.drop (k + 1) ∧ t = b.term ∧
    ((∃ f args, b.body[k]? = some (.call f args ret)) ∨ ∃ g args, b.body[k]? = some (.callInd g args ret))

/-- The accesses after which the code continues with `callRet` of the
result `(w, false, some d)` (`ContSite`): a volatile load, and an atomic
load, exchange or fetch-add, of width `w` into `d`. -/
def ContAcc (w : Bits) (d : Mx.VReg) : Mx.Instr → Prop
  | .vload w' d' _ | .aload w' d' _ | .axchg w' d' _ _ | .axadd _ w' d' _ _ => w' = w ∧ d' = d
  | _ => False

/-- Instruction `k` of block `l` of `c`'s function is one whose code
continues, at its continuation (`contAddr`), with `callRet` of its
result `ret` (for a result of width `w`: a floating one moved from
`%xmm0` into `rax`, the zero extension of `rax` from `w`, nothing at 64
bits, then the store of `rax` into the result's home; nothing for no
result): a call (`CallSite`), or
an access whose result is `(w, false, some d)`, from `rax` (`ContAcc`):
a volatile load `vload w d _` (volatile part (c)), or an atomic load,
exchange or fetch-add with destination `d` at width `w`. The predicate
is structural (a code position and a result shape, with no hit
premise); the emission proof uses it for an atomic access that hits a
volatile byte, once its access has finished and its result is still to
be stored in its home (docs/design/ATOMICS.md, A5-1c-iii-b).
Such an instruction's code is its access and what precedes it
(`callPre`; for a volatile load, its address, its access's label,
`volLabel`, and its access), then exactly a call's `callRet`; its
access's step completes the source's volatile event, so the code after
it is a continuation, as after a call's return. Only `ContAt` uses
this: a frame's return address is a call's (`Rest`'s `CallSite`), never
an access's. -/
def ContSite (c : Mx.Act) (l : IR.Label) (k : Nat) (ret : Option (Bits × Bool × Option Mx.VReg))
    (is : List Mx.Instr) (t : Mx.Term) : Prop :=
  CallSite c l k ret is t ∨
    ∃ b, c.fn.block l = some b ∧ is = b.body.drop (k + 1) ∧ t = b.term ∧
      ∃ w d i, ret = some (w, false, some d) ∧ b.body[k]? = some i ∧ ContAcc w d i

/-- The return address of the call at instruction `k` of block `l`, or
the address just after the access of a volatile load or of an atomic
access with a result there (`ContAcc`). -/
noncomputable def contAddr (E : ECtx) (c : Mx.Act) (l : IR.Label) (k : Nat) : BitVec 64 :=
  (E.addr (E.pl.cont c.unit (fidx E c) l k)).toBitVec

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
      ActHomes E c ρc M → Rest E M c (callerView E c ρc M) stk ctl →
      Rest E M a ρc (.internal c ret is t :: stk) ctl
  | env {a ρc stk ctl sv ra} :
      FrameOK E a → load64 M (a.base - 8) = some ra →
      (∀ c ret is t stk', stk ≠ .internal c ret is t :: stk') →
      SavedAgree sv ρc → sv.rsp.toNat = a.base → a.outSP = Open.bound E.I ctl →
      Open.ForeignRet E.I ra → a.base ≤ a.outSP →
      Pend E M stk ctl →
      Rest E M a ρc stk (.env sv ra :: ctl)
/-- The pending external calls and what lies below them. A pending call's
function may call out (`callsOut`), so its frame's bottom is the outgoing
argument area, the environment's argument window (`Open.envBound`). -/
inductive Pend (E : ECtx) (M : DataMem) : List Mx.Frame → List Open.Ctl → Prop
  | nil : Pend E M [] []
  | pending {c ret is t stk ctl l k sv ra dest} :
      FrameOK E c → CallSite c l k ret is t → ra = contAddr E c l k → sv.rsp.toNat + 8 = c.sp →
      callsOut c.fn = true → c.vaOut = 0 →
      ActHomes E c (savedView sv) M → Rest E M c (callerView E c (savedView sv) M) stk ctl →
      Pend E M (.pending c ret is t :: stk) (.ext sv ra dest :: ctl)
end

/-- The source's memory is mapped on the whole stack `[stackLo, top)`. -/
def StackMapped (E : ECtx) (m : Mx.FMem) : Prop :=
  ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top → (m x).isSome

/-- Memory agrees outside the reserved bytes `R`, and the source's stack
is mapped (`StackMapped`). The environment's
private bytes (`Open.Private`) agree too: the source's environment makes
the same changes to them as the target's (`envMirror`, under
`EnvAgree`). The heap `h` is not used. -/
structure MemAgree (E : ECtx) (h : Open.Heap) (R : Nat → Bool) (M : DataMem) (m : Mx.FMem) : Prop where
  agree : ∀ x, R x = false → byte M x = m x
  /-- The source's stack is mapped (the source never unmaps a stack byte). -/
  mapped : StackMapped E m

instance {E : ECtx} {h : Open.Heap} {R : Nat → Bool} {M : DataMem} {m : Mx.FMem} :
    CoeFun (MemAgree E h R M m) (fun _ => ∀ x, R x = false → byte M x = m x) := ⟨MemAgree.agree⟩

/-- Memory agrees outside the reserved bytes `R` while the environment
has control with free stack `F` (whichever the caller supplies: `Match`
the source's `ECtx.O.free`, the free stack and the pending calls'
argument windows outside the source's live allocations, with `R` the
bytes the environment's reads and writes may not touch,
`Mx.envReserved`): on
the free stack only the mapping (the environment may change those bytes;
in today's `Match` at a pending call out, the target's `call` has
written its return address there), elsewhere the bytes. -/
structure WaitAgree (E : ECtx) (R : Nat → Bool) (F : Nat → Prop) (M : DataMem) (m : Mx.FMem) : Prop where
  agree : ∀ x, R x = false → (F x → (byte M x).isSome = (m x).isSome) ∧ (¬ F x → byte M x = m x)
  mapped : StackMapped E m

instance {E : ECtx} {R : Nat → Bool} {F : Nat → Prop} {M : DataMem} {m : Mx.FMem} :
    CoeFun (WaitAgree E R F M m) (fun _ => ∀ x, R x = false →
      (F x → (byte M x).isSome = (m x).isSome) ∧ (¬ F x → byte M x = m x)) := ⟨WaitAgree.agree⟩

/-- **The snapshot at a return to the environment** (#36's snapshot
part): when the target's memory `M` agrees with `Mx`'s memory `m` at a
wait state outside the bytes the environment's operations may not touch
(`Mx.envReserved`) and its share of the stack (`ECtx.O`), the target's
bytes (`byte M`, the snapshot its `retOut` carries) are a snapshot of
`m` (`Mx.SnapAt`). -/
theorem WaitAgree.snapAt {E : ECtx} {stk : List Mx.Frame} {sp : Nat} {h : Bridge.Flat.Heap}
    {M : DataMem} {m : Mx.FMem} (hA : WaitAgree E (Mx.envReserved E.FL stk) (E.O.free stk sp h) M m) :
    Mx.SnapAt E.FL E.O stk sp h m (byte M) := by
  intro x hr hfs
  refine (hA x ?_).2 hfs
  simp only [Mx.envReserved, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hr ⊢
  rcases hr with hr | hr
  · exact .inl hr
  · exact .inr hr.2

/-- Agreement over one free stack is agreement over another that is the
same outside the reserved bytes. -/
theorem WaitAgree.congr {E : ECtx} {R : Nat → Bool} {F F' : Nat → Prop} {M : DataMem} {m : Mx.FMem}
    (hA : WaitAgree E R F M m) (hF : ∀ x, R x = false → (F x ↔ F' x)) : WaitAgree E R F' M m :=
  ⟨fun x hx => ⟨fun h => (hA x hx).1 ((hF x hx).2 h), fun h => (hA x hx).2 fun h' => h ((hF x hx).1 h')⟩,
    hA.mapped⟩

theorem MemAgree.wait {E : ECtx} {h : Open.Heap} {R : Nat → Bool} {M : DataMem} {m : Mx.FMem}
    (hA : MemAgree E h R M m) (F : Nat → Prop) : WaitAgree E R F M m :=
  ⟨fun x hx => ⟨fun _ => by rw [hA x hx], fun _ => hA x hx⟩, hA.mapped⟩

/-- `MemAgree` for other reserved bytes and heap, from agreement outside them. -/
theorem MemAgree.mono {E : ECtx} {h h' : Open.Heap} {R R' : Nat → Bool} {M M' : DataMem} {m : Mx.FMem}
    (hA : MemAgree E h R M m) (hag : ∀ x, R' x = false → byte M' x = m x) : MemAgree E h' R' M' m :=
  ⟨hag, hA.mapped⟩

/-- Before the code of instruction `k` of block `l`. -/
def BodyAt (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  s.pc = E.addr (E.pl.body a.unit (fidx E a) l k) ∧ (s.data.regs.get64 .rsp).toNat = a.sp ∧
    ActHomes E a s.data.regs.get64 s.data.dmem ∧
    Rest E s.data.dmem a (callerView E a s.data.regs.get64 s.data.dmem) stk ctl

/-- A stack parameter of width `w` at `A`: its `w.bytes` bytes mapped and
within the address space, and `x` their value, zero-extended (as the
prologue's `loadAt` reads it). Only the value's bytes, not the
eightbyte slot's padding (`Abi.Readable`). -/
def StackParam (M : DataMem) (A : Nat) (w : Bits) (x : BitVec 64) : Prop :=
  A + w.bytes ≤ 2 ^ 64 ∧ ∃ bs, readBytes (byte M) A w.bytes = some bs ∧ x = Mx.ofBytes bs

/-- At the function's label, after a call in: the return address at
`rsp`, the parameters in their argument registers (`paramSrcs`; the low
64 bits of a vector register for an SSE one, `srcVal`), zero-extended as
the prologue stores them, and, for the INTEGER ones past the sixth, in
their eightbyte stack slots above the return address (`StackParam`,
psABI §3.2.3: the `j`-th of `stackParams`, counting INTEGER parameters
only, at `rsp + 8 + 8 j`, the frame base `a.base` plus `8 j`; their
value bytes end in the stack, so the prologue's reads of them avoid the
volatile ranges), every
other home holding its value, the callee-saved registers the caller's
(`EntryCore`); a variadic function is never matched here: its caller's
step completes after the prologue's spill (`EntryAt`). -/
def EntryCore (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  k = 0 ∧ l = a.fn.entry ∧ s.pc = E.addr (E.pl.entry a.unit (fidx E a)) ∧
    (s.data.regs.get64 .rsp).toNat + 8 = a.base ∧
    (∀ q ∈ paramSrcs a.fn.params a.fn.pflt, a.regs q.1.2 = Val.zext q.1.1 (srcVal s.data q.2)) ∧
    (∀ (j : Nat) (p : Bits × Mx.VReg), (stackParams a.fn.params a.fn.pflt)[j]? = some p →
      StackParam s.data.dmem (a.base + 8 * j) p.1 (a.regs p.2)) ∧
    (∀ (j : Nat) (p : Bits × Mx.VReg), (stackParams a.fn.params a.fn.pflt)[j]? = some p →
      a.base + 8 * j + p.1.bytes ≤ E.I.base.top) ∧
    (∀ v ∈ a.fn.vregs, (∀ p : Bits × Mx.VReg, p ∈ a.fn.params → p.2 ≠ v) →
      HomeIn (fctx E a) s.data.regs.get64 s.data.dmem a.sp v (a.regs v)) ∧
    Rest E s.data.dmem a s.data.regs.get64 stk ctl

/-- At the label of a function that is not variadic, after a call in or
a call (`EntryCore`). -/
def EntryAt (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  EntryCore E s a l k stk ctl ∧ a.fn.va = none

/-- Just after the `call` of instruction `k - 1`, its callee returned
(or just after the access of a volatile load or of an atomic access
with a result `k - 1`: `ContSite`):
the result's low bits, of the result's width, in `rax`, or for an SSE
one in `%xmm0`'s low 64 bits (`retVal`; the register may hold other bits
above the width, which the code after the call discards when it
zero-extends the result into its destination's home), every other home
holding its value. -/
def ContAt (E : ECtx) (s : MachineState) (a : Mx.Act) (l : IR.Label) (k : Nat) (stk : List Mx.Frame)
    (ctl : List Open.Ctl) : Prop :=
  ∃ k' ret is t, k = k' + 1 ∧ ContSite a l k' ret is t ∧ s.pc.toBitVec = contAddr E a l k' ∧
    (s.data.regs.get64 .rsp).toNat = a.sp ∧
    (∀ w r, Mx.Instr.retReg ret = some (w, r) → a.regs r = Val.zext w (retVal (Mx.Instr.retFlt ret) s.data)) ∧
    (∀ v ∈ a.fn.vregs, (∀ p : Bits × Mx.VReg, p ∈ Mx.Instr.retReg ret → p.2 ≠ v) →
      HomeIn (fctx E a) s.data.regs.get64 s.data.dmem a.sp v (a.regs v)) ∧
    Rest E s.data.dmem a (callerView E a s.data.regs.get64 s.data.dmem) stk ctl

/-- The machine's stack, as the loader left it: the guard unmapped, the
stack mapped, the last byte unmapped (`X64.Loaded`'s `guard`, `stack`,
`last`). Every step of the open process keeps it (`ShapeStep`). -/
def MemShape (I : Open.Image) (M : DataMem) : Prop :=
  (∀ x, I.base.guardLo ≤ x → x < I.base.stackLo → byte M x = none) ∧
    (∀ x, I.base.stackLo ≤ x → x < I.base.top → (byte M x).isSome) ∧ byte M (2 ^ 64 - 1) = none

/-- The environment's live allocations hold no read-only byte of the
image (`Open.Ops`'s `alloc` allocates none). -/
def HeapRO (I : Open.Image) (h : Open.Heap) : Prop :=
  ∀ r ∈ h, ∀ x, r.1 ≤ x → x < r.2 → ¬ I.base.ReadOnlyAt x

/-- The invariant of the open process's states (`MemShape`, and the
environment's live allocations hold no read-only byte, `HeapRO`). -/
def OInv (I : Open.Image) : Open.OState → Prop
  | .run s _ h => MemShape I s.data.dmem ∧ HeapRO I h
  | .wait s _ h => MemShape I s.data.dmem ∧ HeapRO I h
  | _ => True

/-- Every step of the open process keeps `OInv`: our code and the
foreign code map and unmap nothing (a store needs a writable byte), and
the environment's unlisted changes keep the guard and the stack mapped as
they were (`Open.Scribble`: they are not private). A property of the
open semantics (a hypothesis). -/
def ShapeStep (I : Open.Image) : Prop := ∀ t l t', OInv I t → Open.Step I t l t' → OInv I t'

/-- A running state that is to fault: at the label of a function whose
frame does not fit above the stack's bottom, with `rsp` (its return
address's slot) in the stack (below its top). The prologue's probes then fault in the
guard. The source took its step to `fault` already (`callFault`,
`callInFault`). -/
def PFault (E : ECtx) (s : MachineState) (ctl : List Open.Ctl) : Prop :=
  ∃ u un fi f, E.P[u]? = some un ∧ un.funcs[fi]? = some f ∧ s.pc = E.addr (E.pl.entry u fi) ∧
    (∀ sv ra ctl', ctl = .env sv ra :: ctl' → Open.ForeignRet E.I ra) ∧
    E.I.base.stackLo ≤ (s.data.regs.get64 .rsp).toNat ∧ (s.data.regs.get64 .rsp).toNat + 8 ≤ E.I.base.top ∧
    (s.data.regs.get64 .rsp).toNat + 8 < E.I.base.stackLo + (Frame.ofFunc f (E.al f)).size

/-- The outermost frame base of a chain of activations whose innermost
one has frame base `B`, on call stack `stk` (`Mx.chainBase`, by the
base alone). -/
def chainTop (B : Nat) : List Mx.Frame → Nat
  | .internal c .. :: stk => chainTop c.base stk
  | _ => B

theorem chainBase_eq : ∀ (a : Mx.Act) (stk : List Mx.Frame), Mx.chainBase a stk = chainTop a.base stk
  | _, [] => rfl
  | _, .internal c .. :: stk => chainBase_eq c stk
  | _, .pending .. :: _ => rfl

/-- **The source's live allocations while it runs**: those of the target
but for some the source forgot (`Bridge.Flat.heapDrop`, at a return to
the running chain or a call in, which the target keeps), in order (the
two record and free alike), and none in the stack below the chain's
outermost frame base (where the chain's frames, and so the argument
windows of its calls out, lie). -/
structure HeapOK (E : ECtx) (a : Mx.Act) (stk : List Mx.Frame) (h : Open.Heap) : Prop where
  sub : a.heap.Sublist h
  clear : ∀ x, Bridge.Flat.inHeap a.heap x = true → E.FL.stackLo ≤ x → x < chainTop a.base stk → False
  /-- The activation's frame lies in the chain's stack. -/
  base : a.base ≤ chainTop a.base stk
  lo : E.FL.stackLo ≤ a.sp
  /-- The running activation is suspended at no variadic call
  (`Mx.Act.vaOut`: a call sets it, the return resets it). -/
  va0 : a.vaOut = 0

/-- Setting `vaOut` to what it is changes nothing. -/
theorem _root_.VerifiedCC.Backend.X64.Mx.Act.with_vaOut_self {a : Mx.Act} (h : a.vaOut = 0) :
    { a with vaOut := 0 } = a := by
  cases a; simp_all

/-- `HeapOK` sees the activation's frame and allocations only. -/
theorem HeapOK.regs {E : ECtx} {a : Mx.Act} {stk : List Mx.Frame} {h : Open.Heap} (hh : HeapOK E a stk h)
    (ρ : Mx.Regs) : HeapOK E { a with regs := ρ } stk h :=
  ⟨hh.sub, hh.clear, hh.base, hh.lo, hh.va0⟩

/-- `HeapOK` across a call into the units: the callee's frame lies in its
caller's stack, with the same allocations. -/
theorem HeapOK.push {E : ECtx} {a : Mx.Act} {stk : List Mx.Frame} {h : Open.Heap} (hh : HeapOK E a stk h)
    {c : Mx.Act} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {t : Mx.Term} {n : Nat}
    (hheap : c.heap = a.heap) (hb : c.base ≤ a.base) (hlo : E.FL.stackLo ≤ c.sp) (hv : c.vaOut = 0) :
    HeapOK E c (.internal { a with vaOut := n } ret is t :: stk) h :=
  ⟨hheap ▸ hh.sub, fun x hx h1 h2 => hh.clear x (hheap ▸ hx) h1 h2, Nat.le_trans hb hh.base, hlo, hv⟩

/-- The running activation's reserved bytes are bytes its accesses may
not touch: no live allocation of the source lies in its frame. -/
theorem HeapOK.acc_of_reserved {E : ECtx} {a : Mx.Act} {stk : List Mx.Frame} {h : Open.Heap} (hh : HeapOK E a stk h)
    {x : Nat} (hr : a.reserved x = true) : Mx.accReserved E.FL a stk x = true := by
  have hb := hh.base; have hl := hh.lo
  simp only [Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq] at hr
  simp only [Mx.accReserved, Mx.Act.reserved, Bool.and_eq_true, decide_eq_true_eq, hr, Bool.or_eq_true,
    true_or, Bool.not_eq_true', Bool.and_eq_false_iff, true_and]
  cases hx : Bridge.Flat.inHeap a.heap x
  · exact .inl rfl
  · exact absurd (hh.clear x hx (by omega) (by omega)) id

theorem HeapOK.res_false {E : ECtx} {a : Mx.Act} {stk : List Mx.Frame} {h : Open.Heap} (hh : HeapOK E a stk h)
    {x : Nat} (hx : Mx.accReserved E.FL a stk x = false) : a.reserved x = false := by
  cases hr : a.reserved x
  · rfl
  · rw [hh.acc_of_reserved hr] at hx; cases hx

/-- Outside the bytes the running activation's accesses may not touch,
the suspended frames' reserved bytes lie in a pending call's argument
window, covered by a live allocation. -/
theorem accReserved_false {FL : Bridge.FlatLayout} {a : Mx.Act} {stk : List Mx.Frame} {x : Nat}
    (hx : Mx.accReserved FL a stk x = false) :
    (a.reserved x || Mx.stkReserved stk x) = false ∨
      (Bridge.Flat.inHeap a.heap x = true ∧ Bridge.Flat.inWindows FL.top (Mx.pendSps stk) x = true) := by
  simp only [Mx.accReserved, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true] at hx
  exact hx


/-- **The simulation relation** of emission. -/
def Match (E : ECtx) : Open.OState → Mx.State → Prop
  | _, .wrong => True
  | _, .envWrong => True
  | .run s ctl h, .run a code term stk m =>
      HeapOK E a stk h ∧ s.data.df = false ∧
      MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m ∧
      ∃ l b k, a.fn.block l = some b ∧ code = b.body.drop k ∧ term = b.term ∧ k ≤ b.body.length ∧
        (BodyAt E s a l k stk ctl ∨ EntryAt E s a l k stk ctl ∨ ContAt E s a l k stk ctl)
  | .wait s ctl h, .wait stk m sp hp =>
      Pend E s.data.dmem stk ctl ∧
        WaitAgree E (Mx.envReserved E.FL stk) (E.O.free stk sp hp) s.data.dmem m ∧
        sp = Open.bound E.I ctl ∧
        hp.Sublist h
  | .run s ctl _, .fault => PFault E s ctl
  | .fault, .fault => True
  | .halted, .halted => True
  | .trap, .trapped => True
  | _, _ => False

/-- The source runs one step from `s`, matched from `t`, or silently goes
wrong. -/
def SimAt (E : ECtx) (t : Open.OState) (s : Mx.State) : Prop :=
  SilentBad E.src s ∨ ∃ n, Ev E.EM E.tgt E.src (Match E) s n t

/-- As `SimAt`, without a bound on the target's steps. -/
def SimAtI (E : ECtx) (t : Open.OState) (s : Mx.State) : Prop :=
  SilentBad E.src s ∨ EvI E.EM E.tgt E.src (Match E) s t

theorem SimAt.toI {E : ECtx} {t : Open.OState} {s : Mx.State} (h : SimAt E t s) : SimAtI E t s := by
  rcases h with h | ⟨n, h⟩
  · exact .inl h
  · exact .inr h.evI

/-! ## The obligations -/

/-- **The per-step obligations of `Emit.correct`**, one per kind of
source state (the remaining kinds are `sim_of`'s). -/
structure EmitSim (E : ECtx) : Prop where
  /-- An instruction other than a call (forks E: `SeqInstr.lean`). -/
  instr : ∀ s ctl h a i is term stk m, (∀ f args ret, i ≠ .call f args ret) →
    (∀ g args ret, i ≠ .callInd g args ret) →
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a (i :: is) term stk m) → SimAtI E (.run s ctl h) (.run a (i :: is) term stk m)
  /-- A direct call: internal (the callee's prologue, to its entry block),
  faulting in the guard, of the wrong widths, or external (to the
  foreign function's address, intercepted). -/
  call : ∀ s ctl h a f args ret is term stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a (.call f args ret :: is) term stk m) →
    SimAtI E (.run s ctl h) (.run a (.call f args ret :: is) term stk m)
  /-- An indirect call. -/
  callInd : ∀ s ctl h a g args ret is term stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m) →
    SimAtI E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m)
  /-- `jmp` (fork F: `SeqTerm.lean`): the edge's moves and the jump. -/
  jmp : ∀ s ctl h a e stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] (.jmp e) stk m) → SimAtI E (.run s ctl h) (.run a [] (.jmp e) stk m)
  /-- `br` (fork F). -/
  br : ∀ s ctl h a w c x y e₁ e₂ stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) →
    SimAtI E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m)
  /-- `ret`: the epilogue, then the caller's code after its call
  (`retInt`) or the environment's return address (`retOut`). -/
  ret : ∀ s ctl h a v stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] (.ret v) stk m) → SimAtI E (.run s ctl h) (.run a [] (.ret v) stk m)
  /-- The environment returns from the pending external call: the
source's `extRet` (its result's upper bits as the code after the call
will zero-extend them), to the continuation (`ContAt`). -/
  extRet : ∀ s sv ra dest ctl h stk m sp hp d ops t',
    Match E (.wait s (.ext sv ra dest :: ctl) h) (.wait stk m sp hp) →
    E.tgt.step (.wait s (.ext sv ra dest :: ctl) h) (some (.extRet d ops)) t' →
    ∃ b s', LblBy E.EM (some (.extRet d ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s'
  /-- The environment calls in: the source's `callIn` (or its contract
  violation `envBad`), to the function's label (`EntryAt`). -/
  callIn : ∀ s ctl h stk m sp hp f d lo top ops t',
    OInv E.I (.wait s ctl h) → Match E (.wait s ctl h) (.wait stk m sp hp) →
    E.tgt.step (.wait s ctl h) (some (.callIn f d lo top ops)) t' →
    ∃ b s', LblBy E.EM (some (.callIn f d lo top ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s'
  /-- The environment makes operations during a pending external call
  (`envStep`): the source's `envStep` (or `envBad`), the call still
  pending. -/
  envStep : ∀ s sv ra dest ctl h stk m sp hp ops t',
    Match E (.wait s (.ext sv ra dest :: ctl) h) (.wait stk m sp hp) →
    E.tgt.step (.wait s (.ext sv ra dest :: ctl) h) (some (.envStep ops)) t' →
    ∃ b s', LblBy E.EM (some (.envStep ops)) b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E t' s'
  /-- The environment ends the process (`exit`, `abort`, after its
  operations): the source's `exit`, `abort` (or `envBad`). -/
  envEnd : ∀ s ctl h stk m sp hp l,
    Match E (.wait s ctl h) (.wait stk m sp hp) → E.tgt.step (.wait s ctl h) l .halted →
    ∃ b s', LblBy E.EM l b ∧ Plus E.src (.wait stk m sp hp) b s' ∧ Match E .halted s'
  /-- `trap`: the `ud2`, the target's trap. -/
  trap : ∀ s ctl h a stk m,
    OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] .trap stk m) → SimAtI E (.run s ctl h) (.run a [] .trap stk m)
  /-- A running state that is to fault (`PFault`): the prologue faults in
  the guard. -/
  pfault : ∀ s ctl h, OInv E.I (.run s ctl h) → PFault E s ctl → SimAtI E (.run s ctl h) .fault
  /-- The open process keeps its invariant. -/
  shape : ShapeStep E.I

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

theorem pend_ext {E : ECtx} {M : DataMem} {stk : List Mx.Frame} {sv ra dest ctl}
    (h : Pend E M stk (.ext sv ra dest :: ctl)) : ∃ c ret is t stk', stk = .pending c ret is t :: stk' := by
  cases h; exact ⟨_, _, _, _, _, rfl⟩

/-- **The environment's turn**, from `extRet` and `callIn`: `exit`,
`abort` and `envIdle` are the source's own. -/
theorem simAt_wait {E : ECtx} (hs : EmitSim E) {s ctl h stk m sp hp} (hi : OInv E.I (.wait s ctl h))
    (hm : Match E (.wait s ctl h) (.wait stk m sp hp)) : SimAt E (.wait s ctl h) (.wait stk m sp hp) := by
  refine Or.inr ⟨1, ?_, ?_, ?_⟩
  · intro hf
    cases ctl with
    | nil => rw [pend_nil hm.1]; exact ⟨_, .refl _, trivial⟩
    | cons _ _ => exact absurd hf (by simp [ECtx.tgt, Open.lts])
  · intro _
    exact .inl ⟨_, _, Open.Step.exit (st := 0) (ops := []) ⟨_, _, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil,
      fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩⟩
  · intro l t' hst
    have hst' := hst
    cases hst with
    | extRet => exact .inl (hs.extRet _ _ _ _ _ _ _ _ _ _ _ _ _ hm hst')
    | callIn => exact .inl (hs.callIn _ _ _ _ _ _ _ _ _ _ _ _ _ hi hm hst')
    | exit => exact .inl (hs.envEnd _ _ _ _ _ _ _ _ hm hst')
    | abort => exact .inl (hs.envEnd _ _ _ _ _ _ _ _ hm hst')
    | envStep => exact .inl (hs.envStep _ _ _ _ _ _ _ _ _ _ _ _ hm hst')
    | envIdle =>
      obtain ⟨c, ret, is, t, stk', rfl⟩ := pend_ext hm.1
      exact .inl ⟨[], _, rfl, plus_one (L := E.src) Mx.Step.envIdle, hm⟩

/-- **The obligations give the big steps.** -/
theorem sim_of {E : ECtx} (hs : EmitSim E) : Sim E.EM E.tgt E.src (Match E) (OInv E.I) := by
  intro t s hi h
  suffices hS : SimAtI E t s ∨ (E.tgt.trap t ∧ E.src.trap s) by
    rcases hS with (h | h) | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  cases s with
  | wrong => exact .inl <| .inl (silentBad_wrong E)
  | envWrong => exact .inl <| .inl (silentBad_envWrong E)
  | fault =>
    cases t with
    | fault => exact .inl <| (simAt_fault E).toI
    | run st ctl hp => exact .inl <| hs.pfault st ctl hp hi h
    | _ => simp only [Match] at h
  | halted =>
    cases t <;> simp only [Match] at h
    exact .inl <| (simAt_halted E).toI
  | trapped =>
    cases t <;> simp only [Match] at h
    exact .inr ⟨trivial, trivial⟩
  | wait stk m sp hp =>
    cases t with
    | wait st ctl hp => exact .inl <| (simAt_wait hs hi h).toI
    | _ => simp only [Match] at h
  | run a code term stk m =>
    cases t with
    | run st ctl hp =>
      cases code with
      | nil =>
        cases term with
        | jmp e => exact .inl <| hs.jmp st ctl hp a e stk m hi h
        | br w c x y e₁ e₂ => exact .inl <| hs.br st ctl hp a w c x y e₁ e₂ stk m hi h
        | ret v => exact .inl <| hs.ret st ctl hp a v stk m hi h
        | trap => exact .inl <| hs.trap st ctl hp a stk m hi h
      | cons i is =>
        cases i with
        | call f args ret => exact .inl <| hs.call st ctl hp a f args ret is term stk m hi h
        | callInd g args ret => exact .inl <| hs.callInd st ctl hp a g args ret is term stk m hi h
        | _ => exact .inl <| hs.instr _ _ _ _ _ _ _ _ _ (by simp) (by simp) hi h
    | _ => simp only [Match] at h

/-! ## The initial states -/

/-- The flat memory of a machine state: its mapped bytes. -/
def flatOf (s : MachineState) : Mx.FMem := byte s.data.dmem

/-- The initial states match: the environment in control, nothing
pending, the same memory, the top of the stack. -/
theorem init_match (E : ECtx) (htop : E.FL.top = E.I.base.top) (s₀ : MachineState)
    (hi : MemShape E.I s₀.data.dmem) :
    Match E (Open.init s₀) (Mx.init E.FL (flatOf s₀)) :=
  ⟨.nil, MemAgree.wait (h := []) ⟨fun _ _ => rfl, fun x h1 h2 => hi.2.1 x h1 h2⟩ _, htop, .slnil⟩

/-- The context of a link of emitted units. -/
def ctxOf (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) (F : Open.Iface) (pl : Placement) : ECtx :=
  { I := Open.image L st F, P := ms, opts := optsOf os, FL := Emit.layout L objs st F, pl, al,
    abiAddr := Open.addrNat L }

/-- **`Emit.correct` from its obligations**, for one context. -/
theorem correct_of_sim {E : ECtx} (hs : EmitSim E) (htop : E.FL.top = E.I.base.top) (s₀ : MachineState)
    (hi : MemShape E.I s₀.data.dmem) :
    RefinesBy E.EM (Open.lts E.I) (Open.init s₀) (Mx.lts E.P E.FL E.O) (Mx.init E.FL (flatOf s₀)) :=
  refines_of_sim (open_clean E.I) hs.shape (sim_of hs) (show OInv E.I (Open.init s₀) from ⟨hi, fun _ hr => by cases hr⟩)
    (init_match E htop s₀ hi)

/-- The loaded machine's stack has the invariant's shape. -/
theorem memShape_init {L : Link.Linked} {st : Link.Linked.Stack} {F : Open.Iface} {s₀ : MachineState}
    (h : Open.LinkLoaded L st F s₀ prof) : MemShape (Open.image L st F) s₀.data.dmem :=
  ⟨h.link.loaded.guard, h.link.loaded.stack, h.link.loaded.last⟩

/-- The top of the stack of `Emit.layout` is the image's. -/
theorem ctx_top (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj) (L : Link.Linked)
    (st : Link.Linked.Stack) (F : Open.Iface) (pl : Placement) :
    (ctxOf os ms al objs L st F pl).FL.top = (ctxOf os ms al objs L st F pl).I.base.top :=
  rfl

/-! ## The statement -/

/-! ## The interface against the selected units

`EmitCorrectStatement` lets the open process's interface `F` be any
interface. `IfaceMx os ms F` states, of the selected units `ms`, what the
proof needs of `F` (and, for the symbols' placement, what the C program's
well-formedness says of the units' declarations); the proofs take `F := ifaceAt .x86_64_linux units foreign`
(`Main.ifaceAt`, `Open.ifaceOf` of the resolved source `srcAt`), and the chain owes `IfaceMx` of it from the lowering
(`Main.iface_lower`, `Main/Compose.lean`, which is `Proof.Iface.ifaceMx_at`), which keeps the C functions'
names, the declared functions' prototypes (intake rejects functions
without one, `Slice.checkFunType`) and the objects' sizes and alignments.
`CommEnv ms foreign F` states, of the units' commons (`isComm`, issue
#1077), by how the link resolves them: the rows of `F` of a name a
foreign definition preempts, and, of a name in common storage, the
alignments of the units' declarations, which do not involve `F`. The chain discharges it as `Main.commEnv_lower`, vacuously
while the lowered units have no commons.
-/

/-- **The interface `F` against the selected units `ms`** (options
`os`): every external function a unit declares and no unit defines is a
foreign function of `F`, and the units' objects are as `F` lists them. -/
structure IfaceMx (os : List Opts) (ms : List Mx.Unit) (F : Open.Iface) : Prop where
  /-- An external function a unit declares and no unit defines is a
  foreign function of `F` (`Open.extNamesOf`: the units' declarations are
  the used ones, `C.usedSyms`). -/
  extDecl : ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), ms[u]? = some un → d ∈ un.decls →
    d.name.internal = false → Mx.findDef ms (Cfg.symOfRef u d.name) = none →
    d.name.name ∈ F.extNames
  /-- A direct call of an external function no unit defines has a
  declaration of the function in its unit, of the call's widths and
  register classes (`Mx.styKey`, `Mx.argKey`), or, for a variadic
  declaration, whose parameters' keys (width and class) are a prefix of
  the call's arguments' keys, with the call's result width and class (emission
  checks it, `callDeclared`; `Lower` emits a direct call with `sigOf?` of
  a type compatible with its declaration's, `Typed.calleeCompat`, or for a
  variadic declaration, of that type extended by the trailing arguments,
  `Slice.callType`). -/
  callDecl : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func) (l : IR.Label) (b : Mx.Block) (k : Nat)
    (f : SymRef) (args : List Mx.Arg) (ret : Option (Bits × Bool × Option Mx.VReg)),
    ms[u]? = some un → fn ∈ un.funcs → fn.block l = some b → b.body[k]? = some (.call f args ret) →
    f.internal = false → Mx.findDef ms (Cfg.symOfRef u f) = none →
    ∃ d ∈ un.decls, d.name = f ∧ (d.sig.params.map Mx.styKey <+: args.map Mx.argKey) ∧
      (d.variadic = false → d.sig.params.map Mx.styKey = args.map Mx.argKey) ∧
      d.sig.ret.map Mx.styKey = ret.map Mx.retKey
  /-- Every function a unit declares without defining it has external
  linkage (intake rejects a used `static` function the unit does not
  define, C17 6.9p3; an unused one is not lowered). -/
  declExt : ∀ (u : Nat) (un : Mx.Unit) (d : Lc.FuncDecl), ms[u]? = some un → d ∈ un.decls → d.name.internal = false
  /-- An external object a unit declares and no unit defines is an object
  of `F` with the declaration's size and alignment (`Open.objsOf`). -/
  objDecl : ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ms[u]? = some un → y ∈ un.globals → y.init = none →
    y.name.internal = false →
    (∀ (u' : Nat) (un' : Mx.Unit) (y' : Lc.Global), ms[u']? = some un' → y' ∈ un'.globals → y'.name = y.name →
      y'.init = none) →
    (y.name.name, y.size, y.align) ∈ F.objs
  /-- An object of internal linkage a unit declares is defined in the unit
  (C17 6.9.2p2: a declaration such as `static int x;` at file scope,
  with no initializer, is a tentative definition). -/
  objLocalDef : ∀ (u : Nat) (un : Mx.Unit) (y : Lc.Global), ms[u]? = some un → y ∈ un.globals →
    y.name.internal = true → ∃ y' ∈ un.globals, y'.name = y.name ∧ y'.init.isSome
  /-- The declarations of one object have one size (`C.Linked.WF.sameSize`). -/
  sameSize : ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), ms[u]? = some un → ms[u']? = some un' →
    y ∈ un.globals → y' ∈ un'.globals → Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y.size = y'.size
  /-- Every declaration's alignment is positive and divides a stored
  definition's (`C.Linked.WF.alignDef`; a common, `isComm`, is not one
  here: whether it is the definition depends on the link, `CommEnv`). -/
  alignDiv : ∀ (u u' : Nat) (un un' : Mx.Unit) (y y' : Lc.Global), ms[u]? = some un → ms[u']? = some un' →
    y ∈ un.globals → y' ∈ un'.globals → Cfg.symOfRef u y.name = Cfg.symOfRef u' y'.name → y'.init.isSome →
    isComm y' = false → 0 < y.align ∧ y.align ∣ y'.align
  /-- No symbol is an object of one unit and a function of another
  (`C.Linked.WF.oneKind`). -/
  oneKind : ∀ (u u' : Nat) (un un' : Mx.Unit) (y : Lc.Global) (r : SymRef), ms[u]? = some un → ms[u']? = some un' →
    y ∈ un.globals → (r ∈ un'.decls.map (·.name) ∨ r ∈ un'.funcs.map (·.name)) →
    Cfg.symOfRef u y.name ≠ Cfg.symOfRef u' r

/-- **The interface of the units' commons** (issue #1077), for the
foreign components `foreign`: what `F` and the units' declarations
give a name some unit has a common of (`isComm`), by which definition
the link resolves it to. In a successful `linkWith` a strong regular row
of the name preempts the commons; with none, the commons share one
common storage. These are the source's facts for `F = ifaceOf (srcAt ..)`,
whose source rewrites each common a foreign regular definition provides
into a declaration (`overriddenCommons`, `C.Linked.overrideCommons`),
and each common our own definition shadows (`srcJ`), given that the
units are the lowered source's, that the link succeeds, and that the
resolved source is well formed (`C.Linked.WF`: `alignDef`, `commons`);
`F` alone gives no alignment of the commons in storage. -/
structure CommEnv (ms : List Mx.Unit) (foreign : List Link.Component) (F : Open.Iface) : Prop where
  /-- A foreign strong regular definition of the name: every external
  global of the units of the name, a common or a declaration, is an
  object of `F` with its own size and alignment (the environment's
  object, every declaration of which the loader checks, `declsFit`). -/
  env : ∀ (u : Nat) (un : Mx.Unit) (x : Lc.Global), ms[u]? = some un → x ∈ un.globals → x.name.internal = false →
    (∃ (u' : Nat) (un' : Mx.Unit) (y : Lc.Global), ms[u']? = some un' ∧ y ∈ un'.globals ∧ isComm y = true ∧
      y.name.name = x.name.name) →
    (∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = x.name.name ∧ d.form = .regular ∧ d.weak = false) →
    (x.name.name, x.size, x.align) ∈ F.objs
  /-- No foreign strong regular definition of the name and no unit's
  stored object of the same linked symbol: the commons are the
  definition, and every global of the units of the same linked symbol
  (`Cfg.symOfRef`; an internal object of another unit is another
  symbol) has a positive alignment dividing the commons'
  (`C.Linked.WF.alignDef` and `WF.commons` over the resolved source). -/
  storageAlign : ∀ (u u' : Nat) (un un' : Mx.Unit) (x y : Lc.Global), ms[u]? = some un → ms[u']? = some un' →
    x ∈ un.globals → y ∈ un'.globals → isComm y = true → Cfg.symOfRef u x.name = Cfg.symOfRef u' y.name →
    (¬ ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = y.name.name ∧ d.form = .regular ∧ d.weak = false) →
    (∀ (u'' : Nat) (un'' : Mx.Unit) (y' : Lc.Global), ms[u'']? = some un'' → y' ∈ un''.globals →
      Cfg.symOfRef u'' y'.name = Cfg.symOfRef u' y.name → (stored y').isNone) →
    0 < x.align ∧ x.align ∣ y.align

/-- **`Emit.correct`, its statement** (the former chain field `emit_correct` without the
`WF` conjunct, for the units `ms` with options `os`): the units
emit to `objs` with an assignment `al` valid for each of their functions
(`Assignment.Valid`: injective, registers only from `allocatable`), which, placed at `bases`, link with
foreign components into `L`, loaded with interface `F`; then the open
process of `L` refines `Mx.lts` of the units under `Emit.layout`, from
the loaded machine's memory and the layout's top of the stack, through
the boundary relation with the link's volatile ranges
(`Open.volRangesOf`, which are `Emit.layout`'s, `ECtx.X`).

The ranges may be nonempty: every access an ordinary instruction makes
is shown to touch none of them (`AccA`, threaded through `WpA` and
`OReachIn` at every machine-memory site). The one premise about them is
that no byte lies in the stack (`Placed.volsOff`), which makes the
stack's accesses avoid them (`Placed.spanAvoid_stack`); the chain
discharges it from the layout's well-formedness
(`Bridge.FlatLayout.WF.volB_stack`). -/
def EmitCorrectStatement : Prop :=
  ∀ (prof : Link.Profile) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj) (bases : List (List Nat))
    (foreign : List Link.Component) (L : Link.Linked) (st : Link.Linked.Stack)
    (F : Open.Iface) (s₀ : MachineState),
    (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs → (∀ m ∈ ms, m.Ok) →
    (∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f) →
    os.length = ms.length → bases.length = objs.length →
    (∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
    (∀ c ∈ foreign, c.foreign = true) →
    LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L →
    Open.LinkLoaded L st F s₀ prof → IfaceMx os ms F → CommEnv ms foreign F →
    (∀ x, st.stackLo ≤ x → x < st.top → (Emit.layout L objs st F).volB x = false) →
    RefinesBy (Abi.EvMatch ⟨Open.addrNat L, Open.volRangesOf L st F⟩) (Open.lts (Open.image L st F)) (Open.init s₀)
      (Mx.lts ms (Emit.layout L objs st F) (.windows (Emit.layout L objs st F))) (Mx.init (Emit.layout L objs st F) (flatOf s₀))

/-- **The reduction**: `Emit.correct` follows from a placement with the
obligations for every link of emitted units. The obligations may assume
`WriteWZext` (`Proof/Emit/SeqInstr.lean`: `setW` zero-extends), which
`writeWZext` proves (lane D's 6a8cbd8). -/
theorem correct_of_sims (hw : WriteWZext)
    (h : WriteWZext → ∀ (prof : Link.Profile) (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj)
      (bases : List (List Nat)) (foreign : List Link.Component) (L : Link.Linked)
      (st : Link.Linked.Stack) (F : Open.Iface) (s₀ : MachineState),
      (os.zip ms).mapM (fun p => emit p.1 p.2 al) = .ok objs → (∀ m ∈ ms, m.Ok) →
      (∀ m ∈ ms, ∀ f ∈ m.funcs, (al f).Valid f) →
      os.length = ms.length → bases.length = objs.length →
      (∀ (i : Nat) (o : Obj) (b : List Nat), objs[i]? = some o → bases[i]? = some b → b.length = o.sections.length) →
      (∀ c ∈ foreign, c.foreign = true) →
      LinkOut ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) L →
      Open.LinkLoaded L st F s₀ prof → IfaceMx os ms F → CommEnv ms foreign F →
      (∀ x, st.stackLo ≤ x → x < st.top → (Emit.layout L objs st F).volB x = false) →
      ∃ pl, EmitSim (ctxOf os ms al objs L st F pl)) :
    EmitCorrectStatement := by
  intro prof os ms al objs bases foreign L st F s₀ he hok hv hl hb hbs hf hL hld hif hce hvo
  obtain ⟨pl, hs⟩ := h hw prof os ms al objs bases foreign L st F s₀ he hok hv hl hb hbs hf hL hld hif hce hvo
  exact correct_of_sim hs (ctx_top os ms al objs L st F pl) s₀ (memShape_init hld)

end VerifiedCC.Proof.Emit
