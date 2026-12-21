/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.BSim
import VerifiedCC.Proof.Opt.TEq
import VerifiedCC.Proof.Opt.PassTests

/-!
# Tests of the passes' simulations and of `Opt.TEq`

On `PassTests`' small systems: a target that terminates at once
(`tgtT`) against a source that takes one silent step into undefined
behaviour (`srcU`). With that step unmarked, an `Opt.BSim` exists and
gives the escape; with it marked, none can (it would give the refinement
`no_ub_escape` refutes); and no `Opt.MxBSim` exists either, since an `Mx`
simulation takes no escape. A target undefined at once against the same
source has an `MxBSim`: an exact match is no escape. `TEq` relates two
states whose temporaries differ only outside the correspondence's live
set, and not two with different memories; a pending external call's
frames are related and agree on its return's shape. An eventful failing
step is an escape only unmarked, and an environment violation reached
by an event matches itself exactly, and is a genuine escape for a
target that terminates; a target resource fault needs no source fault;
a silently looping target has no simulation against a source with no
step, and a reactive one matches a source with silent steps between its
events;
and a suspended frame's differing live temporary is related once both
destinations receive the value.
-/

namespace VerifiedCC.Proof.Opt.SimTests

open VerifiedCC.Sem VerifiedCC.Proof.Opt.PassTests

/-- The unmarked step of `srcU` into undefined behaviour is a genuine
failure. -/
theorem srcU_bad : Opt.BadAfter srcU (fun _ => False) false [] :=
  .inl ⟨[], none, false, true, .refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl, id⟩

/-- An `Opt.BSim` with the step unmarked. -/
def simGenuine : Opt.BSim (fun _ => False) tgtT srcU where
  R _ _ s := s = false
  final h _ := by subst h; exact .inl srcU_bad
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ h := h.elim
  progress _ h _ _ := (h trivial).elim
  step _ h := h.elim

theorem genuine_refines : Opt.Refines (fun _ => False) tgtT () srcU false :=
  simGenuine.refines (i := 0) rfl

/-- **With the step marked, no `Opt.BSim` relates the starts.** -/
theorem no_bsim_marked (sim : Opt.BSim (fun _ => True) tgtT srcU) {i : Nat} (h : sim.R i () false) : False :=
  no_ub_escape (sim.refines h)

/-- **No `Opt.MxBSim` relates them either**: it takes no escape. -/
theorem no_mxbsim (sim : Opt.MxBSim tgtT srcU) {i : Nat} (h : sim.R i () false) : False :=
  no_ub_escape (sim.refines_all h _)

/-- An exact undefined-behaviour match is an `MxBSim`. -/
def simExact : Opt.MxBSim tgtU srcU where
  R _ _ s := s = false
  final _ h := h.elim
  ub h _ := by subst h; exact ⟨true, .step (l := none) ⟨rfl, rfl, rfl⟩ (.refl _), rfl⟩
  envBad _ h := h.elim
  trap _ h := h.elim
  progress _ _ hu _ := (hu trivial).elim
  step _ h := h.elim

example : Opt.Refines (fun _ => True) tgtU () srcU false := simExact.refines_all (i := 0) rfl _

/-! ### An eventful failing step, under both markings

`srcW` (`PassTests`) emits `()` and enters undefined behaviour in one
step; `tgtV` emits `()` and terminates. With the failing step's state
unmarked, an `Opt.BSim` takes the escape after the event; with it marked
(as `ModelOnly gs` marks `Cfg.Step.callInUB`'s waiting state), none
relates the starts. -/

/-- No genuine failure of a system without environment violations when
every state is marked. -/
theorem badAfter_marked {σ : Type} {S : LTS σ _root_.Unit} (hS : ∀ s, ¬ S.envBad s) {s : σ} {tr : List _root_.Unit} :
    ¬ Opt.BadAfter S (fun _ => True) s tr := by
  rintro (⟨_, _, _, _, _, _, _, _, hm⟩ | ⟨_, _, he⟩)
  · exact hm trivial
  · exact hS _ he

/-- The escape after the event, with the step unmarked. -/
def simEvent : Opt.BSim (fun _ => False) tgtV srcW where
  R _ t s := t = false ∧ s = false
  final h hf := by obtain ⟨rfl, -⟩ := h; cases hf
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ h := h.elim
  progress h _ _ _ := by
    obtain ⟨rfl, -⟩ := h
    exact .inr (.inr (.inr (.inr ⟨some (), true, rfl, rfl, rfl⟩)))
  step h hs := by
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := hs
    exact .inr (.inl (.inl ⟨[], some (), false, true, .refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl, id⟩))

example : Opt.Refines (fun _ => False) tgtV false srcW false := simEvent.refines (i := 0) ⟨rfl, rfl⟩

/-- **With the step marked, no `Opt.BSim` relates the starts**: the
target's step needs a genuine failure or a match, and a matched final
state needs a source that terminates, which `srcW` never does. -/
theorem no_bsim_event (sim : Opt.BSim (fun _ => True) tgtV srcW) {i : Nat} (h : sim.R i false false) : False := by
  have hS : ∀ s, ¬ srcW.envBad s := fun _ h => h
  rcases sim.step h (⟨rfl, rfl, rfl⟩ : tgtV.step false (some ()) true) with hb | hb | ⟨i', s', h', -⟩
  · exact badAfter_marked hS hb
  · exact badAfter_marked hS hb
  · rcases sim.final h' rfl with hb | ⟨_, _, hf⟩
    · exact badAfter_marked hS hb
    · exact hf

/-! ### An exact match of an environment violation

`envL` takes an event into an environment violation, a terminal state
that is neither final nor undefined; the identity relates it to itself
as an `Opt.MxBSim`, `progress` not being asked there. -/

def envL : LTS Bool _root_.Unit :=
  { step := fun s l s' => s = false ∧ l = some () ∧ s' = true, final := fun _ => False, ub := fun _ => False,
    envBad := fun s => s = true }

def simEnvId : Opt.MxBSim envL envL where
  R _ t s := t = s
  final _ h := h.elim
  ub _ h := h.elim
  envBad h he := by subst h; exact ⟨_, .refl _, he⟩
  trap _ h := h.elim
  progress {_ t _} _ _ _ he := by
    cases t with
    | false => exact .inr (.inr (.inr ⟨some (), true, rfl, rfl, rfl⟩))
    | true => exact absurd rfl he
  step {_ t _ l t'} h hs := by
    subst h
    exact ⟨0, t', rfl, .inl (by simpa using Plus.step (L := envL) hs (.refl t'))⟩

example : Opt.Refines (fun _ => True) envL false envL false := simEnvId.refines_all (i := 0) rfl _

/-- A target that emits the event and terminates (`tgtV`) against `envL`,
with every source state marked: the marking governs only steps into
undefined behaviour, and the environment violation after the event is a
genuine escape. -/
def simEnvEscape : Opt.BSim (fun _ => True) tgtV envL where
  R _ t s := t = false ∧ s = false
  final h hf := by obtain ⟨rfl, -⟩ := h; cases hf
  ub _ h := h.elim
  envBad h he := by obtain ⟨rfl, -⟩ := h; cases he
  trap _ h := h.elim
  progress h _ _ _ := by
    obtain ⟨rfl, -⟩ := h
    exact .inr (.inr (.inr (.inr ⟨some (), true, rfl, rfl, rfl⟩)))
  step h hs := by
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := hs
    exact .inr (.inl (.inr ⟨true, .step (l := some ()) ⟨rfl, rfl, rfl⟩ (.refl true), rfl⟩))

example : Opt.Refines (fun _ => True) tgtV false envL false := simEnvEscape.refines (i := 0) ⟨rfl, rfl⟩

/-! ### Infinite executions

A target that loops silently (`tgtLoop`) is related by no `Opt.BSim` to
a source with no step (`srcStop`), every state marked: each target step
would need the rank to fall forever. A target that emits an event at
each step (`tgtReact`) is related to a source taking a silent step
between its events (`srcReact`) by an `Opt.MxBSim`. -/

def tgtLoop : LTS _root_.Unit _root_.Unit := { step := fun _ l _ => l = none, final := fun _ => False, ub := fun _ => False }
def srcStop : LTS _root_.Unit _root_.Unit := { step := fun _ _ _ => False, final := fun _ => True, ub := fun _ => False }

theorem no_bsim_loop (sim : Opt.BSim (fun _ => True) tgtLoop srcStop) : ∀ i, ¬ sim.R i () () := by
  have hS : ∀ s, ¬ srcStop.envBad s := fun _ h => h
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro h
    rcases sim.step h (show tgtLoop.step () none () from rfl) with hb | hb | ⟨i', s', h', hp | ⟨-, hi⟩⟩
    · exact badAfter_marked hS hb
    · exact badAfter_marked hS hb
    · have hno : ∀ {tr : List _root_.Unit} {s'' : _root_.Unit}, Plus srcStop () tr s'' → False := by
        intro tr s'' hp; cases hp with | step h _ => exact h
      exact hno hp
    · exact ih i' hi h'

def tgtReact : LTS _root_.Unit _root_.Unit := { step := fun _ l _ => l = some (), final := fun _ => False, ub := fun _ => False }
def srcReact : LTS Bool _root_.Unit :=
  { step := fun s l s' => (s = false ∧ l = some () ∧ s' = true) ∨ (s = true ∧ l = none ∧ s' = false),
    final := fun _ => False, ub := fun _ => False }

def simReact : Opt.MxBSim tgtReact srcReact where
  R _ _ _ := True
  final _ h := h.elim
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ h := h.elim
  progress _ _ _ _ := .inr (.inr (.inr ⟨some (), (), rfl⟩))
  step {_ _ s l _} _ hs := by
    have hl : l = some () := hs
    subst hl
    cases s with
    | false => exact ⟨0, true, trivial, .inl (.step (l := some ()) (.inl ⟨rfl, rfl, rfl⟩) (.refl true))⟩
    | true =>
      exact ⟨0, true, trivial, .inl (.step (l := none) (.inr ⟨rfl, rfl, rfl⟩)
        (.step (l := some ()) (.inl ⟨rfl, rfl, rfl⟩) (.refl true)))⟩

example : Opt.Refines (fun _ => True) tgtReact () srcReact false := simReact.refines_all (i := 0) trivial _

/-! ### Traps and stuck states

A target that traps at once (`tgtTrap`), or is stuck at once
(`tgtStuck`), against `srcU`, whose only outcome is a marked step into
undefined behaviour: no `Opt.BSim` relates the starts. Each matches
itself exactly, as an `Opt.MxBSim`. -/

def tgtTrap : LTS _root_.Unit _root_.Unit :=
  { step := fun _ _ _ => False, final := fun _ => False, ub := fun _ => False, trap := fun _ => True }
def tgtStuck : LTS _root_.Unit _root_.Unit := { step := fun _ _ _ => False, final := fun _ => False, ub := fun _ => False }

theorem srcU_not_stuck (s : Bool) : ¬ srcU.Stuck s := by
  rintro ⟨-, hu, -, -, -, hs⟩
  cases s with
  | false => exact hs none true ⟨rfl, rfl, rfl⟩
  | true => exact hu rfl

theorem no_bsim_trap (sim : Opt.BSim (fun _ => True) tgtTrap srcU) {i : Nat} (h : sim.R i () false) : False := by
  have hS : ∀ s, ¬ srcU.envBad s := fun _ h => h
  rcases sim.trap h trivial with hb | ⟨_, _, ht⟩
  · exact badAfter_marked hS hb
  · exact ht

theorem no_bsim_stuck (sim : Opt.BSim (fun _ => True) tgtStuck srcU) {i : Nat} (h : sim.R i () false) : False := by
  have hS : ∀ s, ¬ srcU.envBad s := fun _ h => h
  rcases sim.progress h id id id with hb | ⟨s', -, hst⟩ | hf | ht | ⟨_, _, hs⟩
  · exact badAfter_marked hS hb
  · exact srcU_not_stuck s' hst
  · exact hf
  · exact ht
  · exact hs

def simTrapId : Opt.MxBSim tgtTrap tgtTrap where
  R _ _ _ := True
  final _ h := h.elim
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ ht := ⟨(), .refl _, ht⟩
  progress _ _ _ _ := .inr (.inr (.inl trivial))
  step _ h := h.elim

def simStuckId : Opt.MxBSim tgtStuck tgtStuck where
  R _ _ _ := True
  final _ h := h.elim
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ h := h.elim
  progress _ _ _ _ := .inl ⟨(), .refl _, id, id, id, id, id, fun _ _ h => h⟩
  step _ h := h.elim

example : Opt.Refines (fun _ => True) tgtTrap () tgtTrap () := simTrapId.refines_all (i := 0) trivial _
example : Opt.Refines (fun _ => True) tgtStuck () tgtStuck () := simStuckId.refines_all (i := 0) trivial _

/-! ### A target resource fault

`tgtF` emits the event, then faults (a stack probe's); `srcF` emits it,
then terminates. The `Opt.MxBSim` takes the fault without a source
fault, as the refinement permits. -/

def tgtF : LTS Bool _root_.Unit :=
  { step := fun s l s' => s = false ∧ l = some () ∧ s' = true, final := fun _ => False, ub := fun _ => False,
    fault := fun s => s = true }
def srcF : LTS Bool _root_.Unit :=
  { step := fun s l s' => s = false ∧ l = some () ∧ s' = true, final := fun s => s = true, ub := fun _ => False }

def simFault : Opt.MxBSim tgtF srcF where
  R _ t s := t = s
  final _ h := h.elim
  ub _ h := h.elim
  envBad _ h := h.elim
  trap _ h := h.elim
  progress {_ t _} _ _ _ _ := by
    cases t with
    | false => exact .inr (.inr (.inr ⟨some (), true, rfl, rfl, rfl⟩))
    | true => exact .inr (.inl rfl)
  step {_ t _ l t'} h hs := by
    subst h
    exact ⟨0, t', rfl, .inl (by simpa using Plus.step (L := srcF) hs (.refl t'))⟩

example : Opt.Refines (fun _ => True) tgtF false srcF false := simFault.refines_all (i := 0) rfl _

/-! ## `TEq` -/

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- Two temporaries agree only where the correspondence asks: here, at
every point, temporary 0. -/
def onlyZero : Corr where
  fn _ f := f
  pt _ body' term' body term := body' = body ∧ term' = term
  live _ _ _ x := x = ⟨.cint, ⟨0⟩⟩

variable (a : Act) (m m' : C.Mem) (log : List C.Event)

/-- `a` with temporary 1 changed. -/
def a₁ : Act := { a with temps := a.temps.set ⟨.cint, ⟨1⟩⟩ (.int 7) }

theorem teq_dead_temp : Opt.TEq onlyZero (.run [] .trap (a₁ a) [] m, log) (.run [] .trap a [] m, log) :=
  ⟨.run ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => by subst hx; simp [a₁, Temps.set]⟩ .nil, rfl⟩

/-- Different memories are never related. -/
theorem teq_mem (h : m' ≠ m) : ¬ Opt.TEq onlyZero (.run [] .trap a [] m', log) (.run [] .trap a [] m, log) := by
  rintro ⟨hs, -⟩
  cases hs
  exact h rfl

/-- Nor are temporaries that differ where the correspondence asks. -/
theorem teq_live (h : a.temps ⟨.cint, ⟨0⟩⟩ ≠ .int 7) :
    ¬ Opt.TEq onlyZero (.run [] .trap { a with temps := a.temps.set ⟨.cint, ⟨0⟩⟩ (.int 7) } [] m, log)
      (.run [] .trap a [] m, log) := by
  rintro ⟨hs, -⟩
  cases hs with
  | run hr _ => exact h (by have := hr.temps _ rfl; simpa [Temps.set] using this.symm)

/-- A suspended internal call's frames: related for every returned
value, its destination receiving it. -/
example (dst : ATemp) : Opt.StkRel onlyZero [.internal (some dst) [] .trap (a₁ a)] [.internal (some dst) [] .trap a] := by
  refine .cons (.internal fun v => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => ?_⟩) .nil
  subst hx
  simp only [Act.setDst, a₁, Temps.set]
  split <;> simp_all

/-- A suspended call whose live temporary 0 differs before the return:
both frames install the returned value into temporary 0, so the
continuations relate. With the output's result going to temporary 1
instead, the difference survives and the frames are not related. -/
def a₀ : Act := { a with temps := a.temps.set ⟨.cint, ⟨0⟩⟩ (.int 7) }

def t0 : ATemp := ⟨.cint, ⟨0⟩⟩

example : Opt.StkRel onlyZero [.internal (some t0) [] .trap (a₀ a)] [.internal (some t0) [] .trap a] := by
  refine .cons (.internal fun v => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => ?_⟩) .nil
  subst hx
  simp [Act.setDst, Temps.set, t0]

example : ¬ Opt.StkRel onlyZero [.internal (some ⟨.cint, ⟨1⟩⟩) [] .trap (a₀ a)] [.internal (some t0) [] .trap a] := by
  intro h
  cases h with
  | cons hf _ =>
    cases hf with
    | internal hs =>
      have := (hs (.int 8)).temps t0 rfl
      simp [Act.setDst, Temps.set, a₀, t0] at this

/-- A suspended external call of result type `int`, whose caller has
temporary 1 changed: related, and its return's shape rule agrees. -/
def pend (a : Act) (dst : ATemp) : List Frame := [.pending "f" [] [] (some ⟨.cint, false⟩) (some dst) [] .trap a]

/-- The same call with a pointer result. -/
def pendP (a : Act) (dst : ATemp) : List Frame := [.pending "f" [] [] (some ⟨.ptr, false⟩) (some dst) [] .trap a]

theorem pendP_rel (dst : ATemp) : Opt.StkRel onlyZero (pendP (a₁ a) dst) (pendP a dst) := by
  refine .cons (.pending fun v => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => ?_⟩) .nil
  subst hx
  simp only [Act.setDst, a₁, Temps.set]
  split <;> simp_all

theorem pend_rel (dst : ATemp) : Opt.StkRel onlyZero (pend (a₁ a) dst) (pend a dst) := by
  refine .cons (.pending fun v => ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, fun x hx => ?_⟩) .nil
  subst hx
  simp only [Act.setDst, a₁, Temps.set]
  split <;> simp_all

/-- A return the environment makes to the source, its operations
permitted and its result (a pointer, say, decoded after an allocation of
the environment's) converted in the resulting memory, is one it makes to
the output, into related running states. -/
example (dst : ATemp) {m m₁ m₂ : C.Mem} {r : Option C.AbiVal} {ops} {v : C.Val} {E : C.EnvSpec}
    (hops : m.EnvOps (E.area log) ops m₁) (habi : OfAbiRet m₁ (some ⟨.ptr, false⟩) r m₂ v)
    (hbr : ¬ C.RetBreach log m₁) :
    ∃ s', Step instrSem [] E log (.wait (pendP (a₁ a) dst) m) (some (.extRet r ops)) s' ∧
      Opt.SRel onlyZero s' (.run [] .trap (a.setDst (some dst) v) [] m₂.popView) :=
  (pendP_rel a dst).extRet hops habi hbr

/-- A 32-bit integer result has the shape of `int`, on both stacks. -/
example (dst : ATemp) : RetShape (pend (a₁ a) dst) (some (.mk 32 0)) :=
  ((pend_rel a dst).retShape _).mpr rfl

/-- A 64-bit one has not, on either. -/
example (dst : ATemp) : ¬ RetShape (pend (a₁ a) dst) (some (.mk 64 0)) := by
  intro h
  have h' := ((pend_rel a dst).retShape _).mp h
  simp [pend, RetShape, RetFits, shapeOf, C.AbiVal.shape, Bits.n] at h'

end VerifiedCC.Proof.Opt.SimTests
