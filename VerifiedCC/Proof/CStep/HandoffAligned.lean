/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.HandoffFrame

/-!
# One view per waiting context (#699, the second view)

A memory keeps, for each context that waits for the environment, the
shared view taken when control last passed to the environment in it
(`Mem.handoffViews`, innermost first): a call out (`CallStep.external`)
and an `asm` block (`Step.asmEnter`, `Step.asmS0`) push one
(`Mem.pushView`), the response that ends them (`Step.extRet`,
`Step.asmRet`) pops it (`Mem.popView`), and a return to the environment
(`Step.retOut`) replaces the innermost (`Mem.recordRet`). The contracts
receive the innermost (`Mem.lastView`). **`HandoffAligned`** says the
stack of views is in step with the stack of waiting contexts: a state's
memory has one view per pending external call or `asm` block in its
stack (`waitDepth`), plus one for the top-level caller.

* every memory operation of the semantics keeps the views (`hv_*`, one
  per memory function and relation execution continues with, in
  `HandoffFrame.lean`): only `Mem.pushView`, `Mem.popView` and
  `Mem.recordRet` change them;
* every step of the open semantics keeps the alignment
  (`handoffAligned_step`): the steps that push a pending or `asm` frame
  push a view, those that pop one pop it, a return replaces the
  innermost, and no other step changes the frames' kinds
  (`waitDepth_recordEv`);
* the open semantics' initial states are aligned
  (`handoffAligned_init`, from `InitMem.handoffViews`: the one view is
  the startup memory's), so every state reachable from startup is
  (`handoffAligned_reachable`);
* the same for the closed semantics (`cHandoffAligned_reachable`).

So in every reachable state the views are never empty
(`handoffViews_ne_nil`), and the view a contract receives is the
innermost one recorded (`lastView_eq_head`), not the empty view
`Mem.lastView` falls back to.

`CallInTotal` and `CImplementsFrom` (`CallSpec.lean`) quantify over any
waiting memory `m`, so they include memories whose views are not aligned
with their stack (none, or too many). Such a memory is not reachable
from startup (`handoffAligned_reachable`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem

/-! ### The alignment invariant -/

/-- The number of contexts in a stack that wait for the environment: its
pending external calls and `asm` blocks. -/
def waitDepth : List Frame → Nat
  | [] => 0
  | .internal .. :: stk => waitDepth stk
  | .pending .. :: stk => waitDepth stk + 1
  | .asm .. :: stk => waitDepth stk + 1

@[simp] theorem waitDepth_nil : waitDepth [] = 0 := rfl
@[simp] theorem waitDepth_internal (e c k a) (stk : List Frame) :
    waitDepth (.internal e c k a :: stk) = waitDepth stk := rfl
@[simp] theorem waitDepth_pending (f args hist rt e c k a) (stk : List Frame) :
    waitDepth (.pending f args hist rt e c k a :: stk) = waitDepth stk + 1 := rfl
@[simp] theorem waitDepth_asm (info ins hist rs ds k a) (stk : List Frame) :
    waitDepth (.asm info ins hist rs ds k a :: stk) = waitDepth stk + 1 := rfl

/-- Recording an event keeps the kinds of the frames. -/
@[simp] theorem waitDepth_recordEv : ∀ (stk : List Frame) (ev : Event), waitDepth (recordEv stk ev) = waitDepth stk
  | [], _ => rfl
  | .internal e c k a :: stk, ev => by simp [recordEv, waitDepth_recordEv stk ev]
  | .pending .. :: _, _ => rfl
  | .asm .. :: _, _ => rfl

/-- Recording a list of events keeps the kinds of the frames. -/
@[simp] theorem waitDepth_foldl_recordEv : ∀ (evs : List Event) (stk : List Frame),
    waitDepth (evs.foldl recordEv stk) = waitDepth stk
  | [], _ => rfl
  | ev :: evs, stk => by simp [List.foldl, waitDepth_foldl_recordEv evs]

/-- **One view per waiting context** (#699): a state's memory has as many
views at the last handoffs (`Mem.handoffViews`) as its stack has
pending external calls and `asm` blocks (`waitDepth`), plus the
top-level caller's. The state inside a `State.emit` is the one judged. A
state with no memory (`wrong`, `envWrong`, `halted`, `trapped`, `refused`) is
aligned. -/
def HandoffAligned : State → Prop
  | .stmt _ _ _ stk m | .expr _ _ _ _ stk m | .ret _ _ _ stk m | .wait stk m =>
    m.handoffViews.length = waitDepth stk + 1
  | .emit _ s => HandoffAligned s
  | .wrong | .envWrong | .halted | .trapped | .refused => True

theorem callStep_handoffAligned {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) (ha : m.handoffViews.length = waitDepth stk + 1) :
    HandoffAligned s := by
  cases h <;> hv_sat <;> simp_all [HandoffAligned]

theorem handoffAligned_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s')
    (ha : HandoffAligned s) : HandoffAligned s' := by
  cases h
  case call => exact callStep_handoffAligned ‹CallStep _ _ _ _ _ _ _ _ _ _ _› ha
  all_goals hv_sat
  all_goals first
    | (simp_all [HandoffAligned]; done)
    | (simp_all [HandoffAligned]; omega)
    | (split <;> simp_all [HandoffAligned])

/-- Every state of an execution of the open semantics from an aligned one
is aligned. -/
theorem handoffAligned_star {L : Linked} {E : EnvSpec} {c c' : State × List Event} {t : List Event}
    (h : Star (openLTS L E) c t c') (ha : HandoffAligned c.1) : HandoffAligned c'.1 := by
  induction h with
  | refl => exact ha
  | step hs _ ih => obtain ⟨hs, -⟩ := hs; exact ih (handoffAligned_step hs ha)

/-- The initial states of the open semantics are aligned: a startup
memory has one view, the top-level caller's (`InitMem.handoffViews`),
and nothing is pending. -/
theorem handoffAligned_init {L : Linked} {c : State × List Event} (h : openInit L c) : HandoffAligned c.1 := by
  obtain ⟨-, -, m, hm, (⟨-, h1⟩ | ⟨-, h1⟩)⟩ := h <;> rw [h1]
  · simp [HandoffAligned, hm.handoffViews]
  · trivial

/-- **Every state reachable from startup in the open semantics is
aligned**: one view per waiting context. -/
theorem handoffAligned_reachable {L : Linked} {E : EnvSpec} {c₀ c : State × List Event} {t : List Event}
    (h₀ : openInit L c₀) (h : Star (openLTS L E) c₀ t c) : HandoffAligned c.1 :=
  handoffAligned_star h (handoffAligned_init h₀)

/-- In an aligned state the views are never empty. -/
theorem handoffViews_ne_nil {m : Mem} {stk : List Frame} (h : m.handoffViews.length = waitDepth stk + 1) :
    m.handoffViews ≠ [] := by
  intro he; rw [he] at h; simp at h

/-- **The view a contract receives is the innermost recorded** in an
aligned state, not `Mem.lastView`'s fallback. -/
theorem lastView_eq_head {m : Mem} {stk : List Frame} (h : m.handoffViews.length = waitDepth stk + 1) :
    ∃ vs, m.handoffViews = m.lastView :: vs := by
  unfold Mem.lastView
  cases hv : m.handoffViews with
  | nil => exact absurd hv (handoffViews_ne_nil h)
  | cons v vs => exact ⟨vs, rfl⟩

/-! ### The closed semantics -/

theorem hv_argStrs {m m' : Mem} {args bs} (h : ArgStrs m args m' bs) : m'.handoffViews = m.handoffViews := by
  induction h <;> hv_sat <;> hv_close
theorem hv_argsMem {m m' : Mem} {args argv} (h : ArgsMem m args m' argv) : m'.handoffViews = m.handoffViews := by
  cases h <;> hv_sat <;> hv_close

/-- The alignment of a state of the closed semantics: before startup,
the top-level caller's view only. -/
def CHandoffAligned : CState → Prop
  | .start m _ => m.handoffViews.length = 1
  | .run s _ => HandoffAligned s

theorem cHandoffAligned_step {L : Linked} {E : EnvSpec} {c l c'} (h : CStep L E c l c') (ha : CHandoffAligned c) :
    CHandoffAligned c' := by
  cases h with
  | boot hA _ _ hB =>
    simp only [CHandoffAligned] at ha ⊢
    simp [HandoffAligned, hv_bindParams hB, hv_argsMem hA, ha]
  | bootParamsUB | bootUB => trivial
  | step hs => exact handoffAligned_step hs ha
  | mainRet hs _ =>
    have := handoffAligned_step hs ha
    simp only [CHandoffAligned, HandoffAligned, exitFrame, waitDepth_pending, waitDepth_nil, hvf_recordRet,
      List.length_cons, List.length_tail] at this ⊢
    omega
  | mainRetUB | mainRetCompUB => trivial

theorem cHandoffAligned_star {L : Linked} {E : EnvSpec} {c c' : CState} {t : List Event}
    (h : Star (closedLTS L E) c t c') (ha : CHandoffAligned c) : CHandoffAligned c' := by
  induction h with
  | refl => exact ha
  | step hs _ ih => exact ih (cHandoffAligned_step hs ha)

/-- **Every state reachable from startup in the closed semantics is
aligned.** -/
theorem cHandoffAligned_reachable {L : Linked} {E : EnvSpec} {c₀ c : CState} {t : List Event}
    (h₀ : closedInit L c₀) (h : Star (closedLTS L E) c₀ t c) : CHandoffAligned c := by
  obtain ⟨-, m, args, hm, -, -, rfl⟩ := h₀
  exact cHandoffAligned_star h (by simp [CHandoffAligned, hm.handoffViews])

end VerifiedCC.Proof.CStep
