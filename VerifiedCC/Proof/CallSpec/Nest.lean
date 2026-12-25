/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CallSpec.EnvClosed

/-!
# Invocation nesting and the stack (#240 S2)

How the open semantics' stack tracks the invocations of the units. A
call in (`Event.callIn`) opens an invocation and its matching return
(`Event.retOut`) closes it; the stack does not count them, but it counts
the environment's turns inside them: an external call or an `asm` block
pushes a frame (`Frame.pending`, `Frame.asm`) that its return pops, and
a callback runs on top of it. `hand stk` is the number of such frames
(internal frames, the units' own suspended callers, do not count).

`Nest d s`: after a trace with `d` invocations open (`adj`: one more at
each `callIn` label, one fewer at each `retOut` label), a running
state has `d - 1` handoff frames, a waiting one `d`, with no internal
frame on top (`CallerStack`). It constrains no terminated state and no
undefined behaviour, so a `callIn` label that reaches `.wrong`
(`callInUB`, `envPlaceUB`) or `.envWrong` (`envBad`) counts too. Every step keeps it
(`nest_step`). So a
waiting state with no invocation open has the empty stack
(`nest_wait_zero`): a top-level invocation's matching return comes back
to the top level.
-/

namespace VerifiedCC.Proof.CallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

/-- The number of the environment's frames on a stack: pending external
calls and `asm` blocks. -/
def hand : List Frame → Nat
  | [] => 0
  | .internal .. :: s => hand s
  | _ :: s => hand s + 1

/-- The number of invocations open after the event `l`, from `d`. It
saturates at zero: a `retOut` at zero gives zero, where `invDepth` gives
`none`, so the boundary is detected with `invDepth`. -/
def adj (d : Nat) : Option Event → Nat
  | some (.callIn ..) => d + 1
  | some (.retOut ..) => d - 1
  | _ => d

/-- `adj` over a list of events. -/
def adjs (d : Nat) : List Event → Nat
  | [] => d
  | e :: es => adjs (adj d (some e)) es

/-- An event a state may still have to emit (`State.emit`): neither a
call in (`callIn`, `callInUncovered`) nor a return to the environment
(`retOut`). -/
def Neutral : Event → Prop
  | .callIn .. | .retOut .. | .callInUncovered .. => False
  | _ => True

theorem adj_neutral {e : Event} (h : Neutral e) (d : Nat) : adj d (some e) = d := by
  cases e <;> simp_all [Neutral, adj]

/-- **Nesting**: after a trace with `d` invocations open. The events a
state still has to emit (`State.emit`, volatile accesses) are
`Neutral`. -/
def Nest (d : Nat) : State → Prop
  | .stmt _ _ _ stk _ | .expr _ _ _ _ stk _ | .ret _ _ _ stk _ => d = hand stk + 1
  | .wait stk _ => d = hand stk ∧ CallerStack stk
  | .emit evs s => (∀ e ∈ evs, Neutral e) ∧ Nest d s
  | .wrong | .envWrong | .halted | .trapped | .refused => True

theorem hand_recordEv (stk : List Frame) (ev : Event) : hand (recordEv stk ev) = hand stk := by
  induction stk with
  | nil => rfl
  | cons f s ih => cases f <;> simp [recordEv, hand, ih]

theorem hand_recordEvs (stk : List Frame) (evs : List Event) : hand (evs.foldl recordEv stk) = hand stk := by
  induction evs generalizing stk with
  | nil => rfl
  | cons e es ih => simp [List.foldl, ih, hand_recordEv]

variable {L : Linked} {E : EnvSpec}

theorem adj_volStep {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : VolStep L a r m ev r' m') (d : Nat) :
    adj d (some ev) = d := by
  cases h <;> rfl

theorem adj_atomicVolStep {a : Act} {r r' : RExpr} {m m' : Mem} {ev : Event} (h : AtomicVolStep L a r m ev r' m')
    (d : Nat) : adj d (some ev) = d := by
  cases h <;> first | rfl | (cases ‹HitEv _ _ _ _ _ _ _› <;> rfl)

theorem neutral_volRMW {T : Target} {es : Array EnumInfo} {P : Program} {r r' : RExpr} {m m' : Mem} {evs : List Event}
    (h : VolRMW T es P r m evs r' m') : ∀ e ∈ evs, Neutral e := by
  cases h <;> simp [Neutral]

theorem neutral_volRMWReadEvs {T : Target} {es : Array EnumInfo} {r : RExpr} {m : Mem} {evs : List Event}
    (h : VolRMWReadEvs T es r m evs) : ∀ e ∈ evs, Neutral e := by
  rcases h with ⟨ev, hr, rfl⟩ | ⟨_, rfl⟩
  · cases hr; simp [Neutral]
  · simp

theorem neutral_take {evs : List Event} (h : ∀ e ∈ evs, Neutral e) (n : Nat) : ∀ e ∈ evs.take n, Neutral e :=
  fun e he => h e (List.mem_of_mem_take he)

theorem callerStack_recordEv' {stk : List Frame} (h : ∀ e c k a stk', stk ≠ .internal e c k a :: stk') (ev : Event) :
    CallerStack (recordEv stk ev) := by
  match stk, h with
  | [], _ => trivial
  | .internal .. :: _, h => exact (h _ _ _ _ _ rfl).elim
  | .pending .. :: _, _ => trivial
  | .asm .. :: _, _ => trivial

theorem nest_callStep {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {l : Option Event} {s' : State} {d : Nat} (h : CallStep L E log e c k a stk m l s') (hn : d = hand stk + 1) :
    Nest (adj d l) s' := by
  cases h <;> simp_all [Nest, adj, hand, CallerStack]

theorem nest_step {log : List Event} {s s' : State} {l : Option Event} {d : Nat} (h : Step L E log s l s')
    (hn : Nest d s) : Nest (adj d l) s' := by
  cases h
  all_goals first
    | trivial
    | (simp_all [Nest, adj, hand, hand_recordEv, hand_recordEvs, CallerStack]; done)
    | skip
  case vol hv => simp only [Nest] at hn ⊢; rw [adj_volStep hv, hand_recordEv]; exact hn
  case atomicVol => simp only [Nest] at hn ⊢; rw [adj_atomicVolStep ‹AtomicVolStep _ _ _ _ _ _ _›, hand_recordEv]; exact hn
  case volRMW hv _ _ =>
    simp only [Nest, adj] at hn ⊢; rw [hand_recordEvs]; exact ⟨neutral_volRMW hv, hn⟩
  case asmVolRMWConflictUB hv _ => exact ⟨neutral_take (neutral_volRMW hv) 1, trivial⟩
  case asmVolRMWConflictTmpsUB hv _ => exact ⟨neutral_take (neutral_volRMW hv) 1, trivial⟩
  case volRMWReadConflictUB hv _ => exact ⟨neutral_take (neutral_volRMW hv) 1, trivial⟩
  case volRMWUB hv _ => exact ⟨neutral_volRMWReadEvs hv, trivial⟩
  case emitCons => simp only [Nest] at hn ⊢; rw [adj_neutral (hn.1 _ List.mem_cons_self)]; exact ⟨fun e he => hn.1 e (List.mem_cons_of_mem _ he), hn.2⟩
  case call hc => exact nest_callStep hc hn
  case retOut =>
    simp only [Nest, adj] at hn ⊢
    exact ⟨by rw [hand_recordEv]; omega, callerStack_recordEv' ‹∀ (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (stk' : List Frame), _ ≠ _› _⟩
  case retOutMem =>
    simp only [Nest, adj] at hn ⊢
    exact ⟨by rw [hand_recordEv]; omega, callerStack_recordEv' ‹∀ (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (stk' : List Frame), _ ≠ _› _⟩
  case retOutMemMissing =>
    simp only [Nest, adj] at hn ⊢
    exact ⟨by rw [hand_recordEv]; omega, callerStack_recordEv' ‹∀ (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) (stk' : List Frame), _ ≠ _› _⟩
  all_goals (by_cases hb : ‹Bool› = true <;> simp_all [Nest, adj])

theorem adjs_append (d : Nat) (u v : List Event) : adjs d (u ++ v) = adjs (adjs d u) v := by
  induction u generalizing d with
  | nil => rfl
  | cons e u ih => exact ih _

theorem adjs_toList (d : Nat) (l : Option Event) : adjs d l.toList = adj d l := by
  cases l <;> rfl

/-- `Nest` along an execution. -/
theorem nest_star {c c' : State × List Event} {t : List Event} {d : Nat} (h : Star (openLTS L E) c t c')
    (hn : Nest d c.1) : Nest (adjs d t) c'.1 := by
  induction h generalizing d with
  | refl => exact hn
  | step hs _ ih => rw [adjs_append, adjs_toList]; exact ih (nest_step hs.1 hn)

theorem hand_eq_zero {stk : List Frame} (h : hand stk = 0) (hc : CallerStack stk) : stk = [] := by
  match stk, h, hc with
  | [], _, _ => rfl
  | .pending .. :: _, h, _ => simp [hand] at h
  | .asm .. :: _, h, _ => simp [hand] at h
  | .internal .. :: _, _, hc => exact hc.elim

/-- **A waiting state with no invocation open has the empty stack.** -/
theorem nest_wait_zero {stk : List Frame} {m : Mem} (h : Nest 0 (.wait stk m)) : stk = [] :=
  hand_eq_zero h.1.symm h.2

/-- Inside invocations, `adj` counts as `invDepth` does. -/
theorem adjs_of_invDepth {d k : Nat} {t : List Event} (h : invDepth d t = some k) (j : Nat) :
    adjs (d + j) t = k + j := by
  induction t generalizing d with
  | nil => simp only [invDepth, Option.some.injEq] at h; subst h; rfl
  | cons e t ih =>
    cases e <;> cases d <;> simp only [invDepth, adjs, adj] at h ⊢
    all_goals first
      | (simp at h; done)
      | (rw [← ih h] <;> (congr 1; omega))

/-- **The matching return**: a trace from depth `d` along which
`invDepth` fails splits at the first `retOut` met at relative depth
zero (after the prefix `u`, at depth `0`): earlier `retOut`s close
invocations opened inside the trace, or among the `d` open at its
start. -/
theorem invDepth_none_split {d : Nat} {t : List Event} (h : invDepth d t = none) :
    ∃ u r sn w, t = u ++ .retOut r sn :: w ∧ invDepth d u = some 0 := by
  induction t generalizing d with
  | nil => simp [invDepth] at h
  | cons e t ih =>
    cases e <;> cases d <;> simp only [invDepth] at h
    case retOut.zero r sn => exact ⟨[], r, sn, t, rfl, rfl⟩
    all_goals
      obtain ⟨u, r, sn, w, rfl, hu⟩ := ih h
      exact ⟨_ :: u, r, sn, w, rfl, by simpa only [invDepth] using hu⟩

/-- A step labelled `retOut` from a state satisfying `Nest` reaches a
waiting state (`Nest` makes the events a state still has to emit
`Neutral`, so `emitCons` does not give one). -/
theorem retOut_wait {log : List Event} {s s' : State} {r : Option AbiVal} {sn : Snapshot} {d : Nat}
    (h : Step L E log s (some (.retOut r sn)) s') (hn : Nest d s) : ∃ stk m, s' = .wait stk m := by
  cases h
  all_goals first | exact ⟨_, _, rfl⟩ | skip
  case envBad hv => exact hv.elim
  case asmBad hv => exact hv.elim
  case envPlaceUB => simp [envRespOps] at *
  case emitCons => exact (hn.1 _ List.mem_cons_self).elim
  case vol hv => have := adj_volStep hv 1; simp [adj] at this
  case atomicVol => have := adj_atomicVolStep ‹AtomicVolStep _ _ _ _ _ _ _› 1; simp [adj] at this
  case call => cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _›

/-- A step labelled with a call in from a state satisfying `Nest` starts
at a waiting state. -/
theorem callIn_wait {log : List Event} {s s' : State} {fa : Nat} {args : List AbiVal} {ops : List EnvOp}
    {lo top d : Nat} (h : Step L E log s (some (.callIn fa args ops lo top)) s') (hn : Nest d s) :
    ∃ stk m, s = .wait stk m := by
  cases h
  all_goals first | exact ⟨_, _, rfl⟩ | skip
  case emitCons => exact (hn.1 _ List.mem_cons_self).elim
  case vol hv => cases hv
  case atomicVol => cases ‹AtomicVolStep _ _ _ _ _ _ _› <;> cases ‹HitEv _ _ _ _ _ _ _›
  case call => cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _›

/-- A step labelled with an uncovered call in from a state satisfying
`Nest` starts at a waiting state. -/
theorem callInUncovered_wait {log : List Event} {s s' : State} {fa : Nat} {ops : List EnvOp} {d : Nat}
    (h : Step L E log s (some (.callInUncovered fa ops)) s') (hn : Nest d s) : ∃ stk m, s = .wait stk m := by
  cases h
  all_goals first | exact ⟨_, _, rfl⟩ | skip
  case emitCons => exact (hn.1 _ List.mem_cons_self).elim
  case vol hv => cases hv
  case atomicVol => cases ‹AtomicVolStep _ _ _ _ _ _ _› <;> cases ‹HitEv _ _ _ _ _ _ _›
  case call => cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _›

end VerifiedCC.Proof.CallSpec
