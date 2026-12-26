/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Open
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.MemOK

/-!
# Function specifications: `SilentSpec` and `OpenSpec`

The two shapes of a C function's specification that the call rules of
the VCG use (`TrackerTheorems/VCG/Call*.lean`). Both depend only on the
semantics (`Exec`, `Reach`, `openLTS`), not on any tactic.

* `SilentSpec`: from the function's entry, with arguments `args` pushed
  in the caller's memory `m` (`entryState`), every execution takes silent
  steps only and returns some value `r`, in a memory whose frame-freed
  form `M` is sound and satisfies `Post args m r M`. It is for functions
  that make no external call under their precondition.
* `OpenSpec`: the same in the open semantics with events (`Reach` on
  `openLTS`), with an invariant `I` of the state and the trace (which
  holds at the entry and at the return) and waiting states `W`,
  for functions that may call the environment (`malloc`, `free`). An
  execution reaches the return unless it stops at a state of `W`. It may
  stay there for ever, as a pending external call may idle
  (`Step.envIdle`), or end by the environment breaking its contract.
  `W` is the theorem's parameter. `Reach.wait` asks no successor of a
  `W` state, so a `W` that admits a stuck state, such as `.trapped`,
  would let a callee that traps meet the specification. `W` must
  therefore be genuine pending states, as the top-world theorems choose
  them (`TrackerTheorems/Top`).

`SilentSpec.open` turns the first into the second for an invariant of
the trace only (`fun c => P c.2`); a function whose steps must keep a
state invariant is specified by an `OpenSpec`.

The postcondition is continuation-passing: the specification holds for
every continuation that accepts every return the postcondition allows.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The names of a function's parameters, in order. -/
def paramNames (b : FunctionBody) : List String := b.params.toList.map (·.var.name)

/-- **A function's entry**: unit `u`'s function `d` with body `b`, called from
the caller's memory `m` with the arguments `args` (one cell each, at
`m.next`, `m.next + 1`, …, `pushArgs`), the frame stack `stk` and the
return continuation `.stop` (the caller's continuation is in `stk`). -/
def entryState (L : Linked) (u : Nat) (d : FunctionDecl) (b : FunctionBody) (m : Mem) (args : List Val)
    (stk : List Frame) : State :=
  .stmt b.body (.endBlock (List.range' m.next b.params.size) .stop)
    (bindFrom (Act.start u d b) (paramNames b) m.next) stk
    (pushArgs (L.declTy u) m b.params.toList args)

/-- **A silent specification** (module documentation). -/
def SilentSpec (L : Linked) (E : EnvSpec) (u : Nat) (d : FunctionDecl) (b : FunctionBody)
    (Pre : List Val → Mem → Prop) (Post : List Val → Mem → Val → Mem → Prop) : Prop :=
  ∀ (log : List Event) (Q : State → Prop) (m : Mem) (stk : List Frame) (args : List Val),
    MemOK m → Pre args m →
    (∀ (k : Cont) (m₂ : Mem) (a' : Act) (r : Val), a'.fn = d → a'.unit = u → MemOK (m₂.freeAll k.scopes) →
      Post args m r (m₂.freeAll k.scopes) → Exec L E log Q (.ret r k a' stk m₂)) →
    Exec L E log Q (entryState L u d b m args stk)

/-- **The frames are all internal calls**: no external call or `asm`
block is pending beneath (so the function is not run from a callback),
as for `main`, which the environment enters at the top level (`.wait []`,
`Step.callIn`). A volatile access or another event then rewrites no
frame (`recordEv_internal`). -/
def Internal : List Frame → Prop
  | [] => True
  | .internal _ _ _ _ :: stk => Internal stk
  | _ => False

theorem recordEv_internal : ∀ {stk : List Frame}, Internal stk → ∀ ev, recordEv stk ev = stk
  | [], _, _ => rfl
  | .internal _ _ _ _ :: stk, h, ev => by simp only [recordEv]; rw [recordEv_internal (stk := stk) h ev]
  | .pending .. :: _, h, _ => h.elim
  | .asm .. :: _, h, _ => h.elim

/-- **An open specification** (module documentation), with the invariant
`I` of the state and the trace and the waiting states `W`. `I` holds at
the entry and at the return. The return cut holds up to `W`'s states:
an execution may stop at one instead (module documentation, on choosing
`W`). It is for calls whose frames are all
internal (`Internal`): a call from a callback, with an external call or
`asm` block pending beneath, is out of its scope. -/
def OpenSpec (L : Linked) (E : EnvSpec) (I : State × List Event → Prop) (W : State × List Event → Prop)
    (u : Nat) (d : FunctionDecl) (b : FunctionBody)
    (Pre : List Event → List Val → Mem → Prop) (Post : List Event → List Val → Mem → Val → List Event → Mem → Prop) :
    Prop :=
  ∀ (log : List Event) (Q : State × List Event → Prop) (m : Mem) (stk : List Frame) (args : List Val),
    Internal stk → I (entryState L u d b m args stk, log) → MemOK m → Pre log args m →
    (∀ (k : Cont) (m₂ : Mem) (a' : Act) (r : Val) (log' : List Event), I (.ret r k a' stk m₂, log') → a'.fn = d →
      a'.unit = u → MemOK (m₂.freeAll k.scopes) → Post log args m r log' (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret r k a' stk m₂, log')) →
    Reach (openLTS L E) I W Q (entryState L u d b m args stk, log)

/-- A silent specification is an open one, with the trace unchanged, for
an invariant of the trace only (`fun c => P c.2`). -/
theorem SilentSpec.open {L : Linked} {E : EnvSpec} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}
    (h : SilentSpec L E u d b Pre Post) (P : List Event → Prop) (W : State × List Event → Prop) :
    OpenSpec L E (fun c => P c.2) W u d b (fun _ => Pre) (fun log args m r log' M => log' = log ∧ Post args m r M) := by
  intro log Q m stk args _ hP hm hpre hk
  let R : State → Prop := fun t => ∃ (k : Cont) (m₂ : Mem) (a' : Act) (r : Val), a'.fn = d ∧ a'.unit = u ∧
    MemOK (m₂.freeAll k.scopes) ∧ Post args m r (m₂.freeAll k.scopes) ∧ t = .ret r k a' stk m₂
  refine Exec.reach (R := R) (h log R m stk args hm hpre
    (fun k m₂ a' r hf hu hok hpost => .done ⟨k, m₂, a', r, hf, hu, hok, hpost, rfl⟩)) hP ?_
  rintro t ⟨k, m₂, a', r, hf, hu, hok, hpost, rfl⟩
  exact hk k m₂ a' r log hP hf hu hok ⟨rfl, hpost⟩

/-- A silent specification with a weaker postcondition. -/
theorem SilentSpec.mono {L : Linked} {E : EnvSpec} {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    {Pre Pre' : List Val → Mem → Prop} {Post Post' : List Val → Mem → Val → Mem → Prop}
    (h : SilentSpec L E u d b Pre Post) (hpre : ∀ args m, Pre' args m → Pre args m)
    (hpost : ∀ args m r M, Pre' args m → Post args m r M → Post' args m r M) :
    SilentSpec L E u d b Pre' Post' := by
  intro log Q m stk args hm hp hk
  exact h log Q m stk args hm (hpre _ _ hp) fun k m₂ a' r hf hu hok hpo =>
    hk k m₂ a' r hf hu hok (hpost _ _ _ _ hp hpo)

/-- An open specification with a weaker postcondition. -/
theorem OpenSpec.mono {L : Linked} {E : EnvSpec} {I W : State × List Event → Prop}
    {u : Nat} {d : FunctionDecl} {b : FunctionBody}
    {Pre Pre' : List Event → List Val → Mem → Prop} {Post Post' : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (h : OpenSpec L E I W u d b Pre Post) (hpre : ∀ log args m, Pre' log args m → Pre log args m)
    (hpost : ∀ log args m r log' M, Pre' log args m → Post log args m r log' M → Post' log args m r log' M) :
    OpenSpec L E I W u d b Pre' Post' := by
  intro log Q m stk args hs hI hm hp hk
  exact h log Q m stk args hs hI hm (hpre _ _ _ hp)
    fun k m₂ a' r log' hI' hf hu hok hpo => hk k m₂ a' r log' hI' hf hu hok (hpost _ _ _ _ _ _ hp hpo)

end VerifiedCC.Logic.VCG
