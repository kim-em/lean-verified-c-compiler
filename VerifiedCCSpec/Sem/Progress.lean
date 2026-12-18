/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Sem.Behaviour

/-!
# The environment-progress premise (milestone 14, #239)

The totality part of a function specification (`C.CallInTotal.total`)
rules out divergence of the units, not of the environment: a foreign
function that computes for ever, or calls back for ever, is the
environment's, and no proof about the units can exclude it. So the
totality part assumes that the environment makes progress on the work it
controls (docs/design/IMAGE-CHECK.md, section 3):

* between control passing to it and its next transfer of control or
  terminal state, it takes finitely many steps;
* each pending operation (an external call, an `asm` block) makes
  finitely many callbacks into the units and takes finitely many turns in
  all: no infinite execution gives it infinitely many turns. It
  constrains infinite executions only; a finite one is
  `C.CallInTotal`'s other fields' business: a return, a process end and
  a trap are checked against the specification, and a violation of the
  contract (`envWrong`) is excused.

Time in callbacks into the units is not the environment's: a callback
that computes for ever in the units leaves its pending operation no
further turn, so the premise holds and the divergence is the units'. A
callback that never returns because it waits for ever in a deeper
foreign operation, that operation taking infinitely many turns,
fails the premise at that operation's depth, and is excused.
An unbounded nesting, in which each foreign operation calls back once
and the callback starts a deeper foreign operation, takes finitely many
turns at each depth: it satisfies the premise, and is the units'
divergence.

The premise is stated for any LTS, given a depth of each state (the
number of frames, internal ones included; where the environment has a
turn at a positive depth, the frame there is a pending operation; a
turn at depth 0 has no pending frame, and is a top-level turn) and
which states are the environment's turns, so that the C semantics and
the target state it with the same definition. The reading above needs
two things of the instantiation, which the C one has: the depth counts
the pending boundary frames, and keeps counting them through the
environment's turns (an environment whose depth rose at each of its
steps would meet the premise without ever transferring control); and an
operation's completion drops the depth below its frame before another
operation can take a turn at that depth (a fresh operation at the same
depth after a return is a new frame, reached only after the drop). The
C instantiation (`C.CallInTotal.total`) is read inside one invocation:
from an empty stack, the repeated top-level calls of the environment
would each be a turn at depth 0.
-/

namespace VerifiedCC.Sem

variable {σ ε : Type}

/-- **Environment progress** of an infinite execution `x`, given the
`depth` of each state and which states are the environment's turns
(`turn`): no depth `D` that the execution never drops below from some
step `i` on has infinitely many turns at exactly `D`. Under the stack
discipline of the module documentation, for a positive `D` the frame at
`D` then stays for ever: a pending operation (which may stay suspended
with no turn at `D` while a callback computes deeper) or an internal
call; at `D = 0` there is no frame, and the turns there are the
environment's top-level ones (the repeated top-level calls of
`int h() { return 7; }` fail the condition at 0). This says both halves of the
premise (module documentation): infinitely many consecutive turns of one
operation keep its depth, and so do infinitely many callbacks that each
return to it. -/
def InfExec.Progress {L : LTS σ ε} {s : σ} (x : InfExec L s) (depth : σ → Nat) (turn : σ → Prop) : Prop :=
  ∀ i D, (∀ k, i ≤ k → D ≤ depth (x.st k)) → ∃ n, ∀ k, n ≤ k → ¬ (turn (x.st k) ∧ depth (x.st k) = D)

end VerifiedCC.Sem
