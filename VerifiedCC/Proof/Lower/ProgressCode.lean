/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchCont
import VerifiedCC.Proof.Lc.Jump

/-!
# The code still to run has a next step

What the target's progress (`BSim.progress` of `bsimAt`) needs of the lowered
code a related state still runs: every `Lc` statement has a step (or a
step to undefined behaviour) except an `exit n` whose continuation has
fewer than `n + 1` enclosing `block`s and `loop`s, and a `scope` with an
undeclared slot (`Lc.Step.scopeUB` asks the slots to be declared). The
first statement of the code still to run, with its boundary `B`, is not
one of these (`CodeOK`); `AllOK` says it of every statement of the code,
which composes along the code's parts.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open VerifiedCC.IR VerifiedCC.Compile.Lower

/-- A statement of the code still to run, before the boundary `B`, in
function `fn`: an `exit` leaves an enclosing `block` or `loop` of `B`;
a `scope`'s slots are declared; a `dynAlloc`'s slot is a declared dynamic
slot; no `dynFree` or `dynExit` (interim, milestone 9). -/
def StOK (fn : Lc.Func) (B : Lc.Cont) : St → Prop
  | .exit n => (B.exitOut n).isSome
  | .scope ss _ => ∀ s ∈ ss, (slotDecl fn.slots s).isSome
  | .goto l _ => ∃ fs t, Lc.seek (.label l) fn.body = some (fs, t) ∧
      ∀ ss, Lc.PathFrame.scope ss ∈ fs → ∀ s ∈ ss, (slotDecl fn.slots s).isSome
  | .switch _ b => ∀ n fs t, Lc.selectCase n b = some (fs, t) →
      ∀ ss, Lc.PathFrame.scope ss ∈ fs → ∀ s ∈ ss, (slotDecl fn.slots s).isSome
  | .dynAlloc s _ _ => (dynDecl fn.dyns s).isSome
  -- Milestone 9's interim: the lowering makes no `dynFree` or `dynExit`
  -- until PR 3. Their steps need every slot bound (and, for `dynExit`,
  -- live), with no undefined step otherwise, so their progress needs
  -- facts of the state that the lowering's relation does not carry yet.
  | .dynFree _ | .dynExit .. => False
  | _ => True

/-- **The first statement** of the code still to run is `StOK`. -/
def CodeOK (fn : Lc.Func) (code : List St) (B : Lc.Cont) : Prop :=
  ∀ st rest, code = st :: rest → StOK fn B st

/-- Every statement of the code still to run is `StOK`. -/
def AllOK (fn : Lc.Func) (code : List St) (B : Lc.Cont) : Prop := ∀ st ∈ code, StOK fn B st

theorem AllOK.codeOK {fn code B} (h : AllOK fn code B) : CodeOK fn code B := by
  rintro st rest rfl; exact h st (List.mem_cons_self ..)

theorem AllOK.nil {fn B} : AllOK fn [] B := by simp [AllOK]

theorem AllOK.append {fn a b B} (ha : AllOK fn a B) (hb : AllOK fn b B) : AllOK fn (a ++ b) B := by
  intro st h; rcases List.mem_append.1 h with h | h
  · exact ha st h
  · exact hb st h

theorem AllOK.cons {fn st code B} (h : StOK fn B st) (hc : AllOK fn code B) : AllOK fn (st :: code) B := by
  intro st' h'; rcases List.mem_cons.1 h' with rfl | h'
  · exact h
  · exact hc st' h'

/-- Code that starts with an instruction. -/
theorem codeOK_instr {fn i rest B} : CodeOK fn (.instr i :: rest) B := by
  rintro st rest' h; cases h; trivial

end VerifiedCC.Proof.Lower
