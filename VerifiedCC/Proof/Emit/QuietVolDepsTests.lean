/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Gaps
import VerifiedCC.Proof.Emit.QuietInTests
import VerifiedCC.Proof.Iface.Mx
import VerifiedCC.Proof.Lower.LinChecks

/-!
# The emission proof needs no empty volatile ranges (issue #998)

`EmitCorrectStatement` lets the link have volatile ranges: every access
an ordinary instruction makes is shown to avoid them (`WpA`,
`OReachIn`, `ECtx.quiet`), and the stack's accesses avoid them because
no volatile byte lies in the stack (`Placed.volsOff`,
`Placed.spanAvoid_stack`). Its proof must therefore not reach the
lowering's refusal of every volatile object of static storage duration
(`Proof.Iface.global_noVol`), which makes the ranges empty
(`Proof.Iface.vols_of`). Both are theorems the proof could still use
without changing its statement, so this file checks the constants it
reaches.

`checkDeps n avoid need` follows the constants used by the type and the
value of `n` and of every declaration of the project's modules
(`VerifiedCC.*`) it reaches, the bodies of `opaque` declarations
included (`ConstantInfo.value?` with `allowOpaque`), and fails if it
reaches one of `avoid` or misses one of `need`. A declaration of
another module is recorded but not followed.

* `emitCorrect`: neither refusal lemma, and it uses
  `Placed.spanAvoid_stack`.
* `QuietInTests.stack_ends`: it uses `Placed.spanAvoid_stack`.
* Negative controls (`rejects`, which fails unless `checkDeps` throws
  the expected message): a theorem that uses `vols_of` directly, and one
  that reaches it only through an `opaque` body, are each refused,
  against `refusal` and against `volsOnly` (`refusal` without
  `global_noVol`); a theorem that uses `global_noVol` but not `vols_of`
  is refused against `refusal` and passes against `volsOnly`, so each
  name of `refusal` is checked on its own; `Proof.Lower.lower_lcOk`,
  a lowering theorem outside the emission and interface modules that
  uses `global_noVol`, is refused, so the walk follows the project's
  other modules too; a theorem that does not use
  `Placed.spanAvoid_stack` fails the `need` check.
-/

namespace VerifiedCC.Proof.Emit.QuietVolDepsTests

open Lean Elab Command

/-- The constants reachable from `todo`: those used by the type and the
value (an `opaque` body included) of every declaration of the project's
modules reached. Constants of other modules are recorded but not
followed. -/
partial def reach (todo : List Name) (seen : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← reach rest seen
    let seen := seen.insert n
    let env ← getEnv
    let inProject := match env.getModuleIdxFor? n with
      | some i => (`VerifiedCC).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => true
    unless inProject do return ← reach rest seen
    let more := match env.find? n with
      | some ci => ci.type.getUsedConstants.toList ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      | none => []
    reach (more ++ rest) seen

/-- Why `n` fails the check, if it does: it reaches a constant of
`avoid`, or misses one of `need`. -/
def fault (n : Name) (avoid : List Name) (need : List Name := []) : CoreM (Option String) := do
  unless (← getEnv).contains n do return some s!"unknown constant {n}"
  let s ← reach [n] {}
  for b in avoid do
    if s.contains b then return some s!"{n} depends on {b}"
  for g in need do
    unless s.contains g do return some s!"{n} does not use {g}"
  return none

/-- Fail if `n` reaches a constant of `avoid` or misses one of `need`. -/
def checkDeps (n : Name) (avoid : List Name) (need : List Name := []) : CommandElabM Unit := liftCoreM do
  if let some e ← fault n avoid need then throwError e

/-- Fail unless `checkDeps n avoid need` throws, with the message `why`. -/
def rejects (n : Name) (avoid : List Name) (need : List Name) (why : String) : CommandElabM Unit := do
  let thrown ← try checkDeps n avoid need; pure none catch e => pure (some (← e.toMessageData.toString))
  match thrown with
  | some e => unless e = why do throwError "{n} is refused, but not as expected: {e}"
  | none => throwError "{n} is accepted, but should be refused: {why}"

/-- The lowering's refusal of volatile objects of static storage
duration, and the emptiness of the ranges it gives. -/
def refusal : List Name := [``Proof.Iface.global_noVol, ``Proof.Iface.vols_of]

/-- `refusal` without `global_noVol`. -/
def volsOnly : List Name := refusal.filter (· != ``Proof.Iface.global_noVol)

/-! ### Negative controls -/

/-- Uses the refusal directly. -/
theorem usesRefusal : True := by have := @Proof.Iface.vols_of; trivial

/-- Uses `global_noVol` directly, and not `vols_of`. -/
theorem usesNoVol : True := by have := @Proof.Iface.global_noVol; trivial

/-- Uses the refusal in an `opaque` body only: its type mentions neither. -/
opaque hidesRefusal : Nat := let _h := @Proof.Iface.vols_of; 0

/-- Reaches the refusal only through `hidesRefusal`'s body. -/
theorem viaOpaque : hidesRefusal = hidesRefusal := rfl

/-- Uses nothing of the emission proof. -/
theorem usesNothing : True := trivial

/-! ### The checks -/

run_cmd do
  checkDeps ``emitCorrect refusal [``Placed.spanAvoid_stack]
  checkDeps ``QuietInTests.stack_ends [] [``Placed.spanAvoid_stack]
  rejects ``usesRefusal refusal []
    "VerifiedCC.Proof.Emit.QuietVolDepsTests.usesRefusal depends on VerifiedCC.Proof.Iface.global_noVol"
  rejects ``viaOpaque refusal []
    "VerifiedCC.Proof.Emit.QuietVolDepsTests.viaOpaque depends on VerifiedCC.Proof.Iface.global_noVol"
  rejects ``usesRefusal volsOnly []
    "VerifiedCC.Proof.Emit.QuietVolDepsTests.usesRefusal depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``viaOpaque volsOnly []
    "VerifiedCC.Proof.Emit.QuietVolDepsTests.viaOpaque depends on VerifiedCC.Proof.Iface.vols_of"
  rejects ``usesNoVol refusal []
    "VerifiedCC.Proof.Emit.QuietVolDepsTests.usesNoVol depends on VerifiedCC.Proof.Iface.global_noVol"
  checkDeps ``usesNoVol volsOnly
  rejects ``Proof.Lower.lower_lcOk refusal []
    "VerifiedCC.Proof.Lower.lower_lcOk depends on VerifiedCC.Proof.Iface.global_noVol"
  rejects ``usesNothing [] [``Placed.spanAvoid_stack]
    "VerifiedCC.Proof.Emit.QuietVolDepsTests.usesNothing does not use VerifiedCC.Proof.Emit.Placed.spanAvoid_stack"

end VerifiedCC.Proof.Emit.QuietVolDepsTests
