/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Gaps
import VerifiedCC.Proof.Emit.QuietInTests
import VerifiedCC.Proof.Iface.Mx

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

`checkDeps n avoid need` follows the constants `n`'s value and type use,
through every declaration of the project's modules (`VerifiedCC.*`),
and fails if it reaches one of `avoid` or misses one of `need`.

* `emitCorrect`: neither refusal lemma, and it uses
  `Placed.spanAvoid_stack`.
* `QuietInTests.stack_ends`: it uses `Placed.spanAvoid_stack`.
-/

namespace VerifiedCC.Proof.Emit.QuietVolDepsTests

open Lean Elab Command

/-- The constants reachable from `todo`, through the declarations of the
project's modules (constants of other modules are recorded but not
followed). -/
partial def reach (todo : List Name) (seen : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← reach rest seen
    let seen := seen.insert n
    let env ← getEnv
    let inEmit := match env.getModuleIdxFor? n with
      | some i => (`VerifiedCC).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => true
    unless inEmit do return ← reach rest seen
    let more := match env.find? n with
      | some (.thmInfo t) => t.value.getUsedConstants.toList ++ t.type.getUsedConstants.toList
      | some (.defnInfo d) => d.value.getUsedConstants.toList ++ d.type.getUsedConstants.toList
      | some ci => ci.type.getUsedConstants.toList
      | none => []
    reach (more ++ rest) seen

/-- Fail if `n` reaches a constant of `avoid` or misses one of `need`. -/
def checkDeps (n : Name) (avoid : List Name) (need : List Name := []) : CommandElabM Unit := liftCoreM do
  unless (← getEnv).contains n do throwError "unknown constant {n}"
  let s ← reach [n] {}
  for b in avoid do
    if s.contains b then throwError "{n} depends on {b}"
  for g in need do
    unless s.contains g do throwError "{n} does not use {g}"

/-- The lowering's refusal of volatile objects of static storage
duration, and the emptiness of the ranges it gives. -/
def refusal : List Name := [``Proof.Iface.global_noVol, ``Proof.Iface.vols_of]

run_cmd checkDeps ``emitCorrect refusal [``Placed.spanAvoid_stack]
run_cmd checkDeps ``QuietInTests.stack_ends [] [``Placed.spanAvoid_stack]

end VerifiedCC.Proof.Emit.QuietVolDepsTests
