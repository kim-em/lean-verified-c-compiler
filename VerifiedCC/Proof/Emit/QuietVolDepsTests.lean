/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimRet
import VerifiedCC.Proof.Emit.SimVol
import VerifiedCC.Proof.Emit.QuietInTests

/-!
# The converted simulation endpoints need no empty volatile ranges (issue #998)

The straight-line, jump, trap, conditional-branch, return and
volatile-prefix simulations match their labels with `ECtx.quiet`, so
their proofs must not reach `Placed.quietVol` (the hypothesis that the
context has no volatile range) or `ECtx.quietNil`, the bridge that reads
it. Every one of them takes `Placed E`, so a proof that went back to the
bridge would still build; this file checks the constants each proof
reaches instead.

`checkDeps n avoid need` follows the constants `n`'s value and type use,
through every declaration of the emission proof's modules
(`VerifiedCC.Proof.Emit.*`, where both constants live and where every
declaration that could use them is), and fails if it reaches one of
`avoid` or misses one of `need`.

* `simAt_body_run` (straight-line code), `simAt_jmp_body`,
  `simAt_trap_body`, `simAt_br_body`, `simAt_ret_body` (an internal
  return and a return to the environment) and `simAt_body_last` (the
  code before a volatile access): neither constant.
* `QuietInTests.stack_ends`: neither constant, and it uses
  `Placed.spanAvoid_stack`.
-/

namespace VerifiedCC.Proof.Emit.QuietVolDepsTests

open Lean Elab Command

/-- The constants reachable from `todo`, through the declarations of the
emission proof's modules (constants of other modules are recorded but
not followed). -/
partial def reach (todo : List Name) (seen : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← reach rest seen
    let seen := seen.insert n
    let env ← getEnv
    let inEmit := match env.getModuleIdxFor? n with
      | some i => (`VerifiedCC.Proof.Emit).isPrefixOf env.header.moduleNames[i.toNat]!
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

/-- The constants of the empty-range bridge. -/
def emptyRange : List Name := [``Placed.quietVol, ``ECtx.quietNil]

run_cmd checkDeps ``simAt_body_run emptyRange
run_cmd checkDeps ``simAt_jmp_body emptyRange
run_cmd checkDeps ``simAt_trap_body emptyRange
run_cmd checkDeps ``simAt_br_body emptyRange
run_cmd checkDeps ``simAt_ret_body emptyRange
run_cmd checkDeps ``simAt_body_last emptyRange
run_cmd checkDeps ``QuietInTests.stack_ends emptyRange [``Placed.spanAvoid_stack]

end VerifiedCC.Proof.Emit.QuietVolDepsTests
