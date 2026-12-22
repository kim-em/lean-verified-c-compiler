/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCall
import VerifiedCC.Proof.Lower.InvStep
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.Proof.Lower.ScopeObjs
import VerifiedCC.Proof.Lower.SimEnv
import VerifiedCC.Proof.Lower.Acts

/-!
# The variadic arms read no refusal of variadic definitions (varargs-defs 1a-i)

No definition the frontend accepts is variadic yet (`Typed.funTypeOk`,
`Slice.checkFunction`), so every arm of a proof for a call into a
variadic definition (`C.CallStep.internalVa`, `IR.VaEntry.va`) could be
closed by that refusal without changing a statement. The refusal is read
once, where the lowering is composed (`Proof.Lower.vaOf_typed`), and goes
when variadic definitions are accepted (1a-ii). This file checks, with
`checkDeps` (as `Emit.QuietVolDepsTests` does, with a boundary), that
the call simulation and the step
lemmas of the invariants that have a variadic arm reach none of the
refusal's lemmas:

* `Typed.func_noVariadic`, `Typed.func_noVariadicAt` (Typed's refusal);
* `WellTyped.notVariadic_of_checkFunction`, `SliceCheck.checkFunction_facts`
  (the slice's).

The simulation of a variadic entry reads instead that a variadic
definition has a prototype (`Typed.func_variadicProto`), which 1a-ii
proves from its own check: it is the walk's boundary (`stop`), reached
but not followed. `call_reach` must use it and `memEq_vaEntry`, so its
variadic arm is not closed some other way.

Negative controls: `Proof.Lower.vaOf_typed` reads the refusal, and is
refused; so is `Typed.func_variadicProto` itself, followed (it is not
its own boundary), so the boundary is what lets the simulation pass.
-/

namespace VerifiedCC.Proof.Lower.VaDepsTests

open Lean Elab Command

/-- The constants reachable from `todo`: those used by the type and the
value (an `opaque` body included) of every declaration of the project's
modules reached, except those of `stop`, which are recorded but not
followed. Constants of other modules are recorded but not followed. -/
partial def reach (stop : List Name) (todo : List Name) (seen : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← reach stop rest seen
    let seen := seen.insert n
    let env ← getEnv
    let inProject := match env.getModuleIdxFor? n with
      | some i => (`VerifiedCC).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => true
    unless inProject && !stop.contains n do return ← reach stop rest seen
    let more := match env.find? n with
      | some ci => ci.type.getUsedConstants.toList ++
          ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      | none => []
    reach stop (more ++ rest) seen

/-- The boundary: the one fact about variadic definitions the
simulation reads, which 1a-ii proves anew. -/
def stop : List Name := [``Frontend.Typed.func_variadicProto]

/-- Fail if `n` (followed from itself, past `stop` otherwise) reaches a
constant of `avoid` or misses one of `need`. -/
def checkDeps (n : Name) (avoid : List Name) (need : List Name := []) : CommandElabM Unit := liftCoreM do
  unless (← getEnv).contains n do throwError s!"unknown constant {n}"
  let s ← reach (stop.filter (· != n)) [n] {}
  for b in avoid do
    if s.contains b then throwError s!"{n} depends on {b}"
  for g in need do
    unless s.contains g do throwError s!"{n} does not use {g}"

/-- Fail unless `checkDeps n avoid need` throws, with the message `why`. -/
def rejects (n : Name) (avoid : List Name) (need : List Name) (why : String) : CommandElabM Unit := do
  let thrown ← try checkDeps n avoid need; pure none catch e => pure (some (← e.toMessageData.toString))
  match thrown with
  | some e => unless e = why do throwError "{n} is refused, but not as expected: {e}"
  | none => throwError "{n} is accepted, but should be refused: {why}"

/-- The refusal of variadic definitions, Typed's and the slice's. -/
def refusal : List Name :=
  [``Frontend.Typed.func_noVariadic, ``Frontend.Typed.func_noVariadicAt,
    ``Proof.WellTyped.notVariadic_of_checkFunction, ``Proof.Lower.SliceCheck.checkFunction_facts]

run_cmd do
  checkDeps ``Proof.Lower.call_reach refusal
    [``Frontend.Typed.func_variadicProto, ``Proof.Lower.memEq_vaEntry, ``Proof.Lower.callTarget_va]
  checkDeps ``Proof.Lower.lc_of_c refusal [``Proof.Lower.callTarget_va]
  checkDeps ``Proof.Lower.cstep_at refusal
  checkDeps ``Proof.Lower.volDeclOK_step refusal
  checkDeps ``Proof.Lower.volSyms_step refusal
  checkDeps ``Proof.Lower.stateLocals_step refusal
  checkDeps ``Proof.Lower.objPos_step refusal
  checkDeps ``Proof.Lower.TInvAt.cstep₀ refusal
  checkDeps ``Proof.Lower.stateObjs_step refusal
  checkDeps ``Proof.Lower.funBlocks_step refusal
  checkDeps ``Proof.Lower.ActsOK.step refusal
  rejects ``Proof.Lower.vaOf_typed refusal []
    "VerifiedCC.Proof.Lower.vaOf_typed depends on VerifiedCC.Frontend.Typed.func_noVariadic"
  rejects ``Frontend.Typed.func_variadicProto refusal []
    "VerifiedCC.Frontend.Typed.func_variadicProto depends on VerifiedCC.Frontend.Typed.func_noVariadic"

end VerifiedCC.Proof.Lower.VaDepsTests
