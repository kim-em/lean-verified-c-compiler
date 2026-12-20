/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import VerifiedCC.C.SemTestsR2
import VerifiedCCSpec.C.CallSpec
import VerifiedCC.Proof.CStep.RetMem

/-!
# Fixtures of the function-specification tests (#239)

The definitions and step-inversion tactics that the tests of
`C.CallInTotal` and `C.CImplements` share (`SemTestsCallSpec`,
`SemTestsCallSpecCb`, `SemTestsCallSpecObs`), with no proof of either:
a mutation of `VerifiedCCSpec/C/CallSpec.lean` or
`VerifiedCCSpec/Sem/Progress.lean` that breaks a proof in one test module
but leaves this one buildable (as the registered callback mutants do)
still reaches the tests of a module that imports only this one
(docs/design/MUTATIONS.md, *Milestone 14: function specifications*).
Its declarations are in the namespace of `SemTestsCallSpec`, whose tests
use them unqualified.

* `cases_heads`, `step_inv` and the `Plug` lemmas: the nested case
  analyses of the evaluation contexts and redexes that inverting a step
  of an expression state needs;
* values and specifications: `seven`, `hCall`, `anySpec`;
* functions and memories: `fnMem` (one function shared at 64), `gBody`
  (`while (1);`), `nopInfo` (`asm ("nop")`, a block that may touch
  memory).
-/

namespace VerifiedCC.C.SemTestsCallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR2

/-! ### Inverting steps -/

open Lean Meta Elab Tactic in
/-- Case on every hypothesis whose type is an application of one of `names`, recursively (up to `fuel` rounds per goal);
a hypothesis that cannot be split is left as it is. -/
partial def casesHeadsCore (names : Array Name) (fuel : Nat) (g : MVarId) : MetaM (List MVarId) := do
  if fuel = 0 then return [g]
  let fvs ← g.withContext do
      let lctx ← getLCtx
      let mut found : Array FVarId := #[]
      for d in lctx do
        if d.isImplementationDetail then continue
        let ty ← whnfR (← instantiateMVars d.type)
        if let .const n _ := ty.getAppFn then
          if names.contains n then
            found := found.push d.fvarId
      return found
  -- the first matching hypothesis that can be split; a failed split is
  -- undone (`observing?` restores the state, so `g` stays open)
  for fv in fvs do
    if let some subs ← observing? (g.cases fv) then
      let mut out := []
      for s in subs do
        out := out ++ (← casesHeadsCore names (fuel - 1) s.mvarId)
      return out
  return [g]

open Lean Meta Elab Tactic in
elab "cases_heads" "[" ns:ident,* "]" : tactic => do
  let names ← ns.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let gs ← getGoals
  let mut out := []
  for g in gs do
    out := out ++ (← casesHeadsCore names 8 g)
  setGoals out

theorem plug_src {x r r' e'} : Plug (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRet_src {x r r' e'} : PlugRet (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRed_src {x r r' e'} : PlugRed (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  unfold PlugRed; split
  · exact plugRet_src
  · exact plug_src

/-- The case analyses of a step of `.src` of a constant: its contexts
and redexes (after `cases` of the step). -/
macro "step_inv" : tactic => `(tactic| (
  all_goals try unfold ExprConflict at *
  all_goals try simp only [plugRed_src, plugRet_src, plug_src] at *
  all_goals cases_heads [Plug2, Exists, And, Eq]
  all_goals cases_heads [Plug, Red, RedUB, VolStep, AtomicStep, AtomicVolStep, VolRMW, VolRMWRedex, AtomicRedex, VolRedex, AtomicUBSome, CallStep]))

theorem plug_val {v fp r r' e'} : Plug (.val v fp) r r' e' ↔ r = .val v fp ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRet_val {v fp r r' e'} : PlugRet (.val v fp) r r' e' ↔ r = .val v fp ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRed_val {v fp r r' e'} : PlugRed (.val v fp) r r' e' ↔ r = .val v fp ∧ e' = r' := by
  unfold PlugRed; split
  · exact plugRet_val
  · exact plug_val

/-! ### Values, specifications and functions -/

/-- `h`'s result as the environment sees it: 7, as a 32-bit `int`. -/
def seven : AbiVal := .mk 32 7

/-- The call of `h` at 64, with no arguments and no operations. -/
def hCall : Event := .callIn 64 [] [] 0 0

/-- A specification that accepts every returned result, process end and
trap (a call can still fail `CallInTotal`'s other fields). -/
def anySpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ _ := True
  trap _ _ := True

/-- The controlling expression `1` of `g`'s loop. -/
def gCond : Ast.Expr := ex (.intConst 1)

/-- `int g() { while (1); }`. -/
def gBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .while gCond .null }

def gF : FunctionDecl := { fd "g" .external .external (some gBody) with type := .mk intTy [] false false }

/-- A non-empty basic `asm` block (`asm ("nop")`): it may touch memory
(`asmMemory`), so control passes to the environment with a callback
admissible. -/
def nopInfo : AsmInfo := { template := "nop", basic := true, volatile := true, outputs := #[], inputs := #[], clobbers := #[] }


/-- A one-function memory: a live, exposed, shared block of the function
`n` of unit 0 at 64. -/
def fnMem (n : String) : Mem := mem1 (blk0 1 1 (.function (some 0) n) .unit (some 64) true)

theorem fnMem_block {n : String} {b : BlockId} {blk : Block} (h : (fnMem n).blocks b = some blk) :
    b = 0 ∧ blk = blk0 1 1 (.function (some 0) n) .unit (some 64) true := by
  by_cases hb : b = 0 <;> simp_all [fnMem, mem1]

theorem fnMem_closed (n : String) : Mem.EnvClosed (fnMem n) := fun _ _ _ hb => by
  obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl

/-- A one-function memory is well formed (`MInv`, which `CImplementsFrom`
assumes of the waiting memory). -/
theorem fnMem_minv (n : String) : MInv (fnMem n) :=
  ⟨fun b hb => by
    have : b ≠ 0 := by rintro rfl; simp [fnMem, mem1] at hb
    simp [fnMem, mem1, this],
   fun b blk hb _ => by obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl,
   ⟨_, consistent_one _ 64 (by simp [blk0]) (by decide) (by simp [blk0, Mem.addrBound]) (by simp [blk0])⟩⟩

end VerifiedCC.C.SemTestsCallSpec
