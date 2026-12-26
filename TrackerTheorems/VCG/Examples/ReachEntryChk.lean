/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG
import TrackerTheorems.NautyCanonIO.Program

/-! Regression: `c_vcg`'s `reach_vcg_entry` at naugraph.c's
`naugraph_check`, its arguments as `List.map Val.int` of a literal, a
function's value and a parameter bounded by separate facts, and a closed
constant reached by name (nauty's `nautyVersionId`), whose `Fits` `c_side`
decides. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
  TrackerTheorems.NautyCanonIO

/-- `naugraph_check`'s declaration. -/
def ckDecl : FunctionDecl := (naugraph.functions.toList.find? (·.symbol == "naugraph_check")).get!
/-- Its body. -/
def ckBody : FunctionBody := ckDecl.body.get!
/-- A version constant, by name. -/
def vidT : Int := 29300
/-- A function's value as an argument. -/
def mwT (n : Nat) : Nat := (n + 63) / 64

set_option maxHeartbeats 200000 in
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {u : Nat} {m : Mem} {stk : List Frame}
    {log : List Event} {k : Cont} (hT : L.target = .x86_64_linux) {n : Nat} (h1 : n ≤ 2 ^ 23)
    (h2 : -2 ^ 31 ≤ (mwT n : Int)) (h3 : (mwT n : Int) < 2 ^ 31) (h4 : -2 ^ 31 ≤ (n : Int)) (h5 : (n : Int) < 2 ^ 31)
    (hok : MemOK m)
    (hI : I (.stmt ckBody.body k (bindFrom (Act.start u ckDecl ckBody) ["wordsize", "m", "n", "version"] m.next) stk
      (pushArgs (L.declTy u) m ckBody.params.toList (List.map Val.int [64, mwT n, n, vidT])), log))
    (hc : ∀ S M', Fr L m (bindFrom (Act.start u ckDecl ckBody) ["wordsize", "m", "n", "version"] m.next) S M' →
      I (.stmt ckBody.body k (bindFrom (Act.start u ckDecl ckBody) ["wordsize", "m", "n", "version"] m.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt ckBody.body k (bindFrom (Act.start u ckDecl ckBody) ["wordsize", "m", "n", "version"] m.next) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt ckBody.body k (bindFrom (Act.start u ckDecl ckBody) ["wordsize", "m", "n", "version"] m.next) stk
      (pushArgs (L.declTy u) m ckBody.params.toList (List.map Val.int [64, mwT n, n, vidT])), log) := by
  c_vcg 1
  exact hc _ _ ‹_› ‹_›

end VerifiedCC.Logic.VCG.Examples
