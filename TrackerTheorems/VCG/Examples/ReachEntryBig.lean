/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG
import TrackerTheorems.VCG.Examples.NautyBody

/-! Regression: `c_step` at a function's entry on `Reach`, for a large unit
(naugraph.c's `isautom`), with the invariant's hypothesis `hI` stated at
the entry state as written (`b.params.toList`, not the constructor form
`c_vcg`'s `normParams` gives the goal) and the integer arguments as a
`List.map Val.int` (as a caller's spec gives them): `reach_vcg_entry`
applies, and its `hI` premise is found without unfolding the unit. The
pointer arguments are any pointers, so the entry's ambiguity premise
(`AmbJoin`, that their ambiguities join the memory) is a hypothesis,
which `amb_none` finds. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

set_option maxHeartbeats 200000 in
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {u : Nat} {m : Mem} {stk : List Frame}
    {log : List Event} {k : Cont} (hT : L.target = .x86_64_linux) (gp pp : Ptr)
    (hv : AmbJoin m (ValsAmb (.ptr gp :: .ptr pp :: List.map Val.int [1, 3, 5]))) (hok : MemOK m)
    (hI : I (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk
      (pushArgs (L.declTy u) m iaBody.params.toList (.ptr gp :: .ptr pp :: List.map Val.int [1, 3, 5])), log))
    (hc : ∀ S M', Fr L m (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) S M' →
      I (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk
      (pushArgs (L.declTy u) m iaBody.params.toList (.ptr gp :: .ptr pp :: List.map Val.int [1, 3, 5])), log) := by
  c_vcg 1
  exact hc _ _ ‹_› ‹_›

-- The same entry by `c_step` directly (no `normParams` on the goal first).
set_option maxHeartbeats 200000 in
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {u : Nat} {m : Mem} {stk : List Frame}
    {log : List Event} {k : Cont} (hT : L.target = .x86_64_linux) (gp pp : Ptr)
    (hv : AmbJoin m (ValsAmb (.ptr gp :: .ptr pp :: List.map Val.int [1, 3, 5]))) (hok : MemOK m)
    (hI : I (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk
      (pushArgs (L.declTy u) m iaBody.params.toList (.ptr gp :: .ptr pp :: List.map Val.int [1, 3, 5])), log))
    (hc : ∀ S M', Fr L m (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) S M' →
      I (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk
      (pushArgs (L.declTy u) m iaBody.params.toList (.ptr gp :: .ptr pp :: List.map Val.int [1, 3, 5])), log) := by
  c_step
  exact hc _ _ ‹_› ‹_›

-- The same with symbolic arguments, bounded by conjunctions (as a
-- precondition gives them): the parameters' `Fits` by `c_arith`.
set_option maxHeartbeats 200000 in
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {u : Nat} {m : Mem} {stk : List Frame}
    {log : List Event} {k : Cont} (hT : L.target = .x86_64_linux) (gp pp : Ptr)
    {d mm nn : Int}
    (hv : AmbJoin m (ValsAmb (.ptr gp :: .ptr pp :: List.map Val.int [d, mm, nn]))) (hd : 0 ≤ d ∧ d ≤ 1) (hm : 0 ≤ mm ∧ mm ≤ 1000) (hn : 0 ≤ nn ∧ nn ≤ 64000) (hok : MemOK m)
    (hI : I (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk
      (pushArgs (L.declTy u) m iaBody.params.toList (.ptr gp :: .ptr pp :: List.map Val.int [d, mm, nn])), log))
    (hc : ∀ S M', Fr L m (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) S M' →
      I (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk M', log) →
      Reach (openLTS L E) I W Q (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt iaBody.body k (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] m.next) stk
      (pushArgs (L.declTy u) m iaBody.params.toList (.ptr gp :: .ptr pp :: List.map Val.int [d, mm, nn])), log) := by
  c_vcg 1
  exact hc _ _ ‹_› ‹_›

end VerifiedCC.Logic.VCG.Examples
