/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.IR.Cfg.SemTestsHandoff

/-!
# Regression tests of the `Lc` semantics: the view at the last handoff (#699)

`Lc` keeps the views at the last handoffs as C does
(`C/SemTestsHandoff.lean`): a call out pushes the memory's view
(`lc_external_pushes`), its return pops it (`lc_extRet_pops`), and a
return to the environment replaces the top context's view with the
memory's (`lc_retOut_records`). `Lc` checks only the top-level caller's
contract, which sees both views (`Lc.ContractOK`): with C's contract that
calls in only if the shared bytes are those the units' last return left
(the same defined byte observations at the same addresses), a call in is allowed after the return (`lc_top_unchanged_ok`) and
is the environment's violation after a write of the count
(`lc_top_changed_envBad`). The frame lemmas for the ABI relations `Lc`
shares with `Cfg` are `IR/Cfg/SemTestsHandoff.lean`'s.
-/

namespace VerifiedCC.IR.Lc.SemTestsHandoff

open VerifiedCC.IR VerifiedCC.IR.Lc
open VerifiedCC.C (Event Mem AbiVal EnvOp)
open VerifiedCC.C.SemTestsEnvMem VerifiedCC.C.SemTestsHandoff
open VerifiedCC.Proof.CStep (hv_exposeClosure hv_envOps hv_revealShared)

variable (log : List Event)

/-- **A call out pushes the memory's view**, the enclosing contexts'
views as before the call. -/
theorem lc_external_pushes {us : List Unit} {a : Act} {k : Cont} {i : Instr} {stk stk' : List Frame} {m m' : Mem}
    {sym : String} {abis : List AbiVal} {w : Nat} {fr : Frame}
    (h : CallStep us log a k stk m i (some (.extCall sym abis w)) (.wait (fr :: stk') m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews := by
  cases h with
  | external _ _ _ _ hta _ hcl hrs => simp [hv_revealShared hrs, hv_exposeClosure hcl, Cfg.SemTestsHandoff.hv_toAbiList hta]

/-- **The external call's return pops the view its call pushed.** -/
theorem lc_extRet_pops {us : List Unit} {E : C.EnvSpec} {f : String} {args : List AbiVal} {hist : List Event}
    {rt dst} {k k' : Cont} {a a' : Act} {s : Stmt} {stk stk' : List Frame} {m m' : Mem} {r : Option AbiVal}
    {ops : List EnvOp}
    (h : Step us E log (.wait (.pending f args hist rt dst k a :: stk) m) (some (.extRet r ops)) (.stmt s k' a' stk' m')) :
    m'.handoffViews = m.handoffViews.tail := by
  cases h with
  | extRet hops hr => simp [Cfg.SemTestsHandoff.hv_ofAbiRet hr, hv_envOps hops]

/-- **A return to the environment replaces the top context's view with
the memory's.** -/
theorem lc_retOut_records {us : List Unit} {E : C.EnvSpec} {v : C.Val} {k : Cont} {a : Act} {stk stk' : List Frame}
    {m m' : Mem} {x : Option AbiVal} {s : C.Snapshot}
    (h : Step us E log (.ret v k a stk m) (some (.retOut x s)) (.wait stk' m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews.tail := by
  cases h with
  | retOut _ hta hcl hrs _ => (simp [Mem.recordRet, hv_revealShared hrs, hv_exposeClosure hcl, Cfg.SemTestsHandoff.hv_toAbiRet hta]) <;> rfl

/-- **With the bytes as the return left them, a call in is allowed.** -/
theorem lc_top_unchanged_ok : ContractOK keepE log memR [] (.callIn 64 [] [] 0 0) :=
  top_unchanged_ok log

/-- **After the environment writes the count, the call in is the
environment's violation.** -/
theorem lc_top_changed_envBad :
    Step [] keepE log (.wait [] memR) (some (.callIn 64 [] [.write 0x3000 0] 0 0)) .envWrong :=
  .envBad (.inr ⟨memR₀, top_write, .inl (by rintro ⟨u, fn, b, blk, f, -, -, -, -, -, h⟩; simp [funcIn] at h),
    .inl (top_changed_refused log)⟩)

end VerifiedCC.IR.Lc.SemTestsHandoff
