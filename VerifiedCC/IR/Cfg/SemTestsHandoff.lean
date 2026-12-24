/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Sem
import VerifiedCC.C.SemTestsHandoff

/-!
# Regression tests of the `Cfg` semantics: the view at the last handoff (#699)

`Cfg` keeps the views at the last handoffs as C does
(`C/SemTestsHandoff.lean`), for any instruction rules `R`: a call out
pushes the memory's view (`cfg_external_pushes`), its return pops it
(`cfg_extRet_pops`), and a return to the environment replaces the top
context's view with the memory's (`cfg_retOut_records`). `Cfg` checks
only the top-level caller's contract, which sees both views
(`Cfg.ContractOK`): with C's contract that calls in only if the shared
bytes are those the units' last return left (the same defined byte
observations at the same addresses), a call in is allowed
after the return (`cfg_top_unchanged_ok`) and is the environment's
violation after a write of the count (`cfg_top_changed_envBad`).

The frame lemmas for `Cfg`'s own ABI relations (`hv_toAbiList`,
`hv_toAbiRet`, `hv_ofAbiRet`) are here, and `IR/Lc/SemTestsHandoff.lean`
uses them.
-/

namespace VerifiedCC.IR.Cfg.SemTestsHandoff

open VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.C (Event Mem AbiVal EnvOp)
open VerifiedCC.C.SemTestsEnvMem VerifiedCC.C.SemTestsHandoff
open VerifiedCC.Proof.CStep (hv_ptrToInt hv_exposeClosure hv_envOps hv_revealShared hv_exposeFrags)

variable (R : InstrSem) (log : List Event)

/-! ### Frame lemmas -/

theorem hv_toAbi {m m' : Mem} {t v a} (h : ToAbi m t v m' a) : m'.handoffViews = m.handoffViews := by
  cases h with
  | ptr _ h => exact hv_ptrToInt h
  | _ => rfl

theorem hv_toAbiList {m m' : Mem} {vs as} (h : ToAbiList m vs m' as) : m'.handoffViews = m.handoffViews := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [ih, hv_toAbi h]

theorem hv_toAbiRet {m m' : Mem} {t v r} (h : ToAbiRet m t v m' r) : m'.handoffViews = m.handoffViews := by
  cases h with
  | val h => exact hv_toAbi h
  | _ => rfl

theorem hv_retPrep {rb m m' t v r} (h : RetPrep rb t m v m' r) : m'.handoffViews = m.handoffViews := by
  obtain ⟨m₀, he, ht⟩ := h
  rw [hv_toAbiRet ht]
  cases he with
  | expose _ _ _ _ _ hf => exact hv_exposeFrags hf
  | _ => rfl

theorem hv_ofAbiRet {m m' : Mem} {t r v} (h : OfAbiRet m t r m' v) : m'.handoffViews = m.handoffViews := by
  cases h with
  | void => rfl
  | val h => cases h <;> rfl

/-! ### The rules -/

/-- **A call out pushes the memory's view**, the enclosing contexts'
views as before the call. -/
theorem cfg_external_pushes {gs : List Unit} {a : Act} {dst f sig args body term}
    {stk stk' : List Frame} {m m' : Mem} {sym : String} {abis : List AbiVal} {w : Nat} {fr : Frame}
    (h : CallStep R gs log a dst f sig args body term stk m (some (.extCall sym abis w)) (.wait (fr :: stk') m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews := by
  cases h with
  | external _ _ _ _ _ _ _ hta _ hcl hrs => simp [hv_revealShared hrs, hv_exposeClosure hcl, hv_toAbiList hta]

/-- **The external call's return pops the view its call pushed.** -/
theorem cfg_extRet_pops {gs : List Unit} {E : C.EnvSpec} {f : String} {args : List AbiVal} {hist : List Event}
    {rt dst body term} {a a' : Act} {body' term'} {stk stk' : List Frame} {m m' : Mem} {r : Option AbiVal}
    {ops : List EnvOp}
    (h : Step R gs E log (.wait (.pending f args hist rt dst body term a :: stk) m) (some (.extRet r ops))
      (.run body' term' a' stk' m')) :
    m'.handoffViews = m.handoffViews.tail := by
  cases h with
  | extRet hops hr => simp [hv_ofAbiRet hr, hv_envOps hops]

/-- **A return to the environment replaces the top context's view with
the memory's.** -/
theorem cfg_retOut_records {gs : List Unit} {E : C.EnvSpec} {r} {a : Act} {stk stk' : List Frame} {m m' : Mem}
    {x : Option AbiVal} {s : C.Snapshot}
    (h : Step R gs E log (.run [] (.ret r) a stk m) (some (.retOut x s)) (.wait stk' m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews.tail := by
  cases h with
  | retOut _ _ hta hcl hrs _ => (simp [Mem.recordRet, hv_revealShared hrs, hv_exposeClosure hcl, hv_retPrep hta]) <;> rfl

/-! ### The top-level contract sees the units' last return -/

/-- **With the bytes as the return left them, a call in is allowed.** -/
theorem cfg_top_unchanged_ok : ContractOK keepE log memR [] (.callIn 64 [] [] 0 0) :=
  top_unchanged_ok log

/-- **After the environment writes the count, the call in is the
environment's violation.** -/
theorem cfg_top_changed_envBad :
    Step R [] keepE log (.wait [] memR) (some (.callIn 64 [] [.write 0x3000 0] 0 0)) .envWrong :=
  .envBad (.inr ⟨memR₀, top_write, .inl (by rintro ⟨u, fn, b, blk, f, -, -, -, -, -, h⟩; simp [funcIn] at h),
    .inl (top_changed_refused log)⟩)

end VerifiedCC.IR.Cfg.SemTestsHandoff
