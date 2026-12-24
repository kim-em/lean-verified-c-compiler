/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.SemTestsExpose
import VerifiedCC.Proof.Lower.RetMemFacts

/-!
# Tests: only the return to the environment exposes a result in memory

One compiled function, `fnR`, whose result is returned in memory
(`Func.resBytes = some 1`, its address returned as a pointer), returns
the address of its result object, block 0 of `memP`
(`SemTestsExpose`), whose first byte is a fragment of a pointer to
`tgt` (block 1), live, with no address and not exposed (Quake Q5 PR C2,
#1544's F1; the C side is `C.SemTestsInternalMem.ret_mem_no_expose`).

* `ext_exposes`, `ext_prep_exposes`: returned to the environment, the
  preparation of the return (`Cfg.RetPrep`, the premise of
  `Lc.Step.retOut` and `Lc.Step.retOutRefused`) exposes the stored
  fragments (`Cfg.RetExpose`, as `C.Step.retOutMem`): some preparation
  exposes `tgt`, and every one leaves `tgt` exposed.
* `int_no_expose`: returned into a caller of the units, the same
  function's return (`Lc.Step.retInternal`, as `C.Step.retInternalMem`)
  resumes the caller with the memory as it was, `tgt` still with no
  address and not exposed, and it is the only step there.
-/

namespace VerifiedCC.IR.Lc.SemTestsRetExpose

open VerifiedCC.IR VerifiedCC.C VerifiedCC.IR.Lc VerifiedCC.IR.Lc.SemTests VerifiedCC.IR.Lc.SemTestsExpose
open VerifiedCC.Proof.Lower

/-- A function returning a 1-byte result in memory: its result is the
result object's address. -/
def fnR : Func := { fnInt with sig := { params := [], ret := some .ptr }, resBytes := some 1 }

/-- An activation of `fnR`. -/
def aR : Act := Act.start 0 fnR []

/-- The result object's address: block 0 of `memP`. -/
abbrev p0 : Ptr := .blk 0 0 .whole

/-- Before the return, `tgt` has no address and is not exposed. -/
theorem tgt_before : (memP.blocks 1).map (fun blk => (blk.exposed, blk.addr)) = some (false, none) := rfl

/-- **The return to the environment exposes `tgt`**: `fnR`'s
preparation of its return exposes the fragment in its result object
(`Cfg.RetExpose.expose`, `expose_tgt`), which gives `tgt` an address
and exposes it. -/
theorem ext_exposes : Cfg.RetExpose aR.fn.resBytes memP (.ptr p0) memP' ∧
    (memP'.blocks 1).map (·.exposed) = some true :=
  ⟨.expose (pp := p0) (b := 0) (off := 0) (blk := arrP) rfl rfl rfl rfl (by decide) expose_tgt, rfl⟩

/-- **Every preparation of the return to the environment leaves `tgt`
exposed**: its exposure is of the result object's one byte, the
fragment of the pointer to the live `tgt`, which exposes `tgt`
(`Mem.ExposeFrags.fragLive`, `exp_ptrToInt`), and the conversion of the
address keeps it so (`pk_ptrToInt`). -/
theorem ext_prep_exposes {m₁ : Mem} {r : Option AbiVal}
    (h : Cfg.RetPrep aR.fn.resBytes aR.fn.sig.ret memP (.ptr p0) m₁ r) : Exp m₁ 1 := by
  obtain ⟨M, he, ht⟩ := h
  obtain ⟨_, -, -, hpi⟩ := toAbiRet_ptr ht
  refine Exp.keep ?_ (pk_ptrToInt hpi)
  cases he with
  | expose hn hb _ _ _ hef =>
    cases hn
    cases hb
    change Mem.ExposeFrags memP [.frag (.blk 1 0 .whole) 0] M at hef
    cases hef with
    | fragLive _ hpi' hrest =>
      cases hrest
      exact exp_ptrToInt hpi'
    | fragDead hl _ _ => exact absurd (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memP, tgt, arr]) hl
    | other hne _ => exact absurd rfl (hne _ _)

/-- **The return into a caller of the units exposes nothing**: from the
same function, with the same result object, the caller resumes with
the address and the memory as it was (`Lc.Step.retInternal`; `.stop`
has no scope to free), `tgt` still with no address and not exposed;
every step there is this one. -/
theorem int_no_expose {E : EnvSpec} {log : List Event} {dst : Option ATemp} {k' : Cont} {a' : Act}
    {stk : List Frame} :
    Step [] E log (.ret (.ptr p0) .stop aR (.internal dst k' a' :: stk) memP) none
        (.stmt .skip k' (a'.setDst dst (.ptr p0)) stk memP) ∧
      (∀ {l : Option Event} {s : State}, Step [] E log (.ret (.ptr p0) .stop aR (.internal dst k' a' :: stk) memP) l s →
        l = none ∧ s = .stmt .skip k' (a'.setDst dst (.ptr p0)) stk memP) ∧
      (memP.blocks 1).map (fun blk => (blk.exposed, blk.addr)) = some (false, none) := by
  refine ⟨.retInternal (by simp [Val.Indet]), fun h => ?_, rfl⟩
  cases h with
  | retInternal => exact ⟨rfl, rfl⟩
  | retIndetUB hv => simp [Val.Indet] at hv
  | retOut hne | retOutRefused hne | retOutUB hne => exact absurd rfl (hne _ _ _ _)

end VerifiedCC.IR.Lc.SemTestsRetExpose
