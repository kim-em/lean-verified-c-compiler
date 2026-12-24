/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimRetMem
import VerifiedCC.C.SemTestsRetMemRefused

/-!
# Tests: the last window of a return of a result in memory

A synthetic return state built on the fixture `mB` of
`SemTestsRetMemRefused` (the activation `aS` of `SemTestsRetMem`,
returning 24 zero bytes into the environment's object at 4096, with a
shared pointer byte whose block `small` can be placed), at the last
window of the simulation (`RetWin.ret`): C holds the aggregate
`.ret (.agg bs24)` in `mB`, before its store, and `Lc` holds the
object's address `.ret (.ptr (.blk 1 0 .whole))` in `mS`, the memory
after the store; `Lc`'s exposure, at its return, is the identity. The premises are
satisfiable; the transition is checked apart from the re-establishment
of `InvAt` (whole-invariant tests of an admitted unit: Quake Q5 PR 4b).

* `mS_expose`, `mS_expose_at`: the moved exposure there
  (`retMem_expose`): `Lc`'s exposure of the stored bytes at its return
  (`Cfg.RetExpose`) is C's (`ExposeFrags`);
* `lc_retOut`: `Lc` has a return to the environment there, exposing the
  stored bytes (`mS_expose.2 (exposeFrags_bs24 _)`, the identity on
  these fragment-free bytes), converting the address, completing the closure and
  resolving the shared byte.
* `retMem_lastWindow`: every step of `Lc` there is classified by
  `retMemRet_step`: either a silent refusal of the target, with no C
  step (the simulation matches it by `reach_refused`, leaving C where it
  is; on `mB` it does not occur, since the exposure witness
  `mS_expose.2 (exposeFrags_bs24 _)`, `lc_toAbiRet`, `lc_closure` and
  `lc_reveal` give the full success at the memory itself that
  `Lc.Step.retOutRefused` denies), or an undefined step matched by C's
  (`retOutMemShareUB`; nor does it occur, since the exposure witness and
  `lc_toAbiRet` alone give the preparation `Lc.Step.retOutUB` denies),
  or a return to the environment matched by C's `retOutMem` with the
  same event and memories equal up to the external definitions.
* `retMem_lastWindow_retOut`: so `Lc`'s return to the environment and
  C's `retOutMem`, with the same event.
-/

namespace VerifiedCC.Proof.Lower.SimRetMemTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C.Mem
open VerifiedCC.C.SemTestsRetMem VerifiedCC.C.SemTestsRetMemRefused

/-- `Lc`'s memory at the last window: `mB` after the store. -/
abbrev mS : C.Mem := mB.update 1 bufStored

/-- The result object's address. -/
abbrev pRes : C.Ptr := .blk 1 0 .whole

/-- `Lc`'s conversion of the result object's address. -/
theorem lc_toAbiRet : Cfg.ToAbiRet mS (some .ptr) (.ptr pRes) (mS.update 1 { bufStored with exposed := true })
    (some (.mk 64 (BitVec.ofNat 64 (4096 + 0)))) := by
  cases toAbi_at (q := aS.fn.type.ret) (stored_blocks1 mB) rfl rfl with
  | ptr h1 h2 => exact .val (.ptr h1 h2)

/-- Every reachable (so alive) block there is already shared: `Lc`'s
closure, rooted at the address, is done. -/
theorem lc_closure : ((mS.update 1 { bufStored with exposed := true }).freeAll Lc.Cont.stop.scopes).ExposeClosure
    [.ptr pRes] (mS.update 1 { bufStored with exposed := true }) :=
  likeR_expose_done (likeR_stored likeR_mB) rfl _

/-- The resolution places `small` at `0x3004`. -/
theorem lc_reveal : (mS.update 1 { bufStored with exposed := true }).RevealShared
    (C.SemTestsRetMemRefused.memD (some bufStored) { smallH with addr := some 0x3004 }) := by
  rw [stored_eq]; exact small_reveal rfl rfl rfl ⟨rfl, bufStored_noFrag⟩

theorem lc_snap : (C.SemTestsRetMemRefused.memD (some bufStored) { smallH with addr := some 0x3004 }).SnapOK snapB := by
  refine snapB_ok (memD_likeR fun _ h => by cases h; exact ⟨rfl, bufStored_noFrag⟩) rfl rfl rfl fun i => ?_
  by_cases hi : i < 24
  · left
    simp only [bufStored, bs24, C.Mem.setBytes, Nat.zero_le, true_and, List.length_replicate, Nat.zero_add, hi,
      ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate, Option.getD_some]
  · right; simp [bufStored, bs24, C.Mem.setBytes, bufBlk, hi]

/-- The moved exposure at the last window (`retMem_expose`): `Lc`'s
exposure of the 24 stored bytes at its return of the address is C's. -/
theorem mS_expose :
    (∀ {M}, Cfg.RetExpose (some 24) mS (.ptr pRes) M → mS.ExposeFrags bs24 (M.withExt mS.extCalls)) ∧
      (∀ {M}, mS.ExposeFrags bs24 M → Cfg.RetExpose (some 24) mS (.ptr pRes) (M.withExt mS.extCalls)) :=
  retMem_expose (store_bs24 (m := mB) rfl) (by decide) (MemEq.refl _)

/-- `mS_expose` at any choice of addresses. -/
theorem mS_expose_at (f : C.BlockId → Option Nat) {M} (h : (mS.withAddrs f).ExposeFrags bs24 M) :
    Cfg.RetExpose (some 24) (mS.withAddrs f) (.ptr pRes) (M.withExt mS.extCalls) :=
  (retMem_expose_at f (store_bs24 (m := mB) rfl) (by decide) (MemEq.refl _)).2 h

/-- **`Lc` returns to the environment at the last window**, for any
activation whose signature returns a pointer and that records the
24-byte result in memory (`Lc.Func.resBytes`) and that has no pending
result object (`Lc.Act.tmps`): its exposure of the stored bytes, which
hold no pointer fragment, changes nothing. -/
theorem lc_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    ∃ r s t', Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mS) (some (.retOut r s)) t' :=
  ⟨_, _, _, .retOut_nil htm (fun _ _ _ _ h => nomatch h)
    ⟨mS, by rw [hrb]; exact mS_expose.2 (exposeFrags_bs24 _), by rw [hsig]; exact lc_toAbiRet⟩
    lc_closure lc_reveal lc_snap⟩

/-- **Every step of `Lc` at the last window of the return is classified**,
from `mB` before the store: either a silent refusal of the target (no C
step is claimed), or an undefined step of `Lc` matched by C's, or a
return to the environment, matched by a C step with the same label. -/
theorem retMem_lastWindow {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    {l : Option C.Event} {t' : Lc.State} (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24)
    (h : Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mS) l t') :
    (l = none ∧ t' = .refused) ∨ (l = none ∧ t' = .wrong ∧ C.Step LS E log (.ret (.agg bs24) .stop aS [] mB) none .wrong) ∨
      ∃ c', C.Step LS E log (.ret (.agg bs24) .stop aS [] mB) l c' ∧
        ∃ e mC mL', c' = .wait (C.recordEv [] e) mC ∧ t' = .wait (Lc.recordEv [] e) mL' ∧ MemEq mC mL' := by
  rcases retMemRet_step (L := LS) (k := .stop) (stk := []) (stk' := [])
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) rfl objSize_t (by decide) objAlign_t padStore_bs24
    (store_bs24 (m := mB) rfl) hsig htm hrb rfl mS_expose.1 (fun f _ h => mS_expose_at f h) h with
    h | h | ⟨_, _, _, _, m₄, _, _, rfl, -, rfl, -, -, -, -, hc⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, hc, _, _, _, rfl, rfl, memEq_withExt m₄.recordRet _⟩)

/-- **So `Lc`'s return to the environment and C's `retOutMem`**: `Lc`
returns the address with some event, and C, from the aggregate, returns
with that event too, to a waiting state with the same frames and a
memory equal to `Lc`'s up to the external definitions. -/
theorem retMem_lastWindow_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) (htm : a'.tmps = []) (hrb : a'.fn.resBytes = some 24) :
    ∃ r s t' c', Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mS) (some (.retOut r s)) t' ∧
      C.Step LS E log (.ret (.agg bs24) .stop aS [] mB) (some (.retOut r s)) c' ∧
      ∃ e mC mL', c' = .wait (C.recordEv [] e) mC ∧ t' = .wait (Lc.recordEv [] e) mL' ∧ MemEq mC mL' := by
  obtain ⟨r, s, t', h⟩ := lc_retOut (us := us) (E := E) (log := log) hsig htm hrb
  rcases retMem_lastWindow hsig htm hrb h with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨c', hc, ht⟩
  · cases ht
  · cases ht
  · exact ⟨r, s, t', c', h, hc, ht⟩

end VerifiedCC.Proof.Lower.SimRetMemTests
