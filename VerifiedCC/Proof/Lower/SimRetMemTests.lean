/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimRetMem
import VerifiedCC.C.SemTestsRetMemShare

/-!
# Tests: the last window of a return of a result in memory

A synthetic return state built on the activation and memory fixture of
`s` of `SemTestsRetMem` (whose body is a synthetic `.ret none`; the
state is made by hand, as in `SemTestsRetMemShare.retOutMem_room`),
returning 24 zero bytes into the environment's object at 4096, at the
last window of the simulation (`RetWin.ret`): C holds the aggregate
`.ret (.agg zeros)` in `mGood`, before its store, and `Lc` holds the
object's address `.ret (.ptr pRes)` in `mSt`, the memory after the
store and the (identity) exposure. The premises are satisfiable and are not `UnitsAt`'s (whose
`noSret` excludes this return today): the transition is checked apart
from the re-establishment of `InvAt`.

* `lc_retOut`: `Lc` has a return to the environment there, converting
  the address and completing the closure.
* `retMem_lastWindow`: every step of `Lc` there is matched by a step of
  C with the same label (`retMemRet_step`): an undefined one by an
  undefined one, a return to the environment by C's `retOutMem` with the
  same event and memories equal up to the external definitions.
* `retMem_lastWindow_retOut`: so `Lc`'s return to the environment and
  C's `retOutMem`, with the same event.
-/

namespace VerifiedCC.Proof.Lower.SimRetMemTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C.Mem
open VerifiedCC.C.SemTestsRetMem VerifiedCC.C.SemTestsRetMemShare

/-- Every block of `mCv` is shared: `Lc`'s closure, rooted at the
address, is done. -/
theorem cv_closure_ptr : (mCv.freeAll Lc.Cont.stop.scopes).ExposeClosure [.ptr pRes] mCv := by
  refine .done fun b blk _ hb => ?_
  change mCv.blocks b = some blk at hb
  rw [cv_blocks] at hb
  split at hb
  · cases hb; rfl
  · split at hb
    · cases hb; rfl
    · cases hb

/-- `Lc`'s conversion of the result object's address. -/
theorem lc_toAbiRet : Cfg.ToAbiRet mSt (some .ptr) (.ptr pRes) mCv (some (.mk 64 (BitVec.ofNat 64 (4096 + 0)))) := by
  cases toAbi_res with
  | ptr h1 h2 => exact .val (.ptr h1 h2)

/-- **`Lc` returns to the environment at the last window**, for any
activation whose signature returns a pointer. -/
theorem lc_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) :
    ∃ r s t', Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSt) (some (.retOut r s)) t' :=
  ⟨_, _, _, .retOut (fun _ _ _ _ h => nomatch h) (by rw [hsig]; exact lc_toAbiRet) cv_closure_ptr cv_snap⟩

/-- **Every step of `Lc` at the last window of `s`'s return is matched
by a step of C with the same label**, from `mGood` before the store. -/
theorem retMem_lastWindow {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    {l : Option C.Event} {t' : Lc.State} (hsig : a'.fn.sig.ret = some .ptr)
    (h : Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSt) l t') :
    ∃ c', C.Step LS E log (.ret (.agg zeros) .stop aS [] mGood) l c' ∧ ((t' = .wrong ∧ c' = .wrong) ∨
      ∃ e mC mL', c' = .wait (C.recordEv [] e) mC ∧ t' = .wait (Lc.recordEv [] e) mL' ∧ MemEq mC mL') := by
  rcases retMemRet_step (L := LS) (bs := zeros) (k := .stop) (a := aS) (stk := []) (m := mGood) (stk' := [])
    (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h) rfl sz_t (by decide) al_t pad_zeros store_zeros hsig rfl (exposeFrags_ints fun x hx => ⟨0, List.eq_of_mem_replicate hx⟩) (MemEq.refl _) h with
    ⟨rfl, rfl, hc⟩ | ⟨_, _, _, m₃, _, rfl, -, rfl, -, -, hc⟩
  · exact ⟨_, hc, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, hc, .inr ⟨_, _, _, rfl, rfl, memEq_withExt m₃.recordRet _⟩⟩

/-- **So `Lc`'s return to the environment and C's `retOutMem`**: `Lc`
returns the address with some event, and C, from the aggregate, returns
with that event too, to a waiting state with the same frames and a
memory equal to `Lc`'s up to the external definitions. -/
theorem retMem_lastWindow_retOut {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {a' : Lc.Act}
    (hsig : a'.fn.sig.ret = some .ptr) :
    ∃ r s t' c', Lc.Step us E log (.ret (.ptr pRes) .stop a' [] mSt) (some (.retOut r s)) t' ∧
      C.Step LS E log (.ret (.agg zeros) .stop aS [] mGood) (some (.retOut r s)) c' ∧
      ∃ e mC mL', c' = .wait (C.recordEv [] e) mC ∧ t' = .wait (Lc.recordEv [] e) mL' ∧ MemEq mC mL' := by
  obtain ⟨r, s, t', h⟩ := lc_retOut (us := us) (E := E) (log := log) hsig
  obtain ⟨c', hc, ht | ht⟩ := retMem_lastWindow hsig h
  · cases h with
    | retOut => simp at ht
  · exact ⟨r, s, t', c', h, hc, ht⟩

end VerifiedCC.Proof.Lower.SimRetMemTests
