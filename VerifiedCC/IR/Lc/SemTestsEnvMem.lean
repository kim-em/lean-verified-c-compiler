/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.C.SemTestsEnvMem

/-!
# Regression tests of the `Lc` semantics: memory-aware contracts (#237)

The C tests' contracts (`C/SemTestsEnvMem.lean`) in `Lc`, on the same
memories. `Lc` checks no library clause (`Contract.pre`,
`Contract.allowed`: they are read at the calling unit's edition, which
`Lc` does not have), only the top-level caller's contract, which sees the
shared view of the `Lc` state's memory (`Lc.ContractOK`,
`C.Mem.sharedView`):

* a `strlen` contract whose result is the length in memory: `Lc` takes a
  return of the wrong length, which C's contract refuses on the view of
  the same memory (`lc_strlen_unchecked`);
* a decrement that frees at zero: `Lc` takes the decrement and then a
  return that keeps the object, which C's contract refuses on the view of
  the memory after the decrement (`lc_dec_unchecked`);
* a top-level contract that requires a valid object behind a pointer
  argument, which `Lc` checks: a call in with a pointer to the object is
  allowed (`lc_toplevel_obj_ok`); one with a pointer to nothing is the
  environment's violation, and nothing else (`lc_toplevel_dangling_envBad`),
  and so is one whose own operations free the object first: the check
  sees the memory after them (`lc_toplevel_freed_envBad`).
-/

namespace VerifiedCC.IR.Lc.SemTestsEnvMem

open VerifiedCC.IR VerifiedCC.IR.Lc
open VerifiedCC.C (Event)
open VerifiedCC.C.SemTestsEnvMem

variable (log : List Event) (a : Act)

/-! ### `strlen` -/

/-- `strlen(s)` pending, with `s` at `x`, its `size_t` result discarded. -/
def lcStrFrame (x : Nat) : Frame := .pending "strlen" [a64 x] [] (some ⟨.int .b64 false, false⟩) none .stop a

/-- **`Lc` takes a return of the wrong length**, which C's contract
refuses on the view of the same memory (where it allows the length in
memory). -/
theorem lc_strlen_unchecked (hbr : ¬ C.RetBreach log memS) :
    (∃ s', Step [] strlenE log (.wait [lcStrFrame a 0x1000] memS) (some (.extRet (some (a64 3)) [])) s' ∧
      s' ≠ .envWrong) ∧
    ¬ C.ContractOK C.SemTests.L2 strlenE log memS [strFrame 0x1000] (.extRet (some (a64 3)) []) ∧
    C.ContractOK C.SemTests.L2 strlenE log memS [strFrame 0x1000] (.extRet (some (a64 2)) []) :=
  ⟨⟨_, .extRet .nil (.val .int) hbr, fun h => by cases h⟩, strlen_three_refused log, strlen_allowed log⟩

/-! ### A decrement that frees at zero -/

/-- `dec(p)` pending, with the history `hist`. -/
def lcDecFrame (hist : List Event) : Frame := .pending "dec" [a64 0x3000] hist none none .stop a

/-- **`Lc` takes the decrement, then a return that keeps the object**,
which C's contract refuses on the view of the memory after the
decrement (where it allows the return that frees it). -/
theorem lc_dec_unchecked (hbr : ¬ C.RetBreach log memC₁) :
    Step [] decE log (.wait [lcDecFrame a []] (memC 1)) (some (.envStep [.write 0x3000 0]))
      (.wait [lcDecFrame a [.envStep [.write 0x3000 0]]] memC₁) ∧
    Step [] decE log (.wait [lcDecFrame a [.envStep [.write 0x3000 0]]] memC₁) (some (.extRet none []))
      (.stmt .skip .stop (a.setDst none .void) [] memC₁) ∧
    ¬ C.ContractOK C.SemTests.L2 decE log memC₁ [decFrame [.envStep [.write 0x3000 0]]] (.extRet none []) ∧
    C.ContractOK C.SemTests.L2 decE log memC₁ [decFrame [.envStep [.write 0x3000 0]]]
      (.extRet none [.free 0x3000]) :=
  ⟨.envStep dec_write_ops, .extRet .nil .void hbr, dec_keep_refused log, dec_free_at_zero log⟩

/-! ### A top-level contract that requires an object behind a pointer -/

/-- `int g(int *p)`. -/
def fnG : Func :=
  { name := ⟨"g", false⟩, sig := { params := [.ptr], ret := some (.int .b32 true), fnParams := [false] }, slots := [], params := [(0, .ptr)], body := .ret none }

def unitG : Lc.Unit := { target := "x86_64-linux", syms := [⟨"g", false⟩], globals := [], decls := [], funcs := [fnG] }

theorem target_g {m : C.Mem} (h : m.blocks 0 = some gBlk) : CallInTarget [unitG] m 64 0 fnG :=
  ⟨0, gBlk, "g", h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shape_g {m : C.Mem} (h : m.blocks 0 = some gBlk) (x : Nat) : CallInShape [unitG] m 64 [a64 x] :=
  .inr ⟨0, fnG, target_g h, rfl⟩

/-- **A call in with a pointer to the object is allowed.** -/
theorem lc_toplevel_obj_ok : ContractOK objE log memG [] (.callIn 64 [a64 0x3000] [] 0 0) :=
  toplevel_obj_ok log

/-- **A call in with a pointer to nothing is the environment's
violation**, and nothing else. -/
theorem lc_toplevel_dangling_envBad :
    Step [unitG] objE log (.wait [] memG) (some (.callIn 64 [a64 0x5000] [] 0 0)) .envWrong ∧
      ∀ s', Step [unitG] objE log (.wait [] memG) (some (.callIn 64 [a64 0x5000] [] 0 0)) s' → s' = .envWrong := by
  have hc : ¬ ContractOK objE log memG [] (.callIn 64 [a64 0x5000] [] 0 0) := toplevel_dangling_refused log
  refine ⟨.envBad (.inr ⟨memG, .nil, shape_g rfl _, .inl hc⟩), fun s' h => ?_⟩
  cases h with
  | callIn h _ hops => cases hops; exact absurd h hc
  | callInUB h _ hops => cases hops; exact absurd h hc
  | envBad => rfl

/-- **A call in whose operations free the object first is the
environment's violation**: the check sees the memory after them. -/
theorem lc_toplevel_freed_envBad :
    Step [unitG] objE log (.wait [] memG) (some (.callIn 64 [a64 0x3000] [.free 0x3000] 0 0)) .envWrong :=
  .envBad (.inr ⟨memGf, toplevel_free_ops, shape_g rfl _, .inl (toplevel_freed_refused log)⟩)

/-! ### The projected, erased history (#699, #751) -/

/-- **`Lc`'s top-level check sees the history as C's does**: projected
(the past private byte masked, the shared one kept) and with the layout
witnesses erased (`C.SemTestsEnvMem.projE`). -/
theorem lc_toplevel_projected : ContractOK projE logPQ memPQ [] (.callIn 64 [] [] 2 7) := by
  simp [ContractOK, projE, logPQ, memPQ, C.Mem.histView, C.histViewOf, Event.eraseLog, C.Snapshot.restrict]
  exact ⟨_, _, ⟨rfl, rfl⟩, by simp [C.Snapshot.restrict, snapPQ]⟩

end VerifiedCC.IR.Lc.SemTestsEnvMem
