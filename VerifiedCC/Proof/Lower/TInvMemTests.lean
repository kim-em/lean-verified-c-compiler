/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.Proof.Progress.RetMemTests

/-!
# Tests of the typing invariant at `mem := true`

Regressions for `TInvAt` with calls returned in memory at statement
position (`Typed.memStmt`, Quake Q5 PR C2-low-1b), on `unitM`
(`Progress.RetMemTests`: `void g(void) { f(); }`, `f` returning a
24-byte structure in memory), typed at `fl := true`, `vol := true`,
`mem := true` (`unitM_mem`):

- `g`'s statement `f();` has `TInvAt` at `mem := true` and not at
  `mem := false` (`TInvAt`);
- its full expression is of `MemETAt` (`fCall_memET`), and not typed as
  an expression (`ExprTAt`, `fCall_not_exprT`): `Typed.expr` refuses the
  call (`funTypeOk`);
- the unfolding of the call (`Red.unfold`) is of `MemRAt`
  (`fCall_unfold`), and not of `TRAt`, so of the call's stage
  (`MemRAt.callOp`), with its callee typed (`fCall_unfold_callOp`);
- a trace from the statement: the first step (`Step.exprS`) is to the
  full expression, and it and the next step keep `TInvAt` at
  `mem := true` (`TInvAt.cstep`, with `Progress.SInvAt.step`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.TInvMemTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.Proof.Progress.RetMemTests

/-- The tests' units are at today's profile (`C.Profile.base`). -/
scoped instance (ps : List Program) : Profiles ps := { profile := fun _ => C.Profile.base }

/-- An activation of `g`. -/
def aG : C.Act := C.Act.start 0 gF gBody

/-- `unitM`'s typing at `fl := true`, `vol := true`, `mem := true`. -/
theorem unitM_typed : ∀ P ∈ [unitM], Typed.checkAt true P false true false false true = true := fun P hP => by
  simp only [List.mem_singleton] at hP; subst hP; exact unitM_mem.2

/-- `g`'s statement `f();` and its continuation are typed at `mem := true`. -/
theorem gStmt_tinv {bs : List C.BlockId} {m : C.Mem} :
    TInvAt [unitM] ⟨true, true, false, false, true⟩ (.stmt (.expr fCall) (.endBlock bs .stop) aG [] m) :=
  ⟨⟨unitM, rfl, by decide +kernel, trivial⟩, fun _ h => nomatch h⟩

/-- And not at `mem := false`: `Typed.stmt` refuses it. -/
theorem gStmt_not_tinvAt {bs : List C.BlockId} {m : C.Mem} :
    ¬ TInvAt [unitM] ⟨true, true, false, false, false⟩ (.stmt (.expr fCall) (.endBlock bs .stop) aG [] m) := by
  rintro ⟨⟨P, hP, h, -⟩, -⟩
  cases hP
  revert h; decide +kernel

/-- Nor at `vla := true`, even at `mem := true`: `Typed.stmt` types a
memory statement only at `vla := false`. -/
theorem gStmt_not_tinvVla {bs : List C.BlockId} {m : C.Mem} :
    ¬ TInvAt [unitM] ⟨true, true, true, false, true⟩ (.stmt (.expr fCall) (.endBlock bs .stop) aG [] m) := by
  rintro ⟨⟨P, hP, h, -⟩, -⟩
  cases hP
  revert h; decide +kernel

/-- The full expression of `f();` is of `MemETAt` (`memR_of_memStmt`). -/
theorem fCall_memET {k : C.Cont} (hk : ActT [unitM] aG fun Y ret => TypedKAt Y ret ⟨true, true, false, false, true⟩ k) :
    MemETAt [unitM] true true false (.src fCall) .discard k aG := by
  obtain ⟨P, hP, hk⟩ := hk
  cases hP
  exact ⟨.inl rfl, unitM, rfl, hk, memR_of_memStmt (by decide +kernel)⟩

/-- And not typed as an expression (`ExprTAt`): no typing fact of
`SrcTAt` holds of the call. -/
theorem fCall_not_exprT {c : C.ExprCont} {k : C.Cont} : ¬ ExprTAt [unitM] ⟨true, true, false, false, true⟩ (.src fCall) c k aG := by
  rintro ⟨P, hP, ht, -⟩
  cases hP
  cases ht with
  | src h =>
    rcases h with h | h | h | ⟨_, _, _, _, _, _, _, _, he, -⟩ | ⟨⟨⟩, -⟩
    · revert h; decide +kernel
    · revert h; decide +kernel
    · revert h; decide +kernel
    · cases he

/-- The unfolding of `f()` (`Red.unfold`) is the call's stage, its
callee typed (`MemRAt.callOp`). -/
theorem fCall_unfold {X : C.Ctx} {m : C.Mem} :
    C.Red X (.src fCall) m (.op (.call fCallee #[] fTy false) tTy [.src fCallee]) m ∧
      MemRAt (actY unitM aG) true true false (.op (.call fCallee #[] fTy false) tTy [.src fCallee]) := by
  have hr : C.Red X (.src fCall) m (.op (.call fCallee #[] fTy false) tTy [.src fCallee]) m :=
    show C.Red X (.src (.mk (.call fCallee #[] fTy false) tTy .rvalue default)) m
      (.op (.call fCallee #[] fTy false) tTy ([fCallee].map .src)) m from .unfold rfl
  exact ⟨hr, memR_red hr (memR_of_memStmt (by decide +kernel))⟩

/-- The unfolded call is not of `TRAt` (no source typing fact holds of
the call, at any category and location), so its `MemRAt` is the call's
stage (`MemRAt.callOp`), not `MemRAt.tr`; its callee is typed. -/
theorem fCall_unfold_callOp :
    ¬ TRAt (actY unitM aG) ⟨true, true, false, false, true⟩ (.op (.call fCallee #[] fTy false) tTy [.src fCallee]) ∧
      TRAt (actY unitM aG) ⟨true, true, false, false, true⟩ (.src fCallee) := by
  have hm : Typed.memCallOk (actY unitM aG) fCallee #[] fTy tTy true true false false = true := by decide +kernel
  refine ⟨?_, ?_⟩
  · rintro (_ | _ | _ | _ | ⟨⟨c, l, h⟩, -⟩)
    rcases h with h | h | h | ⟨_, _, _, _, _, _, _, _, he, -⟩ | ⟨⟨⟩, -⟩
    · revert h; simp only [Typed.expr]; decide +kernel
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · cases he
  · exact .src (memCallOk_fn hm)

/-- **A trace of `f();` at `mem := true`**: from `g`'s statement, with
the progress invariant at `mem := true` (`hU`, `hsi`), the first step
is to the full expression (`Step.exprS`; it is of `MemETAt` by
`fCall_memET`), and both it and the next state have `TInvAt`
(`TInvAt.cstep`, with `Progress.SInvAt.step`). -/
example {E : C.EnvSpec} {log : List C.Event} {bs : List C.BlockId} {m : C.Mem} {l₁ l₂ : Option C.Event}
    {s₁ s₂ : C.State} (hU : Progress.UnitsAt ⟨true, true, false, false, true⟩ (srcL [unitM]))
    (hsi : Progress.SInvAt ⟨true, true, false, false, true⟩ (srcL [unitM]) (.stmt (.expr fCall) (.endBlock bs .stop) aG [] m))
    (h₁ : C.Step (srcL [unitM]) E log (.stmt (.expr fCall) (.endBlock bs .stop) aG [] m) l₁ s₁)
    (h₂ : C.Step (srcL [unitM]) E log s₁ l₂ s₂) :
    s₁ = .expr (.src fCall) .discard (.endBlock bs .stop) aG [] m ∧
      TInvAt [unitM] ⟨true, true, false, false, true⟩ s₁ ∧ TInvAt [unitM] ⟨true, true, false, false, true⟩ s₂ := by
  obtain ⟨-, rfl⟩ := exprStmt_step h₁
  have ht₁ := TInvAt.cstep unitM_typed h₁ hsi gStmt_tinv
  exact ⟨rfl, ht₁, TInvAt.cstep unitM_typed h₂ (Progress.SInvAt.step hU h₁ hsi) ht₁⟩

end VerifiedCC.Proof.Lower.TInvMemTests
