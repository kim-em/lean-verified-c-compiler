/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.Proof.Progress.VlaProgressTests
import VerifiedCC.Proof.Progress.VlaGETests

/-!
# Tests of the typing invariant at `vla := true`

VLA PR 2b-ii (docs/design/VLA.md, section 10, row 2): `TInvAt` at the
flag `vla`, on the fixtures of the progress invariant's tests
(`Progress.VlaProgressTests`, `Progress.VlaGETests`):

- the statement `vlaBound "b" 3` of `vbUnit` (`vbStmt`) is typed at
  `vla := true` and not at `false`, and every C step from it keeps
  `TInvAt` at `vla := true` (`TInvAt.cstep`, its `vlaBoundS` case), as
  does every step from the bound's value context (`vbState`, the
  `vlaBoundV` case);
- `sizeof` of a variable length array type (`vlaSz`) and `p + 1` through
  a pointer to one (`vmAdd`) are typed at `vla := true` and not at
  `false`; every redex step from them (`Red.vmUnfold`) keeps `TRAt`, and
  so does every step of `p + 1` once its operands are values (the start
  of its stride, `Red.vmStride`, through `seqRest`).

Owner: the VLA lane (2b-ii).
-/

namespace VerifiedCC.Proof.Lower.TInvVlaTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.Proof.Progress.VlaProgressTests

/-- The tests' units are at today's profile (`C.Profile.base`). -/
scoped instance (ps : List Program) : Profiles ps := { profile := fun _ => C.Profile.base }

theorem srcL_vb : srcL [vbUnit] = LV := rfl

/-- `vbUnit` is typed at `vla := true`. -/
theorem vb_checkAt : ∀ P ∈ [vbUnit], Typed.checkAt false P true false = true := by
  intro P hP
  simp only [List.mem_singleton] at hP; subst hP
  decide +kernel

/-- The bound statement and its continuation are typed at `vla := true`. -/
theorem vbStmt_tinv : TInvAt [vbUnit] false true false vbStmt :=
  ⟨⟨vbUnit, rfl, by decide +kernel, by decide +kernel, trivial⟩, fun _ h => nomatch h⟩

/-- Not at `vla := false`: `Typed.stmt` has no `vlaBound` there. -/
theorem vbStmt_not_tinv : ¬ TInvAt [vbUnit] false false false vbStmt := fun h => by
  obtain ⟨⟨P, hP, h₁, -⟩, -⟩ := h
  have : P = vbUnit := by simpa [vbStmt, vbAct] using hP.symm
  subst this
  revert h₁; decide +kernel

/-- Every C step from `vbStmt` keeps `TInvAt` at `vla := true`. -/
theorem vbStmt_cstep {E : C.EnvSpec} {log : List C.Event} {l} {s' : C.State}
    (h : C.Step (srcL [vbUnit]) E log vbStmt l s') : TInvAt [vbUnit] false true false s' :=
  TInvAt.cstep vb_checkAt h (srcL_vb ▸ vbStmt_sInv) vbStmt_tinv

/-- The bound's value context of `vbState` is typed at `vla := true`. -/
theorem vbState_tinv : TInvAt [vbUnit] false true false vbState :=
  ⟨.inl ⟨vbUnit, rfl, .val, rfl, by decide +kernel, trivial⟩, fun _ h => nomatch h⟩

/-- Every C step from `vbState`, the bound's store among them, keeps it. -/
theorem vbState_cstep {E : C.EnvSpec} {log : List C.Event} {l} {s' : C.State}
    (h : C.Step (srcL [vbUnit]) E log vbState l s') : TInvAt [vbUnit] false true false s' :=
  TInvAt.cstep vb_checkAt h (srcL_vb ▸ vbState_sInv) vbState_tinv

open VerifiedCC.Proof.Progress.VlaGETests in
/-- The context of `VlaGETests`' expressions. -/
private def Yw : Typed.Ctx := Progress.ctxOf wUnit aW

open VerifiedCC.Proof.Progress.VlaGETests in
theorem vlaSz_srcT : SrcTAt Yw false true false vlaSz ∧ ¬ SrcTAt Yw false false false vlaSz :=
  ⟨.inl (by decide +kernel), not_srcT_vm rfl⟩

open VerifiedCC.Proof.Progress.VlaGETests in
theorem vmAdd_srcT : SrcTAt Yw false true false vmAdd ∧ ¬ SrcTAt Yw false false false vmAdd :=
  ⟨.inl (by decide +kernel), not_srcT_vm rfl⟩

open VerifiedCC.Proof.Progress.VlaGETests in
/-- Every redex step from `sizeof(int[b])` (its unfolding,
`Red.vmUnfold`) keeps `TRAt` at `vla := true`. -/
theorem vlaSz_red {X : C.Ctx} {m m' : C.Mem} {r' : C.RExpr} (h : C.Red X (.src vlaSz) m r' m') :
    TRAt Yw false true false r' :=
  red_TR h (.src vlaSz_srcT.1)

open VerifiedCC.Proof.Progress.VlaGETests in
/-- So does every redex step from `p + 1`. -/
theorem vmAdd_red {X : C.Ctx} {m m' : C.Mem} {r' : C.RExpr} (h : C.Red X (.src vmAdd) m r' m') :
    TRAt Yw false true false r' :=
  red_TR h (.src vmAdd_srcT.1)

open VerifiedCC.Proof.Progress.VlaGETests in
/-- And every step of `p + 1` once both operands are values: the start
of its stride (`Red.vmStride`), typed through `seqRest` (`srcT_seqRest`
at `vla := true`), or its result. -/
theorem vmAdd_stride {n ty c l} (he : vmAdd = .mk n ty c l) {X : C.Ctx} {m m' : C.Mem} {r' : C.RExpr}
    {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint} (h : C.Red X (.op n ty [.val v₁ f₁, .val v₂ f₂]) m r' m') :
    TRAt Yw false true false r' :=
  red_TR h (.op ⟨c, l, he ▸ vmAdd_srcT.1⟩ fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact .val)

end VerifiedCC.Proof.Lower.TInvVlaTests
