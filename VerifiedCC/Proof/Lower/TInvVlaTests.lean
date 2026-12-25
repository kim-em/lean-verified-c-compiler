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
  of its stride, `Red.vmStride`, through `seqRest`); the unfoldings'
  results are given concretely (`vlaSz_unfold`, `vmAdd_unfold`);
- `vbState` is not typed at `vla := false`, and the allocation size's
  context `.vlaAlloc` is typed only at `vla := true`;
- every redex step from a typed bound expression `vlaBoundExpr` once its
  size is a value (`Red.vlaBoundL`) keeps `TRAt`.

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

/-- Through `TInvM.cstep` at `vla := true` and `mem := false` (its premises
`vl = true → vo = false` and `vl = true → mem = false` hold): the VLA path
is reached by the generic entry point too. -/
theorem vbStmt_cstepM {E : C.EnvSpec} {log : List C.Event} {l} {s' : C.State}
    (h : C.Step (srcL [vbUnit]) E log vbStmt l s') : TInvM [vbUnit] false true false false s' :=
  TInvM.cstep vb_checkAt h (srcL_vb ▸ vbStmt_sInv) vbStmt_tinv

/-- `vbUnit` is typed at `vla := true` and `mem := true` too: the `vla`
arm of `Typed.func` types the body at `mem := false` (`Progress.stmt_vla_mem`). -/
theorem vb_checkAtM : ∀ P ∈ [vbUnit], Typed.checkAt false P true false false false true = true := by
  intro P hP
  simp only [List.mem_singleton] at hP; subst hP
  decide +kernel

/-- Entering `f` (`tinv_entry`) at `vla := true` and `mem := true` gives an
activation of `f` its body's typing at those flags. -/
example {a : C.Act} (hu : a.unit = 0) (hfn : a.fn = vbFn) (hb : a.body = vbBody) (bs : List C.BlockId) :
    ActT [vbUnit] a fun Y ret =>
      Typed.stmt Y ret vbBody.body false true false false false true = true ∧
        TypedKAt Y ret false true false true (.endBlock bs .stop) := by
  have hd : (srcL [vbUnit]).funDefIn 0 "f" = some (vbFn, vbBody) := by
    simp [C.Linked.funDefIn, vbUnit, vbFn]
  exact tinv_entry (ps := [vbUnit]) vb_checkAtM hd hu hfn hb bs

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
/-- And the start of the stride of `p + 1` once both operands are
values (`Red.vmStride`): every step from that state is typed through
`seqRest` (`srcT_seqRest` at `vla := true`). The later steps of the
stride are not covered here. -/
theorem vmAdd_stride {n ty c l} (he : vmAdd = .mk n ty c l) {X : C.Ctx} {m m' : C.Mem} {r' : C.RExpr}
    {v₁ v₂ : C.Val} {f₁ f₂ : C.Footprint} (h : C.Red X (.op n ty [.val v₁ f₁, .val v₂ f₂]) m r' m') :
    TRAt Yw false true false r' :=
  red_TR h (.op ⟨c, l, he ▸ vmAdd_srcT.1⟩ fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> exact .val)

private def pos : SrcPos := { file := "t.c", line := 1, col := 1 }
private def intQ : QualType := .mk (.int .int) {} none
private def ulQ : QualType := .mk (.int .ulong) {} none
private def vlaQ : QualType := .mk (.array intQ (.variable "b")) {} none
private def vptrQ : QualType := .mk (.pointer vlaQ) {} none

/-- Not at `vla := false`: the bound's value context (`.vlaBound`) is
typed only at `vla := true` (`TypedCAt`). -/
theorem vbState_not_tinv : ¬ TInvAt [vbUnit] false false false vbState := fun h => by
  rcases h.1 with ⟨_, _, _, hc, _⟩ | ⟨hc, _⟩
  · simp [TypedCAt] at hc
  · cases hc

/-- The allocation size's value context (`.vlaAlloc`) is typed at
`vla := true` and not at `false`. -/
theorem vlaAlloc_typedC {Y : Typed.Ctx} {ret : QualType} {fl vo : Bool} {e : C.RExpr} {x : String} {al : Nat} :
    TypedCAt Y ret fl true vo false e (.vlaAlloc x al) ∧ ¬ TypedCAt Y ret fl false vo false e (.vlaAlloc x al) :=
  ⟨rfl, by simp [TypedCAt]⟩

open VerifiedCC.Proof.Progress.VlaGETests in
/-- The unfolding of `sizeof(int[b])` (`Red.vmUnfold`) is to its size
operand, and keeps `TRAt`. -/
theorem vlaSz_unfold (X : C.Ctx) (m : C.Mem) :
    TRAt Yw false true false (.op (.vlaSizeof vlaQ (.mk (.intConst 4) ulQ .rvalue pos)) ulQ
      [.src (.mk (.intConst 4) ulQ .rvalue pos)]) :=
  vlaSz_red (.vmUnfold rfl :
    C.Red X (.src (.mk (.vlaSizeof vlaQ (.mk (.intConst 4) ulQ .rvalue pos)) ulQ .rvalue pos)) m _ m)

open VerifiedCC.Proof.Progress.VlaGETests in
/-- The unfolding of `p + 1` is to its two operands, and keeps `TRAt`. -/
theorem vmAdd_unfold (X : C.Ctx) (m : C.Mem) :
    TRAt Yw false true false (.op (.vmPtrAdd pR (.mk (.intConst 1) intQ .rvalue pos) (.mk (.intConst 4) ulQ .rvalue pos) false)
      vptrQ [.src pR, .src (.mk (.intConst 1) intQ .rvalue pos)]) :=
  vmAdd_red (.vmUnfold rfl :
    C.Red X (.src (.mk (.vmPtrAdd pR (.mk (.intConst 1) intQ .rvalue pos) (.mk (.intConst 4) ulQ .rvalue pos) false)
      vptrQ .rvalue pos)) m _ m)

/-- `b = 3, 0`'s bound expression (`vlaBoundExpr "b" 3 0`), in `vbAct`'s
context. -/
private def vbx : Ast.Expr :=
  .mk (.vlaBoundExpr "b" (.mk (.intConst 3) ulQ .rvalue pos) (.mk (.intConst 0) intQ .rvalue pos)) intQ .rvalue pos

theorem vbx_srcT : SrcTAt (actY vbUnit vbAct) false true false vbx :=
  .inl (by decide +kernel)

/-- Every redex step from the bound expression once its size is a value
(`Red.vlaBoundL`, the store of the bound, to its `rest`) keeps `TRAt`. -/
theorem vbx_red {X : C.Ctx} {m m' : C.Mem} {r' : C.RExpr} {n : Int} {fp : C.Footprint}
    (h : C.Red X (.op (.vlaBoundExpr "b" (.mk (.intConst 3) ulQ .rvalue pos) (.mk (.intConst 0) intQ .rvalue pos)) intQ
      [.val (.int n) fp]) m r' m') :
    TRAt (actY vbUnit vbAct) false true false r' :=
  red_TR h (.op ⟨_, _, vbx_srcT⟩ fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk; exact .val)

end VerifiedCC.Proof.Lower.TInvVlaTests
