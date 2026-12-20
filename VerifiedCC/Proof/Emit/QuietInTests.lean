/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.LayoutVolTests

/-!
# Tests of label avoidance (issue #998)

On the link `dL` of `LayoutVolTests`, whose volatile range is `v`'s
first four bytes `[0x402000, 0x402004)`, with two 4-byte reads: `adj` of
`[0x402004, 0x402008)`, just past the range, and `ovl` of
`[0x402002, 0x402006)`, across its end.

* `adj_avoid`, `ovl_not_avoid`: `adj` avoids the range (`SpanAvoid`),
  `ovl` does not.
* `lift_adj`, `ovl_touches`: the lifted access of `adj` touches no range
  (`lift_avoid`); that of `ovl` touches the range (`Abi.Touches`).
* `quiet_adj`, `not_quiet_ovl`: in the emission proof's context for the
  link (`ctxOf`, whose ranges are the layout's), the label of a step
  granted `adj` matches the empty block (`ECtx.quiet`, with no premise
  on the ranges); that of a step granted `ovl` does not.
* `ord_adj`, `ord_ovl`: `Mx`'s ordinary access check (`ordReserved`)
  allows the bytes of `adj`, so they avoid the range (`spanAvoid_ord`),
  and refuses those of `ovl`.
-/

namespace VerifiedCC.Proof.Emit.QuietInTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.LinkTests VerifiedCC.Backend.X64
  VerifiedCC.Compile.OpenLoadedTests VerifiedCC.Proof.Emit.LayoutVolTests

/-- A 4-byte read just past `v`'s volatile bytes. -/
def adj : DataAccess := .read (accSpan (BitVec.ofNat 64 0x402004) 4)

/-- A 4-byte read across the end of `v`'s volatile bytes. -/
def ovl : DataAccess := .read (accSpan (BitVec.ofNat 64 0x402002) 4)

theorem adj_avoid : SpanAvoid dX.volRanges adj := by
  rw [dX_volRanges]
  intro r hr _ _
  rw [List.mem_singleton] at hr; subst hr
  exact .inr (by decide)

theorem ovl_not_avoid : ¬ SpanAvoid dX.volRanges ovl := by
  intro h
  rcases h (0x402000, 0x402004) (by rw [dX_volRanges]; exact List.mem_singleton_self _) (by decide) (by decide)
    with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem lift_adj (m : DataMem) (m' : Option DataMem) :
    ∀ x ∈ Abi.liftAccesses m m' [adj], ¬ Abi.Touches dX.volRanges x :=
  lift_avoid fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact adj_avoid

theorem ovl_touches (m : DataMem) (m' : Option DataMem) :
    Abi.Touches dX.volRanges (Abi.liftAccess m m' [ovl] [] ovl) := by
  have ha : (Abi.liftAccess m m' [ovl] [] ovl).addr = 0x402002 := rfl
  have hw : (Abi.liftAccess m m' [ovl] [] ovl).width = 4 := rfl
  rw [dX_volRanges]
  exact ⟨(0x402000, 0x402004), List.mem_singleton_self _, by decide, by rw [hw]; decide, by rw [ha]; decide,
    by rw [ha, hw]; decide⟩

/-- The emission proof's context for the link `dL` (its boundary
context is `dX`, `dX_ctx`). -/
abbrev dE (al : Mx.Func → Assignment) (pl : Placement) : ECtx := ctxOf [] [] al [] dL ldSt dF pl

theorem quiet_adj (al : Mx.Func → Assignment) (pl : Placement) (I : Open.Image) (s : MachineState)
    (m' : Option DataMem) : LblBy (dE al pl).EM (Open.memLabel I s m' [adj]) [] :=
  ECtx.quiet (E := dE al pl) (memLabel_quietIn (R := (dE al pl).X.volRanges) I s m' fun a ha => by
    rw [List.mem_singleton] at ha; subst ha; exact adj_avoid)

theorem not_quiet_ovl (al : Mx.Func → Assignment) (pl : Placement) (I : Open.Image) (s : MachineState)
    (m' : Option DataMem) : ¬ LblBy (dE al pl).EM (Open.memLabel I s m' [ovl]) [] := by
  intro h
  change Abi.EvMatch dX (.mem _ [Abi.liftAccess s.data.dmem m' [ovl] [] ovl]) [] at h
  cases h with
  | mem h =>
    cases h with
    | skip hn _ => exact hn (ovl_touches s.data.dmem m')

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem ord_adj : SpanAvoid dFL.vols adj :=
  spanAvoid_ord (a := act0 (regs2 0 0)) (stk := []) (p := 0x402004) (n := 4)
    (by simp only [Bridge.Flat.touches, ordReserved, Bridge.FlatLayout.volB, dFL_vols, act0]; decide) rfl rfl

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem ord_ovl : Bridge.Flat.touches (ordReserved dFL (act0 (regs2 0 0)) []) 0x402002 4 = true := by
  simp only [Bridge.Flat.touches, ordReserved, Bridge.FlatLayout.volB, dFL_vols, act0]; decide

end VerifiedCC.Proof.Emit.QuietInTests
