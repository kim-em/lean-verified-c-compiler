/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.EmitLayout
import VerifiedCC.Proof.Emit.Placement
import VerifiedCC.Compile.OpenLoadedTests
import VerifiedCC.Backend.X64.Mx.SemTests

/-!
# Tests of the emission layout's volatile ranges

Volatile part (c), c-1c-iii: the flat layout the back end's proofs run
under (`Emit.layout`) takes its volatile ranges from the link
(`Open.volRangesOf`). So does the boundary relation's context in the
emission proof (`ECtx.X`). Under those ranges, an ordinary `Mx` access
(`Mx.ordReserved`) goes wrong, or runs as under `accReserved`
(`exec_ord`).

* `layout_vols`, `layout_volB`: on the hand-built link `idL` (`f` at
  `0x401000`), an interface with the volatile object `f` of 4 bytes gives
  the range `[0x401000, 0x401004)`. A volatile object whose label the
  link does not place (`nope`) gives none. The layout's volatile bytes
  are those four, and the bytes on either side are not.
* `layout_volB_none`: with no volatile object (`idF`), the layout has no
  volatile byte at `f`.
* `layout_vols_agree`, `ctx_volRanges`: the layout's ranges are the
  link's (`Open.volRangesOf`). The emission proof's boundary context
  (`ECtx.X` of `ctxOf`) has those same ranges, which are
  `Main.abiCtx`'s.
* `exec_ord_vol_wrong`: a 4-byte load of the volatile upper half of `v`
  (`Mx.SemTests.FLV`) goes wrong under `ordReserved`, the left case of
  `exec_ord`, though it runs under `accReserved`.
* `exec_ord_low_same`: a load of the lower half, outside the range, gives
  the same result under both, the right case.
-/

namespace VerifiedCC.Proof.Emit.LayoutVolTests

open VerifiedCC.Target VerifiedCC.Target.LinkTests VerifiedCC.Backend.X64 VerifiedCC.Compile VerifiedCC.Compile.OpenLoadedTests

/-- `idF` with the volatile object `f` (4 bytes) and `nope`, which the
link does not place. -/
def vF : Open.Iface := { idF with vols := [("f", .size 4), ("nope", .size 8)] }

theorem idL_image_addr (l : Label) : (idL.toImage ldSt).addr l = idL.addr l := idL.addr_eq l

theorem layout_vols : (Emit.layout idL [] ldSt vF).vols = [(0x401000, 0x401004)] := by
  simp only [Emit.layout, Open.volRangesOf, vF, idL_image_addr]
  decide

theorem layout_volB :
    (Emit.layout idL [] ldSt vF).volB 0x401000 = true ∧ (Emit.layout idL [] ldSt vF).volB 0x401003 = true ∧
      (Emit.layout idL [] ldSt vF).volB 0x401004 = false ∧ (Emit.layout idL [] ldSt vF).volB 0x400fff = false := by
  simp only [Bridge.FlatLayout.volB, layout_vols]
  decide

theorem layout_volB_none : (Emit.layout idL [] ldSt idF).volB 0x401000 = false := by
  simp [Bridge.FlatLayout.volB, Emit.layout, Open.volRangesOf, idF]

theorem layout_vols_agree (L : Link.Linked) (objs : List Obj) (st : Link.Linked.Stack) (F : Open.Iface) :
    (Emit.layout L objs st F).vols = Open.volRangesOf L st F := rfl

theorem ctx_volRanges (os : List Opts) (ms : List Mx.Unit) (al : Mx.Func → Assignment) (objs : List Obj)
    (L : Link.Linked) (st : Link.Linked.Stack) (F : Open.Iface) (pl : Placement) :
    (ctxOf os ms al objs L st F pl).X.volRanges = Open.volRangesOf L st F := rfl

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
/-- Under the layout `FLV` (`v`'s upper half volatile), a 4-byte load of
the upper half. -/
def hiLoad : Mx.Instr := .mov .b32 (r 1) (.mem (vAt 4))

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem exec_ord_vol_wrong :
    isWrong (exec [UV] FLV (ordReserved FLV (act0 (regs2 0 0)) []) (act0 (regs2 0 0)) memVol hiLoad) = true ∧
      isOk (exec [UV] FLV (accReserved FLV (act0 (regs2 0 0)) []) (act0 (regs2 0 0)) memVol hiLoad) = true := by
  decide

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem exec_ord_low_same :
    ordReg FLV (regs2 0 0) (.mov .b32 (r 1) (.mem (vAt 0))) (r 1) = some 0x13121110 ∧
      (match exec [UV] FLV (accReserved FLV (act0 (regs2 0 0)) []) (act0 (regs2 0 0)) memVol
          (.mov .b32 (r 1) (.mem (vAt 0))) with
        | .ok (ρ, _) => some (ρ (r 1))
        | _ => none) = some 0x13121110 := by
  decide

end VerifiedCC.Proof.Emit.LayoutVolTests
