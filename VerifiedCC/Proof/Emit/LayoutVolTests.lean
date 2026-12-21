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
    (Emit.layout idL [] ldSt vF).volB 0x401000 = true ∧ (Emit.layout idL [] ldSt vF).volB 0x401001 = true ∧
      (Emit.layout idL [] ldSt vF).volB 0x401002 = true ∧ (Emit.layout idL [] ldSt vF).volB 0x401003 = true ∧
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

/-! ### A volatile data object of a link, through the link's layout and context

`dL`: the link `idL` with a `.data` piece holding the 8-byte object `v`
at `0x402000`, and the interface `dF` whose volatile object is `v`'s
first 4 bytes. The layout (`dFL`) and the boundary context (`dX`, of
`ctxOf`) are both derived from the link. An ordinary `Mx` load of 4
bytes at `v + 2` overlaps the range: it goes wrong under `ordReserved`
(though it runs under `accReserved`), and the machine read of the same
span matches only a `forbidden` block (`dX_overlap_forbidden`,
`dX_overlap_not_skip`). A load of 4 bytes at `v + 4`, adjacent to the
range, is defined, reading `v`'s upper bytes, and the machine read of
the same span matches the empty block (`dX_adjacent_skip`), not a
`forbidden` one (`dX_adjacent_not_forbidden`). -/

/-- `idL` with the data piece of `v`. -/
def dL : Link.Linked :=
  { idL with pieces := idL.pieces ++
      [{ foreign := false, kind := .data, base := 0x402000,
         dirs := [⟨.label "v", 0⟩, ⟨.byteArray ⟨#[0, 1, 2, 3, 4, 5, 6, 7]⟩, 8⟩] }] }

/-- The interface: `v`'s first 4 bytes are volatile. -/
def dF : Open.Iface := { idF with vols := [("v", .size 4)] }

def dFL : Bridge.FlatLayout := Emit.layout dL [] ldSt dF

theorem dL_addr_v : dL.addr "v" = some (Int64.ofNat 0x402000) := by decide +kernel

theorem dL_image_addr (l : Label) : (dL.toImage ldSt).addr l = dL.addr l := dL.addr_eq l

theorem dFL_vols : dFL.vols = [(0x402000, 0x402004)] := by
  simp only [dFL, Emit.layout, Open.volRangesOf, dF, dL_image_addr]
  decide

theorem dFL_symAddr_v : dFL.symAddr ⟨none, "v"⟩ = some 0x402000 := by
  simp only [dFL, Emit.layout, Emit.symName, Option.bind_some, dL_addr_v]
  decide

/-- The boundary context for the link: the link's addresses and the
layout's ranges ... -/
def dX : Abi.Ctx := ⟨Open.addrNat dL, dFL.vols⟩

/-- ... which is the emission proof's context (`ECtx.X` of `ctxOf`), for
any units, assignment and placement. -/
theorem dX_ctx (al : Mx.Func → Assignment) (pl : Placement) : (ctxOf [] [] al [] dL ldSt dF pl).X = dX := rfl

theorem dX_volRanges : dX.volRanges = [(0x402000, 0x402004)] := dFL_vols

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
/-- The flat memory: `v`'s bytes `0, ..., 7`. -/
def dMem : Bridge.Flat.FMem := fun x =>
  if 0x402000 ≤ x ∧ x < 0x402008 then some (BitVec.ofNat 8 (x - 0x402000)) else none

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
/-- A 4-byte load of `v` at displacement `d`, under the reservation `R`. -/
def dLoad (R : Bridge.FlatLayout → Act → List Mx.Frame → Nat → Bool) (d : Int) : Res (Regs × Bridge.Flat.FMem) :=
  exec [UV] dFL (R dFL (act0 (regs2 0 0)) []) (act0 (regs2 0 0)) dMem
    (.mov .b32 (r 1) (.mem { base := .sym { name := "v" }, disp := d }))

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
/-- The register `r 1` after a defined `dLoad`. -/
def dLoadReg (R : Bridge.FlatLayout → Act → List Mx.Frame → Nat → Bool) (d : Int) : Option (BitVec 64) :=
  match dLoad R d with
  | .ok (ρ, _) => some (ρ (r 1))
  | _ => none

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem dLoad_overlap :
    isWrong (dLoad ordReserved 2) = true ∧ dLoadReg accReserved 2 = some 0x05040302 := by
  simp only [dLoad, dLoadReg, exec, readOp, addrOf, baseVal, IR.Cfg.symOfRef, act0, Bool.false_eq_true,
    ↓reduceIte, dFL_symAddr_v, loadBytes, Bridge.Flat.touches, ordReserved, Bridge.FlatLayout.volB, dFL_vols]
  decide

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem dLoad_adjacent :
    dLoadReg ordReserved 4 = some 0x07060504 ∧ dLoadReg accReserved 4 = some 0x07060504 := by
  simp only [dLoad, dLoadReg, exec, readOp, addrOf, baseVal, IR.Cfg.symOfRef, act0, Bool.false_eq_true,
    ↓reduceIte, dFL_symAddr_v, loadBytes, Bridge.Flat.touches, ordReserved, Bridge.FlatLayout.volB, dFL_vols]
  decide

open VerifiedCC.Target.Abi in
theorem dX_overlap_forbidden : AccsMatch dX false [.read 0x402002 4 (some [2, 3, 4, 5])] [.forbidden] := by
  refine .forbidden ⟨(0x402000, 0x402004), ?_, by decide, by decide, by decide, by decide⟩
  rw [dX_volRanges]; exact List.mem_singleton_self _

open VerifiedCC.Target.Abi in
theorem dX_overlap_not_skip : ¬ AccsMatch dX false [.read 0x402002 4 (some [2, 3, 4, 5])] [] := by
  intro h
  cases h with
  | skip ht _ => exact ht ⟨(0x402000, 0x402004), by rw [dX_volRanges]; exact List.mem_singleton_self _, by decide,
      by decide, by decide, by decide⟩

open VerifiedCC.Target.Abi in
theorem dX_adjacent_skip : AccsMatch dX false [.read 0x402004 4 (some [4, 5, 6, 7])] [] := by
  refine .skip ?_ .nil
  rw [Touches, dX_volRanges]
  rintro ⟨r, hr, -, -, h1, -⟩
  rw [List.mem_singleton] at hr; subst hr; exact absurd h1 (by decide)

open VerifiedCC.Target.Abi in
theorem dX_adjacent_not_forbidden : ¬ AccsMatch dX false [.read 0x402004 4 (some [4, 5, 6, 7])] [.forbidden] := by
  intro h
  cases h with
  | skip _ h => cases h
  | forbidden ht =>
    rw [Touches, dX_volRanges] at ht
    obtain ⟨r, hr, -, -, h1, -⟩ := ht
    rw [List.mem_singleton] at hr; subst hr; exact absurd h1 (by decide)

end VerifiedCC.Proof.Emit.LayoutVolTests
