/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open
import VerifiedCC.Target.OpenTests

/-!
# Regression tests of the floating-point ABI at the target boundary

The floats slice, the ABI (PR 2; `Target/X64/Open.lean`, *Register
classes*; docs/TARGET-SEMANTICS.md). Definitions only; each test rejects
a mutation (docs/design/MUTATIONS.md, *The floats slice: the ABI at the
target*).

* `argVals_classes`: INTEGER and SSE arguments are counted separately:
  in `double f(int, double, long, float)` the `long` is in `%rsi` and the
  `float` in `%xmm1`;
* `argVals_sse_low_bits`, `sse_upper_ignored`: an SSE argument is the low
  bits of its `%xmm` register; the upper bits are not part of it;
* `int_sse_differ`: an INTEGER and an SSE value of the same bits are
  different events;
* `retVal_sse`, `retVal_int`: an SSE result is in `%xmm0`, an INTEGER one
  in `%rax`;
* `extCall_sse_args`, `extRet_sse_value`, `extRet_any_xmm`, `callIn_sse_args`,
  `retOut_sse_value`: the boundary steps read SSE arguments and results
  from the `%xmm` registers, and the environment returns or calls in with
  any values in them (all caller-saved);
* `fitsRegs_counts`: the register bound is per class (six INTEGER, eight
  SSE, each of at most 64 bits), not on the total;
* `extCall_needs_fit`, `callIn_needs_fit`: a call out, or a call in, with
  nine SSE arguments has no step;
* `abiSlot_types`: `float` and `double` are SSE slots of 32 and 64 bits,
  `long double` has no slot;
* `iface_double`, `iface_fourteen`, `iface_nine_doubles`: the interface
  intercepts a used `double ext(double, int)` with its classes, and one
  with six `long` and eight `double` parameters, but not one with nine
  `double` parameters.
-/

namespace VerifiedCC.Target.OpenFloatTests

open VerifiedCC.Target VerifiedCC.Target.Open
open VerifiedCC.Target.X64 (Saved argRegs)
open VerifiedCC.C (Event EnvOp AbiVal)

/-! ### ABI values -/

theorem argVals_classes (d : MachineData) :
    argVals [.int 32, .sse 64, .int 64, .sse 32] d =
      [.mk 32 (d.regs.rdi.toBitVec.setWidth 32), .sse 64 (d.zmms.zmm0.setWidth 64),
        .mk 64 (d.regs.rsi.toBitVec.setWidth 64), .sse 32 (d.zmms.zmm1.setWidth 32)] := rfl

theorem argVals_sse_low_bits (d : MachineData) (h : d.zmms.zmm0 = (BitVec.ofNat 512 (2 ^ 64 + 5) : BitVec 512)) :
    argVals [.sse 64] d = [.sse 64 5] := by
  simp only [argVals, argValsIn, xmmArgs, sseOf, h]
  decide +kernel

theorem sse_upper_ignored (z z' : RegZmms) (d : MachineData) (h : z.zmm0.setWidth 32 = z'.zmm0.setWidth 32) :
    retVal (some (.sse 32)) { d with zmms := z } = retVal (some (.sse 32)) { d with zmms := z' } := by
  simp only [retVal, Option.map_some, sseOf, h]

theorem int_sse_differ (x : BitVec 64) : (AbiVal.mk 64 x) ≠ AbiVal.sse 64 x := by
  intro h; cases h

theorem retVal_sse (d : MachineData) : retVal (some (.sse 64)) d = some (.sse 64 (d.zmms.zmm0.setWidth 64)) := rfl

theorem retVal_int (d : MachineData) : retVal (some (.int 32)) d = some (.mk 32 (d.regs.rax.toBitVec.setWidth 32)) :=
  rfl

/-! ### The boundary steps -/

theorem extCall_sse_args (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (g : Label)
    (hg : I.ext g = some ⟨[.sse 64, .int 32], some (.sse 64)⟩) (args : List AbiVal) (t : OState)
    (hs : Open.Step I (.run s ctl h) (some (.extCall g args)) t) :
    args = [.sse 64 (s.data.zmms.zmm0.setWidth 64), .mk 32 (s.data.regs.rdi.toBitVec.setWidth 32)] ∧
      ∃ sv ra, t = .wait s (.ext g sv ra (some (.sse 64)) :: ctl) h := by
  cases hs with
  | extCall hg' => rw [hg] at hg'; cases hg'; exact ⟨rfl, _, _, rfl⟩

theorem extRet_sse_value (I : Image) (s : MachineState) (g : Label) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (h : Heap) (v : Option AbiVal) (ops : List EnvOp) (t : OState)
    (hs : Open.Step I (.wait s (.ext g sv ra (some (.sse 32)) :: ctl) h) (some (.extRet v ops)) t) :
    ∃ d' h', t = .run ⟨d', Int64.ofBitVec ra⟩ ctl h' ∧ v = some (.sse 32 (d'.zmms.zmm0.setWidth 32)) := by
  cases hs with
  | extRet => exact ⟨_, _, rfl, rfl⟩

/-- The `%xmm` registers are caller-saved: a return from the environment
may leave any values in them (here, any `z`), the result in `%xmm0`. -/
theorem extRet_any_xmm (I : Image) (s : MachineState) (g : Label) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (h : Heap) (ops : List EnvOp) (m' : DataMem) (h' : Heap) (d' : MachineData) (z : RegZmms)
    (henv : EnvMem I (sv.rsp.toNat + 8) s.data.dmem h ops m' h') (hm : d'.dmem = m')
    (hsv : sv.Holds { d'.regs with rsp := sv.rsp }) (hsp : d'.regs.rsp = sv.rsp + 8) (hdf : d'.df = false) :
    Open.Step I (.wait s (.ext g sv ra (some (.sse 64)) :: ctl) h)
      (some (.extRet (some (.sse 64 (z.zmm0.setWidth 64))) ops)) (.run ⟨{ d' with zmms := z }, Int64.ofBitVec ra⟩ ctl h') :=
  .extRet (d' := { d' with zmms := z }) henv hm hsv hsp hdf

theorem callIn_sse_args (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (f : Nat)
    (args : List AbiVal) (ops : List EnvOp) (t : OState) (hI : I.entries = [⟨"cb", "cb", ⟨[.sse 32, .sse 64], none⟩⟩])
    (hs : Open.Step I (.wait s ctl h) (some (.callIn f args ops)) t) :
    ∃ s', args = [.sse 32 (s'.data.zmms.zmm0.setWidth 32), .sse 64 (s'.data.zmms.zmm1.setWidth 64)] ∧
      ∃ sv ra h', t = .run s' (.env sv ra none :: ctl) h' := by
  cases hs with
  | callIn he =>
    rw [hI, List.mem_singleton] at he
    subst he
    exact ⟨_, rfl, _, _, _, rfl⟩

theorem retOut_sse_value (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl) (h : Heap)
    (hpc : s.pc.toBitVec = ra) (hsv : sv.Holds s.data.regs) (hdf : s.data.df = false) :
    Open.Step I (.run s (.env sv ra (some (.sse 64)) :: ctl) h)
      (some (.retOut (some (.sse 64 (s.data.zmms.zmm0.setWidth 64))))) (.wait s ctl h) :=
  .retOut hpc hsv hdf

/-! ### The register bound -/

theorem fitsRegs_counts :
    (AbiSig.mk (List.replicate 6 (.int 64) ++ List.replicate 8 (.sse 64)) (some (.sse 64))).fitsRegs = true ∧
    (AbiSig.mk (List.replicate 7 (.int 64)) none).fitsRegs = false ∧
    (AbiSig.mk (List.replicate 9 (.sse 64)) none).fitsRegs = false ∧
    (AbiSig.mk [.int 128] none).fitsRegs = false ∧
    (AbiSig.mk [] (some (.int 128))).fitsRegs = false := by
  decide

theorem extCall_needs_fit (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (g : Label)
    (hg : I.ext g = some ⟨List.replicate 9 (.sse 64), none⟩) (args : List AbiVal) (t : OState) :
    ¬ Open.Step I (.run s ctl h) (some (.extCall g args)) t := by
  intro hs
  cases hs with
  | extCall hg' hfit => rw [hg] at hg'; cases hg'; exact absurd hfit (by decide)

theorem callIn_needs_fit (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (f : Nat)
    (args : List AbiVal) (ops : List EnvOp) (t : OState)
    (hI : I.entries = [⟨"cb", "cb", ⟨List.replicate 9 (.sse 64), none⟩⟩]) :
    ¬ Open.Step I (.wait s ctl h) (some (.callIn f args ops)) t := by
  intro hs
  cases hs with
  | callIn he _ hfit =>
    rw [hI, List.mem_singleton] at he
    subst he
    exact absurd hfit (by decide)

/-! ### Slots of C types -/

open CFrontend CFrontend.Ast

theorem abiSlot_types :
    abiSlot Target.x86_64_linux (.float .float) = some (.sse 32) ∧
    abiSlot Target.x86_64_linux (.float .double) = some (.sse 64) ∧
    abiSlot Target.x86_64_linux (.float .longDouble) = none ∧
    abiSlot Target.x86_64_linux (.int .int) = some (.int 32) ∧
    abiSlot Target.x86_64_linux (.pointer ⟨.void, {}, none⟩) = some (.int 64) := by
  decide +kernel

/-! ### The interface of C units -/

def dblTy : QualType := .mk (.float .double) {} none
def longTy : QualType := .mk (.int .long) {} none

/-- One unit declares `ext` of type `ty` and defines `static int cmp(int,
int)`, which refers to it. -/
def extUnits (ty : FunType) : C.Linked :=
  { target := Target.x86_64_linux,
    units := [OpenTests.prog #[{ OpenTests.fd "ext" .external .none none with type := ty },
      OpenTests.fd "cmp" .internal .internal (some { OpenTests.body2 with
        body := .ret (some (.mk (.var (.global "ext")) OpenTests.intTy .lvalue default)) })]] }

theorem iface_double :
    (ifaceOf (extUnits (.mk dblTy [dblTy, OpenTests.intTy] false true)) ["t0"]).ext =
      [("ext", ⟨[.sse 64, .int 32], some (.sse 64)⟩)] := by
  decide +kernel

theorem iface_fourteen :
    (ifaceOf (extUnits (.mk dblTy (List.replicate 6 longTy ++ List.replicate 8 dblTy) false true)) ["t0"]).ext =
      [("ext", ⟨List.replicate 6 (.int 64) ++ List.replicate 8 (.sse 64), some (.sse 64)⟩)] := by
  decide +kernel

theorem iface_nine_doubles :
    (ifaceOf (extUnits (.mk dblTy (List.replicate 9 dblTy) false true)) ["t0"]).ext = [] := by
  decide +kernel

end VerifiedCC.Target.OpenFloatTests
