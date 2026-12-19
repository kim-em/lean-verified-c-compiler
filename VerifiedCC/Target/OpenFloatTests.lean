/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open
import VerifiedCC.Target.OpenTests

/-!
# Regression tests of the floating-point values at the target boundary

The floats slice at the open semantics (`Target/X64/Open.lean`), after
decision 50 (PR C2c): the boundary steps carry the machine data, every
`%xmm` register included, and where an SSE argument or result lies is
`Abi.AbiMatch`'s (`Target/AbiTests.lean`: `argsAt_float`,
`argsAt_double`, `not_argsAt_double_in_rdi`, `argsAt_mixed`). Definitions
only.

* `extRet_any_xmm`, `callIn_any_xmm`: the `%xmm` registers are
  caller-saved, so the environment returns, or calls in, with any values
  in them, and the event carries them;
* `callOut_carries_xmm`, `retOut_carries_xmm`: a call out's and a return's
  event carry the `%xmm` registers as they are;
* `iface_double`, `iface_fourteen`, `iface_nine_doubles`, `iface_float`,
  `iface_variadic`: the interface's foreign functions are the declared,
  used, undefined ones whatever their parameter classes, count or
  variadic `...` (no signature is a boundary fact);
* `abiFmt_ldouble_ldbl64`: a `long double` has no ABI format even where
  it is binary64.
-/

namespace VerifiedCC.Target.OpenFloatTests

open VerifiedCC.Target VerifiedCC.Target.Open
open VerifiedCC.Target.X64 (Saved load64)
open VerifiedCC.C (EnvOp)

/-! ### The boundary steps -/

/-- The `%xmm` registers are caller-saved: a return from the environment
may leave any values in them (here, any `z`), and its event carries them. -/
theorem extRet_any_xmm (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (dest : Dest)
    (ctl : List Ctl) (h : Heap) (ops : List EnvOp) (m' : DataMem) (h' : Heap) (d' : MachineData) (z : RegZmms)
    (henv : EnvMem I (envBound I (.ext sv ra dest :: ctl)) s.data.dmem h ops m' h') (hm : d'.dmem = m')
    (hsv : sv.Holds { d'.regs with rsp := sv.rsp }) (hsp : d'.regs.rsp = sv.rsp + 8) (hdf : d'.df = false) :
    Open.Step I (.wait s (.ext sv ra dest :: ctl) h)
      (some (.extRet { d' with zmms := z } ops)) (.run ⟨{ d' with zmms := z }, Int64.ofBitVec ra⟩ ctl h') :=
  .extRet (d' := { d' with zmms := z }) henv hm hsv hsp hdf

/-- The environment calls in with any values in the `%xmm` registers. -/
theorem callIn_any_xmm (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (pc : Int64) (ops : List EnvOp)
    (m' : DataMem) (h' : Heap) (d' : MachineData) (ra : BitVec 64) (z : RegZmms) (ho : OurCode I pc)
    (henv : EnvMem I (envBound I ctl) s.data.dmem h ops m' h') (hal : (d'.regs.rsp.toNat + 8) % 16 = 0)
    (hlo : I.base.stackLo ≤ d'.regs.rsp.toNat) (hb : d'.regs.rsp.toNat + 8 ≤ bound I ctl) (hra : ForeignRet I ra)
    (hld : load64 m' d'.regs.rsp.toNat = some ra) (hm : d'.dmem = m') (hdf : d'.df = false) :
    Open.Step I (.wait s ctl h) (some (.callIn pc.toBitVec.toNat { d' with zmms := z } I.base.stackLo (bound I ctl) ops))
      (.run ⟨{ d' with zmms := z }, pc⟩ (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } ra :: ctl) h') :=
  .callIn (d' := { d' with zmms := z }) ho henv hal hlo hb hra hld hm hdf

/-- A call out's event carries the `%xmm` registers as they are. -/
theorem callOut_carries_xmm (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (pc : Nat)
    (d : MachineData) (top : Nat) (t : OState) (hs : Open.Step I (.run s ctl h) (some (.callOut pc d top)) t) :
    d.zmms = s.data.zmms :=
  congrArg MachineData.zmms (OpenTests.callOut_event I s ctl h pc d top t hs).2.1

/-- A return's event carries the `%xmm` registers as they are, so an SSE
result is read from `%xmm0` (`Abi.RetAt`). -/
theorem retOut_carries_xmm (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (h : Heap) (hpc : s.pc.toBitVec = ra) (hsv : sv.Holds s.data.regs) (hdf : s.data.df = false) :
    Open.Step I (.run s (.env sv ra :: ctl) h) (some (.retOut s.data)) (.wait s ctl h) :=
  .retOut hpc hsv hdf

/-! ### The interface of C units -/

open LeanCFrontend LeanCFrontend.Ast

def dblTy : QualType := .mk (.float .double) {} none
def longTy : QualType := .mk (.int .long) {} none
def fltTy : QualType := .mk (.float .float) {} none

/-- One unit declares `ext` of type `ty` and defines `static int cmp(int,
int)`, which refers to it. -/
def extUnits (ty : FunType) : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [OpenTests.prog #[{ OpenTests.fd "ext" .external .none none with type := ty },
      OpenTests.fd "cmp" .internal .internal (some { OpenTests.body2 with
        body := .ret (some (.mk (.var (.global "ext")) OpenTests.intTy .lvalue default)) })]] }

theorem iface_double :
    (ifaceOf (extUnits (.mk dblTy [dblTy, OpenTests.intTy] false true)) ["t0"]).extNames = ["ext"] := by
  decide +kernel

theorem iface_fourteen :
    (ifaceOf (extUnits (.mk dblTy (List.replicate 6 longTy ++ List.replicate 8 dblTy) false true)) ["t0"]).extNames =
      ["ext"] := by
  decide +kernel

/-- Nine `double` parameters, past the eight SSE registers: still a
foreign function of the interface (where the ninth lies is
`Abi.AbiMatch`'s). -/
theorem iface_nine_doubles :
    (ifaceOf (extUnits (.mk dblTy (List.replicate 9 dblTy) false true)) ["t0"]).extNames = ["ext"] := by
  decide +kernel

theorem iface_float : (ifaceOf (extUnits (.mk fltTy [fltTy] false true)) ["t0"]).extNames = ["ext"] := by
  decide +kernel

/-- A used variadic declaration `double ext(double, ...)` is a foreign
function of the interface too. -/
theorem iface_variadic : (ifaceOf (extUnits (.mk dblTy [dblTy] true true)) ["t0"]).extNames = ["ext"] := by
  decide +kernel

/-- A `long double` has no ABI format even where it has the format of a
`double` (a distinct type, outside the slice). -/
theorem abiFmt_ldouble_ldbl64 :
    C.fltFmt Target.x86_64_linux_ldbl64 .longDouble = some .f64 ∧
      C.abiFmt Target.x86_64_linux_ldbl64 .longDouble = none := by
  decide

end VerifiedCC.Target.OpenFloatTests
