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
  SSE, each a slot of the slice, `AbiSlot.ok`), not on the total;
* `extCall_needs_fit`, `callIn_needs_fit`: a call out, or a call in, with
  nine SSE arguments has no step;
* `abiSlot_types`: `float` and `double` are SSE slots of 32 and 64 bits,
  `long double` has no slot;
* `iface_double`, `iface_fourteen`, `iface_nine_doubles`: the interface
  intercepts a used `double ext(double, int)` with its classes, and one
  with six `long` and eight `double` parameters, but not one with nine
  `double` parameters;
* `extCall_full_banks_steps`, `callIn_full_banks_steps`,
  `extCall_full_banks`, `callIn_full_banks`: a call out, and a call in,
  with six INTEGER and eight SSE arguments step, reading `%rdi`..`%r9`
  and `%xmm0`..`%xmm7` in order (`argVals_full`);
* `iface_entries_fit`: the interface lists a definition with eight
  `double` parameters as an entry, not one with nine;
* `callIn_sse_ret`: a call in to an entry with an SSE result records
  the SSE slot in its frame;
* `iface_knr_float`: an old-style `float` parameter's entry slot is the
  promoted `double`'s;
* `fitsRegs_sse_widths`: an SSE slot is of 32 or 64 bits;
* `abiSlot_ldouble_ldbl64`: a `long double` has no slot even where it is
  binary64;
* `iface_float`: `float` arguments and results keep `sse 32` slots
  through the interface;
* `iface_variadic`: the interface neither intercepts a used variadic
  declaration nor lists a variadic definition as an entry (their `%al`
  count and the arguments past the fixed ones are not modelled).
-/

namespace VerifiedCC.Target.OpenFloatTests

open VerifiedCC.Target VerifiedCC.Target.Open
open VerifiedCC.Target.X64 (Saved argRegs load64)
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

/-- A call in to an entry with an SSE result records the SSE slot in its
frame, so its return reads `%xmm0` (`retOut_sse_value`). -/
theorem callIn_sse_ret (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (f : Nat)
    (args : List AbiVal) (ops : List EnvOp) (t : OState) (hI : I.entries = [⟨"cb", "cb", ⟨[.int 32], some (.sse 64)⟩⟩])
    (hs : Open.Step I (.wait s ctl h) (some (.callIn f args ops)) t) :
    ∃ s' sv ra h', t = .run s' (.env sv ra (some (.sse 64)) :: ctl) h' := by
  cases hs with
  | callIn he =>
    rw [hI, List.mem_singleton] at he
    subst he
    exact ⟨_, _, _, _, rfl⟩

theorem retOut_sse_value (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl) (h : Heap)
    (hpc : s.pc.toBitVec = ra) (hsv : sv.Holds s.data.regs) (hdf : s.data.df = false) :
    Open.Step I (.run s (.env sv ra (some (.sse 64)) :: ctl) h)
      (some (.retOut (some (.sse 64 (s.data.zmms.zmm0.setWidth 64))) (X64.byte s.data.dmem))) (.wait s ctl h) :=
  .retOut hpc hsv hdf

/-- Fourteen arguments: six INTEGER, eight SSE. -/
def fullSig : AbiSig := ⟨List.replicate 6 (.int 64) ++ List.replicate 8 (.sse 64), none⟩

def fullArgs (d : MachineData) : List AbiVal :=
  [.mk 64 d.regs.rdi.toBitVec, .mk 64 d.regs.rsi.toBitVec, .mk 64 d.regs.rdx.toBitVec,
    .mk 64 d.regs.rcx.toBitVec, .mk 64 d.regs.r8.toBitVec, .mk 64 d.regs.r9.toBitVec,
    .sse 64 (d.zmms.zmm0.setWidth 64), .sse 64 (d.zmms.zmm1.setWidth 64), .sse 64 (d.zmms.zmm2.setWidth 64),
    .sse 64 (d.zmms.zmm3.setWidth 64), .sse 64 (d.zmms.zmm4.setWidth 64), .sse 64 (d.zmms.zmm5.setWidth 64),
    .sse 64 (d.zmms.zmm6.setWidth 64), .sse 64 (d.zmms.zmm7.setWidth 64)]

theorem argVals_full (d : MachineData) : argVals fullSig.args d = fullArgs d := by
  simp [argVals, argValsIn, fullSig, fullArgs, argRegs, xmmArgs, abiOf, sseOf, List.replicate]

theorem extCall_full_banks (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (g : Label)
    (hg : I.ext g = some fullSig) (args : List AbiVal) (t : OState)
    (hs : Open.Step I (.run s ctl h) (some (.extCall g args)) t) : args = fullArgs s.data := by
  cases hs with
  | extCall hg' => rw [hg] at hg'; cases hg'; exact argVals_full _

/-- With six INTEGER and eight SSE arguments, the call out steps (a
cap on the total in the rule would reject it). -/
theorem extCall_full_banks_steps (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (g : Label) (ra : BitVec 64)
    (hg : I.ext g = some fullSig) (hpc : I.base.addr g = some s.pc) (hal : (s.data.regs.rsp.toNat + 8) % 16 = 0)
    (hdf : s.data.df = false) (hra : load64 s.data.dmem s.data.regs.rsp.toNat = some ra)
    (hlo : I.base.stackLo ≤ s.data.regs.rsp.toNat) (hhi : s.data.regs.rsp.toNat + 8 ≤ I.base.top) :
    Open.Step I (.run s ctl h) (some (.extCall g (fullArgs s.data)))
      (.wait s (.ext g (Saved.of s.data.regs) ra none :: ctl) h) := by
  rw [← argVals_full]
  exact .extCall hg (by decide) hpc hal hdf hra hlo hhi

/-- With six INTEGER and eight SSE arguments, the call in steps. -/
theorem callIn_full_banks_steps (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (pc : Int64)
    (ops : List EnvOp) (m' : DataMem) (h' : Heap) (d' : MachineData) (ra : BitVec 64)
    (hI : I.entries = [⟨"cb", "cb", fullSig⟩]) (hpc : I.base.addr "cb" = some pc)
    (henv : EnvMem I (bound I ctl) s.data.dmem h ops m' h') (hal : (d'.regs.rsp.toNat + 8) % 16 = 0)
    (hlo : I.base.stackLo ≤ d'.regs.rsp.toNat) (hhi : d'.regs.rsp.toNat + 8 ≤ bound I ctl)
    (hfr : ForeignRet I ra) (hra : load64 m' d'.regs.rsp.toNat = some ra) (hm : d'.dmem = m') (hdf : d'.df = false) :
    Open.Step I (.wait s ctl h) (some (.callIn pc.toBitVec.toNat (fullArgs d') ops))
      (.run ⟨d', pc⟩ (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } ra none :: ctl) h') := by
  rw [← argVals_full]
  have he : (⟨"cb", "cb", fullSig⟩ : Entry) ∈ I.entries := by rw [hI]; exact List.mem_singleton_self _
  exact .callIn he hpc (by decide) henv hal hlo hhi hfr hra hm hdf

theorem callIn_full_banks (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (f : Nat)
    (args : List AbiVal) (ops : List EnvOp) (t : OState) (hI : I.entries = [⟨"cb", "cb", fullSig⟩])
    (hs : Open.Step I (.wait s ctl h) (some (.callIn f args ops)) t) :
    ∃ d : MachineData, args = fullArgs d := by
  cases hs with
  | callIn he =>
    rw [hI, List.mem_singleton] at he
    subst he
    exact ⟨_, argVals_full _⟩

/-! ### The register bound -/

theorem fitsRegs_counts :
    (AbiSig.mk (List.replicate 6 (.int 64) ++ List.replicate 8 (.sse 64)) (some (.sse 64))).fitsRegs = true ∧
    (AbiSig.mk (List.replicate 7 (.int 64)) none).fitsRegs = false ∧
    (AbiSig.mk (List.replicate 9 (.sse 64)) none).fitsRegs = false ∧
    (AbiSig.mk [.int 128] none).fitsRegs = false ∧
    (AbiSig.mk [] (some (.int 128))).fitsRegs = false := by
  decide

/-- An SSE slot is binary32 or binary64: one of 48 bits fits no
signature, as an argument or a result (`AbiSlot.ok`). -/
theorem fitsRegs_sse_widths :
    (AbiSig.mk [.sse 32, .sse 64] (some (.sse 32))).fitsRegs = true ∧
    (AbiSig.mk [.sse 48] none).fitsRegs = false ∧ (AbiSig.mk [] (some (.sse 48))).fitsRegs = false ∧
    (AbiSig.mk [.sse 16] none).fitsRegs = false := by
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

open LeanCFrontend LeanCFrontend.Ast

/-- A `long double` has no slot even where it has the format of a
`double` (a distinct type, outside the slice). -/
theorem abiSlot_ldouble_ldbl64 :
    C.fltFmt Target.x86_64_linux_ldbl64 .longDouble = some .f64 ∧
      abiSlot Target.x86_64_linux_ldbl64 (.float .longDouble) = none := by
  decide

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
    profile := fun _ => VerifiedCC.C.Profile.base,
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

/-- A unit declares `double ext(double, ...)` and defines `int vf(int,
int, ...)` and `static int cmp(int, int)`, which refers to `ext`. -/
def varUnits : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [OpenTests.prog #[{ OpenTests.fd "ext" .external .none none with type := .mk dblTy [dblTy] true true },
      { OpenTests.fd "vf" .external .external (some OpenTests.body2) with
        type := .mk OpenTests.intTy [OpenTests.intTy, OpenTests.intTy] true true },
      OpenTests.fd "cmp" .internal .internal (some { OpenTests.body2 with
        body := .ret (some (.mk (.var (.global "ext")) OpenTests.intTy .lvalue default)) })]] }

theorem iface_variadic :
    (ifaceOf varUnits ["t0"]).ext = [] ∧
      (ifaceOf varUnits ["t0"]).entries = [⟨"t0.cmp", "cmp", ⟨[.int 32, .int 32], some (.int 32)⟩⟩] := by
  decide +kernel

def dblParam (x : String) : Param := ⟨{ name := x, type := dblTy, align := 8, loc := default }, dblTy, false, none⟩

/-- A definition `int name(double, ...)` (not variadic) with `n` `double`
parameters. -/
def dblDef (name : String) (n : Nat) : FunctionDecl :=
  { OpenTests.fd name .external .external
      (some { params := ((List.range n).map fun i => dblParam s!"x{i}").toArray, locals := #[], body := .ret none })
    with type := .mk OpenTests.intTy (List.replicate n dblTy) false true }

/-- The interface lists a definition with eight `double` parameters as an
entry, and not one with nine, which no call in can call
(`Boundary.entryArity` asks every entry to fit). -/
theorem iface_entries_fit :
    (ifaceOf { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [OpenTests.prog #[dblDef "e8" 8, dblDef "e9" 9]] }
      ["t0"]).entries = [⟨"e8", "e8", ⟨List.replicate 8 (.sse 64), some (.int 32)⟩⟩] := by
  decide +kernel

def longParam (x : String) : Param := ⟨{ name := x, type := longTy, align := 8, loc := default }, longTy, false, none⟩

/-- A definition `int mixed(long ×6, double ×8)`, every register of both
banks. -/
def mixedDef : FunctionDecl :=
  { OpenTests.fd "mixed" .external .external
      (some { params := ((List.range 6).map (fun i => longParam s!"a{i}") ++
                (List.range 8).map (fun i => dblParam s!"x{i}")).toArray,
              locals := #[], body := .ret none })
    with type := .mk OpenTests.intTy (List.replicate 6 longTy ++ List.replicate 8 dblTy) false true }

/-- The interface keeps a definition using all six INTEGER and eight SSE
argument registers as an entry: `entriesOf` counts the banks
separately, not the fourteen arguments together. -/
theorem iface_entries_mixed :
    (ifaceOf { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [OpenTests.prog #[mixedDef]] } ["t0"]).entries =
      [⟨"mixed", "mixed", ⟨List.replicate 6 (.int 64) ++ List.replicate 8 (.sse 64), some (.int 32)⟩⟩] := by
  decide +kernel

def fltTy : QualType := .mk (.float .float) {} none

def fltParam (x : String) : Param := ⟨{ name := x, type := fltTy, align := 4, loc := default }, fltTy, false, none⟩

/-- A unit declares `float ext(float)` and defines `float ff(float)`
and `static int cmp(int, int)`, which refers to `ext`. -/
def f32Units : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [OpenTests.prog #[{ OpenTests.fd "ext" .external .none none with type := .mk fltTy [fltTy] false true },
      { OpenTests.fd "ff" .external .external (some { params := #[fltParam "x"], locals := #[], body := .ret none })
        with type := .mk fltTy [fltTy] false true },
      OpenTests.fd "cmp" .internal .internal (some { OpenTests.body2 with
        body := .ret (some (.mk (.var (.global "ext")) OpenTests.intTy .lvalue default)) })]] }

/-- `float` arguments and results keep binary32 slots through the
interface, for an import and an entry. -/
theorem iface_float :
    (ifaceOf f32Units ["t0"]).ext = [("ext", ⟨[.sse 32], some (.sse 32)⟩)] ∧
      (ifaceOf f32Units ["t0"]).entries =
        [⟨"ff", "ff", ⟨[.sse 32], some (.sse 32)⟩⟩, ⟨"t0.cmp", "cmp", ⟨[.int 32, .int 32], some (.int 32)⟩⟩] := by
  decide +kernel

/-- An old-style definition `int kf(x) float x; { ... }`: its parameter is
declared `float`, and passed promoted, as a `double` (C17 6.5.2.2p6). -/
def knrBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := fltTy, align := 4, loc := default }, dblTy, false, none⟩], locals := #[],
    body := .ret none, knr := true }

def knrDecl : FunctionDecl := OpenTests.fd "kf" .external .external (some knrBody)

def knrUnits : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [OpenTests.prog #[{ knrDecl with type := .mk OpenTests.intTy [] false false }]] }

/-- Its entry's slot is the promoted argument's, `double` (`sse 64`), not
the declared `float`'s. -/
theorem iface_knr_float :
    (ifaceOf knrUnits ["t0"]).entries = [⟨"kf", "kf", ⟨[.sse 64], some (.int 32)⟩⟩] := by
  decide +kernel

theorem iface_nine_doubles :
    (ifaceOf (extUnits (.mk dblTy (List.replicate 9 dblTy) false true)) ["t0"]).ext = [] := by
  decide +kernel

end VerifiedCC.Target.OpenFloatTests
