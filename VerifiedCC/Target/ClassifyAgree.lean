/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open
import X86Asm.Call.Classify

/-!
# The lifting's register rule agrees with the shared classifier

The floats slice, the ABI (PR 2; docs/design/FLOATS.md, section 8, F13).
The trusted lifting (`Target/X64/Open.lean`) states its own rule for the
argument and result registers of a signature of one-eightbyte scalars:
the k-th INTEGER argument is in the k-th of `%rdi … %r9`, the k-th SSE
one in `%xmmk`, a result in `%rax` or `%xmm0` (`argValsIn`, `retVal`).
This file shows that it agrees with `lean-verified-asm`'s shared System
V classifier, `X86Asm.Call.classify`, so that the compiler can move onto
the classifier with the classifier outside the trusted base (the
emitter still places arguments with its own register list,
`Backend/X64/Frame.lean`, until the compiler's floating calls):

* `placeArgs_agree`, `classify_scalar_agrees`: for scalars of class
  INTEGER (`_Bool`, the integers up to eight bytes, pointers) and SSE
  (`float`, `double`), within the per-class register bound
  (`AbiSig.fitsRegs`), the classifier places each argument whole, in the
  register the lifting's rule names (`slotLoc`), as one piece at offset
  0 of the type's size;
* `retLocOf_agree`, `retVal_agree`: it returns the result in `%rax` or
  `%xmm0`, the register `retVal` reads;
* `argValsIn_agree`, `argVals_agree`: the lifting reads each argument
  from that register, at the slot's width; the register is read by name
  (`gprVal`, `xmmReg` and Kraken's `RegZmms.get512`), so the agreement
  also checks the lifting's register lists.

Not part of the trusted base.
-/

namespace VerifiedCC.Target.Open

open VerifiedAsm.Call X86Asm.Call

/-- The slice's scalar `t` has slot `s`: an INTEGER scalar (`_Bool`, an
integer of up to eight bytes, a pointer) an INTEGER slot of its width,
`float` and `double` SSE slots of 32 and 64 bits. -/
def SlotOf : AbiSlot → Scalar → Prop
  | .int w, .bool => w = 8
  | .int w, .int sz _ => w = 8 * sz.bytes
  | .int w, .ptr => w = 64
  | .sse w, .float => w = 32
  | .sse w, .double => w = 64
  | _, _ => False

/-- `SlotsOf ss ts`: the scalars `ts` have the slots `ss`, one for one. -/
inductive SlotsOf : List AbiSlot → List Scalar → Prop
  | nil : SlotsOf [] []
  | cons {s t ss ts} : SlotOf s t → SlotsOf ss ts → SlotsOf (s :: ss) (t :: ts)

/-- The register the lifting's rule gives a slot, the `gp`-th INTEGER or
the `x`-th SSE argument register being next. -/
def slotLoc (gp x : Nat) : AbiSlot → Loc
  | .int _ => .gpr (intArgReg gp)
  | .sse _ => .xmm x

/-- The locations the lifting's rule gives the slots `ss`, from the
`gp`-th INTEGER and the `x`-th SSE argument register on: each a whole
register piece of the slot's bytes. -/
def slotLocs : List AbiSlot → (gp x : Nat) → List ArgLoc
  | [], _, _ => []
  | s :: ss, gp, x => .regs [⟨slotLoc gp x s, 0, s.width / 8⟩] :: slotLocs ss (gp + s.gprs) (x + s.xmms)

@[simp] theorem gprs_int (w : Nat) : (AbiSlot.int w).gprs = 1 := rfl
@[simp] theorem gprs_sse (w : Nat) : (AbiSlot.sse w).gprs = 0 := rfl
@[simp] theorem xmms_int (w : Nat) : (AbiSlot.int w).xmms = 0 := rfl
@[simp] theorem xmms_sse (w : Nat) : (AbiSlot.sse w).xmms = 1 := rfl

/-- The class of a slot's one eightbyte. -/
def slotClass : AbiSlot → ArgClass
  | .int _ => .integer
  | .sse _ => .sse

/-- The register a result of slot `s` is returned in. -/
def retReg : AbiSlot → Loc
  | .int _ => .gpr .rax
  | .sse _ => .xmm 0

/-- The classes of a scalar of the slice: one INTEGER or one SSE
eightbyte. -/
theorem classifyType_slot {s : AbiSlot} {t : Scalar} (h : SlotOf s t) :
    classifyType (.scalar t) = [slotClass s] ∧
      8 * t.size = s.width ∧ t.size ≤ 8 := by
  cases s <;> cases t <;> simp only [SlotOf] at h <;> subst h
  all_goals first
    | (rename_i sz sg; cases sz <;> cases sg <;> exact ⟨by decide, by decide, by decide⟩)
    | exact ⟨by decide, by decide, by decide⟩

/-- **The classifier places the slice's scalars where the lifting reads
them**, argument by argument, from any state whose registers leave room
for them (counted per class). -/
theorem placeArgs_agree : ∀ (ss : List AbiSlot) (ts : List Scalar) (st : PlaceState),
    SlotsOf ss ts → st.gp + (ss.map (·.gprs)).sum ≤ 6 → st.sse + (ss.map (·.xmms)).sum ≤ 8 →
      (placeArgs st (ts.map .scalar)).1.map (·.loc) = slotLocs ss st.gp st.sse
  | [], [], _, _, _, _ => rfl
  | s :: ss, t :: ts, st, .cons hst hrest, hg, hx => by
    obtain ⟨hcls, hsz, hle⟩ := classifyType_slot hst
    have hw : s.width / 8 = t.size := by omega
    cases s with
    | int w =>
      simp only [List.map_cons, List.sum_cons, gprs_int, xmms_int] at hg hx
      have hfit : fitsInRegs [.integer] st = true := by
        simp [fitsInRegs, ArgClass.regPassable, numInt, numSse]
        refine ⟨?_, ?_⟩ <;> first | omega | exact decide_eq_true (by omega)
      have ih := placeArgs_agree ss ts { st with gp := st.gp + 1, sse := st.sse + 0 } hrest
        (by show _ + 1 + _ ≤ 6; omega) (by show _ + 0 + _ ≤ 8; omega)
      simp only [List.map_cons, placeArgs, placeArg, hcls, slotClass, hfit, ite_true, List.map_cons] at ih ⊢
      simp only [numInt, numSse] at ih ⊢
      rw [ih]
      simp only [slotLocs, slotLoc, AbiSlot.gprs, AbiSlot.xmms, argPieces, Nat.mul_zero, Nat.sub_zero,
        CType.size, hw, Nat.min_eq_right hle]
    | sse w =>
      simp only [List.map_cons, List.sum_cons, gprs_sse, xmms_sse] at hg hx
      have hfit : fitsInRegs [.sse] st = true := by
        simp [fitsInRegs, ArgClass.regPassable, numInt, numSse]
        refine ⟨?_, ?_⟩ <;> first | omega | exact decide_eq_true (by omega)
      have ih := placeArgs_agree ss ts { st with gp := st.gp + 0, sse := st.sse + 1 } hrest
        (by show _ + 0 + _ ≤ 6; omega) (by show _ + 1 + _ ≤ 8; omega)
      simp only [List.map_cons, placeArgs, placeArg, hcls, slotClass, hfit, ite_true, List.map_cons] at ih ⊢
      simp only [numInt, numSse] at ih ⊢
      rw [ih]
      simp only [slotLocs, slotLoc, AbiSlot.gprs, AbiSlot.xmms, argPieces, sseUpRun, Nat.mul_zero,
        Nat.sub_zero, CType.size, hw, Nat.zero_add, Nat.mul_one, Nat.min_eq_right hle]

/-- The classes of a scalar of the slice are not MEMORY, so its return
location is registers. -/
theorem retLocOf_agree {s : AbiSlot} {t : Scalar} (h : SlotOf s t) :
    retLocOf (some (.scalar t)) =
      .regs [⟨retReg s, 0, s.width / 8⟩] := by
  obtain ⟨hcls, hsz, hle⟩ := classifyType_slot h
  have hw : s.width / 8 = t.size := by omega
  cases s <;>
    simp only [retLocOf, retLoc, hcls, List.contains_cons, List.contains_nil, List.head?_cons,
      slotClass, retReg, retPieces, intRetReg, sseUpRun, CType.size, hw, Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.mul_one,
      Nat.min_eq_right hle] <;> rfl

/-- **The lifting's rule is the classifier's** on the slice's signatures:
for parameters of the slice's scalars whose slots fit the registers
(`AbiSig.fitsRegs`), and a result that is one, `classify` passes every
argument in the register `slotLocs` names (as `argValsIn` reads it) and
returns the result in `%rax` or `%xmm0` (as `retVal` reads it). -/
theorem classify_scalar_agrees (sig : AbiSig) (ts : List Scalar) (r : Option Scalar)
    (hts : SlotsOf sig.args ts) (hfit : sig.fitsRegs = true)
    (hr : ∀ s t, sig.ret = some s → r = some t → SlotOf s t) (hrn : sig.ret = none ↔ r = none) :
    (classify ⟨r.map .scalar, ts.map .scalar, false⟩).args.map (·.loc) = slotLocs sig.args 0 0 ∧
      (classify ⟨r.map .scalar, ts.map .scalar, false⟩).ret = match sig.ret with
        | none => .void
        | some s => .regs [⟨retReg s, 0, s.width / 8⟩] := by
  simp only [AbiSig.fitsRegs, Bool.and_eq_true, decide_eq_true_eq] at hfit
  have hret : retLocOf (r.map .scalar) = match sig.ret with
      | none => .void
      | some s => .regs [⟨retReg s, 0, s.width / 8⟩] := by
    cases hs : sig.ret with
    | none => rw [hrn.mp hs]; rfl
    | some s =>
      cases hr' : r with
      | none => rw [hrn.mpr hr'] at hs; cases hs
      | some t => exact retLocOf_agree (hr s t hs hr')
  refine ⟨?_, by simpa [classify] using hret⟩
  simp only [classify, List.append_nil]
  have hinit : (initState (retLocOf (r.map .scalar))).gp = 0 ∧ (initState (retLocOf (r.map .scalar))).sse = 0 := by
    rw [hret]; cases sig.ret <;> exact ⟨rfl, rfl⟩
  have := placeArgs_agree sig.args ts (initState (retLocOf (r.map .scalar))) hts
    (by rw [hinit.1]; omega) (by rw [hinit.2]; omega)
  rw [hinit.1, hinit.2] at this
  exact this

/-! ### The lifting reads those registers -/

/-- The 64-bit value of an INTEGER argument register. -/
def gprVal (d : MachineData) : Gpr → BitVec 64
  | .rdi => d.regs.rdi.toBitVec | .rsi => d.regs.rsi.toBitVec | .rdx => d.regs.rdx.toBitVec
  | .rcx => d.regs.rcx.toBitVec | .r8 => d.regs.r8.toBitVec | .r9 => d.regs.r9.toBitVec
  | .rax => d.regs.rax.toBitVec

/-- Kraken's register `%xmmk` (`%zmmk`'s low bits), for `k < 8`, named
independently of `xmmArgs`. -/
def xmmReg : Nat → Option RegMm
  | 0 => some .mm0 | 1 => some .mm1 | 2 => some .mm2 | 3 => some .mm3
  | 4 => some .mm4 | 5 => some .mm5 | 6 => some .mm6 | 7 => some .mm7
  | _ => none

/-- The value of slot `s` in the register piece `p` (none for a piece of
the other class), read from the machine's registers by name (`gprVal`,
Kraken's `RegZmms.get512`), not through the lifting's lists. -/
def readPiece (d : MachineData) (s : AbiSlot) : ArgLoc → Option C.AbiVal
  | .regs [⟨.gpr g, 0, _⟩] => match s with | .int w => some (abiOf w (gprVal d g)) | .sse _ => none
  | .regs [⟨.xmm k, 0, _⟩] => match s with
    | .sse w => (xmmReg k).map fun r => sseOf w (d.zmms.get512 r)
    | .int _ => none
  | _ => none

theorem xmmReg_read (z : RegZmms) (w : Nat) : ∀ x, x < 8 →
    ((xmmReg x).map fun r => sseOf w (z.get512 r)) = some (sseOf w (xmmArgs z)[x]!)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem argRegs_drop (d : MachineData) : ∀ gp, gp < 6 →
    (X64.argRegs d.regs).drop gp = gprVal d (intArgReg gp) :: (X64.argRegs d.regs).drop (gp + 1)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem xmmArgs_drop (z : RegZmms) : ∀ x, x < 8 → (xmmArgs z).drop x = (xmmArgs z)[x]! :: (xmmArgs z).drop (x + 1)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-- **`argValsIn` reads each slot from the location `slotLocs` gives
it**, while the registers last. -/
theorem argValsIn_agree (d : MachineData) : ∀ (ss : List AbiSlot) (gp x : Nat),
    gp + (ss.map (·.gprs)).sum ≤ 6 → x + (ss.map (·.xmms)).sum ≤ 8 →
      (argValsIn ss ((X64.argRegs d.regs).drop gp) ((xmmArgs d.zmms).drop x)).map some =
        List.zipWith (readPiece d) ss (slotLocs ss gp x)
  | [], _, _, _, _ => by simp only [argValsIn, slotLocs, List.map_nil, List.zipWith_nil_left]
  | .int w :: ss, gp, x, hg, hx => by
    simp only [List.map_cons, List.sum_cons, gprs_int, xmms_int] at hg hx
    rw [argRegs_drop d gp (by omega)]
    have ih := argValsIn_agree d ss (gp + 1) x (by omega) (by omega)
    simp only [argValsIn, List.map_cons, slotLocs, slotLoc, AbiSlot.gprs, AbiSlot.xmms, Nat.add_zero,
      List.zipWith_cons_cons, readPiece, ih]
  | .sse w :: ss, gp, x, hg, hx => by
    simp only [List.map_cons, List.sum_cons, gprs_sse, xmms_sse] at hg hx
    rw [xmmArgs_drop d.zmms x (by omega)]
    have ih := argValsIn_agree d ss gp (x + 1) (by omega) (by omega)
    simp only [argValsIn, List.map_cons, slotLocs, slotLoc, AbiSlot.gprs, AbiSlot.xmms, Nat.add_zero,
      List.zipWith_cons_cons, readPiece, xmmReg_read d.zmms w x (by omega), ih]

/-- **The arguments the lifting reads are those in the classifier's
registers**: for a signature that fits the registers, `argVals` reads
each argument from the location the classifier gives it
(`classify_scalar_agrees`). -/
theorem argVals_agree (d : MachineData) (sig : AbiSig) (hfit : sig.fitsRegs = true) :
    (argVals sig.args d).map some = List.zipWith (readPiece d) sig.args (slotLocs sig.args 0 0) := by
  simp only [AbiSig.fitsRegs, Bool.and_eq_true, decide_eq_true_eq] at hfit
  have := argValsIn_agree d sig.args 0 0 (by omega) (by omega)
  simpa [argVals] using this

/-- **The result the lifting reads is the one in the classifier's
return register**: `retVal` reads a result of slot `s` from the register
`classify_scalar_agrees` gives it (`retReg s`), read by name. -/
theorem retVal_agree (d : MachineData) (s : AbiSlot) (n : Nat) :
    retVal (some s) d = readPiece d s (.regs [⟨retReg s, 0, n⟩]) := by
  cases s <;> rfl

end VerifiedCC.Target.Open
