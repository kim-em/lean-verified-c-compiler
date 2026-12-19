/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimCallIn
import VerifiedCC.Target.AbiTests

/-!
# A call in's stack arguments at their bounds (`stackIn`, `inArgs`)

With `%rsp = 0x1000` at the callee's entry, the first stack slot is at
`0x1008`, and `hole` maps `[0x1008, 0x100F)`: seven bytes, the slot's
last one unmapped. A 32-bit argument there is readable when its value
bytes end at or below the free stack's end (`top`), its padding
unmapped (`Abi.Readable` covers the value bytes only); it is `unread`
when they end past `top`; a 64-bit one, whose last byte is unmapped, is
`unread` whatever `top`.
-/

namespace VerifiedCC.Proof.Emit.CallInTests

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.AbiTests VerifiedCC.Backend.X64
open VerifiedCC.Proof.Emit

/-- The callee's entry, `%rsp = 0x1000`, with `hole` as memory. -/
def holeEntry : MachineData := { regs := { rsp := 0x1000 }, dmem := hole }

theorem memBytes_hole4 : Abi.memBytes hole 0x1008 4 = some [0, 0, 0, 0] := by
  rw [Abi.memBytes, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_hole]
  decide

theorem memBytes_hole8 : Abi.memBytes hole 0x1008 8 = none := by
  rw [Abi.memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_hole]
  decide

/-- Value bytes mapped and padding unmapped: readable. -/
theorem stackIn_padding_unmapped : stackIn holeEntry 0x1010 .b32 0 = some (Mx.ofBytes [0, 0, 0, 0]) := by
  show (if 0x1008 + 4 ≤ 0x1010 then (Abi.memBytes hole 0x1008 4).map Mx.ofBytes else none) = _
  rw [memBytes_hole4]; rfl

/-- Value bytes ending exactly at `top`: readable. -/
theorem stackIn_at_top : stackIn holeEntry 0x100C .b32 0 = some (Mx.ofBytes [0, 0, 0, 0]) := by
  show (if 0x1008 + 4 ≤ 0x100C then (Abi.memBytes hole 0x1008 4).map Mx.ofBytes else none) = _
  rw [memBytes_hole4]; rfl

/-- Value bytes ending one past `top`, though mapped: not readable. -/
theorem stackIn_past_top : stackIn holeEntry 0x100B .b32 0 = none := by
  show (if 0x1008 + 4 ≤ 0x100B then (Abi.memBytes hole 0x1008 4).map Mx.ofBytes else none) = _
  rfl

/-- A 64-bit argument whose last byte is unmapped: not readable. -/
theorem stackIn_unmapped : stackIn holeEntry 0x1010 .b64 0 = none := by
  show (if 0x1008 + 8 ≤ 0x1010 then (Abi.memBytes hole 0x1008 8).map Mx.ofBytes else none) = _
  rw [memBytes_hole8]; rfl

/-- Seven 32-bit parameters (registers zero): the seventh passed when
its value bytes end at `top`, `unread` one byte below. -/
def seven : List (Bits × Mx.VReg) := (List.range 7).map fun i => (.b32, ⟨i⟩)

theorem inArgs_at_top :
    (inArgs seven holeEntry 0x100C)[6]? = some (.mk Bits.b32.n ((Mx.ofBytes [0, 0, 0, 0]).setWidth Bits.b32.n)) := by
  have h : inVal holeEntry 0x100C 6 .b32 = some (Mx.ofBytes [0, 0, 0, 0]) := stackIn_at_top
  simp [inArgs, seven, h]; rfl

theorem inArgs_past_top : (inArgs seven holeEntry 0x100B)[6]? = some (.unread false Bits.b32.n) := by
  have h : inVal holeEntry 0x100B 6 .b32 = none := stackIn_past_top
  simp [inArgs, seven, h]

/-! ### A nonzero payload

`pay` maps the same seven bytes with the values 1 to 7, so the slot's
first four bytes read as the little-endian `0x04030201`: the decoded
value is the slot's, not a constant. -/

/-- Bytes 1 to 7 at `[0x1008, 0x100F)`, nothing else mapped. -/
def pay : DataMem := fill (fun b => BitVec.ofNat 8 (b - 0x1007)) ∅ 0x1008 7

def payEntry : MachineData := { regs := { rsp := 0x1000 }, dmem := pay }

theorem byte_pay (a : Nat) :
    X64.byte pay a = if 0x1008 ≤ a ∧ a < 0x1008 + 7 then some (BitVec.ofNat 8 (a - 0x1007)) else none := by
  unfold pay; rw [byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]

theorem memBytes_pay4 : Abi.memBytes pay 0x1008 4 = some [1, 2, 3, 4] := by
  rw [Abi.memBytes, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_pay]
  decide

theorem ofBytes_pay4 : Mx.ofBytes [1, 2, 3, 4] = 0x04030201 := by decide

/-- A readable 32-bit slot decodes to its little-endian value. -/
theorem stackIn_pay : stackIn payEntry 0x100C .b32 0 = some 0x04030201 := by
  show (if 0x1008 + 4 ≤ 0x100C then (Abi.memBytes pay 0x1008 4).map Mx.ofBytes else none) = _
  rw [memBytes_pay4, ← ofBytes_pay4]; rfl

/-- The seventh parameter carries that value. -/
theorem inArgs_pay :
    (inArgs seven payEntry 0x100C)[6]? = some (.mk Bits.b32.n ((0x04030201 : BitVec 64).setWidth Bits.b32.n)) := by
  have h : inVal payEntry 0x100C 6 .b32 = some 0x04030201 := stackIn_pay
  simp [inArgs, seven, h]; rfl

theorem inArgs_pay_val :
    (inArgs seven payEntry 0x100C)[6]? = some (.mk 32 0x04030201) := by
  rw [inArgs_pay]; rfl

/-! ### An aligned call in at the bound

A call in has `rsp + 8` 16-byte aligned, so take `%rsp = 0x1008`: the
stack slots are at `0x1010` and `0x1018`, and an eighth, 64-bit argument
(zero-based index 7, the second slot) ends at `0x1020`, a 16-byte-aligned
`top`. It is passed when `top` is `0x1020` and `unread` when `top` is
`0x1018`, the slot wholly past it; and an argument list with that
`unread` fits no parameters, so the source goes to `envWrong`
(`argsFit_unread`), as `emitSim_callIn` takes it before the frame. -/

/-- Bytes 1 to 16 at `[0x1010, 0x1020)`. -/
def pay2 : DataMem := fill (fun b => BitVec.ofNat 8 (b - 0x100F)) ∅ 0x1010 16

def alignedEntry : MachineData := { regs := { rsp := 0x1008 }, dmem := pay2 }

theorem byte_pay2 (a : Nat) :
    X64.byte pay2 a = if 0x1010 ≤ a ∧ a < 0x1010 + 16 then some (BitVec.ofNat 8 (a - 0x100F)) else none := by
  unfold pay2; rw [byte_fill _ _ _ _ (by omega)]
  have : X64.byte (∅ : DataMem) a = none := by unfold X64.byte; split <;> simp
  rw [this]

theorem memBytes_pay2 : Abi.memBytes pay2 0x1018 8 = some [9, 10, 11, 12, 13, 14, 15, 16] := by
  rw [Abi.memBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.mapM_cons, List.mapM_nil, byte_pay2]
  decide

theorem ofBytes_pay2 : Mx.ofBytes [9, 10, 11, 12, 13, 14, 15, 16] = 0x100F0E0D0C0B0A09 := by decide

/-- The second slot's 64-bit value, ending exactly at `top`. -/
theorem stackIn_aligned_at_top : stackIn alignedEntry 0x1020 .b64 1 = some 0x100F0E0D0C0B0A09 := by
  show (if 0x1018 + 8 ≤ 0x1020 then (Abi.memBytes pay2 0x1018 8).map Mx.ofBytes else none) = _
  rw [memBytes_pay2, ← ofBytes_pay2]; rfl

/-- The same slot with `top` at its start: not readable, though mapped. -/
theorem stackIn_aligned_past_top : stackIn alignedEntry 0x1018 .b64 1 = none := by
  show (if 0x1018 + 8 ≤ 0x1018 then (Abi.memBytes pay2 0x1018 8).map Mx.ofBytes else none) = _
  rfl

/-- Eight 64-bit parameters. -/
def eight : List (Bits × Mx.VReg) := (List.range 8).map fun i => (.b64, ⟨i⟩)

theorem inArgs_aligned_at_top' :
    (inArgs eight alignedEntry 0x1020)[7]? =
      some (.mk Bits.b64.n ((0x100F0E0D0C0B0A09 : BitVec 64).setWidth Bits.b64.n)) := by
  have h : inVal alignedEntry 0x1020 7 .b64 = some 0x100F0E0D0C0B0A09 := stackIn_aligned_at_top
  simp [inArgs, eight, h]; rfl

theorem inArgs_aligned_at_top :
    (inArgs eight alignedEntry 0x1020)[7]? = some (.mk 64 0x100F0E0D0C0B0A09) := by
  rw [inArgs_aligned_at_top']; rfl

theorem inArgs_aligned_past_top :
    (inArgs eight alignedEntry 0x1018)[7]? = some (.unread false Bits.b64.n) := by
  have h : inVal alignedEntry 0x1018 7 .b64 = none := stackIn_aligned_past_top
  simp [inArgs, eight, h]

/-- The verdict: with the eighth argument `unread`, the arguments fit no
parameter list, whatever the floating classes (`Mx.argsFit` false, the
`envWrong` disjunct of `Mx.EnvWrong`). -/
theorem argsFit_aligned_past_top (fl : List Bool) :
    Mx.argsFit eight fl (inArgs eight alignedEntry 0x1018) = false := by
  cases hf : Mx.argsFit eight fl (inArgs eight alignedEntry 0x1018) with
  | false => rfl
  | true =>
    have hm : C.AbiVal.unread false Bits.b64.n ∈ inArgs eight alignedEntry 0x1018 :=
      List.mem_of_getElem? inArgs_aligned_past_top
    have := argsFit_unread hf _ hm
    simp [C.AbiVal.isUnread] at this

end VerifiedCC.Proof.Emit.CallInTests
