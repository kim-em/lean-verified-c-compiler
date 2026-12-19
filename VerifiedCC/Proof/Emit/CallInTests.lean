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

/-- Seven 32-bit INTEGER parameters (registers zero): the seventh passed
when its value bytes end at `top`, `unread` one byte below. -/
def seven : List (Bits × Mx.VReg) := (List.range 7).map fun i => (.b32, ⟨i⟩)

def sevenFl : List Bool := List.replicate 7 false

theorem inArgs_at_top :
    (inArgs seven sevenFl holeEntry 0x100C)[6]? =
      some (.mk Bits.b32.n ((Mx.ofBytes [0, 0, 0, 0]).setWidth Bits.b32.n)) := by
  have h : inVal sevenFl holeEntry 0x100C 6 .b32 = some (Mx.ofBytes [0, 0, 0, 0]) := by
    rw [inVal_stack (k := 0) (by decide) (by decide)]; exact stackIn_at_top
  rw [inArgs_getElem?, show seven[6]? = some (.b32, ⟨6⟩) from rfl, show sevenFl[6]? = some false from rfl]
  simp only [Option.bind_some, Option.map_some, h]; rfl

theorem inArgs_past_top : (inArgs seven sevenFl holeEntry 0x100B)[6]? = some (.unread false Bits.b32.n) := by
  have h : inVal sevenFl holeEntry 0x100B 6 .b32 = none := by
    rw [inVal_stack (k := 0) (by decide) (by decide)]; exact stackIn_past_top
  rw [inArgs_getElem?, show seven[6]? = some (.b32, ⟨6⟩) from rfl, show sevenFl[6]? = some false from rfl]
  simp only [Option.bind_some, Option.map_some, h]

/-- Stack slots count INTEGER parameters only: after eight `double`s
(in `%xmm0`-`%xmm7`) and six INTEGER parameters (in the six INTEGER
registers), the seventh INTEGER parameter, at index 14, is stack slot
0, and the sixth, at index 13, is in `%r9`. -/
def mixedFl : List Bool := List.replicate 8 true ++ List.replicate 7 false

theorem mixed_slots :
    (argSrcs mixedFl)[7]? = some (some (.xmm .mm7)) ∧ (argSrcs mixedFl)[13]? = some (some (.gpr .r9)) ∧
      (argSrcs mixedFl)[14]? = some none ∧
      inVal mixedFl holeEntry 0x100C 14 .b32 = some (Mx.ofBytes [0, 0, 0, 0]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [inVal_stack (k := 0) (by decide) (by decide)]; exact stackIn_at_top

/-- A call in's stack arguments do not depend on the vector registers. -/
theorem stackIn_zmms (d : MachineData) (z : RegZmms) (top : Nat) (w : Bits) (j : Nat) :
    stackIn { d with zmms := z } top w j = stackIn d top w j := rfl

/-- The SSE parameters' payloads come from their own registers: with
distinct values in `%xmm0` and `%xmm7`, nonzero upper bits on `%xmm0`'s
low eightbyte, a `float` first parameter reads `%xmm0`'s low 32 bits
and a `double` eighth reads `%xmm7`. -/
def xmmEntry : MachineData :=
  { holeEntry with
    zmms := { zmm0 := (0xAAAAAAAA11223344 : BitVec 64).setWidth 512,
              zmm7 := (0x0102030405060708 : BitVec 64).setWidth 512 } }

def mixedPs : List (Bits × Mx.VReg) :=
  (.b32, ⟨0⟩) :: (List.range 13).map (fun i => (.b64, ⟨i + 1⟩)) ++ [(.b32, ⟨14⟩)]

theorem mixed_sse_payloads :
    (inArgs mixedPs mixedFl xmmEntry 0x100C)[0]? = some (.sse 32 0x11223344) ∧
      (inArgs mixedPs mixedFl xmmEntry 0x100C)[7]? = some (.sse 64 0x0102030405060708) := by
  constructor <;> decide +kernel

/-- The mixed signature's stack `int` (index 14, 32 bits, stack slot 0)
is read at the top (`0x100C`, its four value bytes mapped) and unread,
of class INTEGER, one byte below it (`0x100B`), while the SSE payloads
stay: the readability bound is `top`'s, not the mapping's. -/
theorem mixed_at_top :
    (inArgs mixedPs mixedFl xmmEntry 0x100C)[14]? =
      some (.mk Bits.b32.n ((Mx.ofBytes [0, 0, 0, 0]).setWidth Bits.b32.n)) := by
  have h : inVal mixedFl xmmEntry 0x100C 14 .b32 = some (Mx.ofBytes [0, 0, 0, 0]) := by
    have e : stackIn xmmEntry 0x100C .b32 0 = stackIn holeEntry 0x100C .b32 0 := by
      unfold xmmEntry; exact stackIn_zmms _ _ _ _ _
    rw [inVal_stack (k := 0) (by decide) (by decide), e]; exact stackIn_at_top
  rw [inArgs_getElem?, show mixedPs[14]? = some (.b32, ⟨14⟩) from rfl, show mixedFl[14]? = some false from rfl]
  simp only [Option.bind_some, Option.map_some, h]; rfl

theorem mixed_past_top :
    (inArgs mixedPs mixedFl xmmEntry 0x100B)[14]? = some (.unread false 32) ∧
      (inArgs mixedPs mixedFl xmmEntry 0x100B)[0]? = some (.sse 32 0x11223344) ∧
      (inArgs mixedPs mixedFl xmmEntry 0x100B)[7]? = some (.sse 64 0x0102030405060708) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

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
    (inArgs seven sevenFl payEntry 0x100C)[6]? =
      some (.mk Bits.b32.n ((0x04030201 : BitVec 64).setWidth Bits.b32.n)) := by
  have h : inVal sevenFl payEntry 0x100C 6 .b32 = some 0x04030201 := by
    rw [inVal_stack (k := 0) (by decide) (by decide)]; exact stackIn_pay
  rw [inArgs_getElem?, show seven[6]? = some (.b32, ⟨6⟩) from rfl, show sevenFl[6]? = some false from rfl]
  simp only [Option.bind_some, Option.map_some, h]; rfl

theorem inArgs_pay_val :
    (inArgs seven sevenFl payEntry 0x100C)[6]? = some (.mk 32 0x04030201) := by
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

/-- Eight 64-bit INTEGER parameters. -/
def eight : List (Bits × Mx.VReg) := (List.range 8).map fun i => (.b64, ⟨i⟩)

def eightFl : List Bool := List.replicate 8 false

theorem inArgs_aligned_at_top' :
    (inArgs eight eightFl alignedEntry 0x1020)[7]? =
      some (.mk Bits.b64.n ((0x100F0E0D0C0B0A09 : BitVec 64).setWidth Bits.b64.n)) := by
  have h : inVal eightFl alignedEntry 0x1020 7 .b64 = some 0x100F0E0D0C0B0A09 := by
    rw [inVal_stack (k := 1) (by decide) (by decide)]; exact stackIn_aligned_at_top
  rw [inArgs_getElem?, show eight[7]? = some (.b64, ⟨7⟩) from rfl, show eightFl[7]? = some false from rfl]
  simp only [Option.bind_some, Option.map_some, h]; rfl

theorem inArgs_aligned_at_top :
    (inArgs eight eightFl alignedEntry 0x1020)[7]? = some (.mk 64 0x100F0E0D0C0B0A09) := by
  rw [inArgs_aligned_at_top']; rfl

theorem inArgs_aligned_past_top :
    (inArgs eight eightFl alignedEntry 0x1018)[7]? = some (.unread false Bits.b64.n) := by
  have h : inVal eightFl alignedEntry 0x1018 7 .b64 = none := by
    rw [inVal_stack (k := 1) (by decide) (by decide)]; exact stackIn_aligned_past_top
  rw [inArgs_getElem?, show eight[7]? = some (.b64, ⟨7⟩) from rfl, show eightFl[7]? = some false from rfl]
  simp only [Option.bind_some, Option.map_some, h]

/-- The verdict: with the eighth argument `unread`, the arguments fit no
parameter list, whatever the floating classes (`Mx.argsFit` false, the
`envWrong` disjunct of `Mx.EnvWrong`). -/
theorem argsFit_aligned_past_top (fl : List Bool) :
    Mx.argsFit eight fl (inArgs eight eightFl alignedEntry 0x1018) = false := by
  cases hf : Mx.argsFit eight fl (inArgs eight eightFl alignedEntry 0x1018) with
  | false => rfl
  | true =>
    have hm : C.AbiVal.unread false Bits.b64.n ∈ inArgs eight eightFl alignedEntry 0x1018 :=
      List.mem_of_getElem? inArgs_aligned_past_top
    have := argsFit_unread hf _ hm
    simp [C.AbiVal.isUnread] at this

end VerifiedCC.Proof.Emit.CallInTests
