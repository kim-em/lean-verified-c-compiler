/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.VarLoc

/-!
# Tests of the DWARF location interpreter (milestone 11, D2a1)

Hand-built machine data, read through each form of the claimed subset
(`Dwarf.VarLoc.read`):

* `dwarf_gpr_map`, `dwarf_xmm_map`, `ra_column_none`, `st0_none`: the
  claimed register numbering and its adjacent exclusions, 0 to 15 for
  the sixteen general-purpose registers and 17 to 32 for `xmm0` to
  `xmm15`, and nothing for 16 (the return-address column) or 33 (the
  psABI's `st0`), in the maps and through the interpreter.
* `reg_low_bytes`, `reg_full_width`, `reg_too_wide`: a register
  location gives the low bytes, all eight at full width, and none for
  an object wider than the register.
* `xmm_low_bytes`, `xmm_full_width`, `xmm_too_wide`: the same for
  `xmm` registers, 16 bytes; `xmm_full_width` reads `xmm3`, whose
  register holds other bits above bit 127.
* `breg7_read`, `breg7_negative`, `breg7_unmapped`, `breg7_gap`:
  `%rsp + k` for a positive and a negative `k`, and none when a byte is
  unmapped, the last one or an interior one.
* `breg7_wrap`, `breg7_span_end`, `breg7_wrap_up`: with `%rsp = 0` and
  `k = -1`, the base wraps to `2 ^ 64 - 1`; one byte there reads, and two
  do not, though address 0 is mapped too; with `%rsp = 2 ^ 64 - 1` and
  `k = 1`, the base wraps to 0, whose byte reads.
* `pieces_concat`, `pieces_wide`, `pieces_short`, `pieces_long`,
  `pieces_unreadable`, `pieces_gpr_too_wide`, `pieces_xmm_too_wide`: a
  composite is the concatenation of its pieces, from the lowest byte
  (four bytes, and 24 from a full general-purpose register and a full
  `xmm` one); none when the sizes add up to less or more than the
  object's, or when a piece does not read although the sizes add up,
  among them a register piece wider than its register.
-/

namespace VerifiedCC.Target.X64.VarLocTests

open VerifiedCC.Target.X64 VerifiedCC.Target.X64.Dwarf

/-- `rdx = 0x1122334455667788`, `rsp = 0x1000`, `xmm0`'s low quadword
`0x0102030405060708` and the next `0x090a0b0c0d0e0f10`, and the bytes
`0xa0` to `0xa3` at `0x0ffe` to `0x1001`, `0xb0`, `0xb1` at `0x1008`,
`0x1009`. -/
def d : MachineData :=
  { regs := { rdx := 0x1122334455667788, rsp := 0x1000 },
    zmms := { zmm0 := 0x090a0b0c0d0e0f10_0102030405060708#512 },
    dmem := ((((((∅ : DataMem).insert 0x0ffe#64 0xa0).insert 0x0fff#64 0xa1).insert 0x1000#64 0xa2).insert
      0x1001#64 0xa3).insert 0x1008#64 0xb0).insert 0x1009#64 0xb1 }

theorem dwarf_gpr_map :
    (List.range 17).map gprOfDwarf = [some .rax, some .rdx, some .rcx, some .rbx, some .rsi, some .rdi, some .rbp,
      some .rsp, some .r8, some .r9, some .r10, some .r11, some .r12, some .r13, some .r14, some .r15, none] := by
  decide

theorem dwarf_xmm_map :
    (List.range 18).map (fun i => xmmOfDwarf (i + 16)) = [none, some .mm0, some .mm1, some .mm2, some .mm3, some .mm4,
      some .mm5, some .mm6, some .mm7, some .mm8, some .mm9, some .mm10, some .mm11, some .mm12, some .mm13, some .mm14,
      some .mm15, none] := by
  decide

theorem ra_column_none : (VarLoc.simple (.reg 16)).read d 1 = none := by decide

theorem st0_none : (VarLoc.simple (.reg 33)).read d 1 = none := by decide

theorem reg_low_bytes : (VarLoc.simple (.reg 1)).read d 4 = some [0x88, 0x77, 0x66, 0x55] := by decide

theorem reg_full_width : (VarLoc.simple (.reg 1)).read d 8 = some [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11] := by
  decide

theorem reg_too_wide : (VarLoc.simple (.reg 1)).read d 9 = none := by decide

theorem xmm_low_bytes : (VarLoc.simple (.reg 17)).read d 10 =
    some [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x10, 0x0f] := by
  decide +kernel

/-- `xmm3`: bytes `0x30` to `0x3f` in its low 128 bits, then four
`0xff` bytes (bits 128 to 159), and zeros above. -/
def dx : MachineData :=
  { zmms := { zmm3 := 0xffffffff_3f3e3d3c3b3a3938_3736353433323130#512 } }

theorem xmm_full_width : (VarLoc.simple (.reg 20)).read dx 16 =
    some [0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f] := by
  decide +kernel

theorem xmm_too_wide : (VarLoc.simple (.reg 17)).read d 17 = none := by decide

theorem breg7_read : (VarLoc.simple (.breg7 8)).read d 2 = some [0xb0, 0xb1] := by
  simp [VarLoc.read, SimpleLoc.read, d, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem breg7_negative : (VarLoc.simple (.breg7 (-2))).read d 4 = some [0xa0, 0xa1, 0xa2, 0xa3] := by
  simp [VarLoc.read, SimpleLoc.read, d, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem breg7_unmapped : (VarLoc.simple (.breg7 8)).read d 3 = none := by
  simp [VarLoc.read, SimpleLoc.read, d, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

/-- Bytes at `0x1008` and `0x100a` (with `rsp = 0x1000`), none at
`0x1009`. -/
def dg : MachineData :=
  { regs := { rsp := 0x1000 }, dmem := ((∅ : DataMem).insert 0x1008#64 0xb0).insert 0x100a#64 0xb2 }

theorem breg7_gap : (VarLoc.simple (.breg7 8)).read dg 3 = none := by
  simp [VarLoc.read, SimpleLoc.read, dg, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem pieces_concat : (VarLoc.pieces [(.reg 1, 2), (.breg7 8, 2)]).read d 4 = some [0x88, 0x77, 0xb0, 0xb1] := by
  simp [VarLoc.read, SimpleLoc.read, d, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]
  decide

/-- `rsp = 0`, with bytes mapped at `2 ^ 64 - 1` and at `0`. -/
def dw : MachineData :=
  { regs := { rsp := 0 }, dmem := ((∅ : DataMem).insert (BitVec.ofNat 64 (2 ^ 64 - 1)) 0xc0).insert 0#64 0xc1 }

theorem breg7_wrap : (VarLoc.simple (.breg7 (-1))).read dw 1 = some [0xc0] := by
  simp [VarLoc.read, SimpleLoc.read, dw, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem breg7_span_end : (VarLoc.simple (.breg7 (-1))).read dw 2 = none := by
  simp [VarLoc.read, SimpleLoc.read, dw, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem breg7_wrap_up :
    (VarLoc.simple (.breg7 1)).read { dw with regs := { rsp := 0xffffffffffffffff } } 1 = some [0xc1] := by
  simp [VarLoc.read, SimpleLoc.read, dw, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem pieces_wide : (VarLoc.pieces [(.reg 1, 8), (.reg 20, 16)]).read { dx with regs := d.regs } 24 =
    some [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11,
      0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e, 0x3f] := by
  decide +kernel

theorem pieces_gpr_too_wide : (VarLoc.pieces [(.reg 1, 9)]).read d 9 = none := by decide

theorem pieces_xmm_too_wide : (VarLoc.pieces [(.reg 17, 17)]).read d 17 = none := by decide

theorem pieces_long : (VarLoc.pieces [(.reg 1, 2), (.reg 1, 2)]).read d 3 = none := by decide

theorem pieces_unreadable : (VarLoc.pieces [(.reg 1, 2), (.breg7 8, 3)]).read d 5 = none := by
  simp [VarLoc.read, SimpleLoc.read, d, byte, List.range, List.range.loop, Std.ExtHashMap.getElem?_insert]

theorem pieces_short : (VarLoc.pieces [(.reg 1, 2)]).read d 4 = none := by decide

end VerifiedCC.Target.X64.VarLocTests
