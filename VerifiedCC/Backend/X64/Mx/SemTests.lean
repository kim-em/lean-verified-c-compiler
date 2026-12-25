/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# Regression tests of the `Mx` semantics, independent of the proofs

These import only the definitions (`Mx`, `Mx.Sem`), so that a change to a
definition is checked here even when it also breaks a proof downstream.
They are ordinary regression tests: `Mx` is compiler code, outside the
mutation checks' trusted scope (docs/design/MUTATIONS.md, *Scope*):

* widths (`Regs.setW`): `add32_zero_extends` (a 32-bit write clears the
  upper half), `mov8_zero_extends` (so does an 8-bit write, without
  sign extension);
* division (`exec`, `.div`): `div_zero_wrong`, `sdiv_overflow_wrong` (the
  hardware faults: undefined), `udiv_same_defined` (the same bits,
  unsigned, are defined), `sdiv_truncates` (towards zero), `srem_sign`;
* shifts (`shiftMask`): `shl32_masks`, `shl64_masks`, `shl8_wide` (an
  8-bit shift by 9 is not masked to 1), `sar_fills`;
* comparisons (`Cond.eval`): `setcc_signed`, `setcc_unsigned`;
* addresses and memory (`addrOf`, `loadBytes`, `storeBytes`,
  `Act.reserved`, `readOnly`): `store_slot_ok`, `store_retaddr_wrong`,
  `store_spill_wrong`, `load_unmapped_wrong`, `store_readonly_wrong`,
  `load_le` (little-endian), `lea_slot` (a slot at `B - off`);
* volatile accesses (`vexec`): `vload_event` (one read, labelled, zero
  extended over every upper bit), `vstore_event` (one write of the low
  bytes, labelled, the next byte and the source kept),
  `vload_unmapped_wrong`, `vload_wide_unmapped_wrong` (only its second
  byte unmapped), `vstore_readonly_wrong`, `vstore_wide_retaddr_wrong`
  (only its second byte the return address's), `vload_narrow_mapped_ok`,
  `vstore_mem_src` (a memory source, read before the overlapping write),
  `vstore_mem_src_unmapped_wrong`, `vload_wide_retaddr_wrong`,
  `vstore_wide_unmapped_wrong`, `vstore_wide_readonly_wrong`,
  `vstore_narrow_heap_ok` (each byte of a wide access checked),
  `vol_unresolved_wrong` (an address with no symbol's),
  `vol_slots_checked` (`Func.check` sees their slots), `exec_vol_stuck`
  (`exec` has no step for one); at the boundary, `volStep` (a successful
  access's step is labelled with its event, a failed one's silent),
  `vload_unmapped_step`, `vstore_readonly_step`, `*_steps_labelled` and
  `*_steps_silent` (no other step), `vol_no_caller_ok`,
  `vload_caller_retaddr_step`, `vstore_caller_retaddr_step` (a suspended
  caller's reserved bytes);
* ordinary accesses to volatile bytes (`ordReserved`, `FlatLayout.vols`):
  `exec`'s, a branch's memory operand and a `vstore`'s memory source may
  not touch one; each wrong case is defined with no volatile range and
  has the silent step to `.wrong` and no other (`OnlyWrong`):
  `ord_load8_low_only_wrong` (a load widened into the range),
  `ord_high_wrong` (every instruction with a memory operand),
  `ord_load1_lo_only_wrong` (a byte at `lo`), `ord_load4_high_only_wrong`,
  `ord_store4_high_only_wrong`, `ord_alu_mem_high_only_wrong`,
  `ord_store_src_high_only_wrong`, `ord_movx_high_only_wrong`,
  `ord_shift_high_only_wrong`, `ord_setcc_high_only_wrong`,
  `ord_store4_cross_lo_wrong`, `ord_store4_cross_lo_only_wrong` (a store
  crossing `lo`), `ord_two_ranges`, `ord_first_range_only_wrong`,
  `ord_second_range_only_wrong` (both of two ranges),
  `br_mem_high_only_wrong`, `vstore_src_vol_wrong`,
  `vstore_src_vol_only_wrong`, `vstore_src_retaddr_only_wrong` (a source
  reaching a reserved byte; `vstore_src_slot_ok`); the accesses outside
  it are defined, each its one step with its effect (`OnlyStep`):
  `ord_load4_low_only_step`, `ord_store4_low_ok`, `ord_hi_byte_ok` (the
  byte at `hi`), `ord_operand_width_ok` (operands read at their own
  width, ending at `lo`), `ord_gap_only_step` (between two ranges),
  `lea_vol_addr_only_step` (an address computed, not accessed),
  `br_mem_true_only_step`, `br_mem_false_only_step` (with no range); a
  volatile access to it has its labelled step and no other:
  `vload4_high_ok`, `vstore4_high_ok`, `vload4_high_only_step`,
  `vstore4_high_only_step`, `vstore_dst_vol_only_step` (only the
  destination volatile); volatility and writability are independent:
  `vol_unmarked_only_step`, `vload_ro_marked_only_step`,
  `vstore_ro_marked_only_wrong`; and the environment may write and read
  it while it has control, which a resumed volatile load sees
  (`env_write_then_vload`, `env_write_read_not_envWrong`), while a
  response misreporting the byte it wrote has no step
  (`env_write_misread_no_step`);
* writable bytes (`writable`): `store_global_ok`, `store_declared_ok`,
  `store_stack_ok`, `store_heap_ok`; and not: `store_rodata_wrong`,
  `store_padding_wrong` (padding after a read-only object),
  `store_foreign_wrong` (mapped foreign bytes),
  `store_heap_over_rodata_wrong` (an allocation of the environment does
  not make the units' symbols writable);
* the boundary (`Step`): `inc_trace` (a call in, the body, the return
  out; the environment calls `inc` at its address), `callIn_wrong_width_envBad`,
  `callIn_unknown_envBad`, `callIn_object_addr_envBad` and
  `callIn_unknown_impossible` (a call in at an address where no function
  is defined is a violation after permitted operations),
  `envStep_output`, `envStep_alloc_heap`, `envStep_retaddr_envBad`,
  `envStep_needs_pending` (operations during a pending external call),
  `extRet_discarded`, `extRet_discarded_shape` (a discarded result keeps
  the call's width),
  `extRet_drops_stack_buffers`, `callIn_drops_stack_buffers` (the source
  forgets the environment's stack buffers where the units' frames go),
  `env_write_retaddr_envBad`, `env_write_readonly_envBad`,
  `env_write_retaddr_not_ok`, `env_alloc_unmapped_not_ok` (an
  allocation covers mapped bytes, and the environment may not map a
  function's address), `env_alloc_mapped_ok`, `env_scribble_alloc_kept`
  (a live allocation of the environment is not private to it),
  `retOut_heap` (the environment resumes with the live allocations), `callInt_fault` (a frame below the stack's
  lowest address faults), `edge_simultaneous` (block parameters are
  assigned simultaneously);
* stack buffers in a pending call's argument window (#645), from a
  synthetic wait state: the environment may announce one
  (`envStep_alloc_window`); a response with no operations may not change
  it unlisted while it is live (`env_scribble_window_kept`), and one whose
  `.free` ends it may (`env_scribble_window_freed`); the snapshot
  predicate admits a disagreement at an uncovered window byte
  (`snapAt_window_unannounced`) and not at a covered one
  (`snapAt_window_announced`); from a given state with three live
  buffers, a call in forgets only the one below its top
  (`callIn_reuse_drops`);
* the snapshot at a return to the environment (`SnapAt`), at bytes
  outside the argument windows (for the windows, see above), agrees with
  the memory outside the environment's stack (the free stack
  `[stackLo, sp)` and the pending calls' argument windows, outside the
  live allocations) and the reserved bytes outside a live allocation in
  an argument window: `snapAt_rejects_sp`, `snapAt_rejects_below_lo`; inside them
  it may disagree: `snapAt_free_any`, `snapAt_reserved_any`;
* the dynamic stack (docs/design/VLA.md section 4.5): a write and a read
  through a `dynAlloc`'s and an `alloca`'s result (`dynAlloc_write_read`,
  `alloca_write_read`), the rounding padding reserved
  (`dynAlloc_padding_wrong`), a second allocation after a release at the
  same address (`dynAlloc_second_instance`), and a second instance of one
  VLA site, re-entered by a loop's back edge (`dynAlloc_loop_site`); a
  release of a mark below the newest VLA ends it and the ones above, and
  keeps the older entries, an `alloca` among them (`release_middle_mark`);
  a release may change the reclaimed bytes (`release_reclaimed_any`); a
  release of
  a value that is no live mark (`release_nonmark_only_wrong`) and a
  hand-built release across an `alloca` (`release_across_alloca_only_wrong`)
  are undefined, while a stale register equal to a newer live mark
  releases that entry (`release_stale_equal_mark`); the size domain
  `16 + vlaBytes n ≤ addrBound`: `UINT64_MAX` (`dyn_max_only_wrong`) and
  `addrBound - 15` (`dyn_bound15_only_wrong`) are undefined, `addrBound -
  16` faults on the small stack (`dyn_bound16_only_fault`, the resource
  fault, not `.wrong`); the stack's own boundary, with the rounding and
  the outgoing area (`dyn_round_fits`, `dyn_one_more_fault`,
  `dyn_fits_exactly`, `dyn_out_round_fits`, `dyn_out_one_more_fault`,
  `dyn_out_fits_exactly`, with the outgoing area reserved and the block
  accessible, `dyn_out_access`); a zero size is one byte, for both
  allocations (`dyn_zero_one_byte`, `alloca_zero_write_read`), and two
  live blocks have distinct addresses (`alloca_two_distinct`); a size
  register shared with the destination or the mark is read first, and a
  destination shared with the mark ends with the address
  (`dynAlloc_size_shared`, `dynAlloc_dst_mark_shared`).
-/

namespace VerifiedCC.Backend.X64.Mx.SemTests

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (FMem)

def r (i : Nat) : VReg := ⟨i⟩

/-- A frame of 24 bytes: slot 0 (8 bytes) at `B - 16`; the return
address at `B - 8`, a spill slot at `B - 24`. -/
def fr : FrameLayout := { size := 24, outArea := 0, slotOff := fun s => if s = 0 then some 16 else none }

/-- The body of `inc`. -/
def incB : Block := { params := [], body := [.alu .add .b32 (r 1) (r 0) (.imm 1)], term := .ret (some (.b32, r 1)) }

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

/-- `inc(x) = x + 1`, at 32 bits. -/
def incF : Func :=
  { name := { name := "inc" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }], params := [(.b32, r 0)], entry := 0, blocks := [(0, incB)] }

/-- `deep()` calls `inc`; its frame is large. -/
def deepF : Func :=
  { name := { name := "deep" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [.call { name := "inc" } [⟨.b32, true, r 0, false⟩] none], term := .ret none })] }

/-- A read-only global `k` of 8 bytes. -/
def kG : Lc.Global := { name := { name := "k" }, size := 8, align := 8, readOnly := true, init := some #[] }

def U : Unit := { target := "x86_64-linux", globals := [kG], decls := [], funcs := [incF, deepF] }

/-- `deep`'s frame: `0x2F8` bytes, no slots. -/
def deepFr : FrameLayout := { size := 0x2F8, outArea := 0, slotOff := fun _ => none }

def FL : FlatLayout :=
  { symAddr := fun s => if s = ⟨none, "inc"⟩ then some 0x1000 else if s = ⟨none, "k"⟩ then some 0x2000 else none,
    frame := fun s => if s = ⟨none, "inc"⟩ then some fr else if s = ⟨none, "deep"⟩ then some deepFr else none,
    stackLo := 0x100, top := 0x400, vols := [] }

/-- The stack `[0x100, 0x400)` and the global `k` at `0x2000` are mapped. -/
def mem0 : FMem := fun x =>
  if 0x100 ≤ x ∧ x < 0x400 then some 0 else if 0x2000 ≤ x ∧ x < 0x2008 then some (BitVec.ofNat 8 (x - 0x1FF0))
  else none

def act0 (ρ : Regs) : Act := { unit := 0, fn := incF, base := 0x400, frame := fr, outSP := 0x400, regs := ρ, heap := [], sp := 0x400 - fr.size }

/-- A frame of `inc` with a 128-byte outgoing area below its slot and
return address, as emission's frames of a function that calls out: the
pending call's argument window `[0x360, 0x3E8)` leaves the return address
`0x3F8` reserved. -/
def frP : FrameLayout := { size := 0x98, outArea := 128, slotOff := fun s => if s = 0 then some 16 else none }

def actP (ρ : Regs) : Act := { act0 ρ with frame := frP, sp := 0x400 - frP.size }

def run (ρ : Regs) (i : Instr) : Res (Regs × FMem) :=
  exec [U] FL (act0 ρ).reserved (act0 ρ) mem0 i

def regAfter (ρ : Regs) (i : Instr) (x : VReg) : Option (BitVec 64) :=
  match run ρ i with
  | .ok (ρ', _) => some (ρ' x)
  | _ => none

def isWrong {α : Type} : Res α → Bool
  | .wrong => true
  | _ => false

def regs2 (a b : BitVec 64) : Regs := fun x => if x = r 0 then a else if x = r 1 then b else 0xAAAAAAAAAAAAAAAA

/-! ### Widths -/

theorem add32_zero_extends :
    regAfter (regs2 0xFFFFFFFF00000005 0xFFFFFFFFFFFFFFFF) (.alu .add .b32 (r 1) (r 0) (.imm 1)) (r 1) = some 6 := by
  decide

theorem mov8_zero_extends :
    regAfter (regs2 0x12F4 0xFFFFFFFFFFFFFFFF) (.mov .b8 (r 1) (.reg (r 0))) (r 1) = some 0xF4 := by
  decide

/-! ### Division -/

theorem div_zero_wrong : isWrong (run (regs2 7 0) (.div false .b32 (some (r 2)) none (r 0) (r 1))) = true := by
  decide

theorem sdiv_overflow_wrong :
    isWrong (run (regs2 0x80000000 0xFFFFFFFF) (.div true .b32 (some (r 2)) none (r 0) (r 1))) = true := by decide

theorem udiv_same_defined :
    regAfter (regs2 0x80000000 0xFFFFFFFF) (.div false .b32 (some (r 2)) none (r 0) (r 1)) (r 2) = some 0 := by
  decide

theorem sdiv_truncates :
    regAfter (regs2 0xFFFFFFF9 2) (.div true .b32 (some (r 2)) none (r 0) (r 1)) (r 2) = some 0xFFFFFFFD := by
  decide

theorem srem_sign :
    regAfter (regs2 0xFFFFFFF9 2) (.div true .b32 none (some (r 2)) (r 0) (r 1)) (r 2) = some 0xFFFFFFFF := by
  decide

/-! ### Shifts -/

theorem shl32_masks : regAfter (regs2 1 33) (.shift .shl .b32 (r 2) (r 0) (.reg (r 1))) (r 2) = some 2 := by
  decide

theorem shl64_masks : regAfter (regs2 1 65) (.shift .shl .b64 (r 2) (r 0) (.reg (r 1))) (r 2) = some 2 := by
  decide

theorem shl8_wide :
    regAfter (regs2 1 9) (.shift .shl .b8 (r 2) (r 0) (.reg (r 1))) (r 2) = some 0 := by decide

theorem sar_fills :
    regAfter (regs2 0x80000000 4) (.shift .sar .b32 (r 2) (r 0) (.reg (r 1))) (r 2) = some 0xF8000000 := by decide

/-! ### Comparisons -/

theorem setcc_signed :
    regAfter (regs2 0xFFFFFFFF 1) (.setcc .b32 .l (r 2) (r 0) (.reg (r 1))) (r 2) = some 1 := by decide

theorem setcc_unsigned :
    regAfter (regs2 0xFFFFFFFF 1) (.setcc .b32 .b (r 2) (r 0) (.reg (r 1))) (r 2) = some 0 := by decide

/-! ### Memory -/

def memAfter (ρ : Regs) (i : Instr) (x : Nat) : Option (Option (BitVec 8)) :=
  match run ρ i with
  | .ok (_, m) => some (m x)
  | _ => none

theorem store_slot_ok : memAfter (regs2 0x0102 0) (.store .b16 { base := .slot 0 } (.reg (r 0))) 0x3F1 = some (some 1) := by
  decide

theorem store_retaddr_wrong :
    isWrong (run (regs2 0 0) (.store .b8 { base := .slot 0, disp := 8 } (.imm 0))) = true := by decide

theorem store_spill_wrong :
    isWrong (run (regs2 0 0) (.store .b8 { base := .slot 0, disp := -1 } (.imm 0))) = true := by decide

theorem load_unmapped_wrong :
    isWrong (run (regs2 0x400 0) (.mov .b8 (r 1) (.mem { base := .reg (r 0) }))) = true := by decide

theorem store_readonly_wrong :
    isWrong (run (regs2 0 0) (.store .b8 { base := .sym { name := "k" }, disp := 7 } (.imm 0))) = true := by decide

/-! ### Writable bytes

A unit with the read-only `k` (8 bytes at `0x2000`), the writable `w` (4
bytes at `0x2010`) and the declared external `y` (4 bytes at `0x2020`),
over a memory that also maps the padding `[0x2008, 0x2010)` after `k`
and foreign bytes `[0x5000, 0x5010)`. A program store may write only the
stack, the units' objects that are not read-only, and the environment's
live allocations outside the units' symbols (`writable`). -/

def wG : Lc.Global := { name := { name := "w" }, size := 4, align := 4, readOnly := false, init := some #[] }
def yG : Lc.Global := { name := { name := "y" }, size := 4, align := 4, readOnly := false, init := none }

def UW : Unit := { target := "x86_64-linux", globals := [kG, wG, yG], decls := [], funcs := [incF] }

def FLW : FlatLayout :=
  { symAddr := fun s => if s = ⟨none, "k"⟩ then some 0x2000 else if s = ⟨none, "w"⟩ then some 0x2010
      else if s = ⟨none, "y"⟩ then some 0x2020 else none,
    frame := fun _ => none, stackLo := 0x100, top := 0x400, vols := [] }

def memW : FMem := fun x =>
  if (0x100 ≤ x ∧ x < 0x400) ∨ (0x2000 ≤ x ∧ x < 0x2030) ∨ (0x5000 ≤ x ∧ x < 0x5010) then some 0 else none

/-- A store of one byte at the address in `r 0`, by an activation with
live allocations `h`. -/
def storeAt (x : BitVec 64) (h : Flat.Heap) : Res (Regs × FMem) :=
  exec [UW] FLW (fun _ => false) { act0 (regs2 x 0) with heap := h } memW
    (.store .b8 { base := .reg (r 0) } (.imm 1))

theorem store_global_ok : isWrong (storeAt 0x2013 []) = false := by decide
theorem store_declared_ok : isWrong (storeAt 0x2020 []) = false := by decide
theorem store_stack_ok : isWrong (storeAt 0x200 []) = false := by decide
theorem store_rodata_wrong : isWrong (storeAt 0x2007 []) = true := by decide
/-- Padding after a read-only object is mapped but not writable. -/
theorem store_padding_wrong : isWrong (storeAt 0x2008 []) = true := by decide
/-- Foreign mapped bytes are not known to be writable ... -/
theorem store_foreign_wrong : isWrong (storeAt 0x5000 []) = true := by decide
/-- ... unless they are a live allocation of the environment ... -/
theorem store_heap_ok : isWrong (storeAt 0x5000 [(0x5000, 0x5010)]) = false := by decide
/-- ... which makes no symbol of the units writable. -/
theorem store_heap_over_rodata_wrong : isWrong (storeAt 0x2000 [(0x2000, 0x2010)]) = true := by decide

theorem load_le :
    regAfter (regs2 0 0) (.mov .b16 (r 1) (.mem { base := .sym { name := "k" }, disp := 1 })) (r 1) = some 0x1211 := by
  decide

theorem lea_slot : regAfter (regs2 0 0) (.lea (r 1) { base := .slot 0, disp := 2 }) (r 1) = some 0x3F2 := by decide

/-! ### Volatile accesses

`vexec` runs a volatile access as one access of its width (the load's
read of its address, the store's write of it), and on success labels
the step with it (`Step.vol`); a failed one goes wrong silently
(`Step.volWrong`); `exec` has no step for one. -/

/-- `mem0`, with slot 0's first bytes `0x12, 0x93`. -/
def memV : FMem := fun x => if x = 0x3F0 then some 0x12 else if x = 0x3F1 then some 0x93 else mem0 x

/-- `memV` with a hole at `0x3F1`, slot 0's second byte. -/
def memHole : FMem := fun x => if x = 0x3F1 then none else memV x

def vrunM (m : FMem) (ρ : Regs) (i : Instr) : Res (C.Event × Regs × FMem) :=
  vexec [U] FL (act0 ρ).reserved (act0 ρ).reserved (act0 ρ) m i

def vrun := vrunM memV

/-- The event of a volatile access (write, address, width, value), the
register `d`'s value and the memory's bytes at `x` and `x + 1` after it. -/
def volOf (r : Res (C.Event × Regs × FMem)) (d : VReg) (x : Nat) :
    Option ((Bool × Nat × Nat × Nat) × BitVec 64 × Option (BitVec 8) × Option (BitVec 8)) :=
  match r with
  | .ok (.vol wr p (.mk n v), ρ', m') => some ((wr, p, n, v.toNat), ρ' d, m' x, m' (x + 1))
  | _ => none

def volAfter (ρ : Regs) (i : Instr) (d : VReg) (x : Nat) :
    Option ((Bool × Nat × Nat × Nat) × BitVec 64 × Option (BitVec 8) × Option (BitVec 8)) :=
  volOf (vrun ρ i) d x

/-- A 16-bit volatile load of slot 0 reads the bytes `0x12, 0x93`
little-endian, zero-extends them over the destination's old bits (not
sign-extending the set top bit), and is labelled with the read. -/
theorem vload_event :
    volAfter (regs2 0 0xFFFFFFFFFFFFFFFF) (.vload .b16 (r 1) { base := .slot 0 }) (r 1) 0x3F0 =
      some ((false, 0x3F0, 16, 0x9312), 0x9312, some 0x12, some 0x93) := by
  decide

/-- An 8-bit volatile store of `0x12F4` to slot 0 writes the low byte
only (the next byte keeps `0x93`, the source register its value), and is
labelled with the write. -/
theorem vstore_event :
    volAfter (regs2 0x12F4 0) (.vstore .b8 { base := .slot 0 } (.reg (r 0))) (r 0) 0x3F0 =
      some ((true, 0x3F0, 8, 0xF4), 0x12F4, some 0xF4, some 0x93) := by
  decide

theorem vload_unmapped_wrong :
    isWrong (vrun (regs2 0x400 0) (.vload .b8 (r 1) { base := .reg (r 0) })) = true := by decide

/-- `vload_event`'s 16-bit load of slot 0 with its second byte unmapped
(its first mapped, neither reserved) ... -/
theorem vload_wide_unmapped_wrong :
    isWrong (vrunM memHole (regs2 0 0) (.vload .b16 (r 1) { base := .slot 0 })) = true := by decide

/-- ... and its first byte alone, mapped, is read. -/
theorem vload_narrow_mapped_ok :
    volOf (vrunM memHole (regs2 0 0xFFFFFFFFFFFFFFFF) (.vload .b8 (r 1) { base := .slot 0 })) (r 1) 0x3F0 =
      some ((false, 0x3F0, 8, 0x12), 0x12, some 0x12, none) := by decide

theorem vstore_readonly_wrong :
    isWrong (vrun (regs2 0 0) (.vstore .b8 { base := .sym { name := "k" } } (.imm 0))) = true := by decide

/-- A 16-bit store at `B - 9`: its first byte is slot 0's, its second the
return address's (reserved). -/
theorem vstore_wide_retaddr_wrong :
    isWrong (vrun (regs2 0 0) (.vstore .b16 { base := .slot 0, disp := 7 } (.imm 0))) = true := by decide

/-- A 16-bit store of the 16 bits at slot 0 (`0x12, 0x93`) to slot 0 + 1:
the source is read before the write, which overlaps it; one write event. -/
theorem vstore_mem_src :
    volAfter (regs2 0 0) (.vstore .b16 { base := .slot 0, disp := 1 } (.mem { base := .slot 0 })) (r 0) 0x3F1 =
      some ((true, 0x3F1, 16, 0x9312), 0, some 0x12, some 0x93) := by
  decide

/-- The same with the source's second byte unmapped (the destination,
slot 0 + 2, valid). -/
theorem vstore_mem_src_unmapped_wrong :
    isWrong (vrunM memHole (regs2 0 0) (.vstore .b16 { base := .slot 0, disp := 2 } (.mem { base := .slot 0 }))) =
      true := by decide

/-- A 16-bit load whose first byte is slot 0's and second the return
address's (mapped, reserved). -/
theorem vload_wide_retaddr_wrong :
    isWrong (vrun (regs2 0 0) (.vload .b16 (r 1) { base := .slot 0, disp := 7 })) = true := by decide

/-- A 16-bit store to slot 0 whose second byte is unmapped (writable
stack, not reserved). -/
theorem vstore_wide_unmapped_wrong :
    isWrong (vrunM memHole (regs2 0 0) (.vstore .b16 { base := .slot 0 } (.imm 0))) = true := by decide

/-- A 16-bit store at `0x1FFF`: its first byte a live allocation's
(writable), its second the read-only `k`'s (mapped). -/
theorem vstore_wide_readonly_wrong :
    isWrong (vexec [UW] FLW (fun _ => false) (fun _ => false) { act0 (regs2 0x1FFF 0) with heap := [(0x1FF0, 0x2000)] }
      (fun x => if 0x1FF0 ≤ x ∧ x < 0x2000 then some 0 else memW x)
      (.vstore .b16 { base := .reg (r 0) } (.imm 0))) = true := by decide

/-- ... and its first byte alone is written. -/
theorem vstore_narrow_heap_ok :
    volOf (vexec [UW] FLW (fun _ => false) (fun _ => false) { act0 (regs2 0x1FFF 0) with heap := [(0x1FF0, 0x2000)] }
      (fun x => if 0x1FF0 ≤ x ∧ x < 0x2000 then some 0 else memW x)
      (.vstore .b8 { base := .reg (r 0) } (.imm 0x5A))) (r 0) 0x1FFF =
      some ((true, 0x1FFF, 8, 0x5A), 0x1FFF, some 0x5A, some 0) := by decide

/-- An address that does not resolve (a symbol with no address) goes
wrong: a load's, a store's, a store's memory source's (its destination
valid). -/
theorem vol_unresolved_wrong :
    isWrong (vrun (regs2 0 0) (.vload .b8 (r 1) { base := .sym { name := "nosuch" } })) = true ∧
    isWrong (vrun (regs2 0 0) (.vstore .b8 { base := .sym { name := "nosuch" } } (.imm 0))) = true ∧
    isWrong (vrun (regs2 0 0) (.vstore .b8 { base := .slot 0 } (.mem { base := .sym { name := "nosuch" } }))) =
      true := by decide

/-- A function of the one instruction `i`, with slot 0 declared. -/
def oneF (i : Instr) : Func :=
  { name := { name := "one" }, sig := { params := [], ret := none },
    slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }], params := [], entry := 0,
    blocks := [(0, { params := [], body := [i], term := .ret none })] }

/-- A volatile access may name only declared slots (`Instr.slots`): its
address, and a store's memory source, each checked (slot 1 is not
declared). -/
theorem vol_slots_checked :
    (oneF (.vload .b8 (r 0) { base := .slot 1 })).check = false ∧
    (oneF (.vstore .b8 { base := .slot 1 } (.imm 0))).check = false ∧
    (oneF (.vstore .b8 { base := .slot 0 } (.mem { base := .slot 1 }))).check = false ∧
    (oneF (.vload .b8 (r 0) { base := .slot 0 })).check = true ∧
    (oneF (.vstore .b8 { base := .slot 0 } (.mem { base := .slot 0 }))).check = true := by
  decide

/-- A failed volatile access (`vexec` is `.wrong`) steps silently to
`.wrong` (`Step.volWrong`), a successful one with its event
(`Step.vol`); `exec` is stuck on volatile accesses, so neither is an
ordinary step. -/
theorem exec_vol_stuck :
    (match run (regs2 0 0) (.vload .b8 (r 1) { base := .slot 0 }) with | .stuck => true | _ => false) = true ∧
    (match run (regs2 0 0) (.vstore .b8 { base := .slot 0 } (.imm 0)) with | .stuck => true | _ => false) = true := by
  decide

/-! ### The boundary -/

def L := lts [U] FL (.windows FL)

theorem eq_wrong_of_isWrong {α : Type} {x : Res α} (h : isWrong x = true) : x = .wrong := by
  cases x <;> simp_all [isWrong]

/-- The volatile steps' labels (`Step.vol`, `Step.volWrong`): a successful access's step is labelled
with `vexec`'s event (`vload_event`, `vstore_event` give it), a failed
one's is silent, to `.wrong`. -/
def volStepOk (a : Act) (i : Instr) (m : FMem) : Prop :=
  match vexec [U] FL (accReserved FL a []) (ordReserved FL a []) a m i with
  | .ok (ev, ρ, m') => L.step (.run a [i] (.ret none) [] m) (some ev) (.run { a with regs := ρ } [] (.ret none) [] m')
  | .wrong => L.step (.run a [i] (.ret none) [] m) none .wrong
  | .stuck => True

theorem volStep (a : Act) (i : Instr) (m : FMem) : volStepOk a i m := by
  unfold volStepOk
  split
  · exact Step.vol ‹_›
  · exact Step.volWrong ‹_›
  · trivial

theorem vload_unmapped_step :
    L.step (.run (act0 (regs2 0 0)) [.vload .b16 (r 1) { base := .slot 0 }] (.ret none) [] memHole) none .wrong :=
  Step.volWrong (eq_wrong_of_isWrong (by decide))

theorem vstore_readonly_step :
    L.step (.run (act0 (regs2 0 0)) [.vstore .b8 { base := .sym { name := "k" } } (.imm 0)] (.ret none) [] memV)
      none .wrong :=
  Step.volWrong (eq_wrong_of_isWrong (by decide))

/-- Every step of a successful volatile access is labelled, and every
step of a failed one is silent, to `.wrong` (no other rule runs them). -/
theorem vload_ok_steps_labelled :
    ∀ ev s', L.step (.run (act0 (regs2 0 0)) [.vload .b16 (r 1) { base := .slot 0 }] (.ret none) [] memV) ev s' →
      ev.isSome := by
  intro ev s' h
  cases h <;> first | rfl | (rename_i h; cases h)

theorem vstore_ok_steps_labelled :
    ∀ ev s', L.step (.run (act0 (regs2 0 0)) [.vstore .b8 { base := .slot 0 } (.imm 1)] (.ret none) [] memV) ev s' →
      ev.isSome := by
  intro ev s' h
  cases h <;> first | rfl | (rename_i h; cases h)

theorem vload_wrong_steps_silent :
    ∀ ev s', L.step (.run (act0 (regs2 0 0)) [.vload .b16 (r 1) { base := .slot 0 }] (.ret none) [] memHole) ev s' →
      ev = none ∧ s' = .wrong := by
  intro ev s' h
  cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)

theorem vstore_wrong_steps_silent :
    ∀ ev s', L.step (.run (act0 (regs2 0 0)) [.vstore .b8 { base := .sym { name := "k" } } (.imm 0)] (.ret none) []
      memV) ev s' → ev = none ∧ s' = .wrong := by
  intro ev s' h
  cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)

/-- A callee (frame base `0x3D0`) below `act0`'s suspended frame: a
16-bit access at `0x3F7`, the caller's slot 0 then its return address,
is defined with no frame below ... -/
def callee (x : BitVec 64) : Act := { act0 (regs2 x 0) with base := 0x3D0, outSP := 0x3D0, sp := 0x3D0 - fr.size }

def callerStk : List Frame := [.internal (act0 (regs2 0 0)) none [] (.ret none)]

theorem vol_no_caller_ok :
    isWrong (vexec [U] FL (fun x => (callee 0x3F7).reserved x || stkReserved [] x)
      (fun x => (callee 0x3F7).reserved x || stkReserved [] x) (callee 0x3F7) memV
      (.vload .b16 (r 1) { base := .reg (r 0) })) = false ∧
    isWrong (vexec [U] FL (fun x => (callee 0x3F7).reserved x || stkReserved [] x)
      (fun x => (callee 0x3F7).reserved x || stkReserved [] x) (callee 0x3F7) memV
      (.vstore .b16 { base := .reg (r 0) } (.imm 0))) = false := by decide

/-- ... and goes wrong, silently, under the suspended caller, whose
return address is reserved (`stkReserved`). -/
theorem vload_caller_retaddr_step :
    L.step (.run (callee 0x3F7) [.vload .b16 (r 1) { base := .reg (r 0) }] (.ret none) callerStk memV) none .wrong :=
  Step.volWrong (eq_wrong_of_isWrong (by decide))

theorem vstore_caller_retaddr_step :
    L.step (.run (callee 0x3F7) [.vstore .b16 { base := .reg (r 0) } (.imm 0)] (.ret none) callerStk memV)
      none .wrong :=
  Step.volWrong (eq_wrong_of_isWrong (by decide))


theorem scr {Pv F : Nat → Prop} {m : FMem} : Flat.Scribble Pv F m m :=
  fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The registers of `inc` after the call in with argument 5. -/
def ρin : Regs := fun x => if x = r 0 then 5 else 0

/-- The environment calls `inc(5)`; it returns 6. -/
theorem inc_trace : ∃ m', Star L (init FL mem0) [.callIn 0x1000 [.mk 32 5] [] 0x100 0x400, .retOut (some (.mk 32 6)) mem0]
    (.wait [] m' 0x400 []) := by
  refine ⟨mem0, ?_⟩
  have h1 : L.step (init FL mem0) (some (.callIn 0x1000 [.mk 32 5] [] 0x100 0x400))
      (.run (enter 0 incF fr 0x400 0x400 ρin []) [.alu .add .b32 (r 1) (r 0) (.imm 1)] (.ret (some (.b32, r 1))) [] mem0) := by
    exact Step.callIn (u := 0) (fn := incF) (fr := fr) (b := incB) (sp' := 0x400)
      ⟨mem0, mem0, scr, .nil, scr⟩ rfl rfl rfl rfl (by unfold EnvSP; decide) (by decide) rfl
      (show ArgsIn _ _ _ from ⟨rfl, by decide, trivial⟩)
  have h2 : L.step (.run (enter 0 incF fr 0x400 0x400 ρin []) [.alu .add .b32 (r 1) (r 0) (.imm 1)] (.ret (some (.b32, r 1))) [] mem0) none
      (.run { enter 0 incF fr 0x400 0x400 ρin [] with regs := ρin.setW .b32 (r 1) 6 } [] (.ret (some (.b32, r 1))) []
        mem0) :=
    Step.exec (a := enter 0 incF fr 0x400 0x400 ρin []) rfl
  have h3 : L.step (.run { enter 0 incF fr 0x400 0x400 ρin [] with regs := ρin.setW .b32 (r 1) 6 } []
      (.ret (some (.b32, r 1))) [] mem0) (some (.retOut (some (.mk 32 6)) mem0)) (.wait [] mem0 0x400 []) :=
    Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun h => nomatch h) (fun x => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)
  exact .step h1 (.step h2 (.step h3 (.refl _)))

/-- A call in with a 64-bit argument for the 32-bit parameter does not
have the parameter's shape: it is no response at all, not even a
violation (`CallInShape`); one with an argument the environment did not
pass, of the parameter's shape, breaks the contract. -/
theorem callIn_wrong_width_impossible : ¬ L.step (init FL mem0) (some (.callIn 0x1000 [.mk 64 5] [] 0x100 0x400)) .envWrong := by
  intro h
  cases h with
  | envBad hw =>
    have : findByAddr [U] FL 0x1000 = some (0, incF) := rfl
    rcases hw.1 with hn | ⟨u, fn, hf, hv⟩ | ⟨u, fn, hf, -, hs⟩
    · cases hn.symm.trans rfl
    · rw [this] at hf; cases hf
      cases hv
    · rw [this] at hf; cases hf
      cases hs

theorem callIn_unread_envBad : L.step (init FL mem0) (some (.callIn 0x1000 [.unread false 32] [] 0x100 0x400)) .envWrong :=
  Step.envBad ⟨.inr (.inr ⟨0, incF, rfl, rfl, rfl⟩),
    Or.inr (Or.inr (Or.inr ⟨0, incF, mem0, rfl, ⟨mem0, mem0, scr, .nil, scr⟩, rfl⟩))⟩

/-- A call in at an address where no unit defines a function is a contract violation, after
permitted operations; with operations that are neither permitted nor
rejected (a read of `k`'s first byte, which holds `0x10`, not private to
the environment, seeing 0) the response is impossible: no violation (as
`Cfg.EnvWrong`). -/
theorem callIn_unknown_envBad : L.step (init FL mem0) (some (.callIn 0x3000 [] [] 0x100 0x400)) .envWrong :=
  Step.envBad ⟨.inl rfl, Or.inr (Or.inl ⟨mem0, ⟨mem0, mem0, scr, .nil, scr⟩, rfl⟩)⟩

theorem callIn_unknown_impossible :
    ¬ L.step (init FL mem0) (some (.callIn 0x3000 [] [.read 0x2000 0] 0x100 0x400)) .envWrong := by
  intro h
  cases h with
  | envBad hw =>
    have hk : (⟨none, "k"⟩, 8) ∈ symsOf [U] := by simp [symsOf, U, kG, Cfg.symOfRef]
    have hm : ∀ m₁, Flat.Scribble (FL.Private (symsOf [U]) []) ((EnvStack.windows FL).free [] FL.top []) mem0 m₁ →
        m₁ 0x2000 = some 0x10 :=
      fun m₁ he => ((he 0x2000).2 (by simp [FL, Flat.EnvFree, Flat.inWindows, pendSps]) (fun hp => hp.2.2.1 ⟨_, 8, 0x2000, hk, by simp [FL], by omega,
        by omega⟩)).trans (by simp [mem0])
    obtain ⟨-, ⟨mh, he, hb⟩ | ⟨m', ⟨mh, m₂, he, ho, -⟩, -⟩ | ⟨u, fn, m', hf, -⟩ | ⟨u, fn, m', hf, -⟩⟩ := hw
    · cases hb with
      | readBad h => rcases h with h | h
                     · simp [envReserved, stkReserved] at h
                     · rw [hm mh he] at h; cases h
      | read _ h => rw [hm mh he] at h; cases h
    · cases ho with
      | read _ h => rw [hm mh he] at h; cases h
    · cases hf
    · cases hf

/-- `vinc(int, ...)`, a variadic function of the units at `0x1100`
(varargs-defs 1a-ii), beside `inc`. -/
def vincF : Func := { incF with name := { name := "vinc" }, va := some (8, 48, 0) }

def UVa : Unit := { U with funcs := [incF, deepF, vincF] }

def FLVa : FlatLayout :=
  { FL with symAddr := fun s => if s = ⟨none, "vinc"⟩ then some 0x1100 else FL.symAddr s }

def LVa := lts [UVa] FLVa (.windows FLVa)

/-- **A call in to a variadic function is a contract violation**, after
permitted operations (`EnvWrong`'s variadic arm; the C semantics'
`CallInTarget`, which refuses a variadic definition): `vinc` at
`0x1100`, called in with the shape of its named parameter, and with a
64-bit argument for it, a shape no non-variadic function's parameter
check would let through (`CallInShape`'s variadic arm asks none). -/
theorem callIn_va_envBad : LVa.step (init FLVa mem0) (some (.callIn 0x1100 [.mk 32 5] [] 0x100 0x400)) .envWrong :=
  Step.envBad ⟨.inr (.inl ⟨0, vincF, rfl, rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨0, vincF, mem0, rfl, ⟨mem0, mem0, scr, .nil, scr⟩, rfl⟩))⟩

theorem callIn_va_wide_envBad : LVa.step (init FLVa mem0) (some (.callIn 0x1100 [.mk 64 5] [] 0x100 0x400)) .envWrong :=
  Step.envBad ⟨.inr (.inl ⟨0, vincF, rfl, rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨0, vincF, mem0, rfl, ⟨mem0, mem0, scr, .nil, scr⟩, rfl⟩))⟩

/-- With operations that are neither permitted nor rejected (a read of
`k`'s first byte, which holds `0x10`, seeing 0), a call in to `vinc` is
no violation: the response is impossible (as for an unknown address). -/
theorem callIn_va_impossible :
    ¬ LVa.step (init FLVa mem0) (some (.callIn 0x1100 [.mk 32 5] [.read 0x2000 0] 0x100 0x400)) .envWrong := by
  intro h
  cases h with
  | envBad hw =>
    have hk : (⟨none, "k"⟩, 8) ∈ symsOf [UVa] := by simp [symsOf, UVa, U, kG, Cfg.symOfRef]
    have hm : ∀ m₁, Flat.Scribble (FLVa.Private (symsOf [UVa]) []) ((EnvStack.windows FLVa).free [] FLVa.top []) mem0 m₁ →
        m₁ 0x2000 = some 0x10 :=
      fun m₁ he => ((he 0x2000).2 (by simp [FLVa, FL, Flat.EnvFree, Flat.inWindows, pendSps]) (fun hp => hp.2.2.1
        ⟨_, 8, 0x2000, hk, by simp [FLVa, FL], by omega, by omega⟩)).trans (by simp [mem0])
    obtain ⟨-, ⟨mh, he, hb⟩ | ⟨m', ⟨mh, m₂, he, ho, -⟩, -⟩ | ⟨u, fn, m', -, ⟨mh, m₂, he, ho, -⟩, -⟩ |
      ⟨u, fn, m', -, ⟨mh, m₂, he, ho, -⟩, -⟩⟩ := hw
    · cases hb with
      | readBad h => rcases h with h | h
                     · simp [envReserved, stkReserved] at h
                     · rw [hm mh he] at h; cases h
      | read _ h => rw [hm mh he] at h; cases h
    · cases ho with
      | read _ h => rw [hm mh he] at h; cases h
    · cases ho with
      | read _ h => rw [hm mh he] at h; cases h
    · cases ho with
      | read _ h => rw [hm mh he] at h; cases h

/-- `vinc` with a frame (`inc`'s), so that only its being variadic keeps
a call in from entering it or faulting in its prologue. -/
def FLVaF : FlatLayout :=
  { FLVa with frame := fun s => if s = ⟨none, "vinc"⟩ then some fr else FL.frame s }

def LVaF := lts [UVa] FLVaF (.windows FLVaF)

/-- `n` `int` arguments in registers `0..n-1`, each holding its index. -/
def intArgsN (n : Nat) : List Arg := (List.range n).map fun i => ⟨.b32, true, r i, false⟩

/-- A caller of `vinc` at frame base `0x400` with a 24-byte frame: its
aligned stack pointer `0x3E0` leaves `vinc`'s 24-byte frame far above
the guard `0x100`. -/
def vaCaller : Act :=
  { unit := 0, fn := deepF, base := 0x400, frame := fr, outSP := 0x400, regs := fun i => BitVec.ofNat 64 i.1, heap := [],
    sp := 0x400 - fr.size }

/-- **A variadic call whose overflow area exceeds the argument window
faults, with ample stack** (`callFault`'s second disjunct, as the flat
`FCallStep.fault`): `vinc(0, 1, ..., 22)`, 22 trailing INTEGER
arguments, five in the register save area and 17 in an overflow area
of 136 bytes, over `Flat.argWindow`'s 128; at 21 trailing ones the area
is exactly 128 bytes and neither disjunct holds. -/
theorem callInt_window_fault :
    LVaF.step (.run vaCaller [.call { name := "vinc" } (intArgsN 23) none] (.ret none) [] mem0) none .fault ∧
      FLVaF.stackLo + fr.size ≤ Flat.frameBase vaCaller.sp ∧
      ¬ (Flat.frameBase vaCaller.sp < FLVaF.stackLo + fr.size ∨
        Flat.argWindow < Cfg.avaSize vincF.va ((abiArgs vaCaller.regs (intArgsN 22)).drop vincF.params.length)) :=
  ⟨Step.callFault (u := 0) (fn := vincF) (fr := fr) rfl rfl (by decide) (Or.inr (by decide)), by decide, by decide⟩

/-- **A call in to a variadic function neither enters it nor faults**
(`callIn` and `callInFault` ask `fn.va = none`): with `vinc` given a
frame, a shape-correct call in with permitted operations has the
violation as its only outcome, at every stack pointer, `0x400`, which
leaves room for the frame, and `0x110`, which does not, among them; the
same calls to `inc` at those two enter it (`callIn_drops_stack_buffers`)
and fault (`callIn_inc_fault`). -/
theorem callIn_va_only_envBad (sp' : Nat) (s : State)
    (h : LVaF.step (init FLVaF mem0) (some (.callIn 0x1100 [.mk 32 5] [] 0x100 sp')) s) : s = .envWrong := by
  cases h with
  | callIn _ hf hva => rw [show findByAddr [UVa] FLVaF 0x1100 = some (0, vincF) from rfl] at hf; cases hf; cases hva
  | callInFault _ hf hva => rw [show findByAddr [UVa] FLVaF 0x1100 = some (0, vincF) from rfl] at hf; cases hf; cases hva
  | envBad => rfl

theorem callIn_va_framed_envBad : LVaF.step (init FLVaF mem0) (some (.callIn 0x1100 [.mk 32 5] [] 0x100 0x400)) .envWrong :=
  Step.envBad ⟨.inr (.inl ⟨0, vincF, rfl, rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨0, vincF, mem0, rfl, ⟨mem0, mem0, scr, .nil, scr⟩, rfl⟩))⟩

/-- The control: `inc(5)` called in at `0x110`, below `0x100` plus its
24-byte frame, faults in its prologue. -/
theorem callIn_inc_fault : L.step (init FL mem0) (some (.callIn 0x1000 [.mk 32 5] [] 0x100 0x110)) .fault :=
  Step.callInFault (u := 0) (fn := incF) (fr := fr) ⟨mem0, mem0, scr, .nil, scr⟩ rfl rfl rfl rfl
    (by unfold EnvSP; decide) (by decide)

/-- The state during an external call of `inc`'s activation, at its
stack pointer `0x368`, below its outgoing area's 128 bytes. -/
def pendSt : State := .wait [.pending (actP (regs2 0 0)) none [] (.ret none)] mem0 0x368 []

/-- The environment writing the return address of `inc` breaks the
contract. -/
theorem env_write_retaddr_envBad : L.step pendSt (some (.extRet none [.write 0x3F8 0])) .envWrong :=
  Step.envBad ⟨_, _, _, _, _, rfl, rfl, ⟨mem0, scr, .writeBad (Or.inl (by decide))⟩⟩

/-- The state during an external call of `int` result whose result the
caller discards (`some (.b32, false, none)`). -/
def pendDisc : State := .wait [.pending (actP (regs2 0 0)) (some (.b32, false, none)) [] (.ret none)] mem0 0x368 []

/-- At the return the source forgets the environment's buffers in the
stack below the resuming chain's top (`heapDrop`): the chain's frames
reuse those bytes (the buffer `[0x370, 0x380)` lies in the call's
argument window, above the wait bound `0x368`); an allocation outside
the stack is kept. The kept range is a check of the raw filter only:
it lies over the read-only global `k`, which no machine announcement
may cover (`Open.Ops.alloc`). -/
theorem extRet_drops_stack_buffers :
    L.step (.wait [.pending (actP (regs2 0 0)) none [] (.ret none)] mem0 0x368 [(0x370, 0x380), (0x2000, 0x2008)])
      (some (.extRet none []))
      (.run { actP (regs2 0 0) with regs := regs2 0 0, heap := [(0x2000, 0x2008)] } [] (.ret none) [] mem0) :=
  Step.extRet rfl ⟨mem0, mem0, scr, .nil, scr⟩ rfl

/-- A call in forgets the buffers its operations leave below the callee's
stack pointer `sp'` (`[0x380, 0x388)`, below `0x400`). -/
theorem callIn_drops_stack_buffers :
    L.step (init FL mem0) (some (.callIn 0x1000 [.mk 32 5] [.alloc 0x380 8] 0x100 0x400))
      (.run (enter 0 incF fr 0x400 0x400 ρin []) [.alu .add .b32 (r 1) (r 0) (.imm 1)] (.ret (some (.b32, r 1))) [] mem0) :=
  Step.callIn (u := 0) (fn := incF) (fr := fr) (b := incB) (sp' := 0x400)
    ⟨mem0, mem0, scr, .alloc (by decide) .nil, scr⟩ rfl rfl rfl rfl (by unfold EnvSP; decide) (by decide) rfl
    (show ArgsIn _ _ _ from ⟨rfl, by decide, trivial⟩)

/-- A discarded `int` result still has the call's width: a 32-bit result
returns without changing the caller's registers ... -/
theorem extRet_discarded :
    L.step pendDisc (some (.extRet (some (.mk 32 7)) []))
      (.run { actP (regs2 0 0) with regs := regs2 0 0, heap := Bridge.Flat.heapAfter [] [] } [] (.ret none) [] mem0) :=
  Step.extRet rfl ⟨mem0, mem0, scr, .nil, scr⟩ rfl

/-- ... while no result, or one of another width, is no response at all:
neither a step nor a violation (`resultFits`). -/
theorem extRet_discarded_shape (s : State) :
    ¬ L.step pendDisc (some (.extRet none [])) s ∧ ¬ L.step pendDisc (some (.extRet (some (.mk 64 7)) [])) s := by
  constructor <;> intro h <;> cases h with
  | extRet hf _ _ => cases hf
  | envBad hw =>
    obtain ⟨_, _, _, _, _, hstk, hf, _⟩ := hw
    cases hstk; cases hf

/-- The state during an external call of `double` result whose result
the caller discards (`some (.b64, true, none)`). -/
def pendSse : State := .wait [.pending (actP (regs2 0 0)) (some (.b64, true, none)) [] (.ret none)] mem0 0x368 []

/-- An SSE result of the call's width returns ... -/
theorem extRet_sse :
    L.step pendSse (some (.extRet (some (.sse 64 7)) []))
      (.run { actP (regs2 0 0) with regs := regs2 0 0, heap := Bridge.Flat.heapAfter [] [] } [] (.ret none) [] mem0) :=
  Step.extRet rfl ⟨mem0, mem0, scr, .nil, scr⟩ rfl

/-- ... and with operations that break the contract, it is a violation
(`EnvWrong.extRet`) ... -/
theorem extRet_sse_envBad : L.step pendSse (some (.extRet (some (.sse 64 7)) [.write 0x3F8 0])) .envWrong :=
  Step.envBad ⟨_, _, _, _, _, rfl, rfl, ⟨mem0, scr, .writeBad (Or.inl (by decide))⟩⟩

/-- `inc`'s registers after a kept `float` result `0x80000000` in `r 1`. -/
def regsK : Regs := (regs2 0 0).set (r 1) 0x80000000

/-- A kept `float` result (`some (.b32, true, some (r 1))`) ... -/
def pendSseK : State := .wait [.pending (actP (regs2 0 0)) (some (.b32, true, some (r 1))) [] (.ret none)] mem0 0x368 []

/-- ... puts the result's bits in the low 32 bits of its register, and
leaves the others' registers alone. -/
theorem extRet_sse_kept :
    L.step pendSseK (some (.extRet (some (.sse 32 0x80000000)) []))
      (.run { actP (regs2 0 0) with regs := regsK, heap := Bridge.Flat.heapAfter [] [] } [] (.ret none) [] mem0) ∧
    low .b32 (regsK (r 1)) = 0x80000000 ∧ regsK (r 0) = 0 :=
  ⟨Step.extRet rfl ⟨mem0, mem0, scr, .nil, scr⟩ ⟨_, rfl, fun x h => by cases h; rfl⟩, rfl, rfl⟩

/-- ... while an INTEGER result of the same width is no response at all,
even with operations that break the contract (`resultFits`). -/
theorem extRet_sse_shape (s : State) :
    ¬ L.step pendSse (some (.extRet (some (.mk 64 7)) [])) s ∧
      ¬ L.step pendSse (some (.extRet (some (.mk 64 7)) [.write 0x3F8 0])) s := by
  constructor <;> intro h <;> cases h with
  | extRet hf _ _ => cases hf
  | envBad hw =>
    obtain ⟨_, _, _, _, _, hstk, hf, _⟩ := hw
    cases hstk; cases hf

/-- `exit` carries the environment's operations: one that writes the
return address of `inc` breaks the contract, one with permitted
operations halts. -/
theorem exit_write_retaddr_envBad : L.step pendSt (some (.exit 0 [.write 0x3F8 0])) .envWrong :=
  Step.envBad ⟨mem0, scr, .writeBad (Or.inl (by decide))⟩

/-- The environment writing the read-only `k` breaks the contract (a
program store there is undefined, `store_readonly_wrong`). -/
theorem env_write_readonly_envBad : L.step (init FL mem0) (some (.exit 0 [.write 0x2000 0])) .envWrong :=
  Step.envBad ⟨mem0, scr, .writeBad (Or.inr (Or.inl (by decide)))⟩

theorem exit_halts : L.step pendSt (some (.exit 0 [])) .halted :=
  Step.exit ⟨mem0, mem0, scr, .nil, scr⟩

/-- Output and input do not touch memory. -/
theorem exit_output_halts : L.step pendSt (some (.exit 0 [.output 1 65, .input 0 10])) .halted :=
  Step.exit ⟨mem0, mem0, scr, .output (.input .nil), scr⟩

/-- During an external call the environment may make operations and keep
control (`envStep`): the call stays pending, with the allocations the
operations record ... -/
theorem envStep_output : L.step pendSt (some (.envStep [.output 1 65])) pendSt :=
  Step.envStep ⟨mem0, mem0, scr, .output .nil, scr⟩

theorem envStep_alloc_heap :
    L.step pendSt (some (.envStep [.alloc 0x2000 8]))
      (.wait [.pending (actP (regs2 0 0)) none [] (.ret none)] mem0 0x368 [(0x2000, 0x2008)]) :=
  Step.envStep ⟨mem0, mem0, scr, .alloc (by decide) .nil, scr⟩

/-- ... an impermissible operation there breaks the contract ... -/
theorem envStep_retaddr_envBad : L.step pendSt (some (.envStep [.write 0x3F8 0])) .envWrong :=
  Step.envBad ⟨_, _, _, _, _, rfl, ⟨mem0, scr, .writeBad (Or.inl (by decide))⟩⟩

/-- ... and without a pending external call there is no `envStep` (as
there is no `extRet`). -/
theorem envStep_needs_pending (s : State) : ¬ L.step (init FL mem0) (some (.envStep [])) s := by
  intro h
  cases h with
  | envBad hw => obtain ⟨_, _, _, _, _, h, _⟩ := hw; cases h

/-- The environment calls by address: at the address of the object `k`
no function is defined, a contract violation. -/
theorem callIn_object_addr_envBad : L.step (init FL mem0) (some (.callIn 0x2000 [] [] 0x100 0x400)) .envWrong :=
  Step.envBad ⟨.inl rfl, Or.inr (Or.inl ⟨mem0, ⟨mem0, mem0, scr, .nil, scr⟩, rfl⟩)⟩

/-- ... and has no accepted effect. -/
theorem env_write_retaddr_not_ok (m m' : FMem) :
    ¬ EnvResp [U] FL (.windows FL) [.pending (actP (regs2 0 0)) none [] (.ret none)] 0x368 m [] [.write 0x3F8 0] m' := by
  rintro ⟨_, _, _, h, _⟩
  cases h with
  | write hr _ _ _ => exact hr (by decide)

/-- The address of `inc` is no byte private to the environment. -/
theorem inc_not_private (h : Flat.Heap) : ¬ FL.Private (symsOf [U]) h 0x1000 := by
  intro hp
  refine hp.2.2.1 ⟨⟨none, "inc"⟩, 1, 0x1000, ?_, rfl, by decide, by decide⟩
  simp [symsOf, U, incF, deepF, kG, Cfg.symOfRef]

/-- An allocation over unmapped memory the environment may not map (here
the address of `inc`) is impossible (the environment maps memory before
using it): it is neither accepted ... -/
theorem env_alloc_unmapped_not_ok (m' : FMem) :
    ¬ EnvResp [U] FL (.windows FL) [] 0x400 mem0 [] [.alloc 0x1000 1] m' := by
  rintro ⟨mh, _, hm, h, _⟩
  cases h with
  | alloc ha _ =>
    have h1 := (ha 0 (by decide)).2
    have h2 : mh 0x1000 = mem0 0x1000 := (hm 0x1000).2 (by decide) (inc_not_private [])
    rw [h2] at h1
    exact absurd h1 (by decide)

/-- ... but over mapped memory it is (`Mx` does not protect the units'
memory from allocation: the flat semantics' violation is refinement's
freedom). -/
theorem env_alloc_mapped_ok : EnvResp [U] FL (.windows FL) [] 0x400 mem0 [] [.alloc 0x2000 8] mem0 :=
  ⟨mem0, mem0, scr, .alloc (by decide) .nil, scr⟩

/-- `mem0` with `[0x3000, 0x3010)` mapped (an allocation of the
environment), and with its first byte changed. -/
def memH : FMem := fun x => if 0x3000 ≤ x ∧ x < 0x3010 then some 0 else mem0 x
def memH' : FMem := fun x => if x = 0x3000 then some 1 else memH x

/-- The bytes of a live allocation of the environment are not private to
it: it changes them only by its listed writes. -/
theorem env_scribble_alloc_kept : ¬ EnvResp [U] FL (.windows FL) [] 0x400 memH [(0x3000, 0x3010)] [] memH' := by
  rintro ⟨m₁, m₂, h1, hops, h2⟩
  cases hops
  have hnp : ¬ FL.Private (symsOf [U]) [(0x3000, 0x3010)] 0x3000 :=
    fun hp => hp.2.2.2 ⟨_, List.mem_singleton_self _, by decide, by decide⟩
  have a1 := (h1 0x3000).2 (by decide) hnp
  have a2 := (h2 0x3000).2 (by decide) hnp
  rw [a1] at a2
  simp [memH', memH] at a2

/-- A return to the environment hands it the live allocations (here a
`return;` of `inc`, which returns `int`: any bits. In C such a
`return;` violates the constraint of 6.8.6.4p1; the IR's `ret none` is
also reaching the end of the body, C11 6.9.1p12). -/
theorem retOut_heap :
    L.step (.run { act0 (fun _ => 0) with heap := [(0x3000, 0x3010)] } [] (.ret none) [] mem0)
      (some (.retOut (some (.mk 32 7)) mem0)) (.wait [] mem0 0x400 [(0x3000, 0x3010)]) :=
  Step.retOutMissing (t := .cint) (y := 7) (fun _ _ _ _ _ h => nomatch h) rfl (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)

/-- The same with a value. -/
theorem retOut_value_heap :
    L.step (.run { act0 (fun _ => 0) with heap := [(0x3000, 0x3010)] } [] (.ret (some (.b32, r 1))) [] mem0)
      (some (.retOut (some (.mk 32 0)) mem0)) (.wait [] mem0 0x400 [(0x3000, 0x3010)]) :=
  Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun h => nomatch h) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)

/-- `inc` called in at `0x300` under the environment's free-stack bound
`0x400`. -/
def act300 : Act := { act0 (fun _ => 0) with base := 0x300, sp := 0x300 - fr.size }

/-- `mem0` with another byte at `0x350`: free stack under the bound
`0x400`, though above the call in's frame. -/
def snap350 : C.Snapshot := fun x => if x = 0x350 then some 9 else mem0 x

/-- `mem0` with another byte of the global `k`. -/
def snapK : C.Snapshot := fun x => if x = 0x2000 then some 9 else mem0 x

theorem snapAt_350 : SnapAt FL (.windows FL) [] 0x400 [] mem0 snap350 := by
  intro x _ hfs
  by_cases hx : x = 0x350
  · subst hx; exact absurd ⟨by decide, by decide⟩ hfs
  · simp [snap350, hx]

/-- **The snapshot is checked against the environment's free-stack
bound** (`outSP`), not the call in's stack pointer: both returns admit a
disagreement at `0x350`. -/
theorem retOut_bound_free :
    L.step (.run act300 [] (.ret (some (.b32, r 1))) [] mem0) (some (.retOut (some (.mk 32 0)) snap350))
        (.wait [] mem0 0x400 []) ∧
      L.step (.run act300 [] (.ret none) [] mem0) (some (.retOut (some (.mk 32 7)) snap350))
        (.wait [] mem0 0x400 []) :=
  ⟨Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun h => nomatch h) (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
      snapAt_350,
    Step.retOutMissing (t := .cint) (y := 7) (fun _ _ _ _ _ h => nomatch h) rfl
      (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) snapAt_350⟩

/-- ... and no return admits one at a global. -/
theorem retOut_global_kept (v : Option (Bits × VReg)) (r' : Option C.AbiVal) (s : State) :
    ¬ L.step (.run act300 [] (.ret v) [] mem0) (some (.retOut r' snapK)) s := by
  intro h
  cases h with
  | retOut _ _ hf hs =>
    have := hs 0x2000 rfl (by decide)
    rw [(hf 0x2000).2 (by decide)] at this; simp [snapK, mem0] at this
  | retOutMissing _ _ hf hs =>
    have := hs 0x2000 rfl (by decide)
    rw [(hf 0x2000).2 (by decide)] at this; simp [snapK, mem0] at this

/-- ... and never returns no value for a non-`void` function. -/
theorem retOut_missing_some (sn : C.Snapshot) (s : State) :
    ¬ L.step (.run (act0 (fun _ => 0)) [] (.ret none) [] mem0) (some (.retOut none sn)) s := by
  intro h
  cases h with
  | retOut _ hv _ _ => exact absurd (hv rfl) (by decide)

/-- `deep`'s frame of `0x2F8` bytes, below the aligned stack pointer
`0x3E0` of `inc`'s... here: called in at `0x400`, `deep` runs at
`0x108`; its call of `inc` needs 24 bytes below `0x100`: a fault. -/
def deepAct : Act :=
  { unit := 0, fn := deepF, base := 0x400, frame := deepFr, outSP := 0x400, regs := fun _ => 0, heap := [],
    sp := 0x400 - deepFr.size }

theorem callInt_fault :
    L.step (.run deepAct [.call { name := "inc" } [⟨.b32, true, r 0, false⟩] none] (.ret none) [] mem0) none .fault :=
  Step.callFault (u := 0) (fn := incF) (fr := fr) rfl rfl (by decide) (by decide)

/-- A function with a loop whose back edge swaps its two parameters. -/
def swapF : Func :=
  { name := { name := "swap" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .jmp ⟨1, [r 0, r 1]⟩ }),
      (1, { params := [r 0, r 1], body := [], term := .jmp ⟨1, [r 1, r 0]⟩ })] }

theorem edge_simultaneous :
    (takeEdge { unit := 0, fn := swapF, base := 0, frame := fr, outSP := 0, regs := regs2 3 4, heap := [], sp := 0 - fr.size }
      ⟨1, [r 1, r 0]⟩).map
      (fun (ρ, _) => (ρ (r 0), ρ (r 1))) = some (4, 3) := by decide

/-- The checker accepts these functions. -/
theorem U_ok : U.check = true := by
  simp only [Unit.check, Func.check, U, incF, deepF, incB, List.all_cons, List.all_nil]
  decide

/-! ### Stack buffers in a pending call's argument window (#645)

Checks on `Mx` for the stack-buffer boundary fixtures of
docs/design/CODE-MODELS.md, section 10. `pendSt` is a synthetic wait
state (`incB` makes no call out): an activation of `inc` with the frame
`frP` waits on a call out at its stack pointer `0x368`. That call's
argument window, `[0x360, 0x3E8)`, is the environment's while it waits.
The suspended frame's non-slot bytes outside the window stay reserved.
The 16-byte test buffer `[0x370, 0x380)` lies in the window. -/

/-- The pending frame of `pendSt`. -/
def pendFr : Frame := .pending (actP (regs2 0 0)) none [] (.ret none)

/-- The environment may announce the test buffer `[0x370, 0x380)` in
the window ... -/
theorem envStep_alloc_window :
    L.step pendSt (some (.envStep [.alloc 0x370 16])) (.wait [pendFr] mem0 0x368 [(0x370, 0x380)]) :=
  Step.envStep ⟨mem0, mem0, scr, .alloc (by decide) .nil, scr⟩

/-- `mem0` with the window's byte `0x370` changed. -/
def mem370 : FMem := fun x => if x = 0x370 then some 9 else mem0 x

theorem scribble_370 {Pv : Nat → Prop} {F : Nat → Prop} (hf : F 0x370) : Flat.Scribble Pv F mem0 mem370 := by
  intro x
  by_cases hx : x = 0x370
  · subst hx; exact ⟨fun _ => rfl, fun h => absurd hf h⟩
  · exact ⟨fun _ => by simp [mem370, hx], fun _ _ => by simp [mem370, hx]⟩

/-- ... and while it is live, a response with no operations cannot
change `0x370` unlisted: the free bytes leave out the live allocations
(#736 (a)) ... -/
theorem env_scribble_window_kept :
    ¬ EnvResp [U] FL (.windows FL) [pendFr] 0x368 mem0 [(0x370, 0x380)] [] mem370 := by
  rintro ⟨m₁, m₂, h1, hops, h2⟩
  cases hops
  have hnp : ¬ FL.Private (symsOf [U]) [(0x370, 0x380)] 0x370 :=
    fun hp => hp.2.2.2 ⟨_, List.mem_singleton_self _, by decide, by decide⟩
  have hnf : ¬ (EnvStack.windows FL).free [pendFr] 0x368 [(0x370, 0x380)] 0x370 := by decide
  have a1 := (h1 0x370).2 hnf hnp
  have a2 := (h2 0x370).2 hnf hnp
  rw [a1] at a2
  simp [mem370, mem0] at a2

/-- ... while a response whose `.free` ends it may change the byte after
the operations, as one may with nothing announced: the byte is free
again in the window. -/
theorem env_scribble_window_freed :
    EnvResp [U] FL (.windows FL) [pendFr] 0x368 mem0 [(0x370, 0x380)] [.free 0x370] mem370 ∧
      EnvResp [U] FL (.windows FL) [pendFr] 0x368 mem0 [] [] mem370 :=
  ⟨⟨mem0, mem0, scr, .free .nil, scribble_370 (by decide)⟩, ⟨mem0, mem0, scr, .nil, scribble_370 (by decide)⟩⟩

/-- `mem0` with another byte at the window's `0x370`. -/
def snap370 : C.Snapshot := fun x => if x = 0x370 then some 9 else mem0 x

/-- **The snapshot predicate depends on the allocations** (#736 (c)).
`Step.retOut` and `Step.retOutMissing` pass it the returning
activation's allocations (`a.heap`). Here it is checked directly, for a
return to the pending call with the bound `0x368`. A snapshot may
disagree with the memory at `0x370` when no allocation covers it, since
the window leaves that byte to the environment ... -/
theorem snapAt_window_unannounced : SnapAt FL (.windows FL) [pendFr] 0x368 [] mem0 snap370 := by
  intro x hr _
  by_cases hx : x = 0x370
  · subst hx; exact absurd hr (by decide)
  · simp [snap370, hx]

/-- ... and not when `[0x370, 0x380)` is live. -/
theorem snapAt_window_announced : ¬ SnapAt FL (.windows FL) [pendFr] 0x368 [(0x370, 0x380)] mem0 snap370 := by
  intro h
  have := h 0x370 (by decide) (by decide)
  simp [snap370, mem0] at this

/-- **A second call in over an earlier callback's bytes.** The starting
state is given, not reached: during `pendSt`'s call out the environment
has announced buffers at `[0x340, 0x348)` and `[0x350, 0x358)`, below
the wait bound, and one at `[0x370, 0x380)` in the window. A call in of
`inc` at `0x350`, below the call's aligned stack pointer `0x360`,
forgets the buffer below its own top (`heapDrop` over `[stackLo, 0x350)`),
where the callee's frame goes, and keeps the one that starts at that top
and the one in the window. A drop up to `0x360` or `0x368` would have
lost `[0x350, 0x358)` too. -/
theorem callIn_reuse_drops :
    L.step (.wait [pendFr] mem0 0x368 [(0x340, 0x348), (0x350, 0x358), (0x370, 0x380)])
      (some (.callIn 0x1000 [.mk 32 5] [] 0x100 0x350))
      (.run (enter 0 incF fr 0x350 0x368 ρin [(0x350, 0x358), (0x370, 0x380)]) [.alu .add .b32 (r 1) (r 0) (.imm 1)]
        (.ret (some (.b32, r 1))) [pendFr] mem0) :=
  Step.callIn (u := 0) (fn := incF) (fr := fr) (b := incB) (sp' := 0x350)
    ⟨mem0, mem0, scr, .nil, scr⟩ rfl rfl rfl rfl (by unfold EnvSP; decide) (by decide) rfl
    (show ArgsIn _ _ _ from ⟨rfl, by decide, trivial⟩)

/-! ### An indirect external call fits its declarations (`declFits`, lane E6) -/

/-- A unit declaring `int h(int)`. -/
def UH : Unit :=
  { target := "x86_64-linux", globals := [], decls := [⟨{ name := "h" }, { params := [.cint], ret := some .cint }, false⟩], funcs := [] }

/-- Through a pointer of `h`'s type the call fits, with the result taken
or discarded; through `long (*)(long)` it does not, so `callIndWrong`
applies (C17 6.5.2.2p9 with 6.2.7p2). A function the units do not
declare is not constrained. -/
theorem declFits_cases :
    declFits [UH] "h" [⟨.b32, true, r 0, false⟩] (some (.b32, false, r 1)) = true ∧
    declFits [UH] "h" [⟨.b32, true, r 0, false⟩] (some (.b32, false, none)) = true ∧
    declFits [UH] "h" [⟨.b32, true, r 0, false⟩] none = false ∧
    declFits [UH] "h" [⟨.b64, true, r 0, false⟩] (some (.b32, false, r 1)) = false ∧
    declFits [UH] "h" [⟨.b32, true, r 0, false⟩] (some (.b64, false, r 1)) = false ∧
    declFits [UH] "g" [⟨.b64, true, r 0, false⟩] none = true := by
  decide

/-- A unit declaring `double hd(double)`. -/
def UHD : Unit :=
  { target := "x86_64-linux", globals := [], decls := [⟨{ name := "hd" }, { params := [.flt .f64], ret := some (.flt .f64) }, false⟩],
    funcs := [] }

/-- Classes are compared as well as widths: against `double hd(double)`
an SSE argument and result fit, taken or discarded; a 64-bit INTEGER
argument, or a 64-bit INTEGER result, taken or discarded, does not; and
against `int h(int)` a 32-bit SSE argument or result does not. -/
theorem declFits_classes :
    declFits [UHD] "hd" [⟨.b64, false, r 0, true⟩] (some (.b64, true, r 1)) = true ∧
    declFits [UHD] "hd" [⟨.b64, false, r 0, true⟩] (some (.b64, true, none)) = true ∧
    declFits [UHD] "hd" [⟨.b64, false, r 0, false⟩] (some (.b64, true, r 1)) = false ∧
    declFits [UHD] "hd" [⟨.b64, true, r 0, false⟩] (some (.b64, true, r 1)) = false ∧
    declFits [UHD] "hd" [⟨.b64, true, r 0, true⟩] (some (.b64, true, r 1)) = true ∧
    declFits [UHD] "hd" [⟨.b64, false, r 0, true⟩] (some (.b64, false, r 1)) = false ∧
    declFits [UHD] "hd" [⟨.b64, false, r 0, true⟩] (some (.b64, false, none)) = false ∧
    declFits [UH] "h" [⟨.b32, true, r 0, true⟩] (some (.b32, false, r 1)) = false ∧
    declFits [UH] "h" [⟨.b32, true, r 0, false⟩] (some (.b32, true, none)) = false := by
  decide

/-- A unit declaring `int h(int, ...)` (issue #687). -/
def UHV : Unit :=
  { target := "x86_64-linux", globals := [], decls := [⟨{ name := "h" }, { params := [.cint], ret := some .cint }, true⟩], funcs := [] }

/-- Against a variadic declaration a call fits when its arguments start
with the declared parameters' widths and its result has the result's
width; a call missing the fixed argument, with a wrong fixed width or a
wrong result width does not; and every unit's declaration is checked
(`UH`, the non-variadic `int h(int)`, refuses the two-argument call). -/
theorem declFits_variadic :
    declFits [UHV] "h" [⟨.b32, true, r 0, false⟩, ⟨.b64, true, r 0, false⟩] (some (.b32, false, r 1)) = true ∧
    declFits [UHV] "h" [⟨.b32, true, r 0, false⟩] (some (.b32, false, r 1)) = true ∧
    declFits [UHV] "h" [] (some (.b32, false, r 1)) = false ∧
    declFits [UHV] "h" [⟨.b64, true, r 0, false⟩, ⟨.b32, true, r 0, false⟩] (some (.b32, false, r 1)) = false ∧
    declFits [UHV] "h" [⟨.b32, true, r 0, false⟩, ⟨.b64, true, r 0, false⟩] (some (.b64, false, r 1)) = false ∧
    declFits [UHV, UHV] "h" [⟨.b32, true, r 0, false⟩, ⟨.b64, true, r 0, false⟩] (some (.b32, false, r 1)) = true ∧
    declFits [UHV, UH] "h" [⟨.b32, true, r 0, false⟩, ⟨.b64, true, r 0, false⟩] (some (.b32, false, r 1)) = false := by
  decide

/-- A unit declaring `int hf(float, ...)`. -/
def UHF : Unit :=
  { target := "x86_64-linux", globals := [], decls := [⟨{ name := "hf" }, { params := [.flt .f32], ret := some .cint }, true⟩],
    funcs := [] }

/-- Against a variadic declaration the fixed arguments' classes are
compared too: `hf(x, d)` with a `float` `x` and a trailing `double` fits;
the same call with `x` an INTEGER of its width does not; the trailing
argument's class is not constrained. -/
theorem declFits_variadic_classes :
    declFits [UHF] "hf" [⟨.b32, false, r 0, true⟩, ⟨.b64, false, r 0, true⟩] (some (.b32, false, r 1)) = true ∧
    declFits [UHF] "hf" [⟨.b32, false, r 0, false⟩, ⟨.b64, false, r 0, true⟩] (some (.b32, false, r 1)) = false ∧
    declFits [UHF] "hf" [⟨.b32, false, r 0, true⟩, ⟨.b64, false, r 0, false⟩] (some (.b32, false, r 1)) = true := by
  decide

/-- A unit declaring `int h2(int, long, ...)`: both fixed widths are
checked, the second too. -/
def UHV2 : Unit :=
  { target := "x86_64-linux", globals := [], decls := [⟨{ name := "h2" }, { params := [.cint, .int .b64 true], ret := some .cint }, true⟩],
    funcs := [] }

theorem declFits_variadic_two :
    declFits [UHV2] "h2" [⟨.b32, true, r 0, false⟩, ⟨.b64, true, r 0, false⟩, ⟨.b32, true, r 0, false⟩] (some (.b32, false, r 1)) = true ∧
    declFits [UHV2] "h2" [⟨.b32, true, r 0, false⟩, ⟨.b32, true, r 0, false⟩, ⟨.b32, true, r 0, false⟩] (some (.b32, false, r 1)) = false ∧
    declFits [UHV2] "h2" [⟨.b32, true, r 0, false⟩] (some (.b32, false, r 1)) = false := by
  decide

/-! ### `trap` (milestone 4, `__builtin_trap()`) -/

/-- The terminator `trap` steps to `trapped`, the LTS's trap, which is not
final. -/
theorem mx_trap {P : List Mx.Unit} {FL : FlatLayout} {a : Act} {stk : List Frame} {m : FMem} :
    (Mx.lts P FL (.windows FL)).step (.run a [] .trap stk m) none .trapped ∧ (Mx.lts P FL (.windows FL)).trap .trapped ∧
      ¬ (Mx.lts P FL (.windows FL)).final .trapped :=
  ⟨.trap, trivial, fun h => h⟩


/-! ### The snapshot at a return (`SnapAt`, #36's snapshot part) -/

/-- A disagreement exactly at `sp`, outside the reserved bytes and the
argument windows, is no snapshot: the free stack is `[stackLo, sp)`. -/
theorem snapAt_rejects_sp (FL : FlatLayout) (stk : List Frame) (sp : Nat) (h : Flat.Heap) (m : FMem) (s : C.Snapshot)
    (hr : stkReserved stk sp = false) (hw : Flat.inWindows FL.top (pendSps stk) sp = false) (hne : s sp ≠ m sp) :
    ¬ SnapAt FL (.windows FL) stk sp h m s :=
  fun hs => hne (hs sp (by simp [hr]) (by simp [Flat.EnvFree, hw]))

/-- Nor is one at a byte below the stack's low end (not free stack,
though below `sp`). -/
theorem snapAt_rejects_below_lo (FL : FlatLayout) (stk : List Frame) (sp x : Nat) (h : Flat.Heap) (m : FMem) (s : C.Snapshot)
    (hx : x < FL.stackLo) (hr : stkReserved stk x = false) (hw : Flat.inWindows FL.top (pendSps stk) x = false)
    (hne : s x ≠ m x) : ¬ SnapAt FL (.windows FL) stk sp h m s :=
  fun hs => hne (hs x (by simp [hr]) (by simp [Flat.EnvFree, hw]; omega))

/-- A disagreement just below `sp`, in the free stack outside the live
allocations, is allowed. -/
theorem snapAt_free_any (FL : FlatLayout) (stk : List Frame) (sp : Nat) (h : Flat.Heap) (m : FMem) (v : Option (BitVec 8))
    (hlo : FL.stackLo < sp) (hh : Flat.inHeap h (sp - 1) = false) :
    SnapAt FL (.windows FL) stk sp h m (fun y => if y = sp - 1 then v else m y) := by
  intro x _ hfs
  by_cases hx : x = sp - 1
  · subst hx
    exact absurd (⟨.inl (show Flat.below _ _ _ from ⟨by omega, by omega⟩), hh⟩ :
      Flat.EnvFree FL.stackLo FL.top sp (pendSps stk) h (sp - 1)) hfs
  · simp [hx]

/-- So is one at a reserved byte of a suspended frame, outside the
argument windows. -/
theorem snapAt_reserved_any (FL : FlatLayout) (stk : List Frame) (sp x₀ : Nat) (h : Flat.Heap) (m : FMem) (v : Option (BitVec 8))
    (hx : stkReserved stk x₀ = true) (hw : Flat.inWindows FL.top (pendSps stk) x₀ = false) :
    SnapAt FL (.windows FL) stk sp h m (fun y => if y = x₀ then v else m y) := by
  intro x hr _
  by_cases h : x = x₀
  · subst h; simp [hx, hw] at hr
  · simp [h]

/-! ### Ordinary accesses to volatile bytes (`ordReserved`)

The writable `v` (8 bytes at `0x2000`), just past it the writable `u` (4
bytes at `0x2008`), and the read-only `ro` (4 bytes at `0x2010`), under
the layouts: `FLV`, whose volatile ranges (`FlatLayout.vols`) make `v`'s
upper half `[0x2004, 0x2008)` volatile; `FLV2`, which also makes `u`'s
upper half `[0x200A, 0x200C)` volatile (a second, disjoint range, with
the mapped gap `[0x2008, 0x200A)` between them); `FLVR`, which makes
`ro` volatile; and `FLV0`, the same with none. An ordinary access
(`exec` under `ordReserved`, as `Step.exec` runs it; a branch's memory
operand, `Step.br`; a `vstore`'s memory source, `Step.vol`) may not touch
a volatile byte; a volatile access (a `vload`'s read, a `vstore`'s write
of its destination: `vexec`'s own access, under `accReserved`) may, and
is checked for everything else as before. Each wrong case below is
defined under `FLV0` and has the silent step to `.wrong` and no other
(`OnlyWrong`); each defined one has its step and no other, with its
effect checked (`OnlyStep`). -/

def vG : Lc.Global := { name := { name := "v" }, size := 8, align := 8, readOnly := false, init := some #[] }
def uG : Lc.Global := { name := { name := "u" }, size := 4, align := 4, readOnly := false, init := some #[] }
def roG : Lc.Global := { name := { name := "ro" }, size := 4, align := 4, readOnly := true, init := some #[] }

def UV : Unit := { target := "x86_64-linux", globals := [vG, uG, roG], decls := [], funcs := [incF] }

def FLV0 : FlatLayout := { FL with symAddr := fun s => if s = ⟨none, "inc"⟩ then some 0x1000 else if s = ⟨none, "v"⟩ then some 0x2000 else if s = ⟨none, "u"⟩ then some 0x2008 else if s = ⟨none, "ro"⟩ then some 0x2010 else none }

def FLV : FlatLayout := { FLV0 with vols := [(0x2004, 0x2008)] }

def FLV2 : FlatLayout := { FLV0 with vols := [(0x2004, 0x2008), (0x200A, 0x200C)] }

def FLVR : FlatLayout := { FLV0 with vols := [(0x2010, 0x2014)] }

/-- `mem0` (`v`'s bytes `0x10, ..., 0x17`), with `u`'s bytes mapped,
`0x55`, and `ro`'s, `0x66`. -/
def memVol : FMem := fun x =>
  if 0x2008 ≤ x ∧ x < 0x200C then some 0x55 else if 0x2010 ≤ x ∧ x < 0x2014 then some 0x66 else mem0 x

def ordRunAt (L : FlatLayout) (ρ : Regs) (i : Instr) : Res (Regs × FMem) :=
  exec [UV] L (ordReserved L (act0 ρ) []) (act0 ρ) memVol i

def ordRun (L : FlatLayout) (i : Instr) : Res (Regs × FMem) := ordRunAt L (regs2 0 0) i

def volRun (L : FlatLayout) (i : Instr) : Res (C.Event × Regs × FMem) :=
  vexec [UV] L (accReserved L (act0 (regs2 0 0)) []) (ordReserved L (act0 (regs2 0 0)) []) (act0 (regs2 0 0)) memVol i

def isOk {α : Type} : Res α → Bool
  | .ok _ => true
  | _ => false

/-- The register `x` after `ordRunAt`. -/
def ordReg (L : FlatLayout) (ρ : Regs) (i : Instr) (x : VReg) : Option (BitVec 64) :=
  match ordRunAt L ρ i with
  | .ok (ρ', _) => some (ρ' x)
  | _ => none

def LV := lts [UV] FLV (.windows FLV)
def LV0 := lts [UV] FLV0 (.windows FLV0)
def LV2 := lts [UV] FLV2 (.windows FLV2)
def LVR := lts [UV] FLVR (.windows FLVR)

/-- `act0` about to run the one instruction `i`. -/
def stV (i : Instr) : State := .run (act0 (regs2 0 0)) [i] (.ret none) [] memVol

def vAt (d : Int) : Addr := { base := .sym { name := "v" }, disp := d }
def uAt (d : Int) : Addr := { base := .sym { name := "u" }, disp := d }
def roAt : Addr := { base := .sym { name := "ro" } }

/-- The register `x`, the byte at `p` and the terminator of a running state. -/
def regOf (s : State) (x : VReg) : Option (BitVec 64) :=
  match s with | .run a _ _ _ _ => some (a.regs x) | _ => none
def memOf (s : State) (p : Nat) : Option (BitVec 8) :=
  match s with | .run _ _ _ _ m => m p | _ => none
def termOf : State → Option Term
  | .run _ _ t _ _ => some t
  | _ => none

/-- `s` steps silently to `.wrong`, and has no other step. -/
def OnlyWrong (L : LTS State C.Event) (s : State) : Prop :=
  L.step s none .wrong ∧ ∀ l s', L.step s l s' → l = none ∧ s' = .wrong

/-- `s` has a step labelled `l`, not to `.wrong`, to a state with `Q`,
and every step of `s` is that one. -/
def OnlyStep (L : LTS State C.Event) (s : State) (l : Option C.Event) (Q : State → Prop) : Prop :=
  ∃ s', L.step s l s' ∧ s' ≠ .wrong ∧ Q s' ∧ ∀ l' s'', L.step s l' s'' → l' = l ∧ s'' = s'

/-- The 4-byte load of `v`'s lower half, outside the volatile range,
is defined, reading `0x10, ..., 0x13`, and `Step.exec` is its only
step ... -/
theorem ord_load4_low_only_step :
    OnlyStep LV (stV (.mov .b32 (r 1) (.mem (vAt 0)))) none (fun s => regOf s (r 1) = some 0x13121110) :=
  ⟨_, Step.exec rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩

/-- ... but the same load widened to 8 bytes reaches the volatile upper
half; with no volatile range it is defined. -/
theorem ord_load8_low_wrong :
    isWrong (ordRun FLV (.mov .b64 (r 1) (.mem (vAt 0)))) = true ∧
      isOk (ordRun FLV0 (.mov .b64 (r 1) (.mem (vAt 0)))) = true := by decide
theorem ord_load8_low_only_wrong : OnlyWrong LV (stV (.mov .b64 (r 1) (.mem (vAt 0)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩

/-- Every ordinary access to the upper half goes wrong, and is defined
with no volatile range: a one-byte load at `lo` itself, a 4-byte load
and store, and a memory operand of every instruction that takes one (an
ALU operation's, a store's source, an extension's, a shift count's, a
comparison's). -/
def highInstrs : List Instr :=
  [.mov .b8 (r 1) (.mem (vAt 4)), .mov .b32 (r 1) (.mem (vAt 4)), .store .b32 (vAt 4) (.imm 7),
    .alu .add .b32 (r 1) (r 0) (.mem (vAt 4)), .store .b32 (uAt 0) (.mem (vAt 4)),
    .movx .zero .b16 (r 1) (.mem (vAt 4)), .movx .sign .b8 (r 1) (.mem (vAt 4)),
    .shift .shl .b32 (r 1) (r 0) (.mem (vAt 4)), .setcc .b32 .e (r 1) (r 0) (.mem (vAt 4))]

theorem ord_high_wrong :
    highInstrs.all (fun i => isWrong (ordRun FLV i) && isOk (ordRun FLV0 i)) = true := by decide

theorem ord_load1_lo_only_wrong : OnlyWrong LV (stV (.mov .b8 (r 1) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_load4_high_only_wrong : OnlyWrong LV (stV (.mov .b32 (r 1) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_store4_high_only_wrong : OnlyWrong LV (stV (.store .b32 (vAt 4) (.imm 7))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_alu_mem_high_only_wrong : OnlyWrong LV (stV (.alu .add .b32 (r 1) (r 0) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_store_src_high_only_wrong : OnlyWrong LV (stV (.store .b32 (uAt 0) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_movx_high_only_wrong : OnlyWrong LV (stV (.movx .zero .b16 (r 1) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_shift_high_only_wrong : OnlyWrong LV (stV (.shift .shl .b32 (r 1) (r 0) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_setcc_high_only_wrong : OnlyWrong LV (stV (.setcc .b32 .e (r 1) (r 0) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩

/-- An operand is read at its own width, which can differ from the
result's: a shift's one-byte count at `v + 3` (`0x13`, masked to 19) and
a 16-bit extension's operand at `v + 2` (`0x12, 0x13`) end at `lo`, so
they are defined under `FLV`, with their results. -/
theorem ord_operand_width_ok :
    ordReg FLV (regs2 1 0) (.shift .shl .b32 (r 1) (r 0) (.mem (vAt 3))) (r 1) = some 0x80000 ∧
      ordReg FLV (regs2 0 0) (.movx .zero .b16 (r 1) (.mem (vAt 2))) (r 1) = some 0x1312 ∧
      ordReg FLV (regs2 0 0) (.movx .sign .b16 (r 1) (.mem (vAt 2))) (r 1) = some 0x1312 := by decide

/-- The range's boundaries: a store from below `lo` that crosses it
(`[0x2002, 0x2006)`) goes wrong (defined with no volatile range), while
the byte at `hi` (`u`'s first, `0x2008`) is not volatile: an ordinary
load and store of it are defined. The ordinary store of the lower half
is defined too. -/
theorem ord_store4_cross_lo_wrong :
    isWrong (ordRun FLV (.store .b32 (vAt 2) (.imm 7))) = true ∧ isOk (ordRun FLV0 (.store .b32 (vAt 2) (.imm 7))) = true := by
  decide
theorem ord_store4_cross_lo_only_wrong : OnlyWrong LV (stV (.store .b32 (vAt 2) (.imm 7))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_hi_byte_ok :
    ordReg FLV (regs2 0 0) (.mov .b8 (r 1) (.mem (uAt 0))) (r 1) = some 0x55 ∧
      isOk (ordRun FLV (.store .b8 (uAt 0) (.imm 7))) = true := by decide
theorem ord_store4_low_ok : isOk (ordRun FLV (.store .b32 (vAt 0) (.imm 7))) = true := by decide

/-- Under `FLV2` both ranges are checked: a one-byte load at the first's
`lo` (`0x2004`) and at the second's (`0x200A`) go wrong (the latter is
defined under `FLV`, which lacks the range), while one in the gap,
`0x2009`, is defined, reading `0x55`. -/
theorem ord_two_ranges :
    isWrong (ordRun FLV2 (.mov .b8 (r 1) (.mem (vAt 4)))) = true ∧
      isWrong (ordRun FLV2 (.mov .b8 (r 1) (.mem (uAt 2)))) = true ∧
      isOk (ordRun FLV (.mov .b8 (r 1) (.mem (uAt 2)))) = true := by decide
theorem ord_first_range_only_wrong : OnlyWrong LV2 (stV (.mov .b8 (r 1) (.mem (vAt 4)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_second_range_only_wrong : OnlyWrong LV2 (stV (.mov .b8 (r 1) (.mem (uAt 2)))) :=
  ⟨Step.execWrong rfl (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem ord_gap_only_step : OnlyStep LV2 (stV (.mov .b8 (r 1) (.mem (uAt 1)))) none (fun s => regOf s (r 1) = some 0x55) :=
  ⟨_, Step.exec rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩

/-- Computing a volatile byte's address is no access: `lea` of `v + 4`
is defined under `FLV`, with the address. -/
theorem lea_vol_addr_only_step : OnlyStep LV (stV (.lea (r 1) (vAt 4))) none (fun s => regOf s (r 1) = some 0x2004) :=
  ⟨_, Step.exec rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩

/-- A branch's memory operand is an ordinary read. `brF`'s block 0
branches on `r 0 = [v + 4]`, to block 1 (a trap) if equal, else to block
2 (a return). Comparing with `v`'s upper half goes wrong
(`Step.brWrong`), while with no volatile range it takes either edge
(`Step.br`, and nothing else): the true one when `r 0` holds
`0x17161514`, the false one when it holds `0`. -/
def brF : Func :=
  { name := { name := "brf" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .br .b32 .e (r 0) (.mem (vAt 4)) ⟨1, []⟩ ⟨2, []⟩ }),
      (1, { params := [], body := [], term := .trap }), (2, { params := [], body := [], term := .ret none })] }

def brAct (x : BitVec 64) : Act := { act0 (regs2 x 0) with fn := brF }

def brV (x : BitVec 64) : State := .run (brAct x) [] (.br .b32 .e (r 0) (.mem (vAt 4)) ⟨1, []⟩ ⟨2, []⟩) [] memVol

theorem br_mem_high_only_wrong : OnlyWrong LV (brV 0) := by
  refine ⟨Step.brWrong rfl, fun l s h => ?_⟩
  cases h with
  | br h _ => cases h
  | brWrong => exact ⟨rfl, rfl⟩
theorem br_mem_true_only_step : OnlyStep LV0 (brV 0x17161514) none (fun s => termOf s = some .trap) := by
  refine ⟨_, Step.br rfl rfl, nofun, rfl, fun l s h => ?_⟩
  cases h with
  | br h1 h2 => cases h1; cases h2; exact ⟨rfl, rfl⟩
  | brWrong h => cases h
theorem br_mem_false_only_step : OnlyStep LV0 (brV 0) none (fun s => termOf s = some (.ret none)) := by
  refine ⟨_, Step.br rfl rfl, nofun, rfl, fun l s h => ?_⟩
  cases h with
  | br h1 h2 => cases h1; cases h2; exact ⟨rfl, rfl⟩
  | brWrong h => cases h

/-- The volatile load and store of the upper half are defined, with
their events, and their only step is `Step.vol`'s, labelled with it,
with the value loaded or the bytes stored. -/
theorem vload4_high_ok :
    volOf (volRun FLV (.vload .b32 (r 1) (vAt 4))) (r 1) 0x2004 =
      some ((false, 0x2004, 32, 0x17161514), 0x17161514, some 0x14, some 0x15) := by decide
theorem vstore4_high_ok :
    volOf (volRun FLV (.vstore .b32 (vAt 4) (.imm 7))) (r 1) 0x2004 = some ((true, 0x2004, 32, 7), 0, some 7, some 0) := by
  decide
theorem vload4_high_only_step :
    OnlyStep LV (stV (.vload .b32 (r 1) (vAt 4))) (some (.vol false 0x2004 (.mk 32 0x17161514)))
      (fun s => regOf s (r 1) = some 0x17161514) :=
  ⟨_, Step.vol rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩
theorem vstore4_high_only_step :
    OnlyStep LV (stV (.vstore .b32 (vAt 4) (.imm 7))) (some (.vol true 0x2004 (.mk 32 7)))
      (fun s => memOf s 0x2004 = some 7 ∧ memOf s 0x2005 = some 0 ∧ memOf s 0x2008 = some 0x55) :=
  ⟨_, Step.vol rfl, nofun, ⟨rfl, rfl, rfl⟩, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩

/-- A volatile store's memory source is an ordinary read: a store to `u`
from `[0x2002, 0x2006)`, crossing into the volatile range, goes wrong
(defined with no volatile range), and so does one to the lower half of
`v` (writable, not volatile) from `[0x3F7, 0x3F9)`, whose second byte is
`act0`'s reserved return address `0x3F8` (one from `[0x3F6, 0x3F8)`, in
slot 0, is defined) ... -/
theorem vstore_src_vol_wrong :
    isWrong (volRun FLV (.vstore .b32 (uAt 0) (.mem (vAt 2)))) = true ∧
      isOk (volRun FLV0 (.vstore .b32 (uAt 0) (.mem (vAt 2)))) = true := by
  decide
theorem vstore_src_vol_only_wrong : OnlyWrong LV (stV (.vstore .b32 (uAt 0) (.mem (vAt 2)))) :=
  ⟨Step.volWrong (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem vstore_src_retaddr_only_wrong : OnlyWrong LV (stV (.vstore .b16 (vAt 0) (.mem { base := .slot 0, disp := 7 }))) :=
  ⟨Step.volWrong (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩
theorem vstore_src_slot_ok : isOk (volRun FLV (.vstore .b16 (vAt 0) (.mem { base := .slot 0, disp := 6 }))) = true := by
  decide

/-- ... while a store to the volatile upper half from the lower half
steps, labelled with its write, writing the lower half's bytes, and only
so. -/
theorem vstore_dst_vol_only_step :
    OnlyStep LV (stV (.vstore .b32 (vAt 4) (.mem (vAt 0)))) (some (.vol true 0x2004 (.mk 32 0x13121110)))
      (fun s => memOf s 0x2004 = some 0x10 ∧ memOf s 0x2007 = some 0x13 ∧ memOf s 0x2000 = some 0x10) :=
  ⟨_, Step.vol rfl, nofun, ⟨rfl, rfl, rfl⟩, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩

/-- Volatility and writability are independent. With a range present, a
volatile load and store of unmarked writable bytes (`v`'s lower half)
are defined; a volatile load of marked read-only bytes (`ro` under
`FLVR`) is defined, and a volatile store to them goes wrong (they are
not writable). -/
theorem vol_unmarked_only_step :
    OnlyStep LV (stV (.vload .b32 (r 1) (vAt 0))) (some (.vol false 0x2000 (.mk 32 0x13121110)))
        (fun s => regOf s (r 1) = some 0x13121110) ∧
      OnlyStep LV (stV (.vstore .b32 (vAt 0) (.imm 7))) (some (.vol true 0x2000 (.mk 32 7)))
        (fun s => memOf s 0x2000 = some 7) :=
  ⟨⟨_, Step.vol rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩,
    ⟨_, Step.vol rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩⟩
theorem vload_ro_marked_only_step :
    OnlyStep LVR (stV (.vload .b32 (r 1) roAt)) (some (.vol false 0x2010 (.mk 32 0x66666666)))
      (fun s => regOf s (r 1) = some 0x66666666) :=
  ⟨_, Step.vol rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩
theorem vstore_ro_marked_only_wrong : OnlyWrong LVR (stV (.vstore .b32 roAt (.imm 7))) :=
  ⟨Step.volWrong (eq_wrong_of_isWrong (by decide)), fun l s h => by
    cases h <;> first | exact ⟨rfl, rfl⟩ | (rename_i h; cases h)⟩

/-- The environment may write and read a volatile byte while it has
control: a return from an external call whose operations write `0xAB`
to `0x2004` and then read `0xAB` back is accepted (the environment's
operations are not the units' accesses, and `FlatLayout.vols` does not
restrict them) and is no violation; the resumed volatile load of that
byte reads `0xAB`, and has no other step. A response that writes `0xAB`
and claims to read `0xAC` there is neither accepted nor a violation: no
return step at all. -/
def pendV : State := .wait [.pending (actP (regs2 0 0)) none [.vload .b8 (r 1) (vAt 4)] (.ret none)] memVol 0x368 []

theorem writeBytes_one {m m' : FMem} {a : Nat} {v : BitVec 8} (h : Flat.writeBytes m a [v] = some m') : m' a = some v := by
  unfold Flat.writeBytes at h
  split at h
  · cases h; simp
  · cases h

/-- Every memory the environment may scribble from `memVol` at `pendV`
keeps `v`'s byte `0x2004` (it is a symbol's, not private). -/
theorem pendV_keeps {m₁ : FMem}
    (h : Flat.Scribble (FLV.Private (symsOf [UV]) []) ((EnvStack.windows FLV).free [.pending (actP (regs2 0 0)) none
      [.vload .b8 (r 1) (vAt 4)] (.ret none)] 0x368 []) memVol m₁) : m₁ 0x2004 = some 0x14 :=
  ((h 0x2004).2 (by simp only [EnvStack.windows_free]; decide)
    (fun hp => hp.2.2.1 ⟨⟨none, "v"⟩, 8, 0x2000, by simp [symsOf, UV, vG, uG, roG, incF, Cfg.symOfRef], rfl, by omega,
      by omega⟩)).trans rfl

theorem env_write_then_vload :
    ∃ s, LV.step pendV (some (.extRet none [.write 0x2004 0xAB, .read 0x2004 0xAB])) s ∧
      OnlyStep LV s (some (.vol false 0x2004 (.mk 8 0xAB))) (fun s => regOf s (r 1) = some 0xAB) :=
  ⟨_, Step.extRet rfl ⟨_, _, scr, .write (by decide) (by decide) rfl (.read (by decide) rfl .nil), scr⟩ rfl,
    _, Step.vol rfl, nofun, rfl, fun l s h => by cases h <;> (rename_i h; cases h) <;> exact ⟨rfl, rfl⟩⟩

theorem env_write_read_not_envWrong :
    ¬ LV.step pendV (some (.extRet none [.write 0x2004 0xAB, .read 0x2004 0xAB])) .envWrong := by
  intro h
  cases h with
  | envBad hw =>
    obtain ⟨_, _, _, _, _, hstk, -, m₁, hsc, hb⟩ := hw
    cases hstk
    have hm := pendV_keeps hsc
    cases hb with
    | writeBad h =>
      rcases h with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rw [hm] at h; cases h
    | write _ _ hw hb =>
      have h1 := writeBytes_one hw
      cases hb with
      | readBad h =>
        rcases h with h | h
        · exact absurd h (by decide)
        · rw [h1] at h; cases h
      | read _ _ hb => cases hb

theorem env_write_misread_no_step (s : State) :
    ¬ LV.step pendV (some (.extRet none [.write 0x2004 0xAB, .read 0x2004 0xAC])) s := by
  intro h
  cases h with
  | extRet _ he _ =>
    obtain ⟨m₁, m₂, -, ho, -⟩ := he
    cases ho with
    | write _ _ hw ho =>
      cases ho with
      | read _ hv _ => rw [writeBytes_one hw] at hv; cases hv
  | envBad hw =>
    obtain ⟨_, _, _, _, _, hstk, -, m₁, hsc, hb⟩ := hw
    cases hstk
    have hm := pendV_keeps hsc
    cases hb with
    | writeBad h =>
      rcases h with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · rw [hm] at h; cases h
    | write _ _ hw hb =>
      have h1 := writeBytes_one hw
      cases hb with
      | readBad h =>
        rcases h with h | h
        · exact absurd h (by decide)
        · rw [h1] at h; cases h
      | read _ hv _ => rw [h1] at hv; cases hv

/-! ### The dynamic stack (docs/design/VLA.md section 4.5)

`act0` runs `inc`'s 24-byte frame at base `0x400`, so its stack pointer
is `0x3E8`, above `stackLo = 0x100`; `regs2 5 0` makes `r 0` five. -/

/-- The stack pointer and the live dynamic entries of a running state. -/
def spOf : State → Option Nat
  | .run a _ _ _ _ => some a.sp
  | _ => none
def dynOf : State → Option (List Dyn)
  | .run a _ _ _ _ => some a.dyn
  | _ => none

/-- `act0` with `r 0 = n`, about to run `is`. -/
def dynSt (n : BitVec 64) (is : List Instr) : State := .run (act0 (regs2 n 0)) is (.ret none) [] mem0

/-- A write of 7 to the last byte of a 5-byte block at `p`, and a read
of it into `r 4`. -/
def wr (p : VReg) : List Instr :=
  [.store .b8 { base := .reg p, disp := 4 } (.imm 7), .mov .b8 (r 4) (.mem { base := .reg p, disp := 4 })]

/-- `FrameMem` with the memory unchanged. -/
theorem frameMem_same (lo hi : Nat) (m : FMem) : Bridge.Flat.FrameMem lo hi m m := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- **A VLA instance**: five bytes reserve 16 (`dynRound`); the mark
receives the old stack pointer `0x3E8`, the destination the block's
address `0x3D8`, which is the new stack pointer (no outgoing area); a
write and a read through it are defined. -/
theorem dynAlloc_write_read :
    ∃ s1 s2 s3, L.step (dynSt 5 (.dynAlloc (r 2) (r 3) (r 0) :: wr (r 2))) none s1 ∧ L.step s1 none s2 ∧
      L.step s2 none s3 ∧ regOf s1 (r 2) = some 0x3D8 ∧ regOf s1 (r 3) = some 0x3E8 ∧ spOf s1 = some 0x3D8 ∧
      dynOf s1 = some [⟨0x3D8, 5, some 0x3E8⟩] ∧ regOf s3 (r 4) = some 7 :=
  ⟨_, _, _, Step.dynAlloc (by decide) (by decide), Step.exec rfl, Step.exec rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **An `alloca` block**, with no mark: the same address, and a write
and a read through it. -/
theorem alloca_write_read :
    ∃ s1 s2 s3, L.step (dynSt 5 (.alloca (r 2) (r 0) :: wr (r 2))) none s1 ∧ L.step s1 none s2 ∧
      L.step s2 none s3 ∧ regOf s1 (r 2) = some 0x3D8 ∧ spOf s1 = some 0x3D8 ∧
      dynOf s1 = some [⟨0x3D8, 5, none⟩] ∧ regOf s3 (r 4) = some 7 :=
  ⟨_, _, _, Step.alloca (by decide) (by decide), Step.exec rfl, Step.exec rfl, by decide, by decide, by decide, by decide⟩

/-- The rounding padding `[0x3DD, 0x3E8)` above the 5-byte block is
the frame's own (`Act.reserved`): a write to it is undefined. -/
theorem dynAlloc_padding_wrong :
    ∃ s1, L.step (dynSt 5 [.dynAlloc (r 2) (r 3) (r 0), .store .b8 { base := .reg (r 2), disp := 5 } (.imm 7)])
      none s1 ∧ L.step s1 none .wrong :=
  ⟨_, Step.dynAlloc (by decide) (by decide), Step.execWrong rfl rfl⟩

/-- **A second allocation after a release**: the release restores the
stack pointer to the mark, and a second `dynAlloc` (another instruction,
with other registers) gets the same address, which is then written and
read. -/
theorem dynAlloc_second_instance :
    ∃ s1 s2 s3 s4 s5, L.step (dynSt 5 ([.dynAlloc (r 2) (r 3) (r 0), .release (r 3), .dynAlloc (r 5) (r 6) (r 0)] ++
        wr (r 5))) none s1 ∧ L.step s1 none s2 ∧ L.step s2 none s3 ∧ L.step s3 none s4 ∧ L.step s4 none s5 ∧
      spOf s2 = some 0x3E8 ∧ dynOf s2 = some [] ∧ regOf s3 (r 5) = some 0x3D8 ∧ regOf s3 (r 6) = some 0x3E8 ∧
      dynOf s3 = some [⟨0x3D8, 5, some 0x3E8⟩] ∧ regOf s5 (r 4) = some 7 :=
  ⟨_, _, _, _, _, Step.dynAlloc (by decide) (by decide), Step.release rfl (frameMem_same _ _ _),
    Step.dynAlloc (by decide) (by decide), Step.exec rfl, Step.exec rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A `release` whose value fails `relSplit` steps only to `.wrong`
(`OnlyWrong`): `exec` and `vexec` have no step for it, and no other rule
runs it (for the allocations, see `dyn_only_wrong` and
`dyn_only_fault`). -/
theorem release_only_wrong {a : Act} {mk : VReg} {is : List Instr} {t : Term} {stk : List Frame} {m : FMem}
    (h : relSplit (a.regs mk).toNat a.dyn = none) : OnlyWrong L (.run a (.release mk :: is) t stk m) :=
  ⟨Step.releaseWrong h, fun l s' hs => by
    cases hs with
    | release h' _ => rw [h] at h'; cases h'
    | releaseWrong _ => exact ⟨rfl, rfl⟩
    | exec h' => cases h'
    | execWrong _ h' => cases h'
    | atomVol hh _ | atomVolWrong hh _ => simp [atomHit] at hh
    | vol h' => cases h'
    | volWrong h' => cases h'
    | dynFault h' _ _ => cases h'
    | dynWrong h' _ => cases h'⟩

/-- **A release of a value that is no live mark** (here the block's
address) is undefined, and has no other step. -/
theorem release_nonmark_only_wrong :
    ∃ s1, L.step (dynSt 5 [.dynAlloc (r 2) (r 3) (r 0), .release (r 2)]) none s1 ∧ OnlyWrong L s1 :=
  ⟨_, Step.dynAlloc (by decide) (by decide), release_only_wrong (by decide)⟩

/-- **A hand-built release across an `alloca`**: a VLA, an `alloca`
above it, then the VLA's mark released, which would end the `alloca`
block before the return; undefined, with no other step. -/
theorem release_across_alloca_only_wrong :
    ∃ s1 s2, L.step (dynSt 5 [.dynAlloc (r 2) (r 3) (r 0), .alloca (r 5) (r 0), .release (r 3)]) none s1 ∧
      L.step s1 none s2 ∧ OnlyWrong L s2 :=
  ⟨_, _, Step.dynAlloc (by decide) (by decide), Step.alloca (by decide) (by decide), release_only_wrong (by decide)⟩

/-- **A stale register equal to a newer live mark**: after the first
instance's release, the second instance's mark is again `0x3E8`, so the
first mark's stale register releases the second instance; defined. -/
theorem release_stale_equal_mark :
    ∃ s1 s2 s3 s4, L.step (dynSt 5 [.dynAlloc (r 2) (r 3) (r 0), .release (r 3), .dynAlloc (r 5) (r 6) (r 0),
        .release (r 3)]) none s1 ∧ L.step s1 none s2 ∧ L.step s2 none s3 ∧ L.step s3 none s4 ∧
      spOf s4 = some 0x3E8 ∧ dynOf s4 = some [] :=
  ⟨_, _, _, _, Step.dynAlloc (by decide) (by decide), Step.release rfl (frameMem_same _ _ _),
    Step.dynAlloc (by decide) (by decide), Step.release rfl (frameMem_same _ _ _), by decide, by decide⟩

/-- The steps of a state about to run a dynamic allocation outside the
size domain: `.wrong` only. -/
theorem dyn_only_wrong {a : Act} {i : Instr} {n : VReg} {is : List Instr} {t : Term} {stk : List Frame} {m : FMem}
    (hn : i.dynSizeReg = some n) (hi : i.isDynAlloc = true) (h : C.Mem.addrBound < 16 + dynBytes a n) :
    OnlyWrong L (.run a (i :: is) t stk m) :=
  ⟨Step.dynWrong hn h, fun l s' hs => by
    cases hs with
    | dynAlloc h' _ => simp [Instr.dynSizeReg] at hn; subst hn; omega
    | alloca h' _ => simp [Instr.dynSizeReg] at hn; subst hn; omega
    | dynFault hn' h' _ => rw [hn] at hn'; cases hn'; omega
    | dynWrong _ _ => exact ⟨rfl, rfl⟩
    | exec h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | execWrong _ h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | vol h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | volWrong h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | atomVol hh _ | atomVolWrong hh _ => cases i <;> simp [Instr.isDynAlloc, atomHit] at hi hh
    | _ => simp [Instr.isDynAlloc] at hi⟩

/-- **`UINT64_MAX` bytes** are outside the size domain: undefined (the
source's `vlaAllocUB` for a VLA, `allocaUB` for `alloca`), not a fault,
for both allocations. -/
theorem dyn_max_only_wrong :
    OnlyWrong L (dynSt 0xFFFFFFFFFFFFFFFF [.dynAlloc (r 2) (r 3) (r 0)]) ∧
      OnlyWrong L (dynSt 0xFFFFFFFFFFFFFFFF [.alloca (r 2) (r 0)]) :=
  ⟨by apply dyn_only_wrong (n := r 0) <;> decide, by apply dyn_only_wrong (n := r 0) <;> decide⟩

/-- **`addrBound - 15` bytes**: `16 + n` exceeds `addrBound` by one;
undefined. -/
theorem dyn_bound15_only_wrong :
    OnlyWrong L (dynSt (BitVec.ofNat 64 (2 ^ 47 - 15)) [.dynAlloc (r 2) (r 3) (r 0)]) ∧
      OnlyWrong L (dynSt (BitVec.ofNat 64 (2 ^ 47 - 15)) [.alloca (r 2) (r 0)]) :=
  ⟨by apply dyn_only_wrong (n := r 0) <;> decide, by apply dyn_only_wrong (n := r 0) <;> decide⟩

/-- `s` steps silently to the resource fault, and has no other step. -/
def OnlyFault (L : LTS State C.Event) (s : State) : Prop :=
  L.step s none .fault ∧ ∀ l s', L.step s l s' → l = none ∧ s' = .fault

/-- The steps of a state about to run a dynamic allocation in the size
domain that the stack cannot hold: the fault only. -/
theorem dyn_only_fault {a : Act} {i : Instr} {n : VReg} {is : List Instr} {t : Term} {stk : List Frame} {m : FMem}
    (hn : i.dynSizeReg = some n) (hi : i.isDynAlloc = true) (hd : 16 + dynBytes a n ≤ C.Mem.addrBound)
    (h : a.sp < FL.stackLo + dynRound (dynBytes a n) + a.frame.outArea) :
    OnlyFault L (.run a (i :: is) t stk m) :=
  ⟨Step.dynFault hn hd h, fun l s' hs => by
    cases hs with
    | dynAlloc _ h' => simp [Instr.dynSizeReg] at hn; subst hn; omega
    | alloca _ h' => simp [Instr.dynSizeReg] at hn; subst hn; omega
    | dynFault _ _ _ => exact ⟨rfl, rfl⟩
    | dynWrong hn' h' => rw [hn] at hn'; cases hn'; omega
    | exec h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | execWrong _ h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | vol h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | volWrong h' => cases i <;> simp [Instr.isDynAlloc] at hi <;> cases h'
    | atomVol hh _ | atomVolWrong hh _ => cases i <;> simp [Instr.isDynAlloc, atomHit] at hi hh
    | _ => simp [Instr.isDynAlloc] at hi⟩

/-- **`addrBound - 16` bytes** are in the size domain; the 0x300-byte
stack cannot hold them: the resource fault (docs/design/RESOURCE-FAULT.md),
not `.wrong`. -/
theorem dyn_bound16_only_fault :
    OnlyFault L (dynSt (BitVec.ofNat 64 (2 ^ 47 - 16)) [.dynAlloc (r 2) (r 3) (r 0)]) ∧
      OnlyFault L (dynSt (BitVec.ofNat 64 (2 ^ 47 - 16)) [.alloca (r 2) (r 0)]) :=
  ⟨by apply dyn_only_fault (n := r 0) <;> decide, by apply dyn_only_fault (n := r 0) <;> decide⟩

/-- **The stack's boundary, with the rounding**: the free stack
`[0x100, 0x3E8)` holds `0x2E8` bytes; `0x2E0`, a multiple of 16, fit,
leaving the stack pointer at `0x108`, while `0x2E1` round up to `0x2F0`
and fault, though `0x2E1 ≤ 0x2E8`. -/
theorem dyn_round_fits :
    ∃ s1, L.step (dynSt 0x2E0 [.dynAlloc (r 2) (r 3) (r 0)]) none s1 ∧ spOf s1 = some 0x108 ∧
      regOf s1 (r 2) = some 0x108 :=
  ⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide⟩

theorem dyn_one_more_fault : OnlyFault L (dynSt 0x2E1 [.dynAlloc (r 2) (r 3) (r 0)]) :=
  by apply dyn_only_fault (n := r 0) <;> decide

/-- `actP`'s frame (`0x98` bytes, a 128-byte outgoing area) at base
`0x400`, `r 0 = n`. -/
def dynStP (n : BitVec 64) (is : List Instr) : State := .run (actP (regs2 n 0)) is (.ret none) [] mem0

/-- **With an outgoing area** `O = 128`: the block is at `sp - N` and the
stack pointer `sp - N - O`, so from `sp = 0x368` the room for `N` is
`0x1E8` bytes: `0x1E0` fit, with the block at `0x188` and the stack
pointer at `0x108`, and `0x1E1` (`N = 0x1F0`) fault. -/
theorem dyn_out_round_fits :
    ∃ s1, L.step (dynStP 0x1E0 [.alloca (r 2) (r 0)]) none s1 ∧ spOf s1 = some 0x108 ∧
      regOf s1 (r 2) = some 0x188 ∧ dynOf s1 = some [⟨0x188, 0x1E0, none⟩] :=
  ⟨_, Step.alloca (by decide) (by decide), by decide, by decide, by decide⟩

theorem dyn_out_one_more_fault : OnlyFault L (dynStP 0x1E1 [.alloca (r 2) (r 0)]) :=
  by apply dyn_only_fault (n := r 0) <;> decide

/-- **A zero size is one byte** (`C.vlaBytes`), reserving 16. -/
theorem dyn_zero_one_byte :
    ∃ s1, L.step (dynSt 0 [.dynAlloc (r 2) (r 3) (r 0)]) none s1 ∧ spOf s1 = some 0x3D8 ∧
      dynOf s1 = some [⟨0x3D8, 1, some 0x3E8⟩] :=
  ⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide⟩

/-- **A size register shared with the destination, or with the mark**:
the size is read first, so the block has five bytes; the destination
then holds the address, the mark the old stack pointer. -/
theorem dynAlloc_size_shared :
    (∃ s1, L.step (dynSt 5 [.dynAlloc (r 0) (r 3) (r 0)]) none s1 ∧ regOf s1 (r 0) = some 0x3D8 ∧
      regOf s1 (r 3) = some 0x3E8 ∧ dynOf s1 = some [⟨0x3D8, 5, some 0x3E8⟩]) ∧
    (∃ s1, L.step (dynSt 5 [.dynAlloc (r 2) (r 0) (r 0)]) none s1 ∧ regOf s1 (r 2) = some 0x3D8 ∧
      regOf s1 (r 0) = some 0x3E8 ∧ dynOf s1 = some [⟨0x3D8, 5, some 0x3E8⟩]) ∧
    (∃ s1, L.step (dynSt 5 [.alloca (r 0) (r 0)]) none s1 ∧ regOf s1 (r 0) = some 0x3D8 ∧
      dynOf s1 = some [⟨0x3D8, 5, none⟩]) :=
  ⟨⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide, by decide⟩, ⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide, by decide⟩,
    ⟨_, Step.alloca (by decide) (by decide), by decide, by decide⟩⟩

/-- **A second instance of one VLA site**: a loop whose body allocates,
writes and reads the block, and releases it, then jumps back; the
second visit of the same `dynAlloc` gets the same address and a fresh
live entry, and the write and read are defined again. -/
def loopB : Block :=
  { params := [], body := [.dynAlloc (r 2) (r 3) (r 0)] ++ wr (r 2) ++ [.release (r 3)], term := .jmp ⟨0, []⟩ }

def loopF : Func := { incF with name := { name := "loop" }, blocks := [(0, loopB)] }

def loopSt : State := .run { act0 (regs2 5 0) with fn := loopF } loopB.body loopB.term [] mem0

theorem dynAlloc_loop_site :
    ∃ s1 s2 s3 s4 s5 s6 s7 s8, L.step loopSt none s1 ∧ L.step s1 none s2 ∧ L.step s2 none s3 ∧
      L.step s3 none s4 ∧ L.step s4 none s5 ∧ L.step s5 none s6 ∧ L.step s6 none s7 ∧ L.step s7 none s8 ∧
      regOf s1 (r 2) = some 0x3D8 ∧ regOf s3 (r 4) = some 7 ∧ spOf s4 = some 0x3E8 ∧ dynOf s4 = some [] ∧
      termOf s5 = some loopB.term ∧ regOf s6 (r 2) = some 0x3D8 ∧ dynOf s6 = some [⟨0x3D8, 5, some 0x3E8⟩] ∧
      regOf s8 (r 4) = some 7 :=
  ⟨_, _, _, _, _, _, _, _, Step.dynAlloc (by decide) (by decide), Step.exec rfl, Step.exec rfl,
    Step.release rfl (frameMem_same _ _ _), Step.jmp rfl, Step.dynAlloc (by decide) (by decide), Step.exec rfl,
    Step.exec rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **A release of a mark below the newest VLA**: an older VLA (mark in
`r 8`), an `alloca`, then two VLAs (marks in `r 3`, `r 6`); releasing
`r 3` ends the two newest and keeps the `alloca` and the older VLA, with
the stack pointer at `r 3`'s mark. -/
theorem release_middle_mark :
    ∃ s1 s2 s3 s4 s5, L.step (dynSt 5 [.dynAlloc (r 7) (r 8) (r 0), .alloca (r 9) (r 0),
        .dynAlloc (r 2) (r 3) (r 0), .dynAlloc (r 5) (r 6) (r 0), .release (r 3)]) none s1 ∧ L.step s1 none s2 ∧
      L.step s2 none s3 ∧ L.step s3 none s4 ∧ L.step s4 none s5 ∧
      spOf s5 = some 0x3C8 ∧ dynOf s5 = some [⟨0x3C8, 5, none⟩, ⟨0x3D8, 5, some 0x3E8⟩] :=
  ⟨_, _, _, _, _, Step.dynAlloc (by decide) (by decide), Step.alloca (by decide) (by decide),
    Step.dynAlloc (by decide) (by decide), Step.dynAlloc (by decide) (by decide),
    Step.release rfl (frameMem_same _ _ _), by decide, by decide⟩

/-- `mem0` with the byte `0x3DC`, inside the reclaimed `[0x3D8, 0x3E8)`,
changed. -/
def memPoke : FMem := fun x => if x = 0x3DC then some 0x55 else mem0 x

theorem frameMem_poke : Bridge.Flat.FrameMem 0x3D8 0x3E8 mem0 memPoke := fun x => by
  unfold memPoke
  by_cases h : x = 0x3DC
  · subst h; exact ⟨fun _ => by decide, fun h' => absurd ⟨by decide, by decide⟩ h'⟩
  · simp [h]

/-- **A release may change the reclaimed bytes** (`FrameMem`, their
mapping kept): the step to a memory differing at `0x3DC`, the byte at
the restored mark unchanged. -/
theorem release_reclaimed_any :
    ∃ s1 s2, L.step (dynSt 5 [.dynAlloc (r 2) (r 3) (r 0), .release (r 3)]) none s1 ∧ L.step s1 none s2 ∧
      memOf s2 0x3DC = some 0x55 ∧ memOf s2 0x3E8 = some 0 ∧ spOf s2 = some 0x3E8 :=
  ⟨_, _, Step.dynAlloc (by decide) (by decide), Step.release rfl frameMem_poke, by decide, by decide, by decide⟩

/-- `inc`'s frame grown to 32 bytes, so that `sp = 0x3E0` is 16-aligned,
and `actP`'s to `0xA0` (`sp = 0x360`, outgoing area 128). -/
def dynSt32 (n : BitVec 64) (is : List Instr) : State :=
  .run { act0 (regs2 n 0) with frame := { fr with size := 32 }, sp := 0x3E0 } is (.ret none) [] mem0
def dynStO (n : BitVec 64) (is : List Instr) : State :=
  .run { actP (regs2 n 0) with frame := { frP with size := 0xA0 }, sp := 0x360 } is (.ret none) [] mem0

/-- **An exact fit**: from `sp = 0x3E0`, `0x2E0` bytes leave the stack
pointer at `stackLo` itself, `0x100`, and one byte more faults. -/
theorem dyn_fits_exactly :
    (∃ s1, L.step (dynSt32 0x2E0 [.dynAlloc (r 2) (r 3) (r 0)]) none s1 ∧ spOf s1 = some 0x100 ∧
      regOf s1 (r 2) = some 0x100) ∧
    OnlyFault L (dynSt32 0x2E1 [.dynAlloc (r 2) (r 3) (r 0)]) :=
  ⟨⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide⟩, by apply dyn_only_fault (n := r 0) <;> decide⟩

/-- **An exact fit with the outgoing area**: from `sp = 0x360`, `0x1E0`
bytes put the block at `0x180` and the stack pointer at `0x100`, and one
byte more faults. -/
theorem dyn_out_fits_exactly :
    (∃ s1, L.step (dynStO 0x1E0 [.alloca (r 2) (r 0)]) none s1 ∧ spOf s1 = some 0x100 ∧
      regOf s1 (r 2) = some 0x180) ∧
    OnlyFault L (dynStO 0x1E1 [.alloca (r 2) (r 0)]) :=
  ⟨⟨_, Step.alloca (by decide) (by decide), by decide, by decide⟩, by apply dyn_only_fault (n := r 0) <;> decide⟩

/-- **The outgoing area below a block is reserved**: after the exact fit
with `O = 128`, a write to `0x17F` (the area's last byte) is undefined,
and one to the block's first byte `0x180` is defined. -/
theorem dyn_out_access :
    (∃ s1, L.step (dynStO 0x1E0 [.alloca (r 2) (r 0), .store .b8 { base := .reg (r 2), disp := -1 } (.imm 7)])
      none s1 ∧ L.step s1 none .wrong) ∧
    (∃ s1 s2, L.step (dynStO 0x1E0 [.alloca (r 2) (r 0), .store .b8 { base := .reg (r 2) } (.imm 7)]) none s1 ∧
      L.step s1 none s2 ∧ memOf s2 0x180 = some 7) :=
  ⟨⟨_, Step.alloca (by decide) (by decide), Step.execWrong rfl rfl⟩,
    ⟨_, _, Step.alloca (by decide) (by decide), Step.exec rfl, by decide⟩⟩

/-- **`alloca(0)`** is one byte too: written and read at its address. -/
theorem alloca_zero_write_read :
    ∃ s1 s2 s3, L.step (dynSt 0 [.alloca (r 2) (r 0), .store .b8 { base := .reg (r 2) } (.imm 7),
        .mov .b8 (r 4) (.mem { base := .reg (r 2) })]) none s1 ∧ L.step s1 none s2 ∧ L.step s2 none s3 ∧
      dynOf s1 = some [⟨0x3D8, 1, none⟩] ∧ regOf s3 (r 4) = some 7 :=
  ⟨_, _, _, Step.alloca (by decide) (by decide), Step.exec rfl, Step.exec rfl, by decide, by decide⟩

/-- Two live zero-size blocks have distinct addresses. -/
theorem alloca_two_distinct :
    ∃ s1 s2, L.step (dynSt 0 [.alloca (r 2) (r 0), .alloca (r 5) (r 0)]) none s1 ∧ L.step s1 none s2 ∧
      regOf s2 (r 2) = some 0x3D8 ∧ regOf s2 (r 5) = some 0x3C8 :=
  ⟨_, _, Step.alloca (by decide) (by decide), Step.alloca (by decide) (by decide), by decide, by decide⟩

/-- **A destination shared with the mark**: the mark is written first,
then the destination, so the register ends with the block's address,
while the entry records the old stack pointer as its mark; also with the
size in the same register. -/
theorem dynAlloc_dst_mark_shared :
    (∃ s1, L.step (dynSt 5 [.dynAlloc (r 2) (r 2) (r 0)]) none s1 ∧ regOf s1 (r 2) = some 0x3D8 ∧
      dynOf s1 = some [⟨0x3D8, 5, some 0x3E8⟩]) ∧
    (∃ s1, L.step (dynSt 5 [.dynAlloc (r 0) (r 0) (r 0)]) none s1 ∧ regOf s1 (r 0) = some 0x3D8 ∧
      dynOf s1 = some [⟨0x3D8, 5, some 0x3E8⟩]) :=
  ⟨⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide⟩,
    ⟨_, Step.dynAlloc (by decide) (by decide), by decide, by decide⟩⟩

end VerifiedCC.Backend.X64.Mx.SemTests
