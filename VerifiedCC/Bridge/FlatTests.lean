/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Flat

/-!
# Definition-only tests of the flat `Cfg` semantics

Regression tests of `IR/Cfg/Flat.lean` and `IR/Expr/Flat.lean` from the
definitions alone (no bridge proof). They are ordinary regression tests:
the compiler's IRs are outside the mutation scope, covered by the proofs
(docs/design/MUTATIONS.md). They test that:

* floating arithmetic keeps its operands' order (`farith_noncommutative`,
  and `farith_nan_first`: of two NaNs, the first operand's),
  a conversion to the same format copies every bit (`fconv_same_bits`),
  one between the formats keeps a NaN's payload as far as it fits
  (`fconv_nan_payload`), and a finite value beyond `float`'s range narrows
  to an infinity (`fconv_overflow`),
  and a floating value crosses the ABI as SSE bits of its width
  (`flt_abi_bits`), also through a call in, its parameter slot and its
  return (`flt_param_roundtrip`), and through an outbound call with mixed
  INTEGER and SSE arguments and an SSE result (`flt_ext_call_roundtrip`),
  which resumes the caller with its own frame (`flt_ext_call_resume`);
* a bit-field store writes the stored value modulo the field's width at
  the field's bits, keeping the other bits and the temporaries, and a
  load decodes them as the field is signed or not (`bf_flat_store_load`,
  `bf_flat_wide`: a field across two bytes, at an offset, and a stored
  value read at its own signedness); a reserved, unwritable or unmapped
  byte of the field's, or bytes past `2 ^ 64`, refuse the accesses
  (`bf_flat_checks`, docs/design/BITFIELDS.md, BF-1);
* integer operators keep the C semantics' undefined cases
  (`feval_add_overflow`, `feval_div_zero`, `feval_shift_wide`) and its
  defined results (`feval_unsigned_wrap`, `feval_conv_sign`);
* a function called in by the environment stores into its slot, loads it
  back and returns the value (`slot_roundtrip`), at the frame base it was
  called with;
* the return address of a frame is reserved: a store to it is undefined
  (`store_retaddr_wrong`), and so is a load from unmapped memory
  (`load_unmapped_wrong`);
* a well-formed frame (`FrameLayout.WF`) keeps a dynamic function's
  saved `%rbp` free of slots (`slot_below_header_ok`,
  `slot_on_saved_rbp_bad`, `slot_on_saved_rbp_static_ok`), and its
  outgoing area has 0 or 128 bytes, 128 if the function calls out, below
  the header (`out_area_ok`, `out_area_over_header_bad`,
  `out_area_missing_bad`, `out_area_odd_bad`), above which every static
  slot lies (`slot_above_area`), the header read from every block
  (`header_later_block`);
* a call in with too little stack faults (`callIn_low_faults`), one with
  exactly enough does not, and runs with the stack pointer at the stack's
  bottom (`callIn_low_ok_not_fault`);
* a temp entry parameter (`Func.resParam`) with a slot parameter: a call
  in puts the first argument in the temporary (`resParam_callIn_temp`)
  and stores only the rest to the slots (`resParam_callIn_slot`), faults
  with too little stack (`resParam_callIn_low_faults`); an internal call
  stores only the rest to the slots too (`resParam_internal`) and starts
  the temporary with the first (`resParam_internal_temp`); with exactly
  the frame's stack a call in runs (`resParam_callIn_fit`), and one of the
  wrong shape does not fault (`resParam_callIn_low_shape`);
* the environment may not read a reserved byte (`env_read_reserved_bad`),
  nor allocate over the 16 bytes below the stack (`env_alloc_stack_bad`);
  it may allocate over mapped memory the units do not own
  (`env_alloc_heap_ok`), the free stack included (`env_alloc_free_stack_ok`);
* `exit` carries the environment's operations (`exit_read_reserved_bad`,
  `exit_halts`);
* the environment calls a function at its address: a call in at an
  address where no unit defines a function is a violation after
  permitted operations (`callIn_unknown_bad`, `callIn_decl_addr_bad`:
  the address of a function the units only declare), and impossible
  operations make it no step (`callIn_unknown_impossible`);
* during a pending external call the environment may make operations
  and keep control (`envStep_output`, `envStep_alloc_heap`), an
  impermissible one breaks its contract (`envStep_read_reserved_bad`;
  the argument window's end, `envStep_window_end`),
  and there is no `envStep` without a pending call
  (`envStep_needs_pending`);
* the environment may change its private bytes without listing it
  (`env_scribble_private_ok`), but not the bytes of its live allocations
  (`env_scribble_alloc_kept`), which its operations record and end
  (`heap_records`);
* an internal call puts the callee's frame at `frameBase` of the caller's
  stack pointer (`internal_call_base`), its return resumes the caller
  with the caller's stack pointer (`internal_return_sp`), and an external call is an event
  carrying the arguments' bits (`ext_call_event`);
* the rules use an activation's stored stack pointer: the argument
  window's bound (`ext_call_window_uncapped`), each resumption
  (`extRet_keeps_sp`, `retInternal_keeps_sp`), an internal callee's
  aligned base and fault threshold (`internal_call_unaligned`,
  `internal_call_aligned_fault`), the frame each return may change
  (`ret_frame_at_sp`, `ret_frame_below_sp`), the pending window's ends
  (`envStep_window_bounds`) and the running reservation's floor
  (`vload1_running_floor`);
* a program store writes only bytes known to be writable (`writableB`):
  `store_global_ok`, `store_declared_ok`, `store_stack_ok`,
  `store_heap_ok`; not `store_padding_wrong`, `store_foreign_wrong`,
  `store_heap_over_rodata_wrong`;
* an ordinary access may not touch a volatile byte of the layout
  (`FlatLayout.vols`); each wrong case is defined with no volatile range
  (`*_ok_novol`) and has the silent step to `.wrong` and no other
  (`OnlyWrong`): `ord_load8_low_only_wrong` (a load widened into the
  range), `ord_load1_lo_only_wrong` (a byte at `lo`),
  `ord_load4_high_only_wrong`, `ord_store4_high_only_wrong`,
  `ord_store4_cross_lo_only_wrong` (a store crossing `lo`),
  `ord_first_range_only_wrong`, `ord_second_range_only_wrong` (both of
  two ranges), `copy_src_vol_only_wrong`, `copy_dst_vol_only_wrong`,
  `copy8_src_vol_only_wrong`, `copy8_dst_vol_only_wrong`,
  `copy12_src_tail_only_wrong`, `copy12_dst_tail_only_wrong` (a copy's
  source or destination alone in the range, in its tail, its 8-byte loop
  and a copy running both), `copy0_src_unresolved_only_wrong`,
  `copy0_dst_unresolved_only_wrong` (a copy of no bytes still evaluates
  its operands), `init_vol` (an `init`, at the instruction); the
  accesses outside it are defined, each its one step with its effect
  (`OnlyStep`): `ord_load4_low_only_step`, `ord_store4_low_only_step`,
  `ord_hi_byte_only_step` (the byte at `hi`),
  `ord_second_range_ok_first_only`, `ord_gap_only_step` (between two
  ranges), `set_vol_addr_only_step` (an address computed, not
  accessed), `copy_low_only_step`, `copy8_nonvol_only_step`,
  `copy12_nonvol_only_step`, `copy0_vol_only_step` (a copy of no bytes,
  its operands in the range, memory unchanged); a volatile access to it
  has its labelled step and no other: `vload4_high_only_step`,
  `vstore4_high_only_step`; volatility and writability are
  independent: `vol_unmarked_only_step`, `vload_ro_marked_only_step`,
  `vstore_ro_marked_only_wrong`; and the environment may write and read
  it while it has control, which a resumed volatile load sees
  (`env_write_then_vload`, `env_write_read_not_envWrong`), while a
  response misreporting the byte it wrote has no step
  (`env_write_misread_no_step`); an atomic access touching it has a
  volatile access's labelled step and no other (`aload4_hit_only_step`,
  `aload4_partial_hit_only_step`, `astore4_hit_only_step`,
  `armw4_hit_only_step`, one `volRMW` event, and
  `atomic_last_byte_hit_only_step`), one touching none of it is
  an ordinary access (`atomic_nohit_only_step`), and one that hits it is
  undefined where a volatile access is (`atomic_ro_marked_only_wrong`);
* pointer subtraction is the distance from the second operand to the
  first (`ptrDiff_dist`);
* milestone 9's dynamic allocations (docs/design/VLA.md section 4.4):
  `int a[n]; a[0] = 7; return a[0];` reads 7 (`vla_reads_7`), an
  `alloca` result is its block's base (`alloca_step`) and is stored and
  loaded through (`alloca_reads_9`), a second instance after its release
  has a fresh binding (`vla_second_instance`), a dynamic slot never
  resolves through `slotOff` (`vla_read_after_free_wrong`) and a static
  one always does (`static_first_collision`), two allocations in a leaf
  are 16-aligned (`two_allocs_leaf`); each verdict is the only one
  (`dyn_det`, `free_det`): the size domain (`size_domain`), a failing
  size (`size_eval_fails_wrong`), an undeclared slot
  (`undeclared_slot_no_step`), the rounding and outgoing-area boundaries
  (`room_boundaries`), zero sizes (`zero_size`); live extents end at the
  block's last byte (`live_extents`); a release pops the newest segment
  and restores its bottom mark, and nothing else (`release_segments`,
  `release_no_step`), with its `FrameMem` effect (`free_frameMem`); a
  return with a nonempty `first` (`ret_first`); its dynamic pointer operations promote the index
  at its signedness (`ptrAddDyn_signed_index`, `ptrAddDyn_unsigned_index`),
  go both ways (`ptrAddDyn_sub`), keep `p` at a zero stride
  (`ptrAddDyn_zero_stride`) and take a high-bit stride as unsigned
  (`ptrAddDyn_high_stride`, `ptrDiffDyn_high_stride`); the difference is
  exact where the stride divides (`ptrDiffDyn_exact`), rounds down
  otherwise (`ptrDiffDyn_floor`: `0x1000 - 0x1001` over 4 is `-1`), and
  is undefined at a zero stride (`ptrDiffDyn_zero_stride`,
  `dyn_ptr_zero_stride`); the stride is an evaluated operand
  (`dyn_stride_temp`, `dyn_stride_wrapped`), a failing operand is
  undefined whatever the stride (`dyn_operand_fails`), and the signed
  minimum index is read before it is negated (`ptrAddDyn_sub_int_min`);
* the snapshot at a return to the environment (`SnapAt`) agrees with
  the memory outside the free stack `[stackLo, sp)` and the reserved
  bytes: `snapAt_rejects_sp`, `snapAt_rejects_below_lo`; inside them
  it may disagree: `snapAt_free_any`, `snapAt_reserved_any`;
* a variadic callee (varargs-defs 1a-ii): the environment may read its
  overflow area at the caller's stack pointer and its register save area
  while it waits on a call out (`va_ovf_env_read_unreserved`), and does,
  after the call that records the area (`va_ovf_env_read_run`); the
  entry's layout from the fixed offsets `fvaFixed` puts INTEGER trailing
  arguments past the INTEGER registers in the overflow area from the
  fixed overflow cursor (`.ovf 0`, `.ovf 8`, ... with no named stack
  parameter, `.ovf 8` on after one: `va_overflow_after_named_stack`) and
  `double`s in the FP slots (`va_overflow_layout`), with their
  little-endian bytes (`va_overflow_bytes`), and a concrete `FVaEntry`
  writes both areas (`va_entry_example`), every entry the arguments'
  bytes (`va_entry_every`).
-/

namespace VerifiedCC.Bridge.FlatTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Bridge VerifiedCC.Bridge.Flat VerifiedCC.Sem

theorem Star.silent {σ ε : Type} {L : LTS σ ε} {s s' s'' : σ} {tr : List ε} (h : L.step s none s')
    (h' : Star L s' tr s'') : Star L s tr s'' := Star.step h h'

theorem Star.event {σ ε : Type} {L : LTS σ ε} {s s' s'' : σ} {e : ε} {tr : List ε}
    (h : L.step s (some e) s') (h' : Star L s' tr s'') : Star L s (e :: tr) s'' := Star.step h h'

/-! ### Expressions -/

def ti (i : Nat) : Temp .cint := ⟨i⟩

/-- `INT_MAX + 1` at signed `int` is undefined (C11 6.5p5). -/
theorem feval_add_overflow :
    (Expr.bin (w := .b32) (s := true) .add (.const 0x7FFFFFFF) (.const 1)).feval (fun _ => none) (fun _ => none)
      FTemps.zero = none := by decide

/-- At unsigned `int` it wraps (C11 6.2.5p9). -/
theorem feval_unsigned_wrap :
    (Expr.bin (w := .b32) (s := false) .add (.const 0xFFFFFFFF) (.const 1)).feval (fun _ => none)
      (fun _ => none) FTemps.zero = some 0 := by decide

/-- Division by zero is undefined (C11 6.5.5p5). -/
theorem feval_div_zero :
    (Expr.bin (w := .b32) (s := false) .div (.const 7) (.const 0)).feval (fun _ => none) (fun _ => none)
      FTemps.zero = none := by decide

/-- A shift by the width is undefined (C11 6.5.7p3). -/
theorem feval_shift_wide :
    (Expr.shift (w := .b32) (w' := .b32) (s := false) (s' := false) .shl (.const 1) (.const 32)).feval
      (fun _ => none) (fun _ => none) FTemps.zero = none := by decide

/-- Converting the signed byte `-1` to unsigned `int` gives `0xFFFFFFFF`
(sign extension, C11 6.3.1.3p2). -/
theorem feval_conv_sign :
    (Expr.conv (w := .b8) (s := true) (w' := .b32) (s' := false) (.const 0xFF)).feval (fun _ => none)
      (fun _ => none) FTemps.zero = some 0xFFFFFFFF := by decide

/-- Floating arithmetic is the x86 result with its operands in order:
`1.0 - 2.0` is `-1.0`, `1.0 / 4.0` is `0.25` (`farithBits`). -/
theorem farith_noncommutative :
    farithBits .sub .f64 0x3FF0000000000000 0x4000000000000000 = 0xBFF0000000000000 ∧
    farithBits .div .f64 0x3FF0000000000000 0x4010000000000000 = 0x3FD0000000000000 := by
  decide +kernel

/-- A conversion to the same format is the identity on the bits, a
signalling NaN's payload kept (`fconvBits`; FLOATS.md: the dialect's
exact copy). -/
theorem fconv_same_bits :
    fconvBits .f64 .f64 0x7FF4000000000001 = 0x7FF4000000000001 ∧
    fconvBits .f32 .f32 0x7FA00001 = 0x7FA00001 := ⟨rfl, rfl⟩

/-- A `double` crosses the ABI as an SSE value of its bits, a
noncanonical NaN's payload kept (`FVal.abi`, `ofAbi`); inbound, an
INTEGER value of the same width, or an SSE value of `float`'s width, is
no `double` (`ofAbi`). -/
theorem flt_abi_bits :
    FVal.abi ⟨.flt .f64, 0x7FF4000000000001⟩ = .sse 64 0x7FF4000000000001 ∧
    ofAbi (.flt .f64) (.sse 64 0x7FF4000000000001) = some 0x7FF4000000000001 ∧
    ofAbi (.flt .f64) (.mk 64 0x7FF4000000000001) = none ∧
    ofAbi (.flt .f64) (.sse 32 0x7FC00001) = none := by decide

/-! ### A program -/

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

def slot0 : SlotDecl := { id := 0, size := 4, align := 4, type := slotTy 4 }

def fSym : C.Sym := ⟨none, "f"⟩
def gSym : C.Sym := ⟨none, "g"⟩
def hSym : C.Sym := ⟨none, "h"⟩

def fBody : List Inst := [.alloc [0], .op (.store (Expr.slot 0) (Expr.const (w := .b32) (s := true) 42) 4),
    .op (.load (ti 0) (.slot 0) 4 .plain), .free [0]]

def fTerm : Term := .ret (some ⟨.cint, .temp (ti 0)⟩)

/-- `int f(void) { int s; s = 42; return s; }`, with `s` in slot 0. -/
def fFun : Func where
  name := { name := "f" }
  sig := { params := [], ret := some .cint }
  slots := [slot0]
  params := []
  entry := 0
  blocks := [(0, { params := [], body := fBody, term := fTerm })]

/-- `void g(void) { int s; *((char *)&s + 4) = 0; }`: a store to the byte
after the slot, the return address. -/
def gFun : Func where
  name := { name := "g" }
  sig := { params := [], ret := none }
  slots := [slot0]
  params := []
  entry := 0
  blocks := [(0, { params := [], body := [.alloc [0], .op (.ptrAdd ⟨1⟩ (.slot 0) (.const 4) 1 none),
    .op (.store (Expr.temp ⟨1⟩) (Expr.const (w := .b8) (s := false) 0) 1), .free [0]], term := .ret none })]

def eSig : Sig := { params := [.cint], ret := some .cint }

def hCallE : Inst := .op (.call (some ⟨.cint, ti 1⟩) (.direct ⟨"e", false⟩) eSig [⟨.cint, Expr.const (w := .b32) (s := true) 7⟩])

def hBody : List Inst := [.op (.call (some ⟨.cint, ti 0⟩) (.direct ⟨"f", false⟩) { params := [], ret := some .cint } []), hCallE]

def hTerm : Term := .ret (some ⟨.cint, Expr.bin .add (.temp (ti 0)) (.temp (ti 1))⟩)

/-- `int h(void) { return f() + e(7); }`, with `e` external. -/
def hFun : Func where
  name := { name := "h" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := hBody, term := hTerm })]

def unit1 : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := []
  decls := [⟨⟨"e", false⟩, eSig, false⟩]
  funcs := [fFun, gFun, hFun]

def frame16 : FrameLayout := { size := 16, outArea := 0, slotOff := fun s => if s = 0 then some 12 else none }

def frame32 : FrameLayout := { size := 32, outArea := 0, slotOff := fun s => if s = 0 then some 12 else none }

def FL1 : FlatLayout where
  symAddr s := if s = fSym then some 0x1000 else if s = gSym then some 0x1010 else
    if s = hSym then some 0x1020 else if s = ⟨none, "e"⟩ then some 0x1030 else none
  frame s := if s = fSym then some frame32 else if s = gSym then some frame16 else if s = hSym then some { size := 16, outArea := 0, slotOff := fun _ => none }
    else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- The stack is mapped (all zero); nothing else is. -/
def m1 : FMem := fun a => if 0x10000 ≤ a ∧ a < 0x20000 then some 0 else none

theorem scribble_refl (Pv F : Nat → Prop) (m : FMem) : Scribble Pv F m m :=
  fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem notInternal_nil : NotInternal [] := by intro _ _ _ _ _ h; cases h

theorem envResp_nil (stk : List FFrame) (sp : Nat) (m : FMem) (h : Heap) : EnvResp [unit1] FL1 stk sp m h [] m :=
  ⟨m, m, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩

theorem frameMem_refl (lo hi : Nat) (m : FMem) : FrameMem lo hi m m := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

/-- The environment calls `f`, which stores 42 into its slot (at frame
base `0x20000`, slot offset 12), loads it back and returns it. -/
theorem slot_roundtrip : ∃ m, Star (flatLTS [unit1] FL1) (flatInit FL1 m1)
    [.callIn 0x1000 [] [] 0x10000 0x20000, .retOut (some (.mk 32 42)) m] (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl (envResp_nil _ _ _ _)
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent .alloc ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.free rfl) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 42⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl)) (.refl _)

/-- A signalling `float` NaN with a payload: not the canonical NaN. -/
def sNaN32 : BitVec 32 := 0x7FA00001

def kx : Temp (.flt .f32) := ⟨0⟩

def kBlock : Block := { params := [], body := [.op (.load kx (.slot 0) 4 .plain)], term := .ret (some ⟨_, .temp kx⟩) }

/-- `float k(float x) { return x; }`, with `x` in slot 0. -/
def kFun : Func where
  name := { name := "k" }
  sig := { params := [.flt .f32], ret := some (.flt .f32) }
  slots := [slot0]
  params := [(0, .flt .f32)]
  entry := 0
  blocks := [(0, kBlock)]

def unitK : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := []
  decls := []
  funcs := [kFun]

def FLK : FlatLayout where
  symAddr s := if s = ⟨none, "k"⟩ then some 0x1000 else none
  frame s := if s = ⟨none, "k"⟩ then some frame32 else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- The environment calls `k` with a noncanonical NaN of class SSE; `k`
binds it to its parameter slot, loads it back and returns it: the same
SSE bits come out (`ofAbi`, `bindParams`, the load, `FVal.abi`). -/
theorem flt_param_roundtrip : ∃ m, Star (flatLTS [unitK] FLK) (flatInit FLK m1)
    [.callIn 0x1000 [.sse 32 sNaN32] [] 0x10000 0x20000, .retOut (some (.sse 32 sNaN32)) m] (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
    ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent (.instr rfl) ?_
  exact Star.event (.retOut (r := some ⟨.flt .f32, sNaN32⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl)) (.refl _)

/-! ### A temp entry parameter (`Func.resParam`) -/

def rp : Temp .ptr := ⟨0⟩
def ra : Temp .cint := ⟨1⟩

/-- An IR function of a pointer `p` and an `int` `a`, with `p` in temporary 0 (a temp entry parameter) and `a`
in slot 0: returning `p` (`rPF`) or `a`, loaded from its slot (`rAF`). -/
def rFun (name : String) (blk : Block) : Func where
  name := { name := name }
  sig := { params := [.ptr, .cint], ret := some (if name = "rp" then .ptr else .cint) }
  slots := [slot0]
  params := [(0, .cint)]
  resParam := some ⟨.ptr, rp⟩
  entry := 0
  blocks := [(0, blk)]

def rPF : Func := rFun "rp" { params := [], body := [], term := .ret (some ⟨_, .temp rp⟩) }
def rAF : Func := rFun "ra" { params := [], body := [.op (.load ra (.slot 0) 4 .plain)], term := .ret (some ⟨_, .temp ra⟩) }

def rCBlock : Block :=
  { params := [],
    body := [.op (.call (some ⟨.cint, ra⟩) (.direct ⟨"ra", false⟩) rAF.sig
      [⟨.ptr, .sym ⟨"rp", false⟩⟩, ⟨.cint, .const (w := .b32) (s := true) 7⟩])],
    term := .ret (some ⟨_, .temp ra⟩) }

/-- `rc`, an IR function calling `ra` with the address of the function
block `rp` (`0x1000`, a flat IR value) and 7, and returning the result:
an internal call of `ra`. -/
def rC : Func where
  name := { name := "rc" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, rCBlock)]

def rq : Temp .ptr := ⟨3⟩

def rCPBlock : Block :=
  { params := [],
    body := [.op (.call (some ⟨.ptr, rq⟩) (.direct ⟨"rp", false⟩) rPF.sig
      [⟨.ptr, .sym ⟨"ra", false⟩⟩, ⟨.cint, .const (w := .b32) (s := true) 7⟩])],
    term := .ret (some ⟨_, .temp rq⟩) }

/-- `rcp`, an IR function calling `rp` with the address of the function
block `ra` (`0x1010`, a flat IR value) and 7, and returning the result. -/
def rCP : Func where
  name := { name := "rcp" }
  sig := { params := [], ret := some .ptr }
  slots := []
  params := []
  entry := 0
  blocks := [(0, rCPBlock)]

def unitR : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := []
  decls := []
  funcs := [rPF, rAF, rC, rCP]

def FLR : FlatLayout where
  symAddr s := if s = ⟨none, "rp"⟩ then some 0x1000 else if s = ⟨none, "ra"⟩ then some 0x1010 else
    if s = ⟨none, "rc"⟩ then some 0x1020 else if s = ⟨none, "rcp"⟩ then some 0x1030 else none
  frame s := if s = ⟨none, "rp"⟩ ∨ s = ⟨none, "ra"⟩ ∨ s = ⟨none, "rc"⟩ ∨ s = ⟨none, "rcp"⟩ then some frame32
    else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- The environment calls `rp` with `0x1234` and 7: the activation starts
with `0x1234` in temporary 0 (`FTemps.start`), and `rp` returns it. -/
theorem resParam_callIn_temp : ∃ m, Star (flatLTS [unitR] FLR) (flatInit FLR m1)
    [.callIn 0x1000 [.mk 64 0x1234, .mk 32 7] [] 0x10000 0x20000, .retOut (some (.mk 64 0x1234)) m]
      (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
    ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  exact Star.event (.retOut (r := some ⟨.ptr, 0x1234⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _)
    (fun _ _ _ => rfl)) (.refl _)

/-- The environment calls `ra` with `0x1234` and 7: the slot holds the
second argument's bytes, 7 (the slot stores read the arguments after the
head, `Func.slotArgs`), and `ra` returns it. -/
theorem resParam_callIn_slot : ∃ m, Star (flatLTS [unitR] FLR) (flatInit FLR m1)
    [.callIn 0x1010 [.mk 64 0x1234, .mk 32 7] [] 0x10000 0x20000, .retOut (some (.mk 32 7)) m]
      (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
    ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent (.instr rfl) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 7⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _)
    (fun _ _ _ => rfl)) (.refl _)

/-- `rc` calls `ra` with `rp`'s address and 7: `ra` starts with it (`0x1000`)
in temporary 0 (`FTemps.start` of the call's arguments), stores only 7 to
its slot (`Func.slotArgs`), and returns it to `rc`, which returns it. -/
theorem resParam_internal : ∃ m, Star (flatLTS [unitR] FLR) (flatInit FLR m1)
    [.callIn 0x1020 [] [] 0x10000 0x20000, .retOut (some (.mk 32 7)) m] (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
    ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent (.call (.internal (gs := [unitR]) (FL := FLR) (s := ⟨none, "ra"⟩) (fl := frame32) rfl rfl rfl rfl
    rfl (by decide) (Nat.zero_le _) .plain rfl rfl)) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.retInternal (r := some ⟨.cint, 7⟩) rfl rfl (frameMem_refl _ _ _) rfl) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 7⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _)
    (fun _ _ _ => rfl)) (.refl _)

/-- `rcp` calls `rp` with `ra`'s address and 7: the internal step starts
`rp` with that address in temporary 0 (`FTemps.start`), which `rp`
returns to `rcp`, which returns it. -/
theorem resParam_internal_temp : ∃ m, Star (flatLTS [unitR] FLR) (flatInit FLR m1)
    [.callIn 0x1030 [] [] 0x10000 0x20000, .retOut (some (.mk 64 0x1010)) m] (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
    ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent (.call (.internal (gs := [unitR]) (FL := FLR) (s := ⟨none, "rp"⟩) (fl := frame32) rfl rfl rfl rfl
    rfl (by decide) (Nat.zero_le _) .plain rfl rfl)) ?_
  refine Star.silent (.retInternal (r := some ⟨.ptr, 0x1010⟩) rfl rfl (frameMem_refl _ _ _) rfl) ?_
  exact Star.event (.retOut (r := some ⟨.ptr, 0x1010⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _)
    (fun _ _ _ => rfl)) (.refl _)

/-- `FTemps.start` of `rc`'s call's arguments: `rp`'s address in temporary 0, and
the `.cint` temporary 1, another one, zero. -/
example : FTemps.start rAF.resParam [⟨.ptr, 0x1000⟩, ⟨.cint, 7⟩] .ptr 0 = 0x1000 ∧
    FTemps.start rAF.resParam [⟨.ptr, 0x1000⟩, ⟨.cint, 7⟩] .cint 1 = 0 := by decide

/-- With too little stack for the frame, the same call in, of the full
ABI shape, faults. -/
theorem resParam_callIn_low_faults :
    (flatLTS [unitR] FLR).step (flatInit FLR m1) (some (.callIn 0x1000 [.mk 64 0x1234, .mk 32 7] [] 0x10000 0x10010))
      .fault :=
  .callInFault (sp' := 0x10010) notInternal_nil rfl rfl ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩ rfl
    ⟨by decide, by decide, by decide⟩ rfl (by decide)

/-- With exactly the frame's 32 bytes of stack the same call in runs and
does not fault. -/
theorem resParam_callIn_fit : (∃ m', (flatLTS [unitR] FLR).step (flatInit FLR m1)
    (some (.callIn 0x1000 [.mk 64 0x1234, .mk 32 7] [] 0x10000 0x10020))
    (.run ⟨0, rPF, frame32, 0x10020, 0x20000, FTemps.start rPF.resParam [⟨.ptr, 0x1234⟩, ⟨.cint, 7⟩], [], 0x10000, [],
      0⟩ [] (.ret (some ⟨_, .temp rp⟩)) [] m')) ∧
    ¬ (flatLTS [unitR] FLR).step (flatInit FLR m1)
      (some (.callIn 0x1000 [.mk 64 0x1234, .mk 32 7] [] 0x10000 0x10020)) .fault := by
  refine ⟨⟨_, .callIn (sp' := 0x10020) (sp := 0x20000) (h := []) (u := 0) (fn := rPF) (fl := frame32)
    notInternal_nil rfl rfl ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl⟩, fun h => ?_⟩
  cases h with
  | callInFault _ hf _ _ _ _ hfr hlt =>
    rw [show findByAddr [unitR] FLR 0x1000 = some (0, rPF) from rfl] at hf
    cases hf
    rw [show FLR.frame (symOfRef 0 rPF.name) = some frame32 from rfl] at hfr
    cases hfr
    exact absurd hlt (by decide)

/-- With too little stack, a call in of the wrong ABI shape (no head, or
an SSE head for the pointer) does not fault: the shape is checked
first (`ofAbiList`). -/
theorem resParam_callIn_low_shape :
    ¬ (flatLTS [unitR] FLR).step (flatInit FLR m1) (some (.callIn 0x1000 [.mk 32 7] [] 0x10000 0x10010)) .fault ∧
    ¬ (flatLTS [unitR] FLR).step (flatInit FLR m1)
      (some (.callIn 0x1000 [.sse 64 0x1234, .mk 32 7] [] 0x10000 0x10010)) .fault := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · cases h with
    | callInFault _ hf _ _ hv _ _ _ =>
      rw [show findByAddr [unitR] FLR 0x1000 = some (0, rPF) from rfl] at hf
      cases hf
      revert hv
      simp [Cfg.Func.paramTys, rPF, rFun, ofAbiList, ofAbi]

/-- `double e2(long, double);` -/
def e2Sig : Sig := { params := [.int .b64 true, .flt .f64], ret := some (.flt .f64) }

def cx : Temp (.flt .f64) := ⟨0⟩

def cBlock : Block :=
  { params := [],
    body := [.op (.call (some ⟨_, cx⟩) (.direct ⟨"e2", false⟩) e2Sig
      [⟨.int .b64 true, .const (w := .b64) (s := true) 5⟩, ⟨.flt .f64, .fconst (f := .f64) 0x7FF4000000000001⟩])],
    term := .ret (some ⟨_, .temp cx⟩) }

/-- `double c(void) { return e2(5, sNaN); }`, with `e2` external. -/
def cFun : Func where
  name := { name := "c" }
  sig := { params := [], ret := some (.flt .f64) }
  slots := []
  params := []
  entry := 0
  blocks := [(0, cBlock)]

def unitC : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := []
  decls := [⟨⟨"e2", false⟩, e2Sig, false⟩]
  funcs := [cFun]

def FLC : FlatLayout where
  symAddr s := if s = ⟨none, "c"⟩ then some 0x1000 else if s = ⟨none, "e2"⟩ then some 0x1030 else none
  frame s := if s = ⟨none, "c"⟩ then some { size := 16, outArea := 0, slotOff := fun _ => none } else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- An outbound call with an INTEGER and an SSE argument, in order and of
their classes (`.mk 64 5`, then the signalling NaN's bits as `.sse 64`),
and an SSE result that the caller keeps in its temporary and returns (a
capped raw-semantics fixture: its 16-byte frame puts the return address
in the argument window, outside `FrameLayout.WF.out`):
the environment's `.sse 64` bits come back out unchanged (`FVal.abi`,
`ofAbiRet`, `setDst`). -/
theorem flt_ext_call_roundtrip : ∃ m, Star (flatLTS [unitC] FLC) (flatInit FLC m1)
    [.callIn 0x1000 [] [] 0x10000 0x20000, .extCall "e2" [.mk 64 5, .sse 64 0x7FF4000000000001] 0x20000,
      .extRet (some (.sse 64 0x7FF8000000000042)) [], .retOut (some (.sse 64 0x7FF8000000000042)) m]
    (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
    ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.event (.call (.external (s := ⟨none, "e2"⟩)
    (vs := [⟨.int .b64 true, 5⟩, ⟨.flt .f64, 0x7FF4000000000001⟩]) rfl rfl rfl
    (by intro ds hds d hd _; simp [unitC] at hds; subst hds; simp at hd; subst hd; rfl) rfl)) ?_
  refine Star.event (.extRet ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩ rfl rfl) ?_
  exact Star.event (.retOut (r := some ⟨.flt .f64, 0x7FF8000000000042⟩) notInternal_nil rfl rfl
    (frameMem_refl _ _ _) (fun _ _ _ => rfl)) (.refl _)

/-- The external call's return resumes `c` with its own frame: base
`0x20000` and stack pointer `0x1FFF0`. -/
theorem flt_ext_call_resume : ∃ a m, Star (flatLTS [unitC] FLC) (flatInit FLC m1)
    [.callIn 0x1000 [] [] 0x10000 0x20000, .extCall "e2" [.mk 64 5, .sse 64 0x7FF4000000000001] 0x20000,
      .extRet (some (.sse 64 0x7FF8000000000042)) []]
    (.run a [] cBlock.term [] m) ∧ a.base = 0x20000 ∧ a.sp = 0x1FFF0 := by
  apply Exists.intro; apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · refine Star.event (.callIn (sp' := 0x20000) notInternal_nil rfl rfl
      ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
      rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
    refine Star.event (.call (.external (s := ⟨none, "e2"⟩)
      (vs := [⟨.int .b64 true, 5⟩, ⟨.flt .f64, 0x7FF4000000000001⟩]) rfl rfl rfl
      (by intro ds hds d hd _; simp [unitC] at hds; subst hds; simp at hd; subst hd; rfl) rfl)) ?_
    exact Star.event (.extRet ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩ rfl rfl) (.refl _)
  all_goals rfl

/-- The activation of `g` at frame base `0x20000`. -/
def gAct : FAct := ⟨0, gFun, frame16, 0x20000, 0x20000, FTemps.zero, [], 0x20000 - 16, [], 0⟩

/-- `g`'s activation with a 128-byte outgoing area below its slot and
return address, as a frame of a function that calls out: the pending
call's argument window `[0x1FF60, 0x1FFE8)` leaves the return address
`0x1FFF8` reserved. -/
def gActP : FAct :=
  { gAct with fl := { size := 0x98, outArea := 128, slotOff := fun s => if s = 0 then some 12 else none }, sp := 0x20000 - 0x98 }

/-- A conversion between the formats keeps a quiet NaN's payload as far
as it fits, as `cvtss2sd` and `cvtsd2ss` do: `float` payload `0x123`
widens to the `double` payload `0x123 << 29` and narrows back, while
narrowing drops the low 29 bits of a `double` payload, so
`0x7FF8000000000001` narrows to `0x7FC00000` (`fconvBits` through
`FAct.instr`). -/
theorem fconv_nan_payload :
    (gAct.instr FL1 (fun _ => true) (fun _ => true) m1
      (.fconv (⟨0⟩ : Temp (.flt .f64)) (.fconst (f := .f32) 0x7FC00123))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f64))) = some 0x7FF8002460000000 ∧
    (gAct.instr FL1 (fun _ => true) (fun _ => true) m1
      (.fconv (⟨0⟩ : Temp (.flt .f32)) (.fconst (f := .f64) 0x7FF8002460000000))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f32))) = some 0x7FC00123 ∧
    (gAct.instr FL1 (fun _ => true) (fun _ => true) m1
      (.fconv (⟨0⟩ : Temp (.flt .f32)) (.fconst (f := .f64) 0x7FF8000000000001))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f32))) = some 0x7FC00000 := by decide +kernel

/-- `(float)1e300` is `+inf` (`cvtsd2ss` overflows to an infinity; Annex
F.3), as in the block semantics (`lc_fconv_overflow`). -/
theorem fconv_overflow :
    (gAct.instr FL1 (fun _ => true) (fun _ => true) m1
      (.fconv (⟨0⟩ : Temp (.flt .f32)) (.fconst (f := .f64) 0x7E37E43C8800759C))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f32))) = some 0x7F800000 := by decide +kernel

/-- Of two quiet NaNs, flat addition returns the first operand's
(`addsd` keeps its destination's NaN): either is permitted by the C view,
so only this test, not the bridge, fixes the operand order through
`FAct.instr`. -/
theorem farith_nan_first :
    (gAct.instr FL1 (fun _ => true) (fun _ => true) m1
      (.farith (⟨0⟩ : Temp (.flt .f64)) .add (.fconst 0x7FF8000000000001) (.fconst 0x7FF8000000000002))).map
      (fun p => p.1.get (⟨0⟩ : Temp (.flt .f64))) = some 0x7FF8000000000001 := by decide +kernel

/-- `unsigned f : 3` (`bfU3`) and `signed f : 3` (`bfS3`) at bits 4 to 6
of the first byte of `g`'s slot; `bfAfterStore i`: `i` after the store
of 13 to `bfU3`, with the temporaries the store returns, from temporary
7 holding 42. -/
def bfU3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, false⟩
def bfS3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, true⟩

def gAct7 : FAct := { gAct with temps := FTemps.zero.set (⟨7⟩ : Temp .cint) 42 }

def bfAfterStore (i : Instr) : Option (FTemps × FMem) :=
  (gAct7.instr FL1 (fun _ => false) (fun _ => false) m1
    (.bfstore (.slot 0) (.const (s := true) (w := .b32) 13) bfU3 4 false)).bind fun p =>
      { gAct7 with temps := p.1 }.instr FL1 (fun _ => false) (fun _ => false) p.2 i

/-- The flat bit-field accesses (docs/design/BITFIELDS.md, BF-1,
`FAct.instr`): storing 13 into `bfU3` writes 13 modulo 8 at bits 4 to 6
of the zero byte, which becomes `0x50` (a byte load reads it), and keeps
the temporaries; `bfU3` reads 5 back, and `bfS3`, the same bits as a
signed field, `-3`. -/
theorem bf_flat_store_load :
    (bfAfterStore (.load (t := .int .b8 false) ⟨1⟩ (.slot 0) 1 .plain)).map
        (fun p => (p.1.get (⟨1⟩ : Temp (.int .b8 false)) : BitVec 8)) = some 0x50 ∧
      (bfAfterStore (.load (t := .int .b8 false) ⟨1⟩ (.slot 0) 1 .plain)).map
        (fun p => (p.1.get (⟨7⟩ : Temp .cint) : BitVec 32)) = some 42 ∧
      (bfAfterStore (.bfload (w := .b32) (s := true) ⟨0⟩ (.slot 0) bfU3 4)).map
        (fun p => (p.1.get (⟨0⟩ : Temp .cint) : BitVec 32)) = some 5 ∧
      (bfAfterStore (.bfload (w := .b32) (s := true) ⟨0⟩ (.slot 0) bfS3 4)).map
        (fun p => (p.1.get (⟨0⟩ : Temp .cint) : BitVec 32)) = some (BitVec.ofInt 32 (-3)) := by
  decide +kernel

/-- A field of 5 bits from bit 14 (`bfW5`, signed `bfW5s`): its bytes are
bytes 1 and 2 of the structure (`C.bfCoverOff`, `C.bfCoverLen`); a
12-bit field from bit 0 (`bf12`). -/
def bfW5 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 14, 5, false⟩
def bfW5s : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 14, 5, true⟩
def bf12 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 0, 12, false⟩

/-- `i` after the bit-field store `st` to `g`'s slot, which holds zero
(`bfAfter0`), or after an ordinary store of `0xFFFFFFFF` to it, then
`st` (`bfAfter1`); `ld32 r`: the slot's word, as `r` gives it. -/
def bfAfter0 (st i : Instr) : Option (FTemps × FMem) :=
  (gAct.instr FL1 (fun _ => false) (fun _ => false) m1 st).bind fun p =>
    gAct.instr FL1 (fun _ => false) (fun _ => false) p.2 i

def bfAfter1 (st i : Instr) : Option (FTemps × FMem) :=
  (gAct.instr FL1 (fun _ => false) (fun _ => false) m1
    (.store (.slot 0) (.const (s := false) (w := .b32) 0xFFFFFFFF) 4)).bind fun p =>
  (gAct.instr FL1 (fun _ => false) (fun _ => false) p.2 st).bind fun p =>
    gAct.instr FL1 (fun _ => false) (fun _ => false) p.2 i

def w32 : Instr := .load (t := .int .b32 false) ⟨1⟩ (.slot 0) 4 .plain

def ld32 (r : Option (FTemps × FMem)) : Option (BitVec 32) :=
  r.map fun p => (p.1.get (⟨1⟩ : Temp (.int .b32 false)) : BitVec 32)

def ldI (r : Option (FTemps × FMem)) : Option (BitVec 32) :=
  r.map fun p => (p.1.get (⟨0⟩ : Temp .cint) : BitVec 32)

def stW5 : Instr := .bfstore (.slot 0) (.const (s := true) (w := .b32) 0x15) bfW5 4 false

/-- **A field across two bytes, at an offset, between set bits**: storing
`0x15` into `bfW5` of the all-ones word replaces bits 14 to 18 only
(the word becomes `0xFFFD7FFF`); `bfW5` reads `0x15` back and `bfW5s`
`-11`. **The stored value is read at its own signedness** (`ival`):
the `signed char` `-1` stored into the 12-bit field of a zero word writes
`0xFFF`, the `unsigned char` 255 writes `0x0FF`. -/
theorem bf_flat_wide :
    ld32 (bfAfter1 stW5 w32) = some 0xFFFD7FFF ∧
      ldI (bfAfter1 stW5 (.bfload (w := .b32) (s := true) ⟨0⟩ (.slot 0) bfW5 4)) = some 0x15 ∧
      ldI (bfAfter1 stW5 (.bfload (w := .b32) (s := true) ⟨0⟩ (.slot 0) bfW5s 4)) = some (BitVec.ofInt 32 (-11)) ∧
      ld32 (bfAfter0 (.bfstore (.slot 0) (.const (s := true) (w := .b8) 0xFF) bf12 4 false) w32) = some 0x00000FFF ∧
      ld32 (bfAfter0 (.bfstore (.slot 0) (.const (s := false) (w := .b8) 0xFF) bf12 4 false) w32) = some 0x000000FF := by
  decide +kernel

/-- An activation whose temporary 5 holds the address `x`; every byte
mapped (`fullMem`), or only `0x100` (`oneMem`). -/
def gAt (x : BitVec 64) : FAct := { gAct with temps := FTemps.zero.set (⟨5⟩ : Temp .ptr) x }
def fullMem : FMem := fun _ => some 0
def oneMem : FMem := fun a => if a = 0x100 then some 0 else none

/-- `bfW8`: 8 bits from bit 4, in bytes 0 and 1. -/
def bfW8 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 8, false⟩

def bfL8 : Instr := .bfload (w := .b32) (s := true) ⟨0⟩ (.temp ⟨5⟩) bfW8 4
def bfS8 (init : Bool) : Instr := .bfstore (.temp ⟨5⟩) (.const (s := true) (w := .b32) 0xAB) bfW8 4 init

/-- **The flat checks of a bit-field access**, at the last of its two
bytes: a reserved byte (`R`) refuses the load, the store and the
initialisation; a byte a store may not write (`W`) refuses the store and
the initialisation but not the load; an unmapped one refuses all three;
and bytes running past `2 ^ 64` refuse all three. An initialisation
writes as a store does. -/
theorem bf_flat_checks :
    (gAt 0x100).instr FL1 (fun a => a = 0x101) (fun _ => false) fullMem bfL8 = none ∧
      (gAt 0x100).instr FL1 (fun a => a = 0x101) (fun _ => false) fullMem (bfS8 false) = none ∧
      (gAt 0x100).instr FL1 (fun a => a = 0x101) (fun _ => false) fullMem (bfS8 true) = none ∧
      ((gAt 0x100).instr FL1 (fun _ => false) (fun a => a = 0x101) fullMem bfL8).isSome ∧
      (gAt 0x100).instr FL1 (fun _ => false) (fun a => a = 0x101) fullMem (bfS8 false) = none ∧
      (gAt 0x100).instr FL1 (fun _ => false) (fun a => a = 0x101) fullMem (bfS8 true) = none ∧
      (gAt 0x100).instr FL1 (fun _ => false) (fun _ => false) oneMem bfL8 = none ∧
      (gAt 0x100).instr FL1 (fun _ => false) (fun _ => false) oneMem (bfS8 false) = none ∧
      (gAt 0x100).instr FL1 (fun _ => false) (fun _ => false) oneMem (bfS8 true) = none ∧
      (gAt 0xFFFFFFFFFFFFFFFF).instr FL1 (fun _ => false) (fun _ => false) fullMem bfL8 = none ∧
      (gAt 0xFFFFFFFFFFFFFFFF).instr FL1 (fun _ => false) (fun _ => false) fullMem (bfS8 false) = none ∧
      (gAt 0xFFFFFFFFFFFFFFFF).instr FL1 (fun _ => false) (fun _ => false) fullMem (bfS8 true) = none ∧
      ((gAt 0x100).instr FL1 (fun _ => false) (fun _ => false) fullMem (bfS8 true)).map
        (fun p => (p.2 0x100, p.2 0x101, p.2 0x102)) = some (some 0xB0, some 0x0A, some 0) := by
  decide +kernel

/-- The byte after `g`'s slot is its return address: storing to it is
undefined. -/
theorem store_retaddr_wrong : Star (flatLTS [unit1] FL1)
    (.run gAct [.op (.ptrAdd ⟨1⟩ (.slot 0) (.const 4) 1 none),
      .op (.store (Expr.temp ⟨1⟩) (Expr.const (w := .b8) (s := false) 0) 1), .free [0]] (.ret none) [] m1) [] .wrong := by
  refine Star.silent (.instr rfl) ?_
  exact Star.silent (.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl) (.refl _)

/-- A load from an unmapped address is undefined. -/
theorem load_unmapped_wrong : Star (flatLTS [unit1] FL1)
    (.run gAct [.op (.ptrAdd ⟨1⟩ .null (.const 0x100) 1 none), .op (.load (ti 2) (.temp ⟨1⟩) 4 .plain)] (.ret none) [] m1)
    [] .wrong := by
  refine Star.silent (.instr rfl) ?_
  exact Star.silent (.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl) (.refl _)

/-- A call in with the stack pointer 16 bytes above the stack's bottom
cannot hold `f`'s 32-byte frame: the probe faults. -/
theorem callIn_low_faults : (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.callIn 0x1000 [] [] 0x10000 0x10010)) .fault :=
  .callInFault (sp' := 0x10010) notInternal_nil rfl rfl (envResp_nil _ _ _ _) rfl
    ⟨by decide, by decide, by decide⟩ rfl (by decide)

/-- A call in that leaves exactly `f`'s 32-byte frame above the stack's
bottom does not fault: `f` runs at frame base `0x10020` with stack
pointer `0x10000`, saving the environment's bound `0x20000`. -/
theorem callIn_low_ok_not_fault : (∃ m', (flatLTS [unit1] FL1).step (flatInit FL1 m1)
    (some (.callIn 0x1000 [] [] 0x10000 0x10020))
    (.run ⟨0, fFun, frame32, 0x10020, 0x20000, FTemps.zero, [], 0x10000, [], 0⟩ fBody fTerm [] m')) ∧
    ¬ (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.callIn 0x1000 [] [] 0x10000 0x10020)) .fault := by
  refine ⟨⟨_, .callIn (sp' := 0x10020) (sp := 0x20000) (h := []) (u := 0) (fn := fFun) (fl := frame32)
    notInternal_nil rfl rfl (envResp_nil _ _ _ _)
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl⟩, fun h => ?_⟩
  cases h with
  | callInFault _ hf _ _ _ _ hfr hlt =>
    rw [show findByAddr [unit1] FL1 0x1000 = some (0, fFun) from rfl] at hf
    cases hf
    rw [show FL1.frame (symOfRef 0 fFun.name) = some frame32 from rfl] at hfr
    cases hfr
    exact absurd hlt (by decide)

/-- A caller suspended at a call into a variadic function (varargs-defs
1a-ii), with a 128-byte outgoing area and an aligned stack pointer
`0x1FF60`, where the callee's overflow area of `n` bytes is
(`FAct.vaOut`). -/
def vaCaller (n : Nat) : FAct :=
  { gAct with
    fl := { size := 0xA0, outArea := 128, slotOff := fun s => if s = 0 then some 12 else none }
    sp := 0x20000 - 0xA0
    vaOut := n }

/-- The variadic callee, an IR function with no named parameters (so the
fixed offsets `fvaFixed []`), no slots and an empty body, whose frame base is its caller's
aligned stack pointer, waiting on a call out: a 320-byte frame, its
register save area at offset `0xC0` (`[0x1FEA0, 0x1FF50)`) and its own
128-byte outgoing area at the bottom (`[0x1FE20, 0x1FEA0)`), disjoint as
`FrameLayout.WF.va` asks (`0xC0 % 16 = 0`, `176 + 16 ≤ 0xC0`,
`0xC0 + 128 ≤ 0x140`). -/
def vaCallee : FAct :=
  { gAct with
    fn := { gFun with va := some (fvaFixed []), slots := [], blocks := [(0, { params := [], body := [], term := .ret none })] }
    fl := { size := 0x140, outArea := 128, slotOff := fun _ => none, vaOff := some 0xC0 }
    base := 0x1FF60
    callerSp := 0x1FF60
    sp := 0x1FF60 - 0x140 }

/-- The same callee, not variadic (the control). -/
def plainCallee : FAct := { vaCallee with fn := { vaCallee.fn with va := none } }

/-- The call stack of `vaCallee` waiting on a call out, suspended in a
caller recording an overflow area of `n` bytes. -/
def vaStk (c : FAct) (n : Nat) : List FFrame :=
  [.pending c none none "e" [] (.ret none), .internal (vaCaller n) none [] (.ret none)]

/-- **A variadic callee's overflow area is not reserved from the
environment** (the predicate checked is `envReserved`; the read itself,
through the call that records the area, is `va_ovf_env_read_run`): while
the callee waits on a call out (`vprintf` reading its `va_list`, say), the
area's bytes at the caller's stack pointer are not reserved, where the
same byte of a caller recording no area is; nor are the bytes of the
callee's register save area, first to last, which lie outside the pending
call's argument window: the same bytes of the callee as a function that
is not variadic are reserved, as is the byte just above the area,
`0x1FF50`, padding below the callee's return-address header (which starts
at `0x1FF58`). -/
theorem va_ovf_env_read_unreserved :
    vaCallee.fl.size % 16 = 0 ∧ 0xC0 % 16 = 0 ∧ C.vaRegSaveSize + 16 ≤ 0xC0 ∧ 0xC0 + 128 ≤ vaCallee.fl.size ∧
      envReserved FL1 (vaStk vaCallee 8) 0x1FF60 = false ∧
      envReserved FL1 (vaStk vaCallee 8) (0x1FF60 + 7) = false ∧
      envReserved FL1 (vaStk vaCallee 8) (0x1FF60 + 8) = true ∧
      envReserved FL1 (vaStk vaCallee 0) 0x1FF60 = true ∧
      envReserved FL1 (vaStk vaCallee 8) (0x1FF60 - 0xC0) = false ∧
      envReserved FL1 (vaStk vaCallee 8) (0x1FF60 - 0xC0 + C.vaRegSaveSize - 1) = false ∧
      envReserved FL1 (vaStk plainCallee 8) (0x1FF60 - 0xC0) = true ∧
      envReserved FL1 (vaStk plainCallee 8) (0x1FF60 - 0xC0 + C.vaRegSaveSize - 1) = true ∧
      envReserved FL1 (vaStk vaCallee 8) (0x1FF60 - 0xC0 + C.vaRegSaveSize) = true := by
  decide

/-- At a wait state during a call from `g`, the environment reads `g`'s
return address: a contract violation. -/
theorem env_read_reserved_bad :
    (flatLTS [unit1] FL1).step (.wait [.pending gActP none none "e" [] (.ret none)] m1 gActP.sp [])
      (some (.extRet none [.read (0x20000 - 8) 0])) .envWrong :=
  .envWrong (by
    simp only [EnvWrong, EnvRespBad]
    exact ⟨_, _, _, _, _, _, _, rfl, trivial, Or.inl ⟨m1, scribble_refl _ _ _, .readBad (by decide)⟩⟩)

/-- `exit` carries the environment's operations: an `exit` that reads a
reserved byte is a contract violation, and one with permitted operations
halts. -/
theorem exit_read_reserved_bad :
    (flatLTS [unit1] FL1).step (.wait [.pending gActP none none "e" [] (.ret none)] m1 gActP.sp [])
      (some (.exit 0 [.read (0x20000 - 8) 0])) .envWrong :=
  .envWrong (by
    simp only [EnvWrong, EnvRespBad]
    exact ⟨m1, scribble_refl _ _ _, .readBad (by decide)⟩)

theorem exit_halts : (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.exit 0 [])) .halted :=
  .exit (envResp_nil _ _ _ _)

/-- The environment's output and input do not touch memory: an `exit`
that writes a byte to `stdout` halts, and one that writes a byte and then
reads a reserved byte is a contract violation. -/
theorem exit_output_halts :
    (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.exit 0 [.output 1 65, .input 0 10])) .halted :=
  .exit ⟨m1, m1, scribble_refl _ _ _, .output (.input .nil), scribble_refl _ _ _⟩

theorem output_read_reserved_bad :
    (flatLTS [unit1] FL1).step (.wait [.pending gActP none none "e" [] (.ret none)] m1 gActP.sp [])
      (some (.extRet none [.output 1 65, .read (0x20000 - 8) 0])) .envWrong :=
  .envWrong (by
    simp only [EnvWrong, EnvRespBad]
    exact ⟨_, _, _, _, _, _, _, rfl, trivial, Or.inl ⟨m1, scribble_refl _ _ _, .output (.readBad (by decide))⟩⟩)

/-- An allocation by the environment over the 16 bytes below the stack
(the guard's top) is a violation (one in the free stack is a stack
buffer it announces, `env_alloc_free_stack_ok`). -/
theorem env_alloc_stack_bad :
    (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.callIn 0x1000 [] [.alloc 0xFFF0 16] 0x10000 0x20000)) .envWrong :=
  .envWrong (by
    simp only [EnvWrong, EnvRespBad]
    exact ⟨notInternal_nil, (by first | exact .inl rfl | exact .inr (.inr ⟨_, _, rfl, rfl, rfl⟩)), Or.inl ⟨m1, scribble_refl _ _ _, .allocBad ⟨0, by decide, Or.inl (by decide)⟩⟩⟩)

/-- Mapped memory the units do not own may hold an environment object. -/
def m2 : FMem := fun a => if 0x8000 ≤ a ∧ a < 0x20000 then some 0 else none

/-- A call in at an address where no unit defines a function is a contract violation, after
permitted operations; with operations that are neither permitted nor
rejected (a read of `0xFFF0`, just below the stack and so not private,
which holds 0, seeing 1) the response is impossible: no violation. -/
theorem callIn_unknown_bad :
    (flatLTS [unit1] FL1).step (flatInit FL1 m2) (some (.callIn 0x3000 [] [] 0x10000 0x20000)) .envWrong :=
  .envWrong ⟨notInternal_nil, (by first | exact .inl rfl | exact .inr (.inr ⟨_, _, rfl, rfl, rfl⟩)), Or.inr (Or.inl ⟨m2, envResp_nil _ _ _ _, rfl⟩)⟩

theorem callIn_unknown_impossible :
    ¬ (flatLTS [unit1] FL1).step (flatInit FL1 m2) (some (.callIn 0x3000 [] [.read 0xFFF0 1] 0x10000 0x20000)) .envWrong := by
  intro h
  cases h with
  | envWrong hw =>
    have hm : ∀ m₁, Scribble (FL1.Private (symsOf [unit1]) []) (EnvFree FL1.stackLo FL1.top FL1.top (pendSps []) []) m2 m₁ →
        m₁ 0xFFF0 = some 0 :=
      fun m₁ he => ((he 0xFFF0).2 (by simp [EnvFree, below, FL1, inWindows, pendSps]) (fun hp => hp.2.1 (by simp [FL1]))).trans (by simp [m2])
    obtain ⟨-, -, ⟨mh, he, hb⟩ | ⟨m', ⟨mh, m₂, he, ho, -⟩, -⟩ | ⟨u, fn, m', hf, -⟩ | ⟨u, fn, m', hf, -⟩⟩ := hw
    · cases hb with
      | readBad h => rcases h with h | h
                     · simp [envReserved, stackReserved] at h
                     · rw [hm mh he] at h; cases h
      | read _ h => rw [hm mh he] at h; cases h
    · cases ho with
      | read _ h => rw [hm mh he] at h; cases h
    · cases hf
    · cases hf

theorem env_alloc_heap_ok : EnvResp [unit1] FL1 [] 0x20000 m2 [] [.alloc 0x8000 16] m2 := by
  refine ⟨m2, m2, scribble_refl _ _ _, .alloc (fun i hi => ⟨?_, by simp [m2]; omega⟩) .nil, scribble_refl _ _ _⟩
  rintro (⟨h1, -⟩ | ⟨u, g, y, a, hg, hy, -⟩ | ⟨u, f, hf, ha⟩)
  · simp [FL1] at h1; omega
  · rcases u with _ | u <;> simp at hg; subst hg; simp [unit1] at hy
  · have : (u, f) = (0, fFun) ∨ (u, f) = (0, gFun) ∨ (u, f) = (0, hFun) := by
      simpa [funcsOf, unit1, List.zipIdx] using hf
    rcases this with h | h | h <;> cases h <;>
      simp [FL1, symOfRef, fFun, gFun, hFun, fSym, gSym, hSym] at ha <;> omega

/-- An allocation in the free stack is a stack buffer the environment
announces. -/
theorem env_alloc_free_stack_ok : EnvResp [unit1] FL1 [] 0x20000 m1 [] [.alloc 0x18000 16] m1 := by
  refine ⟨m1, m1, scribble_refl _ _ _, .alloc (fun i hi => ⟨?_, by simp [m1]; omega⟩) .nil, scribble_refl _ _ _⟩
  rintro (⟨-, h1⟩ | ⟨u, g, y, a, hg, hy, -⟩ | ⟨u, f, hf, ha⟩)
  · simp [FL1] at h1; omega
  · rcases u with _ | u <;> simp at hg; subst hg; simp [unit1] at hy
  · have : (u, f) = (0, fFun) ∨ (u, f) = (0, gFun) ∨ (u, f) = (0, hFun) := by
      simpa [funcsOf, unit1, List.zipIdx] using hf
    rcases this with h | h | h <;> cases h <;>
      simp [FL1, symOfRef, fFun, gFun, hFun, fSym, gSym, hSym] at ha <;> omega

/-! ### Operations during a pending external call, and calls by address -/

/-- During `g`'s call of `e` the environment may make operations and
keep control (`envStep`): the call stays pending ... -/
def gPend : List FFrame := [.pending gActP none none "e" [] (.ret none)]

theorem envStep_output :
    (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.output 1 65])) (.wait gPend m1 gActP.sp []) :=
  .envStep ⟨m1, m1, scribble_refl _ _ _, .output .nil, scribble_refl _ _ _⟩

/-- ... with the allocations its operations record ... -/
theorem envStep_alloc_heap :
    (flatLTS [unit1] FL1).step (.wait gPend m2 gActP.sp []) (some (.envStep [.alloc 0x8000 16]))
      (.wait gPend m2 gActP.sp [(0x8000, 0x8010)]) := by
  refine .envStep ⟨m2, m2, scribble_refl _ _ _,
    .alloc (fun i hi => ⟨?_, by simp [m2]; omega⟩) .nil, scribble_refl _ _ _⟩
  rintro (⟨h1, -⟩ | ⟨u, g, y, a, hg, hy, -⟩ | ⟨u, f, hf, ha⟩)
  · simp [FL1] at h1; omega
  · rcases u with _ | u <;> simp at hg; subst hg; simp [unit1] at hy
  · have : (u, f) = (0, fFun) ∨ (u, f) = (0, gFun) ∨ (u, f) = (0, hFun) := by
      simpa [funcsOf, unit1, List.zipIdx] using hf
    rcases this with h | h | h <;> cases h <;>
      simp [FL1, symOfRef, fFun, gFun, hFun, fSym, gSym, hSym] at ha <;> omega

/-- ... an impermissible operation there breaks the contract ... -/
theorem envStep_read_reserved_bad :
    (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read (0x20000 - 8) 0])) .envWrong :=
  .envWrong ⟨_, _, _, _, _, _, _, rfl, ⟨m1, scribble_refl _ _ _, .readBad (by decide)⟩⟩

/-- The pending call's argument window ends at `0x1FFE8`: the environment
may read its last byte `0x1FFE7`, and not the frame byte `0x1FFE8`. -/
theorem envStep_window_end :
    (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read 0x1FFE7 0]))
        (.wait gPend m1 gActP.sp []) ∧
      (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read 0x1FFE8 0])) .envWrong :=
  ⟨.envStep ⟨m1, m1, scribble_refl _ _ _, .read (by decide) rfl .nil, scribble_refl _ _ _⟩,
    .envWrong ⟨_, _, _, _, _, _, _, rfl, ⟨m1, scribble_refl _ _ _, .readBad (by decide)⟩⟩⟩

/-- ... and without a pending external call there is no `envStep`. -/
theorem envStep_needs_pending (s : FState) : ¬ (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.envStep [])) s := by
  intro h
  cases h with
  | envWrong hw => obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hw; cases h

/-- The environment calls by address: at the address of the external `e`,
which no unit defines, the call in is a contract violation. -/
theorem callIn_decl_addr_bad :
    (flatLTS [unit1] FL1).step (flatInit FL1 m1) (some (.callIn 0x1030 [] [] 0x10000 0x20000)) .envWrong :=
  .envWrong ⟨notInternal_nil, (by first | exact .inl rfl | exact .inr (.inr ⟨_, _, rfl, rfl, rfl⟩)), Or.inr (Or.inl ⟨m1, envResp_nil _ _ _ _, rfl⟩)⟩

/-- `h`'s activation at frame base `0x20000`. -/
def hAct : FAct := ⟨0, hFun, { size := 16, outArea := 0, slotOff := fun _ => none }, 0x20000, 0x20000, FTemps.zero, [], 0x20000 - 16, [], 0⟩

/-- `h` calls `f`: `f`'s frame base is `frameBase` of `h`'s stack pointer. -/
theorem internal_call_base : ∃ m', (flatLTS [unit1] FL1).step (.run hAct hBody hTerm [] m1)
    none (.run ⟨0, fFun, frame32, 0x20000 - 16, 0x20000 - 16, FTemps.zero, [], 0x20000 - 16 - 32, [], 0⟩ fBody fTerm
      [.internal hAct (some ⟨.cint, ti 0⟩) [hCallE] hTerm] m') :=
  ⟨_, .call (.internal (gs := [unit1]) (FL := FL1) (a := hAct) (s := fSym) (fl := frame32) rfl rfl rfl rfl rfl
    (by decide) (Nat.zero_le _) .plain rfl rfl)⟩

/-- `f` returns into `h`, which resumes with its own stack pointer
`0x1FFF0`, not `f`'s. -/
theorem internal_return_sp : ∃ a m, Star (flatLTS [unit1] FL1) (.run hAct hBody hTerm [] m1) []
    (.run a [hCallE] hTerm [] m) ∧ a.sp = 0x1FFF0 ∧ a.base = 0x20000 := by
  apply Exists.intro; apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · refine Star.silent (.call (.internal (gs := [unit1]) (FL := FL1) (a := hAct) (s := fSym) (fl := frame32) rfl rfl
      rfl rfl rfl (by decide) (Nat.zero_le _) .plain rfl rfl)) ?_
    refine Star.silent .alloc ?_
    refine Star.silent (.instr rfl) ?_
    refine Star.silent (.instr rfl) ?_
    refine Star.silent (.free rfl) ?_
    exact Star.silent (.retInternal (r := some ⟨.cint, 42⟩) rfl rfl (frameMem_refl _ _ _) rfl) (.refl _)
  all_goals rfl

/-- `h`'s call of the external `e` with argument 7 is the event
`extCall "e" [7 as 32 bits]`, and the environment then has control at
`h`'s stack pointer (a capped raw-semantics fixture: its 16-byte frame
puts the return address in the argument window, outside
`FrameLayout.WF.out`). -/
theorem ext_call_event : (flatLTS [unit1] FL1).step (.run hAct [hCallE] hTerm [] m1)
    (some (.extCall "e" [.mk 32 7] 0x20000))
    (.wait [.pending hAct (some ⟨.cint, ti 1⟩) (some .cint) "e" [] hTerm] m1 (0x20000 - 16) []) :=
  .call (.external (s := ⟨none, "e"⟩) (vs := [⟨.cint, 7⟩]) rfl rfl rfl (by intro ds hds d hd _; simp [unit1] at hds; subst hds; simp at hd; subst hd; rfl) rfl)

/-! ### Read-only objects and unmapped memory -/

/-- `static const int k = 0;`-like: a read-only object the unit defines. -/
def kGlobal : Lc.Global := { name := ⟨"k", false⟩, size := 4, align := 4, readOnly := true, init := some #[] }

def unit2 : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := [kGlobal]
  decls := []
  funcs := [fFun]

def FL2 : FlatLayout where
  symAddr s := if s = fSym then some 0x1000 else if s = ⟨none, "k"⟩ then some 0x9000 else none
  frame s := if s = fSym then some frame32 else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- The stack and the object `k` are mapped. -/
def m3 : FMem := fun a => if 0x8000 ≤ a ∧ a < 0x20000 then some 0 else none

/-- A store to the read-only `k` is undefined (C11 6.7.3p6), although
its bytes are mapped. -/
theorem store_readonly_wrong : Star (flatLTS [unit2] FL2)
    (.run gAct [.op (.store (Expr.sym ⟨"k", false⟩) (Expr.const (w := .b32) (s := true) 1) 4)] (.ret none) [] m3)
    [] .wrong :=
  Star.silent (.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl) (.refl _)

/-- The environment writing `k` breaks its contract. -/
theorem env_write_readonly_bad :
    (flatLTS [unit2] FL2).step (flatInit FL2 m3) (some (.callIn 0x1000 [] [.write 0x9000 1] 0x10000 0x20000)) .envWrong :=
  .envWrong (by
    simp only [EnvWrong, EnvRespBad]
    exact ⟨notInternal_nil, (by first | exact .inl rfl | exact .inr (.inr ⟨_, _, rfl, rfl, rfl⟩)), Or.inl ⟨m3, scribble_refl _ _ _, .writeBad (Or.inr (Or.inl (by decide)))⟩⟩)

/-- The environment reading unmapped memory breaks its contract. -/
theorem env_read_unmapped_bad :
    (flatLTS [unit2] FL2).step (flatInit FL2 m3) (some (.callIn 0x1000 [] [.read 0x100 0] 0x10000 0x20000)) .envWrong :=
  .envWrong (by
    simp only [EnvWrong, EnvRespBad]
    exact ⟨notInternal_nil, (by first | exact .inl rfl | exact .inr (.inr ⟨_, _, rfl, rfl, rfl⟩)), Or.inl ⟨m3, scribble_refl _ _ _, .readBad (Or.inr (by decide))⟩⟩)

/-! ### Writable bytes -/

/-- A unit with the read-only `k` (4 bytes at `0x9000`), the writable `w`
(4 bytes at `0x9010`) and the declared external `y` (4 bytes at
`0x9020`), over memory mapped from `0x8000` to the top of the stack (so
the padding `[0x9004, 0x9010)` after `k` and the foreign bytes below
`0x9000` are mapped too). -/
def wGlobal : Lc.Global := { name := ⟨"w", false⟩, size := 4, align := 4, readOnly := false, init := some #[] }
def yGlobal : Lc.Global := { name := ⟨"y", false⟩, size := 4, align := 4, readOnly := false, init := none }

def unitW : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := [kGlobal, wGlobal, yGlobal]
  decls := []
  funcs := [gFun]

def FLW : FlatLayout where
  symAddr s := if s = ⟨none, "k"⟩ then some 0x9000 else if s = ⟨none, "w"⟩ then some 0x9010
    else if s = ⟨none, "y"⟩ then some 0x9020 else if s = gSym then some 0x1010 else none
  frame s := if s = gSym then some frame16 else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- `g`'s activation with the address `x` in temporary 1 and the
environment's live allocations `h`, about to store a byte there. -/
def wAct (x : BitVec 64) (h : Heap) : FAct := { gAct with temps := gAct.temps.set (⟨1⟩ : Temp .ptr) x, heap := h }

def storeIt : Inst := .op (.store (Expr.temp ⟨1⟩) (Expr.const (w := .b8) (s := false) 1) 1)

def stW (x : BitVec 64) (h : Heap) : FState := .run (wAct x h) [storeIt] (.ret none) [] m3

/-- A program store may write the units' writable objects, the objects
they declare (the environment's), the stack, and the environment's live
allocations ... -/
theorem store_global_ok : ∃ s, (flatLTS [unitW] FLW).step (stW 0x9013 []) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem store_declared_ok : ∃ s, (flatLTS [unitW] FLW).step (stW 0x9020 []) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem store_stack_ok : ∃ s, (flatLTS [unitW] FLW).step (stW 0x18000 []) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem store_heap_ok :
    ∃ s, (flatLTS [unitW] FLW).step (stW 0x8000 [(0x8000, 0x8010)]) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩

/-- ... and nothing else: not the padding after a read-only object, nor
mapped foreign bytes, nor the read-only `k` when an allocation of the
environment covers it (the heap arm of `writableB` grants nothing in a
symbol's extent; a writable declared object such as `y` would stay
writable through its own arm). -/
theorem store_padding_wrong : (flatLTS [unitW] FLW).step (stW 0x9004 []) none .wrong :=
  .instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl
theorem store_foreign_wrong : (flatLTS [unitW] FLW).step (stW 0x8000 []) none .wrong :=
  .instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl
theorem store_heap_over_rodata_wrong :
    (flatLTS [unitW] FLW).step (stW 0x9000 [(0x9000, 0x9010)]) none .wrong :=
  .instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl

/-! ### Volatile accesses (volatile part (c), `FAct.vinstr`) -/

def vstoreIt : Inst := .op (.vstore (Expr.temp ⟨1⟩) (Expr.const (w := .b8) (s := false) 7) 1)
def vloadIt : Inst := .op (.vload (t := .int .b8 false) ⟨2⟩ (Expr.temp ⟨1⟩) 1 .plain)

def vstW (i : Inst) (x : BitVec 64) (m : FMem := m3) : FState := .run (wAct x []) [i] (.ret none) [] m

/-- `m3` with the byte 5 at `0x9013`. -/
def mV5 : FMem := fun a => if a = 0x9013 then some 5 else m3 a

/-- The memory and the destination byte of a running state. -/
def memAt (s : FState) (a : Nat) : Option (BitVec 8) :=
  match s with | .run _ _ _ _ m => m a | _ => none
def dstAt (s : FState) : Option (BitVec 8) :=
  match s with | .run fa _ _ _ _ => some (fa.temps.get (⟨2⟩ : Temp (.int .b8 false))) | _ => none
def dst32At (s : FState) : Option (BitVec 32) :=
  match s with | .run fa _ _ _ _ => some (fa.temps.get (⟨2⟩ : Temp (.int .b32 false))) | _ => none
/-- The address temporary 1 of a running state. -/
def adrAt (s : FState) : Option (BitVec 64) :=
  match s with | .run fa _ _ _ _ => some (fa.temps.get (⟨1⟩ : Temp .ptr)) | _ => none

/-- A volatile store is `store`'s, with an event of its address and the
bits written, and it writes them; a volatile load is `load`'s, with an
event of its address and the bits read, and it sets its destination to
them. -/
theorem vstore_event : ∃ s, (flatLTS [unitW] FLW).step (vstW vstoreIt 0x9013) (some (.vol true 0x9013 (.mk 8 7))) s ∧
    memAt s 0x9013 = some 7 ∧ memAt s 0x9012 = some 0 ∧ memAt s 0x9014 = some 0 ∧ adrAt s = some 0x9013 :=
  ⟨_, .vol rfl rfl, rfl, rfl, rfl, rfl⟩
theorem vload_event : ∃ s, (flatLTS [unitW] FLW).step (vstW vloadIt 0x9013 mV5) (some (.vol false 0x9013 (.mk 8 5))) s ∧
    dstAt s = some 5 ∧ memAt s 0x9013 = some 5 ∧ adrAt s = some 0x9013 :=
  ⟨_, .vol rfl rfl, rfl, rfl, rfl⟩

/-- A defined volatile access has no silent step to `.wrong` (neither
`instrWrong`, which excludes it, nor `volWrong`). -/
theorem vstore_not_wrong : ¬ (flatLTS [unitW] FLW).step (vstW vstoreIt 0x9013) none .wrong := by
  intro h
  cases h with
  | instrWrong _ hv _ _ => cases hv
  | atomVolWrong hh _ => cases hh
  | volWrong _ hf => exact absurd hf (Option.ne_none_iff_isSome.2 rfl)
  | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> cases h
theorem vload_not_wrong : ¬ (flatLTS [unitW] FLW).step (vstW vloadIt 0x9013 mV5) none .wrong := by
  intro h
  cases h with
  | instrWrong _ hv _ _ => cases hv
  | atomVolWrong hh _ => cases hh
  | volWrong _ hf => exact absurd hf (Option.ne_none_iff_isSome.2 rfl)
  | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> cases h

/-- Where `store` and `load` are undefined, so are they: a volatile store
to the read-only `k`, a volatile load of unmapped bytes, a 4-byte store
into `w` from its last byte (past it, into padding); neither is
`instr`'s (`FAct.instr` has none). A 4-byte store at `w` itself is
defined. -/
theorem vstore_readonly_wrong : (flatLTS [unitW] FLW).step (vstW vstoreIt 0x9000) none .wrong :=
  .volWrong rfl rfl
theorem vload_unmapped_wrong : (flatLTS [unitW] FLW).step (vstW vloadIt 0x100) none .wrong :=
  .volWrong rfl rfl

def vstore4It : Inst := .op (.vstore (Expr.temp ⟨1⟩) (Expr.const (w := .b32) (s := false) 0x12345678) 1)

theorem vstore4_past_wrong : (flatLTS [unitW] FLW).step (vstW vstore4It 0x9013) none .wrong :=
  .volWrong rfl rfl
/-- ... and writes all four bytes, little-endian. -/
theorem vstore4_ok : ∃ s, (flatLTS [unitW] FLW).step (vstW vstore4It 0x9010)
      (some (.vol true 0x9010 (.mk 32 0x12345678))) s ∧
    (memAt s 0x9010, memAt s 0x9011, memAt s 0x9012, memAt s 0x9013) = (some 0x78, some 0x56, some 0x34, some 0x12) :=
  ⟨_, .vol rfl rfl, rfl⟩

/-- A 4-byte volatile load whose second byte is unmapped is undefined. -/
def mV6 : FMem := fun a => if a = 0x9011 then none else m3 a
def vload4It : Inst := .op (.vload (t := .int .b32 false) ⟨2⟩ (Expr.temp ⟨1⟩) 1 .plain)
theorem vload4_partly_unmapped_wrong : (flatLTS [unitW] FLW).step (vstW vload4It 0x9010 mV6) none .wrong :=
  .volWrong rfl rfl

/-- Neither may touch the frame's reserved bytes: `g`'s slot is
`[0x1fff4, 0x1fff8)` of its frame `[0x1fff0, 0x20000)`, so a 4-byte access
from `0x1fff6` reaches its reserved `0x1fff8`; one at `0x1fff4` is
defined. -/
theorem vload4_reserved_wrong : (flatLTS [unitW] FLW).step (vstW vload4It 0x1fff6) none .wrong :=
  .volWrong rfl rfl
theorem vstore4_reserved_wrong : (flatLTS [unitW] FLW).step (vstW vstore4It 0x1fff6) none .wrong :=
  .volWrong rfl rfl
theorem vload4_slot_ok : ∃ s, (flatLTS [unitW] FLW).step (vstW vload4It 0x1fff4) (some (.vol false 0x1fff4 (.mk 32 0))) s :=
  ⟨_, .vol rfl rfl⟩

/-- Nor a suspended caller's: with `g` suspended and the access made by
an activation below it (frame base `0x1ff00`), the same span reaches
`g`'s reserved `0x1fff8`. -/
def vstWS (i : Inst) (x : BitVec 64) : FState :=
  .run { wAct x [] with base := 0x1ff00, sp := 0x1ff00 - frame16.size, callerSp := gAct.sp } [i] (.ret none)
    [.internal gAct none [] (.ret none)] m3
theorem vload4_caller_reserved_wrong : (flatLTS [unitW] FLW).step (vstWS vload4It 0x1fff6) none .wrong :=
  .volWrong rfl rfl
theorem vstore4_caller_reserved_wrong : (flatLTS [unitW] FLW).step (vstWS vstore4It 0x1fff6) none .wrong :=
  .volWrong rfl rfl

/-- The running activation's own frame floor `0x1fef0` stays reserved
below the suspended caller. -/
theorem vload4_running_floor_wrong : (flatLTS [unitW] FLW).step (vstWS vload4It 0x1fef0) none .wrong :=
  .volWrong rfl rfl

/-- A wide load reads its bytes little-endian into its destination. -/
def mV7 : FMem := fun a =>
  if a = 0x9010 then some 1 else if a = 0x9011 then some 2 else if a = 0x9012 then some 3
  else if a = 0x9013 then some 4 else m3 a
theorem vload4_bytes : ∃ s, (flatLTS [unitW] FLW).step (vstW vload4It 0x9010 mV7)
      (some (.vol false 0x9010 (.mk 32 0x04030201))) s ∧ dst32At s = some 0x04030201 :=
  ⟨_, .vol rfl rfl, rfl⟩

/-- A binary64 access's event carries all 64 bits as `.mk 64` (as
`C.VolAbi.f64`, not the call ABI's `.sse`): its load reads eight bytes,
little-endian, into its destination, and its store writes them. -/
def vloadF64It : Inst := .op (.vload (t := .flt .f64) ⟨3⟩ (Expr.temp ⟨1⟩) 8 .plain)
def vstoreF64It : Inst := .op (.vstore (Expr.temp ⟨1⟩) (Expr.fconst (f := .f64) 0x8877665544332211) 8)
/-- `m3` with the bytes `0x11`, `0x22`, ..., `0x88` from `0x18000`. -/
def mV8 : FMem := fun a =>
  if 0x18000 ≤ a ∧ a < 0x18008 then some (BitVec.ofNat 8 ((a - 0x18000 + 1) * 0x11)) else m3 a
def dstF64At (s : FState) : Option (BitVec 64) :=
  match s with | .run fa _ _ _ _ => some (fa.temps.get (⟨3⟩ : Temp (.flt .f64))) | _ => none
theorem vloadF64_bytes : ∃ s, (flatLTS [unitW] FLW).step (vstW vloadF64It 0x18000 mV8)
      (some (.vol false 0x18000 (.mk 64 0x8877665544332211))) s ∧ dstF64At s = some 0x8877665544332211 :=
  ⟨_, .vol rfl rfl, rfl⟩
theorem vstoreF64_ok : ∃ s, (flatLTS [unitW] FLW).step (vstW vstoreF64It 0x18000)
      (some (.vol true 0x18000 (.mk 64 0x8877665544332211))) s ∧
    [0x18000, 0x18001, 0x18002, 0x18003, 0x18004, 0x18005, 0x18006, 0x18007].map (memAt s) =
      [some 0x11, some 0x22, some 0x33, some 0x44, some 0x55, some 0x66, some 0x77, some 0x88] :=
  ⟨_, .vol rfl rfl, rfl⟩

/-- A volatile load may read a read-only byte (of `k`, mapped, `0x9000`;
only a store needs it writable) ... -/
def mV9 : FMem := fun a => if a = 0x9000 then some 9 else m3 a
theorem vload_readonly_ok : ∃ s, (flatLTS [unitW] FLW).step (vstW vloadIt 0x9000 mV9)
      (some (.vol false 0x9000 (.mk 8 9))) s ∧ dstAt s = some 9 :=
  ⟨_, .vol rfl rfl, rfl⟩

/-- ... and a volatile store may write every byte a store may: a declared
object's (`y`, `0x9020`) and an environment's live allocation's (the heap,
`0x8000`). -/
def vstWH (i : Inst) (x : BitVec 64) (h : Heap) : FState := .run (wAct x h) [i] (.ret none) [] m3
theorem vstore_declared_ok : ∃ s, (flatLTS [unitW] FLW).step (vstW vstoreIt 0x9020)
      (some (.vol true 0x9020 (.mk 8 7))) s ∧ memAt s 0x9020 = some 7 :=
  ⟨_, .vol rfl rfl, rfl⟩
theorem vstore_heap_ok : ∃ s, (flatLTS [unitW] FLW).step (vstWH vstoreIt 0x8000 [(0x8000, 0x8010)])
      (some (.vol true 0x8000 (.mk 8 7))) s ∧ memAt s 0x8000 = some 7 :=
  ⟨_, .vol rfl rfl, rfl⟩
/-- Without the allocation, the same store is undefined (foreign bytes). -/
theorem vstore_foreign_wrong : (flatLTS [unitW] FLW).step (vstWH vstoreIt 0x8000 []) none .wrong :=
  .volWrong rfl rfl

/-- A wide store into `w` with an unmapped byte inside it is undefined. -/
theorem vstore4_partly_unmapped_wrong : (flatLTS [unitW] FLW).step (vstW vstore4It 0x9010 mV6) none .wrong :=
  .volWrong rfl rfl

/-- An access whose address has no value (a symbol no unit or layout
defines) is undefined. -/
def vloadSymIt : Inst := .op (.vload (t := .int .b8 false) ⟨2⟩ (Expr.sym ⟨"nope", false⟩) 1 .plain)
def vstoreSymIt : Inst := .op (.vstore (Expr.sym ⟨"nope", false⟩) (Expr.const (w := .b8) (s := false) 7) 1)
theorem vload_sym_wrong : (flatLTS [unitW] FLW).step (vstW vloadSymIt 0x9013) none .wrong :=
  .volWrong rfl rfl
theorem vstore_sym_wrong : (flatLTS [unitW] FLW).step (vstW vstoreSymIt 0x9013) none .wrong :=
  .volWrong rfl rfl

/-- A volatile store whose value has none (a division by zero, C17
6.5.5p5) is undefined, at a writable address. -/
def vstoreDivIt : Inst := .op (.vstore (Expr.temp ⟨1⟩)
  (Expr.bin .div (Expr.const (w := .b8) (s := false) 1) (Expr.const 0)) 1)
theorem vstore_div_wrong : (flatLTS [unitW] FLW).step (vstW vstoreDivIt 0x9013) none .wrong :=
  .volWrong rfl rfl
theorem vstore_not_instr : (wAct 0x9013 []).instr FLW (fun _ => false) (fun _ => false) m3
    (.vstore (Expr.temp ⟨1⟩) (Expr.const (w := .b8) (s := false) 7) 1) = none := rfl
theorem vload_not_instr : (wAct 0x9013 []).instr FLW (fun _ => false) (fun _ => false) mV5
    (.vload (t := .int .b8 false) ⟨2⟩ (Expr.temp ⟨1⟩) 1 .plain) = none := rfl

/-! ### Ordinary accesses to volatile bytes (volatile part (c), `ordReserved`)

The writable `v` (8 bytes at `0x9030`), just past it the writable `u`
(4 bytes at `0x9038`), the writable `z` and `y8` (8 bytes each, at
`0x9040` and `0x9048`) and the read-only `ro` (4 bytes at `0x9050`),
over `mC` (each byte of `[0x9030, 0x9060)` distinct: its address's low
byte), under the layouts: `FLV`, whose volatile ranges
`FlatLayout.vols` make `v`'s upper half `[0x9034, 0x9038)` volatile;
`FLV2`, which also makes `u`'s upper half `[0x903A, 0x903C)` volatile (a
second, disjoint range, with the mapped gap `[0x9038, 0x903A)` between
them); `FLV3`, which makes `y8`'s lower half `[0x9048, 0x904C)` volatile;
`FLVR`, which makes `ro` volatile; and `FLV0`, the same with none. An
ordinary access (`FAct.instr`, `ordReserved`) may not touch a volatile
byte; a volatile one (`FAct.vinstr`, `accReserved`) may, and is checked
for everything else as before. Each wrong case below is defined under
`FLV0` and has the silent step to `.wrong` and no other (`OnlyWrong`);
each defined one has its step and no other, with its effect checked
(`OnlyStep`). -/

def vGlobal : Lc.Global := { name := ⟨"v", false⟩, size := 8, align := 8, readOnly := false, init := some #[] }
def uGlobal : Lc.Global := { name := ⟨"u", false⟩, size := 4, align := 4, readOnly := false, init := some #[] }
def zGlobal : Lc.Global := { name := ⟨"z", false⟩, size := 8, align := 8, readOnly := false, init := some #[] }
def y8Global : Lc.Global := { name := ⟨"y8", false⟩, size := 8, align := 8, readOnly := false, init := some #[] }
def roGlobal : Lc.Global := { name := ⟨"ro", false⟩, size := 4, align := 4, readOnly := true, init := some #[] }

def unitV : Cfg.Unit := { unitW with globals := [vGlobal, uGlobal, zGlobal, y8Global, roGlobal] }

def FLV0 : FlatLayout := { FLW with symAddr := fun s => if s = ⟨none, "v"⟩ then some 0x9030 else if s = ⟨none, "u"⟩ then some 0x9038 else if s = ⟨none, "z"⟩ then some 0x9040 else if s = ⟨none, "y8"⟩ then some 0x9048 else if s = ⟨none, "ro"⟩ then some 0x9050 else if s = gSym then some 0x1010 else none }

def FLV : FlatLayout := { FLV0 with vols := [(0x9034, 0x9038)] }

def FLV2 : FlatLayout := { FLV0 with vols := [(0x9034, 0x9038), (0x903A, 0x903C)] }

def FLV3 : FlatLayout := { FLV0 with vols := [(0x9048, 0x904C)] }

def FLVR : FlatLayout := { FLV0 with vols := [(0x9050, 0x9054)] }

/-- `m3` with each byte of `[0x9030, 0x9060)` its address's low byte. -/
def mC : FMem := fun a => if 0x9030 ≤ a ∧ a < 0x9060 then some (BitVec.ofNat 8 a) else m3 a

def vsC (i : Inst) (x : BitVec 64) : FState := vstW i x mC

def load1It : Inst := .op (.load (t := .int .b8 false) ⟨2⟩ (Expr.temp ⟨1⟩) 1 .plain)
def load4It : Inst := .op (.load (t := .int .b32 false) ⟨2⟩ (Expr.temp ⟨1⟩) 4 .plain)
def load8It : Inst := .op (.load (t := .int .b64 false) ⟨2⟩ (Expr.temp ⟨1⟩) 8 .plain)
def store4It : Inst := .op (.store (Expr.temp ⟨1⟩) (Expr.const (w := .b32) (s := false) 0x12345678) 4)

/-- The memory of a running state. -/
def memOfS (s : FState) : Option FMem :=
  match s with | .run _ _ _ _ m => some m | _ => none

/-- Under `FL`, `s` steps silently to `.wrong`, and has no other step. -/
def OnlyWrong (FL : FlatLayout) (s : FState) : Prop :=
  (flatLTS [unitV] FL).step s none .wrong ∧ ∀ l s', (flatLTS [unitV] FL).step s l s' → l = none ∧ s' = .wrong

/-- Under `FL`, `s` has a step labelled `l`, not to `.wrong`, to a state
with `Q`, and every step of `s` is that one. -/
def OnlyStep (FL : FlatLayout) (s : FState) (l : Option C.Event) (Q : FState → Prop) : Prop :=
  ∃ s', (flatLTS [unitV] FL).step s l s' ∧ s' ≠ .wrong ∧ Q s' ∧
    ∀ l' s'', (flatLTS [unitV] FL).step s l' s'' → l' = l ∧ s'' = s'

/-- Each case of a step of an instruction, given the step it must be. -/
macro "flat_inv" : tactic =>
  `(tactic| first | exact absurd ‹FAct.dynSize _ _ _ = some (some _)› (fun h => by cases h) | (rcases ‹FAct.dynSize _ _ _ = some none ∨ _› with h | ⟨_, h, _⟩ <;> cases h) | exact ⟨rfl, rfl⟩ | (rename_i _ h; cases h; exact ⟨rfl, rfl⟩) | (rename_i h; cases h; exact ⟨rfl, rfl⟩) | (rename_i h; cases h; done) | (rename_i h _; cases h; done) | (rename_i h _ _; cases h; done))

/-- The 4-byte load of `v`'s lower half, outside the volatile range, has
its one step, reading `0x30, ..., 0x33` ... -/
theorem ord_load4_low_only_step : OnlyStep FLV (vsC load4It 0x9030) none (fun s => dst32At s = some 0x33323130) :=
  ⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩
/-- ... but the same load widened to 8 bytes reaches the volatile upper
half and goes wrong, though defined with no volatile range. -/
theorem ord_load8_low_only_wrong : OnlyWrong FLV (vsC load8It 0x9030) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem ord_load8_low_ok_novol : ∃ s, (flatLTS [unitV] FLV0).step (vsC load8It 0x9030) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩

/-- An ordinary load or store of the upper half goes wrong, a one-byte
load at `lo` itself included ... -/
theorem ord_load1_lo_only_wrong : OnlyWrong FLV (vsC load1It 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem ord_load4_high_only_wrong : OnlyWrong FLV (vsC load4It 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem ord_store4_high_only_wrong : OnlyWrong FLV (vsC store4It 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
/-- ... though each is defined with no volatile range ... -/
theorem ord_load1_lo_ok_novol : ∃ s, (flatLTS [unitV] FLV0).step (vsC load1It 0x9034) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem ord_load4_high_ok_novol : ∃ s, (flatLTS [unitV] FLV0).step (vsC load4It 0x9034) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem ord_store4_high_ok_novol : ∃ s, (flatLTS [unitV] FLV0).step (vsC store4It 0x9034) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
/-- ... and the ordinary store of the lower half is defined. -/
theorem ord_store4_low_only_step :
    OnlyStep FLV (vsC store4It 0x9030) none (fun s => memAt s 0x9030 = some 0x78 ∧ memAt s 0x9033 = some 0x12) :=
  ⟨_, .instr rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩

/-- The range's boundaries: a store from below `lo` that crosses it
(`[0x9032, 0x9036)`) goes wrong (defined with no volatile range), while
the byte at `hi` (`u`'s first, `0x9038`) is not volatile: an ordinary
load and store of it are defined. -/
theorem ord_store4_cross_lo_only_wrong : OnlyWrong FLV (vsC store4It 0x9032) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem ord_store4_cross_lo_ok_novol : ∃ s, (flatLTS [unitV] FLV0).step (vsC store4It 0x9032) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem ord_hi_byte_only_step : OnlyStep FLV (vsC load1It 0x9038) none (fun s => dstAt s = some 0x38) ∧
    OnlyStep FLV (vsC storeIt 0x9038) none (fun s => memAt s 0x9038 = some 1) :=
  ⟨⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩⟩

/-- Under `FLV2` both ranges are checked: a one-byte load at the first's
`lo` (`0x9034`) and at the second's (`0x903A`) go wrong (the latter steps
under `FLV`, which lacks the range), while one in the gap, `0x9039`,
steps, reading `0x39`. -/
theorem ord_first_range_only_wrong : OnlyWrong FLV2 (vsC load1It 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem ord_second_range_only_wrong : OnlyWrong FLV2 (vsC load1It 0x903A) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem ord_second_range_ok_first_only : ∃ s, (flatLTS [unitV] FLV).step (vsC load1It 0x903A) none s ∧ s ≠ .wrong :=
  ⟨_, .instr rfl, nofun⟩
theorem ord_gap_only_step : OnlyStep FLV2 (vsC load1It 0x9039) none (fun s => dstAt s = some 0x39) :=
  ⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩

/-- Computing a volatile byte's address is no access: a pointer-valued
`set` of `0x9034` is defined under `FLV`, with the address. -/
def setPtrIt : Inst := .op (.set (⟨3⟩ : Temp .ptr) (Expr.temp ⟨1⟩))
def ptr3At (s : FState) : Option (BitVec 64) :=
  match s with | .run fa _ _ _ _ => some (fa.temps.get (⟨3⟩ : Temp .ptr)) | _ => none
theorem set_vol_addr_only_step : OnlyStep FLV (vsC setPtrIt 0x9034) none (fun s => ptr3At s = some 0x9034) :=
  ⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩

/-- A copy's source and destination are both ordinary accesses, in its
byte-at-a-time tail (4 bytes), in its 8-byte loop (8 bytes), and in a
12-byte copy that runs both and hits the range only in its tail: each
copy below from the volatile range into a nonvolatile object, or from a
nonvolatile object into it, goes wrong (defined with no volatile range)
... -/
def copyFromIt : Inst := .op (.copy (Expr.sym ⟨"u", false⟩) (Expr.temp ⟨1⟩) 4 [])
def copyToIt : Inst := .op (.copy (Expr.temp ⟨1⟩) (Expr.sym ⟨"u", false⟩) 4 [])
def copy8FromIt : Inst := .op (.copy (Expr.sym ⟨"z", false⟩) (Expr.temp ⟨1⟩) 8 [])
def copy8ToIt : Inst := .op (.copy (Expr.temp ⟨1⟩) (Expr.sym ⟨"z", false⟩) 8 [])
/-- `v` and `u` (12 bytes from `0x9030`) from `z` and `y8`'s first half,
and the reverse. -/
def copy12FromIt : Inst := .op (.copy (Expr.sym ⟨"v", false⟩) (Expr.sym ⟨"z", false⟩) 12 [])
def copy12ToIt : Inst := .op (.copy (Expr.sym ⟨"z", false⟩) (Expr.sym ⟨"v", false⟩) 12 [])

theorem copy_src_vol_only_wrong : OnlyWrong FLV (vsC copyFromIt 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy_dst_vol_only_wrong : OnlyWrong FLV (vsC copyToIt 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy8_src_vol_only_wrong : OnlyWrong FLV (vsC copy8FromIt 0x9030) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy8_dst_vol_only_wrong : OnlyWrong FLV (vsC copy8ToIt 0x9030) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
/-- Under `FLV3` (`[0x9048, 0x904C)`, the last 4 of `z`-and-`y8`'s 12
bytes), the 12-byte copy out of them and the one into them. -/
theorem copy12_src_tail_only_wrong : OnlyWrong FLV3 (vsC copy12FromIt 0) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy12_dst_tail_only_wrong : OnlyWrong FLV3 (vsC copy12ToIt 0) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy_vol_ok_novol : (∃ s, (flatLTS [unitV] FLV0).step (vsC copyFromIt 0x9034) none s ∧ s ≠ .wrong) ∧
    (∃ s, (flatLTS [unitV] FLV0).step (vsC copyToIt 0x9034) none s ∧ s ≠ .wrong) ∧
    (∃ s, (flatLTS [unitV] FLV0).step (vsC copy8FromIt 0x9030) none s ∧ s ≠ .wrong) ∧
    (∃ s, (flatLTS [unitV] FLV0).step (vsC copy8ToIt 0x9030) none s ∧ s ≠ .wrong) ∧
    (∃ s, (flatLTS [unitV] FLV0).step (vsC copy12FromIt 0) none s ∧ s ≠ .wrong) ∧
    ∃ s, (flatLTS [unitV] FLV0).step (vsC copy12ToIt 0) none s ∧ s ≠ .wrong :=
  ⟨⟨_, .instr rfl, nofun⟩, ⟨_, .instr rfl, nofun⟩, ⟨_, .instr rfl, nofun⟩, ⟨_, .instr rfl, nofun⟩,
    ⟨_, .instr rfl, nofun⟩, ⟨_, .instr rfl, nofun⟩⟩

/-- ... while the same copies between nonvolatile bytes are defined, and
copy the source's bytes: `v`'s lower half into `u` and back, `y8` into
`z` and back, and a 12-byte copy under `FLV` (whose range it does not
touch) of `[0x9050, 0x905C)` into `z` and `y8`'s first half. -/
def copy12CtlIt : Inst := .op (.copy (Expr.sym ⟨"z", false⟩) (Expr.temp ⟨1⟩) 12 [])

theorem copy_low_only_step : OnlyStep FLV (vsC copyFromIt 0x9030) none
      (fun s => memAt s 0x9038 = some 0x30 ∧ memAt s 0x903B = some 0x33 ∧ memAt s 0x9030 = some 0x30) ∧
    OnlyStep FLV (vsC copyToIt 0x9030) none (fun s => memAt s 0x9030 = some 0x38 ∧ memAt s 0x9033 = some 0x3B) :=
  ⟨⟨_, .instr rfl, nofun, ⟨rfl, rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .instr rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩⟩
theorem copy8_nonvol_only_step : OnlyStep FLV (vsC copy8FromIt 0x9048) none
      (fun s => memAt s 0x9040 = some 0x48 ∧ memAt s 0x9047 = some 0x4F) ∧
    OnlyStep FLV (vsC copy8ToIt 0x9048) none (fun s => memAt s 0x9048 = some 0x40 ∧ memAt s 0x904F = some 0x47) :=
  ⟨⟨_, .instr rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .instr rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩⟩
theorem copy12_nonvol_only_step : OnlyStep FLV (vsC copy12CtlIt 0x9050) none
    (fun s => memAt s 0x9040 = some 0x50 ∧ memAt s 0x9047 = some 0x57 ∧ memAt s 0x9048 = some 0x58 ∧
      memAt s 0x904B = some 0x5B ∧ memAt s 0x904C = some 0x4C) :=
  ⟨_, .instr rfl, nofun, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩

/-- A copy of no bytes accesses none: with its operands pointing into the
volatile range it is defined and leaves the memory as it was; but its
operands are still evaluated, so one whose source or destination is a
symbol no unit or layout defines goes wrong. -/
def copy0It : Inst := .op (.copy (Expr.temp ⟨1⟩) (Expr.temp ⟨1⟩) 0 [])
def copy0SrcIt : Inst := .op (.copy (Expr.temp ⟨1⟩) (Expr.sym ⟨"nope", false⟩) 0 [])
def copy0DstIt : Inst := .op (.copy (Expr.sym ⟨"nope", false⟩) (Expr.temp ⟨1⟩) 0 [])

theorem copy0_vol_only_step : OnlyStep FLV (vsC copy0It 0x9034) none (fun s => memOfS s = some mC) :=
  ⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy0_src_unresolved_only_wrong : OnlyWrong FLV (vsC copy0SrcIt 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩
theorem copy0_dst_unresolved_only_wrong : OnlyWrong FLV (vsC copy0DstIt 0x9034) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, fun l s h => by cases h <;> flat_inv⟩

/-- `.init` is checked as a store (`FAct.instr`; the block rule defines
it only on a slot, so this is the instruction alone): a 4-byte `init` of
the volatile upper half is undefined under `FLV`, and defined under
`FLV0`; one of the lower half is defined under `FLV`. -/
noncomputable def initAt (FL : FlatLayout) (x : BitVec 64) : Bool :=
  ((wAct x []).instr FL (ordReserved FL (wAct x []) []) (fun y => !writableB [unitV] FL [] y) m3
    (.init (Expr.temp ⟨1⟩) (Expr.const (w := .b32) (s := false) 0x12345678) 4)).isSome

theorem init_vol : initAt FLV 0x9034 = false ∧ initAt FLV0 0x9034 = true ∧ initAt FLV 0x9030 = true := by decide

/-- The volatile load and store of the upper half step, with their
events, loading `0x34, ..., 0x37` or writing the stored bytes, and only
so. -/
theorem vload4_high_only_step :
    OnlyStep FLV (vsC vload4It 0x9034) (some (.vol false 0x9034 (.mk 32 0x37363534))) (fun s => dst32At s = some 0x37363534) :=
  ⟨_, .vol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩
theorem vstore4_high_only_step :
    OnlyStep FLV (vsC vstore4It 0x9034) (some (.vol true 0x9034 (.mk 32 0x12345678)))
      (fun s => memAt s 0x9034 = some 0x78 ∧ memAt s 0x9037 = some 0x12 ∧ memAt s 0x9038 = some 0x38) :=
  ⟨_, .vol rfl rfl, nofun, ⟨rfl, rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩

/-- Volatility and writability are independent. With a range present, a
volatile load and store of unmarked writable bytes (`v`'s lower half)
are defined; a volatile load of marked read-only bytes (`ro` under
`FLVR`) is defined, and a volatile store to them goes wrong (they are
not writable). -/
theorem vol_unmarked_only_step :
    OnlyStep FLV (vsC vload4It 0x9030) (some (.vol false 0x9030 (.mk 32 0x33323130))) (fun s => dst32At s = some 0x33323130) ∧
      OnlyStep FLV (vsC vstore4It 0x9030) (some (.vol true 0x9030 (.mk 32 0x12345678))) (fun s => memAt s 0x9030 = some 0x78) :=
  ⟨⟨_, .vol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .vol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩⟩
theorem vload_ro_marked_only_step :
    OnlyStep FLVR (vsC vload4It 0x9050) (some (.vol false 0x9050 (.mk 32 0x53525150))) (fun s => dst32At s = some 0x53525150) :=
  ⟨_, .vol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩
theorem vstore_ro_marked_only_wrong : OnlyWrong FLVR (vsC vstore4It 0x9050) :=
  ⟨.volWrong rfl rfl, fun l s h => by cases h <;> flat_inv⟩

/-! #### Atomic accesses that hit a volatile byte (`FAct.atomHit`, docs/design/ATOMICS.md, A5-1c-iii) -/

def aload4It : Inst := .op (.aload (t := .int .b32 false) ⟨2⟩ (Expr.temp ⟨1⟩) 4 .seqCst .char)
def astore4It : Inst := .op (.astore (Expr.temp ⟨1⟩) (Expr.const (w := .b32) (s := false) 0x12345678) 4 .seqCst)
def armw4It : Inst :=
  .op (.armw (t := .int .b32 false) .add ⟨2⟩ (Expr.temp ⟨1⟩) (Expr.const (w := .b32) (s := false) 1) 4 .seqCst .char)

/-- An atomic access that touches a byte of a volatile range has the
labelled step of a volatile access, and no other: a load and a store
make `vload`'s and `vstore`'s events, a read-modify-write one `volRMW`
event with the old and the new word, writing the new one; touching part
of the range is enough (the load at `0x9032`, touching two of its bytes),
and so is touching its first byte alone, with the access's last byte
(`atomic_last_byte_hit_only_step`, at `0x9031`). -/
theorem aload4_hit_only_step :
    OnlyStep FLV (vsC aload4It 0x9034) (some (.vol false 0x9034 (.mk 32 0x37363534))) (fun s => dst32At s = some 0x37363534) :=
  ⟨_, .atomVol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩
theorem aload4_partial_hit_only_step :
    OnlyStep FLV (vsC aload4It 0x9032) (some (.vol false 0x9032 (.mk 32 0x35343332))) (fun s => dst32At s = some 0x35343332) :=
  ⟨_, .atomVol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩
theorem astore4_hit_only_step :
    OnlyStep FLV (vsC astore4It 0x9034) (some (.vol true 0x9034 (.mk 32 0x12345678)))
      (fun s => memAt s 0x9034 = some 0x78 ∧ memAt s 0x9037 = some 0x12 ∧ memAt s 0x9038 = some 0x38) :=
  ⟨_, .atomVol rfl rfl, nofun, ⟨rfl, rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩
theorem armw4_hit_only_step :
    OnlyStep FLV (vsC armw4It 0x9034) (some (.volRMW 0x9034 (.mk 32 0x37363534) (.mk 32 0x37363535)))
      (fun s => dst32At s = some 0x37363534 ∧ memAt s 0x9034 = some 0x35 ∧ memAt s 0x9037 = some 0x37) :=
  ⟨_, .atomVol rfl rfl, nofun, ⟨rfl, rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩

/-- Each atomic access whose last byte alone is marked (`[0x9031,
0x9035)` against the range from `0x9034`) hits it. -/
theorem atomic_last_byte_hit_only_step :
    OnlyStep FLV (vsC aload4It 0x9031) (some (.vol false 0x9031 (.mk 32 0x34333231))) (fun s => dst32At s = some 0x34333231) ∧
      OnlyStep FLV (vsC astore4It 0x9031) (some (.vol true 0x9031 (.mk 32 0x12345678)))
        (fun s => memAt s 0x9031 = some 0x78 ∧ memAt s 0x9034 = some 0x12) ∧
      OnlyStep FLV (vsC armw4It 0x9031) (some (.volRMW 0x9031 (.mk 32 0x34333231) (.mk 32 0x34333232)))
        (fun s => dst32At s = some 0x34333231 ∧ memAt s 0x9031 = some 0x32) :=
  ⟨⟨_, .atomVol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .atomVol rfl rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .atomVol rfl rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩⟩

/-- An atomic access that touches no byte of a volatile range is an
ordinary one, a silent step (`v`'s lower half under `FLV`, and the
upper half with no range, under `FLV0`). -/
theorem atomic_nohit_only_step :
    OnlyStep FLV (vsC aload4It 0x9030) none (fun s => dst32At s = some 0x33323130) ∧
      OnlyStep FLV0 (vsC astore4It 0x9034) none (fun s => memAt s 0x9034 = some 0x78) ∧
      OnlyStep FLV (vsC armw4It 0x9030) none (fun s => dst32At s = some 0x33323130 ∧ memAt s 0x9030 = some 0x31) :=
  ⟨⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .instr rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩,
    ⟨_, .instr rfl, nofun, ⟨rfl, rfl⟩, fun l s h => by cases h <;> flat_inv⟩⟩

/-- An atomic access that hits a volatile byte is undefined where a
volatile access is: a store to the marked read-only `ro` goes wrong
(`atomVolWrong`), and so does a read-modify-write of it. -/
theorem atomic_ro_marked_only_wrong : OnlyWrong FLVR (vsC astore4It 0x9050) ∧ OnlyWrong FLVR (vsC armw4It 0x9050) :=
  ⟨⟨.atomVolWrong rfl rfl, fun l s h => by cases h <;> flat_inv⟩,
    ⟨.atomVolWrong rfl rfl, fun l s h => by cases h <;> flat_inv⟩⟩

/-- The environment may write and read a volatile byte while it has
control: a return from the (synthetic) pending call to `e` in `g`'s
activation whose operations write `0xAB` to `0x9034` and then read
`0xAB` back is accepted (the environment's operations are not the units'
accesses, and `FlatLayout.vols` does not restrict them) and is no
violation; the resumed volatile load of that byte reads `0xAB`, and has
no other step. A response that writes `0xAB` and claims to read `0xAC`
there is neither accepted nor a violation: no return step at all. -/
def pendStk : List FFrame := [.pending (wAct 0x9034 []) none none "e" [vloadIt] (.ret none)]
def pendVol : FState := .wait pendStk m3 (wAct 0x9034 []).sp []

theorem writeBytes_one {m m' : FMem} {a : Nat} {v : BitVec 8} (h : writeBytes m a [v] = some m') : m' a = some v := by
  unfold writeBytes at h
  split at h
  · cases h; simp
  · cases h

/-- Every memory the environment may scribble from `m3` at `pendVol`
keeps `v`'s byte `0x9034` (it is a symbol's, not private). -/
theorem pendVol_keeps {m₁ : FMem}
    (h : Scribble (FLV.Private (symsOf [unitV]) []) (EnvFree FLV.stackLo FLV.top (wAct 0x9034 []).sp (pendSps pendStk) [])
      m3 m₁) : m₁ 0x9034 = some 0 :=
  ((h 0x9034).2 (by decide)
    (fun hp => hp.2.2.1 ⟨⟨none, "v"⟩, 8, 0x9030, by simp [symsOf, unitSymSizes, unitV, unitW, vGlobal, symOfRef], rfl,
      by omega, by omega⟩)).trans rfl

theorem env_write_then_vload :
    ∃ s, (flatLTS [unitV] FLV).step pendVol (some (.extRet none [.write 0x9034 0xAB, .read 0x9034 0xAB])) s ∧
      OnlyStep FLV s (some (.vol false 0x9034 (.mk 8 0xAB))) (fun s => dstAt s = some 0xAB) :=
  ⟨_, .extRet ⟨_, _, scribble_refl _ _ _, .write (by decide) (by decide) rfl (.read (by decide) rfl .nil),
      scribble_refl _ _ _⟩ rfl rfl,
    _, .vol rfl rfl, nofun, rfl, fun l s h => by cases h <;> flat_inv⟩

theorem env_write_read_not_envWrong :
    ¬ (flatLTS [unitV] FLV).step pendVol (some (.extRet none [.write 0x9034 0xAB, .read 0x9034 0xAB])) .envWrong := by
  intro h
  cases h with
  | envWrong hw =>
    obtain ⟨_, _, _, _, _, _, _, hstk, -, hw⟩ := hw
    cases hstk
    rcases hw with ⟨m₁, hsc, hb⟩ | ⟨_, -, hr⟩
    · have hm := pendVol_keeps hsc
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
    · cases hr

theorem env_write_misread_no_step (s : FState) :
    ¬ (flatLTS [unitV] FLV).step pendVol (some (.extRet none [.write 0x9034 0xAB, .read 0x9034 0xAC])) s := by
  intro h
  cases h with
  | extRet he _ _ =>
    obtain ⟨m₁, m₂, -, ho, -⟩ := he
    cases ho with
    | write _ _ hw ho =>
      cases ho with
      | read _ hv _ => rw [writeBytes_one hw] at hv; cases hv
  | envWrong hw =>
    obtain ⟨_, _, _, _, _, _, _, hstk, -, hw⟩ := hw
    cases hstk
    rcases hw with ⟨m₁, hsc, hb⟩ | ⟨_, ⟨m₁, m₂, -, ho, -⟩, -⟩
    · have hm := pendVol_keeps hsc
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
    · cases ho with
      | write _ _ hw ho =>
        cases ho with
        | read _ hv _ => rw [writeBytes_one hw] at hv; cases hv

/-- Pointer subtraction `p - q` with `p` at `0x100` and `q` null, in
elements of 4 bytes, is `0x40`: the distance from `q` to `p` (C11
6.5.6p9). -/
theorem ptrDiff_dist :
    (({ gAct with temps := gAct.temps.set (⟨1⟩ : Temp .ptr) 0x100 } : FAct).instr FL1 (fun _ => false)
      (fun _ => false) m1 (.ptrDiff ⟨2⟩ (.temp ⟨1⟩) .null 4)).map (fun r => r.1.get (⟨2⟩ : Temp .offset)) =
      some 0x40 := by decide

/-! ### The environment's private bytes -/

/-- Memory `m1` with the byte `0x100`, below the stack and no symbol's,
mapped to `5`. -/
def m4 : FMem := fun a => if a = 0x100 then some 5 else m1 a

/-- The environment may map and change a byte private to it. -/
theorem env_scribble_private_ok : EnvResp [unit1] FL1 [] 0x20000 m1 [] [] m4 := by
  refine ⟨m4, m4, fun a => ⟨fun h => ?_, fun _ hp => ?_⟩, .nil, scribble_refl _ _ _⟩
  · have : a ≠ 0x100 := by
      simp [EnvFree, below, FL1, inWindows, pendSps, inHeap] at h; omega
    simp [m4, this]
  · by_cases ha : a = 0x100
    · subst ha
      refine absurd ⟨by decide, by simp [FL1], ?_, fun ⟨_, h, _⟩ => by simp at h⟩ hp
      rintro ⟨s, n, b, hm, hb, h1, -⟩
      simp only [symsOf, unit1, List.zipIdx, unitSymSizes] at hm
      simp at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [FL1, symOfRef, fFun, gFun, hFun, fSym, gSym, hSym] at hb <;> omega
    · simp [m4, ha]

/-- Memory `m2` with the byte `0x8000` changed to `7`. -/
def m5 : FMem := fun a => if a = 0x8000 then some 7 else m2 a

/-- The bytes of a live allocation of the environment are not private:
it may change them only by its listed writes. -/
theorem env_scribble_alloc_kept : ¬ EnvResp [unit1] FL1 [] 0x20000 m2 [(0x8000, 0x8010)] [] m5 := by
  rintro ⟨m₁, m₂, h1, hops, h2⟩
  cases hops
  have hnp : ¬ FL1.Private (symsOf [unit1]) [(0x8000, 0x8010)] 0x8000 :=
    fun hp => hp.2.2.2 ⟨_, List.mem_singleton_self _, by decide, by decide⟩
  have a1 := (h1 0x8000).2 (by decide) hnp
  have a2 := (h2 0x8000).2 (by decide) hnp
  rw [a1] at a2
  simp [m5, m2] at a2

/-- Allocations are recorded, and a free ends the allocation at its
address. -/
theorem heap_records : heapAfter [] [.alloc 0x8000 16, .alloc 0x9000 8, .free 0x8000] = [(0x9000, 0x9008)] := by
  decide

/-- A `return;` in `h`, which returns `int`, gives the environment any
bits (as reaching the end of the body, C11 6.9.1p12; in C such a
`return;` violates the constraint of 6.8.6.4p1; the source's
`Cfg.ToAbiRet.missing`), and is not undefined. -/
theorem ret_missing_any :
    (flatLTS [unit1] FL1).step (.run hAct [] (.ret none) [] m1) (some (.retOut (some (.mk 32 7)) m1))
      (.wait [] m1 0x20000 []) :=
  FStep.retOutMissing (a := hAct) (t := .cint) (x := 7) notInternal_nil rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl)

/-- `h` called in at `0x18000` under the environment's free-stack bound
`0x20000`. -/
def hAct18 : FAct := { hAct with base := 0x18000, sp := 0x18000 - hAct.fl.size }

/-- `m1` with the frame byte `0x17FFF` of `hAct18` changed. -/
def m17 : FMem := fun x => if x = 0x17FFF then some 5 else m1 x

/-- The frame `[0x17FF0, 0x18000)` of `h` called in at `0x18000` may hold
any bytes after its return, its mapping unchanged: the return may change
its mapped byte `0x17FFF`. -/
theorem ret_frame_changes :
    (flatLTS [unit1] FL1).step (.run hAct18 [] (.ret none) [] m1) (some (.retOut (some (.mk 32 7)) m17))
      (.wait [] m17 0x20000 []) := by
  refine FStep.retOutMissing (a := hAct18) (t := .cint) (x := 7) notInternal_nil rfl ?_ (fun _ _ _ => rfl)
  intro x
  by_cases hx : x = 0x17FFF
  · subst hx; exact ⟨fun _ => rfl, fun h => absurd ⟨by decide, by decide⟩ h⟩
  · exact ⟨fun _ => by simp [m17, hx], fun _ => by simp [m17, hx]⟩

/-- `m1` with another byte at `0x19000`: free stack under the bound,
though above the call in's frame. -/
def snap19 : C.Snapshot := fun x => if x = 0x19000 then some 9 else m1 x

/-- `m1` with a byte at `0x8000`, below the stack and unmapped. -/
def snap8 : C.Snapshot := fun x => if x = 0x8000 then some 1 else m1 x

/-- **The snapshot is checked against the environment's free-stack
bound** (`callerSp`), not the call in's frame: the return admits a
disagreement at `0x19000`. -/
theorem snapAt_19 : SnapAt FL1 [] 0x20000 [] m1 snap19 := by
  intro x _ hfs
  by_cases hx : x = 0x19000
  · subst hx
    exact absurd (⟨.inl (show below _ _ _ from ⟨by decide, by decide⟩), rfl⟩ :
      EnvFree FL1.stackLo FL1.top 0x20000 (pendSps []) [] 0x19000) hfs
  · simp [snap19, hx]

theorem ret_bound_free :
    (flatLTS [unit1] FL1).step (.run hAct18 [] (.ret none) [] m1) (some (.retOut (some (.mk 32 7)) snap19))
        (.wait [] m1 0x20000 []) ∧
      (flatLTS [unit1] FL1).step (.run hAct18 [] (.ret (some ⟨.cint, .temp (ti 0)⟩)) [] m1)
        (some (.retOut (some (.mk 32 0)) snap19)) (.wait [] m1 0x20000 []) :=
  ⟨FStep.retOutMissing (a := hAct18) (t := .cint) (x := 7) notInternal_nil rfl (frameMem_refl _ _ _) snapAt_19,
    FStep.retOut (r := some ⟨.cint, 0⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) snapAt_19⟩

/-- ... and no return admits a byte where the memory has none, outside
the stack. -/
theorem ret_outside_kept {v r' s} :
    ¬ (flatLTS [unit1] FL1).step (.run hAct18 [] (.ret v) [] m1) (some (.retOut r' snap8)) s := by
  intro h
  cases h with
  | retOut _ _ _ hf hs =>
    have := hs 0x8000 rfl (by decide)
    rw [(hf 0x8000).2 (by decide)] at this; simp [snap8, m1] at this
  | retOutMissing _ _ hf hs =>
    have := hs 0x8000 rfl (by decide)
    rw [(hf 0x8000).2 (by decide)] at this; simp [snap8, m1] at this

theorem ret_missing_not_wrong : ¬ (flatLTS [unit1] FL1).step (.run hAct [] (.ret none) [] m1) none .wrong := by
  intro h
  cases h with
  | retWrong _ h2 => exact h2 ⟨.cint, 0, rfl, rfl, fun _ _ _ _ _ h => nomatch h⟩

/-! ### `trap` (milestone 4, `__builtin_trap()`) -/

/-- The terminator `trap` steps to `trapped`, the LTS's trap, which is not
final. -/
theorem flat_trap {gs : List Cfg.Unit} {FL : FlatLayout} {a : FAct} {stk : List FFrame} {m : FMem} :
    (flatLTS gs FL).step (.run a [] .trap stk m) none .trapped ∧ (flatLTS gs FL).trap .trapped ∧
      ¬ (flatLTS gs FL).final .trapped :=
  ⟨.trap, trivial, fun h => h⟩


/-! ### The snapshot at a return (`SnapAt`, #36's snapshot part) -/

/-- A disagreement exactly at `sp`, outside the reserved bytes and the
argument windows, is no snapshot: the free stack is `[stackLo, sp)`. -/
theorem snapAt_rejects_sp (FL : FlatLayout) (stk : List FFrame) (sp : Nat) (h : Heap) (m : FMem) (s : C.Snapshot)
    (hr : stackReserved stk sp = false) (hw : inWindows FL.top (pendSps stk) sp = false) (hne : s sp ≠ m sp) :
    ¬ SnapAt FL stk sp h m s :=
  fun hs => hne (hs sp (by simp [hr]) (by simp [EnvFree, hw]))

/-- Nor is one at a byte below the stack's low end (not free stack,
though below `sp`). -/
theorem snapAt_rejects_below_lo (FL : FlatLayout) (stk : List FFrame) (sp x : Nat) (h : Heap) (m : FMem) (s : C.Snapshot)
    (hx : x < FL.stackLo) (hr : stackReserved stk x = false) (hw : inWindows FL.top (pendSps stk) x = false)
    (hne : s x ≠ m x) : ¬ SnapAt FL stk sp h m s :=
  fun hs => hne (hs x (by simp [hr]) (by simp [EnvFree, hw]; omega))

/-- A disagreement just below `sp`, in the free stack outside the live
allocations, is allowed. -/
theorem snapAt_free_any (FL : FlatLayout) (stk : List FFrame) (sp : Nat) (h : Heap) (m : FMem) (v : Option (BitVec 8))
    (hlo : FL.stackLo < sp) (hh : inHeap h (sp - 1) = false) :
    SnapAt FL stk sp h m (fun y => if y = sp - 1 then v else m y) := by
  intro x _ hfs
  by_cases hx : x = sp - 1
  · subst hx
    exact absurd (⟨.inl (show below _ _ _ from ⟨by omega, by omega⟩), hh⟩ :
      EnvFree FL.stackLo FL.top sp (pendSps stk) h (sp - 1)) hfs
  · simp [hx]

/-- So is one at a reserved byte of a suspended frame, outside the
argument windows. -/
theorem snapAt_reserved_any (FL : FlatLayout) (stk : List FFrame) (sp x₀ : Nat) (h : Heap) (m : FMem) (v : Option (BitVec 8))
    (hx : stackReserved stk x₀ = true) (hw : inWindows FL.top (pendSps stk) x₀ = false) :
    SnapAt FL stk sp h m (fun y => if y = x₀ then v else m y) := by
  intro x hr _
  by_cases h : x = x₀
  · subst h; simp [hx, hw] at hr
  · simp [h]

/-! ### Milestone 9's dynamic allocations

The flat dynamic state of docs/design/VLA.md section 4.4: a dynamic
allocation of `n` bytes reserves `N = dynRound (vlaBytes n)` below the
stack pointer and the frame's outgoing area `O` below that, and `free`
of the newest segment restores the bottom entry's mark. -/

/-- `f` with dynamic slots 1 and 2. -/
def dFun : Func := { fFun with dyns := [{ id := 1 }, { id := 2 }] }

/-- A 32-byte frame with static slot 0 at offset 16 and an extra entry
for the dynamic slot 1 at the same offset, which only static slots use
(`FrameLayout.WF` constrains no other entry). -/
def frameD (O : Nat) : FrameLayout :=
  { size := 32, outArea := O, slotOff := fun s => if s = 0 ∨ s = 1 then some 16 else none }

/-- The size temporary. -/
def szT : Temp .size := ⟨3⟩

/-- `dFun`'s activation at frame base `base`, stack pointer `base - 32`,
the size temporary holding `n`. -/
def dActAt (base O : Nat) (n : BitVec 64) : FAct :=
  ⟨0, dFun, frameD O, base, base, FTemps.zero.set szT n, [], base - 32, [], 0⟩

/-- At the stack's top, with no outgoing area. -/
def dAct (n : BitVec 64) : FAct := dActAt 0x20000 0 n

/-- `int a[n]; a[0] = 7; return a[0];`, `a` the dynamic slot 1, with
`n * sizeof (int)` in the size temporary. The flat rule reads the size
only; the dimension (the size again, as for the byte template
`unsigned char[•]`, `DynDecl.bytes`) is erased (`dims_erased`), so `a`
is here a byte array of its size, exercising allocation and cleanup. -/
def vlaBody : List Inst := [.dynAlloc 1 (.temp szT) [.temp szT], .op (.store (Expr.slot 1) (Expr.const (w := .b32) (s := true) 7) 4),
    .op (.load (ti 0) (.slot 1) 4 .plain), .free [1]]

/-- The block of a 4-byte VLA at stack pointer `0x1FFE0`. -/
def vlaE : FDyn := ⟨some 1, 0x1FFD0, 4, 0x1FFE0⟩

theorem vla_reads_7 : ∃ m, Star (flatLTS [unit1] FL1) (.run (dAct 4) vlaBody fTerm [] m1)
    [.retOut (some (.mk 32 7)) m] (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.silent (.dynAlloc rfl rfl (by decide) (by decide)) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.freeDyn (seg := [vlaE]) (rest := []) rfl rfl rfl (frameMem_refl _ _ _)) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 7⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl))
    (.refl _)

/-- `p = __builtin_alloca(4); *p = 9; return *p;`. -/
def allocaBody : List Inst := [.alloca ⟨1⟩ (.temp szT),
    .op (.store (Expr.temp (⟨1⟩ : Temp .ptr)) (Expr.const (w := .b32) (s := true) 9) 4),
    .op (.load (ti 0) (.temp (⟨1⟩ : Temp .ptr)) 4 .plain)]

theorem alloca_reads_9 : ∃ m, Star (flatLTS [unit1] FL1) (.run (dAct 4) allocaBody fTerm [] m1)
    [.retOut (some (.mk 32 9)) m] (.wait [] m 0x20000 []) := by
  apply Exists.intro
  refine Star.silent (.alloca rfl (by decide) (by decide)) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.instr rfl) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 9⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl))
    (.refl _)

/-- The `alloca` step itself: the result temporary holds the block's
base `0x1FFD0`, the stack pointer drops by 16, and the anonymous entry
records the exact size and the old stack pointer. -/
theorem alloca_step : (flatLTS [unit1] FL1).step (.run (dAct 4) allocaBody fTerm [] m1) none
    (.run { dAct 4 with
        temps := (dAct 4).temps.set (⟨1⟩ : Temp .ptr) 0x1FFD0, sp := 0x1FFD0,
        dyn := [⟨none, 0x1FFD0, 4, 0x1FFE0⟩] } allocaBody.tail fTerm [] m1) :=
  .alloca (v := 4) rfl (by decide) (by decide)

/-- `dAct 20` with a second size temporary `t4 = 4`. -/
def dAct2 : FAct := { dAct 20 with temps := (dAct 20).temps.set (⟨4⟩ : Temp .size) 4 }

/-- `vlaBody` sized by `t4`. -/
def secBody : List Inst := .dynAlloc 1 (.temp (⟨4⟩ : Temp .size)) [.temp (⟨4⟩ : Temp .size)] :: vlaBody.tail

/-- The 20-byte first instance and the 4-byte second one. -/
def secA : FAct := { dAct2 with sp := 0x1FFC0, dyn := [⟨some 1, 0x1FFC0, 20, 0x1FFE0⟩] }
def secC : FAct := { dAct2 with sp := 0x1FFD0, dyn := [⟨some 1, 0x1FFD0, 4, 0x1FFE0⟩] }

/-- A second instance of a VLA site after its release gets a fresh
binding: the 20-byte first instance is at `0x1FFC0`, the release unbinds
the slot, and the 4-byte second instance is at `0x1FFD0`, where it reads
its own store. -/
theorem vla_second_instance :
    (flatLTS [unit1] FL1).step (.run dAct2 (.dynAlloc 1 (.temp szT) [.temp szT] :: .free [1] :: secBody) fTerm [] m1) none
      (.run secA (.free [1] :: secBody) fTerm [] m1) ∧ secA.slotAddr 1 = some 0x1FFC0 ∧
    (flatLTS [unit1] FL1).step (.run secA (.free [1] :: secBody) fTerm [] m1) none (.run dAct2 secBody fTerm [] m1) ∧
    dAct2.slotAddr 1 = none ∧
    (flatLTS [unit1] FL1).step (.run dAct2 secBody fTerm [] m1) none (.run secC secBody.tail fTerm [] m1) ∧
    secC.slotAddr 1 = some 0x1FFD0 ∧
    ∃ m, Star (flatLTS [unit1] FL1) (.run secC secBody.tail fTerm [] m1) [.retOut (some (.mk 32 7)) m]
      (.wait [] m 0x20000 []) := by
  refine ⟨.dynAlloc (v := 20) rfl rfl (by decide) (by decide), rfl,
    .freeDyn (seg := [⟨some 1, 0x1FFC0, 20, 0x1FFE0⟩]) (rest := []) rfl rfl rfl (frameMem_refl _ _ _), rfl,
    .dynAlloc (v := 4) rfl rfl (by decide) (by decide), rfl, ?_⟩
  apply Exists.intro
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.freeDyn (seg := [vlaE]) (rest := []) rfl rfl rfl (frameMem_refl _ _ _)) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 7⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl))
    (.refl _)

/-- `f` with slot 0 declared both static and dynamic, and a live
dynamic entry for it at `0x1FF00`. -/
def cdFun : Func := { dFun with dyns := [{ id := 0 }, { id := 1 }] }
def cAct : FAct := { dAct 4 with fn := cdFun, dyn := [⟨some 0, 0x1FF00, 4, 0x1FFE0⟩] }

/-- The lookup is static-first: a slot declared static resolves by its
frame offset even with a competing live dynamic entry. -/
theorem static_first_collision :
    cAct.slotAddr 0 = some (0x20000 - 16) ∧ (cAct.dyn.find? (·.slot == some 0)).map (·.addr) = some 0x1FF00 :=
  ⟨rfl, rfl⟩

/-- A dynamic slot resolves only through its live instance, never
through `slotOff`: with slot 1's extra entry at offset 16, the address
`base - 16` of the static slot 0, which a load through slot 0 reads, a
load through slot 1 after `free [1]` is undefined. -/
theorem vla_read_after_free_wrong :
    (frameD 0).slotOff 1 = some 16 ∧ (dAct 4).slotAddr 1 = none ∧ (dAct 4).slotAddr 0 = some (0x20000 - 16) ∧
    Star (flatLTS [unit1] FL1)
      (.run (dAct 4) [.dynAlloc 1 (.temp szT) [.temp szT], .free [1], .op (.load (ti 0) (.slot 1) 4 .plain)] fTerm [] m1) [] .wrong ∧
    (∃ s, (flatLTS [unit1] FL1).step (.run (dAct 4) [.op (.load (ti 0) (.slot 0) 4 .plain)] fTerm [] m1) none s ∧
      s ≠ .wrong) := by
  refine ⟨rfl, rfl, rfl, ?_, ⟨_, .instr rfl, nofun⟩⟩
  refine Star.silent (.dynAlloc rfl rfl (by decide) (by decide)) ?_
  refine Star.silent (.freeDyn (seg := [vlaE]) (rest := []) rfl rfl rfl (frameMem_refl _ _ _)) ?_
  exact Star.silent (.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl) (.refl _)

/-- The two blocks of `two_allocs_leaf`, newest first. -/
def twoE : List FDyn := [⟨some 2, 0x1FFB0, 20, 0x1FFD0⟩, ⟨some 1, 0x1FFD0, 5, 0x1FFE0⟩]

/-- Two allocations in a leaf (`O = 0`), of 5 and 20 bytes: both bases
are 16-aligned (`0x1FFD0` and `0x1FFB0`), the stack pointer moves by the
rounded sizes, and each slot resolves to its own block. -/
theorem two_allocs_leaf : ∃ a, (flatLTS [unit1] FL1).step (.run (dAct 5) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run a [] fTerm [] m1) ∧
    (flatLTS [unit1] FL1).step (.run { a with temps := a.temps.set szT 20 } [.dynAlloc 2 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run { a with temps := a.temps.set szT 20, sp := 0x1FFB0, dyn := twoE } [] fTerm [] m1) ∧
    a.sp = 0x1FFD0 ∧ 0x1FFD0 % 16 = 0 ∧ 0x1FFB0 % 16 = 0 ∧
    FAct.slotAddr { a with sp := 0x1FFB0, dyn := twoE } 1 = some 0x1FFD0 ∧
    FAct.slotAddr { a with sp := 0x1FFB0, dyn := twoE } 2 = some 0x1FFB0 :=
  ⟨_, .dynAlloc (v := 5) rfl rfl (by decide) (by decide), .dynAlloc (v := 20) rfl rfl (by decide) (by decide), rfl, rfl,
    rfl, rfl, rfl⟩

/-! #### Determinism of the dynamic steps

What a dynamic allocation steps to, as a function (`dynNext`), and what
a `free` can step to (`free_det`): every negative case below follows. -/

/-- The one successor of a dynamic allocation, if any. -/
def dynNext (FL : FlatLayout) (a : FAct) (i : Inst) (b : List Inst) (t : Term) (stk : List FFrame) (m : FMem) :
    Option FState :=
  match a.dynSize FL i with
  | none => none
  | some none => some .wrong
  | some (some v) =>
    if C.Mem.addrBound < 16 + C.vlaBytes v.toNat then some .wrong
    else if a.sp < FL.stackLo + dynRound (C.vlaBytes v.toNat) + a.fl.outArea then some .fault
    else match i with
      | .dynAlloc s _ _ => some (.run { a with
          sp := a.sp - dynRound (C.vlaBytes v.toNat) - a.fl.outArea,
          dyn := ⟨some s, a.sp - dynRound (C.vlaBytes v.toNat), C.vlaBytes v.toNat, a.sp⟩ :: a.dyn } b t stk m)
      | .alloca x _ => some (.run { a with
          temps := a.temps.set x (BitVec.ofNat 64 (a.sp - dynRound (C.vlaBytes v.toNat))),
          sp := a.sp - dynRound (C.vlaBytes v.toNat) - a.fl.outArea,
          dyn := ⟨none, a.sp - dynRound (C.vlaBytes v.toNat), C.vlaBytes v.toNat, a.sp⟩ :: a.dyn } b t stk m)
      | _ => none

theorem dyn_det {gs : List Cfg.Unit} {FL : FlatLayout} {a : FAct} {i : Inst} {b : List Inst} {t : Term}
    {stk : List FFrame} {m : FMem} {l : Option C.Event} {t' : FState} (hi : i.isDyn = true)
    (h : FStep gs FL (.run a (i :: b) t stk m) l t') : l = none ∧ dynNext FL a i b t stk m = some t' := by
  cases h with
  | dynAlloc hs he hd hr =>
    refine ⟨rfl, ?_⟩
    simp only [dynNext, FAct.dynSize, hs, he, ↓reduceIte]
    split
    · rename_i h; exact absurd h (Nat.not_lt.2 hd)
    split
    · rename_i h; exact absurd h (Nat.not_lt.2 hr)
    rfl
  | alloca he hd hr =>
    refine ⟨rfl, ?_⟩
    simp only [dynNext, FAct.dynSize, he]
    split
    · rename_i h; exact absurd h (Nat.not_lt.2 hd)
    split
    · rename_i h; exact absurd h (Nat.not_lt.2 hr)
    rfl
  | dynFault h1 h2 h3 =>
    refine ⟨rfl, ?_⟩
    simp only [dynNext, h1]
    split
    · rename_i h; exact absurd h (Nat.not_lt.2 h2)
    try split
    all_goals first | rfl | (rename_i h; exact absurd h3 h)
  | dynWrong h =>
    refine ⟨rfl, ?_⟩
    rcases h with h | ⟨_, h, h'⟩
    · simp only [dynNext, h]
    · simp only [dynNext, h]
      try split
      all_goals first | rfl | (rename_i h; exact absurd h' h)
  | _ => simp [Inst.isDyn] at hi

/-- No step of a dynamic allocation other than `dynNext`'s. -/
theorem no_dyn_step {gs : List Cfg.Unit} {FL : FlatLayout} {a : FAct} {i : Inst} {b : List Inst} {t : Term}
    {stk : List FFrame} {m : FMem} {l : Option C.Event} {t' : FState} (hi : i.isDyn = true) {o : Option FState}
    (ho : dynNext FL a i b t stk m = o) (hne : o ≠ some t') : ¬ FStep gs FL (.run a (i :: b) t stk m) l t' :=
  fun h => hne (ho ▸ (dyn_det hi h).2)

/-- A `free` either releases no dynamic slot, or pops exactly the newest
entries, one per dynamic slot it names. -/
theorem free_det {gs : List Cfg.Unit} {FL : FlatLayout} {a : FAct} {ss : List SlotId} {b : List Inst} {t : Term}
    {stk : List FFrame} {m : FMem} {l : Option C.Event} {t' : FState}
    (h : FStep gs FL (.run a (.free ss :: b) t stk m) l t') :
    l = none ∧ ((a.dynOf ss = [] ∧ t' = .run a b t stk m) ∨
      ∃ e m', (a.dyn.take (a.dynOf ss).length).map (·.slot) = (a.dynOf ss).map some ∧
        (a.dyn.take (a.dynOf ss).length).getLast? = some e ∧ FrameMem a.sp e.mark m m' ∧
        t' = .run { a with sp := e.mark, dyn := a.dyn.drop (a.dynOf ss).length } b t stk m') := by
  cases h with
  | free hd => exact ⟨rfl, .inl ⟨hd, rfl⟩⟩
  | @freeDyn _ _ _ _ _ _ seg rest e m' hd hs hl hm =>
    have hlen : (a.dynOf ss).length = seg.length := by simpa using (congrArg List.length hs).symm
    refine ⟨rfl, .inr ⟨e, m', ?_, ?_, hm, ?_⟩⟩ <;> rw [hd, hlen] <;> simp [hs, hl]
  | dynFault h => simp [FAct.dynSize] at h
  | dynWrong h => rcases h with h | ⟨_, h, _⟩ <;> simp [FAct.dynSize] at h

theorem no_free_step {gs : List Cfg.Unit} {FL : FlatLayout} {a : FAct} {ss : List SlotId} {b : List Inst} {t : Term}
    {stk : List FFrame} {m : FMem} {l : Option C.Event} {t' : FState} (h1 : a.dynOf ss ≠ [])
    (h2 : (a.dyn.take (a.dynOf ss).length).map (·.slot) ≠ (a.dynOf ss).map some) :
    ¬ FStep gs FL (.run a (.free ss :: b) t stk m) l t' := fun h => by
  rcases (free_det h).2 with ⟨hd, -⟩ | ⟨_, _, hs, -⟩
  · exact h1 hd
  · exact h2 hs

/-! #### The size domain -/

/-- `s` steps silently to `.wrong` and cannot fault ... -/
def WrongOnly (s : FState) : Prop :=
  (flatLTS [unit1] FL1).step s none .wrong ∧ ¬ (flatLTS [unit1] FL1).step s none .fault
/-- ... or faults and is not undefined. -/
def FaultOnly (s : FState) : Prop :=
  (flatLTS [unit1] FL1).step s none .fault ∧ ¬ (flatLTS [unit1] FL1).step s none .wrong

/-- An activation with `n = addrBound - k`. -/
def dBig (k : Nat) : FAct := dAct (BitVec.ofNat 64 (C.Mem.addrBound - k))

/-- The size domain, on `FL1`'s 64 KiB stack, for both forms:
`UINT64_MAX` and `addrBound - 15` are undefined (`16 + vlaBytes n >
addrBound`) and do not fault; `addrBound - 16` is in the domain, where
the stack cannot hold it: the fault, and not undefined. -/
theorem size_domain :
    WrongOnly (.run (dAct (BitVec.allOnes 64)) vlaBody fTerm [] m1) ∧
    WrongOnly (.run (dAct (BitVec.allOnes 64)) allocaBody fTerm [] m1) ∧
    WrongOnly (.run (dBig 15) vlaBody fTerm [] m1) ∧ WrongOnly (.run (dBig 15) allocaBody fTerm [] m1) ∧
    FaultOnly (.run (dBig 16) vlaBody fTerm [] m1) ∧ FaultOnly (.run (dBig 16) allocaBody fTerm [] m1) :=
  ⟨⟨.dynWrong (.inr ⟨_, rfl, by decide⟩), no_dyn_step rfl (o := some .wrong) rfl nofun⟩,
   ⟨.dynWrong (.inr ⟨_, rfl, by decide⟩), no_dyn_step rfl (o := some .wrong) rfl nofun⟩,
   ⟨.dynWrong (.inr ⟨_, rfl, by decide⟩), no_dyn_step rfl (o := some .wrong) rfl nofun⟩,
   ⟨.dynWrong (.inr ⟨_, rfl, by decide⟩), no_dyn_step rfl (o := some .wrong) rfl nofun⟩,
   ⟨.dynFault rfl (by decide) (by decide), no_dyn_step rfl (o := some .fault) rfl nofun⟩,
   ⟨.dynFault rfl (by decide) (by decide), no_dyn_step rfl (o := some .fault) rfl nofun⟩⟩

/-- Unsigned `1 / 0`. -/
def divZero : Expr .size := Expr.bin .div (.const 1) (.const 0)

/-- A size whose evaluation fails is undefined, for both forms. -/
theorem size_eval_fails_wrong :
    (flatLTS [unit1] FL1).step (.run (dAct 0) [.dynAlloc 1 divZero [divZero]] fTerm [] m1) none .wrong ∧
    (flatLTS [unit1] FL1).step (.run (dAct 0) [.alloca ⟨1⟩ divZero] fTerm [] m1) none .wrong :=
  ⟨.dynWrong (.inl rfl), .dynWrong (.inl rfl)⟩

/-- The flat rule does not read the dimensions (flat memory has no
types): `dynAlloc 1 24 [1 / 0]` allocates as the size alone says, 24
bytes at `0x1FFC0`, the stack pointer moved by 32 (`dynRound`), though
its dimension fails to evaluate (where `Cfg`'s block rule is undefined,
`Cfg.SemTests.dynAlloc_bad_dim`). -/
theorem dims_erased :
    (flatLTS [unit1] FL1).step (.run (dAct 24) [.dynAlloc 1 (.temp szT) [divZero]] fTerm [] m1) none
      (.run { dAct 24 with sp := 0x1FFC0, dyn := [⟨some 1, 0x1FFC0, 24, 0x1FFE0⟩] } [] fTerm [] m1) ∧
    (dAct 24).sp - 0x1FFC0 = 32 :=
  ⟨.dynAlloc (v := 24) rfl rfl (by decide) (by decide), rfl⟩

/-- A `dynAlloc` of the undeclared slot 3 has no step, whether its size
fits, is outside the domain, or fails to evaluate. -/
theorem undeclared_slot_no_step : ∀ l s',
    ¬ (flatLTS [unit1] FL1).step (.run (dAct 4) [.dynAlloc 3 (.temp szT) [.temp szT]] fTerm [] m1) l s' ∧
    ¬ (flatLTS [unit1] FL1).step (.run (dAct (BitVec.allOnes 64)) [.dynAlloc 3 (.temp szT) [.temp szT]] fTerm [] m1) l s' ∧
    ¬ (flatLTS [unit1] FL1).step (.run (dAct 0) [.dynAlloc 3 divZero [divZero]] fTerm [] m1) l s' := fun _ _ =>
  ⟨no_dyn_step rfl (o := none) rfl nofun, no_dyn_step rfl (o := none) rfl nofun, no_dyn_step rfl (o := none) rfl nofun⟩

/-! #### Room on the stack -/

/-- An activation `h` bytes above the stack's bottom (its stack pointer
`stackLo + h`), with outgoing area `O`. -/
def dRoom (O h : Nat) (n : BitVec 64) : FAct := dActAt (0x10000 + h + 32) O n

/-- The rounding and outgoing-area boundaries, each verdict the only
one. In a leaf (`O = 0`) with 48 bytes of room, 48 bytes fit exactly and
49 (`N = 64`) fault; with `O = 128` and 160 bytes of room, 32 bytes fit
exactly, the block above the outgoing area, and 33 (`N = 48`) fault. -/
theorem room_boundaries :
    (flatLTS [unit1] FL1).step (.run (dRoom 0 48 48) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run { dRoom 0 48 48 with sp := 0x10000, dyn := [⟨some 1, 0x10000, 48, 0x10030⟩] } [] fTerm [] m1) ∧
    ¬ (flatLTS [unit1] FL1).step (.run (dRoom 0 48 48) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none .fault ∧
    (flatLTS [unit1] FL1).step (.run (dRoom 0 48 49) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none .fault ∧
    (∀ a, ¬ (flatLTS [unit1] FL1).step (.run (dRoom 0 48 49) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run a [] fTerm [] m1)) ∧
    (flatLTS [unit1] FL1).step (.run (dRoom 128 160 32) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run { dRoom 128 160 32 with sp := 0x10000, dyn := [⟨some 1, 0x10080, 32, 0x100A0⟩] } [] fTerm [] m1) ∧
    ¬ (flatLTS [unit1] FL1).step (.run (dRoom 128 160 32) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none .fault ∧
    (flatLTS [unit1] FL1).step (.run (dRoom 128 160 33) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none .fault ∧
    (∀ a, ¬ (flatLTS [unit1] FL1).step (.run (dRoom 128 160 33) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run a [] fTerm [] m1)) :=
  ⟨.dynAlloc (v := 48) rfl rfl (by decide) (by decide), no_dyn_step rfl (o := some (.run _ _ _ _ _)) rfl nofun,
   .dynFault rfl (by decide) (by decide), fun _ => no_dyn_step rfl (o := some .fault) rfl nofun,
   .dynAlloc (v := 32) rfl rfl (by decide) (by decide), no_dyn_step rfl (o := some (.run _ _ _ _ _)) rfl nofun,
   .dynFault rfl (by decide) (by decide), fun _ => no_dyn_step rfl (o := some .fault) rfl nofun⟩

/-- Zero-size requests, with `O = 128`: each is a one-byte block, the
stack pointer drops by `16 + O`, and two live ones have distinct bases
(`0x1FFD0`, `0x1FF40`); an `alloca(0)` likewise. -/
def zAct : FAct := dActAt 0x20000 128 0
def z1 : FAct := { zAct with sp := 0x1FF50, dyn := [⟨some 1, 0x1FFD0, 1, 0x1FFE0⟩] }
def z2 : FAct := { zAct with sp := 0x1FEC0, dyn := [⟨some 2, 0x1FF40, 1, 0x1FF50⟩, ⟨some 1, 0x1FFD0, 1, 0x1FFE0⟩] }

theorem zero_size :
    (flatLTS [unit1] FL1).step (.run zAct [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none (.run z1 [] fTerm [] m1) ∧
    (flatLTS [unit1] FL1).step (.run z1 [.dynAlloc 2 (.temp szT) [.temp szT]] fTerm [] m1) none (.run z2 [] fTerm [] m1) ∧
    z2.slotAddr 1 = some 0x1FFD0 ∧ z2.slotAddr 2 = some 0x1FF40 ∧
    (flatLTS [unit1] FL1).step (.run zAct [.alloca ⟨1⟩ (.temp szT)] fTerm [] m1) none
      (.run { zAct with
        temps := zAct.temps.set (⟨1⟩ : Temp .ptr) 0x1FFD0, sp := 0x1FF50,
        dyn := [⟨none, 0x1FFD0, 1, 0x1FFE0⟩] } [] fTerm [] m1) :=
  ⟨.dynAlloc (v := 0) rfl rfl (by decide) (by decide), .dynAlloc (v := 0) rfl rfl (by decide) (by decide), rfl, rfl,
   .alloca (v := 0) rfl (by decide) (by decide)⟩

/-! #### Live extents -/

/-- A 5-byte block at `0x1FFD0` with `O = 128`, from `dynAlloc` and from
`alloca`. -/
def x5 : FAct := { dActAt 0x20000 128 5 with sp := 0x1FF50, dyn := [⟨some 1, 0x1FFD0, 5, 0x1FFE0⟩] }
def xa : FAct := { dActAt 0x20000 128 5 with
  temps := (dActAt 0x20000 128 5).temps.set (⟨1⟩ : Temp .ptr) 0x1FFD0,
  sp := 0x1FF50, dyn := [⟨none, 0x1FFD0, 5, 0x1FFE0⟩] }

/-- The live extent ends at the block's last byte `0x1FFD4`: its
rounding padding (`0x1FFD5`, `0x1FFDF`) and the new outgoing area
(`0x1FF50`, `0x1FFCF`) are reserved, as for a suspended activation
(`stackReserved`); static slot 0 is not. -/
theorem live_extents :
    (flatLTS [unit1] FL1).step (.run (dActAt 0x20000 128 5) [.dynAlloc 1 (.temp szT) [.temp szT]] fTerm [] m1) none
      (.run x5 [] fTerm [] m1) ∧
    (flatLTS [unit1] FL1).step (.run (dActAt 0x20000 128 5) [.alloca ⟨1⟩ (.temp szT)] fTerm [] m1) none
      (.run xa [] fTerm [] m1) ∧
    [0x1FFD0, 0x1FFD4, 0x1FFD5, 0x1FFDF, 0x1FF50, 0x1FFCF, 0x1FFF0].map x5.reserved =
      [false, false, true, true, true, true, false] ∧
    [0x1FFD0, 0x1FFD4, 0x1FFD5, 0x1FFDF, 0x1FF50, 0x1FFCF, 0x1FFF0].map xa.reserved =
      [false, false, true, true, true, true, false] ∧
    [0x1FFD0, 0x1FFD4, 0x1FFD5, 0x1FFDF, 0x1FF50, 0x1FFCF, 0x1FFF0].map
      (stackReserved [.internal x5 none [] fTerm]) = [false, false, true, true, true, true, false] :=
  ⟨.dynAlloc (v := 5) rfl rfl (by decide) (by decide), .alloca (v := 5) rfl (by decide) (by decide), rfl, rfl, rfl⟩

/-! #### Releases -/

/-- `f` with dynamic slots 1, 2 and 3, and three live one-byte
instances, slot 3 newest. -/
def dFun3 : Func := { dFun with dyns := [{ id := 1 }, { id := 2 }, { id := 3 }] }
def e1 : FDyn := ⟨some 1, 0x1FFD0, 1, 0x1FFE0⟩
def e2 : FDyn := ⟨some 2, 0x1FFC0, 1, 0x1FFD0⟩
def e3 : FDyn := ⟨some 3, 0x1FFB0, 1, 0x1FFC0⟩
def r3 : FAct := { dActAt 0x20000 0 0 with fn := dFun3, sp := 0x1FFB0, dyn := [e3, e2, e1] }
/-- After the release of slot 3. -/
def r2 : FAct := { r3 with sp := 0x1FFC0, dyn := [e2, e1] }
/-- With an `alloca` block newer than slot 2's. -/
def rA : FAct := { r3 with dyn := [⟨none, 0x1FFB0, 1, 0x1FFC0⟩, e2, e1] }

/-- `free [3, 2]` pops slots 3 and 2, restoring slot 2's mark and keeping
slot 1; `free [0, 3]`, with the static slot 0, pops slot 3 only; `free
[0]` keeps the live entries. -/
theorem release_segments :
    (flatLTS [unit1] FL1).step (.run r3 [.free [3, 2]] fTerm [] m1) none
      (.run { r3 with sp := 0x1FFD0, dyn := [e1] } [] fTerm [] m1) ∧
    (flatLTS [unit1] FL1).step (.run r3 [.free [0, 3]] fTerm [] m1) none (.run r2 [] fTerm [] m1) ∧
    (flatLTS [unit1] FL1).step (.run r3 [.free [0]] fTerm [] m1) none (.run r3 [] fTerm [] m1) :=
  ⟨.freeDyn (seg := [e3, e2]) (rest := [e1]) rfl rfl rfl (frameMem_refl _ _ _),
   .freeDyn (seg := [e3]) (rest := [e2, e1]) rfl rfl rfl (frameMem_refl _ _ _), .free rfl⟩

/-- No release in the wrong order (`free [2, 3]`), of a slot that is not
newest (`free [2]`), of a slot with no live instance (`free [3]` after
its release), or across a newer `alloca` block. -/
theorem release_no_step : ∀ l s',
    ¬ (flatLTS [unit1] FL1).step (.run r3 [.free [2, 3]] fTerm [] m1) l s' ∧
    ¬ (flatLTS [unit1] FL1).step (.run r3 [.free [2]] fTerm [] m1) l s' ∧
    ¬ (flatLTS [unit1] FL1).step (.run r2 [.free [3]] fTerm [] m1) l s' ∧
    ¬ (flatLTS [unit1] FL1).step (.run rA [.free [2]] fTerm [] m1) l s' := fun _ _ =>
  ⟨no_free_step (by decide) (by decide), no_free_step (by decide) (by decide), no_free_step (by decide) (by decide),
   no_free_step (by decide) (by decide)⟩

/-- `m1` with the byte at `x` changed. -/
def mFree (x : Nat) : FMem := fun y => if y = x then some 99 else m1 y

theorem frameMem_one {lo hi x : Nat} (h : lo ≤ x ∧ x < hi) (hm : (m1 x).isSome = true) :
    FrameMem lo hi m1 (mFree x) := by
  intro y
  by_cases hy : y = x
  · subst hy; exact ⟨fun _ => by simp [mFree, hm], fun h' => absurd h h'⟩
  · exact ⟨fun _ => by simp [mFree, hy], fun _ => by simp [mFree, hy]⟩

/-- Two 4-byte VLAs with `O = 128`: slot 1's at `0x1FFD0` (outgoing area
`[0x1FF50, 0x1FFD0)`) and slot 2's at `0x1FF40` (outgoing area
`[0x1FEC0, 0x1FF40)`). -/
def f1 : FDyn := ⟨some 1, 0x1FFD0, 4, 0x1FFE0⟩
def f2 : FDyn := ⟨some 2, 0x1FF40, 4, 0x1FF50⟩
def fA : FAct := { dActAt 0x20000 128 4 with sp := 0x1FEC0, dyn := [f2, f1] }

/-- The release's `FrameMem` effect on `[0x1FEC0, 0x1FF50)`: a byte of
the reclaimed outgoing area may change, but not its mapping; the
restored window (`0x1FF50`, now slot 1's outgoing area) and the
surviving block (`0x1FFD0`) keep their bytes. -/
theorem free_frameMem :
    (flatLTS [unit1] FL1).step (.run fA [.free [2]] fTerm [] m1) none
      (.run { fA with sp := 0x1FF50, dyn := [f1] } [] fTerm [] (mFree 0x1FEC0)) ∧
    ∀ l a' m', (flatLTS [unit1] FL1).step (.run fA [.free [2]] fTerm [] m1) l (.run a' [] fTerm [] m') →
      (m' 0x1FEC0).isSome = (m1 0x1FEC0).isSome ∧ m' 0x1FF50 = m1 0x1FF50 ∧ m' 0x1FFD0 = m1 0x1FFD0 ∧
      a'.sp = 0x1FF50 ∧ a'.dyn = [f1] := by
  refine ⟨.freeDyn (seg := [f2]) (rest := [f1]) rfl rfl rfl (frameMem_one (by decide) rfl), fun l a' m' h => ?_⟩
  rcases (free_det h).2 with ⟨hd, -⟩ | ⟨e, m'', -, hl, hm, ht⟩
  · exact absurd hd (by decide)
  · have he : e = f2 := Option.some.inj (hl.symm.trans (rfl : _ = some f2))
    subst he; cases ht
    exact ⟨(hm _).1 (by decide), (hm _).2 (by decide), (hm _).2 (by decide), rfl, rfl⟩

/-! #### Returns with a nonempty `first` -/

/-- `return a[0];` with `first = [1]`. -/
def retF : Term := .ret (some ⟨.cint, .temp (ti 0)⟩) [1]

/-- The activation at that return, `O = 128`, `a[0] = 7` read. -/
def rS : FAct := { dActAt 0x20000 128 4 with
  temps := (dActAt 0x20000 128 4).temps.set (ti 0) 7, sp := 0x1FF50,
  dyn := [⟨some 1, 0x1FFD0, 4, 0x1FFE0⟩] }

/-- An internal caller with its own stack pointer and live entry. -/
def rCaller : FAct := { dActAt 0x30000 0 0 with sp := 0x2FFC0, dyn := [⟨some 1, 0x2FFD0, 1, 0x2FFE0⟩] }

/-- A return naming a live dynamic slot in `first`: `int a[n]; a[0] = 7;
return a[0];` returns 7 to the environment, and the frame effect reaches
the lowered stack pointer `0x1FF50`; an internal return resumes the
caller with its own stack pointer and live entries; the missing-value
return and an undefined value are as with an empty `first`. -/
theorem ret_first :
    (∃ m, Star (flatLTS [unit1] FL1) (.run (dActAt 0x20000 128 4) (vlaBody.take 3) retF [] m1)
      [.retOut (some (.mk 32 7)) m] (.wait [] m 0x20000 [])) ∧
    (flatLTS [unit1] FL1).step (.run rS [] retF [] m1) (some (.retOut (some (.mk 32 7)) (mFree 0x1FF50)))
      (.wait [] (mFree 0x1FF50) 0x20000 []) ∧
    (∃ a', (flatLTS [unit1] FL1).step (.run rS [] retF [.internal rCaller none [] fTerm] m1) none
      (.run a' [] fTerm [] (mFree 0x1FF50)) ∧ a'.sp = 0x2FFC0 ∧ a'.dyn = rCaller.dyn) ∧
    (flatLTS [unit1] FL1).step (.run rS [] (.ret none [1]) [] m1) (some (.retOut (some (.mk 32 5)) m1))
      (.wait [] m1 0x20000 []) ∧
    (flatLTS [unit1] FL1).step (.run rS [] (.ret (some ⟨.cint, Expr.bin .div (.const 1) (.const 0)⟩) [1]) [] m1) none
      .wrong := by
  refine ⟨?_, .retOut (r := some ⟨.cint, 7⟩) notInternal_nil rfl rfl (frameMem_one (by decide) rfl)
      (fun _ _ _ => rfl),
    ⟨_, .retInternal (r := some ⟨.cint, 7⟩) rfl rfl (frameMem_one (by decide) rfl) rfl, rfl, rfl⟩,
    .retOutMissing (t := .cint) (x := 5) notInternal_nil rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl),
    .retWrong (fun ⟨r, h, _⟩ => by cases r <;> cases h) (fun ⟨_, _, h, _⟩ => nomatch h)⟩
  apply Exists.intro
  refine Star.silent (.dynAlloc (v := 4) rfl rfl (by decide) (by decide)) ?_
  refine Star.silent (.instr rfl) ?_
  refine Star.silent (.instr rfl) ?_
  exact Star.event (.retOut (r := some ⟨.cint, 7⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _) (fun _ _ _ => rfl))
    (.refl _)

/-- `g`'s activation with pointer temporaries `t1 = p` and `t2 = q`. -/
def dynAct (p q : BitVec 64) : FAct :=
  { gAct with temps := (gAct.temps.set (⟨1⟩ : Temp .ptr) p).set (⟨2⟩ : Temp .ptr) q }

/-- `t3 := t1 ± k * stride` (`ptrAddDyn`) with `t1 = p`, the index `k`
of type `.int w s`, read back from `t3`. -/
def addDyn {w : Bits} (s : Bool) (p : BitVec 64) (k : BitVec w.n) (sub : Bool) (st : BitVec 64) : Option (BitVec 64) :=
  ((dynAct p 0).instr FL1 (fun _ => false) (fun _ => false) m1
    (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := s) k) sub (.const st))).map (fun r => r.1.get (⟨3⟩ : Temp .ptr))

/-- `t3 := (t1 - t2) / stride` (`ptrDiffDyn`) with `t1 = p`, `t2 = q`,
read back from `t3`. -/
def diffDyn (p q st : BitVec 64) : Option (BitVec 64) :=
  ((dynAct p q).instr FL1 (fun _ => false) (fun _ => false) m1
    (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.const st))).map (fun r => r.1.get (⟨3⟩ : Temp .offset))

/-- The index is promoted at its own signedness (C17 6.5.6p8): the 32
bits `0xFFFFFFFF` are `-1` signed and `2^32 - 1` unsigned. -/
theorem ptrAddDyn_signed_index : addDyn (w := .b32) true 0x1000 0xFFFFFFFF false 4 = some 0xFFC := by decide
theorem ptrAddDyn_unsigned_index :
    addDyn (w := .b32) false 0x1000 0xFFFFFFFF false 4 = some 0x400000FFC := by decide

/-- The narrow widths too: the 8 bits `0xFF` are `-1` signed and `255`
unsigned, the 16 bits `0xFFFF` are `-1` signed and `65535` unsigned. -/
theorem ptrAddDyn_narrow_index :
    addDyn (w := .b8) true 0x1000 0xFF false 4 = some 0xFFC ∧
      addDyn (w := .b8) false 0x1000 0xFF false 4 = some 0x13FC ∧
      addDyn (w := .b16) true 0x1000 0xFFFF false 4 = some 0xFFC ∧
      addDyn (w := .b16) false 0x1000 0xFFFF false 4 = some 0x40FFC := by decide

/-- Both directions: `p - 1` and `p - (-1)` (`sub`), signed and
unsigned. -/
theorem ptrAddDyn_sub :
    addDyn (w := .b32) true 0x1000 1 true 4 = some 0xFFC ∧ addDyn (w := .b32) false 0x1000 1 true 4 = some 0xFFC ∧
      addDyn (w := .b32) true 0x1000 0xFFFFFFFF true 4 = some 0x1004 ∧
      addDyn (w := .b64) false 0x1000 3 true 8 = some 0xFE8 := by decide

/-- A zero stride (one that wrapped, such as `2^63 * 2`) is defined for
addition and gives `p` back, in both directions, whatever the index. -/
theorem ptrAddDyn_zero_stride :
    addDyn (w := .b32) true 0x1000 5 false 0 = some 0x1000 ∧ addDyn (w := .b32) true 0x1000 1 true 0 = some 0x1000 ∧
      addDyn (w := .b64) false 0x1000 0xFFFFFFFFFFFFFFFF false 0 = some 0x1000 := by decide

/-- A high-bit stride is the unsigned `size_t` value, multiplied exactly
and added modulo `2^64`. -/
theorem ptrAddDyn_high_stride :
    addDyn (w := .b32) true 0x1000 1 false 0x8000000000000000 = some 0x8000000000001000 ∧
      addDyn (w := .b32) true 0x1000 2 false 0x8000000000000000 = some 0x1000 ∧
      addDyn (w := .b32) true 0x1000 0xFFFFFFFF false 0x8000000000000000 = some 0x8000000000001000 ∧
      addDyn (w := .b32) true 0x1000 1 false 0xFFFFFFFFFFFFFFFF = some 0xFFF := by decide

/-- The difference is the exact byte distance divided by the stride:
`(0x1008 - 0x1000) / 4 = 2`, and reversed `-2`. -/
theorem ptrDiffDyn_exact :
    diffDyn 0x1008 0x1000 4 = some 2 ∧ diffDyn 0x1000 0x1008 4 = some (-2) := by decide

/-- Equal pointers at a nonzero stride are defined: the difference is 0,
overwriting a nonzero destination (`t3` starts as `0x55`). -/
theorem ptrDiffDyn_equal :
    (({ dynAct 0x1000 0x1000 with temps := (dynAct 0x1000 0x1000).temps.set (⟨3⟩ : Temp .offset) 0x55 } : FAct).instr
        FL1 (fun _ => false) (fun _ => false) m1 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.const 4))).map
      (fun r => r.1.get (⟨3⟩ : Temp .offset)) = some 0 := by decide

/-- The flat quotient is the bit-vector result, with no `ptrdiff_t`
range guard: at stride 1, `UINT64_MAX - 0` gives the all-ones word, and
`0 - UINT64_MAX` gives 1. -/
theorem ptrDiffDyn_wrap :
    diffDyn 0xFFFFFFFFFFFFFFFF 0 1 = some 0xFFFFFFFFFFFFFFFF ∧ diffDyn 0 0xFFFFFFFFFFFFFFFF 1 = some 1 := by decide

/-- An inexact distance rounds toward negative infinity, as the flat
`ptrDiff` does (and as selection's code computes, `ptrDiff_math`):
`p = 0x1000`, `q = 0x1001`, stride 4 gives `-1` (x86's signed division
would give 0); `-8 / 3` is `-3` and `8 / 3` is `2`. -/
theorem ptrDiffDyn_floor :
    diffDyn 0x1000 0x1001 4 = some (-1) ∧ diffDyn 0x1000 0x1008 3 = some (-3) ∧
      diffDyn 0x1008 0x1000 3 = some 2 := by decide

/-- A high-bit stride divides the exact distance as an unsigned value. -/
theorem ptrDiffDyn_high_stride :
    diffDyn 0x8000000000000000 0 0x8000000000000000 = some 1 ∧
      diffDyn 0x1000 0x1001 0x8000000000000000 = some (-1) ∧
      diffDyn 0x1005 0x1000 0xFFFFFFFFFFFFFFFF = some 0 ∧
      diffDyn 0x1000 0x1001 0xFFFFFFFFFFFFFFFF = some (-1) := by decide

/-- A zero stride is undefined for the difference (`FAct.instr`'s zero
guard, the block rule's positive divisor), even on equal pointers. -/
theorem ptrDiffDyn_zero_stride : diffDyn 0x1000 0x1000 0 = none ∧ diffDyn 0x1008 0x1000 0 = none := by decide

/-- At the state level, a zero-stride difference steps to `.wrong`,
while a zero-stride addition steps on. -/
theorem dyn_ptr_zero_stride (gs : List Cfg.Unit) (b : List Inst) (t : Term) :
    FStep gs FL1 (.run (dynAct 0x1000 0x1000) (.op (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.const 0)) :: b) t [] m1)
      none .wrong ∧
    FStep gs FL1 (.run (dynAct 0x1000 0) (.op (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 1) true
        (.const 0)) :: b) t [] m1) none
      (.run { dynAct 0x1000 0 with temps := (dynAct 0x1000 0).temps.set (⟨3⟩ : Temp .ptr) 0x1000 } b t [] m1) :=
  ⟨.instrWrong (fun _ _ _ _ h => by cases h) rfl rfl rfl, .instr rfl⟩

/-- At the state level, nonzero-stride steps leave memory as it was
(`m1` before and after): the addition `0x1000 + 1 * 4`, the exact
difference `(0x1008 - 0x1000) / 4 = 2`, and the inexact negative one
`(0x1000 - 0x1001) / 4 = -1`. -/
theorem dyn_ptr_keeps_mem (gs : List Cfg.Unit) (b : List Inst) (t : Term) :
    FStep gs FL1 (.run (dynAct 0x1000 0) (.op (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 1) false
        (.const 4)) :: b) t [] m1) none
      (.run { dynAct 0x1000 0 with temps := (dynAct 0x1000 0).temps.set (⟨3⟩ : Temp .ptr) 0x1004 } b t [] m1) ∧
    FStep gs FL1 (.run (dynAct 0x1008 0x1000) (.op (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.const 4)) :: b) t [] m1)
      none
      (.run { dynAct 0x1008 0x1000 with temps := (dynAct 0x1008 0x1000).temps.set (⟨3⟩ : Temp .offset) 2 } b t [] m1) ∧
    FStep gs FL1 (.run (dynAct 0x1000 0x1001) (.op (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.const 4)) :: b) t [] m1)
      none
      (.run { dynAct 0x1000 0x1001 with temps := (dynAct 0x1000 0x1001).temps.set (⟨3⟩ : Temp .offset) (-1) } b t []
        m1) :=
  ⟨.instr rfl, .instr rfl, .instr rfl⟩

/-- `dynAct p q` with the stride temporary `t4 = st`. -/
def dynActS (p q st : BitVec 64) : FAct :=
  { dynAct p q with temps := (dynAct p q).temps.set (⟨4⟩ : Temp .size) st }

/-- One instruction on `dynActS p q st`, read back from `t3`. -/
def runDyn {t : Sty} (p q st : BitVec 64) (i : Instr) : Option (BitVec t.width) :=
  ((dynActS p q st).instr FL1 (fun _ => false) (fun _ => false) m1 i).map (fun r => r.1.get (⟨3⟩ : Temp t))

/-- The stride is an evaluated operand: one instruction reading the stride
temporary `t4`, run with 4 and with 8. -/
theorem dyn_stride_temp :
    runDyn (t := .ptr) 0x1000 0 4 (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 1) false (.temp ⟨4⟩)) =
        some 0x1004 ∧
      runDyn (t := .ptr) 0x1000 0 8 (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 1) false (.temp ⟨4⟩)) =
        some 0x1008 ∧
      runDyn (t := .offset) 0x1008 0x1000 4 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.temp ⟨4⟩)) = some 2 ∧
      runDyn (t := .offset) 0x1008 0x1000 8 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.temp ⟨4⟩)) = some 1 := by
  decide

/-- A computed stride that wraps to zero (`2^63 * 2` at `size_t`): the
addition keeps `p`, the difference is undefined. The stride temporary
`t4` holds 7, which neither instruction reads. -/
theorem dyn_stride_wrapped :
    runDyn (t := .ptr) 0x1000 0 7 (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 3) false
        (.bin .mul (.const 0x8000000000000000) (.const 2))) = some 0x1000 ∧
      runDyn (t := .offset) 0x1008 0x1000 7 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩)
        (.bin .mul (.const 0x8000000000000000) (.const 2))) = none := by
  decide

/-- A computed stride that wraps to a nonzero value (`(2^63 + 3) * 2` is
6 at `size_t`), with `t4 = 7` unread: `0x1000 + 1 * 6` and
`(0x100C - 0x1000) / 6 = 2`. -/
theorem dyn_stride_computed :
    runDyn (t := .ptr) 0x1000 0 7 (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 1) false
        (.bin .mul (.const 0x8000000000000003) (.const 2))) = some 0x1006 ∧
      runDyn (t := .offset) 0x100C 0x1000 7 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩)
        (.bin .mul (.const 0x8000000000000003) (.const 2))) = some 2 := by
  decide

/-- An operand that fails to evaluate makes the instruction undefined,
whatever the stride: a zero-stride addition with the index `1 / 0` or
with a slot the frame does not have, a difference with either pointer
operand such a slot, and an addition (at index 0, so that any evaluated
stride would give `p`) or a difference whose stride is `1 / 0`. The null
pointer is the evaluable control. -/
theorem dyn_operand_fails :
    runDyn (t := .ptr) 0x1000 0 0 (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩)
        (.bin (w := .b32) (s := true) .div (.const 1) (.const 0)) false (.const 0)) = none ∧
      runDyn (t := .ptr) 0x1000 0 0 (.ptrAddDyn ⟨3⟩ (.slot 9) (.const (s := true) (w := .b32) 1) false (.const 0)) =
        none ∧
      runDyn (t := .ptr) 0x1000 0 0 (.ptrAddDyn ⟨3⟩ .null (.const (s := true) (w := .b32) 1) false (.const 0)) =
        some 0 ∧
      runDyn (t := .offset) 0x1000 0 0 (.ptrDiffDyn ⟨3⟩ (.slot 9) (.temp ⟨2⟩) (.const 4)) = none ∧
      runDyn (t := .offset) 0x1000 0 0 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.slot 9) (.const 4)) = none ∧
      runDyn (t := .offset) 0x1000 0 0 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) .null (.const 4)) = some 0x400 ∧
      runDyn (t := .ptr) 0x1000 0 0 (.ptrAddDyn ⟨3⟩ (.temp ⟨1⟩) (.const (s := true) (w := .b32) 0) false
        (.bin .div (.const 1) (.const 0))) = none ∧
      runDyn (t := .offset) 0x1008 0x1000 0 (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩)
        (.bin .div (.const 1) (.const 0))) = none := by
  decide

/-- The signed 32-bit minimum index, subtracted: the index is read as
`-2^31` before the negation, so `0x1000 - (-2^31) * 1` is `0x80001000`
(not `0xFFFFFFFF80001000`, which a 32-bit negation would give). -/
theorem ptrAddDyn_sub_int_min :
    addDyn (w := .b32) true 0x1000 0x80000000 true 1 = some 0x80001000 := by decide

/-! ### Atomic operations (docs/design/ATOMICS.md, PR A2)

Under the sequential semantics an atomic access is an ordinary one, in
one step (`FAct.instr`): run on `mC`, where each byte of
`[0x9030, 0x9060)` is its address's low byte, with `t1 = &v` (0x9030). -/

/-- One atomic instruction on `wAct 0x9030`, with reserved bytes `R`:
the temporary `t2` (at type `t`) and the four bytes at `v`. -/
def atomRun {t : Sty} (R : Nat → Bool) (i : Instr) : Option (BitVec t.width × List (Option (BitVec 8))) :=
  (Cfg.FAct.instr FLV0 (wAct 0x9030 []) R (fun _ => false) mC i).map
    fun r => (r.1.get (⟨2⟩ : Temp t), (List.range 4).map fun j => r.2 (0x9030 + j))

def bytes4 (x : Nat) : List (Option (BitVec 8)) := (List.range 4).map fun j => some (BitVec.ofNat 8 (x >>> (8 * j)))

/- An atomic load reads as a load: `0x33323130` (the bytes 0x30 to
0x33, little-endian), the memory unchanged. -/
#guard atomRun (t := .int .b32 false) (fun _ => false) (.aload (t := .int .b32 false) ⟨2⟩ (.temp ⟨1⟩) 4 .seqCst .char) =
  some (0x33323130, bytes4 0x33323130)
/- An atomic store writes as a store (a `seq_cst` one too). -/
#guard atomRun (t := .int .b32 false) (fun _ => false) (.astore (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 7) 4 .seqCst) =
  some (0, bytes4 7)
/- `atomic_fetch_add`: the old word in `t2`, the sum stored. -/
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .add ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 1) 4 .relaxed .char) =
  some (0x33323130, bytes4 0x33323131)
/- `sub` wraps at the object's width. -/
#guard atomRun (t := .int .b8 false)
    (fun _ => false) (.armw (t := .int .b8 false) .sub ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b8) (s := false) 0x31) 1 .relaxed .char) =
  some (0x30, [some 0xff, some 0x31, some 0x32, some 0x33])
/- `and`, `or`, `xor` and `xchg`. -/
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .and ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 0xff) 4 .relaxed .char) =
  some (0x33323130, bytes4 0x30)
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .or ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 0x11) 4 .relaxed .char) =
  some (0x33323130, bytes4 0x33323131)
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .xor ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 0x11) 4 .relaxed .char) =
  some (0x33323130, bytes4 0x33323121)
/- An add carries across bytes, and wraps at the width. -/
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .add ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 0xd0) 4 .relaxed .char) =
  some (0x33323130, bytes4 0x33323200)
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .add ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 0xcccdced0) 4 .relaxed .char) =
  some (0x33323130, bytes4 0)
#guard atomRun (t := .int .b32 false)
    (fun _ => false) (.armw (t := .int .b32 false) .xchg ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 9) 4 .seqCst .char) =
  some (0x33323130, bytes4 9)
/- A fence changes nothing. -/
#guard atomRun (t := .int .b32 false) (fun _ => false) (.afence .seqCst) = some (0, bytes4 0x33323130)
/- An integer operation on the bytes the flat machine holds, whatever
the source holds there. On a pointer object (`t = ptr`), where the block
rule has no step for `add` (`IR.Lc.SemTests.lc_armw_ptr_add`), and on
bytes the source holds as indeterminate (`lc_armw_undef`), where it has
none either, the flat machine still adds the words (`ARmwOp.bits`):
more defined than the source, where the source is undefined. Over a
pointer's fragments read as an integer the source is defined
(`lc_armw_frag`): it reads the address's bytes, as the flat machine
does. -/
#guard atomRun (t := .ptr) (fun _ => false) (.armw (t := .ptr) .add ⟨2⟩ (.temp ⟨1⟩) (.temp ⟨1⟩) 8 .seqCst .char) =
  some (0x3736353433323130, bytes4 (0x33323130 + 0x9030))
/- A read-modify-write touching a reserved byte (here the last of the
four) is undefined: `FAct.instr` gives none, so, with the running
state's reserved bytes, `FStep.instrWrong` steps silently to `.wrong`,
as for a load. -/
#guard atomRun (t := .int .b32 false) (fun a => a == 0x9033)
    (.armw (t := .int .b32 false) .add ⟨2⟩ (.temp (t := .ptr) ⟨1⟩) (.const (w := .b32) (s := false) 1) 4 .relaxed .char) = none
#guard atomRun (t := .int .b32 false) (fun a => a == 0x9033) (.aload (t := .int .b32 false) ⟨2⟩ (.temp ⟨1⟩) 4 .relaxed .char) = none

/- A read-modify-write's store is checked as a store: to a byte not
known writable it is undefined, though its read alone (an atomic load)
is defined. -/
#guard (Cfg.FAct.instr FLV0 (wAct 0x9030 []) (fun _ => false) (fun a => a == 0x9030) mC
    (.armw .add (t := .int .b32 false) ⟨2⟩ (.temp ⟨1⟩) (.const 1) 4 .relaxed .char)).isNone
#guard (Cfg.FAct.instr FLV0 (wAct 0x9030 []) (fun _ => false) (fun a => a == 0x9030) mC
    (.aload (t := .int .b32 false) ⟨2⟩ (.temp ⟨1⟩) 4 .relaxed .char)).isSome

/-! ### The frame's header and outgoing area (`FrameLayout.WF`) -/

/-- `g` with an `alloca`: a function with a dynamic allocation, whose
header holds the saved `%rbp` below the return word. -/
def gDyn : Func := { gFun with blocks := [(0, { params := [], body := [.alloca ⟨2⟩ (.temp ⟨3⟩)], term := .ret none })] }

/-- A 32-byte frame with slot 0 at offset `o` and outgoing area `O`. -/
def flG (o O : Nat) : FrameLayout := { size := 32, outArea := O, slotOff := fun s => if s = 0 then some o else none }

theorem header_sizes : gDyn.headerSize .x86_64 = 16 ∧ gFun.headerSize .x86_64 = 8 ∧ gDyn.callsOut = false ∧ gFun.callsOut = false ∧
    hFun.callsOut = true := by
  decide

theorem flG_wf {f : Func} (hs : f.slots = [slot0]) (hc : f.callsOut = false) {o : Nat} (h1 : 4 + f.headerSize .x86_64 ≤ o)
    (h2 : o + 0 ≤ 32) (h3 : o % 4 = 0) (hh : f.headerSize .x86_64 ≤ 32) (hv : f.va = none := by decide) : (flG o 0).WF .x86_64 f where
  size16 := by show 32 % 16 = 0; decide
  slot d hd := by
    rw [hs, List.mem_singleton] at hd; subst hd
    exact ⟨o, rfl, h1, by show o ≤ 32; omega, by decide, by decide, h3⟩
  disjoint d hd d' hd' hne := by
    rw [hs, List.mem_singleton] at hd hd'; subst hd hd'; exact absurd rfl hne
  outSize := .inl rfl
  outCalls h := absurd (hc ▸ h) Bool.false_ne_true
  outHeader := by show 0 + f.headerSize .x86_64 ≤ 32; omega
  outSlots d hd o' ho := by
    rw [hs, List.mem_singleton] at hd; subst hd; cases ho; exact h2
  va h := by rw [hv] at h; cases h

/-- **No slot of a dynamic function occupies its saved `%rbp`**: a slot
`[B - 20, B - 16)`, immediately below the header, is accepted, and one at
`[B - 16, B - 12)`, the saved `%rbp`, rejected, which a static function
accepts. -/
theorem slot_below_header_ok : (flG 20 0).WF .x86_64 gDyn :=
  flG_wf rfl header_sizes.2.2.1 (by rw [header_sizes.1]; decide) (by decide) (by decide) (by rw [header_sizes.1]; decide)

theorem slot_on_saved_rbp_bad : ¬ (flG 16 0).WF .x86_64 gDyn := by
  intro h
  obtain ⟨o, ho, h1, -⟩ := h.slot slot0 List.mem_cons_self
  cases ho; rw [header_sizes.1] at h1; exact absurd h1 (by decide)

theorem slot_on_saved_rbp_static_ok : (flG 16 0).WF .x86_64 gFun :=
  flG_wf rfl header_sizes.2.2.2.1 (by rw [header_sizes.2.1]; decide) (by decide) (by decide) (by rw [header_sizes.2.1]; decide)

/-- A frame of `h`, which calls out, with no slots. -/
def flH (size O : Nat) : FrameLayout := { size, outArea := O, slotOff := fun _ => none }

/-- **The outgoing area lies below the header, has 0 or 128 bytes, and
has 128 in a function that calls out**: `h`'s 144-byte frame with a
128-byte area is accepted; a 128-byte frame that is all area, the return
word inside it, is rejected, as are an area of 0 bytes and one of 1. -/
theorem out_area_ok : (flH 144 128).WF .x86_64 hFun where
  size16 := rfl
  slot d hd := by simp [hFun] at hd
  disjoint d hd := by simp [hFun] at hd
  outSize := .inr rfl
  outCalls _ := rfl
  outHeader := by show 128 + hFun.headerSize .x86_64 ≤ 144; rw [show hFun.headerSize .x86_64 = 8 by decide]; decide
  outSlots d hd := by simp [hFun] at hd
  va h := absurd h (by decide)

theorem out_area_over_header_bad : ¬ (flH 128 128).WF .x86_64 hFun := fun h => by
  have := h.outHeader; rw [show hFun.headerSize .x86_64 = 8 by decide] at this; exact absurd this (by decide)

theorem out_area_missing_bad : ¬ (flH 144 0).WF .x86_64 hFun := fun h =>
  absurd (h.outCalls header_sizes.2.2.2.2) (by decide)

theorem out_area_odd_bad : ¬ (flG 16 1).WF .x86_64 gFun := fun h => by
  rcases h.outSize with e | e <;> exact absurd e (by decide)

/-- A 144-byte frame with slot 0 at offset `o` and a 128-byte outgoing
area. -/
def flS (o : Nat) : FrameLayout := { size := 144, outArea := 128, slotOff := fun s => if s = 0 then some o else none }

/-- `g` with a call out (`e`): a caller. -/
def gCall : Func := { gFun with blocks := [(0, { params := [], body := [hCallE], term := .ret none })] }

theorem gCall_calls : gCall.callsOut = true ∧ gCall.headerSize .x86_64 = 8 := by decide

theorem flS_wf {f : Func} (hs : f.slots = [slot0]) (hh : f.headerSize .x86_64 = 8) {o : Nat} (h1 : 12 ≤ o) (h2 : o + 128 ≤ 144)
    (h3 : o % 4 = 0) (hv : f.va = none := by decide) : (flS o).WF .x86_64 f where
  size16 := by show 144 % 16 = 0; decide
  slot d hd := by
    rw [hs, List.mem_singleton] at hd; subst hd
    exact ⟨o, rfl, by rw [hh]; exact h1, by show o ≤ 144; omega, by decide, by decide, h3⟩
  disjoint d hd d' hd' hne := by
    rw [hs, List.mem_singleton] at hd hd'; subst hd hd'; exact absurd rfl hne
  outSize := .inr rfl
  outCalls _ := rfl
  outHeader := by show 128 + f.headerSize .x86_64 ≤ 144; rw [hh]; decide
  outSlots d hd o' ho := by
    rw [hs, List.mem_singleton] at hd; subst hd; cases ho; exact h2
  va h := by rw [hv] at h; cases h

/-- **A static slot lies above the outgoing area**: with a 128-byte area
in a 144-byte frame, a 4-byte slot at offset 16, just above the area, is
accepted and one at offset 20, reaching into it, refused, in a caller and
in a leaf (which may have the area too). -/
theorem slot_above_area :
    (flS 16).WF .x86_64 gCall ∧ (flS 16).WF .x86_64 gFun ∧ ¬ (flS 20).WF .x86_64 gCall ∧ ¬ (flS 20).WF .x86_64 gFun := by
  have hb : ∀ f : Func, ¬ (flS 20).WF .x86_64 f ∨ f.slots ≠ [slot0] := fun f => by
    by_cases hs : f.slots = [slot0]
    · refine .inl fun h => ?_
      have := h.outSlots slot0 (by rw [hs]; exact List.mem_cons_self) 20 rfl
      exact absurd this (by decide)
    · exact .inr hs
  refine ⟨flS_wf rfl gCall_calls.2 (by decide) (by decide) (by decide),
    flS_wf rfl header_sizes.2.1 (by decide) (by decide) (by decide), ?_, ?_⟩
  · exact (hb gCall).resolve_right (by decide)
  · exact (hb gFun).resolve_right (by decide)

/-- `g` with a dynamic slot whose sole `dynAlloc` is in a successor
block of the entry. -/
def gDynB : Func :=
  { gFun with dyns := [{ id := 1 }],
              blocks := [(0, { params := [], body := [], term := .jump ⟨1, []⟩ }),
                (1, { params := [], body := [.dynAlloc 1 (.temp ⟨3⟩) [.temp ⟨3⟩]], term := .ret none [1] })] }

/-- The header is read from every block: `gDynB`'s is 16 bytes, and its
slot on the saved `%rbp` is refused. -/
theorem header_later_block : gDynB.headerSize .x86_64 = 16 ∧ ¬ (flG 16 0).WF .x86_64 gDynB := by
  have hh : gDynB.headerSize .x86_64 = 16 := by decide
  refine ⟨hh, fun h => ?_⟩
  obtain ⟨o, ho, h1, -⟩ := h.slot slot0 List.mem_cons_self
  cases ho; rw [hh] at h1; exact absurd h1 (by decide)

/-! ### Stored stack pointers

Raw activations whose stored `sp` differs from `base - fl.size`, and a
frame large enough that the argument window is not capped by the top,
so that the rules' use of the stored pointer is observable. -/

/-- `h` with a `0x90`-byte frame at the static floor `0x1FF70`. -/
def hAct90 : FAct := { hAct with fl := { size := 0x90, outArea := 128, slotOff := fun _ => none }, sp := 0x20000 - 0x90 }

/-- A call out from it passes the window bound `0x1FFF0` (`sp + 128`,
not capped at the top) and waits at `0x1FF70`; the return resumes `h`
at `0x1FF70`. -/
theorem ext_call_window_uncapped : (flatLTS [unit1] FL1).step (.run hAct90 [hCallE] hTerm [] m1)
      (some (.extCall "e" [.mk 32 7] 0x1FFF0))
      (.wait [.pending hAct90 (some ⟨.cint, ti 1⟩) (some .cint) "e" [] hTerm] m1 0x1FF70 []) ∧
    ∃ a m, (flatLTS [unit1] FL1).step (.wait [.pending hAct90 (some ⟨.cint, ti 1⟩) (some .cint) "e" [] hTerm] m1 0x1FF70 [])
      (some (.extRet (some (.mk 32 5)) [])) (.run a [] hTerm [] m) ∧ a.sp = 0x1FF70 :=
  ⟨.call (.external (s := ⟨none, "e"⟩) (vs := [⟨.cint, 7⟩]) rfl rfl rfl
    (by intro ds hds d hd _; simp [unit1] at hds; subst hds; simp at hd; subst hd; rfl) rfl),
    _, _, .extRet ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩ rfl rfl, rfl⟩

/-- `h` with a stored stack pointer `0x1FF48`, apart from its static
floor `0x1FFF0`. -/
def hActD : FAct := { hAct with sp := 0x1FF48 }

/-- The external call's return resumes `h` with its stored pointer. -/
theorem extRet_keeps_sp : ∃ a m, (flatLTS [unit1] FL1).step
    (.wait [.pending hActD (some ⟨.cint, ti 1⟩) (some .cint) "e" [] hTerm] m1 0x1FF48 [])
    (some (.extRet (some (.mk 32 5)) [])) (.run a [] hTerm [] m) ∧ a.sp = 0x1FF48 :=
  ⟨_, _, .extRet ⟨m1, m1, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩ rfl rfl, rfl⟩

/-- A callee of `hActD`, with frame `[0x1FF20, 0x1FF40)`. -/
def fActD : FAct := ⟨0, fFun, frame32, 0x1FF40, 0x1FF48, FTemps.zero, [], 0x1FF20, [], 0⟩

def ret3 : Term := .ret (some ⟨.cint, Expr.const (w := .b32) (s := true) 3⟩)

def stkD : List FFrame := [.internal hActD (some ⟨.cint, ti 0⟩) [] hTerm]

/-- Both internal returns resume `h` with its stored pointer. -/
theorem retInternal_keeps_sp :
    (∃ a m, (flatLTS [unit1] FL1).step (.run fActD [] ret3 stkD m1) none (.run a [] hTerm [] m) ∧ a.sp = 0x1FF48) ∧
    ∃ a m, (flatLTS [unit1] FL1).step (.run fActD [] (.ret none) stkD m1) none (.run a [] hTerm [] m) ∧ a.sp = 0x1FF48 :=
  ⟨⟨_, _, .retInternal (r := some ⟨.cint, 3⟩) rfl rfl (frameMem_refl _ _ _) rfl, rfl⟩,
    ⟨_, _, .retInternalMissing (t := .cint) (x := 3) rfl (frameMem_refl _ _ _) rfl, rfl⟩⟩

/-- `hActD` suspended at a call into a variadic function that put 8
bytes of overflow area at its aligned stack pointer (`FAct.vaOut`). -/
def stkDVa : List FFrame := [.internal { hActD with vaOut := 8 } (some ⟨.cint, ti 0⟩) [] hTerm]

/-- **A return releases the caller's overflow area** (varargs-defs
1a-ii): before the callee returns, the 8 bytes at `frameBase 0x1FF48`
are the caller's overflow area (`FAct.inOut`), outside its reserved
bytes; both internal returns, with a value and with none of the
function's type (`retInternalMissing`), resume the caller with
`vaOut = 0`, so those bytes are no longer the area. -/
theorem retInternal_clears_vaOut :
    ({ hActD with vaOut := 8 } : FAct).inOut 0x1FF40 = true ∧
    (∃ a m, (flatLTS [unit1] FL1).step (.run fActD [] ret3 stkDVa m1) none (.run a [] hTerm [] m) ∧
      a.vaOut = 0 ∧ a.inOut 0x1FF40 = false) ∧
    ∃ a m, (flatLTS [unit1] FL1).step (.run fActD [] (.ret none) stkDVa m1) none (.run a [] hTerm [] m) ∧
      a.vaOut = 0 ∧ a.inOut 0x1FF40 = false :=
  ⟨by decide, ⟨_, _, .retInternal (r := some ⟨.cint, 3⟩) rfl rfl (frameMem_refl _ _ _) rfl, rfl, by decide⟩,
    ⟨_, _, .retInternalMissing (t := .cint) (x := 3) rfl (frameMem_refl _ _ _) rfl, rfl, by decide⟩⟩

/-- `h` with the aligned stored pointer `0x1FF40`, suspended at a call
into a variadic function whose 8-byte overflow area is at
`frameBase 0x1FF40 = 0x1FF40`, inside `h`'s frame `[0x1FF40, 0x20000)`;
the callee `fActA` has its frame below it. -/
def hActA : FAct := { hAct with sp := 0x1FF40 }

def fActA : FAct := ⟨0, fFun, frame32, 0x1FF40, 0x1FF40, FTemps.zero, [], 0x1FF20, [], 0⟩

def stkAVa : List FFrame := [.internal { hActA with vaOut := 8 } (some ⟨.cint, ti 0⟩) [] hTerm]

/-- **A return restores the reservation of the caller's overflow area**
(varargs-defs 1a-ii): while the variadic callee runs, the byte
`0x1FF40`, in the caller's frame, is the caller's overflow area and not
reserved (`runReserved`: not the callee's, and the caller's only
through `FAct.inOut`); after either internal
return, with a value or with none (`retInternalMissing`), the resumed
caller has `vaOut = 0` and the same byte is a reserved byte of its
frame again. -/
theorem retInternal_restores_reserved :
    runReserved fActA stkAVa 0x1FF40 = false ∧
    (∃ a m, (flatLTS [unit1] FL1).step (.run fActA [] ret3 stkAVa m1) none (.run a [] hTerm [] m) ∧
      a.vaOut = 0 ∧ a.reserved 0x1FF40 = true) ∧
    ∃ a m, (flatLTS [unit1] FL1).step (.run fActA [] (.ret none) stkAVa m1) none (.run a [] hTerm [] m) ∧
      a.vaOut = 0 ∧ a.reserved 0x1FF40 = true :=
  ⟨by decide, ⟨_, _, .retInternal (r := some ⟨.cint, 3⟩) rfl rfl (frameMem_refl _ _ _) rfl, rfl, by decide⟩,
    ⟨_, _, .retInternalMissing (t := .cint) (x := 3) rfl (frameMem_refl _ _ _) rfl, rfl, by decide⟩⟩

/-- `h` with the unaligned stored pointer `0x10028` calls `f`: `f`'s frame
base is `frameBase 0x10028 = 0x10020`, the lowest that holds its frame,
with saved bound `0x10028` and stack pointer `0x10000` ... -/
theorem internal_call_unaligned : ∃ m', (flatLTS [unit1] FL1).step (.run { hAct with sp := 0x10028 } hBody hTerm [] m1)
    none (.run ⟨0, fFun, frame32, 0x10020, 0x10028, FTemps.zero, [], 0x10000, [], 0⟩ fBody fTerm
      [.internal { hAct with sp := 0x10028 } (some ⟨.cint, ti 0⟩) [hCallE] hTerm] m') :=
  ⟨_, .call (.internal (gs := [unit1]) (FL := FL1) (a := { hAct with sp := 0x10028 }) (s := fSym) (fl := frame32)
    rfl rfl rfl rfl rfl (by decide) (Nat.zero_le _) .plain rfl rfl)⟩

/-- ... and at `0x1001F`, whose aligned base `0x10010` cannot hold it, the
call faults. -/
theorem internal_call_aligned_fault :
    (flatLTS [unit1] FL1).step (.run { hAct with sp := 0x1001F } hBody hTerm [] m1) none .fault :=
  .call (.fault (gs := [unit1]) (FL := FL1) (a := { hAct with sp := 0x1001F }) (s := fSym) (fl := frame32)
    rfl rfl rfl rfl rfl (by decide))

/-- `m1` with byte 5 at `x`. -/
def mSet (x : Nat) : FMem := fun y => if y = x then some 5 else m1 y

theorem frameMem_at_sp : FrameMem 0x1FF20 0x1FF40 m1 (mSet 0x1FF20) := by
  intro y
  by_cases hy : y = 0x1FF20
  · subst hy; exact ⟨fun _ => rfl, fun h => absurd ⟨by decide, by decide⟩ h⟩
  · exact ⟨fun _ => by simp [mSet, hy], fun _ => by simp [mSet, hy]⟩

theorem frameMem_below_sp : ¬ FrameMem 0x1FF20 0x1FF40 m1 (mSet 0x1FF1F) := fun h => by
  have := (h 0x1FF1F).2 (by decide); simp [mSet, m1] at this

/-- **A return may change the frame's byte at its stack pointer, and not
the byte below**, by each of the four return rules. -/
theorem ret_frame_at_sp :
    (flatLTS [unit1] FL1).step (.run fActD [] ret3 [] m1) (some (.retOut (some (.mk 32 3)) (mSet 0x1FF20)))
      (.wait [] (mSet 0x1FF20) 0x1FF48 []) ∧
    (flatLTS [unit1] FL1).step (.run fActD [] (.ret none) [] m1) (some (.retOut (some (.mk 32 3)) (mSet 0x1FF20)))
      (.wait [] (mSet 0x1FF20) 0x1FF48 []) ∧
    (∃ a, (flatLTS [unit1] FL1).step (.run fActD [] ret3 stkD m1) none (.run a [] hTerm [] (mSet 0x1FF20))) ∧
    ∃ a, (flatLTS [unit1] FL1).step (.run fActD [] (.ret none) stkD m1) none (.run a [] hTerm [] (mSet 0x1FF20)) :=
  ⟨.retOut (r := some ⟨.cint, 3⟩) notInternal_nil rfl rfl frameMem_at_sp (fun _ _ _ => rfl),
    .retOutMissing (t := .cint) (x := 3) notInternal_nil rfl frameMem_at_sp (fun _ _ _ => rfl),
    ⟨_, .retInternal (r := some ⟨.cint, 3⟩) rfl rfl frameMem_at_sp rfl⟩,
    ⟨_, .retInternalMissing (t := .cint) (x := 3) rfl frameMem_at_sp rfl⟩⟩

theorem ret_frame_below_sp {r s sp h a l} :
    ¬ (flatLTS [unit1] FL1).step (.run fActD [] ret3 [] m1) l (.wait [] (mSet 0x1FF1F) sp h) ∧
    ¬ (flatLTS [unit1] FL1).step (.run fActD [] (.ret none) [] m1) (some (.retOut r s)) (.wait [] (mSet 0x1FF1F) sp h) ∧
    ¬ (flatLTS [unit1] FL1).step (.run fActD [] ret3 stkD m1) l (.run a [] hTerm [] (mSet 0x1FF1F)) ∧
    ¬ (flatLTS [unit1] FL1).step (.run fActD [] (.ret none) stkD m1) l (.run a [] hTerm [] (mSet 0x1FF1F)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> cases h <;>
    first | (exact frameMem_below_sp ‹_›) | skip


/-- A read the pending window permits is no contract violation. -/
theorem envStep_read_not_wrong {x : Nat} (hx : envReserved FL1 gPend x = false) (hm : 0x10000 ≤ x ∧ x < 0x20000) :
    ¬ (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read x 0])) .envWrong := by
  intro h
  cases h with
  | envWrong hw =>
    obtain ⟨_, _, _, _, _, _, _, -, m₁, hs, hb⟩ := hw
    have hsome : (m₁ x).isSome := by
      by_cases hF : EnvFree FL1.stackLo FL1.top gActP.sp (pendSps gPend) [] x
      · rw [(hs x).1 hF]; simp [m1]; omega
      · rw [(hs x).2 hF (fun hp => hp.2.1 ⟨by simp [FL1]; omega, by simp [FL1]; omega⟩)]; simp [m1]; omega
    cases hb with
    | readBad h => rcases h with h | h
                   · simp [hx] at h
                   · simp [h] at hsome
    | read _ _ hb' => cases hb'

/-- **The pending window `[0x1FF60, 0x1FFE8)`**, its lower end the
aligned `frameBase 0x1FF68`: the environment may read `0x1FF60` and
`0x1FFE7` (and that is no violation), and a read of `0x1FFE8` is a
violation with no other outcome. -/
theorem envStep_window_bounds :
    (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read 0x1FF60 0]))
        (.wait gPend m1 gActP.sp []) ∧
      ¬ (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read 0x1FF60 0])) .envWrong ∧
      ¬ (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read 0x1FFE7 0])) .envWrong ∧
      ∀ m h, ¬ (flatLTS [unit1] FL1).step (.wait gPend m1 gActP.sp []) (some (.envStep [.read 0x1FFE8 0]))
        (.wait gPend m gActP.sp h) :=
  ⟨.envStep ⟨m1, m1, scribble_refl _ _ _, .read (by decide) rfl .nil, scribble_refl _ _ _⟩,
    envStep_read_not_wrong (by decide) (by decide), envStep_read_not_wrong (by decide) (by decide),
    fun _ _ h => by
      cases h with
      | envStep hr =>
        obtain ⟨_, _, -, hops, -⟩ := hr
        cases hops with
        | read hR _ _ => exact hR (by decide)⟩

/-- The running activation's reservation starts at its stack pointer
`0x1fef0`: a byte load there is undefined, and one from the byte below
is not. -/
theorem vload1_running_floor :
    (flatLTS [unitW] FLW).step (vstWS vloadIt 0x1fef0) none .wrong ∧
      ∃ s, (flatLTS [unitW] FLW).step (vstWS vloadIt 0x1feef) (some (.vol false 0x1feef (.mk 8 0))) s :=
  ⟨.volWrong rfl rfl, _, .vol rfl rfl⟩

/-- A structure assignment's copy with padding offsets, run by
`FAct.instr` on `Instr.copy`: in `mC` each byte of `[0x9030, 0x9060)`
is its address's low byte; 16 bytes from `v` (0x9030) to `z` (0x9040),
padding at 1 to 3 and 12 to 15. The destination's padding reads 0 (the
store `PadStore` allows, C17 6.2.6.1p6), not the source's nonzero
bytes, its member bytes the source's, and the source is unchanged; and
`v = v` (the same range) keeps the member bytes and zeroes the padding. -/
def padRun (d s : Expr .ptr) : Option FMem :=
  (Cfg.FAct.instr FLV0 (wAct 0 []) (fun _ => false) (fun _ => false) mC
    (.copy d s 16 [1, 2, 3, 12, 13, 14, 15])).map (·.2)
def padExp : List (Option (BitVec 8)) :=
  (List.range 16).map fun i => some (if i ∈ [1, 2, 3, 12, 13, 14, 15] then 0 else BitVec.ofNat 8 (0x30 + i))
#guard (padRun (Expr.sym ⟨"z", false⟩) (Expr.sym ⟨"v", false⟩)).map (fun m => (List.range 16).map (fun i => m (0x9040 + i))) =
  some padExp
#guard (padRun (Expr.sym ⟨"z", false⟩) (Expr.sym ⟨"v", false⟩)).map (fun m => (List.range 16).map (fun i => m (0x9030 + i))) =
  some ((List.range 16).map fun i => some (BitVec.ofNat 8 (0x30 + i)))
#guard (padRun (Expr.sym ⟨"v", false⟩) (Expr.sym ⟨"v", false⟩)).map (fun m => (List.range 16).map (fun i => m (0x9030 + i))) =
  some padExp

/-! ### The variadic entry's layout past the argument registers (varargs-defs 1a-ii) -/

/-- An `int` argument of the flat semantics. -/
def vaI (n : Nat) : FVal := ⟨.int .b32 true, BitVec.ofNat 32 n⟩
/-- A `double` argument (its bits). -/
def vaD (b : Nat) : FVal := ⟨.flt .f64, BitVec.ofNat 64 b⟩
/-- Named parameters: `n` `int`s, then `k` `double`s. -/
def vaPs (n k : Nat) : List (SlotId × Sty) :=
  (List.range n).map (fun i => (i, .int .b32 true)) ++ (List.range k).map (fun i => (n + i, .flt .f64))
/-- Trailing arguments: seven `int`s, then two `double`s. -/
def vaTrail : List FVal := (List.range 7).map (fun i => vaI (i + 1)) ++ [vaD 0x3FF0000000000000, vaD 0x4000000000000000]

/-- **The overflow area past the argument registers**, the flat entry's
layout (`fvaLayout`) from the fixed offsets `fvaFixed` records
(`ProgOk.vaFix`). For `f(int, ...)` (offsets `(8, 48, 0)`) called with
seven trailing `int`s and two `double`s, the first five `int`s go in the
register save area's GP slots 8 to 40, the sixth and seventh to the
overflow area at `.ovf 0` and `.ovf 8`, and the `double`s to the FP
slots `.reg 48` and `.reg 64`; the area is 16 bytes (`fvaSize`). For
six named `int`s and a named `double` (offsets `(48, 64, 0)`) every
trailing `int` is past the sixth INTEGER argument, at `.ovf 0` to
`.ovf 48`, the `double`s at `.reg 64` and `.reg 80`, and the area is 56
bytes. A function that is not variadic has none. -/
theorem va_overflow_layout :
    fvaFixed (vaPs 1 0) = (8, 48, 0) ∧
      (fvaLayout 8 48 0 vaTrail).1.map (·.1) =
        [.reg 8, .reg 16, .reg 24, .reg 32, .reg 40, .ovf 0, .ovf 8, .reg 48, .reg 64] ∧
      fvaSize (some (fvaFixed (vaPs 1 0))) vaTrail = 16 ∧
      fvaFixed (vaPs 6 1) = (48, 64, 0) ∧
      (fvaLayout 48 64 0 vaTrail).1.map (·.1) =
        [.ovf 0, .ovf 8, .ovf 16, .ovf 24, .ovf 32, .ovf 40, .ovf 48, .reg 64, .reg 80] ∧
      fvaSize (some (fvaFixed (vaPs 6 1))) vaTrail = 56 ∧
      fvaSize none vaTrail = 0 := by
  decide

/-- **Trailing arguments past a named stack parameter**: for seven named
`int`s and a named `double` (`vaPs 7 1`), the seventh named `int` is past
the six INTEGER registers, in the overflow area's first eightbyte
(`C.vaNext` places it at `.ovf 0`, psABI §3.2.3; the prologue loads it
from there, `EmitTests.stackParams_seventh`), so the fixed overflow
cursor is 8 (`fvaFixed` is `(48, 64, 8)`), and the trailing arguments
`1`, `1.0` and `2` go to `.ovf 8`, `.reg 64` and `.ovf 16`, an area of
24 bytes: the layout starts at the recorded cursor, not at 0. -/
theorem va_overflow_after_named_stack :
    (C.vaNext 48 48 0 (.int 1)).1 = .ovf 0 ∧ fvaFixed (vaPs 7 1) = (48, 64, 8) ∧
      (fvaLayout 48 64 8 [vaI 1, vaD 0x3FF0000000000000, vaI 2]).1.map (·.1) = [.ovf 8, .reg 64, .ovf 16] ∧
      fvaSize (some (fvaFixed (vaPs 7 1))) [vaI 1, vaD 0x3FF0000000000000, vaI 2] = 24 := by
  decide

/-- An `int` slot holds its four little-endian bytes and a `double`'s
its eight (`fvaLayout`, `bytesOf`): the seventh trailing `int` of
`f(int, ...)`, 7, at `.ovf 8`, and the first `double`, 1.0, at
`.reg 48`. -/
theorem va_overflow_bytes :
    (fvaLayout 8 48 0 vaTrail).1[6]? = some (.ovf 8, [7, 0, 0, 0]) ∧
      (fvaLayout 8 48 0 vaTrail).1[7]? = some (.reg 48, [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) := by
  decide

/-- The memory before `va_entry_example`'s entry: `m1`, with `0xAA` in
every byte of the register save area and of the overflow area, so that
what the entry writes differs from what was there. -/
def mVa : FMem := fun a =>
  if (0x1FF60 - 0xC0 ≤ a ∧ a < 0x1FF60 - 0xC0 + 176) ∨ (0x1FF60 ≤ a ∧ a < 0x1FF60 + 16) then some 0xAA else m1 a

/-- The register save area `va_entry_example` writes: `vaTrail`'s first
five `int`s at GP offsets 8 to 40 and its `double`s, 1.0 and 2.0, at FP
offsets 48 and 64; zero elsewhere. -/
def vaRb : List (BitVec 8) := (List.range 176).map fun i =>
  if i = 8 then 1 else if i = 16 then 2 else if i = 24 then 3 else if i = 32 then 4 else if i = 40 then 5
  else if i = 54 then 0xF0 else if i = 55 then 0x3F else if i = 71 then 0x40 else 0

/-- The overflow area: the sixth and seventh `int`s, at 0 and 8. -/
def vaOb : List (BitVec 8) := [6, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]

/-- **A concrete flat variadic entry** (`FVaEntry.va`): `f(int, ...)`,
offsets `(8, 48, 0)`, with its register save area at offset `0xC0` below
the frame base `0x1FF60`, entered with `vaTrail` (seven `int`s and two
`double`s), exists: the witness, `vaRb` and `vaOb` written, holds the
payload, the sixth and seventh `int`s, 6 and 7, in the overflow area at
`0x1FF60` and `0x1FF68`, the first `int`, 1, at GP offset 8 of the save
area, and the first `double`'s top byte `0x3F` at FP offset 48 + 7, where
the memory before held `0xAA`; and the zero at GP offset 7, a byte no
argument occupies, is this witness's filler (another entry may leave any
byte there). That every entry holds the payload is
`va_entry_every`. -/
theorem va_entry_example :
    ∃ m₂, FVaEntry vaCallee.fl 0x1FF60 (some (8, 48, 0)) vaTrail mVa m₂ ∧
      mVa 0x1FF60 = some 0xAA ∧ mVa (0x1FF60 + 8) = some 0xAA ∧ mVa (0x1FF60 - 0xC0 + 8) = some 0xAA ∧
      mVa (0x1FF60 - 0xC0 + 55) = some 0xAA ∧
      m₂ 0x1FF60 = some 6 ∧ m₂ (0x1FF60 + 8) = some 7 ∧ m₂ (0x1FF60 - 0xC0 + 8) = some 1 ∧
      m₂ (0x1FF60 - 0xC0 + 55) = some 0x3F ∧ m₂ (0x1FF60 - 0xC0 + 7) = some 0 := by
  have hslots : ∀ x ∈ (fvaLayout 8 48 0 vaTrail).1, FVaSlotIn vaRb vaOb x.1 x.2 := by
    have hl : (fvaLayout 8 48 0 vaTrail).1 =
        [(.reg 8, [1, 0, 0, 0]), (.reg 16, [2, 0, 0, 0]), (.reg 24, [3, 0, 0, 0]), (.reg 32, [4, 0, 0, 0]),
         (.reg 40, [5, 0, 0, 0]), (.ovf 0, [6, 0, 0, 0]), (.ovf 8, [7, 0, 0, 0]),
         (.reg 48, [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]), (.reg 64, [0, 0, 0, 0, 0, 0, 0, 0x40])] := by decide
    rw [hl]
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [FVaSlotIn]; decide)
  have hw : ∀ (m : FMem) (a : Nat) (bs : List (BitVec 8)),
      ((List.range bs.length).all fun i => (m (a + i)).isSome) = true →
      writeBytes m a bs = some fun j => if a ≤ j ∧ j < a + bs.length then bs[j - a]? else m j := by
    intro m a bs h; unfold writeBytes; simp only [h, ite_true]
  refine ⟨_, .va rfl (by decide +kernel) (by decide +kernel) hslots (hw _ _ _ (by decide +kernel))
    (hw _ _ _ (by decide +kernel)), by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- What `writeBytes` leaves at each address. -/
theorem writeBytes_at {m m' : FMem} {a : Nat} {bs : List (BitVec 8)} (h : writeBytes m a bs = some m') (j : Nat) :
    m' j = if a ≤ j ∧ j < a + bs.length then bs[j - a]? else m j := by
  unfold writeBytes at h
  split at h
  · cases h; rfl
  · cases h

/-- **Every entry holds the payload** (`va_entry_example`'s, for every
memory `FVaEntry` allows, not only its witness): the slots' bytes are
the arguments' (`FVaSlotIn`) and the writes put them in place. -/
theorem va_entry_every (m₂ : FMem) (h : FVaEntry vaCallee.fl 0x1FF60 (some (8, 48, 0)) vaTrail mVa m₂) :
    m₂ 0x1FF60 = some 6 ∧ m₂ (0x1FF60 + 8) = some 7 ∧ m₂ (0x1FF60 - 0xC0 + 8) = some 1 ∧
      m₂ (0x1FF60 - 0xC0 + 55) = some 0x3F := by
  cases h with
  | va hr hrb hob hsl h1 h2 =>
    rename_i r rb ob m₁
    have hr' : r = 0xC0 := by simp [vaCallee] at hr; omega
    subst hr'
    have hl : (fvaLayout 8 48 0 vaTrail).1 =
        [(.reg 8, [1, 0, 0, 0]), (.reg 16, [2, 0, 0, 0]), (.reg 24, [3, 0, 0, 0]), (.reg 32, [4, 0, 0, 0]),
         (.reg 40, [5, 0, 0, 0]), (.ovf 0, [6, 0, 0, 0]), (.ovf 8, [7, 0, 0, 0]),
         (.reg 48, [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]), (.reg 64, [0, 0, 0, 0, 0, 0, 0, 0x40])] := by decide
    have hob' : ob.length = 16 := by rw [hob]; decide
    have hrb' : rb.length = 176 := hrb
    have s6 := hsl (.ovf 0, [6, 0, 0, 0]) (by rw [hl]; simp)
    have s7 := hsl (.ovf 8, [7, 0, 0, 0]) (by rw [hl]; simp)
    have s1 := hsl (.reg 8, [1, 0, 0, 0]) (by rw [hl]; simp)
    have sd := hsl (.reg 48, [0, 0, 0, 0, 0, 0, 0xF0, 0x3F]) (by rw [hl]; simp)
    simp only [FVaSlotIn] at s6 s7 s1 sd
    have o0 := s6 0 (by decide)
    have o8 := s7 0 (by decide)
    have r8 := s1 0 (by decide)
    have r55 := sd 7 (by decide)
    simp only [Nat.add_zero, List.getElem_cons_zero] at o0 o8 r8
    simp only [show 48 + 7 = 55 from rfl] at r55
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [writeBytes_at h2, if_pos (by omega)]; simpa using o0
    · rw [writeBytes_at h2, if_pos (by omega)]; simpa using o8
    · rw [writeBytes_at h2, if_neg (by omega), writeBytes_at h1, if_pos (by omega)]; simpa using r8
    · rw [writeBytes_at h2, if_neg (by omega), writeBytes_at h1, if_pos (by omega)]; simpa using r55

/-- **The caps bound the overflow area by the outgoing area**
(`Emit.callArgsOk`: at most 22 INTEGER arguments; `Proof.Emit.va_osz_le`):
for `f(int, ...)`, 21 trailing `int`s, the most the caps allow, put five
in the register save area and 16 in an overflow area of 128 bytes, the
caller's `argWindow`; a 22nd, the call `callArgsOk` refuses
(`EmitTests.callArgsOk_int_caps`), would need 136. The machine
semantics' size `Cfg.avaSize` is the same over the ABI values
(`avaSize_abi`). -/
theorem va_overflow_caps :
    fvaSize (some (fvaFixed (vaPs 1 0))) ((List.range 21).map (fun i => vaI i)) = argWindow ∧
      argWindow < fvaSize (some (fvaFixed (vaPs 1 0))) ((List.range 22).map (fun i => vaI i)) := by
  decide

/-! ### The overflow area read through the call that records it -/

/-- `void e0(void)`, external. -/
def e0Sig : Sig := { params := [], ret := none }

/-- `void vf(int n, ...) { e0(); }`, `n` in slot 0, the fixed offsets of
one named `int` (`fvaFixed`, `(8, 48, 0)`). -/
def vfFun : Func where
  name := { name := "vf" }
  sig := { params := [.cint], ret := none }
  slots := [slot0]
  params := [(0, .cint)]
  va := some (8, 48, 0)
  entry := 0
  blocks := [(0, { params := [], body := [.op (.call none (.direct ⟨"e0", false⟩) e0Sig [])], term := .ret none })]

/-- The call `vf(1, 2, 3, 4, 5, 6, 7)`: through `void (int, ...)`, the
trailing `int`s past the named one. -/
def vfCallSig : Sig :=
  { params := List.replicate 7 .cint, ret := none, va := true, vaTys := List.replicate 6 (.int .int) }

def vfCall : Inst :=
  .op (.call none (.direct ⟨"vf", false⟩) vfCallSig
    ((List.range 7).map fun (i : Nat) => ⟨.cint, Expr.const (w := .b32) (s := true) (BitVec.ofNat 32 (i + 1))⟩))

/-- `void cv(void) { vf(1, 2, 3, 4, 5, 6, 7); }`. -/
def cvFun : Func where
  name := { name := "cv" }
  sig := { params := [], ret := none }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := [vfCall], term := .ret none })]

def unitVa : Cfg.Unit where
  target := "x86_64-linux-gnu"
  globals := []
  decls := [⟨⟨"e0", false⟩, e0Sig, false⟩]
  funcs := [cvFun, vfFun]

/-- `cv`'s frame: 160 bytes, its 128-byte outgoing area at the bottom. -/
def cvFl : FrameLayout := { size := 0xA0, outArea := 128, slotOff := fun _ => none }

/-- `vf`'s frame: 320 bytes, `n` at offset 12, the register save area
at `0xC0` (`[B - 0xC0, B - 0x10)`), its own outgoing area at the bottom,
disjoint as `FrameLayout.WF.va` asks. -/
def vfFl : FrameLayout :=
  { size := 0x140, outArea := 128, slotOff := fun s => if s = 0 then some 12 else none, vaOff := some 0xC0 }

def FLVa : FlatLayout where
  symAddr s := if s = ⟨none, "cv"⟩ then some 0x1000 else if s = ⟨none, "vf"⟩ then some 0x1010 else
    if s = ⟨none, "e0"⟩ then some 0x1030 else none
  frame s := if s = ⟨none, "cv"⟩ then some cvFl else if s = ⟨none, "vf"⟩ then some vfFl else none
  stackLo := 0x10000
  top := 0x20000
  vols := []

/-- `cv` running at frame base `0x20000`, its stack pointer `0x1FF60`. -/
def cvAct : FAct := ⟨0, cvFun, cvFl, 0x20000, 0x20000, FTemps.zero, [], 0x20000 - 0xA0, [], 0⟩

/-- `vf` entered from `cv`, at frame base `0x1FF60` (`cv`'s stack
pointer). -/
def vfAct : FAct := ⟨0, vfFun, vfFl, 0x1FF60, 0x1FF60, FTemps.zero, [], 0x1FF60 - 0x140, [], 0⟩

/-- The trailing values of `vf(1, ..., 7)`, past the named `1`. -/
def vfArgs : List FVal := (List.range 7).map fun i => vaI (i + 1)

/-- The register save area the entry writes: 2 to 6 at GP offsets 8 to
40, zero elsewhere. -/
def vfRb : List (BitVec 8) := (List.range 176).map fun i =>
  if i = 8 then 2 else if i = 16 then 3 else if i = 24 then 4 else if i = 32 then 5 else if i = 40 then 6 else 0

/-- The overflow area: the sixth trailing `int`, 7. -/
def vfOb : List (BitVec 8) := [7, 0, 0, 0, 0, 0, 0, 0]

def vfMR : FMem := fun j =>
  if 0x1FF60 - 0xC0 ≤ j ∧ j < 0x1FF60 - 0xC0 + vfRb.length then vfRb[j - (0x1FF60 - 0xC0)]? else m1 j
def vfMO : FMem := fun j => if 0x1FF60 ≤ j ∧ j < 0x1FF60 + vfOb.length then vfOb[j - 0x1FF60]? else vfMR j
/-- After the entry and `n`'s binding (1 at `0x1FF60 - 12`). -/
def vfMB : FMem := fun j =>
  if 0x1FF54 ≤ j ∧ j < 0x1FF54 + (bytesOf (vaI 1).2 ((vaI 1).1.width / 8)).length then
    (bytesOf (vaI 1).2 ((vaI 1).1.width / 8))[j - 0x1FF54]? else vfMO j

/-- The stack while `vf` waits on `e0`. -/
def vfWait : List FFrame :=
  [.pending vfAct none none "e0" [] (.ret none), .internal { cvAct with vaOut := 8 } none [] (.ret none)]

/-- **The environment reads a variadic callee's overflow area, reached
through the call that records it**: `cv` calls `vf(1, ..., 7)`
(`FCallStep.internal`: the variadic entry writes the register save area
and puts the sixth trailing `int`, 7, in the overflow area at `cv`'s
stack pointer `0x1FF60`, and `cv`'s suspended activation records the
area's 8 bytes, `vaOut`); `vf` calls `e0` (`FCallStep.external`); and the
environment's return reads the overflow area's first byte, 7, as an
admissible operation (`FStep.extRet`: the byte is not reserved,
`envReserved`), where the same read with the caller recording no area
is reserved. -/
theorem va_ovf_env_read_run :
    FStep [unitVa] FLVa (.run cvAct [vfCall] (.ret none) [] m1) none
        (.run vfAct [.op (.call none (.direct ⟨"e0", false⟩) e0Sig [])] (.ret none)
          [.internal { cvAct with vaOut := 8 } none [] (.ret none)] vfMB) ∧
      vfMB 0x1FF60 = some 7 ∧ m1 0x1FF60 = some 0 ∧
      FStep [unitVa] FLVa
        (.run vfAct [.op (.call none (.direct ⟨"e0", false⟩) e0Sig [])] (.ret none)
          [.internal { cvAct with vaOut := 8 } none [] (.ret none)] vfMB)
        (some (.extCall "e0" [] (min (vfAct.sp + argWindow) FLVa.top)))
        (.wait vfWait vfMB vfAct.sp vfAct.heap) ∧
      (∃ s, FStep [unitVa] FLVa (.wait vfWait vfMB vfAct.sp vfAct.heap) (some (.extRet none [.read 0x1FF60 7])) s) ∧
      envReserved FLVa vfWait 0x1FF60 = false ∧
      envReserved FLVa [.pending vfAct none none "e0" [] (.ret none), .internal cvAct none [] (.ret none)]
        0x1FF60 = true := by
  have hw : ∀ (m : FMem) (a : Nat) (bs : List (BitVec 8)),
      ((List.range bs.length).all fun i => (m (a + i)).isSome) = true →
      writeBytes m a bs = some fun j => if a ≤ j ∧ j < a + bs.length then bs[j - a]? else m j := by
    intro m a bs h; unfold writeBytes; simp only [h, ite_true]
  have hslots : ∀ x ∈ (fvaLayout 8 48 0 (vfArgs.drop 1)).1, FVaSlotIn vfRb vfOb x.1 x.2 := by
    have hl : (fvaLayout 8 48 0 (vfArgs.drop 1)).1 =
        [(.reg 8, [2, 0, 0, 0]), (.reg 16, [3, 0, 0, 0]), (.reg 24, [4, 0, 0, 0]), (.reg 32, [5, 0, 0, 0]),
         (.reg 40, [6, 0, 0, 0]), (.ovf 0, [7, 0, 0, 0])] := by decide
    rw [hl]
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [FVaSlotIn]; decide)
  have hentry : FVaEntry vfFl 0x1FF60 (some (8, 48, 0)) (vfArgs.drop 1) m1 vfMO :=
    .va rfl (by decide +kernel) (by decide +kernel) hslots (hw _ _ _ (by decide +kernel)) (hw _ _ _ (by decide +kernel))
  have hbind : bindParams (slotAddrAt vfFl 0x1FF60) vfMO vfFun.params
      (namedArgs (some (8, 48, 0)) 1 vfArgs) = some vfMB := by
    have h1 := hw vfMO 0x1FF54 (bytesOf (vaI 1).2 ((vaI 1).1.width / 8)) (by decide +kernel)
    show bindParams (slotAddrAt vfFl 0x1FF60) vfMO [(0, .cint)] [vaI 1] = some vfMB
    unfold bindParams
    rw [if_pos (show (vaI 1).1 = Sty.cint from rfl), show slotAddrAt vfFl 0x1FF60 0 = some 0x1FF54 from rfl]
    simp only [Option.bind_eq_bind, Option.bind_some, h1]
    rfl
  have hfb : frameBase cvAct.sp = 0x1FF60 := by decide
  have hentry' : FVaEntry vfFl (frameBase cvAct.sp) vfFun.va (vfArgs.drop vfFun.params.length) m1 vfMO := by
    rw [hfb]; exact hentry
  have hbind' : bindParams (slotAddrAt vfFl (frameBase cvAct.sp)) vfMO vfFun.params
      (namedArgs vfFun.va vfFun.params.length vfArgs) = some vfMB := by
    rw [hfb]; exact hbind
  refine ⟨.call (.internal (a := cvAct) (m := m1) (s := ⟨none, "vf"⟩) (u := 0) (fn := vfFun) (fl := vfFl)
      (vs := vfArgs) rfl rfl ?_ rfl rfl (by decide +kernel) (by decide +kernel) hentry' hbind' rfl), by decide, by decide,
    .call (.external (s := ⟨none, "e0"⟩) (vs := []) rfl rfl rfl
      (by intro ds hds d hd _; simp [unitVa] at hds; subst hds; simp at hd; subst hd; rfl) rfl),
    ⟨_, .extRet ⟨_, _, scribble_refl _ _ _, .read (by decide) (by decide) .nil, scribble_refl _ _ _⟩ rfl rfl⟩,
    by decide, by decide⟩
  have hfit : VaTyFits (.int .int) .cint := by
    intro k ch hk hc
    rw [show C.vaClass LeanCFrontend.Target.x86_64_linux (.int .int) = some (.int 1) from rfl] at hk
    rw [show C.chunkOf LeanCFrontend.Target.x86_64_linux #[] (.int .int) = some (.int 4 true) from rfl] at hc
    cases hk; cases hc; exact ⟨rfl, rfl⟩
  simp only [SigFits, vfFun, vfCallSig]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact .cons hfit (.cons hfit (.cons hfit (.cons hfit (.cons hfit (.cons hfit .nil)))))
    | trivial | rfl | decide | simp


/-! ### The overflow area against the caller's argument window, at the step -/

/-- The call `vf(1, ..., n)` through `void (int, ...)`: one named `int`
and `n - 1` trailing ones. -/
def vfCallSigN (n : Nat) : Sig :=
  { params := List.replicate n .cint, ret := none, va := true, vaTys := List.replicate (n - 1) (.int .int) }

def vfCallN (n : Nat) : Inst :=
  .op (.call none (.direct ⟨"vf", false⟩) (vfCallSigN n)
    ((List.range n).map fun (i : Nat) => ⟨.cint, Expr.const (w := .b32) (s := true) (BitVec.ofNat 32 (i + 1))⟩))

theorem vaTysFit_ints (n : Nat) : VaTysFit (List.replicate n (.int .int)) (List.replicate n .cint) := by
  have hfit : VaTyFits (.int .int) .cint := by
    intro k ch hk hc
    rw [show C.vaClass LeanCFrontend.Target.x86_64_linux (.int .int) = some (.int 1) from rfl] at hk
    rw [show C.chunkOf LeanCFrontend.Target.x86_64_linux #[] (.int .int) = some (.int 4 true) from rfl] at hc
    cases hk; cases hc; exact ⟨rfl, rfl⟩
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons hfit ih

theorem sigFits_vfN (n : Nat) (hn : 0 < n) : SigFits vfFun.va vfFun.sig (vfCallSigN n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [SigFits, vfFun, vfCallSigN]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact ⟨List.replicate k .cint, by simp [List.replicate_succ]⟩
    | simpa [List.replicate_succ] using vaTysFit_ints k
    | trivial | rfl | decide | simp

/-- **A variadic call whose overflow area exceeds the argument window
faults, with ample stack** (`FCallStep.fault`'s second disjunct): `cv`
calls `vf(1, ..., 23)`, 22 trailing `int`s, five in the register save
area and 17 in an overflow area of 136 bytes, over `argWindow`'s 128,
while `vf`'s frame fits far above the guard (`frameBase 0x1FF60` against
`stackLo + 0x140`), so the fault is the window's. -/
theorem va_call_window_fault :
    FStep [unitVa] FLVa (.run cvAct [vfCallN 23] (.ret none) [] m1) none .fault ∧
      FLVa.stackLo + vfFl.size ≤ frameBase cvAct.sp ∧
      argWindow < fvaSize vfFun.va (((List.range 23).map fun i => vaI (i + 1)).drop 1) :=
  ⟨.call (.fault (a := cvAct) (s := ⟨none, "vf"⟩) (u := 0) (fn := vfFun) (fl := vfFl)
      (vs := (List.range 23).map fun i => vaI (i + 1)) rfl rfl (sigFits_vfN 23 (by decide)) rfl rfl
      (Or.inr (by decide))),
    by decide, by decide⟩

/-- **At 128 bytes the same call does not fault** (the control): with 21
trailing `int`s the overflow area is exactly `argWindow`, and with the
same ample stack neither of `FCallStep.fault`'s disjuncts holds, so the
only call step is the entry (`FCallStep.internal`, whose window premise
`fvaSize ≤ argWindow` holds). -/
theorem va_call_window_fits :
    ¬ FCallStep [unitVa] FLVa cvAct none (.direct ⟨"vf", false⟩) (vfCallSigN 22)
      ((List.range 22).map fun (i : Nat) => ⟨.cint, Expr.const (w := .b32) (s := true) (BitVec.ofNat 32 (i + 1))⟩)
      [] (.ret none) [] m1 none .fault ∧
      fvaSize vfFun.va (((List.range 22).map fun i => vaI (i + 1)).drop 1) = argWindow := by
  refine ⟨fun h => ?_, by decide⟩
  cases h with
  | fault hr hf _ he hfr hor =>
    rw [show resolveCallee [unitVa] FLVa cvAct (.direct ⟨"vf", false⟩) = some ⟨none, "vf"⟩ from rfl] at hr
    cases hr
    rw [show findDef [unitVa] ⟨none, "vf"⟩ = some (0, vfFun) from rfl] at hf
    cases hf
    rw [show cvAct.evalList FLVa ((List.range 22).map fun (i : Nat) =>
        (⟨.cint, Expr.const (w := .b32) (s := true) (BitVec.ofNat 32 (i + 1))⟩ : AExpr)) =
        some ((List.range 22).map fun i => vaI (i + 1)) from by decide] at he
    cases he
    rw [show FLVa.frame (symOfRef 0 vfFun.name) = some vfFl from rfl] at hfr
    cases hfr
    revert hor; decide

/-! ### The varargs builtins (varargs-defs PR 1b-ii)

`va_end` is a flat no-op; `va_start` in an activation of a function that
is not variadic has no flat result, so it steps to `.wrong`. -/

theorem vaEnd_noop (gs : List Cfg.Unit) (FL : FlatLayout) (a : FAct) (p : Expr .ptr)
    (b : List Inst) (t : Term) (stk : List FFrame) (m : FMem) :
    FStep gs FL (.run a (.op (.vaEnd p) :: b) t stk m) none (.run { a with temps := a.temps } b t stk m) :=
  .instr rfl

theorem vaStart_not_variadic_wrong (gs : List Cfg.Unit) (FL : FlatLayout) (a : FAct) (p : Expr .ptr)
    (b : List Inst) (t : Term) (stk : List FFrame) (m : FMem) (hva : a.fn.va = none) :
    FStep gs FL (.run a (.op (.vaStart p) :: b) t stk m) none .wrong :=
  .instrWrong (fun _ _ _ _ h => by cases h) rfl rfl (by simp [FAct.instr, hva])

/-- `va_start` in a variadic activation (`vaCallee`: offsets
`fvaFixed [] = (0, 48, 0)`, frame base `0x1FF60`, register save area at
offset `0xC0`), with temporary 1 holding `0x9030`, stores the 24
`va_list` bytes there (`fvaListBytes`): `gp_offset` 0, `fp_offset` 48,
`overflow_arg_area` the frame base `0x1FF60`, `reg_save_area`
`0x1FEA0`, little-endian. -/
def vaStartRun : Option FMem :=
  (Cfg.FAct.instr FLV0 { vaCallee with temps := vaCallee.temps.set (⟨1⟩ : Temp .ptr) 0x9030 }
    (fun _ => false) (fun _ => false) mC (.vaStart (.temp ⟨1⟩))).map (·.2)

theorem vaStart_writes :
    vaStartRun.map (fun m => (List.range 24).map fun i => m (0x9030 + i)) =
      some ((fvaListBytes 0 48 0x1FF60 0x1FEA0).map some) ∧
    fvaListBytes 0 48 0x1FF60 0x1FEA0 =
      [0, 0, 0, 0, 0x30, 0, 0, 0, 0x60, 0xFF, 0x01, 0, 0, 0, 0, 0, 0xA0, 0xFE, 0x01, 0, 0, 0, 0, 0] := by
  decide

/-- `va_start` at the address in temporary 1, over a memory mapped
everywhere, with the masks `R` and `W`, in `a`. -/
def vaStartAt (a : FAct) (x : BitVec 64) (R W : Nat → Bool) : Option FMem :=
  (Cfg.FAct.instr FLV0 { a with temps := a.temps.set (⟨1⟩ : Temp .ptr) x } R W (fun _ => some 0)
    (.vaStart (.temp ⟨1⟩))).map (·.2)

/-- **The boundaries of `va_start`'s store**: the 24 bytes ending at
`2^64` are written, one byte further is undefined (no wrap); a variadic
activation without a register save area (`vaOff = none`) is undefined;
and a reserved or unwritable last byte refuses the whole store. -/
theorem vaStart_bounds :
    (vaStartAt vaCallee (BitVec.ofNat 64 (2 ^ 64 - 24)) (fun _ => false) (fun _ => false)).isSome = true ∧
    (vaStartAt vaCallee (BitVec.ofNat 64 (2 ^ 64 - 23)) (fun _ => false) (fun _ => false)).isSome = false ∧
    (vaStartAt { vaCallee with fl := { vaCallee.fl with vaOff := none } } 0x9030 (fun _ => false) (fun _ => false)).isSome = false ∧
    (vaStartAt vaCallee 0x9030 (fun j => j == 0x9030 + 23) (fun _ => false)).isSome = false ∧
    (vaStartAt vaCallee 0x9030 (fun _ => false) (fun j => j == 0x9030 + 23)).isSome = false ∧
    (vaStartAt vaCallee 0x9030 (fun j => j == 0x9030 + 24) (fun j => j == 0x9030 - 1)).isSome = true := by
  decide

/-- **An unmapped last byte refuses the store**, with both masks clear:
the memory maps every address but `0x9030 + 23`. -/
theorem vaStart_unmapped :
    ((Cfg.FAct.instr FLV0 { vaCallee with temps := vaCallee.temps.set (⟨1⟩ : Temp .ptr) 0x9030 }
      (fun _ => false) (fun _ => false) (fun j => if j == 0x9030 + 23 then none else some 0)
      (.vaStart (.temp ⟨1⟩))).map (·.2)).isSome = false ∧
    (vaStartAt vaCallee 0x9030 (fun _ => false) (fun _ => false)).isSome = true := by
  decide

/-- **A named stack parameter moves `overflow_arg_area`**: for seven
named `int`s (`vaPs 7 0`, offsets `(48, 48, 8)`: six in registers, one
on the stack, psABI §3.5.7), `va_start` stores `gp_offset` 48 and an
`overflow_arg_area` 8 past the frame base, `0x1FF68`, not the base. -/
theorem vaStart_stack_named :
    fvaFixed (vaPs 7 0) = (48, 48, 8) ∧
    (vaStartAt { vaCallee with fn := { vaCallee.fn with va := some (fvaFixed (vaPs 7 0)) } } 0x9030
        (fun _ => false) (fun _ => false)).map (fun m => (List.range 24).map fun i => m (0x9030 + i)) =
      some ((fvaListBytes 48 48 0x1FF68 0x1FEA0).map some) := by
  decide

/-! ### `va_arg` (varargs-defs PR 2-ii)

`fvaArgStep` and the `vaArg` arm of `FAct.instr` on concrete bytes: a
`va_list` at `0x9030` whose 24 bytes are `hd`, every other byte its
address's low byte, so the argument read shows where it was read. The
register save area is at `0x1FEA0` and the overflow area at `0x1FF60`
(`vaCallee`'s). -/

/-- The memory: the `va_list` bytes `hd` at `0x9030`, any other byte its
address's low byte (mapped everywhere). -/
def vaArgMem (hd : List (BitVec 8)) : FMem := fun j =>
  if 0x9030 ≤ j ∧ j < 0x9030 + 24 then hd[j - 0x9030]? else some (BitVec.ofNat 8 j)

/-- `x₂ := va_arg(*x₁, t)`, with temporary 1 holding `x`, no reserved or
unwritable byte. -/
def vaArgAt (t : Sty) (hd : List (BitVec 8)) (x : BitVec 64) : Option (FTemps × FMem) :=
  Cfg.FAct.instr FLV0 { vaCallee with temps := vaCallee.temps.set (⟨1⟩ : Temp .ptr) x } (fun _ => false)
    (fun _ => false) (vaArgMem hd) (.vaArg (t := t) ⟨2⟩ (.temp ⟨1⟩) false)

/-- `fvaArgStep`'s fields: the offset member's position, the address
read, the new offset and the new `overflow_arg_area`. -/
def vaStepOf (sse : Bool) (hd : List (BitVec 8)) : Nat × Nat × Nat × BitVec 64 :=
  let st := fvaArgStep sse hd
  (st.offAt, st.src, st.off', st.ovf')

/-- The value read and the `va_list`'s 24 bytes after. -/
def vaArgOut (t : Sty) (hd : List (BitVec 8)) : Option (BitVec t.width × List (Option (BitVec 8))) :=
  (vaArgAt t hd 0x9030).map fun r => (r.1.get (⟨2⟩ : Temp t), (List.range 24).map fun i => r.2 (0x9030 + i))

/-- **An INTEGER read from the register save area**: `gp_offset` 8, so
the `long` is read at `0x1FEA0 + 8` and `gp_offset` becomes 16; the
rest of the structure keeps its bytes. -/
theorem vaArg_int_reg :
    vaStepOf false (fvaListBytes 8 48 0x1FF60 0x1FEA0) = (0, 0x1FEA8, 16, 0x1FF60) ∧
    vaArgOut (.int .b64 true) (fvaListBytes 8 48 0x1FF60 0x1FEA0) =
      some (0xAFAEADACABAAA9A8, (fvaListBytes 16 48 0x1FF60 0x1FEA0).map some) := by
  decide

/-- **An INTEGER read past the registers**: `gp_offset` 48 (above
`48 - 8`), so the `long` is read at `overflow_arg_area` and that moves
by 8; `gp_offset` keeps its value. -/
theorem vaArg_int_ovf :
    vaStepOf false (fvaListBytes 48 48 0x1FF60 0x1FEA0) = (0, 0x1FF60, 48, 0x1FF68) ∧
    vaArgOut (.int .b64 true) (fvaListBytes 48 48 0x1FF60 0x1FEA0) =
      some (0x6766656463626160, (fvaListBytes 48 48 0x1FF68 0x1FEA0).map some) ∧
    vaStepOf false (fvaListBytes 40 48 0x1FF60 0x1FEA0) = (0, 0x1FEC8, 48, 0x1FF60) ∧
    vaArgOut (.int .b32 true) (fvaListBytes 41 48 0x1FF60 0x1FEA0) =
      some (0x63626160, (fvaListBytes 41 48 0x1FF68 0x1FEA0).map some) := by
  decide

/-- **An SSE read from the vector registers' part**: `fp_offset` 48, so
the `double` is read at `0x1FEA0 + 48` and `fp_offset` becomes 64;
`gp_offset` is neither used nor changed. -/
theorem vaArg_sse_reg :
    vaStepOf true (fvaListBytes 8 48 0x1FF60 0x1FEA0) = (4, 0x1FED0, 64, 0x1FF60) ∧
    vaArgOut (.flt .f64) (fvaListBytes 8 48 0x1FF60 0x1FEA0) =
      some (0xD7D6D5D4D3D2D1D0, (fvaListBytes 8 64 0x1FF60 0x1FEA0).map some) ∧
    vaArgOut (.flt .f64) (fvaListBytes 8 160 0x1FF60 0x1FEA0) =
      some (0x4746454443424140, (fvaListBytes 8 176 0x1FF60 0x1FEA0).map some) := by
  decide

/-- **An SSE read past the vector registers** (#1242, obligation 3: a
compiled caller passes at most eight SSE arguments in registers, so it
never leaves a `double` here, but the flat rule must still be right):
`fp_offset` 176 (above `176 - 16`), so the `double` is read at
`overflow_arg_area`, which moves by 8, and `fp_offset` keeps its
value. -/
theorem vaArg_sse_ovf :
    vaStepOf true (fvaListBytes 8 176 0x1FF60 0x1FEA0) = (4, 0x1FF60, 176, 0x1FF68) ∧
    vaArgOut (.flt .f64) (fvaListBytes 8 176 0x1FF60 0x1FEA0) =
      some (0x6766656463626160, (fvaListBytes 8 176 0x1FF68 0x1FEA0).map some) ∧
    vaArgOut (.flt .f64) (fvaListBytes 8 161 0x1FF60 0x1FEA0) =
      some (0x6766656463626160, (fvaListBytes 8 161 0x1FF68 0x1FEA0).map some) := by
  decide

/-- A `va_list` whose `overflow_arg_area` bytes are not an address the
units wrote (`0xDE 0xAD ...`, as an unwritten member may hold). -/
def vaOddHd : List (BitVec 8) :=
  bytesOf (BitVec.ofNat 32 0) 4 ++ bytesOf (BitVec.ofNat 32 48) 4 ++
    [0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x67] ++ bytesOf (BitVec.ofNat 64 0x1FEA0) 8

/-- **The member a read does not move keeps its bytes**: from the
registers, `overflow_arg_area` is rewritten with its own bytes, whatever
they are (here not an address the units wrote); from the overflow area,
the offset is rewritten with its own value. -/
theorem vaArg_unchanged_field :
    (vaArgOut (.int .b64 true) vaOddHd).map (fun r => r.2.drop 8) = some ((vaOddHd.drop 8).map some) ∧
    (vaArgOut (.int .b64 true) vaOddHd).map (fun r => r.2.take 4) =
      some ((bytesOf (BitVec.ofNat 32 8) 4).map some) ∧
    (vaArgOut (.flt .f64) vaOddHd).map (fun r => (r.2.take 4, r.2.drop 8)) =
      some ((vaOddHd.take 4).map some, (vaOddHd.drop 8).map some) ∧
    (vaArgOut (.int .b64 true) (fvaListBytes 48 48 0x1FF60 0x1FEA0)).map (fun r => r.2.take 8 ++ r.2.drop 16) =
      some (((fvaListBytes 48 48 0x1FF60 0x1FEA0).take 8 ++ (fvaListBytes 48 48 0x1FF60 0x1FEA0).drop 16).map some) := by
  decide

/-- **No wrap**: the 24 bytes ending at `2 ^ 64` are read, one byte
further is undefined (as for `va_start`), with the memory mapped
everywhere. -/
theorem vaArg_bounds :
    (vaArgAt (.int .b64 true) [] (BitVec.ofNat 64 (2 ^ 64 - 24))).isSome = true ∧
    (vaArgAt (.int .b64 true) [] (BitVec.ofNat 64 (2 ^ 64 - 23))).isSome = false ∧
    (vaArgAt (.flt .f64) [] (BitVec.ofNat 64 (2 ^ 64 - 23))).isSome = false := by
  decide

end VerifiedCC.Bridge.FlatTests
