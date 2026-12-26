/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Backend.X64.Mx.Sem
import VerifiedCC.Backend.X64.Mx.Live
import VerifiedCC.IR.Cfg.Ssa
import Lean.Compiler.IR

/-!
# Tests of instruction selection

They check the generated code directly, without appealing to
`Select.correct`. They import `select` (which brings in the rules and,
since every `Rule` carries its proofs, the rules' soundness proofs), the
`Mx` definitions, and `Cfg.Ssa.checkUnit` for the SSA form of a fixture.
Selection of a whole function runs `Cfg` liveness (the
entry zeroing), a well-founded solver the kernel does not reduce, so the
tests of whole functions evaluate (`#guard`) that selection gives the
`Mx` function written out, and the runs are kernel proofs about that
function.

* `inc_select` (the `#guard` after `incMx`): the exact `Mx` code of a small function (the new entry
  block storing the argument into its slot, and zeroing nothing, as no
  temporary is live at the entry; a load from the slot, an add into a
  scratch register, the copy into the temporary's register);
* `inc_select_runs`: that code, run in `Mx.lts`, answers a call in with 41
  by returning 42;
* a temp entry parameter (`Cfg.Func.resParam`): `idF`, `void *id(void *p)`
  with `p` in temporary 0, live at the entry, is not zeroed; its entry
  block moves the first argument's register into the temporary's and
  stores nothing (`idMx`), and `id_select_runs`: answers a call in with
  `0x1234` by returning it; `mixF`, with a slot parameter and another
  temporary live at the entry: that one is zeroed, and the second
  argument's register is stored to the slot;
* tile choices: `cmp_signed_l`, `cmp_unsigned_b` (the condition follows the
  signedness), `shr_signed_sar`, `shr_unsigned_shr`, `conv_narrow_free`
  (no code), `conv_widen_sign`, `conv_widen_zero`, `div_tile`, `rem_tile`,
  `ptrAdd_scales`, `ptrCmp_unsigned`, `load_slot_direct`;
* volatile accesses (c-1b-ii): `vload_select`, `vstore_select`,
  `vol_sym` (a symbol's address used directly), `vstore_scratch` (the
  address's and value's scratch registers threaded, from a nonzero
  index), `vstore_opt_value` (the stored value tiled with the optional
  rules), `vol_widths`, `vol_flt_widths` (one access of the type's
  width, every integer, pointer and floating width), `vol_kind_align`
  (the load kind and alignment do not change it), `vol_no_fusion` (with
  or without the optional rules, the only instructions touching memory
  are the volatile accesses: none is fused into an ALU operand), and
  `vol_no_fusion_block`, the same for the block,
  `vol_not_merged`, `vol_not_merged_block` (two stores to one address
  and two loads of it all stay, in order, in the body and in the block),
  `vol_ordered` (an ordinary store between two volatile ones keeps its
  place, in the body and in the block); these last five with and
  without the optional rules;
* the optional rules' choices (`Rules.opt`): `ptrAdd_imm`, `ptrAdd_imm_neg`,
  `ptrAdd_imm_scale12`, `ptrAdd_imm_wrap` (one `add` of the immediate, at any scale), `ptrAdd_lea`, `ptrAdd_lea_1` (one `lea`),
  `ptrAdd_scale_other` (a scale `lea` lacks: the baseline),
  `add_const_left`, `mul_const_left` (a constant left operand as the
  immediate), `sub_const_left` (not commutative: the baseline),
  `cmp_const_left_signed`, `cmp_const_left_unsigned` (the mirrored
  condition), `ptrAdd_imm_baseline` (the baseline with no optional rule);
  `ptrAdd_lea_scales` (`lea` at scales 1, 2, 4 and 8 only),
  `bin_const_left_all` and `cmp_const_left_all` (every integer type,
  every operator and every comparison, against tables written out in
  the tests); `cmp_const_left_wide` (a constant above 32 bits);
  `swap_two_literals` (only the right literal moved);
  `set64_copy`, `set64_conv`, `set64_computed`, `set64_narrow`,
  `set64_widen` (a 32-bit value set by one 64-bit `mov` of its
  register, OPT.md B1), `set64_copy_baseline` (the 32-bit `mov` with no
  optional rule), `set64_const` (an immediate: the baseline),
  `set64_narrow_types_baseline` (`char` and `short`: the baseline); `nested_swaps` (a swap tile under a swap tile: order,
  scratch registers and the next index); `optU` (`#guard`s): the pipeline's selection at `-O1`
  (`selectFor`, which is `select` at every nonzero level) picks the `lea`,
  the swapped `add` and the mirrored `setcc`; at `-O0` its code is the
  baseline's (`selectWith [] false`) and has no indexed `lea`, and `rulesFor`
  is empty (`rfl`) there and `Rules.opt` at every other level (proved);
* the `#guard (select allU).check`: a function using every instruction but `init`, `copy`, the volatile and the floating
  ones, every integer and pointer expression former and every terminator but `trap` (`sel_trap`) selects to a unit `Mx.Unit.check` accepts;
* `call_args_signedness`: call arguments carry their widths and
  signedness (for emission's extension of 8- and 16-bit arguments);
* `regs_disjoint`: temporaries of different types get different
  registers;
* `ptrDiff_tile_pos`, `ptrDiff_tile_floor`, `ptrDiff_tile_wide`,
  `ptrDiff_tile_wide_neg`: the `ptrDiff` tile computes the flat
  semantics' exact distance (first operand minus second) divided by the
  scale rounding down, for every pair of 64-bit addresses.
* `undeclared_slot_wrong`, `unaddressed_sym_wrong`: an access to an
  undeclared slot, or the address of a symbol without one, is undefined
  (`Res.wrong`), not stuck.
* Entry zeroing (SSA.md 5.4), `#guard`s on `zeroTemps`: `setF`,
  `x := 1; return x`, zeroes no register (with an over-approximation of
  liveness, `x` would be defined twice); `incrF`, `t0 := t0 + 1; return
  t0` (not SSA), zeroes `t0`, which its definition reads first;
  `callF`, `t5 := f(t3); return t5 + t6`, zeroes the argument `t3` and
  `t6`, live across the call, but not the call's result `t5`; `undefF`, returning a temporary
  it never defines, zeroes exactly that one; `edgeF`, whose successor
  block reads an undefined temporary and its own parameter (passed by
  the edge), zeroes only the undefined one (liveness through the edge,
  the parameter killed); `argF`, a branch whose arm passes an undefined
  temporary as its only use, zeroes the condition and that argument but
  not the successor's parameter; `loopF`, a loop that never touches `t0` with
  an exit that defines it before returning it, zeroes only the loop's
  condition (a post-fixpoint larger than the least could carry `t0`
  around the back edge to the entry, and define it twice). And
  `undef_select_runs`: `undefF`'s selection,
  run in `Mx.lts` from a register holding 7, returns 0, the flat
  semantics' value (selection without the entry zeroing returns 7).
-/

namespace VerifiedCC.Backend.X64.SelectTests

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx
open VerifiedCC.Backend.X64.Select

/-- Functions compared but for their slots' type tables, which have no
computable equality (`Mx.Func.sameCode`), as lists and options. -/
def sameFs (l l' : List Mx.Func) : Bool := l.length == l'.length && (l.zip l').all fun p => p.1.sameCode p.2

def sameFo : Option Mx.Func → Option Mx.Func → Bool
  | some f, some g => f.sameCode g
  | none, none => true
  | _, _ => false

def ti (i : Nat) : Temp .cint := ⟨i⟩

/-- `int inc(int a) { int t0 = a; int t1 = t0 + 1; return t1; }`, with
`a` in slot 0. -/
def incB : Cfg.Block :=
  { params := [],
    body := [.op (.load (ti 0) (.slot 0) 4 .plain), .op (.set (ti 1) (.bin .add (.temp (ti 0)) (.const 1)))],
    term := .ret (some ⟨.cint, .temp (ti 1)⟩) }

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

def incF : Cfg.Func :=
  { name := { name := "inc" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)], entry := 0, blocks := [(0, incB)] }

def incMx : Mx.Func :=
  { name := { name := "inc" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(.b32, paramReg 0)], entry := 1,
    blocks := [
      (1, { params := [],
            body := [.store .b32 { base := .slot 0 } (.reg (paramReg 0))],
            term := .jmp ⟨0, []⟩ }),
      (0, { params := [],
            body := [.mov .b32 (tempReg (ti 0)) (.mem { base := .slot 0 }),
              .alu .add .b32 (tmpReg 0) (tempReg (ti 0)) (.imm 1), .mov .b32 (tempReg (ti 1)) (.reg (tmpReg 0))],
            term := .ret (some (.b32, tempReg (ti 1))) })] }

#guard (selFunc [] false incF).erasePos.sameCode incMx

def incU : Cfg.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [incF] }

/-- The baseline's selection of `incU` (`selectWith [] false`, `-O0`), as
`inc_select` checks. -/
def incMxU : Mx.Unit := { selectWith [] false incU with funcs := [incMx] }

#guard sameFs ((selectWith [] false incU).funcs.map Mx.Func.erasePos) incMxU.funcs
-- With the optional rules (`select`, every level but `-O0`): the same
-- code but for the last copy, at 64 bits (`set64`, OPT.md B1).
#guard sameFs ((select incU).funcs.map Mx.Func.erasePos) [{ incMx with
  blocks := [(1, { params := [], body := [.store .b32 { base := .slot 0 } (.reg (paramReg 0))], term := .jmp ⟨0, []⟩ }),
    (0, { params := [],
          body := [.mov .b32 (tempReg (ti 0)) (.mem { base := .slot 0 }),
            .alu .add .b32 (tmpReg 0) (tempReg (ti 0)) (.imm 1), .mov .b64 (tempReg (ti 1)) (.reg (tmpReg 0))],
          term := .ret (some (.b32, tempReg (ti 1))) })] }]

/-- `inc`'s frame: 16 bytes, slot 0 at `B - 16`. -/
def fr : FrameLayout := { size := 16, outArea := 0, slotOff := fun s => if s = 0 then some 16 else none }

def FL : FlatLayout :=
  { symAddr := fun s => if s = ⟨none, "inc"⟩ then some 0x1000 else none,
    frame := fun s => if s = ⟨none, "inc"⟩ then some fr else none, stackLo := 0x100, top := 0x400, vols := [] }

def mem0 : FMem := fun x => if 0x100 ≤ x ∧ x < 0x400 then some 0 else none

def L := lts [incMxU] FL (.windows FL)

def ρin : Regs := fun x => if x = paramReg 0 then 41 else 0

/-- The memory after the entry block stored 41 into slot 0, at `0x3F0`. -/
def memAfter : FMem :=
  match storeBytes (fun _ => false) (fun _ => false) mem0 0x3F0 (bytesOf .b32 41) with
  | .ok m => m
  | _ => mem0

theorem star_none {s s' s'' : State} {tr : List C.Event} (h : L.step s none s') (h' : Star L s' tr s'') :
    Star L s tr s'' := .step h h'

theorem star_some {s s' s'' : State} {e : C.Event} {tr : List C.Event} (h : L.step s (some e) s')
    (h' : Star L s' tr s'') : Star L s (e :: tr) s'' := .step h h'

/-- The selected `inc` returns 42 for 41. -/
theorem inc_select_runs : ∃ m', Star L (init FL mem0)
    [.callIn 0x1000 [.mk 32 41] [] 0x100 0x400, .retOut (some (.mk 32 42)) m'] (.wait [] m' 0x400 []) := by
  have hb : incMx.block 1 = some ⟨[], [.store .b32 { base := .slot 0 } (.reg (paramReg 0))], .jmp ⟨0, []⟩⟩ := rfl
  refine ⟨memAfter, star_some (Step.callIn (f := 0x1000) (args := [.mk 32 41]) (ops := []) (u := 0)
    (fn := incMx) (fr := fr) (sp' := 0x400) (ρ := ρin)
    ⟨mem0, mem0, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
    rfl rfl rfl rfl (by unfold EnvSP; decide) (by decide) hb
    ⟨rfl, by decide, trivial⟩) ?_⟩
  refine star_none (Step.exec rfl) ?_
  refine star_none (Step.jmp rfl) ?_
  refine star_none (Step.exec rfl) ?_
  refine star_none (Step.exec rfl) ?_
  refine star_none (Step.exec rfl) ?_
  exact star_some (Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun h => nomatch h)
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)) (.refl _)

/-! ### A temp entry parameter (`Cfg.Func.resParam`) -/

def tp : Temp .ptr := ⟨0⟩

/-- `void *id(void *p) { return p; }`, with `p` received in temporary 0,
a temp entry parameter, not in a slot. -/
def idB : Cfg.Block := { params := [], body := [], term := .ret (some ⟨.ptr, .temp tp⟩) }

def idF : Cfg.Func :=
  { name := { name := "id" }, sig := { params := [.ptr], ret := some .ptr }, slots := [], params := [],
    resParam := some ⟨.ptr, tp⟩, entry := 0, blocks := [(0, idB)] }

-- `p` is live at the entry but not zeroed: the entry block moves the
-- first argument's register into its register, and stores nothing.
#guard Cfg.liveIn idF idF.entry = [⟨.ptr, tp⟩]
#guard zeroTemps idF = []
#guard (entryBlock idF).body = [.mov .b64 (tempReg tp) (.reg (paramReg 0))]
#guard (selFunc [] false idF).params = [(.b64, paramReg 0)]

def idMx : Mx.Func :=
  { name := { name := "id" }, sig := { params := [.ptr], ret := some .ptr }, slots := [], params := [(.b64, paramReg 0)],
    entry := 1,
    blocks := [
      (1, { params := [], body := [.mov .b64 (tempReg tp) (.reg (paramReg 0))], term := .jmp ⟨0, []⟩ }),
      (0, { params := [], body := [], term := .ret (some (.b64, tempReg tp)) })] }

#guard (selFunc [] false idF).erasePos.sameCode idMx

def idU : Cfg.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [idF] }
def idMxU : Mx.Unit := { selectWith [] false idU with funcs := [idMx] }

#guard sameFs ((selectWith [] false idU).funcs.map Mx.Func.erasePos) idMxU.funcs

/-- `id`'s frame: 16 bytes, no slot. -/
def frI : FrameLayout := { size := 16, outArea := 0, slotOff := fun _ => none }

def FLi : FlatLayout :=
  { symAddr := fun s => if s = ⟨none, "id"⟩ then some 0x1000 else none,
    frame := fun s => if s = ⟨none, "id"⟩ then some frI else none, stackLo := 0x100, top := 0x400, vols := [] }

def Li := lts [idMxU] FLi (.windows FLi)

def ρp : Regs := fun x => if x = paramReg 0 then 0x1234 else 0

theorem star_noneI {s s' s'' : State} {tr : List C.Event} (h : Li.step s none s') (h' : Star Li s' tr s'') :
    Star Li s tr s'' := .step h h'

theorem star_someI {s s' s'' : State} {e : C.Event} {tr : List C.Event} (h : Li.step s (some e) s')
    (h' : Star Li s' tr s'') : Star Li s (e :: tr) s'' := .step h h'

/-- The selected `id` returns its argument: the value is in the temp entry
parameter's register from the entry block on. -/
theorem id_select_runs : ∃ m', Star Li (init FLi mem0)
    [.callIn 0x1000 [.mk 64 0x1234] [] 0x100 0x400, .retOut (some (.mk 64 0x1234)) m'] (.wait [] m' 0x400 []) := by
  have hb : idMx.block 1 = some ⟨[], [.mov .b64 (tempReg tp) (.reg (paramReg 0))], .jmp ⟨0, []⟩⟩ := rfl
  refine ⟨mem0, star_someI (Step.callIn (f := 0x1000) (args := [.mk 64 0x1234]) (ops := []) (u := 0)
    (fn := idMx) (fr := frI) (sp' := 0x400) (ρ := ρp)
    ⟨mem0, mem0, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
    rfl rfl rfl rfl (by unfold EnvSP; decide) (by decide) hb
    ⟨rfl, by decide, trivial⟩) ?_⟩
  refine star_noneI (Step.exec rfl) ?_
  refine star_noneI (Step.jmp rfl) ?_
  exact star_someI (Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun h => nomatch h)
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)) (.refl _)

/-- `mix`, a `Cfg` function of a pointer `p`, in temporary 0, and an `int`
`a`, in slot 0, that stores temporary 1 to slot 0 and returns `p`:
temporary 1 is live at the entry with no definition (zero there, as the
flat semantics starts it). -/
def mixB : Cfg.Block :=
  { params := [], body := [.op (.store (.slot 0) (.temp (ti 1)) 4)], term := .ret (some ⟨.ptr, .temp tp⟩) }

def mixF : Cfg.Func :=
  { name := { name := "mix" }, sig := { params := [.ptr, .cint], ret := some .ptr },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)],
    resParam := some ⟨.ptr, tp⟩, entry := 0, blocks := [(0, mixB)] }

-- Both are live at the entry; only `t1` is zeroed. The first argument's
-- register goes to `p`'s, the second argument's (`paramReg 1`) to slot 0.
#guard Cfg.liveIn mixF mixF.entry = [⟨.cint, ti 1⟩, ⟨.ptr, tp⟩]
#guard zeroTemps mixF = [.mov .b32 (tempReg (ti 1)) (.imm 0)]
#guard (entryBlock mixF).body = [.mov .b32 (tempReg (ti 1)) (.imm 0), .mov .b64 (tempReg tp) (.reg (paramReg 0)),
  .store .b32 { base := .slot 0 } (.reg (paramReg 1))]
#guard (selFunc [] false mixF).params = [(.b64, paramReg 0), (.b32, paramReg 1)]

/-! ### Entry zeroing: only the temporaries live at the entry -/

/-- `int s(void) { int x = 1; return x; }`: `x` is defined before any
read, so it is not live at the entry and the entry block zeroes nothing. -/
def setB : Cfg.Block :=
  { params := [], body := [.op (.set (ti 0) (.const 1))], term := .ret (some ⟨.cint, .temp (ti 0)⟩) }

def setF : Cfg.Func :=
  { name := { name := "s" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, setB)] }

#guard zeroTemps setF = []

/-- `t0 := t0 + 1; return t0`: the instruction reads `t0` before it
writes it, so `t0` is live at the entry. -/
def incrB : Cfg.Block :=
  { params := [], body := [.op (.set (ti 0) (.bin .add (.temp (ti 0)) (.const 1)))],
    term := .ret (some ⟨.cint, .temp (ti 0)⟩) }

def incrF : Cfg.Func :=
  { name := { name := "i" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, incrB)] }

#guard zeroTemps incrF = [.mov .b32 (tempReg (ti 0)) (.imm 0)]

/-- `t5 := f(t3); return t5 + t6`: the call reads `t3`, `t6` is live
across it, and the call defines `t5`. -/
def callB : Cfg.Block :=
  { params := [],
    body := [.op (.call (some ⟨.cint, ti 5⟩) (.direct { name := "f" }) { params := [.cint], ret := some .cint }
      [⟨.cint, .temp (ti 3)⟩])],
    term := .ret (some ⟨.cint, .bin .add (.temp (ti 5)) (.temp (ti 6))⟩) }

def callF : Cfg.Func :=
  { name := { name := "c" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, callB)] }

#guard zeroTemps callF = [.mov .b32 (tempReg (ti 3)) (.imm 0), .mov .b32 (tempReg (ti 6)) (.imm 0)]

/-- A function returning a temporary it never defines: the flat
semantics gives it the activation's initial zero. -/
def undefF : Cfg.Func :=
  { name := { name := "u" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .ret (some ⟨.cint, .temp (ti 0)⟩) })] }

#guard zeroTemps undefF = [.mov .b32 (tempReg (ti 0)) (.imm 0)]

def undefMx : Mx.Func :=
  { name := { name := "u" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 1,
    blocks := [
      (1, { params := [], body := [.mov .b32 (tempReg (ti 0)) (.imm 0)], term := .jmp ⟨0, []⟩ }),
      (0, { params := [], body := [], term := .ret (some (.b32, tempReg (ti 0))) })] }

#guard (selFunc [] false undefF).erasePos.sameCode undefMx

/-- `b0: jump b1(1)`, `b1(t1): return t0 + t1`: `t0` is live at the
entry through the edge, `t1` is the successor's parameter, which the
edge defines. -/
def edgeF : Cfg.Func :=
  { name := { name := "e" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .jump ⟨1, [⟨.cint, .const 1⟩]⟩ }),
      (1, { params := [⟨.cint, ti 1⟩], body := [],
            term := .ret (some ⟨.cint, .bin .add (.temp (ti 0)) (.temp (ti 1))⟩) })] }

#guard zeroTemps edgeF = [.mov .b32 (tempReg (ti 0)) (.imm 0)]

/-- `b0: if t2 then b1(t3) else b2`, `b1(t4): return t4`, `b2: return 0`:
`t3`, read only as an edge argument, is live at the entry; `t4`, the
parameter, is not. -/
def argF : Cfg.Func :=
  { name := { name := "a" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .branch (.temp (ti 2)) ⟨1, [⟨.cint, .temp (ti 3)⟩]⟩ ⟨2, []⟩ }),
      (1, { params := [⟨.cint, ti 4⟩], body := [], term := .ret (some ⟨.cint, .temp (ti 4)⟩) }),
      (2, { params := [], body := [], term := .ret (some ⟨.cint, .const 0⟩) })] }

#guard zeroTemps argF = [.mov .b32 (tempReg (ti 2)) (.imm 0), .mov .b32 (tempReg (ti 3)) (.imm 0)]

/-- `b0: jump b1`, `b1: if t2 then b1 else b2`, `b2: t0 := 1; return t0`:
only the condition `t2` is read before a definition. -/
def loopF : Cfg.Func :=
  { name := { name := "l" }, sig := { params := [], ret := some .cint }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .jump ⟨1, []⟩ }),
      (1, { params := [], body := [], term := .branch (.temp (ti 2)) ⟨1, []⟩ ⟨2, []⟩ }),
      (2, { params := [], body := [.op (.set (ti 0) (.const 1))], term := .ret (some ⟨.cint, .temp (ti 0)⟩) })] }

#guard zeroTemps loopF = [.mov .b32 (tempReg (ti 2)) (.imm 0)]

def undefU : Mx.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [undefMx] }

def FLu : FlatLayout :=
  { symAddr := fun s => if s = ⟨none, "u"⟩ then some 0x1000 else none,
    frame := fun s => if s = ⟨none, "u"⟩ then some fr else none, stackLo := 0x100, top := 0x400, vols := [] }

def Lu := lts [undefU] FLu (.windows FLu)

/-- The environment calls in with 7 in the temporary's register. -/
def ρ7 : Regs := fun x => if x = tempReg (ti 0) then 7 else 0

/-- The selected function returns 0, not the 7 its register held. -/
theorem undef_select_runs : ∃ m', Star Lu (init FLu mem0)
    [.callIn 0x1000 [] [] 0x100 0x400, .retOut (some (.mk 32 0)) m'] (.wait [] m' 0x400 []) := by
  have hb : undefMx.block 1 = some ⟨[], [.mov .b32 (tempReg (ti 0)) (.imm 0)], .jmp ⟨0, []⟩⟩ := rfl
  refine ⟨mem0, Star.step (L := Lu) (l := some (.callIn 0x1000 [] [] 0x100 0x400)) (Step.callIn (f := 0x1000) (args := []) (ops := []) (u := 0)
    (fn := undefMx) (fr := fr) (sp' := 0x400) (ρ := ρ7)
    ⟨mem0, mem0, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
    rfl rfl rfl rfl (by unfold EnvSP; decide) (by decide) hb
    trivial) ?_⟩
  refine Star.step (L := Lu) (l := none) (Step.exec rfl) ?_
  refine Star.step (L := Lu) (l := none) (Step.jmp rfl) ?_
  exact Star.step (L := Lu) (l := some _) (Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun h => nomatch h)
    (fun _ => ⟨fun _ => rfl, fun _ => rfl⟩) (fun _ _ _ => rfl)) (.refl _)

/-! ### Tile choices -/

def a8 : Expr (.int .b8 true) := .temp ⟨0⟩
def u32 : Expr (.int .b32 false) := .temp ⟨1⟩
def s32 : Expr (.int .b32 true) := .temp ⟨2⟩

theorem cmp_signed_l : (selExpr [] (.cmp .lt s32 s32) 0).1.getLast? =
    some (.setcc .b32 .l (tmpReg 0) (tempReg (⟨2⟩ : Temp (.int .b32 true))) (.reg (tempReg (⟨2⟩ : Temp (.int .b32 true))))) := by
  decide +kernel

theorem cmp_unsigned_b : (selExpr [] (.cmp .lt u32 u32) 0).1.getLast? =
    some (.setcc .b32 .b (tmpReg 0) (tempReg (⟨1⟩ : Temp (.int .b32 false))) (.reg (tempReg (⟨1⟩ : Temp (.int .b32 false))))) := by
  decide +kernel

theorem shr_signed_sar : (selExpr [] (.shift .shr s32 u32) 0).1.map (fun | .shift op .. => some op | _ => none) =
    [some .sar] := by decide +kernel

theorem shr_unsigned_shr : (selExpr [] (.shift .shr u32 s32) 0).1.map (fun | .shift op .. => some op | _ => none) =
    [some .shr] := by decide +kernel

theorem conv_narrow_free : selExpr [] (.conv (w' := .b8) (s' := true) s32) 0 =
    ([], .reg (tempReg (⟨2⟩ : Temp (.int .b32 true))), 0) := by decide +kernel

theorem conv_widen_sign : (selExpr [] (.conv (w' := .b64) (s' := false) a8) 0).1 =
    [.movx .sign .b8 (tmpReg 0) (.reg (tempReg (⟨0⟩ : Temp (.int .b8 true))))] := by decide +kernel

theorem conv_widen_zero : (selExpr [] (.conv (w' := .b64) (s' := true) u32) 0).1 =
    [.movx .zero .b32 (tmpReg 0) (.reg (tempReg (⟨1⟩ : Temp (.int .b32 false))))] := by decide +kernel

theorem div_tile : (selExpr [] (.bin .div s32 (.const 3)) 0).1 =
    [.mov .b64 (tmpReg 0) (.imm 3),
      .div true .b32 (some (tmpReg 1)) none (tempReg (⟨2⟩ : Temp (.int .b32 true))) (tmpReg 0)] := by decide +kernel

theorem rem_tile : (selExpr [] (.bin .rem u32 u32) 0).1 =
    [.div false .b32 none (some (tmpReg 0)) (tempReg (⟨1⟩ : Temp (.int .b32 false)))
      (tempReg (⟨1⟩ : Temp (.int .b32 false)))] := by decide +kernel

def pt : Temp .ptr := ⟨5⟩
def ot : Temp .offset := ⟨6⟩
/-- A destination distinct from the base `pt`, as in SSA input. -/
def pq : Temp .ptr := ⟨8⟩

theorem ptrAdd_scales : (selInstr [] (vaFn none) (.ptrAdd pt (.temp pt) (.temp ot) 4 none) 0).1 =
    [.alu .imul .b64 (tmpReg 0) (tempReg ot) (.imm 4), .alu .add .b64 (tempReg pt) (tempReg pt) (.reg (tmpReg 0))] := by
  decide +kernel

theorem ptrCmp_unsigned : (selInstr [] (vaFn none) (.ptrCmp (ti 0) .lt (.temp pt) .null) 0).1 =
    [.setcc .b64 .b (tempReg (ti 0)) (tempReg pt) (.imm 0)] := by decide +kernel

theorem load_slot_direct : (selInstr [] (vaFn none) (.load (ti 0) (.slot 3) 4 .plain) 0).1 = [.mov .b32 (tempReg (ti 0)) (.mem { base := .slot 3 })] := by
  decide +kernel

/-! ### The varargs builtins (varargs PR 1b-ii)

`va_start` is selected from the function's variadic offsets (a
synthetic triple, `gp_offset` 16, two INTEGER registers' worth of the
48-byte general area used; `fp_offset` 64, the first 16 bytes of the
SSE area used; and named stack arguments ending 32 bytes into the
incoming area; no single call need give all three): two
32-bit stores of the offsets, then the overflow-area and
register-save-area addresses, each made by a `lea` from its base into a
scratch register and stored with 64 bits. In a function that is not
variadic it has no code, as `va_end` never has. -/

/-- `va_start` of a slot. -/
theorem vaStart_slot : (selInstr [] (vaFn (some (16, 64, 32))) (.vaStart (.slot 0)) 0).1 =
    [.store .b32 { base := .slot 0 } (.imm 16),
     .store .b32 { base := .slot 0, disp := 4 } (.imm 64),
     .lea (tmpReg 0) { base := .inArgs, disp := 32 },
     .store .b64 { base := .slot 0, disp := 8 } (.reg (tmpReg 0)),
     .lea (tmpReg 1) { base := .regSave },
     .store .b64 { base := .slot 0, disp := 16 } (.reg (tmpReg 1))] := by decide +kernel

/-- `va_start` through a pointer temporary, from scratch index 3: the
two `lea`s take scratch registers 3 and 4, and the next free index is 5. -/
theorem vaStart_temp : selInstr Rules.opt (vaFn (some (8, 48, 0))) (.vaStart (.temp pt)) 3 =
    ([.store .b32 { base := .reg (tempReg pt) } (.imm 8),
      .store .b32 { base := .reg (tempReg pt), disp := 4 } (.imm 48),
      .lea (tmpReg 3) { base := .inArgs },
      .store .b64 { base := .reg (tempReg pt), disp := 8 } (.reg (tmpReg 3)),
      .lea (tmpReg 4) { base := .regSave },
      .store .b64 { base := .reg (tempReg pt), disp := 16 } (.reg (tmpReg 4))], 5) := by decide +kernel

/-- `va_copy` (varargs-defs PR 3) from a slot into a pointer
temporary, from scratch index 3: the three eight-byte words of the source
are loaded into scratch registers 3, 4 and 5 before any is stored, so the
copy is right however the two lists overlap, and the next free index is 6. -/
theorem vaCopy_slot_temp : selInstr Rules.opt (vaFn none) (.vaCopy (.temp pt) (.slot 0)) 3 =
    ([.mov .b64 (tmpReg 3) (.mem { base := .slot 0 }),
      .mov .b64 (tmpReg 4) (.mem { base := .slot 0, disp := 8 }),
      .mov .b64 (tmpReg 5) (.mem { base := .slot 0, disp := 16 }),
      .store .b64 { base := .reg (tempReg pt) } (.reg (tmpReg 3)),
      .store .b64 { base := .reg (tempReg pt), disp := 8 } (.reg (tmpReg 4)),
      .store .b64 { base := .reg (tempReg pt), disp := 16 } (.reg (tmpReg 5))], 6) := by decide +kernel

/-- No code for `va_start` outside a variadic function, nor for `va_end`. -/
theorem va_empty : selInstr Rules.opt (vaFn none) (.vaStart (.slot 0)) 2 = ([], 2) ∧
    selInstr Rules.opt (vaFn (some (16, 64, 32))) (.vaEnd (.slot 0)) 2 = ([], 2) := by decide +kernel

/-! ### `va_arg` (varargs PR 2-ii)

`va_arg` is selected by its fixed rule (`Rules.vaArgRule`): the
pointer's address, then `vaArgCode`'s branch-free sequence, with 15
scratch registers from the next free index. It loads the offset member
(32 bits, zero-extended), `overflow_arg_area` and `reg_save_area`;
compares the offset with its limit (unsigned) and makes the mask; selects
the source `((reg + off - ovf) & mask) + ovf` and loads the argument
from it; stores the offset moved by `c << sh` and `overflow_arg_area`
moved by `(c ^ 1) << 3`; and copies the argument to the destination
last. -/

/-- An `int` read from a `va_list` slot: `gp_offset` at 0, its limit 40,
its step 8 (`c << 3`); a 32-bit argument load and copy. -/
theorem vaArg_int : selInstr Rules.opt (vaFn none) (.vaArg (ti 0) (.slot 0) false) 0 =
    ([.mov .b32 (tmpReg 0) (.mem { base := .slot 0 }),
      .mov .b64 (tmpReg 1) (.mem { base := .slot 0, disp := 8 }),
      .mov .b64 (tmpReg 2) (.mem { base := .slot 0, disp := 16 }),
      .setcc .b64 .be (tmpReg 3) (tmpReg 0) (.imm 40),
      .neg .b64 (tmpReg 4) (tmpReg 3),
      .alu .add .b64 (tmpReg 5) (tmpReg 2) (.reg (tmpReg 0)),
      .alu .sub .b64 (tmpReg 6) (tmpReg 5) (.reg (tmpReg 1)),
      .alu .and .b64 (tmpReg 7) (tmpReg 6) (.reg (tmpReg 4)),
      .alu .add .b64 (tmpReg 8) (tmpReg 7) (.reg (tmpReg 1)),
      .mov .b32 (tmpReg 9) (.mem { base := .reg (tmpReg 8) }),
      .shift .shl .b64 (tmpReg 10) (tmpReg 3) (.imm 3),
      .alu .add .b32 (tmpReg 11) (tmpReg 0) (.reg (tmpReg 10)),
      .store .b32 { base := .slot 0 } (.reg (tmpReg 11)),
      .alu .xor .b64 (tmpReg 12) (tmpReg 3) (.imm 1),
      .shift .shl .b64 (tmpReg 13) (tmpReg 12) (.imm 3),
      .alu .add .b64 (tmpReg 14) (tmpReg 1) (.reg (tmpReg 13)),
      .store .b64 { base := .slot 0, disp := 8 } (.reg (tmpReg 14)),
      .mov .b32 (tempReg (ti 0)) (.reg (tmpReg 9))], 15) := by decide +kernel

/-- A `double` read through a pointer temporary, from scratch index 3:
`fp_offset` at 4, its limit 160, its step 16 (`c << 4`); a 64-bit
argument load and copy; the next free index is 18. -/
theorem vaArg_double :
    selInstr Rules.opt (vaFn none) (.vaArg (t := .flt .f64) ⟨0⟩ (.temp pt) false) 3 =
    ([.mov .b32 (tmpReg 3) (.mem { base := .reg (tempReg pt), disp := 4 }),
      .mov .b64 (tmpReg 4) (.mem { base := .reg (tempReg pt), disp := 8 }),
      .mov .b64 (tmpReg 5) (.mem { base := .reg (tempReg pt), disp := 16 }),
      .setcc .b64 .be (tmpReg 6) (tmpReg 3) (.imm 160),
      .neg .b64 (tmpReg 7) (tmpReg 6),
      .alu .add .b64 (tmpReg 8) (tmpReg 5) (.reg (tmpReg 3)),
      .alu .sub .b64 (tmpReg 9) (tmpReg 8) (.reg (tmpReg 4)),
      .alu .and .b64 (tmpReg 10) (tmpReg 9) (.reg (tmpReg 7)),
      .alu .add .b64 (tmpReg 11) (tmpReg 10) (.reg (tmpReg 4)),
      .mov .b64 (tmpReg 12) (.mem { base := .reg (tmpReg 11) }),
      .shift .shl .b64 (tmpReg 13) (tmpReg 6) (.imm 4),
      .alu .add .b32 (tmpReg 14) (tmpReg 3) (.reg (tmpReg 13)),
      .store .b32 { base := .reg (tempReg pt), disp := 4 } (.reg (tmpReg 14)),
      .alu .xor .b64 (tmpReg 15) (tmpReg 6) (.imm 1),
      .shift .shl .b64 (tmpReg 16) (tmpReg 15) (.imm 3),
      .alu .add .b64 (tmpReg 17) (tmpReg 4) (.reg (tmpReg 16)),
      .store .b64 { base := .reg (tempReg pt), disp := 8 } (.reg (tmpReg 17)),
      .mov .b64 (tempReg (t := .flt .f64) ⟨0⟩) (.reg (tmpReg 12))], 18) := by decide +kernel

/-! ### Volatile accesses (volatile part (c), c-1b-ii)

A volatile access is selected by its fixed rule: its operands' code,
then exactly one `vload` or `vstore` of the type's width. No tile fuses
it into another instruction's memory operand, merges two of them, or
drops one, with or without the optional rules. -/

/-- A volatile load of a slot: one `vload`, no other code. -/
theorem vload_select : (selInstr Rules.opt (vaFn none) (.vload (ti 0) (.slot 3) 4 .plain) 0).1 =
    [.vload .b32 (tempReg (ti 0)) { base := .slot 3 }] := by decide +kernel

/-- A volatile store of a constant through a pointer temporary. -/
theorem vstore_select : (selInstr Rules.opt (vaFn none) (.vstore (.temp pt) (.const (s := true) (w := .b32) 7) 4) 0).1 =
    [.vstore .b32 { base := .reg (tempReg pt) } (.imm 7)] := by decide +kernel

/-- A symbol's address is used directly, with no `lea`: one access
with the symbol as its base. -/
theorem vol_sym :
    (selInstr Rules.opt (vaFn none) (.vload (ti 0) (.sym { name := "g" }) 4 .plain) 0).1 =
      [.vload .b32 (tempReg (ti 0)) { base := .sym { name := "g" } }] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.sym { name := "g" }) (.temp (ti 1)) 4) 0).1 =
      [.vstore .b32 { base := .sym { name := "g" } } (.reg (tempReg (ti 1)))] := by
  decide +kernel

/-- Scratch threading, from index 5: the address (`null`, materialised)
takes scratch register 5, the value (`t1 + t2`) scratch register 6, and
the next free index is 7; the value's code does not overwrite the
address's register. -/
theorem vstore_scratch :
    selInstr Rules.opt (vaFn none) (.vstore .null (.bin .add (.temp (ti 1)) (.temp (ti 2))) 4) 5 =
      ([.mov .b64 (tmpReg 5) (.imm 0), .alu .add .b32 (tmpReg 6) (tempReg (ti 1)) (.reg (tempReg (ti 2))),
        .vstore .b32 { base := .reg (tmpReg 5) } (.reg (tmpReg 6))], 7) ∧
    selInstr [] (vaFn none) (.vstore .null (.bin .add (.temp (ti 1)) (.temp (ti 2))) 4) 5 =
      ([.mov .b64 (tmpReg 5) (.imm 0), .alu .add .b32 (tmpReg 6) (tempReg (ti 1)) (.reg (tempReg (ti 2))),
        .vstore .b32 { base := .reg (tmpReg 5) } (.reg (tmpReg 6))], 7) := by
  decide +kernel

/-- The stored value is tiled with the optional rules: `5 + t1` is
one `add` of the immediate with `Rules.opt` (`binSwap`), the baseline's
`mov` and `add` without; the access is the same. -/
theorem vstore_opt_value :
    selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.bin .add (.const 5) (.temp (ti 1))) 4) 0 =
      ([.alu .add .b32 (tmpReg 0) (tempReg (ti 1)) (.imm 5), .vstore .b32 { base := .slot 3 } (.reg (tmpReg 0))], 1) ∧
    selInstr [] (vaFn none) (.vstore (.slot 3) (.bin .add (.const 5) (.temp (ti 1))) 4) 0 =
      ([.mov .b64 (tmpReg 0) (.imm 5), .alu .add .b32 (tmpReg 1) (tmpReg 0) (.reg (tempReg (ti 1))),
        .vstore .b32 { base := .slot 3 } (.reg (tmpReg 1))], 2) := by
  decide +kernel

/-- Every width, for loads and stores: one access of the type's width
(`char` 1, `short` 2, `int` 4, `long` and pointers 8 bytes). -/
theorem vol_widths :
    (selInstr Rules.opt (vaFn none) (.vload (t := .int .b8 true) ⟨0⟩ (.slot 3) 1 .plain) 0).1 =
      [.vload .b8 (tempReg (t := .int .b8 true) ⟨0⟩) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vload (t := .int .b16 true) ⟨0⟩ (.slot 3) 2 .plain) 0).1 =
      [.vload .b16 (tempReg (t := .int .b16 true) ⟨0⟩) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vload (t := .int .b64 true) ⟨0⟩ (.slot 3) 8 .plain) 0).1 =
      [.vload .b64 (tempReg (t := .int .b64 true) ⟨0⟩) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vload pq (.slot 3) 8 .plain) 0).1 = [.vload .b64 (tempReg pq) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (t := .int .b8 true) ⟨0⟩) 1) 0).1 =
      [.vstore .b8 { base := .slot 3 } (.reg (tempReg (t := .int .b8 true) ⟨0⟩))] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (t := .int .b16 true) ⟨0⟩) 2) 0).1 =
      [.vstore .b16 { base := .slot 3 } (.reg (tempReg (t := .int .b16 true) ⟨0⟩))] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (ti 0)) 4) 0).1 =
      [.vstore .b32 { base := .slot 3 } (.reg (tempReg (ti 0)))] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (t := .int .b64 true) ⟨0⟩) 8) 0).1 =
      [.vstore .b64 { base := .slot 3 } (.reg (tempReg (t := .int .b64 true) ⟨0⟩))] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp pq) 8) 0).1 = [.vstore .b64 { base := .slot 3 } (.reg (tempReg pq))] := by
  decide +kernel

/-- The floating formats: a `float` access is 4 bytes wide, a `double`
8, the value's bit pattern in its register. -/
theorem vol_flt_widths :
    (selInstr Rules.opt (vaFn none) (.vload (t := .flt .f32) ⟨0⟩ (.slot 3) 4 .plain) 0).1 =
      [.vload .b32 (tempReg (t := .flt .f32) ⟨0⟩) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vload (t := .flt .f64) ⟨0⟩ (.slot 3) 8 .plain) 0).1 =
      [.vload .b64 (tempReg (t := .flt .f64) ⟨0⟩) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (t := .flt .f32) ⟨0⟩) 4) 0).1 =
      [.vstore .b32 { base := .slot 3 } (.reg (tempReg (t := .flt .f32) ⟨0⟩))] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (t := .flt .f64) ⟨0⟩) 8) 0).1 =
      [.vstore .b64 { base := .slot 3 } (.reg (tempReg (t := .flt .f64) ⟨0⟩))] := by
  decide +kernel

/-- The load kind and the alignment do not change the access: a `char`
or function-pointer load is one `vload` of its type's width, and an
`int` access with alignment 1 is still 4 bytes wide. -/
theorem vol_kind_align :
    (selInstr Rules.opt (vaFn none) (.vload (t := .int .b8 true) ⟨0⟩ (.slot 3) 1 .char) 0).1 =
      [.vload .b8 (tempReg (t := .int .b8 true) ⟨0⟩) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vload pq (.slot 3) 8 .fnPtr) 0).1 = [.vload .b64 (tempReg pq) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vload (ti 0) (.slot 3) 1 .plain) 0).1 = [.vload .b32 (tempReg (ti 0)) { base := .slot 3 }] ∧
    (selInstr Rules.opt (vaFn none) (.vstore (.slot 3) (.temp (ti 0)) 1) 0).1 =
      [.vstore .b32 { base := .slot 3 } (.reg (tempReg (ti 0)))] := by
  decide +kernel

/-- Does an instruction access data memory: an operand or source in
memory, an ordinary store, or a volatile access (by its address)? -/
def memOperand : Mx.Instr → Bool
  | .mov _ _ (.mem _) | .movx _ _ _ (.mem _) | .alu _ _ _ _ (.mem _) | .shift _ _ _ _ (.mem _)
  | .setcc _ _ _ _ (.mem _) => true
  | .store .. | .vload .. | .vstore .. => true
  | _ => false

/-- **No fusion** (the negative test): `x := vol *p; y := x + 1;
z := y * x; vol *p = z` selects, with the optional rules, to the
volatile load, arithmetic on registers only, and the volatile store:
the only instructions touching memory are the two volatile accesses,
each once. -/
def volBody : List Cfg.Inst :=
  [.op (.vload (ti 0) (.temp pt) 4 .plain), .op (.set (ti 1) (.bin .add (.temp (ti 0)) (.const 1))),
   .op (.set (ti 2) (.bin .mul (.temp (ti 1)) (.temp (ti 0)))), .op (.vstore (.temp pt) (.temp (ti 2)) 4)]

theorem vol_no_fusion :
    ((selBody Rules.opt (vaFn none) volBody 0).1.filter memOperand) =
      [.vload .b32 (tempReg (ti 0)) { base := .reg (tempReg pt) }, .vstore .b32 { base := .reg (tempReg pt) } (.reg (tempReg (ti 2)))] ∧
    ((selBody [] (vaFn none) volBody 0).1.filter memOperand) =
      [.vload .b32 (tempReg (ti 0)) { base := .reg (tempReg pt) }, .vstore .b32 { base := .reg (tempReg pt) } (.reg (tempReg (ti 2)))] := by
  decide +kernel

/-- The same at block level (`ret none` adds no code), with and without
the optional rules. -/
theorem vol_no_fusion_block :
    ((selBlock Rules.opt true (vaFn none) { params := [], body := volBody, term := .ret none } 0).1.body.filter memOperand) =
      [.vload .b32 (tempReg (ti 0)) { base := .reg (tempReg pt) }, .vstore .b32 { base := .reg (tempReg pt) } (.reg (tempReg (ti 2)))] ∧
    ((selBlock [] false (vaFn none) { params := [], body := volBody, term := .ret none } 0).1.body.filter memOperand) =
      [.vload .b32 (tempReg (ti 0)) { base := .reg (tempReg pt) }, .vstore .b32 { base := .reg (tempReg pt) } (.reg (tempReg (ti 2)))] := by
  decide +kernel

/-- Two volatile stores to the same address, the second overwriting the
first, and two loads of it, the second's value unused: all four stay, in
order (no store is merged or dropped as dead, no load as unused). -/
def vol2Body : List Cfg.Inst :=
  [.op (.vstore (.slot 3) (.const (s := true) (w := .b32) 1) 4), .op (.vstore (.slot 3) (.const (s := true) (w := .b32) 2) 4),
   .op (.vload (ti 0) (.slot 3) 4 .plain), .op (.vload (ti 1) (.slot 3) 4 .plain)]

def vol2Code : List Mx.Instr :=
  [.vstore .b32 { base := .slot 3 } (.imm 1), .vstore .b32 { base := .slot 3 } (.imm 2),
   .vload .b32 (tempReg (ti 0)) { base := .slot 3 }, .vload .b32 (tempReg (ti 1)) { base := .slot 3 }]

theorem vol_not_merged : (selBody Rules.opt (vaFn none) vol2Body 0).1 = vol2Code ∧ (selBody [] (vaFn none) vol2Body 0).1 = vol2Code := by
  decide +kernel

/-- The same at block level: `selBlock` adds only the terminator's code
after the body's, and `ret none` has none, so the block's body is
exactly the four accesses. -/
theorem vol_not_merged_block :
    (selBlock Rules.opt true (vaFn none) { params := [], body := vol2Body, term := .ret none } 0).1.body = vol2Code ∧
    (selBlock [] false (vaFn none) { params := [], body := vol2Body, term := .ret none } 0).1.body = vol2Code := by
  decide +kernel

/-- An ordinary store between two volatile stores to one address: all
three stay, in order (no volatile store moves across the ordinary one,
and neither is merged). -/
def volMixBody : List Cfg.Inst :=
  [.op (.vstore (.slot 3) (.const (s := true) (w := .b32) 1) 4), .op (.store (.slot 4) (.const (s := true) (w := .b32) 5) 4),
   .op (.vstore (.slot 3) (.const (s := true) (w := .b32) 2) 4)]

def volMixCode : List Mx.Instr :=
  [.vstore .b32 { base := .slot 3 } (.imm 1), .store .b32 { base := .slot 4 } (.imm 5), .vstore .b32 { base := .slot 3 } (.imm 2)]

theorem vol_ordered :
    (selBody Rules.opt (vaFn none) volMixBody 0).1 = volMixCode ∧ (selBody [] (vaFn none) volMixBody 0).1 = volMixCode ∧
    (selBlock Rules.opt true (vaFn none) { params := [], body := volMixBody, term := .ret none } 0).1.body = volMixCode ∧
    (selBlock [] false (vaFn none) { params := [], body := volMixBody, term := .ret none } 0).1.body = volMixCode := by
  decide +kernel

/-! ### The optional rules (`Rules.opt`, PR 6c) -/

/-- A constant offset: one `add` of the immediate `c * scale`. -/
theorem ptrAdd_imm : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.const 3) 4 none) 0).1 =
    [.alu .add .b64 (tempReg pq) (tempReg pt) (.imm 12)] := by decide +kernel

/-- A negative constant offset: the immediate wraps at 64 bits. -/
theorem ptrAdd_imm_neg : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.const (-1)) 8 none) 0).1 =
    [.alu .add .b64 (tempReg pq) (tempReg pt) (.imm (BitVec.ofInt 64 (-8)))] := by decide +kernel

/-- A constant offset at a scale `lea` lacks (`--p` over 12-byte
elements): still one `add`, of `-12`. -/
theorem ptrAdd_imm_scale12 : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.const (-1)) 12 none) 0).1 =
    [.alu .add .b64 (tempReg pq) (tempReg pt) (.imm (BitVec.ofInt 64 (-12)))] := by decide +kernel

/-- A product that wraps at 64 bits and still needs more than 32:
`0x2000000020000001 * 8` is `0x100000008` modulo `2 ^ 64`. -/
theorem ptrAdd_imm_wrap : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.const 0x2000000020000001) 8 none) 0).1 =
    [.alu .add .b64 (tempReg pq) (tempReg pt) (.imm 0x100000008)] := by decide +kernel

/-- A scale of 1, 2, 4 or 8: one `lea` with the offset as the index. -/
theorem ptrAdd_lea : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.temp ot) 4 none) 0).1 =
    [.lea (tempReg pq) { base := .reg (tempReg pt), index := some (tempReg ot, .s4) }] := by decide +kernel

theorem ptrAdd_lea_1 : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.temp ot) 1 none) 0).1 =
    [.lea (tempReg pq) { base := .reg (tempReg pt), index := some (tempReg ot, .s1) }] := by decide +kernel

/-- Another scale: `leaScale` rejects it, so the baseline. -/
theorem ptrAdd_scale_other : (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.temp ot) 12 none) 0).1 =
    [.alu .imul .b64 (tmpReg 0) (tempReg ot) (.imm 12), .alu .add .b64 (tempReg pq) (tempReg pt) (.reg (tmpReg 0))] := by
  decide +kernel

/-- A constant left operand of a commutative operator: the immediate. -/
theorem add_const_left : (selExpr Rules.opt (.bin .add (.const 5) s32) 0).1 =
    [.alu .add .b32 (tmpReg 0) (tempReg (⟨2⟩ : Temp (.int .b32 true))) (.imm 5)] := by decide +kernel

theorem mul_const_left : (selExpr Rules.opt (.bin .mul (.const 5) u32) 0).1 =
    [.alu .imul .b32 (tmpReg 0) (tempReg (⟨1⟩ : Temp (.int .b32 false))) (.imm 5)] := by decide +kernel

/-- Subtraction does not commute: the baseline, the constant in a register. -/
theorem sub_const_left : (selExpr Rules.opt (.bin .sub (.const 5) s32) 0).1 =
    [.mov .b64 (tmpReg 0) (.imm 5), .alu .sub .b32 (tmpReg 1) (tmpReg 0) (.reg (tempReg (⟨2⟩ : Temp (.int .b32 true))))] := by
  decide +kernel

/-- A constant left operand of a comparison: the mirrored condition, `5 < x`
as `x > 5`, signed `g` and unsigned `a`. -/
theorem cmp_const_left_signed : (selExpr Rules.opt (.cmp .lt (.const 5) s32) 0).1 =
    [.setcc .b32 .g (tmpReg 0) (tempReg (⟨2⟩ : Temp (.int .b32 true))) (.imm 5)] := by decide +kernel

theorem cmp_const_left_unsigned : (selExpr Rules.opt (.cmp .ge (.const 5) u32) 0).1 =
    [.setcc .b32 .be (tmpReg 0) (tempReg (⟨1⟩ : Temp (.int .b32 false))) (.imm 5)] := by decide +kernel

/-- `lea` at every scale it has, and the baseline at others. -/
def leaAt (sc : Nat) : List Mx.Instr := (selInstr Rules.opt (vaFn none) (.ptrAdd pq (.temp pt) (.temp ot) sc none) 0).1

theorem ptrAdd_lea_scales :
    leaAt 1 = [.lea (tempReg pq) { base := .reg (tempReg pt), index := some (tempReg ot, .s1) }] ∧
    leaAt 2 = [.lea (tempReg pq) { base := .reg (tempReg pt), index := some (tempReg ot, .s2) }] ∧
    leaAt 4 = [.lea (tempReg pq) { base := .reg (tempReg pt), index := some (tempReg ot, .s4) }] ∧
    leaAt 8 = [.lea (tempReg pq) { base := .reg (tempReg pt), index := some (tempReg ot, .s8) }] ∧
    [0, 3, 6, 16].all (fun sc => (leaAt sc).length == 2) = true := by decide +kernel

/-- The ALU operation `c op x` should become, written out here rather
than taken from `Rules.commAlu`. -/
def swapAlu : IntBin → Option Mx.Alu
  | .add => some .add | .mul => some .imul | .and => some .and | .or => some .or | .xor => some .xor
  | _ => none

/-- `5 op t3` at type `(w, s)`: one ALU instruction with the immediate
for a commutative operator, else the baseline's two (the constant into a
register first). -/
def swapOk (w : Bits) (s : Bool) (op : IntBin) : Bool :=
  let t : Temp (.int w s) := ⟨3⟩
  let code := (selExpr Rules.opt (.bin op (.const 5) (.temp t)) 0).1
  match swapAlu op with
  | some alu => decide (code = [.alu alu w (tmpReg 0) (tempReg t) (.imm 5)])
  | none => decide (code.head? = some (.mov .b64 (tmpReg 0) (.imm 5))) && code.length == 2

/-- Every integer type and every operator. -/
theorem bin_const_left_all : Rules.ints.all (fun p => Rules.IntBin.all.all (swapOk p.1 p.2)) = true := by
  decide +kernel

/-- The condition `5 op x` should test, as `x op' 5`, written out here
rather than taken from `Rules.cmpMirror`. -/
def mirroredCond (s : Bool) : Cmp → Mx.Cond
  | .eq => .e | .ne => .ne
  | .lt => if s then .g else .a
  | .le => if s then .ge else .ae
  | .gt => if s then .l else .b
  | .ge => if s then .le else .be

def cmpSwapOk (w : Bits) (s : Bool) (op : Cmp) : Bool :=
  let t : Temp (.int w s) := ⟨3⟩
  decide ((selExpr Rules.opt (.cmp op (.const 5) (.temp t)) 0).1 =
    [.setcc w (mirroredCond s op) (tmpReg 0) (tempReg t) (.imm 5)])

/-- Every integer type and every comparison. -/
theorem cmp_const_left_all : Rules.ints.all (fun p => Rules.Cmp.all.all (cmpSwapOk p.1 p.2)) = true := by
  decide +kernel

/-- Through the pipeline's selection (`selectFor`, not `selectWith Rules.opt true`): a
function with a `ptrAdd` at scale 8, `5 + a` and `5 < a`. -/
def optB : Cfg.Block :=
  { params := [],
    body := [.op (.load (ti 0) (.slot 0) 4 .plain), .op (.load pt (.slot 1) 8 .plain), .op (.load ot (.slot 2) 8 .plain),
      .op (.ptrAdd pq (.temp pt) (.temp ot) 8 none),
      .op (.set (ti 1) (.bin .add (.const 5) (.temp (ti 0)))),
      .op (.set (ti 2) (.cmp .lt (.const 5) (.temp (ti 1))))],
    term := .ret (some ⟨.cint, .temp (ti 2)⟩) }

def optF : Cfg.Func :=
  { name := { name := "opt" }, sig := { params := [.cint, .ptr, .offset], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }, { id := 1, size := 8, align := 8, type := slotTy 8 },
      { id := 2, size := 8, align := 8, type := slotTy 8 }],
    params := [(0, .cint), (1, .ptr), (2, .offset)], entry := 0, blocks := [(0, optB)] }

def optU : Cfg.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [optF] }

/-- The options of a unit compiled at `lvl` (`Opts.optLevel`). -/
def optsAt (lvl : Compile.OptLevel) : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic, optLevel := lvl }

/-- The code the pipeline's selection (`selectFor`) gives at `-O1`. -/
def optCode : List Mx.Instr := (selectFor (optsAt .O1) optU).funcs.flatMap fun f => f.blocks.flatMap (·.2.body)

/-- The code it gives at `-O0` (no optional rule, `rulesFor`). -/
def optCode0 : List Mx.Instr := (selectFor (optsAt .O0) optU).funcs.flatMap fun f => f.blocks.flatMap (·.2.body)

-- The rules themselves: none at `-O0`, `Rules.opt` at every other level.
#guard (rulesFor (optsAt .O0)).isEmpty
#guard [Compile.OptLevel.O1, .O2, .O3, .Os, .Og].all fun l => (rulesFor (optsAt l)).length == Rules.opt.length
-- Exactly: the empty list at `-O0`, `Rules.opt` itself at every other
-- level (rules hold functions, so by proof, not by `#guard`).
example : rulesFor (optsAt .O0) = [] := rfl
example (l : Compile.OptLevel) (h : l ≠ .O0) : rulesFor (optsAt l) = Rules.opt := by
  simp [rulesFor, optsAt, h]
-- At every nonzero level the pipeline's selection is `select`, with
-- `Rules.opt`; at `-O0`, the baseline (`selectWith [] false`).
#guard [Compile.OptLevel.O1, .O2, .O3, .Os, .Og].all fun l =>
  toString (repr ((selectFor (optsAt l) optU).funcs.flatMap fun f => f.blocks.flatMap (·.2.body))) ==
    toString (repr ((select optU).funcs.flatMap fun f => f.blocks.flatMap (·.2.body)))
#guard toString (repr optCode0) == toString (repr ((selectWith [] false optU).funcs.flatMap fun f => f.blocks.flatMap (·.2.body)))
-- `-O0` has no indexed `lea` (the baseline multiplies and adds).
#guard !optCode0.any fun
  | .lea _ { base := .reg _, index := some _, disp := _ } => true
  | _ => false

-- The fixture is in SSA form, as the pipeline's input to `select` is.
#guard Cfg.Ssa.checkUnit optU
#guard (selectFor (optsAt .O1) optU).check
#guard (selectFor (optsAt .O0) optU).check
#guard optCode.any fun
  | .lea d { base := .reg b, index := some (i, .s8), disp := 0 } =>
    d == tempReg pq && d != tempReg pt && b == tempReg pt && i == tempReg ot
  | _ => false
#guard optCode.any fun
  | .alu .add .b32 _ a (.imm 5) => a == tempReg (ti 0)
  | _ => false
#guard optCode.any fun
  | .setcc .b32 .g _ a (.imm 5) => a == tempReg (ti 1)
  | _ => false
-- No `imul` and no `mov` of the constant 5: the baseline tiles are gone.
#guard !optCode.any fun
  | .alu .imul .. => true
  | .mov _ _ (.imm 5) => true
  | _ => false

/-! ### 32-bit values set by a 64-bit copy (`set64`, OPT.md B1) -/

def x32 : Temp (.int .b32 true) := ⟨20⟩
def y32 : Temp (.int .b32 true) := ⟨21⟩
def ux32 : Temp (.int .b32 false) := ⟨22⟩
def uy32 : Temp (.int .b32 false) := ⟨23⟩

/-- A 32-bit copy: one 64-bit `mov` of the source's register. -/
theorem set64_copy : (selInstr Rules.opt (vaFn none) (.set x32 (.temp y32)) 0).1 =
    [.mov .b64 (tempReg x32) (.reg (tempReg y32))] := by decide +kernel

/-- The same at `-O0` (no optional rule): the baseline's 32-bit `mov`. -/
theorem set64_copy_baseline : (selInstr [] (vaFn none) (.set x32 (.temp y32)) 0).1 =
    [.mov .b32 (tempReg x32) (.reg (tempReg y32))] := by decide +kernel

/-- A same-width conversion, at each pair of signednesses: the 64-bit
copy of the operand's register (`convCode` passes it through). -/
theorem set64_conv :
    (selInstr Rules.opt (vaFn none) (.set ux32 (.conv (.temp y32))) 0).1 = [.mov .b64 (tempReg ux32) (.reg (tempReg y32))] ∧
    (selInstr Rules.opt (vaFn none) (.set x32 (.conv (.temp uy32))) 0).1 = [.mov .b64 (tempReg x32) (.reg (tempReg uy32))] ∧
    (selInstr Rules.opt (vaFn none) (.set x32 (.conv (.temp y32))) 0).1 = [.mov .b64 (tempReg x32) (.reg (tempReg y32))] ∧
    (selInstr Rules.opt (vaFn none) (.set ux32 (.conv (.temp uy32))) 0).1 =
      [.mov .b64 (tempReg ux32) (.reg (tempReg uy32))] := by decide +kernel

/-- A computed value: its tile into a scratch register, then the 64-bit
copy (the baseline: a 32-bit `mov`). -/
theorem set64_computed : (selInstr Rules.opt (vaFn none) (.set x32 (.bin .sub (.temp y32) (.temp y32))) 0).1 =
    [.alu .sub .b32 (tmpReg 0) (tempReg y32) (.reg (tempReg y32)), .mov .b64 (tempReg x32) (.reg (tmpReg 0))] := by
  decide +kernel

/-- A narrowing conversion of a 64-bit temporary: its register, copied at
64 bits (the low 32 are the value). -/
theorem set64_narrow : (selInstr Rules.opt (vaFn none) (.set x32 (.conv (.temp (⟨24⟩ : Temp (.int .b64 true))))) 0).1 =
    [.mov .b64 (tempReg x32) (.reg (tempReg (⟨24⟩ : Temp (.int .b64 true))))] := by decide +kernel

/-- A widening conversion of a `char`: the `movx` into a scratch register,
then the 64-bit copy. -/
theorem set64_widen : (selInstr Rules.opt (vaFn none) (.set x32 (.conv (.temp (⟨25⟩ : Temp (.int .b8 true))))) 0).1 =
    [.movx .sign .b8 (tmpReg 0) (.reg (tempReg (⟨25⟩ : Temp (.int .b8 true)))),
      .mov .b64 (tempReg x32) (.reg (tmpReg 0))] := by decide +kernel

/-- A constant, and a same-width or narrowing conversion of one, whose
tiles are immediates: the side condition (`setRegSide`) leaves them to
the baseline's one 32-bit `mov` of the immediate. -/
theorem set64_const :
    (selInstr Rules.opt (vaFn none) (.set x32 (.const 5)) 0).1 = [.mov .b32 (tempReg x32) (.imm 5)] ∧
    (selInstr Rules.opt (vaFn none) (.set x32 (.conv (.const (5 : BitVec 32) : Expr (.int .b32 false)))) 0).1 =
      [.mov .b32 (tempReg x32) (.imm 5)] ∧
    (selInstr Rules.opt (vaFn none) (.set x32 (.conv (.const (5 : BitVec 64) : Expr (.int .b64 true)))) 0).1 =
      [.mov .b32 (tempReg x32) (.imm 5)] ∧
    (selInstr Rules.opt (vaFn none) (.set ux32 (.conv (.const (0x1234567800000005 : BitVec 64) : Expr (.int .b64 false)))) 0).1 =
      [.mov .b32 (tempReg ux32) (.imm 0x1234567800000005)] := by decide +kernel

/-- `char` and `short` keep the baseline at `-O1`, at both destination
signednesses, for a copy and for a same-width change of signedness (the
scope of OPT.md's B1, 32-bit types only). -/
theorem set64_narrow_types_baseline :
    (selInstr Rules.opt (vaFn none) (.set (⟨26⟩ : Temp (.int .b8 true)) (.conv (.temp (⟨27⟩ : Temp (.int .b8 false))))) 0).1 =
      [.mov .b8 (tempReg (⟨26⟩ : Temp (.int .b8 true))) (.reg (tempReg (⟨27⟩ : Temp (.int .b8 false))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨28⟩ : Temp (.int .b16 false)) (.conv (.temp (⟨29⟩ : Temp (.int .b16 true))))) 0).1 =
      [.mov .b16 (tempReg (⟨28⟩ : Temp (.int .b16 false))) (.reg (tempReg (⟨29⟩ : Temp (.int .b16 true))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨26⟩ : Temp (.int .b8 true)) (.temp (⟨30⟩ : Temp (.int .b8 true)))) 0).1 =
      [.mov .b8 (tempReg (⟨26⟩ : Temp (.int .b8 true))) (.reg (tempReg (⟨30⟩ : Temp (.int .b8 true))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨28⟩ : Temp (.int .b16 false)) (.temp (⟨31⟩ : Temp (.int .b16 false)))) 0).1 =
      [.mov .b16 (tempReg (⟨28⟩ : Temp (.int .b16 false))) (.reg (tempReg (⟨31⟩ : Temp (.int .b16 false))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨32⟩ : Temp (.int .b8 false)) (.conv (.temp (⟨33⟩ : Temp (.int .b8 true))))) 0).1 =
      [.mov .b8 (tempReg (⟨32⟩ : Temp (.int .b8 false))) (.reg (tempReg (⟨33⟩ : Temp (.int .b8 true))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨32⟩ : Temp (.int .b8 false)) (.temp (⟨34⟩ : Temp (.int .b8 false)))) 0).1 =
      [.mov .b8 (tempReg (⟨32⟩ : Temp (.int .b8 false))) (.reg (tempReg (⟨34⟩ : Temp (.int .b8 false))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨35⟩ : Temp (.int .b16 true)) (.conv (.temp (⟨36⟩ : Temp (.int .b16 false))))) 0).1 =
      [.mov .b16 (tempReg (⟨35⟩ : Temp (.int .b16 true))) (.reg (tempReg (⟨36⟩ : Temp (.int .b16 false))))] ∧
    (selInstr Rules.opt (vaFn none) (.set (⟨35⟩ : Temp (.int .b16 true)) (.temp (⟨37⟩ : Temp (.int .b16 true)))) 0).1 =
      [.mov .b16 (tempReg (⟨35⟩ : Temp (.int .b16 true))) (.reg (tempReg (⟨37⟩ : Temp (.int .b16 true))))] := by
  decide +kernel

-- Through the pipeline (`optU` at `-O1`): `5 + a`'s value is set by the
-- 64-bit copy of the scratch register the add wrote, the next
-- instruction; at `-O0`, by the 32-bit `mov` of the baseline add's.
/-- At `-O1`: the swapped add `ti 0 + 5` (the immediate) is followed at
once by the 64-bit copy of its destination into `ti 1`. -/
def swappedAddThenCopy : List Mx.Instr → Bool
  | .alu .add .b32 s a (.imm 5) :: .mov .b64 d (.reg r) :: rest =>
      (a == tempReg (ti 0) && d == tempReg (ti 1) && r == s) || swappedAddThenCopy (.mov .b64 d (.reg r) :: rest)
  | _ :: rest => swappedAddThenCopy rest
  | [] => false
/-- At `-O0`: 5 into a register, the add of `ti 0` to it, then the 32-bit
copy of the add's destination into `ti 1`, consecutively. -/
def baseAddThenCopy : List Mx.Instr → Bool
  | .mov .b64 c (.imm 5) :: .alu .add .b32 s c' (.reg a) :: .mov .b32 d (.reg r) :: rest =>
      (c == c' && a == tempReg (ti 0) && d == tempReg (ti 1) && r == s) ||
        baseAddThenCopy (.alu .add .b32 s c' (.reg a) :: .mov .b32 d (.reg r) :: rest)
  | _ :: rest => baseAddThenCopy rest
  | [] => false
#guard swappedAddThenCopy optCode
#guard !optCode.any fun
  | .mov .b32 d (.reg _) => d == tempReg (ti 1)
  | _ => false
#guard baseAddThenCopy optCode0

/-- A full-width left constant: the swapped 64-bit `setcc` with the
mirrored condition, the constant as the immediate. -/
theorem cmp_const_left_wide :
    (selExpr Rules.opt (.cmp .lt (.const 0x100000001) (.temp (⟨3⟩ : Temp (.int .b64 false)))) 0).1 =
      [.setcc .b64 .a (tmpReg 0) (tempReg (⟨3⟩ : Temp (.int .b64 false))) (.imm 0x100000001)] ∧
    (selExpr Rules.opt (.cmp .ge (.const 0x100000001) (.temp (⟨3⟩ : Temp (.int .b64 true)))) 0).1 =
      [.setcc .b64 .le (tmpReg 0) (tempReg (⟨3⟩ : Temp (.int .b64 true))) (.imm 0x100000001)] := by
  decide +kernel

/-- Both operands literals: the right one moved into scratch 0, the left
one the immediate, the result in scratch 1, the next index 2. -/
theorem swap_two_literals :
    selExpr Rules.opt (.bin (w := .b32) (s := true) .add (.const 5) (.const 7)) 0 =
      ([.mov .b64 (tmpReg 0) (.imm 7), .alu .add .b32 (tmpReg 1) (tmpReg 0) (.imm 5)], .reg (tmpReg 1), 2) ∧
    selExpr Rules.opt (.cmp (w := .b32) (s := true) .lt (.const 5) (.const 7)) 0 =
      ([.mov .b64 (tmpReg 0) (.imm 7), .setcc .b32 .g (tmpReg 1) (tmpReg 0) (.imm 5)], .reg (tmpReg 1), 2) := by
  decide +kernel

/-- Nested swap tiles: the right operand's tile first, into scratch 0,
then the comparison into scratch 1, with the next index 2. -/
theorem nested_swaps : selExpr Rules.opt (.cmp .lt (.const 1) (.bin .add (.const 2) s32)) 0 =
    ([.alu .add .b32 (tmpReg 0) (tempReg (⟨2⟩ : Temp (.int .b32 true))) (.imm 2),
      .setcc .b32 .g (tmpReg 1) (tmpReg 0) (.imm 1)], .reg (tmpReg 1), 2) := by decide +kernel

/-- Without the optional rules, the baseline: the constant in a register. -/
theorem ptrAdd_imm_baseline : (selInstr [] (vaFn none) (.ptrAdd pt (.temp pt) (.const 3) 4 none) 0).1 =
    [.mov .b64 (tmpReg 0) (.imm 3), .alu .imul .b64 (tmpReg 1) (tmpReg 0) (.imm 4),
      .alu .add .b64 (tempReg pt) (tempReg pt) (.reg (tmpReg 1))] := by decide +kernel

/-! ### Every former -/

def x8 : Temp (.int .b8 false) := ⟨7⟩

/-- Every integer and pointer former, every instruction but `init`, `copy`, `vload`, `vstore` and the floating ones (`allF` adds `jump`, `ret`). -/
def allB : Cfg.Block :=
  { params := [⟨.cint, ti 9⟩],
    body := [.alloc [1],
      .op (.set (ti 0) (.bin .add (.un .neg (.temp (ti 9))) (.bin .div (.const 7) (.bin .rem (.temp (ti 9)) (.const 2))))),
      .op (.set (ti 1) (.cmp .ge (.shift .shl (.temp (ti 0)) (.conv (w' := .b32) (s' := true) (.temp x8))) (.lnot (.un .not (.temp (ti 0)))))),
      .op (.load (ti 2) (.slot 1) 4 .plain), .op (.store (.sym { name := "g" }) (.temp (ti 2)) 4),
      .op (.store (.temp pt) (.const (w := .b8) (s := false) 3) 1),
      .op (.ptrAdd pt (.slot 1) (.const 1) 4 none), .op (.ptrCmp (ti 3) .eq (.temp pt) (.sym { name := "g" })),
      .op (.ptrDiff ot (.slot 1) (.temp pt) 4), .op (.ptrToInt (ti 4) (.temp pt)),
      .op (.intToPtr pt (.temp (ti 4))), .op (.intToPtr pt (.temp ot)), .op (.ptrTruth (ti 5) .null),
      .op (.call (some ⟨.cint, ti 6⟩) (.direct { name := "ext" }) { params := [.cint, .ptr], ret := some .cint }
        [⟨.cint, .const 1⟩, ⟨.ptr, .temp pt⟩]),
      .op (.call none (.indirect (.temp pt)) { params := [], ret := none } []),
      .free [1]],
    term := .branch (.temp (ti 1)) ⟨0, [⟨.cint, .const 0⟩]⟩ ⟨1, []⟩ }

def allF : Cfg.Func :=
  { name := { name := "all" }, sig := { params := [.cint, .ptr], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }, { id := 1, size := 4, align := 4, type := slotTy 4 }, { id := 2, size := 8, align := 8, type := slotTy 8 }],
    params := [(0, .cint), (2, .ptr)], entry := 1,
    blocks := [(0, allB), (1, { params := [], body := [], term := .jump ⟨0, [⟨.cint, .temp (ti 1)⟩]⟩ }),
      (2, { params := [], body := [], term := .ret (some ⟨.cint, .temp (ti 1)⟩) }),
      (3, { params := [], body := [], term := .ret none })] }

def allU : Cfg.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [allF, incF] }

#guard (select allU).check

/-- The ids of the scratch registers (`tmpReg`, ids `3k + 1`) a selected
function's instructions write, in block order. -/
def scratchDefs (f : Mx.Func) : List Nat :=
  f.blocks.flatMap fun lb => lb.2.body.flatMap fun i => (i.defs.map (·.id)).filter (· % 3 == 1)

-- With the pipeline's optional rules (`selectFor` at `-O1`): `optU`'s
-- swapped `add` and mirrored `setcc` write two distinct scratch registers.
#guard (selectFor (optsAt .O1) optU).funcs.all fun f => (scratchDefs f).Nodup && (scratchDefs f).length == 2

/- Scratch registers are numbered per function (SSA.md 5.4, S3): each
is written by one instruction of the function, across all its tiles and
blocks. (Numbered per tile, `tmpReg 0` would be written by most of
`allF`'s tiles.) -/
#guard (scratchDefs (selFunc [] false allF)).Nodup
#guard (scratchDefs (selFunc [] false incF)).Nodup
-- The index restarts for each function: `allU`'s second function, after
-- `allF`, is selected as `incMx`, with `tmpReg 0`.
#guard sameFo ((selectWith [] false allU).funcs.getLast?.map Mx.Func.erasePos) (some incMx)
-- With the optional rules too: `allU`'s second function is selected as
-- `incU` is, from `tmpReg 0`.
#guard sameFo (select allU).funcs.getLast? (select incU).funcs.head?
-- `allF`'s tiles use several scratch registers between them.
#guard (scratchDefs (selFunc [] false allF)).length ≥ 2

/-- Scratch across a block boundary: block 0's terminator (the branch
condition's `setcc`) and block 1's instruction (the addition) both write
scratch registers. -/
def twoF : Cfg.Func :=
  { name := { name := "two" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)], entry := 0,
    blocks := [
      (0, { params := [], body := [.op (.load (ti 0) (.slot 0) 4 .plain)],
            term := .branch (.cmp .lt (.temp (ti 0)) (.const 3)) ⟨1, []⟩ ⟨1, []⟩ }),
      (1, { params := [], body := [.op (.set (ti 1) (.bin .add (.temp (ti 0)) (.const 1)))],
            term := .ret (some ⟨.cint, .temp (ti 1)⟩) })] }

/- Both source blocks write scratch, and no scratch register twice: the
index is not restarted per block, and block 1 starts after block 0's
terminator. -/
#guard ((selFunc [] false twoF).blocks.filter fun lb => lb.2.body.any fun i => i.defs.any (·.id % 3 == 1)).length = 2
#guard (scratchDefs (selFunc [] false twoF)).Nodup

/-- Scratch through an indirect call (its callee's address and its
argument) and a jump (its edge argument), each followed by another tile
that writes scratch. -/
def callJumpF : Cfg.Func :=
  { name := { name := "cj" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)], entry := 0,
    blocks := [
      (0, { params := [],
            body := [.op (.load (ti 0) (.slot 0) 4 .plain),
              .op (.call none (.indirect (.sym { name := "g" })) { params := [.cint], ret := none } [⟨.cint, .const 1⟩]),
              .op (.set (ti 1) (.bin .add (.temp (ti 0)) (.const 1)))],
            term := .jump ⟨1, [⟨.cint, .const 2⟩]⟩ }),
      (1, { params := [⟨.cint, ti 2⟩], body := [.op (.set (ti 3) (.bin .add (.temp (ti 2)) (.const 1)))],
            term := .ret (some ⟨.cint, .temp (ti 3)⟩) })] }

/- Each of the call's callee and argument, the addition after it, the
jump's argument and block 1's addition writes a scratch register, and
none twice. -/
#guard (scratchDefs (selFunc [] false callJumpF)).length = 5
#guard (scratchDefs (selFunc [] false callJumpF)).Nodup

/-- Scratch past a value return: block 1 returns a constant (moved into a
scratch register), and block 2, after it in block order, writes scratch
too. -/
def retF : Cfg.Func :=
  { name := { name := "r" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)], entry := 0,
    blocks := [
      (0, { params := [], body := [.op (.load (ti 0) (.slot 0) 4 .plain)],
            term := .branch (.temp (ti 0)) ⟨1, []⟩ ⟨2, []⟩ }),
      (1, { params := [], body := [], term := .ret (some ⟨.cint, .const 5⟩) }),
      (2, { params := [], body := [.op (.set (ti 1) (.bin .add (.temp (ti 0)) (.const 1)))],
            term := .ret (some ⟨.cint, .temp (ti 1)⟩) })] }

#guard (scratchDefs (selFunc [] false retF)).length = 2
#guard (scratchDefs (selFunc [] false retF)).Nodup

/-- Scratch through both edges of a branch: each edge's constant
argument is moved into a scratch register, and block 2, the false
edge's target, writes scratch too. -/
def branchF : Cfg.Func :=
  { name := { name := "b" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)], entry := 0,
    blocks := [
      (0, { params := [], body := [.op (.load (ti 0) (.slot 0) 4 .plain)],
            term := .branch (.temp (ti 0)) ⟨1, [⟨.cint, .const 1⟩]⟩ ⟨2, [⟨.cint, .const 2⟩]⟩ }),
      (1, { params := [⟨.cint, ti 2⟩], body := [], term := .ret (some ⟨.cint, .temp (ti 2)⟩) }),
      (2, { params := [⟨.cint, ti 3⟩], body := [.op (.set (ti 4) (.bin .add (.temp (ti 3)) (.const 1)))],
            term := .ret (some ⟨.cint, .temp (ti 4)⟩) })] }

#guard (scratchDefs (selFunc [] false branchF)).length = 3
#guard (scratchDefs (selFunc [] false branchF)).Nodup

/-- Scratch into and past a copy: an addition, a 13-byte copy (an 8-byte
chunk, then five 1-byte chunks, each through its own scratch register),
then another addition. -/
def copyF : Cfg.Func :=
  { name := { name := "c" }, sig := { params := [.ptr, .ptr], ret := some .cint },
    slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 }, { id := 1, size := 8, align := 8, type := slotTy 8 }],
    params := [(0, .ptr), (1, .ptr)], entry := 0,
    blocks := [
      (0, { params := [],
            body := [.op (.load pt (.slot 0) 8 .plain), .op (.load (⟨8⟩ : Temp .ptr) (.slot 1) 8 .plain),
              .op (.set (ti 2) (.bin .add (.temp (ti 0)) (.const 2))),
              .op (.copy (.temp pt) (.temp ⟨8⟩) 13 []), .op (.set (ti 1) (.bin .add (.temp (ti 0)) (.const 1)))],
            term := .ret (some ⟨.cint, .temp (ti 1)⟩) })] }

#guard (scratchDefs (selFunc [] false copyF)).length = 8
#guard (scratchDefs (selFunc [] false copyF)).Nodup

/- The compiled code runs the tail-recursive `selBody` and `selBlocks`
(their `@[csimp]` lemmas), so long bodies and many blocks do not grow the
native stack: the compiled `selBlock` calls `selBodyImpl` and not
`selBody`, and the compiled `selFunc` calls `selBlocksImpl` and not
`selBlocks`. -/
open Lean in
#eval show CoreM _root_.Unit from do
  let has (s p : String) : Bool := (s.splitOn p).length > 1
  for (caller, impl, spec) in [(``selBlock, "Select.selBodyImpl ", "Select.selBody "),
      (``selFunc, "Select.selBlocksImpl ", "Select.selBlocks ")] do
    let some d := IR.findEnvDecl (← getEnv) caller | throwError "no compiled code for {caller}"
    let code := toString (format d)
    unless has code impl && !has code spec do
      throwError "the compiled {caller} does not call {impl}only:\n{code}"

/-- Block 0 of `f`: its body and terminator. -/
def block0 (f : Mx.Func) : Option Mx.Block := (f.blocks.lookup 0)

/- Compare-and-branch (B3, OPT.md 3.3): with the mode on, block 0's
`branch (cmp lt t 3)` is one `br .b32 .l` on the compared register and
the immediate, with no `setcc` and no test of a 0/1 value; with it off
(`-O0`), the baseline `setcc` then `br .ne` against 0. -/
#guard (block0 (selFunc [] true twoF)).any fun b =>
  !b.body.any (fun | .setcc .. => true | _ => false) &&
  (match b.term with | .br .b32 .l _ (.imm 3) _ _ => true | _ => false)
#guard (block0 (selFunc [] false twoF)).any fun b =>
  b.body.any (fun | .setcc .b32 .l .. => true | _ => false) &&
  (match b.term with | .br .b32 .ne _ (.imm 0) _ _ => true | _ => false)
-- Unsigned comparison picks the unsigned condition.
#guard (block0 (selFunc [] true { twoF with blocks := twoF.blocks.map fun (l, b) => (l, { b with
    term := match b.term with
      | .branch _ t f => .branch (.cmp (w := .b32) (s := false) .lt (.conv (.temp (ti 0))) (.const 3)) t f
      | t => t }) })).any fun b =>
  match b.term with | .br .b32 .b _ _ _ _ => true | _ => false
-- A non-comparison condition keeps the baseline in either mode.
#guard (selFunc [] true argF).erasePos.sameCode (selFunc [] false argF).erasePos
-- The level's mode: off at `-O0` only.
#guard !cmpBrFor (optsAt .O0)
#guard [Compile.OptLevel.O1, .O2, .O3, .Os, .Og].all fun l => cmpBrFor (optsAt l)

/-- `b0: t0 := load slot 0; t5 := t0 + 1; if c then b1(t0) else b2(t5)`,
`b1(t2): return t2`, `b2(t3): t4 := t3 + 2; return t4`: a branch on `c`
whose two edges go to different blocks with different arguments, and a
block after it that writes scratch. -/
def cbF (c : Expr .cint) : Cfg.Func :=
  { name := { name := "cb" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }], params := [(0, .cint)], entry := 0,
    blocks := [
      (0, { params := [], body := [.op (.load (ti 0) (.slot 0) 4 .plain),
              .op (.set (ti 5) (.bin .add (.temp (ti 0)) (.const 1)))],
            term := .branch c ⟨1, [⟨.cint, .temp (ti 0)⟩]⟩ ⟨2, [⟨.cint, .temp (ti 5)⟩]⟩ }),
      (1, { params := [⟨.cint, ti 2⟩], body := [], term := .ret (some ⟨.cint, .temp (ti 2)⟩) }),
      (2, { params := [⟨.cint, ti 3⟩], body := [.op (.set (ti 4) (.bin .add (.temp (ti 3)) (.const 2)))],
            term := .ret (some ⟨.cint, .temp (ti 4)⟩) })] }

/-- Block 0's terminator of `f`. -/
def term0 (f : Mx.Func) : Option Mx.Term := (block0 f).map (·.term)

/-- The two edges of a `br`. -/
def brEdges : Option Mx.Term → Option (Mx.Edge × Mx.Edge)
  | some (.br _ _ _ _ t f) => some (t, f)
  | _ => none

def cmpOps : List Cmp := [.eq, .ne, .lt, .le, .gt, .ge]

/- Every operator, signed: `t0 op 3` is one `br .b32 (cmpCond true op)`
on `t0`'s register and the immediate 3, with the fixed rule's edges
(`b1` with `t0`, `b2` with `t5`). -/
#guard cmpOps.all fun op =>
  let c : Expr .cint := .cmp op (.temp (ti 0)) (.const 3)
  let e := brEdges (term0 (selFunc [] false (cbF c)))
  e.isSome && e.map (·.1.target) != e.map (·.2.target) &&
  e.map (fun p => (p.1.args, p.2.args)) = some ([tempReg (ti 0)], [tempReg (ti 5)]) &&
  match term0 (selFunc [] true (cbF c)), e with
  | some (.br .b32 cc a (.imm 3) t f), some (t', f') => cc == cmpCond true op && a == tempReg (ti 0) && t == t' && f == f'
  | _, _ => false
/- Every operator, unsigned (`(unsigned) t0 op 3u`): the unsigned
condition (`b`, `be`, `a`, `ae` for the orders). -/
#guard cmpOps.all fun op =>
  let c : Expr .cint := .cmp (w := .b32) (s := false) op (.conv (.temp (ti 0))) (.const 3)
  match term0 (selFunc [] true (cbF c)) with
  | some (.br .b32 cc _ (.imm 3) _ _) => cc == cmpCond false op
  | _ => false
/- At 64 bits (`(long) t0 op 3L`), signed and unsigned: the width is the
operands'. -/
#guard [true, false].all fun s => cmpOps.all fun op =>
  let c : Expr .cint := .cmp (w := .b64) (s := s) op (.conv (.temp (ti 0))) (.const 3)
  match term0 (selFunc [] true (cbF c)) with
  | some (.br .b64 cc _ (.imm 3) _ _) => cc == cmpCond s op
  | _ => false
/- A constant on the left (`3 < t0`): the operands keep their order (the
constant into a register, `t0`'s register as the operand) and the
condition is not mirrored. -/
#guard match term0 (selFunc [] true (cbF (.cmp .lt (.const 3) (.temp (ti 0))))) with
  | some (.br .b32 .l a (.reg b) _ _) => a != tempReg (ti 0) && b == tempReg (ti 0)
  | _ => false
/- Both operands computed (`t0 + 1 < t0 + 2`): each into its own scratch
register (the right one tiled after the left, from the next index), no
scratch register written twice in the function, block 2's included. -/
#guard
  let g := selFunc [] true (cbF (.cmp .lt (.bin .add (.temp (ti 0)) (.const 1)) (.bin .add (.temp (ti 0)) (.const 2))))
  (scratchDefs g).Nodup && (scratchDefs g).length ≥ 3 &&
  match term0 g with
  | some (.br .b32 .l a (.reg b) _ _) => a.id % 3 == 1 && b.id % 3 == 1 && a != b
  | _ => false
/- Through the pipeline's selector at each level: the baseline (`br .ne`
against 0) at `-O0` only, compare-and-branch at every other level. -/
#guard
  let u : Cfg.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [cbF (.cmp .lt (.temp (ti 0)) (.const 3))] }
  let t (l : Compile.OptLevel) := ((selectFor (optsAt l) u).funcs.head?).bind term0
  (match t .O0 with | some (.br .b32 .ne _ (.imm 0) _ _) => true | _ => false) &&
  [Compile.OptLevel.O1, .O2, .O3, .Os, .Og].all fun l =>
    match t l with | some (.br .b32 .l _ (.imm 3) _ _) => true | _ => false

/-- A structure assignment's copy with padding offsets 1 and 12: after
the pieces, byte stores of 0 at those offsets from the register that
holds the destination (the last piece's base), and no further scratch;
the destination temporary stays live past it. -/
def copyPadF : Cfg.Func :=
  { copyF with
    blocks := [
      (0, { params := [],
            body := [.op (.load pt (.slot 0) 8 .plain), .op (.load (⟨8⟩ : Temp .ptr) (.slot 1) 8 .plain),
              .op (.copy (.temp pt) (.temp ⟨8⟩) 13 [1, 12]), .op (.load (ti 1) (.temp pt) 4 .plain)],
            term := .ret (some ⟨.cint, .temp (ti 1)⟩) })] }

#guard (scratchDefs (selFunc [] false copyPadF)).Nodup
#guard (scratchDefs (selFunc [] false copyPadF)).length = (scratchDefs (selFunc [] false copyF)).length - 2
#guard match (selInstr [] (vaFn none) (.copy (.temp pt) (.temp ⟨8⟩) 13 [1, 12]) 0).1.reverse with
  | .store .b8 a2 (.imm 0) :: .store .b8 a1 (.imm 0) :: .store .b8 a0 (.reg _) :: _ =>
    a2.disp == 12 && a1.disp == 1 && a2.base == a0.base && a1.base == a0.base && a2.index.isNone && a1.index.isNone
  | _ => false

/-- The new entry block's label is above all of `allF`'s. -/
theorem all_entry : (selFunc [] false allF).entry = 4 := by decide +kernel

theorem call_args_signedness :
    (selInstr [] (vaFn none) (.call none (.direct { name := "f" }) { params := [.int .b8 true, .int .b8 false], ret := none }
      [⟨.int .b8 true, .temp ⟨0⟩⟩, ⟨.int .b8 false, .temp ⟨1⟩⟩]) 0).1.getLast? =
    some (.call { name := "f" } [⟨.b8, true, tempReg (⟨0⟩ : Temp (.int .b8 true)), false⟩, ⟨.b8, false, tempReg (⟨1⟩ : Temp (.int .b8 false)), false⟩]
      none) := by decide +kernel

/-- A call whose `int` result is discarded (`dst = none`) keeps the
result's width, so the machine's return still matches the C one, and
selects no result move: the call is the last instruction, directly and
through a pointer. -/
theorem call_discarded_keeps_width :
    (selInstr [] (vaFn none) (.call none (.direct { name := "f" }) { params := [], ret := some .cint } []) 0).1.getLast? =
      some (.call { name := "f" } [] (some (.b32, false, none))) := by decide +kernel

theorem callInd_discarded_keeps_width :
    (selInstr [] (vaFn none) (.call none (.indirect (.temp pt)) { params := [], ret := some .cint } []) 0).1.getLast? =
      some (.callInd (tempReg pt) [] (some (.b32, false, none))) := by decide +kernel

theorem regs_disjoint : tempReg (⟨0⟩ : Temp .cint) ≠ tempReg (⟨0⟩ : Temp .ptr) ∧
    tempReg (⟨0⟩ : Temp .cint) ≠ tmpReg 0 ∧ tmpReg 0 ≠ paramReg 0 := by decide +kernel

/-! ### The `ptrDiff` tile computes the exact distance, rounded down -/

def dummyF : Mx.Func :=
  { name := { name := "d" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0, blocks := [] }

def dummyFL : FlatLayout := { symAddr := fun _ => none, frame := fun _ => none, stackLo := 0, top := 0, vols := [] }

def dummyAct (ρ : Regs) : Act :=
  { unit := 0, fn := dummyF, base := 0, frame := { size := 0, outArea := 0, slotOff := fun _ => none }, outSP := 0, regs := ρ,
    heap := [], sp := 0 }

/-- Run straight-line code from registers `ρ` (no memory access). -/
def runCode (ρ : Regs) : List Mx.Instr → Option Regs
  | [] => some ρ
  | i :: is =>
      match exec [] dummyFL (fun _ => false) (dummyAct ρ) (fun _ => none) i with
      | .ok (ρ', _) => runCode ρ' is
      | _ => none

def ptA : Temp .ptr := ⟨0⟩
def ptB : Temp .ptr := ⟨1⟩
def od : Temp .offset := ⟨2⟩

/-- `(a - b) / scale` by the tile, with `a`, `b` in their registers. -/
def ptrDiffRun (a b : BitVec 64) (scale : Nat) : Option (BitVec 64) :=
  (runCode (fun r => if r = tempReg ptA then a else if r = tempReg ptB then b else 0)
    ((selInstr [] (vaFn none) (.ptrDiff od (.temp ptA) (.temp ptB) scale) 0).1)).map (· (tempReg od))

/-- The distance is from the second operand to the first. -/
theorem ptrDiff_tile_pos : ptrDiffRun 0x1008 0x1000 4 = some 2 := by decide +kernel
/-- A negative distance that is not a multiple rounds down (as the flat
semantics' integer division does). -/
theorem ptrDiff_tile_floor : ptrDiffRun 3 8 4 = some (BitVec.ofInt 64 (-2)) := by decide +kernel
/-- A distance of 64 bits is exact: no wrap through a signed division. -/
theorem ptrDiff_tile_wide : ptrDiffRun 0xFFFFFFFFFFFFFFFF 0 2 = some 0x7FFFFFFFFFFFFFFF := by decide +kernel
/-- A negative distance of 64 bits. -/
theorem ptrDiff_tile_wide_neg : ptrDiffRun 0 0xFFFFFFFFFFFFFFF0 16 = some (BitVec.ofInt 64 (-0xFFFFFFFFFFFFFFF)) := by
  decide +kernel

/-- What one instruction does in the dummy activation: `0` defined, `1`
undefined, `2` stuck. -/
def execKind (i : Mx.Instr) : Nat :=
  match exec [] dummyFL (fun _ => false) (dummyAct fun _ => 0) (fun _ => none) i with
  | .ok _ => 0
  | .wrong => 1
  | .stuck => 2

/-- A load from a slot the frame does not lay out is undefined. -/
theorem undeclared_slot_wrong : execKind (.mov .b64 ⟨0⟩ (.mem { base := .slot 7 })) = 1 := by decide +kernel
/-- The address of a symbol without an address is undefined. -/
theorem unaddressed_sym_wrong : execKind (.lea ⟨0⟩ { base := .sym { name := "g" } }) = 1 := by decide +kernel

/-- The terminator `trap` is selected as `trap`, with no instruction. -/
theorem sel_trap : selTerm [] false .trap 0 = ([], .trap) := rfl

end VerifiedCC.Backend.X64.SelectTests
