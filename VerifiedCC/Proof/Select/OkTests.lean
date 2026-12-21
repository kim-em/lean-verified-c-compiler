/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Bridge.Inv
import VerifiedCC.Proof.Select.Sound

/-!
# Regression tests of selection's checks on floating code and volatile accesses

Since #692's S3a, `FuncExtra.check` has no floating-point condition:
selection's simulation carries floating operations and floating values
where the ABI passes them (`Select.correct`). Lowered C at the flag off
has none yet (S3b admits them), so these hand-built CFGs are the tests
that `FuncExtra.check` takes them, and `ShapeExtra.check` (what
`checkLinearised` runs for x86-64) the units of the floating ones
(`flt_shape_accepted`). Each accepted floating function differs from an
integer one only in its floating part:

* `call_sse_accepted`: a call whose result is of class SSE (a `double`);
* `ret_nested_flt_accepted`: an `int` return whose value contains a
  floating operation nested inside an integer one;
* `flt_load_store_accepted`: a `double` copied by a load and a store;
* `flt_arg_accepted`: a call of `int g(double)` with a `double`
  argument (an SSE argument, INTEGER result);
* `flt_farith_accepted`: a floating addition in a block's body, with an
  `int` return;
* `flt_edge_accepted`: a `double` block parameter and edge argument, on
  a jump and on both edges of a branch, in a function with a `double`
  parameter and result; a branch edge passing a floating constant is
  refused, as any non-temporary branch argument is (`termExtra`);
* `flt_param_slot`: a `float` parameter fits a 4-byte slot, a `double`
  one does not (`paramOkB`);
* `mx_flt_sig_accepted`: at the `Mx` boundary, `Mx.Func.check` accepts a
  function with a `double` parameter, a `double` result, or both (`Mx`
  records their class, `Mx.Func.pflt` and `Mx.Func.rflt`); emission
  passes them in the SSE registers (#692's S2b2b): `unitChecks` accepts
  such a declaration (`mx_flt_decl_accepted`) and a call with a floating
  argument or result (`mx_flt_call_checks`, `mx_flt_callInd_checks`,
  `callArgsOk`), refusing a ninth SSE argument and an SSE one of a width
  no SSE type has, and `emit` itself accepts a unit defining such a
  function;
* `dyn_shape_refused`, `dyn_forms_refused`, `dyn_forms_not_progOk`: a
  function with a dynamic slot, its allocation or both, or any one
  dynamic form alone (`dynAlloc`, `alloca`, `ptrAddDyn`, `ptrDiffDyn`, a
  return with a nonempty `first`), is refused by selection's premise
  (milestone 9, until PR 5), and all but the pointer operations are not
  `Bridge.ProgOk` (until PR 4b);
* `ptrDiff_select_floor`: the inexact negative distance at the selection
  boundary, floor division (flat and selection's code) against x86's
  truncating signed division;
* `mx_flt_instr_accepted`: `long f(long)` with an integer `mov` in a
  second block passes `unitChecks` and `emit`, and so does every form of
  every floating instruction there instead (each format, operator,
  comparison, integer width and signedness), integer signatures
  throughout: emission has a sequence for each (`SCtx.instr`). The list
  has all 60 forms, each once; each emits its core (`coreOf`), and only
  the sign flips and same-format conversions emit no SSE instruction.

Ordinary regression tests: the compiler is outside the mutation scope
(docs/design/MUTATIONS.md).
-/

namespace VerifiedCC.Proof.Select.OkTests

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Select

/-- Selection's shape check refuses a `ret` with a nonempty `first`
(milestone 9's PR 1a: no producer makes one yet; `termExtra`), and
takes one with `first = []`. -/
example : termExtra (.ret none [0]) = false := rfl
example : termExtra (.ret none []) = true := rfl

def intSig : Sig := { params := [], ret := some .cint }
def dblSig : Sig := { params := [], ret := some (.flt .f64) }

def ret0 : Cfg.Term := .ret (some ⟨_, .const (s := true) (w := .b32) 0⟩)

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

/-- `double`, the declared type of a slot that holds one. -/
def dblQT : LeanCFrontend.Ast.QualType := .mk (.float .double) {} none

/-- A one-block function returning `int`, with one 8-byte slot of
declared type `ty`. -/
def fn1 (body : List Cfg.Inst) (term : Cfg.Term) (ty : LeanCFrontend.Ast.QualType := slotTy 8) : Cfg.Func :=
  { name := ⟨"f", false⟩, sig := intSig, slots := [{ id := 0, size := 8, align := 8, volatile := [], type := ty }], params := [],
    entry := 0, blocks := [(0, { params := [], body := body, term := term })] }

/-- `g()`, its result kept in temporary 0 of type `t`. -/
def callG (t : Sty) (sig : Sig) : Cfg.Inst := .op (.call (some ⟨t, ⟨0⟩⟩) (.direct ⟨"g", false⟩) sig [])

theorem call_sse_accepted :
    FuncExtra.check (fn1 [callG .cint intSig] ret0) = true ∧
    FuncExtra.check (fn1 [callG (.flt .f64) dblSig] ret0) = true := by decide

/-- `return 0 + !!1.0;` and `return 0 + !!1;` are both accepted. -/
theorem ret_nested_flt_accepted :
    FuncExtra.check (fn1 [] (.ret (some ⟨_, .bin .add (.const (s := true) (w := .b32) 0)
      (.lnot (.lnot (.const (s := true) (w := .b32) 1)))⟩))) = true ∧
    FuncExtra.check (fn1 [] (.ret (some ⟨_, .bin .add (.const (s := true) (w := .b32) 0)
      (.ftruth (.fconst (f := .f64) 0x3FF0000000000000))⟩))) = true := by decide

/-- `double d = *p; *p = d;` (slot 0) passes. -/
theorem flt_load_store_accepted :
    FuncExtra.check (fn1 [.op (.load (t := .flt .f64) ⟨0⟩ (.slot 0) 8 .plain),
      .op (.store (.slot 0) (.temp (t := .flt .f64) ⟨0⟩) 8)] ret0 dblQT) = true := by decide

/-- `double d = *p; g(d);` with `int g(double)` (slot 0). -/
def argBody : List Cfg.Inst :=
  [.op (.load (t := .flt .f64) ⟨0⟩ (.slot 0) 8 .plain),
   .op (.call (some ⟨.cint, ⟨1⟩⟩) (.direct ⟨"g", false⟩) { params := [.flt .f64], ret := some .cint }
     [⟨.flt .f64, .temp ⟨0⟩⟩])]

theorem flt_arg_accepted : FuncExtra.check (fn1 argBody ret0 dblQT) = true := by decide

/-- `d = 1.0 + 1.0;` in the body, `return 0;`. -/
def farithBody : List Cfg.Inst :=
  [.op (.farith (f := .f64) ⟨0⟩ .add (.fconst 0x3FF0000000000000) (.fconst 0x3FF0000000000000))]

theorem flt_farith_accepted : FuncExtra.check (fn1 farithBody ret0) = true := by decide

/-- `long`, the INTEGER-class type of the tests, and `double`. -/
abbrev L : Sty := .int .b64 true
abbrev D : Sty := .flt .f64

/-- The source type of a parameter of class `t`, and its alignment:
`long`, `double` and `float` for the tests' classes. -/
def srcOf : Sty → LeanCFrontend.Ast.QualType × Nat
  | .flt .f64 => (dblQT, 8)
  | .flt .f32 => (.mk (.float .float) {} none, 4)
  | _ => (.mk (.int .long) {} none, 8)

/-- `t f(t x) { return x; }`, `x` in slot 0 of `size` bytes, alignment
`al` and declared type `ty`, through a second block whose parameter of
type `t` the entry block's terminator `term` passes `x` (loaded into
temporary 0) to. -/
def edgeFnWith (t : Sty) (size : Nat) (term : Cfg.Term) (ty : LeanCFrontend.Ast.QualType) (al : Nat) : Cfg.Func :=
  { name := ⟨"f", false⟩, sig := { params := [t], ret := some t },
    slots := [{ id := 0, size := size, align := al, volatile := [], type := ty }], params := [(0, t)], entry := 0,
    blocks := [(0, { params := [], body := [.op (.load (t := t) ⟨0⟩ (.slot 0) (Mx.width t).bytes .plain)],
                     term := term }),
               (1, { params := [⟨t, ⟨1⟩⟩], body := [], term := .ret (some ⟨t, .temp ⟨1⟩⟩) })] }

/-- The jump to block 1 passing temporary 0. -/
def edgeFn (t : Sty) : Cfg.Func := edgeFnWith t 8 (.jump ⟨1, [⟨t, .temp ⟨0⟩⟩]⟩) (srcOf t).1 (srcOf t).2

/-- A branch both of whose edges go to block 1 passing `a`. -/
def branchFn (t : Sty) (a : Expr t) : Cfg.Func :=
  edgeFnWith t 8 (.branch (.const (s := true) (w := .b32) 1) ⟨1, [⟨t, a⟩]⟩ ⟨1, [⟨t, a⟩]⟩) (srcOf t).1 (srcOf t).2

/-- A `double` parameter, block parameter, edge argument and result pass,
on a jump and on a branch, as their `long` counterparts do; a branch
edge passing a constant, of either class, is refused. -/
theorem flt_edge_accepted :
    FuncExtra.check (edgeFn L) = true ∧ FuncExtra.check (edgeFn D) = true ∧
      FuncExtra.check (branchFn L (.temp ⟨0⟩)) = true ∧ FuncExtra.check (branchFn D (.temp ⟨0⟩)) = true ∧
      FuncExtra.check (branchFn L (.const 0)) = false ∧
      FuncExtra.check (branchFn D (.fconst 0x3FF0000000000000)) = false := by decide

/-- A parameter's slot holds its type's width: 4 bytes are enough for a
`float` and not for a `double` (the deliberately undersized slot, four
bytes of `char[4]`, aligned to 4). -/
theorem flt_param_slot :
    FuncExtra.check (edgeFnWith (.flt .f32) 4 (.jump ⟨1, [⟨.flt .f32, .temp ⟨0⟩⟩]⟩) (srcOf (.flt .f32)).1
      (srcOf (.flt .f32)).2) = true ∧
      FuncExtra.check (edgeFnWith D 4 (.jump ⟨1, [⟨D, .temp ⟨0⟩⟩]⟩) (.mk (.array (.mk (.int .char) {} none) (.fixed 4)) {} none) 4) = false := by
  decide

/-- A unit defining `f` alone. -/
def unitOf (f : Cfg.Func) : Cfg.Unit := { target := "x86_64", globals := [], decls := [], funcs := [f] }

/-- The units of the floating functions above pass the whole of
selection's premise check, `ShapeExtra.check`. -/
theorem flt_shape_accepted :
    ShapeExtra.check (unitOf (fn1 [callG (.flt .f64) dblSig] ret0)) = true ∧
      ShapeExtra.check (unitOf (fn1 [.op (.load (t := .flt .f64) ⟨0⟩ (.slot 0) 8 .plain),
        .op (.store (.slot 0) (.temp (t := .flt .f64) ⟨0⟩) 8)] ret0 dblQT)) = true ∧
      ShapeExtra.check (unitOf (fn1 argBody ret0 dblQT)) = true ∧
      ShapeExtra.check (unitOf (fn1 farithBody ret0)) = true ∧
      ShapeExtra.check (unitOf (branchFn D (.temp ⟨0⟩))) = true ∧
      ShapeExtra.check (unitOf (fn1 [] (.ret (some ⟨_, .bin .add (.const (s := true) (w := .b32) 0)
        (.ftruth (.fconst (f := .f64) 0x3FF0000000000000))⟩)))) = true ∧
      ShapeExtra.check (unitOf (edgeFn D)) = true := by decide

/-! ### Dynamic slots (milestone 9, interim)

Until selection lowers them (VLA.md's PR 5), its premise refuses every
dynamic form: a function allocating its declared 16-byte dynamic slot 1,
freeing it and returning 7 fails `ShapeExtra.check` (so
`Bridge.ProgOk.static` is never assumed of it), for its declaration
(`FuncExtra.dyns`) and for its `dynAlloc` (`instExtra`) alike; the same
function with a static slot instead passes. -/

def ret7 : Cfg.Term := .ret (some ⟨_, .const (s := true) (w := .b32) 7⟩)

def dynBody : List Cfg.Inst := [.dynAlloc 1 (.const 16), .free [1]]

def dynFn16 : Cfg.Func := { fn1 dynBody ret7 with dyns := [⟨1, true⟩] }

theorem dyn_shape_refused :
    ShapeExtra.check (unitOf dynFn16) = false ∧
      FuncExtra.check { dynFn16 with dyns := [] } = false ∧
      FuncExtra.check { fn1 [.free [1]] ret7 with dyns := [⟨1, true⟩] } = false ∧
      ShapeExtra.check (unitOf (fn1 [.alloc [0], .free [0]] ret7)) = true := by decide

/-- Each dynamic form alone, in an otherwise static function with no
dynamic declaration: a `dynAlloc`, an `alloca`, a `ptrAddDyn`, a
`ptrDiffDyn`, and a return with a nonempty `first`. -/
def dynAllocOnly : Cfg.Func := fn1 [.dynAlloc 1 (.const 16)] ret7
def allocaOnly : Cfg.Func := fn1 [.alloca ⟨1⟩ (.const 16)] ret7
def ptrAddDynOnly : Cfg.Func :=
  fn1 [.op (.ptrAddDyn ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) false (.const 4))] ret7
def ptrDiffDynOnly : Cfg.Func := fn1 [.op (.ptrDiffDyn ⟨1⟩ (.slot 0) (.slot 0) (.const 4))] ret7
def retFirstOnly : Cfg.Func := fn1 [] (.ret (some ⟨_, .const (s := true) (w := .b32) 7⟩) [0])

/-- Selection refuses each of them on its own (`instExtra`, `scaleOkB`,
`termExtra`). -/
theorem dyn_forms_refused :
    ShapeExtra.check (unitOf dynAllocOnly) = false ∧ ShapeExtra.check (unitOf allocaOnly) = false ∧
      ShapeExtra.check (unitOf ptrAddDynOnly) = false ∧ ShapeExtra.check (unitOf ptrDiffDynOnly) = false ∧
      ShapeExtra.check (unitOf retFirstOnly) = false := by decide

/-- A unit whose function has a dynamic form is not `Bridge.ProgOk`
(`ProgOk.static`). -/
theorem not_progOk {f : Cfg.Func} (h : ¬ Bridge.StaticFn f) : ¬ Bridge.ProgOk [unitOf f] :=
  fun hok => h (hok.static 0 f (by simp [Bridge.funcsOf, unitOf]))

/-- The bridge's premise excludes each allocation form on its own, the
nonempty-`first` return, and the declaration alone (`dynFn16` without
its `dynAlloc`), until milestone 9's PR 4b; it admits the dynamic
pointer operations (PR 4a), which selection still refuses. -/
theorem dyn_forms_not_progOk :
    ¬ Bridge.ProgOk [unitOf dynAllocOnly] ∧ ¬ Bridge.ProgOk [unitOf allocaOnly] ∧
      ¬ Bridge.ProgOk [unitOf retFirstOnly] ∧ ¬ Bridge.ProgOk [unitOf { fn1 [] ret7 with dyns := [⟨1, true⟩] }] ∧
      Bridge.StaticFn ptrAddDynOnly ∧ Bridge.StaticFn ptrDiffDynOnly := by
  refine ⟨not_progOk ?_, not_progOk ?_, not_progOk ?_, not_progOk ?_, ?_, ?_⟩ <;>
    simp [Bridge.StaticFn, Bridge.StaticInst, Bridge.StaticTerm, IR.Instr.isAtomic, dynAllocOnly, allocaOnly,
      ptrAddDynOnly, ptrDiffDynOnly, retFirstOnly, fn1, ret7]

/-- The selection boundary's inexact negative distance (docs/design/VLA.md
section 10, PR 4a): with `p = 0x1000`, `q = 0x1001` and stride 4 the
flat rule's floor division gives `-1`, and so does selection's `ptrDiff`
code (`Rules.ptrDiffCode`, by `ptrDiff_math`, for every positive stride
below `2^64`), while x86's signed division, which truncates, gives 0.
`Select.correct_units` quantifies over flat executions with no
block-side exactness, so selection must emit the floor division. The
same at the stride `2^64 - 1`. -/
theorem ptrDiff_select_floor :
    BitVec.ofInt 64 ((((0x1000 : BitVec 64).toNat : Int) - (0x1001 : BitVec 64).toNat) / 4) = -1 ∧
      ((0x1000 - 0x1001 : BitVec 64) ^^^ -(if (0x1000 : BitVec 64).ult 0x1001 then (1 : BitVec 64) else 0)).udiv
          (BitVec.ofNat 64 4) ^^^ -(if (0x1000 : BitVec 64).ult 0x1001 then (1 : BitVec 64) else 0) = -1 ∧
      (0x1000 - 0x1001 : BitVec 64).sdiv 4 = 0 ∧
      BitVec.ofInt 64 ((((0x1000 : BitVec 64).toNat : Int) - (0x1001 : BitVec 64).toNat) / (2 ^ 64 - 1)) = -1 ∧
      (0x1000 - 0x1001 : BitVec 64).sdiv (BitVec.ofNat 64 (2 ^ 64 - 1)) = 1 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  rw [← VerifiedCC.Backend.X64.Rules.ptrDiff_math _ _ 4 (by decide) (by decide)]; decide

/-! ### Atomic operations (interim, docs/design/ATOMICS.md)

Until PR A4 selection refuses each atomic operation (`scaleOkB`), and
until PR A2 the bridge's premise excludes it (`StaticInst`); a plain
load of the same object is accepted by both. -/

def aloadOnly : Cfg.Func := fn1 [.op (.aload (t := .cint) ⟨1⟩ (.slot 0) 4 .seqCst false)] ret7
def astoreOnly : Cfg.Func := fn1 [.op (.astore (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst)] ret7
def armwOnly : Cfg.Func := fn1 [.op (.armw .add ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .relaxed false)] ret7
def afenceOnly : Cfg.Func := fn1 [.op (.afence .seqCst)] ret7
def plainLoadOnly : Cfg.Func := fn1 [.op (.load (t := .cint) ⟨1⟩ (.slot 0) 4 .plain)] ret7

theorem atomic_refused :
    ShapeExtra.check (unitOf aloadOnly) = false ∧ ShapeExtra.check (unitOf astoreOnly) = false ∧
      ShapeExtra.check (unitOf armwOnly) = false ∧ ShapeExtra.check (unitOf afenceOnly) = false ∧
      ShapeExtra.check (unitOf plainLoadOnly) = true := by decide

theorem atomic_not_progOk :
    ¬ Bridge.ProgOk [unitOf aloadOnly] ∧ ¬ Bridge.ProgOk [unitOf astoreOnly] ∧
      ¬ Bridge.ProgOk [unitOf armwOnly] ∧ ¬ Bridge.ProgOk [unitOf afenceOnly] ∧
      Bridge.StaticFn plainLoadOnly := by
  refine ⟨not_progOk ?_, not_progOk ?_, not_progOk ?_, not_progOk ?_, ?_⟩ <;>
    simp [Bridge.StaticFn, Bridge.StaticInst, Bridge.StaticTerm, IR.Instr.isDyn, IR.Instr.isAtomic, aloadOnly,
      astoreOnly, armwOnly, afenceOnly, plainLoadOnly, fn1, ret7]

/-! ### Volatile accesses (volatile part (c))

Selection lowers a volatile access by its fixed rule (`Rules.vloadRule`,
`vstoreRule`), whose access is labelled with its event, so its premise
accepts one since c-1b-ii (before, `instExtra` refused them, as
`load`'s and `store`'s tile made no event). -/

theorem vol_accepted :
    FuncExtra.check (fn1 [.op (.vload (t := .cint) ⟨0⟩ (.slot 0) 4 .plain)] ret0) = true ∧
    FuncExtra.check (fn1 [.op (.vstore (.slot 0) (.const (s := true) (w := .b32) 1) 4)] ret0) = true ∧
    ShapeExtra.check (unitOf (fn1 [.op (.vload (t := .cint) ⟨0⟩ (.slot 0) 4 .plain)] ret0)) = true ∧
    ShapeExtra.check (unitOf (fn1 [.op (.vstore (.slot 0) (.const (s := true) (w := .b32) 1) 4)] ret0)) = true := by
  decide

/-- A volatile access's slots are checked: an undeclared slot (9) as a
load's address, a store's address, or a store's pointer value is
refused. -/
theorem vol_slot_refused :
    ShapeExtra.check (unitOf (fn1 [.op (.vload (t := .cint) ⟨0⟩ (.slot 9) 4 .plain)] ret0)) = false ∧
    ShapeExtra.check (unitOf (fn1 [.op (.vstore (.slot 9) (.const (s := true) (w := .b32) 1) 4)] ret0)) = false ∧
    ShapeExtra.check (unitOf (fn1 [.op (.vstore (.slot 0) (.slot 9) 8)] ret0)) = false := by
  decide

/-- `r f(p x) { return x; }` in `Mx`. -/
def mxId (p r : Sty) : Mx.Func :=
  { name := ⟨"f", false⟩, sig := { params := [p], ret := some r }, slots := [], params := [(.b64, ⟨0⟩)],
    entry := 0, blocks := [(0, { params := [], body := [], term := .ret (some (.b64, ⟨0⟩)) })] }

/-- A floating parameter alone, a floating result alone, or both, is
accepted by `Mx`. -/
theorem mx_flt_sig_accepted :
    (mxId L L).check = true ∧ (mxId D L).check = true ∧ (mxId L D).check = true ∧
      (mxId D D).check = true := by decide

/-- A unit declaring `r g(p)`, defining nothing. -/
def declUnit (p r : Sty) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [{ name := ⟨"g", false⟩, sig := { params := [p], ret := some r }, variadic := false }],
    funcs := [] }

/-- Since S2b2b (xmm emission) a floating parameter or result of a
declaration passes emission's checks, counted per class (`regsFit`). -/
theorem mx_flt_decl_accepted :
    unitChecks (declUnit L L) [] = true ∧ unitChecks (declUnit D L) [] = true ∧
      unitChecks (declUnit L D) [] = true ∧ unitChecks (declUnit D D) [] = true := by decide

/-- A unit defining `mxId L L`, whose body calls `g` with arguments
`args` and result `ret`, declaring `r g(p)`. -/
def callUnit (p r : Sty) (args : List Mx.Arg) (ret : Option (IR.Bits × Bool × Option Mx.VReg)) : Mx.Unit :=
  { target := "x86_64-linux", globals := [],
    decls := [{ name := ⟨"g", false⟩, sig := { params := [p], ret := some r }, variadic := false }],
    funcs := [{ mxId L L with
      blocks := [(0, { params := [], body := [.call ⟨"g", false⟩ args ret], term := .ret (some (.b64, ⟨0⟩)) })] }] }

/-- A direct call passes emission's checks when its arguments' and
result's widths and classes are its declaration's: an SSE argument for
a `double` parameter, an SSE result, taken or discarded, of a `double`
function, as the INTEGER call of `long g(long)`. An SSE argument or
result for a `long` declaration, or an INTEGER one for a `double`
declaration, is refused (`callDeclared`: the callee would read another
register). -/
theorem mx_flt_call_checks :
    unitChecks (callUnit L L [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, false, some ⟨0⟩))) [] = true ∧
      unitChecks (callUnit D L [⟨.b64, false, ⟨0⟩, true⟩] (some (.b64, false, some ⟨0⟩))) [] = true ∧
      unitChecks (callUnit L D [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, some ⟨0⟩))) [] = true ∧
      unitChecks (callUnit L D [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, none))) [] = true ∧
      unitChecks (callUnit L L [⟨.b64, false, ⟨0⟩, true⟩] (some (.b64, false, some ⟨0⟩))) [] = false ∧
      unitChecks (callUnit L L [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, some ⟨0⟩))) [] = false ∧
      unitChecks (callUnit L L [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, none))) [] = false ∧
      unitChecks (callUnit D L [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, false, some ⟨0⟩))) [] = false := by decide

/-- A unit defining `mxId L L` whose body calls the variadic `L g(D, ...)`
with arguments `args` and an INTEGER result. -/
def vaCallUnit (args : List Mx.Arg) : Mx.Unit :=
  { target := "x86_64-linux", globals := [],
    decls := [{ name := ⟨"g", false⟩, sig := { params := [D], ret := some L }, variadic := true }],
    funcs := [{ mxId L L with
      blocks := [(0, { params := [], body := [.call ⟨"g", false⟩ args (some (.b64, false, some ⟨0⟩))],
                       term := .ret (some (.b64, ⟨0⟩)) })] }] }

/-- A variadic declaration's named parameters are compared by width and
class too (`callDeclared`'s prefix check): an SSE argument for the named
`double` followed by an INTEGER tail passes, a same-width INTEGER
argument in the named position is refused. -/
theorem mx_flt_va_call_checks :
    unitChecks (vaCallUnit [⟨.b64, false, ⟨0⟩, true⟩, ⟨.b64, false, ⟨0⟩, false⟩]) [] = true ∧
      unitChecks (vaCallUnit [⟨.b64, false, ⟨0⟩, false⟩, ⟨.b64, false, ⟨0⟩, false⟩]) [] = false := by decide

/-- An SSE argument or result of a width no SSE type has (16 bits) is
refused by the call check itself (`callArgsOk`, `sseWidthOk`), whatever
the declaration. -/
theorem mx_flt_call_width :
    callArgsOk (.call ⟨"g", false⟩ [⟨.b16, false, ⟨0⟩, true⟩] (some (.b64, false, some ⟨0⟩))) = false ∧
      callArgsOk (.call ⟨"g", false⟩ [⟨.b64, false, ⟨0⟩, false⟩] (some (.b16, true, none))) = false ∧
      callArgsOk (.call ⟨"g", false⟩ [⟨.b64, false, ⟨0⟩, true⟩] (some (.b64, true, none))) = true := by decide

/-- `mxId L L` with an indirect call through register 0, in a second
block reached from the entry block. -/
def callIndUnit (args : List Mx.Arg) (ret : Option (IR.Bits × Bool × Option Mx.VReg)) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [],
    funcs := [{ mxId L L with
      blocks := [(0, { params := [], body := [], term := .jmp ⟨1, []⟩ }),
        (1, { params := [], body := [.callInd ⟨0⟩ args ret], term := .ret (some (.b64, ⟨0⟩)) })] }] }

/-- An indirect call in a later block passes with an SSE argument, an SSE
result taken, or an SSE result discarded, as does the INTEGER call; a
9th SSE argument is refused by `callArgsOk`'s count, and an 8-bit SSE
argument or a discarded 16-bit SSE result by its width check
(`sseWidthOk`; an indirect call has no declaration check). -/
theorem mx_flt_callInd_checks :
    unitChecks (callIndUnit [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, false, none))) [] = true ∧
      unitChecks (callIndUnit [⟨.b64, false, ⟨0⟩, true⟩] (some (.b64, false, none))) [] = true ∧
      unitChecks (callIndUnit [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, false, some ⟨0⟩))) [] = true ∧
      unitChecks (callIndUnit [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, some ⟨0⟩))) [] = true ∧
      unitChecks (callIndUnit [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, none))) [] = true ∧
      unitChecks (callIndUnit (List.replicate 8 ⟨.b64, false, ⟨0⟩, true⟩) none) [] = true ∧
      unitChecks (callIndUnit (List.replicate 9 ⟨.b64, false, ⟨0⟩, true⟩) none) [] = false ∧
      unitChecks (callIndUnit [⟨.b8, false, ⟨0⟩, true⟩] none) [] = false ∧
      unitChecks (callIndUnit [] (some (.b16, true, none))) [] = false := by decide

-- `emit` itself: SSE arguments and results are emitted.
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callIndUnit [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, false, none))) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callIndUnit [⟨.b64, false, ⟨0⟩, true⟩] (some (.b64, false, none))) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callIndUnit [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, none))) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callIndUnit (List.replicate 9 ⟨.b64, false, ⟨0⟩, true⟩) none) spillAll).toOption.isNone
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callUnit L L [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, false, none))) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callUnit D L [⟨.b64, false, ⟨0⟩, true⟩] (some (.b64, false, none))) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }
  (callUnit L D [⟨.b64, false, ⟨0⟩, false⟩] (some (.b64, true, none))) spillAll).toOption.isSome

/-- A function's classes are its signature's, in order (`double h(float,
int)` gives `[true, false]` and an SSE result). -/
theorem mx_flt_classes :
    ({ mxId L L with sig := { params := [.flt .f32, .cint], ret := some (.flt .f64) } } : Mx.Func).pflt = [true, false] ∧
      ({ mxId L L with sig := { params := [.flt .f32, .cint], ret := some (.flt .f64) } } : Mx.Func).rflt = true ∧
      (mxId L L).pflt = [false] ∧ (mxId L L).rflt = false := by decide

/-- A unit defining `mxId p r`. -/
def defUnit (p r : Sty) : Mx.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [mxId p r] }

#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit L L) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit D L) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit L D) spillAll).toOption.isSome
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (defUnit D D) spillAll).toOption.isSome

/-- `mxId L L` with the instruction `i` in a second block, reached from
the entry block: integer signatures throughout. -/
def instrUnit (i : Mx.Instr) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [],
    funcs := [{ mxId L L with
      blocks := [(0, { params := [], body := [], term := .jmp ⟨1, []⟩ }),
        (1, { params := [], body := [i], term := .ret (some (.b64, ⟨0⟩)) })] }] }

/-- Every form of every floating instruction. -/
def fltInstrs : List Mx.Instr :=
  let fs : List C.FFmt := [.f32, .f64]
  let ws : List IR.Bits := [.b8, .b16, .b32, .b64]
  let ss := [true, false]
  (fs.flatMap fun f => [IR.FBin.add, .sub, .mul, .div].map fun op => .fbin f op ⟨0⟩ ⟨0⟩ ⟨0⟩) ++
  (fs.map fun f => .fneg f ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => fs.map fun f' => .fcvt f f' ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => ws.flatMap fun w => ss.map fun s => .itof w s f ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => ws.flatMap fun w => ss.map fun s => .ftoi f w s ⟨0⟩ ⟨0⟩) ++
  (fs.flatMap fun f => [IR.Cmp.eq, .ne, .lt, .le, .gt, .ge].map fun op => .fsetcc f op ⟨0⟩ ⟨0⟩ ⟨0⟩) ++
  (fs.map fun f => .ftest f ⟨0⟩ ⟨0⟩)

theorem fltInstrs_length : fltInstrs.length = 60 := by decide

theorem fltInstrs_nodup : fltInstrs.Nodup := by decide

/-- The emitted directives of a unit (`spillAll`), and its SSE instructions. -/
def emittedDirs (u : Mx.Unit) : List Directive :=
  (emitUnit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } u spillAll).sections.flatMap
    fun s => s.dirs.map (·.directive)

/-- A legacy SSE instruction of the floating cores (F15). -/
def isSseDir : Directive → Bool
  | .instr (.avx .W64 .W128 op) =>
    match op with
    | .movIn .. | .movOut .. | .movq .. | .addss .. | .subss .. | .mulss .. | .divss .. | .addsd .. | .subsd ..
    | .mulsd .. | .divsd .. | .ucomiss .. | .ucomisd .. | .cvtss2sd .. | .cvtsd2ss .. | .cvtsi2ss ..
    | .cvtsi2sd .. | .cvttss2si .. | .cvttsd2si .. => true
    | _ => false
  | _ => false

/-- Any vector instruction. -/
def isAvxDir : Directive → Bool
  | .instr (.avx ..) => true
  | _ => false

/-- `emit` accepts the unit (`spillAll`). -/
def emitOk (u : Mx.Unit) : Bool :=
  (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } u spillAll).toOption.isSome

theorem mx_flt_instr_accepted :
    unitChecks (instrUnit (.mov .b64 ⟨0⟩ (.reg ⟨0⟩))) [] = true ∧
      fltInstrs.all (fun i => unitChecks (instrUnit i) []) = true := by decide

#guard emitOk (instrUnit (.mov .b64 ⟨0⟩ (.reg ⟨0⟩)))
#guard fltInstrs.all fun i => emitOk (instrUnit i)
-- Every vector instruction emitted is one of the legacy SSE forms above.
#guard fltInstrs.all fun i => (emittedDirs (instrUnit i)).all fun d => !isAvxDir d || isSseDir d
-- The binary64 identity conversion emits exactly a 64-bit copy, as `mov`.
#guard emittedDirs (instrUnit (.fcvt .f64 .f64 ⟨0⟩ ⟨0⟩)) == emittedDirs (instrUnit (.mov .b64 ⟨0⟩ (.reg ⟨0⟩)))

/-- The core of a floating instruction's sequence (`SCtx.instr`). -/
def coreOf : Mx.Instr → Code
  | .fbin f op .. => fbinCore f op
  | .fneg f .. => fnegCore f
  | .fcvt f f' .. => fcvtCore f f'
  | .itof w s f .. => itofCore w s f
  | .ftoi f w s .. => ftoiCore f w s
  | .fsetcc f op .. => fsetccCore f op
  | .ftest f .. => fsetccCore f .ne
  | _ => []

/-- `a` occurs in `b` as a contiguous run. -/
def infixOf (a b : List Directive) : Bool :=
  (List.range (b.length + 1)).any fun k => decide ((b.drop k).take a.length = a)

-- Every floating instruction emits its core, which is empty only for the
-- binary64 identity conversion.
#guard fltInstrs.all fun i =>
  (i == .fcvt .f64 .f64 ⟨0⟩ ⟨0⟩ || !(coreOf i).isEmpty) && infixOf (coreOf i) (emittedDirs (instrUnit i))
-- A sign flip and a same-format conversion use general registers only; every
-- other form emits SSE instructions.
#guard fltInstrs.all fun i =>
  match i with
  | .fneg .. => !(emittedDirs (instrUnit i)).any isSseDir
  | .fcvt f f' .. => if f == f' then !(emittedDirs (instrUnit i)).any isSseDir
      else (emittedDirs (instrUnit i)).any isSseDir
  | _ => (emittedDirs (instrUnit i)).any isSseDir

end VerifiedCC.Proof.Select.OkTests
