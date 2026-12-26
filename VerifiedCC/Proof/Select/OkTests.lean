/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Ok
import VerifiedCC.Proof.Select.Sim
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Bridge.Inv
import VerifiedCC.C.VolChecks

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
* `bf_accepted`, `bf_static`: a bit-field load, store or initialisation
  alone is accepted by selection's premise (`scaleOkB`, since BF-2,
  docs/design/BITFIELDS.md) and by the bridge's (`StaticInst`); one
  whose layout is outside selection's guard (`Rules.BfSel`: a zero
  width, or more than 8 bytes) is refused;
* `ptrDiff_select_floor`: the inexact negative distance, the selected
  static `ptrDiff` code run on `Mx` and the flat `ptrDiffDyn` both
  rounding down (`-1`), against x86's truncating signed division (`0`);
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
  { name := ⟨"f", false⟩, sig := intSig, slots := [{ id := 0, size := 8, align := 8, type := ty }], params := [],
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
    slots := [{ id := 0, size := size, align := al, type := ty }], params := [(0, t)], entry := 0,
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

def dynBody : List Cfg.Inst := [.dynAlloc 1 (.const 16) [.const 16], .free [1]]

def dynFn16 : Cfg.Func := { fn1 dynBody ret7 with dyns := [{ id := 1 }] }

theorem dyn_shape_refused :
    ShapeExtra.check (unitOf dynFn16) = false ∧
      FuncExtra.check { dynFn16 with dyns := [] } = false ∧
      FuncExtra.check { fn1 [.free [1]] ret7 with dyns := [{ id := 1 }] } = false ∧
      ShapeExtra.check (unitOf (fn1 [.alloc [0], .free [0]] ret7)) = true := by decide

/-- Each dynamic form alone, in an otherwise static function with no
dynamic declaration: a `dynAlloc`, an `alloca`, a `ptrAddDyn`, a
`ptrDiffDyn`, and a return with a nonempty `first`. -/
def dynAllocOnly : Cfg.Func := fn1 [.dynAlloc 1 (.const 16) [.const 16]] ret7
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
      ¬ Bridge.ProgOk [unitOf retFirstOnly] ∧ ¬ Bridge.ProgOk [unitOf { fn1 [] ret7 with dyns := [{ id := 1 }] }] ∧
      Bridge.StaticFn ptrAddDynOnly ∧ Bridge.StaticFn ptrDiffDynOnly := by
  refine ⟨not_progOk ?_, not_progOk ?_, not_progOk ?_, not_progOk ?_, ?_, ?_⟩ <;>
    simp [Bridge.StaticFn, Bridge.StaticInst, Bridge.StaticTerm, IR.Instr.isAtomic, IR.Instr.isVaArg, IR.Instr.isVa, dynAllocOnly, allocaOnly,
      ptrAddDynOnly, ptrDiffDynOnly, retFirstOnly, fn1, ret7]

/-! ### The selection boundary's inexact negative distance

docs/design/VLA.md section 10, PR 4a: `p = 0x1000`, `q = 0x1001`, stride
4. The flat `ptrDiffDyn` rounds down (`-1`); `Select.correct_units`
quantifies over flat executions with no block-side exactness, so the
selected code must compute the same. Until PR 5 selection has no
`ptrDiffDyn` tile, so the fixture runs the static `ptrDiff` tile at
scale 4 (`Rules.ptrDiffCode`), which PR 5's dynamic tile extends; the
stride `2^64 - 1` (where signed division sees `-1 / -1 = 1`) waits for
that tile. -/

def selFn : Mx.Func :=
  { name := ⟨"f", false⟩, sig := intSig, slots := [], params := [], entry := 0, blocks := [] }

def selFL : Bridge.FlatLayout :=
  { symAddr := fun _ => none, frame := fun _ => none, stackLo := 0x10000, top := 0x20000, vols := [] }

/-- Registers with temporaries 1 and 2 holding `p` and `q`. -/
def selRegs (p q : BitVec 64) : Mx.Regs := fun r =>
  if r = tempReg (⟨1⟩ : Temp .ptr) then p else if r = tempReg (⟨2⟩ : Temp .ptr) then q else 0

def selAct (p q : BitVec 64) : Mx.Act :=
  { unit := 0, fn := selFn, base := 0x20000, frame := { size := 16, outArea := 0, slotOff := fun _ => none }, outSP := 0x20000,
    regs := selRegs p q, heap := [], sp := 0x20000 - 16 }

/-- The selected code of `t3 := (t1 - t2) / 4` (`selInstr`), run on the
`Mx` machine; its result read from `t3`'s register. -/
def selDiff (p q : BitVec 64) : Option (BitVec 64) :=
  match Mx.execs [] selFL (fun _ => false) (selAct p q) (fun _ => some 0)
      (selInstr [] (vaFn none) (.ptrDiff ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) 4) 10).1 with
  | .ok (ρ, _) => some (ρ (tempReg (⟨3⟩ : Temp .offset)))
  | _ => none

/-- The flat `t3 := (t1 - t2) / t4` (`ptrDiffDyn`), with `t4 = 4`. -/
def flatDiff (p q : BitVec 64) : Option (BitVec 64) :=
  let fa : Cfg.FAct := ⟨0, fn1 [] ret7, { size := 16, outArea := 0, slotOff := fun _ => none }, 0x20000, 0x20000,
    ((FTemps.zero.set (⟨1⟩ : Temp .ptr) p).set (⟨2⟩ : Temp .ptr) q).set (⟨4⟩ : Temp .size) 4, [], 0x20000 - 16, [], 0⟩
  (fa.instr selFL (fun _ => false) (fun _ => false) (fun _ => some 0)
    (.ptrDiffDyn ⟨3⟩ (.temp ⟨1⟩) (.temp ⟨2⟩) (.temp ⟨4⟩))).map fun r => r.1.get (⟨3⟩ : Temp .offset)

/-- The selected code and the flat rule agree at `-1`, where x86's
truncating signed division would give 0. -/
theorem ptrDiff_select_floor :
    selDiff 0x1000 0x1001 = some (-1) ∧ flatDiff 0x1000 0x1001 = some (-1) ∧
      (0x1000 - 0x1001 : BitVec 64).sdiv 4 = 0 := by
  refine ⟨by decide +kernel, by decide, by decide⟩

/-! ### Atomic operations (docs/design/ATOMICS.md, PR A4)

Selection accepts each atomic operation since PR A4 (`scaleOkB`), but
for a bitwise read-modify-write, which it accepts since PR A4d only where
its destination is write-only (`wonlyB`). The bridge's premise accepts it
(`StaticInst`), as it accepts a plain load of the same object: since PR
A2; A5-1c-ii refused the atomic accesses there in the interim, and
A5-1c-iii-a lifted that refusal once the flat machine matched their hit
of a volatile bit (`Cfg.FStep.atomVol`). -/

def aloadOnly : Cfg.Func := fn1 [.op (.aload (t := .cint) ⟨1⟩ (.slot 0) 4 .seqCst .char)] ret7
def astoreOnly : Cfg.Func := fn1 [.op (.astore (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst)] ret7
def armwOnly : Cfg.Func := fn1 [.op (.armw .add ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .relaxed .char)] ret7
def afenceOnly : Cfg.Func := fn1 [.op (.afence .seqCst)] ret7
def plainLoadOnly : Cfg.Func := fn1 [.op (.load (t := .cint) ⟨1⟩ (.slot 0) 4 .plain)] ret7
def xchgOnly : Cfg.Func := fn1 [.op (.armw .xchg ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain)] ret7
def subOnly : Cfg.Func := fn1 [.op (.armw .sub ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .acqRel .plain)] ret7
def acquireOnly : Cfg.Func := fn1 [.op (.afence .acquire)] ret7

/-- The bitwise read-modify-writes with the old value discarded (a
write-only destination, `wonlyB`): accepted since PR A4d, as `alock`
(docs/design/ATOMICS.md, section 4). -/
def andOnly : Cfg.Func := fn1 [.op (.armw .and ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain)] ret7
def orOnly : Cfg.Func := fn1 [.op (.armw .or ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain)] ret7
def xorOnly : Cfg.Func := fn1 [.op (.armw .xor ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .relaxed .plain)] ret7

/-- The same read-modify-writes with the old value used (returned), and
an add so used, the control. -/
def retOld : Cfg.Term := .ret (some ⟨.cint, .temp ⟨1⟩⟩)
def rmwUsed (op : ARmwOp) : Cfg.Func :=
  fn1 [.op (.armw op ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain)] retOld

/-- Since PR A4 selection accepts each atomic operation it selects: the
load, the store, the exchange, the add and sub, and every fence. -/
theorem atomic_accepted :
    ShapeExtra.check (unitOf aloadOnly) = true ∧ ShapeExtra.check (unitOf astoreOnly) = true ∧
      ShapeExtra.check (unitOf armwOnly) = true ∧ ShapeExtra.check (unitOf afenceOnly) = true ∧
      ShapeExtra.check (unitOf xchgOnly) = true ∧ ShapeExtra.check (unitOf subOnly) = true ∧
      ShapeExtra.check (unitOf acquireOnly) = true ∧ ShapeExtra.check (unitOf plainLoadOnly) = true := by decide

/-- The bitwise read-modify-writes whose destination is write-only (the
`*Only` functions) are accepted; those returning the old value
(`rmwUsed`) are refused (selected as `aloop`, `bitwise_rmw_code`, whose
volatile hit is ledger 233's); an add returning it is accepted. -/
theorem bitwise_rmw_discarded :
    ShapeExtra.check (unitOf andOnly) = true ∧ ShapeExtra.check (unitOf orOnly) = true ∧
      ShapeExtra.check (unitOf xorOnly) = true ∧ ShapeExtra.check (unitOf (rmwUsed .and)) = false ∧
      ShapeExtra.check (unitOf (rmwUsed .or)) = false ∧ ShapeExtra.check (unitOf (rmwUsed .xor)) = false ∧
      ShapeExtra.check (unitOf (rmwUsed .add)) = true := by decide

/-- In a function, selection gives a bitwise read-modify-write `alock`
where its destination is write-only (the discarded `orOnly`), and the
`cmpxchg` loop `aloop`, into the destination's register, where it is not
(`rmwUsed`, whose old value is returned), at each bitwise operation;
`ShapeExtra` still refuses the latter (`bitwise_rmw_discarded`): a
volatile hit of the loop is ledger 233's (docs/design/ATOMICS.md, A7). -/
theorem bitwise_rmw_code :
    (selInstr [] orOnly (.armw .or (t := .cint) ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain) 0).1 =
        [.mov .b64 (tmpReg 0) (.imm 1), .alock .or .b32 { base := .slot 0 } (tmpReg 0)] ∧
      (selInstr [] (rmwUsed .or) (.armw .or (t := .cint) ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain) 0).1 =
        [.mov .b64 (tmpReg 0) (.imm 1), .aloop .or .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 } (tmpReg 0)] ∧
      (selInstr [] (rmwUsed .and) (.armw .and (t := .cint) ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain) 0).1 =
        [.mov .b64 (tmpReg 0) (.imm 1), .aloop .and .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 } (tmpReg 0)] ∧
      (selInstr [] (rmwUsed .xor) (.armw .xor (t := .cint) ⟨1⟩ (.slot 0) (.const (s := true) (w := .b32) 1) 4 .seqCst .plain) 0).1 =
        [.mov .b64 (tmpReg 0) (.imm 1), .aloop .xor .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 } (tmpReg 0)] := by
  decide +kernel

/-- Every fence order is accepted; only `seq_cst` has code. -/
theorem fences_accepted (o : LeanCFrontend.Ast.MemOrder) :
    ShapeExtra.check (unitOf (fn1 [.op (.afence o)] ret7)) = true ∧
      (selInstr [] (vaFn none) (.afence o) 0).1 = (if o = .seqCst then [.afence] else []) := by
  cases o <;> decide

/-- The atomic instructions' signatures: their own fixed ones, at their
types. -/
theorem atomic_sigs :
    Rules.sigOf (Instr.aload (t := .cint) ⟨1⟩ (.slot 0) 4 .seqCst .plain) = Rules.OpSig.fixed (.aload .cint) ∧
      Rules.sigOf (Instr.aload (t := .ptr) ⟨1⟩ (.slot 0) 8 .seqCst .plain) = Rules.OpSig.fixed (.aload .ptr) ∧
      Rules.sigOf (Instr.astore (t := .int .b8 false) (.slot 0) (.temp ⟨2⟩) 1 .seqCst) = Rules.OpSig.fixed (.astore (.int .b8 false)) ∧
      Rules.sigOf (Instr.armw .xchg (t := .ptr) ⟨1⟩ (.slot 0) (.temp ⟨2⟩) 8 .seqCst .plain) = Rules.OpSig.fixed (.armw .ptr) ∧
      Rules.sigOf (Instr.armw .add (t := .int .b16 true) ⟨1⟩ (.slot 0) (.temp ⟨2⟩) 2 .seqCst .plain) =
        Rules.OpSig.fixed (.armw (.int .b16 true)) ∧
      Rules.sigOf (Instr.afence .relaxed) = Rules.OpSig.fixed .afence := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The selected code: a weaker fence has none, a `seq_cst` one is
`afence`; a load into the destination's register; a read-modify-write's
operand in a register (a scratch register where it must be
materialised), then `axchg` or `axadd` (`sub` set for a sub), or for a
bitwise one `alock`, with no destination (`vaFn none` has no blocks, so
`wonlyB` holds of every destination there; in a populated function see
`bitwise_rmw_code`); a store
keeps its order; the access is at the type's width. -/
theorem atomic_code :
    (selInstr [] (vaFn none) (.afence .acquire) 0).1 = [] ∧ (selInstr [] (vaFn none) (.afence .release) 0).1 = [] ∧
      (selInstr [] (vaFn none) (.afence .seqCst) 0).1 = [.afence] ∧
      (selInstr [] (vaFn none) (.aload (t := .cint) ⟨1⟩ (.slot 0) 4 .seqCst .plain) 0).1 =
        [.aload .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 }] ∧
      (selInstr [] (vaFn none) (.armw .sub (t := .cint) ⟨1⟩ (.slot 0) (.temp ⟨2⟩) 4 .seqCst .plain) 0).1 =
        [.axadd true .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 } (tempReg (t := .cint) ⟨2⟩)] ∧
      (selInstr [] (vaFn none) (.armw .xchg (t := .cint) ⟨1⟩ (.slot 0) (.const 7) 4 .seqCst .plain) 0).1 =
        [.mov .b64 (tmpReg 0) (.imm 7), .axchg .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 } (tmpReg 0)] ∧
      (selInstr [] (vaFn none) (.astore (t := .cint) (.slot 0) (.temp ⟨2⟩) 4 .release) 0).1 =
        [.astore .b32 .release { base := .slot 0 } (tempReg (t := .cint) ⟨2⟩)] ∧
      (selInstr [] (vaFn none) (.armw .and (t := .cint) ⟨1⟩ (.slot 0) (.temp ⟨2⟩) 4 .seqCst .plain) 0).1 =
        [.alock .and .b32 { base := .slot 0 } (tempReg (t := .cint) ⟨2⟩)] ∧
      (selInstr [] (vaFn none) (.armw .xor (t := .int .b8 false) ⟨1⟩ (.slot 0) (.const 3) 1 .relaxed .plain) 0).1 =
        [.mov .b64 (tmpReg 0) (.imm 3), .alock .xor .b8 { base := .slot 0 } (tmpReg 0)] ∧
      (selInstr [] (vaFn none) (.armw .add (t := .cint) ⟨1⟩ (.slot 0) (.temp ⟨2⟩) 4 .relaxed .plain) 0).1 =
        [.axadd false .b32 (tempReg (t := .cint) ⟨1⟩) { base := .slot 0 } (tempReg (t := .cint) ⟨2⟩)] ∧
      (selInstr [] (vaFn none) (.astore (t := .cint) (.slot 0) (.temp ⟨2⟩) 4 .seqCst) 0).1 =
        [.astore .b32 .seqCst { base := .slot 0 } (tempReg (t := .cint) ⟨2⟩)] ∧
      (selInstr [] (vaFn none) (.armw .xchg (t := .ptr) ⟨1⟩ (.slot 0) (.temp ⟨2⟩) 8 .seqCst .plain) 0).1 =
        [.axchg .b64 (tempReg (t := .ptr) ⟨1⟩) { base := .slot 0 } (tempReg (t := .ptr) ⟨2⟩)] ∧
      (selInstr [] (vaFn none) (.aload (t := .int .b8 false) ⟨1⟩ (.slot 0) 1 .acquire .plain) 0).1 =
        [.aload .b8 (tempReg (t := .int .b8 false) ⟨1⟩) { base := .slot 0 }] ∧
      (selInstr [] (vaFn none) (.astore (t := .int .b16 true) (.slot 0) (.temp ⟨2⟩) 2 .relaxed) 0).1 =
        [.astore .b16 .relaxed { base := .slot 0 } (tempReg (t := .int .b16 true) ⟨2⟩)] := by
  decide +kernel

/-- Both operands materialised, from scratch index 3: the address into
`tmpReg 3`, the value into `tmpReg 4`, and the next free index is 5. -/
theorem atomic_code_scratch :
    selInstr [] (vaFn none) (.astore (t := .cint) .null (.const 9) 4 .seqCst) 3 =
      ([.mov .b64 (tmpReg 3) (.imm 0), .mov .b64 (tmpReg 4) (.imm 9),
        .astore .b32 .seqCst { base := .reg (tmpReg 3) } (tmpReg 4)], 5) := by
  decide +kernel

/-- A weak fence is skipped: the code before the next flat step is the
next instruction's, an exchange's operand materialisation. -/
theorem stut_weak_fence :
    stut [] false (vaFn none) 0 [.op (.afence .acquire),
      .op (.armw .xchg (t := .cint) ⟨1⟩ (.slot 0) (.const 7) 4 .seqCst .plain)] .trap =
      [.mov .b64 (tmpReg 0) (.imm 7)] := by
  decide +kernel

/-- The signal fence is accepted at every order, is atomic
(`isAtomic`), and has no code, leaving the temporary counter
(docs/design/ATOMICS.md, section 2). -/
theorem asfence_accepted (o : LeanCFrontend.Ast.MemOrder) :
    ShapeExtra.check (unitOf (fn1 [.op (.asfence o)] ret7)) = true ∧ (Instr.asfence o).isAtomic = true ∧
      selInstr [] (vaFn none) (.asfence o) 3 = ([], 3) ∧ Rules.sigOf (Instr.asfence o) = Rules.OpSig.fixed .afence ∧
      ¬ Rules.ScaleLegal (.asfence o) := by
  cases o <;> exact ⟨by decide, rfl, rfl, rfl, fun h => h⟩

theorem atomic_static :
    Bridge.StaticFn aloadOnly ∧ Bridge.StaticFn astoreOnly ∧ Bridge.StaticFn armwOnly ∧
      Bridge.StaticFn afenceOnly ∧ Bridge.StaticFn plainLoadOnly := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Bridge.StaticFn, Bridge.StaticInst, Bridge.StaticTerm, aloadOnly, astoreOnly, armwOnly, afenceOnly,
      plainLoadOnly, fn1, ret7]

/-! ### Bit-field accesses (docs/design/BITFIELDS.md, BF-2)

Selection accepts each bit-field access whose layout it lowers
(`scaleOkB`, `Rules.BfSel`); the bridge's premise accepts both
(`StaticInst`), whose flat rules read and write the bytes that hold the
field. -/

/-- `unsigned f : 3` at bits 4 to 6 of the first byte of the slot. -/
def bfU3 : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 3, false⟩

def bfloadOnly : Cfg.Func := fn1 [.op (.bfload (w := .b32) (s := true) ⟨1⟩ (.slot 0) bfU3 4)] ret7
def bfstoreOnly : Cfg.Func := fn1 [.op (.bfstore (.slot 0) (.const (s := true) (w := .b32) 1) bfU3 4 false)] ret7
def bfinitOnly : Cfg.Func := fn1 [.op (.bfstore (.slot 0) (.const (s := true) (w := .b32) 1) bfU3 4 true)] ret7

/-- A zero width, and a 64-bit field from bit 4 (9 bytes): outside the
guard; and a 64-bit field from bit 0, its 8 bytes the guard's bound. -/
def bfZero : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 4, 4, 0, false⟩
def bfNine : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 8, 4, 64, false⟩
def bfEight : LeanCFrontend.Ast.BitFieldLayout := ⟨0, 8, 0, 64, false⟩

/-- The load, store and initialisation of `bf`, each alone. -/
def bfLoadOf (bf : LeanCFrontend.Ast.BitFieldLayout) : Cfg.Func :=
  fn1 [.op (.bfload (w := .b64) (s := true) ⟨1⟩ (.slot 0) bf 8)] ret7
def bfStoreOf (bf : LeanCFrontend.Ast.BitFieldLayout) (ini : Bool) : Cfg.Func :=
  fn1 [.op (.bfstore (.slot 0) (.const (s := true) (w := .b64) 1) bf 8 ini)] ret7

/-- The three forms of `bf` pass the check, or each fails it. -/
def bfAll (bf : LeanCFrontend.Ast.BitFieldLayout) (b : Bool) : Bool :=
  [bfLoadOf bf, bfStoreOf bf false, bfStoreOf bf true].all fun f => ShapeExtra.check (unitOf f) == b

theorem bf_accepted :
    ShapeExtra.check (unitOf bfloadOnly) = true ∧ ShapeExtra.check (unitOf bfstoreOnly) = true ∧
      ShapeExtra.check (unitOf bfinitOnly) = true ∧ bfAll bfEight true = true ∧
      bfAll bfZero false = true ∧ bfAll bfNine false = true := by decide

theorem bf_static : Bridge.StaticFn bfloadOnly ∧ Bridge.StaticFn bfstoreOnly ∧ Bridge.StaticFn bfinitOnly := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Bridge.StaticFn, Bridge.StaticInst, Bridge.StaticTerm, bfloadOnly, bfstoreOnly, bfinitOnly, fn1, ret7]

/-! ### The varargs builtins (varargs PR 1b-ii)

Selection lowers `vaStart` and `vaEnd` by their fixed rules
(`Rules.vaStartRule`, `vaEndRule`; `Mx/SelectTests.lean` shows the code),
so its premise accepts both, as it accepts a plain load through the same
pointer (`plainLoadOnly`); the bridge's premise accepts all three
(`StaticInst` refuses only the dynamic allocations). -/

def vaStartOnly : Cfg.Func := fn1 [.op (.vaStart (.slot 0))] ret7
def vaEndOnly : Cfg.Func := fn1 [.op (.vaEnd (.slot 0))] ret7

theorem va_accepted :
    ShapeExtra.check (unitOf vaStartOnly) = true ∧ ShapeExtra.check (unitOf vaEndOnly) = true ∧
      ShapeExtra.check (unitOf plainLoadOnly) = true := by decide

theorem va_static :
    Bridge.StaticFn vaStartOnly ∧ Bridge.StaticFn vaEndOnly ∧ Bridge.StaticFn plainLoadOnly := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Bridge.StaticFn, Bridge.StaticInst, Bridge.StaticTerm, IR.Instr.isVaArg,
      vaStartOnly, vaEndOnly, plainLoadOnly, fn1, ret7]

/-- `va_arg` (varargs PR 2-ii): selection lowers it by its fixed rule
(`Rules.vaArgRule`), so its premise accepts it too. -/
def vaArgOnly : Cfg.Func := fn1 [.op (.vaArg (t := .cint) ⟨1⟩ (.slot 0) false)] ret7

theorem vaArg_accepted : ShapeExtra.check (unitOf vaArgOnly) = true := by decide

/-- `va_copy` (varargs PR 3): selection lowers it by its fixed rule
(`Rules.vaCopyRule`), so its premise accepts it too. -/
def vaCopyOnly : Cfg.Func :=
  { fn1 [.op (.vaCopy (.slot 0) (.slot 1))] ret7 with
    slots := [{ id := 0, size := 8, align := 8, type := slotTy 8 },
      { id := 1, size := 8, align := 8, type := slotTy 8 }] }

theorem vaCopy_accepted : ShapeExtra.check (unitOf vaCopyOnly) = true := by decide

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

/-! ### The outgoing area's call facts -/

/-- A call of `g` with `n` arguments of type `t` (each `e`), no result. -/
def callN (g : SymRef) (n : Nat) (t : Sty) (e : Expr t) : Cfg.Inst :=
  .op (.call none (.direct g) { params := List.replicate n t, ret := none } (List.replicate n ⟨t, e⟩))

def one32 : Expr .cint := .const (s := true) (w := .b32) 1

/-- The function's call facts (`Cfg.Func.callsOut`) and the selected
function's outgoing area (`outAreaOf`, `frameOf`'s `outArea`) for a sole
call: to an internal-linkage helper or to the function itself, with six
`int` arguments (no area) and seven (the area: the seventh goes on the
stack), or seven `double`s (counted too); to an external-linkage
function of the same unit, with none; and through a pointer, with
none. -/
def outCases : List (Cfg.Func × Bool) :=
  [(fn1 [callN ⟨"h", true⟩ 6 .cint one32] ret7, false), (fn1 [callN ⟨"h", true⟩ 7 .cint one32] ret7, true),
   (fn1 [callN ⟨"f", false⟩ 6 .cint one32] ret7, false), (fn1 [callN ⟨"f", false⟩ 7 .cint one32] ret7, true),
   (fn1 [callN ⟨"h", true⟩ 7 (.flt .f64) (.fconst (f := .f64) 0)] ret7, true),
   (fn1 [callN ⟨"g", false⟩ 0 .cint one32] ret7, true),
   (fn1 [.op (.call none (.indirect (.temp ⟨5⟩)) { params := [], ret := none } [])] ret7, true)]

theorem out_call_facts : outCases.all (fun (f, c) => f.callsOut == c) = true := by decide

-- The selected functions' areas (`selFunc` does not reduce in the kernel).
#guard outCases.all fun (f, c) => outAreaOf (selFunc [] false f) == Bridge.outAreaFor c

theorem out_call_facts_nontrivial : outCases.map (fun p => Bridge.outAreaFor p.2) = [0, 128, 0, 128, 128, 128, 128] := by
  decide

end VerifiedCC.Proof.Select.OkTests
