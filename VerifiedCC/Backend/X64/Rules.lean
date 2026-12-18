/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Live
import VerifiedCC.IR.Cfg.Flat
import VerifiedCC.Proof.Select.Exec

/-!
# Instruction selection from proved rules: the framework

docs/design/SSA.md, section 6. A **rule** (`Rule`) is a pattern over the
IR (`Pat`), an optional side condition on the match, the `Mx` code it
produces from the match and its holes' operands, and four proofs: that the
code refines the matched expression or instruction against `Mx`'s
semantics (`RuleSound`), that an instruction rule's code is never empty
(`code_ne_nil`), that the code names only the slots and symbols of the
match (`RefsOk`), and that each register it writes is written once and
read only after it is written (`Rule.ScratchSsa`). A rule's code is
straight-line (`Mx.Straight`: no call).

The baseline rules (`Backend/X64/Rules/Baseline.lean`) are today's tiles,
one per typed signature of the IR (`TSig`); calls, the lifetime
instructions and the terminators are lowered by **fixed rules**
(`FixedRule`), outside the table. `Sigs.all` lists every signature,
`sigs_complete` (`Backend/X64/RulesTests.lean`) checks that every IR node
has one, and `coverage` and `fixed_coverage` check that each has a
baseline rule.

**Two bindings.** A match (`Match`) is syntactic: what the pattern's holes
bound in the IR (`Bound`: the subexpressions, the address holes' IR
pointers, the temporaries, the constants) and the matched nodes'
metadata (`MetaV`: a symbol, a slot, a copy's length, an access's
alignment, a scale). The operands (`Operands`) are what tiling each hole
returned (`Oper`), of the tiler's shape (`Shaped`).

**Hole kinds** (`Pat.expr`, `Pat.reg`, `Pat.addr`, `Pat.temp`, `Pat.const`): `?e` a
subexpression tiled on its own (an immediate or a register operand);
`?r` a subexpression tiled and put in a register (`toReg`), so that the
register move of a constant child comes right after the child's code, as
today's tiles have it, rather than after every hole; `?a` an address
(three cases: a symbol or a slot as the base itself, any other pointer
in a register); `?x` a temporary (its register); `?c` a
constant (its bit pattern as an immediate).

The register discipline (`ScratchOK`) is a property of the code's shape:
for every match, every scratch index `k` and every operands of the
tiler's shape, the code returns `k' ≥ k`, writes only the destination
(by its last instruction) and the scratch registers `tmpReg j` for
`k ≤ j < k'`, each once, reads each scratch register only after writing
it and no register other than the holes' operands otherwise, and returns
an immediate, a hole's operand or a scratch register it wrote.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR VerifiedCC.Bridge

namespace Mx

/-- Not a call: the instructions a rule's code may contain. -/
def Instr.straight : Instr → Bool
  | .call .. | .callInd .. => false
  | _ => true

/-- Straight-line `Mx` instructions: no `call` or `callInd` (a call
suspends the frame; it is a fixed rule's, not a rule's, code). -/
abbrev Straight := { i : Instr // i.straight = true }

/-- The symbols an address names. -/
def Addr.refSyms (a : Addr) : List SymRef :=
  match a.base with
  | .sym g => [g]
  | _ => []

def Opnd.refSyms : Opnd → List SymRef
  | .mem a => a.refSyms
  | _ => []

/-- The symbols a straight-line instruction names (its addresses). -/
def Instr.refSyms : Instr → List SymRef
  | .mov _ _ src | .movx _ _ _ src => src.refSyms
  | .store _ a src => a.refSyms ++ src.refSyms
  | .lea _ a => a.refSyms
  | .alu _ _ _ _ b | .shift _ _ _ _ b | .setcc _ _ _ _ b => b.refSyms
  | .call f _ _ => [f]
  | _ => []

end Mx

/-! ### Registers, tiles and operands

Selection's register naming and the tile type, shared by the rules and
the tiler (`Backend/X64/Select.lean`). -/

namespace Select

/-- A code for each integer and pointer type (`Temp`s of different types
are different temporaries). -/
def styCode : Sty → Nat
  | .int .b8 s => cond s 1 0
  | .int .b16 s => cond s 3 2
  | .int .b32 s => cond s 5 4
  | .int .b64 s => cond s 7 6
  | .ptr | .flt _ => 8

/-- The register number of temporary `i` of type `t`. Integer and pointer
temporaries take the multiples of 3, scratch registers the numbers 1
modulo 3 (`tmpReg`), and the arguments and floating temporaries share
the numbers 2 modulo 3, alternately (`paramReg`). So a function with no
floating temporary keeps the numbers of its temporaries and scratch
registers; only the argument registers' numbers double (`6 i + 2`). The
spill area of `spillAll`, which reserves a slot for every number up to
the highest one used, grows only when an argument register has the
highest number (a function with many parameters and few temporaries: six
unused parameters take it from 18 slots to 33). The pipeline runs the
register allocator (`Regalloc.unit`) before emission. It renames the
registers, so this numbering does not reach the frames. -/
def tempId : Sty → Nat → Nat
  | .int w s, i => 3 * (9 * i + styCode (.int w s))
  | .ptr, i => 3 * (9 * i + 8)
  | .flt .f32, i => 12 * i + 5
  | .flt .f64, i => 12 * i + 11

/-- A temporary's register number is a multiple of 3 (an integer or a
pointer) or 5 modulo 6 (a floating one). -/
theorem tempId_mod (t : Sty) (i : Nat) : tempId t i % 3 = 0 ∨ tempId t i % 6 = 5 := by
  rcases t with ⟨w, s⟩ | _ | f
  · left; simp only [tempId]; omega
  · left; simp only [tempId]; omega
  · right; cases f <;> simp only [tempId] <;> omega

/-- The register of temporary `x` of type `t`. -/
def tempReg {t : Sty} (x : Temp t) : Mx.VReg := ⟨tempId t x.idx⟩

/-- The `k`-th scratch register of a tile. -/
def tmpReg (k : Nat) : Mx.VReg := ⟨3 * k + 1⟩

/-- The register of the `i`-th argument. -/
def paramReg (i : Nat) : Mx.VReg := ⟨6 * i + 2⟩

/-- Code, its result operand, and the next free scratch index. -/
abbrev Tile := List Mx.Instr × Mx.Opnd × Nat

/-- Put a tile's result in a register (an immediate is moved into the
next scratch register). -/
def toReg : Tile → List Mx.Instr × Mx.VReg × Nat
  | (is, .reg r, k) => (is, r, k)
  | (is, o, k) => (is ++ [.mov .b64 (tmpReg k) o], tmpReg k, k + 1)

/-- The condition code of a comparison at a signedness. -/
def cmpCond (s : Bool) : Cmp → Mx.Cond
  | .eq => .e
  | .ne => .ne
  | .lt => if s then .l else .b
  | .le => if s then .le else .be
  | .gt => if s then .g else .a
  | .ge => if s then .ge else .ae

/-- The ALU operation of an integer operator; `none` for division and
remainder, which have their own tile. -/
def aluOf : IntBin → Option Mx.Alu
  | .add => some .add
  | .sub => some .sub
  | .mul => some .imul
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .div | .rem => none

/-- The signedness of a scalar type's values (pointers: unsigned). -/
def stySigned : Sty → Bool
  | .int _ s => s
  | .ptr | .flt _ => false

/-- Values of temporaries, at their type's width. -/
abbrev TempVals := (t : Sty) → Temp t → BitVec (Mx.width t).n

/-- The temporaries' registers hold `θ` in their low bits. -/
def RegsHold (θ : TempVals) (ρ : Mx.Regs) : Prop := ∀ t (x : Temp t), Mx.low (Mx.width t) (ρ (tempReg x)) = θ t x

/-- A tile's result: an immediate, a temporary's register, or a scratch
register below `k'`. -/
def ResOK (k' : Nat) : Mx.Opnd → Prop
  | .imm _ => True
  | .reg r => (∃ t, ∃ x : Temp t, r = tempReg x) ∨ ∃ j < k', r = tmpReg j
  | .mem _ => False

/-- The value of a register or immediate operand. -/
def opVal (ρ : Mx.Regs) : Mx.Opnd → BitVec 64
  | .reg r => ρ r
  | .imm v => v
  | .mem _ => 0

/-- A flat value of type `t` at `Mx`'s width of `t`. -/
def toW : {t : Sty} → BitVec t.width → BitVec (Mx.width t).n
  | .int _ _, v => v
  | .ptr, v => v
  | .flt .f32, v => v
  | .flt .f64, v => v

/-- `Mx`'s width of `t` as the flat value's: the inverse of `toW`. -/
def ofW : {t : Sty} → BitVec (Mx.width t).n → BitVec t.width
  | .int _ _, v => v
  | .ptr, v => v
  | .flt .f32, v => v
  | .flt .f64, v => v

@[simp] theorem ofW_toW : {t : Sty} → (v : BitVec t.width) → ofW (toW v) = v
  | .int _ _, _ | .ptr, _ | .flt .f32, _ | .flt .f64, _ => rfl

@[simp] theorem toW_ofW : {t : Sty} → (v : BitVec (Mx.width t).n) → toW (ofW v) = v
  | .int _ _, _ | .ptr, _ | .flt .f32, _ | .flt .f64, _ => rfl

/-- Lane C's temporaries as `flatVal`'s. -/
def ofFTemps (env : FTemps) : TempVals := fun _ x => toW (env.get x)

/-- A flat activation and an `Mx` activation agree on what tiles read:
the same unit, frame base and frame layout, and the registers holding the
flat temporaries. -/
structure ActRel (fa : Cfg.FAct) (a : Mx.Act) : Prop where
  unit : a.unit = fa.unit
  base : a.base = fa.base
  frame : a.frame = fa.fl
  regs : RegsHold (ofFTemps fa.temps) a.regs

/-! ### No floating point (the floats slice)

Selection lowers the floating operations (the table's floating rules,
`Rules/Baseline.lean`), correctly; emission does not take their `Mx`
instructions yet, nor the ABI of floating values at calls and returns
(docs/design/FLOATS.md, section 16, step 6). Until it does, the pipeline
keeps floating point out of the functions it selects (`funcFltFree`): no
floating type in their signatures, parameters, block parameters, call
signatures, edge arguments or returned values, and no floating operation
in their code. (A temporary of a floating type that only moves between
memory and temporaries selects at its width; the types that cross a call
or a return are the ones the ABI passes in other registers.) -/

/-- No floating operation. -/
def exprFltFree : {t : Sty} → Expr t → Bool
  | _, .temp _ => true
  | _, .const _ | _, .sym _ | _, .slot _ | _, .null => true
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => exprFltFree a && exprFltFree b
  | _, .un _ a | _, .lnot a | _, .conv a => exprFltFree a
  | _, .fconst _ | _, .fneg _ | _, .fcmp .. | _, .ftruth _ | _, .itof _ | _, .ftoi _ => false

def aexprFltFree (e : AExpr) : Bool := !e.1.isFlt && exprFltFree e.2

def calleeFltFree : Callee → Bool
  | .direct _ => true
  | .indirect p => exprFltFree p

def sigFltFree (sig : Sig) : Bool := sig.params.all (!·.isFlt) && sig.ret.all (!·.isFlt)

/-- An instruction with no floating operation, and a call with no
floating type in its signature (so none in its arguments or destination,
which `Instr.sigOk` makes the signature's). -/
def instrFltFree : IR.Instr → Bool
  | .set _ e | .load _ e _ _ => exprFltFree e
  | .store p v _ | .init p v _ => exprFltFree p && exprFltFree v
  | .ptrAdd _ p k _ _ => exprFltFree p && exprFltFree k
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ => exprFltFree p && exprFltFree q
  | .ptrToInt _ p | .ptrTruth _ p => exprFltFree p
  | .intToPtr _ e => exprFltFree e
  | .call _ f sig args => calleeFltFree f && sigFltFree sig && args.all (exprFltFree ·.2)
  | .farith .. | .fconv .. => false

def instFltFree : Cfg.Inst → Bool
  | .op i => instrFltFree i
  | .alloc _ | .free _ => true

def edgeFltFree (e : Cfg.Edge) : Bool := e.args.all aexprFltFree

def termFltFree : Cfg.Term → Bool
  | .jump e => edgeFltFree e
  | .branch c t f => exprFltFree c && edgeFltFree t && edgeFltFree f
  | .ret v => v.all aexprFltFree
  | .trap => true

/-- A function with no floating operation, and no floating type in its
signature, parameters, block parameters, call signatures, edge arguments
or returned values (a floating load or store is allowed). -/
def funcFltFree (f : Cfg.Func) : Bool :=
  sigFltFree f.sig && f.params.all (!·.2.isFlt) &&
    f.blocks.all fun lb => lb.2.params.all (!·.1.isFlt) && lb.2.body.all instFltFree && termFltFree lb.2.term

end Select

namespace Rules

open Select

/-! ### Patterns and matches -/

/-- A pattern: holes, and the constructors of `Expr` and of the
straight-line `IR.Instr`s, each with the types of its signature. The
metadata of a matched node (a symbol, a slot, a length, an alignment, a
scale) is always bound (`MetaV`), never fixed by the pattern, so a rule
covers a signature only if it lowers every instance. -/
inductive Pat where
  /-- `?e`: any subexpression, tiled on its own. -/
  | expr
  /-- `?r`: any subexpression, tiled and put in a register. -/
  | reg
  /-- `?a`: a pointer expression as an address (a symbol or a slot as the
  base itself, otherwise in a register). -/
  | addr
  /-- `?x`: a temporary of type `t`. -/
  | temp (t : Sty)
  /-- `?c`: a constant of type `.int w s`. -/
  | const (w : Bits) (s : Bool)
  | bin (w : Bits) (s : Bool) (op : IntBin) (a b : Pat)
  | shift (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) (op : Shift) (a n : Pat)
  | un (w : Bits) (s : Bool) (op : IntUn) (a : Pat)
  | cmp (w : Bits) (s : Bool) (op : Cmp) (a b : Pat)
  | lnot (w : Bits) (s : Bool) (a : Pat)
  | conv (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) (a : Pat)
  /-- `.sym g`, binding the `SymRef`. -/
  | sym
  /-- `.slot s`, binding the slot. -/
  | slot
  | null
  /-- A floating constant, binding its bits (as a number). -/
  | fconst (f : C.FFmt)
  | fneg (f : C.FFmt) (a : Pat)
  | fcmp (f : C.FFmt) (op : Cmp) (a b : Pat)
  | ftruth (f : C.FFmt) (a : Pat)
  | itof (w : Bits) (s : Bool) (f : C.FFmt) (a : Pat)
  | ftoi (f : C.FFmt) (w : Bits) (s : Bool) (a : Pat)
  | set (t : Sty) (e : Pat)
  /-- A load of type `t`, binding its alignment. -/
  | load (t : Sty) (p : Pat)
  | store (t : Sty) (p v : Pat)
  | init (t : Sty) (p v : Pat)
  /-- Binding the scale and the member-access size. -/
  | ptrAdd (p n : Pat)
  | ptrCmp (op : Cmp) (p q : Pat)
  /-- Binding the scale. -/
  | ptrDiff (p q : Pat)
  | ptrToInt (w : Bits) (s : Bool) (p : Pat)
  | intToPtr (w : Bits) (s : Bool) (e : Pat)
  | ptrTruth (p : Pat)
  /-- Binding the length. -/
  | copy (d s : Pat)
  | farith (f : C.FFmt) (op : FBin) (a b : Pat)
  | fconv (f f' : C.FFmt) (a : Pat)
  deriving DecidableEq, Repr

/-- An instruction pattern. -/
def Pat.isInstr : Pat → Bool
  | .set .. | .load .. | .store .. | .init .. | .ptrAdd .. | .ptrCmp .. | .ptrDiff .. | .ptrToInt ..
  | .intToPtr .. | .ptrTruth .. | .copy .. | .farith .. | .fconv .. => true
  | _ => false

/-- A hole that matches any expression of type `t` (`?a` only a pointer). -/
def Pat.anyAt : Pat → Sty → Bool
  | .expr, _ | .reg, _ => true
  | .addr, .ptr => true
  | _, _ => false

/-- The number of constructors (holes count one): optional rules are
tried largest first. -/
def Pat.size : Pat → Nat
  | .bin _ _ _ a b | .shift _ _ _ _ _ a b | .cmp _ _ _ a b | .fcmp _ _ a b | .farith _ _ a b => a.size + b.size + 1
  | .un _ _ _ a | .lnot _ _ a | .conv _ _ _ _ a | .fneg _ a | .ftruth _ a | .itof _ _ _ a | .ftoi _ _ _ a
  | .fconv _ _ a => a.size + 1
  | .set _ a | .load _ a | .ptrToInt _ _ a | .intToPtr _ _ a | .ptrTruth a => a.size + 1
  | .store _ a b | .init _ a b | .ptrAdd a b | .ptrCmp _ a b | .ptrDiff a b | .copy a b => a.size + b.size + 1
  | _ => 1

/-- What a hole bound. -/
inductive Bound where
  /-- A subexpression (`reg`: a `?r` hole, else `?e`). -/
  | expr (t : Sty) (e : Expr t) (reg : Bool)
  /-- An address hole's IR pointer. -/
  | addr (p : Expr .ptr)
  | temp (t : Sty) (x : Temp t)
  | const (w : Bits) (s : Bool) (v : BitVec w.n)

/-- A matched node's metadata. -/
inductive MetaV where
  | sym (g : SymRef)
  | slot (s : SlotId)
  | nat (n : Nat)
  | whole (w : Option Nat)

/-- The kinds of metadata. -/
inductive MetaK where
  | sym | slot | nat | whole
  deriving DecidableEq, Repr

def MetaV.kind : MetaV → MetaK
  | .sym _ => .sym
  | .slot _ => .slot
  | .nat _ => .nat
  | .whole _ => .whole

/-- A match: the holes' bindings in pattern order, and the metadata of
the matched nodes (outermost first). -/
structure Match where
  holes : List Bound
  metas : List MetaV

instance : Append Match := ⟨fun m m' => ⟨m.holes ++ m'.holes, m.metas ++ m'.metas⟩⟩

@[simp] theorem Match.append_holes (m m' : Match) : (m ++ m').holes = m.holes ++ m'.holes := rfl
@[simp] theorem Match.append_metas (m m' : Match) : (m ++ m').metas = m.metas ++ m'.metas := rfl

/-- The kind of hole a binding is for. -/
def Bound.kind : Bound → Pat
  | .expr _ _ false => .expr
  | .expr _ _ true => .reg
  | .addr _ => .addr
  | .temp t _ => .temp t
  | .const w s _ => .const w s

/-- The size of a binding's expression, for termination. -/
noncomputable def Bound.size : Bound → Nat
  | .expr _ e _ => sizeOf e
  | .addr p => sizeOf p
  | _ => 0

/-- The slots a binding names directly as an address operand: an address
hole bound to a slot address. -/
def Bound.slots : Bound → List SlotId
  | .addr (.slot s) => [s]
  | _ => []

/-- The symbols a binding names directly as an address operand. -/
def Bound.syms : Bound → List SymRef
  | .addr (.sym g) => [g]
  | _ => []

def MetaV.slots : MetaV → List SlotId
  | .slot s => [s]
  | _ => []

def MetaV.syms : MetaV → List SymRef
  | .sym g => [g]
  | _ => []

/-- The slots a match names: its slot metadata, and its address holes'
slot addresses. -/
def Match.slots (m : Match) : List SlotId := m.metas.flatMap MetaV.slots ++ m.holes.flatMap Bound.slots

/-- The symbols a match names. -/
def Match.syms (m : Match) : List SymRef := m.metas.flatMap MetaV.syms ++ m.holes.flatMap Bound.syms

/-- Two matches in sequence. -/
def both (x y : Option Match) : Option Match := x.bind fun m₁ => y.map (m₁ ++ ·)

/-- A match, after the matched node's own metadata. -/
def withMeta (ms : List MetaV) (x : Option Match) : Option Match := x.map (⟨[], ms⟩ ++ ·)

/-- Match a pattern against an expression of type `t`. -/
def Pat.matchAt : Pat → (t : Sty) → Expr t → Option Match
  | .expr, t, e => some ⟨[.expr t e false], []⟩
  | .reg, t, e => some ⟨[.expr t e true], []⟩
  | .addr, .ptr, p => some ⟨[.addr p], []⟩
  | .temp t', t, .temp x => if t = t' then some ⟨[.temp t x], []⟩ else none
  | .const w' s', _, @Expr.const w s v => if w = w' ∧ s = s' then some ⟨[.const w s v], []⟩ else none
  | .bin w' s' op' pa pb, _, @Expr.bin w s op a b =>
      if w = w' ∧ s = s' ∧ op = op' then
        both (pa.matchAt _ a) (pb.matchAt _ b)
      else none
  | .shift w₁ s₁ w₂ s₂ op' pa pn, _, @Expr.shift w w' s s' op a n =>
      if w = w₁ ∧ s = s₁ ∧ w' = w₂ ∧ s' = s₂ ∧ op = op' then
        both (pa.matchAt _ a) (pn.matchAt _ n)
      else none
  | .un w' s' op' pa, _, @Expr.un w s op a =>
      if w = w' ∧ s = s' ∧ op = op' then pa.matchAt _ a else none
  | .cmp w' s' op' pa pb, _, @Expr.cmp w s op a b =>
      if w = w' ∧ s = s' ∧ op = op' then
        both (pa.matchAt _ a) (pb.matchAt _ b)
      else none
  | .lnot w' s' pa, _, @Expr.lnot w s a => if w = w' ∧ s = s' then pa.matchAt _ a else none
  | .conv w₁ s₁ w₂ s₂ pa, _, @Expr.conv w w' s s' a =>
      if w = w₁ ∧ s = s₁ ∧ w' = w₂ ∧ s' = s₂ then pa.matchAt _ a else none
  | .sym, _, .sym g => some ⟨[], [.sym g]⟩
  | .slot, _, .slot s => some ⟨[], [.slot s]⟩
  | .null, _, .null => some ⟨[], []⟩
  | .fconst f', _, @Expr.fconst f b => if f = f' then some ⟨[], [.nat b.toNat]⟩ else none
  | .fneg f' pa, _, @Expr.fneg f a => if f = f' then pa.matchAt _ a else none
  | .fcmp f' op' pa pb, _, @Expr.fcmp f op a b =>
      if f = f' ∧ op = op' then both (pa.matchAt _ a) (pb.matchAt _ b) else none
  | .ftruth f' pa, _, @Expr.ftruth f a => if f = f' then pa.matchAt _ a else none
  | .itof w' s' f' pa, _, @Expr.itof w s f a => if w = w' ∧ s = s' ∧ f = f' then pa.matchAt _ a else none
  | .ftoi f' w' s' pa, _, @Expr.ftoi f w s a => if f = f' ∧ w = w' ∧ s = s' then pa.matchAt _ a else none
  | _, _, _ => none

/-- Match a pattern against an expression. -/
def Pat.matchE (p : Pat) {t : Sty} (ex : Expr t) : Option Match := p.matchAt t ex

/-- Match a pattern against an instruction. -/
def Pat.matchI : Pat → IR.Instr → Option Match
  | .set t' pe, @IR.Instr.set t _ e => if t = t' then pe.matchE e else none
  | .load t' pp, @IR.Instr.load t _ p al _ => if t = t' then withMeta [.nat al] (pp.matchE p) else none
  | .store t' pp pv, @IR.Instr.store t p v al =>
      if t = t' then withMeta [.nat al] (both (pp.matchE p) (pv.matchE v)) else none
  | .init t' pp pv, @IR.Instr.init t p v al =>
      if t = t' then withMeta [.nat al] (both (pp.matchE p) (pv.matchE v)) else none
  | .ptrAdd pp pn, .ptrAdd _ p n scale whole => withMeta [.nat scale, .whole whole] (both (pp.matchE p) (pn.matchE n))
  | .ptrCmp op' pp pq, .ptrCmp _ op p q => if op = op' then both (pp.matchE p) (pq.matchE q) else none
  | .ptrDiff pp pq, .ptrDiff _ p q scale => withMeta [.nat scale] (both (pp.matchE p) (pq.matchE q))
  | .ptrToInt w' s' pp, @IR.Instr.ptrToInt w s _ p => if w = w' ∧ s = s' then pp.matchE p else none
  | .intToPtr w' s' pe, @IR.Instr.intToPtr w s _ e => if w = w' ∧ s = s' then pe.matchE e else none
  | .ptrTruth pp, .ptrTruth _ p => pp.matchE p
  | .copy pd ps, .copy d s n => withMeta [.nat n] (both (pd.matchE d) (ps.matchE s))
  | .farith f' op' pa pb, @IR.Instr.farith f _ op a b =>
      if f = f' ∧ op = op' then both (pa.matchE a) (pb.matchE b) else none
  | .fconv f₁ f₂ pa, @IR.Instr.fconv f f' _ a => if f = f₁ ∧ f' = f₂ then pa.matchE a else none
  | _, _ => none

/-- A top-level match: a pattern that is itself an `?e`, `?r` or `?a` hole
would bind the whole expression, not a strict subterm, so it matches
nothing (the tiler is well-founded on the expression's size). -/
def Pat.matchTop (p : Pat) {t : Sty} (ex : Expr t) : Option Match :=
  if p.anyAt t then none else p.matchE ex

/-! ### Operands, destinations and results -/

/-- What tiling a hole returned: an operand (`?e`, `?r`, `?x`, `?c`) or a
memory address (`?a`). -/
inductive Oper where
  | opnd (o : Mx.Opnd)
  | addr (a : Mx.Addr)
  deriving DecidableEq, Repr

/-- The holes' operands, in pattern order. -/
abbrev Operands := List Oper

/-- The registers an operand reads. -/
def Oper.vregs : Oper → List Mx.VReg
  | .opnd o => o.vregs
  | .addr a => a.vregs

/-- The `i`-th operand as a register or immediate operand. -/
def Operands.opnd (os : Operands) (i : Nat) : Mx.Opnd :=
  match os[i]? with
  | some (.opnd o) => o
  | _ => .imm 0

/-- The `i`-th operand's register (a `?r` hole's). -/
def Operands.reg (os : Operands) (i : Nat) : Mx.VReg :=
  match os.opnd i with
  | .reg r => r
  | _ => ⟨0⟩

/-- The `i`-th operand as an address (a `?a` hole's). -/
def Operands.addr (os : Operands) (i : Nat) : Mx.Addr :=
  match os[i]? with
  | some (.addr a) => a
  | _ => { base := .reg ⟨0⟩ }

/-- The `i`-th metadata field as a number. -/
def Match.nat (m : Match) (i : Nat) : Nat :=
  match m.metas[i]? with
  | some (.nat n) => n
  | _ => 0

/-- The `i`-th metadata field as a symbol. -/
def Match.sym (m : Match) (i : Nat) : SymRef :=
  match m.metas[i]? with
  | some (.sym g) => g
  | _ => { name := "" }

/-- The `i`-th metadata field as a slot. -/
def Match.slot (m : Match) (i : Nat) : SlotId :=
  match m.metas[i]? with
  | some (.slot s) => s
  | _ => 0

/-- An instruction rule's destination: the register of the temporary it
defines (`reg`), or none for an expression rule and an effect-only
instruction (`store`, `init`, `copy`). -/
inductive Dest where
  | none
  | reg (r : Mx.VReg)
  deriving DecidableEq, Repr

/-- The destination's register. -/
def Dest.r : Dest → Mx.VReg
  | .reg r => r
  | .none => ⟨0⟩

/-- A rule's result: an expression rule's operand, an instruction rule's
write to its destination, or none (an effect-only rule). -/
inductive Out where
  | opnd (o : Mx.Opnd)
  | dest (r : Mx.VReg)
  | none
  deriving DecidableEq, Repr

/-- An expression rule's result operand. -/
def Out.toOpnd : Out → Mx.Opnd
  | .opnd o => o
  | _ => .imm 0

/-- The temporary an instruction defines. -/
def instrDst : IR.Instr → Option ATemp
  | .set (t := t) x _ => some ⟨t, x⟩
  | .load (t := t) x _ _ _ => some ⟨t, x⟩
  | .ptrAdd x .. => some ⟨.ptr, x⟩
  | .ptrCmp x .. => some ⟨.cint, x⟩
  | .ptrDiff x .. => some ⟨.offset, x⟩
  | .ptrToInt (w := w) (s := s) x _ => some ⟨.int w s, x⟩
  | .intToPtr x _ => some ⟨.ptr, x⟩
  | .ptrTruth x _ => some ⟨.cint, x⟩
  | .farith (f := f) x .. => some ⟨.flt f, x⟩
  | .fconv (f' := f') x _ => some ⟨.flt f', x⟩
  | .store .. | .init .. | .copy .. | .call .. => none

/-- The destination the tiler gives an instruction's rule. -/
def destOf (i : IR.Instr) : Dest :=
  match instrDst i with
  | some ⟨_, x⟩ => .reg (tempReg x)
  | none => .none

/-- A pattern of an instruction that defines a temporary. -/
def Pat.defines : Pat → Bool
  | .set .. | .load .. | .ptrAdd .. | .ptrCmp .. | .ptrDiff .. | .ptrToInt .. | .intToPtr .. | .ptrTruth ..
  | .farith .. | .fconv .. => true
  | _ => false

/-- The destinations the tiler gives a rule of pattern `p`: a temporary's
register for an instruction that defines one, none otherwise. -/
def DestFor (p : Pat) (d : Dest) : Prop :=
  if p.defines then ∃ t, ∃ x : Temp t, d = .reg (tempReg x) else d = .none

/-- Two lists related elementwise. -/
def Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

/-! ### The tiler's shape

`Shaped m k os` is what the tiler produces for the holes of `m`, tiled
from scratch index `k`, whether or not the source evaluates. -/

/-- An address hole's operand: a symbol or a slot base exactly when the IR
pointer is that symbol or slot address, otherwise a register outside the
scratch range from `k`. -/
def AddrShaped (k : Nat) (p : Expr .ptr) (ad : Mx.Addr) : Prop :=
  match p with
  | .sym g => ad = { base := .sym g }
  | .slot s => ad = { base := .slot s }
  | _ => ∃ r, ad = { base := .reg r } ∧ ResOK k (.reg r)

/-- One hole's operand, of the tiler's shape. -/
def HoleShaped (k : Nat) : Bound → Oper → Prop
  | .expr _ _ false, .opnd o => ResOK k o
  | .expr _ _ true, .opnd o => ∃ r, o = .reg r ∧ ResOK k (.reg r)
  | .addr p, .addr ad => AddrShaped k p ad
  | .temp _ x, .opnd o => o = .reg (tempReg x)
  | .const _ _ v, .opnd o => o = .imm (v.setWidth 64)
  | _, _ => False

/-- The operands the tiler gives the holes of `m` tiled from `k`. -/
def Shaped (m : Match) (k : Nat) (os : Operands) : Prop := Forall2 (HoleShaped k) m.holes os

/-! ### The register discipline -/

/-- A scratch register in `[k, k')`. -/
def InScratch (k k' : Nat) (r : Mx.VReg) : Prop := ∃ j, k ≤ j ∧ j < k' ∧ r = tmpReg j

/-- Every write is a scratch register in `[k, k')`, or the destination by
the last instruction. -/
def WritesOK (k k' : Nat) (d : Dest) : List Mx.Instr → Prop
  | [] => True
  | [i] => ∀ r ∈ i.defs, InScratch k k' r ∨ d = .reg r
  | i :: is => (∀ r ∈ i.defs, InScratch k k' r) ∧ WritesOK k k' d is

/-- Every register read is one of `H` (the holes' operands' registers),
or written by an earlier instruction of the code. -/
def ReadsOK : List Mx.VReg → List Mx.Instr → Prop
  | _, [] => True
  | H, i :: is => (∀ r ∈ i.uses, r ∈ H) ∧ ReadsOK (i.defs ++ H) is

/-- The result: an immediate, a hole's operand or a scratch register the
code writes (an expression rule); the destination, written (a value
instruction rule); none, with no destination (an effect-only rule). -/
def OutOK (k k' : Nat) (os : Operands) (d : Dest) (is : List Mx.Instr) : Out → Prop
  | .opnd (.imm _) => True
  | .opnd (.reg r) => .opnd (.reg r) ∈ os ∨ (InScratch k k' r ∧ r ∈ is.flatMap Mx.Instr.defs)
  | .opnd (.mem _) => False
  | .dest r => d = .reg r ∧ r ∈ is.flatMap Mx.Instr.defs
  | .none => d = .none

/-- The register discipline of one instance of a rule's code. -/
structure ScratchOK (k k' : Nat) (os : Operands) (d : Dest) (is : List Mx.Instr) (out : Out) : Prop where
  le : k ≤ k'
  writes : WritesOK k k' d is
  once : (is.flatMap Mx.Instr.defs).Nodup
  reads : ReadsOK (os.flatMap Oper.vregs) is
  out : OutOK k k' os d is out

/-- The kinds of holes and metadata a pattern binds, in order. -/
def Pat.holeKinds : Pat → List Pat
  | .expr => [.expr]
  | .reg => [.reg]
  | .addr => [.addr]
  | .temp t => [.temp t]
  | .const w s => [.const w s]
  | .bin _ _ _ a b | .shift _ _ _ _ _ a b | .cmp _ _ _ a b | .fcmp _ _ a b | .farith _ _ a b =>
      a.holeKinds ++ b.holeKinds
  | .un _ _ _ a | .lnot _ _ a | .conv _ _ _ _ a | .fneg _ a | .ftruth _ a | .itof _ _ _ a | .ftoi _ _ _ a
  | .fconv _ _ a => a.holeKinds
  | .set _ a | .load _ a | .ptrToInt _ _ a | .intToPtr _ _ a | .ptrTruth a => a.holeKinds
  | .store _ a b | .init _ a b | .ptrAdd a b | .ptrCmp _ a b | .ptrDiff a b | .copy a b =>
      a.holeKinds ++ b.holeKinds
  | .sym | .slot | .null | .fconst _ => []

/-- The kinds of metadata a pattern binds, outermost first. -/
def Pat.metaKinds : Pat → List MetaK
  | .bin _ _ _ a b | .shift _ _ _ _ _ a b | .cmp _ _ _ a b | .fcmp _ _ a b | .farith _ _ a b =>
      a.metaKinds ++ b.metaKinds
  | .un _ _ _ a | .lnot _ _ a | .conv _ _ _ _ a | .fneg _ a | .ftruth _ a | .itof _ _ _ a | .ftoi _ _ _ a
  | .fconv _ _ a => a.metaKinds
  | .set _ a | .ptrToInt _ _ a | .intToPtr _ _ a | .ptrTruth a => a.metaKinds
  | .load _ a => .nat :: a.metaKinds
  | .store _ a b | .init _ a b => .nat :: (a.metaKinds ++ b.metaKinds)
  | .ptrAdd a b => .nat :: .whole :: (a.metaKinds ++ b.metaKinds)
  | .ptrDiff a b | .copy a b => .nat :: (a.metaKinds ++ b.metaKinds)
  | .ptrCmp _ a b => a.metaKinds ++ b.metaKinds
  | .sym => [.sym]
  | .slot => [.slot]
  | .fconst _ => [.nat]
  | _ => []

/-- A match has the holes and metadata of the pattern, in order (every
match of the pattern does: `matchE_binds`, `matchI_binds`). -/
def Pat.Binds (p : Pat) (m : Match) : Prop :=
  m.holes.map Bound.kind = p.holeKinds ∧ m.metas.map MetaV.kind = p.metaKinds

/-- The register discipline of a rule's code (SSA.md 6.1), for every
match, scratch index and operands of the tiler's shape: a property of the
code, which holds whether or not the source evaluates. -/
def ScratchSsa (pat : Pat) (code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat) : Prop :=
  ∀ m, pat.Binds m → ∀ k os, Shaped m k os → ∀ d, DestFor pat d →
    ScratchOK k (code m os d k).2.2 os d ((code m os d k).1.map (·.val)) (code m os d k).2.1

/-- The slots an instruction names. -/
abbrev slotsOf (is : List Mx.Straight) : List SlotId := is.flatMap (·.val.slots)

/-- The symbols an instruction names. -/
abbrev symsOf (is : List Mx.Straight) : List SymRef := is.flatMap (·.val.refSyms)

/-- A rule's code names only the slots and symbols the match names (its
slot and symbol metadata, its address holes' slot and symbol addresses),
on every path, for operands of the tiler's shape. -/
def RefsOk (pat : Pat) (code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat) : Prop :=
  ∀ m, pat.Binds m → ∀ k os, Shaped m k os → ∀ d,
    (∀ s ∈ slotsOf (code m os d k).1, s ∈ m.slots) ∧ (∀ g ∈ symsOf (code m os d k).1, g ∈ m.syms)

/-- A pattern with no floating constructor. -/
def Pat.fltFree : Pat → Bool
  | .fconst _ | .fneg .. | .fcmp .. | .ftruth .. | .itof .. | .ftoi .. | .farith .. | .fconv .. => false
  | .bin _ _ _ a b | .shift _ _ _ _ _ a b | .cmp _ _ _ a b => a.fltFree && b.fltFree
  | .un _ _ _ a | .lnot _ _ a | .conv _ _ _ _ a => a.fltFree
  | .set _ a | .load _ a | .ptrToInt _ _ a | .intToPtr _ _ a | .ptrTruth a => a.fltFree
  | .store _ a b | .init _ a b | .ptrAdd a b | .ptrCmp _ a b | .ptrDiff a b | .copy a b => a.fltFree && b.fltFree
  | .expr | .reg | .addr | .temp _ | .const .. | .sym | .slot | .null => true

/-- The code of a rule whose pattern has no floating constructor has no
floating instruction (`Mx.Instr.isFlt`), on every path. Emission has no
sequence for one yet and refuses a unit that has one (`Emit.unitChecks`);
a unit with no floating operation (`funcFltFree`) selects to one with
none (`Proof/Select/FltCode.lean`). -/
def FltOk (pat : Pat) (code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat) : Prop :=
  pat.fltFree = true → ∀ m os d k, ∀ c ∈ (code m os d k).1, c.val.isFlt = false

theorem fltOk_of_all {pat : Pat} {code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat}
    (h : ∀ m os d k, ((code m os d k).1.all fun c => !c.val.isFlt) = true) : FltOk pat code :=
  fun _ m os d k c hc => by simpa using List.all_eq_true.1 (h m os d k) c hc

/-- A floating rule's `FltOk`: its pattern has a floating constructor. -/
theorem fltOk_of_flt {pat : Pat} {code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat}
    (h : pat.fltFree = false) : FltOk pat code :=
  fun h' => by rw [h] at h'; cases h'

/-! ### Soundness -/

/-- A `ptrDiff`'s scale in `(0, 2 ^ 63)`, which its tile divides by. -/
def ScaleLegal : IR.Instr → Prop
  | .ptrDiff _ _ _ scale => 0 < scale ∧ scale < 2 ^ 63
  | _ => True

/-- The IR facts selection's proof assumes of an instruction
(`ShapeExtra`, checked by `checkLinearised`): a `ptrDiff`'s scale in
range. -/
def Legal (i : IR.Instr) : Prop := ScaleLegal i

/-- A hole's operand holds the hole's flat value, at its IR width (an
address hole's: the pointer's address), wherever that value is defined.
A temporary's and a constant's operand is fixed by `Shaped`. -/
def HoleHolds (FL : FlatLayout) (fa : Cfg.FAct) (a : Mx.Act) : Bound → Oper → Prop
  | .expr t e _, .opnd o => ∀ v, fa.eval FL e = some v → Mx.low (Mx.width t) (opVal a.regs o) = toW v
  | .addr p, .addr ad => ∀ v, fa.eval FL p = some v → Mx.addrOf FL a ad = some v.toNat
  | _, _ => True

/-- Every hole's operand holds its flat value. -/
def HolesHold (FL : FlatLayout) (fa : Cfg.FAct) (a : Mx.Act) (m : Match) (os : Operands) : Prop :=
  Forall2 (HoleHolds FL fa a) m.holes os

/-- The destination temporary's register holds its new flat value. -/
def DestHolds (temps : FTemps) (ρ : Mx.Regs) : Option ATemp → Prop
  | none => True
  | some ⟨t, x⟩ => Mx.low (Mx.width t) (ρ (tempReg x)) = toW (temps.get x)

/-- The side condition accepts a match (none: no side condition). -/
def accepts (side : Option (Match → Bool)) (m : Match) : Bool :=
  match side with
  | none => true
  | some f => f m

/-- An expression rule refines the matched expression: in an `Mx`
activation related to the flat one (`ActRel`), with each hole's operand
holding its flat value, if the flat evaluation (`Expr.feval`, through
`Cfg.FAct.eval`) is defined, the code runs without touching memory and
its result operand holds the value. Where the evaluation is undefined
(C17 6.5p5) nothing is required: a source that goes wrong licenses any
target behaviour (the backward simulation's discipline); what the code
may write is `ScratchSsa`'s, on every path. -/
def ExprSound (pat : Pat) (side : Option (Match → Bool))
    (code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat) : Prop :=
  ∀ (t : Sty) (e : Expr t) (m : Match), pat.matchE e = some m → accepts side m = true →
    ∀ (k : Nat) (os : Operands), Shaped m k os →
    ∀ (P : List Mx.Unit) (FL : FlatLayout) (R : Nat → Bool) (fa : Cfg.FAct) (a : Mx.Act) (mem : Mx.FMem),
      ActRel fa a → HolesHold FL fa a m os → ∀ v, fa.eval FL e = some v →
      ∃ ρ o, Mx.execs P FL R a mem ((code m os .none k).1.map (·.val)) = .ok (ρ, mem) ∧
        (code m os .none k).2.1 = .opnd o ∧ Mx.low (Mx.width t) (opVal ρ o) = toW v

/-- An instruction rule refines the matched instruction: under `Legal`, in
a related activation with each hole's operand holding its flat value, if
the flat step (`Cfg.FAct.instr`, with the bytes `Mx.writable` does not
allow unwritable, as `writable_select` equates them) is defined, the code
runs to the same memory, with the destination's register holding its new
value. The reserved bytes `R` are the same on both sides. -/
def InstrSound (pat : Pat) (side : Option (Match → Bool))
    (code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat) : Prop :=
  ∀ (i : IR.Instr) (m : Match), pat.matchI i = some m → accepts side m = true → Legal i →
    ∀ (k : Nat) (os : Operands), Shaped m k os →
    ∀ (P : List Mx.Unit) (FL : FlatLayout) (R : Nat → Bool) (fa : Cfg.FAct) (a : Mx.Act) (mem : Mx.FMem),
      ActRel fa a → HolesHold FL fa a m os →
      ∀ temps mem', fa.instr FL R (fun x => !Mx.writable P FL a.heap x) mem i = some (temps, mem') →
      ∃ ρ, Mx.execs P FL R a mem ((code m os (destOf i) k).1.map (·.val)) = .ok (ρ, mem') ∧
        DestHolds temps ρ (instrDst i)

/-- A rule's soundness against `Mx`'s semantics (SSA.md 6.1). -/
def RuleSound (pat : Pat) (side : Option (Match → Bool))
    (code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat) : Prop :=
  ExprSound pat side code ∧ InstrSound pat side code

/-! ### Rules -/

/-- A rule: data and its proofs (SSA.md 6.1). -/
structure Rule where
  name : String
  /-- The IR pattern, with typed holes. -/
  pat : Pat
  /-- The side condition on the match, if any; decidable and syntactic
  (it runs before the holes are tiled). -/
  side : Option (Match → Bool)
  /-- The code over the match, the holes' operands, the destination and
  the scratch index after the holes: straight-line `Mx` code, the result
  and the next free scratch index. -/
  code : Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat
  sound : RuleSound pat side code
  /-- An instruction rule's code is never empty: the simulation matches the
  source's step with its last instruction. -/
  code_ne_nil : pat.isInstr = true → ∀ m o d k, (code m o d k).1 ≠ []
  refs_ok : RefsOk pat code
  scratch_ssa : ScratchSsa pat code
  /-- A pattern with no floating constructor has code with no floating
  instruction (what emission takes). -/
  flt_ok : FltOk pat code

/-- The rule has no side condition. -/
def Rule.sideFree (r : Rule) : Bool := r.side.isNone

/-! ### Signatures

The typed signatures of the IR (SSA.md 6.2): an expression or instruction
constructor with the types of its operands and result. -/

/-- The signatures of the table: expressions and straight-line
instructions, each lowered by a rule. -/
inductive TSig where
  | temp (t : Sty)
  | const (w : Bits) (s : Bool)
  | bin (w : Bits) (s : Bool) (op : IntBin)
  | shift (w : Bits) (s : Bool) (w' : Bits) (s' : Bool) (op : Shift)
  | un (w : Bits) (s : Bool) (op : IntUn)
  | cmp (w : Bits) (s : Bool) (op : Cmp)
  | lnot (w : Bits) (s : Bool)
  | conv (w : Bits) (s : Bool) (w' : Bits) (s' : Bool)
  | sym
  | slot
  | null
  | set (t : Sty)
  | load (t : Sty)
  | store (t : Sty)
  | init (t : Sty)
  | ptrAdd
  | ptrCmp (op : Cmp)
  | ptrDiff
  | ptrToInt (w : Bits) (s : Bool)
  | intToPtr (w : Bits) (s : Bool)
  | ptrTruth
  | copy
  | fconst (f : C.FFmt)
  | fneg (f : C.FFmt)
  | fcmp (f : C.FFmt) (op : Cmp)
  | ftruth (f : C.FFmt)
  | itof (w : Bits) (s : Bool) (f : C.FFmt)
  | ftoi (f : C.FFmt) (w : Bits) (s : Bool)
  | farith (f : C.FFmt) (op : FBin)
  | fconv (f f' : C.FFmt)
  deriving DecidableEq, Repr

/-- The signatures of the fixed rules: calls by callee kind and the result
type of the call's signature (a call's arguments are expressions of their own, in
any number), the lifetime instructions, and the terminators (an edge's
arguments are not recorded: any number of them). -/
inductive FSig where
  | callDirect (ret : Option Sty)
  | callInd (ret : Option Sty)
  | alloc
  | free
  | jump
  | branch (w : Bits) (s : Bool)
  | ret (t : Option Sty)
  | trap
  deriving DecidableEq, Repr

/-- The signatures selection refuses: a call whose signature returns a
floating value, and the return of a floating value (their ABI, the
`%xmm0` result, is not selected yet: docs/design/FLOATS.md, section 16,
step 6). The selector lowers no node of these signatures: a call's tile
has no code, a return's is a placeholder `trap` (`Select.selInstr`,
`Select.selTerm`). They are exactly the nodes the pipeline's
`funcFltFree` (part of `ShapeExtra`) refuses by their recorded types
(`refuses_iff` in `Backend/X64/RulesTests.lean`); `funcFltFree` refuses
besides every floating operation, which the table lowers, and a floating
type where no signature records one (a call's parameter types, an edge's
arguments, a block's or the function's parameters). -/
inductive RSig where
  | callDirect (f : C.FFmt)
  | callInd (f : C.FFmt)
  | ret (f : C.FFmt)
  deriving DecidableEq, Repr

/-- A signature of the IR. -/
inductive OpSig where
  | table (s : TSig)
  | fixed (s : FSig)
  | refused (s : RSig)
  deriving DecidableEq, Repr

/-- A pattern covers a table signature: it is that signature's
constructor, at its types, with a hole that matches anything in every
operand position (so it matches every node of the signature). -/
def Pat.covers : Pat → TSig → Bool
  | .temp t, .temp t' => t == t'
  | .const w s, .const w' s' => w == w' && s == s'
  | .bin w s op a b, .bin w' s' op' => w == w' && s == s' && op == op' && a.anyAt (.int w s) && b.anyAt (.int w s)
  | .shift w s w₁ s₁ op a n, .shift w' s' w₁' s₁' op' =>
      w == w' && s == s' && w₁ == w₁' && s₁ == s₁' && op == op' && a.anyAt (.int w s) && n.anyAt (.int w₁ s₁)
  | .un w s op a, .un w' s' op' => w == w' && s == s' && op == op' && a.anyAt (.int w s)
  | .cmp w s op a b, .cmp w' s' op' => w == w' && s == s' && op == op' && a.anyAt (.int w s) && b.anyAt (.int w s)
  | .lnot w s a, .lnot w' s' => w == w' && s == s' && a.anyAt (.int w s)
  | .conv w s w₁ s₁ a, .conv w' s' w₁' s₁' => w == w' && s == s' && w₁ == w₁' && s₁ == s₁' && a.anyAt (.int w s)
  | .sym, .sym | .slot, .slot | .null, .null => true
  | .set t e, .set t' => t == t' && e.anyAt t
  | .load t p, .load t' => t == t' && p.anyAt .ptr
  | .store t p v, .store t' | .init t p v, .init t' => t == t' && p.anyAt .ptr && v.anyAt t
  | .ptrAdd p n, .ptrAdd => p.anyAt .ptr && n.anyAt .offset
  | .ptrCmp op p q, .ptrCmp op' => op == op' && p.anyAt .ptr && q.anyAt .ptr
  | .ptrDiff p q, .ptrDiff => p.anyAt .ptr && q.anyAt .ptr
  | .ptrToInt w s p, .ptrToInt w' s' => w == w' && s == s' && p.anyAt .ptr
  | .intToPtr w s e, .intToPtr w' s' => w == w' && s == s' && e.anyAt (.int w s)
  | .ptrTruth p, .ptrTruth => p.anyAt .ptr
  | .copy d s, .copy => d.anyAt .ptr && s.anyAt .ptr
  | .fconst f, .fconst f' => f == f'
  | .fneg f a, .fneg f' => f == f' && a.anyAt (.flt f)
  | .fcmp f op a b, .fcmp f' op' => f == f' && op == op' && a.anyAt (.flt f) && b.anyAt (.flt f)
  | .ftruth f a, .ftruth f' => f == f' && a.anyAt (.flt f)
  | .itof w s f a, .itof w' s' f' => w == w' && s == s' && f == f' && a.anyAt (.int w s)
  | .ftoi f w s a, .ftoi f' w' s' => f == f' && w == w' && s == s' && a.anyAt (.flt f)
  | .farith f op a b, .farith f' op' => f == f' && op == op' && a.anyAt (.flt f) && b.anyAt (.flt f)
  | .fconv f f₁ a, .fconv f' f₁' => f == f' && f₁ == f₁' && a.anyAt (.flt f)
  | _, _ => false

/-- The signature of an IR node. -/
class HasSig (α : Type) where
  sigOf : α → OpSig

export HasSig (sigOf)

instance {t : Sty} : HasSig (Expr t) where
  sigOf
    | .temp (t := t) _ => .table (.temp t)
    | .const (w := w) (s := s) _ => .table (.const w s)
    | .bin (w := w) (s := s) op _ _ => .table (.bin w s op)
    | .shift (w := w) (w' := w') (s := s) (s' := s') op _ _ => .table (.shift w s w' s' op)
    | .un (w := w) (s := s) op _ => .table (.un w s op)
    | .cmp (w := w) (s := s) op _ _ => .table (.cmp w s op)
    | .lnot (w := w) (s := s) _ => .table (.lnot w s)
    | .conv (w := w) (w' := w') (s := s) (s' := s') _ => .table (.conv w s w' s')
    | .sym _ => .table .sym
    | .slot _ => .table .slot
    | .null => .table .null
    | .fconst (f := f) _ => .table (.fconst f)
    | .fneg (f := f) _ => .table (.fneg f)
    | .fcmp (f := f) op _ _ => .table (.fcmp f op)
    | .ftruth (f := f) _ => .table (.ftruth f)
    | .itof (w := w) (s := s) (f := f) _ => .table (.itof w s f)
    | .ftoi (f := f) (w := w) (s := s) _ => .table (.ftoi f w s)

instance : HasSig IR.Instr where
  sigOf
    | .set (t := t) .. => .table (.set t)
    | .load (t := t) .. => .table (.load t)
    | .store (t := t) .. => .table (.store t)
    | .init (t := t) .. => .table (.init t)
    | .ptrAdd .. => .table .ptrAdd
    | .ptrCmp _ op _ _ => .table (.ptrCmp op)
    | .ptrDiff .. => .table .ptrDiff
    | .ptrToInt (w := w) (s := s) .. => .table (.ptrToInt w s)
    | .intToPtr (w := w) (s := s) .. => .table (.intToPtr w s)
    | .ptrTruth .. => .table .ptrTruth
    | .copy .. => .table .copy
    | .call _ (.direct _) sig _ => match sig.ret with
      | some (.flt f) => .refused (.callDirect f)
      | r => .fixed (.callDirect r)
    | .call _ (.indirect _) sig _ => match sig.ret with
      | some (.flt f) => .refused (.callInd f)
      | r => .fixed (.callInd r)
    | .farith (f := f) _ op _ _ => .table (.farith f op)
    | .fconv (f := f) (f' := f') _ _ => .table (.fconv f f')

instance : HasSig Cfg.Inst where
  sigOf
    | .op i => sigOf i
    | .alloc _ => .fixed .alloc
    | .free _ => .fixed .free

instance : HasSig Cfg.Term where
  sigOf
    | .jump _ => .fixed .jump
    | .branch (w := w) (s := s) .. => .fixed (.branch w s)
    | .ret none => .fixed (.ret none)
    | .ret (some ⟨.flt f, _⟩) => .refused (.ret f)
    | .ret (some e) => .fixed (.ret (some e.1))
    | .trap => .fixed .trap

/-- Every integer and pointer type. -/
def Sty.ints : List Sty := [.int .b8 false, .int .b8 true, .int .b16 false, .int .b16 true,
  .int .b32 false, .int .b32 true, .int .b64 false, .int .b64 true, .ptr]

/-- Every scalar type. A floating temporary moves between memory and
temporaries at its width as an integer would (`funcFltFree` allows it), so
`temp`, `set`, `load`, `store` and `init` have table signatures at the
floating types too. -/
def Sty.all : List Sty := Sty.ints ++ [.flt .f32, .flt .f64]

def FFmt.all : List C.FFmt := [.f32, .f64]
def FBin.all : List FBin := [.add, .sub, .mul, .div]

def Bits.all : List Bits := [.b8, .b16, .b32, .b64]

/-- Every integer type, as width and signedness. -/
def ints : List (Bits × Bool) := Bits.all.flatMap fun w => [(w, false), (w, true)]

def IntBin.all : List IntBin := [.add, .sub, .mul, .div, .rem, .and, .or, .xor]
def Shift.all : List Shift := [.shl, .shr]
def IntUn.all : List IntUn := [.neg, .not]
def Cmp.all : List Cmp := [.eq, .ne, .lt, .le, .gt, .ge]

/-- The table's signatures: every expression signature and every
straight-line instruction signature. -/
def Sigs.table : List TSig :=
  Sty.all.map .temp ++ ints.map (fun p => .const p.1 p.2) ++
    ints.flatMap (fun p => IntBin.all.map (.bin p.1 p.2)) ++
    ints.flatMap (fun p => ints.flatMap fun q => Shift.all.map (.shift p.1 p.2 q.1 q.2)) ++
    ints.flatMap (fun p => IntUn.all.map (.un p.1 p.2)) ++
    ints.flatMap (fun p => Cmp.all.map (.cmp p.1 p.2)) ++
    ints.map (fun p => .lnot p.1 p.2) ++
    ints.flatMap (fun p => ints.map fun q => .conv p.1 p.2 q.1 q.2) ++
    [.sym, .slot, .null] ++
    Sty.all.map .set ++ Sty.all.map .load ++ Sty.all.map .store ++ Sty.all.map .init ++
    [.ptrAdd] ++ Cmp.all.map .ptrCmp ++ [.ptrDiff] ++ ints.map (fun p => .ptrToInt p.1 p.2) ++
    ints.map (fun p => .intToPtr p.1 p.2) ++ [.ptrTruth, .copy] ++
    FFmt.all.map .fconst ++ FFmt.all.map .fneg ++ FFmt.all.flatMap (fun f => Cmp.all.map (.fcmp f)) ++
    FFmt.all.map .ftruth ++ ints.flatMap (fun p => FFmt.all.map (.itof p.1 p.2)) ++
    FFmt.all.flatMap (fun f => ints.map fun p => .ftoi f p.1 p.2) ++
    FFmt.all.flatMap (fun f => FBin.all.map (.farith f)) ++
    FFmt.all.flatMap (fun f => FFmt.all.map (.fconv f))

/-- The fixed rules' signatures (no floating result or returned value). -/
def Sigs.fixed : List FSig :=
  (none :: Sty.ints.map some).map .callDirect ++ (none :: Sty.ints.map some).map .callInd ++ [.alloc, .free, .jump] ++
    ints.map (fun p => .branch p.1 p.2) ++ (none :: Sty.ints.map some).map .ret ++ [.trap]

/-- The signatures selection refuses. -/
def Sigs.refused : List RSig :=
  FFmt.all.map .callDirect ++ FFmt.all.map .callInd ++ FFmt.all.map .ret

/-- Every signature of the IR. -/
def Sigs.all : List OpSig := Sigs.table.map .table ++ Sigs.fixed.map .fixed ++ Sigs.refused.map .refused

/-! ### Fixed rules

Calls, the lifetime instructions and the terminators (SSA.md 6.2): a
fixed lowering per signature, parametric in the expression tiler, which
lowers their operand expressions. Their soundness is a simulation-step
lemma each (a call suspends the frame, a terminator transfers control;
neither is a straight-line `Mx.execs` run): `item_call`
(`Proof/Select/Calls.lean`), `item_jump`, `item_branch`, `item_ret`,
`item_trap` (`Proof/Select/Terms.lean`), and the erasure of `alloc` and
`free` (`Proof/Select/Correct.lean`, `run_cases`). -/

/-- An expression tiler: what the fixed rules lower operands with. -/
abbrev ETiler := (t : Sty) → Expr t → Nat → Tile

/-- What a fixed rule lowers, by its signature: a call's destination,
callee and arguments; the slots of a lifetime instruction; a
terminator's operands. -/
def FSig.Node : FSig → Type
  | .callDirect _ => Option ATemp × SymRef × List AExpr
  | .callInd _ => Option ATemp × Expr .ptr × List AExpr
  | .alloc | .free => List SlotId
  | .jump => Cfg.Edge
  | .branch w s => Expr (.int w s) × Cfg.Edge × Cfg.Edge
  | .ret none => Unit
  | .ret (some t) => Expr t
  | .trap => Unit

/-- What a fixed rule produces: an instruction's code, or a terminator's
code and `Mx` terminator. -/
def FSig.Code : FSig → Type
  | .callDirect _ | .callInd _ | .alloc | .free => List Mx.Instr
  | _ => List Mx.Instr × Mx.Term

/-- A fixed rule of signature `s`. Its lowering numbers scratch registers
from the index it is given and returns the next free index, so that the
scratch registers are numbered per function (SSA.md 5.4). -/
structure FixedRule (s : FSig) where
  name : String
  lower : ETiler → s.Node → Nat → s.Code × Nat

/-- A fixed rule with its signature. -/
abbrev AFixed := Σ s : FSig, FixedRule s

/-- A fixed rule covers its own signature. -/
def AFixed.covers (r : AFixed) (s : FSig) : Bool := r.1 == s

end Rules

end VerifiedCC.Backend.X64
