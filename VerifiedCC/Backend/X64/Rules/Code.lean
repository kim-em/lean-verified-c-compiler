/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Rules

/-!
# The baseline rules' code, and the fixed rules' lowerings

docs/design/SSA.md 6.2. The code of each baseline rule is the tile that
selection had before the rules (one per expression constructor and per
straight-line instruction), over the holes' operands (`Operands`) and the
match's metadata, from the scratch index `k` after the holes. The rules
themselves, with their proofs, are in `Backend/X64/Rules/Baseline.lean`.

The only change of code is the copy's numbering: a fresh scratch
register per chunk (`copyPieces`), which `Rule.ScratchSsa` requires.

The fixed lowerings (calls, terminators, volatile accesses) are
parametric in the expression tiler (`ETiler`): `selArgs`, `selDst`,
`selEdge`, `selAddr` (a volatile access's address: a symbol or slot
directly, any other pointer in a register).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR

namespace Rules

open Select

/-- An instruction as a straight-line one (`rfl` for every instruction
but a call or a volatile access). -/
abbrev sx (i : Mx.Instr) (h : i.straight = true := by rfl) : Mx.Straight := ⟨i, h⟩

/-- The type of a rule's code. -/
abbrev Code := Match → Operands → Dest → Nat → List Mx.Straight × Out × Nat

/-! ### Expressions -/

/-- `.temp x` and `.const v`: the `?x` or `?c` hole's operand, with no code. -/
def holeCode : Code := fun _ os _ k => ([], .opnd (os.opnd 0), k)

/-- The null pointer: the immediate 0. -/
def nullCode : Code := fun _ _ _ k => ([], .opnd (.imm 0), k)

/-- A symbol's address: `lea` into a scratch register. -/
def symCode : Code := fun m _ _ k =>
  ([sx (.lea (tmpReg k) { base := .sym (m.sym 0) })], .opnd (.reg (tmpReg k)), k + 1)

/-- A slot's address: `lea` into a scratch register. -/
def slotCode : Code := fun m _ _ k =>
  ([sx (.lea (tmpReg k) { base := .slot (m.slot 0) })], .opnd (.reg (tmpReg k)), k + 1)

/-- An integer operator with an ALU operation, at width `w`: `?r` and `?e`. -/
def aluCode (alu : Mx.Alu) (w : Bits) : Code := fun _ os _ k =>
  ([sx (.alu alu w (tmpReg k) (os.reg 0) (os.opnd 1))], .opnd (.reg (tmpReg k)), k + 1)

/-- Division (`op = .div`: the quotient) or remainder: `?r` and `?r`. -/
def divCode (s : Bool) (w : Bits) (op : IntBin) : Code := fun _ os _ k =>
  ([sx (.div s w (if op = .div then some (tmpReg k) else none) (if op = .div then none else some (tmpReg k))
      (os.reg 0) (os.reg 1))], .opnd (.reg (tmpReg k)), k + 1)

/-- A shift (arithmetic to the right for signed types): `?r` and `?e`. -/
def shiftCode (sop : Mx.ShiftOp) (w : Bits) : Code := fun _ os _ k =>
  ([sx (.shift sop w (tmpReg k) (os.reg 0) (os.opnd 1))], .opnd (.reg (tmpReg k)), k + 1)

/-- The `Mx` instruction of a unary operator. -/
def unInstr (op : IntUn) (w : Bits) (d a : Mx.VReg) : Mx.Instr :=
  match op with
  | .neg => .neg w d a
  | .not => .not w d a

theorem unInstr_straight (op : IntUn) (w : Bits) (d a : Mx.VReg) : (unInstr op w d a).straight = true := by
  cases op <;> rfl

/-- Negation and complement: `?r`. -/
def unCode (op : IntUn) (w : Bits) : Code := fun _ os _ k =>
  ([⟨unInstr op w (tmpReg k) (os.reg 0), unInstr_straight ..⟩], .opnd (.reg (tmpReg k)), k + 1)

/-- A comparison, fused with its test in `setcc`: `?r` and `?e`. -/
def cmpCode (w : Bits) (c : Mx.Cond) : Code := fun _ os _ k =>
  ([sx (.setcc w c (tmpReg k) (os.reg 0) (os.opnd 1))], .opnd (.reg (tmpReg k)), k + 1)

/-- `!a`: `setcc e` against 0: `?r`. -/
def lnotCode (w : Bits) : Code := fun _ os _ k =>
  ([sx (.setcc w .e (tmpReg k) (os.reg 0) (.imm 0))], .opnd (.reg (tmpReg k)), k + 1)

/-- A conversion from width `w` and signedness `s` to width `w'`: no code
when narrowing (the value is the low bits), `movx` by the source's
signedness when widening: `?e`. -/
def convCode (w : Bits) (s : Bool) (w' : Bits) : Code := fun _ os _ k =>
  if w'.n ≤ w.n then ([], .opnd (os.opnd 0), k)
  else ([sx (.movx (if s then .sign else .zero) w (tmpReg k) (os.opnd 0))], .opnd (.reg (tmpReg k)), k + 1)

/-! ### Straight-line instructions -/

/-- `x := e`: `?e`. -/
def setCode (t : Sty) : Code := fun _ os d k => ([sx (.mov (Mx.width t) d.r (os.opnd 0))], .dest d.r, k)

/-- `x := e` at a 32-bit integer type, as a 64-bit copy of the register
holding `e`'s value: `?r`. The upper half is that register's: a
temporary's value depends only on its register's low bits
(`Select.RegsOn`), though the machine may move all 64, so the result is
never read as zero-extended. When colouring gives `x` and the source one register the
copy is a 64-bit self-move, which destruction drops
(`Destruct.dropSelf`); the baseline's 32-bit `mov` is a zero-extension,
which stays. -/
def copy64Code : Code := fun _ os d k => ([sx (.mov .b64 d.r (.reg (os.reg 0)))], .dest d.r, k)

/-- `x := *p`: `?a`. -/
def loadCode (t : Sty) : Code := fun _ os d k => ([sx (.mov (Mx.width t) d.r (.mem (os.addr 0)))], .dest d.r, k)

/-- `*p := v`, and an initialisation (a store in the compiled image, see
`FAct.instr`): `?a` and `?e`. -/
def storeCode (t : Sty) : Code := fun _ os _ k => ([sx (.store (Mx.width t) (os.addr 0) (os.opnd 1))], .none, k)

/-- `x := p + n * scale`, a 64-bit multiply and add: `?r` and `?r`. -/
def ptrAddCode : Code := fun m os d k =>
  ([sx (.alu .imul .b64 (tmpReg k) (os.reg 1) (.imm (BitVec.ofNat 64 (m.nat 0)))),
    sx (.alu .add .b64 d.r (os.reg 0) (.reg (tmpReg k)))], .dest d.r, k + 1)

/-- `x := p op q`, an unsigned `setcc`: `?r` and `?e`. -/
def ptrCmpCode (op : Cmp) : Code := fun _ os d k =>
  ([sx (.setcc .b64 (cmpCond false op) d.r (os.reg 0) (os.opnd 1))], .dest d.r, k)

/-- `x := (p - q) / scale`: the exact distance `p - q` over the integers,
divided by `scale` rounding down. With `M` all ones when `p < q`
(unsigned) and zero otherwise, it is `((p - q) ^ M) / scale ^ M` in
unsigned 64-bit arithmetic (`ptrDiff_math`), which never faults: `?r`
and `?r`. -/
def ptrDiffCode : Code := fun m os d k =>
  let rp := os.reg 0
  let rq := os.reg 1
  ([sx (.alu .sub .b64 (tmpReg k) rp (.reg rq)), sx (.setcc .b64 .b (tmpReg (k + 1)) rp (.reg rq)),
    sx (.neg .b64 (tmpReg (k + 2)) (tmpReg (k + 1))),
    sx (.alu .xor .b64 (tmpReg (k + 3)) (tmpReg k) (.reg (tmpReg (k + 2)))),
    sx (.mov .b64 (tmpReg (k + 4)) (.imm (BitVec.ofNat 64 (m.nat 0)))),
    sx (.div false .b64 (some (tmpReg (k + 5))) none (tmpReg (k + 3)) (tmpReg (k + 4))),
    sx (.alu .xor .b64 d.r (tmpReg (k + 5)) (.reg (tmpReg (k + 2))))], .dest d.r, k + 6)

/-- `x := (integer) p`, a `mov` at the integer's width: `?e`. -/
def ptrToIntCode (w : Bits) : Code := fun _ os d k => ([sx (.mov w d.r (os.opnd 0))], .dest d.r, k)

/-- The `Mx` instruction of `x := (pointer) e`. -/
def intToPtrInstr (w : Bits) (s : Bool) (d : Mx.VReg) (o : Mx.Opnd) : Mx.Instr :=
  if w = .b64 then .mov .b64 d o else .movx (if s then .sign else .zero) w d o

theorem intToPtrInstr_straight (w : Bits) (s : Bool) (d : Mx.VReg) (o : Mx.Opnd) :
    (intToPtrInstr w s d o).straight = true := by
  unfold intToPtrInstr; split <;> rfl

/-- `x := (pointer) e`, a `movx` by the integer's signedness: `?e`. -/
def intToPtrCode (w : Bits) (s : Bool) : Code := fun _ os d k =>
  ([⟨intToPtrInstr w s d.r (os.opnd 0), intToPtrInstr_straight ..⟩], .dest d.r, k)

/-- `x := (p != 0)`: `?r`. -/
def ptrTruthCode : Code := fun _ os d k => ([sx (.setcc .b64 .ne d.r (os.reg 0) (.imm 0))], .dest d.r, k)

/-- Copy `q` pieces of width `w` from `[rs + o]` to `[rd + o]` and up
(`Cfg.copyPieces`), the `i`-th through the scratch register `j + i`. -/
def copyPieces (w : Bits) (rd rs : Mx.VReg) : Nat → Nat → Nat → List Mx.Straight
  | _, _, 0 => []
  | o, j, q + 1 => sx (.mov w (tmpReg j) (.mem { base := .reg rs, disp := o })) ::
      sx (.store w { base := .reg rd, disp := o } (.reg (tmpReg j))) :: copyPieces w rd rs (o + w.bytes) (j + 1) q

/-- Copy `n` bytes from `[rs]` to `[rd]` in the order of the flat semantics
(`Cfg.copyBytes`): eight bytes at a time while at least eight remain, then
one at a time, each chunk loaded and stored before the next is loaded,
each through a fresh scratch register from `k`. A copy of 0 bytes is a
`mov` of `rd` into a scratch register, which changes nothing else, so
that no instruction's code is empty. -/
def copyTile (rd rs : Mx.VReg) (n k : Nat) : List Mx.Straight × Out × Nat :=
  if n = 0 then ([sx (.mov .b64 (tmpReg k) (.reg rd))], .none, k + 1)
  else (copyPieces .b64 rd rs 0 k (n / 8) ++ copyPieces .b8 rd rs (8 * (n / 8)) (k + n / 8) (n % 8), .none,
    k + n / 8 + n % 8)

/-- A byte store of 0 to `[rd + o]` for each offset `o` of `pad`, in order
(`Cfg.zeroBytes`: a structure assignment's padding). -/
def zeroTile (rd : Mx.VReg) (pad : List Nat) : List Mx.Straight :=
  pad.map fun (o : Nat) => sx (.store .b8 { base := .reg rd, disp := (o : Int) } (.imm 0))

/-- `*d := *s` for `n` bytes (`__builtin_memcpy`, C17 7.24.2.1; a
structure assignment), then the zero bytes of the padding offsets: `?r`
and `?r`. -/
def copyCode : Code := fun m os _ k =>
  let c := copyTile (os.reg 0) (os.reg 1) (m.nat 0) k
  (c.1 ++ zeroTile (os.reg 0) (m.nats 1), c.2)

/-! ### Floating point (docs/design/FLOATS.md, section 9)

A floating value is a 64-bit virtual register like any other, its low
bits the format's (binary32 zero-extended): the operations read and write
the registers through the C view's bit functions (`Mx.exec`). -/

/-- A floating constant: its bits as an immediate, with no code. -/
def fconstCode : Code := fun m _ _ k => ([], .opnd (.imm (BitVec.ofNat 64 (m.nat 0))), k)

/-- Floating negation: `?r`. -/
def fnegCode (f : C.FFmt) : Code := fun _ os _ k =>
  ([sx (.fneg f (tmpReg k) (os.reg 0))], .opnd (.reg (tmpReg k)), k + 1)

/-- A floating comparison: `?r` and `?r`. -/
def fcmpCode (f : C.FFmt) (op : Cmp) : Code := fun _ os _ k =>
  ([sx (.fsetcc f op (tmpReg k) (os.reg 0) (os.reg 1))], .opnd (.reg (tmpReg k)), k + 1)

/-- A floating value's truth (`!= 0`): `?r`. -/
def ftruthCode (f : C.FFmt) : Code := fun _ os _ k =>
  ([sx (.ftest f (tmpReg k) (os.reg 0))], .opnd (.reg (tmpReg k)), k + 1)

/-- An integer to a floating format: `?r`. -/
def itofCode (w : Bits) (s : Bool) (f : C.FFmt) : Code := fun _ os _ k =>
  ([sx (.itof w s f (tmpReg k) (os.reg 0))], .opnd (.reg (tmpReg k)), k + 1)

/-- A floating value to an integer type: `?r`. -/
def ftoiCode (f : C.FFmt) (w : Bits) (s : Bool) : Code := fun _ os _ k =>
  ([sx (.ftoi f w s (tmpReg k) (os.reg 0))], .opnd (.reg (tmpReg k)), k + 1)

/-- `x := a op b` in a floating format: `?r` and `?r`. -/
def farithCode (f : C.FFmt) (op : FBin) : Code := fun _ os d k =>
  ([sx (.fbin f op d.r (os.reg 0) (os.reg 1))], .dest d.r, k)

/-- `x := (f') a` between the floating formats: `?r`. -/
def fconvCode (f f' : C.FFmt) : Code := fun _ os d k => ([sx (.fcvt f f' d.r (os.reg 0))], .dest d.r, k)

/-! ### The optional rules' code (`Backend/X64/Rules/Opt.lean`) -/

/-- The `i`-th operand's immediate (a `?c` hole's). -/
def Operands.imm (os : Operands) (i : Nat) : BitVec 64 :=
  match os.opnd i with
  | .imm v => v
  | _ => 0

/-- `x := p + c * scale` with a constant `c`: one 64-bit `add` of the
immediate `c * scale`: `?r` and `?c`. -/
def ptrAddImmCode : Code := fun m os d k =>
  ([sx (.alu .add .b64 d.r (os.reg 0) (.imm (os.imm 1 * BitVec.ofNat 64 (m.nat 0))))], .dest d.r, k)

/-- The address mode's scale of a `ptrAdd` scale of 1, 2, 4 or 8. -/
def scaleOf : Nat → Option Mx.Scale
  | 1 => some .s1
  | 2 => some .s2
  | 4 => some .s4
  | 8 => some .s8
  | _ => none

/-- `x := p + n * scale` with a scale of 1, 2, 4 or 8: one `lea`:
`?r` and `?r`. -/
def ptrAddLeaCode : Code := fun m os d k =>
  ([sx (.lea d.r { base := .reg (os.reg 0), index := some (os.reg 1, ((scaleOf (m.nat 0)).getD .s1)) })],
    .dest d.r, k)

/-- The ALU operation of a commutative integer operator: `+`, `*`, `&`,
`|` and `^`. -/
def commAlu : IntBin → Option Mx.Alu
  | .add => some .add
  | .mul => some .imul
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | _ => none

/-- `c op b` for a commutative `op` and a constant `c`: `b op c`, with `c`
as the immediate: `?c` and `?r`. -/
def aluSwapCode (alu : Mx.Alu) (w : Bits) : Code := fun _ os _ k =>
  ([sx (.alu alu w (tmpReg k) (os.reg 1) (os.opnd 0))], .opnd (.reg (tmpReg k)), k + 1)

/-- The comparison with its operands exchanged: `a op b` is `b (mirror
op) a`. -/
def cmpMirror : Cmp → Cmp
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

/-- `c op b` for a constant `c`: `b (mirror op) c`, with `c` as the
immediate: `?c` and `?r`. The condition is the mirrored comparison's. -/
def cmpSwapCode (w : Bits) (c : Mx.Cond) : Code := fun _ os _ k =>
  ([sx (.setcc w c (tmpReg k) (os.reg 1) (os.opnd 0))], .opnd (.reg (tmpReg k)), k + 1)

end Rules

/-! ### The fixed lowerings' operands -/

namespace Select

open Rules

/-- Compute a list of expressions into registers, with their widths,
signedness and classes (`Mx.Arg.flt`: a floating argument is SSE). -/
def selArgs (T : ETiler) : List AExpr → Nat → List Mx.Instr × List Mx.Arg × Nat
  | [], k => ([], [], k)
  | ⟨t, e⟩ :: es, k =>
      let (ie, r, k₁) := toReg (T t e k)
      let (is, rs, k₂) := selArgs T es k₁
      (ie ++ is, ⟨Mx.width t, stySigned t, r, t.isFlt⟩ :: rs, k₂)

/-- The result of a call of result type `r`: its width and class (`true`
for a floating result, SSE), with the register of the destination `dst`
if the result is used. -/
def selDst (r : Option Sty) (dst : Option ATemp) : Option (Bits × Bool × Option Mx.VReg) :=
  r.map fun t => (Mx.width t, t.isFlt, dst.map fun d => tempReg d.2)

/-- A pointer expression as an address, as a rule's `?a` hole is tiled
(`Select.tileHole`): a symbol or a slot as is, anything else into a
register. -/
def selAddr (T : ETiler) (p : Expr .ptr) (k : Nat) : List Mx.Instr × Mx.Addr × Nat :=
  match p with
  | .sym g => ([], { base := .sym g }, k)
  | .slot s => ([], { base := .slot s }, k)
  | p =>
    let (is, r, k') := toReg (T .ptr p k)
    (is, { base := .reg r }, k')

/-- An edge: its arguments computed into registers first. -/
def selEdge (T : ETiler) (e : Cfg.Edge) (k : Nat) : List Mx.Instr × Mx.Edge × Nat :=
  let (is, rs, k') := selArgs T e.args k
  (is, { target := e.target, args := rs.map (·.reg) }, k')

end Select

end VerifiedCC.Backend.X64
