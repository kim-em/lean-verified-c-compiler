/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Frame
import VerifiedCCSpec.Compile.Error

/-!
# The Kraken sequence of each `Mx` instruction

Milestone 3 (`docs/design/COMPILER-ARCH.md`, *Assignment and emission*).
Each `Mx` instruction and terminator becomes a fixed sequence of Kraken
instructions: its operands are loaded from their homes into scratch
registers (`rax`, `rcx`, `rdx`; `r10`, `r11` for branch targets and large
offsets), the operation runs there, and the result is stored to its home.
`Proof/Emit/Seq*.lean` proves each sequence against Kraken, with the
value it computes stated by the functions of *Values* below.

**The result convention.** Every instruction that writes a virtual
register at width `w` leaves in it the low `w` bits of its result,
zero-extended to 64 bits (`Val.zext`); the exceptions are `lea` and
`movx .sign`, which write 64 bits, and `setcc`, whose result is 0 or 1.
Operands are read at their width: only their low `w` bits matter.

**Sizes do not depend on the layout.** No sequence contains a branch the
assembler relaxes: jumps are `lea r11, [rip + l]; jmp r11` (a `(%rip)`
displacement always has 32 bits), conditional branches select the target
with `cmov` before such a jump, and calls are `call f` (always `rel32`).
So the size of every instruction is the encoder's, fixed before the link
(the linked-image check compares them).

**Names.** An external symbol keeps its name; an internal-linkage one is
qualified by the unit's tag (`symLabel`), and the local labels of each
function are `.Lv<tag>_<function>_<suffix>`: its blocks' (`blockLabel`),
its trampolines' (`trampLabel`), its end (`endLabel`) and, in a PIC
compile and with external linkage, its alias (`aliasLabel`), so these
`.Lv` labels are distinct across a link whenever the tags are
(docs/design/LINKING.md). For all the units' labels, see `uLabels_cross`;
for the foreign labels the link keeps, see the premise
`ForeignFor.labelsApart` (over `keptLabels`, apart from `Main.Reserved`).
The tag is encoded injectively into label characters (`encTag`).
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR VerifiedCC.Compile

/-! ### Names -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- One character of a tag: letters and digits stay, everything else is
`_xx…_` with its code point in hexadecimal. Injective, since `_` is
never kept. -/
def encChar (c : Char) : String :=
  if c.isAlphanum then c.toString
  else
    let n := c.toNat
    let digits := (Nat.toDigits 16 n)
    "_" ++ String.ofList digits ++ "_"

/-- The tag of a unit as label characters. -/
def encTag (t : String) : String := String.join (t.toList.map encChar)

/-- The label of a symbol: its plain name for external linkage, and
`tag.name` for internal linkage (the unit's tag, then a dot, then the
name). This is lane G's `Open.localLabel o.unitTag g.name`, the labels
by which `Open` finds a unit's functions; it is spelled out here because
this module does not import `Target.Open`. -/
def symLabel (o : Opts) (g : SymRef) : String :=
  if g.internal then o.unitTag ++ "." ++ g.name else g.name

/-- The local label of block `l` of function number `fi`. -/
def blockLabel (o : Opts) (fi : Nat) (l : IR.Label) : String :=
  s!".Lv{encTag o.unitTag}_{fi}_{l}"

/-- The local label of the trampoline `n` of function `fi` (an edge with
arguments of a conditional branch). -/
def trampLabel (o : Opts) (fi : Nat) (n : Nat) : String :=
  s!".Lv{encTag o.unitTag}_{fi}_t{n}"

/-- The local label after the last instruction of function `fi`. -/
def endLabel (o : Opts) (fi : Nat) : String := s!".Lv{encTag o.unitTag}_{fi}_end"

/-- The name of function `fi`'s local alias (D1,
docs/design/CODE-MODELS.md: our own functions bind locally); where
emission places it, just before the function's symbol label, see
`aliasCode` and `entryLabels`. -/
def aliasLabel (o : Opts) (fi : Nat) : String := s!".Lv{encTag o.unitTag}_{fi}_a"

/-- Whether a function `g` the unit defines gets a local alias: in a PIC
compile, when it has external linkage (`callLabel` checks that the unit
defines `g`). -/
def hasAlias (o : Opts) (g : SymRef) : Bool := o.codeModel == .pic && !g.internal

/-- The label of a direct call of `g` from a unit whose functions' symbol references
are `fns` (in order, `funcNames`): the alias of the unit's own function
`g` when it has one (`hasAlias`), otherwise `g`'s label. -/
def callLabel (o : Opts) (fns : List SymRef) (g : SymRef) : String :=
  if hasAlias o g && fns.contains g then aliasLabel o (fns.idxOf g) else symLabel o g

/-! ### Values

What each sequence computes, on 64-bit register values. -/

namespace Val

/-- The low `w` bits, zero-extended. -/
def zext (w : Bits) (x : BitVec 64) : BitVec 64 := (x.truncate w.n).zeroExtend 64

/-- The low `w` bits, sign-extended. -/
def sext (w : Bits) (x : BitVec 64) : BitVec 64 := (x.truncate w.n).signExtend 64

def alu : Mx.Alu → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .imul, a, b => a * b

/-- `a op b` at width `w`: low bits of the 64-bit result, which are the
`w`-bit operation's. -/
def aluW (op : Mx.Alu) (w : Bits) (a b : BitVec 64) : BitVec 64 := zext w (alu op a b)

def negW (w : Bits) (a : BitVec 64) : BitVec 64 := zext w (-a)
def notW (w : Bits) (a : BitVec 64) : BitVec 64 := zext w (~~~a)

/-- A shift at width `w`, the count taken modulo 64 at 64 bits and modulo
32 otherwise (the hardware's count, and `Mx.shiftMask`): an 8- or 16-bit
shift by a count from the width to 31 shifts every bit out. -/
def shiftW (op : Mx.ShiftOp) (w : Bits) (a n : BitVec 64) : BitVec 64 :=
  let k := n.toNat % (if w = .b64 then 64 else 32)
  match op with
  | .shl => zext w (a <<< k)
  | .shr => zext w ((zext w a) >>> k)
  | .sar => zext w ((sext w a).sshiftRight k)

/-- The comparison `a c b` at width `w`. -/
def cond (c : Mx.Cond) (w : Bits) (a b : BitVec 64) : Bool :=
  let x := a.truncate w.n
  let y := b.truncate w.n
  match c with
  | .e => x == y | .ne => x != y
  | .l => x.slt y | .le => x.sle y | .g => y.slt x | .ge => y.sle x
  | .b => x.ult y | .be => x.ule y | .a => y.ult x | .ae => y.ule x

/-- Quotient and remainder at width `w` where defined (`b ≠ 0`, no signed
overflow): truncated division, as `div`/`idiv` and C. -/
def quotW (signed : Bool) (w : Bits) (a b : BitVec 64) : BitVec 64 :=
  if signed then zext w (BitVec.ofInt 64 ((sext w a).toInt.tdiv (sext w b).toInt))
  else zext w (BitVec.ofNat 64 ((zext w a).toNat / (zext w b).toNat))

def remW (signed : Bool) (w : Bits) (a b : BitVec 64) : BitVec 64 :=
  if signed then zext w (BitVec.ofInt 64 ((sext w a).toInt.tmod (sext w b).toInt))
  else zext w (BitVec.ofNat 64 ((zext w a).toNat % (zext w b).toNat))

end Val

/-! ### Sequences -/

/-- Everything emission needs while emitting one function. -/
structure SCtx extends FCtx where
  o : Opts
  /-- The function's number in the unit (for local labels). -/
  fi : Nat
  /-- The symbol references of the unit's functions, in unit order (`funcNames`; for the
  direct calls' labels, `callLabel`). -/
  fns : List SymRef
  /-- The parameters of each block. -/
  params : IR.Label → List Mx.VReg

def kcond : Mx.Cond → CondCode
  | .e => .z | .ne => .nz | .l => .l | .le => .le | .g => .g | .ge => .ge
  | .b => .c | .be => .be | .a => .a | .ae => .nc

def negCond : Mx.Cond → Mx.Cond
  | .e => .ne | .ne => .e | .l => .ge | .le => .g | .g => .le | .ge => .l
  | .b => .ae | .be => .a | .a => .be | .ae => .b

def scaleW : Mx.Scale → Width
  | .s1 => .W8 | .s2 => .W16 | .s4 => .W32 | .s8 => .W64

/-- `R` at Kraken width `w`. -/
def rw (w : Width) (R : Reg64) : Reg w := .low R w

/-- The address `a` into `rcx` (uses `rcx`, `rdx`). -/
def SCtx.addr (c : SCtx) (a : Mx.Addr) : Code :=
  (match a.base with
    | .reg v => c.ldV .rcx v
    | .slot s => leaRsp .rcx (c.fr.rspOff ((c.fr.slots.lookup s).getD 0))
    | .sym g => [leaLabel .rcx (symLabel c.o g)]) ++
  (match a.index with
    | some (v, sc) => c.ldV .rdx v ++
        [i64 (.lea (r64 .rcx) { base := some (.reg .rcx), idx := some ⟨.rdx, scaleW sc⟩, disp := .int64 0 })]
    | none => []) ++
  (if a.disp = 0 then []
   else if fits32 a.disp then [i64 (.lea (r64 .rcx) (atReg .rcx a.disp))]
   else ldImm .rdx (BitVec.ofInt 64 a.disp) ++ [i64 (.add (.reg (r64 .rcx)) (.reg (r64 .rdx)))])

/-- `R :=` the `w`-bit value at `[rcx]`, zero-extended. -/
def loadAt (w : Bits) (R : Reg64) : Code :=
  match w with
  | .b8 => [i64 (w := .W32) (.movzx (w' := .W8) (.reg (r32 R)) (.mem (atReg .rcx 0)))]
  | .b16 => [i64 (w := .W32) (.movzx (w' := .W16) (.reg (r32 R)) (.mem (atReg .rcx 0)))]
  | .b32 => [i64 (w := .W32) (.mov (.reg (r32 R)) (.mem (atReg .rcx 0)))]
  | .b64 => [i64 (w := .W64) (.mov (.reg (r64 R)) (.mem (atReg .rcx 0)))]

/-- `R :=` the operand, read at width `w` (a memory operand loads `w`
bits, zero-extended; a register or immediate gives all 64 bits). Uses
`rcx` and `rdx` for a memory operand. -/
def SCtx.ldOp (c : SCtx) (w : Bits) (R : Reg64) : Mx.Opnd → Code
  | .reg v => c.ldV R v
  | .imm v => ldImm R v
  | .mem a => c.addr a ++ loadAt w R

/-- `[rcx] := ` the low `w` bits of `rax`. -/
def storeAt (w : Bits) : Code :=
  match w with
  | .b8 => [i64 (w := .W8) (.mov (.mem (atReg .rcx 0)) (.reg (rw .W8 .rax)))]
  | .b16 => [i64 (w := .W16) (.mov (.mem (atReg .rcx 0)) (.reg (rw .W16 .rax)))]
  | .b32 => [i64 (w := .W32) (.mov (.mem (atReg .rcx 0)) (.reg (rw .W32 .rax)))]
  | .b64 => [i64 (w := .W64) (.mov (.mem (atReg .rcx 0)) (.reg (rw .W64 .rax)))]

/-- Sign-extend the low `w` bits of `rax` to 64 bits. -/
def sextRax (w : Bits) : Code :=
  match w with
  | .b8 => [i64 (w := .W64) (.movsx (w' := .W8) (.reg (r64 .rax)) (.reg (rw .W8 .rax)))]
  | .b16 => [i64 (w := .W64) (.movsx (w' := .W16) (.reg (r64 .rax)) (.reg (rw .W16 .rax)))]
  | .b32 => [i64 (w := .W64) .cbw]
  | .b64 => []

/-- `rax := rax op rcx` at width `w`, low bits zero-extended. -/
def aluCore (op : Mx.Alu) (w : Bits) : Code :=
  let go {k : Width} (o : Operation k) : Code := [i64 o]
  match op, w with
  -- No two-operand 8-bit `imul`: multiply at 32 bits (the low 8 bits agree).
  | .imul, .b8 => go (k := .W32) (.imul none (.reg (rw .W32 .rax)) (.reg (rw .W32 .rcx))) ++ zext .b8 .rax
  | .imul, w => go (k := kw w) (.imul none (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx))) ++ zextSmall w
  | .add, w => go (k := kw w) (.add (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx))) ++ zextSmall w
  | .sub, w => go (k := kw w) (.sub (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx))) ++ zextSmall w
  | .and, w => go (k := kw w) (.and (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx))) ++ zextSmall w
  | .or, w => go (k := kw w) (.or (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx))) ++ zextSmall w
  | .xor, w => go (k := kw w) (.xor (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx))) ++ zextSmall w
where
  /-- After an operation at width `w`: 32- and 64-bit operations leave
  the register zero-extended already. -/
  zextSmall (w : Bits) : Code := match w with
    | .b8 | .b16 => zext w .rax
    | .b32 | .b64 => []

/-- Division of `rax` by `rcx` at width `w`: quotient in `rax`, remainder
in `rdx`, both zero-extended from `w`. 8- and 16-bit operands are
extended to 32 bits first (by the division's signedness). -/
def divCore (signed : Bool) (w : Bits) : Code :=
  let ext : Code := match w, signed with
    | .b8, true => [i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 .rax)) (.reg (rw .W8 .rax))),
                    i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 .rcx)) (.reg (rw .W8 .rcx)))]
    | .b16, true => [i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 .rax)) (.reg (rw .W16 .rax))),
                     i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 .rcx)) (.reg (rw .W16 .rcx)))]
    | .b8, false => zext .b8 .rax ++ zext .b8 .rcx
    | .b16, false => zext .b16 .rax ++ zext .b16 .rcx
    | _, _ => []
  let dw : Width := if w = .b64 then .W64 else .W32
  let setup : Code :=
    if signed then [i64 (w := dw) .cwd]
    else [i64 (w := .W32) (.xor (.reg (r32 .rdx)) (.reg (r32 .rdx)))]
  let op : Code :=
    if signed then [i64 (w := dw) (.idiv (.reg (rw dw .rcx)))] else [i64 (w := dw) (.div (.reg (rw dw .rcx)))]
  let norm : Code := match w with
    | .b8 | .b16 => zext w .rax ++ zext w .rdx
    | _ => []
  ext ++ setup ++ op ++ norm

/-- `rax := rax op cl` at width `w`, the count modulo the width. -/
def shiftCore (op : Mx.ShiftOp) (w : Bits) : Code :=
  -- The count is `cl` modulo 32 (64 at 64 bits), also for 8- and 16-bit
  -- shifts, as `Mx.shiftMask`.
  let sh : Code := match op with
    | .shl => [i64 (w := kw w) (.shl (.reg (rw (kw w) .rax)) .cl)]
    | .shr => [i64 (w := kw w) (.shr (.reg (rw (kw w) .rax)) .cl)]
    | .sar => [i64 (w := kw w) (.sar (.reg (rw (kw w) .rax)) .cl)]
  sh ++ aluCore.zextSmall w

/-- `cmp rax, rcx` at width `w`. -/
def cmpCore (w : Bits) : Code := [i64 (w := kw w) (.cmp (.reg (rw (kw w) .rax)) (.reg (rw (kw w) .rcx)))]

/-- The Kraken sequence of an `Mx` instruction. -/
def SCtx.instr (c : SCtx) : Mx.Instr → Code
  | .mov w d s => c.ldOp w .rax s ++ zext w .rax ++ c.stV d .rax
  | .store w a s => c.ldOp w .rax s ++ c.addr a ++ storeAt w
  | .movx e w d s =>
      c.ldOp w .rax s ++ (match e with | .zero => zext w .rax | .sign => sextRax w) ++ c.stV d .rax
  | .lea d a => c.addr a ++ c.stV d .rcx
  | .alu op w d a b => c.ldOp w .rcx b ++ c.ldV .rax a ++ aluCore op w ++ c.stV d .rax
  | .neg w d a =>
      c.ldV .rax a ++ [i64 (w := kw w) (.neg (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w ++ c.stV d .rax
  | .not w d a =>
      c.ldV .rax a ++ [i64 (w := kw w) (.not (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w ++ c.stV d .rax
  | .div sg w q r a b =>
      c.ldV .rax a ++ c.ldV .rcx b ++ divCore sg w ++
      (match q with | some q => c.stV q .rax | none => []) ++
      (match r with | some r => c.stV r .rdx | none => [])
  | .shift op w d a n => c.ldOp .b8 .rcx n ++ c.ldV .rax a ++ shiftCore op w ++ c.stV d .rax
  | .setcc w cc d a b =>
      c.ldOp w .rcx b ++ c.ldV .rax a ++ cmpCore w ++
      [i64 (w := .W8) (.setcc (kcond cc) (.reg (rw .W8 .rax)))] ++ zext .b8 .rax ++ c.stV d .rax
  | .call f args ret => callSeq c.toFCtx (callLabel c.o c.fns f) args (Mx.Instr.retReg ret)
  | .callInd f args ret => callIndSeq c.toFCtx f args (Mx.Instr.retReg ret)
  -- The floating instructions have no sequence yet: emission refuses a
  -- unit that has one (`Emit.unitChecks`, `Mx.Instr.isFlt`;
  -- docs/design/FLOATS.md, section 16, step 6).
  | .fbin .. | .fneg .. | .fcvt .. | .itof .. | .ftoi .. | .fsetcc .. | .ftest .. => []

/-- Jump to label `l`. -/
def jumpTo (l : Kraken.Label) : Code := [leaLabel .r11 l, i64 (w := .W64) (.jmp (.reg (r64 .r11)) false)]

/-- The parallel moves of an edge into its target's parameters, through
the frame's edge buffer: every argument is read before any parameter is
written. -/
def SCtx.edgeMoves (c : SCtx) (e : Mx.Edge) : Code :=
  let ps := (c.params e.target).zip e.args
  (ps.zipIdx.flatMap fun ((_, v), j) => c.ldV .rax v ++ stRsp (c.fr.edgeOff j) .rax) ++
  (ps.zipIdx.flatMap fun ((p, _), j) => ldRsp .rax (c.fr.edgeOff j) ++ c.stV p .rax)

/-- An edge: its moves, then the jump. -/
def SCtx.edge (c : SCtx) (e : Mx.Edge) : Code := c.edgeMoves e ++ jumpTo (blockLabel c.o c.fi e.target)

/-- Where a conditional branch sends an edge: the target block itself when
the edge has no arguments, else a trampoline (`n`) doing the moves. -/
def SCtx.edgeLabel (c : SCtx) (e : Mx.Edge) (n : Nat) : Kraken.Label :=
  if e.args.isEmpty then blockLabel c.o c.fi e.target else trampLabel c.o c.fi n

/-- The code of a terminator, and the trampolines it needs (numbered from
`n`), placed after the function's blocks. -/
def SCtx.term (c : SCtx) (n : Nat) : Mx.Term → Code × Code
  | .jmp e => (c.edge e, [])
  | .br w cc a b t f =>
      let lt := c.edgeLabel t n
      let lf := c.edgeLabel f (n + 1)
      let tr (e : Mx.Edge) (k : Nat) : Code :=
        if e.args.isEmpty then [] else .label (trampLabel c.o c.fi k) :: c.edge e
      ([leaLabel .r11 lt, leaLabel .r10 lf] ++ c.ldOp w .rcx b ++ c.ldV .rax a ++ cmpCore w ++
        [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10))),
         i64 (w := .W64) (.jmp (.reg (r64 .r11)) false)],
       tr t n ++ tr f (n + 1))
  | .ret v => ((match v with | some (_, v) => c.ldV .rax v | none => []) ++ epilogue c.toFCtx, [])
  | .trap => ([i64 (w := .W64) .ud2], [])

end VerifiedCC.Backend.X64
