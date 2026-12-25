/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Frame
import VerifiedCCSpec.Compile.Error
import X86Asm.Atomic.Code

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
its trampolines' (`trampLabel`), its volatile accesses' (`volLabel`,
`v<block>v<position>`), its end (`endLabel`) and, in a PIC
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

/-- The local label of instruction `j` of block `l` of function `fi`, a
volatile access: just before its access instruction (`SCtx.instrAt`), the
label of its entry in the unit's table of volatile accesses
(`Link.Component.vols`, `Emit.unitVols`). -/
def volLabel (o : Opts) (fi : Nat) (l : IR.Label) (j : Nat) : String :=
  s!".Lv{encTag o.unitTag}_{fi}_v{l}v{j}"

/-- The local label of the `cmpxchg` loop of instruction `j` of block
`l` of function `fi` (an `Mx.Instr.aloop`): its retry point
(`SCtx.instrAt`). -/
def loopLabel (o : Opts) (fi : Nat) (l : IR.Label) (j : Nat) : String :=
  s!".Lv{encTag o.unitTag}_{fi}_r{l}v{j}"

/-- The local label of the end of the `cmpxchg` loop of instruction `j`
of block `l` of function `fi` (`loopLabel`'s), where it exits. -/
def loopEndLabel (o : Opts) (fi : Nat) (l : IR.Label) (j : Nat) : String :=
  s!".Lv{encTag o.unitTag}_{fi}_d{l}v{j}"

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
  /-- The function's result class (`Mx.Func.rflt`; `true`: SSE, returned
  in `%xmm0`). -/
  rflt : Bool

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
    | .sym g => [leaLabel .rcx (symLabel c.o g)]
    | .regSave => leaRsp .rcx (c.fr.rspOff (c.fr.va.getD 0))
    | .inArgs => leaRsp .rcx (c.fr.rspOff 0)) ++
  (match a.index with
    | some (v, sc) => c.ldV .rdx v ++
        [i64 (.lea (r64 .rcx) { base := some (.reg .rcx), idx := some ⟨.rdx, scaleW sc⟩, disp := .int64 0 })]
    | none => []) ++
  (if a.disp = 0 then []
   else if fits32 a.disp then [i64 (.lea (r64 .rcx) (atReg .rcx a.disp))]
   else ldImm .rdx (BitVec.ofInt 64 a.disp) ++ [i64 (.add (.reg (r64 .rcx)) (.reg (r64 .rdx)))])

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

/-! ### Floating point

A floating value lives in a 64-bit home like any other (binary32
zero-extended, docs/design/FLOATS.md, section 9). A floating instruction
loads its first operand into `rax` and its second, if any, into `rcx`; its
core leaves the result in `rax`, which is stored to the destination's
home. The SSE cores use `%xmm13`-`%xmm15` as scratch: an operand moves in
by `movq` (or is converted from a general register by `cvtsi2s*`), and a
result moves back by `movd`, which zero-extends a binary32 result, or
`movq` (or is converted into a general register by `cvtts*2si`); a
comparison's result comes from the flags, and `fneg` and a same-format
`fcvt` use general registers only.
`%xmm13`-`%xmm15` are the only vector registers these sequences write,
and none is live after its instruction's sequence; the others emission
writes are the ABI's, `%xmm0`-`%xmm7`, just before a `call` (`sseMoves`)
and `%xmm0` just before an epilogue (`SCtx.term`'s `ret`). Every SSE
instruction has register operands only, so no SSE memory operand, and no
alignment, arises. `isse` and `toX` are in `Frame.lean`. -/

/-- The SSE scratch registers. -/
def x13 : AvxReg .W128 := .xmm .mm13
def x14 : AvxReg .W128 := .xmm .mm14
def x15 : AvxReg .W128 := .xmm .mm15

/-- The `Mx` width of a format's bits. -/
def fbits : C.FFmt → Bits
  | .f32 => .b32
  | .f64 => .b64

/-- `R :=` the low lane of `x` in format `f`, zero-extended (`movd`, `movq`). -/
def ofX (f : C.FFmt) (R : Reg64) (x : AvxReg .W128) : Directive :=
  match f with
  | .f32 => isse (.movOut .W32 (.reg (r32 R)) x)
  | .f64 => isse (.movOut .W64 (.reg (r64 R)) x)

/-- The arithmetic instruction `d := d op s` in format `f`. -/
def fbinOp (f : C.FFmt) (op : FBin) (d s : AvxReg .W128) : AvxOperation .W128 :=
  match f, op with
  | .f32, .add => .addss d (.avx s) | .f32, .sub => .subss d (.avx s)
  | .f32, .mul => .mulss d (.avx s) | .f32, .div => .divss d (.avx s)
  | .f64, .add => .addsd d (.avx s) | .f64, .sub => .subsd d (.avx s)
  | .f64, .mul => .mulsd d (.avx s) | .f64, .div => .divsd d (.avx s)

/-- `ucomiss`/`ucomisd a, b`. -/
def ucomiOp (f : C.FFmt) (a b : AvxReg .W128) : AvxOperation .W128 :=
  match f with
  | .f32 => .ucomiss a (.avx b)
  | .f64 => .ucomisd a (.avx b)

/-- `cvtsi2ss`/`cvtsi2sd x, R` from 64 bits. -/
def cvtsiOp (f : C.FFmt) (x : AvxReg .W128) (R : Reg64) : AvxOperation .W128 :=
  match f with
  | .f32 => .cvtsi2ss .W64 x (.reg (r64 R))
  | .f64 => .cvtsi2sd .W64 x (.reg (r64 R))

/-- `cvttss2si`/`cvttsd2si R, x` into 64 bits. -/
def cvttOp (f : C.FFmt) (R : Reg64) (x : AvxReg .W128) : AvxOperation .W128 :=
  match f with
  | .f32 => .cvttss2si .W64 (r64 R) (.avx x)
  | .f64 => .cvttsd2si .W64 (r64 R) (.avx x)

/-- The sign bit of format `f`. -/
def signBit : C.FFmt → BitVec 64
  | .f32 => 0x80000000
  | .f64 => 0x8000000000000000

/-- `2 ^ 63` in format `f`. -/
def two63 : C.FFmt → BitVec 64
  | .f32 => 0x5F000000
  | .f64 => 0x43E0000000000000

/-- `rax := rax op rcx` in format `f`. -/
def fbinCore (f : C.FFmt) (op : FBin) : Code :=
  [toX x14 .rax, toX x15 .rcx, isse (fbinOp f op x14 x15), ofX f .rax x14]

/-- `rax := -rax` in format `f`: the sign bit flipped (`xor` at the
format's width, which zero-extends a binary32 result). -/
def fnegCore (f : C.FFmt) : Code := ldImm .rcx (signBit f) ++ aluCore .xor (fbits f)

/-- `rax :=` `rax` converted from format `f` to `f'`. -/
def fcvtCore (f f' : C.FFmt) : Code :=
  match f, f' with
  | .f32, .f64 => [toX x14 .rax, isse (.cvtss2sd x14 (.avx x14)), ofX .f64 .rax x14]
  | .f64, .f32 => [toX x14 .rax, isse (.cvtsd2ss x14 (.avx x14)), ofX .f32 .rax x14]
  | f, _ => zext (fbits f) .rax

/-- `rax :=` the unsigned 64-bit `rax` in format `f`, branch-free: below
`2 ^ 63` the signed conversion; otherwise the conversion of
`h = (n >> 1) | (n & 1)`, doubled (lean-verified-asm's
`Builtin.u64ToFloat`, with `cmov` for its branch). -/
def u64ToFltCore (f : C.FFmt) : Code :=
  [i64 (w := .W32) (.mov (.reg (r32 .rcx)) (.reg (r32 .rax))),
   i64 (w := .W32) (.and (.reg (r32 .rcx)) (.imm (.int64 1))),
   i64 (w := .W64) (.add (.reg (r64 .rcx)) (.reg (r64 .rcx))),
   i64 (w := .W64) (.or (.reg (r64 .rcx)) (.reg (r64 .rax))),
   i64 (w := .W64) (.shr (.reg (r64 .rcx)) (.imm8 (.int64 1))),
   i64 (w := .W64) (.test (.reg (r64 .rax)) (.reg (r64 .rax))),
   i64 (w := .W64) (.cmovcc .ns (r64 .rcx) (.reg (r64 .rax))),
   isse (cvtsiOp f x14 .rcx),
   isse (.movq x15 x14),
   isse (fbinOp f .add x15 x14),
   ofX f .rcx x14,
   ofX f .rdx x15,
   i64 (w := .W64) (.test (.reg (r64 .rax)) (.reg (r64 .rax))),
   i64 (w := .W64) (.cmovcc .s (r64 .rcx) (.reg (r64 .rdx))),
   movReg .rax .rcx]

/-- `rax :=` the `w`-bit integer `rax` of signedness `s` in format `f`:
extended to 64 bits, then the signed 64-bit conversion, except for an
unsigned 64-bit integer (`u64ToFltCore`). -/
def itofCore (w : Bits) (s : Bool) (f : C.FFmt) : Code :=
  if s then sextRax w ++ [isse (cvtsiOp f x14 .rax), ofX f .rax x14]
  else if w = .b64 then u64ToFltCore f
  else zext w .rax ++ [isse (cvtsiOp f x14 .rax), ofX f .rax x14]

/-- `rax :=` `rax` in format `f` as an unsigned 64-bit integer, where
that is defined, branch-free: the signed conversion below `2 ^ 63`,
otherwise that of `x - 2 ^ 63` with the top bit flipped
(lean-verified-asm's `Builtin.floatToU64`). -/
def fltToU64Core (f : C.FFmt) : Code :=
  [toX x14 .rax] ++ ldImm .rcx (two63 f) ++
  [toX x15 .rcx, isse (.movq x13 x14), isse (fbinOp f .sub x13 x15), isse (cvttOp f .rcx x13)] ++
  ldImm .rdx immSpecial ++
  [i64 (w := .W64) (.xor (.reg (r64 .rcx)) (.reg (r64 .rdx))),
   isse (cvttOp f .rax x14),
   isse (ucomiOp f x14 x15),
   i64 (w := .W64) (.cmovcc .nc (r64 .rax) (.reg (r64 .rcx)))]

/-- `rax :=` `rax` in format `f` truncated to a `w`-bit integer of
signedness `s`, where that is defined: the 64-bit truncation, whose low
`w` bits are the result, except to an unsigned 64-bit integer
(`fltToU64Core`). -/
def ftoiCore (f : C.FFmt) (w : Bits) (s : Bool) : Code :=
  if !s && w = .b64 then fltToU64Core f
  else [toX x14 .rax, isse (cvttOp f .rax x14)] ++ zext w .rax

/-- The flag tests of a floating comparison after `ucomis a, b` (or
`b, a` for `<` and `<=`, `fcmpSwap`): `seta`/`setae`, or for `==` and
`!=` the parity flag too, since an unordered result sets ZF. Leaves the
result in `al`. -/
def fcmpSet : Cmp → Code
  | .gt | .lt => [i64 (w := .W8) (.setcc .a (.reg (rw .W8 .rax)))]
  | .ge | .le => [i64 (w := .W8) (.setcc .nc (.reg (rw .W8 .rax)))]
  | .eq => [i64 (w := .W8) (.setcc .z (.reg (rw .W8 .rax))), i64 (w := .W8) (.setcc .np (.reg (rw .W8 .rcx))),
            i64 (w := .W8) (.and (.reg (rw .W8 .rax)) (.reg (rw .W8 .rcx)))]
  | .ne => [i64 (w := .W8) (.setcc .nz (.reg (rw .W8 .rax))), i64 (w := .W8) (.setcc .p (.reg (rw .W8 .rcx))),
            i64 (w := .W8) (.or (.reg (rw .W8 .rax)) (.reg (rw .W8 .rcx)))]

/-- Whether a comparison compares its operands swapped. -/
def fcmpSwap : Cmp → Bool
  | .lt | .le => true
  | _ => false

/-- `rax := (rax op rcx) ? 1 : 0` in format `f`. -/
def fsetccCore (f : C.FFmt) (op : Cmp) : Code :=
  [toX x14 .rax, toX x15 .rcx, isse (if fcmpSwap op then ucomiOp f x15 x14 else ucomiOp f x14 x15)] ++
  fcmpSet op ++ zext .b8 .rax

/-! ### Atomics -/

/-- The asm library's memory order of a C memory order. -/
def atomOrder : LeanCFrontend.Ast.MemOrder → X86Asm.Atomic.Order
  | .relaxed => .relaxed | .consume => .consume | .acquire => .acquire
  | .release => .release | .acqRel => .acqRel | .seqCst => .seqCst

/-- The asm library's read-modify-write operation of a locked one. -/
def atomOp : Mx.LockOp → X86Asm.Atomic.RmwOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .xor => .xor

/-- The atomic object's operand: `[rcx]`, where `SCtx.addr` leaves its
address. -/
def atomAt : X86Asm.Block.Addr := ⟨.rcx, 0⟩

/-- An atomic fetch-add or fetch-sub at width `w` on `[rcx]`, the source
in `rax`, which gets the old value: `lock xadd`
(`X86Asm.Atomic.fetchAddProg`), after `neg` for a subtraction
(`fetchSubProg`). -/
def xaddCore (sub : Bool) (w : Bits) : Code :=
  if sub then X86Asm.Atomic.fetchSubProg (kw w) atomAt .rax else X86Asm.Atomic.fetchAddProg (kw w) atomAt .rax

/-- The operation of a `cmpxchg` loop's body: `r11 := r11 op r10`, at
64 bits (the loop's `cmpxchg` stores the low bits, which agree). -/
def loopAlu : Mx.LockOp → Directive
  | .add => i64 (w := .W64) (.add (.reg (r64 .r11)) (.reg (r64 .r10)))
  | .sub => i64 (w := .W64) (.sub (.reg (r64 .r11)) (.reg (r64 .r10)))
  | .and => i64 (w := .W64) (.and (.reg (r64 .r11)) (.reg (r64 .r10)))
  | .or => i64 (w := .W64) (.or (.reg (r64 .r11)) (.reg (r64 .r10)))
  | .xor => i64 (w := .W64) (.xor (.reg (r64 .r11)) (.reg (r64 .r10)))

/-- The `cmpxchg` loop of an `aloop` at width `w` on `[rcx]`, the
source in `rax`, the retry point `lr` and the exit `le`: the source to
`r10`; the object's old value, zero-extended, to `rax` (`loadAt`);
`lr:`; `r11 := rax op r10` (`loopAlu`); `lock cmpxchg r11, (rcx)` at
width `w`; then the back edge as `SCtx.term`'s branches take theirs,
by an indirect jump (the target model refuses a `jcc`, whose size the
layout decides, `layoutBranch`): `lea lr, r11`; `lea le, rdx`;
`cmovne r11, rdx`; `jmp *rdx`; `le:`. A failed `cmpxchg` leaves the
object's value in `rax`'s low `w` bits, which the retry uses. It leaves
the old value in `rax`'s low `w` bits. Under IBT (milestone 11,
docs/design/HARDENING.md C1a) the `jmp *rdx` is one of the
register-indirect jumps within a function that become `notrack`, like
the branches', so neither label is a tracked destination or needs an
`endbr64`. That holds when the run time enables `notrack`
(Q10 (b)); with it disabled the jump is tracked, and the fault is
raised at whichever label it lands on, neither starting with an
`endbr64` (C1a). -/
def loopCore (op : Mx.LockOp) (w : Bits) (lr le : String) : Code :=
  movReg .r10 .rax :: loadAt w .rax ++
  [.label lr, movReg .r11 .rax, loopAlu op, X86Asm.Atomic.cmpxchgIns (kw w) atomAt .r11, leaLabel .r11 lr,
    leaLabel .rdx le, i64 (w := .W64) (.cmovcc .nz (r64 .rdx) (.reg (r64 .r11))),
    i64 (w := .W64) (.jmp (.reg (r64 .rdx)) false), .label le]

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
  | .call f args ret => callSeq c.toFCtx (callLabel c.o c.fns f) args ret
  | .callInd f args ret => callIndSeq c.toFCtx f args ret
  | .fbin f op d a b => c.ldV .rcx b ++ c.ldV .rax a ++ fbinCore f op ++ c.stV d .rax
  | .fneg f d a => c.ldV .rax a ++ fnegCore f ++ c.stV d .rax
  | .fcvt f f' d a => c.ldV .rax a ++ fcvtCore f f' ++ c.stV d .rax
  | .itof w s f d a => c.ldV .rax a ++ itofCore w s f ++ c.stV d .rax
  | .ftoi f w s d a => c.ldV .rax a ++ ftoiCore f w s ++ c.stV d .rax
  | .fsetcc f op d a b => c.ldV .rcx b ++ c.ldV .rax a ++ fsetccCore f op ++ c.stV d .rax
  -- The truth value: `a != +0.0`.
  | .ftest f d a => ldImm .rcx 0 ++ c.ldV .rax a ++ fsetccCore f .ne ++ c.stV d .rax
  -- Volatile accesses: `mov`'s and `store`'s sequences. The volatile
  -- access, of exactly its width, is the load's read of `a` and the
  -- store's final write of `a`; a store's memory source is an ordinary
  -- read before it, and the homes' reads and writes are ordinary.
  | .vload w d a => c.ldOp w .rax (.mem a) ++ zext w .rax ++ c.stV d .rax
  | .vstore w a s => c.ldOp w .rax s ++ c.addr a ++ storeAt w
  -- The dynamic stack (docs/design/VLA.md section 5.3) has no sequence
  -- yet: the public `emit` refuses a unit containing one
  -- (`Emit.NoDynForms`) until 7b composes it with the dynamic frame's
  -- emission.
  | .dynAlloc .. | .alloca .. | .release .. => []
  -- Atomics (docs/design/ATOMICS.md, section 4): the source into `rax`,
  -- the address into `rcx`, then `X86Asm.Atomic`'s directives on `[rcx]`;
  -- a result, the old value, comes back in `rax` and is zero-extended.
  -- A load is `mov`'s sequence.
  | .aload w d a => c.ldOp w .rax (.mem a) ++ zext w .rax ++ c.stV d .rax
  | .astore w o a s => c.ldV .rax s ++ c.addr a ++ X86Asm.Atomic.storeProg (kw w) (atomOrder o) atomAt .rax
  | .axchg w d a s =>
      c.ldV .rax s ++ c.addr a ++ X86Asm.Atomic.exchangeProg (kw w) atomAt .rax ++ zext w .rax ++ c.stV d .rax
  | .axadd sub w d a s => c.ldV .rax s ++ c.addr a ++ xaddCore sub w ++ zext w .rax ++ c.stV d .rax
  | .alock op w a s => c.ldV .rax s ++ c.addr a ++ X86Asm.Atomic.rmwProg (kw w) (atomOp op) atomAt .rax
  | .afence => X86Asm.Atomic.fenceProg .seqCst
  -- A `cmpxchg`-loop read-modify-write (PR A7) has its code at its
  -- position only (`instrAt` makes its loop's retry and exit labels
  -- from the position).
  | .aloop .. => []

/-- The code of instruction `j` of block `l`: `SCtx.instr`'s, with, for
a volatile access, its label (`volLabel`) just before the access
instruction (the load's read, the store's final write), and for an
`aloop` its `cmpxchg` loop (`loopCore`), with its retry and exit labels
(`loopLabel`, `loopEndLabel`) at its position. -/
def SCtx.instrAt (c : SCtx) (l : IR.Label) (j : Nat) : Mx.Instr → Code
  | .vload w d a => c.addr a ++ .label (volLabel c.o c.fi l j) :: loadAt w .rax ++ zext w .rax ++ c.stV d .rax
  | .vstore w a s => c.ldOp w .rax s ++ c.addr a ++ .label (volLabel c.o c.fi l j) :: storeAt w
  | .aloop op w d a s =>
      c.ldV .rax s ++ c.addr a ++ loopCore op w (loopLabel c.o c.fi l j) (loopEndLabel c.o c.fi l j) ++
        zext w .rax ++ c.stV d .rax
  | i => c.instr i

/-- The code of the instructions `is` of block `l`, the first numbered
`j` (a `flatMap` over `zipIdx`, both tail-recursive in the compiled
code, so a long block does not deepen the host stack;
`SCtx.bodyFrom_cons` is its recursion equation). -/
def SCtx.bodyFrom (c : SCtx) (l : IR.Label) (j : Nat) (is : List Mx.Instr) : Code :=
  (is.zipIdx j).flatMap fun p => c.instrAt l p.2 p.1

@[simp] theorem SCtx.bodyFrom_nil (c : SCtx) (l : IR.Label) (j : Nat) : c.bodyFrom l j [] = [] := rfl

theorem SCtx.bodyFrom_cons (c : SCtx) (l : IR.Label) (j : Nat) (i : Mx.Instr) (is : List Mx.Instr) :
    c.bodyFrom l j (i :: is) = c.instrAt l j i ++ c.bodyFrom l (j + 1) is := by
  simp [SCtx.bodyFrom, List.zipIdx_cons]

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
  | .ret v => (retLd c.toFCtx c.rflt v ++ epilogue c.toFCtx, [])
  | .trap => ([i64 (w := .W64) .ud2], [])

end VerifiedCC.Backend.X64
