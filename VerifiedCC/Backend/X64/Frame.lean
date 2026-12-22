/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Alloc
import VerifiedCC.Bridge.Layout

/-!
# Frames and System V calls (lane E's own, until the asm library's)

Milestone 3 (`docs/design/COMPILER-ARCH.md`, *Assignment and emission*).
The frame layout of a function under an assignment, the prologue, the
epilogue and the System V call sequence, as Kraken directives. They move
to the asm library's proved frames and calls (kim-em/lean-verified-asm
milestone 5, `Frame.enter`/`Frame.leave`) once those are on its `main`.
The frame's shape is defined in this file; `Emit.funcItems` also relies
on it: when `cfiFits` holds it splits the emitted code at the prologue
and the epilogues to interleave the CFI (`prologueCfi`, `epilogueCfi`),
and otherwise emits the code as it is. The switch touches both.

## The frame

The frame base `B` is the caller's `rsp` at its `call` (a multiple of 16
by the System V ABI). Offsets are below `B`; an object at offset `o`
lies at `B - o`, which is `rsp + (size - o)` during the body:

```
[B - 8, B)                 the return address
[B - 16, B - 8)            the canary, in a protected function's frame only
slots                      each at a multiple of its alignment (at most 16), in order
register save area         a variadic function's only: 176 bytes at a multiple of 16 (`vaEnd`)
saved registers            8 bytes each: the callee-saved registers the assignment uses
spill slots                8 bytes each, spill slot k at spillBase + 8 (k + 1)
edge buffer                8 bytes each: the parallel moves of block arguments
outgoing argument area     `outAreaOf f` bytes (`outArea`, 128, if `callsOut f`: a call out, any call passing more than six arguments, or a direct call through a variadic prototype, `callsVa`)
B - size                   rsp during the body; size is a multiple of 16
```

So `rsp` is 16-byte aligned at every `call` in the body. Every byte below
the return address that is not a slot is emission's own (the flat
semantics treats it as reserved), except a variadic function's register
save area and, while it runs a variadic callee, the overflow area at the
bottom of its outgoing argument area (the flat semantics' `inVa` and
`inOut`), which the environment may read as the C semantics allows. In a protected frame the canary's
bytes are emission's own too; the flat semantics' projection (`frameOf`)
is of the unprotected frame today, so the flat model's slot offsets are
those of the unprotected layout until protection is wired into emission
(P2b1).

A protected function's frame (`Frame.ofFunc f a true`, milestone 11's
stack protector, docs/design/HARDENING.md, P2a) has the canary's 8 bytes
directly below the return address, above every slot, so a write that
proceeds upward from inside a slot past its end reaches the canary
before the return address (nothing else is claimed: an out-of-bounds
write may skip it, C17 6.5.6p8). The slots are laid out from offset 16
instead of 8; the rest of the layout follows as before. An unprotected
frame (`Frame.ofFunc f a`, `prot = false`) is today's, byte for byte;
emission builds only unprotected frames today, and protection is wired
into it with P2b1 (the mode itself comes with P1).

## Code

* Prologue: `sub rsp, k` in steps of at most 4096 bytes, each followed by
  the probe `cmp byte [rsp], 0`, so that running out of stack faults in
  the guard (at least 4096 bytes, `guardSize`) by a stack access, as the
  spike does; then the saves; then, in a variadic function, the register
  save area's spill (`vaSpill`: `rdi`..`r9`, then `%xmm0`-`%xmm7` by
  `movaps`); then the parameters from their registers
  (`paramSrcs`: the INTEGER ones from `rdi`, `rsi`, `rdx`, `rcx`, `r8`,
  `r9`, the SSE ones from `%xmm0`-`%xmm7`) into their virtual registers'
  homes, the low bits of their widths zero-extended; then the INTEGER
  parameters past the sixth (`stackParams`, `stackParamMove`), each
  loaded at its width from its eightbyte at entry `rsp + 8 + 8 j`, which
  is `rsp + size + 8 j` after the prologue's `sub`, through `rcx` and
  `rax` into its home.
* Epilogue: the restores, `add rsp, size - 8` in steps below `2^31`,
  `ret`; before it the result into `rax`, and an SSE one also into
  `%xmm0` (`retLd`).
* Call: the INTEGER arguments past the sixth on the stack (`stackArgs`),
  each other INTEGER argument's 64 bits into its register, an 8- or
  16-bit one then extended to 32 bits by its signedness (`argExt`), for
  a call through a register the target into `r10`, each SSE argument
  into its `%xmm` register (`sseMoves`), `%al` the number of SSE
  arguments (`alSet`), `call f`, the result from `rax` or `%xmm0`,
  zero-extended from its width, into its home (`callRet`). Before the call only caller-saved
  registers are written, so the callee-saved ones survive the callee
  (psABI §3.2.1); the result's store after it may write any home.

Every frame offset and immediate has a general lowering: a frame offset
that does not fit a signed 32-bit displacement goes through a scratch
register (`ldRsp`, `stRsp`, `leaRsp`, as a 64-bit immediate: offsets
are taken modulo `2 ^ 64`), so a frame offset below `2 ^ 64` need not
fit the instruction's signed 32-bit displacement. That is about
instructions only: at run time a large frame can still exhaust the
stack, which the prologue's probes turn into a fault in the guard
(above), under the premises of `Proof.Emit.grow_fault`. A label's PC-relative displacement has none: a direct call (`relTo`) and
the RIP-relative `lea` of a label (`leaLabel`, which the code's branches
use: a block or trampoline address loaded, then an indirect jump) keep a
signed 32-bit field. The assembler refuses a locally resolved
displacement out of that range; one it leaves to the linker as a
relocation (a call to an external symbol, `R_X86_64_PLT32`) fails at
the link instead (docs/COMPLETENESS.md, *Failures at their own
boundaries*).
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR

/-- Kraken directives. -/
abbrev Code := List Directive

/-- A general-purpose instruction at 64-bit address size, operand width `w`. -/
def i64 {w : Width} (op : Operation w) : Directive := .instr (.regular .W64 w op false)

def r64 (r : Reg64) : Reg .W64 := .low r .W64
def r32 (r : Reg64) : Reg .W32 := .low r .W32

/-- The Kraken width of an `Mx` width. -/
def kw : Bits → Width
  | .b8 => .W8 | .b16 => .W16 | .b32 => .W32 | .b64 => .W64

/-- `[B + d]` for a register `B`. -/
def atReg (B : Reg64) (d : Int) : AddrExpr :=
  { base := some (.reg B), idx := none, disp := .int64 (Int64.ofInt d) }

/-- `[B + I]`. -/
def atRegIdx (B I : Reg64) : AddrExpr :=
  { base := some (.reg B), idx := some ⟨I, .W8⟩, disp := .int64 0 }
-- (Kraken's `AddrIndex.scale` is the scale as a width: `.W8` is 1 byte.)

/-- Whether a displacement fits a sign-extended 32-bit field. Irreducible: unfolding it makes the elaborator compare `2 ^ 31` bounds step by step (see Proof/Emit/Home). -/
@[irreducible] def fits32 (d : Int) : Bool := decide (-2 ^ 31 ≤ d) && decide (d < 2 ^ 31)

/-- `mov R, v` (the encoder picks `movabs` when `v` needs it). -/
def movImm (R : Reg64) (v : BitVec 64) : Directive :=
  i64 (.mov (.reg (r64 R)) (.imm (.int64 (Int64.ofBitVec v))))

/-- `Int64.minValue` (`2^63`), which the asm library could not print before
lean-verified-asm 076f3f98. It prints now; `ldImm` keeps the two-instruction
form, which is still correct. -/
def immSpecial : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)

/-- `R := v`: `mov R, v`, or for `v = 2^63`, `mov R, 2^63 - 1; not R` (a
workaround from before the asm library could print `2^63`; both forms are
valid now). -/
def ldImm (R : Reg64) (v : BitVec 64) : Code :=
  if v = immSpecial then [movImm R (~~~ v), i64 (.not (.reg (r64 R)))] else [movImm R v]

/-- `mov R, S`. -/
def movReg (R S : Reg64) : Directive := i64 (.mov (.reg (r64 R)) (.reg (r64 S)))

/-- `R := rsp + n`. A large `n` goes through `R` (`ldImm`; offsets are taken modulo `2 ^ 64`). -/
def leaRsp (R : Reg64) (n : Nat) : Code :=
  if fits32 n then [i64 (.lea (r64 R) (atReg .rsp n))]
  else ldImm R (BitVec.ofNat 64 n) ++ [i64 (.add (.reg (r64 R)) (.reg (r64 .rsp)))]

/-- `R := [rsp + n]` (64 bits). A large `n` goes through `R` itself
(`ldImm`). -/
def ldRsp (R : Reg64) (n : Nat) : Code :=
  if fits32 n then [i64 (.mov (.reg (r64 R)) (.mem (atReg .rsp n)))]
  else ldImm R (BitVec.ofNat 64 n) ++ [i64 (.mov (.reg (r64 R)) (.mem (atRegIdx .rsp R)))]

/-- The scratch register for the index of a large store offset. -/
def storeScratch : Reg64 := .r11

/-- `[rsp + n] := R` (64 bits). A large `n` goes through `r11`
(`ldImm`; `R ≠ r11` at every use). -/
def stRsp (n : Nat) (R : Reg64) : Code :=
  if fits32 n then [i64 (.mov (.mem (atReg .rsp n)) (.reg (r64 R)))]
  else ldImm storeScratch (BitVec.ofNat 64 n) ++
        [i64 (.mov (.mem (atRegIdx .rsp storeScratch)) (.reg (r64 R)))]

/-- Round `n` up to a multiple of `a` (`a > 0`). -/
def roundUp (n a : Nat) : Nat := (n + a - 1) / a * a

/-- The alignment emission gives a slot: its own when it divides 16,
else 16 (the frame base is only 16-byte aligned; the first slice has no
over-aligned objects). -/
def slotAlign (al : Nat) : Nat := if 0 < al ∧ 16 % al = 0 then al else 16

/-- The callee-saved registers an assignment uses for a function. -/
def usedSaved (f : Mx.Func) (a : Assignment) : List Reg64 :=
  allocatable.filter fun r => f.vregs.any fun v => a.loc v == .reg r

/-- The number of spill slots: one more than the largest spill index used. -/
def spillCount (f : Mx.Func) (a : Assignment) : Nat :=
  f.vregs.foldl (fun n v => match a.loc v with | .spill k => max n (k + 1) | .reg _ => n) 0

/-- The most arguments any edge of the function passes. -/
def edgeCount (f : Mx.Func) : Nat :=
  f.blocks.foldl (fun n (_, b) => match b.term with
    | .jmp e => max n e.args.length
    | .br _ _ _ _ t e => max n (max t.args.length e.args.length)
    | .ret _ | .trap => n) 0

/-- The bytes of the outgoing argument area: 128, the target model's
`Open.argWindow` (`VerifiedCC.Proof.Emit.outArea_eq`). During a call
out, the environment may change the `Open.argWindow` bytes above the
call's return slot (the callee owns its stack arguments, psABI
§3.2.3), so a function that may call out keeps nothing there: the area
is the frame's bottom, `[rsp, rsp + outArea)` during the body, and it
holds only the stack arguments of the call being made. -/
def outArea : Nat := 128

/-- The function has the outgoing argument area: it may call out (an
indirect call, or a direct call of an external-linkage symbol other than
itself: the environment's argument window, `Open.argWindow`; a call of a
function of the units, `Mx.Step.callInt`, needs no window, but which of
them that is lies outside the unit; a call of an internal-linkage symbol
is of the unit's own function, as `Mx.Step.callExt` asks
`f.internal = false`), or it has a direct call passing more than six
arguments, of any function and of any classes (an allocation condition
counting all arguments, conservative: a call of eight `double`s and an
`int` passes everything in registers), whose INTEGER arguments past the
sixth go in the area, where the callee reads its INTEGER parameters
past the sixth (`prologue`), or it has a direct call through a
variadic prototype (`Mx.Func.callsVa`, varargs-defs 1a-ii): a variadic
callee of the units has its overflow area at the caller's stack pointer,
in the area. -/
def callsOut (f : Mx.Func) : Bool :=
  (f.blocks.any fun (_, b) => b.body.any fun
    | .call g args _ => (!g.internal && g != f.name) || decide (6 < args.length)
    | .callInd _ _ _ => true
    | _ => false) || f.callsVa

/-- The function's outgoing argument area: `outArea` bytes if
`callsOut` (a call that may leave the units, any call passing more
than six arguments, or a direct call through a variadic prototype,
`callsVa`), else none, by the calculation the flat layout
shares (`Bridge.outAreaFor`). -/
def outAreaOf (f : Mx.Func) : Nat := Bridge.outAreaFor (callsOut f)

/-- Lay the slots out below `cur`: each slot's offset, and the new extent. -/
def layoutSlots : Nat → List SlotDecl → List (SlotId × Nat) × Nat
  | cur, [] => ([], cur)
  | cur, s :: ss =>
    let off := roundUp (cur + s.size) (slotAlign s.align)
    let (rest, e) := layoutSlots off ss
    ((s.id, off) :: rest, e)

/-- The offset below the frame base from which the slots are laid out:
past the return address, and past the canary in a protected frame. -/
def slotStart (prot : Bool) : Nat := if prot then 16 else 8

/-- The frame emission gives a function under an assignment. -/
structure Frame where
  /-- Bytes from the frame base to `rsp` during the body; a multiple of 16. -/
  size : Nat
  /-- Each slot's offset below the frame base. -/
  slots : List (SlotId × Nat)
  /-- The saved callee-saved registers, with their offsets. -/
  saves : List (Reg64 × Nat)
  /-- The offset below the frame base of the end of the save area; spill
  slot `k` is at `spillBase + 8 (k + 1)`. -/
  spillBase : Nat
  /-- Spill slots in the frame. -/
  spills : Nat
  /-- The offset below the frame base of the end of the spill area; edge
  buffer entry `j` is at `edgeBase + 8 (j + 1)`. -/
  edgeBase : Nat
  /-- The canary's offset below the frame base, in a protected frame:
  it occupies `[B - 16, B - 8)`. -/
  canary : Option Nat
  /-- A variadic function's register save area's offset below the frame
  base (`vaEnd`): it occupies `[B - r, B - r + 176)`, where the prologue
  spills `%rdi`-`%r9` and `%xmm0`-`%xmm7`; `none` for any other function. -/
  va : Option Nat := none

/-- The end, below the frame base, of the slots ending at `cur` and of a
variadic function's register save area after them (varargs-defs 1a-ii:
`C.vaRegSaveSize` bytes, its offset `vaEnd f cur` a multiple of 16, so
that the prologue's `movaps` spills are aligned); `cur` for a function
that is not variadic. -/
def vaEnd (f : Mx.Func) (cur : Nat) : Nat :=
  if f.va.isSome then roundUp (cur + C.vaRegSaveSize) 16 else cur

/-- The frame of `f` under `a`, protected (with the canary) if `prot`. -/
def Frame.ofFunc (f : Mx.Func) (a : Assignment) (prot : Bool := false) : Frame :=
  let (slots, cur) := layoutSlots (slotStart prot) f.slots
  let sv := usedSaved f a
  let saveBase := roundUp (vaEnd f cur) 8
  let saves := sv.zipIdx.map fun (r, i) => (r, saveBase + 8 * (i + 1))
  let spillBase := saveBase + 8 * sv.length
  let spills := spillCount f a
  let edgeBase := spillBase + 8 * spills
  { size := roundUp (edgeBase + 8 * edgeCount f + outAreaOf f) 16, slots, saves, spillBase, spills, edgeBase,
    canary := if prot then some 16 else none, va := if f.va.isSome then some (vaEnd f cur) else none }

/-- The frame layout the flat semantics sees (`Bridge.FrameLayout`). -/
def frameOf (f : Mx.Func) (a : Assignment) : Bridge.FrameLayout :=
  let fr := Frame.ofFunc f a
  { size := fr.size, slotOff := fun s => fr.slots.lookup s, outArea := outAreaOf f, vaOff := fr.va }

/-- The `rsp`-relative offset of an object at offset `o` below the frame base. -/
def Frame.rspOff (fr : Frame) (o : Nat) : Nat := fr.size - o

def Frame.spillOff (fr : Frame) (k : Nat) : Nat := fr.rspOff (fr.spillBase + 8 * (k + 1))
def Frame.edgeOff (fr : Frame) (j : Nat) : Nat := fr.rspOff (fr.edgeBase + 8 * (j + 1))

/-- What emission needs to know about the current function. -/
structure FCtx where
  fr : Frame
  a : Assignment

/-- `R := v` (all 64 bits of `v`'s home). -/
def FCtx.ldV (c : FCtx) (R : Reg64) (v : Mx.VReg) : Code :=
  match c.a.loc v with
  | .reg S => [movReg R S]
  | .spill k => ldRsp R (c.fr.spillOff k)

/-- `v := R` (all 64 bits). `R ≠ r11`. -/
def FCtx.stV (c : FCtx) (v : Mx.VReg) (R : Reg64) : Code :=
  match c.a.loc v with
  | .reg S => [movReg S R]
  | .spill k => stRsp (c.fr.spillOff k) R

/-- Zero-extend the low `w` bits of `R` to 64 bits (a 32-bit operation
already does). -/
def zext (w : Bits) (R : Reg64) : Code :=
  match w with
  | .b8 => [i64 (w := .W32) (.movzx (w' := .W8) (.reg (r32 R)) (.reg (.low R .W8)))]
  | .b16 => [i64 (w := .W32) (.movzx (w' := .W16) (.reg (r32 R)) (.reg (.low R .W16)))]
  | .b32 => [i64 (w := .W32) (.mov (.reg (r32 R)) (.reg (r32 R)))]
  | .b64 => []

/-- The stack-probe step: the guard is at least this large. -/
def guardSize : Nat := 4096

/-- `sub rsp, k; cmp byte [rsp], 0`: grow by `k ≤ guardSize` and probe. -/
def growStep (k : Nat) : Code :=
  [i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat k)))),
   i64 (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0)))]

/-- Grow the stack by `n` bytes, probing every step. -/
def grow (n : Nat) : Code :=
  if _h : n ≤ guardSize then (if n = 0 then [] else growStep n)
  else growStep guardSize ++ grow (n - guardSize)
termination_by n
decreasing_by unfold guardSize at *; omega

/-- The largest step of `shrink`. -/
def shrinkMax : Nat := 2 ^ 30

/-- Shrink the stack by `n` bytes: `add rsp, k` steps. -/
def shrink (n : Nat) : Code :=
  if _h : n ≤ shrinkMax then
    (if n = 0 then [] else [i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat n))))])
  else i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat shrinkMax)))) :: shrink (n - shrinkMax)
termination_by n
decreasing_by unfold shrinkMax at *; omega

/-- The System V integer argument registers, in order. -/
def argRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-! ### SSE arguments, parameters and results

System V passes an argument of class SSE (a `float` or `double`) in the
next free one of `%xmm0`-`%xmm7`, counting the SSE and INTEGER registers
apart, and returns an SSE result in `%xmm0` (psABI §3.2.3). A floating
value lives in a 64-bit home like any other (binary32 zero-extended), so
it moves between its home and its vector register through `rax`, by
`movq` (`toX`, `fromX`). Only the low 32 or 64 bits of an argument or
result register are meaningful: `movq` reads the low 64, and for a
binary32 value the zero-extension to its width discards bits 32-63, so
only the low 32 contribute to the value. -/

/-- An SSE instruction, at 64-bit address size. -/
def isse (op : AvxOperation .W128) : Directive := .instr (.avx .W64 .W128 op)

/-- `x :=` all 64 bits of `R` (`movq`). -/
def toX (x : AvxReg .W128) (R : Reg64) : Directive := isse (.movIn .W64 x (.reg (r64 R)))

/-- `R :=` the low 64 bits of `x` (`movq`). -/
def fromX (R : Reg64) (x : AvxReg .W128) : Directive := isse (.movOut .W64 (.reg (r64 R)) x)

/-- The System V SSE argument registers, `%xmm0`-`%xmm7`, in order. -/
def xmmRegs : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7]

/-- A call's INTEGER arguments, in order. -/
def intArgs (args : List Mx.Arg) : List Mx.Arg := args.filter (!·.flt)

/-- A call's SSE arguments, in order. -/
def sseArgs (args : List Mx.Arg) : List Mx.Arg := args.filter (·.flt)

/-- The register an argument or parameter is passed in. -/
inductive ArgSrc where
  | gpr (r : Reg64)
  | xmm (r : RegMm)
  deriving DecidableEq, Repr

/-- The registers of arguments of the classes `fl` (`true`: SSE), the
next INTEGER one being number `g` of `argRegs` and the next SSE one
number `k` of `xmmRegs`; `none` for an argument past its bank's
registers. -/
def argSrcsFrom : List Bool → Nat → Nat → List (Option ArgSrc)
  | [], _, _ => []
  | false :: fl, g, k => (argRegs[g]?.map .gpr) :: argSrcsFrom fl (g + 1) k
  | true :: fl, g, k => (xmmRegs[k]?.map .xmm) :: argSrcsFrom fl g (k + 1)

/-- The registers of arguments of the classes `fl`, one entry per
argument: an INTEGER argument past the sixth has none (it goes on the
stack, `stackArgs`), and so has an SSE one past the eighth (which
`Emit.callArgsOk` and `Emit.unitChecks` refuse). -/
def argSrcs (fl : List Bool) : List (Option ArgSrc) := argSrcsFrom fl 0 0

/-- The parameters `params` of the classes `fl` (`Mx.Func.pflt`) that
arrive in registers, each with its register. -/
def paramSrcs (params : List (Bits × Mx.VReg)) (fl : List Bool) : List ((Bits × Mx.VReg) × ArgSrc) :=
  (params.zip (argSrcs fl)).filterMap fun (p, o) => o.map (p, ·)

/-- `rax :=` the 64 bits of a parameter's register. -/
def srcMove : ArgSrc → Directive
  | .gpr r => movReg .rax r
  | .xmm r => fromX .rax (.xmm r)

/-- One parameter's move: `rax :=` its register, zero-extended from its
width, into its home. -/
def paramMove (c : FCtx) (q : (Bits × Mx.VReg) × ArgSrc) : Code :=
  srcMove q.2 :: zext q.1.1 .rax ++ c.stV q.1.2 .rax

/-- `R :=` the `w`-bit value at `[rcx]`, zero-extended (also `Seq`'s loads). -/
def loadAt (w : Bits) (R : Reg64) : Code :=
  match w with
  | .b8 => [i64 (w := .W32) (.movzx (w' := .W8) (.reg (r32 R)) (.mem (atReg .rcx 0)))]
  | .b16 => [i64 (w := .W32) (.movzx (w' := .W16) (.reg (r32 R)) (.mem (atReg .rcx 0)))]
  | .b32 => [i64 (w := .W32) (.mov (.reg (r32 R)) (.mem (atReg .rcx 0)))]
  | .b64 => [i64 (w := .W64) (.mov (.reg (r64 R)) (.mem (atReg .rcx 0)))]

/-- One stack parameter's move: `rax :=` the `w`-bit value at
`[rsp + n]`, zero-extended, through `rcx` (`leaRsp`, `loadAt`), into
`v`'s home. -/
def stackParamMove (c : FCtx) (w : Bits) (v : Mx.VReg) (n : Nat) : Code :=
  leaRsp .rcx n ++ loadAt w .rax ++ c.stV v .rax

/-- The INTEGER parameters among `params`, of the classes `fl`
(`Mx.Func.pflt`), in order. -/
def intParams (params : List (Bits × Mx.VReg)) (fl : List Bool) : List (Bits × Mx.VReg) :=
  (params.zip fl).filterMap fun (p, b) => if b then none else some p

/-- The parameters that arrive on the stack: the INTEGER ones past the
sixth (an SSE parameter is always in a register, at most eight,
`Emit.regsFit`). The `j`-th is in the caller's `j`-th outgoing eightbyte. -/
def stackParams (params : List (Bits × Mx.VReg)) (fl : List Bool) : List (Bits × Mx.VReg) :=
  (intParams params fl).drop argRegs.length

/-- `[rsp + n] := x` (all 128 bits, `movaps`: `rsp + n` must be 16-byte
aligned). A large `n` goes through `r11`, as `stRsp`. -/
def stRspX (n : Nat) (x : RegMm) : Code :=
  if fits32 n then [isse (.movaps (.mem (atReg .rsp n)) (.avx (.xmm x)))]
  else ldImm storeScratch (BitVec.ofNat 64 n) ++
        [isse (.movaps (.mem (atRegIdx .rsp storeScratch)) (.avx (.xmm x)))]

/-- A variadic function's register save area spill (varargs-defs 1a-ii,
psABI §3.5.7): the six INTEGER argument registers to its first 48 bytes,
then `%xmm0`-`%xmm7`, 16 bytes each (`movaps`; the area is 16-byte
aligned, `vaEnd`), whatever the caller passed in them (`%al` is not
read). Nothing for any other function. -/
def vaSpill (c : FCtx) : Code :=
  match c.fr.va with
  | none => []
  | some r =>
    (argRegs.zipIdx.flatMap fun (R, i) => stRsp (c.fr.rspOff r + 8 * i) R) ++
    (xmmRegs.zipIdx.flatMap fun (x, j) => stRspX (c.fr.rspOff r + 48 + 16 * j) x)

/-- The prologue: grow the frame, save the callee-saved registers the
assignment uses, move the parameters (of the classes `fl`) into their
homes (a variadic function first spills its argument registers to its
register save area, `vaSpill`): first those in registers (`paramSrcs`), then each INTEGER one
past the sixth from its eightbyte on the stack (psABI §3.2.3), which the
call left at `[rsp + 8 + 8 j]` on entry, `[rsp + size + 8 j]` once the
frame is grown, `j` counting the INTEGER stack parameters only
(`stackParams`). A stack parameter is read at its own width, not the
slot's eight bytes: the caller need not have the padding mapped
(`Abi.Readable`). The stack moves use `rcx` and `rax` as scratch
registers, holding no virtual register (`allocatable`): `rax` carries no
parameter, and `rcx`'s incoming value (the fourth INTEGER parameter) is
already in its home, since the register parameters are in their homes
before the first stack one is read; no vector register is written after
the SSE ones are read. -/
def prologue (c : FCtx) (params : List (Bits × Mx.VReg)) (fl : List Bool) : Code :=
  grow (c.fr.size - 8) ++
  c.fr.saves.flatMap (fun (r, o) => stRsp (c.fr.rspOff o) r) ++ vaSpill c ++
  (paramSrcs params fl).flatMap (paramMove c) ++
  (stackParams params fl).zipIdx.flatMap fun ((w, v), j) => stackParamMove c w v (c.fr.size + 8 * j)

/-- The epilogue: restore, pop the frame, return (the result is in `rax`). -/
def epilogue (c : FCtx) : Code :=
  c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++
  shrink (c.fr.size - 8) ++ [i64 (w := .W64) .ret]

/-- A direct branch or call target: the label, relative to the end of the
instruction (Kraken's `rel`). -/
def relTo (l : Kraken.Label) : RelRegOrMem := .rel (.sub (.label l) .after_current_instruction)

/-- `R := &l` (`lea R, [rip + l]`: always a 32-bit displacement, so its
size does not depend on the layout). -/
def leaLabel (R : Reg64) (l : Kraken.Label) : Directive :=
  i64 (.lea (r64 R) { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction })

/-- The extension of a call argument in `R` of width `a.w`: 8- and 16-bit
arguments are sign- or zero-extended to 32 bits by their signedness, as
System V callees compiled by other compilers expect; 32- and 64-bit
arguments are passed as they are. -/
def argExt (a : Mx.Arg) (R : Reg64) : Code :=
  match a.w, a.signed with
  | .b8, true => [i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 R)) (.reg (.low R .W8)))]
  | .b16, true => [i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 R)) (.reg (.low R .W16)))]
  | .b8, false => zext .b8 R
  | .b16, false => zext .b16 R
  | _, _ => []

/-- The first six INTEGER arguments (`intArgs`) into `rdi`, `rsi`,
`rdx`, `rcx`, `r8`, `r9`, each extended (`argExt`); the rest are on the
stack (`stackArgs`). -/
def argMoves (c : FCtx) (args : List Mx.Arg) : Code :=
  ((intArgs args).zip argRegs).flatMap (fun (a, r) => c.ldV r a.reg ++ argExt a r)

/-- The INTEGER arguments past the sixth on the stack (psABI §3.2.3): the
INTEGER argument at zero-based index `6 + j` of `intArgs` extended
(`argExt`) through `rax` into the eightbyte at `[rsp + 8 j]`, the
outgoing argument area (`outArea`: at most 16 of them, `Emit.callArgsOk`).
No SSE argument goes on the stack (at most eight, `Emit.callArgsOk`).
`rax` holds no virtual register (`allocatable`), and `alSet` sets it again
before the call. -/
def stackArgs (c : FCtx) (args : List Mx.Arg) : Code :=
  ((intArgs args).drop argRegs.length).zipIdx.flatMap fun (a, j) =>
    c.ldV .rax a.reg ++ argExt a .rax ++ stRsp (8 * j) .rax

/-- The SSE arguments (`sseArgs`) into `%xmm0`-`%xmm7`, each through
`rax`. They come after the other argument code, none of which writes a
vector register, and only `%al`'s setting (`alSet`) follows them before
the `call`. -/
def sseMoves (c : FCtx) (args : List Mx.Arg) : Code :=
  ((sseArgs args).zip xmmRegs).flatMap fun (a, r) => c.ldV .rax a.reg ++ [toX (.xmm r) .rax]

/-- The result of a call, of class SSE (`fl`, from `%xmm0`) or INTEGER
(from `rax`): zero-extended from its width into its home. -/
def callRet (c : FCtx) (fl : Bool) (ret : Option (Bits × Mx.VReg)) : Code :=
  match ret with
  | some (w, v) => (if fl then [fromX .rax (.xmm .mm0)] else []) ++ zext w .rax ++ c.stV v .rax
  | none => []

/-- A `ret`'s value (`v`, of the function's result class `fl`) where the
epilogue returns it: in `rax`, and for an SSE one also in `%xmm0`
(the epilogue writes no vector register). -/
def retLd (c : FCtx) (fl : Bool) (v : Option (Bits × Mx.VReg)) : Code :=
  match v with
  | some (_, v) => c.ldV .rax v ++ (if fl then [toX (.xmm .mm0) .rax] else [])
  | none => []

/-- `xor eax, eax`: `%al := 0` (`alSet 0`). -/
def alZero : Directive := i64 (w := .W32) (.xor (.reg (r32 .rax)) (.reg (r32 .rax)))

/-- `%al := n` before a call, `n` its number of SSE arguments
(`sseArgs`, at most 8, `Emit.callArgsOk`): `xor eax, eax` for none,
otherwise `mov rax, n % 256` (only `%al` is read, and the immediate is
then always one the checker accepts). For a call that may reach a variadic function,
`%al` is an upper bound on the number of vector registers the arguments
use, at most 8 (psABI §3.5.7), and the exact count is one. The call does
not say whether its callee is variadic, so every call sets it (decision
50, docs/design/ABI-MATCH.md, Q2). `rax` is caller-saved, holds no
ordinary argument value (its low byte, this count, is the only part of
it with an argument-passing role, and only for a call that may reach a
variadic function or is made without a prototype, psABI §§3.2.3, 3.5.7),
and holds no virtual register (`allocatable`). -/
def alSet (n : Nat) : Directive := if n = 0 then alZero else movImm .rax (BitVec.ofNat 64 (n % 256))

/-- A System V call through the address in `f`: the stack and INTEGER
register arguments as for `callSeq`, then `f` into `r10` (caller-saved,
not an argument register), the SSE arguments (`sseMoves`), `%al`
(`alSet`), `call r10`, the result (`callRet`). -/
def callIndSeq (c : FCtx) (f : Mx.VReg) (args : List Mx.Arg) (ret : Option (Bits × Bool × Option Mx.VReg)) : Code :=
  stackArgs c args ++ argMoves c args ++ c.ldV .r10 f ++ sseMoves c args ++
    [alSet (sseArgs args).length, i64 (w := .W64) (.call (.reg (r64 .r10)) false)] ++
    callRet c (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret)

/-- A System V call of `target`: the stack arguments (`stackArgs`), the
INTEGER register arguments (`argMoves`), the SSE ones (`sseMoves`),
`%al` (`alSet`), `call`, the result zero-extended from its width into
its home (`callRet`). -/
def callSeq (c : FCtx) (target : Kraken.Label) (args : List Mx.Arg) (ret : Option (Bits × Bool × Option Mx.VReg)) : Code :=
  stackArgs c args ++ argMoves c args ++ sseMoves c args ++
    [alSet (sseArgs args).length, i64 (w := .W64) (.call (relTo target) false)] ++
    callRet c (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret)

end VerifiedCC.Backend.X64
