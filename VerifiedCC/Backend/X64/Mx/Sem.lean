/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx
import VerifiedCC.Bridge.Layout
import VerifiedCC.C.Env
import VerifiedCC.Sem.Behaviour

/-!
# The semantics of `Mx`

`Mx.lts nm ms FL` (docs/design/COMPILER-ARCH.md, *Instruction selection*):
an open semantics of a list of `Mx` units over flat memory, with the C
semantics' events (`C.Event`) and the environment as the rest of the
process. It is the target of selection's simulation (against the flat
`Cfg` semantics) and the source of emission's (against the X64 lifting).

**State.** Memory is flat (`FMem`: the mapped bytes, as Kraken's data
memory and the spike's `Spike.Flat.FMem`). An activation of a function
has its frame base `B` (the spike's `frameBase` of the caller's stack
pointer, or the environment's stack pointer at a call in), its frame
(`FL.frame`, the slot offsets), its stack pointer `B - size`, and a file
of virtual registers holding 64-bit values. Flags are not state (D4).

**Widths.** An instruction at width `w` reads the low `w` bits of its
register operands, and writes its destination as x86-64 does: a 64-bit
write replaces the register, a 32-bit write zero-extends, an 8- or
16-bit write keeps the other bits (`writeW`). Selection's relation is
about the low bits only.

**What is undefined (`wrong`).** A program access to a byte that is not
mapped, or that is reserved for the code generator (`Act.reserved`: the
bytes of a frame that are not slots: return address, spill slots, saved
registers; `pending`: a pending external call's alignment pad), a store
to a read-only global, a division by zero or a signed quotient that
overflows (where the hardware faults), and a call whose argument widths
are not the callee's. Every other instruction is defined, so `Mx` is
more defined than the flat `Cfg` semantics wherever selection's tiles
compute a defined result from a defined source.

**Nondeterminism.** The bits above an ABI value's width (an argument of a
call in, the result of an external call, of an internal call returning a
narrower or no value) are any bits; so are every other register of a new
activation, and the bytes of a returning activation's frame (its slots
are dead, its spill slots and return address are the code generator's).

**The environment** behaves as in the spike's flat semantics, with the C
semantics' events: while it has control it may use (clobber) the free
stack below the stack pointer (`EnvMem`), its operations (`C.EnvOp`) read
and write mapped bytes outside the reserved ones (writes not to read-only
bytes; allocation and free have no effect on bytes), it may call any
function of the units by its linked name with arguments of the
parameters' widths, return from a pending external call with a value of
the result's width, terminate the process (`exit`, `abort`), or compute
silently during an external call (`envIdle`, as `C.Step.envIdle`). As in
the flat `Cfg` semantics there is no `EnvSpec`: a response that breaks the
contract on the block side only is `envBad` there.

**Names.** `nm u g` is the name, in the linked image and so in
`FL.symAddr` and `FL.frame`, of the symbol `g` of unit `u`: its name for
external linkage, qualified by the unit's tag for internal linkage
(emission's qualification, docs/design/LINKING.md). It is a parameter
because a unit does not know its tag (`Compile.Opts.unitTag`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge

/-- Flat memory: the mapped bytes. -/
abbrev FMem := Nat → Option (BitVec 8)

/-- The virtual registers of an activation. -/
abbrev Regs := VReg → BitVec 64

/-- Set one register. -/
def Regs.set (ρ : Regs) (r : VReg) (v : BitVec 64) : Regs := fun r' => if r' = r then v else ρ r'

/-- The low `w` bits of a 64-bit value. -/
def low (w : Bits) (v : BitVec 64) : BitVec w.n := v.setWidth w.n

/-- The new value of a 64-bit register after writing `v` at width `w`
(x86-64: 32-bit writes zero-extend, 8- and 16-bit writes keep the other
bits). -/
def writeW (w : Bits) (old : BitVec 64) (v : BitVec w.n) : BitVec 64 :=
  match w with
  | .b64 | .b32 => v.setWidth 64
  | .b8 | .b16 => (old &&& ~~~ (BitVec.allOnes w.n).setWidth 64) ||| v.setWidth 64

/-- Write register `r` at width `w`. -/
def Regs.setW (ρ : Regs) (w : Bits) (r : VReg) (v : BitVec w.n) : Regs := ρ.set r (writeW w (ρ r) v)

/-- The little-endian bytes of the low `w` bits of `v`. -/
def bytesOf (w : Bits) (v : BitVec 64) : List (BitVec 8) :=
  (List.range w.bytes).map fun i => v.extractLsb' (8 * i) 8

/-- The 64-bit value of little-endian bytes (at most 8), zero-extended. -/
def ofBytes : List (BitVec 8) → BitVec 64
  | [] => 0
  | b :: bs => b.setWidth 64 ||| (ofBytes bs <<< 8)

/-- The 16-byte-aligned stack pointer at or below `sp` at which a frame
starts (System V: the stack is 16-byte aligned at a call). -/
def frameBase (sp : Nat) : Nat := sp / 16 * 16

/-! ### Activations, frames and states -/

/-- An activation of a function of unit `unit`. -/
structure Act where
  unit : Nat
  fn : Func
  /-- The frame base `B`: the slot `s` is at `B - off s`, the return
  address at `B - 8`. -/
  base : Nat
  frame : FrameLayout
  /-- The stack pointer of the environment to restore when the
  activation returns to it. -/
  outSP : Nat
  regs : Regs

/-- The stack pointer during the body. -/
def Act.sp (a : Act) : Nat := a.base - a.frame.size

/-- The byte `x` is in one of the activation's slots. -/
def Act.inSlot (a : Act) (x : Nat) : Bool :=
  a.fn.slots.any fun d => match a.frame.slotOff d.id with
    | some off => decide (a.base - off ≤ x) && decide (x < a.base - off + d.size)
    | none => false

/-- The bytes of the activation's frame that are not slots: the code
generator's own (return address, spill slots, saved registers). -/
def Act.reserved (a : Act) (x : Nat) : Bool :=
  decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x

/-- A suspended activation. -/
inductive Frame where
  /-- At an internal call: the result goes to `ret`, then `rest` and `term`. -/
  | internal (a : Act) (ret : Option (Bits × VReg)) (rest : List Instr) (term : Term)
  /-- At an external call. -/
  | pending (a : Act) (ret : Option (Bits × VReg)) (rest : List Instr) (term : Term)

/-- The reserved bytes of the suspended activations: each frame's own
bytes, and a pending external call's alignment pad
`[frameBase sp, sp)`. -/
def stkReserved : List Frame → Nat → Bool
  | [], _ => false
  | .internal a _ _ _ :: stk, x => a.reserved x || stkReserved stk x
  | .pending a _ _ _ :: stk, x =>
      a.reserved x || (decide (frameBase a.sp ≤ x) && decide (x < a.sp)) || stkReserved stk x

inductive State where
  /-- Running `code` then `term` in activation `a`. -/
  | run (a : Act) (code : List Instr) (term : Term) (stk : List Frame) (m : FMem)
  /-- The environment has control; `sp` is the stack pointer it has. -/
  | wait (stk : List Frame) (m : FMem) (sp : Nat)
  /-- Stack exhaustion, witnessed by a frame reaching the guard. -/
  | fault
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract. -/
  | envWrong
  /-- The environment terminated the process. -/
  | halted

/-- The result of a deterministic computation: a value, undefined
behaviour, or no step. -/
inductive Res (α : Type) where
  | ok (x : α)
  | wrong
  | stuck

instance : Monad Res where
  pure := .ok
  bind x f := match x with
    | .ok a => f a
    | .wrong => .wrong
    | .stuck => .stuck

/-- An `Option` as a result: `none` has no step. -/
def Res.ofOption {α : Type} : Option α → Res α
  | some x => .ok x
  | none => .stuck

/-- Condition codes on the low `w` bits. -/
def Cond.eval {w : Bits} : Cond → BitVec w.n → BitVec w.n → Bool
  | .e, x, y => x == y
  | .ne, x, y => x != y
  | .l, x, y => x.slt y
  | .le, x, y => x.sle y
  | .g, x, y => y.slt x
  | .ge, x, y => y.sle x
  | .b, x, y => x.ult y
  | .be, x, y => x.ule y
  | .a, x, y => y.ult x
  | .ae, x, y => y.ule x

def Alu.eval {n : Nat} : Alu → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .imul, a, b => a * b

/-- A shift at width `w` by `c`, already masked. -/
def ShiftOp.eval {n : Nat} : ShiftOp → BitVec n → Nat → BitVec n
  | .shl, a, c => a <<< c
  | .shr, a, c => a >>> c
  | .sar, a, c => a.sshiftRight c

/-- The hardware's masking of a shift count: modulo 64 for 64-bit
shifts, modulo 32 otherwise (Intel SDM, SAL/SAR/SHL/SHR). -/
def shiftMask (w : Bits) (c : BitVec 64) : Nat :=
  (c.setWidth 8).toNat % (if w = .b64 then 64 else 32)

/-- The arguments of a call as ABI values. -/
def abiArgs (ρ : Regs) (args : List (Bits × VReg)) : List C.AbiVal :=
  args.map fun (w, r) => .mk w.n (low w (ρ r))

/-- ABI values fit parameters: same number, same widths. -/
def argsFit : List (Bits × VReg) → List C.AbiVal → Bool
  | [], [] => true
  | (w, _) :: ps, .mk n _ :: vs => n == w.n && argsFit ps vs
  | _, _ => false

/-- Registers holding ABI values in their low bits (the bits above are
any bits). -/
def ArgsIn : List (Bits × VReg) → List C.AbiVal → Regs → Prop
  | [], [], _ => True
  | (w, r) :: ps, .mk n x :: vs, ρ => ∃ h : n = w.n, low w (ρ r) = h ▸ x ∧ ArgsIn ps vs ρ
  | _, _, _ => False

/-- A result in register `r` at width `w`, when `v` is a value of that
width; otherwise (no value, or another width: an internal callee that
returns nothing or a narrower value) any value. -/
def ResultIn (ρ ρ' : Regs) : Option (Bits × VReg) → Option C.AbiVal → Prop
  | none, _ => ρ' = ρ
  | some (w, r), v => ∃ y, ρ' = ρ.set r y ∧ ∀ x : BitVec w.n, v = some (.mk w.n x) → low w y = x

/-- A result fits the expected one (external calls). -/
def resultFits : Option (Bits × VReg) → Option C.AbiVal → Bool
  | none, _ => true
  | some (w, _), some (.mk n _) => n == w.n
  | some _, none => false

/-- What a returning activation leaves in memory: its frame
`[lo, hi)` may hold anything, with the mapping unchanged. -/
def FrameMem (lo hi : Nat) (m m' : FMem) : Prop :=
  ∀ x, (lo ≤ x ∧ x < hi → (m' x).isSome = (m x).isSome) ∧ (¬ (lo ≤ x ∧ x < hi) → m' x = m x)

/-- The environment's use of the free stack `[lo, sp)` while it has
control: those bytes may hold anything, with the mapping unchanged. -/
def EnvMem (lo sp : Nat) (m m' : FMem) : Prop := FrameMem lo sp m m'

/-- Write one byte. -/
def FMem.set (m : FMem) (x : Nat) (v : BitVec 8) : FMem := fun y => if y = x then some v else m y

/-- The environment's operations, in order, outside the reserved bytes
`R`: reads see mapped bytes, writes hit mapped bytes that are not
read-only (`ro`); its allocations and frees do not change bytes. -/
inductive EnvOps (R ro : Nat → Bool) : FMem → List C.EnvOp → FMem → Prop
  | nil {m} : EnvOps R ro m [] m
  | read {m m' x v ops} : R x = false → m x = some v → EnvOps R ro m ops m' →
      EnvOps R ro m (.read x v :: ops) m'
  | write {m m' x v ops} : R x = false → ro x = false → (m x).isSome → EnvOps R ro (m.set x v) ops m' →
      EnvOps R ro m (.write x v :: ops) m'
  | alloc {m m' x n ops} : EnvOps R ro m ops m' → EnvOps R ro m (.alloc x n :: ops) m'
  | free {m m' x ops} : EnvOps R ro m ops m' → EnvOps R ro m (.free x :: ops) m'

/-- The environment's operations break its contract: the first operation
that is not permitted (an access to a reserved or unmapped byte, a write
to a read-only byte) after operations that were. A read that disagrees
with a mapped byte before that is impossible, neither accepted nor a
violation, as in the spike. -/
inductive EnvBadOps (R ro : Nat → Bool) : FMem → List C.EnvOp → Prop
  | readBad {m x v ops} : R x = true ∨ m x = none → EnvBadOps R ro m (.read x v :: ops)
  | read {m x v ops} : R x = false → m x = some v → EnvBadOps R ro m ops → EnvBadOps R ro m (.read x v :: ops)
  | writeBad {m x v ops} : R x = true ∨ ro x = true ∨ m x = none → EnvBadOps R ro m (.write x v :: ops)
  | write {m x v ops} : R x = false → ro x = false → (m x).isSome → EnvBadOps R ro (m.set x v) ops →
      EnvBadOps R ro m (.write x v :: ops)
  | alloc {m x n ops} : EnvBadOps R ro m ops → EnvBadOps R ro m (.alloc x n :: ops)
  | free {m x ops} : EnvBadOps R ro m ops → EnvBadOps R ro m (.free x :: ops)

/-- The highest stack pointer the environment may call in with: at a
pending external call, the aligned stack pointer of the call; otherwise
its own. -/
def envTop : List Frame → Nat → Nat
  | .pending a .. :: _, _ => frameBase a.sp
  | _, sp => sp

/-! ### Instructions -/

section Semantics

variable (nm : Nat → SymRef → String) (P : List Unit) (FL : FlatLayout)

/-- The bytes of the read-only globals the units define. -/
def readOnly (x : Nat) : Bool :=
  P.zipIdx.any fun (u, i) => u.globals.any fun g =>
    g.readOnly && g.init.isSome && match FL.symAddr (nm i g.name) with
      | some b => decide (b ≤ x) && decide (x < b + g.size)
      | none => false

/-- The value of the base of a memory operand. -/
def baseVal (a : Act) : Base → Option (BitVec 64)
  | .reg r => some (a.regs r)
  | .slot s => (a.frame.slotOff s).map fun off => BitVec.ofNat 64 (a.base - off)
  | .sym g => (FL.symAddr (nm a.unit g)).map (BitVec.ofNat 64)

/-- The address of a memory operand, modulo `2 ^ 64`. -/
def addrOf (a : Act) (x : Addr) : Option Nat :=
  (baseVal nm FL a x.base).map fun b =>
    let i : BitVec 64 := match x.index with
      | none => 0
      | some (r, sc) => a.regs r * BitVec.ofNat 64 sc.n
    (b + i + BitVec.ofInt 64 x.disp).toNat

/-- Read `n` bytes at `x` for the program: undefined if one is reserved
(`R`) or unmapped. -/
def loadBytes (R : Nat → Bool) (m : FMem) (x n : Nat) : Res (List (BitVec 8)) :=
  if (List.range n).any fun i => R (x + i) then .wrong
  else match (List.range n).mapM fun i => m (x + i) with
    | some bs => .ok bs
    | none => .wrong

/-- Write bytes at `x` for the program: undefined if one is reserved,
read-only or unmapped. -/
def storeBytes (R ro : Nat → Bool) (m : FMem) (x : Nat) (bs : List (BitVec 8)) : Res FMem :=
  if (List.range bs.length).any fun i => R (x + i) || ro (x + i) || (m (x + i)).isNone then .wrong
  else .ok fun y => if x ≤ y ∧ y < x + bs.length then bs[y - x]? else m y

/-- The 64-bit value of an operand read at width `w` (the low `w` bits
are meaningful; a memory operand reads `w`'s bytes, zero-extended). -/
def readOp (R : Nat → Bool) (a : Act) (m : FMem) (w : Bits) : Opnd → Res (BitVec 64)
  | .reg r => .ok (a.regs r)
  | .imm v => .ok v
  | .mem x => do
      let p ← Res.ofOption (addrOf nm FL a x)
      let bs ← loadBytes R m p w.bytes
      pure (ofBytes bs)

/-- One instruction other than a call, in activation `a` with the
reserved bytes `R`: the new registers and memory. -/
def exec (R : Nat → Bool) (a : Act) (m : FMem) : Instr → Res (Regs × FMem)
  | .mov w dst src => do
      let v ← readOp nm FL R a m w src
      pure (a.regs.setW w dst (low w v), m)
  | .store w x src => do
      let v ← readOp nm FL R a m w src
      let p ← Res.ofOption (addrOf nm FL a x)
      let m' ← storeBytes R (readOnly nm P FL) m p (bytesOf w v)
      pure (a.regs, m')
  | .movx e w dst src => do
      let v ← readOp nm FL R a m w src
      let x := low w v
      pure (a.regs.set dst (match e with | .zero => x.zeroExtend 64 | .sign => x.signExtend 64), m)
  | .lea dst x => do
      let p ← Res.ofOption (addrOf nm FL a x)
      pure (a.regs.set dst (BitVec.ofNat 64 p), m)
  | .alu op w dst x y => do
      let v ← readOp nm FL R a m w y
      pure (a.regs.setW w dst (op.eval (low w (a.regs x)) (low w v)), m)
  | .neg w dst x => pure (a.regs.setW w dst (- low w (a.regs x)), m)
  | .not w dst x => pure (a.regs.setW w dst (~~~ low w (a.regs x)), m)
  | .div signed w q r x y =>
      let n := low w (a.regs x)
      let d := low w (a.regs y)
      if d = 0 then .wrong
      else if signed ∧ n = BitVec.intMin w.n ∧ d = BitVec.allOnes w.n then .wrong
      else
        let qv := if signed then n.sdiv d else n.udiv d
        let rv := if signed then n.srem d else n.umod d
        let ρ₁ := match q with | some q => a.regs.setW w q qv | none => a.regs
        let ρ₂ := match r with | some r => ρ₁.setW w r rv | none => ρ₁
        pure (ρ₂, m)
  | .shift op w dst x c => do
      let cv ← readOp nm FL R a m .b8 c
      pure (a.regs.setW w dst (op.eval (low w (a.regs x)) (shiftMask w cv)), m)
  | .setcc w c dst x y => do
      let v ← readOp nm FL R a m w y
      pure (a.regs.setW .b32 dst (if c.eval (low w (a.regs x)) (low w v) then 1 else 0), m)
  | .call .. | .callInd .. => .stuck

/-- Assign values to parameters simultaneously. -/
def assignParams (ρ : Regs) : List VReg → List (BitVec 64) → Regs
  | p :: ps, v :: vs => (assignParams ρ ps vs).set p v
  | _, _ => ρ

/-- Take an edge: the target block, its parameters assigned the values
of the arguments (simultaneously, so a loop's back edge may permute its
registers); no step if the block is missing or the arity differs. -/
def takeEdge (a : Act) (e : Edge) : Option (Regs × Block) :=
  (a.fn.block e.target).bind fun b =>
    if b.params.length = e.args.length then
      -- Later parameters win on duplicates; `Mx.Ok` rules duplicates out.
      some (assignParams a.regs b.params.reverse (e.args.map a.regs).reverse, b)
    else none

/-- The function a direct call from unit `u` runs: for internal
linkage the unit's own, otherwise the first unit's definition with
external linkage (one definition, `C.Linked.WF`). -/
def findDirect (u : Nat) (f : SymRef) : Option (Nat × Func) :=
  if f.internal then
    (P[u]?).bind fun un => (un.funcs.find? (·.name == f)).map (u, ·)
  else
    P.zipIdx.findSome? fun (un, i) => (un.funcs.find? (·.name == f)).map (i, ·)

/-- The function at address `x`, for an indirect call. -/
def findAt (x : Nat) : Option (Nat × Func) :=
  P.zipIdx.findSome? fun (un, i) => (un.funcs.find? fun g => FL.symAddr (nm i g.name) == some x).map (i, ·)

/-- The external function at address `x`: a declared function no unit
defines, by its linked name. -/
def extAt (x : Nat) : Option String :=
  P.zipIdx.findSome? fun (un, i) =>
    (un.decls.find? fun d => FL.symAddr (nm i d.name) == some x &&
      (findDirect P i d.name).isNone).map fun d => nm i d.name

/-- The function the environment calls by its linked name. -/
def findByName (f : String) : Option (Nat × Func) :=
  P.zipIdx.findSome? fun (un, i) => (un.funcs.find? fun g => nm i g.name == f).map (i, ·)

/-- A new activation of `fn` of unit `u` with frame base `B`, entering
its entry block. -/
def enter (u : Nat) (fn : Func) (fr : FrameLayout) (B outSP : Nat) (ρ : Regs) : Act :=
  { unit := u, fn, base := B, frame := fr, outSP, regs := ρ }

/-- The environment broke its contract with event `ev`, at a wait state
with call stack `stk`, memory `m` and stack pointer `sp`. -/
def EnvWrong (stk : List Frame) (m : FMem) (sp : Nat) : C.Event → Prop
  | .extRet v ops => (∀ a r rest t stk', stk ≠ .pending a r rest t :: stk') ∨
      (∃ mh, EnvMem FL.stackLo sp m mh ∧ EnvBadOps (stkReserved stk) (readOnly nm P FL) mh ops) ∨
      ∃ a r rest t stk', stk = .pending a r rest t :: stk' ∧ resultFits r v = false
  | .callIn f args ops =>
      (∃ mh, EnvMem FL.stackLo sp m mh ∧ EnvBadOps (stkReserved stk) (readOnly nm P FL) mh ops) ∨
      (∀ u fn, findByName nm P f = some (u, fn) → argsFit fn.params args = false)
  | _ => False

/-- The step relation. -/
inductive Step : State → Option C.Event → State → Prop
  /-- An instruction other than a call. -/
  | exec {a i is t stk m ρ m'} : exec nm P FL (fun x => a.reserved x || stkReserved stk x) a m i = .ok (ρ, m') →
      Step (.run a (i :: is) t stk m) none (.run { a with regs := ρ } is t stk m')
  | execWrong {a i is t stk m} : exec nm P FL (fun x => a.reserved x || stkReserved stk x) a m i = .wrong →
      Step (.run a (i :: is) t stk m) none .wrong
  /-- A call to a function of the units: the callee's frame below the
  aligned stack pointer, its parameters holding the arguments, its
  other registers anything. -/
  | callInt {a f args ret is t stk m u fn fr b ρ} :
      findDirect P a.unit f = some (u, fn) → FL.frame (nm u fn.name) = some fr →
      argsFit fn.params (abiArgs a.regs args) = true → fr.size + FL.stackLo ≤ frameBase a.sp →
      fn.block fn.entry = some b → ArgsIn fn.params (abiArgs a.regs args) ρ →
      Step (.run a (.call f args ret :: is) t stk m) none
        (.run (enter u fn fr (frameBase a.sp) 0 ρ) b.body b.term (.internal a ret is t :: stk) m)
  /-- The callee's frame would reach the guard: its probe faults. -/
  | callFault {a f args ret is t stk m u fn fr} :
      findDirect P a.unit f = some (u, fn) → FL.frame (nm u fn.name) = some fr →
      argsFit fn.params (abiArgs a.regs args) = true → frameBase a.sp < fr.size + FL.stackLo →
      Step (.run a (.call f args ret :: is) t stk m) none .fault
  /-- A call with arguments of other widths than the callee's parameters. -/
  | callBad {a f args ret is t stk m u fn} :
      findDirect P a.unit f = some (u, fn) → argsFit fn.params (abiArgs a.regs args) = false →
      Step (.run a (.call f args ret :: is) t stk m) none .wrong
  /-- A call to a function no unit defines: an external call. -/
  | callExt {a f args ret is t stk m} : f.internal = false → findDirect P a.unit f = none →
      Step (.run a (.call f args ret :: is) t stk m) (some (.extCall (nm a.unit f) (abiArgs a.regs args)))
        (.wait (.pending a ret is t :: stk) m a.sp)
  /-- An indirect call to a function of the units. -/
  | callIndInt {a g args ret is t stk m u fn fr b ρ} :
      findAt nm P FL (a.regs g).toNat = some (u, fn) → FL.frame (nm u fn.name) = some fr →
      argsFit fn.params (abiArgs a.regs args) = true → fr.size + FL.stackLo ≤ frameBase a.sp →
      fn.block fn.entry = some b → ArgsIn fn.params (abiArgs a.regs args) ρ →
      Step (.run a (.callInd g args ret :: is) t stk m) none
        (.run (enter u fn fr (frameBase a.sp) 0 ρ) b.body b.term (.internal a ret is t :: stk) m)
  | callIndFault {a g args ret is t stk m u fn fr} :
      findAt nm P FL (a.regs g).toNat = some (u, fn) → FL.frame (nm u fn.name) = some fr →
      argsFit fn.params (abiArgs a.regs args) = true → frameBase a.sp < fr.size + FL.stackLo →
      Step (.run a (.callInd g args ret :: is) t stk m) none .fault
  | callIndBad {a g args ret is t stk m u fn} :
      findAt nm P FL (a.regs g).toNat = some (u, fn) → argsFit fn.params (abiArgs a.regs args) = false →
      Step (.run a (.callInd g args ret :: is) t stk m) none .wrong
  /-- An indirect call to an external function. -/
  | callIndExt {a g args ret is t stk m f} : findAt nm P FL (a.regs g).toNat = none →
      extAt nm P FL (a.regs g).toNat = some f →
      Step (.run a (.callInd g args ret :: is) t stk m) (some (.extCall f (abiArgs a.regs args)))
        (.wait (.pending a ret is t :: stk) m a.sp)
  /-- An indirect call to an address that is no function (C11
  6.5.2.2p9, 6.3.2.3p8). -/
  | callIndWrong {a g args ret is t stk m} : findAt nm P FL (a.regs g).toNat = none →
      extAt nm P FL (a.regs g).toNat = none →
      Step (.run a (.callInd g args ret :: is) t stk m) none .wrong
  -- Terminators.
  | jmp {a e stk m ρ b} : takeEdge a e = some (ρ, b) →
      Step (.run a [] (.jmp e) stk m) none (.run { a with regs := ρ } b.body b.term stk m)
  | br {a w c x y e₁ e₂ stk m v ρ b} :
      readOp nm FL (fun z => a.reserved z || stkReserved stk z) a m w y = .ok v →
      takeEdge a (if c.eval (low w (a.regs x)) (low w v) then e₁ else e₂) = some (ρ, b) →
      Step (.run a [] (.br w c x y e₁ e₂) stk m) none (.run { a with regs := ρ } b.body b.term stk m)
  | brWrong {a w c x y e₁ e₂ stk m} :
      readOp nm FL (fun z => a.reserved z || stkReserved stk z) a m w y = .wrong →
      Step (.run a [] (.br w c x y e₁ e₂) stk m) none .wrong
  /-- Return into the caller of the units; the frame holds anything
  afterwards. -/
  | retInt {a v stk m c ret is t m' ρ} : FrameMem a.sp a.base m m' →
      ResultIn c.regs ρ ret (v.map fun (w, r) => .mk w.n (low w (a.regs r))) →
      Step (.run a [] (.ret v) (.internal c ret is t :: stk) m) none (.run { c with regs := ρ } is t stk m')
  /-- Return to the environment. -/
  | retOut {a v stk m m'} : (∀ c ret is t stk', stk ≠ .internal c ret is t :: stk') →
      FrameMem a.sp a.base m m' →
      Step (.run a [] (.ret v) stk m) (some (.retOut (v.map fun (w, r) => .mk w.n (low w (a.regs r)))))
        (.wait stk m' a.outSP)
  -- The environment.
  /-- The pending external call returns, after the environment's use of
  the free stack and its operations. -/
  | extRet {a ret is t stk m sp v ops mh m' ρ} : resultFits ret v = true →
      EnvMem FL.stackLo sp m mh → EnvOps (stkReserved (.pending a ret is t :: stk)) (readOnly nm P FL) mh ops m' →
      ResultIn a.regs ρ ret v →
      Step (.wait (.pending a ret is t :: stk) m sp) (some (.extRet v ops)) (.run { a with regs := ρ } is t stk m')
  /-- The environment calls a function of the units, with a 16-byte
  aligned stack pointer `sp'` of its choice at or below `envTop`. -/
  | callIn {stk m sp f args ops mh m' u fn fr sp' b ρ} :
      EnvMem FL.stackLo sp m mh → EnvOps (stkReserved stk) (readOnly nm P FL) mh ops m' →
      findByName nm P f = some (u, fn) → argsFit fn.params args = true → FL.frame (nm u fn.name) = some fr →
      sp' % 16 = 0 → sp' ≤ envTop stk sp → fr.size + FL.stackLo ≤ sp' →
      fn.block fn.entry = some b → ArgsIn fn.params args ρ →
      Step (.wait stk m sp) (some (.callIn f args ops)) (.run (enter u fn fr sp' sp ρ) b.body b.term stk m')
  /-- A call in with too little stack for the callee's frame. -/
  | callInFault {stk m sp f args ops mh m' u fn fr sp'} :
      EnvMem FL.stackLo sp m mh → EnvOps (stkReserved stk) (readOnly nm P FL) mh ops m' →
      findByName nm P f = some (u, fn) → argsFit fn.params args = true → FL.frame (nm u fn.name) = some fr →
      sp' % 16 = 0 → sp' ≤ envTop stk sp → sp' < fr.size + FL.stackLo →
      Step (.wait stk m sp) (some (.callIn f args ops)) .fault
  | exit {stk m sp s} : Step (.wait stk m sp) (some (.exit s)) .halted
  | abort {stk m sp} : Step (.wait stk m sp) (some .abort) .halted
  /-- During an external call the environment may compute silently. -/
  | envIdle {a ret is t stk m sp} :
      Step (.wait (.pending a ret is t :: stk) m sp) none (.wait (.pending a ret is t :: stk) m sp)
  | envBad {stk m sp ev} : EnvWrong nm P FL stk m sp ev → Step (.wait stk m sp) (some ev) .envWrong

end Semantics

/-- The semantics of the linked `Mx` units `P` under the flat layout `FL`,
with `nm` naming their symbols in the linked image. -/
def lts (nm : Nat → SymRef → String) (P : List Unit) (FL : FlatLayout) : LTS State C.Event where
  step := Step nm P FL
  final := fun | .wait [] _ _ => True | .halted => True | _ => False
  ub := fun | .wrong => True | _ => False
  fault := fun | .fault => True | _ => False
  envBad := fun | .envWrong => True | _ => False

/-- The initial state: the environment in control, with flat memory `f₀`
and stack pointer `top` (the top of the stack, `Image.top`). -/
def init (top : Nat) (f₀ : FMem) : State := .wait [] f₀ top

end VerifiedCC.Backend.X64.Mx
