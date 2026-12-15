/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Spike.Lang

/-!
# The spike language over flat memory

The same syntax as `Spike.Lang`, run over flat, byte-addressed memory, as
on the target: memory is a partial map from addresses to bytes (Kraken's
`DataMem` has this shape), values are 64-bit words, pointers are
addresses, pointer–integer casts are no-ops, `scope` objects are carved
from a machine stack that grows down, and touching the guard below the
stack's lowest address is a fault. The environment may read and write any
mapped byte.

At function boundaries the machine behaves as a System V x86-64 process
does: each call reserves the compiled function's frame overhead (return
address, saved registers, spills) below the 16-byte-aligned stack pointer,
and faults if that would reach the guard; the environment calls in with a
16-byte-aligned stack pointer of its choice below the current one; and,
whenever it has control, the environment may use (and so clobber) the free
stack below the current stack pointer. A returning activation leaves its
frame overhead holding anything (the compiled code keeps its return
address and slots there, and those bytes become free stack again).
The frame overheads, and a pending external call's pad and return address,
are reserved for the code generator: a program access to them is undefined
(`wrong`); an environment access to them breaks the environment's contract
(`envWrong`).

Relating this semantics to `Spike.Lang` is the memory bridge: the step from
blocks with provenance to flat memory, with the program text unchanged.
The last step of the spike, from this to Kraken's x86-64 semantics, is a
code-generation proof with no change of memory model.
-/

namespace VerifiedCC.Spike.Flat

open VerifiedCC.Sem

/-- Flat memory: the mapped bytes. -/
abbrev FMem := Nat → Option (BitVec 8)

/-- Where the linker and loader put things. -/
structure Layout where
  /-- The lowest address the stack may use; the guard lies below it. -/
  stackLo : Nat
  /-- Addresses of globals. -/
  globalAddr : String → Option Nat
  /-- The bytes the compiled function `f` reserves at the top of its frame
  (return address, saved registers, spills), below the 16-byte-aligned
  stack pointer of its caller. -/
  overhead : String → Nat

abbrev FLocals := Var → BitVec 64

def FLocals.set (env : FLocals) (x : Var) (v : BitVec 64) : FLocals := fun y => if y = x then v else env y

def evalExpr (env : FLocals) : Expr → BitVec 64
  | .const v => v
  | .var x => env x
  | .binop op a b => op.eval (evalExpr env a) (evalExpr env b)

inductive FCont where
  /-- The end of the function body; `sp` is the stack pointer to restore on
  return (the caller's, above the callee's frame), and `[lo, hi)` is the
  compiled function's frame overhead, reserved for the code generator. -/
  | stop (sp lo hi : Nat)
  | seq (s : Stmt) (k : FCont)
  | loop (c : Expr) (body : Stmt) (k : FCont)
  /-- The end of a `scope`: restore the stack pointer. -/
  | endScope (sp : Nat) (k : FCont)

/-- The stack pointer to restore when the current activation returns. -/
def FCont.base : FCont → Nat
  | .stop sp _ _ => sp
  | .seq _ k | .loop _ _ k | .endScope _ k => k.base

/-- The reserved frame overhead `[lo, hi)` of the current activation. -/
def FCont.frame : FCont → Nat × Nat
  | .stop _ lo hi => (lo, hi)
  | .seq _ k | .loop _ _ k | .endScope _ k => k.frame

inductive FFrame where
  | internal (x : Var) (k : FCont) (env : FLocals)
  | pending (x : Var) (k : FCont) (env : FLocals)

inductive FState where
  | run (s : Stmt) (k : FCont) (env : FLocals) (stk : List FFrame) (m : FMem) (sp : Nat)
  | ret (v : BitVec 64) (stk : List FFrame) (m : FMem) (sp : Nat)
  | wait (stk : List FFrame) (m : FMem) (sp : Nat)
  /-- Stack exhaustion, witnessed at the guard. -/
  | fault
  /-- Undefined behaviour: a program access to reserved stack bytes. -/
  | wrong
  /-- The environment broke its contract: it touched reserved stack bytes,
  or called a function that is not exported, or with the wrong arity. -/
  | envWrong

/-- The 16-byte-aligned stack pointer at or below `sp` at which a frame
starts (System V: the stack is 16-byte aligned at a call). -/
def frameBase (sp : Nat) : Nat := sp / 16 * 16

/-- The reserved bytes of a call stack whose top frame resumes with stack
pointer `sp`: each activation's frame overhead, and, for each pending
external call, its alignment pad `[frameBase sp, sp)`, between its stack
pointer and the 16-byte-aligned one at which the call is made. The call's
return address, just below `frameBase sp`, is not reserved: the external
callee may pop it and reuse its slot, also for the return address of a
call in (twenty-third review; before, the 16 bytes below `sp` were). -/
def StackReserved : List FFrame → Nat → Nat → Prop
  | [], _, _ => False
  | .internal _ k _ :: stk, _, a => (k.frame.1 ≤ a ∧ a < k.frame.2) ∨ StackReserved stk k.base a
  | .pending _ k _ :: stk, sp, a => (frameBase sp ≤ a ∧ a < sp) ∨ (k.frame.1 ≤ a ∧ a < k.frame.2) ∨
      StackReserved stk k.base a

/-- The reserved bytes of a running state with continuation `k` and call stack `stk`. -/
def RunReserved (k : FCont) (stk : List FFrame) (a : Nat) : Prop :=
  (k.frame.1 ≤ a ∧ a < k.frame.2) ∨ StackReserved stk k.base a

/-- Some byte of `[a, a + n)` is reserved. -/
def Touches (R : Nat → Prop) (a n : Nat) : Prop := ∃ i, i < n ∧ R (a + i)

/-- An environment access touches a reserved byte. -/
def EnvTouches (R : Nat → Prop) (acc : List Access) : Prop := ∃ x ∈ acc, R x.addr

/-- Read `n` mapped bytes. -/
def readBytes (m : FMem) (a n : Nat) : Option (List (BitVec 8)) :=
  (List.range n).mapM fun i => m (a + i)

/-- Write bytes, if every target byte is mapped (stores never map memory). -/
def writeBytes (m : FMem) (a : Nat) (bs : List (BitVec 8)) : Option FMem :=
  if (List.range bs.length).all fun i => (m (a + i)).isSome then
    some fun j => if a ≤ j ∧ j < a + bs.length then bs[j - a]? else m j
  else none

def decode : Mem.Chunk → List (BitVec 8) → BitVec 64
  | .u8, bs => (bs.headD 0).zeroExtend 64
  | _, bs => Mem.ofBytes bs

def encode : Mem.Chunk → BitVec 64 → List (BitVec 8)
  | .u8, v => [v.truncate 8]
  | _, v => Mem.bytesOf v

/-- The environment's accesses, in order: reads see mapped bytes (after
the earlier writes), writes hit mapped bytes. -/
inductive EnvAccesses : FMem → List Access → FMem → Prop
  | nil {m} : EnvAccesses m [] m
  | read {m m' a v acc} : m a = some v → EnvAccesses m acc m' → EnvAccesses m (.read a v :: acc) m'
  | write {m m₁ m' a v acc} : writeBytes m a [v] = some m₁ → EnvAccesses m₁ acc m' →
      EnvAccesses m (.write a v :: acc) m'

/-- The environment's accesses in a response touch a reserved byte, as in
the source (`Mem.EnvBadAccess`): the accesses are taken in order, and the
first access to a reserved byte comes after reads that each saw the mapped
byte and writes that each hit mapped memory. -/
inductive EnvBadAccess (R : Nat → Prop) : FMem → List Access → Prop
  | readBad {m a v acc} : R a → EnvBadAccess R m (.read a v :: acc)
  | read {m a v acc} : ¬ R a → m a = some v → EnvBadAccess R m acc → EnvBadAccess R m (.read a v :: acc)
  | writeBad {m a v acc} : R a → EnvBadAccess R m (.write a v :: acc)
  | write {m m₁ a v acc} : ¬ R a → writeBytes m a [v] = some m₁ → EnvBadAccess R m₁ acc →
      EnvBadAccess R m (.write a v :: acc)

def bindParams (ps : List Var) (vs : List (BitVec 64)) : FLocals :=
  (ps.zip vs).foldl (fun env (x, v) => env.set x v) (fun _ => 0)

/-- The environment's use of the free stack `[lo, sp)` while it has
control (its own calls use stack below the bound): those bytes may hold
anything, with the mapping unchanged; every other byte is as before. The
response's accesses are applied afterwards. -/
def EnvMem (lo sp : Nat) (m m' : FMem) : Prop :=
  ∀ a, (lo ≤ a ∧ a < sp → (m' a).isSome = (m a).isSome) ∧ (¬ (lo ≤ a ∧ a < sp) → m' a = m a)

/-- What a returning activation leaves in memory: its frame overhead
`[lo, hi)` may hold anything (the compiled code kept its return address,
saved registers and spills there), with the mapping unchanged; every other
byte is as before. -/
def FrameMem (lo hi : Nat) (m m' : FMem) : Prop :=
  ∀ a, (lo ≤ a ∧ a < hi → (m' a).isSome = (m a).isSome) ∧ (¬ (lo ≤ a ∧ a < hi) → m' a = m a)

/-- The highest stack pointer the environment may call in with, from a
wait state with call stack `stk` and stack pointer `sp`: below a pending
external call's pad, at the aligned stack pointer `frameBase sp` at which
the call was made (the callee may have popped the call's return address,
so the call in may push its own return address into that slot;
twenty-third review, before which it was `sp - 16`), otherwise `sp`. -/
def envTop : List FFrame → Nat → Nat
  | .pending .. :: _, sp => frameBase sp
  | _, sp => sp

/-- The stack pointers the environment may call in with: 16-byte aligned,
above the guard with room for a return address, and at or below `envTop`. -/
def EnvSP (L : Layout) (stk : List FFrame) (sp sp' : Nat) : Prop :=
  sp' % 16 = 0 ∧ L.stackLo + 8 ≤ sp' ∧ sp' ≤ envTop stk sp

/-- Round a size up to the block alignment. -/
def alignUp (n : Nat) : Nat := (n + VerifiedCC.Spike.blockAlign - 1) / VerifiedCC.Spike.blockAlign * VerifiedCC.Spike.blockAlign

section Semantics

variable (fm : FloatModel) (P : Prog) (L : Layout)

/-- The environment breaks its contract at a wait state with call stack
`stk`, memory `m` and stack pointer `sp`. Its use of the free stack comes
first (`EnvMem`), then its accesses. As in the source (`EnvViolation`;
twenty-fourth review), a return is a violation only from a pending
external call, and a call in only outside an internal call. -/
def EnvWrong (stk : List FFrame) (m : FMem) (sp : Nat) : Event → Prop
  | .extRet _ acc => (∃ x k env stk', stk = .pending x k env :: stk') ∧
      ∃ mh, EnvMem L.stackLo sp m mh ∧ EnvBadAccess (StackReserved stk sp) mh acc
  | .callIn f args acc => (∀ x k env stk', stk ≠ .internal x k env :: stk') ∧
      ((∃ mh, EnvMem L.stackLo sp m mh ∧ EnvBadAccess (StackReserved stk sp) mh acc) ∨
        ∀ fn, findFunc P f = some fn → ¬ (fn.exported ∧ args.length = fn.params.length))
  | _ => False

inductive Step : FState → Option Event → FState → Prop
  | skipSeq {s k env stk m sp} : Step (.run .skip (.seq s k) env stk m sp) none (.run s k env stk m sp)
  | skipLoop {c body k env stk m sp} : Step (.run .skip (.loop c body k) env stk m sp) none
      (.run (.loop c body) k env stk m sp)
  | skipEnd {sp₀ k env stk m sp} : Step (.run .skip (.endScope sp₀ k) env stk m sp) none
      (.run .skip k env stk m sp₀)
  /-- Falling off the end returns 0; the frame overhead may hold anything. -/
  | skipStop {sp₀ lo hi env stk m sp m'} : FrameMem lo hi m m' →
      Step (.run .skip (.stop sp₀ lo hi) env stk m sp) none (.ret 0 stk m' sp₀)
  | seq {s₁ s₂ k env stk m sp} : Step (.run (.seq s₁ s₂) k env stk m sp) none
      (.run s₁ (.seq s₂ k) env stk m sp)
  | iteT {c s₁ s₂ k env stk m sp} : evalExpr env c ≠ 0 →
      Step (.run (.ite c s₁ s₂) k env stk m sp) none (.run s₁ k env stk m sp)
  | iteF {c s₁ s₂ k env stk m sp} : evalExpr env c = 0 →
      Step (.run (.ite c s₁ s₂) k env stk m sp) none (.run s₂ k env stk m sp)
  | loopT {c body k env stk m sp} : evalExpr env c ≠ 0 →
      Step (.run (.loop c body) k env stk m sp) none (.run body (.loop c body k) env stk m sp)
  | loopF {c body k env stk m sp} : evalExpr env c = 0 →
      Step (.run (.loop c body) k env stk m sp) none (.run .skip k env stk m sp)
  | assign {x e k env stk m sp} :
      Step (.run (.assign x e) k env stk m sp) none (.run .skip k (env.set x (evalExpr env e)) stk m sp)
  | load {x c e k env stk m sp bs} : ¬ Touches (RunReserved k stk) (evalExpr env e).toNat c.size →
      readBytes m (evalExpr env e).toNat c.size = some bs →
      Step (.run (.load x c e) k env stk m sp) none (.run .skip k (env.set x (decode c bs)) stk m sp)
  /-- A load from reserved stack bytes is undefined. -/
  | loadWrong {x c e k env stk m sp} : Touches (RunReserved k stk) (evalExpr env e).toNat c.size →
      Step (.run (.load x c e) k env stk m sp) none .wrong
  | store {c e₁ e₂ k env stk m sp m'} : ¬ Touches (RunReserved k stk) (evalExpr env e₁).toNat c.size →
      writeBytes m (evalExpr env e₁).toNat (encode c (evalExpr env e₂)) = some m' →
      Step (.run (.store c e₁ e₂) k env stk m sp) none (.run .skip k env stk m' sp)
  /-- A store to reserved stack bytes is undefined. -/
  | storeWrong {c e₁ e₂ k env stk m sp} : Touches (RunReserved k stk) (evalExpr env e₁).toNat c.size →
      Step (.run (.store c e₁ e₂) k env stk m sp) none .wrong
  | ptrAdd {x e₁ e₂ k env stk m sp} : Step (.run (.ptrAdd x e₁ e₂) k env stk m sp) none
      (.run .skip k (env.set x (evalExpr env e₁ + evalExpr env e₂)) stk m sp)
  | ptrToInt {x e k env stk m sp} : Step (.run (.ptrToInt x e) k env stk m sp) none
      (.run .skip k (env.set x (evalExpr env e)) stk m sp)
  | intToPtr {x e k env stk m sp} : Step (.run (.intToPtr x e) k env stk m sp) none
      (.run .skip k (env.set x (evalExpr env e)) stk m sp)
  | ptrEq {x e₁ e₂ k env stk m sp} : Step (.run (.ptrEq x e₁ e₂) k env stk m sp) none
      (.run .skip k (env.set x (if evalExpr env e₁ = evalExpr env e₂ then 1 else 0)) stk m sp)
  | addrOf {x g k env stk m sp a} : L.globalAddr g = some a →
      Step (.run (.addrOf x g) k env stk m sp) none (.run .skip k (env.set x (BitVec.ofNat 64 a)) stk m sp)
  | fop {x op e₁ e₂ k env stk m sp r} : fm.Permitted op (evalExpr env e₁) (evalExpr env e₂) r →
      Step (.run (.fop x op e₁ e₂) k env stk m sp) none (.run .skip k (env.set x r) stk m sp)
  | scope {x n body k env stk m sp} : 0 < n → L.stackLo + alignUp n ≤ sp →
      Step (.run (.scope x n body) k env stk m sp) none
        (.run body (.endScope sp k) (env.set x (BitVec.ofNat 64 (sp - alignUp n))) stk m (sp - alignUp n))
  /-- The new object would reach below the stack: the probe hits the guard. -/
  | scopeFault {x n body k env stk m sp} : 0 < n → sp < L.stackLo + alignUp n →
      Step (.run (.scope x n body) k env stk m sp) none .fault
  /-- An internal call: the callee's frame overhead is reserved below the
  aligned stack pointer; the return restores the caller's `sp`. -/
  | call {x f args k env stk m sp fn} : findFunc P f = some fn → args.length = fn.params.length →
      L.stackLo + L.overhead f ≤ frameBase sp →
      Step (.run (.call x f args) k env stk m sp) none
        (.run fn.body (.stop sp (frameBase sp - L.overhead f) (frameBase sp))
          (bindParams fn.params (args.map (evalExpr env))) (.internal x k env :: stk) m
          (frameBase sp - L.overhead f))
  /-- The callee's frame would reach the guard. -/
  | callFault {x f args k env stk m sp fn} : findFunc P f = some fn → args.length = fn.params.length →
      frameBase sp < L.stackLo + L.overhead f →
      Step (.run (.call x f args) k env stk m sp) none .fault
  /-- A return; the frame overhead may hold anything afterwards. -/
  | ret {e k env stk m sp m'} : FrameMem k.frame.1 k.frame.2 m m' →
      Step (.run (.ret e) k env stk m sp) none (.ret (evalExpr env e) stk m' k.base)
  | retInternal {v x k env stk m sp} : Step (.ret v (.internal x k env :: stk) m sp) none
      (.run .skip k (env.set x v) stk m sp)
  | ext {x f args k env stk m sp} :
      Step (.run (.ext x f args) k env stk m sp) (some (.extCall f (args.map (evalExpr env))))
        (.wait (.pending x k env :: stk) m sp)
  /-- The external call returns; the environment may have used the free
  stack below `sp`, and its accesses are applied in order. -/
  | extRet {x k env stk m sp v acc mh m'} : ¬ EnvTouches (StackReserved (.pending x k env :: stk) sp) acc →
      EnvMem L.stackLo sp m mh → EnvAccesses mh acc m' →
      Step (.wait (.pending x k env :: stk) m sp) (some (.extRet v acc)) (.run .skip k (env.set x v) stk m' sp)
  /-- The environment calls in with stack pointer `sp'` of its choice; the
  callee's frame overhead is reserved below it, and returning gives control
  back to the environment at `sp`. -/
  | callIn {stk m sp sp' f args acc fn mh m'} : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
      findFunc P f = some fn → fn.exported → args.length = fn.params.length →
      ¬ EnvTouches (StackReserved stk sp) acc →
      EnvMem L.stackLo sp m mh → EnvAccesses mh acc m' →
      EnvSP L stk sp sp' → L.stackLo + L.overhead f ≤ sp' →
      Step (.wait stk m sp) (some (.callIn f args acc))
        (.run fn.body (.stop sp (sp' - L.overhead f) sp') (bindParams fn.params args) stk m' (sp' - L.overhead f))
  /-- The environment calls in with too little stack for the callee's frame. -/
  | callInFault {stk m sp sp' f args acc fn mh m'} : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
      findFunc P f = some fn → fn.exported → args.length = fn.params.length →
      ¬ EnvTouches (StackReserved stk sp) acc → EnvMem L.stackLo sp m mh → EnvAccesses mh acc m' →
      EnvSP L stk sp sp' → sp' < L.stackLo + L.overhead f →
      Step (.wait stk m sp) (some (.callIn f args acc)) .fault
  /-- An environment that reads or writes reserved stack bytes (its first
  such access, after accesses consistent with memory, `EnvBadAccess`), or
  calls a function that is not exported or with the wrong arity, broke its
  contract. -/
  | envWrong {stk m sp e} : EnvWrong P L stk m sp e → Step (.wait stk m sp) (some e) .envWrong
  | retOut {v stk m sp} : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
      Step (.ret v stk m sp) (some (.retOut v)) (.wait stk m sp)

end Semantics

def lts (fm : FloatModel) (P : Prog) (L : Layout) : LTS FState Event where
  step := Step fm P L
  final := fun | .wait [] _ _ => True | _ => False
  ub := fun | .wrong => True | _ => False
  envBad := fun | .envWrong => True | _ => False
  fault := fun | .fault => True | _ => False

end VerifiedCC.Spike.Flat
