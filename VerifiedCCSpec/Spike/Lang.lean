/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Spike.Mem
import VerifiedCCSpec.Sem.Behaviour

/-!
# The spike language

A tiny language with just enough to exercise the memory model and the open
semantics (PLAN.md, *The memory bridge*): 64-bit integers, pointers, loads
and stores of bytes, integers and pointers, pointer–integer casts, scoped
stack objects, calls, external calls with callbacks into the unit, and a
floating-point operation whose NaN results are chosen nondeterministically.

The semantics is a labelled transition system in the sense of
`VerifiedCC.Sem`. One translation unit interacts with an environment: it
calls external functions, the environment may call exported functions back
while an external call is in progress, and the environment may write the
memory shared with it. Every event carries ABI-level values (64-bit
integers; pointers as addresses).
-/

namespace VerifiedCC.Spike

open VerifiedCC.Sem

abbrev Var := String

/-- Integer operators. Comparisons yield `0` or `1`. -/
inductive BinOp where
  | add | sub | mul | and | or | xor | eq | ltu
  deriving DecidableEq, Repr

def BinOp.eval : BinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .eq, a, b => if a = b then 1 else 0
  | .ltu, a, b => if a < b then 1 else 0

/-- Pure expressions. Variables may hold any value; operators need integers. -/
inductive Expr where
  | const (v : BitVec 64)
  | var (x : Var)
  | binop (op : BinOp) (a b : Expr)
  deriving DecidableEq, Repr

/-- Floating-point operations on binary64 bit patterns. -/
inductive FOp where
  | add | mul | div
  deriving DecidableEq, Repr

/-- The floating-point model: which results each operation may yield (NaN
payload freedom), and one canonical result used for constant folding. It
is a parameter of the spike; `lean-x86-float`'s C view instantiates it. -/
structure FloatModel where
  Permitted : FOp → BitVec 64 → BitVec 64 → BitVec 64 → Prop
  eval : FOp → BitVec 64 → BitVec 64 → BitVec 64
  eval_permitted : ∀ op a b, Permitted op a b (eval op a b)

inductive Stmt where
  | skip
  | assign (x : Var) (e : Expr)
  | load (x : Var) (c : Mem.Chunk) (p : Expr)
  | store (c : Mem.Chunk) (p : Expr) (v : Expr)
  /-- `x := p + k` on pointers, `k` a signed byte offset. -/
  | ptrAdd (x : Var) (p k : Expr)
  | ptrToInt (x : Var) (p : Expr)
  | intToPtr (x : Var) (e : Expr)
  /-- `x := (p == q)`. -/
  | ptrEq (x : Var) (p q : Expr)
  | addrOf (x : Var) (g : String)
  /-- `x := fop(a, b)`. -/
  | fop (x : Var) (op : FOp) (a b : Expr)
  /-- A stack object of `size` bytes, alive during `body`, pointed to by `x`. -/
  | scope (x : Var) (size : Nat) (body : Stmt)
  | call (x : Var) (f : String) (args : List Expr)
  | ext (x : Var) (f : String) (args : List Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (s₁ s₂ : Stmt)
  | loop (c : Expr) (body : Stmt)
  | ret (e : Expr)
  deriving Repr

structure Func where
  params : List Var
  body : Stmt
  /-- Callable by the environment. -/
  exported : Bool := false
  deriving Repr

/-- Initializer bytes of a global (C11 6.7.9p4: the initializer of an
object with static storage duration is a constant expression; 6.6p9: an
address constant designates an object of static storage duration). A
pointer in an initializer names its target by symbol, not by block
identifier: the loader decides which block a symbol is, so the initial
memory resolves the name through the symbol table (`InitByte.resolve`). -/
inductive InitByte where
  | int (v : BitVec 8)
  /-- Byte `i` (`i < 8`, little-endian) of the address of symbol `name`
  plus `off`. -/
  | sym (name : String) (off : Nat) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The abstract byte an initializer byte denotes, given the blocks of the
symbols (`none` for an undeclared symbol). -/
def InitByte.resolve (genv : String → Option BlockId) : InitByte → Option AByte
  | .int v => some (.int v)
  | .sym name off i => (genv name).map fun b => .frag (.blk b off) i

structure Global where
  name : String
  size : Nat
  init : List InitByte
  exported : Bool := false

structure Prog where
  funcs : List (String × Func)
  globals : List Global

abbrev Locals := Var → Val

def Locals.set (env : Locals) (x : Var) (v : Val) : Locals := fun y => if y = x then v else env y

def evalExpr (env : Locals) : Expr → Option Val
  | .const v => some (.int v)
  | .var x => some (env x)
  | .binop op a b => do
    match ← evalExpr env a, ← evalExpr env b with
    | .int x, .int y => some (.int (op.eval x y))
    | _, _ => none

/-- Evaluate to an integer. Using an indeterminate value, or a pointer as
an integer, is undefined. -/
def evalInt (env : Locals) (e : Expr) : Option (BitVec 64) :=
  match evalExpr env e with
  | some (.int v) => some v
  | _ => none

def evalPtr (env : Locals) (e : Expr) : Option Ptr :=
  match evalExpr env e with
  | some (.ptr p) => some p
  | _ => none

/-- The truth value of a pointer used as a condition, read as by the
memory (`norm`): whether it compares unequal to a null pointer (C11
6.8.4.1p2, 6.8.5p4: the statement runs if the controlling expression
compares unequal to 0, with 0 a null pointer constant for a pointer,
6.3.2.3p3, 6.5.9p5). As for `==` against the null pointer `.addr 0`
(`Mem.PtrEq`), the pointer must be usable (`Mem.LivePtr`): a pointer to an
object whose lifetime has ended is indeterminate, and using it is undefined
(C11 6.2.4p2), so its truth value is `none`. A pointer with provenance
points into (or one past) a live object, and so is never null (6.3.2.3p3:
a null pointer compares unequal to a pointer to any object); a pointer with
empty provenance is null exactly when its address is `0`. Under a
consistent placement this is what `PtrEq` against `.addr 0` gives
(`Mem.ptrTruth_ptrEq`). -/
def Mem.ptrTruth (m : Mem) : Ptr → Option Bool
  | .addr a => some (a != 0)
  | .blk b _ => if m.aliveB b then some true else none
  | .amb _ b₂ _ => if m.aliveB b₂ then some true else none

/-- Evaluate a controlling expression (of `if` or a loop) to its truth
value: an integer is true when nonzero; a pointer as by `Mem.ptrTruth`.
Branching on an indeterminate value (`undef`, `mixed`) is undefined. -/
def evalCond (env : Locals) (m : Mem) (e : Expr) : Option Bool :=
  match evalExpr env e with
  | some (.int v) => some (v != 0)
  | some (.ptr p) => m.ptrTruth (m.norm p)
  | _ => none

/-- Only the null pointer is false. -/
theorem Mem.ptrTruth_norm_false {m : Mem} {p : Ptr} (h : m.ptrTruth (m.norm p) = some false) :
    p = .addr 0 := by
  cases p with
  | addr a => simpa [Mem.norm, Mem.ptrTruth] using h
  | blk b off => simp [Mem.norm, Mem.ptrTruth] at h
  | amb b₁ b₂ i =>
    unfold Mem.norm at h
    repeat' split at h
    all_goals simp [Mem.ptrTruth] at h

/-- Continuations within one function activation. -/
inductive Cont where
  | stop
  | seq (s : Stmt) (k : Cont)
  | loop (c : Expr) (body : Stmt) (k : Cont)
  /-- The end of a `scope`: its object's lifetime ends. -/
  | endScope (b : BlockId) (k : Cont)

/-- Blocks whose lifetime ends when the activation returns. -/
def Cont.scopes : Cont → List BlockId
  | .stop => []
  | .seq _ k | .loop _ _ k => k.scopes
  | .endScope b k => b :: k.scopes

/-- Call-stack frames. -/
inductive Frame where
  /-- An internal call returning into `x`. -/
  | internal (x : Var) (k : Cont) (env : Locals)
  /-- An external call in progress, returning into `x`. -/
  | pending (x : Var) (k : Cont) (env : Locals)

/-! ### Events -/

/-- One access by the environment to the unit's memory: a read of address
`a` that saw byte `v`, or a write of `v` to `a`. -/
inductive Access where
  | read (a : Nat) (v : BitVec 8)
  | write (a : Nat) (v : BitVec 8)
  deriving DecidableEq, Repr

/-- The address an access touches. -/
def Access.addr : Access → Nat
  | .read a _ | .write a _ => a

/-- Events. The environment's responses carry its accesses to memory, in
the order it made them (a read sees the memory after the earlier writes of
the same response), so that what it can observe and change is part of the
trace. -/
inductive Event where
  | extCall (f : String) (args : List (BitVec 64))
  | extRet (v : BitVec 64) (acc : List Access)
  | callIn (f : String) (args : List (BitVec 64)) (acc : List Access)
  | retOut (v : BitVec 64)

inductive State where
  | run (s : Stmt) (k : Cont) (env : Locals) (stk : List Frame) (m : Mem)
  | ret (v : Val) (stk : List Frame) (m : Mem)
  /-- The environment has control. -/
  | wait (stk : List Frame) (m : Mem)
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract (not UB of the program; see
  `Sem.Beh.envBad`). -/
  | envWrong

namespace Mem

/-- An address inside a live block shared with the environment: the block,
its base, and the offset. A block becomes shared when control passes to
the environment (`ExposeClosure`): a block the unit exposed while it ran is
not accessible to the environment until then. -/
def SharedAt (m : Mem) (a : Nat) (b : BlockId) (blk : Block) (base : Nat) : Prop :=
  m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.addr = some base ∧ base ≤ a ∧ a < base + blk.size

/-- The blocks a pointer's provenance designates (as interpreted by `norm`):
its block, or either candidate of an unresolved ambiguous pointer. An
unresolved `amb b₁ b₂ i` that reaches the environment lets it reach both
candidates: the environment's first use may tell them apart either way
(subtracting from it selects `b₁`, an access selects `b₂`). -/
def PtrBlock (p : Ptr) (b : BlockId) : Prop :=
  (∃ o, p = .blk b o) ∨ ∃ b₁ b₂ i, p = .amb b₁ b₂ i ∧ (b = b₁ ∨ b = b₂)

/-- The blocks a value passed to the environment designates beyond the
exposed ones: a pointer's provenance (`PtrBlock`). Integers designate
nothing more: every block an integer could designate is exposed, and
exposed live blocks are reachable anyway (`Reachable`). An indeterminate
value designates nothing. -/
def ValReach (m : Mem) : Val → BlockId → Prop
  | .ptr p, b => PtrBlock (m.norm p) b
  | _, _ => False

/-- The blocks a word of eight consecutive bytes of shared memory
designates beyond the exposed ones: the pointer stored there whole
(`wholePtr`: its eight fragments in order). A lone fragment, or fragments
out of order or of different pointers, carry no usable provenance of their
own; the integer a word spells designates only exposed blocks, which are
reachable anyway. -/
def WordReach (m : Mem) (bs : List AByte) (b : BlockId) : Prop :=
  ∃ p, wholePtr bs = some p ∧ PtrBlock (m.norm p) b

/-- A live block is reachable by the environment: it is exposed, or a
value among `roots` (`ValReach`), or a word stored in a shared live block
(`WordReach`), designates it. A word is eight consecutive bytes `i, ...,
i + 7` at any offset, aligned or not (the environment may copy bytes as it
likes).

Every exposed live block is reachable (PNVI-ae-udi): the environment is
like other C code, and may cast any integer to a pointer, which yields the
provenance of the exposed live object at that address. So an address that
escapes as an integer, however disguised (`addr | 7`, `addr ^ k`, split
across words), gives the environment the object, and so does a local
pointer-to-integer cast whose result never leaves the unit: exposure is the
condition, not the route the integer took. -/
def Reachable (m : Mem) (roots : List Val) (b : BlockId) : Prop :=
  m.isAlive b ∧
  ((∃ blk, m.blocks b = some blk ∧ blk.exposed = true) ∨
   (∃ v ∈ roots, ValReach m v b) ∨
   ∃ b' blk' i, m.blocks b' = some blk' ∧ blk'.alive ∧ blk'.shared ∧
    i + 8 ≤ blk'.size ∧ WordReach m (getBytes blk' i 8) b)

/-- One step of the exposure closure: share (and expose) an unshared
reachable block. -/
inductive ExposeStep (roots : List Val) : Mem → Mem → Prop
  | mk {m m' b blk a} : Reachable m roots b → m.blocks b = some blk → blk.shared = false →
      Share m b m' a → ExposeStep roots m m'

/-- Share with the environment, and expose, everything reachable from
`roots` (the values crossing the boundary), from the exposed live blocks,
and from shared memory (PLAN.md: the environment can access memory exposed
to it through escaped pointers or memory reachable from them; under
PNVI-ae-udi every exposed object is reachable by an integer-to-pointer
cast). -/
inductive ExposeClosure (roots : List Val) : Mem → Mem → Prop
  | done {m} : (∀ b blk, Reachable m roots b → m.blocks b = some blk → blk.shared = true) →
      ExposeClosure roots m m
  | step {m m₁ m₂} : ExposeStep roots m m₁ → ExposeClosure roots m₁ m₂ → ExposeClosure roots m m₂

/-- The environment may read address `a`, see `v`, and leave memory `m'`:
`a` is in a shared live object, and reading its byte is as for the unit's
character reads (`ExposeFrags`). An integer byte must be `v`; an
indeterminate byte (or a fragment of a dangling pointer) may be anything.
A fragment of a live pointer reveals the pointer's block if it is not yet
revealed, at an address some consistent placement gives it and whose byte
is `v`, and exposes it (reading a pointer's representation as integers
exposes it, TS 6010). The memory after the read records that choice, so the
response's later reads of the same or other fragments of that pointer, and
everything after the response, agree with it. Then, as the block may have
become exposed, the sharing closure is taken again (`ExposeClosure` with no
roots), so that the response's later accesses see what the environment can
now reach. -/
def ReadOK (m : Mem) (a : Nat) (v : BitVec 8) (m' : Mem) : Prop :=
  ∃ b blk base m₁, SharedAt m a b blk base ∧ ExposeFrags m [blk.contents (a - base)] m₁ ∧
    (intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) ∧
    ExposeClosure [] m₁ m'

/-- The environment's accesses, applied in order: each read sees a shared
live byte (`ReadOK`, in the memory after the earlier accesses), each write
hits a shared live byte. -/
inductive EnvAccesses : Mem → List Access → Mem → Prop
  | nil {m} : EnvAccesses m [] m
  | read {m m₁ m' a v acc} : ReadOK m a v m₁ → EnvAccesses m₁ acc m' → EnvAccesses m (.read a v :: acc) m'
  | write {m m' a v acc b blk base} : SharedAt m a b blk base →
      EnvAccesses (m.update b (setBytes blk (a - base) [.int v])) acc m' → EnvAccesses m (.write a v :: acc) m'

/-- The environment's accesses in a response break its contract. The
accesses are taken in order (as by `EnvAccesses`, here and on the flat and
x86 machines). The response is a violation if its first access outside
shared memory comes after reads that each saw the source's byte (`ReadOK`,
including the address choices their pointer fragments forced) and writes
that each hit shared memory. A read of shared memory that disagrees with
the source's byte, or with an address an earlier read of the response
chose, before any violation, is neither: no source execution makes this
response, so the source has no step for it (it can be neither excused as a
violation nor accepted). -/
inductive EnvBadAccess : Mem → List Access → Prop
  | readBad {m a v acc} : (∀ b blk base, ¬ SharedAt m a b blk base) → EnvBadAccess m (.read a v :: acc)
  | read {m m₁ a v acc} : ReadOK m a v m₁ → EnvBadAccess m₁ acc → EnvBadAccess m (.read a v :: acc)
  | writeBad {m a v acc} : (∀ b blk base, ¬ SharedAt m a b blk base) → EnvBadAccess m (.write a v :: acc)
  | write {m a v acc b blk base} : SharedAt m a b blk base →
      EnvBadAccess (m.update b (setBytes blk (a - base) [.int v])) acc → EnvBadAccess m (.write a v :: acc)

end Mem

/-- Convert values passed to the environment to ABI integers. Pointers are
converted to their addresses, exposing them. -/
inductive ToAbi : Mem → List Val → Mem → List (BitVec 64) → Prop
  | nil {m} : ToAbi m [] m []
  | int {m m' v vs is} : ToAbi m vs m' is → ToAbi m (.int v :: vs) m' (v :: is)
  | ptr {m m₁ m' p vs a is} : Mem.PtrToInt m (m.norm p) m₁ a → ToAbi m₁ vs m' is →
      ToAbi m (.ptr p :: vs) m' (a :: is)

/-- An indeterminate (`undef`) or partly indeterminate (`mixed`) value. It
may be copied (assigned) and stored, but not otherwise used: passing it to
a function or returning it to a caller, inside the unit or to the
environment, is undefined. -/
def Val.Indet : Val → Prop
  | .undef | .mixed _ => True
  | .int _ | .ptr _ => False

def bindParams (ps : List Var) (vs : List Val) : Locals :=
  (ps.zip vs).foldl (fun env (x, v) => env.set x v) (fun _ => .undef)

/-- Free a list of blocks. -/
def freeAll (m : Mem) : List BlockId → Mem
  | [] => m
  | b :: bs => match m.blocks b with
    | some blk => freeAll (m.free b blk) bs
    | none => freeAll m bs

section Semantics

variable (fm : FloatModel) (P : Prog) (genv : String → Option BlockId)

def findFunc (f : String) : Option Func := P.funcs.lookup f

/-- The memory operation or conversion of `s` has no defined outcome. -/
def MemOpUndefined : Stmt → Locals → Mem → Prop
  | .assign _ e, env, _ => evalExpr env e = none
  | .load _ c e, env, m => ∀ p, evalPtr env e = some p → ¬ ∃ m' v, Mem.Load m c p m' v
  | .store c e₁ e₂, env, m => ∀ p v, evalPtr env e₁ = some p → evalExpr env e₂ = some v →
      ¬ ∃ m', Mem.Store m c p v m'
  | .ptrAdd _ e₁ e₂, env, m => ∀ p n, evalPtr env e₁ = some p → evalInt env e₂ = some n →
      ¬ ∃ p', Mem.PtrAdd m (m.norm p) n.toInt p'
  | .ptrToInt _ e, env, m => ∀ p, evalPtr env e = some p →
      ¬ (Mem.LivePtr m (m.norm p) ∧ ∃ m' v, Mem.PtrToInt m (m.norm p) m' v)
  | .intToPtr _ e, env, _ => evalInt env e = none
  | .ptrEq _ e₁ e₂, env, m => ∀ p q, evalPtr env e₁ = some p → evalPtr env e₂ = some q →
      ¬ ∃ r, Mem.PtrEq m (m.norm p) (m.norm q) r
  | .addrOf _ g, _, _ => genv g = none
  | .fop _ _ e₁ e₂, env, _ => evalInt env e₁ = none ∨ evalInt env e₂ = none
  | .ret e, env, _ => evalExpr env e = none
  /- An object that cannot be placed: no placement of every block, the new
  one included, is consistent (`Mem.Consistent`: aligned, nonzero, not
  wrapping, disjoint from the blocks whose lifetimes overlap, agreeing
  with the revealed addresses and the comparisons made so far). This is
  an explicit restriction of the supported source domain, not UB from the
  standard (PLAN.md, *Undefined behaviour must be justified*): "object too
  large to place", either too large for the address space at all (`n +
  blockAlign ≥ 2 ^ 64`) or with the address space exhausted by the objects
  alive with it. An object of size zero is undefined (C11 6.7.6.2p5: the
  size of a variable length array shall be greater than zero; for a
  constant size it is a constraint violation, 6.7.6.2p1).
  (Code generation rejects it too.) -/
  | .scope _ n _, _, m => n = 0 ∨ ¬ ∃ pl, Mem.Consistent (m.alloc n).1 pl
  | _, _, _ => False
/-- The environment broke its contract: its accesses do (`Mem.EnvBadAccess`),
or it calls a function that is not exported, or with the wrong arity (this
depends on the event alone, so it is a violation whatever the response
read). An event is a violation only where the environment may make it at
all, as for the steps that accept it (twenty-fourth review): a return
(`extRet`) only from a pending external call, as `Step.extRet`, and a call
in (`callIn`) only where the unit is not inside an internal call, as
`Step.callIn`. So an unsolicited return, from the quiescent state say, has
no step whatever its accesses. -/
def EnvViolation (stk : List Frame) (m : Mem) : Event → Prop
  | .extRet _ acc => (∃ x k env stk', stk = .pending x k env :: stk') ∧ Mem.EnvBadAccess m acc
  | .callIn f args acc => (∀ x k env stk', stk ≠ .internal x k env :: stk') ∧ (Mem.EnvBadAccess m acc ∨
      ∀ fn, findFunc P f = some fn → ¬ (fn.exported ∧ args.length = fn.params.length))
  | _ => False


/-- The step relation. UB rules are explicit and cite the reason. -/
inductive Step : State → Option Event → State → Prop
  -- Sequencing and control.
  | skipSeq {s k env stk m} : Step (.run .skip (.seq s k) env stk m) none (.run s k env stk m)
  | skipLoop {c body k env stk m} : Step (.run .skip (.loop c body k) env stk m) none
      (.run (.loop c body) k env stk m)
  | skipEnd {b k env stk m} : Step (.run .skip (.endScope b k) env stk m) none
      (.run .skip k env stk (freeAll m [b]))
  | skipStop {env stk m} : Step (.run .skip .stop env stk m) none (.ret (.int 0) stk m)
  | seq {s₁ s₂ k env stk m} : Step (.run (.seq s₁ s₂) k env stk m) none (.run s₁ (.seq s₂ k) env stk m)
  | iteT {c s₁ s₂ k env stk m} : evalCond env m c = some true →
      Step (.run (.ite c s₁ s₂) k env stk m) none (.run s₁ k env stk m)
  | iteF {c s₁ s₂ k env stk m} : evalCond env m c = some false →
      Step (.run (.ite c s₁ s₂) k env stk m) none (.run s₂ k env stk m)
  | loopT {c body k env stk m} : evalCond env m c = some true →
      Step (.run (.loop c body) k env stk m) none (.run body (.loop c body k) env stk m)
  | loopF {c body k env stk m} : evalCond env m c = some false →
      Step (.run (.loop c body) k env stk m) none (.run .skip k env stk m)
  /-- Branching on an indeterminate value, or on a pointer to an object
  whose lifetime has ended (C11 6.2.4p2), is undefined (`evalCond`). -/
  | condUB {s k env stk m c s₁ s₂ body} : (s = .ite c s₁ s₂ ∨ s = .loop c body) → evalCond env m c = none →
      Step (.run s k env stk m) none .wrong
  -- Assignments and memory.
  | assign {x e k env stk m v} : evalExpr env e = some v →
      Step (.run (.assign x e) k env stk m) none (.run .skip k (env.set x v) stk m)
  | load {x c e k env stk m p m' v} : evalPtr env e = some p → Mem.Load m c p m' v →
      Step (.run (.load x c e) k env stk m) none (.run .skip k (env.set x v) stk m')
  | store {c e₁ e₂ k env stk m p v m'} : evalPtr env e₁ = some p → evalExpr env e₂ = some v →
      Mem.Store m c p v m' → Step (.run (.store c e₁ e₂) k env stk m) none (.run .skip k env stk m')
  | ptrAdd {x e₁ e₂ k env stk m p n p'} : evalPtr env e₁ = some p → evalInt env e₂ = some n →
      Mem.PtrAdd m (m.norm p) n.toInt p' → Step (.run (.ptrAdd x e₁ e₂) k env stk m) none
        (.run .skip k (env.set x (.ptr p')) stk (m.commitAdd p n.toInt))
  | ptrToInt {x e k env stk m p m' v} : evalPtr env e = some p → Mem.LivePtr m (m.norm p) →
      Mem.PtrToInt m (m.norm p) m' v → Step (.run (.ptrToInt x e) k env stk m) none
        (.run .skip k (env.set x (.int v)) stk m')
  | intToPtr {x e k env stk m v p} : evalInt env e = some v → Mem.IntToPtr m v p →
      Step (.run (.intToPtr x e) k env stk m) none (.run .skip k (env.set x (.ptr p)) stk m.bumpAmb)
  | ptrEq {x e₁ e₂ k env stk m p q r} : evalPtr env e₁ = some p → evalPtr env e₂ = some q →
      Mem.PtrEq m (m.norm p) (m.norm q) r → Step (.run (.ptrEq x e₁ e₂) k env stk m) none
        (.run .skip k (env.set x (.int (if r then 1 else 0))) stk (m.observe (m.norm p) (m.norm q) r))
  | addrOf {x g k env stk m b} : genv g = some b →
      Step (.run (.addrOf x g) k env stk m) none (.run .skip k (env.set x (.ptr (.blk b 0))) stk m)
  | fop {x op e₁ e₂ k env stk m a b r} : evalInt env e₁ = some a → evalInt env e₂ = some b →
      fm.Permitted op a b r → Step (.run (.fop x op e₁ e₂) k env stk m) none
        (.run .skip k (env.set x (.int r)) stk m)
  /-- An undefined memory operation or conversion: no defined outcome exists
  (the reasons are given with each relation in `Spike.Mem`), or an operand
  has the wrong kind or is indeterminate. -/
  | memUB {s k env stk m} : MemOpUndefined genv s env m → Step (.run s k env stk m) none .wrong
  /-- A stack object, if it can be placed (otherwise `memUB`). -/
  | scope {x n body k env stk m} : 0 < n → (∃ pl, Mem.Consistent (m.alloc n).1 pl) →
      Step (.run (.scope x n body) k env stk m) none
        (.run body (.endScope (m.alloc n).2 k) (env.set x (.ptr (.blk (m.alloc n).2 0))) stk (m.alloc n).1)
  -- Calls.
  | call {x f args k env stk m fn vs} : findFunc P f = some fn → args.mapM (evalExpr env) = some vs →
      vs.length = fn.params.length → (∀ v ∈ vs, ¬ v.Indet) →
      Step (.run (.call x f args) k env stk m) none
        (.run fn.body .stop (bindParams fn.params vs) (.internal x k env :: stk) m)
  /-- Returning into the unit: the activation's objects die; the value is
  passed on as it is (a pointer to one of them is now dangling). -/
  | ret {e k env stk m v} : evalExpr env e = some v → (∃ x k' env' stk', stk = .internal x k' env' :: stk') →
      ¬ v.Indet → Step (.run (.ret e) k env stk m) none (.ret v stk (freeAll m k.scopes))
  /-- Returning to the environment: the value is converted to its ABI bits
  (`ToAbi`, exposing a pointer's block) while the activation's objects are
  still alive, and only then do their lifetimes end. So returning the
  address of a local object is defined (the environment receives a dangling
  address, which it may discard); using that address is the environment's
  business. The sharing closure is taken by `retOut`, after the unwinding,
  so the dead object is not shared. -/
  | retTop {e k env stk m v m₁ i} : evalExpr env e = some v → (∀ x k' env' stk', stk ≠ .internal x k' env' :: stk') →
      ToAbi m [v] m₁ [i] → Step (.run (.ret e) k env stk m) none (.ret (.int i) stk (freeAll m₁ k.scopes))
  /-- Returning an indeterminate value to the environment is undefined,
  including a pointer to an object whose lifetime ended before the
  `return` (its value is indeterminate, C11 6.2.4p2). -/
  | retTopUB {e k env stk m v} : evalExpr env e = some v → (∀ x k' env' stk', stk ≠ .internal x k' env' :: stk') →
      (¬ ∃ m₁ i, ToAbi m [v] m₁ [i]) → Step (.run (.ret e) k env stk m) none .wrong
  /-- Returning an indeterminate or partly indeterminate value into the
  unit is undefined, as returning it to the environment is (`retTopUB`):
  see `callArgUB`. -/
  | retUB {e k env stk m v} : evalExpr env e = some v → (∃ x k' env' stk', stk = .internal x k' env' :: stk') →
      v.Indet → Step (.run (.ret e) k env stk m) none .wrong
  | retInternal {v x k env stk m} : Step (.ret v (.internal x k env :: stk) m) none
      (.run .skip k (env.set x v) stk m)
  /-- A call with an unknown callee, wrong arity, or an undefined argument. -/
  | callUB {x f args k env stk m} :
      (∀ fn, findFunc P f = some fn → ∀ vs, args.mapM (evalExpr env) = some vs → vs.length ≠ fn.params.length) →
      Step (.run (.call x f args) k env stk m) none .wrong
  /-- Passing an indeterminate or partly indeterminate value to a function
  of the unit is undefined, as passing it to the environment is (`extUB`).
  The argument expression is converted as by assignment from the caller's
  local variable (C11 6.5.2.2p4, 6.3.2.1p2: an automatic object whose address
  is never taken, as the spike's locals are, read while uninitialised, is
  undefined); for a value loaded from memory (`mixed`, or `undef` from a
  character read), C would pass an indeterminate value instead, so there
  this is an explicit restriction of the supported source domain
  (docs/design/MEMORY-SPIKE.md, *Bytes and the uninitialised-read rule*).
  Copying the value into a local variable or memory stays defined. -/
  | callArgUB {x f args k env stk m vs} : args.mapM (evalExpr env) = some vs → (∃ v ∈ vs, v.Indet) →
      Step (.run (.call x f args) k env stk m) none .wrong
  -- The environment.
  | ext {x f args k env stk m vs m₁ is m'} : args.mapM (evalExpr env) = some vs →
      ToAbi m vs m₁ is → Mem.ExposeClosure vs m₁ m' →
      Step (.run (.ext x f args) k env stk m) (some (.extCall f is)) (.wait (.pending x k env :: stk) m')
  /-- Passing an indeterminate value to the environment is undefined. -/
  | extUB {x f args k env stk m} : (∀ vs, args.mapM (evalExpr env) = some vs → ¬ ∃ m₁ is, ToAbi m vs m₁ is) →
      Step (.run (.ext x f args) k env stk m) none .wrong
  | extRet {x k env stk m v acc m'} : Mem.EnvAccesses m acc m' →
      Step (.wait (.pending x k env :: stk) m) (some (.extRet v acc)) (.run .skip k (env.set x (.int v)) stk m')
  | callIn {stk m f args acc fn m'} : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
      findFunc P f = some fn → fn.exported → args.length = fn.params.length →
      Mem.EnvAccesses m acc m' →
      Step (.wait stk m) (some (.callIn f args acc))
        (.run fn.body .stop (bindParams fn.params (args.map .int)) stk m')
  /-- Handing the returned value to the environment, and the sharing
  closure. A `return` statement has already converted the value
  (`retTop`), and falling off the end returns `0`, so `ToAbi` is the
  identity here. -/
  | retOut {v stk m m₁ i m'} : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
      ToAbi m [v] m₁ [i] → Mem.ExposeClosure [v] m₁ m' →
      Step (.ret v stk m) (some (.retOut i)) (.wait stk m')
  /-- Returning an indeterminate value to the environment is undefined
  (not reached: `retTopUB` comes first). -/
  | retOutUB {v stk m} : (∀ x k env stk', stk ≠ .internal x k env :: stk') →
      (¬ ∃ m₁ i, ToAbi m [v] m₁ [i]) → Step (.ret v stk m) none .wrong
  /-- An environment that reads or writes outside shared memory (its first
  such access, after accesses consistent with the source, `Mem.EnvBadAccess`),
  or calls a function that is not exported or with the wrong arity, broke its
  contract. This is
  not undefined behaviour: the correctness theorems are about environments
  that keep their contracts. -/
  | envBad {stk m e} : EnvViolation P stk m e → Step (.wait stk m) (some e) .envWrong

end Semantics

end VerifiedCC.Spike

namespace VerifiedCC.Spike

open VerifiedCC.Sem

/-- The spike semantics as a labelled transition system. The unit is
quiescent, and may stop, when the environment has control and no external
call is in progress. -/
def lts (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) : LTS State Event where
  step := Step fm P genv
  final := fun | .wait [] _ => True | _ => False
  ub := fun | .wrong => True | _ => False
  envBad := fun | .envWrong => True | _ => False

end VerifiedCC.Spike
