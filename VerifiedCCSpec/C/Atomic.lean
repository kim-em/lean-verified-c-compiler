/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr
import VerifiedCCSpec.C.FltCompound

/-!
# Atomics under the sequential semantics

The frontend gives every atomic operation as an explicit node with its
memory order (lean-c-frontend `docs/AST.md`, *Atomic operations*): the
lvalue conversion of an `_Atomic` object is a sequentially consistent
`atomicLoad` (C11 6.3.2.1p2), simple assignment an `atomicStore`
(6.5.16.1), compound assignment and `++`/`--` an `atomicRMW` (6.5.16.2p3,
6.5.2.4p2), and the `<stdatomic.h>` generic functions (7.17), GCC's
`__atomic_*` and `__sync_*` builtins and Clang's `__c11_atomic_*` builtins
the nodes their table gives.

The semantics has one thread, so an atomic operation is a single access
(or, for a read-modify-write, a read and a write in one step, with
nothing between them), and its memory order changes nothing: an order
only constrains what other threads may observe (5.1.2.4, 7.17.3). An
order that the operation does not allow (`release` on a load, 7.17.7.2p2)
is undefined behaviour (C11 4p2: a "shall" outside a constraint), so
those rules have an order premise. Each step is labelled with what it
did to memory (`AtomicAcc`: the order, the object's bytes, the values
read and written), so that the concurrency milestone (PLAN.md, milestone
10) can refine `Step.atomic` into an interaction with the memory model
without rewriting the rules; the sequential semantics drops the label
(`Step.atomic` is silent). An atomic access of bytes of an object
defined `volatile` (`AtomicAcc.VolHit`) is a volatile access too, with
one event (`Step.atomicVol`): through a non-volatile `_Atomic` lvalue it
is more defined than C17 (6.7.3p7 (N1570's p6) makes it undefined;
docs/C-SEMANTICS.md, *Atomics*, *Volatile*).

Sequencing: the operands of an atomic operation are unsequenced with
each other (`NoConflict`, as a call's arguments, 6.5.2.2p10), and the
operation is sequenced like a call: its operands' accesses are settled
when it yields its value, and its own accesses are not in the value's
footprint (they are indeterminately sequenced with the rest of the full
expression, as a callee's are). For the generic functions this is
6.5.2.2p10; for the operators on `_Atomic` objects, which the frontend's
nodes do not distinguish from the functions, it is more defined than
C17 (docs/C-SEMANTICS.md, *Atomics*: a model choice).

docs/C-SEMANTICS.md, *Atomics*, explains each choice.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- What an atomic operation did, for the concurrency milestone. The
sequential semantics observes the span it accessed and, for a hit, the
values: an access whose span hits a volatile bit (`AtomicAcc.VolHit`)
is a volatile one, and the label's values read and written are its
event's operands (`Step.atomicVol`, `HitEv`). -/
inductive AtomicAcc where
  /-- An atomic access with `order` to the `size` bytes at `off` of the
  object `blk`: the value it read (none for a store) and the value it
  wrote (none for a load). A read-modify-write and an exchange read and
  write in one indivisible access. -/
  | access (order : MemOrder) (blk : BlockId) (off size : Nat) (read written : Option Val)
  /-- A successful compare-exchange: the indivisible atomic access with
  `order` (the success order) to the `size` bytes at `off` of `blk`,
  which read `old` and wrote `new`, and, between its read and its write,
  the ordinary (non-atomic) read of `*expected`, the `size` bytes at
  `eoff` of `eblk`, which read `expected` (7.17.7.4p3). `expected` is
  the same as `old` in the sense of `AtomicSame`, not necessarily equal:
  two pointers with the same address and different provenance compare
  the same. The rules make them in that order (`AtomicStep.casOk`); with
  one thread the order of the two reads is not observable, and C17 does
  not fix it. -/
  | casOk (order : MemOrder) (blk : BlockId) (off size : Nat) (old new : Val) (eblk : BlockId) (eoff : Nat)
      (expected : Val)
  /-- A failed compare-exchange: the atomic read with `order` (the
  failure order) of the `size` bytes at `off` of `blk`, which read `v`,
  the ordinary (non-atomic) read of `*expected`, the `size` bytes at
  `eoff` of `eblk`, which read `expected`, then the ordinary write into
  `*expected` of the bytes `v` was read from (7.17.7.4p3 and p4,
  `Mem.CasWriteBack`), in that order in the rules
  (`AtomicStep.casFail`; the order of the two reads is not observable
  with one thread). The write is not part of the atomic operation
  (another thread may come between the atomic read and it), but no
  evaluation of the caller comes between them (6.5.2.2p10), so the
  sequential semantics makes them one step. -/
  | casFail (order : MemOrder) (blk : BlockId) (off size : Nat) (v : Val) (eblk : BlockId) (eoff : Nat)
      (expected : Val)
  /-- `atomic_thread_fence(order)` (7.17.4.1). -/
  | fence (order : MemOrder)
  /-- `atomic_signal_fence(order)` (7.17.4.2). -/
  | signalFence (order : MemOrder)
  deriving Repr

/-- The `n` bytes at `off` of the block `b` of `m` include a bit of an
object defined `volatile`, as the block's marks record it
(`Block.VolBits`, at every bit of each byte, as for an ordinary access
of whole bytes): a byte of `union { volatile int v; _Atomic int a; }`
is no volatile bit, since the non-volatile `a` covers it too, and an
access that reaches one volatile bit among others hits. -/
def Mem.VolHitAt (m : Mem) (b : BlockId) (off n : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.VolBits off n (fun _ => 255)

/-- The atomic access of a label hits a volatile bit (`Mem.VolHitAt` of
the bytes of its object it reads or writes; not of `*expected`, whose
access is ordinary): it is then a volatile atomic access too
(`Step.atomicVol`, `AtomicVolStep.hitLoad` and the other `hit`
rules, with `HitEv`'s event). A fence accesses nothing. -/
def AtomicAcc.VolHit (m : Mem) : AtomicAcc → Prop
  | .access _ b off sz _ _ | .casOk _ b off sz _ _ _ _ _ | .casFail _ b off sz _ _ _ _ => m.VolHitAt b off sz
  | .fence _ | .signalFence _ => False

/-- The access of an atomic operation's object, through an lvalue of type
`t` (atomic or not, lean-c-frontend `docs/AST.md`, *Atomic operations*):
the chunk and alignment of its scalar access (`accessOf`, which gives an
atomic integer or pointer type its base's chunk and its own alignment),
if the object is lock-free on the target (`Target.isLockFreeObj`: 1, 2,
4 or 8 bytes, aligned to its size; docs/PROFILE.md, *Atomics and TLS*).
The frontend gives an atomic node only for a lock-free object; the others
are calls of `libatomic`. Whether the access is volatile is decided by
the rules: a load, store or exchange through a volatile lvalue, and
every operation whose access hits bytes of an object defined `volatile`
(`AtomicAcc.VolHit`), also makes a volatile event (`Step.atomicVol`); a
read-modify-write or a compare-exchange through a volatile lvalue is
outside the semantics. -/
def atomicAccessOf (T : Target) (es : Array EnumInfo) (t : QualType) : Option (Chunk × Nat) :=
  match accessOf T es t with
  | some (c, al) => if T.isLockFreeObj c.size al then some (c, al) else none
  | none => none

/-- `atomicAccessOf`, for an object that is not volatile. -/
def atomicAccessNV (T : Target) (es : Array EnumInfo) (t : QualType) : Option (Chunk × Nat) :=
  if t.quals.volatile then none else atomicAccessOf T es t

/-- The order an atomic access is labelled with: `consume` as `acquire`
(as GCC implements it, and as the concurrency milestone reads it; the
validity of an order is checked on the order as written). -/
def labelOrder : MemOrder → MemOrder
  | .consume => .acquire
  | o => o

/-! ### The atomic memory operations

Every atomic rule reaches the object's bytes through these, which carry
the order. With one thread they are the ordinary read and store
(`Mem.LoadV`, `Mem.Store`): the value read is decoded from the bytes of
the memory the step is given, and an indeterminate byte of an object that
is not `register`-like is picked as an ordinary read picks it
(`Mem.LoadChar.pick`, `Mem.LoadV.wide`: C17 3.19.3, 6.2.6.1p3–5; the
value read has the lvalue's non-atomic type, 6.3.2.1p2, and an atomic
object not initialised is indeterminate, 7.17.2.1p2). The
concurrency milestone gives them their meaning in the memory model. -/

/-- An atomic load with order `o`. -/
def Mem.ALoad (_o : MemOrder) (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b : BlockId) (off : Nat) (m' : Mem)
    (v : Val) : Prop :=
  m.LoadV c al p b off m' v

/-- An atomic store with order `o`. -/
def Mem.AStore (_o : MemOrder) (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (v : Val) (b : BlockId) (off : Nat)
    (m' : Mem) : Prop :=
  m.Store c al p v b off m'

/-- An atomic read-modify-write with order `o`, indivisible: it reads `x`
(memory `m₁` after the read), and, from the memory `m₂` in which the new
value was computed, writes `z`. -/
def Mem.ARmw (_o : MemOrder) (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b : BlockId) (off : Nat) (m₁ : Mem)
    (x : Val) (m₂ : Mem) (z : Val) (m₃ : Mem) : Prop :=
  m.LoadV c al p b off m₁ x ∧ m₂.Store c al p z b off m₃

/-- The atomic read of a failed compare-exchange, with its failure order. -/
def Mem.ACasFail (_o : MemOrder) (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (b : BlockId) (off : Nat) (m' : Mem)
    (v : Val) : Prop :=
  m.LoadV c al p b off m' v

/-- The `n` bytes at `off` of the object `b` may be modified (C11
6.7.3p6: no bit of them `const`, `Block.WritableBytes`). -/
def Mem.WritableAt (m : Mem) (b : BlockId) (off n : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.WritableBytes off n

/-- The chunk through which a compare-exchange compares the object with
`*expected`. C17 compares object representations (7.17.7.4p3, and the
`memcmp` of its NOTE, p4). A `_Bool` byte has padding bits, and a
byte other than 0 and 1 has no `_Bool` value (6.2.6.1p5), so `_Bool` is
compared as `unsigned char`; the failure's copy is of bytes
(`Mem.CasWriteBack`). On this target no other integer
type has padding bits, so its value is its representation. -/
def casChunk : Chunk → Chunk
  | .bool => .int 1 false
  | c => c

/-- A failed compare-exchange's write-back (7.17.7.4p3, the `memcpy` of
its NOTE, p4): the `size` bytes at `off` of the object `b` are copied,
as abstract bytes, to `*expected`, at `eoff` of `eb`, which must be
writable (6.7.3p6). Pointer fragments keep their provenance, as for
`Red.memcpy`, and nothing is decoded or re-encoded. -/
def Mem.CasWriteBack (m : Mem) (b : BlockId) (off size : Nat) (eb : BlockId) (eoff : Nat) (m' : Mem) : Prop :=
  ∃ blk eblk, m.blocks b = some blk ∧ m.blocks eb = some eblk ∧ eblk.WritableBytes eoff size ∧
    m' = m.update eb (Mem.setBytes eblk eoff (Mem.getBytes blk off size))

/-- The orders a compare-exchange may have (C11 7.17.7.4p2): the failure
order is neither `release` nor `acq_rel`, and no stronger than the success
order, as GCC ranks them (`MemOrder.rank`: `relaxed` < `consume` <
`acquire` < `release` < `acq_rel` < `seq_cst`). -/
def casOrdersOk (success failure : MemOrder) : Bool :=
  failure.isLoadOrder && decide (failure.rank ≤ success.rank)

/-- The value of an atomic store: none for the builtins and functions,
whose type is `void`, the stored value for an assignment (6.5.16p3). -/
def storeResult (t : CType) (v : Val) : Val :=
  match t with
  | .void => .void
  | _ => v

/-- The new value of an atomic read-modify-write on an object of
(non-atomic) type `A`, from the old value `x` and the operand `y`
(lean-c-frontend `AtomicRMWOp`): `AtomicRMWNew T P A op m x y m' z`, in the unit `P`. -/
inductive AtomicRMWNew (T : Target) (P : Program) (A : CType) : AtomicRMWOp → Mem → Val → Val → Mem → Val → Prop
  /-- As compound assignment computes (6.5.16.2p3): the old value
  converted to the computation type, combined with the operand by an
  integer operation (undefined in the cases of `intArith`: a signed
  overflow of `x += 1` on an `_Atomic int`, 6.5p5; the fetch builtins
  compute in the unsigned type, so they wrap, 7.17.7.5p3), and converted
  back. -/
  | arith {o k ct tc fc fe m x b m₁ a s w z m₂ z'} : Conv T P m tc A ct.ty x m₁ (.int a) →
      arithIntOf k = some (s, w) → intArith o s w a b = some z → Conv T P m₁ fc ct.ty A (.int z) m₂ z' →
      AtomicRMWNew T P A (.arith o k ct tc fc fe) m x (.int b) m₂ z'
  /-- GCC's nand: `~(old & operand)` in the computation type, converted
  back (GCC's manual, *__atomic Builtins*). -/
  | nand {k ct tc fc m x b m₁ a s w z z₁ m₂ z'} : Conv T P m tc A ct.ty x m₁ (.int a) →
      arithIntOf k = some (s, w) → intArith .bitAnd s w a b = some z → intUnary .bitNot s w z = some z₁ →
      Conv T P m₁ fc ct.ty A (.int z₁) m₂ z' →
      AtomicRMWNew T P A (.nand k ct tc fc) m x (.int b) m₂ z'
  /-- The same on `float` and `double` (6.5.16.2p3, F.3): the old value
  converted to the computation type, the floating operation (`FltArith`,
  never undefined), and converted back. The whole is one indivisible
  access (GCC's compare-exchange loop, with its `feholdexcept` and
  `feupdateenv` around it, as 6.5.16.2p3's NOTE describes; the exception
  flags are not observed, docs/C-SEMANTICS.md, *Floating point*). Not
  under `#pragma STDC FENV_ACCESS ON` (`fenvAccess`), which the semantics
  does not support. The conversion back to an `_Atomic _Bool` is the
  comparison with zero (6.3.1.2, `fltBack`, as for `Red.fcompound`). -/
  | farith {o k ct tc fc m x m₁ a f b z m₂ z'} : arithFltOf T k = some f → Conv T P m tc A ct.ty x m₁ a →
      FltArith f o a b z → Conv T P m₁ (fltBack fc A) ct.ty A z m₂ z' →
      AtomicRMWNew T P A (.arith o k ct tc fc false) m x b m₂ z'
  /-- `p += n`, `p -= n`, `p++`, `p--` on an atomic pointer: pointer
  arithmetic scaled by the element size (6.5.16.2p3, 6.5.6p8), undefined
  out of the object, as `Red.ptrCompound`. -/
  | ptrAdd {sz : Nat} {sub m q n q'} : m.PtrAdd (m.norm q) ((if sub then -n else n) * sz) q' →
      AtomicRMWNew T P A (.ptrAdd sz sub false) m (.ptr q) (.int n)
        (m.commitAdd q ((if sub then -n else n) * sz)) (.ptr q')
  /-- The fetch builtins on a pointer (`address`): on the address,
  `(A)((uintptr_t)old ± (uintptr_t)n * sz)`, wrapping, never undefined
  from the arithmetic (7.17.7.5p3; GCC's `__atomic` and `__sync` ones do
  not scale, `sz` 1). The conversions are the ordinary ones: the old
  pointer's address is exposed, and the result designates an object
  only as an integer-to-pointer conversion of it does (TS 6010). -/
  | ptrAddr {sz : Nat} {sub m q n m₁ a m₂ v} : Conv T P m .pointerToInt A (.int T.uintptrT) (.ptr q) m₁ (.int a) →
      Conv T P m₁ .intToPointer (.int T.uintptrT) A
        (.int (convInt T T.uintptrT (a + (if sub then -1 else 1) * convInt T T.uintptrT n * sz))) m₂ v →
      AtomicRMWNew T P A (.ptrAdd sz sub true) m (.ptr q) (.int n) m₂ v

/-- The read-modify-write operations the semantics covers, on an object
of (non-atomic) type `A`: integer operations, `+ - * /` on `float` and
`double` (not under `FENV_ACCESS`) with conversions of the slice
(`FltCompoundInSlice`, as for the non-atomic operator: a node with a
conversion the slice has not is stuck, not undefined; `x += 1.0` on an
`_Atomic __int128 x` has its conversions, `Conv.wideToFlt` and
`Conv.fltToWide`, and is covered wherever the object is lock-free,
which on the baseline target it is not), and pointer arithmetic. Complex operations,
and GCC's `x += p` on an integer object (`intPtrAdd`, as the non-atomic
`intPtrAddAssign`, which the semantics does not cover either), are
stuck. -/
def AtomicRMWOpIn (T : Target) (es : Array EnumInfo) (A : CType) : AtomicRMWOp → Prop
  | .arith o k ct tc fc fe =>
      (arithIntOf k).isSome ∨ (fe = false ∧ FltCompoundInSlice T es o k A ct.ty tc fc)
  | .nand k _ _ _ => (arithIntOf k).isSome
  | .ptrAdd .. => True
  | .intPtrAdd .. => False

/-- The comparison of a compare-exchange (7.17.7.4p3, NOTE 1 in p4: as `memcmp`
of the object representations): integers by value, which is their
representation; `float` and `double` by bit pattern (so `-0.0` and `+0.0`
differ, and a NaN equals itself when its bits do); pointers as `==` compares them (`Mem.PtrEq`, an
unspecified outcome recorded as a placement constraint). An
indeterminate value, or a pointer to a dead object, is not compared:
undefined, as any use of one is (docs/C-SEMANTICS.md, *Bytes and the
uninitialised-read rule*). -/
inductive AtomicSame : Mem → Val → Val → Mem → Bool → Prop
  | int {m a b} : AtomicSame m (.int a) (.int b) m (decide (a = b))
  | f32 {m a b} : AtomicSame m (.f32 a) (.f32 b) m (decide (a = b))
  | f64 {m a b} : AtomicSame m (.f64 a) (.f64 b) m (decide (a = b))
  | ptr {m p q r} : m.PtrEq (m.norm p) (m.norm q) r → AtomicSame m (.ptr p) (.ptr q) (m.observe (m.norm p) (m.norm q) r) r

/-- One atomic operation, with its operands evaluated: its result, its
effect on memory, and its label. Silent in the sequential semantics
(`Step.atomic`) unless volatile (`Step.atomicVol`, which also makes the
volatile event: a load, store or exchange through a volatile lvalue,
`AtomicVolStep.load`, `store`, `exchange`, or any operation whose access
hits a volatile bit, the `hit` rules, `HitEv`); a redex of `AtomicRedex`
with no step is undefined (`Step.atomicUB`, `Step.atomicVolUB`), and so
is a hit outcome with no event (`Step.atomicHitUB`). -/
inductive AtomicStep (X : Ctx) : RExpr → Mem → AtomicAcc → RExpr → Mem → Prop
  /-- An atomic load (7.17.7.2, 6.3.2.1p2): the object's value, as an
  ordinary read reads it (`Mem.LoadV`: undefined for a dead, out-of-bounds
  or misaligned object or empty provenance); an indeterminate byte of an
  object that is not `register`-like is picked as an ordinary read picks
  it, at a chunk that picks (`Chunk.picks`: an integer's other than
  `_Bool`'s, a pointer's, a floating one's), and otherwise read as
  indeterminate. Undefined with order `release` or `acq_rel` (7.17.7.2p2). -/
  | load {obj o ty p fp m c al b off m' v} : o.isLoadOrder = true →
      atomicAccessOf X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) → Mem.ALoad o m c al p b off m' v →
      AtomicStep X (.op (.atomicLoad obj o false) ty [.loc p fp]) m (.access (labelOrder o) b off c.size (some v) none)
        (.val v fp.settleCall) m'
  /-- An atomic store (7.17.7.1, 6.5.16.1): as an ordinary store
  (`Mem.Store`: also undefined for a read-only object, 6.7.3p6).
  Undefined with order `consume`, `acquire` or `acq_rel` (7.17.7.1p2).
  The value is `void` for the functions, the stored value for an
  assignment. -/
  | store {obj val o ty p v f₁ f₂ m c al b off m'} : o.isStoreOrder = true →
      atomicAccessOf X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) → NoConflict [f₁, f₂] → Mem.AStore o m c al p v b off m' →
      AtomicStep X (.op (.atomicStore obj val o false) ty [.loc p f₁, .val v f₂]) m
        (.access (labelOrder o) b off c.size none (some v)) (.val (storeResult ty.ty v) (f₁ ++ f₂).settleCall) m'
  /-- An atomic exchange (7.17.7.3): stores the operand and yields the old
  value, in one indivisible access. Every order is allowed. -/
  | exchange {obj val o ty p v f₁ f₂ m c al b off m₁ x m₂} :
      atomicAccessOf X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) → NoConflict [f₁, f₂] → Mem.ARmw o m c al p b off m₁ x m₁ v m₂ →
      AtomicStep X (.op (.atomicExchange obj val o false) ty [.loc p f₁, .val v f₂]) m
        (.access (labelOrder o) b off c.size (some x) (some v)) (.val x (f₁ ++ f₂).settleCall) m₂
  /-- An atomic read-modify-write (7.17.7.5, 6.5.16.2p3, 6.5.2.4p2): the
  old value `x` is read, the new value computed (`AtomicRMWNew`) and
  stored, in one indivisible access; the value is the old value for the
  fetch-then-operate forms and postfix `++`/`--`, else the new. Every
  order is allowed. -/
  | rmw {op obj val old o ty p y f₁ f₂ m c al b off m₁ x m₂ z m₃} :
      atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) → NoConflict [f₁, f₂] →
      AtomicRMWNew X.L.target (X.L.prog X.act.unit) obj.ty.ty.nonAtomic op m₁ x y m₂ z → Mem.ARmw o m c al p b off m₁ x m₂ z m₃ →
      AtomicStep X (.op (.atomicRMW op obj val old o) ty [.loc p f₁, .val y f₂]) m
        (.access (labelOrder o) b off c.size (some x) (some z)) (.val (if old then x else z) (f₁ ++ f₂).settleCall) m₃
  /-- A compare-exchange that succeeds (7.17.7.4p3): the object holds the
  value of `*expected` (`AtomicSame`), and `desired` is stored, in one
  indivisible access with the success order; the value is 1. Undefined
  if the orders are not allowed (`casOrdersOk`). -/
  | casOk {obj ex des weak so fo ty p pe d f₁ f₂ f₃ m c al b off m₁ v al' be oe m₂ e m₃ m₄} :
      casOrdersOk so fo = true → atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) →
      ex.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) ex.ty = some (c, al') → NoConflict [f₁, f₂, f₃] →
      m₁.Load (casChunk c) al' pe be oe m₂ e → AtomicSame m₂ v e m₃ true →
      Mem.ARmw so m (casChunk c) al p b off m₁ v m₃ d m₄ →
      AtomicStep X (.op (.atomicCompareExchange obj ex des weak so fo false false) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m
        (.casOk (labelOrder so) b off c.size v d be oe e) (.val (.int 1) (f₁ ++ f₂ ++ f₃).settleCall) m₄
  /-- As `casOk`, with write-back (`__sync_val_compare_and_swap`): before
  `desired` is stored, the object's bytes, which hold the value the
  comparison found equal, are copied into `*expected`
  (`Mem.CasWriteBack`, as on failure), so that `*expected` holds the
  object's old value with its own provenance whether or not the exchange
  happens; undefined if `*expected` is not writable. -/
  | casOkWB {obj ex des weak so fo ty p pe d f₁ f₂ f₃ m c al b off m₁ v al' be oe m₂ e m₃ m₃' m₄} :
      casOrdersOk so fo = true → atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) →
      ex.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) ex.ty = some (c, al') → NoConflict [f₁, f₂, f₃] →
      m₁.Load (casChunk c) al' pe be oe m₂ e → AtomicSame m₂ v e m₃ true →
      m₃.CasWriteBack b off c.size be oe m₃' →
      Mem.ARmw so m (casChunk c) al p b off m₁ v m₃' d m₄ →
      AtomicStep X (.op (.atomicCompareExchange obj ex des weak so fo false true) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m
        (.casOk (labelOrder so) b off c.size v d be oe e) (.val (.int 1) (f₁ ++ f₂ ++ f₃).settleCall) m₄
  /-- A compare-exchange that fails: the values differ, or a weak one
  fails spuriously, whatever the comparison gives (7.17.7.4p5). It is the
  atomic read of the object with the failure order, then the ordinary
  copy of the object's bytes into `*expected` (7.17.7.4p3 and p4,
  `Mem.CasWriteBack`), undefined if `*expected` is not writable; the
  value is 0. `desired` is not stored, but it is used: the missing value
  of a call that reached the `}` of a non-`void` function (`.void`) is
  undefined here too (6.9.1p12), as storing it is on success
  (`Mem.encode` has no bytes for it). *Model choice:* `desired` is not
  checked otherwise (an indeterminate value, a dangling pointer): the
  node is also GCC's buffer form, which copies the buffer's bytes
  (docs/C-SEMANTICS.md, *Compare-exchange*). The two accesses are one
  step: the generic function is a call, and no evaluation of the caller
  comes between its accesses (6.5.2.2p10); the label keeps them apart for
  the concurrency milestone (`AtomicAcc.casFail`). The object must be
  writable even so (`Mem.WritableAt`): the operation may modify it
  (7.17.7.4p3; a `lock cmpxchg` writes its destination whatever the
  comparison gives), so a compare-exchange on an object defined `const`
  is undefined (6.7.3p6). -/
  | casFail {obj ex des weak so fo wb ty p pe d f₁ f₂ f₃ m c al b off m₁ v al' be oe m₂ e m₃ eq m₄} :
      casOrdersOk so fo = true → atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) →
      ex.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) ex.ty = some (c, al') → NoConflict [f₁, f₂, f₃] →
      Mem.ACasFail fo m (casChunk c) al p b off m₁ v → m.WritableAt b off c.size → m₁.Load (casChunk c) al' pe be oe m₂ e →
      AtomicSame m₂ v e m₃ eq → (eq = false ∨ weak = true) → d ≠ .void → m₃.CasWriteBack b off c.size be oe m₄ →
      AtomicStep X (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m
        (.casFail (labelOrder fo) b off c.size v be oe e) (.val (.int 0) (f₁ ++ f₂ ++ f₃).settleCall) m₄
  /-- `atomic_thread_fence` (7.17.4.1): no effect with one thread; every
  order is allowed. Labelled as the other operations are (`labelOrder`:
  a `consume` fence is an `acquire` fence, 7.17.4.1p2). -/
  | fence {o ty m} : AtomicStep X (.op (.atomicFence o) ty []) m (.fence (labelOrder o)) (.val .void []) m
  /-- `atomic_signal_fence` (7.17.4.2): no effect (signal handlers are
  outside the semantics). -/
  | signalFence {o ty m} : AtomicStep X (.op (.atomicSignalFence o) ty []) m (.signalFence (labelOrder o)) (.val .void [])
      m

/-- The atomic nodes the semantics covers (their value forms, `buffer =
false`; GCC's generic byte-copy forms are not covered), with the types it
covers: an
object with a lock-free scalar access (`atomicAccessOf`), volatile only
for a load, a store or an exchange; for a compare-exchange an `expected` lvalue of the
same chunk, not volatile; the read-modify-write operations of
`AtomicRMWOpIn`; the fences. -/
def AtomicNodeIn (T : Target) (es : Array EnumInfo) : ExprNode → Prop
  | .atomicLoad obj _ false | .atomicStore obj _ _ false => (atomicAccessOf T es obj.ty).isSome
  | .atomicExchange obj _ _ false => (atomicAccessOf T es obj.ty).isSome
  | .atomicRMW op obj _ _ _ => (atomicAccessNV T es obj.ty).isSome ∧ AtomicRMWOpIn T es obj.ty.ty.nonAtomic op
  | .atomicCompareExchange obj ex _ _ _ _ false _ =>
      ∃ c al al', atomicAccessNV T es obj.ty = some (c, al) ∧ ex.ty.quals.volatile = false ∧ accessOf T es ex.ty = some (c, al')
  | .atomicFence _ | .atomicSignalFence _ => True
  | _ => False

/-- An atomic load, store or exchange of a volatile object: its step also
makes a volatile event (`Step.atomicVol`; an exchange's is one
read-modify-write event, `Event.volRMW`). -/
def AtomicVolRedex : RExpr → Prop
  | .op (.atomicLoad obj _ false) _ _ | .op (.atomicStore obj _ _ false) _ _
  | .op (.atomicExchange obj _ _ false) _ _ => obj.ty.quals.volatile = true
  | _ => False

/-- An atomic operation of the semantics with its operands evaluated. If
it has no `AtomicStep` (in the memory, or once more addresses are
revealed), it is undefined (`Step.atomicUB`); so is one with no step
once the bytes it reads are picked (`AtomicPick`, `AtomicUBSome.pickedRMW`). -/
def AtomicRedex (T : Target) (es : Array EnumInfo) : RExpr → Prop
  | .op n _ kids => (∀ k ∈ kids, k.done.isSome) ∧ AtomicNodeIn T es n
  | _ => False

/-- The bytes an atomic operation on the object of type `t` designated by
`p` reads, picked: more addresses of `m` revealed (`Mem.RevealMore`, into
`m₀`), and the bytes of the object where the operation's read would take
place there, at its chunk (the object's, `atomicAccessNV`; for a
compare-exchange, `cas`, its `casChunk`), picked (`Mem.PickAt`, into `m₁`)
if that chunk picks (`Chunk.picks`), as `RevealPick` and `RedReadsPick`
have it for an ordinary read (`AtomicUBSome.pickedRMW`). -/
def AtomicPick (X : Ctx) (t : QualType) (cas : Bool) (p : Ptr) (m m₁ : Mem) : Prop :=
  ∃ c al m₀ b off xs, atomicAccessNV X.L.target (X.L.enums X.act.unit) t = some (c, al) ∧
    (if cas then casChunk c else c).picks = true ∧ c.size = xs.length ∧ Mem.RevealMore m m₀ ∧
    m₀.Resolve (m₀.norm p) c.size al b off ∧ Mem.PickAt m₀ b off xs m₁

/-- An atomic operation that may be undefined
(`Step.atomicUBSome`, as `RedUB` for `Step.exprUBSome`). There are four
cases. The first is a floating read-modify-write, not under `FENV_ACCESS ON`, where, after a successful nonvolatile load and
forward conversion of the old value, with conflict-free operands, a result
`FltArith` permits does not convert back to the object's type (a truncated value out of range, or a NaN or
an infinity, 6.3.1.4p1, to an integer type other than `_Bool`), whether or not another permitted result converts, as
`RedUB.fcompoundBack` has it for the non-atomic operator. It applies only to conversions of the slice
(`FltCompoundInSlice`): one outside it has no result for any value, and
the operation is stuck, not undefined. The second is a compare-exchange
with a failure branch whose write-back is undefined, or with write-back
and a success branch whose copy is. The third is a compare-exchange whose
`*expected` is an object defined `volatile`, accessed through a
non-volatile lvalue. The fourth is an operation with no step once the
bytes it reads are picked (`AtomicPick`), one rule for each operation
that reads its object. -/
inductive AtomicUBSome (X : Ctx) : RExpr → Mem → Prop
  | farithBack {o k ct tc fc obj val old ord ty p y f₁ f₂ m c al b off m₁ x m₂ a f z} :
      FltCompoundInSlice X.L.target (X.L.enums X.act.unit) o k obj.ty.ty.nonAtomic ct.ty tc fc →
      atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) → NoConflict [f₁, f₂] →
      Mem.ALoad ord m c al p b off m₁ x → Conv X.L.target (X.L.prog X.act.unit) m₁ tc obj.ty.ty.nonAtomic ct.ty x m₂ a →
      arithFltOf X.L.target k = some f → FltArith f o a y z →
      (¬ ∃ m₃ z', Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc obj.ty.ty.nonAtomic) ct.ty obj.ty.ty.nonAtomic z m₃ z') →
      AtomicUBSome X (.op (.atomicRMW (.arith o k ct tc fc false) obj val old ord) ty [.loc p f₁, .val y f₂]) m
  /-- A compare-exchange that may fail (the values differ, or it is weak,
  7.17.7.4p5, or a pointer comparison may go either way) and whose
  failure's store into `*expected` is undefined (read-only storage, a
  dead object), although it may also succeed (`AtomicStep.casOk`). -/
  | casFailBack {obj ex des weak so fo wb ty p pe d f₁ f₂ f₃ m c al b off m₁ v al' be oe m₂ e m₃ eq} :
      casOrdersOk so fo = true → atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) →
      ex.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) ex.ty = some (c, al') → NoConflict [f₁, f₂, f₃] →
      Mem.ACasFail fo m (casChunk c) al p b off m₁ v → m.WritableAt b off c.size → m₁.Load (casChunk c) al' pe be oe m₂ e →
      AtomicSame m₂ v e m₃ eq → (eq = false ∨ weak = true) → (¬ ∃ m₄, m₃.CasWriteBack b off c.size be oe m₄) →
      AtomicUBSome X (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m
  /-- A compare-exchange with write-back (`AtomicStep.casOkWB`) that may
  succeed and whose success's copy into `*expected` is undefined, although
  it may also fail (a pointer comparison may go either way). -/
  | casOkWBBack {obj ex des weak so fo ty p pe d f₁ f₂ f₃ m c al b off m₁ v al' be oe m₂ e m₃} :
      casOrdersOk so fo = true → atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) →
      ex.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) ex.ty = some (c, al') → NoConflict [f₁, f₂, f₃] →
      Mem.ALoad so m (casChunk c) al p b off m₁ v → m₁.Load (casChunk c) al' pe be oe m₂ e →
      AtomicSame m₂ v e m₃ true → (¬ ∃ m₃', m₃.CasWriteBack b off c.size be oe m₃') →
      AtomicUBSome X (.op (.atomicCompareExchange obj ex des weak so fo false true) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m
  /-- A compare-exchange whose `*expected`, read, and on failure written,
  through the non-volatile lvalue `expected`, touches an object defined
  `volatile` (`VolTouch`, at the bytes `Mem.Load` would resolve), as
  `RedUB.volObj` has an ordinary access (C17 6.7.3p7 (N1570's p6)): the generic
  function's `expected` is a `C *`, not a pointer to volatile
  (7.17.7.4p1). The object operand is not judged so: an atomic access
  that hits bytes of an object defined `volatile` is a volatile access,
  with its event (`AtomicAcc.VolHit`, `AtomicVolStep.hitCas`,
  `HitEv.casOk`, `HitEv.casFail`), as the generic functions, which take it
  as a `volatile A *` (7.17.7), access it through a volatile lvalue, and
  so is every operator form's, more defined than C17 (docs/C-SEMANTICS.md,
  *Atomics*, *Volatile*). -/
  | volExpected {obj ex des weak so fo wb ty p pe d f₁ f₂ f₃ m c al al' be oe blk} :
      atomicAccessNV X.L.target (X.L.enums X.act.unit) obj.ty = some (c, al) → ex.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) ex.ty = some (c, al') → m.Resolve (m.norm pe) c.size al' be oe → m.blocks be = some blk →
      VolTouch X (some ex) blk oe c.size (fun _ => 255) →
      AtomicUBSome X (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m
  /-- An atomic operation through a non-volatile-qualified lvalue
  (`AtomicPick` takes `atomicAccessNV`) that has no step once one reveal
  (`Mem.RevealMore`) and then one pick of the bytes its read reads (`AtomicPick`: the indeterminate
  bytes of an object that is not `register`-like, as `Mem.LoadV` picks
  them) leave it none, is undefined, as `RedUB.picked` has it for
  the ordinary operations: the bytes are the implementation's choice, so
  an operation that reads them and computes with them must be defined for
  every pick (C17 3.19.3). Only an operation of the slice
  (`AtomicNodeIn`, as `RedInSlice` for `RedUB.picked`): one outside it has
  no step for any bytes and is stuck, not undefined. `x += 1` on an uninitialised `_Atomic int`
  overflows for the pick `INT_MAX` (6.5p5, 6.5.16.2p3); the fetch
  functions' signed arithmetic is two's complement with no undefined
  result (7.17.7.5p3), which the pinned frontend elaborates, with the GNU
  fetch builtins, as arithmetic in the unsigned type, so no pick makes
  their arithmetic undefined. A load or exchange through a volatile
  lvalue is not judged so, though its object read is `Mem.LoadV` too;
  an operation through a non-volatile lvalue whose access hits a
  volatile bit (`AtomicAcc.VolHit`) is judged so, since its step is an
  `AtomicStep` with an event: a pick with no step is a value the machine
  may read that the semantics could not record. -/
  | pickedRMW {op obj val old o ty p y f₁ f₂ m m₁} : AtomicPick X obj.ty false p m m₁ →
      AtomicNodeIn X.L.target (X.L.enums X.act.unit) (.atomicRMW op obj val old o) →
      (¬ ∃ acc r' m', AtomicStep X (.op (.atomicRMW op obj val old o) ty [.loc p f₁, .val y f₂]) m₁ acc r' m') →
      AtomicUBSome X (.op (.atomicRMW op obj val old o) ty [.loc p f₁, .val y f₂]) m
  | pickedLoad {obj o ty p fp m m₁} : AtomicPick X obj.ty false p m m₁ →
      AtomicNodeIn X.L.target (X.L.enums X.act.unit) (.atomicLoad obj o false) →
      (¬ ∃ acc r' m', AtomicStep X (.op (.atomicLoad obj o false) ty [.loc p fp]) m₁ acc r' m') →
      AtomicUBSome X (.op (.atomicLoad obj o false) ty [.loc p fp]) m
  | pickedExchange {obj val o ty p v f₁ f₂ m m₁} : AtomicPick X obj.ty false p m m₁ →
      AtomicNodeIn X.L.target (X.L.enums X.act.unit) (.atomicExchange obj val o false) →
      (¬ ∃ acc r' m', AtomicStep X (.op (.atomicExchange obj val o false) ty [.loc p f₁, .val v f₂]) m₁ acc r' m') →
      AtomicUBSome X (.op (.atomicExchange obj val o false) ty [.loc p f₁, .val v f₂]) m
  | pickedCas {obj ex des weak so fo wb ty p pe d f₁ f₂ f₃ m m₁} : AtomicPick X obj.ty true p m m₁ →
      AtomicNodeIn X.L.target (X.L.enums X.act.unit) (.atomicCompareExchange obj ex des weak so fo false wb) →
      (¬ ∃ acc r' m', AtomicStep X (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty
        [.loc p f₁, .loc pe f₂, .val d f₃]) m₁ acc r' m') →
      AtomicUBSome X (.op (.atomicCompareExchange obj ex des weak so fo false wb) ty [.loc p f₁, .loc pe f₂, .val d f₃]) m

end VerifiedCC.C
