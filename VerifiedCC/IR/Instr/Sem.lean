/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Instr
import VerifiedCC.IR.Instr.LoadV
import VerifiedCC.IR.Expr.Sem
import VerifiedCC.IR.Expr.Flat
import VerifiedCCSpec.C.BitField

/-!
# The instruction rules over block memory

`docs/design/COMPILER-ARCH.md`, *Lowering* and *Linearisation*: the
meaning of each instruction (`IR.Instr`) over the C semantics' memory
(`C.Mem`), shared by `Lc` (`IR/Lc/Sem.lean`) and by `Cfg` over block
memory (lane B). Each instruction follows the C semantics' rules for it
(one rule each, or a few, as `copy`'s), applied to the values of the
instruction's operands (`docs/C-SEMANTICS.md`):

| instruction | C semantics |
|---|---|
| `set` | the operators of `Expr.eval` (`C.intArith`, `C.intUnary`, `C.convInt`, comparisons) |
| `load` | `Mem.Load`, `Mem.LoadV` (`Red.load`) |
| `store` | `Mem.Store` (`Red.assign`) |
| `init` | `Mem.Initialise` (`Step.initV`) |
| `ptrAdd` | `Mem.PtrAdd` and `Mem.commitAdd` (`Red.ptrAdd`; `Red.member` for a member's address) |
| `ptrCmp` | `Mem.PtrEq` and `Mem.observe` (`Red.ptrEq`), `Mem.SameObj` (`Red.ptrRel`) |
| `ptrDiff` | `Mem.SameObj` (`Red.ptrDiff`) |
| `ptrToInt` | `Conv.ptrToInt` |
| `intToPtr` | `Conv.intToPtr` |
| `ptrTruth` | `C.truth` (`Red.logNot`, `Step.iteV`) |
| `copy` | `Mem.Resolve`, `Mem.ZeroArg`, `Mem.ZeroDst`, `Mem.ZeroPick`, `Mem.getBytes`, `Mem.setBytes` (`Red.memcpy`, `Red.memcpyZero`) |
| `farith` | `C.FltArith` (`Red.farith`) |
| `fconv` | `C.FltConv` (`Conv.fltToFlt`) |
| `vload` | `load`'s read (`LoadAt`, every kind but `entry`, which has no step), then `Mem.Reveal` and `VolVal` (`VolStep.load`, `VolAbi`), with an event |
| `vstore` | `store`'s write, then `Mem.Reveal` and `VolVal` (`VolStep.store`, `VolAbi`), with an event |
| `ptrAddDyn` | `Mem.PtrAdd` and `Mem.commitAdd` (`Red.vmPtrAdd`) |
| `ptrDiffDyn` | `Mem.SameObj` (`Red.vmPtrDiff`) |
| `aload` | `load`'s read (`LoadAt` of its kind) (`AtomicStep.load`, `Mem.ALoad`); on a volatile bit (not `NoVolHit`), then `Mem.Reveal` and `VolVal`, with an event (`AtomVolInstrStep`, `AtomicVolStep.hitLoad`) |
| `astore` | `Mem.Store` (`AtomicStep.store`, `Mem.AStore`); on a volatile bit, then `Mem.Reveal` and `VolVal`, with an event (`AtomVolInstrStep`, `hitStore`) |
| `armw` | `load`'s read (`LoadAt` of its kind), then `Mem.Store` (`AtomicStep.exchange`, `AtomicStep.rmw`, `Mem.ARmw`); on a volatile bit, then `Mem.Reveal` and `VolVal` of both values, with one `volRMW` event (`AtomVolInstrStep`, `hitExchange`, `hitRMW`) |
| `afence` | nothing (`AtomicStep.fence`) |
| `asfence` | nothing (`AtomicStep.signalFence`) |
| `vaStart` | `Mem.Resolve`, `NoVolHit`, `Mem.commit`, `Mem.setAt` of `vaListBytes`, `Mem.setLive` (`Red.vaStart`) |
| `vaEnd` | `Mem.Resolve`, `Mem.vaLive` or `VaListGet` with `VaStarted`, `Mem.commit`, `Mem.setLive`; no byte changes (`Red.vaEnd`) |
| `vaCopy` | `Mem.Resolve` of both, `NoVolHit` of both, `Mem.commit` of both, `Mem.setAt` of the source's bytes, `Mem.setLive` (`Red.vaCopy`) |
| `bfload` | `Mem.Resolve`, `NoVolHit` of the bytes that hold the field, `Mem.commit`, `Mem.BFRead` (`Red.bfLoad`) |
| `bfstore` | `Mem.Resolve`, `Block.BFWritable` (not for `init`, which needs a slot), `NoVolHit` as `bfload`, `Mem.commit`, `Mem.BFWrite` (`Red.bfAssign`, `Red.bfAssignIndet`; `Step.initBFV`, `Step.initBFIndet`) |
| `vaArg` | `VaListGet` (`VaListGetFp` for the SSE class), `Mem.PtrAdd` or `VaCursor`, `Mem.Load` at `aChunk`, `NoVolHit`, `Mem.setAt` of the moved cursor (`Red.vaArgReg`, `vaArgOvf`, `vaArgSse`, `vaArgSseOvf`; not the slot's record, `VaEnvArea`, `VaArgOK`, `VaShape`) |

An instruction other than a call or a volatile access with no step is
undefined behaviour (`Lc.Step.instrUB`, `Cfg.Step.opUB`; for an atomic
access, no step by `InstrStep` nor by `AtomVolInstrStep`), as a redex of
the C semantics in its coverage (`RedInSlice`) with no `Red` step is
(`Step.exprUB`, besides the other undefined cases, `Step.exprUBSome`;
a volatile bit-field read is a redex the semantics does not cover); a
volatile access with no step is too (`Lc.Step.volUB`, `Cfg.Step.volUB`,
as `C.Step.volUB` is for a redex its volatile rules cover, `VolRedex`,
`RevealPick`). The instruction's undefined
cases are not all the C rule's (a byte load of a `_Bool` reads any byte;
an ordinary access to a volatile byte is undefined, `NoVolHit`, but for
an ordinary `load` of kind `entry`, which must instead read one of the
activation's slots, `LoadOk`):
that the source is undefined wherever the instruction is, or the
instruction's results are the source's, is the lowering proof's.

Calls are rules of each language's states (their frames differ); what
they share is here: how a callee value designates a function
(`CalleeBlock`), slot allocation (`AllocSlots`, as `Step.block`'s
`AllocLocals`), and parameter binding (`BindParams`, as the C semantics'
`BindParams`).

Owner: lane A. Lane B uses these rules for `Cfg`.
-/

namespace VerifiedCC.IR

open VerifiedCC.C

/-- The chunk of a read of a pointer to a function at chunk `c`
(`LoadAt`): `Chunk.fnPtr` for the pointer chunk, `c` otherwise. -/
def fnChunk : Chunk → Chunk
  | .ptr => .fnPtr
  | c => c

/-- The read of a `load` (`Instr.load`) at chunk `c`, the chunk of its IR
type: a read that may pick (`Mem.LoadV`, which may pick an indeterminate
(currently `.undef`) byte, `Mem.LoadChar`, `Mem.LoadV.wide`) for `char`
and for `entry` (the entry read of a volatile parameter's bound value,
whose further condition is `LoadOk`'s; `VolInstrStep.load` rejects
`entry`), `Mem.Load` for
`plain`, and for `fnPtr` at the IR type `ptr` (`Chunk.ptr`) a
`Mem.LoadV` at `Chunk.fnPtr`, C's chunk of a pointer to a function type
(as `C.chunkOf` gives it), so its bytes are read as C reads them: an
indeterminate byte of an object that is not `register`-like picked
(`Mem.LoadV.wide`, since #839), then a whole pointer's bytes as that
pointer (`Mem.Decode.fnWhole`); other bytes that spell an integer once
their fragments are revealed as the function exposed at that address if
there is one, else the bare address (`Mem.Decode.fnInts`); and bytes
that still spell none as `.mixed` (`Mem.Decode.fnIndet`). The split is
by the effective chunk `fnChunk c`: `Mem.LoadV` at `Chunk.fnPtr` (for `c`
either pointer chunk), `Mem.Load` at any other (no lowered `load` makes
one). A pick writes an integer byte, so its completed bytes are no whole
pointer's and decode by `fnInts`, never `fnWhole`. -/
def LoadAt : LoadKind → Mem → Chunk → Nat → Ptr → BlockId → Nat → Mem → Val → Prop
  | .char | .entry => Mem.LoadV
  | .plain => Mem.Load
  | .fnPtr => fun m c => match fnChunk c with
    | .fnPtr => Mem.LoadV m .fnPtr
    | c => Mem.Load m c

/-- A marked read (`LoadKind.fnPtr`) is a `Mem.LoadV` at `Chunk.fnPtr` or
a `Mem.Load` at its chunk. -/
theorem LoadAt.fnPtr_cases {m : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {m' : Mem} {v : Val}
    (h : LoadAt .fnPtr m c al p b off m' v) : Mem.LoadV m .fnPtr al p b off m' v ∨ Mem.Load m c al p b off m' v := by
  revert h
  cases c <;> intro h <;> first | exact .inl h | exact .inr h

/-- No bit of the `n` bytes at offset `off` of block `b` of `m` is
volatile (`Block.VolBits`, of all eight bits of each byte: its declared
type's, `Block.VolatileAt`). The ordinary memory instructions
(`load` of every kind but `entry`, `store`, `init`, `copy`, `vaStart`)
are undefined on a volatile bit (an `entry` load asks `LoadOk`'s slot
condition instead, below); the
volatile accesses (`VolInstrStep`) are not (nor are calls' parameter
bindings and the environment's operations, `EnvOps.write`, which these
rules do not cover). This is an IR restriction, stricter than C: C17
6.7.3p7 (N1570's p6) judges an access by the lvalue that designates the
object, so a direct `s.i = 1` of a structure with a volatile member `v`
beside it is judged by `i`, as the C semantics judges it (`RedUB.volObj`,
`VolTouch`, #959); here only the bits matter. Which volatile accesses
the C semantics covers is docs/C-SEMANTICS.md's (*Volatile*); this rule
makes no claim about them. While the intake refused every volatile
global, it added no undefined behaviour to an accepted program because
no memory the lowering's simulation met had a volatile bit (`NoVolMem`:
the startup memory of units that lower and link, `Linked.WF`, from a
valid `InitMem`; and each step, `InvAt.novol`; volatile part (c),
c-1c-ii). Since c-2c admits volatile globals, the startup memory of a
program with one has volatile bits (its declared blocks classified by
`DesigMem.volDeclOK_init`; the admitted shapes' bits covered by
`Main.volsCoveredAt_of_volScope`), and each ordinary load or store the
lowering emits must miss them: `NoVolHit` of that access, an obligation
of the access, not of the whole memory. The one exception is an
ordinary `load` of kind `entry` (`LoadOk`), the entry read of a volatile
parameter's bound value, which must read one of the activation's slots
and may read volatile bits there; the flat machine checks it against
`accReserved` and, of the volatile bytes, the static ranges alone
(`Cfg.instrReserved`, `Cfg.entryReserved`), and the bridge
shows separately, from the stack layout, that a slot's bytes are in
none of them (`ActRel.slot_notVol`, `FlatLayout.WF.volB_stack`). -/
def NoVolHit (m : Mem) (b : BlockId) (off n : Nat) : Prop :=
  ∀ blk, m.blocks b = some blk → ¬ blk.VolBits off n (fun _ => 255)

/-- A block with no volatile bit has none an access hits. -/
theorem NoVolHit.of_none {m : Mem} {b : BlockId} {off n : Nat}
    (h : ∀ blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k) : NoVolHit m b off n := by
  intro blk hb ⟨j, k, _, _, _, hv⟩
  exact h blk hb j k hv

/-- What a `load` read as `ch` asks of its block `b` besides the read
(`InstrStep.load`): for every kind but `entry`, exactly `NoVolHit` of
the bytes it reads; for `entry` (the read a function with volatile
parameters makes on entry of a volatile parameter's bound value, C's
`paramRead`, which `C.EntryRead` exempts from the volatile rule), that
`b` is one of the activation's slots (`slot`), whatever its volatile
bits. The lowering emits `entry` only for those reads, of the
parameter's slot. -/
def LoadOk (slot : SlotId → Option BlockId) : LoadKind → Mem → BlockId → Nat → Nat → Prop
  | .entry, _, b, _, _ => ∃ s, slot s = some b
  | _, m, b, off, n => NoVolHit m b off n

/-- Every kind but `entry` asks `NoVolHit` exactly. -/
theorem LoadOk.of_noVolHit {slot : SlotId → Option BlockId} {ch : LoadKind} {m : Mem} {b : BlockId} {off n : Nat}
    (hc : ch ≠ .entry) (h : NoVolHit m b off n) : LoadOk slot ch m b off n := by
  cases ch <;> first | exact h | exact absurd rfl hc

theorem LoadOk.noVolHit {slot : SlotId → Option BlockId} {ch : LoadKind} {m : Mem} {b : BlockId} {off n : Nat}
    (hc : ch ≠ .entry) (h : LoadOk slot ch m b off n) : NoVolHit m b off n := by
  cases ch <;> first | exact h | exact absurd rfl hc

/-- No bit of any block of `m` is volatile (`Block.VolatileAt`, of the
block's declared type): the memory-wide property that gives every
`NoVolHit` (`NoVolHit.of_none`). The lowering's invariant no longer
carries it (the former `InvAt.novol`): since c-2c a startup memory may
have volatile bits, and the simulation discharges `NoVolHit` per
access; the bridge carries Cfg's `NoVolHit` premises through the steps
it rebuilds, and for an ordinary `load` of kind `entry`, which asks
`LoadOk`'s slot condition instead, checks two things: the access
avoids `accReserved`, as every access the source makes does, and, from
the stack layout, a slot's bytes are in none of the flat layout's
static volatile ranges, the only volatile bytes the flat machine checks
it against (`Cfg.instrReserved`, `Cfg.entryReserved`;
`ActRel.slot_notVol`, `FlatLayout.WF.volB_stack`). -/
def NoVolMem (m : Mem) : Prop := ∀ b blk, m.blocks b = some blk → ∀ j k, ¬ blk.VolatileAt j k

/-- A declared type with no volatile bit (`C.VolatileAt`), in an
object of any size; storage with no declared type, or with one not
available, has none (`Block.VolatileAt`). -/
def NoVolTy : C.DeclTy → Prop
  | .declared O => ∀ n j k, ¬ C.VolatileAt .empty O n j k
  | .untyped | .unknown => True

/-- A block of a declared type with no volatile bit has none. -/
theorem NoVolTy.block {blk : Block} (h : NoVolTy blk.ty) (j k : Nat) : ¬ blk.VolatileAt j k := by
  unfold Block.VolatileAt
  revert h
  cases blk.ty with
  | declared O => exact fun h hv => h _ _ _ hv.2
  | untyped | unknown => exact fun _ => id

/-- In a memory with no volatile bit, no access hits one. -/
theorem NoVolMem.hit {m : Mem} (h : NoVolMem m) (b : BlockId) (off n : Nat) : NoVolHit m b off n :=
  .of_none (h b)

/-- Memories with the same blocks have the same volatile bits. -/
theorem NoVolMem.of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (hv : NoVolMem m) : NoVolMem m' :=
  fun b blk hb => hv b blk (h ▸ hb)

/-- The chunk at which `va_arg` reads its argument (`Instr.vaArg`): C's
chunk of a pointer to a function (`fnChunk`, `Chunk.fnPtr`) when `fn`,
else the IR type's. -/
def aChunk (fn : Bool) (t : Sty) : Chunk := if fn then fnChunk (Cfg.chunkOf t) else Cfg.chunkOf t

/-- The new value an atomic read-modify-write installs (`Instr.armw`),
from the old value `v` and the operand `y`, at IR type `t`: the operand
for `xchg`, and for the integer operations the result at the object's
width, wrapping (the locked instructions of docs/design/CONCURRENCY.md
7.1). The C operation's own undefined cases (a signed overflow of `+=`,
6.5p5) are the source's: the lowering's proof meets them there. -/
def ARmwOp.apply : ARmwOp → Sty → Val → Val → Option Val
  | .xchg, _, _, y => some y
  | .add, .int w s, .int a, .int b => some (.int (convTo w s (a + b)))
  | .sub, .int w s, .int a, .int b => some (.int (convTo w s (a - b)))
  | .and, .int w s, .int a, .int b => some (.int (convTo w s (BitVec.ofInt w.n a &&& BitVec.ofInt w.n b).toNat))
  | .or, .int w s, .int a, .int b => some (.int (convTo w s (BitVec.ofInt w.n a ||| BitVec.ofInt w.n b).toNat))
  | .xor, .int w s, .int a, .int b => some (.int (convTo w s (BitVec.ofInt w.n a ^^^ BitVec.ofInt w.n b).toNat))
  | _, _, _, _ => none

/-- The bytes `bs` with each offset of `pad` replaced by the integer
byte 0 (`Instr.copy`'s padding offsets). -/
def zeroPad (pad : List Nat) (bs : List C.AByte) : List C.AByte :=
  bs.mapIdx fun i b => if i ∈ pad then .int 0 else b

@[simp] theorem zeroPad_nil (bs : List C.AByte) : zeroPad [] bs = bs := by
  apply List.ext_getElem <;> simp [zeroPad]

theorem zeroPad_getElem? (pad : List Nat) (bs : List C.AByte) (i : Nat) :
    (zeroPad pad bs)[i]? = bs[i]?.map (fun b => if i ∈ pad then .int 0 else b) := by
  simp [zeroPad, List.getElem?_mapIdx]

@[simp] theorem zeroPad_length (pad : List Nat) (bs : List C.AByte) : (zeroPad pad bs).length = bs.length := by
  simp [zeroPad]

/-- A bit-field layout the IR's accesses take (`InstrStep.bfload`,
`bfstore`, `bfinit`): of positive width, its bytes (`C.bfCoverOff`,
`C.bfCoverLen`) within the `sz` bytes of the structure or union, as the
slice admits them (`Typed.bfMemberOk`). -/
def BFOk (bf : LeanCFrontend.Ast.BitFieldLayout) (sz : Nat) : Prop :=
  0 < bf.width ∧ C.bfCoverOff bf + C.bfCoverLen bf ≤ sz

/-- The integer `x` a bit-field store of the value `v` writes
(`InstrStep.bfstore`, `bfinit`): `v` itself, or, for an indeterminate
`v` (`C.bfIndetVal`), any value of the field's width (`C.bfWrap`), as
`C.Red.bfAssignIndet` and `C.Step.initBFIndet` choose. -/
def BFStoreVal (bf : LeanCFrontend.Ast.BitFieldLayout) (v : Val) (x : Int) : Prop :=
  v = .int x ∨ C.bfIndetVal v = true ∧ C.bfWrap bf x = x

/-- One step of an instruction other than a call or a volatile access
(`VolInstrStep`), in context `X`, with temporaries `ρ` and memory `m`:
the temporaries and the memory after it. An ordinary access is
undefined on a volatile byte (`NoVolHit`), except a `load` of kind
`entry`, which must read one of the activation's slots instead
(`LoadOk`; the bridge's argument for it is the stack layout's,
`ActRel.slot_notVol`). -/
inductive InstrStep (X : Cfg.Ctx) (ρ : Cfg.Temps) : Instr → Mem → Cfg.Temps → Mem → Prop
  /-- `x := e` (the operators of `Expr.eval`). -/
  | set {t : Sty} {x : Temp t} {e : Expr t} {v m} : e.eval X ρ = some v →
      InstrStep X ρ (.set x e) m (ρ.set ⟨_, x⟩ v) m
  /-- `x := *p` (C11 6.3.2.1p2, 6.5.3.2p4; `Mem.Load`, `Mem.LoadV` for a
  character read, `LoadAt`): undefined for a dead object, out of bounds,
  misaligned or with empty provenance. A `_Bool` is loaded with the byte chunk
  `.int 1 false` (a signed character load uses `.int 1 true`, reading
  `0xff` as -1), so a `_Bool` load reads its byte as such; the source's check
  of a `_Bool` holding neither 0 nor 1 is recovered in the simulation
  (`step_loadBool`). Undefined on a volatile bit (`NoVolHit`), except for
  an `entry` read, which must read one of the activation's slots
  instead (`LoadOk`). -/
  | load {t : Sty} {x : Temp t} {p : Expr .ptr} {al ch m q b off m' v} : p.eval X ρ = some (.ptr q) →
      LoadAt ch m (Cfg.chunkOf t) al q b off m' v → LoadOk X.slot ch m b off (Cfg.chunkOf t).size →
      InstrStep X ρ (.load x p al ch) m (ρ.set ⟨_, x⟩ v) m'
  /-- `*p := v` (C11 6.5.16.1p2; `Mem.Store`): also undefined for a
  read-only object (6.7.3p6). -/
  | store {t : Sty} {p : Expr .ptr} {e : Expr t} {al m q v b off m'} : p.eval X ρ = some (.ptr q) →
      e.eval X ρ = some v → m.Store (Cfg.chunkOf t) al q v b off m' → NoVolHit m b off (Cfg.chunkOf t).size →
      InstrStep X ρ (.store p e al) m ρ m'
  /-- The initialisation `*p := v` of an automatic object (C11 6.7.9;
  `Mem.Initialise`, as `Step.initV` and `BindParams`): a `const` object's
  too. The object must be the current instance of one of the
  activation's slots (`X.slot s = some b`); an `init` of any other
  object is undefined. The lowering emits `init` only for the
  function's own automatic objects, so this costs nothing, and it is what
  makes the compiled `init` sound: a slot is in the stack, writable in
  `Cfg.flatLTS` and `Mx`, where `init` is a plain store (`FAct.instr`),
  whereas an `init` of a read-only global would be defined here and
  fault there. -/
  | init {t : Sty} {p : Expr .ptr} {e : Expr t} {al m q v b off m'} {s : SlotId} : p.eval X ρ = some (.ptr q) →
      e.eval X ρ = some v → m.Initialise (Cfg.chunkOf t) al q v b off m' → X.slot s = some b →
      NoVolHit m b off (Cfg.chunkOf t).size → InstrStep X ρ (.init p e al) m ρ m'
  /-- `x := p + k * scale` (C11 6.5.6p8; `Mem.PtrAdd`): the result must
  point into the object or one past its end. An ambiguous `p` is
  committed by the offset, or for a member's address by the size of the
  object (`ptrAddCommit`, `Red.member`); then, as `Red.member` requires,
  that whole object must fit from `p` and the offset must lie within it
  (a member lies within its object), so that the result is in the
  object the commitment picks. The hint's size must also be positive,
  which `Red.member` does not ask: the lowering gives `none` for a
  structure of size 0 (`memberWhole`), whose member access commits
  nothing in either. -/
  | ptrAdd {x p k m q} {n : Int} {q'} {whole : Option Nat} {scale : Nat} : p.eval X ρ = some (.ptr q) → k.eval X ρ = some (.int n) →
      (∀ sz, whole = some sz → 0 < sz ∧ (∃ q'', m.PtrAdd (m.norm q) sz q'') ∧ 0 ≤ n * (scale : Int) ∧
        n * (scale : Int) ≤ (sz : Int)) →
      m.PtrAdd (m.norm q) (n * scale) q' →
      InstrStep X ρ (.ptrAdd x p k scale whole) m (ρ.set ⟨_, x⟩ (.ptr q'))
        (m.commitAdd q (ptrAddCommit whole (n * scale)))
  /-- Pointer equality (C11 6.5.9p6; `Mem.PtrEq`): an unspecified outcome
  is recorded as a placement constraint. -/
  | ptrEq {x op p q m pv qv} {r : Bool} : (op = .eq ∨ op = .ne) → p.eval X ρ = some (.ptr pv) →
      q.eval X ρ = some (.ptr qv) → m.PtrEq (m.norm pv) (m.norm qv) r →
      InstrStep X ρ (.ptrCmp x op p q) m (ρ.set ⟨_, x⟩ (.int (if r = (op == .eq) then 1 else 0)))
        (m.observe (m.norm pv) (m.norm qv) r)
  /-- Relational comparison (C11 6.5.8p5; `Mem.SameObj`): within one
  object only. -/
  | ptrRel {x op p q m pv qv m' bk} {o₁ o₂ : Nat} : (op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge) →
      p.eval X ρ = some (.ptr pv) → q.eval X ρ = some (.ptr qv) →
      m.SameObj (m.norm pv) (m.norm qv) m' bk o₁ o₂ →
      InstrStep X ρ (.ptrCmp x op p q) m (ρ.set ⟨_, x⟩ (.int (if cmpNum op.op (o₁ : Int) (o₂ : Int) then 1 else 0))) m'
  /-- `x := (p - q) / scale` (C11 6.5.6p9): within one object, the
  distance a multiple of `scale`, the result representable. -/
  | ptrDiff {x p q m pv qv m' bk} {scale o₁ o₂ : Nat} : p.eval X ρ = some (.ptr pv) →
      q.eval X ρ = some (.ptr qv) → m.SameObj (m.norm pv) (m.norm qv) m' bk o₁ o₂ → 0 < scale →
      ((o₁ : Int) - o₂) % (scale : Int) = 0 → FitsSigned 64 (((o₁ : Int) - o₂) / scale) →
      InstrStep X ρ (.ptrDiff x p q scale) m (ρ.set ⟨_, x⟩ (.int (((o₁ : Int) - o₂) / scale))) m'
  /-- Pointer to integer (C11 6.3.2.3p6; `Conv.ptrToInt`): exposes the
  block (TS 6010); undefined for a dead pointer, and if *some* consistent
  placement of a block it reveals gives an address the type cannot
  represent (as the C semantics' `RedUB.ptrToIntRange`), even when
  another placement fits. -/
  | ptrToInt {w : Bits} {s : Bool} {x : Temp (.int w s)} {p m pv m' a} : p.eval X ρ = some (.ptr pv) →
      m.LivePtr (m.norm pv) → m.PtrToInt (m.norm pv) m' a →
      (∀ m'' a', m.PtrToInt (m.norm pv) m'' a' → Sty.IntFits w s a'.toNat) →
      InstrStep X ρ (.ptrToInt x p) m (ρ.set ⟨_, x⟩ (.int a.toNat)) m'
  /-- Integer to pointer (C11 6.3.2.3p5; TS 6010 PNVI-ae-udi;
  `Conv.intToPtr`). -/
  | intToPtr {w : Bits} {s : Bool} {x : Temp .ptr} {e : Expr (.int w s)} {m v q} : e.eval X ρ = some (.int v) →
      m.IntToPtr (BitVec.ofInt 64 v) q → InstrStep X ρ (.intToPtr x e) m (ρ.set ⟨_, x⟩ (.ptr q)) m.bumpAmb
  /-- The truth value of a pointer (C11 6.3.2.3p3, 6.8.4.1p2; `C.truth`):
  undefined for a pointer to a dead object. -/
  | ptrTruth {x p m v b} : p.eval X ρ = some v → truth m v = some b →
      InstrStep X ρ (.ptrTruth x p) m (ρ.set ⟨_, x⟩ (.int (if b then 1 else 0))) m
  /-- `*d := *s` for `n` bytes (C17 7.24.2.1; `Red.memcpy`'s checks on
  the memory): both pointers reach `n` bytes of a live object, the
  destination's writable; the two ranges disjoint, as `Red.memcpy` asks,
  or the same (a structure assignment `s = s`, `Red.assignAgg`, which is
  defined for an exact overlap, C17 6.5.16.1p3, where `Red.memcpy` has
  no step); the bytes are copied as abstract bytes, except that each
  offset of `pad`, all below `n`, is written as the integer byte 0
  (`zeroPad`: a structure assignment's padding, one of the bytes
  `C.PadStore` allows, C17 6.2.6.1p6). -/
  | copy {d s m pd ps bd od bs os blkd blks} {n : Nat} {pad : List Nat} : 0 < n → (∀ o ∈ pad, o < n) →
      d.eval X ρ = some (.ptr pd) →
      s.eval X ρ = some (.ptr ps) →
      Mem.Resolve m (m.norm pd) n 1 bd od → Mem.Resolve m (m.norm ps) n 1 bs os →
      m.blocks bd = some blkd → blkd.WritableBytes od n → m.blocks bs = some blks →
      (bd ≠ bs ∨ od + n ≤ os ∨ os + n ≤ od ∨ od = os) → NoVolHit m bd od n → NoVolHit m bs os n →
      InstrStep X ρ (.copy d s n pad) m ρ
        (((m.commit pd true).commit ps true).update bd (Mem.setBytes blkd od (zeroPad pad (Mem.getBytes blks os n))))
  /-- `*d := *s` for 0 bytes, with `Red.memcpyZero`'s pointer validity
  checks and picks (the IR has no footprints: a C copy whose operands'
  accesses conflict is undefined, which the lowering proof handles,
  `Proof/Lower/ExprMemcpy.lean`): the destination a valid, writable
  argument (`Mem.ZeroDst`), the source a valid one (`Mem.ZeroArg`),
  into or just past a live object, each judged after `Mem.norm`; no
  byte is accessed, and an ambiguous
  pointer still unresolved after `Mem.norm` and valid under only one
  candidate records that pick (`Mem.ZeroPick`), the destination's first,
  then the source's, normalised in the memory after it. -/
  | copyZero {d s m pd ps bd bs m₁ m₂} : d.eval X ρ = some (.ptr pd) → s.eval X ρ = some (.ptr ps) →
      Mem.ZeroPick m (Mem.ZeroDst m) (m.norm pd) bd m₁ → Mem.ZeroPick m₁ (Mem.ZeroArg m₁) (m₁.norm ps) bs m₂ →
      InstrStep X ρ (.copy d s 0 []) m ρ m₂
  -- The floats slice (docs/design/FLOATS.md, F14).
  /-- `x := a op b` in format `f` (C11 6.5.5, 6.5.6, F.3; `C.FltArith`,
  as `Red.farith`): any result the C view permits; never undefined for
  operands of the format. -/
  | farith {f : FFmt} {x : Temp (.flt f)} {op : FBin} {a b : Expr (.flt f)} {m va vb r} :
      a.eval X ρ = some va → b.eval X ρ = some vb → FltArith f op.op va vb r →
      InstrStep X ρ (.farith x op a b) m (ρ.set ⟨_, x⟩ r) m
  /-- `x := (f') a` (C11 6.3.1.5; `C.FltConv`, as `Conv.fltToFlt`): any
  result the C view permits. -/
  | fconv {f f' : FFmt} {x : Temp (.flt f')} {a : Expr (.flt f)} {m v r} :
      a.eval X ρ = some v → FltConv f f' v r → InstrStep X ρ (.fconv x a) m (ρ.set ⟨_, x⟩ r) m
  -- Milestone 9 (docs/design/VLA.md section 4.1).
  /-- `x := p ± k * stride` (C11 6.5.6p8; `C.Red.vmPtrAdd` exactly): the
  index is the integer value of `k` at its own type and signedness (so,
  with a positive stride, an unsigned `ULONG_MAX` is a huge positive
  index, not `-1`), negated for `sub`; the displacement is its exact
  product with the stride's `size_t` value (zero for a wrapped stride of
  zero, whatever the index). The result must point into the object or
  one past its end (`Mem.PtrAdd`, the allocation's bounds); an ambiguous
  `p` is committed by a nonzero displacement (`Mem.commitAdd`); a zero
  displacement leaves it ambiguous and the memory unchanged
  (`Mem.PtrAdd.ambZero`). -/
  | ptrAddDyn {x p} {w : Bits} {s : Bool} {k : Expr (.int w s)} {sub stride m q n sz q'} :
      p.eval X ρ = some (.ptr q) → k.eval X ρ = some (.int n) → stride.eval X ρ = some (.int sz) →
      m.PtrAdd (m.norm q) ((if sub then -n else n) * sz) q' →
      InstrStep X ρ (.ptrAddDyn x p k sub stride) m (ρ.set ⟨_, x⟩ (.ptr q'))
        (m.commitAdd q ((if sub then -n else n) * sz))
  /-- `x := (byte offset of p - byte offset of q) / stride` (C11 6.5.6p9;
  `C.Red.vmPtrDiff`'s value where its premises hold): within one object (`Mem.SameObj`, with its
  pointer-ambiguity update), a positive stride dividing the byte
  difference exactly, the result representable in `ptrdiff_t`. No
  integer conversion, so `p - p` exposes nothing. `Red.vmPtrDiff`'s
  `SameVmSize` is not checked (pointer values and one stride cannot
  carry the operand types' saved bounds): where it fails the source is
  undefined (`Step.exprUB`). -/
  | ptrDiffDyn {x p q stride m pv qv m' bk sz} {o₁ o₂ : Nat} : p.eval X ρ = some (.ptr pv) →
      q.eval X ρ = some (.ptr qv) → stride.eval X ρ = some (.int sz) →
      m.SameObj (m.norm pv) (m.norm qv) m' bk o₁ o₂ → 0 < sz → ((o₁ : Int) - o₂) % sz = 0 →
      FitsSigned 64 (((o₁ : Int) - o₂) / sz) →
      InstrStep X ρ (.ptrDiffDyn x p q stride) m (ρ.set ⟨_, x⟩ (.int (((o₁ : Int) - o₂) / sz))) m'
  -- Milestone 9 (docs/design/ATOMICS.md): the atomic operations, one
  -- thread. Their orders change nothing (`C.Mem.ALoad`, `C.Mem.AStore`,
  -- `C.Mem.ARmw`); an order the operation does not allow is the source's
  -- undefined behaviour, which the lowering never emits.
  /-- An atomic load (`C.AtomicStep.load`, `Mem.ALoad`): the read of a
  `load` of its kind (`LoadAt`) at the IR type's chunk and the object's
  alignment: an indeterminate byte picked for `char` (`Mem.ALoad` is
  `Mem.LoadV`), C's chunk of a pointer to a function for `fnPtr`
  (`Chunk.fnPtr`), `Mem.Load` for `plain` (a `_Bool`, whose chunk does
  not pick). -/
  | aload {t : Sty} {x : Temp t} {p : Expr .ptr} {al o k m q b off m' v} : p.eval X ρ = some (.ptr q) →
      LoadAt k m (Cfg.chunkOf t) al q b off m' v → NoVolHit m b off (Cfg.chunkOf t).size →
      InstrStep X ρ (.aload x p al o k) m (ρ.set ⟨_, x⟩ v) m'
  /-- An atomic store (`C.AtomicStep.store`, `Mem.AStore`): `Mem.Store`,
  undefined for a read-only object (6.7.3p6). A pointer is stored at
  `Chunk.ptr` whatever its pointee (`Mem.Store` encodes `.ptr` and
  `.fnPtr` alike). -/
  | astore {t : Sty} {p : Expr .ptr} {e : Expr t} {al o m q v b off m'} : p.eval X ρ = some (.ptr q) →
      e.eval X ρ = some v → m.Store (Cfg.chunkOf t) al q v b off m' → NoVolHit m b off (Cfg.chunkOf t).size →
      InstrStep X ρ (.astore p e al o) m ρ m'
  /-- An atomic read-modify-write (`C.AtomicStep.exchange`,
  `C.AtomicStep.rmw`, `Mem.ARmw`): the read of the old value `v` (as
  `aload` reads, `LoadAt k`) and the write of `op.apply t v y` in one
  step, nothing between them; `x` gets the old value. -/
  | armw {t : Sty} {op : ARmwOp} {x : Temp t} {p : Expr .ptr} {e : Expr t} {al o k m q y b off m₁ v z m₂} :
      p.eval X ρ = some (.ptr q) → e.eval X ρ = some y → LoadAt k m (Cfg.chunkOf t) al q b off m₁ v →
      op.apply t v y = some z → m₁.Store (Cfg.chunkOf t) al q z b off m₂ →
      NoVolHit m b off (Cfg.chunkOf t).size →
      InstrStep X ρ (.armw op x p e al o k) m (ρ.set ⟨_, x⟩ v) m₂
  /-- A fence (`C.AtomicStep.fence`): nothing, with one thread. -/
  | afence {o m} : InstrStep X ρ (.afence o) m ρ m
  /-- A signal fence (`C.AtomicStep.signalFence`): nothing. -/
  | asfence {o m} : InstrStep X ρ (.asfence o) m ρ m
  /-- `va_start` (`C.Red.vaStart`): in a variadic activation (`X.va`),
  the `va_list` structure at `p`, a live writable object in bounds and
  aligned (`Mem.Resolve`, as for a store), gets the bytes psABI §3.5.7
  gives it (`vaListBytes`), and is marked started (`Mem.setLive`). As
  for a store, undefined on a volatile bit of the structure (`NoVolHit`):
  the C semantics has a separate undefined step for either builtin whose
  structure touches a volatile object (`RedUB.volVa`, `VolTouch`), and the
  flat machine's ordinary stores refuse volatile bytes (`Cfg.ordReserved`). -/
  | vaStart {p m q vf b off blk} : X.va = some vf → p.eval X ρ = some (.ptr q) →
      m.Resolve (m.norm q) C.vaListSize 8 b off → m.blocks b = some blk → blk.WritableBytes off C.vaListSize →
      NoVolHit m b off C.vaListSize →
      InstrStep X ρ (.vaStart p) m ρ (((m.commit q true).setAt b off (C.vaListBytes vf)).setLive b off true)
  /-- `va_end` (`C.Red.vaEnd`): the structure at `p`, a live writable
  object, started and not ended since (`Mem.vaLive`) or with bytes that
  read as a started `va_list` (`VaListGet`, `VaStarted`), keeps its
  bytes and loses its mark. -/
  | vaEnd {p m q b off blk} : p.eval X ρ = some (.ptr q) →
      m.Resolve (m.norm q) C.vaListSize 8 b off → m.blocks b = some blk → blk.WritableBytes off C.vaListSize →
      (m.vaLive b off = true ∨ ∃ m₁ gp ovf reg, C.VaListGet m q b off m₁ gp ovf reg ∧ C.VaStarted ovf reg) →
      InstrStep X ρ (.vaEnd p) m ρ
        ((m.commit q true).setLive b off false)
  /-- `va_copy` (`C.Red.vaCopy`): the 24 bytes of the structure at `s`, a
  live object in bounds and aligned, are copied as they are into the
  live writable structure at `d`, which is marked initialised; both
  pointers resolved before the step, then their resolutions committed,
  `s`'s first. As for `vaStart`,
  undefined on a volatile bit of either structure (`NoVolHit`,
  `RedUB.volVa`). -/
  | vaCopy {d s m qd qs bs os sblk bd od dblk} : d.eval X ρ = some (.ptr qd) → s.eval X ρ = some (.ptr qs) →
      m.Resolve (m.norm qs) C.vaListSize 8 bs os → m.blocks bs = some sblk →
      m.Resolve (m.norm qd) C.vaListSize 8 bd od → m.blocks bd = some dblk → dblk.WritableBytes od C.vaListSize →
      NoVolHit m bs os C.vaListSize → NoVolHit m bd od C.vaListSize →
      InstrStep X ρ (.vaCopy d s) m ρ
        ((((m.commit qs true).commit qd true).setAt bd od (Mem.getBytes sblk os C.vaListSize)).setLive bd od true)
  /-- `va_arg` of the INTEGER class from the register save area
  (`C.Red.vaArgReg`, for a `T` of one eightbyte): with `gp_offset` at
  most `48 - 8`, the value is read at `reg_save_area + gp_offset` and
  `gp_offset` goes up by 8. Only the memory operations are C's: the
  slot's record (`Mem.vaSlots` at the cursor `VaCursor`, or an
  environment's area, `VaEnvArea`) and C's type and shape checks
  (`VaArgOK`, `VaShape`, which need the linked program and the
  activation) are not asked; where they fail C is undefined, at the
  placement the reads chose (`C.RedUB.placed`: a `va_list` whose bytes
  are fragments of a pointer to a block without an address reveals it at
  an address of C's choosing). As for
  `vaStart`, undefined on a volatile bit of the structure (`NoVolHit`,
  `RedUB.volVa`), and on one of the argument's bytes (`NoVolHit` of the
  read, `RedUB.volVaArg`). -/
  | vaArgReg {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {m q b off m₁ gp ovf reg q' bq oq m₂ v blk} :
      t.isFlt = false → p.eval X ρ = some (.ptr q) →
      C.VaListGet m q b off m₁ gp ovf reg → gp + 8 ≤ C.vaGpEnd →
      m₁.PtrAdd (m₁.norm reg) gp q' → (m₁.commitAdd reg gp).Load (aChunk fn t) 8 q' bq oq m₂ v →
      NoVolHit m₂ bq oq (aChunk fn t).size →
      m₂.blocks b = some blk → blk.WritableBytes off 4 → NoVolHit m b off C.vaListSize →
      InstrStep X ρ (.vaArg x p fn) m (ρ.set ⟨_, x⟩ v) (m₂.setAt b off ((C.bytesOfInt 4 (gp + 8)).map .int))
  /-- `va_arg` of the INTEGER class from the overflow area
  (`C.Red.vaArgOvf`, one eightbyte, so no rounding): read at
  `overflow_arg_area` (`VaCursor`), which goes past it by 8: a pointer into
  its block up to one past its end, past that the address alone
  (`C.VaOvfNext`). The checks are `vaArgReg`'s. -/
  | vaArgOvf {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {m q b off m₁ gp ovf reg bo oo bq oq m₂ v blk m₃ np} :
      t.isFlt = false → p.eval X ρ = some (.ptr q) →
      C.VaListGet m q b off m₁ gp ovf reg → C.vaGpEnd < gp + 8 →
      C.VaCursor m₁ ovf bo oo →
      (m₁.commit ovf true).Load (aChunk fn t) 8 (.blk bo oo .whole) bq oq m₂ v →
      NoVolHit m₂ bq oq (aChunk fn t).size →
      m₂.blocks b = some blk → blk.WritableBytes (off + 8) 8 → NoVolHit m b off C.vaListSize →
      C.VaOvfNext m₂ bo (oo + 8) m₃ np →
      InstrStep X ρ (.vaArg x p fn) m (ρ.set ⟨_, x⟩ v) (m₃.setAt b (off + 8) (C.ptrFrags np))
  /-- `va_arg` of the SSE class from the register save area
  (`C.Red.vaArgSse`): with `fp_offset` (`VaListGetFp`) at most
  `176 - 16`, read at `reg_save_area + fp_offset`, and `fp_offset` goes
  up by 16. The checks are `vaArgReg`'s, on `fp_offset`. -/
  | vaArgSse {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {m q b off m₁ fo ovf reg q' bq oq m₂ v blk} :
      t.isFlt = true → p.eval X ρ = some (.ptr q) →
      C.VaListGetFp m q b off m₁ fo ovf reg → fo + 16 ≤ C.vaFpEnd →
      m₁.PtrAdd (m₁.norm reg) fo q' → (m₁.commitAdd reg fo).Load (aChunk fn t) 8 q' bq oq m₂ v →
      NoVolHit m₂ bq oq (aChunk fn t).size →
      m₂.blocks b = some blk → blk.WritableBytes (off + 4) 4 → NoVolHit m b off C.vaListSize →
      InstrStep X ρ (.vaArg x p fn) m (ρ.set ⟨_, x⟩ v) (m₂.setAt b (off + 4) ((C.bytesOfInt 4 (fo + 16)).map .int))
  /-- `va_arg` of the SSE class from the overflow area
  (`C.Red.vaArgSseOvf`): read at `overflow_arg_area`, which goes past it
  by 8. The checks are `vaArgOvf`'s, on `fp_offset`. -/
  | vaArgSseOvf {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {m q b off m₁ fo ovf reg bo oo bq oq m₂ v blk m₃ np} :
      t.isFlt = true → p.eval X ρ = some (.ptr q) →
      C.VaListGetFp m q b off m₁ fo ovf reg → C.vaFpEnd < fo + 16 →
      C.VaCursor m₁ ovf bo oo →
      (m₁.commit ovf true).Load (aChunk fn t) 8 (.blk bo oo .whole) bq oq m₂ v →
      NoVolHit m₂ bq oq (aChunk fn t).size →
      m₂.blocks b = some blk → blk.WritableBytes (off + 8) 8 → NoVolHit m b off C.vaListSize →
      C.VaOvfNext m₂ bo (oo + 8) m₃ np →
      InstrStep X ρ (.vaArg x p fn) m (ρ.set ⟨_, x⟩ v) (m₃.setAt b (off + 8) (C.ptrFrags np))
  /-- `x := p->f` (C17 6.3.2.1p2, 6.7.2.1p10; `C.Red.bfLoad`): the
  structure or union of `sz` bytes at `p` must be a live object (`Mem.Resolve`
  at alignment 1, as `C.BFAt`), and the field's value is read as
  `Mem.BFRead` reads it, after `p` is committed (`Mem.commit`). Undefined
  on a volatile bit of the bytes that hold the field (`NoVolHit`, of whole
  bytes). C's check, `C.BFTouch`, is a different one: by the lvalue's
  designation where it names the field's object, otherwise by the field's
  own bits (`C.VolTouch` under the field's mask). The
  layout must be one the slice admits (`BFOk`), and every value of the
  field must fit the temporary's type (`Sty.IntFits`; the field's
  declared type holds them all). -/
  | bfload {w : Bits} {s : Bool} {x : Temp (.int w s)} {p : Expr .ptr} {bf sz m q b o m' v} :
      BFOk bf sz → (∀ ints, Sty.IntFits w s (C.bfValue bf ints)) →
      p.eval X ρ = some (.ptr q) → m.Resolve (m.norm q) sz 1 b o →
      NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf) → (m.commit q true).BFRead bf b o m' v →
      InstrStep X ρ (.bfload x p bf sz) m (ρ.set ⟨_, x⟩ v) m'
  /-- `p->f := v` (C17 6.5.16.1p2; `C.Red.bfAssign`, `C.Red.bfAssignIndet`):
  as `bfload` resolves the object, which must be writable at the field's
  bits (`Block.BFWritable`, 6.7.3p6); `v` is stored in the field's width
  (`Mem.BFWrite`); an indeterminate `v` (`C.bfIndetVal`) is copied, the
  field's bits taking any value of its width (`BFStoreVal`). -/
  | bfstore {w : Bits} {s : Bool} {p : Expr .ptr} {e : Expr (.int w s)} {bf sz m q b o blk v x m'} :
      BFOk bf sz → p.eval X ρ = some (.ptr q) → e.eval X ρ = some v → BFStoreVal bf v x →
      m.Resolve (m.norm q) sz 1 b o → m.blocks b = some blk → blk.BFWritable bf o →
      NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf) → (m.commit q true).BFWrite bf b o x m' →
      InstrStep X ρ (.bfstore p e bf sz false) m ρ m'
  /-- The initialisation `p->f := v` of a bit-field of an automatic
  object (C17 6.7.9; `C.Step.initBFV`, `C.Step.initBFIndet`): as
  `bfstore`, also into a `const` object, and only into the current
  instance of one of the activation's slots, as `init`. -/
  | bfinit {w : Bits} {s : Bool} {p : Expr .ptr} {e : Expr (.int w s)} {bf sz m q b o v x m'} {sl : SlotId} :
      BFOk bf sz → p.eval X ρ = some (.ptr q) → e.eval X ρ = some v → BFStoreVal bf v x →
      m.Resolve (m.norm q) sz 1 b o → X.slot sl = some b →
      NoVolHit m b (o + C.bfCoverOff bf) (C.bfCoverLen bf) → (m.commit q true).BFWrite bf b o x m' →
      InstrStep X ρ (.bfstore p e bf sz true) m ρ m'

/-- A value of IR type `t` that `C.VolAbi` may give an event value: an
integer, a floating value of the type's format, or a pointer whose
normalised provenance is live (or none): a liveness test only, the
pointer's placement being `VolVal.ptr`'s (`Mem.RevealPtr`). -/
def VolDef (m : Mem) : Sty → Val → Prop
  | .int _ _, .int _ => True
  | .ptr, .ptr p => m.LivePtr (m.norm p)
  | .flt .f32, .f32 _ => True
  | .flt .f64, .f64 _ => True
  | _, _ => False

/-- The value of a volatile event (milestone 4, volatile part (c)): the
bits of value `v` of IR type `t` as `C.VolAbi` gives them (an integer's
bit pattern at the type's width, a floating value's, a pointer's
address, revealed but not exposed, `Mem.RevealPtr`), or, for a value
that is not `VolDef` (an indeterminate value, a pointer to a dead
object, a value of another type), any bits (`indet`, whose premise is
`¬ VolDef m t v`). A live pointer is `VolDef` whether or not its block
can be revealed: it has `ptr`'s bits or none, as `C.VolAbi.ptr`. For a
value that is not `VolDef` the source's access is undefined
(`C.Step.volUB`), so the lowering's simulation asks nothing of them; the
flat machine's bits are among them whatever the value. -/
inductive VolVal (m : Mem) : (t : Sty) → Val → Mem → BitVec t.width → Prop
  | int {w s n} : VolVal m (.int w s) (.int n) m (BitVec.ofInt w.n n)
  | ptr {p m' a} : m.LivePtr (m.norm p) → m.RevealPtr (m.norm p) m' → m'.ptrAddr (m.norm p) = some a →
      VolVal m .ptr (.ptr p) m' (BitVec.ofNat 64 a)
  | f32 {b} : VolVal m (.flt .f32) (.f32 b) m b
  | f64 {b} : VolVal m (.flt .f64) (.f64 b) m b
  | indet {t v x} : ¬ VolDef m t v → VolVal m t v m x

/-- One step of a volatile access (milestone 4, volatile part (c);
docs/C-SEMANTICS.md, *Volatile accesses*), in context `X`, with
temporaries `ρ` and memory `m`: its event, and the temporaries and the
memory after it. Each follows a rule of `C.VolStep`, applied to the values of
the operands: the access of `load` or `store`, then the block's base
fixed (`Mem.Reveal`, without exposing the block), and the value read or
written as the event's (`VolVal`). The event's address is the accessed
byte's, the base plus the access's offset. The access, the reveal and the
event are `C.VolStep`'s: the access keeps its ordinary effects (a
pointer fragment's integer decoding may expose its block, as a plain
load's does), and the event's reveal places the block without exposing
it; the source's other premises (its footprint's
`WriteClash` and, for a store, `NoConflict`; a `_Bool`'s decoding, which a
byte load does not check) are the lowering proof's to discharge. -/
inductive VolInstrStep (X : Cfg.Ctx) (ρ : Cfg.Temps) : Instr → Mem → Event → Cfg.Temps → Mem → Prop
  /-- `x := *p` through a volatile lvalue (C17 5.1.2.3p6; `VolStep.load`).
  Not of kind `entry`: the entry read of a volatile parameter is an
  ordinary `load` (`InstrStep.load`, `LoadOk`), with no event; a `vload`
  marked `entry` has no step. -/
  | load {t : Sty} {x : Temp t} {p : Expr .ptr} {al ch m q b off m₁ v base m₂ m₃ bits} : ch ≠ .entry →
      p.eval X ρ = some (.ptr q) →
      LoadAt ch m (Cfg.chunkOf t) al q b off m₁ v → m₁.Reveal b m₂ base → VolVal m₂ t v m₃ bits →
      VolInstrStep X ρ (.vload x p al ch) m (.vol false (base + off) (.mk t.width bits)) (ρ.set ⟨_, x⟩ v) m₃
  /-- `*p := v` through a volatile lvalue (C17 6.5.16.1p2; `VolStep.store`). -/
  | store {t : Sty} {p : Expr .ptr} {e : Expr t} {al m q v b off m₁ base m₂ m₃ bits} : p.eval X ρ = some (.ptr q) →
      e.eval X ρ = some v → m.Store (Cfg.chunkOf t) al q v b off m₁ → m₁.Reveal b m₂ base → VolVal m₂ t v m₃ bits →
      VolInstrStep X ρ (.vstore p e al) m (.vol true (base + off) (.mk t.width bits)) ρ m₃

/-- One step of an atomic access that hits a volatile bit
(docs/design/ATOMICS.md, A5-1c-ii; `C.AtomicVolStep.hitLoad` and the
other `hit` rules, with `C.HitEv`'s event): an `aload`, `astore` or
`armw` whose access is not `NoVolHit` is judged by this rule, not
`InstrStep`'s (which ask `NoVolHit`): it makes the event of its access,
as `VolInstrStep` does, when the access, the reveal of its block
(`Mem.Reveal`) and the values as the event's (`VolVal`) all succeed; if
none of that does, it has no step here either, and goes wrong by
`instrUB`/`opUB` (which ask that neither rule steps). Each
outcome is judged by its own access, as C judges each `AtomicStep`
outcome (an ambiguous pointer's resolutions may differ). A load is a volatile read and a store a volatile write; a
read-modify-write is one `Event.volRMW` with the old value and the new,
one indivisible access. A value that is not `VolDef` has any bits
(`VolVal.indet`), where the source is undefined (`C.Step.atomicHitUB`). -/
inductive AtomVolInstrStep (X : Cfg.Ctx) (ρ : Cfg.Temps) : Instr → Mem → Event → Cfg.Temps → Mem → Prop
  | load {t : Sty} {x : Temp t} {p : Expr .ptr} {al o k m q b off m₁ v base m₂ m₃ bits} :
      p.eval X ρ = some (.ptr q) → LoadAt k m (Cfg.chunkOf t) al q b off m₁ v →
      ¬ NoVolHit m b off (Cfg.chunkOf t).size → m₁.Reveal b m₂ base → VolVal m₂ t v m₃ bits →
      AtomVolInstrStep X ρ (.aload x p al o k) m (.vol false (base + off) (.mk t.width bits)) (ρ.set ⟨_, x⟩ v) m₃
  | store {t : Sty} {p : Expr .ptr} {e : Expr t} {al o m q v b off m₁ base m₂ m₃ bits} :
      p.eval X ρ = some (.ptr q) → e.eval X ρ = some v → m.Store (Cfg.chunkOf t) al q v b off m₁ →
      ¬ NoVolHit m b off (Cfg.chunkOf t).size → m₁.Reveal b m₂ base → VolVal m₂ t v m₃ bits →
      AtomVolInstrStep X ρ (.astore p e al o) m (.vol true (base + off) (.mk t.width bits)) ρ m₃
  | rmw {t : Sty} {op : ARmwOp} {x : Temp t} {p : Expr .ptr} {e : Expr t}
      {al o k m q y b off m₁ v z m₂ base m₃ m₄ bits₁ m₅ bits₂} :
      p.eval X ρ = some (.ptr q) → e.eval X ρ = some y → LoadAt k m (Cfg.chunkOf t) al q b off m₁ v →
      op.apply t v y = some z → m₁.Store (Cfg.chunkOf t) al q z b off m₂ →
      ¬ NoVolHit m b off (Cfg.chunkOf t).size → m₂.Reveal b m₃ base → VolVal m₃ t v m₄ bits₁ →
      VolVal m₄ t z m₅ bits₂ →
      AtomVolInstrStep X ρ (.armw op x p e al o k) m
        (.volRMW (base + off) (.mk t.width bits₁) (.mk t.width bits₂)) (ρ.set ⟨_, x⟩ v) m₅

theorem AtomVolInstrStep.isAtomic {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event}
    {ρ' : Cfg.Temps} {m' : Mem} (h : AtomVolInstrStep X ρ i m ev ρ' m') : i.isAtomic = true := by
  cases h <;> rfl

theorem AtomVolInstrStep.isVol {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event}
    {ρ' : Cfg.Temps} {m' : Mem} (h : AtomVolInstrStep X ρ i m ev ρ' m') : Cfg.isVol i = false := by
  cases h <;> rfl

theorem VolInstrStep.isVol {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event} {ρ' : Cfg.Temps}
    {m' : Mem} (h : VolInstrStep X ρ i m ev ρ' m') : Cfg.isVol i = true := by
  cases h <;> rfl

theorem volWidth_eq (t : Sty) : Cfg.volWidth t = t.width := by
  cases t <;> rfl

theorem VolInstrStep.volEv {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event} {ρ' : Cfg.Temps}
    {m' : Mem} (h : VolInstrStep X ρ i m ev ρ' m') : Cfg.VolEv i ev := by
  cases h <;> exact (volWidth_eq _).symm

theorem AtomVolInstrStep.atomVolEv {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ev : Event}
    {ρ' : Cfg.Temps} {m' : Mem} (h : AtomVolInstrStep X ρ i m ev ρ' m') : Cfg.AtomVolEv i ev := by
  cases h <;> simp [Cfg.AtomVolEv, volWidth_eq]

theorem InstrStep.isVol {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} {ρ' : Cfg.Temps} {m' : Mem}
    (h : InstrStep X ρ i m ρ' m') : Cfg.isVol i = false := by
  cases h <;> rfl

/-- **The instruction rules shared by `Lc` and `Cfg`**: expressions by
`Expr.eval`, every instruction other than a call or a volatile access by
`InstrStep`, volatile accesses by `VolInstrStep`, and an atomic access
that hits a volatile bit by `AtomVolInstrStep` (`avexec`). `Cfg.lts` is
`Cfg.ltsWith instrSem`; `Lc`'s semantics uses the same evaluation and
steps. -/
def instrSem : Cfg.InstrSem where
  eval X ρ _ e := e.eval X ρ
  exec X ρ m i ρ' m' := InstrStep X ρ i m ρ' m'
  vexec X ρ m i ev ρ' m' := VolInstrStep X ρ i m ev ρ' m'
  avexec X ρ m i ev ρ' m' := AtomVolInstrStep X ρ i m ev ρ' m'

/-- An instruction that is no atomic operation has no hit step
(`Lc.Step.instrUB`'s premise). -/
theorem noAtomVolStep {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} (h : i.isAtomic = false) :
    ¬ ∃ ev ρ' m', AtomVolInstrStep X ρ i m ev ρ' m' :=
  fun ⟨_, _, _, hx⟩ => by rw [hx.isAtomic] at h; cases h

/-- The same, as `Cfg.Step.opUB`'s premise. -/
theorem noAtomVol {X : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {m : Mem} (h : i.isAtomic = false) :
    ¬ ∃ ev ρ' m', Cfg.AtomVolEv i ev ∧ instrSem.avexec X ρ m i ev ρ' m' :=
  fun ⟨ev, ρ', m', _, hx⟩ => noAtomVolStep h ⟨ev, ρ', m', hx⟩

/-! ### Shared parts of calls -/

/-- A callee value designates the function block `b`, of kind `k`: a
pointer to the start of a live function block (C11 6.5.2.2p1,
6.3.2.3p8), as the C semantics' `CallStep` requires. -/
def CalleeBlock (m : Mem) (v : Val) (b : BlockId) (kind : BlockKind) : Prop :=
  ∃ p blk, v = .ptr p ∧ (∃ s, m.norm p = .blk b 0 s) ∧ m.blocks b = some blk ∧ blk.alive ∧ blk.kind = kind

/-- The current instances of a function's slots. -/
abbrev Slots := SlotId → Option BlockId

/-- Make `b` the current instance of slot `s`. -/
def Slots.bind (σ : Slots) (s : SlotId) (b : BlockId) : Slots := fun s' => if s' = s then some b else σ s'

/-- The declaration of slot `s`. -/
def slotDecl (decls : List SlotDecl) (s : SlotId) : Option SlotDecl := decls.find? (·.id == s)

/-- Allocate new instances of slots `ss`, in order (C11 6.2.4p6: each
entry into a block creates new instances, indeterminate, 6.7.9p10): the
C semantics' `AllocLocals`, `object true` with the slot's declared
type, through `dt` (the allocating
function's `ObjTables.declTy` in its activation's unit). An object no placement can hold is undefined
(explicit restriction, "object too large to place"). -/
inductive AllocSlots (decls : List SlotDecl) (dt : LeanCFrontend.Ast.QualType → C.DeclTy) : Slots → Mem → List SlotId → Slots → Mem → List BlockId → Prop
  | nil {σ m} : AllocSlots decls dt σ m [] σ m []
  | cons {σ m s ss d σ' m' bs} : slotDecl decls s = some d →
      (∃ pl, Mem.Consistent (m.alloc d.size d.align (dt d.type) (.object true) .unit d.regLike).1 pl) →
      AllocSlots decls dt (σ.bind s (m.alloc d.size d.align (dt d.type) (.object true) .unit d.regLike).2) (m.alloc d.size d.align (dt d.type) (.object true) .unit d.regLike).1 ss σ' m' bs →
      AllocSlots decls dt σ m (s :: ss) σ' m' ((m.alloc d.size d.align (dt d.type) (.object true) .unit d.regLike).2 :: bs)

/-- Allocate the parameter slots and initialise them with the arguments,
one parameter after the other (C11 6.9.1p10, 6.5.2.2p4; `Mem.Initialise`,
also into a `const` parameter): the C semantics' `BindParams`. -/
inductive BindParams (decls : List SlotDecl) (dt : LeanCFrontend.Ast.QualType → C.DeclTy) : Slots → Mem → List (SlotId × Sty) → List Val → Slots → Mem →
    List BlockId → Prop
  | nil {σ m} : BindParams decls dt σ m [] [] σ m []
  | cons {σ m s t ps v vs d m₂ σ' m' bs} : slotDecl decls s = some d →
      (∃ pl, Mem.Consistent (m.alloc d.size d.align (dt d.type) (.object true) .unit false).1 pl) →
      (m.alloc d.size d.align (dt d.type) (.object true) .unit false).1.Initialise (Cfg.chunkOf t) d.align (.blk (m.alloc d.size d.align (dt d.type) (.object true) .unit false).2 0 .whole) v
        (m.alloc d.size d.align (dt d.type) (.object true) .unit false).2 0 m₂ →
      BindParams decls dt (σ.bind s (m.alloc d.size d.align (dt d.type) (.object true) .unit false).2) m₂ ps vs σ' m' bs →
      BindParams decls dt σ m ((s, t) :: ps) (v :: vs) σ' m' ((m.alloc d.size d.align (dt d.type) (.object true) .unit false).2 :: bs)

end VerifiedCC.IR
