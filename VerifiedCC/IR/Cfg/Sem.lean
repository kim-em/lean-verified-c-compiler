/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg
import VerifiedCC.IR.VaEntry
import VerifiedCCSpec.C.Step

/-!
# The semantics of `Cfg` over block memory

The open semantics of a list of `Cfg` units interacting with an
environment (docs/design/COMPILER-ARCH.md, *Linearisation*, decisions D1
and D2): the C semantics' values, memory, events, environment operations
and external contracts (`C.Val`, `C.Mem`, `C.Event`, `C.Mem.EnvOps`,
`C.EnvSpec`) are used unchanged, so that linearisation, SSA construction
and the milestone-8 optimisations relate equal memories.

**The shape follows the C semantics' `Step`** (`VerifiedCCSpec/C/Step.lean`)
rule for rule wherever the two meet:
* an internal call (`CallStep.internal`) to a function defined by one of
  the units, decided by the callee's block (`BlockKind.function (some u)
  sym`), so that linking makes calls internal without changing the
  instruction; an external call (`CallStep.external`) with the arguments
  as ABI values and the sharing closure (as in `Lc`, the library clauses
  of the contract, its precondition and permitted responses, which the
  C semantics reads at the calling unit's edition, are not checked);
* the parameters allocated and assigned at entry (`BindParams`), but the
  temp entry parameter (`Func.resParam`), which holds the first argument
  in its temporary (`Act.start`, `Temps.start`) and has no block; slots
  allocated with the placement condition (`AllocSlots`, C's
  `AllocLocals`), an object that cannot be placed undefined;
* returns: into a caller of the units (`retInternal`, an indeterminate
  value undefined), or to the environment (`retOut`, the value converted
  while the activation's objects are alive, then those objects die, then
  the sharing closure);
* the environment's steps (`extRet`, `callIn`, `exit`, `abort`,
  `envIdle`, `envBad`) and its contract checks (`ContractOK`,
  `EnvViolation`), as `Lc`'s, for this language's frames: the top-level
  caller's contract and the ABI and memory checks, not the library
  clauses of the external functions' contracts (`ContractOK`).

What is new: a function body is a graph of blocks. A state runs the rest
of a block (its remaining instructions and its terminator); an edge
evaluates its arguments and assigns them to the target block's
parameters simultaneously (loop back edges included), so SSA form
(milestone 7) needs no other semantics. Slot instances are created by
`alloc` and end by `free`, and every instance still allocated dies when
the activation returns, open scopes innermost first, then the
parameters, which is the C semantics' order (`Cont.scopes`).

**The instruction rules are a parameter** (`InstrSem`): the evaluation
of pure expressions, the step of every instruction other than a call or
a volatile access, the step of a volatile access with its event
(`VolEv`; with none, `volUB`), and the step of an atomic access that hits
a volatile bit, with its event (`avexec`, `AtomVolEv`, `Step.atomVol`).
They are shared with `Lc` and are lane A's (`IR/Expr/Sem.lean`,
`IR/Instr/Sem.lean`); `Cfg.ltsWith R gs E` is this semantics for rules
`R`, and `Cfg.lts gs E` (`IR/Cfg/Lts.lean`) is `Cfg.ltsWith` at lane A's
rules, `IR.instrSem`, the rules `Lc` uses too, at which linearisation
is proved (`Linearise.correct`). An instruction other than a call or a
volatile access with no step under `R` (for an atomic access, neither
`exec` nor `avexec`) is undefined (`Step.opUB`, as the C semantics'
`exprUB`); a volatile access with no step that makes an
event its instruction admits (`VolEv`) is too (`Step.volUB`). Whether an
expression that does not evaluate leaves its instruction with no step is
the rules' to say (`IR.instrSem` gives it none); a return value or a
branch condition that does not evaluate is undefined here (`retUB`,
`branchUB`).

Symbols resolve as in the C semantics (`C.Linked.resolve`): one with
external linkage is one block across the units, one with internal
linkage its unit's own; block `i` of the startup memory is symbol `i` of
`Cfg.syms gs`, in the order of the units' own symbol lists
(`Unit.syms`, copied from `Lc` by linearisation), which are the C
semantics' order, so the startup memory is the same `C.InitMem` for C,
`Lc` and `Cfg`.

Owner: lane B.
-/

namespace VerifiedCC.IR.Cfg

open VerifiedCC.C (Val Mem AbiVal Event EnvSpec BlockId RetBreach)
open VerifiedCC.Sem

/-! ### Values at the boundary, by IR type

These mirror `C.ToAbi`/`C.OfAbi` on the C types that the IR types stand
for (`int w s` the integer type of that width and signedness, `ptr` a
pointer type). -/

/-- The memory chunk of an IR type. -/
def chunkOf : Sty → C.Chunk
  | .int w s => .int w.bytes s
  | .ptr => .ptr
  | .flt f => .flt f

/-- A unit value of IR type `t` as an ABI value (as `C.ToAbi`): an
integer as its bit pattern at the type's width, a pointer as its
address, exposing its block (TS 6010). An indeterminate value has none. -/
inductive ToAbi : Mem → Sty → Val → Mem → AbiVal → Prop
  | int {m w s v} : ToAbi m (.int w s) (.int v) m (.mk w.n (BitVec.ofInt w.n v))
  | ptr {m p m' a} : m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a → ToAbi m .ptr (.ptr p) m' (.mk 64 a)
  /-- A floating value as an SSE value (as `C.ToAbi.f32`, `C.ToAbi.f64`):
  its bit pattern. -/
  | f32 {m b} : ToAbi m (.flt .f32) (.f32 b) m (.sse 32 b)
  | f64 {m b} : ToAbi m (.flt .f64) (.f64 b) m (.sse 64 b)

inductive ToAbiList : Mem → List (Sty × Val) → Mem → List AbiVal → Prop
  | nil {m} : ToAbiList m [] m []
  | cons {m m₁ m' t v vs a as} : ToAbi m t v m₁ a → ToAbiList m₁ vs m' as → ToAbiList m ((t, v) :: vs) m' (a :: as)

/-- An ABI value from the environment as a unit value of IR type `t.ty` (as
`C.OfAbi`): the width must be the type's; an integer is read with the
type's signedness; a pointer to an object or to `void` gets its
provenance as by an integer-to-pointer conversion (`Mem.IntToPtr`, as
`C.OfAbi.ptr`), and a pointer to a function (`t.fn`) designates the
function exposed at that address if there is one, else the bare address
(`Mem.IntToFunPtr`, as `C.OfAbi.funPtr`). The mark `t.fn` means
nothing for the other types. -/
inductive OfAbi : Mem → AbiTy → AbiVal → Mem → Val → Prop
  | int {m w s fn} {v : BitVec w.n} : OfAbi m ⟨.int w s, fn⟩ (.mk w.n v) m (.int (if s then v.toInt else v.toNat))
  | ptr {m a p} : m.IntToPtr a p → OfAbi m ⟨.ptr, false⟩ (.mk 64 a) m.bumpAmb (.ptr p)
  | fnPtr {m a p} : m.IntToFunPtr a p → OfAbi m ⟨.ptr, true⟩ (.mk 64 a) m (.ptr p)
  /-- An SSE value as a floating value (as `C.OfAbi.f32`, `C.OfAbi.f64`). -/
  | f32 {m fn} {b : BitVec 32} : OfAbi m ⟨.flt .f32, fn⟩ (.sse 32 b) m (.f32 b)
  | f64 {m fn} {b : BitVec 64} : OfAbi m ⟨.flt .f64, fn⟩ (.sse 64 b) m (.f64 b)

inductive OfAbiList : Mem → List AbiTy → List AbiVal → Mem → List Val → Prop
  | nil {m} : OfAbiList m [] [] m []
  | cons {m m₁ m' t ts a as v vs} : OfAbi m t a m₁ v → OfAbiList m₁ ts as m' vs →
      OfAbiList m (t :: ts) (a :: as) m' (v :: vs)

/-- The shape of an IR type's ABI value (`C.tyShape` of the C type it
lowers): an integer of its width and a pointer of 64 bits are INTEGER, a
floating type is SSE of its format's width. -/
def shapeOf : Sty → C.AbiShape
  | .int w _ => .int w.n
  | .ptr => .int 64
  | .flt f => .sse f.bits

/-- **The shape rule for a return** (as `C.RetShape`): the result `r` of
a pending call of result type `rt` is none for `void` and otherwise a
value of the type's shape, never `unread` (a result comes in registers,
which are always readable). A result of another shape is no response at
all: neither a step nor a violation. -/
def RetFits : Option Sty → Option AbiVal → Prop
  | _, some (.unread ..) => False
  | none, none => True
  | some t, some v => shapeOf t = v.shape
  | _, _ => False

/-- **The shape rule for a call in's arguments** (as `C.CallInShape`):
one per parameter, of the parameter's shape. -/
def ArgsFit (ts : List Sty) (args : List AbiVal) : Prop :=
  ts.map shapeOf = args.map AbiVal.shape

instance (rt : Option Sty) (r : Option AbiVal) : Decidable (RetFits rt r) := by
  unfold RetFits; split <;> infer_instance

instance (ts : List Sty) (args : List AbiVal) : Decidable (ArgsFit ts args) := by
  unfold ArgsFit; infer_instance

/-- The width in bits of the ABI value of an IR type (`C.abiWidth`). -/
def abiBits : Sty → Nat
  | .int w _ => w.n
  | .ptr => 64
  | .flt f => f.bits

/-- A value returned to the environment (`none`: a `void` function), as
`C.ToAbiRet`. A non-`void` function that returns no value (`.void`: it
reached the end of its body, or ran `return;`) gives the environment bits
of the right width that mean nothing, any of them (C11 6.9.1p12: only a
use of the value by the caller is undefined). -/
inductive ToAbiRet : Mem → Option Sty → Val → Mem → Option AbiVal → Prop
  | void {m v} : ToAbiRet m none v m none
  | val {m t v m' a} : ToAbi m t v m' a → ToAbiRet m (some t) v m' (some a)
  | missing {m t} {a : BitVec (abiBits t)} : t.isFlt = false →
      ToAbiRet m (some t) .void m (some (.mk (abiBits t) a))
  /-- As `missing`, for a floating result (as `C.ToAbiRet.missingFlt`):
  any bits of the SSE class. -/
  | missingFlt {m f} {a : BitVec f.bits} : ToAbiRet m (some (.flt f)) .void m (some (.sse f.bits a))

/-- **The exposure of a result returned in memory at a return to the
environment** (`C.Step.retOutMem`'s `Mem.ExposeFrags`; Quake Q5 PR C2,
#1544's F1): for a definition whose result of `n` bytes is returned in
memory (`Func.resBytes = some n`), returning the result object's
address, the `n` bytes of the object are run through `Mem.ExposeFrags`
(`expose`): each live fragment's block is converted to an integer, so
exposed, and each dead fragment's address revealed (`Mem.RevealDead`).
A return with no value (`.void`, `C.Step.retOutMemMissing`, `missing`)
and any other definition's return (`none`, `plain`) leave the memory as
it is at this phase; the conversion that follows (`ToAbiRet`) may still
expose the block of a returned pointer. A return into a caller of the
units exposes nothing (`C.Step.retInternalMem`), so only the returns to
the environment ask for it (`RetPrep`). -/
inductive RetExpose : Option Nat → Mem → Val → Mem → Prop
  | plain {m v} : RetExpose none m v m
  | missing {n m} : RetExpose (some n) m .void m
  | expose {n m pp b off sub blk m'} : m.norm pp = .blk b off sub → m.blocks b = some blk →
      blk.alive = true → blk.isObject = true → off + n ≤ blk.size →
      Mem.ExposeFrags m (Mem.getBytes blk off n) m' → RetExpose (some n) m (.ptr pp) m'

/-- **The preparation of a return to the environment**: the exposure of a
result returned in memory (`RetExpose`, for `rb = Func.resBytes`), then
the value's conversion to an ABI value (`ToAbiRet`), as
`C.Step.retOutMem` (its `ExposeFrags`, then `ToAbi`) and `C.Step.retOut`
(its `ToAbiRet`) prepare it. -/
def RetPrep (rb : Option Nat) (rt : Option Sty) (m : Mem) (v : Val) (m₁ : Mem) (r : Option AbiVal) : Prop :=
  ∃ m₀, RetExpose rb m v m₀ ∧ ToAbiRet m₀ rt v m₁ r

/-- The preparation of a return of a definition whose result is not
returned in memory: its value's conversion alone. -/
theorem RetPrep.plain {rt : Option Sty} {m : Mem} {v : Val} {m₁ : Mem} {r : Option AbiVal}
    (h : ToAbiRet m rt v m₁ r) : RetPrep none rt m v m₁ r := ⟨m, .plain, h⟩

/-- A return with no value leaves the memory as it is at the
`RetExpose` phase, whatever the definition. -/
theorem RetExpose.void (rb : Option Nat) (m : Mem) : RetExpose rb m .void m := by
  cases rb with
  | none => exact .plain
  | some _ => exact .missing

/-- A return with no value prepares its return as its conversion alone. -/
@[simp] theorem retPrep_void {rb : Option Nat} {rt : Option Sty} {m : Mem} {m₁ : Mem} {r : Option AbiVal} :
    RetPrep rb rt m .void m₁ r ↔ ToAbiRet m rt .void m₁ r :=
  ⟨fun ⟨_, he, ht⟩ => by cases he <;> exact ht, fun h => ⟨m, .void rb m, h⟩⟩

/-- A definition whose result is not returned in memory prepares its
return as its value's conversion alone. -/
@[simp] theorem retPrep_none {rt : Option Sty} {m : Mem} {v : Val} {m₁ : Mem} {r : Option AbiVal} :
    RetPrep none rt m v m₁ r ↔ ToAbiRet m rt v m₁ r :=
  ⟨fun ⟨_, he, ht⟩ => by cases he; exact ht, fun h => ⟨m, .plain, h⟩⟩

/-- The value an external function returns. -/
inductive OfAbiRet : Mem → Option AbiTy → Option AbiVal → Mem → Val → Prop
  | void {m} : OfAbiRet m none none m .void
  | val {m t a m' v} : OfAbi m t a m' v → OfAbiRet m (some t) (some a) m' v

/-- A value read is of its type's shape. -/
theorem OfAbi.shape {m m' : Mem} {t : AbiTy} {a : AbiVal} {v : Val} (h : OfAbi m t a m' v) : shapeOf t.ty = a.shape := by
  cases h <;> rfl

/-- A result read is of the result's shape (`RetFits`). -/
theorem OfAbiRet.fits {m m' : Mem} {rt : Option AbiTy} {r : Option AbiVal} {v : Val} (h : OfAbiRet m rt r m' v) :
    RetFits (rt.map (·.ty)) r := by
  cases h with
  | void => trivial
  | val h => cases h <;> rfl

/-- Arguments read are of the parameters' shapes (`ArgsFit`). -/
theorem OfAbiList.fits {m m' : Mem} {ts : List AbiTy} {as : List AbiVal} {vs : List Val}
    (h : OfAbiList m ts as m' vs) : ArgsFit (ts.map (·.ty)) as := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [ArgsFit, List.map_cons] at ih ⊢
    rw [h.shape, ih]

/-! ### Temporaries, contexts and the instruction rules -/

/-- The temporaries of an activation. One never assigned holds an
indeterminate value. -/
abbrev Temps := ATemp → Val

/-- No temporary assigned. -/
def Temps.init : Temps := fun _ => .undef

def Temps.set (ρ : Temps) (x : ATemp) (v : Val) : Temps := fun y => if y = x then v else ρ y

/-- Assign values to temporaries, in order (a later duplicate wins). The
values are computed before any is assigned, so an edge's transfer is
simultaneous. -/
def Temps.setAll (ρ : Temps) : List (ATemp × Val) → Temps
  | [] => ρ
  | (x, v) :: xs => (ρ.set x v).setAll xs

/-- The temporaries at a function's entry, given its arguments `vs`: none
assigned but the temp entry parameter `r` (`Func.resParam`), which holds
the first argument. -/
def Temps.start (r : Option ATemp) (vs : List Val) : Temps := Temps.init.setAll (r.toList.zip vs)

@[simp] theorem Temps.start_none (vs : List Val) : Temps.start none vs = Temps.init := rfl

/-- What expression evaluation and instructions may consult besides the
temporaries and the memory: the block of each symbol the unit names, and
the current instance of each slot. -/
structure Ctx where
  sym : SymRef → Option BlockId
  slot : SlotId → Option BlockId
  /-- A variadic activation's areas and initial offsets, which
  `va_start` reads (`Instr.vaStart`, `C.Act.va`); `none` for every
  other. -/
  va : Option C.VaFrame := none

/-- Calls are this semantics' own (they suspend the activation). -/
def isCall : Instr → Bool
  | .call .. => true
  | _ => false

/-- Volatile accesses have rules of their own (`InstrSem.vexec`): each
successful one makes an event (`VolEv`), a failed one none (`volUB`). -/
def isVol : Instr → Bool
  | .vload .. | .vstore .. => true
  | _ => false

/-- The instruction rules shared with `Lc` (lane A): the value of a pure
expression (`none`: undefined, for example signed overflow), and the
steps of an instruction other than a call or a volatile access (none:
undefined, `Step.opUB`), and the steps of a volatile access (`isVol`),
each with its event (none with an event the instruction admits,
`VolEv`: undefined, `Step.volUB`). -/
structure InstrSem where
  eval : Ctx → Temps → {t : Sty} → Expr t → Option Val
  exec : Ctx → Temps → Mem → Instr → Temps → Mem → Prop
  vexec : Ctx → Temps → Mem → Instr → Event → Temps → Mem → Prop
  /-- The steps of an atomic access that hits a volatile bit
  (docs/design/ATOMICS.md, A5-1c-ii), each with its event
  (`AtomVolEv`). -/
  avexec : Ctx → Temps → Mem → Instr → Event → Temps → Mem → Prop

/-- The width of a volatile access's value at IR type `t` (as
`Sty.width`, `IR/Expr/Flat.lean`, which imports this module). -/
def volWidth : Sty → Nat
  | .int w _ => w.n
  | .ptr => 64
  | .flt f => f.bits

/-- The events a volatile access may make, whatever the rules: a load's
is a read, a store's a write, of the bits of a value of the type's width
(`C.Event.vol`, as `C.VolAbi` gives them: `.mk`, a floating value's
included). The address and the bits are the rules'. For `Cfg.lts`
(`IR.VolInstrStep`) the address is the accessed byte's, the revealed
base of the accessed block plus the offset, and the bits are the value
loaded or stored (`IR.VolVal`). As in `C.VolStep`, the address is not
bounded here: in a reachable memory it is below `C.Mem.addrBound` (a
block placed at startup by the initial memory's consistency, one
revealed later by `C.Mem.ValidAddr`), and the bridge's `MemInv` puts it
in the flat machine's range. -/
def VolEv : Instr → Event → Prop
  | @Instr.vload t _ _ _ _, .vol false _ (.mk w _) => w = volWidth t
  | @Instr.vstore t _ _ _, .vol true _ (.mk w _) => w = volWidth t
  | _, _ => False

/-- The events an atomic access that hits a volatile bit may make
(docs/design/ATOMICS.md, A5-1c-ii), whatever the rules: an `aload`'s is
a read, an `astore`'s a write, an `armw`'s one read-modify-write
(`C.Event.volRMW`), of values of the type's width. -/
def AtomVolEv : Instr → Event → Prop
  | @Instr.aload t _ _ _ _ _, .vol false _ (.mk w _) => w = volWidth t
  | @Instr.astore t _ _ _ _, .vol true _ (.mk w _) => w = volWidth t
  | @Instr.armw t _ _ _ _ _ _ _, .volRMW _ (.mk w₁ _) (.mk w₂ _) => w₁ = volWidth t ∧ w₂ = volWidth t
  | _, _ => False

/-- Evaluate a list of expressions. -/
def evalList (R : InstrSem) (c : Ctx) (ρ : Temps) (es : List AExpr) : Option (List Val) :=
  es.mapM fun e => R.eval c ρ e.2

/-- The value of a callee: a direct callee is its symbol's block. -/
def calleeVal (R : InstrSem) (c : Ctx) (ρ : Temps) : Callee → Option Val
  | .direct f => (c.sym f).map fun b => .ptr (.blk b 0 .whole)
  | .indirect p => R.eval c ρ p

/-! ### Symbols and functions of the units -/

/-- **The symbol a reference of unit `u` denotes** (as `C.symOf`): one
with external linkage (`internal = false`) is the program's symbol
`⟨none, name⟩`, one across all units; one with internal linkage is unit
`u`'s own, `⟨some u, name⟩`, where `u` is the unit's index in the list of
linked units. This is the key of the flat semantics' layout too (lane
C), so it must stay as it is. -/
def symOfRef (u : Nat) (r : SymRef) : C.Sym := if r.internal then ⟨some u, r.name⟩ else ⟨none, r.name⟩

/-- Every symbol of the units, once each, in order of first mention: each
unit's own order (`Unit.syms`, the C semantics' `C.unitSyms`: globals,
then functions, in source order), deduplicated across units as
`C.Linked.syms` is, so that `Cfg.syms (us.map linearise) = Lc.syms us`
(`Linearise.syms_linearise`); then the units' string literals
(`Unit.strs`, each of its unit: `C.Linked.statics`). -/
def syms (gs : List Unit) : List C.Sym :=
  C.dedup (gs.zipIdx.flatMap (fun (g, u) => g.syms.map (symOfRef u)) ++
    gs.zipIdx.flatMap fun (g, u) => g.strs.map fun s => ⟨some u, s⟩)

/-- The block of a symbol named by unit `u`. -/
def resolve (gs : List Unit) (u : Nat) (r : SymRef) : Option BlockId :=
  if symOfRef u r ∈ syms gs then some ((syms gs).idxOf (symOfRef u r)) else none

/-- The function `sym` defined by unit `u`, as named by a function block. -/
def funcIn (gs : List Unit) (u : Nat) (sym : String) : Option Func :=
  match gs[u]? with
  | some g => g.funcs.find? (·.name.name == sym)
  | none => none

/-- The block labelled `l`. -/
def Func.block (f : Func) (l : Label) : Option Block := f.blocks.lookup l

/-- The declaration of slot `s`. -/
def Func.slotDecl (f : Func) (s : SlotId) : Option SlotDecl := f.slots.find? (·.id == s)

/-- The declaration of dynamic slot `s` (milestone 9). -/
def Func.dynDecl (f : Func) (s : SlotId) : Option DynDecl := IR.dynDecl f.dyns s

/-! ### States -/

/-- An activation of a function of unit `unit`. -/
structure Act where
  unit : Nat
  fn : Func
  /-- The current instance of each slot. -/
  slots : SlotId → Option BlockId
  /-- The slot instances still allocated: the most recently allocated
  scope first, each scope's instances in allocation order, the
  parameters last (as the C semantics' `Cont.scopes`), a variadic
  activation's areas after them (`IR.VaEntry`). -/
  live : List BlockId
  temps : Temps
  /-- A variadic activation's areas and initial offsets (`Lc.Act.va`). -/
  va : Option C.VaFrame := none
  /-- The result objects of the calls of `Inst.callMem` (Quake Q5 PR
  C2-low-2a) since the last `Inst.endFull`, oldest first, as `Lc.Act.tmps`:
  the next `endFull` frees them, or else the activation's return, after
  its slot instances (`Act.retAll`). -/
  tmps : List BlockId := []

def Act.ctx (gs : List Unit) (a : Act) : Ctx := { sym := resolve gs a.unit, slot := a.slots, va := a.va }

/-- Store the result of a call. -/
def Act.setDst (a : Act) : Option ATemp → Val → Act
  | some x, v => { a with temps := a.temps.set x v }
  | none, _ => a

/-- Enter block `blk`, its parameters receiving `vs`. -/
def Act.enter (a : Act) (blk : Block) (vs : List Val) : Act := { a with temps := a.temps.setAll (blk.params.zip vs) }

def setSlot (σ : SlotId → Option BlockId) (s : SlotId) (b : BlockId) : SlotId → Option BlockId :=
  fun s' => if s' = s then some b else σ s'

inductive Frame where
  /-- A caller of the units, suspended at its call: the result goes to
  `dst`, then the rest of its block runs. -/
  | internal (dst : Option ATemp) (body : List Inst) (term : Term) (a : Act)
  /-- An external call to `f` in progress, with its arguments, what has
  happened during it so far (for its contract), its result type, and the
  suspended caller. -/
  | pending (f : String) (args : List AbiVal) (hist : List Event) (ret : Option AbiTy)
      (dst : Option ATemp) (body : List Inst) (term : Term) (a : Act)

inductive State where
  /-- Running the rest of a block: instructions `body`, then `term`. -/
  | run (body : List Inst) (term : Term) (a : Act) (stk : List Frame) (m : Mem)
  /-- The environment has control. -/
  | wait (stk : List Frame) (m : Mem)
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract. -/
  | envWrong
  /-- The process has terminated (`exit`, `abort`). -/
  | halted
  /-- The program has trapped (`Term.trap`). -/
  | trapped
  /-- The units refused (`C.State.refused`): a fault. At a handover, where
  the preparation and the closure of what is handed over have a witness
  at some choice of addresses (`Mem.withAddrs`; for a call, one that
  could be a placement, `Mem.ShapeAddrs`), but the preparation (for
  example a return's `RetPrep`), the closure and the resolution of the
  shared fragments (`RevealShared`, of live and dead pointees alike) do
  not all have one at the memory (`placeRefused`, `retOutRefused`). -/
  | refused

/-- Record an event in the history of the innermost pending external
call, if any, past the frames of internal calls above it (as
`C.recordEv`). -/
def recordEv : List Frame → Event → List Frame
  | .pending f args hist rt dst body term a :: stk, ev => .pending f args (hist ++ [ev]) rt dst body term a :: stk
  | .internal dst body term a :: stk, ev => .internal dst body term a :: recordEv stk ev
  | [], _ => []

/-- The response `ev` is allowed, after the trace `log`, by the
top-level caller's contract when no call is pending, seeing the shared
view of `m`, the view at the last handoff (`C.Mem.lastView`, #699, kept
as in C and `Lc`) and the trace projected by `m`'s masks and erased (as
`Lc.ContractOK`:
the library clauses of the external functions' contracts, which the C
semantics reads at the calling unit's edition, are not checked). -/
def ContractOK (E : EnvSpec) (log : List Event) (m : C.Mem) : List Frame → Event → Prop
  | [], ev => E.topLevel (Event.eraseLog (m.histView log)) m.lastView m.sharedView ev.erase
  | _, _ => True

/-! ### Allocation -/

/-- A new block of `vlaBytes n` bytes (`C.vlaBytes`: one byte for a
request of none) at alignment 16, indeterminate, with no volatile bytes
beyond its declared type's, of kind `kind` and declared type `ty`, and
its identifier: the allocation of `Step.alloca` (`allocaAlign`, a
writable object, with no declared type, `ty`'s default `untyped`) and of
C's `vlaAllocV` (at `vlaAlign`'s 16, `object true` as there, with the
declared type `vlaTy` instantiates; a dynamic slot's allocation passes
`DynDecl.type` instantiated by `dynSnap`, ruling Q-D, which is that
type where the tables and unit are the C unit's and the dimensions the
saved bound of every traversed hole, `DynDecl`).
Milestone 9 (docs/design/VLA.md sections 4.1 and 4.2), shared by `Lc`
and `Cfg`. -/
def _root_.VerifiedCC.IR.allocDyn (m : Mem) (n : Int) (kind : C.BlockKind) (ty : C.DeclTy := .untyped) : Mem × BlockId :=
  m.alloc (C.vlaBytes n) DynDecl.align ty kind .unit false

/-- `allocDyn` for `alloca` is exactly C's `Step.alloca` allocation. -/
theorem _root_.VerifiedCC.IR.allocDyn_alloca (m : Mem) (n : Int) :
    IR.allocDyn m n (.object true) = m.alloc (C.vlaBytes n) C.allocaAlign .untyped (.object true) .unit false := rfl

/-- `allocDyn` for a variable length array is C's `vlaAllocV`
allocation, for its alignment (`vlaAlign`) of 16 and no volatile bytes
beyond its type's, declared type included: a dynamic slot's allocation
installs the template's instance (`dynSnap`) with its function's tables
(`ObjTables.declTy`), so where the instance is C's `vlaTy` of the
declaration (`ht`: the tables and unit the C unit's, the dimensions the
saved bound of every hole `dynInstLens` traverses, `DynDecl`; C's
`VlaSizeOk` alone fixes only the size-relevant bounds) and C's
alignment is V10's 16 (`h`; an `_Alignas(32)` array's is 32), the two
blocks are equal, `Block.ty` included (ruling Q-D). -/
theorem _root_.VerifiedCC.IR.allocDyn_vla (m : Mem) (n : Int) (al : Nat) (h : C.vlaAlign al = 16) (w : Bool)
    {tb : ObjTables} {u : Nat} {t : LeanCFrontend.Ast.QualType} {ty : C.DeclTy} (ht : tb.declTy u t = ty) :
    IR.allocDyn m n (.object w) (tb.declTy u t) = m.alloc (C.vlaBytes n) (C.vlaAlign al) ty (.object w) .unit false := by
  rw [h, ← ht]; rfl

/-- The evaluated dimensions of a dynamic allocation: each operand's
integer value under `ev`, or none if one is not an integer. -/
def _root_.VerifiedCC.IR.evalDims {E : Type} (ev : E → Option Val) : List E → Option (List Int)
  | [] => some []
  | e :: es =>
    match ev e, evalDims ev es with
    | some (.int v), some vs => some (v :: vs)
    | _, _ => none

/-- `evalDims` of mapped operands, where each mapped operand evaluates
as the original. -/
theorem _root_.VerifiedCC.IR.evalDims_map {E E' : Type} {ev : E → Option Val} {ev' : E' → Option Val}
    {f : E → E'} : ∀ {dims : List E}, (∀ e ∈ dims, ev' (f e) = ev e) → evalDims ev' (dims.map f) = evalDims ev dims
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, evalDims, h e (List.mem_cons_self ..),
      evalDims_map (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `evalDims` under two evaluations that agree on the operands. -/
theorem _root_.VerifiedCC.IR.evalDims_congr {E : Type} {ev ev' : E → Option Val} {dims : List E}
    (h : ∀ e ∈ dims, ev' e = ev e) : evalDims ev' dims = evalDims ev dims := by
  simpa using evalDims_map (f := id) h

/-- `evalDims` fails where an operand evaluates to nothing. -/
theorem _root_.VerifiedCC.IR.evalDims_none {E : Type} {ev : E → Option Val} :
    ∀ {dims : List E} {e : E}, e ∈ dims → ev e = none → evalDims ev dims = none
  | x :: es, e, he, hn => by
    rcases List.mem_cons.1 he with rfl | he
    · simp only [evalDims, hn]
    · simp only [evalDims, evalDims_none he hn]; split <;> simp_all

/-- Allocate new instances of the slots `ss` of `f`, in order (as
`C.AllocLocals`, `object true` with the slot's declared type):
indeterminate contents, and some placement must hold
the memory with each new object (otherwise undefined, the C semantics'
explicit restriction "object too large to place"). -/
inductive AllocSlots (f : Func) (u : Nat) : (SlotId → Option BlockId) → Mem → List SlotId →
    (SlotId → Option BlockId) → Mem → List BlockId → Prop
  | nil {σ m} : AllocSlots f u σ m [] σ m []
  | cons {σ m s ss d σ' m' bs} : f.slotDecl s = some d →
      (∃ pl, Mem.Consistent (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).1 pl) →
      AllocSlots f u (setSlot σ s (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).2) (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).1 ss σ' m' bs →
      AllocSlots f u σ m (s :: ss) σ' m' ((m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit d.regLike).2 :: bs)

/-- Allocate the parameter slots of `f` and initialise them with the arguments
(as `C.BindParams`, C11 6.9.1p10). -/
inductive BindParams (f : Func) (u : Nat) : (SlotId → Option BlockId) → Mem → List (SlotId × Sty) → List Val →
    (SlotId → Option BlockId) → Mem → List BlockId → Prop
  | nil {σ m} : BindParams f u σ m [] [] σ m []
  | cons {σ m s t ps v vs d m₂ σ' m' bs} : f.slotDecl s = some d →
      (∃ pl, Mem.Consistent (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).1 pl) →
      (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).1.Initialise (chunkOf t) d.align (.blk (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2 0 .whole) v
        (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2 0 m₂ →
      BindParams f u (setSlot σ s (m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2) m₂ ps vs σ' m' bs →
      BindParams f u σ m ((s, t) :: ps) (v :: vs) σ' m' ((m.alloc d.size d.align (f.tables.declTy u d.type) (.object true) .unit false).2 :: bs)

/-- A fresh activation of `fn` of unit `u`, its parameters bound: the
slot parameters' instances `σ` and `bs`, and the temp entry parameter
holding the first of the arguments `vs` (`Temps.start`). -/
def Act.start (u : Nat) (fn : Func) (σ : SlotId → Option BlockId) (bs : List BlockId) (vs : List Val) : Act :=
  { unit := u, fn, slots := σ, live := bs, temps := Temps.start fn.resParam vs }

section Semantics

variable (R : InstrSem) (gs : List Unit) (E : EnvSpec)

/-- A call `dst := f(args)` with signature `sig` from activation `a`
(whose block continues with `body` and `term`): into a function of the
units, or out to the environment (as `C.CallStep`). -/
inductive CallStep (log : List Event) (a : Act) (dst : Option ATemp) (f : Callee) (sig : Sig) (args : List AExpr)
    (body : List Inst) (term : Term) (stk : List Frame) (m : Mem) : Option Event → State → Prop
  /-- A call to a function defined by one of the units (C11
  6.5.2.2p4–10): its signature must be the call's (6.5.2.2p9; the slice
  asks for identical types), no argument indeterminate (the C
  semantics' explicit restriction), the first argument initialising the
  temp entry parameter (`Func.resParam`, `Act.start`), if the callee has
  one, and the slot parameters allocated and assigned the arguments
  after it (`Func.slotArgs`); the callee starts at its entry block. -/
  | internal {p vs b blk u sym fn σ m' bs eb va bva m''} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      funcIn gs u sym = some fn → SigFits fn.va fn.sig sig → (∀ v ∈ vs, ¬ v.Indet) →
      BindParams fn u (fun _ => none) m fn.params (namedArgs fn.va fn.params.length (fn.slotArgs vs)) σ m' bs →
      VaEntry LeanCFrontend.Target.x86_64_linux a.unit fn.va sig.vaTys ((fn.slotArgs vs).drop fn.params.length) m' bs va bva m'' →
      fn.block fn.entry = some eb →
      CallStep log a dst f sig args body term stk m none
        (.run eb.body eb.term { Act.start u fn σ bva vs with va } (.internal dst body term a :: stk) m'')
  /-- A call to a function of the environment: the arguments become ABI
  values at their types (exposing the blocks of pointers), everything
  reachable from them is shared, and the environment has control. As in
  `Lc`, the contract's precondition is not checked, and the environment's
  definition of `sym` (`C.ExtCallOK`, `Mem.extCalls`) is neither checked
  nor recorded; the call's signature agrees with every declaration of
  `sym` (`Lc.ExtSigOK`: equal, or, for a variadic declaration, it starts
  with the declaration's parameters and has its result). -/
  | external {p vs b blk sym m₁ abis m₂ m₃ w} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      Lc.ExtSigOK (gs.map (·.decls)) sym sig →
      ToAbiList m ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      CallStep log a dst f sig args body term stk m (some (.extCall sym abis w))
        (.wait (.pending sym abis [] sig.abiRet dst body term a :: stk) m₃.pushView)
  /-- The refusal for want of a placement: the callee is an external
  function with an agreeing signature, the preparation's placement-free
  shape (at `m` with some addresses chosen that could be a placement,
  `Mem.withAddrs`, `Mem.ShapeAddrs`) holds, the preparation at `m` does
  not; the IR consults no contract. The C call it matches is refused
  (`C.CallStep.placeRefused`) where the contract's precondition holds at
  some completion (`C.ExtPreSome`) and undefined
  (`C.Step.callPreCompUB`) where it holds at none. -/
  | placeRefused {p vs b blk sym f' m₁ abis m₂} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      Lc.ExtSigOK (gs.map (·.decls)) sym sig →
      m.ShapeAddrs f' →
      ToAbiList (m.withAddrs f') ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ →
      (¬ ∃ m₁ abis m₂ m₃, ToAbiList m ((args.map (·.1)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
        m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃) →
      CallStep log a dst f sig args body term stk m none .refused

/-- The ABI type the environment's result for an `Inst.callMem` call is
read at: INTEGER bits of 64 (psABI §3.2.3), read as an integer, which
changes no memory; the caller discards them and reads the result from
its object (as `Lc.memRetTy`). -/
def memRetTy : AbiTy := ⟨.int .b64 false, false⟩

/-- The activation of the caller of an `Inst.callMem` call whose result
object is the block `bt`: `dst` holds its address, and the activation
keeps it until the next `Inst.endFull` or its return (`Act.tmps`). -/
def Act.withRes (a : Act) (dst : Temp .ptr) (bt : BlockId) : Act :=
  { a with temps := a.temps.set ⟨.ptr, dst⟩ (.ptr (.blk bt 0 .whole)), tmps := a.tmps ++ [bt] }

/-- A call `f(args)` whose result is returned in memory (`Inst.callMem`;
Quake Q5 PR C2-low-2a), from activation `a` whose block continues with
`body` and `term`. As `CallStep`, but the call allocates the result
object, `n` bytes at `al` of no declared type (`.untyped`), after the
callee and the arguments, and passes its address first. -/
inductive CallMemStep (log : List Event) (a : Act) (dst : Temp .ptr) (f : Callee) (sig : Sig) (n al : Nat)
    (args : List AExpr) (body : List Inst) (term : Term) (stk : List Frame) (m : Mem) : Option Event → State → Prop
  /-- A call of a function defined by one of the units: the result
  object is allocated in a memory that has a placement
  (`Mem.Consistent`; otherwise no step applies and the call is
  `Step.callMemUB`), then the callee is entered with the object's
  address passed first and the arguments after it, bound by `Act.start`
  (the address goes to the temp entry parameter `Func.resParam` when the
  callee has one; `Func.slotArgs`). The callee is not variadic and has
  the call's signature; its return value, if any, is discarded. -/
  | internal {p vs b blk u sym fn m₀ bt σ m' bs eb} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function (some u) sym →
      funcIn gs u sym = some fn → fn.va = none → fn.sig = sig → (∀ v ∈ vs, ¬ v.Indet) →
      m.alloc n al .untyped (.object true) .unit false = (m₀, bt) → (∃ pl, Mem.Consistent m₀ pl) →
      BindParams fn u (fun _ => none) m₀ fn.params (fn.slotArgs (.ptr (.blk bt 0 .whole) :: vs)) σ m' bs →
      fn.block fn.entry = some eb →
      CallMemStep log a dst f sig n al args body term stk m none
        (.run eb.body eb.term (Act.start u fn σ bs (.ptr (.blk bt 0 .whole) :: vs))
          (.internal none body term (a.withRes dst bt) :: stk) m')
  /-- A call of a function of the environment: the arguments are prepared
  as `CallStep.external` prepares them, then the result object is
  allocated, placed (`Mem.Reveal`) and shared, never exposed, and its
  address passed first as INTEGER bits. -/
  | external {p vs b blk sym m₁ abis m₂ m₃ m₃' bt m₄ a₀ blkT w} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      Lc.ExtSigOK (gs.map (·.decls)) sym sig →
      ToAbiList m ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      m₃'.Reveal bt m₄ a₀ → m₄.blocks bt = some blkT →
      CallMemStep log a dst f sig n al args body term stk m (some (.extCall sym (.mk 64 (BitVec.ofNat 64 a₀) :: abis) w))
        (.wait (.pending sym (.mk 64 (BitVec.ofNat 64 a₀) :: abis) [] (some memRetTy) none body term (a.withRes dst bt) :: stk)
          (m₄.update bt { blkT with shared := true }).pushView)
  /-- The refusal for want of a placement of the arguments, as
  `CallStep.placeRefused`. -/
  | placeRefused {p vs b blk sym f' m₁ abis m₂} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      Lc.ExtSigOK (gs.map (·.decls)) sym sig →
      m.ShapeAddrs f' →
      ToAbiList (m.withAddrs f') ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ →
      (¬ ∃ m₁ abis m₂ m₃, ToAbiList m ((args.map (·.1)).zip vs) m₁ abis ∧ abis.length = vs.length ∧
        m₁.ExposeClosure vs m₂ ∧ m₂.RevealShared m₃) →
      CallMemStep log a dst f sig n al args body term stk m none .refused
  /-- The refusal for want of a placement of the result object: the
  arguments are prepared, and no `Mem.Reveal` gives the fresh object an
  address. -/
  | placeMemRefused {p vs b blk sym m₁ abis m₂ m₃ m₃' bt} : calleeVal R (a.ctx gs) a.temps f = some (.ptr p) →
      evalList R (a.ctx gs) a.temps args = some vs →
      (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      Lc.ExtSigOK (gs.map (·.decls)) sym sig →
      ToAbiList m ((args.map (·.1)).zip vs) m₁ abis → abis.length = vs.length →
      m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      (¬ ∃ m₄ a₀, m₃'.Reveal bt m₄ a₀) →
      CallMemStep log a dst f sig n al args body term stk m none .refused

/-- The function at address `fa` the environment may call: a live
function block of the units revealed at `fa`, shared with the
environment, of a function that is not variadic (as `C.CallInTarget`). -/
def CallInTarget (m : Mem) (fa : Nat) (u : Nat) (fn : Func) : Prop :=
  ∃ b blk f, m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.addr = some fa ∧
    blk.kind = .function (some u) f ∧ funcIn gs u f = some fn ∧ fn.va = none

theorem CallInTarget.va {m : Mem} {fa u : Nat} {fn : Func} (h : CallInTarget gs m fa u fn) : fn.va = none :=
  let ⟨_, _, _, _, _, _, _, _, _, h⟩ := h; h

/-- The shape rule for a return (`C.RetShape`): with a pending call, its
result type's (`RetFits`); with none, any result but an `unread` one. -/
def RetShape : List Frame → Option AbiVal → Prop
  | _, some (.unread ..) => False
  | .pending _ _ _ rt _ _ _ _ :: _, r => RetFits (rt.map (·.ty)) r
  | _, _ => True

/-- The shape rule for a call in (`C.CallInShape`): where no function may
be called, any arguments; at a function, its parameters' shapes. -/
def CallInShape (m : Mem) (fa : Nat) (args : List AbiVal) : Prop :=
  (¬ ∃ u fn, CallInTarget gs m fa u fn) ∨
    ∃ u fn, CallInTarget gs m fa u fn ∧ ArgsFit fn.paramTys args

/-- The environment broke its contract with event `ev`, after the trace
`log` (as `C.EnvViolation`). A response without the shapes of the
pending call's result or the callee's parameters is none
(`RetShape`, `CallInShape`). An `envStep` needs a pending call. -/
def EnvViolation (log : List Event) (stk : List Frame) (m : Mem) : Event → Prop
  | .extRet r ops => RetShape stk r ∧ (m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ((∀ f args hist rt dst body term a stk', stk ≠ .pending f args hist rt dst body term a :: stk') ∨
        ¬ ContractOK E log m stk (.extRet r ops) ∨
        (∃ f args hist rt dst body term a stk', stk = .pending f args hist rt dst body term a :: stk' ∧
          ¬ ∃ m₂ v, OfAbiRet m₁ rt r m₂ v) ∨
        RetBreach log m₁))
  | .callIn f args ops lo w => (CallInShape gs m f args ∧ m.EnvBadOps (E.area log) ops) ∨
      ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ CallInShape gs m₁ f args ∧
        (¬ ContractOK E log m₁ stk (.callIn f args ops lo w) ∨ (¬ ∃ u fn, CallInTarget gs m₁ f u fn) ∨
          (∃ u fn, CallInTarget gs m₁ f u fn ∧ ¬ ∃ m₂ vs, OfAbiList m₁ fn.abiParams args m₂ vs) ∨
          m₁.EnvMeets lo w)
  | ev@(.exit _ ops) | ev@(.abort ops) => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ¬ ContractOK E log m stk ev
  | .envStep ops => m.EnvBadOps (E.area log) ops ∨ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      ((∀ f args hist rt dst body term a stk', stk ≠ .pending f args hist rt dst body term a :: stk') ∨
        ¬ ContractOK E log m stk (.envStep ops))
  | _ => False

/-- The value a `ret` returns: `none` returns no value (`.void`), also
from a non-`void` function, as falling off the end of a C function does
(C11 6.9.1p12, the C semantics' `nullStop`): only a use of it by the
caller is undefined. -/
def retVal (a : Act) : Option AExpr → Option Val
  | none => some .void
  | some e => R.eval (a.ctx gs) a.temps e.2

/-- Remove one occurrence of each of `bs` from `l`, in order. An
activation's live list holds each instance once (allocation is fresh),
so this removes exactly the instances `bs`. -/
def eraseEach (l : List BlockId) : List BlockId → List BlockId
  | [] => l
  | b :: bs => eraseEach (l.erase b) bs

/-- The live instances of slots `ss`. -/
def Act.instances (a : Act) (ss : List SlotId) : List BlockId := (ss.filterMap a.slots).filter (· ∈ a.live)

/-- The instances a return with `first` frees, in order (milestone 9,
docs/design/VLA.md section 4.2): the live instances of `first`, then
the rest of the live list in its order. With `first = []` it is the live
list (`Act.retFrees_nil`). -/
def Act.retFrees (a : Act) (first : List SlotId) : List BlockId :=
  a.instances first ++ eraseEach a.live (a.instances first)

@[simp] theorem Act.retFrees_nil (a : Act) : a.retFrees [] = a.live := rfl

/-- The blocks a return with `first` frees, in order: the live blocks in
`Act.retFrees` order, then the result objects of `Inst.callMem` that no
`Inst.endFull` freed (`Act.tmps`), as `Lc`'s returns free the scopes'
blocks, then `Lc.Act.tmps`. -/
def Act.retAll (a : Act) (first : List SlotId) : List BlockId :=
  a.retFrees first ++ a.tmps

/-- With no result object (`Act.tmps` empty), a return frees the live
blocks in `Act.retFrees` order alone. -/
theorem Act.retAll_of_tmps {a : Act} (h : a.tmps = []) (first : List SlotId) :
    a.retAll first = a.retFrees first := by
  simp [Act.retAll, h]

/-- Take edge `e` from activation `a`: the target block, and the
activation entering it. -/
def Take (a : Act) (e : Edge) (blk : Block) (a' : Act) : Prop :=
  a.fn.block e.target = some blk ∧ ∃ vs, evalList R (a.ctx gs) a.temps e.args = some vs ∧
    blk.params.length = vs.length ∧ a' = a.enter blk vs

variable (log : List Event)

/-- The step relation, after the trace `log` of the execution so far
(which the contracts see, as in `C.Step`). -/
inductive Step : State → Option Event → State → Prop
  -- Instructions.
  /-- An instruction other than a call or a volatile access, by the shared
  rules. -/
  | op {i body term a stk m ρ' m'} : isCall i = false → isVol i = false → R.exec (a.ctx gs) a.temps m i ρ' m' →
      Step (.run (.op i :: body) term a stk m) none (.run body term { a with temps := ρ' } stk m')
  /-- An instruction with no step is undefined (the rules give a step to
  every defined case). -/
  | opUB {i body term a stk m} : isCall i = false → isVol i = false → (¬ ∃ ρ' m', R.exec (a.ctx gs) a.temps m i ρ' m') →
      (¬ ∃ ev ρ' m', AtomVolEv i ev ∧ R.avexec (a.ctx gs) a.temps m i ev ρ' m') →
      Step (.run (.op i :: body) term a stk m) none .wrong
  /-- A `va_arg` with no step once some addresses not yet revealed are
  fixed (`C.Mem.RevealMore`) is undefined (`Lc.Step.vaArgPlacedUB`, the
  C semantics' `RedUB.placed`): the placement is the implementation's
  choice, so the read must be defined for every placement. -/
  | vaArgPlacedUB {i body term a stk m m₁} : i.isVaArg = true → C.Mem.RevealMore m m₁ →
      (¬ ∃ ρ' m', R.exec (a.ctx gs) a.temps m₁ i ρ' m') →
      Step (.run (.op i :: body) term a stk m) none .wrong
  /-- A volatile access, by the shared rules, with its event, appended to
  the innermost pending external call's history (`recordEv`), to mirror
  `C.Step.vol`. -/
  | vol {i body term a stk m ev ρ' m'} : isVol i = true → VolEv i ev → R.vexec (a.ctx gs) a.temps m i ev ρ' m' →
      Step (.run (.op i :: body) term a stk m) (some ev) (.run body term { a with temps := ρ' } (recordEv stk ev) m')
  /-- An atomic access that hits a volatile bit (docs/design/ATOMICS.md,
  A5-1c-ii; `C.Step.atomicVol` with `C.AtomicVolStep.hitLoad` and the
  other `hit` rules), with its event, recorded as `vol`'s. -/
  | atomVol {i body term a stk m ev ρ' m'} : i.isAtomic = true → AtomVolEv i ev →
      R.avexec (a.ctx gs) a.temps m i ev ρ' m' →
      Step (.run (.op i :: body) term a stk m) (some ev) (.run body term { a with temps := ρ' } (recordEv stk ev) m')
  /-- A volatile access with no step is undefined. -/
  | volUB {i body term a stk m} : isVol i = true → (¬ ∃ ev ρ' m', VolEv i ev ∧ R.vexec (a.ctx gs) a.temps m i ev ρ' m') →
      Step (.run (.op i :: body) term a stk m) none .wrong
  | call {dst f sig args body term a stk m l s} : CallStep R gs log a dst f sig args body term stk m l s →
      Step (.run (.op (.call dst f sig args) :: body) term a stk m) l s
  /-- A call that cannot be made is undefined: an operand does not
  evaluate, the callee is not a live function (C11 6.5.2.2p1, 6.3.2.3p8),
  its signature differs (6.5.2.2p9), an argument is indeterminate
  (explicit restriction), or the parameters cannot be placed (explicit
  restriction). -/
  | callUB {dst f sig args body term a stk m} : (¬ ∃ l s, CallStep R gs log a dst f sig args body term stk m l s) →
      Step (.run (.op (.call dst f sig args) :: body) term a stk m) none .wrong
  /-- A call whose result is returned in memory (`CallMemStep`; Quake Q5
  PR C2-low-2a). -/
  | callMem {dst f sig n al args body term a stk m l s} :
      CallMemStep R gs log a dst f sig n al args body term stk m l s →
      Step (.run (.callMem dst f sig n al args :: body) term a stk m) l s
  /-- A call whose result is returned in memory that cannot be made is
  undefined, as `callUB`. -/
  | callMemUB {dst f sig n al args body term a stk m} :
      (¬ ∃ l s, CallMemStep R gs log a dst f sig n al args body term stk m l s) →
      Step (.run (.callMem dst f sig n al args :: body) term a stk m) none .wrong
  /-- The end of a full expression: the result objects of the
  `callMem`s since the last `endFull` (`Act.tmps`) die, oldest first, as
  `Lc.Step.endFull`. -/
  | endFull {body term a stk m} : Step (.run (.endFull :: body) term a stk m) none
      (.run body term { a with tmps := [] } stk (m.freeAll a.tmps))
  /-- New instances of a scope's slots (C11 6.2.4p6). -/
  | alloc {ss body term a stk m σ m' bs} : AllocSlots a.fn a.unit a.slots m ss σ m' bs →
      Step (.run (.alloc ss :: body) term a stk m) none
        (.run body term { a with slots := σ, live := bs ++ a.live } stk m')
  /-- Slots that cannot be placed (explicit restriction). -/
  | allocUB {ss body term a stk m} : (∀ s ∈ ss, (a.fn.slotDecl s).isSome) →
      (¬ ∃ σ m' bs, AllocSlots a.fn a.unit a.slots m ss σ m' bs) → Step (.run (.alloc ss :: body) term a stk m) none .wrong
  /-- The end of the lifetimes of the live instances of `ss` (C11
  6.2.4p2), static or dynamic; each leaves the live list once
  (`eraseEach`). -/
  | free {ss body term a stk m} : Step (.run (.free ss :: body) term a stk m) none
      (.run body term { a with live := eraseEach a.live (a.instances ss) } stk (m.freeAll (a.instances ss)))
  /-- A new instance of the dynamic slot `s`, of the size `n` evaluates
  to (`allocDyn`, as C's `vlaAllocV`), the slot's current instance, at
  the front of the live list (milestone 9, docs/design/VLA.md section
  4.2). -/
  | dynAlloc {s n dims body term a stk m sz d ds t} : R.eval (a.ctx gs) a.temps n = some (.int sz) →
      a.fn.dynDecl s = some d → evalDims (R.eval (a.ctx gs) a.temps) dims = some ds →
      dynSnap a.fn.tables d.type ds sz = some t →
      (∃ pl, Mem.Consistent (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1 pl) →
      Step (.run (.dynAlloc s n dims :: body) term a stk m) none
        (.run body term
          { a with slots := setSlot a.slots s (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2,
                   live := (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).2 :: a.live }
          stk (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1)
  /-- A dynamic allocation of a declared slot is undefined where its size
  or a dimension evaluates to no value (`none`) or to one that is not an
  integer (an indeterminate `.undef`, say), where its dimensions do not
  instantiate the template to a type of exactly that size (`dynSnap`),
  or where no placement can hold its block. This is the IR's own check:
  C's `vlaAllocUB` asks `VlaSizeKnown`, so where C's exact size is
  unknown its allocation is stuck, not undefined. An undeclared slot
  (`Func.dynDecl` none) has neither this step nor `dynAlloc`: it is
  stuck, whatever the size. -/
  | dynAllocUB {s n dims body term a stk m d} : a.fn.dynDecl s = some d →
      (¬ ∃ sz ds t, R.eval (a.ctx gs) a.temps n = some (.int sz) ∧
        evalDims (R.eval (a.ctx gs) a.temps) dims = some ds ∧ dynSnap a.fn.tables d.type ds sz = some t ∧
        ∃ pl, Mem.Consistent (allocDyn m sz (.object true) (a.fn.tables.declTy a.unit t)).1 pl) →
      Step (.run (.dynAlloc s n dims :: body) term a stk m) none .wrong
  /-- `x := __builtin_alloca(n)` (as C's `Step.alloca`): a new writable
  block of the size `n` evaluates to, its pointer in `x`, appended at the
  end of the live list (as `Cont.addBase` puts it in C): no `free` names
  it, so it dies when the activation returns (`Act.retFrees`): the
  instances of a nonempty `first` die first, then the rest of the live
  list in order, so the `alloca` blocks die after every `alloc` and
  `dynAlloc` instance still live, the older before the newer. -/
  | alloca {x n body term a stk m sz} : R.eval (a.ctx gs) a.temps n = some (.int sz) →
      (∃ pl, Mem.Consistent (allocDyn m sz (.object true)).1 pl) →
      Step (.run (.alloca x n :: body) term a stk m) none
        (.run body term
          { a with temps := a.temps.set ⟨_, x⟩ (.ptr (.blk (allocDyn m sz (.object true)).2 0 .whole)), live := a.live ++ [(allocDyn m sz (.object true)).2] }
          stk (allocDyn m sz (.object true)).1)
  /-- An `alloca` whose size is not an integer, or whose block no
  placement can hold, is undefined (as C's `allocaUB`). -/
  | allocaUB {x n body term a stk m} :
      (¬ ∃ sz, R.eval (a.ctx gs) a.temps n = some (.int sz) ∧ ∃ pl, Mem.Consistent (allocDyn m sz (.object true)).1 pl) →
      Step (.run (.alloca x n :: body) term a stk m) none .wrong
  -- Terminators.
  | jump {e a stk m blk a'} : Take R gs a e blk a' →
      Step (.run [] (.jump e) a stk m) none (.run blk.body blk.term a' stk m)
  /-- Branch on the truth value of an integer (C11 6.8.4.1p2: whether it
  compares unequal to 0). -/
  | branch {w s} {c : Expr (.int w s)} {t f a stk m v b blk a'} : R.eval (a.ctx gs) a.temps c = some v →
      C.truth m v = some b → Take R gs a (if b then t else f) blk a' →
      Step (.run [] (.branch c t f) a stk m) none (.run blk.body blk.term a' stk m)
  /-- A condition that does not evaluate, or is indeterminate, is
  undefined (C11 6.2.4p2, 6.8.4.1). -/
  | branchUB {w s} {c : Expr (.int w s)} {t f a stk m} :
      (∀ v, R.eval (a.ctx gs) a.temps c = some v → C.truth m v = none) →
      Step (.run [] (.branch c t f) a stk m) none .wrong
  /-- An edge argument that does not evaluate is undefined. -/
  | edgeUB {e a stk m} : evalList R (a.ctx gs) a.temps e.args = none → Step (.run [] (.jump e) a stk m) none .wrong
  | branchEdgeUB {w s} {c : Expr (.int w s)} {t f a stk m v b} : R.eval (a.ctx gs) a.temps c = some v →
      C.truth m v = some b → evalList R (a.ctx gs) a.temps (if b then t else f).args = none →
      Step (.run [] (.branch c t f) a stk m) none .wrong
  -- Returns.
  /-- Returning into a caller of the units: the activation's live blocks
  die in `Act.retFrees` order (the instances of `first` first), then its
  result objects no `endFull` freed (`Act.retAll`), and the value goes
  to the caller's destination. -/
  | retInternal {r first a dst body term a' stk m v} : retVal R gs a r = some v → ¬ v.Indet →
      Step (.run [] (.ret r first) a (.internal dst body term a' :: stk) m) none
        (.run body term (a'.setDst dst v) stk (m.freeAll (a.retAll first)))
  /-- Returning an indeterminate value into the units is undefined
  (explicit restriction, as in the C semantics). -/
  | retIndetUB {r first a dst body term a' stk m v} : retVal R gs a r = some v → v.Indet →
      Step (.run [] (.ret r first) a (.internal dst body term a' :: stk) m) none .wrong
  /-- Returning to the environment: while the activation's objects are
  alive, the return is prepared (`RetPrep`: a result returned in memory
  has its stored fragments exposed, `RetExpose`, then the value becomes
  an ABI value), then they die, and what the environment can reach is
  shared; the event carries the memory at the
  return (`C.Mem.SnapOK`, as in the C semantics). The instances die in
  `Act.retFrees`'s order, then the result objects (`Act.retAll`). -/
  | retOut {r first a stk m v m₁ x m₃ m₄ s} : (∀ dst body term a' stk', stk ≠ .internal dst body term a' :: stk') →
      retVal R gs a r = some v → RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ x → (m₁.freeAll (a.retAll first)).ExposeClosure [v] m₃ →
      m₃.RevealShared m₄ → m₄.SnapOK s →
      Step (.run [] (.ret r first) a stk m) (some (.retOut x s)) (.wait (recordEv stk (.retOut x (C.Snapshot.restrict s m₄.sharedMask))) m₄.recordRet)
  /-- `C.Step.retOutRefused`: the preparation and the closure hold with
  some addresses chosen (`Mem.withAddrs`), but the preparation, the
  closure and the resolution of the shared bytes do not at `m`. -/
  | retOutRefused {r first a stk m v f m₁ x m₃} : (∀ dst body term a' stk', stk ≠ .internal dst body term a' :: stk') →
      retVal R gs a r = some v → RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ x →
      (m₁.freeAll (a.retAll first)).ExposeClosure [v] m₃ →
      (¬ ∃ m₁ x m₃ m₄, RetPrep a.fn.resBytes a.fn.sig.ret m v m₁ x ∧ (m₁.freeAll (a.retAll first)).ExposeClosure [v] m₃ ∧
        m₃.RevealShared m₄) → Step (.run [] (.ret r first) a stk m) none .refused
  /-- Returning a value with no preparation to the environment at any
  choice of addresses (`Mem.withAddrs`; an indeterminate value, for
  instance, a pointer whose offset its block cannot hold, or a result in
  memory holding a fragment that cannot be exposed) is undefined
  (explicit restriction). -/
  | retOutUB {r first a stk m v} : (∀ dst body term a' stk', stk ≠ .internal dst body term a' :: stk') →
      retVal R gs a r = some v → (¬ ∃ f m₁ x, RetPrep a.fn.resBytes a.fn.sig.ret (m.withAddrs f) v m₁ x) →
      Step (.run [] (.ret r first) a stk m) none .wrong
  /-- A return value that does not evaluate is undefined. -/
  | retUB {r first a stk m} : retVal R gs a r = none → Step (.run [] (.ret r first) a stk m) none .wrong
  /-- A trap (`Lc.Step.trap`). -/
  | trap {a stk m} : Step (.run [] .trap a stk m) none .trapped
  -- The environment.
  /-- The innermost external call returns, after the environment's
  operations. -/
  | extRet {f args hist rt dst body term a stk m r ops m₁ m₂ v} :
      m.EnvOps (E.area log) ops m₁ → OfAbiRet m₁ rt r m₂ v → ¬ RetBreach log m₁ →
      Step (.wait (.pending f args hist rt dst body term a :: stk) m) (some (.extRet r ops))
        (.run body term (a.setDst dst v) stk m₂.popView)
  /-- The environment calls a function shared with it, at the top level
  or as a callback during an external call. -/
  | callIn {stk m f args ops lo w u fn m₁ m₂ vs σ m₃ bs eb} : ContractOK E log m₁ stk (.callIn f args ops lo w) →
      CallInTarget gs m₁ f u fn → m.EnvOps (E.area log) ops m₁ → OfAbiList m₁ fn.abiParams args m₂ vs →
      BindParams fn u (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ m₃ bs → fn.block fn.entry = some eb → ¬ m₁.EnvMeets lo w →
      Step (.wait stk m) (some (.callIn f args ops lo w))
        (.run eb.body eb.term (Act.start u fn σ bs vs) (recordEv stk (.callIn f args ops lo w)) m₃)
  /-- A callback whose parameters cannot be placed (explicit restriction). -/
  | callInUB {stk m f args ops lo w u fn m₁ m₂ vs} : ContractOK E log m₁ stk (.callIn f args ops lo w) →
      CallInTarget gs m₁ f u fn → m.EnvOps (E.area log) ops m₁ → OfAbiList m₁ fn.abiParams args m₂ vs →
      (¬ ∃ σ m₃ bs, BindParams fn u (fun _ => none) m₂ fn.params (fn.slotArgs vs) σ m₃ bs) → ¬ m₁.EnvMeets lo w →
      Step (.wait stk m) (some (.callIn f args ops lo w)) .wrong
  /-- The environment terminates the process, after its operations (as
  the top-level caller's contract allows, when no call is pending). -/
  | exit {stk m s ops m₁} : ContractOK E log m stk (.exit s ops) → m.EnvOps (E.area log) ops m₁ →
      Step (.wait stk m) (some (.exit s ops)) .halted
  | abort {stk m ops m₁} : ContractOK E log m stk (.abort ops) → m.EnvOps (E.area log) ops m₁ →
      Step (.wait stk m) (some (.abort ops)) .halted
  /-- During an external call, the environment may compute without
  interacting, for a while or for ever, whatever the call's contract says
  (as `C.Step.envIdle`). -/
  | envIdle {f args hist rt dst body term a stk m} :
      Step (.wait (.pending f args hist rt dst body term a :: stk) m) none
        (.wait (.pending f args hist rt dst body term a :: stk) m)
  /-- During an external call, the environment makes operations and keeps
  control; the call stays pending (as `C.Step.envStep`). -/
  | envStep {f args hist rt dst body term a stk m ops m₁} :
      m.EnvOps (E.area log) ops m₁ →
      Step (.wait (.pending f args hist rt dst body term a :: stk) m) (some (.envStep ops))
        (.wait (.pending f args (hist ++ [.envStep ops]) rt dst body term a :: stk) m₁)
  /-- The environment broke its contract. -/
  | envBad {stk m ev} : EnvViolation gs E log stk m ev → Step (.wait stk m) (some ev) .envWrong

end Semantics

/-- The open semantics of the units `gs` over block memory, for
instruction rules `R`, in an environment specified by `E` (as
`C.openLTS`): a state and the trace so far, which the contracts see,
each step extending the trace with its event. -/
def ltsWith (R : InstrSem) (gs : List Unit) (E : EnvSpec) : LTS (State × List Event) Event where
  step := fun c l c' => Step R gs E c.2 c.1 l c'.1 ∧ c'.2 = c.2 ++ l.toList
  final := fun c => match c.1 with | .wait [] _ => True | .halted => True | _ => False
  ub := fun c => match c.1 with | .wrong => True | _ => False
  envBad := fun c => match c.1 with | .envWrong => True | _ => False
  trap := fun c => match c.1 with | .trapped => True | _ => False
  fault := fun c => match c.1 with | .refused => True | _ => False

end VerifiedCC.IR.Cfg
