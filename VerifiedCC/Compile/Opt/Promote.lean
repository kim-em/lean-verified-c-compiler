/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr.Sem
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.Sem

/-!
# Slot promotion: which slots may be kept in temporaries (M3-b)

docs/design/OPT.md, section 3.3 (M3). The checker of slot promotion,
which no pass uses yet (M3-c will): `promotable f s` holds of a slot
`s` of `f` that the pass may keep in a temporary, every load of it
becoming a read of the temporary and every store a write of it.

A slot is promotable when

* it is a static slot of `f` (`Func.slotDecl`), not dynamic
  (`Func.dynIds`) and not a parameter's (`Func.params`; M3-d promotes
  those);
* its declared type is writable, not volatile and not atomic, each
  checked explicitly: not `const`, not `volatile`, and not
  `CType.atomic`;
* its declared type is an integer (`_Bool` and enumerations included)
  or a pointer: no floating, complex, array, composite or function
  type;
* every `Expr.slot s` occurrence in `f` is exactly the address operand
  of a load (`plain` or `char`, `LoadKind`), store or initialisation at
  offset 0 (`access`), whose stored value does not mention `s`, and
  all its accesses are at one scalar type of the slot's full size, not
  floating, at a positive alignment dividing the slot's;
* its loads are all of one kind (`oneKind`);
* on every path, each load of it follows a full-width write (a store or
  an initialisation) into a live instance since that instance's
  `alloc`, and each store, initialisation and `free` of it is of a live
  instance (`flowOk`, a forward must-analysis).

So the checker refuses every other use of the slot's address: pointer
arithmetic and comparison, a copy, a call's callee or argument, an edge
argument, a returned value, a conversion to an integer,
`x := &s`, a store of `&s` itself, a volatile or atomic access (an
atomic assignment's destination included, #1554), a `va_list`
operation, and a function-pointer or volatile-entry load. The counts
(`instrCount`, `instCount`, `termCount`) are of `Expr.slot s`
occurrences in every operand of every instruction and terminator; the
lifetime operations (`alloc`, `free`, `dynAlloc`'s slot, a return's
frees) name slots by identifier and are not counted. The match on
`Instr` is exhaustive, so a new instruction cannot be left uncounted.
`asm` statements are refused by the lowering (`Compile/Lower.lean`)
and reach no `Cfg` code. If they are ever lowered to an instruction,
its operands must be counted here, so that a slot whose address reaches
an `asm` operand is not promotable; and since an `asm` contract's
precondition sees private bytes (`Mem.envView`) even without a memory
clobber, the pass must write a promoted slot back before one.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- The number of mentions of the slot `s` in an expression. -/
def slotCount (s : SlotId) : {t : Sty} → Expr t → Nat
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null | _, .fconst _ => 0
  | _, .slot s' => if s' = s then 1 else 0
  | _, .bin _ a b => slotCount s a + slotCount s b
  | _, .shift _ a n => slotCount s a + slotCount s n
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => slotCount s a
  | _, .cmp _ a b | _, .fcmp _ a b => slotCount s a + slotCount s b

def argsCount (s : SlotId) (args : List AExpr) : Nat := (args.map fun a => slotCount s a.2).sum

def calleeCount (s : SlotId) : Callee → Nat
  | .direct _ => 0
  | .indirect p => slotCount s p

/-- The number of mentions of the slot `s` in an instruction's operands:
every operand of every instruction (an exhaustive match). A future
`asm` instruction's operands must be counted here (the module's
overview). -/
def instrCount (s : SlotId) : Instr → Nat
  | .set _ e => slotCount s e
  | .load _ p _ _ => slotCount s p
  | .store p v _ => slotCount s p + slotCount s v
  | .init p v _ => slotCount s p + slotCount s v
  | .ptrAdd _ p n _ _ => slotCount s p + slotCount s n
  | .ptrCmp _ _ p q => slotCount s p + slotCount s q
  | .ptrDiff _ p q _ => slotCount s p + slotCount s q
  | .ptrToInt _ p => slotCount s p
  | .intToPtr _ e => slotCount s e
  | .ptrTruth _ p => slotCount s p
  | .copy d p _ _ => slotCount s d + slotCount s p
  | .vaCopy d p => slotCount s d + slotCount s p
  | .call _ f _ args => calleeCount s f + argsCount s args
  | .farith _ _ a b => slotCount s a + slotCount s b
  | .fconv _ a => slotCount s a
  | .vload _ p _ _ => slotCount s p
  | .vstore p v _ => slotCount s p + slotCount s v
  | .ptrAddDyn _ p n _ st => slotCount s p + slotCount s n + slotCount s st
  | .ptrDiffDyn _ p q st => slotCount s p + slotCount s q + slotCount s st
  | .aload _ p _ _ _ => slotCount s p
  | .astore p v _ _ => slotCount s p + slotCount s v
  | .armw _ _ p v _ _ _ => slotCount s p + slotCount s v
  | .afence _ | .asfence _ => 0
  | .vaStart p => slotCount s p
  | .vaEnd p => slotCount s p
  | .vaArg _ p _ => slotCount s p
  | .bfload _ p _ _ => slotCount s p
  | .bfstore p v _ _ _ => slotCount s p + slotCount s v

def instCount (s : SlotId) : Inst → Nat
  | .op i => instrCount s i
  | .alloc _ | .free _ => 0
  | .dynAlloc _ n dims => slotCount s n + (dims.map (slotCount s)).sum
  | .alloca _ n => slotCount s n
  | .callMem _ f _ _ _ args => calleeCount s f + argsCount s args
  | .endFull => 0

def termCount (s : SlotId) : Term → Nat
  | .jump e => argsCount s e.args
  | .branch c t f => slotCount s c + argsCount s t.args + argsCount s f.args
  | .ret v _ => (v.map fun a => slotCount s a.2).getD 0
  | .trap => 0

/-- **An access of the slot `s`**: a load (`plain` or `char`), store or
initialisation whose address is `.slot s` and whose stored value does
not mention `s`, with its type and alignment. -/
def access (s : SlotId) : Instr → Option (Sty × Nat)
  | .load (t := t) _ (.slot s') al k =>
    if s' = s ∧ (k = .plain ∨ k = .char) then some (t, al) else none
  | .store (t := t) (.slot s') v al => if s' = s ∧ slotCount s v = 0 then some (t, al) else none
  | .init (t := t) (.slot s') v al => if s' = s ∧ slotCount s v = 0 then some (t, al) else none
  | _ => none

/-- The accesses of `s` in an instruction: `[(t, al)]` for an access,
`[]` for an instruction that does not mention `s`, `none` for any
other. -/
def instAccess (s : SlotId) : Inst → Option (List (Sty × Nat))
  | .op i => match access s i with
    | some a => some [a]
    | none => if instrCount s i = 0 then some [] else none
  | i => if instCount s i = 0 then some [] else none

/-- The accesses of `s` in `f`'s code, if every `Expr.slot s`
occurrence is one (`alloc` and `free` name `s` by identifier, which is
not such an occurrence). -/
def accesses (f : Func) (s : SlotId) : Option (List (Sty × Nat)) :=
  f.blocks.foldr (fun lb acc => do
    let as ← acc
    if termCount s lb.2.term ≠ 0 then none
    let bs ← lb.2.body.mapM (instAccess s)
    pure (bs.flatten ++ as)) (some [])

/-! ### The load kind

All the loads of a promoted slot are of one kind (`LoadKind`): a `plain`
and a `char` load of the same indeterminate bytes can read them
differently (`Mem.LoadV`: a `char` load may pick where a `plain` one
gives an indeterminate value; of a `register`-like slot both may give
`.undef`), which one temporary cannot. -/

/-- The kind of a load of `s`. -/
def instKind (s : SlotId) : Inst → Option LoadKind
  | .op (.load _ (.slot s') _ k) => if s' = s then some k else none
  | _ => none

/-- The kinds of the loads of `s` in `f`. -/
def kinds (f : Func) (s : SlotId) : List LoadKind :=
  f.blocks.flatMap fun lb => lb.2.body.filterMap (instKind s)

/-- The loads of `s` in `f` are all of one kind. -/
def oneKind (f : Func) (s : SlotId) : Bool :=
  match kinds f s with
  | [] => true
  | k :: ks => ks.all (· == k)

/-! ### Lifetime and initialisation

A forward must-analysis of the slot `s` over `f`'s blocks. In C, the
lifetime of an automatic object that is not a variable length array is
the execution of its block, its initial value indeterminate, and made
indeterminate again each time its declaration is reached (C17 6.2.4p2,
p6; 6.7.9p10; a variable length array's starts at its declaration,
6.2.4p7, and is a dynamic slot here, not promoted). In `Cfg` the
lowering allocates a scope's slots together (`alloc`), and
`Mem.alloc` gives each new instance indeterminate bytes; an access with
no live instance goes `wrong`. A load of `s` is replaced by a read
of the temporary, so on every path to it the slot has a live instance
into which a full-width write (a store or initialisation) was made
since that instance's `alloc`: the load then never reads the bytes the
`alloc` gave. (Which bytes it does read may still be ones a picking
load installed after an indeterminate store, `Mem.LoadV`: the stored
value's determinacy is slot promotion's, M3-c.) Every store or
initialisation of `s` writes a live instance, and every `free` of `s`
frees one, on every path: the analysis discharges the writes' liveness
requirement, and the pass may write the temporary back before the
`free`. A write into a live instance can still fail otherwise (its
operand's evaluation, or a value `Mem.encode` refuses); preserving those
failures is slot promotion's (M3-c).
`alloc` starts a new instance and `free` ends one: both reset the
state. -/

/-- What holds of `s` at a point on every path to it: `live`, it has a
live instance; `set`, that instance has been stored into since its
`alloc` (`set` only when `live`). -/
structure PState where
  live : Bool
  set : Bool
  deriving DecidableEq, Repr

/-- No path yet: the start of the analysis. -/
def PState.top : PState := ⟨true, true⟩
/-- At the function's entry: no instance (a promotable slot is not a
parameter's). -/
def PState.entry : PState := ⟨false, false⟩
def PState.meet (a b : PState) : PState := ⟨a.live && b.live, a.set && b.set⟩
/-- `a` says at least what `b` does. -/
def PState.imp (a b : PState) : Bool := (!b.live || a.live) && (!b.set || a.set)

/-- The state after an instruction, or `none` where the instruction
needs more than the state says: a load of `s` before a store into its
live instance, or a store, initialisation or `free` of `s` with no live
instance. -/
def stepInst (s : SlotId) (st : PState) : Inst → Option PState
  | .alloc ss => if ss.contains s then some ⟨true, false⟩ else some st
  | .free ss => if ss.contains s then (if st.live then some ⟨false, false⟩ else none) else some st
  | .op (.load _ (.slot s') _ _) => if s' = s then (if st.set then some st else none) else some st
  | .op (.store (.slot s') _ _) => if s' = s then (if st.live then some ⟨true, true⟩ else none) else some st
  | .op (.init (.slot s') _ _) => if s' = s then (if st.live then some ⟨true, true⟩ else none) else some st
  | _ => some st

/-- The state after a block's body. -/
def stepBody (s : SlotId) : PState → List Inst → Option PState
  | st, [] => some st
  | st, i :: is => (stepInst s st i).bind (stepBody s · is)

/-- The targets of a terminator's edges. -/
def succLabels (t : Term) : List Label := t.edges.map (·.target)

/-- **The analysis's invariant**, checked of the states `ins` at the
blocks' starts: the entry's state holds at the function's entry, each
block's body has every requirement of `stepInst`, and its final state
gives what each successor's start state says. -/
def flowOk (f : Func) (s : SlotId) (ins : Label → PState) : Bool :=
  PState.entry.imp (ins f.entry) &&
    f.blocks.all fun lb =>
      match stepBody s (ins lb.1) lb.2.body with
      | none => false
      | some o => (succLabels lb.2.term).all fun l' => o.imp (ins l')

/-- No requirement holds: the state a failed body gives successors in
the iteration, so that the states only fall. -/
def PState.bot : PState := ⟨false, false⟩

/-- One round of the analysis: each block's start state, the meet of its
predecessors' final states (and of the entry's state at the entry). A
body whose requirement fails gives `bot` here (`flowOk` refuses it). -/
def flowRound (f : Func) (s : SlotId) (ins : Std.HashMap Label PState) : Std.HashMap Label PState :=
  f.blocks.foldl (fun acc lb =>
    let o := (stepBody s (ins.getD lb.1 .top) lb.2.body).getD .bot
    (succLabels lb.2.term).foldl (fun acc l' => acc.insert l' ((acc.getD l' .top).meet o)) acc)
    (({} : Std.HashMap Label PState).insert f.entry .entry)

/-- The labels the analysis solves for: the entry, every block's, and
every successor's (a successor no block has keeps the state its edges
give it, as a round records it). -/
def flowLabelsP (f : Func) : List Label :=
  f.entry :: f.blocks.map (·.1) ++ f.blocks.flatMap fun lb => succLabels lb.2.term

/-- The measure the analysis descends: its labels' states' set bits. -/
def flowMeasureP (f : Func) (ins : Std.HashMap Label PState) : Nat :=
  ((flowLabelsP f).map fun l => let st := ins.getD l .top; st.live.toNat + st.set.toNat).sum

/-- One round, met with the states before it, at the analysis's labels:
the states only fall. -/
def flowStep (f : Func) (s : SlotId) (ins : Std.HashMap Label PState) : Std.HashMap Label PState :=
  let r := flowRound f s ins
  (flowLabelsP f).foldl (fun m l => m.insert l ((ins.getD l .top).meet (r.getD l .top))) {}

/-- The analysis, iterated from `top` until the measure stops falling
(well-founded recursion on `flowMeasureP`, PLAN.md, *No fuel and no
iteration caps*). Each state is at most the one before it, so when the
measure does not fall every state is unchanged, and says at most what
one more round gives it; `flowOk` checks the result whatever it is, so
none of this needs a proof. -/
def flowSolve (f : Func) (s : SlotId) (ins : Std.HashMap Label PState) : Std.HashMap Label PState :=
  let ins' := flowStep f s ins
  if flowMeasureP f ins' < flowMeasureP f ins then flowSolve f s ins' else ins'
termination_by flowMeasureP f ins

/-- The analysis's start states, solved once. -/
def flowIns (f : Func) (s : SlotId) : Label → PState :=
  let m := flowSolve f s {}
  fun l => m.getD l .top

/-! ### The declared type -/

/-- A declared type that promotion may keep in a temporary: not `const`,
`volatile` or atomic (each checked explicitly), and an integer,
enumeration or pointer. -/
def promotableType : LeanCFrontend.Ast.QualType → Bool
  | .mk ty q _ =>
    !q.const && !q.volatile &&
      match ty with
      | .int _ | .enum _ | .pointer _ => true
      | .atomic .. => false
      | _ => false

/-- A scalar type of the slot's size, not floating. -/
def accessTy (d : SlotDecl) : Sty → Bool
  | .int w s => (Sty.int w s).bytes == d.size
  | .ptr => Sty.ptr.bytes == d.size
  | .flt _ => false

/-- **The checker** (the module's overview): `s` is a static,
non-dynamic, non-parameter slot of `f` of a writable, non-volatile,
non-atomic integer or pointer type, every `Expr.slot s` occurrence of
which is an access at one scalar type of its full size and a positive
alignment dividing its own, whose loads are of one kind, each after a
full-width write (a store or an initialisation) into its live instance
on every path, and whose writes and `free`s are of a live instance. -/
def promotable (f : Func) (s : SlotId) : Bool :=
  match f.slotDecl s with
  | none => false
  | some d =>
    !(f.dynIds.contains s) && !((f.params.map (·.1)).contains s) && promotableType d.type &&
      (match accesses f s with
      | none => false
      | some as =>
        match as.head? with
        | none => true
        | some (t, _) => accessTy d t && as.all fun a => a.1 == t && a.2 != 0 && d.align % a.2 == 0) &&
      oneKind f s && flowOk f s (flowIns f s)

/-- The promotable slots of `f`. -/
def promotableSlots (f : Func) : List SlotId := (f.slots.map (·.id)).filter (promotable f)

end VerifiedCC.Compile.Opt
