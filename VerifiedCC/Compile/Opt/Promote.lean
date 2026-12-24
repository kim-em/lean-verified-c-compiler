/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr.Sem
import VerifiedCC.IR.Cfg.Check
import VerifiedCC.IR.Cfg.Sem

/-!
# Slot promotion: which slots may be kept in temporaries (M3-b)

docs/design/OPT.md, section 8 (M3). The checker of slot promotion,
which no pass uses yet (M3-c will): `promotable f s` holds of a slot
`s` of `f` that the pass may keep in a temporary, every load of it
becoming a read of the temporary and every store a write of it.

A slot is promotable when

* it is a static slot of `f` (`Func.slotDecl`), not dynamic
  (`Func.dynIds`) and not a parameter's (`Func.params`);
* its declared type is writable, not volatile and not atomic, each
  checked explicitly: not `const`, not `volatile`, and not
  `CType.atomic`;
* its declared type is an integer (`_Bool` and enumerations included)
  or a pointer: no floating, complex, array, composite or function
  type;
* every mention of `.slot s` in `f` is exactly the address operand of a
  load (`plain` or `char`, `LoadKind`), store or initialisation at
  offset 0 (`access`), whose stored value does not mention `s`, and
  all its accesses are at one scalar type of the slot's full size, not
  floating, at an alignment dividing the slot's.

So the checker refuses every other use of the slot's address: pointer
arithmetic and comparison, a copy, a call's callee or argument, an edge
argument, a returned value or a branch condition, a conversion to an
integer, an exposure, `x := &s`, a store of `&s` itself, a volatile or
atomic access (an atomic assignment's destination included, #1554), a
`va_list` operation, and a function-pointer or volatile-entry load. A
mention is counted in every operand of every instruction and
terminator (`instrCount`, `instCount`, `termCount`); the match on
`Instr` is exhaustive, so a new instruction cannot be left uncounted.
`asm` statements are refused by the lowering (`Compile/Lower.lean`)
and reach no `Cfg` code; if they are ever lowered to an instruction,
its operands must be counted here, so that a slot whose address reaches
an `asm` operand is not promotable.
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
  | .exposeFrags p _ => slotCount s p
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
  | .afence _ => 0
  | .vaStart p => slotCount s p
  | .vaEnd p => slotCount s p
  | .vaArg _ p _ => slotCount s p

def instCount (s : SlotId) : Inst → Nat
  | .op i => instrCount s i
  | .alloc _ | .free _ => 0
  | .dynAlloc _ n dims => slotCount s n + (dims.map (slotCount s)).sum
  | .alloca _ n => slotCount s n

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

/-- The accesses of `s` in `f`'s code, if every mention is one. -/
def accesses (f : Func) (s : SlotId) : Option (List (Sty × Nat)) :=
  f.blocks.foldr (fun lb acc => do
    let as ← acc
    if termCount s lb.2.term ≠ 0 then none
    let bs ← lb.2.body.mapM (instAccess s)
    pure (bs.flatten ++ as)) (some [])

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
non-atomic integer or pointer type, every mention of which is an access
at one scalar type of its full size. -/
def promotable (f : Func) (s : SlotId) : Bool :=
  match f.slotDecl s with
  | none => false
  | some d =>
    !(f.dynIds.contains s) && !((f.params.map (·.1)).contains s) && promotableType d.type &&
      match accesses f s with
      | none => false
      | some as =>
        match as.head? with
        | none => true
        | some (t, _) => accessTy d t && as.all fun a => a.1 == t && a.2 != 0 && d.align % a.2 == 0

/-- The promotable slots of `f`. -/
def promotableSlots (f : Func) : List SlotId := (f.slots.map (·.id)).filter (promotable f)

end VerifiedCC.Compile.Opt
