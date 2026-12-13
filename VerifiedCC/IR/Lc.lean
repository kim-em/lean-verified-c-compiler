/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Instr
import CFrontend.Ast.Program

/-!
# `Lc`: lowered C

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Lc*). The output
of the lowering from the frontend's elaborated AST. Compared with the
AST, an `Lc` function has:

* one evaluation order: the lowering picks one of the orders the C
  semantics permits (`Plug`), so `Lc` is deterministic up to the memory
  model's choices (addresses, NaN payloads in later slices) and the
  environment;
* side effects only in instructions (`IR.Instr`), operands pure
  (`IR.Expr`) and typed by construction;
* `&&`, `||`, `?:` as control flow; conversions explicit (`Expr.conv`);
  pointer arithmetic scaled (`Instr.ptrAdd`);
* structured control flow only: blocks with numbered exits, loops,
  conditionals (`while`, `do`, `for`, `break` and `continue` all lower to
  `block`/`loop`/`exit`);
* every automatic object still a memory object (a slot), allocated on
  entry to its scope and freed on every exit from it, as in the C
  semantics (C11 6.2.4p6). Promotion of slots to temporaries is a
  milestone-8 optimisation, not part of the lowering, so that the C-to-Lc
  simulation needs no memory injection (the memories are equal).

The semantics (`IR/Lc/Sem.lean`, lane A) reuses the C semantics' values,
memory, events and environment (`C.Val`, `C.Mem`, `C.Event`,
`C.EnvSpec`), and is an open semantics of a list of units, as the C
semantics is (`C.Linked`).

Owner: lane A.
-/

namespace VerifiedCC.IR.Lc

open VerifiedCC.IR

inductive Stmt where
  | skip
  | instr (i : Instr)
  | seq (a b : Stmt)
  /-- Branch on an integer being nonzero. Pointer truth values are taken
  first with `Instr.ptrTruth`. -/
  | ite {w : Bits} {s : Bool} (c : Expr (.int w s)) (a b : Stmt)
  /-- A block that `exit 0` inside it (not inside a nested `block` or
  `loop`) leaves. -/
  | block (body : Stmt)
  /-- Run `body` for ever; leave it with `exit`. -/
  | loop (body : Stmt)
  /-- Leave the `n + 1` innermost enclosing `block`s and `loop`s. -/
  | exit (n : Nat)
  /-- Allocate the slots `slots` (new instances, indeterminate contents),
  run `body`, and free them on every way out (falling through, `exit`,
  `ret`). -/
  | scope (slots : List SlotId) (body : Stmt)
  | ret (v : Option AExpr)
  deriving Repr

/-- A function definition. The parameters are slots, allocated and
initialised from the arguments at entry (C11 6.9.1p10). -/
structure Func where
  name : SymRef
  sig : Sig
  /-- Every automatic object: parameters and block-scope objects. -/
  slots : List SlotDecl
  /-- The parameters' slots, in order, with their types. -/
  params : List (SlotId × Sty)
  body : Stmt
  deriving Repr

/-- A global object: the frontend's flattened initialiser (zero runs,
integers, symbol addresses) is kept as the frontend gives it. -/
structure Global where
  name : SymRef
  size : Nat
  align : Nat
  readOnly : Bool
  /-- `none` for a declaration (defined elsewhere). -/
  init : Option (Array CFrontend.Ast.DataItem)
  deriving Repr

/-- A function the unit declares but does not define, with its
signature (an external function, or another unit's). -/
structure FuncDecl where
  name : SymRef
  sig : Sig
  deriving Repr

/-- **An external call agrees with the declarations.** A call of the
environment's function `sym` with signature `sig` has the signature of
every declaration of `sym` with external linkage in the units (`decls`,
one list per unit). In C an external call is checked against the
environment's definition type `t` (`C.ExtCallOK`): every declaration is
compatible with `t` (C17 6.2.7p2), and so is the call's type (6.5.2.2p9);
slice 1's function types are prototyped, and compatible prototyped types
lower to the same signature (`Proof.Common.sigOf?_compat`), so a call
that breaks this is undefined in C too (`Proof.Common.extSigOK_of_extCallOK`). -/
def ExtSigOK (decls : List (List FuncDecl)) (sym : String) (sig : Sig) : Prop :=
  ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := sym, internal := false } → d.sig = sig

/-- A translation unit. -/
structure Unit where
  /-- The frontend's target name (`CFrontend.Target.name`). -/
  target : String
  /-- Every symbol the C unit declares or defines, in the C semantics'
  order (its globals, then its functions: `C.unitSyms`), including
  declarations outside the slice that the unit does not use. The
  symbols of linked `Lc` units are therefore those of the C units, in the
  same order, and block `i` of the startup memory is the same symbol for
  both (`C.InitMem`). -/
  syms : List SymRef := []
  globals : List Global
  decls : List FuncDecl
  funcs : List Func
  deriving Repr

/-! ### Well-formedness (`Lc.Ok`)

What is not structural, stated and decided (PLAN.md, *Typed intermediate
languages*: invariants that are not structural are stated explicitly and
checked): every `exit` leaves only enclosing constructs; every slot used
is declared, with a positive alignment, and is bound once (by the
parameters or by one `scope`), so that a slot has at most one live
instance (which lets the memory bridge give it a static frame offset);
each temporary has one type; calls and returns agree with their
signatures. -/

/-- The slots an expression names. -/
def _root_.VerifiedCC.IR.Expr.slotRefs : {t : Sty} → Expr t → List SlotId
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null => []
  | _, .slot s => [s]
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => a.slotRefs ++ b.slotRefs
  | _, .un _ a | _, .lnot a | _, .conv a => a.slotRefs

/-- The temporaries an expression reads, with their types. -/
def _root_.VerifiedCC.IR.Expr.temps : {t : Sty} → Expr t → List (Nat × Sty)
  | t, .temp x => [(x.idx, t)]
  | _, .const _ | _, .sym _ | _, .null | _, .slot _ => []
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => a.temps ++ b.temps
  | _, .un _ a | _, .lnot a | _, .conv a => a.temps

def _root_.VerifiedCC.IR.Callee.slotRefs : Callee → List SlotId
  | .direct _ => []
  | .indirect p => p.slotRefs

def _root_.VerifiedCC.IR.Callee.temps : Callee → List (Nat × Sty)
  | .direct _ => []
  | .indirect p => p.temps

/-- The slots an instruction names. -/
def _root_.VerifiedCC.IR.Instr.slotRefs : Instr → List SlotId
  | .set _ e => e.slotRefs
  | .load _ p _ | .ptrToInt _ p | .ptrTruth _ p => p.slotRefs
  | .store p v _ | .init p v _ => p.slotRefs ++ v.slotRefs
  | .ptrAdd _ p k _ => p.slotRefs ++ k.slotRefs
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ => p.slotRefs ++ q.slotRefs
  | .intToPtr _ e => e.slotRefs
  | .call _ f _ args => f.slotRefs ++ args.flatMap (·.2.slotRefs)

/-- The temporaries an instruction reads or writes, with their types. -/
def _root_.VerifiedCC.IR.Instr.temps : Instr → List (Nat × Sty)
  | .set (t := t) x e => (x.idx, t) :: e.temps
  | .load (t := t) x p _ => (x.idx, t) :: p.temps
  | .store p v _ | .init p v _ => p.temps ++ v.temps
  | .ptrAdd x p k _ => (x.idx, .ptr) :: p.temps ++ k.temps
  | .ptrCmp x _ p q => (x.idx, .cint) :: p.temps ++ q.temps
  | .ptrDiff x p q _ => (x.idx, .offset) :: p.temps ++ q.temps
  | .ptrToInt (w := w) (s := s) x p => (x.idx, .int w s) :: p.temps
  | .intToPtr x e => (x.idx, .ptr) :: e.temps
  | .ptrTruth x p => (x.idx, .cint) :: p.temps
  | .call dst f _ args => (dst.map fun d => (d.2.idx, d.1)).toList ++ f.temps ++ args.flatMap (·.2.temps)

/-- A call agrees with its signature: the arguments have the parameter
types, the destination (if any) the result type. -/
def _root_.VerifiedCC.IR.Instr.sigOk : Instr → Bool
  | .call dst _ sig args => args.map (·.1) == sig.params &&
      (match dst with
       | some d => sig.ret == some d.1
       | none => true)
  | _ => true

/-- The slots a statement names. -/
def Stmt.slotRefs : Stmt → List SlotId
  | .skip | .exit _ | .ret none => []
  | .instr i => i.slotRefs
  | .seq a b => a.slotRefs ++ b.slotRefs
  | .ite c a b => c.slotRefs ++ a.slotRefs ++ b.slotRefs
  | .block b | .loop b | .scope _ b => b.slotRefs
  | .ret (some e) => e.2.slotRefs

/-- The temporaries a statement mentions, with their types. -/
def Stmt.temps : Stmt → List (Nat × Sty)
  | .skip | .exit _ | .ret none => []
  | .instr i => i.temps
  | .seq a b => a.temps ++ b.temps
  | .ite c a b => c.temps ++ a.temps ++ b.temps
  | .block b | .loop b | .scope _ b => b.temps
  | .ret (some e) => e.2.temps

/-- The slots the statement's `scope`s allocate, each occurrence. -/
def Stmt.binders : Stmt → List SlotId
  | .skip | .exit _ | .ret _ | .instr _ => []
  | .seq a b | .ite _ a b => a.binders ++ b.binders
  | .block b | .loop b => b.binders
  | .scope ss b => ss ++ b.binders

/-- Every `exit` leaves only enclosing `block`s and `loop`s (`depth` of
them enclose the statement); every call agrees with its signature; every
`return` returns a value of the result type `ret` (none for `void`). -/
def Stmt.check (ret : Option Sty) (depth : Nat) : Stmt → Bool
  | .skip => true
  | .instr i => i.sigOk
  | .seq a b | .ite _ a b => a.check ret depth && b.check ret depth
  | .block b | .loop b => b.check ret (depth + 1)
  | .scope _ b => b.check ret depth
  | .exit n => decide (n < depth)
  | .ret v => v.map (·.1) == ret

/-- The checks of one function: its slot declarations are distinct and
aligned, its parameters and its scopes' slots are declared slots, each
bound once, the parameters have the signature's types, and its body
passes `Stmt.check`. (Temporaries are identified with their types,
`ATemp`, so a number used at two types is two temporaries; and a slot
that is not declared has no instance, so naming one is undefined
behaviour of the instruction, not an ill-formed function. Neither is
checked here: `Expr.slotRefs` and `Stmt.temps` remain for diagnostics.) -/
def Func.check (f : Func) : Bool :=
  let ids := f.slots.map (·.id)
  let bound := f.params.map (·.1) ++ f.body.binders
  ids.Nodup && f.slots.all (0 < ·.align) &&
  bound.Nodup && bound.all (· ∈ ids) &&
  f.params.map (·.2) == f.sig.params &&
  f.body.check f.sig.ret 0

/-- The checks of a unit: its functions' names are distinct, and each
function is well formed. -/
def Unit.check (u : Unit) : Bool :=
  (u.funcs.map (·.name)).Nodup && u.funcs.all Func.check

/-- **`Lc.Ok`**: the unit is well formed (`Unit.check`), the premise of
linearisation's totality (`Linearise.ok`). -/
def Ok (u : Unit) : Prop := u.check = true

instance (u : Unit) : Decidable (Ok u) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.IR.Lc
