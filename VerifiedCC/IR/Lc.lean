/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Instr
import VerifiedCC.IR.Pos
import VerifiedCC.IR.Dbg
import LeanCFrontend.Ast.Program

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
  /-- The statement `s` with the C label numbered `l`: only a `goto l`
  jumps to it (`JumpTo.label`). A `switch` never does: its targets are
  the `case` and `dflt` statements, so a lowering must give a C `case`
  or `default` label as `case` or `dflt`, never as `label`. The labels
  of `label`, `case` and `dflt` are numbered together (`Func.check`:
  `0`, ..., `n - 1`), for the compiled blocks. -/
  | label (l : Nat) (s : Stmt)
  /-- Jump to the label `l` of the function body. `path` is the slots of
  the scopes from the function body to the label, outermost first: the
  compiled jump frees and allocates by it, and `Lc.Ok` checks it
  (`Func.check`); the semantics does not read it. -/
  | goto (l : Nat) (path : List (List SlotId))
  /-- `switch`: jump into `body` at the `case` label whose range holds the
  integer, or else the `default` label (C11 6.8.4.2). The `switch` counts
  as an enclosing `block` for `exit`: `exit 0` leaves it where it is the
  innermost enclosing `block`, `loop` or `switch`; inside a `block` or
  `loop` nested in `body` it leaves that instead, and `exit (n + 1)`
  there is needed to leave the `switch` (a C `break` or `continue`
  counts the constructs between it and its target). -/
  | switch {w : Bits} {s : Bool} (e : Expr (.int w s)) (body : Stmt)
  /-- A `case lo ... hi` label of the enclosing `switch`, at label `l`.
  The innermost enclosing `switch` jumps to it; a `goto` never does
  (`JumpTo.case`): `l` only numbers its compiled block, and `gotosOk`
  rejects a `goto l`. -/
  | case (l : Nat) (lo hi : Int) (s : Stmt)
  /-- The `default` label of the enclosing `switch`, at label `l`.
  As for `case`, only the `switch` jumps to it, not a `goto l`. -/
  | dflt (l : Nat) (s : Stmt)
  /-- Trap (`__builtin_trap()`): the program ends abnormally
  (`Sem.Beh.trap`). -/
  | trap
  -- Milestone 9: variable length arrays and `alloca` (docs/design/VLA.md
  -- section 4.1).
  /-- A new instance of the dynamic slot `s` (`Func.dyns`) of
  `vlaBytes n` bytes (C's `vlaAllocV`): indeterminate, aligned to 16,
  of the declared type the slot's template instantiated with the
  evaluated dimensions `dims` gives (`DynDecl.type`, `dynSnap`; ruling
  Q-D; C's `vlaTy` where `dims` are the saved bounds of every hole the
  template has, `DynDecl`), `n` its exact size. For a declared `s` it
  is undefined where `n` or a dimension evaluates to no value or to one
  that is not an integer, the dimensions do not fit the template or `n`
  is not the instance's exact size, or no placement holds the new block
  (the IR's checks; C's `vlaAllocUB` asks `VlaSizeKnown`); an undeclared
  `s` has no step at all, whatever `n`. -/
  | dynAlloc (s : SlotId) (n : Expr .size) (dims : List (Expr .size))
  /-- The end of the current instances of the dynamic slots `ss`, in
  order (C's `vlaFreeS`). -/
  | dynFree (ss : List SlotId)
  /-- A jump `j` out of the scope of the dynamic slots `ss` (C's
  `vlaExitS`): their instances become the innermost cleanup frame
  (`Cont.scope`), which `j` frees as it frees the scopes it leaves (an
  `exit` or a `goto` first, a `ret` after evaluating its value). -/
  | dynExit (ss : List SlotId) (j : Stmt)
  /-- `x := __builtin_alloca(n)` (C's `Step.alloca`): a new block of
  `vlaBytes n` bytes, aligned to 16, whose lifetime ends when the
  activation returns (`Cont.addBase`). -/
  | alloca (x : Temp .ptr) (n : Expr .size)
  -- Quake Q5 PR C2-low: a call whose result is returned in memory
  -- (`C.retInMem`, psABI §3.2.3).
  /-- `f(args)` for a function whose result is returned in memory, of
  `n` bytes at alignment `al` (C's `CallStep.internalMem` and
  `externalMem`): the call allocates the result object, storage with no
  declared type, after the arguments are evaluated (and for a call out
  shared and placed), as C does; `dst` gets its address, which the
  callee receives first (`Func.resParam`; a call out, as INTEGER bits),
  and the activation keeps it among the objects `endFull` frees
  (`Act.tmps`). The callee's returned pointer or bits are not read: a
  caller that uses the result copies it from the object at `dst`; one
  that discards it goes on to `endFull`.
  `sig` is the callee's entry signature (`Lower.entryType`: a pointer
  first and as the result). -/
  | callMem (dst : Temp .ptr) (f : Callee) (sig : Sig) (n al : Nat) (args : List AExpr)
  /-- The end of a full expression (C's `Step.tmpsEnd`): the objects of
  the calls of `callMem` since the last `endFull` (`Act.tmps`) die. -/
  | endFull
  deriving Repr

/-! ### Jumps

A jump (`goto`, `switch`) goes to a statement inside the function body
or the `switch` body (`seek`), as the C semantics' jumps do
(`C.seek`): the frames of its continuation there (`PathFrame`), outermost
first, are those of the statements around it. -/

/-- What a jump goes to: label `l`, the `case` whose range holds `v`, the
`default` label. -/
inductive JumpTo where
  | label (l : Nat)
  | case (v : Int)
  | dflt
  deriving DecidableEq, Repr

/-- A frame of the continuation of a statement inside another: the rest
of a `seq`, a `block` (also a `switch` body's), a `loop`, a `scope` (its
slots, not yet instances). -/
inductive PathFrame where
  | seq (b : Stmt)
  | block
  | loop (body : Stmt)
  | scope (ss : List SlotId)
  deriving Repr

/-- The statement is the jump's target. -/
def JumpTo.hits : JumpTo → Stmt → Bool
  | .label l, .label l' _ => l == l'
  | .case v, .case _ lo hi _ => decide (lo ≤ v) && decide (v ≤ hi)
  | .dflt, .dflt _ _ => true
  | _, _ => false

/-- The first target of the jump `J` inside a statement, in order, and
the frames of its continuation there, outermost first. The `case` and
`default` labels of a nested `switch` are its own, so only a `goto`
looks inside one. -/
def seek (J : JumpTo) : Stmt → Option (List PathFrame × Stmt)
  | .label l t => if J.hits (.label l t) then some ([], .label l t) else seek J t
  | .case l lo hi t => if J.hits (.case l lo hi t) then some ([], .case l lo hi t) else seek J t
  | .dflt l t => if J.hits (.dflt l t) then some ([], .dflt l t) else seek J t
  | .seq a b => match seek J a with
    | some (fs, t) => some (.seq b :: fs, t)
    | none => seek J b
  | .ite _ a b => (seek J a).orElse fun _ => seek J b
  | .block b => (seek J b).map fun (fs, t) => (.block :: fs, t)
  | .loop b => (seek J b).map fun (fs, t) => (.loop b :: fs, t)
  | .scope ss b => (seek J b).map fun (fs, t) => (.scope ss :: fs, t)
  | .switch _ b => match J with
    | .label _ => (seek J b).map fun (fs, t) => (.block :: fs, t)
    | _ => none
  | _ => none

/-- The target of a `switch` on `v` in its body (`C.selectCase`). -/
def selectCase (v : Int) (body : Stmt) : Option (List PathFrame × Stmt) :=
  (seek (.case v) body).orElse fun _ => seek .dflt body

/-- The slots of the scopes among the frames. -/
def PathFrame.scopes : List PathFrame → List (List SlotId)
  | [] => []
  | .scope ss :: fs => ss :: PathFrame.scopes fs
  | _ :: fs => PathFrame.scopes fs

/-- The number of nodes of a statement: `Func.pos` has one position per
node, in pre-order (the node, then its children from left to right). -/
def Stmt.size : Stmt → Nat
  | .seq a b | .ite _ a b => 1 + a.size + b.size
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b | .dynExit _ b => 1 + b.size
  | _ => 1

/-- The label numbers of a statement's labels (`label`, `case`, `dflt`). -/
def Stmt.labels : Stmt → List Nat
  | .label l s | .case l _ _ s | .dflt l s => l :: s.labels
  | .seq a b | .ite _ a b => a.labels ++ b.labels
  | .block b | .loop b | .scope _ b | .switch _ b => b.labels
  | _ => []

/-- The labelled statements of `s` (`label`, `case`, `dflt`), in the
order `seek` visits them, each with the frames of its continuation in
`s`; those of a nested `switch` only if `sw` (as `seek` for a `goto`). -/
def Stmt.cands (sw : Bool) : Stmt → List (List PathFrame × Stmt)
  | .label l t => ([], .label l t) :: Stmt.cands sw t
  | .case l lo hi t => ([], .case l lo hi t) :: Stmt.cands sw t
  | .dflt l t => ([], .dflt l t) :: Stmt.cands sw t
  | .seq a b => (Stmt.cands sw a).map (fun p => (.seq b :: p.1, p.2)) ++ Stmt.cands sw b
  | .ite _ a b => Stmt.cands sw a ++ Stmt.cands sw b
  | .block b => (Stmt.cands sw b).map (fun p => (.block :: p.1, p.2))
  | .loop b => (Stmt.cands sw b).map (fun p => (.loop b :: p.1, p.2))
  | .scope ss b => (Stmt.cands sw b).map (fun p => (.scope ss :: p.1, p.2))
  | .switch _ b => if sw then (Stmt.cands sw b).map (fun p => (.block :: p.1, p.2)) else []
  | .skip | .instr _ | .callMem .. | .endFull | .exit _ | .ret _ | .goto _ _ | .trap
  | .dynAlloc .. | .dynFree _ | .dynExit .. | .alloca .. => []

/-- The statement has no jump and no label (`switch`, `goto` and the
labels). -/
def Stmt.jumpFree : Stmt → Bool
  | .skip | .instr _ | .callMem .. | .endFull | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. => true
  | .seq a b | .ite _ a b => Stmt.jumpFree a && Stmt.jumpFree b
  | .block b | .loop b | .scope _ b | .dynExit _ b => Stmt.jumpFree b
  | .label .. | .case .. | .dflt .. | .goto .. | .switch .. => false

/-- The label of a labelled statement. -/
def Stmt.labelId : Stmt → Option Nat
  | .label l _ | .case l _ _ _ | .dflt l _ => some l
  | _ => none

/-- The statement of a labelled statement. -/
def Stmt.labelBody : Stmt → Option Stmt
  | .label _ s | .case _ _ _ s | .dflt _ s => some s
  | _ => none

/-- A `case` label. -/
def Stmt.isCase : Stmt → Bool
  | .case .. => true
  | _ => false

/-- The `case` labels of a `switch` body, in order, with their frames. -/
def Stmt.caseCands (body : Stmt) : List (List PathFrame × Stmt) :=
  (body.cands false).filter (·.2.isCase)

/-- The range of a `case` label. -/
def Stmt.caseRange : Stmt → Int × Int
  | .case _ lo hi _ => (lo, hi)
  | _ => (0, 0)

/-- The scopes of a jump's path (outermost first) that it does not
leave, the slots `S` of the scopes around the jump given: those up to
the first that is not among them. -/
def keptScopes (S : List SlotId) (path : List (List SlotId)) : List (List SlotId) :=
  path.takeWhile fun ss => ss.all (· ∈ S)

/-- The slots of the kept scopes, innermost first. -/
def keptSlots (S : List SlotId) (path : List (List SlotId)) : List SlotId :=
  (keptScopes S path).reverse.flatten

/-- `v` is a value of `.int w s` (`IR.constVal` of its bit pattern). -/
def caseFits (w : Bits) (s : Bool) (v : Int) : Bool :=
  (if s then (BitVec.ofInt w.n v).toInt else ((BitVec.ofInt w.n v).toNat : Int)) == v

/-- Every `goto` of `s` goes to a label of the function body `body`,
with the scopes on the way to it (`Stmt.goto`'s `path`), and the scopes
it keeps are, in order, scopes around it (`S`, their slots innermost
first), and those it enters are not: so the instances its compiled code
keeps are those the `Lc` jump keeps, in the same order, and those it
allocates are not live. -/
def Stmt.gotosOk (body : Stmt) (S : List SlotId) : Stmt → Bool
  | .goto l path => match seek (.label l) body with
    | some (fs, _) => PathFrame.scopes fs == path && S.filter (· ∈ keptSlots S path) == keptSlots S path &&
        (path.drop (keptScopes S path).length).flatten.all (· ∉ S)
    | none => false
  | .label _ t => Stmt.gotosOk body S t
  | .case _ _ _ t => Stmt.gotosOk body S t
  | .dflt _ t => Stmt.gotosOk body S t
  | .block t => Stmt.gotosOk body S t
  | .loop t => Stmt.gotosOk body S t
  | .scope ss t => Stmt.gotosOk body (ss ++ S) t
  | .switch _ t => Stmt.gotosOk body S t
  | .seq a b => Stmt.gotosOk body S a && Stmt.gotosOk body S b
  | .ite _ a b => Stmt.gotosOk body S a && Stmt.gotosOk body S b
  | .dynExit _ t => Stmt.gotosOk body S t
  | .skip | .instr _ | .callMem .. | .endFull | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. => true

/-- A function definition. The parameters are slots, allocated and
initialised from the arguments at entry (C11 6.9.1p10). -/
structure Func where
  name : SymRef
  sig : Sig
  /-- Every automatic object: parameters and block-scope objects. -/
  slots : List SlotDecl
  /-- The tables interpreting the slots' types (`SlotDecl.type`): the
  target and the function's unit's composite and enum tables. -/
  tables : ObjTables := {}
  /-- The dynamic slots (milestone 9: the variable length arrays), apart
  from the static `slots`. -/
  dyns : List DynDecl := []
  /-- The parameters' slots, in order, with their types. -/
  params : List (SlotId × Sty)
  /-- **The temp entry parameter** (Quake Q5 PR R0): `some x` receives the
  first argument, before the slot parameters' (`Func.paramTys`), in the
  temporary `x`, which holds it at the first instruction; it has no slot
  and no block. For the hidden pointer of a result returned in memory
  (psABI §3.2.3), the first INTEGER argument. `none`: every parameter is
  a slot. -/
  resParam : Option ATemp := none
  /-- **The size of a result returned in memory** (`some n`, with the
  temp entry parameter holding the result object's address,
  `resParam`; Quake Q5 PR C2): a return of the object's address to the
  environment exposes the pointer fragments among the object's `n`
  bytes (`Cfg.RetExpose`, as `C.Step.retOutMem`); a return with no value
  (`.void`, falling through the closing `}`) skips the exposure
  (`C.Step.retOutMemMissing`); a return into a caller of the units
  exposes nothing (`C.Step.retInternalMem`). `none` for every other
  definition. -/
  resBytes : Option Nat := none
  /-- For a variadic definition, the initial `gp_offset`, `fp_offset`
  and overflow offset past its named parameters (`C.vaFixed`); `none`
  for every other (`IR.VaEntry`). -/
  va : Option (Nat × Nat × Nat) := none
  body : Stmt
  /-- The presumed source position of each node of `body`, in pre-order
  (`Stmt.size` of them; `IR/Pos.lean`). No semantics reads it. -/
  pos : List LinePos := []
  /-- The position of the function's definition (`IR/Pos.lean`: D1b2's
  rows before the first positioned code, the prologue). No semantics
  reads it. -/
  declPos : Option LinePos := none
  /-- The variable table and scope tree (`IR/Dbg.lean`, milestone 11
  D2b1a), over `body`'s nodes in pre-order. No semantics reads it. -/
  dbg : DbgInfo := {}
  deriving Repr

/-- The function without its positions and debug tables. -/
def Func.erasePos (f : Func) : Func := { f with pos := [], declPos := none, dbg := {} }

/-- The parameters' types, in the order of the arguments: the temp entry
parameter's (`resTys`), then the slot parameters'. -/
def Func.paramTys (f : Func) : List Sty := resTys f.resParam ++ f.params.map (·.2)

/-- The arguments the slot parameters bind (`slotArgs`). -/
def Func.slotArgs {α : Type} (f : Func) (vs : List α) : List α := IR.slotArgs f.resParam vs

/-- The parameters at the ABI boundary: their types, marked as the
signature marks pointers to functions (`Sig.fnParams`), which a call in
reads its arguments at. -/
def Func.abiParams (f : Func) : List AbiTy := abiTys f.paramTys f.sig.fnParams

@[simp] theorem Func.abiParams_ty (f : Func) : f.abiParams.map (·.ty) = f.paramTys := abiTys_ty _ _

/-- A global object: the frontend's flattened initialiser (zero runs,
integers, symbol addresses) is kept as the frontend gives it. -/
structure Global where
  name : SymRef
  size : Nat
  align : Nat
  readOnly : Bool
  /-- `none` for a declaration (defined elsewhere). -/
  init : Option (Array LeanCFrontend.Ast.DataItem)
  /-- Marked common: `Lower.global` sets it for a common definition
  (`GlobalVar.isCommonDef`; docs/design/COMMONS.md, section 2), a
  zero-initialised tentative definition. Emission requests a global as
  `.comm name, size, align`, with no storage of its own (so that the link
  allocates it or preempts it by a strong definition), when it is marked,
  of external linkage and has an `init` (`X64.isComm`). Its `init`
  is the tentative definition's zero initialisation (C17 6.9.2p2), the
  record of the unit's startup block; the code reads the object the link
  resolves the name to, whose bytes a strong provider may give. -/
  common : Bool := false
  deriving Repr

/-- A function the unit declares but does not define, with its
signature (an external function, or another unit's), and whether it is
variadic (its signature then has the named parameters only; a call passes
them and any number of others, `ExtSigOK`). -/
structure FuncDecl where
  name : SymRef
  sig : Sig
  variadic : Bool
  deriving Repr

/-- A call's signature `sig` agrees with the declaration `d`: it is
`d`'s, or, for a variadic `d`, it has `d`'s result and starts with `d`'s
parameters (the named ones; the call's others are the trailing
arguments, C17 6.5.2.2p7), its marks of pointers to functions included
(`Sig.fnParams`, `Sig.fnRet`; the declaration's marks are literally the
call's at its parameters), so that a variadic `FP pick(int, ...)` is not
called as an `int *pick(int, ...)` (6.7.6.3p15). -/
def DeclSigOK (d : FuncDecl) (sig : Sig) : Prop :=
  if d.variadic then
    d.sig.params <+: sig.params ∧ d.sig.ret = sig.ret ∧
      d.sig.fnParams = sig.fnParams.take d.sig.params.length ∧ d.sig.fnRet = sig.fnRet
  else d.sig = sig

/-- **An external call agrees with the declarations.** A call of the
environment's function `sym` with signature `sig` agrees with every
declaration of `sym` with external linkage in the units (`decls`, one
list per unit; `DeclSigOK`: it has the declaration's signature, or, for
a variadic declaration, its result and result mark, its parameters as a
prefix, and its parameters' marks equal to the call's at those
parameters). In C an external call is checked against the
environment's definition type `t` (`C.ExtCallOK`): every declaration is
compatible with `t` (C17 6.2.7p2), and so is the call's type (6.5.2.2p9);
the slice's declarations are prototyped or, without a prototype, have no
parameter list, lower as variadic (`Lower.declVariadic`) and are called
with no argument, and compatible prototyped types
lower to the same signature (`Proof.Common.sigOf?_compat`), so a call
that breaks this is undefined in C too (`Proof.Common.extSigOK_of_extCallOK`). -/
def ExtSigOK (decls : List (List FuncDecl)) (sym : String) (sig : Sig) : Prop :=
  ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := sym, internal := false } → DeclSigOK d sig

/-- A translation unit. -/
structure Unit where
  /-- The frontend's target name (`LeanCFrontend.Target.name`). -/
  target : String
  /-- The symbols of the C unit, in the C semantics' order (its globals,
  then its functions: `C.unitSyms`, `Lower.unitRefs`): those it defines,
  those it declares and uses (`C.usedSyms`), and those it declares and
  the link retains (`Lower.unit`'s `keep`, `C.Linked.retained`). A
  declaration the unit neither uses nor retains is none. The symbols of linked `Lc` units are therefore
  those of the C units, in the same order, and block `i` of the startup
  memory is the same symbol for both (`C.InitMem`). -/
  syms : List SymRef := []
  /-- The symbols of the unit's string literals (`.str.N`, the C unit's
  `strings`, in order), each also a read-only global of the unit with
  internal linkage. Their blocks follow every unit's symbols' (`Lc.syms`,
  as `C.Linked.statics`). -/
  strs : List String := []
  globals : List Global
  decls : List FuncDecl
  funcs : List Func
  /-- The unit's external symbols that have a `visibility` attribute, the
  default (`false`) or hidden (`true`): emission's input for the
  visibility of a definition's ELF symbol (`Emit.visOf`) and of an
  undefined symbol the emitted code or data still refers to
  (`Emit.undefVis`; one whose every use was discarded stays default).
  Nothing else reads it. -/
  visAttrs : List (String × Bool) := []
  deriving Repr

/-! ### Well-formedness (`Lc.Ok`)

What is not structural, stated and decided (PLAN.md, *Typed intermediate
languages*: invariants that are not structural are stated explicitly and
checked): every `exit` leaves only enclosing constructs; every slot
declaration has a positive alignment, and every slot the parameters or a
`scope` bind is declared and is bound once, so that a slot has at most
one live instance (which lets the memory bridge give it a static frame
offset); calls and returns agree with their signatures. A slot an
expression names is not checked here (naming an undeclared one is the
instruction's undefined behaviour; after linearisation,
`ShapeExtra.check` asks every slot a block names to be declared), and a temporary is identified with its type
(`ATemp`), so one number at two types is two temporaries (`Func.check`). -/

/-- The slots an expression names. -/
def _root_.VerifiedCC.IR.Expr.slotRefs : {t : Sty} → Expr t → List SlotId
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null => []
  | _, .slot s => [s]
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => a.slotRefs ++ b.slotRefs
  | _, .un _ a | _, .lnot a | _, .conv a => a.slotRefs
  | _, .fconst _ => []
  | _, .fcmp _ a b => a.slotRefs ++ b.slotRefs
  | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => a.slotRefs

/-- The temporaries an expression reads, with their types. -/
def _root_.VerifiedCC.IR.Expr.temps : {t : Sty} → Expr t → List (Nat × Sty)
  | t, .temp x => [(x.idx, t)]
  | _, .const _ | _, .sym _ | _, .null | _, .slot _ => []
  | _, .bin _ a b | _, .shift _ a b | _, .cmp _ a b => a.temps ++ b.temps
  | _, .un _ a | _, .lnot a | _, .conv a => a.temps
  | _, .fconst _ => []
  | _, .fcmp _ a b => a.temps ++ b.temps
  | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => a.temps

def _root_.VerifiedCC.IR.Callee.slotRefs : Callee → List SlotId
  | .direct _ => []
  | .indirect p => p.slotRefs

def _root_.VerifiedCC.IR.Callee.temps : Callee → List (Nat × Sty)
  | .direct _ => []
  | .indirect p => p.temps

/-- The slots an instruction names. -/
def _root_.VerifiedCC.IR.Instr.slotRefs : Instr → List SlotId
  | .set _ e => e.slotRefs
  | .load _ p _ _ | .ptrToInt _ p | .ptrTruth _ p => p.slotRefs
  | .store p v _ | .init p v _ => p.slotRefs ++ v.slotRefs
  | .ptrAdd _ p k _ _ => p.slotRefs ++ k.slotRefs
  | .ptrCmp _ _ p q | .ptrDiff _ p q _ | .copy p q _ _ | .vaCopy p q => p.slotRefs ++ q.slotRefs
  | .intToPtr _ e => e.slotRefs
  | .call _ f _ args => f.slotRefs ++ args.flatMap (·.2.slotRefs)
  | .farith _ _ a b => a.slotRefs ++ b.slotRefs
  | .fconv _ a => a.slotRefs
  | .vload _ p _ _ => p.slotRefs
  | .vstore p v _ => p.slotRefs ++ v.slotRefs
  | .ptrAddDyn _ p k _ st => p.slotRefs ++ k.slotRefs ++ st.slotRefs
  | .ptrDiffDyn _ p q st => p.slotRefs ++ q.slotRefs ++ st.slotRefs
  | .aload _ p _ _ _ => p.slotRefs
  | .astore p v _ _ | .armw _ _ p v _ _ _ => p.slotRefs ++ v.slotRefs
  | .afence _ | .asfence _ => []
  | .vaStart p | .vaEnd p | .vaArg _ p _ => p.slotRefs
  | .bfload _ p _ _ => p.slotRefs
  | .bfstore p v _ _ _ => p.slotRefs ++ v.slotRefs

/-- The temporaries an instruction reads or writes, with their types. -/
def _root_.VerifiedCC.IR.Instr.temps : Instr → List (Nat × Sty)
  | .set (t := t) x e => (x.idx, t) :: e.temps
  | .load (t := t) x p _ _ => (x.idx, t) :: p.temps
  | .store p v _ | .init p v _ => p.temps ++ v.temps
  | .ptrAdd x p k _ _ => (x.idx, .ptr) :: p.temps ++ k.temps
  | .ptrCmp x _ p q => (x.idx, .cint) :: p.temps ++ q.temps
  | .ptrDiff x p q _ => (x.idx, .offset) :: p.temps ++ q.temps
  | .ptrToInt (w := w) (s := s) x p => (x.idx, .int w s) :: p.temps
  | .intToPtr x e => (x.idx, .ptr) :: e.temps
  | .ptrTruth x p => (x.idx, .cint) :: p.temps
  | .copy d s _ _ | .vaCopy d s => d.temps ++ s.temps
  | .call dst f _ args => (dst.map fun d => (d.2.idx, d.1)).toList ++ f.temps ++ args.flatMap (·.2.temps)
  | .farith (f := f) x _ a b => (x.idx, .flt f) :: a.temps ++ b.temps
  | .fconv (f' := f') x a => (x.idx, .flt f') :: a.temps
  | .vload (t := t) x p _ _ => (x.idx, t) :: p.temps
  | .vstore p v _ => p.temps ++ v.temps
  | .ptrAddDyn x p k _ st => (x.idx, .ptr) :: p.temps ++ k.temps ++ st.temps
  | .ptrDiffDyn x p q st => (x.idx, .offset) :: p.temps ++ q.temps ++ st.temps
  | .aload (t := t) x p _ _ _ => (x.idx, t) :: p.temps
  | .astore p v _ _ => p.temps ++ v.temps
  | .armw (t := t) _ x p v _ _ _ => (x.idx, t) :: p.temps ++ v.temps
  | .afence _ | .asfence _ => []
  | .vaStart p | .vaEnd p => p.temps
  | .vaArg (t := t) x p _ => (x.idx, t) :: p.temps
  | .bfload (w := w) (s := s) x p _ _ => (x.idx, .int w s) :: p.temps
  | .bfstore p v _ _ _ => p.temps ++ v.temps

/-- A call agrees with its signature: the arguments have the parameter
types, the destination (if any) the result type. -/
def _root_.VerifiedCC.IR.Instr.sigOk : Instr → Bool
  | .call dst _ sig args => args.map (·.1) == sig.params &&
      (match dst with
       | some d => sig.ret == some d.1
       | none => true)
  | _ => true

/-- The slots a statement's expressions reference (`Expr.slotRefs`),
for diagnostics. The slots of lifetime operands are not listed: a
`scope`'s, and milestone 9's `dynAlloc`, `dynFree` and `dynExit` slots
(of `dynAlloc 3 n dims` only `n`'s and `dims`' references). -/
def Stmt.slotRefs : Stmt → List SlotId
  | .skip | .exit _ | .ret none | .trap => []
  | .instr i => i.slotRefs
  | .seq a b => a.slotRefs ++ b.slotRefs
  | .ite c a b => c.slotRefs ++ a.slotRefs ++ b.slotRefs
  | .block b | .loop b | .scope _ b => b.slotRefs
  | .ret (some e) => e.2.slotRefs
  | .goto _ _ => []
  | .label _ b | .case _ _ _ b | .dflt _ b => b.slotRefs
  | .switch e b => e.slotRefs ++ b.slotRefs
  | .dynAlloc _ n dims => n.slotRefs ++ dims.flatMap (·.slotRefs)
  | .alloca _ n => n.slotRefs
  | .callMem _ f _ _ _ args => f.slotRefs ++ args.flatMap (·.2.slotRefs)
  | .endFull => []
  | .dynFree _ => []
  | .dynExit _ j => j.slotRefs

/-- The temporaries a statement mentions, with their types. -/
def Stmt.temps : Stmt → List (Nat × Sty)
  | .skip | .exit _ | .ret none | .trap => []
  | .instr i => i.temps
  | .seq a b => a.temps ++ b.temps
  | .ite c a b => c.temps ++ a.temps ++ b.temps
  | .block b | .loop b | .scope _ b => b.temps
  | .ret (some e) => e.2.temps
  | .goto _ _ => []
  | .label _ b | .case _ _ _ b | .dflt _ b => b.temps
  | .switch e b => e.temps ++ b.temps
  | .dynAlloc _ n dims => n.temps ++ dims.flatMap (·.temps)
  | .alloca x n => (x.idx, .ptr) :: n.temps
  | .callMem dst f _ _ _ args => (dst.idx, .ptr) :: f.temps ++ args.flatMap (·.2.temps)
  | .endFull => []
  | .dynFree _ => []
  | .dynExit _ j => j.temps

/-- The slots the statement's `scope`s allocate, each occurrence. -/
def Stmt.binders : Stmt → List SlotId
  | .skip | .exit _ | .ret _ | .instr _ | .callMem .. | .endFull | .goto _ _ | .trap | .dynAlloc .. | .dynFree _ | .alloca .. => []
  | .seq a b | .ite _ a b => a.binders ++ b.binders
  | .block b | .loop b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b | .dynExit _ b => b.binders
  | .scope ss b => ss ++ b.binders

/-- A jump: what a `dynExit` wraps (`exit`, `goto` or `ret`). -/
def Stmt.isJump : Stmt → Bool
  | .exit _ | .goto _ _ | .ret _ => true
  | _ => false

/-- Every `exit` leaves only enclosing `block`s and `loop`s (`depth` of
them enclose the statement); every call agrees with its signature; every
`return` returns a value of the result type `ret` (none for `void`); a
`dynExit`'s `j` is a jump (`exit`, `goto` or `ret`, docs/design/VLA.md
section 4.1), so not another `dynExit`. -/
def Stmt.check (ret : Option Sty) (depth : Nat) : Stmt → Bool
  | .skip => true
  | .instr i => i.sigOk
  | .seq a b | .ite _ a b => a.check ret depth && b.check ret depth
  | .block b | .loop b => b.check ret (depth + 1)
  | .switch (w := w) (s := sg) _ b => b.check ret (depth + 1) &&
      b.caseCands.all fun c => caseFits w sg c.2.caseRange.1 && caseFits w sg c.2.caseRange.2
  | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b => b.check ret depth
  | .exit n => decide (n < depth)
  | .ret v => v.map (·.1) == ret
  | .goto _ _ | .trap => true
  | .dynAlloc .. | .dynFree _ | .alloca .. => true
  -- Not yet linearised (Quake Q5 PR C2-low-2).
  | .callMem .. | .endFull => false
  | .dynExit _ j => j.isJump && j.check ret depth

/-- The dynamic slots a statement's `dynAlloc`, `dynFree` and `dynExit`
name. -/
def Stmt.dynSlots : Stmt → List SlotId
  | .dynAlloc s _ _ => [s]
  | .dynFree ss => ss
  | .dynExit ss j => ss ++ j.dynSlots
  | .seq a b | .ite _ a b => a.dynSlots ++ b.dynSlots
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => b.dynSlots
  | .skip | .instr _ | .callMem .. | .endFull | .exit _ | .ret _ | .goto _ _ | .trap | .alloca .. => []

/-- The declaration facts of the dynamic slots (docs/design/VLA.md
section 4.1): the identifiers of `slots` and `dyns` are distinct
together, and every `dynAlloc`, `dynFree` and `dynExit` names a declared
dynamic slot. With `Func.check`'s requirement that every slot a scope
binds is in `slots`, no `scope` names a dynamic slot
(`Func.scope_not_dyn`). -/
def Func.dynDeclsOk (f : Func) : Bool :=
  (f.slots.map (·.id) ++ f.dyns.map (·.id)).Nodup && f.body.dynSlots.all (· ∈ f.dyns.map (·.id))

/-- The checks of one function: its slot declarations are aligned
(`Func.dynDeclsOk` makes them distinct); its slot parameters and its
scopes' slots are declared slots, each bound once; its ABI parameter
list (`Func.paramTys`: the temp entry parameter's type, if it has one,
then the slot parameters') is the signature's; its body passes
`Stmt.check`; its labels are `0`, ..., `n - 1`, each once (the
linearised code's blocks of the labelled statements), and every `goto`
passes `Stmt.gotosOk`; its dynamic slots have the declaration facts of
`Func.dynDeclsOk`; and a variadic function has no temp entry parameter
(`Func.resParam`): the combination this IR supports so far, which the
passes and the back end are proved for (the gate that refuses a call in
to a variadic definition, `CallInTarget`, is a separate one). (Temporaries are identified with their types,
`ATemp`, so a number used at two types is two temporaries; and a slot
that is not declared has no instance, so naming one is undefined
behaviour of the instruction, not an ill-formed function. Neither is
checked here: `Expr.slotRefs` and `Stmt.temps` remain for diagnostics.) -/
def Func.check (f : Func) : Bool :=
  let ids := f.slots.map (·.id)
  let bound := f.params.map (·.1) ++ f.body.binders
  f.dynDeclsOk && f.slots.all (0 < ·.align) &&
  bound.Nodup && bound.all (· ∈ ids) &&
  f.paramTys == f.sig.params &&
  f.body.check f.sig.ret 0 &&
  f.body.labels.Nodup && f.body.labels.all (· < f.body.labels.length) &&
    (List.range f.body.labels.length).all (· ∈ f.body.labels) && Stmt.gotosOk f.body [] f.body &&
  (f.resParam.isNone || f.va.isNone)

/-- A statement has no dynamic statement of milestone 9 (`dynAlloc`,
`dynFree`, `dynExit`, `alloca`) inside it. -/
def Stmt.isStatic : Stmt → Bool
  | .skip | .exit _ | .ret _ | .instr _ | .callMem .. | .endFull | .goto _ _ | .trap => true
  | .seq a b | .ite _ a b => a.isStatic && b.isStatic
  | .block b | .loop b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b | .scope _ b => b.isStatic
  | .dynAlloc .. | .dynFree _ | .dynExit .. | .alloca .. => false

/-- A static statement names no dynamic slot. -/
theorem Stmt.dynSlots_of_static : ∀ {s : Stmt}, s.isStatic = true → s.dynSlots = []
  | .skip, _ | .exit _, _ | .ret _, _ | .instr _, _ | .callMem .., _ | .endFull, _ | .goto _ _, _ | .trap, _ => rfl
  | .seq a b, h | .ite _ a b, h => by
    simp only [Stmt.isStatic, Bool.and_eq_true] at h
    simp [Stmt.dynSlots, dynSlots_of_static h.1, dynSlots_of_static h.2]
  | .block b, h | .loop b, h | .label _ b, h | .case _ _ _ b, h | .dflt _ b, h | .switch _ b, h
  | .scope _ b, h => by simp only [Stmt.isStatic] at h; simp [Stmt.dynSlots, dynSlots_of_static h]
  | .dynAlloc .., h | .dynFree _, h | .dynExit .., h | .alloca .., h => by simp [Stmt.isStatic] at h

/-- No `scope` of a checked function names a dynamic slot. -/
theorem Func.scope_not_dyn {f : Func} (h : f.check = true) :
    ∀ x ∈ f.params.map (·.1) ++ f.body.binders, x ∉ f.dyns.map (·.id) := by
  intro x hx hd
  simp only [Func.check, Func.dynDeclsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hnd := h.1.1.1.1.1.1.1.1.1.1.1
  have hb := h.1.1.1.1.1.1.1.2 x hx
  exact (List.nodup_append.1 hnd).2.2 x hb x hd rfl

/-- The checks of a unit: its functions' names are distinct, and each
function is well formed. -/
def Unit.check (u : Unit) : Bool :=
  (u.funcs.map (·.name)).Nodup && u.funcs.all Func.check

/-- **`Lc.Ok`**: the unit is well formed (`Unit.check`), the premise of
linearisation's totality (`Linearise.ok`). -/
def Ok (u : Unit) : Prop := u.check = true

instance (u : Unit) : Decidable (Ok u) := inferInstanceAs (Decidable (_ = true))


/-! ### Dynamic scoping (`Lc.DynScoped`, milestone 9)

docs/design/VLA.md section 4.1. The dynamic slots live at a point of a
function body form a stack, innermost first, determined by the
statement structure: a `dynAlloc s` pushes `s`, a `dynFree ss` pops `ss`.
`Stmt.dyn Λ T Δ s` follows `s` from the stack `Δ`, with `Λ` the stack at
each label and `T` the stacks at the ends of the enclosing `block`s,
`loop`s and `switch`es (innermost first, `exit n`'s targets), and gives
the stack where `s` falls through, or `none` if `s` breaks the
discipline:

* a `dynAlloc s` pushes a slot not on the stack;
* a `dynFree ss` pops exactly the top segment `ss` (innermost first);
* every way out of the sequence in which a `dynAlloc s` lies passes a
  `dynFree` or `dynExit` naming `s`: a compound statement (an `ite`'s
  arms, a `block`, `loop`, `scope` or `switch` body) falls through with
  the stack it started with; a jump (`exit`, `goto`, `ret`) needs its
  target's stack (`T`, `Λ`, `[]`), and a `dynExit ss j` pops the top
  segment `ss` on the way out of `j` (a jump falls through with the stack
  it started with: there is no fallthrough);
* a labelled statement has its label's stack `Λ l`, so every edge into
  it (the fallthrough, a `goto`, a `switch`'s dispatch to a `case` or
  `default` label) agrees;
* an `alloca` occurs where the stack is empty (V1, as `Cfg.DynOk`);
* each dynamic slot has at most one `dynAlloc` site (`Func.OneDynSite`,
  a conjunct of `Func.DynScoped`): the stacks name instances by their
  slots, which is sound only when a slot has one site.

The stack at each label is the stack at its position (`Stmt.labelStacks`,
`Func.dynLabels`), so `Func.DynScoped`, the function body running from
and falling through with the empty stack, is a computable predicate:
`decide` decides it. -/

/-- The stack where `s` falls through, from `Δ` before it, by the
structure only (`Stmt.dyn` without its checks). -/
def Stmt.dynOut (Δ : List SlotId) : Stmt → List SlotId
  | .seq a b => b.dynOut (a.dynOut Δ)
  | .label _ b | .case _ _ _ b | .dflt _ b => b.dynOut Δ
  | .dynAlloc s _ _ => s :: Δ
  | .dynFree ss => Δ.drop ss.length
  | _ => Δ

/-- The stack at each labelled statement of `s` (`label`, `case`,
`dflt`), from `Δ` before `s`, in order. -/
def Stmt.labelStacks (Δ : List SlotId) : Stmt → List (Nat × List SlotId)
  | .seq a b => a.labelStacks Δ ++ b.labelStacks (a.dynOut Δ)
  | .ite _ a b => a.labelStacks Δ ++ b.labelStacks Δ
  | .block b | .loop b | .scope _ b | .switch _ b => b.labelStacks Δ
  | .label l b | .case l _ _ b | .dflt l b => (l, Δ) :: b.labelStacks Δ
  | _ => []

/-- The stack a jump's target needs: `exit n`'s enclosing construct's
(`T`), `goto l`'s label's (`Λ`), and none for `ret`. -/
def Stmt.jumpStack (Λ : Nat → List SlotId) (T : List (List SlotId)) : Stmt → Option (List SlotId)
  | .exit n => T[n]?
  | .goto l _ => some (Λ l)
  | .ret _ => some []
  | _ => none

/-- The labels a `switch` body's dispatch can reach have the stack `Δ`:
its `case` labels (outside nested `switch`es), and the `default` label
the dispatch falls back to (`seek .dflt`, the first; a later `default`
is reached by fallthrough only). -/
def Stmt.switchStacks (Λ : Nat → List SlotId) (Δ : List SlotId) (b : Stmt) : Bool :=
  ((b.cands false).all fun p => match p.2 with
    | .case l .. => Λ l == Δ
    | _ => true) &&
  match seek .dflt b with
  | some (_, t) => Λ (t.labelId.getD 0) == Δ
  | none => true

/-- **The dynamic stack discipline**: the stack where `s` falls through,
from `Δ`, or `none` (see the section's description). -/
def Stmt.dyn (Λ : Nat → List SlotId) : List (List SlotId) → List SlotId → Stmt → Option (List SlotId)
  | _, Δ, .skip | _, Δ, .instr _ | _, Δ, .callMem .. | _, Δ, .endFull | _, Δ, .trap => some Δ
  | T, Δ, .seq a b => (a.dyn Λ T Δ).bind fun Δ₁ => b.dyn Λ T Δ₁
  | T, Δ, .ite _ a b => if a.dyn Λ T Δ = some Δ ∧ b.dyn Λ T Δ = some Δ then some Δ else none
  | T, Δ, .block b | T, Δ, .loop b => if b.dyn Λ (Δ :: T) Δ = some Δ then some Δ else none
  | T, Δ, .scope _ b => if b.dyn Λ T Δ = some Δ then some Δ else none
  | T, Δ, .switch _ b =>
    if b.dyn Λ (Δ :: T) Δ = some Δ ∧ b.switchStacks Λ Δ = true then some Δ else none
  | T, Δ, .exit n => if T[n]? = some Δ then some Δ else none
  | _, Δ, .ret _ => if Δ = [] then some Δ else none
  | _, Δ, .goto l _ => if Λ l = Δ then some Δ else none
  | T, Δ, .label l b | T, Δ, .case l _ _ b | T, Δ, .dflt l b => if Λ l = Δ then b.dyn Λ T Δ else none
  | _, Δ, .dynAlloc s _ _ => if s ∈ Δ then none else some (s :: Δ)
  | _, Δ, .dynFree ss => if ss <+: Δ then some (Δ.drop ss.length) else none
  | T, Δ, .dynExit ss j =>
    if ss <+: Δ ∧ j.jumpStack Λ T = some (Δ.drop ss.length) then some Δ else none
  | _, Δ, .alloca .. => if Δ = [] then some Δ else none

/-- The stacks of `ps` in an array indexed by label, the first entry of
each label winning (`List.lookup`'s choice). -/
def labelTable (ps : List (Nat × List SlotId)) : Array (List SlotId) :=
  ps.foldr (fun p a => a.setIfInBounds p.1 p.2) (Array.replicate ((ps.map (·.1)).foldr max 0 + 1) [])

theorem size_labelTable_fold (n : Nat) : ∀ ps : List (Nat × List SlotId),
    (ps.foldr (fun p a => a.setIfInBounds p.1 p.2) (Array.replicate n [])).size = n
  | [] => by simp
  | p :: ps => by simp [size_labelTable_fold n ps]

theorem labelTable_fold (n : Nat) : ∀ ps : List (Nat × List SlotId), (∀ p ∈ ps, p.1 < n) → ∀ l < n,
    ((ps.foldr (fun p a => a.setIfInBounds p.1 p.2) (Array.replicate n []))[l]?).getD [] = (ps.lookup l).getD []
  | [], _, l, hl => by simp [hl]
  | p :: ps, h, l, hl => by
    have ih := labelTable_fold n ps (fun q hq => h q (List.mem_cons_of_mem _ hq)) l hl
    simp only [List.foldr_cons]
    rw [Array.getElem?_setIfInBounds]
    by_cases he : p.1 = l
    · subst he; simp [size_labelTable_fold, hl, List.lookup]
    · have : (l == p.1) = false := by simpa [beq_iff_eq] using Ne.symm he
      simp [he, this, ih, List.lookup]

theorem labelTable_max_ge : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0
  | [], _, h => by cases h
  | y :: ys, x, h => by
    simp only [List.mem_cons] at h; simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (labelTable_max_ge ys x h) (Nat.le_max_right _ _)

theorem labelTable_getD (ps : List (Nat × List SlotId)) (l : Nat) :
    ((labelTable ps)[l]?).getD [] = (ps.lookup l).getD [] := by
  unfold labelTable
  by_cases hl : l < (ps.map (·.1)).foldr max 0 + 1
  · exact labelTable_fold _ ps (fun p hp => Nat.lt_succ_of_le (labelTable_max_ge _ _ (List.mem_map_of_mem hp))) l hl
  · rw [Array.getElem?_eq_none (by rw [size_labelTable_fold]; omega)]
    cases h : ps.lookup l with
    | none => rfl
    | some v =>
      exfalso; apply hl
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ps, p.1 = l := by
        clear hl; induction ps with
        | nil => simp at h
        | cons q qs ih =>
          unfold List.lookup at h
          split at h
          · rename_i hq; exact ⟨q, List.mem_cons_self .., (beq_iff_eq.mp hq).symm⟩
          · obtain ⟨p, hp, he⟩ := ih h; exact ⟨p, List.mem_cons_of_mem _ hp, he⟩
      exact Nat.lt_succ_of_le (labelTable_max_ge _ _ (List.mem_map_of_mem hp))

/-- The stacks of the labels, for constant-time lookup: an array indexed
by label (`labelTable`) when the labels are dense (the largest at most
`4 * n + 16` for `n` entries, as in a checked function, whose labels are
`0`, ..., `n - 1`), and the list itself otherwise, so that storage stays
proportional to the number of labels. -/
structure LabelTab where
  dense : Option (Array (List SlotId))
  stacks : List (Nat × List SlotId)

/-- Build the table of `ps` once. -/
def labelTab (ps : List (Nat × List SlotId)) : LabelTab where
  dense := if (ps.map (·.1)).foldr max 0 ≤ 4 * ps.length + 16 then some (labelTable ps) else none
  stacks := ps

/-- The stack at label `l`, `[]` for a label with none. -/
def LabelTab.get (t : LabelTab) (l : Nat) : List SlotId :=
  match t.dense with
  | some a => (a[l]?).getD []
  | none => (t.stacks.lookup l).getD []

theorem labelTab_get (ps : List (Nat × List SlotId)) (l : Nat) :
    (labelTab ps).get l = (ps.lookup l).getD [] := by
  unfold labelTab LabelTab.get
  split <;> rename_i h <;> split at h
  · cases h; exact labelTable_getD ps l
  · cases h
  · cases h
  · rfl

/-- The stack at label `l` of the function body (`Stmt.labelStacks`), from
its table (`labelTab`); `Func.dynLabels_eq` gives it as the list lookup.
The decision of `Func.DynScoped` (`Func.dynScopedB`) builds the table
once and passes `LabelTab.get` of it. -/
def Func.dynLabels (f : Func) : Nat → List SlotId := (labelTab (f.body.labelStacks [])).get

theorem Func.dynLabels_eq (f : Func) (l : Nat) : f.dynLabels l = ((f.body.labelStacks []).lookup l).getD [] :=
  labelTab_get _ l

/-- The slots of the `dynAlloc`s of `s`, one entry per allocation site:
`List.count x s.dynSites` is the number of sites of slot `x`. -/
def Stmt.dynSites : Stmt → List SlotId
  | .seq a b | .ite _ a b => a.dynSites ++ b.dynSites
  | .block b | .loop b | .scope _ b | .switch _ b | .label _ b | .case _ _ _ b | .dflt _ b => b.dynSites
  | .dynAlloc s _ _ => [s]
  | .dynExit _ j => j.dynSites
  | _ => []

/-- **Each dynamic slot has at most one allocation site** in the function
body. `Stmt.dyn` compares stacks of slots, so it identifies an instance
by its slot; with one site per slot, two equal stacks hold the same
instances (an instance of a slot is that one site's allocation, last
run). Legitimate reuse of a slot goes through its one site, run again
(a loop). -/
def Func.OneDynSite (f : Func) : Prop := f.body.dynSites.Nodup

instance (f : Func) : Decidable f.OneDynSite := inferInstanceAs (Decidable (List.Nodup _))

theorem Func.oneDynSite_iff (f : Func) : f.OneDynSite ↔ ∀ x, List.count x f.body.dynSites ≤ 1 :=
  List.nodup_iff_count

/-- **`Lc.DynScoped`** (docs/design/VLA.md section 4.1): the function body
keeps the dynamic stack discipline (`Stmt.dyn`), from the empty stack to
the empty stack, with the stacks of its labels at their positions, and
each dynamic slot has at most one allocation site (`Func.OneDynSite`,
so that a slot names one instance). A premise of `Linearise.correct`. -/
def Func.DynScoped (f : Func) : Prop := f.body.dyn f.dynLabels [] [] = some [] ∧ f.OneDynSite

/-- The decision of `Func.DynScoped`: the label table is built here, once,
and `Stmt.dyn` reads it through a closure over it. -/
def Func.dynScopedB (f : Func) : Bool :=
  let t := labelTab (f.body.labelStacks [])
  f.body.dyn t.get [] [] == some [] && decide f.OneDynSite

theorem Func.dynScopedB_iff (f : Func) : f.dynScopedB = true ↔ f.DynScoped := by
  simp [Func.dynScopedB, Func.DynScoped, Func.dynLabels]

instance (f : Func) : Decidable f.DynScoped := decidable_of_iff _ f.dynScopedB_iff

/-- Every function of the unit is `DynScoped`. -/
def Unit.DynScoped (u : Unit) : Prop := ∀ f ∈ u.funcs, f.DynScoped

instance (u : Unit) : Decidable u.DynScoped := inferInstanceAs (Decidable (∀ f ∈ u.funcs, _))

/-- In a statement with no dynamic statement, every label's stack is the
empty one. -/
theorem Stmt.labelStacks_static : ∀ (s : Stmt), s.isStatic = true → ∀ p ∈ s.labelStacks [], p.2 = []
  | .seq a b, h, p, hp => by
    simp only [Stmt.isStatic, Bool.and_eq_true] at h
    have ha : a.dynOut [] = [] := Stmt.dynOut_static a h.1
    simp only [Stmt.labelStacks, ha, List.mem_append] at hp
    exact hp.elim (a.labelStacks_static h.1 p) (b.labelStacks_static h.2 p)
  | .ite _ a b, h, p, hp => by
    simp only [Stmt.isStatic, Bool.and_eq_true] at h
    simp only [Stmt.labelStacks, List.mem_append] at hp
    exact hp.elim (a.labelStacks_static h.1 p) (b.labelStacks_static h.2 p)
  | .block b, h, p, hp | .loop b, h, p, hp | .scope _ b, h, p, hp | .switch _ b, h, p, hp =>
    b.labelStacks_static h p hp
  | .label _ b, h, p, hp | .case _ _ _ b, h, p, hp | .dflt _ b, h, p, hp => by
    simp only [Stmt.labelStacks, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rfl
    · exact b.labelStacks_static h p hp
  | .skip, _, p, hp | .instr _, _, p, hp | .exit _, _, p, hp | .ret _, _, p, hp | .goto _ _, _, p, hp
  | .trap, _, p, hp => by simp [Stmt.labelStacks] at hp
  | .dynAlloc .., h, _, _ | .dynFree _, h, _, _ | .dynExit .., h, _, _ | .alloca .., h, _, _ => by
    simp [Stmt.isStatic] at h
where
  /-- A static statement falls through with the stack it started with. -/
  Stmt.dynOut_static : ∀ (s : Stmt), s.isStatic = true → s.dynOut [] = []
    | .seq a b, h => by
      simp only [Stmt.isStatic, Bool.and_eq_true] at h
      simp only [Stmt.dynOut, Stmt.dynOut_static a h.1, Stmt.dynOut_static b h.2]
    | .label _ b, h | .case _ _ _ b, h | .dflt _ b, h => by
      simp only [Stmt.dynOut]; exact Stmt.dynOut_static b h
    | .skip, _ | .instr _, _ | .callMem .., _ | .endFull, _ | .exit _, _ | .ret _, _ | .goto _ _, _ | .trap, _ | .ite .., _ | .block _, _
    | .loop _, _ | .scope .., _ | .switch .., _ => rfl
    | .dynAlloc .., h | .dynFree _, h | .dynExit .., h | .alloca .., h => by simp [Stmt.isStatic] at h

/-- A checked statement with no dynamic statement keeps the discipline at
the empty stack, where every label and every enclosing construct has the
empty stack. -/
theorem Stmt.dyn_static {Λ : Nat → List SlotId} (hΛ : ∀ l, Λ l = []) :
    ∀ (s : Stmt) {r : Option Sty} (T : List (List SlotId)), (∀ Δ ∈ T, Δ = []) → s.isStatic = true →
      s.check r T.length = true → s.dyn Λ T [] = some []
  | .skip, _, _, _, _, _ | .instr _, _, _, _, _, _ | .callMem .., _, _, _, _, _ | .endFull, _, _, _, _, _ | .trap, _, _, _, _, _ | .ret _, _, _, _, _, _ => rfl
  | .goto l _, _, _, _, _, _ => by simp [Stmt.dyn, hΛ]
  | .exit n, _, T, hT, _, hc => by
    simp only [Stmt.check, decide_eq_true_eq] at hc
    have : T[n]? = some [] := by
      rw [List.getElem?_eq_getElem hc, hT _ (List.getElem_mem hc)]
    simp [Stmt.dyn, this]
  | .seq a b, _, T, hT, h, hc | .ite _ a b, _, T, hT, h, hc => by
    simp only [Stmt.isStatic, Stmt.check, Bool.and_eq_true] at h hc
    simp [Stmt.dyn, a.dyn_static hΛ T hT h.1 hc.1, b.dyn_static hΛ T hT h.2 hc.2]
  | .block b, _, T, hT, h, hc | .loop b, _, T, hT, h, hc => by
    simp only [Stmt.isStatic, Stmt.check] at h hc
    have := b.dyn_static hΛ ([] :: T) (by simpa using hT) h hc
    simp [Stmt.dyn, this]
  | .scope _ b, _, T, hT, h, hc => by
    simp only [Stmt.isStatic, Stmt.check] at h hc
    simp [Stmt.dyn, b.dyn_static hΛ T hT h hc]
  | .label _ b, _, T, hT, h, hc | .case _ _ _ b, _, T, hT, h, hc | .dflt _ b, _, T, hT, h, hc => by
    simp only [Stmt.isStatic, Stmt.check] at h hc
    simp [Stmt.dyn, hΛ, b.dyn_static hΛ T hT h hc]
  | .switch _ b, _, T, hT, h, hc => by
    simp only [Stmt.isStatic, Stmt.check, Bool.and_eq_true] at h hc
    have := b.dyn_static hΛ ([] :: T) (by simpa using hT) h hc.1
    have hs : b.switchStacks Λ [] = true := by
      simp only [Stmt.switchStacks, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun p _ => ?_, ?_⟩
      · split <;> simp [hΛ]
      · split <;> simp [hΛ]
    simp [Stmt.dyn, this, hs]
  | .dynAlloc .., _, _, _, h, _ | .dynFree _, _, _, _, h, _ | .dynExit .., _, _, _, h, _
  | .alloca .., _, _, _, h, _ => by simp [Stmt.isStatic] at h

theorem lookup_mem' {β : Type} : ∀ {xs : List (Nat × β)} {l : Nat} {b : β}, xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, l, b, h => by
    by_cases hk : l = k
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have hb' : (l == k) = false := by simpa using hk
      simp only [List.lookup, hb'] at h
      exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- A static statement has no dynamic-slot allocation site (a `callMem`
allocates its result object, but is no such site). -/
theorem Stmt.dynSites_of_static : ∀ {s : Stmt}, s.isStatic = true → s.dynSites = []
  | .skip, _ | .exit _, _ | .ret _, _ | .instr _, _ | .callMem .., _ | .endFull, _ | .goto _ _, _ | .trap, _ => rfl
  | .seq a b, h | .ite _ a b, h => by
    simp only [Stmt.isStatic, Bool.and_eq_true] at h
    simp [Stmt.dynSites, dynSites_of_static h.1, dynSites_of_static h.2]
  | .block b, h | .loop b, h | .label _ b, h | .case _ _ _ b, h | .dflt _ b, h | .switch _ b, h
  | .scope _ b, h => by simp only [Stmt.isStatic] at h; simp [Stmt.dynSites, dynSites_of_static h]
  | .dynAlloc .., h | .dynFree _, h | .dynExit .., h | .alloca .., h => by simp [Stmt.isStatic] at h

/-- **A checked function with no dynamic statement is `DynScoped`.** -/
theorem Func.dynScoped_static {f : Func} (hc : f.body.check f.sig.ret 0 = true) (h : f.body.isStatic = true) :
    f.DynScoped := by
  have hΛ : ∀ l, f.dynLabels l = [] := by
    intro l
    rw [Func.dynLabels_eq]
    cases hl : (f.body.labelStacks []).lookup l with
    | none => rfl
    | some Δ =>
      simp only [Option.getD_some]
      exact Stmt.labelStacks_static f.body h (l, Δ) (lookup_mem' hl)
  refine ⟨f.body.dyn_static hΛ [] (by simp) h hc, ?_⟩
  unfold Func.OneDynSite; rw [Stmt.dynSites_of_static h]; exact List.nodup_nil

end VerifiedCC.IR.Lc
