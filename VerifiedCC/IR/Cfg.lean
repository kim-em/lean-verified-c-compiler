/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc

/-!
# `Cfg`: the control-flow-graph language

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Cfg*). The
target-neutral middle end: each function is a graph of basic blocks over
the shared instructions (`IR.Instr`), with explicit slot allocation and
release (`alloc`, `free`) in place of `Lc`'s scopes.

**Block parameters.** A block has typed parameters, and every edge
passes arguments to them, transferred simultaneously when the edge is
taken (loop back edges included). Milestone 3 produces only blocks
without parameters (temporaries are mutable). Milestone 7's SSA form is
this same language under the invariant `Cfg.Ssa` (each temporary
defined once, definitions dominating their uses at the use site, edge
arity and types matching), checked by a proved checker, so that SSA
construction, the SSA optimisations of milestone 8, and the memory bridge
all work on one syntax and one semantics.

Two semantics, one syntax (both open semantics of a list of units, with
the C semantics' events and environment):
* over block memory (`IR/Cfg/Sem.lean`, lane B): the C memory model,
  `C.Mem`, unchanged;
* over flat memory (`IR/Cfg/Flat.lean`, lane C): bytes, a machine stack
  and a frame layout (`Bridge.FlatLayout`). The memory bridge is the
  refinement between the two, for the same program.

Invariants that are not structural (labels defined once, edges to
defined blocks with matching arity and types, slots declared, the entry
block without parameters) are `Cfg.Ok`, decided by a checker with a
soundness proof (lane B).

Owner: lane B.
-/

namespace VerifiedCC.IR.Cfg

open VerifiedCC.IR

/-- An instruction of a basic block. -/
inductive Inst where
  | op (i : Instr)
  /-- Start the lifetimes of new instances of `slots`, in order
  (indeterminate contents): the automatic objects of one scope, as `Lc`'s
  `scope` and the C semantics' block entry allocate them together. -/
  | alloc (slots : List SlotId)
  /-- End the lifetimes of the current live instances of `slots`, in
  order: static or dynamic ones alike. -/
  | free (slots : List SlotId)
  -- Milestone 9: variable length arrays and `alloca` (docs/design/VLA.md
  -- section 4.2).
  /-- A new instance of the dynamic slot `s` (`Func.dyns`) of
  `vlaBytes n` bytes, as `Lc.Stmt.dynAlloc`: it becomes the slot's
  current instance and goes at the front of the live list; its declared
  type is the slot's template instantiated with the evaluated dimensions
  `dims` (ruling Q-D). -/
  | dynAlloc (s : SlotId) (n : Expr .size) (dims : List (Expr .size))
  /-- `x := __builtin_alloca(n)`, as `Lc.Stmt.alloca`: a new block of
  `vlaBytes n` bytes, appended at the end of the live list, after the
  parameters, so that successive `alloca` blocks die in allocation order
  after everything else when the activation returns. -/
  | alloca (x : Temp .ptr) (n : Expr .size)
  -- Quake Q5 PR C2-low-2a: calls whose result is returned in memory.
  /-- A call whose result is returned in memory, as `Lc.Stmt.callMem`:
  after the callee and the arguments, the call allocates the result
  object, `n` bytes at `al` (psABI §3.2.3), `dst` receives its address,
  and the activation keeps it among the objects `endFull` frees
  (`Act.tmps`); its address is passed first. `sig` is the callee's
  entry signature, a pointer first and as the result. -/
  | callMem (dst : Temp .ptr) (f : Callee) (sig : Sig) (n al : Nat) (args : List AExpr)
  /-- The end of a full expression, as `Lc.Stmt.endFull`: the result
  objects of the `callMem`s since the last `endFull` (`Act.tmps`) die. -/
  | endFull
  deriving Repr

/-- A form of a call whose result is returned in memory (`callMem`,
`endFull`), of Quake Q5 PR C2-low-2a. -/
def Inst.isMem : Inst → Bool
  | .callMem .. | .endFull => true
  | _ => false

/-- A dynamic allocation (`dynAlloc`, `alloca`), of milestone 9. -/
def Inst.isDyn : Inst → Bool
  | .dynAlloc .. | .alloca .. => true
  | _ => false

/-- A jump to a block, with the arguments for its parameters. -/
structure Edge where
  target : Label
  args : List AExpr
  deriving Repr

inductive Term where
  | jump (e : Edge)
  /-- To `t` if the integer is nonzero, else to `f`. -/
  | branch {w : Bits} {s : Bool} (c : Expr (.int w s)) (t f : Edge)
  /-- Return `v` (`none`: no value; in a function with a result, an
  indeterminate one, as falling off the end of a C function). The value
  is passed on while the activation's slot instances are alive, and then
  every instance still allocated dies (its open scopes, innermost first,
  then its parameters), as a C return does: so a pointer to a local
  can be returned to the environment, exposing it, exactly as in C.
  Linearisation therefore emits no `free` before a `ret`.

  `first`: the dynamic slots whose instances die first, in order, before
  the rest of the activation's instances (milestone 9, docs/design/VLA.md
  section 4.2): the live instances of `first` die first, in order, then
  the rest of the live instances in their order (`Step.retInternal`,
  `Step.retOut`). Checked `Lc` input (`Lc.Ok` excludes the dynamic
  forms) and the current source pipeline give `first = []`; a hand-built
  dynamic `Lc` input can give a nonempty one, through `dynExitTail` on a
  wrapped return. The flat semantics (`FStep`) steps only a `ret` with
  `first = []`, and selection's `ShapeExtra` admits only such a `ret`. -/
  | ret (v : Option AExpr) (first : List SlotId := [])
  /-- Trap (`Lc.Stmt.trap`): the program ends abnormally. -/
  | trap
  deriving Repr

structure Block where
  params : List ATemp
  body : List Inst
  term : Term
  deriving Repr

structure Func where
  name : SymRef
  sig : Sig
  slots : List SlotDecl
  /-- The tables interpreting the slots' types (`SlotDecl.type`): the
  target and the function's unit's composite and enum tables. -/
  tables : ObjTables := {}
  /-- The dynamic slots (milestone 9), as `Lc.Func.dyns`. -/
  dyns : List DynDecl := []
  /-- At entry the parameter slots are allocated and hold the arguments,
  as for `Lc`. -/
  params : List (SlotId × Sty)
  /-- The temp entry parameter, as `Lc.Func.resParam`: `some x` receives
  the first argument, before the slot parameters', in the temporary `x`,
  with no slot or block for it. -/
  resParam : Option ATemp := none
  /-- The size of a result returned in memory, as `Lc.Func.resBytes`: a
  return of the result object's address to the environment exposes the
  pointer fragments among the object's `n` bytes (`RetExpose`); a
  return with no value (`.void`) exposes nothing. -/
  resBytes : Option Nat := none
  /-- For a variadic definition, its named parameters' initial offsets,
  as `Lc.Func.va`. -/
  va : Option (Nat × Nat × Nat) := none
  entry : Label
  blocks : List (Label × Block)
  /-- The presumed source positions of the blocks' code, by label
  (`IR/Pos.lean`). No semantics reads it. -/
  pos : PosTable := []
  /-- The position of the function's definition (`IR/Pos.lean`: D1b2's
  rows before the first positioned code, the prologue). No semantics
  reads it. -/
  declPos : Option LinePos := none
  deriving Repr

/-- The label of the first entry of `pos`, in table order, that is not
the shape of the blocks: not a block's, a repeat of an earlier entry's
label, or with a body of a different length (`PosTable.misaligned`). -/
def Func.posMisaligned (f : Func) : Option Label :=
  f.pos.misaligned (f.blocks.map fun lb => (lb.1, lb.2.body.length))

/-- The function without its positions. -/
def Func.erasePos (f : Func) : Func := { f with pos := [], declPos := none }

/-- `pos` has the shape of the blocks (`IR/Pos.lean`). -/
def Func.posAligned (f : Func) : Bool := f.posMisaligned.isNone

/-- The parameters' types, in the order of the arguments: the temp entry
parameter's (`resTys`), then the slot parameters'. -/
def Func.paramTys (f : Func) : List Sty := resTys f.resParam ++ f.params.map (·.2)

/-- The arguments the slot parameters bind (`slotArgs`). -/
def Func.slotArgs {α : Type} (f : Func) (vs : List α) : List α := IR.slotArgs f.resParam vs

@[simp] theorem Func.slotArgs_nil {α : Type} (f : Func) : f.slotArgs ([] : List α) = [] := IR.slotArgs_nil _

/-- The parameters at the ABI boundary: their types, marked as the
signature marks pointers to functions (`Sig.fnParams`), which a call in
reads its arguments at. -/
def Func.abiParams (f : Func) : List AbiTy := abiTys f.paramTys f.sig.fnParams

@[simp] theorem Func.abiParams_ty (f : Func) : f.abiParams.map (·.ty) = f.paramTys := abiTys_ty _ _

/-- How a foreign symbol is referred to: called directly (`call`, from a
`call` reference), or its address named in an expression (`addr`, from a
`sym` reference). They are kept apart because, on the supported PLT path,
a direct call's relocation is what makes the linker give a shared-library
function its PLT entry, and an address use need not (a direct call beside
a foreign GOT use, which gives `.plt.got`, is a documented linker
restriction: docs/design/LINKING.md). The middle end's `imports` rule
(`Proof.Opt.Foreign`) is stated per kind, and so are the import
witnesses a prune records (`Unit.imports`). -/
inductive ForeignKind where
  | call
  | addr
  deriving DecidableEq, Repr, Hashable

structure Unit where
  target : String
  /-- Every symbol the unit declares or defines, in the C semantics'
  per-unit order (`Lc.Unit.syms`, copied by linearisation): its globals
  in source order, then all its functions in source order. Block `i` of
  the startup memory is symbol `i` of `Cfg.syms`, deduplicated across
  units as `C.Linked.syms` is. -/
  syms : List SymRef := []
  /-- The symbols of the unit's string literals (`Lc.Unit.strs`, copied
  by linearisation). -/
  strs : List String := []
  globals : List Lc.Global
  decls : List Lc.FuncDecl
  funcs : List Func
  /-- The unit's external symbols that have a `visibility` attribute, the
  default (`false`) or hidden (`true`): emission's input for the
  visibility of a definition's ELF symbol (`Emit.visOf`) and of an
  undefined symbol the emitted code or data still refers to
  (`Emit.undefVis`; one whose every use was discarded stays default).
  Nothing else reads it. -/
  visAttrs : List (String × Bool) := []
  /-- **The import witnesses** (milestone 9, docs/design/VLA.md section
  4.3; docs/design/OPT.md, *Imports are kept*): each (symbol, kind) pair
  that only blocks a prune (`Cfg.prune`) removed referred to, and that the
  unit does not define, so that the image keeps the relocation evidence
  the source body gave it. The middle end's `imports` rule
  (`Proof.Opt.Foreign`) counts them, so a later pass keeps them, and every
  pass carries the field (`{ g with funcs := … }`). No semantics reads
  it, and emission ignores it until milestone 9's PR 6a emits each as a
  local stub with a reference of its kind. -/
  imports : List (SymRef × ForeignKind) := []
  deriving Repr

end VerifiedCC.IR.Cfg
