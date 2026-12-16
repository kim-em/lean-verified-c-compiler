/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Seq
import VerifiedCC.Backend.X64.Obj
import X86Asm.Encode.Lower

/-!
# Emission: the asm library's program and its Kraken model

Milestone 3 (`docs/design/COMPILER-ARCH.md`, *Assignment and emission*).
Given an `Mx` unit and an assignment per function, emission lays out
each frame (`frameOf`, `Backend/X64/Frame.lean`), emits each function
(label, prologue, a jump to the entry block, the blocks with each
instruction's and terminator's Kraken sequence (`Backend/X64/Seq.lean`),
the trampolines of conditional branches with edge arguments, an end
label), lays out the unit's data from its `DataItem`s, and builds both

* the asm library's `Program`: `.text`, `.rodata`, `.data`, `.bss`, each
  opened by a start label (a local symbol, kept in the symbol table, by
  which the driver finds the section's placement), the symbol table
  (functions and objects with their binding, type, size and alignment;
  the undefined names the unit refers to), and
* its model: the same sections as sized Kraken directives
  (`ObjSection`), with each instruction's size the asm library's encoder's
  (`Encode.encode`, near form; no emitted instruction is relaxable, so
  this is the size in the object) and the alignment padding of the data
  as zero fill, together with the unit's global symbol definitions.

Both come from one list of `EItem`s per section, so they cannot drift
apart. The asm library's checker (`Program.check`) is then run, and its
failure is emission's one error branch (`emit_check`, to prove: it never
fails on an `Mx.Ok` unit).

Data: a defined object goes to `.rodata` if read-only and holding no
address, else to `.bss` if every item is zero fill, else to `.data`, aligned to its alignment and
padded with zeros to its size. Integers and floating-point bit patterns
are bytes, little-endian; an address is an 8-byte word `sym + offset`.
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Target
open VerifiedAsm (Item Symbol Section SectionName)

/-! ### Items -/

/-- An item of a section, from which both the program's item and the
model's directive are made. -/
inductive EItem where
  | dir (d : Directive)
  | zero (n : Nat)
  /-- Pad to a multiple of `2 ^ k` (only in data sections). -/
  | align (k : Nat)

/-- The size of an instruction: the encoder's (near branches; every
emitted instruction encodes, `Proof/Emit` tests; a failure would make
the linked-image check reject the image, never a wrong model). -/
def instrSize (i : _root_.Instr) : Nat :=
  match X86Asm.Encode.encode i .near with
  | .ok f => f.size
  | .error _ => 0

def dirSize : Directive → Nat
  | .instr i => instrSize i
  | .label _ => 0
  | .byteArray b => b.size
  | .word n _ => n

/-- The program items and the model's directives of a list of items, from
section offset `pos`. -/
def EItem.lower : Nat → List EItem → List (Item X86Asm.x86_64) × List Link.SDir
  | _, [] => ([], [])
  | pos, e :: es =>
    let (it, sd, n) : Item X86Asm.x86_64 × Link.SDir × Nat := match e with
      | .dir d => (.kraken d, ⟨d, dirSize d⟩, dirSize d)
      | .zero n => (.zero n, Link.blank n, n)
      | .align k =>
        let pad := (2 ^ k - pos % 2 ^ k) % 2 ^ k
        (.align k .explicit, Link.blank pad, pad)
    let (its, sds) := EItem.lower (pos + n) es
    (it :: its, sd :: sds)

def EItem.ofCode (c : Code) : List EItem := c.map .dir

/-! ### Functions -/

/-- The code of one function: its label, prologue, a jump to the entry
block, its blocks, its trampolines, its end label. -/
def emitFunc (o : Opts) (fi : Nat) (f : Mx.Func) (a : Assignment) : Code :=
  let c : SCtx := { fr := Frame.ofFunc f a, a, o, fi,
                    params := fun l => ((f.blocks.lookup l).map (·.params)).getD [] }
  let (blocks, tramps, _) := f.blocks.foldl (fun (acc : Code × Code × Nat) (l, b) =>
    let (bs, ts, n) := acc
    let (tc, tt) := c.term n b.term
    (bs ++ [.label (blockLabel o fi l)] ++ b.body.flatMap c.instr ++ tc, ts ++ tt, n + 2)) ([], [], 0)
  [.label (symLabel o f.name)] ++ prologue c.toFCtx f.params ++ jumpTo (blockLabel o fi f.entry) ++
    blocks ++ tramps ++ [.label (endLabel o fi)]

/-! ### Data -/

/-- Whether the name `n` an initialiser of unit `u` refers to has internal
linkage, decided as the C semantics resolves it (`C.declLinkage`, used by
`C.Linked.resolve`): by the first of the unit's objects named `n`, and
otherwise by its function named `n` (a definition or a declaration). A
name the unit uses keeps every object entry of that name (`Lower.unit`),
in order, so the first is the source's first. -/
def refInternal (u : Mx.Unit) (n : String) : Bool :=
  match u.globals.find? (·.name.name == n) with
  | some g => g.name.internal
  | none => match u.funcs.find? (·.name.name == n) with
    | some f => f.name.internal
    | none => match u.decls.find? (·.name.name == n) with
      | some d => d.name.internal
      | none => false

/-- The label of a name an initialiser refers to: qualified if it
resolves to one of the unit's internal symbols (`refInternal`). -/
def refLabel (o : Opts) (u : Mx.Unit) (n : String) : String :=
  symLabel o { name := n, internal := refInternal u n }

def dataItem (o : Opts) (u : Mx.Unit) : CFrontend.Ast.DataItem → EItem
  | .zeros n => .zero n
  | .int w v => .dir (.byteArray (VerifiedAsm.Item.leBytes w v))
  | .float32 b => .dir (.byteArray (VerifiedAsm.Item.leBytes 4 b.toNat))
  | .float64 b => .dir (.byteArray (VerifiedAsm.Item.leBytes 8 b.toNat))
  -- The 10 bytes of the x87 pattern, then the 6 zero bytes of its slot.
  | .float80 b => .dir (.byteArray (VerifiedAsm.Item.leBytes 16 b.toNat))
  | .float128 b => .dir (.byteArray (VerifiedAsm.Item.leBytes 16 b.toNat))
  | .addr s off =>
    let e : ConstExpr := if off < 0 then .sub (.label (refLabel o u s)) (.int64 (Int64.ofInt (-off)))
      else .add (.label (refLabel o u s)) (.int64 (Int64.ofInt off))
    .dir (.word 8 e)

def DataItem.size : CFrontend.Ast.DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .float80 _ | .float128 _ => 16
  | .addr _ _ => 8

/-- The initialiser holds an address (`DataItem.addr`): a word the
linker relocates, and in a PIE the loader too (`R_X86_64_RELATIVE`). -/
def hasAddr (items : Array CFrontend.Ast.DataItem) : Bool :=
  items.any fun i => match i with | .addr _ _ => true | _ => false

/-- Where a defined object goes: `.rodata` if read-only and holding no
address; else `.bss` if all zero; else `.data`. A read-only object
holding an address goes to `.data` (docs/design/CODE-MODELS.md, section
1): in a PIE the loader relocates its address words, which in `.rodata`
would be a text relocation. Lowering still marks it read-only, so the
units never store to it. -/
def globalKind (g : Lc.Global) (items : Array CFrontend.Ast.DataItem) : Link.SecKind :=
  if g.readOnly && !hasAddr items then .rodata
  else if items.all (fun i => match i with | .zeros _ => true | _ => false) then .bss
  else .data

/-- The items of one defined object: alignment, label, data, padding. -/
def emitGlobal (o : Opts) (u : Mx.Unit) (g : Lc.Global) (items : Array CFrontend.Ast.DataItem)
    (bss : Bool) : List EItem :=
  let len := (items.toList.map DataItem.size).sum
  let body := if bss then [EItem.zero len] else items.toList.map (dataItem o u)
  [.align (Nat.log2 g.align), .dir (.label (symLabel o g.name))] ++ body ++
    (if len < g.size then [.zero (g.size - len)] else [])

/-! ### The unit -/

def secName : Link.SecKind → SectionName
  | .text => .text | .rodata => .rodata | .data => .data | .bss => .bss

def secTag : Link.SecKind → String
  | .text => "text" | .rodata => "rodata" | .data => "data" | .bss => "bss"

/-- The start label of a section of the unit: a local symbol, unique to
the unit's tag. -/
def startLabel (o : Opts) (k : Link.SecKind) : String := s!"__vcc_{secTag k}.Lv{encTag o.unitTag}"

def binding (g : SymRef) : VerifiedAsm.Binding := if g.internal then .local else .global

/-- The alignment of the unit's section of kind `k`: the largest
`2 ^ Nat.log2 g.align` (the padding `emitGlobal` emits) of the objects
the unit defines there, `1` if none. -/
def secAlign (u : Mx.Unit) (k : Link.SecKind) : Nat :=
  (u.globals.filter fun g => g.init.any fun items => globalKind g items == k).foldl
    (fun a g => max a (2 ^ Nat.log2 g.align)) 1

/-- The emitted unit, before the check. -/
structure Emitted where
  asm : VerifiedAsm.Program X86Asm.x86_64
  sections : List ObjSection
  defs : List Link.SymDef
  frames : List (String × Bridge.FrameLayout)
  writable : List (String × Nat) := []

def emitUnit (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) : Emitted :=
  let codes := u.funcs.zipIdx.map fun (f, fi) => (f, emitFunc o fi f (alloc f))
  let text : List EItem := codes.flatMap fun (_, c) => EItem.ofCode c
  let defined := u.globals.filterMap fun g => g.init.map fun items => (g, items, globalKind g items)
  let dataOf (k : Link.SecKind) : List EItem :=
    (defined.filter (·.2.2 == k)).flatMap fun (g, items, _) => emitGlobal o u g items (k == .bss)
  let parts : List (Link.SecKind × List EItem) :=
    [(.text, text), (.rodata, dataOf .rodata), (.data, dataOf .data), (.bss, dataOf .bss)].filter
      (!·.2.isEmpty)
  let lowered := parts.map fun (k, es) => (k, EItem.lower 0 (.dir (.label (startLabel o k)) :: es))
  let sections : List (Section X86Asm.x86_64) := lowered.map fun (k, (its, _)) => { name := secName k, items := its }
  let model : List ObjSection := lowered.map fun (k, (_, sds)) =>
    { kind := k, start := startLabel o k, dirs := sds, align := secAlign u k }
  let funSyms : List Symbol := u.funcs.zipIdx.map fun (f, fi) =>
    { name := symLabel o f.name, binding := binding f.name, type := .function,
      definition := some (.atLabel (.untilLabel (endLabel o fi))) }
  let objSyms : List Symbol := defined.map fun (g, _, _) =>
    { name := symLabel o g.name, binding := binding g.name, type := .object,
      definition := some (.atLabel (.bytes g.size) (Nat.log2 g.align)) }
  let startSyms : List Symbol := parts.map fun (k, _) =>
    { name := startLabel o k, binding := .local, type := .notype, definition := some (.atLabel (.bytes 0)) }
  let definedNames := (funSyms ++ objSyms ++ startSyms).map (·.name)
  let refNames : List String :=
    (u.decls.map (symLabel o ·.name)) ++
    (u.globals.filter (·.init.isNone)).map (symLabel o ·.name) ++
    (defined.flatMap fun (_, items, _) => items.toList.filterMap fun
      | .addr s _ => some (refLabel o u s) | _ => none)
  let undefSyms : List Symbol := (refNames.eraseDups.filter (· ∉ definedNames)).map fun n =>
    { name := n, binding := .global }
  let defs : List Link.SymDef :=
    (codes.filter (!·.1.name.internal)).map (fun (f, c) =>
      { name := f.name.name, func := true, size := (c.map dirSize).sum }) ++
    (defined.filter (!·.1.name.internal)).map (fun (g, _, _) =>
      { name := g.name.name, func := false, size := g.size })
  { asm := { sections, symbols := funSyms ++ objSyms ++ startSyms ++ undefSyms }
    sections := model, defs
    frames := u.funcs.map fun f => (symLabel o f.name, frameOf f (alloc f))
    writable := (u.globals.filter (!·.readOnly)).map fun g => (symLabel o g.name, g.size) }

/-! ### The checks emission's correctness relies on -/

/-- A directive of the model the link places as the code runs it: an
instruction has a positive size (the encoder encoded it; `instrSize` is
`0` on failure), and a directive of size zero is inert (a label, empty
data, a zero-width word). -/
def dirPlaceable (d : Link.SDir) : Bool :=
  match d.directive with
  | .instr _ => decide (0 < d.size)
  | .label _ => true
  | .byteArray b => d.size != 0 || b.isEmpty
  | .word n _ => d.size != 0 || n == 0

/-- A defined object's alignment is a positive power of two (C17 6.2.8p4:
every valid alignment is), so that `emitGlobal`'s padding to
`2 ^ Nat.log2 g.align` aligns it to `g.align`. -/
def globalAlignOk (g : Lc.Global) : Bool :=
  g.init.isNone || (decide (0 < g.align) && 2 ^ Nat.log2 g.align == g.align)

/-- A return with a value returns one of the function's result width. -/
def retWidthOk (f : Mx.Func) : Mx.Term → Bool
  | .ret (some (w, _)) => f.sig.ret.map (fun t => (Mx.width t).n) == some w.n
  | _ => true

/-- A direct call of a function with internal linkage calls one the unit
defines (no other unit can: its label is unit-qualified). -/
def callResolved (u : Mx.Unit) : Mx.Instr → Bool
  | .call f _ _ => !f.internal || u.funcs.any (·.name == f)
  | _ => true

/-- A direct call of a function with external linkage the unit does not
define calls one it declares, with the declaration's widths: its
arguments' widths are the declaration's parameters', and its result's
the declaration's result's (`IfaceMx.callDecl`: the environment
intercepts the call at the declaration's widths, `Open.extOf`). The
lowering gives a direct call the signature of its function type
(`Lower.sigOf?`), which `Typed.calleeCompat` makes compatible with the
callee's declaration in the unit, and so of its lowered declaration's
signature; that every direct call passes is owed by `Emit.total`. -/
def callDeclared (u : Mx.Unit) : Mx.Instr → Bool
  | .call f args ret => f.internal || u.funcs.any (·.name == f) ||
      u.decls.any fun d => d.name == f && d.sig.params.map (fun t => (Mx.width t).n) == args.map (·.w.n) &&
        d.sig.ret.map (fun t => (Mx.width t).n) == ret.map (·.1.n)
  | _ => true

/-- A call passes at most six arguments (the argument registers). -/
def callArgsOk : Mx.Instr → Bool
  | .call _ args _ | .callInd _ args _ => decide (args.length ≤ argRegs.length)
  | _ => true

/-- **The checks emission's correctness relies on** beyond `Mx.Ok`
(`Proof/Emit/EmitChecks.lean`): every function has at most six
parameters (the argument registers; the source's `Bounds`), returns
values of its result width and calls only internal functions it defines,
every directive of the model is placeable (`dirPlaceable`), every call
passes at most six arguments (`callArgsOk`; `Bounds` bounds every call),
every direct call of an external function the unit does not define has
its declaration's widths (`callDeclared`), and every function the unit
declares has at most six parameters (the
declarations are those the unit uses, and slice 1 has no function
pointers, so each is called, and `Bounds` bounds the call) and no
floating type (emission passes everything in the INTEGER registers, so
a call of a floating external function would break the ABI; `Mx.Func.Ok`'s
`sigNoFlt` is the same for a defined function), every
defined object's alignment is a power of two (`globalAlignOk`), and no defined function has a
floating type in its signature (as `Mx.Func.Ok`'s `sigNoFlt`, checked
again here so that `emit` refuses such a unit on its own). Each
failure is an internal error, owed by `Emit.total`. -/
def unitChecks (u : Mx.Unit) (sections : List ObjSection) : Bool :=
  u.funcs.all (fun f => decide (f.params.length ≤ argRegs.length) &&
    f.blocks.all fun lb => lb.2.body.all (callResolved u) && retWidthOk f lb.2.term) &&
  (sections.all fun s => s.dirs.all dirPlaceable) &&
  u.funcs.all (fun f => f.blocks.all fun lb => lb.2.body.all callArgsOk) &&
  u.decls.all (fun d => decide (d.sig.params.length ≤ argRegs.length) &&
    (d.sig.params.all (!·.isFlt) && d.sig.ret.all (!·.isFlt))) &&
  u.globals.all globalAlignOk &&
  u.funcs.all (fun f => f.blocks.all fun lb => lb.2.body.all (callDeclared u)) &&
  u.funcs.all (fun f => f.sig.params.all (!·.isFlt) && f.sig.ret.all (!·.isFlt))

/-- Emit one unit. The error branches: the asm library's checker
rejects the program (`emit_check`: never, on an `Mx.Ok` unit), or the
unit fails `unitChecks`. -/
def emit (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) : Except CompileError Obj :=
  let e := emitUnit o u alloc
  if h : e.asm.check.isEmpty = true then
    if unitChecks u e.sections then
      .ok { asm := e.asm, checked := h, sections := e.sections, defs := e.defs, frames := e.frames,
            tag := o.unitTag, writable := e.writable }
    else
      .error (.internal "emit" "the unit fails emission's checks (unitChecks: at most six parameters, return widths, internal calls, encodable instructions, at most six arguments, declarations of at most six parameters, object alignments, declared calls, no floating signature)")
  else
    .error (.internal "emit" s!"the asm library's checker rejected the program ({e.asm.check.length} errors)")

/-- The labels an emitted unit's sections define. -/
def Obj.labels (o : Obj) : List String :=
  o.sections.flatMap fun s => s.dirs.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none

/-- The linked name of the symbol `s` of the units `objs` (in order): its
name for external linkage, `tag.name` for a symbol of unit `u` with tag
`tag` (`Open.localLabel`, Proof/Emit/Names.lean) if the unit defines that
label. A symbol of internal linkage the unit declares and does not define
(`static int f(void);`, unused: C11 6.9p3) has no name, so no address,
even if a foreign object happens to define a label of that spelling. -/
def Emit.symName (objs : List Obj) (s : C.Sym) : Option String :=
  match s.unit with
  | none => some s.name
  | some u => objs[u]?.bind fun o =>
    if (o.tag ++ "." ++ s.name) ∈ o.labels then some (o.tag ++ "." ++ s.name) else none

/-- The frame of the function `s`: from its unit's frames for a symbol of
a unit, from the first unit defining it for external linkage. -/
def Emit.frameOfSym (objs : List Obj) (s : C.Sym) : Option Bridge.FrameLayout :=
  match s.unit with
  | none => objs.findSome? (·.frames.lookup s.name)
  | some u => objs[u]?.bind fun o => o.frames.lookup (o.tag ++ "." ++ s.name)

/-- The flat layout of a linked program built from emitted units: symbols
at their linked addresses, each function's frame as emission laid it
out, the loader's stack. -/
def Emit.layout (L : Link.Linked) (objs : List Obj) (st : Link.Linked.Stack) : Bridge.FlatLayout where
  symAddr s := (Emit.symName objs s).bind fun n => (L.addr n).map (·.toBitVec.toNat)
  frame := Emit.frameOfSym objs
  stackLo := st.stackLo
  top := st.top

end VerifiedCC.Backend.X64
