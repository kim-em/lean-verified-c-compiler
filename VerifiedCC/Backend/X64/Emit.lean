/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Seq
import VerifiedCC.Backend.X64.Obj
import VerifiedCC.Backend.X64.Lines
import X86Asm.Encode.Lower
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# Emission: the asm library's program and its Kraken model

Milestone 3 (`docs/design/COMPILER-ARCH.md`, *Assignment and emission*).
Given an `Mx` unit and an assignment per function, emission lays out
each frame (`frameOf`, `Backend/X64/Frame.lean`), emits each function
(its alias in a PIC compile when it has external linkage, its label,
prologue, a jump to the entry block, the blocks with each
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
  (`Encode.encode`, near form; no emitted instruction is a
  `layoutBranch` or at the 32-bit address size, so this is the size
  `Object.Models` records; that GNU `as` emits that many bytes is an
  assumption, docs/TRUST.md, "Known imprecision of the sizes")
  and the alignment padding of the data as zero fill, together with the
  unit's global symbol definitions.

Both come from one list of `EItem`s per section, so they cannot drift
apart; the `.text` program items add the functions' CFI directives
(`funcItems`) and, when the unit is compiled with them (`Compile.Opts.debugLines`), their
line rows (`.loc` items, `funcLines`, with the program's file table,
`lineFiles`: D1b2, `Backend/X64/Lines.lean`), and with those erased they
are that list's items (`eraseLocs_textItems`, `eraseCfi_text`), which
the model passes over (`itemsModel`). The asm library's checker (`Program.check`) is then run, then
emission's checks (`unitChecks`), the absence of a section label of a
common symbol (`commLabelFree`), the distinctness of the symbol
definitions and the absence of dynamic-stack instructions (the interim
`Emit.NoDynForms`), in that order; each failure is an internal error (see `emit`). None
happens under the premises of `Proof.Emit.Emit.total'` (see it),
among them the checker's specification `CheckSpec` (proved by
`Proof.Emit.checkSpec`).

Data: a stored object (`stored`: one with storage in the object, not a
common symbol) goes to `.rodata` if read-only and holding no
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
  if layoutBranch i || !addr64 i then 0 else
  match X86Asm.Encode.encode i .near with
  | .ok f => f.size
  | .error _ => 0

/-- A directive's size: `dirSize?`'s, `0` where it has none (a refused
word; `unitChecks`' `dirPlaceable` then refuses the unit). -/
def dirSize : Directive → Nat
  | .instr i => instrSize i
  | .label _ => 0
  | .byteArray b => b.size
  | .word n e => if wordOk n e then n else 0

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

/-- The symbol references of the unit's functions (with their linkage), in
unit order. -/
def funcNames (u : Mx.Unit) : List SymRef := u.funcs.map Mx.Func.name

/-- The index `idxOf` of a symbol reference in `funcNames` is that of the
unit's first function with that symbol reference. -/
theorem funcNames_idxOf {m : Mx.Unit} {g : SymRef} (h : g ∈ funcNames m) :
    ∃ f, m.funcs[(funcNames m).idxOf g]? = some f ∧ f.name = g := by
  have hlt := List.idxOf_lt_length_of_mem h
  have hl : (funcNames m).length = m.funcs.length := by simp [funcNames]
  refine ⟨m.funcs[(funcNames m).idxOf g]'(hl ▸ hlt), by simp, ?_⟩
  have := List.getElem_idxOf hlt
  simp only [funcNames, List.getElem_map] at this
  exact this

/-- The alias label of function `fi`, if it has one (`hasAlias`). -/
def aliasCode (o : Opts) (fi : Nat) (f : Mx.Func) : Code :=
  if hasAlias o f.name then [.label (aliasLabel o fi)] else []

/-- The labels at the entry of function `fi`: its alias if it has one,
then its symbol's. -/
def entryLabels (o : Opts) (fi : Nat) (f : Mx.Func) : Code :=
  aliasCode o fi f ++ [.label (symLabel o f.name)]

/-- The context function `fi`, `f`, of a unit whose functions' symbol references are
`fns` is emitted in, under the assignment `a`. -/
def SCtx.ofFunc (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : SCtx :=
  { fr := Frame.ofFunc f a, a, o, fi, fns, params := fun l => ((f.blocks.lookup l).map (·.params)).getD [],
    rflt := f.rflt }

/-- The code of one function of a unit whose functions' symbol references are `fns`
(`funcNames`): its
entry labels, prologue, a jump to the entry block, its blocks, its
trampolines, its end label. -/
def emitFunc (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : Code :=
  let c := SCtx.ofFunc o fns fi f a
  let (blocks, tramps, _) := f.blocks.foldl (fun (acc : Code × Code × Nat) (l, b) =>
    let (bs, ts, n) := acc
    let (tc, tt) := c.term n b.term
    (bs ++ [.label (blockLabel o fi l)] ++ c.bodyFrom l 0 b.body ++ tc, ts ++ tt, n + 2)) ([], [], 0)
  entryLabels o fi f ++ (prologue c.toFCtx f.params f.pflt ++
    jumpTo (blockLabel o fi f.entry) ++ blocks ++ tramps ++ [.label (endLabel o fi)])

/-! ### Call frame information

Each function's `.text` items carry CFI directives (`.cfi_*`, absolute
forms only), from which the assembler writes the function's `.eh_frame`
entry, so that unwinders (`_Unwind_Backtrace`, `gdb`'s backtrace, C++
exceptions through C frames) can pass through its frame. They are not
in the model (`itemsModel` passes over them); the proofs cover only their
structure (`Emit.total`: operand ranges and nesting, and that erasing
them gives the model's items), not the CFA and register rules they state
(docs/TRUST.md, *Call frame information*).

The canonical frame address (CFA) is the frame base `B`, the caller's
`rsp` before its `call` (`Frame`). At the entry `rsp = B - 8`, the
psABI's initial rule (CFA `rsp + 8`, the return address at CFA - 8).
The rows:
* after each `sub rsp, k` of the prologue, `.cfi_def_cfa_offset` of the
  bytes below `B` so far, ending at the frame's `size`;
* after the store of each saved register at offset `o` below `B`,
  `.cfi_offset r, -o`;
* each epilogue is bracketed by `.cfi_remember_state` and, after its
  `ret`, `.cfi_restore_state`, so that the code after it has the body's
  rows; inside it, `.cfi_restore r` follows the reload of each saved
  register and `.cfi_def_cfa_offset` each `add rsp, k`.

A function past the backend's CFI limits (`cfiFits`: a CFA offset of
`2 ^ 31` or more, the asm library checker's bound, or code that might be
`2 ^ 31` bytes or more, this backend's) gets no CFI. -/

/-- The DWARF number of a register (x86-64 psABI, *DWARF Register Number
Mapping*). -/
def dwarfReg : Reg64 → Nat
  | .rax => 0 | .rdx => 1 | .rcx => 2 | .rbx => 3 | .rsi => 4 | .rdi => 5 | .rbp => 6 | .rsp => 7
  | .r8 => 8 | .r9 => 9 | .r10 => 10 | .r11 => 11 | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Program items of the Kraken directives of some code. -/
def krItems (c : Code) : List (Item X86Asm.x86_64) := c.map .kraken

/-- The items without their CFI directives. -/
def eraseCfi (its : List (Item X86Asm.x86_64)) : List (Item X86Asm.x86_64) :=
  its.filter fun | .cfi _ => false | _ => true

/-- `grow n` from a CFA offset `cur`, with a `.cfi_def_cfa_offset` after
each `sub rsp, k`. -/
def growCfi (cur n : Nat) : List (Item X86Asm.x86_64) :=
  if _h : n ≤ guardSize then
    (if n = 0 then [] else
      [.kraken (i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat n))))),
       .cfi (.defCfaOffset (cur + n)),
       .kraken (i64 (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))))])
  else
    [.kraken (i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat guardSize))))),
     .cfi (.defCfaOffset (cur + guardSize)),
     .kraken (i64 (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))))] ++
    growCfi (cur + guardSize) (n - guardSize)
termination_by n
decreasing_by unfold guardSize at *; omega

/-- `shrink n` from a CFA offset `cur`, with a `.cfi_def_cfa_offset`
after each `add rsp, k`. -/
def shrinkCfi (cur n : Nat) : List (Item X86Asm.x86_64) :=
  if _h : n ≤ shrinkMax then
    (if n = 0 then [] else
      [.kraken (i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat n))))),
       .cfi (.defCfaOffset (cur - n))])
  else
    .kraken (i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat shrinkMax))))) ::
      .cfi (.defCfaOffset (cur - shrinkMax)) :: shrinkCfi (cur - shrinkMax) (n - shrinkMax)
termination_by n
decreasing_by unfold shrinkMax at *; omega

/-- The prologue with its CFI. -/
def prologueCfi (c : FCtx) (params : List (Bits × Mx.VReg)) (fl : List Bool) : List (Item X86Asm.x86_64) :=
  growCfi 8 (c.fr.size - 8) ++
  c.fr.saves.flatMap (fun (r, o) => krItems (stRsp (c.fr.rspOff o) r) ++ [.cfi (.offset (dwarfReg r) (-(o : Int)))]) ++
  krItems (vaSpill c) ++
  krItems ((paramSrcs params fl).flatMap (paramMove c)) ++
  krItems ((stackParams params fl).zipIdx.flatMap fun ((w, v), j) => stackParamMove c w v (c.fr.size + 8 * j))

/-- The epilogue with its CFI, bracketed by `.cfi_remember_state` and
`.cfi_restore_state`. -/
def epilogueCfi (c : FCtx) : List (Item X86Asm.x86_64) :=
  .cfi .rememberState ::
  c.fr.saves.flatMap (fun (r, o) => krItems (ldRsp r (c.fr.rspOff o)) ++ [.cfi (.restore (dwarfReg r))]) ++
  shrinkCfi c.fr.size (c.fr.size - 8) ++ [.kraken (i64 (w := .W64) .ret), .cfi .restoreState]

/-- The items of `code`, with every occurrence of `E` (an epilogue) replaced
by `A` (the epilogue with its CFI). -/
def withEpilogues (E : Code) (A : List (Item X86Asm.x86_64)) : Code → List (Item X86Asm.x86_64)
  | [] => []
  | d :: ds =>
    if _h : E ≠ [] ∧ (d :: ds).take E.length = E then
      A ++ withEpilogues E A ((d :: ds).drop E.length)
    else .kraken d :: withEpilogues E A ds
termination_by c => c.length
decreasing_by
  · have : 0 < E.length := List.length_pos_iff.mpr _h.1
    simp only [List.length_drop, List.length_cons]; omega
  · simp

/-- Whether a function gets CFI (the backend's CFI limits): its frame's
size, the largest CFA offset, is below `2 ^ 31` (the asm library
checker's `badCfiOffset` bound), and its code, at 15 bytes (the longest
instruction) per directive, is below `2 ^ 31` bytes (this backend's own
bound, so that the FDE's signed 32-bit range covers it). -/
def cfiFitsN (size len : Nat) : Bool :=
  decide (size < 2 ^ 31) && decide (15 * len < 2 ^ 31)

@[inherit_doc cfiFitsN]
def cfiFits (c : FCtx) (code : Code) : Bool := cfiFitsN c.fr.size code.length

/-- The program items of function `fi`: its code (`emitFunc`), with its
CFI if it fits (`cfiFits`). -/
def funcItems (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : List (Item X86Asm.x86_64) :=
  let code := emitFunc o fns fi f a
  let c := (SCtx.ofFunc o fns fi f a).toFCtx
  let pre := entryLabels o fi f
  let pro := prologue c f.params f.pflt
  if cfiFits c code then
    krItems pre ++ [.cfi .startproc] ++ prologueCfi c f.params f.pflt ++
      withEpilogues (epilogue c) (epilogueCfi c) (code.drop (pre.length + pro.length)) ++ [.cfi .endproc]
  else krItems code

/-! ### Line rows

Milestone 11, D1b2 (`Backend/X64/Lines.lean`): when the unit is compiled
with them (`Compile.Opts.debugLines`), each function's items get their `.loc` rows
(`funcLines`) and the program its file table (`lineFiles`). -/

/-- The positions of the directives of function `fi`'s code
(`emitFunc`), one each, in order: every directive of the code of an
instruction of a block's body has its `Mx` instruction's position
(`Mx.Func.pos`; a volatile access's label, `SCtx.instrAt`, is one of
them and takes a slot, though `locate` emits no `.loc` for a label), a
terminator's code has the terminator's, and the rest (the entry labels, the prologue, the
jump to the entry block, the block labels, the trampolines, the end
label) has none, for a function whose blocks have distinct labels (as
a well-formed one's do). A function whose table is not the shape of its
blocks (`Mx.Func.posAligned`) has no positions at all. -/
def codePos (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : List (Option LinePos) :=
  if f.posAligned then
    let c := SCtx.ofFunc o fns fi f a
    let t := f.pos.index
    let (blocks, tramps, _) := f.blocks.foldl (fun (acc : List (Option LinePos) × List (Option LinePos) × Nat) (l, b) =>
      let (bs, ts, n) := acc
      let (tc, tt) := c.term n b.term
      (bs ++ [none] ++ (b.body.zip (t.bodyOf l b.body.length)).zipIdx.flatMap
          (fun ((i, p), j) => List.replicate (c.instrAt l j i).length p) ++
        List.replicate tc.length (t.termOf l), ts ++ List.replicate tt.length none, n + 2)) ([], [], 0)
    List.replicate ((entryLabels o fi f).length + (prologue c.toFCtx f.params f.pflt).length +
      (jumpTo (blockLabel o fi f.entry)).length) none ++ blocks ++ tramps ++ [none]
  else []

/-- The presumed file names of a unit's positions under the debug prefix
maps `maps` (`Target.mapName`) that the file table can hold (`fileNameOk`, of
the mapped name), each once, in order of first appearance in the
functions in unit order: each function's definition's, then those of its
position table in table order, not code order (for a function whose
table is the shape of its blocks, `Mx.Func.posAligned`). -/
def lineFiles (maps : List (String × String)) (u : Mx.Unit) : List String :=
  (dedupNames (u.funcs.flatMap fun f =>
    (f.declPos.toList.map (·.file) ++
      if f.posAligned then f.pos.flatMap fun (_, bp) => (bp.body.filterMap id ++ bp.term.toList).map (·.file)
      else []).map (Target.mapName maps))).filter fileNameOk

/-- Function `fi`'s items `its` with their rows (`locate`), in a file
table of `n` entries indexed by `idx`, each position's name under the
unit's debug prefix maps (`mapPos`, `Compile.Opts.debugPrefixMap`): its
start row is its definition's position's, or, with none, the
placeholder's. -/
def funcLines (idx : Std.HashMap String Nat) (n : Nat) (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func)
    (a : Assignment) (its : List (Item X86Asm.x86_64)) : List (Item X86Asm.x86_64) :=
  locate ((f.declPos.map (rowOf idx n ∘ mapPos o.debugPrefixMap)).getD (n + 1, placeholderLine)) none
    ((codePos o fns fi f a).map (·.map (rowOf idx n ∘ mapPos o.debugPrefixMap))) its

/-- A `.loc` of the placeholder file, in a table of `n` entries. -/
def isPlaceholderLoc (n : Nat) : Item X86Asm.x86_64 → Bool
  | .loc f _ _ => f == n + 1
  | _ => false

/-- The file table of a `.text` section's items `text` whose rows were
made from table `tbl`: `tbl`, and the placeholder file if a row is
its. -/
def filesOf (tbl : List String) (text : List (Item X86Asm.x86_64)) : List String :=
  tbl ++ if text.any (isPlaceholderLoc tbl.length) then [placeholderFile] else []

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

def dataItem (o : Opts) (u : Mx.Unit) : LeanCFrontend.Ast.DataItem → EItem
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
  -- Not reached when compiling an intake-accepted unit: the intake refuses a
  -- label's address (`slice.label-address`), and `C.initItemBytes` gives
  -- such an item no bytes.
  | .labelAddr .. => .zero 8

/-- An address word (`dataItem`'s `.addr`) is one the model keeps
(`wordOk`: `label + addend`). -/
@[simp] theorem wordOk_add (l : Kraken.Label) (x : Int64) : wordOk 8 (.add (.label l) (.int64 x)) = true := rfl
@[simp] theorem wordOk_sub (l : Kraken.Label) (x : Int64) : wordOk 8 (.sub (.label l) (.int64 x)) = true := rfl

def DataItem.size : LeanCFrontend.Ast.DataItem → Nat
  | .zeros n => n
  | .int w _ => w
  | .float32 _ => 4
  | .float64 _ => 8
  | .float80 _ | .float128 _ => 16
  | .addr _ _ | .labelAddr .. => 8

/-- The initialiser holds an address (`DataItem.addr`): a word the
linker relocates, and in a PIE the loader too (`R_X86_64_RELATIVE`). -/
def hasAddr (items : Array LeanCFrontend.Ast.DataItem) : Bool :=
  items.any fun i => match i with | .addr _ _ => true | _ => false

/-- Where a stored object (`stored`) goes: `.rodata` if read-only and holding no
address; else `.bss` if all zero; else `.data`. A read-only object
holding an address goes to `.data` (docs/design/CODE-MODELS.md, section
1): in a PIE the loader relocates its address words, which in `.rodata`
would be a text relocation. Lowering still marks it read-only, so the
units never store to it. -/
def globalKind (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem) : Link.SecKind :=
  if g.readOnly && !hasAddr items then .rodata
  else if items.all (fun i => match i with | .zeros _ => true | _ => false) then .bss
  else .data

/-- The global is emitted as a common symbol (`.comm name, size, align`;
docs/design/COMMONS.md, section 2): one marked common
(`Lc.Global.common`), of external linkage, with an initialiser record
(`init`; a declaration marked common is no common symbol). The object
has no storage for it: the link allocates it, or a strong definition
preempts it. -/
def isComm (g : Lc.Global) : Bool := g.common && !g.name.internal && g.init.isSome

/-- The initialiser of the global's storage in the object: its `init`,
`none` for a declaration or a common symbol (`isComm`). -/
def stored (g : Lc.Global) : Option (Array LeanCFrontend.Ast.DataItem) :=
  if isComm g then none else g.init

theorem stored_some {g : Lc.Global} {items : Array LeanCFrontend.Ast.DataItem} (h : stored g = some items) :
    g.init = some items ∧ isComm g = false := by
  unfold stored at h; split at h
  · cases h
  · next hc => exact ⟨h, by simpa using hc⟩

theorem stored_of_not_comm {g : Lc.Global} (h : isComm g = false) : stored g = g.init := by
  simp [stored, h]

/-- The items of one defined object: alignment, label, data, padding. -/
def emitGlobal (o : Opts) (u : Mx.Unit) (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem)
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
  (u.globals.filter fun g => (stored g).any fun items => globalKind g items == k).foldl
    (fun a g => max a (2 ^ Nat.log2 g.align)) 1

/-- The emitted unit, before the check. -/
structure Emitted where
  asm : VerifiedAsm.Program X86Asm.x86_64
  sections : List ObjSection
  defs : List Link.SymDef
  frames : List (String × Bridge.FrameLayout)
  writable : List (String × Nat) := []
  vols : List (String × Link.VolAcc) := []

/-! ### The table of volatile accesses -/

/-- The volatile access an `Mx` instruction makes, if any: a `vload`'s
read, a `vstore`'s write, of its width in bytes. -/
def volAccOf : Mx.Instr → Option Link.VolAcc
  | .vload w _ _ => some { write := false, bytes := w.bytes }
  | .vstore w _ _ => some { write := true, bytes := w.bytes }
  | _ => none

/-- The entries of the instructions `is` of block `l` of function `fi`,
the first numbered `j`: each volatile access's label (`volLabel`, which
`SCtx.instrAt` puts just before its access instruction) with its
access (a `filterMap` over `zipIdx`, tail-recursive in the compiled
code; `blockVols_cons` is its recursion equation). -/
def blockVols (o : Opts) (fi : Nat) (l : IR.Label) (j : Nat) (is : List Mx.Instr) : List (String × Link.VolAcc) :=
  (is.zipIdx j).filterMap fun p => (volAccOf p.1).map fun acc => (volLabel o fi l p.2, acc)

theorem blockVols_cons (o : Opts) (fi : Nat) (l : IR.Label) (j : Nat) (i : Mx.Instr) (is : List Mx.Instr) :
    blockVols o fi l j (i :: is) =
      ((volAccOf i).map fun acc => (volLabel o fi l j, acc)).toList ++ blockVols o fi l (j + 1) is := by
  simp only [blockVols, List.zipIdx_cons, List.filterMap_cons]
  cases volAccOf i <;> rfl

/-- The table of a unit's volatile accesses (`Link.Component.vols`):
every volatile access of every block of every function, in code order. -/
def unitVols (o : Opts) (u : Mx.Unit) : List (String × Link.VolAcc) :=
  u.funcs.zipIdx.flatMap fun (f, fi) => f.blocks.flatMap fun (l, b) => blockVols o fi l 0 b.body

/-- The external symbols that have a `visibility` attribute, indexed
once per unit (`Mx.Unit.visAttrs`; the first entry of a name wins, as
`List.lookup`). -/
def visIndex (u : Mx.Unit) : Std.HashMap String Bool :=
  u.visAttrs.foldl (fun m (n, h) => if m.contains n then m else m.insert n h) {}

/-- The ELF visibility of the symbol of `g` (`defined`: the unit defines
it): its `visibility` attribute (`Mx.Unit.visAttrs`, through `visIndex`),
else, for an external definition, hidden under `Opts.hiddenDefault`
(`-fvisibility=hidden`), else the default. An internal symbol is local,
of the default visibility (GCC ignores the attribute on it; the asm
library's checker refuses a local symbol of another, `localVisibility`). -/
def visOf (o : Opts) (vi : Std.HashMap String Bool) (g : SymRef) (defined : Bool) : VerifiedAsm.Visibility :=
  if g.internal then .default else
    match vi[g.name]? with
    | some true => .hidden
    | some false => .default
    | none => if defined && o.hiddenDefault then .hidden else .default

/-- The external names an instruction refers to (an address's symbol, a
call's target): its symbolic operands, which become relocations when the
assembler leaves them unresolved (a call of a same-unit PIC alias is
resolved within the section). -/
def instrExtRefs : Mx.Instr → List String :=
  let addr (a : Mx.Addr) : List String := match a.base with
    | .sym g => if g.internal then [] else [g.name]
    | _ => []
  let opnd : Mx.Opnd → List String
    | .mem a => addr a
    | _ => []
  fun
  | .mov _ _ src | .movx _ _ _ src => opnd src
  | .store _ a src => addr a ++ opnd src
  | .lea _ a => addr a
  | .alu _ _ _ _ b | .shift _ _ _ _ b | .setcc _ _ _ _ b => opnd b
  | .call f _ _ => if f.internal then [] else [f.name]
  | .vload _ _ a => addr a
  | .vstore _ a src => addr a ++ opnd src
  | _ => []

/-- The external names the unit's code refers to, after optimisation
(`instrExtRefs`, and a branch's memory operand). A declaration whose
every use was discarded (`(void)&x`, C17 6.8.3p2) is none of them. -/
def codeExtRefs (u : Mx.Unit) : Std.HashSet String :=
  u.funcs.foldl (fun acc f => f.blocks.foldl (fun acc (_, b) =>
    let acc := b.body.foldl (fun acc i => acc.insertMany (instrExtRefs i)) acc
    match b.term with
    | .br _ _ _ (.mem a) _ _ => match a.base with
      | .sym g => if g.internal then acc else acc.insert g.name
      | _ => acc
    | _ => acc) acc) {}

/-- The references `undefVis` reads (`codeExtRefs` and the initialisers'
references `data`), computed once per unit, and only when the unit has a
hidden attribute (otherwise `undefVis` reads none). -/
def undefRefs (u : Mx.Unit) (data : List String) : Std.HashSet String :=
  if u.visAttrs.any (·.2) then (codeExtRefs u).insertMany data else {}

/-- The ELF visibility of the undefined symbol of label `n`: hidden when
the unit declares the external symbol `n` hidden and refers to it
(`refs`: the code's references, `codeExtRefs`, and its initialisers'),
else the default. An undefined symbol nothing refers to is inert, and
GNU ld requires a definition of an undefined hidden one even then, so it
stays default, as GCC, which emits none, links. (An internal symbol's
label is tag-qualified, `symLabel`, never a C identifier.) -/
def undefVis (vi : Std.HashMap String Bool) (refs : Std.HashSet String) (n : String) : VerifiedAsm.Visibility :=
  if vi[n]? == some true && refs.contains n then .hidden else .default

/-- The file table the unit's rows are made from: `lineFiles`, under the
unit's debug prefix maps (`Compile.Opts.debugPrefixMap`), when the unit
is compiled with line rows (`Compile.Opts.debugLines`), else none. -/
def lineTbl (o : Opts) (u : Mx.Unit) : List String := if o.debugLines then lineFiles o.debugPrefixMap u else []

/-- The items of the unit's `.text` section: its start label, then each
function's items (`funcItems`), with their rows when the unit is
compiled with them (`Compile.Opts.debugLines`; `funcLines`, from
`lineTbl`). -/
def textItems (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) : List (Item X86Asm.x86_64) :=
  let fns := funcNames u
  let tbl := lineTbl o u
  let idx := fileIndex tbl
  .kraken (.label (startLabel o .text)) :: u.funcs.zipIdx.flatMap fun (f, fi) =>
    if o.debugLines then funcLines idx tbl.length o fns fi f (alloc f) (funcItems o fns fi f (alloc f))
    else funcItems o fns fi f (alloc f)

def emitUnit (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) : Emitted :=
  let vi := visIndex u
  let fns := funcNames u
  let codes := u.funcs.zipIdx.map fun (f, fi) => (f, emitFunc o fns fi f (alloc f))
  let text : List EItem := codes.flatMap fun (_, c) => EItem.ofCode c
  let defined := u.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)
  let commons := u.globals.filter isComm
  let dataOf (k : Link.SecKind) : List EItem :=
    (defined.filter (·.2.2 == k)).flatMap fun (g, items, _) => emitGlobal o u g items (k == .bss)
  let parts : List (Link.SecKind × List EItem) :=
    [(.text, text), (.rodata, dataOf .rodata), (.data, dataOf .data), (.bss, dataOf .bss)].filter
      (!·.2.isEmpty)
  let lowered := parts.map fun (k, es) => (k, EItem.lower 0 (.dir (.label (startLabel o k)) :: es))
  let textItems := textItems o u alloc
  let sections : List (Section X86Asm.x86_64) := lowered.map fun (k, (its, _)) =>
    { name := secName k, items := if k = .text then textItems else its }
  let model : List ObjSection := lowered.map fun (k, (_, sds)) =>
    { kind := k, start := startLabel o k, dirs := sds, align := secAlign u k }
  let funSyms : List Symbol := u.funcs.zipIdx.map fun (f, fi) =>
    { name := symLabel o f.name, binding := binding f.name, visibility := visOf o vi f.name true, type := .function,
      definition := some (.atLabel (.untilLabel (endLabel o fi))) }
  let objSyms : List Symbol := defined.map fun (g, _, _) =>
    { name := symLabel o g.name, binding := binding g.name, visibility := visOf o vi g.name true, type := .object,
      definition := some (.atLabel (.bytes g.size) (Nat.log2 g.align)) }
  let commSyms : List Symbol := commons.map fun g =>
    { name := symLabel o g.name, binding := binding g.name, visibility := visOf o vi g.name true, type := .object,
      definition := some (.common g.size g.align) }
  let startSyms : List Symbol := parts.map fun (k, _) =>
    { name := startLabel o k, binding := .local, type := .notype, definition := some (.atLabel (.bytes 0)) }
  let definedNames := (funSyms ++ objSyms ++ commSyms ++ startSyms).map (·.name)
  let dataRefs : List String := defined.flatMap fun (_, items, _) => items.toList.filterMap fun
      | .addr s _ => some (refLabel o u s) | _ => none
  let refNames : List String :=
    (u.decls.map (symLabel o ·.name)) ++
    (u.globals.filter (·.init.isNone)).map (symLabel o ·.name) ++ dataRefs
  let refs := undefRefs u dataRefs
  let undefSyms : List Symbol := (refNames.eraseDups.filter (· ∉ definedNames)).map fun n =>
    { name := n, binding := .global, visibility := undefVis vi refs n }
  let defs : List Link.SymDef :=
    (codes.filter (!·.1.name.internal)).map (fun (f, c) =>
      { name := f.name.name, func := true, size := (c.map dirSize).sum }) ++
    (defined.filter (!·.1.name.internal)).map (fun (g, _, _) =>
      { name := g.name.name, func := false, size := g.size }) ++
    commons.map (fun g => { name := g.name.name, func := false, size := g.size, form := .common g.align })
  { asm := { sections, symbols := funSyms ++ objSyms ++ commSyms ++ startSyms ++ undefSyms, files := if o.debugLines then filesOf (lineTbl o u) textItems else [] }
    sections := model, defs
    frames := u.funcs.map fun f => (symLabel o f.name, frameOf f (alloc f))
    writable := (u.globals.filter (!·.readOnly)).map fun g => (symLabel o g.name, g.size)
    vols := unitVols o u }

/-! ### The checks emission's correctness relies on -/

/-- A directive of the model the link places as the code runs it: an
instruction has a positive size (the encoder encoded it; `instrSize` is
`0` on failure), and a directive of size zero is inert (a label or empty
data; a word of size zero is one the model refuses, `wordOk`). -/
def dirPlaceable (d : Link.SDir) : Bool :=
  match d.directive with
  | .instr _ => decide (0 < d.size)
  | .label _ => true
  | .byteArray b => d.size != 0 || b.isEmpty
  | .word _ _ => d.size != 0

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
define calls one it declares, with the declaration's widths and register
classes (as `Mx.declFits` for an indirect call): its arguments' widths
and classes are the declaration's parameters' (for a variadic
declaration, they start with them: the trailing arguments follow), and
its result's the declaration's result's (`IfaceMx.callDecl`). A class
mismatch would pass an argument in `%xmm` that the callee reads from an
INTEGER register (C17 6.5.2.2p9 makes such a call undefined; the lowering
never makes one). The
lowering gives a direct call the signature of its call type
(`Lower.sigOf?` of `Slice.callType`: its function type's, extended by
the trailing arguments' types for a variadic one); the function type is
compatible with the callee's declaration in the unit
(`Typed.calleeCompat`), so the call's signature is its lowered
declaration's or, for a variadic one, extends its parameters with the
same result; that every direct call passes is owed by `Emit.total`. -/
def callDeclared (u : Mx.Unit) : Mx.Instr → Bool
  | .call f args ret => f.internal || u.funcs.any (·.name == f) ||
      u.decls.any fun d => d.name == f &&
        (if d.variadic then (d.sig.params.map Mx.styKey).isPrefixOf (args.map Mx.argKey)
         else d.sig.params.map Mx.styKey == args.map Mx.argKey) &&
        d.sig.ret.map Mx.styKey == ret.map Mx.retKey
  | _ => true

/-- A call passes at most `maxArgs` INTEGER arguments: six in the
argument registers and sixteen in the outgoing argument area
(`stackArgs`, `outArea`). -/
def maxArgs : Nat := argRegs.length + outArea / 8

/-- A call passes at most `maxSse` SSE arguments, all in `%xmm0`-`%xmm7`
(none on the stack). -/
def maxSse : Nat := xmmRegs.length

/-- Parameters of the classes `fl` (`true`: SSE) fit, counted per bank
(psABI §3.2.3): at most `maxArgs` (22) INTEGER ones, six in the argument
registers (`argRegs`) and the rest on the stack (`stackParams`), and
at most eight SSE ones, all in `%xmm0`-`%xmm7` (`xmmRegs`). -/
def regsFit (fl : List Bool) : Bool :=
  decide (fl.count false ≤ maxArgs) && decide (fl.count true ≤ maxSse)

/-- A value of class `fl` and width `w` has an ABI type: an SSE one is
32 or 64 bits (`float`, `double`); every INTEGER width is one. -/
def sseWidthOk (fl : Bool) (w : Bits) : Bool := !fl || w == .b32 || w == .b64

/-- A call passes at most `maxArgs` (22) INTEGER arguments and at most
`maxSse` (8) SSE ones (`intArgs`, `sseArgs`, by `Mx.Arg.flt`): the
INTEGER ones past the sixth on the stack, every SSE one in a register.
Its SSE arguments and result are 32 or 64 bits (`sseWidthOk`): the
ABI relation's scalar SSE values (`Abi.abiTy`) have no other width, so
no such value crosses the ABI (`Abi.ArgsAt`, `Abi.RetAt`); selection makes none. Beyond that
the check is on the counts only: a call of one of the unit's own
functions passing more arguments than it has parameters goes wrong in `Mx` (`Mx.Step.callBad`), so
emission's proof, whose simulation ends at a wrong source state, needs
nothing of it after the call. A direct call passing more than six
INTEGER arguments makes its function keep an outgoing area
(`Frame.callsOut`), whatever its callee. -/
def callArgsOk : Mx.Instr → Bool
  | .call _ args ret | .callInd _ args ret =>
      decide ((intArgs args).length ≤ maxArgs) && decide ((sseArgs args).length ≤ maxSse) &&
        args.all (fun x => sseWidthOk x.flt x.w) && ret.all (fun p => sseWidthOk p.2.1 p.1)
  | _ => true

/-- A variadic function's initial offsets (`Mx.Func.va`: the cursors past
its named parameters in the register save area and the overflow area)
are the ones its parameters' types give (`IR.fvaFix` from `(0,
vaGpEnd, 0)`, as `IR.fvaFixed`), which are where the caller's moves
(`argMoves`, `sseMoves`, `stackArgs`) and the prologue's spill
(`vaSpill`) put the trailing arguments. -/
def vaFixedOk (f : Mx.Func) : Bool :=
  f.va.all fun v => v == IR.fvaFix 0 C.vaGpEnd 0 f.sig.params

/-- **The release-only condition** (docs/design/VLA.md section 4.5): a
function with a `release` has a `dynAlloc` or an `alloca`
(`Mx.Func.dynamic`). The dynamic frame's emission will choose a frame
pointer by `Mx.Func.dynamic`; a `release` in a static frame would
restore `%rsp` to a value the fixed frame's addressing does not
survive. -/
def releaseOk (f : Mx.Func) : Bool := !f.releases || f.dynamic

/-- **The checks emission's correctness relies on** beyond `Mx.Ok`
(`Proof/Emit/EmitChecks.lean`): every function has at most 22 INTEGER parameters (six in the argument
registers, the rest on the stack) and eight SSE ones, in registers
(`regsFit`; the source's `Bounds`; `Emit.total` discharges it, and the
entry simulation also uses it, `EntryIface.regsFit` and `ParamsFit`: the
eight-SSE bound gives every SSE parameter its register, while the
INTEGER ones past the sixth are read from the stack, any number), every function returns values of its result
width and calls only internal functions it defines, every directive of
the model is placeable (`dirPlaceable`), every call passes at most
`maxArgs` (22) INTEGER and `maxSse` (8) SSE arguments (`callArgsOk`;
`Bounds` bounds every non-variadic call, `Slice.checkVaArgs` and
`Typed.callArity` the variadic ones), every direct call of an external
function the unit does not define has its declaration's widths and
register classes, or, for a variadic declaration, starts with its
parameters' widths and classes and has its result's width and class
(`callDeclared`, by `Mx.argKey`, `Mx.styKey`, `Mx.retKey`), every entry of `u.decls` has parameters that
fit (`regsFit`) (for a compiled unit, `Lower.unit` keeps the
declarations the unit uses, and `Bounds.check` bounds each), and every
defined object's alignment is a power of two (`globalAlignOk`), and
every variadic function's initial offsets are those of its named
parameters' types (`vaFixedOk`), and every function with a `release`
has a `dynAlloc` or an `alloca` (`releaseOk`). Each
failure is an internal error. `Emit.total` and `Emit.total'` take
`unitChecks` as a premise; `Main.total_intake` proves it of the
compiled units (`unitChecks_of_lower`). -/
def unitChecks (u : Mx.Unit) (sections : List ObjSection) : Bool :=
  u.funcs.all (fun f => regsFit f.pflt && vaFixedOk f &&
    f.blocks.all fun lb => lb.2.body.all (callResolved u) && retWidthOk f lb.2.term) &&
  (sections.all fun s => s.dirs.all dirPlaceable) &&
  u.funcs.all (fun f => f.blocks.all fun lb => lb.2.body.all callArgsOk) &&
  u.decls.all (fun d => regsFit (d.sig.params.map Sty.isFlt)) &&
  u.globals.all globalAlignOk &&
  u.funcs.all (fun f => f.blocks.all fun lb => lb.2.body.all (callDeclared u)) &&
  u.funcs.all releaseOk

/-! ### The model is the program's (`Object.Models`)

Both come from the same items (`EItem.lower`; for `.text`, the program's
items with their CFI directives erased, `eraseCfi_text`), so the model's
directives are the program's (`lower_model`, given that every instruction encodes,
which `unitChecks`' `dirPlaceable` checks), its sections' alignments the
largest of their alignment items (`secAlign_eq`), and its symbol
definitions the program's global symbols (`emitUnit_models`). -/

section Models

/-! #### CFI directives are not in the model -/

theorem eraseCfi_append (a b : List (Item X86Asm.x86_64)) : eraseCfi (a ++ b) = eraseCfi a ++ eraseCfi b :=
  List.filter_append ..

theorem eraseCfi_krItems (c : Code) : eraseCfi (krItems c) = krItems c := by
  induction c with
  | nil => rfl
  | cons d c ih => simp only [krItems, List.map_cons, eraseCfi, List.filter_cons] at *; simp [ih]

theorem eraseCfi_cfi (d : VerifiedAsm.CfiDirective) (b : List (Item X86Asm.x86_64)) :
    eraseCfi (.cfi d :: b) = eraseCfi b := by
  simp [eraseCfi]

theorem eraseCfi_kraken (d : Directive) (b : List (Item X86Asm.x86_64)) :
    eraseCfi (.kraken d :: b) = .kraken d :: eraseCfi b := by
  simp [eraseCfi]

theorem krItems_append (a b : Code) : krItems (a ++ b) = krItems a ++ krItems b := List.map_append ..

theorem eraseCfi_growCfi (cur n : Nat) : eraseCfi (growCfi cur n) = krItems (grow n) := by
  rw [growCfi, grow]
  split
  · split
    · rfl
    · simp [eraseCfi, krItems, growStep]
  · rw [eraseCfi_append, eraseCfi_growCfi, krItems_append]
    simp [eraseCfi, krItems, growStep]
termination_by n
decreasing_by unfold guardSize at *; omega

theorem eraseCfi_shrinkCfi (cur n : Nat) : eraseCfi (shrinkCfi cur n) = krItems (shrink n) := by
  rw [shrinkCfi, shrink]
  split
  · split
    · rfl
    · simp [eraseCfi, krItems]
  · rw [eraseCfi_kraken, eraseCfi_cfi, eraseCfi_shrinkCfi]
    simp only [krItems, List.map_cons]
termination_by n
decreasing_by unfold shrinkMax at *; omega

theorem eraseCfi_flatMap {α : Type} (l : List α) (F : α → List (Item X86Asm.x86_64)) :
    eraseCfi (l.flatMap F) = l.flatMap (fun a => eraseCfi (F a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, eraseCfi_append, ih]

theorem krItems_flatMap {α : Type} (l : List α) (F : α → Code) :
    krItems (l.flatMap F) = l.flatMap (fun a => krItems (F a)) := by
  simp [krItems, List.map_flatMap]

theorem eraseCfi_nil : eraseCfi [] = [] := rfl

theorem eraseCfi_prologueCfi (c : FCtx) (params : List (Bits × Mx.VReg)) (fl : List Bool) :
    eraseCfi (prologueCfi c params fl) = krItems (prologue c params fl) := by
  unfold prologueCfi prologue
  simp only [eraseCfi_append, eraseCfi_growCfi, eraseCfi_krItems, eraseCfi_flatMap, eraseCfi_cfi, eraseCfi_nil,
    List.append_nil, krItems_append, krItems_flatMap]

theorem eraseCfi_epilogueCfi (c : FCtx) : eraseCfi (epilogueCfi c) = krItems (epilogue c) := by
  unfold epilogueCfi epilogue
  simp only [List.cons_append, eraseCfi_cfi, eraseCfi_append, eraseCfi_shrinkCfi, eraseCfi_krItems,
    eraseCfi_flatMap, eraseCfi_nil, eraseCfi_kraken, List.append_nil, krItems_append, krItems_flatMap]
  simp only [krItems, List.map_cons, List.map_nil]

theorem eraseCfi_withEpilogues (E : Code) (A : List (Item X86Asm.x86_64)) (hA : eraseCfi A = krItems E) :
    ∀ code : Code, eraseCfi (withEpilogues E A code) = krItems code
  | [] => by simp [withEpilogues, eraseCfi, krItems]
  | d :: ds => by
    rw [withEpilogues]
    split
    · rename_i h
      rw [eraseCfi_append, hA, eraseCfi_withEpilogues E A hA _, ← krItems_append]
      congr 1
      conv => rhs; rw [← List.take_append_drop E.length (d :: ds)]
      rw [h.2]
    · rw [eraseCfi_kraken, eraseCfi_withEpilogues E A hA ds]
      rfl
termination_by code => code.length
decreasing_by
  · rename_i h
    have : 0 < E.length := List.length_pos_iff.mpr h.1
    simp only [List.length_drop, List.length_cons]; omega
  · simp

theorem emitFunc_pro_split (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    ∃ rest, emitFunc o fns fi f a = entryLabels o fi f ++ prologue (SCtx.ofFunc o fns fi f a).toFCtx f.params f.pflt ++ rest := by
  unfold emitFunc; dsimp only
  generalize List.foldl _ _ _ = r
  obtain ⟨b, t, n⟩ := r
  exact ⟨jumpTo (blockLabel o fi f.entry) ++ b ++ t ++ [.label (endLabel o fi)], by simp only [List.append_assoc]⟩

theorem eraseCfi_funcItems (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    eraseCfi (funcItems o fns fi f a) = krItems (emitFunc o fns fi f a) := by
  unfold funcItems
  simp only
  split
  · obtain ⟨rest, h⟩ := emitFunc_pro_split o fns fi f a
    rw [h, List.drop_left' (by simp)]
    rw [eraseCfi_append, eraseCfi_append, eraseCfi_append, eraseCfi_append, eraseCfi_krItems,
      eraseCfi_prologueCfi, eraseCfi_withEpilogues _ _ (eraseCfi_epilogueCfi _)]
    rw [eraseCfi_cfi, eraseCfi_cfi, eraseCfi_nil]
    simp only [List.append_nil, krItems_append, List.append_assoc]
  · exact eraseCfi_krItems _

theorem itemsModel_eraseCfi : ∀ (pos : Nat) (its : List (Item X86Asm.x86_64)),
    itemsModel pos its = itemsModel pos (eraseCfi its)
  | _, [] => rfl
  | pos, it :: its => by
    cases it with
    | cfi d => rw [eraseCfi_cfi]; exact itemsModel_eraseCfi pos its
    | loc f l c =>
      simp only [eraseCfi, List.filter_cons, ite_true] at *
      exact itemsModel_eraseCfi pos its
    | comm l =>
      simp only [eraseCfi, List.filter_cons, ite_true] at *
      exact itemsModel_eraseCfi pos its
    | _ =>
      simp only [eraseCfi, List.filter_cons, ite_true] at *
      simp only [itemsModel]
      congr 1; funext d; rw [itemsModel_eraseCfi]; rfl

theorem alignOf_eraseCfi : ∀ its : List (Item X86Asm.x86_64), alignOf its = alignOf (eraseCfi its)
  | [] => rfl
  | it :: its => by
    cases it with
    | cfi d => rw [eraseCfi_cfi]; exact alignOf_eraseCfi its
    | align k f => simp only [eraseCfi, List.filter_cons, ite_true, alignOf]; rw [alignOf_eraseCfi its]; rfl
    | _ => simp only [eraseCfi, List.filter_cons, ite_true, alignOf]; rw [alignOf_eraseCfi its]; rfl


theorem dirSize?_of_placeable {d : Directive} (h : dirPlaceable ⟨d, dirSize d⟩ = true) :
    dirSize? d = some (dirSize d) := by
  cases d with
  | instr i =>
    simp only [dirPlaceable, dirSize, instrSize] at h
    simp only [dirSize?, dirSize, instrSize]
    cases hr : (layoutBranch i || !addr64 i)
    · cases he : X86Asm.Encode.encode i .near with
      | ok f => rfl
      | error _ => simp [hr, he] at h
    · simp [hr] at h
  | label _ => rfl
  | byteArray _ => rfl
  | word n e =>
    simp only [dirPlaceable, dirSize] at h
    simp only [dirSize?, dirSize]
    cases hw : wordOk n e
    · simp only [hw] at h; simp_all [wordOk]
    · rfl

theorem lower_model : ∀ (pos : Nat) (es : List EItem),
    (∀ d ∈ (EItem.lower pos es).2, dirPlaceable d = true) →
    itemsModel pos (EItem.lower pos es).1 = some (EItem.lower pos es).2
  | _, [], _ => rfl
  | pos, e :: es, h => by
    cases e with
    | dir d =>
      have h1 := dirSize?_of_placeable (h _ (List.mem_cons_self ..))
      have ih := lower_model (pos + dirSize d) es (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [EItem.lower, itemsModel, itemDir, h1, ih]
    | zero n =>
      have ih := lower_model (pos + n) es (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [EItem.lower, itemsModel, itemDir, ih, Link.blank]
    | align k =>
      have ih := lower_model (pos + (2 ^ k - pos % 2 ^ k) % 2 ^ k) es
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [EItem.lower, itemsModel, itemDir, ih, Link.blank]

/-- The largest alignment of a list of items, `1` if none. -/
def EItem.alignOf : List EItem → Nat
  | [] => 1
  | .align k :: es => max (2 ^ k) (EItem.alignOf es)
  | _ :: es => EItem.alignOf es

theorem alignOf_lower : ∀ (pos : Nat) (es : List EItem), alignOf (EItem.lower pos es).1 = EItem.alignOf es
  | _, [] => rfl
  | pos, e :: es => by
    cases e with
    | dir d => simp [EItem.lower, alignOf, EItem.alignOf, alignOf_lower]
    | zero n => simp [EItem.lower, alignOf, EItem.alignOf, alignOf_lower]
    | align k => simp [EItem.lower, alignOf, EItem.alignOf, alignOf_lower]

theorem EItem.one_le_alignOf : ∀ es : List EItem, 1 ≤ EItem.alignOf es
  | [] => Nat.le_refl _
  | .align _ :: es => Nat.le_trans (EItem.one_le_alignOf es) (Nat.le_max_right _ _)
  | .dir _ :: es | .zero _ :: es => EItem.one_le_alignOf es

theorem EItem.alignOf_append : ∀ xs ys : List EItem,
    EItem.alignOf (xs ++ ys) = max (EItem.alignOf xs) (EItem.alignOf ys)
  | [], ys => by have := EItem.one_le_alignOf ys; simp [EItem.alignOf]; omega
  | .align k :: xs, ys => by simp [EItem.alignOf, EItem.alignOf_append xs ys] <;> omega
  | .dir _ :: xs, ys | .zero _ :: xs, ys => by simp [EItem.alignOf, EItem.alignOf_append xs ys]

theorem EItem.alignOf_of_noAlign : ∀ es : List EItem, (∀ e ∈ es, ∀ k, e ≠ .align k) → EItem.alignOf es = 1
  | [], _ => rfl
  | .align k :: _, h => absurd rfl (h _ (List.mem_cons_self ..) k)
  | .dir _ :: es, h | .zero _ :: es, h =>
    EItem.alignOf_of_noAlign es fun e he => h e (List.mem_cons_of_mem _ he)

theorem alignOf_emitGlobal (o : Opts) (u : Mx.Unit) (g : Lc.Global) (items : Array LeanCFrontend.Ast.DataItem)
    (bss : Bool) : EItem.alignOf (emitGlobal o u g items bss) = 2 ^ Nat.log2 g.align := by
  have hb : EItem.alignOf ((if bss then [EItem.zero ((items.toList.map DataItem.size).sum)]
      else items.toList.map (dataItem o u)) ++
      (if (items.toList.map DataItem.size).sum < g.size then
        [EItem.zero (g.size - (items.toList.map DataItem.size).sum)] else [])) = 1 := by
    apply EItem.alignOf_of_noAlign
    intro e he k
    simp only [List.mem_append] at he
    rcases he with he | he
    · split at he
      · simp at he; subst he; nofun
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
        cases i <;> simp [dataItem] <;> split <;> nofun
    · split at he
      · simp at he; subst he; nofun
      · simp at he
  have hp : 1 ≤ 2 ^ Nat.log2 g.align := Nat.one_le_two_pow
  simp only [emitGlobal, List.cons_append, List.nil_append, EItem.alignOf] at hb ⊢
  rw [hb]; omega

theorem foldl_max_eq {α : Type} (f : α → Nat) :
    ∀ (l : List α) (m : Nat), 1 ≤ m → l.foldl (fun a x => max a (f x)) m = max m (l.foldr (fun x a => max (f x) a) 1)
  | [], m, h => by simp; omega
  | x :: l, m, h => by
    simp only [List.foldl_cons, List.foldr_cons]
    rw [foldl_max_eq f l _ (Nat.le_trans h (Nat.le_max_left _ _))]
    omega

theorem alignOf_flatMap_emitGlobal (o : Opts) (u : Mx.Unit) (bss : Bool) :
    ∀ L : List (Lc.Global × Array LeanCFrontend.Ast.DataItem × Link.SecKind),
      EItem.alignOf (L.flatMap fun x => emitGlobal o u x.1 x.2.1 bss) =
        (L.map (·.1)).foldr (fun g a => max (2 ^ Nat.log2 g.align) a) 1
  | [] => rfl
  | x :: L => by
    rw [List.flatMap_cons, EItem.alignOf_append, alignOf_emitGlobal, alignOf_flatMap_emitGlobal o u bss L]
    rfl

theorem defined_filter_map (u : Mx.Unit) (k : Link.SecKind) :
    ((u.globals.filterMap fun g => (stored g).map fun items => (g, items, globalKind g items)).filter
      (·.2.2 == k)).map (·.1) =
    u.globals.filter fun g => (stored g).any fun items => globalKind g items == k := by
  induction u.globals with
  | nil => rfl
  | cons g gs ih =>
    cases hi : stored g with
    | none => simp [hi, ih]
    | some items =>
      by_cases hk : globalKind g items = k
      · simp [hi, hk, ih]
      · simp [hi, hk, ih]

/-- **A section's alignment is its items'.** -/
theorem one_le_foldr_max {α : Type} (f : α → Nat) : ∀ l : List α, 1 ≤ l.foldr (fun x a => max (f x) a) 1
  | [] => Nat.le_refl _
  | _ :: l => Nat.le_trans (one_le_foldr_max f l) (Nat.le_max_right _ _)

theorem secAlign_eq (o : Opts) (u : Mx.Unit) (k : Link.SecKind) (bss : Bool) :
    secAlign u k = EItem.alignOf (((u.globals.filterMap fun g => (stored g).map fun items =>
      (g, items, globalKind g items)).filter (·.2.2 == k)).flatMap fun x => emitGlobal o u x.1 x.2.1 bss) := by
  rw [alignOf_flatMap_emitGlobal, defined_filter_map, secAlign, foldl_max_eq _ _ _ (Nat.le_refl _)]
  have := one_le_foldr_max (fun g : Lc.Global => 2 ^ Nat.log2 g.align)
    (u.globals.filter fun g => (stored g).any fun items => globalKind g items == k)
  omega

theorem emitFunc_shape (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    ∃ X, emitFunc o fns fi f a = aliasCode o fi f ++ (.label (symLabel o f.name) :: X ++ [.label (endLabel o fi)]) := by
  unfold emitFunc entryLabels
  dsimp only
  exact ⟨_, List.append_assoc _ _ _⟩

theorem lower_ofCode_snd : ∀ (pos : Nat) (c : Code),
    (EItem.lower pos (EItem.ofCode c)).2 = c.map fun d => ⟨d, dirSize d⟩
  | _, [] => rfl
  | pos, d :: c => by
    have ih := lower_ofCode_snd (pos + dirSize d) c
    simp only [EItem.ofCode] at ih ⊢
    simp [EItem.lower, ih]

theorem mem_zip_map {α β γ : Type} (F : α → β) (G : α → γ) :
    ∀ (l : List α) (p : β × γ), p ∈ (l.map F).zip (l.map G) → ∃ x ∈ l, p = (F x, G x)
  | [], _, h => nomatch h
  | x :: l, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, List.mem_cons_self .., rfl⟩
    · obtain ⟨y, hy, rfl⟩ := mem_zip_map F G l p h
      exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

theorem secAlign_text (u : Mx.Unit) : secAlign u .text = 1 := by
  unfold secAlign
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro g _
  cases stored g with
  | none => simp
  | some items =>
    simp only [Option.any_some, beq_iff_eq]
    unfold globalKind; split
    · simp
    · split <;> simp

theorem alignOf_ofCode (c : Code) : EItem.alignOf (EItem.ofCode c) = 1 :=
  EItem.alignOf_of_noAlign _ fun e he k => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp he; nofun


/-- The program item of an emission item. -/
def EItem.item : EItem → Item X86Asm.x86_64
  | .dir d => .kraken d
  | .zero n => .zero n
  | .align k => .align k .explicit

theorem EItem.lower_items (pos : Nat) (es : List EItem) : (EItem.lower pos es).1 = es.map EItem.item := by
  induction es generalizing pos with
  | nil => rfl
  | cons e es ih => cases e <;> simp [EItem.lower, ih, EItem.item]

/-- Without its CFI, the program's `.text` is the items of the code. -/
theorem eraseCfi_text (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    eraseCfi (.kraken (.label (startLabel o .text)) ::
      u.funcs.zipIdx.flatMap fun x => funcItems o (funcNames u) x.2 x.1 (alloc x.1)) =
    (EItem.lower 0 (.dir (.label (startLabel o .text)) ::
      (u.funcs.zipIdx.map fun x => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))).flatMap
        fun x => EItem.ofCode x.2)).1 := by
  rw [EItem.lower_items, eraseCfi_kraken, eraseCfi_flatMap]
  simp only [List.map_cons, EItem.item, List.map_flatMap, List.flatMap_map, eraseCfi_funcItems]
  simp [EItem.ofCode, krItems, Function.comp_def, EItem.item]

/-- A function's items have no `.loc` row (`funcItems`: its code's
directives and CFI directives). -/
theorem funcItems_noLoc (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    ∀ it ∈ funcItems o fns fi f a, isLoc it = false := by
  intro it hit
  cases it with
  | loc fl l c =>
    have h : Item.loc fl l c ∈ eraseCfi (funcItems o fns fi f a) := List.mem_filter.mpr ⟨hit, rfl⟩
    rw [eraseCfi_funcItems] at h
    simp [krItems] at h
  | _ => rfl

/-- **Without its rows, the `.text` section is the functions' items.** -/
theorem eraseLocs_textItems (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    eraseLocs (textItems o u alloc) = .kraken (.label (startLabel o .text)) ::
      u.funcs.zipIdx.flatMap fun x => funcItems o (funcNames u) x.2 x.1 (alloc x.1) := by
  unfold textItems
  simp only [eraseLocs_cons, isLoc, Bool.false_eq_true, ite_false, eraseLocs_flatMap]
  congr 1
  congr 1; funext x
  split
  · simp only [funcLines]; rw [eraseLocs_locate, eraseLocs_of_noLoc (funcItems_noLoc _ _ _ _ _)]
  · exact eraseLocs_of_noLoc (funcItems_noLoc _ _ _ _ _)

theorem emitUnit_secs (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment)
    (h : unitChecks u (emitUnit o u alloc).sections = true) :
    ∀ p ∈ (emitUnit o u alloc).sections.zip (emitUnit o u alloc).asm.sections, ObjSection.Models p.1 p.2 := by
  simp only [unitChecks, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hb⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  intro p hp
  simp only [emitUnit, List.map_map] at hp hb
  obtain ⟨x, hx, rfl⟩ := mem_zip_map _ _ _ p hp
  have hpl := hb _ (List.mem_map_of_mem hx)
  obtain ⟨k, es⟩ := x
  simp only [List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx.1 with h | h | h | h <;> cases h
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · simp only [Function.comp_apply, ite_true]
      rw [itemsModel_eraseLocs, eraseLocs_textItems, itemsModel_eraseCfi, eraseCfi_text]
      exact lower_model 0 _ hpl
    · simp only [Function.comp_apply, ite_true]
      rw [alignOf_eraseLocs, eraseLocs_textItems, alignOf_eraseCfi, eraseCfi_text, alignOf_lower, secAlign_text]
      simp only [EItem.alignOf]
      refine (EItem.alignOf_of_noAlign _ fun e he k' => ?_).symm
      obtain ⟨_, -, he⟩ := List.mem_flatMap.mp he
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp he; nofun
  all_goals
    refine ⟨rfl, by simp [EItem.lower], ?_, ?_⟩
    · simpa only [Function.comp_apply, reduceCtorEq, ↓reduceIte] using lower_model 0 _ hpl
    · simp only [Function.comp_apply, reduceCtorEq, ↓reduceIte, alignOf_lower]
      simp only [EItem.alignOf]
      exact secAlign_eq o u _ _

theorem emitUnit_syms (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ d ∈ (emitUnit o u alloc).defs, ∃ sym ∈ (emitUnit o u alloc).asm.symbols,
      SymDef.Models (emitUnit o u alloc).sections d sym := by
  intro d hd
  simp only [emitUnit, List.mem_append, List.mem_map, List.mem_filter] at hd
  rcases hd with (⟨⟨f, c⟩, ⟨hfc, hint⟩, rfl⟩ | ⟨⟨g, items, k⟩, ⟨hg, hint⟩, rfl⟩) | ⟨g, ⟨hg, hc⟩, rfl⟩
  · obtain ⟨⟨f', fi⟩, hfi, he⟩ := hfc
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [Bool.not_eq_true'] at hint
    have hname : symLabel o f'.name = f'.name.name := by simp [symLabel, hint]
    refine ⟨(⟨symLabel o f'.name, X64.binding f'.name, visOf o (visIndex u) f'.name true, .function,
      some (.atLabel (.untilLabel (endLabel o fi)))⟩ : VerifiedAsm.Symbol), ?_, hname, by simp [binding, hint], rfl, trivial, ?_⟩
    · simp only [emitUnit, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(f', fi), hfi, rfl⟩)))
    · refine .inr ?_
      obtain ⟨X, hX⟩ := emitFunc_shape o (funcNames u) fi f' (alloc f')
      let codes := u.funcs.zipIdx.map fun x => (x.1, emitFunc o (funcNames u) x.2 x.1 (alloc x.1))
      have hmem : (f', emitFunc o (funcNames u) fi f' (alloc f')) ∈ codes := List.mem_map.mpr ⟨(f', fi), hfi, rfl⟩
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hmem
      let text := codes.flatMap fun x => EItem.ofCode x.2
      have htext : EItem.dir (.label (startLabel o .text)) :: text =
          EItem.ofCode (.label (startLabel o .text) :: codes.flatMap (·.2)) := by
        simp [text, EItem.ofCode, List.map_flatMap]
      refine ⟨⟨.text, startLabel o .text, (EItem.lower 0 (.dir (.label (startLabel o .text)) :: text)).2,
        secAlign u .text⟩, ?_, ?_⟩
      · simp only [emitUnit, List.map_map, List.mem_map]
        refine ⟨(.text, text), List.mem_filter.mpr ⟨List.mem_cons_self .., ?_⟩, rfl⟩
        simp only [text, hAB, hX, List.flatMap_append, List.flatMap_cons, EItem.ofCode]
        simp
      · refine ⟨((.label (startLabel o .text) :: A.flatMap (·.2) ++ aliasCode o fi f').map fun d => ⟨d, dirSize d⟩),
          X.map (fun d => ⟨d, dirSize d⟩), (B.flatMap (·.2)).map (fun d => ⟨d, dirSize d⟩), ?_, ?_⟩
        · simp only []
          rw [htext, lower_ofCode_snd, hAB]
          simp [hX, hname, dirSize]
        · have h0 : (List.map dirSize (aliasCode o fi f')).sum = 0 := by unfold aliasCode; split <;> rfl
          simp [hX, h0, Function.comp_def, show ∀ l, dirSize (.label l) = 0 from fun _ => rfl]
  · obtain ⟨g', hg', he⟩ := List.mem_filterMap.mp hg
    cases hi : stored g' with
    | none => simp [hi] at he
    | some its =>
      simp only [hi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      simp only [Bool.not_eq_true'] at hint
      refine ⟨(⟨symLabel o g'.name, X64.binding g'.name, visOf o (visIndex u) g'.name true, .object,
        some (.atLabel (.bytes g'.size) (Nat.log2 g'.align))⟩ : VerifiedAsm.Symbol), ?_,
        by simp [symLabel, hint], by simp [binding, hint], rfl, trivial, rfl⟩
      simp only [emitUnit, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(g', its, globalKind g' its), hg, rfl⟩)))
  · have hint : g.name.internal = false := by
      simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
    refine ⟨(⟨symLabel o g.name, X64.binding g.name, visOf o (visIndex u) g.name true, .object,
      some (.common g.size g.align)⟩ : VerifiedAsm.Symbol), ?_,
      by simp [symLabel, hint], by simp [binding, hint], rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
    simp only [emitUnit, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨g, List.mem_filter.mpr ⟨hg, hc⟩, rfl⟩))

theorem emitUnit_globals (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ sym ∈ (emitUnit o u alloc).asm.symbols, sym.binding ≠ .local → sym.definition.isSome →
      ∃ d ∈ (emitUnit o u alloc).defs, d.name = sym.name := by
  intro sym hs hb hd
  simp only [emitUnit, List.mem_append, List.mem_map] at hs ⊢
  rcases hs with (((⟨⟨f, fi⟩, hfi, rfl⟩ | ⟨⟨g, items, k⟩, hg, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · have hint : f.name.internal = false := by
      cases h : f.name.internal <;> simp_all [binding]
    refine ⟨_, Or.inl (Or.inl ⟨(f, emitFunc o (funcNames u) fi f (alloc f)), List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨(f, fi), hfi, rfl⟩, by simp [hint]⟩, rfl⟩), ?_⟩
    simp [symLabel, hint]
  · have hint : g.name.internal = false := by
      cases h : g.name.internal <;> simp_all [binding]
    refine ⟨_, Or.inl (Or.inr ⟨(g, items, k), List.mem_filter.mpr ⟨hg, by simp [hint]⟩, rfl⟩), ?_⟩
    simp [symLabel, hint]
  · have hint : g.name.internal = false := by
      cases h : g.name.internal <;> simp_all [binding]
    exact ⟨_, Or.inr ⟨g, hg, rfl⟩, by simp [symLabel, hint]⟩
  · exact absurd rfl hb
  · simp at hd

theorem emitUnit_names (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ((emitUnit o u alloc).asm.sections.map (·.name)).Nodup := by
  simp only [emitUnit, List.map_map]
  refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
  simp [Function.comp_def, secName]

/-- A common symbol of the emitted program is a common global's
(`isComm`), with the name `symLabel o g.name` and global binding. That
no section labels it is not this theorem's: it needs `commLabelFree`
(`noCommonLabel_of_commLabelFree`). -/
theorem emitUnit_common (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ sym ∈ (emitUnit o u alloc).asm.symbols, sym.isCommon = true →
      ∃ g ∈ u.globals, isComm g = true ∧ sym.name = symLabel o g.name ∧ sym.binding = .global := by
  intro sym hs hc
  simp only [emitUnit, List.mem_append, List.mem_map] at hs
  rcases hs with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · simp [Symbol.isCommon] at hc
  · simp [Symbol.isCommon] at hc
  · obtain ⟨hg, hc'⟩ := List.mem_filter.mp hg
    have hint : g.name.internal = false := by
      simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc'; exact hc'.1.2
    exact ⟨g, hg, hc', rfl, by simp [binding, hint]⟩
  · simp [Symbol.isCommon] at hc
  · simp [Symbol.isCommon] at hc

/-- **No section labels a common symbol**: no directive of the model's
sections is a label of a common global's (`isComm`) symbol. `emit`
checks it. -/
def commLabelFree (o : Opts) (u : Mx.Unit) (sections : List ObjSection) : Bool :=
  let cs := (u.globals.filter isComm).map (symLabel o ·.name)
  cs.isEmpty || (let set := Std.HashSet.ofList cs
    sections.all fun s => s.dirs.all fun x => match x.directive with
      | .label l => !set.contains l
      | _ => true)

theorem noCommonLabel_of_commLabelFree (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment)
    (h : commLabelFree o u (emitUnit o u alloc).sections = true) :
    Object.noCommonLabel (emitUnit o u alloc).asm (emitUnit o u alloc).sections := by
  intro sym hs hc s hsec x hx hl
  obtain ⟨g, hg, hcg, hname, -⟩ := emitUnit_common o u alloc sym hs hc
  have hmem : symLabel o g.name ∈ (u.globals.filter isComm).map (symLabel o ·.name) :=
    List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, hcg⟩, rfl⟩
  unfold commLabelFree at h
  simp only [Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with h | h
  · rw [h] at hmem; exact absurd hmem List.not_mem_nil
  · have := List.all_eq_true.mp (List.all_eq_true.mp h s hsec) x hx
    rw [hl] at this
    simp only [Bool.not_eq_true', Std.HashSet.contains_ofList] at this
    rw [hname] at this
    have h2 : ((u.globals.filter isComm).map (symLabel o ·.name)).contains (symLabel o g.name) = true :=
      List.elem_iff.mpr hmem
    rw [h2] at this
    exact Bool.noConfusion this

theorem filter_map_sublist {α β : Type} (l : List α) (p : α → Bool) (f g : α → β)
    (h : ∀ x ∈ l, p x = true → f x = g x) : List.Sublist ((l.filter p).map f) (l.map g) := by
  rw [List.map_congr_left (fun x hx => h x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2)]
  exact List.filter_sublist.map _

/-- The model's definitions are named once if the program's symbols are
(which the asm library's checker checks). -/
theorem emitUnit_defNames (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment)
    (h : ((emitUnit o u alloc).asm.symbols.map (·.name)).Nodup) :
    ((emitUnit o u alloc).defs.map (·.name)).Nodup := by
  refine h.sublist ?_
  simp only [emitUnit, List.map_append]
  refine List.Sublist.trans ?_ ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  refine List.Sublist.append (List.Sublist.append ?_ ?_) ?_
  rotate_right
  · rw [List.map_map, List.map_map]
    refine (List.map_congr_left fun g hg => ?_) ▸ List.Sublist.refl _
    have hint : g.name.internal = false := by
      have hc := (List.mem_filter.mp hg).2
      simp only [isComm, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
    simp [symLabel, hint]
  · rw [List.map_map, List.map_map]
    refine (filter_map_sublist _ _ _ (fun x : Mx.Func × Code => symLabel o x.1.name) ?_).trans (by simp [List.map_map, Function.comp_def])
    intro x _ hx
    simp only [Bool.not_eq_true', Function.comp_apply] at hx ⊢
    simp [symLabel, hx]
  · rw [List.map_map, List.map_map]
    refine filter_map_sublist _ _ _ _ ?_
    intro x _ hx
    simp only [Bool.not_eq_true', Function.comp_apply] at hx ⊢
    simp [symLabel, hx]

theorem emitUnit_anchors (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) :
    ∀ s ∈ (emitUnit o u alloc).sections, ∃ sym ∈ (emitUnit o u alloc).asm.symbols,
      sym.name = s.start ∧ sym.binding = .local ∧ sym.definition.isSome := by
  intro s hs
  simp only [emitUnit, List.map_map, List.mem_map] at hs
  obtain ⟨⟨k, es⟩, hk, rfl⟩ := hs
  refine ⟨(⟨startLabel o k, .local, .default, .notype, some (.atLabel (.bytes 0))⟩ : VerifiedAsm.Symbol), ?_,
    rfl, rfl, rfl⟩
  simp only [emitUnit, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨(k, es), hk, rfl⟩)

/-- Whether no name of `l` occurs twice or in `seen`: linear, with a
hash set (`nodupB_nodup`). -/
def nodupB : List String → Std.HashSet String → Bool
  | [], _ => true
  | x :: xs, seen => !seen.contains x && nodupB xs (seen.insert x)

theorem nodupB_spec : ∀ (l : List String) (seen : Std.HashSet String), nodupB l seen = true →
    l.Nodup ∧ ∀ x ∈ l, seen.contains x = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | x :: xs, seen, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ih1, ih2⟩ := nodupB_spec xs (seen.insert x) h.2
    have hne : ∀ y ∈ xs, y ≠ x ∧ seen.contains y = false := fun y hy => by
      have := ih2 y hy
      rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
      exact ⟨fun he => by subst he; simp at this, this.2⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (hne x hx).1 rfl, ih1⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact (hne y hy).2

theorem nodupB_of_nodup : ∀ (l : List String) (seen : Std.HashSet String), l.Nodup →
    (∀ x ∈ l, seen.contains x = false) → nodupB l seen = true
  | [], _, _, _ => rfl
  | x :: xs, seen, hn, hs => by
    have hn' := List.nodup_cons.mp hn
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hs x (List.mem_cons_self ..), nodupB_of_nodup xs _ hn'.2 fun y hy => ?_⟩
    rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff]
    refine ⟨?_, hs y (List.mem_cons_of_mem _ hy)⟩
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun he => hn'.1 (he ▸ hy)

theorem nodupB_iff {l : List String} : nodupB l ∅ = true ↔ l.Nodup :=
  ⟨fun h => (nodupB_spec l ∅ h).1, fun h => nodupB_of_nodup l ∅ h fun _ _ => Std.HashSet.contains_empty⟩

theorem nodupB_nodup {l : List String} (h : nodupB l ∅ = true) : l.Nodup := nodupB_iff.mp h

/-- **The emitted model is the emitted program's**, given emission's
checks (`unitChecks`), no section label of a common symbol
(`commLabelFree`) and definitions named once, all of which `emit`
checks. -/
theorem emitUnit_models (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment)
    (h : unitChecks u (emitUnit o u alloc).sections = true)
    (hl : commLabelFree o u (emitUnit o u alloc).sections = true)
    (hd : ((emitUnit o u alloc).defs.map (·.name)).Nodup) :
    Object.Models (emitUnit o u alloc).asm (emitUnit o u alloc).sections (emitUnit o u alloc).defs where
  length := by simp [emitUnit]
  names := emitUnit_names o u alloc
  secs := emitUnit_secs o u alloc h
  syms := emitUnit_syms o u alloc
  defNames := hd
  globals := emitUnit_globals o u alloc
  noLocalCommon := fun sym hs hc => by
    obtain ⟨_, -, -, -, hb⟩ := emitUnit_common o u alloc sym hs hc
    simp [hb]
  noCommonLabel := noCommonLabel_of_commLabelFree o u alloc hl
  anchors := emitUnit_anchors o u alloc

end Models

/-- **No function of the unit contains a dynamic-stack instruction**
(`dynAlloc`, `alloca`, `release`): the interim condition of the public
`emit` (docs/design/VLA.md section 10, rows 4a and 5), which refuses
dynamic functions until it is composed with the dynamic frame's
emission (7b removes the condition). It is not in `unitChecks`, the
common object checks. -/
def Emit.NoDynForms (u : Mx.Unit) : Prop :=
  ∀ f ∈ u.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, i.isDyn = false

/-- Decide `Emit.NoDynForms`. -/
def Emit.noDynForms (u : Mx.Unit) : Bool :=
  u.funcs.all fun f => f.blocks.all fun lb => lb.2.body.all fun i => !i.isDyn

theorem Emit.noDynForms_iff (u : Mx.Unit) : Emit.noDynForms u = true ↔ Emit.NoDynForms u := by
  simp [Emit.noDynForms, Emit.NoDynForms, List.all_eq_true]

instance (u : Mx.Unit) : Decidable (Emit.NoDynForms u) := decidable_of_iff _ (Emit.noDynForms_iff u)

-- atom: removed by A3-ii
/-- **No function of the unit contains an atomic operation**
(`Mx.Instr.isAtomic`): the interim condition of the public `emit`
(docs/design/ATOMICS.md, PR A3-i), which refuses atomic operations until
PR A3-ii gives them their sequences and proofs (A3-ii removes the
condition). It is not in `unitChecks`, the common object checks. -/
def Emit.NoAtomForms (u : Mx.Unit) : Prop :=
  ∀ f ∈ u.funcs, ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, i.isAtomic = false

-- atom: removed by A3-ii
/-- Decide `Emit.NoAtomForms`. -/
def Emit.noAtomForms (u : Mx.Unit) : Bool :=
  u.funcs.all fun f => f.blocks.all fun lb => lb.2.body.all fun i => !i.isAtomic

-- atom: removed by A3-ii
theorem Emit.noAtomForms_iff (u : Mx.Unit) : Emit.noAtomForms u = true ↔ Emit.NoAtomForms u := by
  simp [Emit.noAtomForms, Emit.NoAtomForms, List.all_eq_true]

-- atom: removed by A3-ii
instance (u : Mx.Unit) : Decidable (Emit.NoAtomForms u) := decidable_of_iff _ (Emit.noAtomForms_iff u)

/-- Emit one unit. The error branches: the asm library's checker
rejects the program, the unit fails `unitChecks`, a section labels a
common symbol (`commLabelFree`), a symbol definition is named twice (see `emitUnit_defNames`; `Object.Models`
needs distinct names), a function has a dynamic-stack instruction
(`Emit.NoDynForms`, the interim refusal of dynamic functions), or a
function has an atomic operation (`Emit.NoAtomForms`, the interim
refusal of atomics until docs/design/ATOMICS.md's PR A3-ii). None is
taken under the premises of `Proof.Emit.Emit.total'` (see it). -/
def emit (o : Opts) (u : Mx.Unit) (alloc : Mx.Func → Assignment) : Except CompileError Obj :=
  let e := emitUnit o u alloc
  if h : e.asm.check.isEmpty = true then
    if hu : unitChecks u e.sections = true then
      if hl : commLabelFree o u e.sections = true then
        if hd : nodupB (e.defs.map (·.name)) ∅ = true then
          if Emit.noDynForms u = true then
            -- atom: removed by A3-ii (the `Emit.noAtomForms` branch)
            if Emit.noAtomForms u = true then
              .ok { asm := e.asm, checked := h, sections := e.sections, defs := e.defs,
                    models := emitUnit_models o u alloc hu hl (nodupB_nodup hd), frames := e.frames,
                    tag := o.unitTag, writable := e.writable, vols := e.vols }
            else
              .error (.internal "emit" "a function has an atomic operation (Emit.NoAtomForms: atomics are not emitted yet)")
          else
            .error (.internal "emit" "a function has a dynAlloc, an alloca or a release (Emit.NoDynForms: dynamic functions are not emitted yet)")
        else
          .error (.internal "emit" "a symbol is defined twice (the asm library's checker rejects that, emitUnit_defNames)")
      else
        .error (.internal "emit" "a section has a label of a common symbol (commLabelFree; Object.noCommonLabel)")
    else
      .error (.internal "emit" "the unit fails emission's checks (unitChecks: at most 22 INTEGER and eight SSE parameters, return widths, internal calls, encodable instructions, at most 22 INTEGER and eight SSE arguments, SSE argument and result widths of 32 or 64 bits, declarations of at most 22 INTEGER and eight SSE parameters, object alignments, calls of their declarations' widths and classes, a release only in a function with a dynAlloc or an alloca)")
  else
    .error (.internal "emit" s!"the asm library's checker rejected the program ({e.asm.check.length} errors)")

-- atom: removed by A3-ii (the extra split: `emit`'s `Emit.noAtomForms` branch)
/-- Emission leaves the outcome counts empty: the pipeline attaches them
(`Backend.report`). -/
theorem emit_passes {o : Opts} {u : Mx.Unit} {alloc : Mx.Func → Assignment} {obj : Obj}
    (h : emit o u alloc = .ok obj) : obj.passes = [] := by
  unfold emit at h
  simp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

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

end VerifiedCC.Backend.X64
