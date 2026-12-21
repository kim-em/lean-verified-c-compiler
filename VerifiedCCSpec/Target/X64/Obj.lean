/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link
import VerifiedAsm.Program.Check
import X86Asm.Program.X86
import X86Asm.Encode.Lower

/-!
# The compiled unit: the artifact of the totality theorem

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The artifact*).
PLAN.md (*Totality*) names the artifact: the asm library's checked
program for each translation unit. `Object` is that program, with the proof
that the asm library's checker accepts it, together with the model of the
same code that the linked target semantics uses: its sections as Kraken
directives with the sizes of the asm library's encoding, and its symbol
definitions. The model,
placed at the addresses the linker chose, is our link component
(`Object.component`); the linked-image check (lane F) compares it with the
linked bytes.

That the model is the program's is part of the object (`Object.Models`,
decision 53): each section of the model is the corresponding section of
the program item by item (its CFI directives and `.loc` line entries
aside, which put no bytes in the section), each with the size the asm
library's encoder
gives it, and each symbol definition of the model is one of the
program's symbols. What remains trusted is that the asm library's printer
and the assembler encode each Kraken directive in that size
(docs/TRUST.md, *Known weakness of the statements*). The checker's
acceptance does not mean that GNU `as` accepts the program: a `call` to
`label + k` whose resolved 32-bit displacement overflows (`f:` followed
by `call f+2147483653`) passes the checker and GNU `as` 2.41 refuses
it. That is not in the statements either (docs/TRUST.md, same
paragraph): the driver then fails with no object.

This is the object interface of the specification: what the statements
(`VerifiedCCSpec/Correctness.lean`) say about a compiler's output. The
compiler's own output, `Backend.X64.Obj` (`VerifiedCC/Backend/X64/Obj.lean`),
extends it with what only the compiler's proofs read (the unit's frames
and tag).

Owner: lane E (fields), lane F (uses).
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.Target

/-- One section of a compiled unit, unplaced. -/
structure ObjSection where
  kind : Link.SecKind
  /-- A label at the start of the section, unique to the unit (the
  driver finds the section's placement through it). -/
  start : String
  dirs : List Link.SDir
  /-- The section's alignment (`secAlign`): every object of the section is
  aligned to its alignment relative to the section's start, so the
  section must be placed at a multiple of this (`sh_addralign`; the
  statements' `BasesCover` premise). -/
  align : Nat := 1

/-! ### The model of the program (`Object.Models`) -/

open VerifiedAsm (Item Section SectionName Symbol) in
section

/-- A branch whose encoding depends on the layout: a `jcc`, or a `jmp`
to a displacement, which GNU `as` encodes short when the displacement
fits (relaxation), and a `jrcxz`, which has only a short form, so the
layout decides whether it assembles at all. The model has fixed sizes and
does not check reach, so it refuses them. -/
def layoutBranch : _root_.Instr → Bool
  | .regular _ _ (.jcc ..) _ | .regular _ _ (.jmp (.rel _) _) _ | .regular _ _ (.jrcxz _) _ => true
  | _ => false

/-- An instruction at the 64-bit address size. The model refuses every
instruction at the 32-bit one, more than it must: for some the printer
writes an `addr32` prefix the asm library's encoder omits
(`X86Asm.Elf.encodeAs`), and `as` writes a `mov` between the accumulator
and an absolute address in the `moffs32` form
(`X86Asm.Elf.asLengthDiffers`); the emitter produces none of them. -/
def addr64 : _root_.Instr → Bool
  | .regular aw .. | .avx aw .. => aw == .W64

/-- A data word whose value is the link's as the model computes it
(`Link.Linked.wordBytes`): a constant, or `label + addend`, which the
assembler leaves to the linker for a symbol that can be preempted. A
difference of labels, or a word relative to its own address, the
assembler may fold before the link, and a word of no bytes it does not
assemble, so the model refuses them. -/
def wordOk (n : Nat) (e : ConstExpr) : Bool :=
  match X86Asm.X86.wordShape n e with
  | some (.constant _) | some (.abs _ _) => true
  | _ => false

/-- The size of a directive in the object: an instruction's is the asm
library's encoder's (near form); `none` for an instruction it does not
encode, a branch whose encoding depends on the layout, an instruction at
the 32-bit address size and a word the model refuses. -/
def dirSize? : Directive → Option Nat
  | .instr i => if layoutBranch i || !addr64 i then none
      else (X86Asm.Encode.encode i .near).toOption.map (·.size)
  | .label _ => some 0
  | .byteArray b => some b.size
  | .word n e => if wordOk n e then some n else none

/-- The model's directive of an item at section offset `pos`: a Kraken
directive is itself, with its size; zero fill and alignment padding are
`Link.blank` of their size, which in `.text` the model does not describe
(execution never enters it) and in `.rodata`, `.data` and `.bss` stands
for zero bytes (`Link.Linked.dirBytes`, the zero-initialised `.bss`).
CFI directives and `.loc` line entries are not items of the model
(`itemsModel` passes over them). Other items (comments,
assembler-filled alignment) have none, and refuse the object. -/
def itemDir (pos : Nat) : Item X86Asm.x86_64 → Option Link.SDir
  | .kraken d => (dirSize? d).map (⟨d, ·⟩)
  | .zero n => some (Link.blank n)
  | .align k .explicit => some (Link.blank ((2 ^ k - pos % 2 ^ k) % 2 ^ k))
  | _ => none

/-- The model's directives of a section's items, from offset `pos`. A CFI
directive (`.cfi_startproc`, `.cfi_def_cfa_offset`, ...) puts no bytes in
its section: the assembler writes the call frame information it describes
into `.eh_frame`, which the model does not describe. So it has no model
directive and moves no offset. Nor does a `.loc` line entry
(`.loc file line column`): it sets the source position of the
instructions that follow, and any line row the assembler writes for it
goes into `.debug_line` (one with no instruction after it in its section
gives none), which the model does not describe either; the file table
it numbers into (`Program.files`) is a field of the program, not an
item. Nor does a `.comm` item (`Item.comm`): it prints the `.comm`
directive of a common symbol in the section instead of after the
sections, and occupies no bytes in it; the symbol is the program's
(`Object.Models`' `noLocalCommon`, `noCommonLabel`, `SymDef.Models`),
and for a global common its position changes nothing the assembler
allocates. -/
def itemsModel : Nat → List (Item X86Asm.x86_64) → Option (List Link.SDir)
  | _, [] => some []
  | pos, .cfi _ :: its => itemsModel pos its
  | pos, .loc _ _ _ :: its => itemsModel pos its
  | pos, .comm _ :: its => itemsModel pos its
  | pos, it :: its => do
    let d ← itemDir pos it
    let ds ← itemsModel (pos + d.size) its
    return d :: ds

/-- The alignment the assembler gives a section (`sh_addralign`): the
largest of its alignment items, `1` if none. -/
def alignOf : List (Item X86Asm.x86_64) → Nat
  | [] => 1
  | .align k _ :: its => max (2 ^ k) (alignOf its)
  | _ :: its => alignOf its

/-- The model's kind of a program section. -/
def secKind? : SectionName → Option Link.SecKind
  | .text => some .text
  | .rodata => some .rodata
  | .data => some .data
  | .bss => some .bss
  | _ => none

/-- A section of the model is the program's section `sec`. -/
structure ObjSection.Models (s : ObjSection) (sec : Section X86Asm.x86_64) : Prop where
  kind : secKind? sec.name = some s.kind
  start : sec.items.head? = some (.kraken (.label s.start))
  dirs : itemsModel 0 sec.items = some s.dirs
  align : s.align = alignOf sec.items

/-- **The form of a definition is its symbol's** (docs/design/COMMONS.md,
section 4): a `regular` definition is a symbol defined at a label
(`Definition.atLabel`), and a `common a` one is a common symbol
(`Definition.common`, `.comm`) of alignment `a`, by a model row that is
not weak and an object; `SymDef.Models`' `binding` and `type` relate
those flags to the symbol's (so the symbol is global and an object). Its
size is `SymDef.Models.size`'s. -/
def SymDef.FormModels (d : Link.SymDef) (sym : Symbol) : Prop :=
  match sym.definition, d.form with
  | some (.atLabel ..), .regular => True
  | some (.common _ a), .common a' => a = a' ∧ d.weak = false ∧ d.func = false
  | _, _ => False

/-- A symbol definition of the model is the program's symbol `sym`: its
name, binding and type, its form (`SymDef.FormModels`), and its size
(`.size`, or a common's size), which for a size up to an end label is
the size of the directives between the two labels (`0` if the end label
is the symbol's own). -/
structure SymDef.Models (sections : List ObjSection) (d : Link.SymDef) (sym : Symbol) : Prop where
  name : sym.name = d.name
  binding : sym.binding = if d.weak then .weak else .global
  type : sym.type = if d.func then .function else .object
  form : SymDef.FormModels d sym
  size : match sym.definition with
    | some (.atLabel (.bytes n) _) => n = d.size
    | some (.atLabel (.untilLabel e) _) => (e = d.name ∧ d.size = 0) ∨ ∃ s ∈ sections, ∃ pre mid post,
        s.dirs = pre ++ ⟨.label d.name, 0⟩ :: mid ++ ⟨.label e, 0⟩ :: post ∧ (mid.map (·.size)).sum = d.size
    | some (.common n _) => n = d.size
    | none => False

/-- **No model section has a label of a common symbol** of the program
(`Symbol.isCommon`): the linker allocates a common's storage, and a
label of its name in the object would be a second definition of it
(`Link.SymDef.commonValid`). -/
def Object.noCommonLabel (asm : VerifiedAsm.Program X86Asm.x86_64) (sections : List ObjSection) : Prop :=
  ∀ sym ∈ asm.symbols, sym.isCommon = true → ∀ s ∈ sections, ∀ x ∈ s.dirs, x.directive ≠ .label sym.name

/-- **The model is the program's** (decision 53): the sections are the
program's, in order, each named once (the assembler concatenates
sections of one name, which the model does not), and the symbol
definitions are exactly its defined symbols of non-local binding, each
named once, global commons (`.comm`) included, each with its form
(`SymDef.FormModels`; docs/design/COMMONS.md, section 4). No section
has a label of a common symbol (`Object.noCommonLabel`). The program has
no local common (`.local` then `.comm`), whose storage the assembler
allocates in the object's own `.bss`, outside the model's items, and
each section's start label is a symbol it keeps. The correspondence is
exact for a program whose symbols have distinct names, as
`Object.checked` gives (`Program.check`); in the bare predicate, two
program symbols of one name may both be accounted for by one model row
(`globals`), whose form and size `syms` checks against only one of them. -/
structure Object.Models (asm : VerifiedAsm.Program X86Asm.x86_64) (sections : List ObjSection)
    (defs : List Link.SymDef) : Prop where
  length : sections.length = asm.sections.length
  names : (asm.sections.map (·.name)).Nodup
  secs : ∀ p ∈ sections.zip asm.sections, ObjSection.Models p.1 p.2
  syms : ∀ d ∈ defs, ∃ sym ∈ asm.symbols, SymDef.Models sections d sym
  defNames : (defs.map (·.name)).Nodup
  globals : ∀ sym ∈ asm.symbols, sym.binding ≠ .local → sym.definition.isSome →
    ∃ d ∈ defs, d.name = sym.name
  noLocalCommon : ∀ sym ∈ asm.symbols, sym.isCommon = true → sym.binding ≠ .local
  noCommonLabel : Object.noCommonLabel asm sections
  /-- Each section's start label is a defined local symbol, so the
  assembler keeps it and the driver finds the section's placement
  through it. -/
  anchors : ∀ s ∈ sections, ∃ sym ∈ asm.symbols, sym.name = s.start ∧ sym.binding = .local ∧
    sym.definition.isSome

end

/-- A compiled unit, as the statements see it. -/
structure Object where
  /-- The assembly program the asm library prints. -/
  asm : VerifiedAsm.Program X86Asm.x86_64
  /-- The asm library's checker accepts it. -/
  checked : asm.check.isEmpty = true
  /-- The same code and data, as the target semantics sees it. -/
  sections : List ObjSection
  /-- The unit's symbol definitions with their binding, kind and size. -/
  defs : List Link.SymDef
  /-- The sections and definitions are the program's (`Object.Models`). -/
  models : VerifiedCC.Backend.X64.Object.Models asm sections defs
  /-- The objects the unit defines or declares that are not read-only
  (`Lc.Global.readOnly`), by label, with their sizes: the link keeps them
  out of the read-only data (`Link.Component.writable`). -/
  writable : List (String × Nat) := []
  /-- The table of the unit's volatile accesses (`Link.Component.vols`):
  the label at each instruction that makes one, with its kind and width
  (milestone 4; the compiler lists none until volatile part (c)). -/
  vols : List (String × Link.VolAcc) := []

/-- The compiled unit as a link component, its sections placed at
`bases` (one per section, in order). -/
def Object.component (o : Object) (bases : List Nat) : Link.Component where
  foreign := false
  pieces := (o.sections.zip bases).map fun (s, b) =>
    { foreign := false, kind := s.kind, base := b, dirs := s.dirs }
  defs := o.defs
  writable := o.writable
  vols := o.vols
  relro := []

/-- **The contributions of a compiled unit** to symbol resolution
(`Link.Contribution`): one per definition of `defs`, in order, from its
form (`Link.SymDef.contribution`), as its component's
(`Link.Component.contributions`). -/
def Object.contributions (o : Object) : List Link.Contribution := o.defs.map Link.SymDef.contribution

end VerifiedCC.Backend.X64
