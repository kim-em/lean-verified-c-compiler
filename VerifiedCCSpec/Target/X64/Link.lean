/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine
import X86Asm.Link.Relocs
import Std.Data.TreeMap

/-!
# Linked programs (milestone 3: non-PIC static linking)

The target semantics of `Target/X64/Machine.lean` runs one `Image`: one Kraken
`Executable` with the externals' and the environment's addresses inside its
code. This file lifts it to a *linked program*: one or more of our compiled
units and foreign components (GCC output, the C library, the startup
files), placed by the static linker as pieces of the model's kinds
`.text`, `.rodata`, `.data` and `.bss` (an ELF section such as `.init`,
`.plt` or `.fini` is a `.text` piece) of one executable or, since PIC
PR 5, one shared object (the link's `Profile`). See docs/design/LINKING.md and
docs/TARGET-SEMANTICS.md, *Linked programs*.

* A **piece** is one placed input section: its kind, its load address and
  its laid-out directives. Our units' pieces are their Kraken directives,
  modelled instruction by instruction. A foreign piece is *opaque*: the
  labels of its symbols and runs of bytes the model never executes
  (`blank`), since foreign code is the environment. `Linked.wfErrors`
  enforces it (`LinkError.notOpaque`): a foreign piece holding an instruction
  does not link, so the only foreign addresses control can reach are the
  intercepted labels (PR 10's first review).
* A **component** is a list of pieces with its symbol definitions
  (`SymDef`, global or weak); every other label of it is local to it.
* `link` is the static linker's symbol resolution (ELF gABI): at most one
  strong definition of a name; a strong definition wins over weak ones,
  else the first weak one in link order; every name one of our units
  refers to resolves. A definition that loses is *preempted*: its label is
  erased (`erase`), so every reference, in every component, reaches the
  winner (`Linked.exe`'s labels), as the linker's relocations against the
  symbol do. Its result is a `Linked` program.
* `Linked.exe` lays the pieces out as one Kraken `Executable` (gaps are
  opaque), `Linked.model` is the asm library's `LinkModel` of it (nothing
  indirect, every reference binds to the label's address), and
  `Linked.toImage` is the process image `X64.Image` the target semantics
  runs, with the text range as the code, the `.rodata` range and the
  `PT_GNU_RELRO` ranges the link keeps (`Linked.relro`) read-only, and the
  stack of the loader (`Stack`). The executable is the pieces in
  address order, so it may extend past the code on either side: the
  labels and data directives of `.rodata`, `.data` and `.bss` give the
  data labels their addresses; only an instruction does work when
  fetched (`X64.Fetch` asks, of the group of directives at `pc`, for an
  instruction of positive size, every instruction of positive size, every
  other directive inert, and every directive's extent inside the code
  range); their bytes are data memory (`InitMem`).
  `X64.Loaded.extent` bounds the executable only by the canonical lower
  half, not by the code's range (issue #244; PR 10's first review:
  with `codeHi` no linked program with data was loaded, and
  `fixture_loaded` in `Target/LinkTests.lean` now shows one is).
* `LinkLoaded` is the loader assumption for a linked program: the linked
  program is well formed (`Linked.wfErrors`), `X64.Loaded` holds of its
  image, and the initial data memory holds our units' data as the linker
  resolved it (`InitMem`). `Target/LinkCheck.lean` checks the bytes of the
  produced image against the model, and proves that a passing image
  gives `InitMem`.

A single unit is the special case of one text piece holding the unit's
code, its stubs and the environment's return stub (`Linked.single`,
`single_exe`, `single_codeLo`, ...; `Spike/LinkedSingle.lean` restates
`compile_correct` for it).

Out of scope for milestone 3, with their hooks: the GOT, the PLT and TLS
(`Linked.model` has no GOT slots, PLT entries or TLS blocks, and
`Linked.exe` resolves no relocation modifier; the checker rejects
GOT/PLT/TLS relocations), common symbols (`.comm`; tentative definitions
are compiled as `.bss` definitions), undefined weak references, PIE and
shared objects (milestone 6), RELRO.
-/

namespace VerifiedCC.Target.Link

open VerifiedCC.Target.X64

/-- The model's four kinds of piece, which `SecKind.rank` orders (`.text`
and `.rodata` share a rank). They are kinds, not ELF output sections:
the image check reads, say, a foreign `.init` or `.plt` as a `.text`
piece and a `.got` as a `.data` piece (`LinkCheck`). -/
inductive SecKind where
  | text | rodata | data | bss
  deriving DecidableEq, Repr, Inhabited

/-- The place of each kind of piece in the address space: `.text` and
`.rodata` share the first rank, so their pieces may come in any order,
interleaved too (by default lld places `.rodata` before `.text`, GNU ld
after it; issue #244), then `.data`, then `.bss`. The image check still
refuses any non-executable section meeting the code range. -/
def SecKind.rank : SecKind → Nat
  | .text => 0 | .rodata => 0 | .data => 1 | .bss => 2

/-- A laid-out directive: Kraken's directive with its size. -/
abbrev SDir := Kraken.Sized Directive

/-- `n` bytes the model does not describe: an empty `byteArray` claiming
`n` bytes. Kraken runs it as a no-op (`X64.Inert`) and it is no
instruction, so `X64.Fetch` refuses it: execution never enters it. In a
foreign piece it stands for code or data of the environment; in our units'
code it is alignment padding; in our units' `.data`, `.rodata` and `.bss`
it is zero fill (`Linked.dirBytes`). -/
def blank (n : Nat) : SDir := ⟨.byteArray ByteArray.empty, n⟩

/-- One placed input section. -/
structure Piece where
  /-- A piece of a foreign component: opaque (see `blank`). -/
  foreign : Bool
  kind : SecKind
  /-- The load address of its first byte. -/
  base : Nat
  dirs : List SDir

namespace Piece

def size (p : Piece) : Nat := (p.dirs.map (·.size)).sum

/-- The end of the piece, `base + size`. -/
def hi (p : Piece) : Nat := p.base + p.size

/-- The labels the piece defines. -/
def labels (p : Piece) : List Label :=
  p.dirs.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none

/-- The names the directives of `p` refer to (instruction operands and
branch targets, data words). -/
def mentions (p : Piece) : List Label :=
  p.dirs.flatMap fun d => match d.directive with
    | .instr i => X86Asm.X86.instrRefs i
    | .word _ e => X86Asm.X86.constRefs e
    | _ => []

/-- Each directive with its load address. -/
def withAddrs (p : Piece) : List (Nat × SDir) :=
  (p.dirs.foldl (fun (acc : List (Nat × SDir) × Nat) d => (acc.1 ++ [(acc.2, d)], acc.2 + d.size)) ([], p.base)).1

end Piece

/-- A foreign piece of `size` bytes at `base`, defining the symbols `syms`
at their offsets (in increasing order, each at most `size`): their labels,
and opaque bytes between them. -/
def opaquePiece (kind : SecKind) (base size : Nat) (syms : List (Label × Nat)) : Piece :=
  let (dirs, pos) := syms.foldl (fun (acc : List SDir × Nat) (l, off) =>
    (acc.1 ++ (if acc.2 < off then [blank (off - acc.2)] else []) ++ [⟨.label l, 0⟩], max acc.2 off)) ([], 0)
  { foreign := true, kind, base, dirs := dirs ++ (if pos < size then [blank (size - pos)] else []) }

/-- A symbol a component defines: a label of one of its pieces, with
global or weak binding (`weak`). Every other label of the component is
local to it. -/
structure SymDef where
  name : Label
  weak : Bool := false
  /-- A function (else an object). -/
  func : Bool := true
  /-- The size the symbol table records (`.size`). -/
  size : Nat := 0
  /-- For a foreign function: its arity, the number of its fixed
  INTEGER-class parameters (pointers among them) under the System V
  convention (the external-function contract supplies it). For the open
  semantics, metadata only: the arguments a call passes are related by
  `Abi.AbiMatch`, and a call of a variadic function may pass more than
  its fixed parameters (up to 22 in the slice, `Slice.maxCallArgs`); the
  legacy closed machine (`X64.Step.extCall`) still passes exactly that
  many argument registers. A winning foreign function with an arity
  enters `Linked.externs` and has one of at most six (`LinkError.arity`),
  and one our units mention must have one (`LinkError.noArity`), until
  abi-match PR C3 removes the arity checks. -/
  arity : Option Nat := none
  /-- For one of our units: the definition of a common symbol (C17
  J.5.11, GCC's `-fcommon`), emitted weak, so that among our units the
  first in link order wins (`winner`), the one `C.Linked.objDefs` keeps.
  A foreign component's definition must not win it
  (`LinkError.commonForeign`). Ignored for a foreign component. -/
  common : Bool := false
  deriving DecidableEq, Repr

/-- A volatile access one of our instructions makes (milestone 4,
docs/TARGET-SEMANTICS.md, *Volatile accesses*): whether it writes, and its
width in bytes. -/
structure VolAcc where
  write : Bool
  bytes : Nat
  deriving DecidableEq, Repr

/-- A component of the link: one of our compiled units (`foreign =
false`), or a foreign object. -/
structure Component where
  foreign : Bool
  pieces : List Piece
  defs : List SymDef
  /-- For one of our units: the objects it defines or declares that its
  code may modify (C17 6.7.3p7 (N1570's p6): not `const`), by label, with their sizes;
  see `LinkError.readOnlyObject` and `Linked.relroKept`. -/
  writable : List (Label × Nat) := []
  /-- For one of our units, its table of volatile accesses: for each
  instruction of its code that makes a volatile access, a label of the
  unit at the instruction's address (a zero-size label directive just
  before it), with the access's kind and width. The labels are resolved by
  the layout like every other, so the table follows the code through
  relocation. Ignored for a foreign component. -/
  vols : List (Label × VolAcc) := []
  /-- The component's candidate `PT_GNU_RELRO` ranges `[lo, hi)`
  (docs/design/CODE-MODELS.md, D5); none for one of our units. See
  `Linked.relroKept` for the ones the link keeps, and `X64.Loaded.readOnly`
  for their bounds, which the link does not check. -/
  relro : List (Nat × Nat)

namespace Component

def labels (c : Component) : List Label := c.pieces.flatMap Piece.labels

/-- The names the directives of `c` refer to (instruction operands and
branch targets, data words). -/
def mentions (c : Component) : List Label := c.pieces.flatMap Piece.mentions

/-- The names `c` refers to and does not define: its undefined symbols. -/
def refs (c : Component) : List Label := c.mentions.filter (· ∉ c.labels)

/-- The labels of `c`'s pieces each directly followed by an instruction
of the same piece, at its address: the label directive has size zero (a
sized label would put the instruction after it; Codex's fourth review of
PR #142). -/
def instrLabels (c : Component) : List Label :=
  c.pieces.flatMap fun p => (p.dirs.zip p.dirs.tail).filterMap fun (d, e) =>
    match d.directive, e.directive with
    | .label l, .instr _ => if d.size = 0 then some l else none
    | _, _ => none

/-- The entries of `c`'s table that stay at their instruction through
resolution: those at a label of `c` directly followed by an instruction
of the same piece (`instrLabels`: a label at the end of a piece would be
the address of whatever follows, another component's instruction say;
Codex's second review of PR #142) that is no symbol `c` defines (a
symbol's label is erased when its definition is preempted, `erase`, and
the name would then resolve to the winner's address; Codex's first
review). Any other label of the link is distinct
(`LinkError.duplicateLabel`). The other entries are dropped. No step
reads the table (`Linked.vols`): since abi-match PR C2c the target's
accesses are related to the source's volatile events by `Abi.AccsMatch`
alone, whose static volatile ranges (`Open.volRangesOf`) decide only
what an unmatched access does, so a dropped entry changes no step
(docs/TARGET-SEMANTICS.md, *The table*). `AccsMatch` has no case for
`C.Event.volRMW`; the intake refuses every atomic operation
(`slice.atomic`). -/
def ownVols (c : Component) : List (Label × VolAcc) :=
  c.vols.filter fun e => c.instrLabels.contains e.1 && !c.defs.any (·.name == e.1)

end Component

/-- Why a list of components does not link (as the model's linker sees
it). -/
inductive LinkError where
  /-- Two strong definitions of the name. -/
  | multiplyDefined (name : Label)
  /-- A unit refers to a name no component defines (undefined weak
  references are out of scope for milestone 3). -/
  | undefinedRef (comp : Nat) (name : Label)
  /-- A symbol definition names no label of its component. -/
  | defNotLabel (comp : Nat) (name : Label)
  /-- A label defined twice in the linked program (local labels and static
  symbols of different units must have distinct names; the compiler
  qualifies them per unit). -/
  | duplicateLabel (name : Label)
  /-- The piece at `base` comes after one (the previous in the list)
  whose exclusive end exceeds `base` (an overlap, a decreasing address,
  or an empty piece inside the previous one: every piece, empty or not,
  must start at or after the previous one's end), or whose kind's rank
  exceeds its own (`SecKind.rank`:
  `.text` and `.rodata`, then `.data`, `.bss`). -/
  | layout (base : Nat)
  /-- A piece does not end in the canonical lower half (at most
  `2 ^ 47`, as `X64.Canonical` and `X64.Loaded.extent` ask). -/
  | tooHigh
  /-- The environment's return label is not a label of a foreign `.text`
  piece. -/
  | envRet (name : Label)
  /-- A foreign function that wins resolution, with an arity (its fixed
  INTEGER-class parameters, `SymDef.arity`; mentioned by our units or
  not), has an arity above six. A check of the link
  model's own, on metadata (a variadic call may pass more arguments than
  the arity); abi-match PR C3 removes it. -/
  | arity (name : Label)
  /-- One of our units refers to the foreign function `name`, whose
  definition gives no ABI arity: it would not be an external of the
  image (`Linked.externs`, `Image.extArity`), so a call of it would reach
  an opaque foreign address and get stuck (PR 10's fourth review). -/
  | noArity (name : Label)
  /-- A piece's kind and contents disagree: an instruction outside `.text`,
  or `.bss` holding anything but labels and zero fill. -/
  | content (base : Nat)
  /-- The foreign piece at `base` is not opaque: it holds a directive other
  than a label or opaque bytes (`blank`), for instance an instruction.
  Foreign code is the environment's: the model never runs it, and the
  linked-image check does not compare it with the image (PR 10's first
  review). -/
  | notOpaque (base : Nat)
  /-- A directive of the piece at `base` uses the relocation modifier `m`
  on `name` (`name@m`, for instance `call helper@PLT`): milestone 3 has no
  GOT, PLT or TLS, so `Linked.exe` resolves no modifier (PR 10's third
  review). -/
  | modifier (base : Nat) (m : SymModifier) (name : Label)
  /-- An object one of our units may modify (`Component.writable`)
  overlaps the `.rodata` hull (`Linked.toImage`):
  for instance a non-`const` declaration (C17 6.7.3p7 (N1570's p6),
  6.2.7p2) that a foreign `.rodata` definition satisfies, where a store the source permits
  would fault. A declaration of a `const` object is no entry: lowering
  marks it read-only (`Lower.global`, Integration A), so the units never
  store to it and a foreign `.rodata` definition of it links. -/
  | readOnlyObject (name : Label)
  /-- A common definition of one of our units (`SymDef.common`) loses
  resolution to a foreign component's definition: the storage would be
  the foreign object's, where the semantics gives the units' common
  symbol a block of their own (`C.Linked.objDefs`). -/
  | commonForeign (name : Label)
  deriving DecidableEq, Repr

/-- **The profile of a link** (PIC PR 5; docs/design/CODE-MODELS.md,
section 10, D4): what is loaded and how the environment enters it.
* `exe`: an executable (a PIE or not), started by the kernel or by
  `ld.so` on its own stack. The environment's return label `envRet`
  is a label of a foreign `.text` piece (the startup code's): the
  milestone-2 machine's call in requires the environment to leave its
  address in the return slot (`X64.Image.envRet`).
* `lib`: a shared object, which `ld.so` maps at a bias of its choosing
  (as a `DT_NEEDED` dependency or through `dlopen`) and which the
  environment calls on its own stack. It has no single return address:
  `Open.lts` takes each call in's own (`Open.ForeignRet`), so no return
  label is asked of the link (`link`), and the milestone-2 machine's
  call-in protocol, the target semantics' only reader of `envRet` and of
  `exported` (`Open.lts` ignores both; the linked-image check reads them
  of its own executable-style link), does not apply (`Linked.toImageAs`). A `lib` link ignores the `envRet` it
  is given and takes `freshLabel` of its program instead, a label that
  resolves nowhere (`link_lib_envRet`), so the loader assumption's
  boundary (`X64.Boundary`: `stub`, `inCode` and `extRet` read the
  address of `envRet`) asks nothing of it either.

The other premises of a load are the same for both: the placement
(`bases`, each section's link address plus the load's one bias, as for a
PIE), and the stack `Stack` the one every
call in runs on (for a library, the caller's; docs/TRUST.md, *Shared
objects*). -/
inductive Profile where
  | exe
  | lib
  deriving DecidableEq, Repr

/-- The linked program the target semantics runs: the placed pieces, in
address order, after symbol resolution (losing definitions erased), and
its interface with the environment. -/
structure Linked where
  pieces : List Piece
  /-- The foreign functions that win resolution with an arity, and their
  arities (their fixed INTEGER-class parameters, `SymDef.arity`; for the
  open semantics metadata, not the arguments a call passes): the
  boundary's calls out (`Image.extArity`). -/
  externs : List (Label × Nat)
  /-- Our functions the environment may call (`Image.exported`). -/
  exported : List Label
  /-- The label of the return address the environment pushes when it calls
  in (`Image.envRet`). -/
  envRet : Label
  /-- The symbols of the symbol table (the winning global and weak
  definitions), checked against the produced image. -/
  symbols : List SymDef := []
  /-- The table of our units' volatile accesses (`Component.ownVols`, in
  link order). -/
  vols : List (Label × VolAcc) := []
  /-- The candidate ranges the link keeps; see `Linked.relroKept`. -/
  relro : List (Nat × Nat)
  /-- The link's profile (`link`'s `prof`, `LibLink.link_profile`): an
  executable's loaded footprint holds its whole stack, a shared
  object's, of the stack, only the 16 bytes below it (`Open.footprint`,
  whose other terms count in both). -/
  profile : Profile

/-! ## Symbol resolution -/

/-- The definitions of `l`, each with the index of its component. -/
def defsOf (cs : List Component) (l : Label) : List (Nat × SymDef) :=
  cs.zipIdx.flatMap fun (c, i) => (c.defs.filter (·.name == l)).map (i, ·)

/-- The definition every reference to `l` binds to: the strong one, else
the first weak one in link order. -/
def winner (cs : List Component) (l : Label) : Option (Nat × SymDef) :=
  let ds := defsOf cs l
  match ds.find? (fun d => !d.2.weak) with
  | some d => some d
  | none => ds.head?

/-- Component `i`'s definition of `l` is preempted: `l` binds to another
component's definition. -/
def preempted (cs : List Component) (i : Nat) (l : Label) : Bool :=
  match winner cs l with
  | some (j, _) => j != i
  | none => false

/-- Erase the label of a preempted definition (keeping its size), so that
the name resolves to the winner. -/
def erase (cs : List Component) (i : Nat) (p : Piece) (c : Component) : Piece :=
  { p with
    foreign := c.foreign
    dirs := p.dirs.map fun d => match d.directive with
      | .label l => if c.defs.any (·.name == l) && preempted cs i l then ⟨.byteArray ByteArray.empty, d.size⟩ else d
      | _ => d }

/-- Insert `x` into a list sorted by `key` (structural recursion, so that
the kernel evaluates it). -/
def insertBy {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

/-- Sort by `key`, stably (insertion sort). -/
def sortBy {α : Type} (key : α → Nat) (l : List α) : List α := l.foldr (insertBy key) []

/-! ## The linked program -/

/-! ## Relocation modifiers

Milestone 3 links statically with no GOT, PLT or TLS, and `Linked.exe`
resolves no modifier (`LinkModel.modValue` is `none`). Kraken evaluates an
unresolved `sym@MOD` to an unspecified value (`unresolvedSymbol`), and its
`Directive.usedLabels` omits such symbols, so `X64.Loaded.labels` does not
catch them either. Well-formedness therefore rejects every `sym@MOD` in a
linked program (`LinkError.modifier`; PR 10's third review). The traversal
mirrors Kraken's `Directive.usedLabels`, collecting `(m, l)` for each
`ConstExpr.sym m l` instead of the plain labels. -/

/-- The relocation modifiers `(m, l)` (`l@m`) of a constant expression. -/
def _root_.ConstExpr.symMods : ConstExpr → List (SymModifier × Label)
  | .label _ => []
  | .sym m l => [(m, l)]
  | .int64 _ | .before_current_instruction | .after_current_instruction => []
  | .add a b | .sub a b => a.symMods ++ b.symMods

def _root_.AddrExpr.symMods (a : AddrExpr) : List (SymModifier × Label) := a.disp.symMods

def _root_.RegOrMem.symMods {w} : RegOrMem w → List (SymModifier × Label)
  | .reg _ => []
  | .mem a => a.symMods

def _root_.AvxRegOrMem.symMods {w} : AvxRegOrMem w → List (SymModifier × Label)
  | .avx _ => []
  | .mem a => a.symMods

def _root_.Operand.symMods {w} : Operand w → List (SymModifier × Label)
  | .regOrMem o => o.symMods
  | .imm c => c.symMods

def _root_.ShiftCountExpr.symMods : ShiftCountExpr → List (SymModifier × Label)
  | .cl => []
  | .imm8 c => c.symMods

def _root_.RelRegOrMem.symMods : RelRegOrMem → List (SymModifier × Label)
  | .rel c => c.symMods
  | .reg _ => []
  | .mem a => a.symMods

def _root_.Operation.symMods {w} : Operation w → List (SymModifier × Label)
  | .mov d o | .add d o | .adc d o | .sub d o | .sbb d o | .and d o | .or d o | .xor d o
  | .cmp d o | .test d o | .bt d o | .bts d o | .btr d o | .btc d o => d.symMods ++ o.symMods
  | .movsx d m | .movzx d m => d.symMods ++ m.symMods
  | .push o => o.symMods
  | .pop d | .setcc _ d | .inc d | .dec d | .neg d | .not d | .mul d | .imul1 d
  | .div d | .idiv d | .xchg d _ | .xadd d _ | .cmpxchg d _ => d.symMods
  | .cmovcc _ _ m | .adcx _ m | .adox _ m | .mulx _ _ m
  | .tzcnt _ m | .lzcnt _ m | .bsf _ m | .bsr _ m | .popcnt _ m
  | .shlx _ m _ | .shrx _ m _ | .sarx _ m _ => m.symMods
  | .rorx _ m i => m.symMods ++ i.symMods
  | .imul d m o => (d.elim [] RegOrMem.symMods) ++ m.symMods ++ o.symMods
  | .lea _ a | .prefetch _ a | .cmpxchg16b a => a.symMods
  | .shl d c | .shr d c | .sar d c | .rol d c | .ror d c | .rcl d c | .rcr d c
  | .shld d _ c | .shrd d _ c => d.symMods ++ c.symMods
  | .jcc _ _ | .jrcxz _ => []
  | .jmp t _ | .call t _ => t.symMods
  | .cbw | .cwd | .leave | .movs _ | .stos _ | .bswap _ | .cld | .std | .ret | .ud2 | .hlt
  | .endbr64 | .nop _ | .nopalign _ _ | .mfence => []

def _root_.AvxOperation.symMods {w} : AvxOperation w → List (SymModifier × Label)
  | .movups d m | .vmovups d m | .movaps d m | .vmovaps d m | .vmovdqa d m | .subps d m | .addps d m | .movdqu d m
  | .movdqa d m | .paddd d m | .pshufb d m | .vmovdqu d m | .sha256rnds2 d m | .sha256msg1 d m
  | .sha256msg2 d m | .vmovdqu32 d m | .vmovdqa32 d m | .movapd d m | .movss d m | .movsd d m =>
    d.symMods ++ m.symMods
  | .pshufd d m i | .palignr d m i | .pblendw d m i | .vprord d m i | .vpsrld d m i =>
    d.symMods ++ m.symMods ++ i.symMods
  | .vpaddd d m₁ m₂ | .vpshufb d m₁ m₂ | .vpermi2q d m₁ m₂ | .vpermi2d d m₁ m₂ =>
    d.symMods ++ m₁.symMods ++ m₂.symMods
  | .vpternlogd d m₁ m₂ i | .vshufps d m₁ m₂ i | .vinserti64x4 d m₁ m₂ i =>
    d.symMods ++ m₁.symMods ++ m₂.symMods ++ i.symMods
  | .vmovIn _ _ m | .movIn _ _ m => m.symMods
  | .vmovOut _ d _ | .movOut _ d _ => d.symMods
  | .andps d m | .andpd d m | .andnps d m | .andnpd d m | .orps d m | .orpd d m
  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>
    d.symMods ++ m.symMods
  | .addss _ m | .addsd _ m | .subss _ m | .subsd _ m | .mulss _ m | .mulsd _ m
  | .divss _ m | .divsd _ m | .sqrtss _ m | .sqrtsd _ m | .minss _ m | .minsd _ m
  | .maxss _ m | .maxsd _ m | .cvtss2sd _ m | .cvtsd2ss _ m | .ucomiss _ m | .ucomisd _ m
  | .comiss _ m | .comisd _ m
  | .cvttss2si _ _ m | .cvttsd2si _ _ m =>
    m.symMods
  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => m.symMods
  | .vfmadd132ss _ _ m | .vfmadd132sd _ _ m | .vfmadd213ss _ _ m | .vfmadd213sd _ _ m
  | .vfmadd231ss _ _ m | .vfmadd231sd _ _ m | .vfmsub132ss _ _ m | .vfmsub132sd _ _ m
  | .vfmsub213ss _ _ m | .vfmsub213sd _ _ m | .vfmsub231ss _ _ m | .vfmsub231sd _ _ m
  | .vfnmadd132ss _ _ m | .vfnmadd132sd _ _ m | .vfnmadd213ss _ _ m | .vfnmadd213sd _ _ m
  | .vfnmadd231ss _ _ m | .vfnmadd231sd _ _ m | .vfnmsub132ss _ _ m | .vfnmsub132sd _ _ m
  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m =>
    m.symMods
  | .vmovq _ _ | .movq _ _ | .vzeroupper => []

def _root_.Instr.symMods : Instr → List (SymModifier × Label)
  | .regular _ _ op _ => op.symMods
  | .avx _ _ op => op.symMods

def _root_.Directive.symMods : Directive → List (SymModifier × Label)
  | .instr i => i.symMods
  | .word _ e => e.symMods
  | .label _ | .byteArray _ => []

namespace Linked

variable (L : Linked)

/-- The directives of the pieces from address `pos` on, with opaque gaps. -/
def layoutFrom : Nat → List Piece → List SDir
  | _, [] => []
  | pos, p :: ps => (if pos < p.base then [blank (p.base - pos)] else []) ++ p.dirs ++ layoutFrom p.hi ps

/-- **The linked program as one Kraken executable**: the pieces in address
order, the gaps between them opaque. Labels resolve within it, so a
reference to a name reaches the definition that won resolution. No
relocation modifier is resolved (no GOT, PLT or TLS in milestone 3; later
milestones use `LinkModel.resolver` of `model`). -/
def exe : Executable :=
  match L.pieces with
  | [] => { startAddr := 0, program := [] }
  | p :: ps => { startAddr := Int64.ofNat p.base, program := layoutFrom p.base (p :: ps) }

/-- The address of the first label `l` among the directives `ds` laid out
from `a`. -/
def labelFrom (l : Label) : Int64 → List SDir → Option Int64
  | _, [] => none
  | a, d :: ds => if d.directive.isLabel l then some a else labelFrom l (a + Int64.ofNat d.size) ds

/-- The address of a label in the linked program: where Kraken resolves it
in `exe` (`addr_eq`), computed by structural recursion. -/
def addr (l : Label) : Option Int64 := labelFrom l L.exe.startAddr L.exe.program

theorem labelFrom_eq (l : Label) : ∀ (ds : List SDir) (a : Int64) (r : ConstExpr → Option Int64),
    (Kraken.Executable.withAddresses ⟨a, ds, r⟩).findSome?
      (fun x => if x.directive.isLabel l then some x.addr else none) = labelFrom l a ds
  | [], a, r => by rw [Kraken.Executable.withAddresses]; rfl
  | d :: ds, a, r => by
    rw [Kraken.Executable.withAddresses]
    simp only [List.findSome?_cons, labelFrom]
    cases d.directive.isLabel l
    · simpa using labelFrom_eq l ds _ (fun _ => none)
    · rfl

/-- Kraken resolves a label of `exe` at `addr`. -/
theorem addr_eq (l : Label) : L.exe.labels.label? l = L.addr l :=
  labelFrom_eq l L.exe.program L.exe.startAddr L.exe.resolve?

/-- The pieces of one output section. -/
def ofKind (k : SecKind) : List Piece := L.pieces.filter (·.kind == k)

/-- The address range an output section spans, from its first piece to
the end of its last (`(0, 0)` without pieces). -/
def hull (k : SecKind) : Nat × Nat :=
  match L.ofKind k with
  | [] => (0, 0)
  | p :: ps => (p.base, (ps.getLast?.getD p).hi)

/-- **The link model** (the asm library's `LinkModel`) of a non-PIC static
link: nothing is indirect (no name is preemptible at run time: the link
unit is the whole executable), every name binds to the address of its
label in `exe`, and there are no GOT slots, PLT entries or TLS blocks (the
hooks of later milestones). -/
def model : X86Asm.Link.LinkModel where
  pre _ := false
  localDef l := (L.addr l).map fun a => { addr := a }
  sel l := (L.addr l).map fun a => { addr := a }
  got _ := none
  plt _ := none
  tp := 0
  gottpoff _ := none
  tlsgd _ := none
  tlsld _ := none
  tlsBlock _ := none

/-- The model is well formed (`LinkModel.Wf`). -/
theorem model_wf : L.model.Wf where
  sel_local _ _ := rfl
  -- No name is `inUnit` (the default): the two loader assumptions are
  -- vacuous for the static link.
  sel_inUnit _ h := (Bool.false_ne_true h).elim
  lookup _ h := (Bool.false_ne_true h).elim
  tls_static l o h := by
    simp [X86Asm.Link.LinkModel.tpoff, model] at h
    cases e : L.addr l <;> simp [e] at h

/-- The image is mapped as laid out: the layout's labels are the link
unit's definitions (the hypothesis `hplace` of the asm library's lowering
theorems). -/
theorem model_place (l : Label) : L.exe.labels.label? l = L.model.defAddr l := by
  simp only [VerifiedAsm.Link.LinkCore.defAddr, model, Option.map_map, addr_eq]
  cases L.addr l <;> rfl

/-- `S` for a relocation: the address the name binds to. -/
def symValue : Label → Option Int := L.model.symValue

/-- `S` for a relocation with a modifier: none in milestone 3. -/
def modValue : SymModifier → Label → Option Int := L.model.modValue

/-- The value of a data word of `n` bytes with constant `e`, placed at
`a`, as the assembler and linker compute it: a constant; a label
difference; or `sym + A` (`- P` when relative), by the asm library's
relocation arithmetic (`Fixup.value`), which fails when the value
overflows the field. Modified symbols (GOT, TLS) are out of scope. -/
def wordBytes (n : Nat) (e : ConstExpr) (a : Nat) : Option (List UInt8) :=
  match X86Asm.X86.wordShape n e with
  | some (.constant v) => some (X86Asm.Encode.leBytes n v)
  | some (.diff x y) => do
    let ax ← L.symValue x
    let ay ← L.symValue y
    some (X86Asm.Encode.leBytes n (ax - ay))
  | some (.abs _ _) | some (.pcRel _ _) => do
    let f ← X86Asm.X86.wordFixup n e
    match f.value L.symValue a L.modValue with
    | .ok v => some (X86Asm.Encode.leBytes n v)
    | .error _ => none
  | _ => none

/-- The initial bytes of a data directive of one of our units placed at
`a`: none for a label; a `byteArray`'s bytes (an empty one claiming `n`
bytes is `n` zero bytes, `blank`); a word's value (`wordBytes`). `none`
when the directive's declared size is not its byte count, or the word
cannot be resolved. -/
def dirBytes (d : SDir) (a : Nat) : Option (List UInt8) :=
  match d.directive with
  | .label _ => if d.size = 0 then some [] else none
  | .byteArray arr =>
    if arr.size = d.size then some arr.toList
    else if arr.size = 0 then some (List.replicate d.size 0)
    else none
  | .word n e => if n = d.size then L.wordBytes n e a else none
  | .instr _ => none

/-- **Well-formedness of a linked program** (decidable; `[]` when well
formed): of each two consecutive pieces, the first ends at or before
the second's base (address order, no overlap) and its kind's
`SecKind.rank` is at most the second's (`.text` and `.rodata`, of one
rank, then `.data`, `.bss`; the kinds of pieces, not ELF output
sections: a foreign `.init` or `.plt` gives `.text` pieces), each
piece ends in the canonical lower half (at most `2 ^ 47`), no label is defined
twice, instructions are only in `.text`, `.bss` holds only labels and zero
fill, every foreign piece is opaque (labels and `blank` only: no
instruction, so control enters foreign code only at an intercepted label,
and every other foreign address fails `X64.Fetch`; PR 10's first review),
every foreign function in `externs` (a winner with an arity, mentioned
by our units or not; that every one they mention has one is
`Link.link`'s `noArity`) has an arity of at most six (its fixed
INTEGER-class parameters), and no directive uses a relocation modifier (`sym@MOD`: no GOT,
PLT or TLS, and `Linked.exe` resolves none; PR 10's third review). -/
def wfErrors : List LinkError :=
  let order := (L.pieces.zip L.pieces.tail).filterMap fun (p, q) =>
    if p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank then none else some (LinkError.layout q.base)
  let high := if L.pieces.all (·.hi ≤ 2 ^ 47) then [] else [LinkError.tooHigh]
  let labels := L.pieces.flatMap Piece.labels
  let dups := (labels.zipIdx.filter fun (l, i) => (labels.take i).contains l).map (LinkError.duplicateLabel ·.1)
  let content := L.pieces.filterMap fun p =>
    let ok := p.dirs.all fun d => match p.kind, d.directive with
      | .text, _ => true
      | .bss, .label _ => true
      | .bss, .byteArray arr => arr.size == 0
      | .bss, _ => false
      | _, .instr _ => false
      | _, _ => true
    if ok then none else some (LinkError.content p.base)
  let opq := L.pieces.filterMap fun p =>
    let ok := p.dirs.all fun d => match d.directive with
      | .label _ => true
      | .byteArray arr => arr.size == 0
      | _ => false
    if !p.foreign || ok then none else some (LinkError.notOpaque p.base)
  let arity := L.externs.filterMap fun (g, n) => if n ≤ 6 then none else some (LinkError.arity g)
  let mods := L.pieces.flatMap fun p =>
    p.dirs.flatMap fun d => (Directive.symMods d.directive).map fun (m, l) => LinkError.modifier p.base m l
  order ++ high ++ dups ++ content ++ opq ++ arity ++ mods

/-- The loader's stack: the guard `[guardLo, stackLo)` and the stack
`[stackLo, top)`. -/
structure Stack where
  guardLo : Nat
  stackLo : Nat
  top : Nat

/-- **The process image of a linked program**: its executable, the
foreign functions our units call as the boundary's externals, our
exported functions, the environment's return label, the `.text` range as
the code, the `.rodata` range as read-only data (the hull of the
`.rodata` pieces, gaps included: docs/C-SEMANTICS.md, *Restrictions*,
12), with `relro`, and the loader's stack. -/
def toImage (st : Stack) : Image where
  exe := L.exe
  extArity g := L.externs.lookup g
  exported f := f ∈ L.exported
  envRet := L.envRet
  codeLo := (L.hull .text).1
  codeHi := (L.hull .text).2
  guardLo := st.guardLo
  stackLo := st.stackLo
  top := st.top
  readOnly := (if L.ofKind .rodata = [] then [] else [L.hull .rodata]) ++ L.relro

/-- **The process image of a linked program of profile `prof`**
(`Profile`): `toImage`, with no exported function for a shared object.
The image's exported functions are the milestone-2 machine's call-in
protocol (`X64.Boundary.envAddr`, `entry`, `entryFetch`), whose return
label a library does not have; `Open.lts` reads neither them nor
`envRet`, and takes its entries from the interface (`Open.Image.entries`). -/
def toImageAs (prof : Profile) (st : Stack) : Image :=
  { L.toImage st with exported := fun f => prof = .exe ∧ f ∈ L.exported }

end Linked

/-- The first address of every label among the directives `ds` laid out
from `a`, added to `m` (a label already in `m` keeps its address): one
pass over the directives, by tail recursion, into a search tree
(`labelIndex_get`; an ordered map, which the kernel evaluates, as the
tests' `decide` needs). -/
def Linked.labelIndex (m : Std.TreeMap Label Int64) : Int64 → List SDir → Std.TreeMap Label Int64
  | _, [] => m
  | a, d :: ds => Linked.labelIndex
      (match d.directive with
        | .label l => m.insertIfNew l a
        | _ => m)
      (a + Int64.ofNat d.size) ds

theorem Linked.labelIndex_get (l : Label) :
    ∀ (ds : List SDir) (m : Std.TreeMap Label Int64) (a : Int64),
      (Linked.labelIndex m a ds)[l]? = (m[l]?).or (Linked.labelFrom l a ds)
  | [], m, _ => by simp [Linked.labelIndex, Linked.labelFrom]
  | d :: ds, m, a => by
    rw [Linked.labelIndex, Linked.labelIndex_get l ds, Linked.labelFrom]
    cases hd : d.directive with
    | label l' =>
      simp only [Std.TreeMap.getElem?_insertIfNew, Kraken.Directive.isLabel]
      by_cases h : l' = l
      · subst h
        by_cases hm : l' ∈ m <;> simp [hm]
      · simp [h]
    | _ => simp [Kraken.Directive.isLabel]

theorem Linked.labelIndex_append (xs : List SDir) :
    ∀ (ys : List SDir) (m : Std.TreeMap Label Int64) (a : Int64),
      Linked.labelIndex m a (xs ++ ys) =
        Linked.labelIndex (Linked.labelIndex m a xs) (a + Int64.ofNat (xs.map (·.size)).sum) ys := by
  induction xs with
  | nil => intro ys m a; simp [Linked.labelIndex]
  | cons x xs ih =>
    intro ys m a
    simp only [List.cons_append, Linked.labelIndex, ih, List.map_cons, List.sum_cons, Int64.ofNat_add,
      Int64.add_assoc]

/-- `labelIndex` of the layout of the pieces `ps` from `pos` at the
address `a` (`Linked.layoutFrom`), read piece by piece by tail recursion
over the pieces, building no layout (`pieceIndex_eq`). -/
def Linked.pieceIndex (m : Std.TreeMap Label Int64) (a : Int64) (pos : Nat) :
    List Piece → Std.TreeMap Label Int64
  | [] => m
  | p :: ps =>
    let g := if pos < p.base then p.base - pos else 0
    Linked.pieceIndex (Linked.labelIndex m (a + Int64.ofNat g) p.dirs)
      (a + Int64.ofNat g + Int64.ofNat p.size) p.hi ps

theorem Linked.pieceIndex_eq :
    ∀ (ps : List Piece) (m : Std.TreeMap Label Int64) (a : Int64) (pos : Nat),
      Linked.labelIndex m a (Linked.layoutFrom pos ps) = Linked.pieceIndex m a pos ps
  | [], m, a, pos => by simp [Linked.layoutFrom, Linked.labelIndex, Linked.pieceIndex]
  | p :: ps, m, a, pos => by
    rw [Linked.layoutFrom, Linked.pieceIndex, List.append_assoc, Linked.labelIndex_append,
      Linked.labelIndex_append, Linked.pieceIndex_eq ps]
    by_cases h : pos < p.base
    · simp [h, Linked.labelIndex, blank, Piece.size]
    · simp [h, Linked.labelIndex, Piece.size]

/-- The extents `[a, a + n)` in `L` of the objects our units may modify
(`Component.writable`), those with an address (`Linked.addr`, read off
one index of the labels of `L`'s pieces, `pieceIndex`;
`writableExtents_eq`). -/
def Linked.writableExtents (L : Linked) (cs : List Component) : List (Nat × Nat) :=
  match (cs.filter (!·.foreign)).flatMap Component.writable with
  | [] => []
  | ws =>
    let idx := match L.pieces with
      | [] => ∅
      | p :: ps => Linked.pieceIndex ∅ (Int64.ofNat p.base) p.base (p :: ps)
    ws.filterMap fun (l, n) => idx[l]?.map fun a => (a.toBitVec.toNat, a.toBitVec.toNat + n)

theorem Linked.writableExtents_eq (L : Linked) (cs : List Component) :
    L.writableExtents cs = ((cs.filter (!·.foreign)).flatMap Component.writable).filterMap fun (l, n) =>
      (L.addr l).map fun a => (a.toBitVec.toNat, a.toBitVec.toNat + n) := by
  unfold Linked.writableExtents
  generalize (cs.filter (!·.foreign)).flatMap Component.writable = ws
  cases ws with
  | nil => rfl
  | cons w ws =>
    dsimp only
    congr 1
    funext ⟨l, n⟩
    simp only [Linked.addr, Linked.exe]
    split
    · simp [Linked.labelFrom]
    · simp only [← Linked.pieceIndex_eq, Linked.labelIndex_get, Std.TreeMap.getElem?_emptyc, Option.none_or]

/-- The first filter of `Linked.relroKept`: the candidates that meet no
other component's piece. -/
def Linked.relroCandidates (cs : List Component) : List (Nat × Nat) :=
  cs.zipIdx.flatMap fun (c, i) => c.relro.filter fun (lo, hi) =>
    lo < hi &&
      !(cs.zipIdx.any fun (c', j) => j != i && c'.pieces.any fun p => p.base < p.hi && lo < p.hi && p.base < hi)

/-- **The candidate ranges the link keeps** (docs/design/CODE-MODELS.md,
D5). The image check refuses an image whose model dropped one
(`ImageCheck.modelWith`). The extents are computed only when a candidate
remains; `relroKept_eq` states the filter. -/
def Linked.relroKept (cs : List Component) (L : Linked) : List (Nat × Nat) :=
  match Linked.relroCandidates cs with
  | [] => []
  | rs =>
    let ws := L.writableExtents cs
    rs.filter fun (lo, hi) => ws.all fun (a, b) => b ≤ a || b ≤ lo || hi ≤ a

theorem Linked.relroKept_eq (cs : List Component) (L : Linked) :
    Linked.relroKept cs L =
      (Linked.relroCandidates cs).filter fun (lo, hi) => (L.writableExtents cs).all fun (a, b) => b ≤ a || b ≤ lo || hi ≤ a := by
  unfold Linked.relroKept
  split <;> simp_all

/-- **A label of no directive of `ds`** (PIC PR 5): underscores, one
more than the lengths of all of `ds`'s labels together, so longer than
each (`labelFrom_freshLabel`). A shared object's link takes it as its
return label (`link`), which therefore resolves nowhere. -/
def freshLabel (ds : List SDir) : Label :=
  String.ofList (List.replicate ((ds.map fun d => match d.directive with
    | .label l => l.length
    | _ => 0).sum + 1) '_')

theorem labelFrom_freshLabel (ds : List SDir) (a : Int64) : Linked.labelFrom (freshLabel ds) a ds = none := by
  suffices h : ∀ (n : Nat) (es : List SDir) (a : Int64),
      (es.map fun d => match d.directive with | .label l => l.length | _ => 0).sum < n →
      Linked.labelFrom (String.ofList (List.replicate n '_')) a es = none from
    h _ ds a (by omega)
  intro n es
  induction es with
  | nil => intro _ _; rfl
  | cons d es ih =>
    intro a hn
    simp only [List.map_cons, List.sum_cons] at hn
    simp only [Linked.labelFrom]
    have hd : d.directive.isLabel (String.ofList (List.replicate n '_')) = false := by
      cases e : d.directive with
      | label l =>
        rw [e] at hn
        simp only [Kraken.Directive.isLabel, beq_eq_false_iff_ne]
        intro h; subst h; simp at hn; omega
      | _ => rfl
    rw [hd]; exact ih _ (by omega)

/-- **Static linking, as the model sees it.** Resolve the components'
symbols (`winner`), erase preempted definitions, place the pieces in
address order, and take as the boundary the foreign functions with an
arity (the externals) and our units' functions (the exported ones) that
won resolution; for an executable (`Profile.exe`, the default) `envRet`
is a label of a foreign `.text` piece, and a shared object
(`Profile.lib`) has no such requirement: its link ignores `envRet` and
takes `freshLabel` of its program, which resolves nowhere
(`link_lib_envRet`); every
name our units mention whose winner is a foreign function has an arity
(`LinkError.noArity`: otherwise it is no external, and a call of it gets
stuck). The names are all those mentioned (`Component.mentions`), not
only the undefined ones (`Component.refs`): a unit's call of a weak
function it defines itself binds to the foreign winner when that
definition loses (PR 18's third review). No object our units may modify
overlaps the `.rodata` hull (`LinkError.readOnlyObject`), and no common
definition of theirs loses to a foreign one (`LinkError.commonForeign`). A link that
succeeds keeps `Linked.relroKept` of the candidate ranges. Fails with
every error found, including those of `Linked.wfErrors`. -/
def link (cs : List Component) (envRet : Label) (prof : Profile := .exe) : Except (List LinkError) Linked :=
  let names := (cs.flatMap (·.defs)).map (·.name) |>.eraseDups
  let multi := names.filterMap fun l =>
    if ((defsOf cs l).filter (!·.2.weak)).length ≤ 1 then none else some (LinkError.multiplyDefined l)
  let undef := cs.zipIdx.flatMap fun (c, i) =>
    if c.foreign then [] else (c.refs.eraseDups.filter fun l => (winner cs l).isNone).map (LinkError.undefinedRef i)
  let notLabel := cs.zipIdx.flatMap fun (c, i) =>
    (c.defs.filter fun d => d.name ∉ c.labels).map fun d => LinkError.defNotLabel i d.name
  let pieces := sortBy (·.base) (cs.zipIdx.flatMap fun (c, i) => c.pieces.map fun p => erase cs i p c)
  let wins := names.filterMap fun l => (winner cs l).map fun (i, d) => ((cs[i]?.map Component.foreign).getD true, d)
  let L : Linked :=
    { pieces
      externs := wins.filterMap fun (f, d) => if f && d.func then d.arity.map (d.name, ·) else none
      exported := wins.filterMap fun (f, d) => if !f && d.func then some d.name else none
      envRet
      symbols := wins.map (·.2)
      vols := (cs.filter (!·.foreign)).flatMap Component.ownVols
      relro := []
      profile := prof }
  let env := if prof == .lib || pieces.any fun p => p.foreign && p.kind == .text && envRet ∈ p.labels then []
    else [LinkError.envRet envRet]
  let noArity := ((cs.filter (!·.foreign)).flatMap Component.mentions).eraseDups.filterMap fun l =>
    match winner cs l with
    | some (i, d) =>
      if (cs[i]?.map Component.foreign).getD true && d.func && d.arity.isNone then some (LinkError.noArity l) else none
    | none => none
  let commonForeign := cs.flatMap fun c => if c.foreign then [] else
    (c.defs.filter (·.common)).filterMap fun d => match winner cs d.name with
      | some (j, _) => if (cs[j]?.map Component.foreign).getD true then some (LinkError.commonForeign d.name) else none
      | none => none
  let roObj := if L.ofKind .rodata = [] then [] else
    ((cs.filter (!·.foreign)).flatMap Component.writable).filterMap fun (l, n) =>
      match L.addr l with
      | some a =>
        if a.toBitVec.toNat + n ≤ (L.hull .rodata).1 ∨ (L.hull .rodata).2 ≤ a.toBitVec.toNat then none
        else some (LinkError.readOnlyObject l)
      | none => none
  let errs := multi ++ undef ++ notLabel ++ noArity ++ L.wfErrors ++ env ++ roObj ++ commonForeign
  -- No check above reads `relro`.
  if errs.isEmpty then
    .ok { L with relro := Linked.relroKept cs L, envRet := if prof == .lib then freshLabel L.exe.program else envRet }
  else .error errs

/-- **A shared object's return label resolves nowhere** (PIC PR 5): so
its load asks nothing of it (`X64.Boundary`'s `stub`, `inCode` and
`extRet` are about the address of `envRet`). -/
theorem link_lib_envRet {cs : List Component} {envRet : Label} {L : Linked}
    (h : link cs envRet .lib = .ok L) : L.addr L.envRet = none := by
  have key : ∀ (b : Prop) [Decidable b] (x : Linked) (e : List LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → L = x := by
    intro b _ x e h
    by_cases hb : b
    · simp only [hb, ite_true, Except.ok.injEq] at h; exact h.symm
    · simp [hb] at h
  unfold link at h
  rw [key _ _ _ h]
  exact labelFrom_freshLabel _ _

/-! ## The loader assumption for a linked program -/

/-- **The initial data memory of a linked program** (`mem`, byte by byte;
for the machine's memory `byte s₀.data.dmem`): every byte of every piece
outside `.text` is mapped; our units' `.rodata` and `.data` hold their
directives' bytes as the linker resolved them (`Linked.dirBytes`); our
units' `.bss` is zero. Foreign data is mapped with contents the model
leaves open (the environment's). -/
structure InitMem (L : Linked) (mem : Nat → Option (BitVec 8)) : Prop where
  mapped : ∀ p ∈ L.pieces, p.kind ≠ .text → ∀ a, p.base ≤ a → a < p.hi → (mem a).isSome
  bytes : ∀ p ∈ L.pieces, p.foreign = false → (p.kind = .rodata ∨ p.kind = .data) →
    ∀ x ∈ p.withAddrs, ∃ bs, L.dirBytes x.2 x.1 = some bs ∧
      ∀ i (h : i < bs.length), mem (x.1 + i) = some bs[i].toBitVec
  zero : ∀ p ∈ L.pieces, p.foreign = false → p.kind = .bss → ∀ a, p.base ≤ a → a < p.hi → mem a = some 0

/-- **The loader assumption for a linked program** of profile `prof`
(`Profile`, an executable by default): it is well formed, the
loader assumption of its image holds (`X64.Loaded` of `Linked.toImageAs`: code unmapped as data,
guard unmapped, stack mapped, read-only data outside the stack, the
boundary's addresses), and the initial data memory is the linked
program's (`InitMem`), and its pieces lie above address 0 and apart
from the stack (`pieces`). `LinkCheck.check` establishes `InitMem` for the
bytes of a produced image (`check_initMem`); mapping those bytes is the
loader's part (docs/TRUST.md). -/
structure LinkLoaded (L : Linked) (st : Linked.Stack) (s₀ : MachineState) (prof : Profile := .exe) : Prop where
  wf : L.wfErrors = []
  loaded : Loaded (L.toImageAs prof st) s₀
  init : InitMem L (byte s₀.data.dmem)
  /-- **The program's pieces lie above address 0 and apart from the
  stack** (integration round 3): the loader maps the program's segments
  apart from the stack and its guard, and maps nothing at address 0. The
  System V x86-64 psABI (docs/SOURCES.md), §3.3.2, *Virtual Address
  Space*: "Processes begin with three logical segments, commonly called
  text, data, and stack"; §3.3.4, *Virtual Address Assignments*:
  "Programs that dereference null pointers are erroneous and a process
  should not expect 0x0 to be a valid address", and its conventional
  segment arrangement leaves 0 unmapped. `X64.Loaded` says so of the code
  (`codeSep`) and of the read-only data (`readOnly`) only. The static
  half, no piece at address 0, is a property of the produced image that
  the linked-image check verifies (`ImageCheck.zeroPieceProblems`,
  `checkFile_nil`). -/
  pieces : ∀ p ∈ L.pieces, 0 < p.base ∧ (p.hi ≤ st.guardLo ∨ st.top ≤ p.base)

/-! ## A single unit -/

/-- **A single unit as a linked program**: one `.text` piece holding the
unit's laid-out code (with its stubs for the externals and for the
environment's return, as the milestone-2 code generator emits them). -/
def Linked.single (code : Program) [l : Kraken.WellFormedLayout code] (externs : List (Label × Nat))
    (exported : List Label) (envRet : Label) : Linked where
  pieces := [{ foreign := false, kind := .text, base := l.start.toBitVec.toNat, dirs := (l.apply code).program }]
  externs
  exported
  envRet
  relro := []
  profile := .exe

theorem int64_ofNat_toNat (x : Int64) : Int64.ofNat x.toBitVec.toNat = x := by
  apply Int64.toBitVec_inj.mp
  simp

/-- The single unit's executable is the unit's laid-out code. -/
theorem single_exe (code : Program) [l : Kraken.WellFormedLayout code] (externs : List (Label × Nat))
    (exported : List Label) (envRet : Label) :
    (Linked.single code externs exported envRet).exe = code.toExecutable := by
  simp only [Linked.single, Linked.exe, Linked.layoutFrom, Nat.lt_irrefl, ite_false, List.nil_append,
    List.append_nil, int64_ofNat_toNat]
  rfl

theorem single_size (code : Program) [l : Kraken.WellFormedLayout code] :
    ({ foreign := false, kind := .text, base := l.start.toBitVec.toNat, dirs := (l.apply code).program } : Piece).size =
      Kraken.Program.size code :=
  Kraken.Program.map_size_toExecutable_eq code

/-- The single unit's code range is its code. -/
theorem single_code (code : Program) [l : Kraken.WellFormedLayout code] (externs : List (Label × Nat))
    (exported : List Label) (envRet : Label) (st : Linked.Stack) :
    ((Linked.single code externs exported envRet).toImage st).codeLo = l.start.toBitVec.toNat ∧
      ((Linked.single code externs exported envRet).toImage st).codeHi =
        l.start.toBitVec.toNat + Kraken.Program.size code :=
  ⟨rfl, congrArg (l.start.toBitVec.toNat + ·) (single_size code)⟩

/-- The single unit has no read-only data. -/
theorem single_readOnly (code : Program) [Kraken.WellFormedLayout code] (externs : List (Label × Nat))
    (exported : List Label) (envRet : Label) (st : Linked.Stack) :
    ((Linked.single code externs exported envRet).toImage st).readOnly = [] := rfl

/-! ## The separate-compilation statement -/

/-- **The shape of the separate-compilation theorem** (PLAN.md, *The
correctness theorems*, the primary form). For a compiler `compile` from
source units to our objects (`obj`: the object as a link component), a
semantics `srcLink` of source units linked with the specifications of
foreign components, a relation `Meets` saying a foreign object meets its
specification (the ABI and its behavioural contract), and the relation
`Init` of the initial machine state of a linked program to an initial
source state: whenever every unit compiles, the foreign objects meet
their specifications, the compiled objects and the foreign ones link
(`link`) into `L`, and the loader assumption holds (`LinkLoaded`), the
machine running `L`'s image refines the linked sources. Calls between
linked components are internal: they do not appear in either trace; the
traces have the environment's events only, the boundary of `L`
(`Linked.externs`, `Linked.exported`).

The whole-program theorem is the corollary in which the foreign
components are the C library and the startup files. A single unit with
its externals as stubs is `Linked.single`. This is a statement shape (a
`Prop`), not yet a theorem: the C semantics (`docs/C-SEMANTICS.md`) and
the milestone-3 compiler instantiate it. -/
def SepCompCorrect {Src Obj Spec σ : Type} (compile : Src → Except String Obj) (obj : Obj → Component)
    (Meets : Component → Spec → Prop) (srcLink : List Src → List Spec → Sem.LTS σ Spike.Event)
    (Init : Linked → MachineState → σ → Prop) (envRet : Label) : Prop :=
  ∀ (units : List Src) (objs : List Obj) (foreign : List (Component × Spec)) (L : Linked)
    (st : Linked.Stack) (s₀ : MachineState) (src₀ : σ),
    units.mapM compile = .ok objs →
    (∀ fc ∈ foreign, Meets fc.1 fc.2) →
    link (objs.map obj ++ foreign.map (·.1)) envRet = .ok L →
    LinkLoaded L st s₀ → Init L s₀ src₀ →
    Sem.Refines (X64.lts (L.toImage st)) (.wait s₀ []) (srcLink units (foreign.map (·.2))) src₀

end VerifiedCC.Target.Link
