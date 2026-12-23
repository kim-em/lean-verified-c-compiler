/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.Elf
import VerifiedCC.Target.ImageFast
import VerifiedCCSpec.Target.X64.Open
import VerifiedAsm.Program.Print
import VerifiedAsm.Program.Check
import LeanCFrontend.Ast.LibcBuiltins

/-!
# The linked-image check of a linked file (PLAN.md, *Testing*, item 6)

`checkFile` runs the linked-image check `LinkCheck.check` on an ELF
executable or shared object produced by `ld` (the file kinds
`Elf.File.toRawImage` reads), against the model built from our compiled
units and the declared foreign components:

1. the file is read (`Elf.parse`) and turned into the loader's view
   (`Elf.File.toRawImage`);
2. **our units** (`CompiledUnit`: pieces of Kraken directives with their
   layout sizes, and their global and weak symbols, as the code generator
   produces them) are placed where the linker put them: every piece starts
   with a label (its *anchor*: a function, object or section label, not a
   `.L` label, so `as` keeps it in the symbol table), and the piece's base
   is the value of the one symbol of that name in the image's symbol table
   (`place`). An anchor is not preemptible: a local label (matched with a
   local symbol) or a strong symbol of the unit (matched with a global
   one), never a weak one, whose image symbol is the winner's when it
   loses. Everything else about our pieces (the addresses of their
   other labels, their instruction bytes, their data, their sizes and
   permissions) is then checked, not read;
3. **the foreign components** are the rest of the image: every byte of
   an allocated section that is not one of our pieces is an opaque foreign
   piece of the section's kind (`foreignPieces`), with the image's global
   and weak symbols in it (and a shared object's local definitions the
   reader keeps, `Elf.File.rawSymbols`) as its definitions (symbols the linker defines
   past the end of a section, such as `_end`, label no byte and are left
   out) and, for the foreign functions
   the declarations name (`ForeignFn`: the name and the function's
   contract: its fixed parameters' (those the prototype specifies) numbers of INTEGER and SSE arguments,
   all of them for a non-variadic prototype, and its result's class),
   their arities (the INTEGER count). The
   environment's return label (`envRet`) is a symbol of the image in
   foreign code;
4. the components are linked by the model's linker (`Link.link`, which
   also checks the linked program's well-formedness `Linked.wfErrors`:
   layout, opaque foreign pieces, no relocation modifier `sym@MOD`,
   arities at most six, and a declared arity for every foreign function
   our units refer to, `LinkError.noArity`), and the result is checked
   against the image (`LinkCheck.check`);
5. every retained relocation (`ld --emit-relocs`) applying to one of our
   pieces (by its address, unless its relocation section is that of a
   section that is not loaded, `unloadedRelocs`) is one the static model
   supports (`R_X86_64_64`, `_PC32`, `_PLT32`, `_32`, `_32S`: no GOT, TLS
   or dynamic relocation);
6. our instructions are read back by the asm library's decoder and by the
   independent disassembler (`objdump`'s listing of the file), each
   compared with the model's instruction (`Disasm.decodeErrors`,
   `Disasm.disasmErrors`, which reads `objdump`'s row of the image's
   section at the address, with the image's bytes);
7. the rest of the loader's view (`imageProblems`): the externals'
   addresses are executable, distinct, and not the environment's return
   label's (`boundaryProblems`; `X64.Boundary`'s `extAddr`, `extInj`,
   `extRet`); no loadable data segment meets the model's code range
   (`segmentProblems`), and no writable or executable one its `.rodata`
   hull (`roSegmentProblems`; the kept `PT_GNU_RELRO` ranges, usually in
   a writable segment, have their own checks, `relroMapProblems` and
   `dynamicProblems`); in an executable, the entry point is executable,
   outside our pieces, and, when a startup symbol is supplied, that
   symbol's (`entryProblems`; a shared object's `e_entry` is read with
   the header but not validated as a startup address, and it has no
   startup symbol, `entryProblemsOf`); in a shared object, every
   `R_X86_64_JUMP_SLOT` slot is on the `PT_GNU_RELRO` pages and the
   loader metadata either lies wholly on those protected pages or meets
   no writable load's pages (`sharedLoadProblems`; backing by a load is
   not checked there; in the full check only the lookup tables can take
   the second choice), and the initialisers and finalisers are
   foreign code (`initFiniProblems`), both part of `dynamicProblems`;
   our direct
   branches, resolved at their addresses, reach a declared foreign
   function's address or the start of an instruction of ours
   (`callTargetProblems`);
8. with the source interface of our units (`iface`: `Open.ifaceOf` of the
   C units, which `lean-cc --check-image --c-unit` passes), the foreign
   definitions of their declarations fit (`ifaceProblems`: the loader
   assumption's `Open.objsFit` and `Open.declsFit`; PR 21's second
   review).

Our symbols' ELF types are those of the units' winning definitions
(`symTypeProblems`, part of `model`), and each of our pieces is placed
at a multiple of its alignment (`UnitPiece.align`, the compiled
section's `ObjSection.align`: `LinkCheck.alignErrors` of `placements`,
part of `model`; PR 21's first review).

A weak definition of ours that loses to a weak foreign one is refused
(`weakTie`): the image's linker chose by link order, and the
separate-compilation statement links our units first.

A declared foreign function must be a function the image defines outside
our pieces (`foreignMissing`). With the prototypes the caller supplies
(`checkFile`'s `protos`, `protosOf` of the C units; whether or not it
also supplies their interface, and none by default), a declared
contract with a prototype of its name agrees with it (`arityProblems`):
the compiled units carry no prototypes, so without `protos` nothing is
compared. A contract has at most eight SSE arguments (`sseProblems`,
reported once the model is built; the INTEGER bound, six, is the link
model's, `LinkError.arity`, reported while building it).

`checkFile_nil`: a file passing the check parses, its image is `R`, `L`
is exactly `model`'s result (the link of our units as `place` puts them
and then a foreign component, `ours ++ [fc]`: the order of `Main.LinkedFrom`,
compiled units before the foreign components; PR 21's eighth review), every problem list is empty, `L.wfErrors =
[]` (the `wf` part of `Link.LinkLoaded`), the data the loader maps from
the file is `L`'s initial memory (`InitMem`, the `init` part), none of
`L`'s code is mapped as data by a section or a segment (the image's part
of `X64.Loaded.code`), no writable or executable segment meets `L`'s
`.rodata` hull (for the `PT_GNU_RELRO` ranges see `relroMapProblems` and
`dynamicProblems`), the externals' addresses satisfy `BoundaryAddrs`,
and, in an executable checked with a startup symbol, the entry point is
that symbol's.

`CompiledUnit.toProgram` gives the unit as an asm-library `Program`,
printed as GNU `as` source by `Program.print`: the text the driver
assembles. A unit's anchors and labels are its program's symbols.
-/

namespace VerifiedCC.Target.ImageCheck

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck

/-- One piece (input section) of a compiled unit: its kind and its laid-out
directives, the first a label (the anchor). -/
structure UnitPiece where
  kind : SecKind
  dirs : List SDir
  /-- The alignment the piece needs (an input section's `sh_addralign`,
  `ObjSection.align`: its objects are aligned relative to its start), so
  the image must place it at a multiple of it (`placements`, checked by
  `LinkCheck.alignErrors` in `model`). -/
  align : Nat := 1

/-- A compiled unit, as the code generator produces it. -/
structure CompiledUnit where
  name : String
  pieces : List UnitPiece
  /-- Its global and weak symbols; every other label is local to it. -/
  defs : List SymDef
  /-- The objects it defines or declares that its code may modify, with
  their sizes (`Component.writable`, as `Obj.writable`); see `Link.link`
  and `modelWith`. -/
  writable : List (Label × Nat) := []
  /-- The external symbols it gives hidden visibility, defined or not (its
  asm program's global symbols of visibility `hidden`,
  `Compile.Opts.hiddenDefault` and the `visibility` attributes;
  `visProblems` compares them with the image). -/
  hidden : List Label := []
  /-- Its table of volatile accesses (`Component.vols`, as `Obj.vols`):
  carried into the placed component, not checked against the image. -/
  vols : List (Label × VolAcc) := []

/-- A declared foreign function: its name and its calling convention
(its contract): its numbers of INTEGER-class arguments (`arity`, the
link model's arity, `Link.SymDef.arity`) and of SSE-class arguments
(`sse`, `float` and `double`), and whether its result is in `%xmm0`
(`sseRet`, a `float` or `double` result) rather than `%rax` (an INTEGER
one) or none (`void`). Under the System V ABI arguments within the
registers take the next register of their own class (psABI §3.2.3), so
the counts fix the occupied registers of each bank whatever the order of
the classes; which parameter position uses which register, and the
widths, are the prototype's and the ABI relation's (`Abi.AbiMatch`). For
a variadic function the counts are its fixed parameters' (those the
prototype specifies), so they account for the fixed arguments' registers
only: a call's whole layout, its trailing arguments' registers included,
is the ABI relation's. The link model's arity gates on the INTEGER count
(`LinkError.arity`, `noArity`) go in PR C3; the prototype comparison
(`arityProblems`, SSE count and result class included) is a check of
this file's, which C3 does not remove by itself. -/
structure ForeignFn where
  name : Label
  arity : Nat
  sse : Nat := 0
  sseRet : Bool := false
  deriving DecidableEq, Repr

/-- A contract as `--foreign` spells it, without the name: `N` (INTEGER
arguments, an INTEGER or `void` result), `N+M` with `M` SSE arguments,
and `:sse` after either for a result in `%xmm0`. -/
def ForeignFn.sig (d : ForeignFn) : String :=
  s!"{d.arity}{if d.sse = 0 then "" else s!"+{d.sse}"}{if d.sseRet then ":sse" else ""}"

/-- The most SSE-class arguments a contract may have: `%xmm0`-`%xmm7`
(psABI §3.2.3; a further one would go on the stack, which the compiler
does not pass). The INTEGER bound, six, is the link model's
(`LinkError.arity`). -/
def maxSse : Nat := 8

/-- Why a linked file fails the check. -/
inductive Problem where
  | elf (e : Elf.Error)
  /-- Piece `i` of the unit does not start with a label. -/
  | noAnchor (unit : String) (i : Nat)
  /-- The anchor of a piece is not in the image's symbol table. -/
  | anchorMissing (unit : String) (l : Label)
  /-- The anchor names more than one symbol of the image. -/
  | anchorAmbiguous (unit : String) (l : Label)
  /-- The anchor is a weak symbol of the unit: if it loses resolution, the
  image's symbol of that name is the winner's, not our piece's. -/
  | anchorWeak (unit : String) (l : Label)
  /-- The anchor's piece is not inside the allocated section its symbol's
  section index names. -/
  | anchorSection (unit : String) (l : Label)
  /-- The anchor's symbol names a thread-local section (`SHF_TLS`, another
  object's TLS: `Elf.File.tlsErrors`): our units have no thread-local
  storage, and a piece there would be bytes of the TLS initialization
  image, or no memory of the image at all (`.tbss`). -/
  | anchorTls (unit : String) (l : Label) (sec : String)
  /-- The link kept some of the unit's pieces and discarded others
  (`--gc-sections`; issue #244): the anchor `kept` is in the image's
  symbol table, `missing` is not. Only a whole unit may be discarded
  (`unitDiscarded`). -/
  | discardPartial (unit : String) (kept missing : Label)
  /-- No anchor of the unit is in the image, but a symbol of the name of
  one of its definitions is: whether the link discarded the unit cannot
  be told (`unitDiscarded`). -/
  | discardDefined (unit : String) (name : Label)
  /-- No unit's anchors or symbols are in the image (`discardsOf`): the
  link discarded every unit, or the image's symbols were stripped;
  either way nothing would be compared with a model. -/
  | allDiscarded (units : List String)
  /-- The units `units` seem discarded, but no unit's local anchor is
  retained in the image to witness that its local symbols were not
  stripped (`discardsOf`). -/
  | discardUnwitnessed (units : List String)
  /-- The image carries `n` identical records of the unit, but fewer than
  `n` copies of one of the labels that place its pieces, and not none:
  the link kept some copies, or parts of them, and discarded the others
  (`--gc-sections`), and which cannot be told (`discardsOf`). -/
  | discardCopies (unit : String) (n : Nat)
  /-- `LinkError.layout base`, with the two pieces it is about: the piece
  at `base` and the one before it in address order (`layoutPairs`,
  `linkProblems`). -/
  | layout (base : Nat) (why : String)
  /-- One of our units refers to a foreign label in code with no declared
  contract (`ForeignFn`): the boundary could not intercept a call to it. -/
  | noContract (name : Label)
  /-- A direct branch of our code at `addr` (a `call`, `jmp` or `jcc`,
  naming `names`), resolved there, reaches `dest` (none: no address),
  which is neither a declared foreign function's address nor the start
  of an instruction of ours: say a foreign data object that won
  resolution of a called name, or `helper+1` (PR 18's fifth review). -/
  | callTarget (addr : Nat) (names : List Label) (dest : Option Nat)
  /-- A weak definition of one of our units lost to a weak definition in
  the foreign part: which weak definition wins depends on the link order,
  and the separate-compilation statement links our units first, where
  ours would win. -/
  | weakTie (name : Label)
  /-- A foreign function is declared with two different contracts
  (`ForeignFn`: in an argument count or in the result's class), the
  first two of which are `a` and `b`. -/
  | foreignConflict (name : Label) (a b : ForeignFn)
  /-- An exported function's address is not one the model can fetch an
  instruction at (`X64.Fetch`). -/
  | notFetchable (name : Label)
  /-- The environment's return label is not a symbol of the image. -/
  | envRetMissing (l : Label)
  /-- A declared foreign function is not a function the image defines
  outside our pieces. -/
  | foreignMissing (name : Label)
  /-- A declared foreign function's address is not one the boundary can
  intercept (`X64.Boundary`: executable, distinct from the other foreign
  functions' and from the environment's return label's). -/
  | boundary (name : Label) (why : String)
  /-- A loadable segment that is not executable maps memory in the
  model's code range. -/
  | segmentInCode (index : Nat)
  /-- A loadable segment that is writable or executable maps memory in
  the model's `.rodata` hull (`roSegmentProblems`). -/
  | segmentInReadOnly (index : Nat)
  /-- The entry point is not the startup code's. -/
  | entry (why : String)
  /-- One of our symbols has another ELF type in the image than the unit
  declares (`STT_FUNC` for a function, `STT_OBJECT` for an object). -/
  | symType (name : Label) (type : Nat)
  /-- One of our external symbols has another visibility in the image's
  symbol table than our units give it (`STV_HIDDEN` if one of them makes
  it hidden, else `STV_DEFAULT`; `visProblems`). -/
  | visibility (name : Label) (want got : Nat)
  /-- A name one of our units makes hidden has no strong global
  (`STB_GLOBAL`) definition in the image: a hidden reference binds only
  within the static link, never to a shared library's definition. This
  problem alone asks for a strong definition within the static link,
  whatever supplies it (a C unit, an assembly object, `--defsym`); the
  image is admitted only when besides a unit of ours defines the name
  hidden itself (`hiddenByReference`). That a checked C unit defines it
  is also `C.Linked.WF.visDef`'s, on the paths that run `CLinkCheck`
  (the driver's link, `--check-image` with C units only; a mix with
  registry units does not, `CheckImage`). A weak definition is outside
  `SymbolAttrs.visOnly` (`visProblems`). -/
  | hiddenUndefined (name : Label)
  /-- A name our units make hidden only by a hidden declaration's
  undefined reference: no unit of ours defines it hidden (its definition
  is a default one of ours, or foreign, hidden or not: the admitted image
  needs a unit of ours to supply the strong hidden definition), yet the
  reference makes the
  linked definition hidden (the linker merges a symbol's visibilities to
  the most constraining). Whether a compiler emits the reference is not
  fixed by the source: GCC drops one in code it discards (`(void)x`,
  `0 && f()`, an unused `static inline` body), leaving the definition
  default, so the linked visibility would depend on the compiler;
  refused (a restriction: round 8 of PR #469). -/
  | hiddenByReference (name : Label)
  /-- A name one of our units makes hidden is a library or reserved name
  (`libraryName`), one GCC may call on its own: GCC can lower a loop to a call of `memset` or
  `memcpy` in a unit whose source calls neither, and in a
  position-independent executable GNU ld makes a hidden definition local
  when such a call (`R_X86_64_PLT32`) refers to it; an undefined
  reference GCC makes itself is default whatever the declaration's
  visibility (GCC 11, measured). The linked visibility would depend on
  what GCC emits for the other units; refused, in every image, for every
  such name, the refusal broadened from GCC's calls to the library and
  reserved names (a restriction: round 9 of PR #469, and the ruling
  before its round 11). -/
  | hiddenCallTarget (name : Label)
  /-- A name one of our units makes hidden is defined in a shared object
  by a local symbol only: the linker made the hidden definition local in
  the output's `.symtab` (`STB_LOCAL`), as GNU ld 2.41 and lld do. Not
  supported yet in a shared object (the shared-object slice after PIC PR
  5); in a dynamically linked executable such a definition is checked at
  its address (`hiddenLocalUnwitnessed` otherwise). -/
  | hiddenLocalized (name : Label)
  /-- A name one of our units makes hidden is defined in an executable by
  a local symbol only (as when the linker makes it local: GNU ld 2.41, in a
  dynamically linked executable, under `--export-dynamic`, or in a
  position-independent executable for a symbol an `R_X86_64_PLT32`
  relocation refers to; lld always), and the
  reader did not keep it as a localised definition: the image is
  statically linked (`dynamic` false: the reader reads localised
  definitions of dynamically linked files only), or the local symbol is
  not a local function or object of nonzero size whose section index is
  an ordinary one (not `SHN_UNDEF` or a reserved index such as `SHN_ABS`)
  naming an allocated section holding all of it, whose
  name no other local symbol (section
  and file symbols aside), no non-local symbol of `.symtab`, defined or
  not, and no entry of `.dynsym` has (`Elf.File.localCandidate`,
  `Elf.File.rawSymbols`). (A thread-local local symbol is not among the
  defined symbols this check reads, `Elf.File.definedSymbols`: a name
  with no other definition is `hiddenUndefined`.) A localised definition
  the reader keeps is compared at the model's address, with its size and
  type (`LinkCheck.symErrors`), and must be hidden or default
  (`visibility` otherwise). -/
  | hiddenLocalUnwitnessed (name : Label) (dynamic : Bool)
  /-- A name one of our units defines with the default visibility, and
  makes hidden nowhere, is defined in an executable by a local symbol
  only, which the reader keeps as a localised definition: the image's
  binding of the name is not the one our units give it. The check
  observes the two facts, not the visibility of the definition the
  linker was given: the definition may have been default and made local
  (a foreign object's hidden reference to it, merged to the most
  constraining visibility, or a localisation rule naming it), or hidden,
  where the units checked are not the ones linked (`--c-unit` without
  the original visibility options, as `-fvisibility=hidden`, or with
  sources whose visibility attributes changed since the link). In a
  shared object, such a definition is not compared (round 12 of PR
  #469). -/
  | defaultLocalized (name : Label)
  /-- A retained relocation of our pieces that the static model does not
  support. -/
  | reloc (addr type : Nat)
  /-- The asm library's decoder reads something else from our code at
  `addr` (`Disasm.decodeErrors`). -/
  | decode (addr : Nat) (why : String)
  /-- The independent disassembler reads something else from our code at
  `addr` (`Disasm.disasmErrors`). -/
  | disasm (addr : Nat) (why : String)
  /-- The model's linker rejects the components. -/
  | link (e : LinkError)
  /-- The image disagrees with the model. -/
  | image (e : ImageError)
  /-- The foreign definitions of the objects our units declare are not at
  least as large as the declarations (`Open.objsFit`, the loader
  assumption `Open.LinkLoaded.objsFit`); `names` are the objects that
  fail it. -/
  | objsFit (names : List Label)
  /-- The foreign definitions of what our units declare are not where the
  declarations say (`Open.declsFit`: aligned, inside one foreign data
  piece, disjoint, functions at an address in foreign code that labels
  them, with a function symbol, every label our pieces mention with an
  address; `Open.LinkLoaded.declsFit`). Each list is filled from its
  own clauses, independently of the others: `objs` are the objects that
  fail (a), (b) or (d), `funs` the functions that fail (c),
  `unaddressed` the labels our pieces mention that have no address, (e).
  -/
  | declsFit (objs funs unaddressed : List Label)
  /-- A piece of the program starts at address 0 (`Link.LinkLoaded.pieces`:
  the loader maps nothing there); `foreign` says whose, `hi` is its end. -/
  | pieceAtZero (foreign : Bool) (hi : Nat)
  /-- A foreign function our units call is declared (`ForeignFn`, its
  contract) as `declared`, but the units' prototype (`protosOf`,
  compared by `arityProblems`) gives `proto`: another number of INTEGER
  or SSE arguments, or another result class. -/
  | arity (name : Label) (declared proto : ForeignFn)
  /-- A foreign function is declared (`ForeignFn`, its contract) with `n`
  SSE-class arguments, more than `%xmm0`-`%xmm7` hold (`maxSse`). -/
  | sseArity (name : Label) (n : Nat)
  /-- The dynamic loader writes the field `[lo, hi)` of a dynamic
  relocation, which meets our pieces (lane D: our bytes would not be the
  file's once loaded). -/
  | dynReloc (lo hi : Nat)
  /-- The executable's dynamic symbol table defines `name` inside our
  pieces: a shared library could bind to our definition, which the
  model does not cover (interposition by our units; lane D). -/
  | dynExport (name : Label)
  /-- A shared object's dynamic symbol `name` is not an export the check
  promises (`sharedExportProblems`, docs/design/CODE-MODELS.md,
  section 10), for the reason `why`. -/
  | sharedExport (name : Label) (why : String)
  /-- A candidate `PT_GNU_RELRO` range meets what `dynamicProblemsWith`
  or `relroExecProblems` forbids (lane D). -/
  | relro (lo hi : Nat)
  /-- The dynamic section `[lo, hi)` meets our pieces: the loader writes
  in it (the `DT_DEBUG` entry's value, which glibc sets to its debugger
  interface), so our bytes there would not be the file's once loaded
  (PR 21's fourth review). -/
  | dynSection (lo hi : Nat)
  /-- A page of the range the loader makes read-only after relocation
  (`PT_GNU_RELRO`, `[lo, hi)` rounded down to pages) is in no loadable
  segment's pages: glibc's `_dl_protect_relro` `mprotect`s the whole
  range, which fails on an unmapped page, and the loader then aborts
  before `e_entry` (PR 21's sixth review). -/
  | relroUnmapped (lo hi : Nat)
  /-- In a PIE: an encoding of our instruction (or a data word of our
  code) at `addr` has an absolute relocation, whose value would change
  with the load bias (docs/design/CODE-MODELS.md, section 5, rule 1). -/
  | absCode (addr : Nat)
  /-- In a PIE: our address word at `addr` is not 8 bytes, or not
  relocated by exactly one bias relocation (`Elf.File.biasRelocs`) of its
  link-time value, or a bias relocation meets our pieces elsewhere than
  at an address word (rule 2). -/
  | relative (addr : Nat) (why : String)
  /-- In a PIE: the alignment `align` of a piece of the unit (or of a
  foreign object our units declare) does not divide the largest `p_align`
  of the loadable segments, so a load bias need not keep it (rule 3). -/
  | biasAlign (what : String) (align : Nat)
  /-- In a PIE: the piece at `base` ends past every loadable segment's
  pages, so the bias rule does not keep it below `2 ^ 47` (rule 4). -/
  | beyondLoads (base : Nat)
  /-- More than one candidate `PT_GNU_RELRO` header; see
  `relroCountProblems`. -/
  | relroMultiple (n : Nat)
  /-- A nonempty candidate `PT_GNU_RELRO` range the link dropped
  (`Linked.relroKept`); see `modelWith`. -/
  | relroDropped (lo hi : Nat)
  /-- A shared object's `R_X86_64_JUMP_SLOT` field at `addr`, for the
  name `name`, is not wholly on the pages its one `PT_GNU_RELRO` range
  protects (`sharedLoadProblems`, PIC PR 4b). -/
  | slotUnprotected (addr : Nat) (name : String)
  /-- A shared object's loader metadata `name` at `[lo, hi)` (a lookup
  table, the dynamic section, `PT_DYNAMIC`, or a nonempty initialiser or
  finaliser table) has
  bytes on a writable loadable segment's pages and is not wholly on the
  pages its `PT_GNU_RELRO` range protects (`sharedLoadProblems`). -/
  | metaWritable (name : String) (lo hi : Nat)
  /-- A shared object's initialiser or finaliser `what` (a tag, or an
  entry of a table one names) fails `initFiniProblems` for the reason
  `why`. -/
  | initFini (what why : String)
  -- The refusals of a link with commons (docs/design/COMMON-EVIDENCE.md,
  -- section 8; `ImageCommons.checkFileCommons`).
  /-- A standalone check with our commons and no link map (`--link-map`). -/
  | commonNoMap
  /-- A check with our commons that includes a registered `--unit`, `unit`
  (no source: `ourCommonNames` and `srcAt` are source-relative). -/
  | commonRegistered (unit : String)
  /-- A line of a table the map parser reads fits none of its records. -/
  | commonMapUnreadable (line : String)
  /-- A section the evidence of `name` reads (`what`) has no map row. -/
  | commonMapIncomplete (name : Label) (what : String)
  /-- An input the evidence needs cannot be identified or read (`what`). -/
  | commonInputUnknown (what : String)
  /-- Two occurrences share the spelling `input`, where ownership is read. -/
  | commonInputAmbiguous (input : String)
  /-- The relative input order of the relevant occurrences cannot be read
  from one `SORT`-free statement (`why`). -/
  | commonOrderUnknown (why : String)
  /-- The input `input` has a row of our name `name` outside the admitted
  forms (`why`). -/
  | commonInputForm (input : String) (name : Label) (why : String)
  /-- Unit `unit`'s input cannot be shown to be its object (`why`). -/
  | commonUnitInput (unit : String) (why : String)
  /-- The foreign component of the input `input` lists the external names
`got` (`Component.extSyms`), not the input's own, `want`
(`ImageCommons.inputExtSyms`). -/
  | foreignExtSyms (input : String) (got want : List Label)
  /-- The section of a regular row of `name` in `input` is not placed
  once, at its size (`why`). -/
  | commonInputSection (input : String) (name : Label) (why : String)
  /-- The common allocation of `name` is not witnessed (`why`). -/
  | commonAllocation (name : Label) (why : String)
  /-- An active script assignment targets our name `name`. -/
  | commonAssigned (name : Label)
  /-- The regular provider of `name` is not the witnessed row where the
  image and the model put it (`why`). -/
  | commonProvider (name : Label) (why : String)
  /-- A foreign regular winner of `name` with input `st_size = 0`. -/
  | commonProviderUnsized (name : Label)
  /-- A function wins over our object common `name`. -/
  | commonProviderKind (name : Label)
  /-- The image row of `name` differs from the model's (`why`). -/
  | commonRow (name : Label) (why : String)
  /-- The model's and the witness's contributions to `name` differ. -/
  | commonContribution (name : Label)
  /-- A row of `name`'s evidence is in the discarded list (`why`). -/
  | commonDiscarded (name : Label) (why : String)
  /-- A unit discarded whole has a common definition. -/
  | commonDiscardedUnit (unit : String)
  /-- A shared object (`lib`) check with our commons. -/
  | commonShared
  /-- Our name `name` is in the image's `.dynsym`. -/
  | commonDynamic (name : Label)
  /-- An `R_X86_64_COPY` relocation names our name `name`, or copies into
  one of the link's common pieces. -/
  | commonCopy (name : Label)
  /-- `checkFile` (the common-free entry) is given unit `unit` with the
  common-form definition `name`. -/
  | commonEntry (unit : String) (name : Label)
  deriving Repr, BEq

instance : ToString Problem where
  toString
    | .elf e => s!"ELF: {e}"
    | .noAnchor u i => s!"unit {u}: piece {i} does not start with a label"
    | .anchorMissing u l => s!"unit {u}: the label {l} that places a piece is not in the image's symbol table"
    | .anchorAmbiguous u l => s!"unit {u}: the label {l} that places a piece names several symbols of the image"
    | .envRetMissing l => s!"the environment's return label {l} is not a symbol of the image"
    | .anchorWeak u l => s!"unit {u}: the label {l} that places a piece is a weak symbol of the unit"
    | .anchorSection u l => s!"unit {u}: the piece placed by {l} is not inside the section its symbol names"
    | .anchorTls u l sec => s!"unit {u}: the piece placed by {l} is in the thread-local section {sec} (another object's TLS; our units have none)"
    | .discardPartial u k m =>
      s!"unit {u}: the link kept the piece placed by {k} but discarded the one placed by {m} (--gc-sections?): only a whole unit may be discarded"
    | .discardDefined u n =>
      s!"unit {u}: none of the labels that place its pieces is in the image, but a symbol {n}, a name the unit defines, is: whether the link discarded the unit cannot be told"
    | .allDiscarded us =>
      s!"no symbol of any lean-cc unit is in the image ({", ".intercalate us}): the link discarded every unit (--gc-sections?) or its symbols were stripped, so nothing would be compared with a model"
    | .discardUnwitnessed us =>
      s!"no symbol of the lean-cc units {", ".intercalate us} is in the image, and no unit's local anchor is retained in it, so whether the link discarded them (--gc-sections) or its local symbols were stripped (-x) cannot be told"
    | .discardCopies u n =>
      s!"unit {u}: the image carries {n} identical records of it but fewer copies of a label that places one of its pieces: the link kept some copies, or parts of them, and discarded others (--gc-sections?), and which cannot be told"
    | .layout b w => s!"link: the piece at {Elf.hex b} is out of the model's layout: {w}"
    | .noContract n => s!"our code refers to the foreign code label {n}, which has no declared contract (--foreign)"
    | .callTarget a ns d =>
      s!"our code branches to {", ".intercalate ns} (at {Elf.hex a}, reaching {(d.map Elf.hex).getD "no address"}), " ++
        "which is neither a declared foreign function's address nor the start of an instruction of ours"
    | .weakTie n => s!"our weak definition of {n} lost to a weak foreign one: the winner depends on the link order (our units must come first)"
    | .foreignConflict n a b => s!"foreign function {n} is declared with conflicting contracts {n}:{a.sig} and {n}:{b.sig} (--foreign, or our units' declarations)"
    | .notFetchable n => s!"exported function {n}: no instruction of ours to fetch at its address"
    | .foreignMissing n => s!"declared foreign function {n} is not a function defined outside our units"
    | .boundary n w => s!"declared foreign function {n}: {w}"
    | .segmentInCode i => s!"loadable segment {i} is not executable but maps memory in our code range"
    | .segmentInReadOnly i => s!"loadable segment {i} is writable or executable but maps memory in the .rodata hull (the read-only data range of the sections)"
    | .entry w => s!"entry point: {w}"
    | .symType n t => s!"our symbol {n} has ELF type {t} in the image, not the unit's"
    | .visibility n w g =>
      s!"our symbol {n} has visibility {g} in the image, not {w} (STV_DEFAULT 0, STV_HIDDEN 2) as our units give it"
    | .hiddenUndefined n =>
      s!"our units make {n} hidden, but the image has no strong global (STB_GLOBAL) definition of it (a hidden reference binds only within the static link)"
    | .hiddenByReference n =>
      s!"our units make {n} hidden only by a hidden declaration's reference: the check needs a unit of ours to define {n} hidden itself, since the visibility of another definition would depend on whether the compiler keeps the reference (GCC drops one in code it discards) (issue #245): define {n} in a checked C unit with the hidden visibility (visibility(\"hidden\") or -fvisibility=hidden there), or drop the attribute from the declaration"
    | .hiddenCallTarget n =>
      s!"our units make {n} hidden, a name of the C library (C17 Annex B or Annex K, a POSIX or glibc function, or a name GCC's builtins call) or one C17 7.1.3 reserves for every use (a leading __, or _ and an uppercase letter), and GCC may emit calls of such names on its own (it lowers loops to memset or memcpy), which in a position-independent executable make GNU ld localise the hidden definition: the linked visibility would depend on code the source does not show, so the check refuses it (issue #245): give {n} the default visibility (replace an explicit visibility(\"hidden\") with visibility(\"default\"); under -fvisibility=hidden, give a definition without an attribute visibility(\"default\"))"
    | .hiddenLocalized n =>
      s!"our units make {n} hidden, and the shared object defines {n} by a local symbol only (STB_LOCAL in .symtab, as when the linker makes a hidden definition local, as GNU ld and lld do), which the check does not support yet in a shared object (issue #245)"
    | .hiddenLocalUnwitnessed n false =>
      s!"our units make {n} hidden, and the statically linked image defines {n} by a local symbol only (STB_LOCAL in .symtab, as when the linker makes a hidden definition local, as lld does), which the check does not read in a statically linked image (issue #245): link with GNU ld, which keeps hidden definitions global in a static non-PIE link, or link dynamically"
    | .hiddenLocalUnwitnessed n true =>
      s!"our units make {n} hidden, and the image defines {n} by a local symbol only (STB_LOCAL in .symtab, as when the linker makes a hidden definition local), which the check cannot show to be ours (issue #245): either another local symbol (not a section or file symbol), a non-local symbol of .symtab or a dynamic symbol has the name {n}, and if the units checked are the ones linked, renaming that other symbol lets the check read ours; or the local symbol is not a definition the check reads (a function or object of nonzero size, in an ordinary section index naming an allocated section that holds it), and there is nothing to rename"
    | .defaultLocalized n =>
      s!"our units define {n} with the default visibility, and the executable defines {n} by a local symbol only (STB_LOCAL in .symtab), a binding the default visibility does not give it (issue #245): the units checked may not be the ones linked; with --c-unit, compare the sources, their visibility attributes and the options (-fvisibility=hidden, say) with the ones the image was built from. If they match, the linker made the default definition local, as a foreign object's hidden reference to {n} or a localisation rule naming it does: drop the foreign hidden declaration or the rule, or make {n} hidden in our units too"
    | .reloc a t => s!"relocation of type {t} at {Elf.hex a} in our code or data: not one the static model supports"
    | .decode a w => s!"decoder at {Elf.hex a}: {w}"
    | .disasm a w => s!"independent disassembler at {Elf.hex a}: {w}"
    | .link e => s!"link: {reprStr e}"
    | .image e => s!"image: {reprStr e}"
    | .objsFit ns => s!"Open.objsFit: the foreign definition of {ns} is smaller than our units' declaration"
    | .dynReloc lo hi => s!"the dynamic loader writes [{Elf.hex lo}, {Elf.hex hi}) (a dynamic relocation), which meets our pieces"
    | .relroMultiple n => s!"the file has {n} PT_GNU_RELRO headers: the dynamic loader applies only the last, so more than one is not supported"
    | .slotUnprotected a n =>
      s!"the R_X86_64_JUMP_SLOT slot at {Elf.hex a} (of {n}) is not wholly on the pages the shared object's PT_GNU_RELRO range protects: " ++
        "the checker requires every slot of a shared object to be read-only after relocation (link with -z relro -z now)"
    | .metaWritable n lo hi =>
      s!"the dynamic loader's metadata {n} at [{Elf.hex lo}, {Elf.hex hi}) has bytes on writable pages and is not wholly on the pages PT_GNU_RELRO protects"
    | .initFini w why => s!"the shared object's {w}: {why}"
    | .relroDropped lo hi => s!"the candidate range [{Elf.hex lo}, {Elf.hex hi}) a PT_GNU_RELRO header describes meets our pieces or an object our units may modify, so the link left it out of the model's read-only ranges"
    | .relroUnmapped lo hi => s!"the candidate range [{Elf.hex lo}, {Elf.hex hi}) a header describes (PT_GNU_RELRO) has a page no loadable segment maps"
    | .absCode a => s!"PIE or shared object: our code at {Elf.hex a} has an absolute relocation, which the load bias would change"
    | .relative a w => s!"PIE or shared object: the bias relocations at our address word {Elf.hex a}: {w}"
    | .beyondLoads b => s!"PIE or shared object: the piece at {Elf.hex b} ends past every loadable segment"
    | .biasAlign w al => s!"PIE or shared object: {w} needs alignment {al}, which does not divide the alignment of every load bias (a PIE's: the largest of the page and its loadable segments' p_align; a shared object's: the page)"
    | .dynExport n => s!"the dynamic symbol table defines {n} in our pieces: a shared library may bind to it"
    | .sharedExport n w => s!"the shared object's dynamic symbol {n}: {w}"
    | .relro lo hi => s!"the candidate range [{Elf.hex lo}, {Elf.hex hi}) a header describes (PT_GNU_RELRO) meets our pieces, code or an object"
    | .dynSection lo hi => s!"the dynamic section [{Elf.hex lo}, {Elf.hex hi}), which the dynamic loader writes (DT_DEBUG), meets our pieces"
    | .declsFit os fs us =>
      s!"Open.declsFit: the foreign definitions of our units' declarations are not where they say (objects {os}: " ++
        "misaligned, outside one foreign data piece, not an object, or overlapping; or, when the link has a split common tail " ++
        "[s, e) (the foreign suffix of a common allocation), meeting it: a declared extent or recorded symbol range [lo, hi) " ++
        "with neither hi <= s nor e <= lo, or a declaration whose label has an alignment and no sized entry that has no " ++
        "address or an address below e, as such a label must be placed at or past the end of every split common tail; functions " ++
        s!"{fs}: with no address, outside a foreign .text piece that labels them, or not a function symbol; labels our pieces " ++
        s!"mention with no address: {us})"
    | .pieceAtZero f hi =>
      s!"a {if f then "foreign" else "compiled"} piece of the program starts at address 0 (ending at {Elf.hex hi}): " ++
        "the loader maps nothing there"
    | .arity n d p =>
      s!"foreign function {n} is declared as {n}:{d.sig} (--foreign, or one of our units' declarations), but our units' declarations give {n}:{p.sig}"
    | .sseArity n k =>
      s!"foreign function {n} is declared with {k} SSE arguments (--foreign), more than the {maxSse} registers %xmm0-%xmm7"
    | .commonNoMap => "our units contribute a common symbol, and the check has no link map (--link-map): the link's resolution of it cannot be established"
    | .commonRegistered u => s!"our units contribute a common symbol, and the check includes the registered unit {u} (--unit), which has no source"
    | .commonMapUnreadable l => s!"link map: the line {reprStr l} fits none of the records the check reads"
    | .commonMapIncomplete n w => s!"common {n}: {w} has no row in the link map (kept or discarded)"
    | .commonInputUnknown w => s!"link with our commons: {w}"
    | .commonInputAmbiguous i => s!"link with our commons: two selected inputs are spelled {i}, and the map cannot tell their rows apart"
    | .commonOrderUnknown w => s!"link with our commons: the input order cannot be identified: {w}"
    | .commonInputForm i n w => s!"common {n}: the input {i} has a row of it the check does not admit: {w}"
    | .commonUnitInput u w => s!"unit {u}: its input in the link cannot be shown to be its object: {w}"
    | .foreignExtSyms i g w =>
      s!"the foreign component of the input {i} lists the external names {g}, and its symbol table names {w}"
    | .commonInputSection i n w => s!"common {n}: the section of its row in {i}: {w}"
    | .commonAllocation n w => s!"common {n}: its allocation is not witnessed: {w}"
    | .commonAssigned n => s!"common {n}: a script assignment of the link sets it"
    | .commonProvider n w => s!"common {n}: its regular provider: {w}"
    | .commonProviderUnsized n => s!"common {n}: the foreign definition that wins it has st_size 0 in its input, so its input extent is unknown, and GNU ld can give the output row a size that depends on the input order"
    | .commonProviderKind n => s!"common {n}: a function wins over our object common"
    | .commonRow n w => s!"common {n}: the image's symbol row: {w}"
    | .commonContribution n => s!"common {n}: the model's contributions are not the link's (the input witness's)"
    | .commonDiscarded n w => s!"common {n}: {w} is in the map's discarded list"
    | .commonDiscardedUnit u => s!"unit {u}: discarded whole, and it has a common definition, whose request took part in the link's resolution"
    | .commonShared => "a shared object (lib) check with our common symbols is not supported"
    | .commonDynamic n => s!"common {n}: it is in the image's dynamic symbol table, so its binding could be dynamic"
    | .commonCopy n => s!"common {n}: an R_X86_64_COPY relocation names it or copies into a common allocation"
    | .commonEntry u n =>
      s!"unit {u}: {n} is a common definition, which only the common-aware check (checkFileCommons, with the link map) admits"

/-- The label that places a piece: its first directive, a label of size 0. -/
def UnitPiece.anchor? (p : UnitPiece) : Option Label :=
  match p.dirs with
  | d :: _ => match d.directive with
    | .label l => if d.size = 0 then some l else none
    | _ => none
  | [] => none

/-- Place the unit's pieces at their anchors' addresses. An anchor is not
preemptible: it is a local label of the unit, matched with a local
symbol, or one of its strong symbols, matched with a global one; a weak
symbol of the unit is no anchor (if it loses resolution, its symbol is the
winner's; PR 18's first review). The symbol is in a section (not
`SHN_ABS`) that is not thread-local (*Foreign thread-local storage* in
`Target/Elf.lean`: the TLS initialization image meets no other section,
so no piece of ours is a byte of it). -/
def place (secs : List Elf.Section) (syms : List Elf.Symbol) (u : CompiledUnit) : Except Problem Component := do
  let pieces ← u.pieces.zipIdx.mapM fun (p, i) => do
    let some l := p.anchor? | throw (.noAnchor u.name i)
    if u.defs.any fun d => d.name == l && d.weak then throw (.anchorWeak u.name l)
    let global := u.defs.any (·.name == l)
    let bind := if global then Elf.STB_GLOBAL else Elf.STB_LOCAL
    match syms.filter fun s => s.name == l && s.bind == bind && s.shndx < Elf.SHN_LORESERVE with
    | [s] =>
      -- The piece lies in the allocated section its anchor's symbol names
      -- (PR 18's second review).
      let size := (p.dirs.map (·.size)).sum
      match secs[s.shndx]? with
      | some t =>
        if t.tls then throw (.anchorTls u.name l t.name)
        if t.alloc && t.addr ≤ s.value && s.value + size ≤ t.addr + t.size then
          pure ({ foreign := false, kind := p.kind, base := s.value, dirs := p.dirs } : Piece)
        else throw (.anchorSection u.name l)
      | none => throw (.anchorSection u.name l)
    | [] => throw (.anchorMissing u.name l)
    | _ => throw (.anchorAmbiguous u.name l)
  pure { foreign := false, pieces, defs := u.defs, writable := u.writable, vols := u.vols, relro := [] }

/-- The labels of a unit's pieces. -/
def UnitPiece.labels (p : UnitPiece) : List Label :=
  p.dirs.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none

/-- The image's symbols as the discard classification asks for them
(`unitDiscarded`, `localWitness`), indexed once (#467's third review: a
unit with many labels in an image with many symbols must not cost their
product): how many defined symbols of each name the symbol table
`syms` has, of any binding (an undefined one is a reference, not an
anchor); the
names of its and the dynamic symbol table `dynsyms`'s defined global and
weak symbols (`globalDef`); and the names of `syms`'s defined local
symbols (`localDef`). -/
structure SymIndex where
  counts : Std.HashMap String Nat
  globalDefs : Std.HashSet String
  localDefs : Std.HashSet String

/-- A defined global or weak symbol (an undefined weak one is a
reference, not a definition). -/
def SymIndex.globalDef (s : Elf.Symbol) : Bool := s.defined && s.isGlobal

/-- A defined local symbol. -/
def SymIndex.localDef (s : Elf.Symbol) : Bool := s.defined && s.bind == Elf.STB_LOCAL

/-- The index of the symbol table `syms` and the dynamic symbol table
`dynsyms`. -/
def SymIndex.of (syms dynsyms : List Elf.Symbol) : SymIndex where
  counts := (syms.filter (·.defined)).foldl (fun m s => m.insert s.name (m.getD s.name 0 + 1)) {}
  globalDefs := Std.HashSet.ofList (((syms ++ dynsyms).filter SymIndex.globalDef).map (·.name))
  localDefs := Std.HashSet.ofList ((syms.filter SymIndex.localDef).map (·.name))

/-- **Whether the link discarded a unit** (`--gc-sections`; issue #244),
from the image's symbols, indexed (`SymIndex`, `ix`). `false` (kept) when
every piece has an anchor (`UnitPiece.anchor?`) and every anchor names a
defined symbol of the symbol table, of any binding, or when a piece has no
anchor (`place` refuses it; this takes precedence over the rules below).
A unit with no pieces (declarations alone) is kept: it has nothing to
discard. `true` (discarded whole) when no anchor names a symbol of the
symbol table and nothing else of the unit is in either table: no defined
global or weak symbol, in the symbol table or the dynamic one, of a name
the unit defines (`CompiledUnit.defs`, its external definitions), and no
defined local symbol in the symbol table of a label of its pieces other
than those names (its other local labels: its internal-linkage objects
and functions, and labels the compiler generates, which its tag
qualifies). Anything else is refused: some anchors in
the image and others not (`discardPartial`: the link kept part of the
unit, which the statements' `LinkedFrom` cannot describe: it places
every section of every object), or no anchor but one of the unit's
symbols (`discardDefined`). Whether a unit discarded so is really gone
rests on the image's symbol tables being the linker's: `discardsOf`
asks for a witness that its local symbols were not stripped, and the
caller that the units' tags are distinct (two units of one tag share
their anchors' names). -/
def unitDiscarded (ix : SymIndex) (u : CompiledUnit) : Except Problem Bool := do
  let anchors := u.pieces.map UnitPiece.anchor?
  if anchors.any Option.isNone then return false
  let anchors := anchors.filterMap id
  let present (l : Label) : Bool := ix.counts.contains l
  match anchors.find? present, anchors.find? (!present ·) with
  | _, none => pure false
  | some k, some m => throw (.discardPartial u.name k m)
  | none, some _ =>
    let defNames := Std.HashSet.ofList (u.defs.map (·.name))
    let labels := u.pieces.flatMap UnitPiece.labels
    match u.defs.find? (ix.globalDefs.contains ·.name),
        labels.find? fun l => ix.localDefs.contains l && !defNames.contains l with
    | some d, _ => throw (.discardDefined u.name d.name)
    | none, some l => throw (.discardDefined u.name l)
    | none, none => pure true

/-- A unit's local anchor retained in the image (`ix`) as a defined local
symbol: the witness that the image's local symbols were not stripped (`ld -x`),
so that a unit whose local anchors are gone was discarded. A unit the
link kept part of witnesses it too (it is refused all the same); a
discarded unit has no anchor in the image. An anchor that is a name the
unit defines is no witness, even when the image has it as a local
symbol: the linker makes a hidden definition local (GNU ld, in a
dynamically linked executable, in a PIE for one an `R_X86_64_PLT32`
relocation refers to and under `--export-dynamic`; lld always), and
`-x`, which strips the input
objects' local symbols, keeps such a localised definition (GNU ld 2.41
and lld, measured; #245). -/
def localWitness (ix : SymIndex) (u : CompiledUnit) : Bool :=
  u.pieces.any fun p => match p.anchor? with
    | some l => ix.localDefs.contains l && !u.defs.any (·.name == l)
    | none => false

/-- A unit the image carries `n` identical records of (two copies of one
object), kept by `unitDiscarded`: with `n > 1`, every anchor must be
there `n` times (every copy kept; `place` then refuses the anchors'
ambiguity), else some copies, or parts of them, were discarded and
others kept, and which cannot be told (#467's fourth review). A unit
with a piece that has no anchor is left to `place`. -/
def copiesProblem (ix : SymIndex) (u : CompiledUnit) (n : Nat) : Option Problem :=
  if n ≤ 1 then none
  else
    let anchors := u.pieces.map UnitPiece.anchor?
    -- A piece with no anchor is `place`'s to refuse (`noAnchor`), as in
    -- `unitDiscarded` (#467's fifth review).
    if anchors.any Option.isNone then none
    else if (anchors.filterMap id).any (ix.counts.getD · 0 < n) then some (.discardCopies u.name n)
    else none

/-- **The units the link discarded** (`unitDiscarded`), one flag per unit
of `units`, in order, with the problems found; `copies` is how many
identical records of each unit the image carries (1 where it gives none):
a unit carried more than once and kept must be kept in every copy
(`copiesProblem`). An image without a symbol
table (`hasSymtab` false) discards nothing here: the reader refuses it
(`Elf.Error.noSymtab`), and its units must not pass as discarded. A
discard is established only with a witness that the image's local
symbols were not stripped: a unit's local anchor retained in the image
(`localWitness`). A link that seems to have discarded every unit
(`allDiscarded`), or some units with no such witness
(`discardUnwitnessed`), is refused, and none of its units is flagged:
an image linked with `-x` loses every local anchor, and its units with
internal linkage only would otherwise pass as discarded. A unit's
problem refuses the link, but leaves the other units' flags as they are,
so the established discards can still be listed. -/
def discardsOf (hasSymtab : Bool) (syms dynsyms : List Elf.Symbol) (units : List CompiledUnit)
    (copies : List Nat := []) : List Bool × List Problem :=
  if !hasSymtab then (units.map fun _ => false, []) else
  let ix := SymIndex.of syms dynsyms
  let cs := copies.toArray
  let rs : List (Except Problem Bool) := units.mapIdx fun i u => match unitDiscarded ix u with
    | .ok false => match copiesProblem ix u (cs[i]?.getD 1) with
      | some p => .error p
      | none => .ok false
    | r => r
  let ps := rs.filterMap fun | .error p => some p | .ok _ => none
  let ds := rs.map fun | .ok b => b | .error _ => false
  let gone := ((units.zip ds).filter (·.2)).map (·.1.name)
  let kept := units.map fun _ => false
  if gone.isEmpty then (ds, ps)
  else if ds.all id then (kept, ps ++ [.allDiscarded gone])
  else if !units.any (localWitness ix) then
    (kept, ps ++ [.discardUnwitnessed gone])
  else (ds, ps)

/-- `discardsOf` the file's symbol tables. -/
def discards (f : Elf.File) (units : List CompiledUnit) (copies : List Nat := []) : List Bool × List Problem :=
  discardsOf f.hasSymtab f.definedSymbols f.dynsyms units copies

/-- The name of an output section kind, for diagnostics. -/
def kindName : SecKind → String
  | .text => ".text" | .rodata => ".rodata" | .data => ".data" | .bss => ".bss"

/-- A piece, for diagnostics: whose, its kind, its range, and the image's
section that holds its first byte. An empty piece has none, and none is
named: the section at its base may be the next one, not its anchor's
(#467's third review). -/
def pieceWhat (R : RawImage) (p : Piece) : String :=
  let sec := match if p.size == 0 then none else R.sectionAt p.base with
    | some s => s!" (section {s.name})"
    | none => ""
  s!"{if p.foreign then "a foreign" else "our"} {kindName p.kind} piece [{Elf.hex p.base}, {Elf.hex p.hi}){sec}"

/-- **The layout check's failing pairs** (`LinkError.layout`,
`Linked.wfErrors`): of the pieces `ps` in address order (one stable sort,
`sortByFast`, which is `sortBy`, `sortByFast_eq`),
each adjacent pair the check refuses, in order, with why: whether they
overlap or, of one loaded object (`Piece.image`), are out of the section
order (`SecKind.rank`: `.text` and `.rodata`, in any order, then
`.data`, then `.bss`). -/
def layoutPairs (R : RawImage) (ps : List Piece) : List (Nat × String) :=
  let sorted := sortByFast (·.base) ps
  (sorted.zip sorted.tail).filterMap fun (p, q) =>
    if p.hi ≤ q.base && (p.image != q.image || p.kind.rank ≤ q.kind.rank) then none
    else if q.base < p.hi && q.size == 0 then some (q.base, s!"{pieceWhat R q}, empty, starts inside {pieceWhat R p}")
    else if q.base < p.hi then some (q.base, s!"{pieceWhat R q} overlaps {pieceWhat R p}")
    else some (q.base, s!"{pieceWhat R q} comes after {pieceWhat R p}, against the model's section order (.text and .rodata, then .data, then .bss)")

/-- `linkProblems` from the failing pairs `bad` not yet used. -/
def linkProblemsGo : List (Nat × String) → List LinkError → List Problem
  | _, [] => []
  | bad, .layout b :: es =>
    match bad.find? (·.1 == b) with
    | some (_, w) => .layout b w :: linkProblemsGo (bad.erase (b, w)) es
    | none => .layout b "no refused pair of pieces there" :: linkProblemsGo bad es
  | bad, e :: es => .link e :: linkProblemsGo bad es

/-- The link errors of the model as problems: each layout error with the
next failing pair at its address (`layoutPairs`: `wfErrors` lists them in
that order), every other error as it is. The pairs are worked out only
when there is a layout error (#467's eighth review). -/
def linkProblems (R : RawImage) (ps : List Piece) (es : List LinkError) : List Problem :=
  linkProblemsGo (if es.any (· matches .layout _) then layoutPairs R ps else []) es

theorem linkProblems_eq_nil {R : RawImage} {ps : List Piece} {es : List LinkError} :
    linkProblems R ps es = [] ↔ es = [] := by
  unfold linkProblems
  cases es with
  | nil => simp [linkProblemsGo]
  | cons e es =>
    simp only [reduceCtorEq, iff_false]
    cases e <;> simp only [linkProblemsGo, reduceCtorEq, not_false_eq_true]
    split <;> simp

/-- `[lo, hi)` minus the intervals `ours` (sorted by start). -/
def subtract (lo hi : Nat) (ours : List (Nat × Nat)) : List (Nat × Nat) :=
  let (out, cur) := ours.foldl (fun (acc : List (Nat × Nat) × Nat) (a, b) =>
    let (out, cur) := acc
    if b ≤ cur || hi ≤ a then (out, cur)
    else ((if cur < a then out ++ [(cur, a)] else out), max cur b)) ([], lo)
  if cur < hi then out ++ [(cur, hi)] else out

/-- The foreign pieces: every part of an allocated section outside our
pieces, opaque, with the labels `labels` (name and address) in it. -/
def foreignPieces (R : RawImage) (ours : List Piece) (labels : List (Label × Nat)) : List Piece :=
  let iv := sortBy (·.1) (ours.map fun p => (p.base, p.hi))
  R.sections.flatMap fun s =>
    -- A writable and executable section is code here; the check rejects it.
    let k := s.kind.getD .text
    (subtract s.addr (s.addr + s.size) iv).map fun (a, b) =>
      let ls := sortBy (·.2) (labels.filter fun (_, v) => a ≤ v && v < b)
      opaquePiece k a (b - a) (ls.map fun (l, v) => (l, v - a))

/-- `foreignPieces` with a merge sort (`sortByFast`) for the insertion
sort (issue #116: quadratic in the order `ld` writes the symbol table). -/
def foreignPiecesFast (R : RawImage) (ours : List Piece) (labels : List (Label × Nat)) : List Piece :=
  let iv := sortByFast (·.1) (ours.map fun p => (p.base, p.hi))
  R.sections.flatMap fun s =>
    let k := s.kind.getD .text
    (subtract s.addr (s.addr + s.size) iv).map fun (a, b) =>
      let ls := sortByFast (·.2) (labels.filter fun (_, v) => a ≤ v && v < b)
      opaquePiece k a (b - a) (ls.map fun (l, v) => (l, v - a))

theorem foreignPiecesFast_eq : foreignPiecesFast = foreignPieces := by
  funext R ours labels
  simp only [foreignPiecesFast, foreignPieces, sortByFast_eq]

/-- The foreign functions declared with two different contracts
(arities, SSE counts or result classes). -/
def foreignConflicts (foreign : List ForeignFn) : List Problem :=
  ((foreign.filter fun g => foreign.any fun g' => g'.name == g.name && g' != g).map (·.name)).eraseDups.filterMap
    fun n => match (foreign.filter (·.name == n)).eraseDups with
      | a :: b :: _ => some (.foreignConflict n a b)
      | _ => none

/-- The direct branch targets of an instruction: the labels of a `jcc` or
`jrcxz`, and those of a `call`'s or `jmp`'s `.rel` operand. -/
def branchTargets (i : Instr) : List Label :=
  X86Asm.X86.branchLabels i ++ (X86Asm.X86.instrConsts i).flatMap fun (c, e) =>
    if c == .branch then X86Asm.X86.constLabels e else []

/-- The direct branch targets of the pieces' instructions. -/
def piecesCallees (ps : List Piece) : List Label :=
  (ps.flatMap fun p => p.dirs.flatMap fun d => match d.directive with
    | .instr i => branchTargets i
    | _ => []).eraseDups

/-- The foreign labels (`code`: those in code, and those our code branches
to, wherever they are) our units refer to without a
declared contract. Every name our units mention counts, not only the ones
they leave undefined (`Component.refs`): a call of a weak function the
unit defines itself reaches the foreign definition when that one wins
(PR 18's third review). -/
def contractProblems (ours : List Component) (code : List Label) (foreign : List ForeignFn) : List Problem :=
  ((ours.flatMap Component.mentions).eraseDups.filter fun l => code.contains l && !foreign.any (·.name == l)).map
    .noContract

/-- The foreign labels that need a contract when our units mention them:
those in code (`R.codeByte`), and those our code branches to (`callees`),
whatever their ELF type and wherever they are (PR 18's fourth review: a
foreign data object winning a called name; `callTargetProblems` then
refuses the branch, and `boundaryProblems` a contract for it). -/
def foreignCodeLabels (R : RawImage) (fsyms : List RawSym) (callees : List Label) : List Label :=
  (fsyms.filter fun s => (R.codeByte s.value).isSome || callees.contains s.name).map (·.name)

/-- **Weak ties the image cannot settle** (PR 18's fourth review): a name
with a weak definition in our units (`weakOurs`) whose image symbol is a
weak foreign one (`fsyms`). Between weak definitions the linker picks the
first in link order, and the separate-compilation statement
(`Link.SepCompCorrect`) links our units first, where ours would win: the
image is then not the program the theorem describes. A strong foreign
winner wins in every order, and a weak one of ours that won is the first
weak one with ours first, so neither is refused. A zero-sized weak label
of ours at the end of a piece, at the address where foreign data starts,
is classified as foreign and refused here (issue #20): a false refusal,
kept. No C source lean-cc accepts makes one: the intake refuses the
`weak` attribute and C has no zero-sized objects. The checker's other
inputs can have weak definitions (the `aux` and `weakCall` units of
`ImageUnits`), but none of them zero-sized. -/
def weakTies (fsyms : List RawSym) (weakOurs : List Label) : List Problem :=
  ((fsyms.filter fun s => s.weak && weakOurs.contains s.name).map (·.name)).eraseDups.map .weakTie

/-- The checker's allowlist of relocation types in our code and data:
`R_X86_64_64`, `PC32`, `PLT32`, `32` and `32S`. `relocProblemsWith`
refuses a retained relocation of any other type at an address in one of
our pieces, except one of a relocation section of a section that is not
loaded (`unloadedRelocs`). The list is narrower than what the static
model resolves: `R_X86_64_PC64` (24, `.quad sym - .`), which
`Linked.wordBytes` handles, is refused too (issue #20). lean-cc never
emits it, so only a foreign assembler or another tool's retained
relocation could put one in our pieces. -/
def staticRelocTypes : List Nat := [1, 2, 4, 10, 11]

/-- **The ELF type of our winning definitions**: for every name one of
our units defines whose winner (`Link.winner` over the components `cs`,
the foreign one included, as `model` links them) is ours, the image's
global symbol of that name has the winner's type: `STT_FUNC` for a
function, `STT_OBJECT` for an object, as the unit declares and its
assembly source says. The winner is the link model's, not found by
address: a weak object label at the end of one unit's piece may share its
address with a strong function of the next (PR 18's fourth and fifth
reviews). -/
def symTypeProblems (syms : List Elf.Symbol) (cs : List Component) : List Problem :=
  let names := ((cs.filter (!·.foreign)).flatMap fun c => c.defs.map (·.name)).eraseDups
  names.filterMap fun l =>
    match winner cs l, syms.find? (fun s => s.name == l && s.isGlobal) with
    | some (i, d), some s =>
      if (cs[i]?.map (·.foreign)).getD true then none
      else if s.type != (if d.func then Elf.STT_FUNC else Elf.STT_OBJECT) then some (.symType l s.type)
      else none
    | _, _ => none

/-- **The library names** (issue #245, the checkpoint ruling before round
11 of PR #469), the names a hidden symbol may not have
(`libraryName`): the functions of the C17 library (Annex B, its
clauses 7.2 to 7.30, and Annex K's bounds-checking interfaces), the math
functions apart (`mathNames`), and the POSIX and glibc functions GCC 11
may call on its own (GCC's manual, *C Language Standards*: a freestanding
environment must provide `memcpy`, `memmove`, `memset` and `memcmp`; the
`_unlocked` output functions its builtins lower `fputs_unlocked` and
`printf_unlocked` to; `bcopy`, `posix_memalign`, `sincos`, `exp10`,
`pow10`). GCC can emit calls of these in code whose source calls none
of them, and GCC 11 gives such a call's undefined symbol the default
visibility whatever the declaration's attribute. A list kept
conservatively broad. -/
def libraryNames : List String :=
  -- <assert.h>, <ctype.h>, <locale.h>, <setjmp.h>, <signal.h>
  ["isalnum", "isalpha", "isblank", "iscntrl", "isdigit", "isgraph", "islower", "isprint",
   "ispunct", "isspace", "isupper", "isxdigit", "tolower", "toupper",
   "setlocale", "localeconv", "setjmp", "longjmp", "signal", "raise",
   -- <fenv.h>, <inttypes.h>
   "feclearexcept", "fegetexceptflag", "feraiseexcept", "fesetexceptflag", "fetestexcept",
   "fegetround", "fesetround", "fegetenv", "feholdexcept", "fesetenv", "feupdateenv",
   "imaxabs", "imaxdiv", "strtoimax", "strtoumax", "wcstoimax", "wcstoumax",
   -- <stdatomic.h>
   "atomic_thread_fence", "atomic_signal_fence", "atomic_flag_test_and_set",
   "atomic_flag_test_and_set_explicit", "atomic_flag_clear", "atomic_flag_clear_explicit",
   "atomic_init", "kill_dependency", "atomic_is_lock_free", "atomic_store", "atomic_store_explicit",
   "atomic_load", "atomic_load_explicit", "atomic_exchange", "atomic_exchange_explicit",
   "atomic_compare_exchange_strong", "atomic_compare_exchange_strong_explicit",
   "atomic_compare_exchange_weak", "atomic_compare_exchange_weak_explicit",
   "atomic_fetch_add", "atomic_fetch_add_explicit", "atomic_fetch_sub", "atomic_fetch_sub_explicit",
   "atomic_fetch_or", "atomic_fetch_or_explicit", "atomic_fetch_xor", "atomic_fetch_xor_explicit",
   "atomic_fetch_and", "atomic_fetch_and_explicit",
   -- <stdio.h>
   "remove", "rename", "tmpfile", "tmpnam", "fclose", "fflush", "fopen", "freopen", "setbuf",
   "setvbuf", "fprintf", "fscanf", "printf", "scanf", "snprintf", "sprintf", "sscanf",
   "vfprintf", "vfscanf", "vprintf", "vscanf", "vsnprintf", "vsprintf", "vsscanf", "fgetc",
   "fgets", "fputc", "fputs", "getc", "getchar", "putc", "putchar", "puts", "ungetc", "fread",
   "fwrite", "fgetpos", "fseek", "fsetpos", "ftell", "rewind", "clearerr", "feof", "ferror",
   "perror",
   -- C99's `gets` (removed in C11; glibc declares it in older language or feature modes, as -std=gnu99)
   "gets",
   -- <stdlib.h>
   "atof", "atoi", "atol", "atoll", "strtod", "strtof", "strtold", "strtol", "strtoll",
   "strtoul", "strtoull", "rand", "srand", "aligned_alloc", "calloc", "free", "malloc",
   "realloc", "abort", "atexit", "at_quick_exit", "exit", "getenv", "quick_exit",
   "system", "bsearch", "qsort", "abs", "labs", "llabs", "div", "ldiv", "lldiv", "mblen",
   "mbtowc", "wctomb", "mbstowcs", "wcstombs",
   -- <string.h>
   "memcpy", "memmove", "strcpy", "strncpy", "strcat", "strncat", "memcmp", "strcmp",
   "strcoll", "strncmp", "strxfrm", "memchr", "strchr", "strcspn", "strpbrk", "strrchr",
   "strspn", "strstr", "strtok", "memset", "strerror", "strlen",
   -- <threads.h>
   "call_once", "cnd_broadcast", "cnd_destroy", "cnd_init", "cnd_signal", "cnd_timedwait",
   "cnd_wait", "mtx_destroy", "mtx_init", "mtx_lock", "mtx_timedlock", "mtx_trylock",
   "mtx_unlock", "thrd_create", "thrd_current", "thrd_detach", "thrd_equal", "thrd_exit",
   "thrd_join", "thrd_sleep", "thrd_yield", "tss_create", "tss_delete", "tss_get", "tss_set",
   -- <time.h>, <uchar.h>
   "clock", "difftime", "mktime", "time", "timespec_get", "asctime", "ctime", "gmtime",
   "localtime", "strftime", "mbrtoc16", "c16rtomb", "mbrtoc32", "c32rtomb",
   -- <wchar.h>, <wctype.h>
   "fwprintf", "fwscanf", "swprintf", "swscanf", "vfwprintf", "vfwscanf", "vswprintf",
   "vswscanf", "vwprintf", "vwscanf", "wprintf", "wscanf", "fgetwc", "fgetws", "fputwc",
   "fputws", "fwide", "getwc", "getwchar", "putwc", "putwchar", "ungetwc", "wcstod",
   "wcstof", "wcstold", "wcstol", "wcstoll", "wcstoul", "wcstoull", "wcscpy", "wcsncpy",
   "wmemcpy", "wmemmove", "wcscat", "wcsncat", "wcscmp", "wcscoll", "wcsncmp", "wcsxfrm",
   "wmemcmp", "wcschr", "wcscspn", "wcspbrk", "wcsrchr", "wcsspn", "wcsstr", "wcstok",
   "wmemchr", "wcslen", "wmemset", "wcsftime", "btowc", "wctob", "mbsinit", "mbrlen",
   "mbrtowc", "wcrtomb", "mbsrtowcs", "wcsrtombs", "iswalnum", "iswalpha", "iswblank",
   "iswcntrl", "iswdigit", "iswgraph", "iswlower", "iswprint", "iswpunct", "iswspace",
   "iswupper", "iswxdigit", "iswctype", "wctype", "towlower", "towupper", "towctrans",
   "wctrans",
   -- Annex K (bounds-checking interfaces)
   "set_constraint_handler_s", "abort_handler_s", "ignore_handler_s", "getenv_s",
   "bsearch_s", "qsort_s", "wctomb_s", "mbstowcs_s", "wcstombs_s", "memcpy_s", "memmove_s",
   "strcpy_s", "strncpy_s", "strcat_s", "strncat_s", "strtok_s", "memset_s", "strerror_s",
   "strerrorlen_s", "strnlen_s", "tmpfile_s", "tmpnam_s", "fopen_s", "freopen_s",
   "fprintf_s", "fscanf_s", "printf_s", "scanf_s", "snprintf_s", "sprintf_s", "sscanf_s",
   "vfprintf_s", "vfscanf_s", "vprintf_s", "vscanf_s", "vsnprintf_s", "vsprintf_s",
   "vsscanf_s", "gets_s", "asctime_s", "ctime_s", "gmtime_s", "localtime_s",
   "fwprintf_s", "fwscanf_s", "snwprintf_s", "swprintf_s", "swscanf_s", "vfwprintf_s",
   "vfwscanf_s", "vsnwprintf_s", "vswprintf_s", "vswscanf_s", "vwprintf_s", "vwscanf_s",
   "wprintf_s", "wscanf_s", "wcscpy_s", "wcsncpy_s", "wmemcpy_s", "wmemmove_s", "wcscat_s",
   "wcsncat_s", "wcstok_s", "wcsnlen_s", "wcrtomb_s", "mbsrtowcs_s", "wcsrtombs_s",
   -- Names of `_` and a lowercase letter that GCC, glibc or its startup
   -- files can bind for a C program (`reservedName` allows the others):
   -- POSIX's `_exit`, glibc's `_setjmp` (the target of `<setjmp.h>`'s
   -- `setjmp` macro) and `_longjmp` (a glibc entry point `<setjmp.h>`
   -- declares), `-pg`'s `_mcount` and `mcount` (lean-cc
   -- refuses -pg; listed conservatively), the startup's `_start`, `_init`
   -- and `_fini`, the linker's `_end`, `_edata` and `_etext`, and glibc's
   -- `_tolower` and `_toupper`
   "_exit", "_setjmp", "_longjmp", "_mcount", "mcount", "_start", "_init", "_fini", "_end",
   "_edata", "_etext", "_tolower", "_toupper",
   -- POSIX and glibc functions GCC may call on its own, and the names
   -- only GCC's builtins call (`puts_unlocked`, `printf_unlocked` and
   -- `fprintf_unlocked`, which glibc does not define)
   "bcopy", "puts_unlocked", "fputs_unlocked", "fputc_unlocked", "putc_unlocked", "putchar_unlocked",
   "fwrite_unlocked", "printf_unlocked", "fprintf_unlocked", "posix_memalign"]

/-- The math functions of C17's `<math.h>` and `<complex.h>`, and those
C17 7.31.1 reserves for `<complex.h>`, with GCC's `sincos`, `cexpi`,
`exp10` and `pow10` (GCC may call one in another's place: `pow (2, x)` as
`exp2 (x)`, a `sin` and `cos` pair as `sincos`), each with its `float`
(`f`) and `long double` (`l`) variants (`libraryName`). -/
def mathNames : List String :=
  ["acos", "acosh", "asin", "asinh", "atan", "atan2", "atanh", "cbrt", "ceil", "copysign",
   "cos", "cosh", "erf", "erfc", "exp", "exp2", "expm1", "fabs", "fdim", "floor", "fma",
   "fmax", "fmin", "fmod", "frexp", "hypot", "ilogb", "ldexp", "lgamma", "llrint",
   "llround", "log", "log10", "log1p", "log2", "logb", "lrint", "lround", "modf", "nan",
   "nearbyint", "nextafter", "nexttoward", "pow", "remainder", "remquo", "rint", "round",
   "scalbln", "scalbn", "sin", "sinh", "sqrt", "tan", "tanh", "tgamma", "trunc",
   "cacos", "cacosh", "casin", "casinh", "catan", "catanh", "ccos", "ccosh", "cexp", "clog",
   "cimag", "conj", "cpow", "cproj", "creal", "csin", "csinh", "csqrt", "ctan", "ctanh",
   "cabs", "carg", "cerf", "cerfc", "cexp2", "cexpm1", "clog10", "clog1p", "clog2",
   "clgamma", "ctgamma",
   "sincos", "cexpi", "exp10", "pow10"]

/-- **The names C17 7.1.3p1 reserves for every use**, as an ELF name
spells them: a leading `__`, or `_` followed by an uppercase letter
(`__stack_chk_fail`, libgcc's helpers such as `__udivti3`, `__cxa_*`,
`_GLOBAL_OFFSET_TABLE_`, glibc's internal names; an assembler label can
spell one too). A name of `_` and a lowercase letter, reserved only at
file scope, is allowed (`_lean_main`, #243): the library's such names
that GCC or glibc can bind are `libraryNames`'. -/
def reservedName (n : String) : Bool :=
  n.startsWith "__" || match n.toList with
    | '_' :: c :: _ => 'A' ≤ c && c ≤ 'Z'
    | _ => false

/-- Is `n` a name no symbol of ours may make hidden (`hiddenCallTarget`):
reserved (`reservedName`), a library function of `libraryNames`, a math
function of `mathNames` or its `f` or `l` variant, or a string or memory
function the frontend lowers its builtin to (`Ast.libcBuiltinNames`:
`memchr`, `strdup`, `index`, ...)? GCC may emit calls of such names on
its own. Kept conservatively broad; a later GCC builtin outside these
names is not covered (docs/COMPLETENESS.md). -/
def libraryName (n : String) : Bool :=
  reservedName n || libraryNames.contains n || LeanCFrontend.Ast.libcBuiltinNames.contains n ||
    mathNames.any fun b => n == b || n == b ++ "f" || n == b ++ "l"

/-- **The visibility of our external symbols** (issue #245): for every
name one of our units defines (a strong definition, which wins:
`symTypeProblems`) or makes hidden (`CompiledUnit.hidden`), the image's
first global definition of that name has the visibility our units give
it, `STV_HIDDEN` if one of them makes it hidden (the linker merges to the
most constraining visibility, ELF gABI), else `STV_DEFAULT`; a hidden
name has such a definition, and a strong one (`STB_GLOBAL`, not
`STB_WEAK`: `hiddenUndefined`), or, in a dynamically linked executable,
a localised one (below). A foreign object that makes one of our
default definitions hidden is refused, conservatively, when the image
keeps a global entry for it: in a shared object, a default definition
the image has only as a local symbol (a version script's `local:`, or a
foreign object's hidden reference, merged and localised by the linker)
is not compared here (round 12 of PR #469). The visibility
wanted comes from the symbol lists of the compiled (or replayed) units'
assembly (`CUnit.unitOfObj`), not from an object file.
A name our units make hidden must also be defined hidden by one of our
units (`hiddenByReference`): otherwise only a hidden declaration's
reference makes it hidden, and whether a compiler keeps that reference
is not fixed by the source.
Nor may it be a name GCC calls on its own (`hiddenCallTarget`).
Not compared: our weak definitions, and the foreign symbols our units
refer to with the default visibility (an ordinary import such as a
library function); a default definition of ours missing from the image
is `LinkCheck.symErrors`'s, not this check's. A hidden definition
is `GLOBAL HIDDEN` in `.symtab`, or, in a dynamically linked executable,
a local symbol the reader keeps as a localised definition
(`localised`: one `Elf.File.localCandidate` admits and
`Elf.File.rawSymbols` keeps: its exact rule is there), which `LinkCheck.symErrors`
compares at the model's address with the model's size and type (GNU ld
2.41 keeps a hidden definition global in the links measured, in a static
non-PIE executable, in a dynamically linked non-PIE one without
`--export-dynamic` and without an export selection or localisation rule
naming it, and in a PIE when besides no `R_X86_64_PLT32` relocation
refers to it; otherwise it, and lld always, make it local), with the
visibility `STV_HIDDEN` (lld) or `STV_DEFAULT` (GNU ld): a protected or
internal one is refused (`visibility`, round 3 of PR #677). Any other
local-only hidden definition is refused (`hiddenLocalUnwitnessed`; in a
shared object every one, `hiddenLocalized`, for now), and so, in an
executable, is a default definition of ours the reader kept as a
localised one (`defaultLocalized`: the candidate rule alone would let a
local symbol stand for it). In an executable, a hidden one is never in
`.dynsym`, which `dynamicProblemsWith` checks of every definition in our
pieces (`dynExport`; a shared object's exports are
`sharedExportProblems`'). So the link model's rule that hidden symbols are
not preemptible (nothing of ours is, in the executables checked: the
model's `pre` is constant false) holds of the image, and a hidden
reference binds within the static link. The target link model has no
ELF visibility; the source's attributes reach the theorems only through
intake (`Slice.checkAttrs`) and link admission (`C.Linked.WF`'s
`visOnly` and `visDef`), and `srcOf` does not read `hiddenDefault`
(docs/design/LINKING.md, *Symbol visibility*). -/
def visProblems (syms : List Elf.Symbol) (units : List CompiledUnit) (cs : List Component)
    (shared : Bool := false) (localised : Std.HashSet String := {}) (dynamic : Bool := true) : List Problem :=
  -- In hash maps: a list scan per name would make the check quadratic in
  -- the number of our definitions.
  let hidden : Std.HashSet String := units.foldl (fun h u => u.hidden.foldl (·.insert ·) h) {}
  -- The names a unit of ours defines strongly and makes hidden itself
  -- (each unit's hidden names in a set: a list scan per definition would
  -- be quadratic).
  let hiddenDefs : Std.HashSet String := units.foldl (fun h u =>
    let uh : Std.HashSet String := u.hidden.foldl (·.insert ·) {}
    (u.defs.filter fun d => !d.weak && uh.contains d.name).foldl (fun h d => h.insert d.name) h) {}
  let globalDef : Std.HashMap String Elf.Symbol := syms.foldl (fun m s =>
    if s.isGlobal && s.defined && !m.contains s.name then m.insert s.name s else m) {}
  let localDef : Std.HashMap String Elf.Symbol := syms.foldl (fun m s =>
    if s.bind == Elf.STB_LOCAL && s.defined && !m.contains s.name then m.insert s.name s else m) {}
  let all := ((cs.filter (!·.foreign)).flatMap fun c => (c.defs.filter (!·.weak)).map (·.name)) ++
    units.flatMap (·.hidden)
  -- Each name once, in order of first occurrence.
  let names := (all.foldl (fun (seen, acc) l => if seen.contains l then (seen, acc) else (seen.insert l, l :: acc))
    ((∅ : Std.HashSet String), ([] : List Label))).2.reverse
  names.filterMap fun l =>
    let want := if hidden.contains l then Elf.STV_HIDDEN else Elf.STV_DEFAULT
    if hidden.contains l && libraryName l then some (.hiddenCallTarget l) else
    match globalDef[l]? with
    | some s =>
      if hidden.contains l && s.bind != Elf.STB_GLOBAL then some (.hiddenUndefined l)
      else if hidden.contains l && !hiddenDefs.contains l then some (.hiddenByReference l)
      else if s.vis == want then none else some (.visibility l want s.vis)
    | none =>
      if !hidden.contains l then
        if !shared && localised.contains l then some (.defaultLocalized l) else none
      else match localDef[l]? with
      | some s =>
        if shared then some (.hiddenLocalized l)
        else if !hiddenDefs.contains l then some (.hiddenByReference l)
        -- A localised candidate is the only local of its name, so `s` is
        -- it: the linker keeps a hidden definition hidden or, GNU ld,
        -- default when it makes it local; a protected or internal one is
        -- a visibility other than the one our units give it (round 3 of
        -- PR #677).
        else if localised.contains l then
          if s.vis == Elf.STV_HIDDEN || s.vis == Elf.STV_DEFAULT then none
          else some (.visibility l Elf.STV_HIDDEN s.vis)
        else some (.hiddenLocalUnwitnessed l dynamic)
      | none => some (.hiddenUndefined l)

/-- Our units' pieces with the bases `place` gave them: each piece's
alignment with its base (`LinkCheck.alignErrors` checks them; the
statements' `BasesAligned`, `Main.basesAligned_of_alignErrors`). -/
def placements (units : List CompiledUnit) (ours : List Component) : List (Nat × Nat) :=
  (units.zip ours).flatMap fun (u, c) => (u.pieces.zip c.pieces).map fun (p, q) => (p.align, q.base)

/-- **The candidate `PT_GNU_RELRO` ranges** (docs/design/CODE-MODELS.md,
D5): one per header, page-rounded as glibc rounds them, empty ones
included, for a file with a `PT_INTERP` or of type `ET_DYN`. A
supported static executable has none: the trusted premise on static
startup (docs/TRUST.md) is that it applies no `PT_GNU_RELRO`. -/
def relroRanges (f : Elf.File) : List (Nat × Nat) :=
  (f.segments.filter fun g => g.type == Elf.PT_GNU_RELRO &&
      (f.segments.any (·.type == Elf.PT_INTERP) || f.header.type == Elf.ET_DYN)).map fun g =>
    -- The loader protects the pages from the one holding `p_vaddr` up
    -- to the one holding the end, exclusive: glibc's `_dl_protect_relro`
    -- rounds both ends down (PR 21's fifth review), so a trailing
    -- partial page stays writable.
    let lo := g.vaddr / 4096 * 4096
    let hi := (g.vaddr + g.memsz) / 4096 * 4096
    (lo, hi)

/-- The ranges `[base, hi)` of the pieces `ps` that are nonempty, sorted
by start and merged where they meet or overlap: disjoint and increasing,
for `inRanges`. -/
def rangesOf (ps : List Piece) : Array (Nat × Nat) :=
  (sortByFast (·.1) ((ps.map fun p => (p.base, p.hi)).filter fun (b, h) => b < h)).foldl
    (fun acc (b, h) =>
      match acc.back? with
      | some (b', h') => if b ≤ h' then acc.pop.push (b', max h h') else acc.push (b, h)
      | none => acc.push (b, h)) #[]

/-- The last range of `a` starting at or below `v`, by bisection: of the
indices `[lo, hi)` still open, every one below `lo` starts at or below
`v` and every one from `hi` above it; each step closes at least one, so
`fuel` at least `hi - lo` suffices. -/
def lastAtOrBelow (a : Array (Nat × Nat)) (v : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, lo, _ => if lo = 0 then none else a[lo - 1]?
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match a[mid]? with
      | some (b, _) => if b ≤ v then lastAtOrBelow a v fuel (mid + 1) hi else lastAtOrBelow a v fuel lo mid
      | none => lastAtOrBelow a v fuel lo mid
    else if lo = 0 then none else a[lo - 1]?

/-- `v` lies in one of the ranges `a` (as `rangesOf` makes them): in the
last one starting at or below it, the only one that can hold it. -/
def inRanges (a : Array (Nat × Nat)) (v : Nat) : Bool :=
  match lastAtOrBelow a v a.size 0 a.size with
  | some (b, h) => b ≤ v && v < h
  | none => false

/-- **The external names of an image's foreign part** (`Component.extSyms`
of the foreign component `modelWith` builds, and of the opaque component of
`ImageCommons.modelCommons`): the names of the non-local symbols (not
`STB_LOCAL`, not entry 0, not unnamed) of the image's `.symtab` that a
retained relocation (`ld --emit-relocs`) of an allocated section names at
an address outside the ranges `excl` (our pieces; for the opaque component
also the evidence pieces and the common allocations, whose components are
built from their inputs), less the names `own` (the component's
definitions); each once, in the order the file lists the relocations.
Debug and other unallocated sections' relocations are left out: they are
no reference the program makes. A symbol whose binding the link made
`STB_LOCAL` (as GNU ld may do for a hidden definition) is not listed, and an
image linked without `--emit-relocs` has no retained relocation, so none
is. No current theorem reads it. -/
def imageExtSyms (f : Elf.File) (excl : Array (Nat × Nat)) (own : List Label) : List Label :=
  let syms : Std.HashMap Nat Elf.Symbol := f.symbols.foldl (fun m s => m.insert s.index s) {}
  let ownSet : Std.HashSet Label := Std.HashSet.ofList own
  let ext (s : Elf.Symbol) : Bool :=
    s.index != 0 && s.bind != Elf.STB_LOCAL && s.name != "" && !ownSet.contains s.name
  let allocRel (rs : Elf.RelocSection) : Bool := (f.sections[rs.target]?).any (·.alloc)
  let targets := ((f.relocs.filter allocRel).flatMap (·.relocs)).filterMap fun r =>
    if inRanges excl r.offset then none
    else (syms[r.sym]?).bind fun s => if ext s then some s.name else none
  (targets.foldl (fun (p : Std.HashSet Label × List Label) n =>
    if p.1.contains n then p else (p.1.insert n, n :: p.2)) ({}, [])).2.reverse

/-- `model` with the foreign pieces built by `fp` (`foreignPieces`, or
`foreignPiecesFast`, equal to it), linked by `lk` (`Link.link`; the
tests also run it with `linkWith []` on the same components, the
opaque path's transfer, `ImageOpaque.checkFile_nil_linkWith`). -/
def modelWith (fp : RawImage → List Piece → List (Label × Nat) → List Piece) (f : Elf.File) (R : RawImage)
    (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) (lk : List Component → Label → Except (List LinkError) Linked := link) :
    Except (List Problem) (List Problem × Linked) := do
  let syms := f.definedSymbols
  let ours ← (units.mapM (place f.sections syms)).mapError ([·])
  let ourPieces := ours.flatMap (·.pieces)
  let inOurs (v : Nat) := ourPieces.any fun p => p.base ≤ v && v < p.hi
  let strongOurs := units.flatMap fun u => (u.defs.filter (!·.weak)).map (·.name)
  let weakOurs := units.flatMap fun u => (u.defs.filter (·.weak)).map (·.name)
  -- The image's global and weak symbols in foreign code or data (and a
  -- shared object's local definitions the reader keeps, `rawSymbols`).
  -- Linker-defined symbols past the end of a section (`_end`, ...) label
  -- no foreign byte and are left out.
  let inForeign (v : Nat) := !inOurs v && R.sections.any fun s => s.addr ≤ v && v < s.addr + s.size
  -- The reader's localised definitions (`Elf.File.rawSymbols`: in a
  -- dynamically linked file, a local function or object that
  -- `localCandidate` admits, whose name no other local symbol, section
  -- and file symbols aside, no non-local symbol and no dynamic symbol
  -- has): the names `R` has that a defined local symbol of `.symtab`
  -- has, and no non-local symbol of it (global, weak or GNU-unique,
  -- defined or not), nor an entry of `.dynsym`.
  let localNames : Std.HashSet String := syms.foldl (fun h s =>
    if s.bind == Elf.STB_LOCAL then h.insert s.name else h) {}
  let nonLocal : Std.HashSet String := f.symbols.foldl (fun h s =>
    if s.index != 0 && s.bind != Elf.STB_LOCAL then h.insert s.name else h) {}
  let dynNames : Std.HashSet String := f.dynsyms.foldl (fun h s => if s.index != 0 then h.insert s.name else h) {}
  let localised : Std.HashSet String := R.symbols.foldl (fun h s =>
    if localNames.contains s.name && !nonLocal.contains s.name && !dynNames.contains s.name then h.insert s.name
    else h) {}
  -- In an executable, a localised definition stands only for one of our
  -- hidden definitions (`visProblems`, which refuses one standing for a
  -- default definition of ours, `defaultLocalized`), never for a foreign definition:
  -- a reference of ours must not bind to a foreign file-scope `static`
  -- that happens to have a unique name. A shared object's are kept as
  -- the reader gives them (PIC PR 4b).
  -- (The set test first: it is cheaper than the scans of `strongOurs` and
  -- `inForeign`.)
  let fsyms := R.symbols.filter fun s => (f.isShared || !localised.contains s.name) &&
    !strongOurs.contains s.name && inForeign s.value
  -- A declared foreign function is a function with its contract's arity
  -- when the ELF type of the symbol the reader selected is a function's
  -- or none (an assembly label may be `STT_NOTYPE`, `RawSym.notype`); an
  -- object (`STT_OBJECT`, or an allocated `STT_COMMON`, which keeps the
  -- type `STT_COMMON`: ELF gABI, *Symbol Table*; the reader classifies
  -- it as an object, `RawSym.obj`) stays one, whatever section it is in, a shared object's localised definition included (C17
  -- 6.2.7p2: a function's declaration does not fit an object's
  -- definition); a symbol of any other type is not made a function
  -- either.
  let fdefs : List SymDef := fsyms.map fun s =>
    let decl := (foreign.find? (·.name == s.name)).map (·.arity)
    { name := s.name, weak := s.weak, func := s.func || (decl.isSome && s.notype), size := s.size, arity := decl }
  let envLabel ← match syms.filter (·.name == envRet) with
    | [s] => pure (if fsyms.any (·.name == envRet) then [] else [(envRet, s.value)])
    | _ => throw [Problem.envRetMissing envRet]
  let fc : Component :=
    { foreign := true, pieces := fp R ourPieces (fsyms.map (fun s => (s.name, s.value)) ++ envLabel),
      defs := fdefs, relro := (relroRanges f).filter fun (lo, hi) => lo < hi,
      extSyms := imageExtSyms f (rangesOf ourPieces) (fdefs.map (·.name)) }
  let missing := foreign.filter (fun g => !fdefs.any fun d => d.name == g.name && d.func)
    |>.map (Problem.foreignMissing ·.name)
  -- Every foreign label in code our units refer to (a call's or jump's
  -- target, or an address taken) needs a contract (PR 18's second
  -- review), and so does every foreign label our code branches to,
  -- whatever its ELF type and wherever it is: a foreign data object
  -- winning a called name (PR 18's fourth review; `callTargetProblems`
  -- then refuses the branch, and `boundaryProblems` the contract).
  let code := foreignCodeLabels R fsyms (piecesCallees ourPieces) ++ [envRet]
  let missing := foreignConflicts foreign ++ missing ++ contractProblems ours code foreign ++
    visProblems syms units (ours ++ [fc]) f.isShared localised f.isDynamic ++
    weakTies fsyms weakOurs ++ symTypeProblems syms (ours ++ [fc]) ++
    (alignErrors (placements units ours)).map .image
  match lk (ours ++ [fc]) envRet with
  -- Each nonempty candidate the link dropped (`Linked.relroKept`) is
  -- recorded as `relroDropped`, whatever the foreign symbols' recorded
  -- sizes (`--unit` checks no `Open.objsFit`).
  | .ok L => pure (missing ++ (fc.relro.filter (!L.relro.contains ·)).map (fun (lo, hi) => .relroDropped lo hi), L)
  | .error es => throw (missing ++ linkProblems R (ourPieces ++ fc.pieces) es)

/-- **The model of the linked file, from our units and the declared
foreign functions** (see the module documentation), or the problems
found building it. -/
def model (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) : Except (List Problem) (List Problem × Linked) :=
  modelWith foreignPieces f R units foreign envRet

/-- `model` with the merge sort (issue #116), the one `checkFile` runs. -/
def modelFast (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) : Except (List Problem) (List Problem × Linked) :=
  modelWith foreignPiecesFast f R units foreign envRet

theorem modelFast_eq (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) : modelFast f R units foreign envRet = model f R units foreign envRet := by
  simp only [modelFast, model, foreignPiecesFast_eq]

/-- **A relocation section of a section that is not loaded**, as `ld`
writes one for a debug section: its `sh_info` names a section that is not
allocated (nor `SHT_NULL`), its name is `.rela` and that section's, and
every relocation's address is in that section's addresses (`ld` writes
`r_offset` from its `sh_addr`), unless the section is compressed
(`SHF_COMPRESSED`: its `sh_size` is not the size its relocations
address). Its relocations patch no loaded byte, so they are not ours,
even at the address of one of our pieces (PR 18's fifth review). A
relocation section failing any of this is read by address. -/
def unloadedRelocs (f : Elf.File) (rs : Elf.RelocSection) : Bool :=
  match f.sections[rs.target]? with
  | some t =>
    !t.alloc && t.type != 0 && rs.name == ".rela" ++ t.name &&
      (t.flags &&& Elf.SHF_COMPRESSED != 0 || rs.relocs.all fun r => t.addr ≤ r.offset && r.offset < t.addr + t.size)
  | none => false

/-- The retained relocations in our pieces of a type the model does not
support. Every retained relocation is read by its address, whatever
section its relocation section names (`sh_info`, which the reader checks
only for allocated sections: PR 18's first and third reviews), except
those of a relocation section of a section that is not loaded
(`unloadedRelocs`: a debug section, which `ld` may place at the address
of our code; PR 18's fifth review). -/
def relocProblemsWith (f : Elf.File) (inOurs : Nat → Bool) : List Problem :=
  ((f.relocs.filter (!unloadedRelocs f ·)).flatMap (·.relocs)).filterMap fun r =>
    if inOurs r.offset && !staticRelocTypes.contains r.type then
      some (.reloc r.offset r.type)
    else none

/-- `relocProblemsWith` with a relocation in our pieces when its offset
is in one of them. -/
def relocProblems (f : Elf.File) (L : Linked) : List Problem :=
  let ours := L.pieces.filter (!·.foreign)
  relocProblemsWith f fun o => ours.any fun p => p.base ≤ o && o < p.hi

/-- `relocProblems` with our pieces' ranges computed once, not for each
relocation (issue #94). -/
def relocProblemsFast (f : Elf.File) (L : Linked) : List Problem :=
  let ours := (L.pieces.filter (!·.foreign)).map fun p => (p.base, p.hi)
  relocProblemsWith f fun o => ours.any fun (lo, hi) => lo ≤ o && o < hi

theorem relocProblemsFast_eq (f : Elf.File) (L : Linked) : relocProblemsFast f L = relocProblems f L := by
  simp only [relocProblemsFast, relocProblems, List.any_map]; rfl

/-- The read-back problems: the decoder's and the independent
disassembler's (`listing`: `objdump`'s output for the file,
`Disasm.listingArgs`). -/
def readBackProblems (L : Linked) (R : RawImage) (listing : String) : List Problem :=
  (Disasm.decodeErrors L R).map (fun (a, w) => .decode a w) ++
    (Disasm.disasmErrors L R listing).map fun (a, w) => .disasm a w

/-- `readBackProblems` in one pass with the labels' map `m`
(`decodeErrorsFast`, `disasmErrorsFast`; issues #94 and #109). -/
def readBackProblemsFast (m : Std.HashMap Label Int64) (L : Linked) (R : RawImage) (listing : String) :
    List Problem :=
  (decodeErrorsFast m L R).map (fun (a, w) => .decode a w) ++
    (disasmErrorsFast m L R listing).map fun (a, w) => .disasm a w

theorem readBackProblemsFast_eq (L : Linked) (R : RawImage) (listing : String) :
    readBackProblemsFast (labelMap L) L R listing = readBackProblems L R listing := by
  rw [readBackProblemsFast, readBackProblems, decodeErrorsFast_eq, disasmErrorsFast_eq]

/-- **The boundary's addresses** (`X64.Boundary`'s `extAddr`, `extInj`
and `extRet`, and executable): every foreign function our units may call
(`Linked.externs`) has an address, in an executable section of the image,
which is neither another one's nor the environment's return label's. -/
def boundaryProblemsWith (addr : Label → Option Int64) (L : Linked) (R : RawImage) : List Problem :=
  let ext := L.externs.map (·.1)
  ext.filterMap fun g =>
    match addr g with
    | none => some (.boundary g "it has no address")
    | some pc =>
      if (R.codeByte pc.toBitVec.toNat).isNone then some (.boundary g "its address is not in an executable section")
      else if addr L.envRet == some pc then some (.boundary g "it is at the environment's return label")
      else if ext.any (fun g' => g' != g && addr g' == some pc) then
        some (.boundary g "another foreign function has its address")
      else none

/-- `boundaryProblemsWith` at the model's addresses (`Linked.addr`). -/
def boundaryProblems (L : Linked) (R : RawImage) : List Problem := boundaryProblemsWith L.addr L R

/-- **The loader's mappings in our code range**: no loadable segment that
is not executable meets the model's code range (`Linked.hull .text`), at
page granularity. A segment holding no section (so absent from the
image's sections, `RawImage`) is mapped as data all the same. -/
def segmentProblems (f : Elf.File) (L : Linked) : List Problem :=
  let lo := (L.hull .text).1
  let hi := (L.hull .text).2
  f.loads.filterMap fun g =>
    if (g.exec && !g.write) || g.pages.2 ≤ lo || hi ≤ g.pages.1 then none else some (.segmentInCode g.index)

/-- **The loader's mappings in the `.rodata` hull**: no loadable
segment that is writable or executable meets `Linked.hull .rodata`, at
page granularity (for the `PT_GNU_RELRO` ranges see `relroMapProblems`
and `relroExecProblems`). A segment holding no section, between two read-only
sections, is mapped all the same, with its own permissions (PR 18's
third review). -/
def roSegmentProblems (f : Elf.File) (L : Linked) : List Problem :=
  let lo := (L.hull .rodata).1
  let hi := (L.hull .rodata).2
  f.loads.filterMap fun g =>
    if (!g.write && !g.exec) || g.pages.2 ≤ lo || hi ≤ g.pages.1 then none else some (.segmentInReadOnly g.index)

/-- With a startup contract (`start`), the entry point `entry` is the value
of the startup symbol, a global symbol of the image. -/
def startProblems (syms : List Elf.Symbol) (entry : Nat) (start : Option Label) : List Problem :=
  match start with
  | none => []
  | some l => match syms.filter fun s => s.name == l && s.isGlobal with
    | [s] => if s.value == entry then [] else [.entry s!"{Elf.hex entry} is not the startup symbol {l} ({Elf.hex s.value})"]
    | [] => [.entry s!"the startup symbol {l} is not a global symbol of the image"]
    | _ => [.entry s!"the startup symbol {l} names several symbols of the image"]

/-- **The entry point**: the loader starts at `entry` (`e_entry`), which
must be in an executable section, outside our units' pieces (the startup
code is the environment's: it calls in), and, with a startup contract
(`start`), the value of the startup symbol, a global symbol of the
image. -/
def entryProblems (syms : List Elf.Symbol) (R : RawImage) (L : Linked) (entry : Nat) (start : Option Label) :
    List Problem :=
  (if (R.codeByte entry).isNone then [Problem.entry s!"{Elf.hex entry} is not in an executable section"] else []) ++
  (if (L.pieces.filter (!·.foreign)).any (fun p => p.base ≤ entry && entry < p.hi) then
    [.entry s!"{Elf.hex entry} is in our units' pieces"] else []) ++
  startProblems syms entry start

/-- A shared object has no startup contract: glibc's `ld.so` records its
`e_entry` (`l_entry`) but does not start it there, so the check does not
validate it as a startup address (docs/design/CODE-MODELS.md,
section 10). -/
def sharedStartProblems : Option Label → List Problem
  | none => []
  | some l => [.entry s!"a shared object has no startup symbol (given {l})"]

/-- The entry point's checks (`entryProblems`), or a shared object's
(`sharedStartProblems`), which does not validate the entry point. -/
def entryProblemsOf (f : Elf.File) (R : RawImage) (L : Linked) (start : Option Label) : List Problem :=
  if f.isShared then sharedStartProblems start else entryProblems f.definedSymbols R L f.header.entry start

/-- `fetchOk` of the directives `ds` at `pc`, in the code ranges `code`. -/
def fetchOkOn (code : List (Nat × Nat)) (ds : List SDir) (pc : Int64) : Bool :=
  ds.any (fun d => match d.directive with | .instr _ => 0 < d.size | _ => false) && ds.all fun d =>
    (match d.directive with
      | .instr _ => 0 < d.size | .label _ => true | .byteArray arr => arr.isEmpty | _ => false) &&
      code.any fun r => r.1 ≤ pc.toBitVec.toNat && pc.toBitVec.toNat + d.size ≤ r.2

/-- **The directives at `pc` may be fetched**, checked: one is an
instruction of positive size, every instruction there has a positive
size, every other directive there is a label or empty data (the erased
label of a preempted definition, `Link.erase`: an export may share its
address with a losing weak alias; PR 18's third review), and each lies
in one of the model's code ranges. Implies `X64.Fetch` (`fetchOk_spec`). -/
def fetchOk (L : Linked) (pc : Int64) : Bool := fetchOkOn (L.hulls .text) (L.exe.directivesAtAddress pc) pc

/-- **Our exported functions are fetchable** (`X64.Boundary.entryFetch`):
each has an address where `fetchOk` holds. A label at the end of a piece
of ours may be the first byte of the next, foreign, piece, where there is
no instruction of ours (PR 18's second review). -/
def exportProblemsWith (addr : Label → Option Int64) (L : Linked) : List Problem :=
  L.exported.filterMap fun f => match addr f with
    | some pc => if fetchOk L pc then none else some (.notFetchable f)
    | none => some (.notFetchable f)

/-- `exportProblemsWith` at the model's addresses (`Linked.addr`). -/
def exportProblems (L : Linked) : List Problem := exportProblemsWith L.addr L

/-- The value of a constant of an instruction occupying `[lo, hi)`, as
Kraken's `ConstExpr.interp!` computes it, with labels at their addresses
in the model (`Linked.addr`, the image's `Labels`): none for a label the
model does not place, or a relocation modifier `sym@MOD` (which
`Linked.wfErrors` refuses). -/
def constValueWith (addr : Label → Option Int64) (lo hi : Int64) : ConstExpr → Option Int64
  | .label l => addr l
  | .sym _ _ => none
  | .int64 i => some i
  | .before_current_instruction => some lo
  | .after_current_instruction => some hi
  | .add a b => do pure ((← constValueWith addr lo hi a) + (← constValueWith addr lo hi b))
  | .sub a b => do pure ((← constValueWith addr lo hi a) - (← constValueWith addr lo hi b))

/-- `constValueWith` with the labels at their addresses in the model. -/
def constValue (L : Linked) (lo hi : Int64) (c : ConstExpr) : Option Int64 := constValueWith L.addr lo hi c

/-- **The destinations of an instruction's direct branches**, at
`[lo, hi)`, as Kraken's semantics computes them: a `jcc`'s or `jrcxz`'s
label's address, a `call`'s or `jmp`'s `.rel c` operand's `hi + c`
(`RelRegOrMem.interp`); none where it has no value. -/
def branchDestsWith (addr : Label → Option Int64) (lo hi : Int64) : Instr → List (Option Int64)
  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => [addr l]
  | .regular _ _ (.call (.rel c) _) _ | .regular _ _ (.jmp (.rel c) _) _ => [(hi + ·) <$> constValueWith addr lo hi c]
  | _ => []

/-- `branchDestsWith` with the labels at their addresses in the model. -/
def branchDests (L : Linked) (lo hi : Int64) (i : Instr) : List (Option Int64) := branchDestsWith L.addr lo hi i

/-- `callTargetProblems`, given how to find a label's address (`addr`),
whether an address may be fetched (`fetch`) and a piece's directives
with their addresses (`dirs`). -/
def callTargetProblemsWith (L : Linked) (addr : Label → Option Int64) (fetch : Int64 → Bool)
    (dirs : Piece → List (Nat × SDir)) : List Problem :=
  let extAddrs := L.externs.filterMap fun (g, _) => addr g
  (L.pieces.filter (!·.foreign)).flatMap fun p => (dirs p).flatMap fun (a, d) => match d.directive with
    | .instr i =>
      (branchDestsWith addr (Int64.ofNat a) (Int64.ofNat (a + d.size)) i).filterMap fun
        | some pc =>
          if extAddrs.contains pc || fetch pc then none
          else some (.callTarget a (branchTargets i) (some pc.toBitVec.toNat))
        | none => some (.callTarget a (branchTargets i) none)
    | _ => []

/-- **Our direct branches reach modelled code** (PR 18's fourth and fifth
reviews): every direct branch of our pieces (`call`, `jmp`, `jcc`),
resolved at its own address (`branchDests`), reaches exactly the address
of a declared foreign function (an external, whose address
`boundaryProblems` checks is executable, and where the boundary
intercepts the call) or an address where `fetchOk` holds (the start of an
instruction of ours). A foreign data object that won resolution of a
called name is neither, and nor is `helper+1`, inside a foreign
function, though it names one. -/
def callTargetProblems (L : Linked) : List Problem :=
  callTargetProblemsWith L L.addr (fetchOk L) Piece.withAddrs

/-! ### `callTargetProblems` in one pass (issue #70)

`callTargetProblems` looks up every branch's destination in the whole
program: `Linked.addr` lays the program out again (`Linked.exe`) and
searches it, as does `fetchOk` (`directivesAtAddress`), and
`Piece.withAddrs` appends to the end of a list for each directive. That
is quadratic in the size of the image. `callTargetProblemsFast` lays the
program out once, indexes its labels and the directives at each address
in hash maps (the first of each, as the searches find), and numbers each
piece's directives in one pass (`ofFirst`, `labelsAt` and `addrsFrom`
are in `Target/ImageFast.lean`); `callTargetProblemsFast_eq` proves it
equal to `callTargetProblems`, which `imageProblems` therefore need not
call. -/

/-- Dropping the elements where `q` holds, then those where `p` holds,
drops those where `p` holds, when `q` implies `p`. -/
theorem dropWhile_dropWhile {α : Type} {p q : α → Bool} (h : ∀ y, q y = true → p y = true) :
    ∀ l : List α, (l.dropWhile q).dropWhile p = l.dropWhile p
  | [] => rfl
  | y :: l => by
    by_cases hq : q y = true
    · simp only [List.dropWhile_cons, hq, h y hq, ite_true]; exact dropWhile_dropWhile h l
    · simp [List.dropWhile_cons, hq]

theorem dropWhile_lt {x : Kraken.Addressable Directive} {xs : List (Kraken.Addressable Directive)} :
    ((x :: xs).dropWhile (·.addr = x.addr)).length < (x :: xs).length := by
  simp only [List.dropWhile_cons, decide_true, ite_true, List.length_cons]
  exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

/-- The runs of laid-out directives of `ws` at one address, each with its
address, in order: one entry per run (issue #95: not one per directive,
which costs the square of a run's length, for example many labels at one
address). -/
def runsAt (ws : List (Kraken.Addressable Directive)) : List (Int64 × List SDir) :=
  match ws with
  | [] => []
  | x :: xs => (x.addr, ((x :: xs).takeWhile (·.addr = x.addr)).map (·.toSized)) ::
      runsAt ((x :: xs).dropWhile (·.addr = x.addr))
termination_by ws.length
decreasing_by exact dropWhile_lt

/-- `runsAt ws`, after the entries `acc` (in reverse), without stack growth
(issue #95). -/
def startsAtGo (ws : List (Kraken.Addressable Directive)) (acc : List (Int64 × List SDir)) :
    List (Int64 × List SDir) :=
  match ws with
  | [] => acc.reverse
  | x :: xs => startsAtGo ((x :: xs).dropWhile (·.addr = x.addr))
      ((x.addr, ((x :: xs).takeWhile (·.addr = x.addr)).map (·.toSized)) :: acc)
termination_by ws.length
decreasing_by exact dropWhile_lt

/-- For each run of laid-out directives of `ws` at one address, its
address and the run. -/
def startsAt (ws : List (Kraken.Addressable Directive)) : List (Int64 × List SDir) := startsAtGo ws []

theorem startsAtGo_eq (ws : List (Kraken.Addressable Directive)) (acc : List (Int64 × List SDir)) :
    startsAtGo ws acc = acc.reverse ++ runsAt ws := by
  match ws with
  | [] => simp [startsAtGo, runsAt]
  | x :: xs =>
    rw [startsAtGo, runsAt, startsAtGo_eq]
    simp
termination_by ws.length
decreasing_by exact dropWhile_lt

theorem runsAt_find (pc : Int64) (ws : List (Kraken.Addressable Directive)) :
    (((runsAt ws).find? (·.1 == pc)).map (·.2)).getD [] =
      ((ws.dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc)).map (·.toSized) := by
  match ws with
  | [] => simp [runsAt]
  | x :: xs =>
    by_cases h : x.addr = pc
    · subst h; rw [runsAt]; simp
    · rw [runsAt]
      have hb : (x.addr == pc) = false := by simpa using h
      simp only [List.find?_cons, hb]
      rw [runsAt_find pc, dropWhile_dropWhile]
      intro y hy
      simp only [decide_eq_true_eq] at hy
      simp [hy, h]
termination_by ws.length
decreasing_by exact dropWhile_lt

theorem startsAt_find (pc : Int64) (ws : List (Kraken.Addressable Directive)) :
    (((startsAt ws).find? (·.1 == pc)).map (·.2)).getD [] =
      ((ws.dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc)).map (·.toSized) := by
  rw [startsAt, startsAtGo_eq]; simpa using runsAt_find pc ws

/-- Some instruction of our pieces has a direct branch (`branchDestsWith`
gives it a destination, whatever the labels' addresses). -/
def hasBranches (L : Linked) : Bool :=
  (L.pieces.filter (!·.foreign)).any fun p => p.dirs.any fun d => match d.directive with
    | .instr i => !(branchDestsWith (fun _ => none) 0 0 i).isEmpty
    | _ => false

theorem branchDestsWith_nil {addr : Label → Option Int64} {lo hi : Int64} {i : Instr}
    (h : branchDestsWith (fun _ => none) 0 0 i = []) : branchDestsWith addr lo hi i = [] := by
  unfold branchDestsWith at h ⊢
  split <;> simp_all

/-- With no direct branch in our pieces, nothing is refused. -/
theorem callTargetProblems_of_not_hasBranches {L : Linked} (h : hasBranches L = false) :
    callTargetProblems L = [] := by
  simp only [hasBranches, List.any_eq_false, Bool.not_eq_true] at h
  simp only [callTargetProblems, callTargetProblemsWith, List.flatMap_eq_nil_iff]
  intro p hp x hx
  rw [withAddrs_eq] at hx
  have hx2 := h p hp x.2 (mem_addrsFrom hx)
  split
  · next i hi =>
    rw [hi] at hx2
    simp only [Bool.not_eq_false', List.isEmpty_iff] at hx2
    rw [branchDestsWith_nil hx2]; rfl
  · rfl

/-- `callTargetProblems` in one pass: the program laid out once without
stack growth (`addressed`; issue #109), its labels and the directives at each address in hash maps; nothing (no
layout, no index) when our pieces have no direct branch (issue #95). -/
def callTargetProblemsFast (L : Linked) : List Problem :=
  if hasBranches L then
    let ws := addressed L
    let labels := ofFirst (labelsAt ws)
    let starts := ofFirst (startsAt ws)
    let code := L.hulls .text
    callTargetProblemsWith L (fun l => labels[l]?) (fun pc => fetchOkOn code (starts[pc]?.getD []) pc)
      fun p => addrsOf p.base p.dirs
  else []

theorem fastFetch_eq (L : Linked) (pc : Int64) :
    fetchOkOn (L.hulls .text) ((ofFirst (startsAt L.exe.withAddresses))[pc]?.getD []) pc = fetchOk L pc := by
  rw [ofFirst_get, startsAt_find]
  rfl

/-- **`callTargetProblemsFast` is `callTargetProblems`.** -/
theorem callTargetProblemsFast_eq (L : Linked) : callTargetProblemsFast L = callTargetProblems L := by
  have ha : (fun l => (ofFirst (labelsAt L.exe.withAddresses))[l]?) = L.addr := funext (fastAddr_eq L)
  have hf : (fun pc => fetchOkOn (L.hulls .text) ((ofFirst (startsAt L.exe.withAddresses))[pc]?.getD []) pc) =
      fetchOk L := funext (fastFetch_eq L)
  unfold callTargetProblemsFast
  split
  · simp only [callTargetProblems, addressed_eq]
    rw [ha, hf, addrsOf_withAddrs]
  · next hb => exact (callTargetProblems_of_not_hasBranches (by simpa using hb)).symm

/-- **The loaded objects do not interleave** (`Linked.imageErrors`, the
`images` part of `Link.LinkLoaded`): a piece of an object after another
object's pieces, its object having an earlier run, is refused at its
address. -/
def imageRunProblems (L : Linked) : List Problem :=
  L.imageErrors.map fun e => match e with
    | .layout b => .layout b "a piece of a loaded object after another object's pieces: the loaded objects interleave"
    | e => .link e

theorem imageRunProblems_nil {L : Linked} (h : imageRunProblems L = []) : L.imageErrors = [] :=
  List.map_eq_nil_iff.mp h

/-- **No piece of the program at address 0** (PR 21's third review): the
static half of `Link.LinkLoaded.pieces` (the loader maps nothing at 0,
psABI §3.3.4). An image linked with `ld -Ttext=0` puts the startup code's
`.text` there. -/
def zeroPieceProblems (L : Linked) : List Problem :=
  L.pieces.filterMap fun p => if p.base = 0 then some (.pieceAtZero p.foreign p.hi) else none

theorem zeroPieceProblems_nil {L : Linked} (h : zeroPieceProblems L = []) : ∀ p ∈ L.pieces, 0 < p.base := by
  intro p hp
  unfold zeroPieceProblems at h
  rw [List.filterMap_eq_nil_iff] at h
  have := h p hp
  split at this
  · simp at this
  · omega

/-- The loadable segments' pages (`Elf.Segment.pages`) cover `[lo, hi)`:
sweeping them in order of their starts, the covered prefix `[lo, c)`
reaches `hi`. A segment with `p_memsz = 0` counts as covering nothing,
though `pages` rounds an unaligned address out to one page: the
conservative choice, whether or not the loader maps that page (PR 21's
seventh review). -/
def relroCovered (f : Elf.File) (lo hi : Nat) : Bool :=
  let c := (Link.sortBy (·.1) ((f.loads.filter (·.memsz > 0)).map (·.pages))).foldl
    (fun c (a, b) => if a ≤ c then max c b else c) lo
  hi ≤ c

/-- **The RELRO header count check** (docs/design/CODE-MODELS.md,
D5; on `relroRanges`): glibc 2.34 applies only the last (`dl-load.c`, `rtld.c`). -/
def relroCountProblems (f : Elf.File) : List Problem :=
  let n := (relroRanges f).length
  if n ≤ 1 then [] else [.relroMultiple n]

/-- **Every page the loader protects is mapped** (PR 21's sixth review):
the loadable segments' pages (`Segment.pages`, as the kernel maps them),
in order of their starts, cover each of `relroRanges` without a gap
(`relroCovered`): glibc's `mprotect` of an unmapped page fails, and at
startup the loader aborts before `e_entry`. For a shared object this is
a conservative restriction of the checker: glibc reserves the whole
span, so a whole-page hole between loadable segments is mapped
`PROT_NONE` before RELRO protection, but
the check still asks the declared segments to cover the range. It depends on the file alone, so the
loader's view (`loaderProblems`, `--loader-only`) checks it too, as does
`dynamicProblems` (PR 21's eighth review). The count check
(`relroCountProblems`) runs here too. -/
def relroMapProblems (f : Elf.File) : List Problem :=
  relroCountProblems f ++ (relroRanges f).filterMap fun (lo, hi) => if relroCovered f lo hi then none else some (.relroUnmapped lo hi)

/-- The range `[lo, hi)` the loader makes read-only meets an executable
loadable segment: glibc's `mprotect(PROT_READ)` takes execute permission
away from its pages there, at startup before `e_entry` (PR 21's fifth
review). An
empty segment (`p_memsz = 0`) maps nothing, so it meets nothing, as in
`relroCovered` (PR 21's tenth review). -/
def relroMeetsExec (f : Elf.File) (lo hi : Nat) : Bool :=
  f.loads.any fun s => s.exec && s.memsz > 0 && lo < s.vaddr + s.memsz && s.vaddr < hi

/-- **No page the loader makes read-only is executable** (PR 21's ninth
review): every nonempty range of `relroRanges` meets no executable
loadable segment (`relroMeetsExec`). It depends on the file alone, so the
loader's view (`loaderFileProblems`, `--loader-only`) checks it as
`dynamicProblems` does, with the same test. -/
def relroExecProblems (f : Elf.File) : List Problem :=
  ((relroRanges f).filter fun (lo, hi) => lo < hi).filterMap fun (lo, hi) =>
    if relroMeetsExec f lo hi then some (.relro lo hi) else none

/-- **A shared object's slots lie on the protected pages, and its loader
metadata on no writable load's pages unless wholly on the protected
ones** (backing by a load is not checked here; what must hold after
relocation: docs/TRUST.md)
(PIC PR 4b; docs/design/CODE-MODELS.md, section 10; docs/TRUST.md,
*Shared objects*).
* Every `R_X86_64_JUMP_SLOT` field lies wholly on the pages the one
  `PT_GNU_RELRO` range protects (`relroRanges`; with more than one,
  `relroCountProblems` refuses). `-z now` fixes when glibc fills a slot,
  not that it stays as filled, and a foreign constructor could otherwise
  redirect a call of ours after binding. This covers every slot, not only
  those of modelled calls: a restriction of the checker's profile, which a
  `-z relro -z now` link with GNU ld's default script meets (a custom
  script can still leave a slot outside `PT_GNU_RELRO`;
  docs/COMPLETENESS.md).
* The loader metadata, the checker's protection policy, each lie in no writable
  loadable segment's pages (`Elf.Segment.pages`, of every writable load,
  an empty one at an unaligned address included)
  or wholly on the protected pages. A range meeting no writable page
  needs no `PT_GNU_RELRO`; that it is backed by a load at all is not
  this check's (for the arrays, the full check's `initFiniProblems`
  checks that each lies in one section with file contents, and the
  reader that the section is backed by a load). These ranges are:
  - the lookup tables: `.dynsym`, its string table, the hash table in
    use (GNU hash where both are present; the checker protects both
    types) and `.gnu.version` (through `l_versyms`), which glibc's
    lookups reread,
    and `.gnu.version_d` and `.gnu.version_r`, from which it builds the
    version records once (and walks a provider's `.gnu.version_d` again
    when a later `dlopen` brings a consumer of its versions);
  - the dynamic section and `PT_DYNAMIC`, whose `DT_SYMTAB`, `DT_STRTAB`
    and other entries `do_lookup_x` and `dlclose` read;
  - the nonempty `DT_INIT_ARRAY` and `DT_FINI_ARRAY` tables, which
    `ld.so` reads when it runs them.
  The reader adds its own layer: `Elf.File.dynamicErrors` requires the
  dynamic section in a writable loadable segment and `PT_DYNAMIC`
  `PF_W`; and the full check (not `--loader-only`) requires each
  nonempty array entry to have a relative relocation (`initFiniProblems`),
  whose field `dynRelocErrors` requires in a writable, non-executable
  section. So in an image the full check accepts, `.dynamic` and the
  nonempty arrays are writable at load and must be on the protected
  pages, and only the lookup tables can be in an initially read-only
  segment; the loader's view alone may accept an array in a read-only
  segment.
  A range partly on writable pages outside the protected ones is
  refused, even if its other bytes are protected.
It depends on the file alone, so the loader's view
(`loaderFileProblems`) checks it too. -/
def sharedLoadProblems (f : Elf.File) : List Problem :=
  if !f.isShared then [] else
  let prot := (relroRanges f).getLast?
  let onProt (lo hi : Nat) : Bool := match prot with
    | some (a, b) => a ≤ lo && hi ≤ b
    | none => false
  let syms := f.dynsyms.toArray
  let slots := (f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
    if r.type == 7 && !onProt r.offset (r.offset + 8) then
      some (Problem.slotUnprotected r.offset (((syms[r.sym]?).map (·.name)).getD ""))
    else none
  let dsym := f.dynsymSection
  let tables := (f.sections.filter fun s => s.alloc && s.size > 0 &&
    ([Elf.SHT_DYNSYM, Elf.SHT_HASH, Elf.SHT_GNU_HASH, Elf.SHT_GNU_VERSYM, Elf.SHT_GNU_VERDEF, Elf.SHT_GNU_VERNEED,
      Elf.SHT_DYNAMIC].contains s.type ||
      s.type == Elf.SHT_STRTAB && (dsym.map (·.link == s.index)).getD false)).map fun s => (s.name, s.addr, s.addr + s.size)
  let dynSeg := (f.segments.filter fun g => g.type == Elf.PT_DYNAMIC && g.memsz > 0).map fun g =>
    ("PT_DYNAMIC", g.vaddr, g.vaddr + g.memsz)
  let arrays := [(25, 27, "DT_INIT_ARRAY"), (26, 28, "DT_FINI_ARRAY")].filterMap fun (t, tsz, nm) =>
    match f.tag t, f.tag tsz with
    | some a, some n => if n > 0 then some (nm, a, a + n) else none
    | _, _ => none
  -- Every writable load's nonempty page interval, an empty load's
  -- included: glibc maps the page of an unaligned `p_vaddr` even when
  -- `p_memsz` is 0 (an aligned empty load has no page).
  let writable := ((f.loads.filter (·.write)).map (·.pages)).filter fun (a, b) => a < b
  slots ++ (tables ++ dynSeg ++ arrays).filterMap fun (nm, lo, hi) =>
    if writable.any (fun (a, b) => lo < b && a < hi) && !onProt lo hi then some (.metaWritable nm lo hi) else none

/-- **A shared object's initialisers and finalisers are foreign code**
(PIC PR 4b; docs/design/CODE-MODELS.md, section 10). `ld.so` calls
`DT_INIT`, the entries of `DT_INIT_ARRAY`, and when it finalises the
object (at unload, or through `exit`) `DT_FINI_ARRAY`'s entries and `DT_FINI`, as loader
callbacks, not calls in, so the checker requires none of the declared
entries to be our code:
each target is in an allocated executable section with file contents
and outside our pieces. A tag's target is its value (glibc adds the
bias); a table entry's is the addend of the one `R_X86_64_RELATIVE` at
it (the loader writes the bias plus the addend, and ignores the file's
word), and an entry without exactly one is refused. A table and its size
tag come together; a table of size 0 holds no entry and passes; a
nonempty one has a size that is a multiple of 8, lies inside one
allocated section with file contents (which bounds it) and meets none of
our pieces (its protection is `sharedLoadProblems`'). That the targets are GCC's CRT code is not checked here:
it is the driver's, with the link map (PIC PR 6; docs/TRUST.md,
*Shared objects*). -/
def initFiniProblems (f : Elf.File) (L : Linked) : List Problem :=
  if !f.isShared then [] else
  let ours := L.pieces.filter (!·.foreign)
  -- A nonempty interval (every caller's: a target's byte, a nonempty
  -- table) meets a nonempty piece of ours: an empty piece has no byte
  -- to share.
  let meetsOurs (lo hi : Nat) := ours.any fun p => p.base < p.hi && lo < p.hi && p.base < hi
  let code (a : Nat) := f.sections.any fun s => s.alloc && s.exec && !s.nobits && s.addr ≤ a && a < s.addr + s.size
  let target (what : String) (a : Nat) : List Problem :=
    if !code a then [.initFini what s!"its target {Elf.hex a} is in no allocated executable section with file contents"]
    else if meetsOurs a (a + 1) then [.initFini what s!"its target {Elf.hex a} is in our pieces"]
    else []
  let rels : Std.HashMap Nat (List Int) :=
    f.biasRelocs.foldr (fun x m => m.insert x.1 (x.2 :: m.getD x.1 [])) {}
  let single (t : Nat) (nm : String) : List Problem := match f.tag t with
    | some a => target nm a
    | none => []
  let table (t tsz : Nat) (nm : String) : List Problem :=
    match f.tag t, f.tag tsz with
    | none, none => []
    | some a, some n =>
      if n == 0 then []
      else if n % 8 != 0 then [.initFini nm s!"its size {n} is not a multiple of 8"]
      else if !f.sections.any (fun s => s.alloc && !s.nobits && s.addr ≤ a && a + n ≤ s.addr + s.size) then
        [.initFini nm s!"the table at {Elf.hex a} of {n} bytes is not inside one allocated section with file contents"]
      else if meetsOurs a (a + n) then [.initFini nm s!"the table at {Elf.hex a} meets our pieces"]
      else (List.range (n / 8)).flatMap fun k =>
        let what := s!"{nm} entry {k}"
        match rels.getD (a + 8 * k) [] with
        | [v] => if v < 0 then [.initFini what s!"a negative target {v}"] else target what v.toNat
        | _ => [.initFini what "not relocated by exactly one R_X86_64_RELATIVE (the check needs one to fix its target at every admitted bias)"]
    | _, _ => [.initFini nm "a table without its size tag, or a size tag without its table"]
  single 12 "DT_INIT" ++ table 25 27 "DT_INIT_ARRAY" ++ table 26 28 "DT_FINI_ARRAY" ++ single 13 "DT_FINI"

/-- **The dynamic loader's writes and permissions** (lane D;
docs/TRUST.md, *The dynamic loader*): the symbolic relocations' fields
(`Elf.File.symbolicTargets`) meet none of our pieces, and a bias
relocation's field in our pieces is `relativeProblems`', so our bytes
are the file's, with the bias applied, once loaded; no dynamic symbol the executable defines lies in
our pieces (a shared library binding to a definition of ours is not
modelled); the dynamic section, whose `DT_DEBUG` value the loader
writes, meets none of our pieces (`.dynamic` is foreign; PR 21's fourth
review); and each nonempty candidate `PT_GNU_RELRO` range
(`relroRanges`) meets none of our pieces, no code and no object extent
the predicate below refuses (PR 21's fourth and eighth reviews), with
`relroMapProblems`; and, in a shared object, `sharedLoadProblems` and
`initFiniProblems` (PIC PR 4b). -/
def dynamicProblemsWith (addr : Label → Option Int64) (f : Elf.File) (L : Linked) : List Problem :=
  let ours := L.pieces.filter (!·.foreign)
  let meetsOurs (lo hi : Nat) := ours.any fun p => lo < p.hi && p.base < hi
  -- The check treats an object of modeled size 0 (after the reader's
  -- symbol processing, `Elf.File.dsoHandleSize`) that our units mention
  -- as of unknown extent, which may reach any address above its start
  -- (#169's first review): its size can be unavailable, for an assembly
  -- definition without `.size`, say. The rule reads the resolved
  -- symbol's modeled size, not a C declaration's bound: an array
  -- declared with unknown size (C17 6.7.6.2p4) may resolve to a
  -- definition of known size. Read only
  -- when some range is protected (#169's twenty-fourth review).
  -- An empty range (both ends on one page) protects nothing: glibc
  -- calls no `mprotect`, so nothing can collide with it (PR 21's eighth
  -- review).
  let rs := (relroRanges f).filter fun (lo, hi) => lo < hi
  let used : Std.HashSet Label := if rs.isEmpty then {} else Std.HashSet.ofList (ours.flatMap fun p => p.dirs.flatMap fun d =>
    match d.directive with
    | .instr i => X86Asm.X86.instrRefs i
    | .word _ e => X86Asm.X86.constRefs e
    | _ => [])
  let objs := L.symbols.filterMap fun d => if d.func || !used.contains d.name then none else
    (addr d.name).map fun a => (a.toBitVec.toNat, a.toBitVec.toNat + d.size, d.size == 0)
  -- The relative relocations of our pieces are `relativeProblems`'s (a
  -- PIE); a non-PIE has none.
  (f.symbolicTargets.filterMap fun (lo, hi) => if meetsOurs lo hi then some (.dynReloc lo hi) else none) ++
  -- A shared object's dynamic symbols in our pieces are its exports,
  -- each checked or refused by `sharedExportProblems`.
  (if f.isShared then [] else f.dynDefs.filterMap fun d =>
    if ours.any (fun p => p.base ≤ d.value && d.value < p.hi) then some (.dynExport d.name) else none) ++
  ((f.sections.filter (·.type == Elf.SHT_DYNAMIC)).filterMap fun s =>
    if meetsOurs s.addr (s.addr + s.size) then some (.dynSection s.addr (s.addr + s.size)) else none) ++
  (rs.filterMap fun (lo, hi) =>
    -- `PROT_READ` takes execute permission away too: no code, ours or
    -- foreign (a `.text` piece, an executable segment), may lie there
    -- (PR 21's fifth review).
    let code := L.pieces.any (fun p => p.kind == .text && lo < p.hi && p.base < hi) || relroMeetsExec f lo hi
    -- An object of the model's symbol table that our units mention
    -- (`used`: an instruction or data word of our pieces names it) may
    -- not lie there; one of modeled size 0 our units mention has an
    -- extent the symbol table does not record, and may reach the range
    -- from anywhere below its end. An object our units do not mention
    -- may (issue #244: the Lean runtime's C++ typeinfo and vtables in
    -- `.data.rel.ro`, a PIE's `__dso_handle`), as a foreign unit's local
    -- objects may. What must not happen is a write our code may make,
    -- by the source semantics, to a protected byte: one needs a pointer
    -- with provenance for a writable block whose in-bounds bytes include
    -- it, however the pointer was obtained. No such block has its bytes
    -- there at the addresses the image gives its blocks (a source
    -- placement the image cannot have, as when an internal block's
    -- address is revealed elsewhere than its link address, is outside the
    -- guarantee: docs/C-SEMANTICS.md, *Restrictions*, 9). Our
    -- objects are in our pieces, which the range may not meet (above);
    -- automatic storage is on the stack, apart from the image. A block of
    -- a declaration a unit keeps (`C.unitSyms`; under any name the
    -- object has, an alias's too) that covers a protected byte is
    -- read-only if the declaration is `const` (`C.InitBlock.objEnv`); if
    -- not, its resolved writable
    -- extent meets the range, and, when the link otherwise succeeds (a
    -- writable extent in `.rodata` is refused first, `readOnlyObject`),
    -- the link drops the range (`Linked.relroKept`), which the check
    -- refuses (`relroDropped`). An object no unit keeps a declaration of
    -- has no block of its own: the image theorems' startup-memory
    -- premise (`Main.ImageStart`, `Main.ImageMem`; docs/C-SEMANTICS.md,
    -- *Restrictions*, 7) gives foreign startup memory no block and no
    -- pointer to one; and an environment allocation of a kept
    -- range's byte is refused at the target (`Open.Ops.alloc`; a fact
    -- about matched target operations, the source's own
    -- `Mem.EnvOps.alloc` not being constrained by it).
    -- docs/TRUST.md, *The dynamic loader*.
    if meetsOurs lo hi || code ||
        objs.any (fun (a, b, unk) => if unk then a < hi else lo < b && a < hi) then some (.relro lo hi)
    else none) ++
  -- Every page of it is mapped (PR 21's sixth review).
  relroMapProblems f ++
  -- A shared object's slots, loader metadata, initialisers and
  -- finalisers (PIC PR 4b).
  sharedLoadProblems f ++ initFiniProblems f L

/-- `dynamicProblemsWith` at the model's addresses (`Linked.addr`). -/
def dynamicProblems (f : Elf.File) (L : Linked) : List Problem := dynamicProblemsWith L.addr f L

/-! ## Position-independent executables (milestone 6)

docs/design/CODE-MODELS.md, section 5. The check reads a PIE at its link
addresses; its three rules make what it establishes there hold at every
bias the loader may choose (`Elf.File.BiasOk`, `Elf.dataByteAt`):
`PieTransfer.checkFile_nil_at`. -/

/-- The PC-relative constants of a data word: a constant, a label
difference or `l + a - .`, the same at every bias. -/
def biasFreeWord (n : Nat) (e : ConstExpr) : Bool :=
  match X86Asm.X86.wordShape n e with
  | some (.constant _) | some (.diff _ _) | some (.pcRel _ _) => true
  | _ => false

/-- **Rule 1: our code is position-independent.** Every encoding the
check may match of an instruction of our `.text` (near or short
branches) has only PC-relative relocations (`RelocKind.pcrel`: `S + A −
P`, the same when `S` and `P` move together), and every data word of our
`.text` is bias-free (`biasFreeWord`). -/
def absCodeProblemsWith (wa : Piece → List (Nat × SDir)) (L : Linked) : List Problem :=
  (L.pieces.filter fun p => !p.foreign && p.kind == .text).flatMap fun p => (wa p).filterMap fun (a, d) =>
    match d.directive with
    | .instr i =>
      if [X86Asm.Encode.BranchSize.near, .short].all (fun bs => match X86Asm.Encode.encode i bs with
          | .ok fr => fr.fixups.all (·.kind.pcrel)
          | .error _ => true) then none
      else some (.absCode a)
    | .word n e => if biasFreeWord n e then none else some (.absCode a)
    | _ => none

/-- Rule 1 over `Piece.withAddrs`. -/
def absCodeProblems (L : Linked) : List Problem := absCodeProblemsWith Piece.withAddrs L

/-- The address words of our data (`.rodata`, `.data`): each `l + a`
word (`WordShape.abs`) with its address, width and constant. -/
def ourAbsWordsWith (wa : Piece → List (Nat × SDir)) (L : Linked) : List (Nat × Nat × ConstExpr) :=
  (L.pieces.filter fun p => !p.foreign && p.kind != .text).flatMap fun p => (wa p).filterMap fun (a, d) =>
    match d.directive with
    | .word n e => if biasFreeWord n e then none else some (a, n, e)
    | _ => none

/-- The address words over `Piece.withAddrs`. -/
def ourAbsWords (L : Linked) : List (Nat × Nat × ConstExpr) := ourAbsWordsWith Piece.withAddrs L

/-- `absCodeProblems` over the linear directive walk (`addrsOf`; #169's
second review: `Piece.withAddrs` appends for every directive). -/
def absCodeProblemsFast (L : Linked) : List Problem := absCodeProblemsWith (fun p => addrsOf p.base p.dirs) L

theorem absCodeProblemsFast_eq (L : Linked) : absCodeProblemsFast L = absCodeProblems L := by
  rw [absCodeProblemsFast, absCodeProblems, addrsOf_withAddrs]

/-- `ourAbsWords` over the linear directive walk. -/
def ourAbsWordsFast (L : Linked) : List (Nat × Nat × ConstExpr) := ourAbsWordsWith (fun p => addrsOf p.base p.dirs) L

theorem ourAbsWordsFast_eq (L : Linked) : ourAbsWordsFast L = ourAbsWords L := by
  rw [ourAbsWordsFast, ourAbsWords, addrsOf_withAddrs]

/-- The link-time value of an address word `e` of `n` bytes at `a`, as
`Linked.wordBytes` resolves it. -/
def absWordValue (L : Linked) (n : Nat) (e : ConstExpr) (a : Nat) : Option Int := do
  let fx ← X86Asm.X86.wordFixup n e
  match fx.value L.symValue a L.modValue with
  | .ok v => some v
  | .error _ => none

/-- The 8-byte field at `o` meets the 8-byte word at `a`. -/
def fieldMeets (a o : Nat) : Bool := o < a + 8 && a < o + 8

theorem fieldMeets_self (a : Nat) : fieldMeets a a = true := by
  unfold fieldMeets; simp

theorem fieldMeets_near {a o : Nat} (h : fieldMeets a o = true) : o < a + 8 ∧ a < o + 8 := by
  unfold fieldMeets at h; simp at h; omega

/-- **Rule 2: every address word of ours is relocated, and nothing else
of ours is.** Each address word of our data is 8 bytes, an `l + a` word
(`WordShape.abs`: a narrower one, `.long l`, is refused), relocated by
exactly one bias relocation (`Elf.File.biasRelocs`), the only one whose
field meets the word, at its address, whose link-time value is the
word's (`absWordValue`); and no bias
relocation's field meets our pieces anywhere else. (The other dynamic
relocations stay out of our pieces, `dynamicProblems`.) -/
def relativeProblems (f : Elf.File) (L : Linked) : List Problem :=
  let ours := L.pieces.filter (!·.foreign)
  let words := ourAbsWords L
  (words.filterMap fun (a, n, e) =>
    let shapeOk := match X86Asm.X86.wordShape n e with | some (.abs _ _) => n == 8 | _ => false
    match f.biasRelocs.filter (fun x => fieldMeets a x.1), absWordValue L n e a with
    | [(o, add)], some v =>
      if shapeOk && o == a && add == v then none
      else some (.relative a s!"a bias relocation at {Elf.hex o} of {add} for the value {v}, or not an 8-byte l + a word")
    | [], _ => some (.relative a "no bias relocation relocates it")
    | [_], none => some (.relative a "its link-time value cannot be resolved")
    | _, _ => some (.relative a "more than one bias relocation relocates it")) ++
  (f.biasRelocs.filterMap fun (o, _) =>
    if ours.any (fun p => o < p.hi && p.base < o + 8) && !words.any (·.1 == o) then
      some (.relative o "a bias relocation of our pieces at no address word of ours")
    else none)

/-- **Rule 3: the bias keeps our alignment.** The alignment of every
piece of our units (`UnitPiece.align`) and of every foreign object our
units declare (`Open.Iface.objs`, `objAligns`) divides the alignment
every bias is a multiple of (`Elf.File.biasAlign`): a PIE's
`Elf.File.loadAlign`, the larger of the page and the largest `p_align`
of the loadable segments, which the kernel's bias is a multiple of, or
a shared object's page. The units' pieces and the supplied common
alignments are always checked; an interface (`iface`) adds its declared
objects. The common alignments `commonAligns` are the winning ones of a
link with commons (`Link.Linked.resolution`; docs/design/COMMONS.md,
section 5), foreign requests included: a common base moves with the
bias, so its alignment must divide every bias
(`PieTransfer.Rebase.linkWith_rebase`). The checker's own links have no
common yet, so it passes none; PR 2 (#1068) passes the foreign ones. -/
def biasAlignProblems (f : Elf.File) (units : List CompiledUnit) (iface : Option Open.Iface)
    (commonAligns : List (Label × Nat) := []) : List Problem :=
  (units.flatMap fun u => u.pieces.filterMap fun p =>
    if p.align != 0 && f.biasAlign % p.align == 0 then none else some (.biasAlign s!"a piece of unit {u.name}" p.align)) ++
  (match iface with
   | some F => (F.objs.map (fun (x : Label × Nat × Nat) => (x.1, x.2.2)) ++ F.objAligns).filterMap fun (x : Label × Nat) =>
       if x.2 != 0 && f.biasAlign % x.2 == 0 then none else some (.biasAlign s!"the declared object {x.1}" x.2)
   | none => []) ++
  commonAligns.filterMap fun (n, a) =>
    if a != 0 && f.biasAlign % a == 0 then none else some (.biasAlign s!"the common allocation {n}" a)

/-- **Rule 4: every piece ends inside the loadable segments.** Each
piece of the model, ours or foreign, ends by the end of some loadable
segment's pages, which the bias rule (`Elf.File.BiasOk`) keeps below
`2 ^ 47`. (A piece with bytes lies in a section, inside a segment; this
also covers the empty ones.) -/
def beyondLoadsProblems (f : Elf.File) (L : Linked) : List Problem :=
  L.pieces.filterMap fun p => if f.loads.any (p.hi ≤ ·.pages.2) then none else some (.beyondLoads p.base)

/-- **The checks of a PIE** (rules 1–4; none for an `ET_EXEC` file). -/
def pieProblems (f : Elf.File) (L : Linked) (units : List CompiledUnit) (iface : Option Open.Iface)
    (commonAligns : List (Label × Nat) := []) : List Problem :=
  if f.isPie then
    absCodeProblems L ++ relativeProblems f L ++ biasAlignProblems f units iface commonAligns ++ beyondLoadsProblems f L
  else []

/-- `absWordValue` in the link model `M` (the fast check passes the
model of the label map, `modelOfMap`). -/
def absWordValueWith (M : X86Asm.Link.LinkModel) (n : Nat) (e : ConstExpr) (a : Nat) : Option Int := do
  let fx ← X86Asm.X86.wordFixup n e
  match fx.value M.symValue a M.modValue with
  | .ok v => some v
  | .error _ => none

theorem absWordValueWith_model (L : Linked) (n : Nat) (e : ConstExpr) (a : Nat) :
    absWordValueWith L.model n e a = absWordValue L n e a := rfl

/-- The bias relocations by field address: their link-time values, in
file order. One pass; a lookup is one hash lookup. -/
def relocIndex (rs : List (Nat × Int)) : Std.HashMap Nat (List Int) :=
  rs.foldr (fun x m => m.insert x.1 (x.2 :: m.getD x.1 [])) {}

theorem relocIndex_getD (rs : List (Nat × Int)) (o : Nat) :
    (relocIndex rs).getD o [] = (rs.filter (·.1 == o)).map (·.2) := by
  induction rs with
  | nil => simp [relocIndex]
  | cons x rs ih =>
    simp only [relocIndex, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, ih, List.filter_cons]
    by_cases h : x.1 = o
    · subst h; simpa using ih
    · simp [h]

/-- The addresses of address words, as a hash set. -/
def wordSet (ws : List (Nat × Nat × ConstExpr)) : Std.HashSet Nat := ws.foldr (fun w s => s.insert w.1) {}

theorem wordSet_contains (ws : List (Nat × Nat × ConstExpr)) (o : Nat) :
    (wordSet ws).contains o = ws.any (·.1 == o) := by
  induction ws with
  | nil => simp [wordSet]
  | cons w ws ih =>
    simp only [wordSet, List.foldr_cons] at ih ⊢
    rw [Std.HashSet.contains_insert, ih, List.any_cons]

/-- Each address at least 8 above the one before it, so the 8-byte
fields at any two of them are disjoint. -/
def spaced : List Nat → Bool
  | a :: b :: l => decide (a + 8 ≤ b) && spaced (b :: l)
  | _ => true

theorem spaced_head : ∀ {a : Nat} {l : List Nat}, spaced (a :: l) = true → ∀ b ∈ l, a + 8 ≤ b
  | _, [], _, _, hb => by cases hb
  | a, c :: l, h, b, hb => by
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · have := spaced_head h.2 b hb; omega

theorem spaced_tail : ∀ {a : Nat} {l : List Nat}, spaced (a :: l) = true → spaced l = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [spaced, Bool.and_eq_true] at h; exact h.2

theorem spaced_apart : ∀ {l : List Nat}, spaced l = true → ∀ a ∈ l, ∀ b ∈ l, a = b ∨ a + 8 ≤ b ∨ b + 8 ≤ a
  | [], _, a, ha, _, _ => by cases ha
  | c :: l, h, a, ha, b, hb => by
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact .inl (ha'.trans hb'.symm)
    · subst ha'; exact .inr (.inl (spaced_head h b hb'))
    · subst hb'; exact .inr (.inr (spaced_head h a ha'))
    · exact spaced_apart (spaced_tail h) a ha' b hb'

/-- Our address words (`ourAbsWordsFast`), each with its piece's bounds
`(base, hi)`, summed once per piece (#169's third review: no scan of the
pieces for each word). -/
def ourAbsWordsIn (L : Linked) : List ((Nat × Nat) × (Nat × Nat × ConstExpr)) :=
  (L.pieces.filter fun p => !p.foreign && p.kind != .text).flatMap fun p =>
    let b := (p.base, p.hi)
    ((addrsOf p.base p.dirs).filterMap fun (a, d) =>
      match d.directive with
      | .word n e => if biasFreeWord n e then none else some (a, n, e)
      | _ => none).map fun w => (b, w)

theorem ourAbsWordsIn_map (L : Linked) : (ourAbsWordsIn L).map (·.2) = ourAbsWordsFast L := by
  simp only [ourAbsWordsIn, ourAbsWordsFast, ourAbsWordsWith, List.map_flatMap, List.map_map,
    Function.comp_def, List.map_id']

theorem ourAbsWordsIn_mem {L : Linked} {x : (Nat × Nat) × (Nat × Nat × ConstExpr)} (h : x ∈ ourAbsWordsIn L) :
    ∃ p ∈ L.pieces.filter (!·.foreign), x.1 = (p.base, p.hi) := by
  simp only [ourAbsWordsIn, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨p, ⟨hp, hf, _⟩, w, _, rfl⟩ := h
  exact ⟨p, List.mem_filter.mpr ⟨hp, hf⟩, rfl⟩

/-- The block sizes of the interval index, `2 ^ l` for `l` from 12 (the
page) to 63. -/
def blockLevels : List Nat := List.range' 12 52

/-- The block level an interval `(lo, hi)` is indexed at: the least in
`blockLevels` whose block is at least its length, so that it meets at
most two blocks (#169's fourth review: an index by 4 KiB page has an
entry per page of a large `.bss`). -/
def levelOf (b : Nat × Nat) : Nat := (blockLevels.find? fun l => max b.1 b.2 - b.1 ≤ 2 ^ l).getD 63

theorem levelOf_mem (b : Nat × Nat) : levelOf b ∈ blockLevels := by
  unfold levelOf
  cases h : blockLevels.find? (fun l => max b.1 b.2 - b.1 ≤ 2 ^ l) with
  | some l => exact List.mem_of_find?_eq_some h
  | none => simp [blockLevels, List.mem_range'_1]

/-- The blocks `(l, q)` an interval `(lo, hi)` is indexed under, at its
level `l` (`levelOf`): from `lo`'s to `max lo hi`'s. An 8-byte field at
`o` that meets it meets it at `max o lo`, in the block of `o` or of
`o + 7` (`pageMeets_of`). -/
def blocksOf (b : Nat × Nat) : List (Nat × Nat) :=
  let l := levelOf b
  (List.range' (b.1 / 2 ^ l) (max b.1 b.2 / 2 ^ l - b.1 / 2 ^ l + 1)).map (l, ·)

/-- The intervals `bs` by block (`blocksOf`): at most two entries each
in practice, three at most for a length of more than `2 ^ 63`. -/
def pageIndex (bs : List (Nat × Nat)) : Std.HashMap (Nat × Nat) (List (Nat × Nat)) :=
  bs.foldr (fun b m => (blocksOf b).foldr (fun q m => m.insert q (b :: m.getD q [])) m) {}

theorem insertPages_mem (b : Nat × Nat) : ∀ (qs : List (Nat × Nat)) (m : Std.HashMap (Nat × Nat) (List (Nat × Nat)))
    (q : Nat × Nat) (y : Nat × Nat), (y ∈ m.getD q [] ∨ (y = b ∧ q ∈ qs)) →
    y ∈ (qs.foldr (fun q m => m.insert q (b :: m.getD q [])) m).getD q []
  | [], _, _, _, h => by simpa using h
  | q' :: qs, m, q, y, h => by
    simp only [List.foldr_cons]
    rw [Std.HashMap.getD_insert]
    by_cases hq : q' = q
    · subst hq
      simp only [beq_self_eq_true, ite_true, List.mem_cons]
      by_cases hy : y = b
      · exact .inl hy
      · refine .inr (insertPages_mem b qs m q' y ?_)
        rcases h with h | ⟨h, _⟩
        · exact .inl h
        · exact absurd h hy
    · have hne : (q' == q) = false := by simpa using hq
      simp only [hne, Bool.false_eq_true, ite_false]
      refine insertPages_mem b qs m q y ?_
      rcases h with h | ⟨h1, h2⟩
      · exact .inl h
      · rcases List.mem_cons.mp h2 with h2 | h2
        · exact absurd h2.symm hq
        · exact .inr ⟨h1, h2⟩

theorem pageIndex_mem : ∀ {bs : List (Nat × Nat)} {b : Nat × Nat} {q : Nat × Nat}, b ∈ bs → q ∈ blocksOf b →
    b ∈ (pageIndex bs).getD q []
  | x :: bs, b, q, hb, hq => by
    simp only [pageIndex, List.foldr_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · exact insertPages_mem _ _ _ _ _ (.inr ⟨rfl, hq⟩)
    · exact insertPages_mem _ _ _ _ _ (.inl (pageIndex_mem hb hq))

/-- Some interval of the index `idx` meets the 8-byte field at `o`: one
of those in the blocks of `o` and `o + 7`, at each level. -/
def pageMeets (idx : Std.HashMap (Nat × Nat) (List (Nat × Nat))) (o : Nat) : Bool :=
  blockLevels.any fun l =>
    (idx.getD (l, o / 2 ^ l) []).any (fun b => decide (o < b.2) && decide (b.1 < o + 8)) ||
      (idx.getD (l, (o + 7) / 2 ^ l) []).any (fun b => decide (o < b.2) && decide (b.1 < o + 8))

/-- A point within 7 above `o` is in the block of `o` or of `o + 7`, for
blocks of at least 8. -/
theorem block_near {o x g : Nat} (hg : 8 ≤ g) (h1 : o ≤ x) (h2 : x ≤ o + 7) :
    x / g = o / g ∨ x / g = (o + 7) / g := by
  have hgp : 0 < g := by omega
  have a := Nat.div_le_div_right (c := g) h1
  have b := Nat.div_le_div_right (c := g) h2
  have hlt : (o + 7) / g < o / g + 2 := by
    rw [Nat.div_lt_iff_lt_mul hgp]
    have hdm := Nat.div_add_mod o g
    have hm := Nat.mod_lt o hgp
    rw [Nat.add_mul, Nat.mul_comm (o / g) g]
    omega
  omega

theorem pageMeets_of {bs : List (Nat × Nat)} {o : Nat}
    (h : bs.any (fun b => decide (o < b.2) && decide (b.1 < o + 8)) = true) : pageMeets (pageIndex bs) o = true := by
  obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hl := levelOf_mem b
  have hl12 : 12 ≤ levelOf b := by
    simp only [blockLevels, List.mem_range'_1] at hl; omega
  have hg : 8 ≤ 2 ^ levelOf b :=
    Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : (levelOf b, (max o b.1) / 2 ^ levelOf b) ∈ blocksOf b := by
    simp only [blocksOf, List.mem_map, List.mem_range'_1, Prod.mk.injEq, true_and]
    refine ⟨_, ⟨Nat.div_le_div_right (Nat.le_max_right _ _), ?_⟩, rfl⟩
    have h1 : max o b.1 ≤ max b.1 b.2 := by omega
    have h2 := Nat.div_le_div_right (c := 2 ^ levelOf b) h1
    have h3 := Nat.div_le_div_right (c := 2 ^ levelOf b) (Nat.le_max_left b.1 b.2)
    omega
  have hm := pageIndex_mem hb hx
  have hcb : (decide (o < b.2) && decide (b.1 < o + 8)) = true := by simp [hc.1, hc.2]
  unfold pageMeets
  refine List.any_eq_true.mpr ⟨levelOf b, hl, ?_⟩
  rcases block_near hg (Nat.le_max_left o b.1) (by omega : max o b.1 ≤ o + 7) with he | he
  · rw [he] at hm; simp only [Bool.or_eq_true]; exact .inl (List.any_eq_true.mpr ⟨b, hm, hcb⟩)
  · rw [he] at hm; simp only [Bool.or_eq_true]; exact .inr (List.any_eq_true.mpr ⟨b, hm, hcb⟩)

/-- **Rule 2 in one pass** (#169's first review: `relativeProblems`
scans every bias relocation for each word and resolves each word through
a new layout). Our address words are 8-byte `l + a` words, in increasing
order at least 8 apart, each in its own piece (`ourAbsWordsIn`), with
exactly one bias relocation at its address (`relocIndex`), with the
word's link-time value in the model `M`; and every bias relocation not
at an address word (`wordSet`) meets none of our pieces (`pageMeets`,
#169's third and fourth reviews: by block, not by scanning the pieces,
and with a few entries per piece whatever its size). It implies
`relativeProblems f L = []` (`relativeFastOk_sound`); when it fails,
`relativeProblemsFast` reports `relativeProblems`'s problems. -/
def relativeFastOk (M : X86Asm.Link.LinkModel) (f : Elf.File) (L : Linked) : Bool :=
  let wsIn := ourAbsWordsIn L
  let words := wsIn.map (·.2)
  let idx := relocIndex f.biasRelocs
  let ws := wordSet words
  let pages := pageIndex ((L.pieces.filter (!·.foreign)).map fun p => (p.base, p.hi))
  spaced (words.map (·.1)) &&
  wsIn.all (fun (b, a, n, e) =>
    (match X86Asm.X86.wordShape n e with | some (.abs _ _) => n == 8 | _ => false) &&
    decide (b.1 ≤ a) && decide (a + 8 ≤ b.2) &&
    match absWordValueWith M n e a with
    | some v => idx.getD a [] == [v]
    | none => false) &&
  f.biasRelocs.all fun (o, _) => ws.contains o || !pageMeets pages o

theorem relativeFastOk_sound {f : Elf.File} {L : Linked} (h : relativeFastOk L.model f L = true) :
    relativeProblems f L = [] := by
  unfold relativeFastOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, ourAbsWordsIn_map, ourAbsWordsFast_eq] at h
  obtain ⟨⟨hsp, hw⟩, hr⟩ := h
  unfold relativeProblems
  simp only [List.append_eq_nil_iff]
  -- every bias relocation meeting our pieces is at an address word
  have hcov : ∀ x ∈ f.biasRelocs, ((L.pieces.filter (!·.foreign)).any fun p => x.1 < p.hi && p.base < x.1 + 8) = true →
      ∃ w ∈ ourAbsWords L, w.1 = x.1 := by
    rintro ⟨o, v⟩ hx hm
    have := hr (o, v) hx
    simp only at this hm
    have hpm : pageMeets (pageIndex ((L.pieces.filter (!·.foreign)).map fun p => (p.base, p.hi))) o = true :=
      pageMeets_of (by rw [List.any_map]; exact hm)
    rw [hpm, Bool.not_true, Bool.or_false, wordSet_contains] at this
    obtain ⟨w, hw, he⟩ := List.any_eq_true.mp this
    exact ⟨w, hw, by simpa using he⟩
  refine ⟨List.filterMap_eq_nil_iff.mpr ?_, List.filterMap_eq_nil_iff.mpr ?_⟩
  · rintro ⟨a, n, e⟩ hmem
    have hmem' := hmem
    rw [← ourAbsWordsFast_eq, ← ourAbsWordsIn_map] at hmem'
    obtain ⟨⟨b, a', n', e'⟩, hx, hxe⟩ := List.mem_map.mp hmem'
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨_, _, _⟩ := hxe
    subst a' n' e'
    obtain ⟨p, hp, hb⟩ := ourAbsWordsIn_mem hx
    simp only at hb
    subst hb
    have hw1 := hw _ hx
    simp only [decide_eq_true_eq] at hw1
    obtain ⟨⟨⟨hshape, hpa1⟩, hpa2⟩, hval⟩ := hw1
    have hpa : p.base ≤ a ∧ a + 8 ≤ p.hi := ⟨hpa1, hpa2⟩
    rw [absWordValueWith_model] at hval
    cases hv : absWordValue L n e a with
    | none => rw [hv] at hval; cases hval
    | some v =>
      rw [hv] at hval
      simp only [beq_iff_eq, relocIndex_getD] at hval
      have hcongr : f.biasRelocs.filter (fun x : Nat × Int => fieldMeets a x.1) =
          f.biasRelocs.filter (·.1 == a) := by
        apply List.filter_congr
        intro x hx
        by_cases hxa : x.1 = a
        · rw [hxa, fieldMeets_self]; simp
        · have hne : (x.1 == a) = false := by simpa using hxa
          rw [hne]
          cases hov : fieldMeets a x.1
          · rfl
          · exfalso
            have hov := fieldMeets_near hov
            obtain ⟨w, hwm, hwe⟩ := hcov x hx (List.any_eq_true.mpr ⟨p, hp, by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
            have := spaced_apart hsp a (List.mem_map.mpr ⟨_, hmem, rfl⟩) x.1
              (List.mem_map.mpr ⟨w, hwm, hwe⟩)
            omega
      rw [hcongr]
      have hone : f.biasRelocs.filter (·.1 == a) = [(a, v)] := by
        generalize hF : f.biasRelocs.filter (·.1 == a) = F at hval
        have hall : ∀ y ∈ F, y.1 = a := fun y hy => by
          rw [← hF] at hy; simpa using (List.mem_filter.mp hy).2
        match F, hval, hall with
        | [y], hy, hall => 
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
          have := hall y (by simp)
          obtain ⟨y1, y2⟩ := y
          simp_all
      rw [hone]
      revert hshape
      cases X86Asm.X86.wordShape n e with
      | none => intro h; cases h
      | some sh => cases sh <;> simp
  · rintro ⟨o, x⟩ hx
    simp only
    cases hm : (L.pieces.filter (!·.foreign)).any fun p => decide (o < p.hi) && decide (p.base < o + 8)
    · simp
    · obtain ⟨w, hwm, hwe⟩ := hcov (o, x) hx hm
      have : (ourAbsWords L).any (·.1 == o) = true := List.any_eq_true.mpr ⟨w, hwm, by simpa using hwe⟩
      simp [this]

/-- **Rule 2's problems from the indexes** (#169's fourth review:
`relativeProblems` scans every bias relocation for each word): the
problems `relativeProblems` reports, with each word's meeting relocations
found at the 15 field addresses that meet it (`relocIndex`), its value in
the model `M`, and the relocations off our words by block
(`pageMeets`). Only the order of several relocations at one word may
differ. -/
def relativeDiag (M : X86Asm.Link.LinkModel) (f : Elf.File) (L : Linked) : List Problem :=
  let idx := relocIndex f.biasRelocs
  let wsIn := ourAbsWordsIn L
  let ws := wordSet (wsIn.map (·.2))
  let pages := pageIndex ((L.pieces.filter (!·.foreign)).map fun p => (p.base, p.hi))
  (wsIn.filterMap fun (_, a, n, e) =>
    let shapeOk := match X86Asm.X86.wordShape n e with | some (.abs _ _) => n == 8 | _ => false
    let near := (List.range 15).flatMap fun k =>
      if a + k < 7 then [] else (idx.getD (a + k - 7) []).map (a + k - 7, ·)
    match near, absWordValueWith M n e a with
    | [(o, add)], some v =>
      if shapeOk && o == a && add == v then none
      else some (.relative a s!"a bias relocation at {Elf.hex o} of {add} for the value {v}, or not an 8-byte l + a word")
    | [], _ => some (.relative a "no bias relocation relocates it")
    | [_], none => some (.relative a "its link-time value cannot be resolved")
    | _, _ => some (.relative a "more than one bias relocation relocates it")) ++
  (f.biasRelocs.filterMap fun (o, _) =>
    if !ws.contains o && pageMeets pages o then
      some (.relative o "a bias relocation of our pieces at no address word of ours")
    else none)

/-- `relativeProblems` by `relativeFastOk` when it holds; when it does
not, the problems from the indexes (`relativeDiag`), or, should those be
none, `relativeProblems`'s. It is empty only if `relativeProblems` is
(`relativeProblemsFast_nil`). -/
def relativeProblemsFast (m : Std.HashMap Label Int64) (f : Elf.File) (L : Linked) : List Problem :=
  if relativeFastOk (modelOfMap m) f L then [] else
  let d := relativeDiag (modelOfMap m) f L
  if d.isEmpty then relativeProblems f L else d

theorem relativeProblemsFast_nil {f : Elf.File} {L : Linked}
    (h : relativeProblemsFast (labelMap L) f L = []) : relativeProblems f L = [] := by
  unfold relativeProblemsFast at h
  rw [modelOfMap_eq] at h
  split at h
  · exact relativeFastOk_sound ‹_›
  · simp only at h
    split at h
    · exact h
    · next hne => simp_all

/-- `pieProblems` with `absCodeProblemsFast` and `relativeProblemsFast`. -/
def pieProblemsFast (m : Std.HashMap Label Int64) (f : Elf.File) (L : Linked) (units : List CompiledUnit)
    (iface : Option Open.Iface) (commonAligns : List (Label × Nat) := []) : List Problem :=
  if f.isPie then
    absCodeProblemsFast L ++ relativeProblemsFast m f L ++ biasAlignProblems f units iface commonAligns ++
      beyondLoadsProblems f L
  else []

theorem pieProblemsFast_nil {f : Elf.File} {L : Linked} {units : List CompiledUnit} {iface : Option Open.Iface}
    {commonAligns : List (Label × Nat)}
    (h : pieProblemsFast (labelMap L) f L units iface commonAligns = []) :
    pieProblems f L units iface commonAligns = [] := by
  unfold pieProblemsFast at h
  unfold pieProblems
  split at h
  · next hp =>
    simp only [hp, ite_true, List.append_eq_nil_iff, absCodeProblemsFast_eq] at h ⊢
    exact ⟨⟨⟨h.1.1.1, relativeProblemsFast_nil h.1.1.2⟩, h.1.2⟩, h.2⟩
  · next hp => simp [hp]


/-- The checks of the file beyond `LinkCheck.check`: the boundary's
addresses, the segments in our code range, the entry point, our
branches' destinations and the dynamic loader's writes (our symbols' ELF
types are checked in `model`, which knows the winners). -/
def imageProblems (f : Elf.File) (R : RawImage) (L : Linked) (start : Option Label) : List Problem :=
  boundaryProblems L R ++ segmentProblems f L ++ roSegmentProblems f L ++
    entryProblemsOf f R L start ++ exportProblems L ++ callTargetProblemsFast L ++
    zeroPieceProblems L ++ imageRunProblems L ++ dynamicProblems f L

/-- **A checked image's loaded objects do not interleave**: the `images`
part of `Link.LinkLoaded` (`imageRunProblems_nil`). -/
theorem imageErrors_of_imageProblems {f : Elf.File} {R : RawImage} {L : Linked} {start : Option Label}
    (h : imageProblems f R L start = []) : L.imageErrors = [] := by
  unfold imageProblems at h
  simp only [List.append_eq_nil_iff] at h
  exact imageRunProblems_nil h.1.2

/-- `imageProblems` with the labels' addresses looked up in `m`
(`labelMap L`, issue #116) by the boundary's, the exports' and the
dynamic loader's checks, instead of by `Linked.addr` for each symbol.
Only the address lookup changes: the exports' check still lays the
program out for each export whose address it finds (`fetchOk`). -/
def imageProblemsFast (m : Std.HashMap Label Int64) (f : Elf.File) (R : RawImage) (L : Linked)
    (start : Option Label) : List Problem :=
  boundaryProblemsWith (fun l => m[l]?) L R ++ segmentProblems f L ++ roSegmentProblems f L ++
    entryProblemsOf f R L start ++ exportProblemsWith (fun l => m[l]?) L ++
    callTargetProblemsFast L ++ zeroPieceProblems L ++ imageRunProblems L ++
    dynamicProblemsWith (fun l => m[l]?) f L

theorem imageProblemsFast_eq (f : Elf.File) (R : RawImage) (L : Linked) (start : Option Label) :
    imageProblemsFast (labelMap L) f R L start = imageProblems f R L start := by
  simp only [imageProblemsFast, imageProblems, boundaryProblems, exportProblems, dynamicProblems, labelMap_get,
    callTargetProblemsFast_eq]

/-- Is a parameter or result of type `t` one of the slice's SSE-class
types on the target `T`: a `float` or `double` (an atomic one as its
non-atomic type), a floating type with an ABI format (`C.abiFmt`;
`long double` has none, whatever its layout: its transfer is outside
the slice). Every other type the compiler passes is INTEGER. Types
outside the slice's scalar signatures (`long double`, aggregates) are
not classified correctly here: the intake refuses them. -/
def sseTy (T : LeanCFrontend.Target) (t : LeanCFrontend.Ast.CType) : Bool :=
  match t.nonAtomic with
  | .float k => (C.abiFmt T k).isSome
  | _ => false

/-- The contract of a prototype `ft` on the target `T` (`ForeignFn`,
named `g`): its INTEGER and SSE parameters, counted by `sseTy`, and its
result's class. It assumes the slice's signatures: adjusted parameters
of the single-eightbyte types the intake admits (integer types,
pointers, `float`, `double`; not `long double`, whose argument the
default target passes in memory and whose result in `%st(0)`), and a
result of those types or `void`. -/
def protoOf (T : LeanCFrontend.Target) (g : Label) (ft : LeanCFrontend.Ast.FunType) : ForeignFn :=
  { name := g, arity := (ft.params.filter fun q => !sseTy T q.ty).length,
    sse := (ft.params.filter fun q => sseTy T q.ty).length, sseRet := sseTy T ft.ret.ty }

/-- A callee expression names a function directly, `f` in `f(...)`, the
form the intake's direct calls have (`Slice.unprotoCallOk`; as
`C.directCallee`). -/
def directCallee? : LeanCFrontend.Ast.Expr → Bool
  | .mk (.conv .functionDecay (.mk (.var (.global _ none)) _ _ _) _ _ _) _ _ _ => true
  | _ => false

open LeanCFrontend.Ast in
mutual
/-- An expression has a call that passes an argument and does not name
its callee directly (`directCallee?`): a call through a pointer, whose
target the units do not fix, and which may reach a foreign function the
units declare without a prototype (`T f();`, `protosOf`). Every form of
the frontend's is matched, with no catch-all, so a new form with
subexpressions does not compile until it is added. -/
def exprArgCallInd : Expr → Bool
  | .mk n _ _ _ => nodeArgCallInd n

def nodeArgCallInd : ExprNode → Bool
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprArgCallInd e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprArgCallInd a || exprArgCallInd b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprArgCallInd a || exprArgCallInd b || exprArgCallInd c
  | .call f args _ _ => !directCallee? f && !args.isEmpty || exprArgCallInd f || exprArrArgCallInd args
  | .builtin _ args _ _ => exprArrArgCallInd args
  | .compoundLit _ steps => stepArrArgCallInd steps
  | .stmtExpr _ body v => stmtArrArgCallInd body || optArgCallInd v
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => false

def exprArrArgCallInd : Array Expr → Bool
  | ⟨es⟩ => exprListArgCallInd es

def exprListArgCallInd : List Expr → Bool
  | [] => false
  | e :: es => exprArgCallInd e || exprListArgCallInd es

def optArgCallInd : Option Expr → Bool
  | none => false
  | some e => exprArgCallInd e

def stepArrArgCallInd : Array InitStep → Bool
  | ⟨st⟩ => stepListArgCallInd st

def stepListArgCallInd : List InitStep → Bool
  | [] => false
  | .store _ e :: st => exprArgCallInd e || stepListArgCallInd st
  | _ :: st => stepListArgCallInd st

/-- A statement has such a call (`exprArgCallInd`). -/
def stmtArgCallInd : Stmt → Bool
  | .expr e => exprArgCallInd e
  | .init _ steps => stepArrArgCallInd steps
  | .block _ body => stmtArrArgCallInd body
  | .ite c t e => exprArgCallInd c || stmtArgCallInd t || stmtArgCallInd e
  | .while c b | .switch c b => exprArgCallInd c || stmtArgCallInd b
  | .doWhile b c => stmtArgCallInd b || exprArgCallInd c
  | .for c st b _ => optArgCallInd c || optArgCallInd st || stmtArgCallInd b
  | .case _ _ b | .default b | .label _ b => stmtArgCallInd b
  | .ret e => optArgCallInd e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprArgCallInd e
  | .vlaExit _ j => stmtArgCallInd j
  | .asm _ outs ins => exprArrArgCallInd outs || exprArrArgCallInd ins
  | .computedGoto e => exprArgCallInd e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => false

def stmtArrArgCallInd : Array Stmt → Bool
  | ⟨ss⟩ => stmtListArgCallInd ss

def stmtListArgCallInd : List Stmt → Bool
  | [] => false
  | st :: ss => stmtArgCallInd st || stmtListArgCallInd ss
end

/-- Some function definition of the units of `S` has a call through a
pointer that passes an argument (`stmtArgCallInd`). -/
def argCallInd (S : C.Linked) : Bool :=
  S.units.any fun P => P.functions.toList.any fun f => match f.body with
    | some b => stmtArgCallInd b.body
    | none => false

/-- The foreign functions linked C units declare with a prototype, or
without one and with no parameter list (`T f();`, which the intake
admits only called with no arguments, `Slice.unprotoDeclOk`,
`Slice.unprotoCallOk`), with external linkage and no unit defining
them, each declaration counted only when its own unit uses the symbol
(as `Open.extNamesOf`). A contract comes from a prototype (`protoOf`),
or, for `T f();`, which says nothing of the parameters (C17 6.7.6.3p14),
from the admitted call form when every call of the units that may reach
`f` passes no argument: arity zero, as its direct calls pass none (the
intake admits no other, `Slice.unprotoCallOk`, and no address of `f`,
`Slice.unprotoDeclAddr`), with its result's class (`protoOf` of the
empty list). A call through a pointer may reach `f` all the same, by an
address foreign code gives (a `get()` that returns `f`), and pass the
arguments `f`'s definition takes, a defined call (C17 6.5.2.2p6, `f`'s
declaration being compatible with its definition, 6.7.6.3p15; issue
#1437): so when some unit has a call through a pointer that passes an
argument (`argCallInd`), `T f();` gives no contract, and the function's
must come from the foreign metadata (`--foreign`; without it the link
model refuses the reference, `LinkError.noArity`). A call through a
pointer with no argument does not count: it reaches a definition with
parameters only by a call C17 makes undefined (6.5.2.2p6, or 6.5.2.2p9
through a prototype). Of a
variadic one, `printf`, its fixed parameters' (those the prototype specifies): a call passes them and
its trailing arguments, `Slice.callType`; the open semantics' event is
the machine state at the call, which `Abi.AbiMatch` relates to the
source event's argument list, so this contract gives the named
parameters' counts, a lower bound of a call's, and leaves the call's
whole list and its upper bound to the call path): the prototypes `arityProblems` compares the contracts with.
PR C3 (docs/design/ABI-MATCH.md, section 10) removes the link model's
arity gates, not this comparison or its inputs. -/
def protosOf (S : C.Linked) : List ForeignFn :=
  S.units.flatMap fun P => P.functions.toList.filterMap fun f =>
    if f.linkage == .external &&
        (f.type.prototyped || f.type.params.isEmpty && !f.type.variadic && !argCallInd S) &&
        (S.funDefs ⟨none, f.symbol⟩).isEmpty &&
        (C.usedSyms P).contains f.symbol then
      some (protoOf S.target f.symbol f.type)
    else none

/-- **The functions whose contract `protosOf` withholds** (issue #1437):
each used, undefined external `T f();` of a unit when some unit has a
call through a pointer that passes an argument (`argCallInd`). Each needs
a contract from elsewhere, another unit's prototype or the foreign
metadata, whether or not the lowered code mentions it: the link model asks
a contract only of the names our code mentions (`contractProblems`,
`LinkError.noArity`), and lowering removes a direct reference that
cannot run (`goto l; f(); l:`), while the call through the pointer still
reaches `f` (`unprotoProblems`). -/
def unprotoNeed (S : C.Linked) : List Label :=
  if argCallInd S then
    (S.units.flatMap fun P => P.functions.toList.filterMap fun f =>
      if f.linkage == .external && !f.type.prototyped && f.type.params.isEmpty && !f.type.variadic &&
          (S.funDefs ⟨none, f.symbol⟩).isEmpty &&
          (C.usedSyms P).contains f.symbol then
        some f.symbol
      else none).eraseDups
  else []

/-- The names of `need` (`unprotoNeed`) that no contract of `foreign` (the
contracts the check declares) names, each refused as the link model
refuses a mentioned one with none (`LinkError.noArity`). -/
def unprotoProblems (need : List Label) (foreign : List ForeignFn) : List Problem :=
  (need.filter fun n => !foreign.any (·.name == n)).map fun n => .link (.noArity n)

/-- **The declared contracts agree with the units' prototypes** (PR 21's
third review): every foreign function of the units' prototypes (`protos`,
`protosOf`, each with its prototype's contract) that is declared
(`ForeignFn`, its contract, whose arity the link model's externals
carry) is declared with the prototype's contract: as many INTEGER and SSE
arguments, and the same result class (for a variadic prototype,
`printf`, its fixed parameters' contract, metadata only: a call's actual
arguments are the ABI relation's, `AbiMatch`). `--foreign=get:1` against the
units' `int get(void);` is refused, and so is `--foreign=get:0` against
the contract `protoOf` gives `double get(void);` (`get:0:sse`; the
shipped intake refuses such a unit until floats S3 switches floats on): the contract describes another calling convention
than the one the units' calls follow. PR C3 (docs/design/ABI-MATCH.md,
section 10) removes the link model's arity gates (`LinkError.arity`,
`noArity`), not this check. -/
def arityProblems (protos foreign : List ForeignFn) : List Problem :=
  protos.flatMap fun p => (foreign.filter (·.name == p.name)).filterMap fun d =>
    if d = p then none else some (.arity p.name d p)

theorem arityProblems_nil {protos foreign : List ForeignFn}
    (h : arityProblems protos foreign = []) :
    ∀ p ∈ protos, ∀ d ∈ foreign, d.name = p.name → d = p := by
  intro p hp d hd hn
  unfold arityProblems at h
  rw [List.flatMap_eq_nil_iff] at h
  have h1 := h _ hp
  rw [List.filterMap_eq_nil_iff] at h1
  have h2 := h1 d (List.mem_filter.2 ⟨hd, by simp [hn]⟩)
  split at h2 <;> simp_all

/-- The declared foreign functions with more SSE-class arguments than
`%xmm0`-`%xmm7` hold (`maxSse`): the SSE bank's bound, beside the link
model's INTEGER bound (`LinkError.arity`). -/
def sseProblems (foreign : List ForeignFn) : List Problem :=
  (foreign.filter fun d => maxSse < d.sse).map fun d => .sseArity d.name d.sse

/-- The object symbols of `L` whose label satisfies `keep`, each with its
extent at the labels' addresses `addr` (and no entry for one with no
address): one pass over the symbol table, an address lookup each. Its
extents at `Open.addrNat L` are `Open.objRanges` (`objRangesNamed_addrNat`);
the mirrors of `declsFit` (f) and its diagnostic read them. -/
def objRangesNamed (addr : Label → Option Nat) (L : Linked) (keep : Label → Bool) : List (Label × Nat × Nat) :=
  L.symbols.filterMap fun d => if d.func || !keep d.name then none else (addr d.name).map fun a => (d.name, a, a + d.size)

theorem objRangesNamed_addrNat (L : Linked) (keep : Label → Bool) :
    (objRangesNamed (Open.addrNat L) L keep).map (·.2) = Open.objRanges L keep := by
  unfold objRangesNamed Open.objRanges Open.addrNat
  rw [List.map_filterMap]
  congr 1
  funext d
  split
  · rfl
  · cases L.addr d.name <;> rfl

/-- `Open.declsFit` with the labels' addresses `addr` (`Open.addrNat L`,
or a one-pass map of them, `labelMap`): the same conjuncts, in the same
order, the recorded ranges of (f) by `objRangesNamed`
(`declsFitWith_addrNat`). -/
def declsFitWith (addr : Label → Option Nat) (L : Linked) (F : Open.Iface) : Bool :=
  (F.objs.all fun (l, n, al) => decide (0 < al) &&
    match addr l with
    | some a => decide (a % al = 0) &&
        L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) && decide (a + n ≤ p.hi)) &&
        L.symbols.any (fun d => d.name == l && !d.func)
    | none => false) &&
  (F.objs.all fun (l, n, _) => F.objs.all fun (l', n', _) => l == l' ||
    match addr l, addr l' with
    | some a, some a' => decide (a + n ≤ a') || decide (a' + n' ≤ a)
    | _, _ => true) &&
  ((F.extNames ++ L.externs.map (·.1)).all fun g =>
    match addr g with
    | some a =>
      L.pieces.any (fun p => p.foreign && p.kind == .text && p.labels.contains g && decide (p.base ≤ a) &&
        decide (a < p.hi)) &&
      L.symbols.any fun d => d.name == g && d.func
    | none => false) &&
  (F.objAligns.all fun (l, al) => decide (0 < al) &&
    match addr l with
    | some a => decide (a % al = 0)
    | none => false) &&
  (Open.ourMentionsOf L).all (fun l => (addr l).isSome) &&
  (L.commonTails.isEmpty ||
    F.objAligns.all (fun (l, _) => F.objs.any (·.1 == l) ||
      match addr l with
      | some a => L.commonTails.all fun (_, thi) => decide (thi ≤ a)
      | none => false) &&
    ((F.objs.filterMap fun (l, n, _) => (addr l).map fun a => (a, a + n)) ++
        (objRangesNamed addr L F.declares).map (·.2)).all
      fun (lo, hi) => L.commonTails.all fun (tlo, thi) => decide (hi ≤ tlo) || decide (thi ≤ lo))

theorem declsFitWith_addrNat (L : Linked) (F : Open.Iface) : declsFitWith (Open.addrNat L) L F = Open.declsFit L F := by
  unfold declsFitWith
  rw [objRangesNamed_addrNat]
  rfl

/-- The labels of foreign `.text` pieces whose address (`addr`) lies in
the piece that labels them: the labels clause (c) of `declsFit` admits a
function at, computed with one pass over the pieces. -/
def textFunLabels (addr : Label → Option Nat) (L : Linked) : List Label :=
  L.pieces.flatMap fun p => if p.foreign && p.kind == .text then
    -- The piece's end once per piece (`Piece.hi` sums its directives).
    let hi := p.hi
    p.labels.filter fun g => match addr g with
      | some a => decide (p.base ≤ a) && decide (a < hi)
      | none => false
  else []

/-- Clause (c) of `declsFit` for one name, with the labels of foreign code
(`textFunLabels`) and the names of the function symbols as sets, so that
the check scans the pieces and the symbol table once, not once per name
(#558's second review). -/
def funFits (addr : Label → Option Nat) (tl fs : Std.HashSet Label) (g : Label) : Bool :=
  (addr g).isSome && tl.contains g && fs.contains g

theorem funFits_eq (addr : Label → Option Nat) (L : Linked) (g : Label) :
    funFits addr (Std.HashSet.ofList (textFunLabels addr L)) (Std.HashSet.ofList ((L.symbols.filter (·.func)).map (·.name))) g =
      match addr g with
      | some a =>
        L.pieces.any (fun p => p.foreign && p.kind == .text && p.labels.contains g && decide (p.base ≤ a) &&
          decide (a < p.hi)) &&
        L.symbols.any fun d => d.name == g && d.func
      | none => false := by
  unfold funFits textFunLabels
  rw [Std.HashSet.contains_ofList, Std.HashSet.contains_ofList]
  cases ha : addr g with
  | none => simp
  | some a =>
    simp only [Option.isSome_some, Bool.true_and]
    congr 1
    · apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_flatMap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      constructor
      · rintro ⟨p, hp, hg⟩
        split at hg
        · rename_i hc
          try simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rw [List.mem_filter, ha] at hg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          exact ⟨p, hp, ⟨⟨⟨hc.1, hc.2⟩, by simpa using hg.1⟩, hg.2.1⟩, hg.2.2⟩
        · simp at hg
      · rintro ⟨p, hp, ⟨⟨⟨hf, hk⟩, hl⟩, h1⟩, h2⟩
        refine ⟨p, hp, ?_⟩
        simp only [hf, hk, and_self, ↓reduceIte, List.mem_filter, ha, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by simpa using hl, h1, h2⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq]
      constructor
      · rintro ⟨d, ⟨hd, hf⟩, rfl⟩; exact ⟨d, hd, rfl, hf⟩
      · rintro ⟨d, hd, rfl, hf⟩; exact ⟨d, ⟨hd, hf⟩, rfl⟩

/-- `declsFitWith` with clause (c) through `funFits` (`declsFitFast_eq`). -/
def declsFitFast (addr : Label → Option Nat) (L : Linked) (F : Open.Iface) : Bool :=
  let tl := Std.HashSet.ofList (textFunLabels addr L)
  let fs := Std.HashSet.ofList ((L.symbols.filter (·.func)).map (·.name))
  (F.objs.all fun (l, n, al) => decide (0 < al) &&
    match addr l with
    | some a => decide (a % al = 0) &&
        L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) && decide (a + n ≤ p.hi)) &&
        L.symbols.any (fun d => d.name == l && !d.func)
    | none => false) &&
  (F.objs.all fun (l, n, _) => F.objs.all fun (l', n', _) => l == l' ||
    match addr l, addr l' with
    | some a, some a' => decide (a + n ≤ a') || decide (a' + n' ≤ a)
    | _, _ => true) &&
  ((F.extNames ++ L.externs.map (·.1)).all (funFits addr tl fs)) &&
  (F.objAligns.all fun (l, al) => decide (0 < al) &&
    match addr l with
    | some a => decide (a % al = 0)
    | none => false) &&
  (Open.ourMentionsOf L).all (fun l => (addr l).isSome) &&
  (L.commonTails.isEmpty ||
    F.objAligns.all (fun (l, _) => F.objs.any (·.1 == l) ||
      match addr l with
      | some a => L.commonTails.all fun (_, thi) => decide (thi ≤ a)
      | none => false) &&
    ((F.objs.filterMap fun (l, n, _) => (addr l).map fun a => (a, a + n)) ++
        (objRangesNamed addr L F.declares).map (·.2)).all
      fun (lo, hi) => L.commonTails.all fun (tlo, thi) => decide (hi ≤ tlo) || decide (thi ≤ lo))

theorem declsFitFast_eq (addr : Label → Option Nat) (L : Linked) (F : Open.Iface) :
    declsFitFast addr L F = declsFitWith addr L F := by
  unfold declsFitFast declsFitWith
  simp only
  congr 4
  exact congrArg (List.all _) (funext (funFits_eq addr L))

/-- The labels' addresses from the one-pass map (`labelMap`), as numbers. -/
def addrOfMap (m : Std.HashMap Label Int64) (l : Label) : Option Nat := (m[l]?).map (·.toBitVec.toNat)

theorem addrOfMap_labelMap (L : Linked) : addrOfMap (labelMap L) = Open.addrNat L := by
  funext l
  have h : (labelMap L)[l]? = L.addr l := congrFun (labelMap_get L) l
  unfold addrOfMap Open.addrNat
  rw [h]

/-- **The loader assumption's fit of the foreign definitions** (PR 21's
second review), with the source interface `F` of our units and the
labels' addresses `addr` (`addrOfMap (labelMap L)` on the driver's path,
#558's first review: `Linked.addr` lays the link out for each label):
the problems unless `Open.objsFit L F` and `Open.declsFit L F` hold (the
decisions are `Open.objsFit` and `declsFitFast`, equal to `declsFitWith`
by `declsFitFast_eq`; the names only say which
objects, functions and labels fail, each clause on its own). -/
def ifaceProblems (L : Linked) (F : Open.Iface) (addr : Label → Option Nat := Open.addrNat L) : List Problem :=
  (if Open.objsFit L F then [] else
    [.objsFit ((F.objs.filter fun (l, n, _) =>
      !(L.symbols.all fun d => d.name != l || d.func || decide (n ≤ d.size))).map (·.1))]) ++
  (if declsFitFast addr L F then [] else
    let tl := Std.HashSet.ofList (textFunLabels addr L)
    let fs := Std.HashSet.ofList ((L.symbols.filter (·.func)).map (·.name))
    -- Filtered before the (quadratic) duplicates' removal, which then
    -- sees only the failing names (#558's third review).
    let funs := ((F.extNames ++ L.externs.map (·.1)).filter fun g => !funFits addr tl fs g).eraseDups
    let unaddressed := ((Open.ourMentionsOf L).filter fun l => (addr l).isNone).eraseDups
    -- (a): placed, aligned, in foreign data, an object symbol.
    let placedBad (x : Label × Nat × Nat) : Bool := !(decide (0 < x.2.2) &&
      match addr x.1 with
      | some a => decide (a % x.2.2 = 0) &&
          L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) && decide (a + x.2.1 ≤ p.hi)) &&
          L.symbols.any (fun d => d.name == x.1 && !d.func)
      | none => false)
    -- (b): apart from every other declared object.
    let overlaps (x : Label × Nat × Nat) : Bool := F.objs.any fun y => x.1 != y.1 &&
      match addr x.1, addr y.1 with
      | some a, some a' => !(decide (a + x.2.1 ≤ a') || decide (a' + y.2.1 ≤ a))
      | _, _ => false
    -- (d): an incomplete declaration's alignment.
    let alignBad (x : Label × Nat) : Bool := !(decide (0 < x.2) &&
      match addr x.1 with
      | some a => decide (a % x.2 = 0)
      | none => false)
    -- (f), computed only when the link has a split common tail: the
    -- declared extents (`F.objs`) and the recorded symbol ranges that meet
    -- a tail, and the labels with an alignment and no sized entry that have
    -- no address or an address before some tail's end.
    let meetsTail (lo hi : Nat) : Bool :=
      !(L.commonTails.all fun (tlo, thi) => decide (hi ≤ tlo) || decide (thi ≤ lo))
    let tailBad : List Label := if L.commonTails.isEmpty then [] else
      (F.objs.filter fun (l, n, _) =>
        match addr l with
        | some a => meetsTail a (a + n)
        | none => false).map (·.1) ++
      (F.objAligns.filter fun (l, _) => !(F.objs.any (·.1 == l)) &&
        match addr l with
        | some a => !(L.commonTails.all fun (_, thi) => decide (thi ≤ a))
        | none => true).map (·.1) ++
      ((objRangesNamed addr L F.declares).filter fun (_, lo, hi) => meetsTail lo hi).map (·.1)
    let objs := ((F.objs.filter fun x => placedBad x || overlaps x).map (·.1) ++
      (F.objAligns.filter alignBad).map (·.1) ++ tailBad).eraseDups
    [.declsFit objs funs unaddressed])

theorem ifaceProblems_nil {L : Linked} {F : Open.Iface} {addr : Label → Option Nat} (ha : addr = Open.addrNat L)
    (h : ifaceProblems L F addr = []) : Open.objsFit L F = true ∧ Open.declsFit L F = true := by
  subst ha
  unfold ifaceProblems at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · cases h' : Open.objsFit L F
    · rw [h'] at h1; simp at h1
    · rfl
  · rw [← declsFitWith_addrNat, ← declsFitFast_eq]
    cases h' : declsFitFast (Open.addrNat L) L F
    · rw [h'] at h2; simp at h2
    · rfl

/-- **A shared object's exports** (docs/design/CODE-MODELS.md, section
10; none for an executable). Each dynamic symbol (`.dynsym`, not entry
0):

* an undefined one (`SHN_UNDEF`) has value 0: glibc's lookup for `dlsym`
  can return an undefined symbol of nonzero value, which GNU ld does not
  give a shared object's imports (refused by the checker's profile);
* none is absolute (`SHN_ABS`) with a binding glibc's lookup takes
  (global, weak or GNU unique) and a type it returns
  (`Elf.File.lookupCandidate`), whatever its value, visibility or place
  in the hash table (refused by the checker's profile, whether or not a
  lookup would find it): glibc does not add the load bias to one, so a
  value outside our pieces at bias 0 could fall in them at another bias
  (GNU ld's version node of a named version script is one, and is
  refused);
* a defined, non-absolute one outside our pieces whose name is one of
  our units' definitions and whose binding and type glibc's lookup takes
  (global, weak or GNU unique; `lookupCandidate`) has the address the
  model gives that name (`addr`): a dynamic entry disagreeing with
  `.symtab`, which `rawSymbols` reads, could otherwise send `dlsym`
  elsewhere;
* every other defined, non-absolute one whose value is inside our pieces,
  whatever its binding or type, is an export (an absolute one is the
  rule above's alone: glibc does not take a local one, and the others are
  refused): an `STT_FUNC` (an object of ours, or any other
  symbol there, is refused), an external function definition of our
  units, under its own name, at the address the model
  checked for it (`addr`, `Linked.addr` in `checkFile_nil`), inside one
  of our `.text` pieces (the address is tested; its section index is an
  ordinary one, as the reader requires, but which section it names is
  not), `STB_GLOBAL` with default visibility, with version index 1 (the
  first slice has no named version, and the hidden bit is refused) in
  the version table `DT_VERSYM` names (glibc's; none without the tag),
  and found by glibc's lookup through the hash table
  (`Elf.File.lookupFinds`, each bucket walked once, as in
  `Elf.File.selfObjects`). Another name at an export's address (a
  dynamic alias) is not one of our definitions there, and is refused so
  too.

A model symbol of ours that is not in `.dynsym` is checked at its
address in `.symtab` (`Elf.File.rawSymbols`, a local one included). The
names and piece ranges are indexed once, so the
check is linear in the dynamic symbols but for a bisection. -/
def sharedExportProblems (addr : Label → Option Int64) (f : Elf.File) (L : Linked) (units : List CompiledUnit) :
    List Problem :=
  if !f.isShared then [] else
  let ours := L.pieces.filter (!·.foreign)
  let inOurs := inRanges (rangesOf ours)
  let inText := inRanges (rangesOf (ours.filter (·.kind == .text)))
  let syms := f.dynsyms.toArray
  let versym := f.tagSection 0x6ffffff0 Elf.SHT_GNU_VERSYM
  let version (i : Nat) : Nat := match versym with
    | some s => if 2 * i + 2 ≤ s.size then f.secWord s (2 * i) 2 else 0
    | none => 1
  let defs : Std.HashSet Label := Std.HashSet.ofList
    ((units.flatMap (·.defs)).filterMap fun d => if d.func && !d.weak then some d.name else none)
  let names : Std.HashSet Label := Std.HashSet.ofList ((units.flatMap (·.defs)).map (·.name))
  let t := f.lookupTable
  -- The walk from each bucket an export's name hashes to, made once.
  let walks : Std.HashMap Nat (Std.HashMap (Nat × String) Nat) := Id.run do
    let mut w : Std.HashMap Nat (Std.HashMap (Nat × String) Nat) := {}
    for d in f.dynsyms do
      if d.index != 0 && d.defined && d.shndx != Elf.SHN_ABS && inOurs d.value then
        if let some (b, _) := f.lookupStart t d.name then
          unless w.contains b do w := w.insert b (f.lookupWalk t syms b)
    return w
  let finds (d : Elf.Symbol) : Bool :=
    match f.lookupStart t d.name with
    | some (b, bits) => ((walks[b]?).bind (·[(bits, d.name)]?)) == some d.index
    | none => false
  f.dynsyms.filterMap fun d =>
    if d.index == 0 then none
    else if !d.defined then
      if d.value != 0 then
        some (.sharedExport d.name "an undefined symbol of nonzero value, which glibc's lookup for dlsym can return (refused by the checker's profile)")
      else none
    else if d.shndx == Elf.SHN_ABS then
      if (d.isGlobal || d.bind == Elf.STB_GNU_UNIQUE) && Elf.File.lookupCandidate d then
        some (.sharedExport d.name "an absolute (SHN_ABS) symbol, global, weak or unique and of a type glibc's lookup returns, which glibc's loader does not move by the load bias (refused by the checker's profile, for either loader)")
      else none
    else if !inOurs d.value then
      -- Outside our pieces, a name of our definitions glibc's lookup
      -- takes (global, weak or unique, of a type it returns) is where the
      -- model has that name: else `dlsym` could return another address
      -- for it than the one the check gave (a dynamic entry that
      -- disagrees with `.symtab`'s, which `rawSymbols` reads).
      if names.contains d.name && (d.isGlobal || d.bind == Elf.STB_GNU_UNIQUE) && Elf.File.lookupCandidate d &&
          (addr d.name).map (·.toBitVec.toNat) != some d.value then
        some (.sharedExport d.name "a name of our definitions, outside our pieces and not where the model has it")
      else none
    else
      let why : Option String :=
        if d.type != Elf.STT_FUNC then some "in our pieces but not a function (only our external function definitions are exported)"
        else if !defs.contains d.name then some "not an external function definition of our units (a dynamic alias, or no definition)"
        else if (addr d.name).map (·.toBitVec.toNat) != some d.value then some "not at the address the check gave its definition"
        else if !inText d.value then some "not in our code"
        else if d.bind != Elf.STB_GLOBAL then some "not STB_GLOBAL (glibc's lookup passes over a local one, and a weak or unique export is not promised)"
        else if !d.defaultVis then some "not of default visibility"
        else if version d.index != 1 then some "not version index 1 in DT_VERSYM's table (a named version is outside the first slice)"
        else if !finds d then some "glibc's lookup through the hash table does not find it"
        else none
      why.map (.sharedExport d.name ·)

/-- **The legacy entry's gate** (docs/design/COMMON-EVIDENCE.md, section
5.1): `checkFile` reads every definition as regular (`Link.link`), so a
unit with a common-form definition gets one `commonEntry` for each such
definition. `checkFile` appends them to its problems, after every other
check has run and reported; the common-aware entry is
`ImageCommons.checkFileCommons`. -/
def commonEntryProblems (units : List CompiledUnit) : List Problem :=
  units.flatMap fun u => (u.defs.filter (·.form != .regular)).map fun d => .commonEntry u.name d.name

theorem commonEntryProblems_nil {units : List CompiledUnit} (h : commonEntryProblems units = []) :
    ∀ u ∈ units, ∀ d ∈ u.defs, d.form = .regular := by
  intro u hu d hd
  unfold commonEntryProblems at h
  rw [List.flatMap_eq_nil_iff] at h
  have := h u hu
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
  simpa using this d hd

/-- **The linked-image check of a file** `b`, with `objdump`'s listing of
it and the startup symbol `start` the entry point must be (none: no
startup contract): every problem found; `[]` when the image is the linked program of our
units and the declared foreign components. With the source interface
`iface` of our units (`Open.ifaceOf`, given for C units, `--c-unit`), the
foreign definitions of their declarations fit (`ifaceProblems`). It runs
the one-pass versions of the image check, the relocation check and the
read-back (`checkFast`, `relocProblemsFast`, `readBackProblemsFast`;
issue #94), the first and last with one map of the labels (`labelMap`,
one layout of the program; issue #109), and the link model and the
boundary's, the exports' and the dynamic loader's checks with a merge
sort and that map (`modelFast`, `imageProblemsFast`; issue #116), proved
equal to `LinkCheck.check`, `relocProblems`, `readBackProblems`, `model`
and `imageProblems`, in whose terms `checkFile_nil` states what a passing
check establishes. A unit with a common-form definition is refused
(`commonEntryProblems`, appended after the other problems, so a model
that builds still reports them); a model that does not build returns its
own problems before that append, which a unit with a common can reach
(`Link.link` has no common). -/
def checkFile (b : ByteArray) (listing : String) (units : List CompiledUnit) (foreign : List ForeignFn)
    (envRet : Label) (start : Option Label) (iface : Option Open.Iface := none) (protos : List ForeignFn := [])
    (ld : Elf.Loader := .glibc) : List Problem :=
  match Elf.parse b >>= fun f => (f.toRawImage ld).map (f, ·) with
  | .error e => [.elf e]
  | .ok (f, R) =>
    match modelFast f R units foreign envRet with
    | .error ps => ps
    | .ok (ps, L) =>
      let m := labelMap L
      ps ++ (checkFast m L R).map .image ++ relocProblemsFast f L ++ readBackProblemsFast m L R listing ++
        imageProblemsFast m f R L start ++ arityProblems protos foreign ++ sseProblems foreign ++
        (match iface with | some F => ifaceProblems L F (addrOfMap m) | none => []) ++
        pieProblemsFast m f L units iface ++ sharedExportProblems (m[·]?) f L units ++ commonEntryProblems units

/-- `loaderProblems` of the parsed file `f` and its loader's view `R`. -/
def loaderFileProblems (f : Elf.File) (R : RawImage) (start : Option Label) : List Problem :=
  (R.sections.filterMap fun s => if s.write && s.exec then some (.image (.writeExec s.name)) else none) ++
    (if f.isShared then sharedStartProblems start else startProblems f.definedSymbols f.header.entry start) ++
    relroMapProblems f ++ relroExecProblems f ++ sharedLoadProblems f

/-- **The loader's view alone** (`lean-cc --check-image --loader-only`):
the file is one the reader accepts (a static or dynamically linked
executable, or a shared object) and turns into the loader's view
(`Elf.File.toRawImage`), no section is writable and executable, with a
startup contract the entry point is the startup symbol (a shared object
has none, `sharedStartProblems`), and `relroMapProblems` and `relroExecProblems` pass (PR 21's
eighth and ninth reviews), and a shared object's `sharedLoadProblems`. No model is built (so no environment return label is needed) and
nothing is disassembled (so no `objdump`): with no unit of ours, there is
nothing to compare (PR 18's third review). -/
def loaderProblems (b : ByteArray) (start : Option Label) (ld : Elf.Loader := .glibc) : List Problem :=
  match Elf.parse b >>= fun f => (f.toRawImage ld).map (f, ·) with
  | .error e => [.elf e]
  | .ok (f, R) => loaderFileProblems f R start

/-! ## What a passing check establishes -/

theorem ite_ok {α ε : Type} {errs : List ε} {x y : α}
    (h : (if errs.isEmpty then Except.ok x else .error errs) = .ok y) : errs = [] ∧ x = y := by
  cases he : errs.isEmpty
  · rw [he] at h; cases h
  · rw [he] at h; cases h; exact ⟨List.isEmpty_iff.mp he, rfl⟩

theorem ite_error {α ε : Type} {errs es : List ε} {x : α}
    (h : (if errs.isEmpty then Except.ok x else .error errs) = .error es) : es ≠ [] := by
  cases he : errs.isEmpty
  · rw [he] at h; cases h; simpa using he
  · rw [he] at h; cases h

theorem link_wf {cs : List Component} {envRet : Label} {L : Linked} (h : link cs envRet = .ok L) :
    L.wfErrors = [] := by
  unfold link at h
  obtain ⟨he, rfl⟩ := ite_ok h
  simp only [List.append_eq_nil_iff] at he
  exact he.1.1.2

theorem link_error_ne_nil {cs : List Component} {envRet : Label} {es : List LinkError}
    (h : link cs envRet = .error es) : es ≠ [] := by
  unfold link at h
  exact ite_error h

theorem model_error_ne_nil {f : Elf.File} {R : RawImage} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {ps : List Problem}
    (h : model f R units foreign envRet = .error ps) : ps ≠ [] := by
  unfold model modelWith at h
  cases hu : units.mapM (place f.sections f.definedSymbols) with
  | error e => simp [hu, bind, Except.bind, Except.mapError] at h; simp [← h]
  | ok ours =>
    simp only [hu, bind, Except.bind, Except.mapError, pure, Except.pure] at h
    revert h
    split
    · split
      · intro h; cases h
      · rename_i hl; intro h; cases h; have := link_error_ne_nil hl; simp_all [linkProblems_eq_nil]
    · intro h; cases h; simp

/-- A successful model is the link of the placement of our units
(`place`) and a foreign component, in that order (`ours ++ [fc]`): the
order `Main.LinkedFrom` links the compiled units and the foreign
components in (PR 21's eighth review). -/
theorem model_link {f : Elf.File} {R : RawImage} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {ps : List Problem} {L : Linked} (h : model f R units foreign envRet = .ok (ps, L)) :
    ∃ ours fc, units.mapM (place f.sections f.definedSymbols) = .ok ours ∧ fc.foreign = true ∧
      link (ours ++ [fc]) envRet = .ok L := by
  unfold model modelWith at h
  cases hu : units.mapM (place f.sections f.definedSymbols) with
  | error e => simp [hu, bind, Except.bind, Except.mapError] at h
  | ok ours =>
    simp only [hu, bind, Except.bind, Except.mapError, pure, Except.pure] at h
    revert h
    split
    · split
      · rename_i hl; intro h; cases h; exact ⟨ours, _, rfl, rfl, hl⟩
      · intro h; cases h
    · intro h; cases h

/-- The boundary's addresses as `boundaryProblems` establishes them, for
the image `I` of the linked program: `extAddr`, `extInj` and `extRet` are
the fields of `X64.Boundary` of those names, and every foreign function
our units may call is at an executable address of the image. -/
structure BoundaryAddrs (I : Image) (R : RawImage) : Prop where
  extAddr : ∀ g n, I.extArity g = some n → ∃ pc, I.addr g = some pc
  extInj : ∀ g g' n n' pc, I.extArity g = some n → I.extArity g' = some n' →
    I.addr g = some pc → I.addr g' = some pc → g = g'
  extRet : ∀ g n pc, I.extArity g = some n → I.addr g = some pc → I.addr I.envRet ≠ some pc
  exec : ∀ g n pc, I.extArity g = some n → I.addr g = some pc → (R.codeByte pc.toBitVec.toNat).isSome

theorem mem_of_lookup {l : List (Label × Nat)} {g : Label} {n : Nat} (h : l.lookup g = some n) :
    g ∈ l.map (·.1) := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : g = k
    · simp [hk]
    · have : (g == k) = false := by simp [hk]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem boundary_at {L : Linked} {R : RawImage} (h : boundaryProblems L R = []) {g : Label} {pc : Int64}
    (hg : g ∈ L.externs.map (·.1)) (hpc : L.addr g = some pc) :
    (R.codeByte pc.toBitVec.toNat).isSome ∧ L.addr L.envRet ≠ some pc ∧
      ∀ g' ∈ L.externs.map (·.1), L.addr g' = some pc → g' = g := by
  have := List.filterMap_eq_nil_iff.mp h g hg
  simp only [hpc] at this
  revert this
  split
  · intro h; cases h
  split
  · intro h; cases h
  split
  · intro h; cases h
  rename_i h1 h2 h3
  intro _
  refine ⟨by cases hc : R.codeByte pc.toBitVec.toNat <;> simp_all, fun he => h2 (by simp [he]), fun g' hg' ha => ?_⟩
  apply Classical.byContradiction
  intro hne
  exact h3 (List.any_eq_true.mpr ⟨g', hg', by simp [hne, ha]⟩)

theorem boundaryProblems_nil {L : Linked} {R : RawImage} (h : boundaryProblems L R = []) (st : Linked.Stack) :
    BoundaryAddrs (L.toImage st) R := by
  have ha : ∀ l, (L.toImage st).addr l = L.addr l := fun l => L.addr_eq l
  have hx : ∀ g, (L.toImage st).extArity g = L.externs.lookup g := fun _ => rfl
  have hext : ∀ g, g ∈ L.externs.map (·.1) → ∃ pc, L.addr g = some pc := by
    intro g hg
    have := List.filterMap_eq_nil_iff.mp h g hg
    revert this
    cases L.addr g with
    | none => intro h; cases h
    | some pc => intro _; exact ⟨pc, rfl⟩
  refine ⟨fun g n hn => ?_, fun g g' n n' pc hn hn' hp hp' => ?_, fun g n pc hn hp => ?_, fun g n pc hn hp => ?_⟩
  · rw [hx] at hn; rw [ha]; exact hext g (mem_of_lookup hn)
  · rw [hx] at hn hn'; rw [ha] at hp hp'
    exact ((boundary_at h (mem_of_lookup hn) hp).2.2 g' (mem_of_lookup hn') hp').symm
  · rw [hx] at hn; rw [ha] at hp; rw [ha]; exact (boundary_at h (mem_of_lookup hn) hp).2.1
  · rw [hx] at hn; rw [ha] at hp; exact (boundary_at h (mem_of_lookup hn) hp).1

/-- `segmentProblems`: no loadable segment that is not executable meets the
model's code range, at page granularity. -/
theorem segmentProblems_nil {f : Elf.File} {L : Linked} (h : segmentProblems f L = []) :
    ∀ g ∈ f.loads, (g.exec = false ∨ g.write = true) → ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 →
      ¬ (g.pages.1 ≤ a ∧ a < g.pages.2) := by
  intro g hg he a h1 h2 ⟨h3, h4⟩
  have := filterMap_nil h g hg
  have hx : (g.exec && !g.write) = false := by rcases he with he | he <;> simp [he]
  simp only [hx, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- `roSegmentProblems`: no loadable segment that is writable or
executable meets the model's `.rodata` hull, at page granularity. -/
theorem roSegmentProblems_nil {f : Elf.File} {L : Linked} (h : roSegmentProblems f L = []) :
    ∀ g ∈ f.loads, (g.write = true ∨ g.exec = true) → ∀ a, (L.hull .rodata).1 ≤ a → a < (L.hull .rodata).2 →
      ¬ (g.pages.1 ≤ a ∧ a < g.pages.2) := by
  intro g hg he a h1 h2 ⟨h3, h4⟩
  have := filterMap_nil h g hg
  have hx : (!g.write && !g.exec) = false := by rcases he with he | he <;> simp [he]
  simp only [hx, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- `fetchOk` implies the target semantics' fetch predicate. -/
theorem fetchOk_spec {L : Linked} {pc : Int64} (h : fetchOk L pc = true) (st : Linked.Stack) :
    Fetch (L.toImage st) pc := by
  unfold fetchOk fetchOkOn at h
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨d, hd, hi⟩, hall⟩ := h
  have he : (L.toImage st).exe = L.exe := rfl
  refine ⟨⟨d, by rw [he]; exact hd, ?_⟩, fun d' hd' i hi' => ?_, fun d' hd' hn => ?_, fun d' hd' => ?_⟩
  · revert hi; cases hdd : d.directive <;> simp_all
  · rw [he] at hd'
    have := (hall d' hd').1
    rw [hi'] at this; simpa using this
  · rw [he] at hd'
    have := (hall d' hd').1
    revert this hn
    cases hdd : d'.directive with
    | label l => intro _ _ s p next jmp; rfl
    | byteArray arr =>
      intro _ he s p next jmp
      simp_all [Directive.interp]
    | instr i => intro hn _; exact absurd rfl (hn i)
    | _ => intro _ h; simp at h
  · rw [he] at hd'
    have := hall d' hd'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2

/-- `exportProblems`: every exported function has an address the model
can fetch at (`X64.Boundary.entryFetch`). -/
theorem exportProblems_nil {L : Linked} (h : exportProblems L = []) (st : Linked.Stack) :
    ∀ f, (L.toImage st).exported f → ∃ pc, (L.toImage st).addr f = some pc ∧ Fetch (L.toImage st) pc := by
  intro f hf
  have := List.filterMap_eq_nil_iff.mp h f hf
  revert this
  cases ha : L.addr f with
  | none => intro h; cases h
  | some pc =>
    simp only
    cases hfo : fetchOk L pc
    · intro h; cases h
    · intro _; exact ⟨pc, by rw [← ha]; exact L.addr_eq f, fetchOk_spec hfo st⟩

/-- `entryProblems`: the entry point is in an executable section, outside
our pieces, and, with a startup contract, the startup symbol's value. -/
theorem entryProblems_nil {syms : List Elf.Symbol} {R : RawImage} {L : Linked} {entry : Nat}
    {start : Option Label} (h : entryProblems syms R L entry start = []) :
    (R.codeByte entry).isSome ∧ (∀ p ∈ L.pieces, p.foreign = false → ¬ (p.base ≤ entry ∧ entry < p.hi)) ∧
      ∀ l, start = some l → ∃ s ∈ syms, s.name = l ∧ s.isGlobal = true ∧ s.value = entry := by
  unfold entryProblems at h
  simp only [List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · revert h1; cases (R.codeByte entry) <;> simp
  · intro p hp hf ⟨c1, c2⟩
    revert h2
    split
    · intro h; cases h
    · rename_i hn; intro _
      exact hn (List.any_eq_true.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hf]⟩, by simp [c1, c2]⟩)
  · intro l hl
    subst hl
    unfold startProblems at h3
    revert h3
    simp only
    split
    · rename_i s hs
      intro he
      have hm : s ∈ syms.filter (fun s => s.name == l && s.isGlobal) := by rw [hs]; simp
      obtain ⟨hm, hc⟩ := List.mem_filter.mp hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨s, hm, hc.1, hc.2, ?_⟩
      revert he; split
      · rename_i hv; intro _; simpa using hv
      · intro h; cases h
    · intro h; cases h
    · intro h; cases h

/-- **A file passing the check** parses to `f`, its image is `R`, and `L`
is the model of the file built from our units and the declared foreign
components (`model`, with no problem): the link of our units placed in
the image (`place`) and then a foreign component (`ours ++ [fc]`, the
order of `Main.LinkedFrom`). Every other check passed:
`LinkCheck.check` (so the loader's data from the file is `L`'s initial
memory, the `init` part of `Link.LinkLoaded`, `LinkCheck.check_initMem`,
and `L`'s code is not mapped as data by the sections,
`LinkCheck.check_code_unmapped`), the retained relocations, the read-back
by the decoder and `objdump`, and `imageProblems`: so no segment that is
not executable maps memory in `L`'s code range (the rest of the image's
part of `X64.Loaded.code`), none that is writable or executable maps
memory in its `.rodata` hull (not its RELRO ranges), the foreign functions' addresses satisfy the
boundary's `extAddr`, `extInj` and `extRet` (`BoundaryAddrs`), and, in
an executable (`f.isShared = false`), the entry point is in an
executable section, outside our pieces, and (with a startup contract)
at the startup symbol. A shared object's exports pass
`sharedExportProblems` (at the model's addresses, `Linked.addr`).
`L.wfErrors = []` is the `wf` part of `Link.LinkLoaded`. -/
theorem checkFile_nil {ld : Elf.Loader} {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} (h : checkFile b listing units foreign envRet start iface protos ld = []) :
    ∃ f R L, Elf.parse b = .ok f ∧ f.toRawImage ld = .ok R ∧ model f R units foreign envRet = .ok ([], L) ∧
      (∃ ours fc, units.mapM (place f.sections f.definedSymbols) = .ok ours ∧ fc.foreign = true ∧
        link (ours ++ [fc]) envRet = .ok L) ∧
      check L R = [] ∧ relocProblems f L = [] ∧ readBackProblems L R listing = [] ∧
      imageProblems f R L start = [] ∧ pieProblems f L units iface = [] ∧
      L.wfErrors = [] ∧ InitMem L R.dataByte ∧
      (∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 → R.dataByte a = none) ∧
      (∀ g ∈ f.loads, (g.exec = false ∨ g.write = true) → ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 →
        ¬ (g.pages.1 ≤ a ∧ a < g.pages.2)) ∧
      (∀ g ∈ f.loads, (g.write = true ∨ g.exec = true) → ∀ a, (L.hull .rodata).1 ≤ a → a < (L.hull .rodata).2 →
        ¬ (g.pages.1 ≤ a ∧ a < g.pages.2)) ∧
      (∀ st, BoundaryAddrs (L.toImage st) R) ∧
      (∀ st f, (L.toImage st).exported f → ∃ pc, (L.toImage st).addr f = some pc ∧ Fetch (L.toImage st) pc) ∧
      (f.isShared = false → (R.codeByte f.header.entry).isSome) ∧
      (f.isShared = false → ∀ p ∈ L.pieces, p.foreign = false → ¬ (p.base ≤ f.header.entry ∧ f.header.entry < p.hi)) ∧
      (f.isShared = false → ∀ l, start = some l →
        ∃ s ∈ f.definedSymbols, s.name = l ∧ s.isGlobal = true ∧ s.value = f.header.entry) ∧
      (∀ p ∈ L.pieces, 0 < p.base) ∧
      (∀ p ∈ protos, ∀ d ∈ foreign, d.name = p.name → d = p) ∧
      (∀ F, iface = some F → Open.objsFit L F = true ∧ Open.declsFit L F = true) ∧
      sharedExportProblems L.addr f L units = [] ∧
      (∀ u ∈ units, ∀ d ∈ u.defs, d.form = .regular) := by
  unfold checkFile at h
  simp only [modelFast_eq, imageProblemsFast_eq] at h
  cases hp : Elf.parse b with
  | error e => simp [hp, bind, Except.bind] at h
  | ok f =>
    cases hr : f.toRawImage ld with
    | error e => simp [hp, hr, bind, Except.bind, Except.map] at h
    | ok R =>
      simp only [hp, hr, bind, Except.bind, Except.map] at h
      cases hm : model f R units foreign envRet with
      | error ps => simp only [hm] at h; exact absurd h (model_error_ne_nil hm)
      | ok r =>
        obtain ⟨ps, L⟩ := r
        simp only [hm, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hps, hc⟩, hrel⟩, hrb⟩, him⟩, har⟩, -⟩, hif⟩, hpie⟩, hsh⟩, hce⟩ := h
        try rw [checkFast_eq] at hc
        try rw [relocProblemsFast_eq] at hrel
        try rw [readBackProblemsFast_eq] at hrb
        replace hpie := pieProblemsFast_nil hpie
        subst hps
        obtain ⟨ours, fc, hu, hf, hl⟩ := model_link hm
        have him' := him
        unfold imageProblems at him'
        simp only [List.append_eq_nil_iff] at him'
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hs⟩, hro⟩, he⟩, hx⟩, -⟩, hz⟩, -⟩, -⟩ := him'
        have hent := fun (hsf : f.isShared = false) =>
          entryProblems_nil (by simpa only [entryProblemsOf, hsf, Bool.false_eq_true, ite_false] using he)
        exact ⟨f, R, L, rfl, hr, hm, ⟨ours, fc, hu, hf, hl⟩, hc, hrel, hrb, him, hpie, link_wf hl,
          check_initMem L R hc, check_code_unmapped L R hc, segmentProblems_nil hs, roSegmentProblems_nil hro,
          boundaryProblems_nil hb, exportProblems_nil hx, fun hsf => (hent hsf).1, fun hsf => (hent hsf).2.1,
          fun hsf => (hent hsf).2.2, zeroPieceProblems_nil hz,
          arityProblems_nil har, fun F hF => ifaceProblems_nil (addrOfMap_labelMap L) (by subst hF; exact hif),
          by rwa [labelMap_get] at hsh, commonEntryProblems_nil hce⟩

/-! ## The facts about the linked program (docs/design/COMMON-EVIDENCE.md, section 5.7) -/

/-- **The facts an accepted verdict states about the linked program `L`
and the image** (`f`, its loader view `R`), parameterised by every input
they read: `objdump`'s `listing`, the startup symbol `start`, the
interface `iface`, the prototypes `protos` and the declared foreign
contracts `contracts` (`arityProblems`), and the units (`pieProblems`,
`sharedExportProblems`). They are `checkFile_nil`'s conclusions after
its model and link equations, factored out so that the opaque path
(`checkFile_nil_facts`) and the common path
(`ImageCommons.checkFileCommons_nil`) state the same ones; each
builder's own success is stated beside them. `commonAlign` is
obligation (a) (section 5.5): in a PIE, the alignment of each common
allocation of `L` (`Linked.resolution`, foreign requests included)
divides every load bias; it holds vacuously of a link with no common
storage, such as `link`'s (no input definitions). -/
structure ImageFacts (f : Elf.File) (R : RawImage) (L : Linked) (listing : String) (start : Option Label)
    (iface : Option Open.Iface) (protos contracts : List ForeignFn) (units : List CompiledUnit) : Prop where
  check : check L R = []
  reloc : relocProblems f L = []
  readBack : readBackProblems L R listing = []
  image : imageProblems f R L start = []
  pie : pieProblems f L units iface = []
  wf : L.wfErrors = []
  initMem : InitMem L R.dataByte
  codeUnmapped : ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 → R.dataByte a = none
  segCode : ∀ g ∈ f.loads, (g.exec = false ∨ g.write = true) → ∀ a, (L.hull .text).1 ≤ a →
    a < (L.hull .text).2 → ¬ (g.pages.1 ≤ a ∧ a < g.pages.2)
  segRo : ∀ g ∈ f.loads, (g.write = true ∨ g.exec = true) → ∀ a, (L.hull .rodata).1 ≤ a →
    a < (L.hull .rodata).2 → ¬ (g.pages.1 ≤ a ∧ a < g.pages.2)
  boundary : ∀ st, BoundaryAddrs (L.toImage st) R
  exported : ∀ st g, (L.toImage st).exported g → ∃ pc, (L.toImage st).addr g = some pc ∧ Fetch (L.toImage st) pc
  entryExec : f.isShared = false → (R.codeByte f.header.entry).isSome
  entryOutside : f.isShared = false → ∀ p ∈ L.pieces, p.foreign = false →
    ¬ (p.base ≤ f.header.entry ∧ f.header.entry < p.hi)
  entryStart : f.isShared = false → ∀ l, start = some l →
    ∃ s ∈ f.definedSymbols, s.name = l ∧ s.isGlobal = true ∧ s.value = f.header.entry
  piecesAbove : ∀ p ∈ L.pieces, 0 < p.base
  arity : ∀ p ∈ protos, ∀ d ∈ contracts, d.name = p.name → d = p
  ifaceFits : ∀ F, iface = some F → Open.objsFit L F = true ∧ Open.declsFit L F = true
  sharedExport : sharedExportProblems L.addr f L units = []
  commonAlign : f.isPie = true → ∀ n s a, L.resolution n = some (.commonStorage s a) →
    a ≠ 0 ∧ f.biasAlign % a = 0

/-- `L` without its input definitions, the pieces' owners and the common
pieces, which only `linkWith` records: what every fact of `ImageFacts`
but `commonAlign` reads. The split tails (`commonTails`) are kept, since
`ifaceFits` reads them (`Open.declsFit` (f)). -/
def stripLinked (L : Linked) : Linked :=
  { L with inputs := [], owners := [], commonPieces := [] }

/-- `link` records none of what `stripLinked` drops. -/
theorem link_strip {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) : stripLinked L = L := by
  unfold link at h
  obtain ⟨-, rfl⟩ := ite_ok h
  rfl

/-- `link` keeps no input definitions, so no name resolves. -/
theorem link_resolution {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) (n : Label) : L.resolution n = none := by
  unfold link at h
  obtain ⟨-, rfl⟩ := ite_ok h
  simp [Linked.resolution, expectedResolution, commonRequests]

/-- **`ImageFacts` moves along `stripLinked`**: every fact but
`commonAlign` reads only what `strip` keeps (each by `rfl`), and
`commonAlign` moves with the common resolutions (`hres`). -/
theorem ImageFacts.of_strip {f : Elf.File} {R : RawImage} {L L' : Linked} {listing : String}
    {start : Option Label} {iface : Option Open.Iface} {protos contracts : List ForeignFn}
    {units : List CompiledUnit} (h : ImageFacts f R L listing start iface protos contracts units)
    (hs : (stripLinked L) = (stripLinked L'))
    (hres : ∀ n s a, L'.resolution n = some (.commonStorage s a) → L.resolution n = some (.commonStorage s a)) :
    ImageFacts f R L' listing start iface protos contracts units := by
  have e : ∀ {α : Type} (F : Linked → α), F L = F (stripLinked L) → F L' = F (stripLinked L') → F L = F L' :=
    fun F h1 h2 => by rw [h1, h2, hs]
  have ep : ∀ (F : Linked → Prop), F L = F (stripLinked L) → F L' = F (stripLinked L') → F L → F L' :=
    fun F h1 h2 hx => (e F h1 h2) ▸ hx
  have hstrip : (stripLinked L') = (stripLinked L) := hs.symm
  have hp : L'.pieces = L.pieces := by have := congrArg Linked.pieces hstrip; exact this
  have hd : ∀ x a, L'.dirBytes x a = L.dirBytes x a := fun x a => by
    show L'.dirBytes x a = L.dirBytes x a
    have : (stripLinked L').dirBytes x a = (stripLinked L).dirBytes x a := by rw [hstrip]
    exact this
  refine
    { check := ep (fun L => LinkCheck.check L R = []) rfl rfl h.check
      reloc := ep (fun L => relocProblems f L = []) rfl rfl h.reloc
      readBack := ep (fun L => readBackProblems L R listing = []) rfl rfl h.readBack
      image := ep (fun L => imageProblems f R L start = []) rfl rfl h.image
      pie := ep (fun L => pieProblems f L units iface = []) rfl rfl h.pie
      wf := ep (fun L => L.wfErrors = []) rfl rfl h.wf
      initMem := ⟨fun p hp' => h.initMem.mapped p (hp ▸ hp'), fun p hp' hf hk x hx => by
          obtain ⟨bs, hb, hm⟩ := h.initMem.bytes p (hp ▸ hp') hf hk x hx
          exact ⟨bs, (hd _ _).trans hb, hm⟩,
        fun p hp' => h.initMem.zero p (hp ▸ hp')⟩
      codeUnmapped := ep (fun L => ∀ a, (L.hull .text).1 ≤ a → a < (L.hull .text).2 → R.dataByte a = none)
        rfl rfl h.codeUnmapped
      segCode := ep (fun L => ∀ g ∈ f.loads, (g.exec = false ∨ g.write = true) → ∀ a, (L.hull .text).1 ≤ a →
        a < (L.hull .text).2 → ¬ (g.pages.1 ≤ a ∧ a < g.pages.2)) rfl rfl h.segCode
      segRo := ep (fun L => ∀ g ∈ f.loads, (g.write = true ∨ g.exec = true) → ∀ a, (L.hull .rodata).1 ≤ a →
        a < (L.hull .rodata).2 → ¬ (g.pages.1 ≤ a ∧ a < g.pages.2)) rfl rfl h.segRo
      boundary := ep (fun L => ∀ st, BoundaryAddrs (L.toImage st) R) rfl rfl h.boundary
      exported := ep (fun L => ∀ st g, (L.toImage st).exported g →
        ∃ pc, (L.toImage st).addr g = some pc ∧ Fetch (L.toImage st) pc) rfl rfl h.exported
      entryExec := h.entryExec
      entryOutside := ep (fun L => f.isShared = false → ∀ p ∈ L.pieces, p.foreign = false →
        ¬ (p.base ≤ f.header.entry ∧ f.header.entry < p.hi)) rfl rfl h.entryOutside
      entryStart := h.entryStart
      piecesAbove := ep (fun L => ∀ p ∈ L.pieces, 0 < p.base) rfl rfl h.piecesAbove
      arity := h.arity
      ifaceFits := ep (fun L => ∀ F, iface = some F → Open.objsFit L F = true ∧ Open.declsFit L F = true)
        rfl rfl h.ifaceFits
      sharedExport := ep (fun L => sharedExportProblems L.addr f L units = []) rfl rfl h.sharedExport
      commonAlign := fun hpie n s a hr => h.commonAlign hpie n s a (hres n s a hr) }

/-- **`checkFile_nil`'s facts as `ImageFacts`**, with the declared
contracts `foreign` as `contracts`: a passing common-free check
establishes them of `model`'s `L`. -/
theorem checkFile_nil_facts {ld : Elf.Loader} {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} (h : checkFile b listing units foreign envRet start iface protos ld = []) :
    ∃ f R L, Elf.parse b = .ok f ∧ f.toRawImage ld = .ok R ∧ model f R units foreign envRet = .ok ([], L) ∧
      (∃ ours fc, units.mapM (place f.sections f.definedSymbols) = .ok ours ∧ fc.foreign = true ∧
        link (ours ++ [fc]) envRet = .ok L) ∧
      ImageFacts f R L listing start iface protos foreign units ∧
      (∀ u ∈ units, ∀ d ∈ u.defs, d.form = .regular) := by
  obtain ⟨f, R, L, hp, hr, hm, ⟨ours, fc, hu, hf, hl⟩, hc, hrel, hrb, him, hpie, hwf, hinit, hcu, hseg, hro, hb,
    hx, he1, he2, he3, hz, har, hif, hsh, hreg⟩ := checkFile_nil h
  exact ⟨f, R, L, hp, hr, hm, ⟨ours, fc, hu, hf, hl⟩,
    ⟨hc, hrel, hrb, him, hpie, hwf, hinit, hcu, hseg, hro, hb, hx, he1, he2, he3, hz, har, hif, hsh,
      fun _ n s a hres => by rw [link_resolution hl n] at hres; cases hres⟩, hreg⟩

/-! ## The unit as assembly source -/

open VerifiedAsm X86Asm in
/-- The unit as an asm-library program: one section per piece, the
directives as items (zero fill as `.zero`), its symbols, and every other
non-`.L` label as a local symbol; the names it refers to and does not
define are undefined symbols. -/
def CompiledUnit.toProgram (u : CompiledUnit) : Program x86_64 :=
  let secName : SecKind → SectionName
    | .text => .text | .rodata => .rodata | .data => .data | .bss => .bss
  let item (d : SDir) : Item x86_64 := match d.directive with
    | .byteArray arr => if arr.size = 0 then .zero d.size else .kraken (.byteArray arr)
    | dir => .kraken dir
  let labels := u.pieces.flatMap fun p => p.dirs.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none
  let comp : Component :=
    { foreign := false, defs := u.defs, writable := u.writable, relro := [],
      pieces := u.pieces.map fun p => { foreign := false, kind := p.kind, base := 0, dirs := p.dirs } }
  let undefs := comp.refs.eraseDups
  let locals := labels.filter fun l => !Names.isLocalLabel l && !u.defs.any (·.name == l)
  { sections := u.pieces.map fun p => { name := secName p.kind, items := p.dirs.map item }
    symbols :=
      u.defs.map (fun d =>
        { name := d.name, binding := if d.weak then .weak else .global,
          type := if d.func then .function else .object,
          definition := some (.atLabel (.bytes d.size)) }) ++
      locals.map (fun l => { name := l, binding := .local, definition := some (.atLabel (.bytes 0)) }) ++
      undefs.map fun l => { name := l } }

/-- The unit as GNU `as` source, or the asm library's checker's errors. -/
def CompiledUnit.asm (u : CompiledUnit) : Except String String :=
  let p := u.toProgram
  match p.check with
  | [] => .ok p.print
  | es => .error s!"unit {u.name}: {es.length} assembly-program errors: {reprStr (es.take 5)}"

end VerifiedCC.Target.ImageCheck
