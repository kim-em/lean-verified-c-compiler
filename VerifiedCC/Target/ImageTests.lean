/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageUnits
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.PieTransfer.Basic
import VerifiedCC.Target.OpenFixtures

/-!
# Tests of the read-back and the model of a linked file

On the fixture of `Target/LinkTests.lean` (`fixtureL`, its image `image`):

* `decode_fixture`, `decode_wrong_reg`, `decode_short`: the asm library's
  decoder reads the model's instructions from the image's code, and
  reports a byte that turns `%rax` into `%rcx`, and a `call` turned into
  a one-byte `ret`, at their addresses;
* `disasm_fixture`, `disasm_wrong_mnem`, `disasm_wrong_reg`,
  `disasm_wrong_target`, `disasm_missing`, `disasm_long`,
  `disasm_other_section`, `disasm_wrong_bytes`: `objdump`'s listing of the
  fixture (written out by hand, in the format binutils prints) agrees with
  the model, also when another section is listed at the same address (its
  row is not read); a wrong mnemonic, register or branch target, a missing
  instruction, an instruction of another length, and a row whose bytes
  are not the image's do not. The kernel does not reduce the string functions the listing's
  reader uses, so these are evaluated when the file is elaborated
  (`run_tac expectEq`, by the interpreter) and are proofs of `True` only:
  a failing test is an elaboration error at its declaration;
* `reloc_static`, `reloc_gotpcrel`: a retained `R_X86_64_PC32` in our code
  is accepted, an `R_X86_64_GOTPCREL` (9) is not;
* `subtract_*`: the interval arithmetic of the foreign pieces;
* `place_ok`, `place_ambiguous`, `place_missing`, `place_local`,
  `place_weak_anchor`: a piece is placed at its anchor's one symbol (a
  local anchor at the local symbol); an anchor naming two symbols, or
  none, or a weak symbol of the unit, is refused;
* `discard_kept`, `discard_whole`, `discard_partial`, `discard_defined`,
  `discard_undefined_weak`, `discard_undefined_anchor`, `discard_local_kept`,
  `discard_no_anchor`
  (`--gc-sections`, issue #244):
  a unit whose anchors are all in the image is kept; one with none of
  its anchors and none of its symbols there is discarded whole (another
  file's local symbol of one of its external names is not its symbol);
  part of a unit kept, or a global, weak or dynamic symbol of one of its
  names, or a local symbol of one of its labels, with none of its anchors,
  is refused (an undefined weak symbol is no evidence); a piece without
  an anchor is left to `place`, and a unit with no pieces is kept;
* `discards_some`, `discards_unwitnessed`, `discards_partial_witness`,
  `discards_dynsym_file`, `discards_copies`,
  `discards_no_symtab`,
  `discards_all`, `discards_listed_on_refusal`: a discard is established
  only with a unit's local anchor in the image as a witness (a partly
  kept unit's counts); an
  image without a symbol table discards nothing; a link whose units all
  seem discarded, or some with no witness, is refused and flags none;
  any other refusal (a unit kept in part, say) still flags the units
  established as discarded whole, so that they are listed; a unit
  carried twice must be kept in every copy;
* `layout_why`, `layout_why_empty`, `layout_why_same_base`: the layout's diagnostic names the
  two pieces, their kinds, ranges and sections, and whether they overlap
  or are out of order, one failing pair per error at one address;
* `model_linkedFrom_order`, `model_link_order` (PR 21's eighth review):
  the model links our units before the foreign component, the order of
  `Main.LinkedFrom`;
* `symtype_object`, `symtype_func`: our winning symbols have the ELF type
  the unit declares (`STT_OBJECT`, `STT_FUNC`);
* `iface_fit_checked` (PR 21's second review): with our units' source
  interface, a foreign definition of a declared object that is smaller
  than the declaration, or misaligned, is refused (`ifaceProblems`:
  `Open.objsFit`, `Open.declsFit`);
* `declsFit_funs_checked` (decision 50, C2c): a declared foreign function
  whose symbol is not a function, or whose address lies in a foreign
  `.text` piece that does not label it, and a label our pieces mention
  with no address, are refused and named (`Open.declsFit` (c) and (e));
* `zero_piece_checked`, `arity_checked` (PR 21's third review): a piece
  of the program at address 0 is refused (`zeroPieceProblems`, the static
  half of `Link.LinkLoaded.pieces`), and so is a foreign function declared
  with another arity than the units' prototype (`arityProblems`, through
  `ifaceProblems`); the fixture and an agreeing declaration pass;
* `image_runs_checked`, `image_runs_long`, `layout_why_images`: a link
  whose loaded objects interleave (a foreign object's `.text` on both
  sides of ours) is refused by `imageRunProblems` and through
  `imageProblems` and `imageProblemsFast` (`Link.Linked.imageErrors`, the
  `images` part of `Link.LinkLoaded`); the one-object fixture's run check
  is empty, and so is that of 200000 pieces of one object, with no stack
  growth and no layout problem among the aggregate check's (the other
  problems of that synthetic list are not inspected); the section order
  binds only within one object, and overlap still takes precedence;
* `boundary_fixture`, `boundary_alias`, `boundary_envret`,
  `boundary_exec`: two externals at one address, an external at the
  environment's return label, or one at a non-executable address, are
  refused (`X64.Boundary`'s `extInj`, `extRet`);
* `segment_in_code`: a loadable data segment in the code range is refused;
* `entry_checks`, `entry_ours`, `entry_data`: the entry point is the
  startup symbol, not in our pieces, and executable.
* `place_section_binding`, `foreign_conflict`, `contract_needed`,
  `export_fetch`, `segment_wx_in_code`, `listing_dashdash` (PR 18's
  second review): an anchor's exact binding and section, conflicting
  arities, a contract for every foreign code label our units refer to,
  fetchable exports, no writable segment in the code range, `--` before
  objdump's file.
* `contract_weak_self`, `reloc_by_address`, `segment_in_rodata`,
  `export_erased_alias`, `disasm_prefix`, `prefixes_flags` (PR 18's third
  review): a contract for a call of a unit's own weak function, retained
  relocations read by address, no writable or executable segment in the
  read-only data range, an export sharing its address with an erased
  weak alias, and no prefix in objdump's text the model's instruction
  does not have.
* `call_target`, `contract_callee_data`, `weak_tie`, `nop_xchg`,
  `symtype_winner`, `listing_at` (PR 18's fourth review): our direct
  branches reach a declared foreign function or an instruction of ours
  (not a foreign data object winning a called name), a contract for every
  foreign callee wherever it is, no weak definition of ours lost to a
  weak foreign one, `objdump`'s `xchg` for a two-byte `nop` exchanging a
  register with itself, the ELF type of the winner of two of our
  definitions, and `./` before an image name starting with `@`.
* `call_dest`, `nop_xchg_self`, `reloc_unloaded`, `symtype_shared_addr`
  (PR 18's fifth review): our direct branches resolved at their
  addresses (`call helper+1` refused), only `xchg %ax,%ax` for the
  two-byte `nop`, the relocations of a section that is not loaded left
  out only when the relocation section is that section's, and the ELF
  type of the link model's winner where a losing weak label shares its
  address.
* `call_target_fast` (issue #70): `imageProblems` and the driver's
  `imageProblemsFast` check our branches in one pass (`callTargetProblemsFast`), which agrees with
  `callTargetProblems` on the fixtures and reports exactly the two bad
  calls of a program of 20000 functions, and of a program of none;
* `check_fast` (issue #94): `checkFile` runs the one-pass image check,
  relocation check and read-back, which agree with the specifications on
  the fixture and its corrupted images and listings, and pass a program
  of 20000 functions;
* `call_target_index` (issue #95): the index of the directives at each
  address has one entry per run (20000 labels at one address), and a
  program with no direct branch of ours builds no index;
* `layout_tail` (issue #109): the fast checks lay the program out
  without stack growth (200000 labels), the symbols' check with hash maps
  agrees with `LinkCheck.symErrors`, and a relocation at either end of
  our pieces is judged alike by both relocation checks;
* `image_fast_sort` (issue #116): `checkFile` builds the model with the
  merge sort and runs the boundary, export and dynamic checks with the
  labels' map, through bodies that use only their callbacks, and the
  merge sort agrees with `Link.sortBy` on equal keys.
-/

namespace VerifiedCC.Target.ImageTests

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck
open VerifiedCC.Target.LinkTests VerifiedCC.Target.ImageCheck VerifiedCC.Target.Disasm

/-! ### The decoder -/

theorem decode_fixture : decodeErrors fixtureL image = [] := by decide +kernel

/-- `48 8b 0d`: `mov 0x1ff4(%rip),%rcx`, not the model's `%rax`. -/
theorem decode_wrong_reg : (decodeErrors fixtureL (withText 7 0x0d)).map (·.1) = [0x401005] := by
  decide +kernel

/-- `c3` where the `call` starts: a one-byte instruction. -/
theorem decode_short :
    decodeErrors fixtureL (withText 0 0xc3) = [(0x401000, "the decoder reads 1 bytes, the layout has 5")] := by
  decide +kernel

/-! ### The independent disassembler -/

open Lean Elab Tactic in
/-- Fail (an elaboration error) unless `a == b`. -/
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- `objdump -d -z -w --insn-width=16`'s lines for the fixture's code. -/
def callLine : String := "  401000:\te8 0b 00 00 00                                  \tcall   401010 <helper>"
def loadLine : String :=
  "  401005:\t48 8b 05 f4 1f 00 00                            \tmov    0x1ff4(%rip),%rax        # 403000 <counter>"
def retLine : String := "  40100c:\tc3                                              \tret"

def listingOf (ls : List String) : String :=
  "\nimage:     file format elf64-x86-64\n\n\nDisassembly of section .text:\n\n0000000000401000 <main>:\n" ++
    "\n".intercalate ls ++ "\n"

def okListing : String := listingOf [callLine, loadLine, retLine]
def leaveListing : String := listingOf [callLine, loadLine, "  40100c:\tc3 \tleave"]
def rcxListing : String :=
  listingOf [callLine, "  401005:\t48 8b 05 f4 1f 00 00 \tmov    0x1ff4(%rip),%rcx", retLine]
def targetListing : String :=
  listingOf ["  401000:\te8 0b 00 00 00 \tcall   401011 <helper+0x1>", loadLine, retLine]
def missingListing : String := listingOf [callLine, retLine]
def longListing : String := listingOf [callLine, loadLine, "  40100c:\tc3 90 \tret"]

/-- The addresses `disasmErrors` reports for a listing of the fixture. -/
def disasmAt (listing : String) : List Nat := (disasmErrors fixtureL image listing).map (·.1)

theorem disasm_fixture : True := by
  run_tac expectEq (disasmErrors fixtureL image okListing) []
  trivial

theorem disasm_wrong_mnem : True := by
  run_tac expectEq (disasmAt leaveListing) [0x40100c]
  trivial

theorem disasm_wrong_reg : True := by
  run_tac expectEq (disasmAt rcxListing) [0x401005]
  trivial

theorem disasm_wrong_target : True := by
  run_tac expectEq (disasmAt targetListing) [0x401000]
  trivial

theorem disasm_missing : True := by
  run_tac expectEq (disasmErrors fixtureL image missingListing) [(0x401005, "objdump starts no instruction here")]
  trivial

theorem disasm_long : True := by
  run_tac expectEq (disasmAt longListing) [0x40100c]
  trivial

/-- An executable section that is not allocated (so not in the image),
listed by `objdump` at the address of our `ret`: its row is not read. -/
def otherSectionListing : String :=
  okListing ++ "\nDisassembly of section .debug_x:\n\n0000000000401000 <.debug_x>:\n  40100c:\t90 \tnop\n"

theorem disasm_other_section : True := by
  run_tac expectEq (disasmErrors fixtureL image otherSectionListing) []
  trivial

/-- `objdump` reads `ret` from a byte `c2`, not the image's `c3`: it read
other bytes than the ones checked. -/
def wrongBytesListing : String := listingOf [callLine, loadLine, "  40100c:\tc2 \tret"]

theorem disasm_wrong_bytes : True := by
  run_tac expectEq (disasmAt wrongBytesListing) [0x40100c]
  trivial

/-! ### Retained relocations -/

def sec0 : Elf.Section :=
  { index := 0, name := "", type := 0, flags := 0, addr := 0, offset := 0, size := 0, link := 0, info := 0,
    entsize := 0 }

def textSec : Elf.Section := { sec0 with index := 1, name := ".text", type := 1, flags := 6, addr := 0x401000, size := 0x20 }

def relocOf (t : Nat) : Elf.Reloc := { offset := 0x401001, type := t, sym := 0, addend := -4 }

/-- A file whose only retained relocation, of type `t`, applies at
`0x401001` (the fixture's `call`'s displacement) to an allocated `.text`. -/
def relocFile (t : Nat) : Elf.File :=
  { bytes := .empty
    header := { type := 2, entry := 0, phoff := 0, shoff := 0, phnum := 0, shnum := 2, shstrndx := 0 }
    segments := []
    sections := [sec0, textSec]
    symbols := []
    hasSymtab := true
    relocs := [{ index := 2, name := ".rela.text", target := 1, relocs := [relocOf t] }] }

/-- What `relocProblems` and `relocProblemsFast` report (issue #109: the
relocation cases run through both). -/
def relocsBoth (f : Elf.File) (L : Linked) : List Problem × List Problem :=
  (relocProblems f L, relocProblemsFast f L)

def relocPairs (ps : List Problem) : List (Nat × Nat) :=
  ps.filterMap fun | .reloc a t => some (a, t) | _ => none

def relocsAt (t : Nat) : List (Nat × Nat) × List (Nat × Nat) :=
  Prod.map relocPairs relocPairs (relocsBoth (relocFile t) fixtureL)

theorem reloc_static : True := by
  run_tac expectEq (relocsAt 2) ([], [])
  trivial

/-- `R_X86_64_GOTPCREL` (9): a GOT, which milestone 3 does not have. -/
theorem reloc_gotpcrel : True := by
  run_tac expectEq (relocsAt 9) ([(0x401001, 9)], [(0x401001, 9)])
  trivial

/-! ### The foreign pieces' intervals -/

theorem subtract_gaps : subtract 0 100 [(10, 20), (30, 40)] = [(0, 10), (20, 30), (40, 100)] := by decide
theorem subtract_all : subtract 0 100 [(0, 100)] = [] := by decide
theorem subtract_clipped : subtract 10 20 [(0, 15), (18, 30)] = [(15, 18)] := by decide
/-- A piece inside an earlier one does not move the cursor back. -/
theorem subtract_nested : subtract 0 100 [(0, 50), (10, 20)] = [(50, 100)] := by decide

/-! ### Placing our pieces -/

/-- The sections the placement tests' symbols index: `.text` (1) at
`0x401000`, `.data` (2) at `0x403000`, `.strtab` (3, not allocated). -/
def placeSecs : List Elf.Section :=
  [sec0, { textSec with size := 0x100 },
    { sec0 with index := 2, name := ".data", type := 1, flags := 3, addr := 0x403000, size := 0x200 },
    { sec0 with index := 3, name := ".strtab", type := 3, size := 0x100 }]

/-- A global symbol, in `.text` below `0x403000` and in `.data` above. -/
def symAt (name : String) (v : Nat) : Elf.Symbol :=
  { index := 1, name, value := v, size := 0, bind := 1, type := 2, shndx := if v < 0x403000 then 1 else 2 }

/-- A local symbol. -/
def symLocal (name : String) (v : Nat) : Elf.Symbol := { symAt name v with bind := 0, type := 1 }

def placed (syms : List Elf.Symbol) : Option (List Nat) :=
  ((place placeSecs syms ImageUnits.aux).map fun c => c.pieces.map (·.base)).toOption

def placeProblem (syms : List Elf.Symbol) : Bool × Bool :=
  match place placeSecs syms ImageUnits.aux with
  | .error (.anchorAmbiguous _ _) => (true, false)
  | .error (.anchorMissing _ _) => (false, true)
  | _ => (false, false)

theorem place_ok : True := by
  run_tac expectEq (placed [symAt "aux" 0x401020, symLocal "aux_data" 0x403010]) (some [0x401020, 0x403010])
  trivial

/-- `place` carries the unit's table of volatile accesses into the
placed component (`CompiledUnit.vols`, unchecked; `Main.Handoff.place_unitOf`). -/
def placedVols (vols : List (Label × VolAcc)) : Option (List (Label × VolAcc)) :=
  ((place placeSecs [symAt "aux" 0x401020, symLocal "aux_data" 0x403010]
    { ImageUnits.aux with vols }).map (·.vols)).toOption

theorem place_vols : True := by
  run_tac expectEq (placedVols [(".Lvaux_0_v1v0", ⟨true, 4⟩)]) (some [(".Lvaux_0_v1v0", ⟨true, 4⟩)])
  run_tac expectEq (placedVols []) (some [])
  trivial

/-- `aux` with two reads of `aux_data` (eight bytes each,
`ImageUnits.loadRip`, seven bytes of code) before its `ret`, the second
labelled just before it as emission labels an access instruction (seven
bytes after `aux`), and a table naming that label and a label `aux`
lacks. `aux`'s size counts the reads. -/
def auxLabelled : CompiledUnit :=
  { ImageUnits.aux with
    pieces := ImageUnits.aux.pieces.map fun p =>
      { p with dirs := p.dirs.flatMap fun d =>
          if d.directive == .instr ImageUnits.retI then
            [⟨.instr (ImageUnits.loadRip "aux_data"), 7⟩, ⟨.label ".Lvaux_0_v0v0", 0⟩,
              ⟨.instr (ImageUnits.loadRip "aux_data"), 7⟩, d]
          else [d] }
    defs := ImageUnits.aux.defs.map fun d => if d.name == "aux" then { d with size := 15 } else d
    vols := [(".Lvaux_0_v0v0", ⟨false, 8⟩), (".Lvaux_0_v9v9", ⟨true, 1⟩)] }

/-- Of the placed component's table, the link keeps the entry at an
instruction of the unit (`Component.ownVols`) and drops the other. -/
def placedOwnVols : Option (List (Label × VolAcc)) :=
  ((place placeSecs [symAt "aux" 0x401020, symLocal "aux_data" 0x403010] auxLabelled).map
    (·.ownVols)).toOption

theorem place_ownVols : True := by
  run_tac expectEq placedOwnVols (some [(".Lvaux_0_v0v0", ⟨false, 8⟩)])
  trivial

/-- Linked with the C library's component, the placed unit's entry is
the link's (`Linked.vols`), its label at the read's address in the
placed text (`0x401020` for `aux`, then the first read: `0x401027`). -/
def placedLinkVols : Option (List (Label × VolAcc) × Option Int64) :=
  match place placeSecs [symAt "aux" 0x401020, symLocal "aux_data" 0x403010] auxLabelled with
  | .ok c => match Link.link [c, LinkTests.libc] LinkTests.envRetL with
    | .ok L => some (L.vols, L.addr ".Lvaux_0_v0v0")
    | .error _ => none
  | .error _ => none

theorem place_link_vols : True := by
  run_tac expectEq placedLinkVols (some ([(".Lvaux_0_v0v0", ⟨false, 8⟩)], some (Int64.ofNat 0x401027)))
  trivial

theorem place_ambiguous : True := by
  run_tac expectEq (placeProblem [symAt "aux" 0x401020, symAt "aux" 0x401030, symLocal "aux_data" 0x403010]) (true, false)
  trivial

theorem place_missing : True := by
  run_tac expectEq (placeProblem [symAt "aux" 0x401020]) (false, true)
  trivial

/-- A local anchor is placed by the local symbol of its name, not by a
global one (another component's). -/
theorem place_local : True := by
  run_tac expectEq (placed [symAt "aux" 0x401020, symAt "aux_data" 0x403100, symLocal "aux_data" 0x403010]) (some [0x401020, 0x403010])
  trivial

/-- `aux` with its `.data` piece placed by the weak `tally` (PR 18's first
review): if `tally` loses to a strong foreign definition, the image's
`tally` is the winner's, so a weak symbol is no anchor. -/
def weakAnchored : CompiledUnit :=
  { ImageUnits.aux with
    pieces := [{ kind := .text, dirs := [⟨.label "aux", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] },
      { kind := .data, dirs := [⟨.label "tally", 0⟩, ⟨.byteArray ⟨#[7, 0, 0, 0, 0, 0, 0, 0]⟩, 8⟩] }] }

def weakAnchorRefused : Bool :=
  match place placeSecs [symAt "aux" 0x401020, symAt "tally" 0x403100] weakAnchored with
  | .error (.anchorWeak _ "tally") => true
  | _ => false

/-- The anchor's symbol must be in the allocated section it indexes
(here `.strtab`), and of the binding asked for: `STB_LOCAL` for a local
anchor, not `STB_WEAK` (2) or `STB_GNU_UNIQUE` (10) (PR 18's second
review). -/
theorem place_section_binding : True := by
  run_tac expectEq (placed [symAt "aux" 0x401020, { symLocal "aux_data" 0x403010 with shndx := 3 }]) none
  run_tac expectEq (placed [symAt "aux" 0x401020, { symLocal "aux_data" 0x403010 with bind := 2 }]) none
  run_tac expectEq (placed [symAt "aux" 0x401020, { symLocal "aux_data" 0x403010 with bind := 10 }]) none
  run_tac expectEq (placed [symAt "aux" 0x401020, symLocal "aux_data" 0x4031fc]) none
  run_tac expectEq (placed [symAt "aux" 0x401020, symLocal "aux_data" 0x4031f8]) (some [0x401020, 0x4031f8])
  trivial

theorem place_weak_anchor : True := by
  run_tac expectEq weakAnchorRefused true
  trivial

/-! ### Units the link discarded (`--gc-sections`, issue #244) -/

/-- A weak symbol. -/
def symWeak (name : String) (v : Nat) : Elf.Symbol := { symAt name v with bind := 2, type := 1 }

/-- What `unitDiscarded` says of `aux` with the image's symbols `syms` and
dynamic symbols `dyn`. -/
def auxDiscarded (syms : List Elf.Symbol) (dyn : List Elf.Symbol := []) : Except Problem Bool :=
  unitDiscarded (SymIndex.of syms dyn) ImageUnits.aux

/-- Both of `aux`'s anchors in the image: kept. -/
theorem discard_kept : True := by
  run_tac expectEq (auxDiscarded [symAt "aux" 0x401020, symLocal "aux_data" 0x403010]).toOption (some false)
  trivial

/-- Neither anchor, nor anything else of `aux`: discarded whole. A
foreign local symbol of the name of one of `aux`'s external definitions
(another file's `static`) is no evidence of `aux`. -/
theorem discard_whole : True := by
  run_tac expectEq (auxDiscarded [symAt "main" 0x401000]).toOption (some true)
  run_tac expectEq (auxDiscarded [symAt "main" 0x401000, symLocal "tally" 0x403100]).toOption (some true)
  trivial

/-- The `.text` anchor kept, the `.data` one gone: refused. -/
theorem discard_partial : True := by
  run_tac expectEq (match auxDiscarded [symAt "aux" 0x401020] with
    | .error (.discardPartial "aux" "aux" "aux_data") => true | _ => false) true
  trivial

/-- The anchors gone, but `tally`, a name `aux` defines, in the symbol
table or only in the dynamic one: refused. -/
theorem discard_defined : True := by
  run_tac expectEq (match auxDiscarded [symAt "tally" 0x403100] with
    | .error (.discardDefined "aux" "tally") => true | _ => false) true
  run_tac expectEq (match auxDiscarded [symAt "main" 0x401000] [symAt "tally" 0x403100] with
    | .error (.discardDefined "aux" "tally") => true | _ => false) true
  run_tac expectEq (match auxDiscarded [symWeak "tally" 0x403100] with
    | .error (.discardDefined "aux" "tally") => true | _ => false) true
  run_tac expectEq (match auxDiscarded [symAt "main" 0x401000] [symWeak "tally" 0x403100] with
    | .error (.discardDefined "aux" "tally") => true | _ => false) true
  trivial

/-- An undefined weak symbol of one of `aux`'s names (a reference, not a
definition) is no evidence of `aux`. -/
theorem discard_undefined_weak : True := by
  run_tac expectEq (auxDiscarded [symAt "main" 0x401000] [{ symWeak "tally" 0 with shndx := 0 }]).toOption (some true)
  run_tac expectEq (auxDiscarded [symAt "main" 0x401000, { symWeak "tally" 0 with shndx := 0 }]).toOption (some true)
  trivial

/-- An undefined symbol of an anchor's name (a reference) is no anchor:
`aux`, with its `.text` anchor's name undefined and its `.data` anchor
gone, is discarded whole, not kept in part. -/
theorem discard_undefined_anchor : True := by
  run_tac expectEq (auxDiscarded [symAt "main" 0x401000, { symAt "aux" 0 with shndx := 0 }]).toOption (some true)
  trivial

/-- `aux` with a local object `aux.state` in its `.data` piece, besides
its anchor. -/
def auxState : CompiledUnit :=
  { ImageUnits.aux with
    pieces := [{ kind := .text, dirs := [⟨.label "aux", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] },
      { kind := .data, dirs := [⟨.label "aux_data", 0⟩, ⟨.label "aux.state", 0⟩, ⟨.byteArray ⟨#[7, 0, 0, 0]⟩, 4⟩] }] }

/-- The anchors and external names gone, but the local symbol of one of
the unit's labels kept: refused. -/
theorem discard_local_kept : True := by
  run_tac expectEq (match unitDiscarded (SymIndex.of [symLocal "aux.state" 0x403004] []) auxState with
    | .error (.discardDefined "aux" "aux.state") => true | _ => false) true
  trivial

/-- `aux` with its `.text` piece starting with no label. -/
def auxNoTextAnchor : CompiledUnit :=
  { ImageUnits.aux with
    pieces := [{ kind := .text, dirs := [⟨.instr ImageUnits.retI, 1⟩] },
      { kind := .data, dirs := [⟨.label "aux_data", 0⟩, ⟨.byteArray ⟨#[7, 0, 0, 0, 0, 0, 0, 0]⟩, 8⟩] }] }

/-- `aux` with a third piece that starts with no label. -/
def auxThree : CompiledUnit :=
  { ImageUnits.aux with
    pieces := ImageUnits.aux.pieces ++ [{ kind := .rodata, dirs := [⟨.byteArray ⟨#[1]⟩, 1⟩] }] }

/-- A unit with a piece that starts with no label is kept here, even
when its other anchors are gone, so that placement refuses it (with the
first problem it reaches: `anchorMissing` for an earlier piece whose
anchor is gone, `noAnchor` otherwise); and a unit with no pieces
(declarations alone) is kept. -/
theorem discard_no_anchor : True := by
  run_tac expectEq (unitDiscarded (SymIndex.of [] []) auxNoTextAnchor).toOption (some false)
  run_tac expectEq (unitDiscarded (SymIndex.of [] []) { ImageUnits.aux with pieces := [] }).toOption (some false)
  -- One anchor present, one absent, one piece with none: left to `place`,
  -- not refused as kept in part (carried twice: `discards_copies`).
  run_tac expectEq (unitDiscarded (SymIndex.of [symAt "aux" 0x401020] []) auxThree).toOption (some false)
  trivial

/-- A unit `bux` whose `.text` piece is placed by the local `bux_t`. -/
def bux : CompiledUnit :=
  { ImageUnits.aux with
    name := "bux"
    pieces := [{ kind := .text, dirs := [⟨.label "bux_t", 0⟩, ⟨.label "bux", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] }]
    defs := [{ name := "bux", size := 1 }] }

/-- The flags of `discardsOf`, and whether it found problems. -/
def discardsSay (hasSymtab : Bool) (syms : List Elf.Symbol) (us : List CompiledUnit) : List Bool × List Problem :=
  discardsOf hasSymtab syms [] us

/-- `bux` kept, with its local anchor witnessing the image's local
symbols: `aux` is discarded. -/
theorem discards_some : True := by
  run_tac expectEq (discardsSay true [symLocal "bux_t" 0x401000, symAt "bux" 0x401000] [ImageUnits.aux, bux]).1 <|
    [true, false]
  run_tac expectEq (discardsSay true [symLocal "bux_t" 0x401000, symAt "bux" 0x401000] [ImageUnits.aux, bux]).2.isEmpty true
  trivial

/-- `bux` with its piece anchored at its global symbol: a synthetic kept
unit with no local anchor, so no witness (tests/link-image.sh has a link
with `ld -x`). -/
def buxGlobal : CompiledUnit :=
  { bux with pieces := [{ kind := .text, dirs := [⟨.label "bux", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] }] }

/-- Only `buxGlobal` kept: no unit witnesses the image's local symbols, so
`aux` is not taken for discarded, and the link is refused. -/
theorem discards_unwitnessed : True := by
  run_tac expectEq (match discardsSay true [symAt "bux" 0x401000] [ImageUnits.aux, buxGlobal] with
    | ([false, false], [.discardUnwitnessed ["aux"]]) => true | _ => false) true
  -- `buxGlobal`'s anchor made local (a hidden definition the linker
  -- localised, which `-x` keeps while it strips the input objects'
  -- locals; here hidden, a function of its size): still no witness
  -- (#245).
  run_tac expectEq (match discardsSay true [{ symLocal "bux" 0x401000 with type := 2, size := 1, other := 2 }]
      [ImageUnits.aux, { buxGlobal with hidden := ["bux"] }] with
    | ([false, false], [.discardUnwitnessed ["aux"]]) => true | _ => false) true
  trivial

/-- Without a symbol table no unit is discarded (the reader refuses the
file). -/
theorem discards_no_symtab : True := by
  run_tac expectEq (match discardsSay false [] [ImageUnits.aux, bux] with
    | ([false, false], []) => true | _ => false) true
  trivial

/-- `aux` kept in part, with its local `.data` anchor in the image, `bux`
gone: the partial unit's local anchor witnesses the discard of `bux`,
which is flagged (and listed), and the link refused for `aux`. -/
theorem discards_partial_witness : True := by
  run_tac expectEq (match discardsSay true [symLocal "aux_data" 0x403010] [ImageUnits.aux, bux] with
    | ([false, true], [.discardPartial "aux" "aux_data" "aux"]) => true | _ => false) true
  trivial

/-- Through `discards`, the file's own tables: a name `aux` defines, in
the dynamic symbol table alone, refuses the discard. -/
theorem discards_dynsym_file : True := by
  run_tac expectEq (match discards { relocFile 1 with
      symbols := [symLocal "bux_t" 0x401000], dynsyms := [symWeak "tally" 0x403100] } [ImageUnits.aux, bux] with
    | ([false, false], [.discardDefined "aux" "tally"]) => true | _ => false) true
  trivial

/-- Two identical records of `aux`: both copies discarded is two
discards (one flag, its records listed twice); one copy's anchors kept
and the other's not, refused; both copies' anchors kept is left to
`place` (which refuses the anchors' ambiguity). -/
theorem discards_copies : True := by
  run_tac expectEq (match discardsOf true [symLocal "bux_t" 0x401000] [] [ImageUnits.aux, bux] [2, 1] with
    | ([true, false], []) => true | _ => false) true
  run_tac expectEq (match discardsOf true [symLocal "bux_t" 0x401000, symAt "aux" 0x401020, symLocal "aux_data" 0x403010] []
      [ImageUnits.aux, bux] [2, 1] with
    | ([false, false], [.discardCopies "aux" 2]) => true | _ => false) true
  run_tac expectEq (match discardsOf true [symLocal "bux_t" 0x401000, symAt "aux" 0x401020, symLocal "aux_data" 0x403010,
      symAt "aux" 0x401030, symLocal "aux_data" 0x403020] [] [ImageUnits.aux, bux] [2, 1] with
    | ([false, false], []) => true | _ => false) true
  -- A unit with a piece that has no anchor, carried twice, is left to
  -- placement (which refuses it: `noAnchor`, or `anchorMissing` for an
  -- earlier piece whose anchor is gone), not refused as kept in part.
  run_tac expectEq (match discardsOf true [symLocal "bux_t" 0x401000] [] [auxNoTextAnchor, bux] [2, 1] with
    | ([false, false], []) => true | _ => false) true
  run_tac expectEq (match discardsOf true [symAt "aux" 0x401020, symLocal "bux_t" 0x401000] [] [auxThree, bux] [2, 1] with
    | ([false, false], []) => true | _ => false) true
  trivial

/-- Every unit gone: none flagged, the link refused. -/
theorem discards_all : True := by
  run_tac expectEq (match discardsSay true [symAt "main" 0x401000] [ImageUnits.aux, bux] with
    | ([false, false], [.allDiscarded ["aux", "bux"]]) => true | _ => false) true
  trivial

/-- One unit discarded, another kept in part: the discard is still
flagged (so it is listed), and the link refused. -/
theorem discards_listed_on_refusal : True := by
  run_tac expectEq (match discardsSay true [symLocal "bux_t" 0x401000, symAt "bux" 0x401000, symAt "aux" 0x401020]
      [{ ImageUnits.aux with name := "cux", pieces := [{ kind := .text, dirs := [⟨.label "cux_t", 0⟩] }], defs := [] },
        bux, ImageUnits.aux] with
    | ([true, false, false], [.discardPartial "aux" "aux" "aux_data"]) => true | _ => false) true
  trivial

/-! ### The layout's diagnostic -/

def lwText : Piece := { foreign := true, kind := .text, base := 0x401000, dirs := [blank 0x10] }
def lwData : Piece := { foreign := true, kind := .data, base := 0x400000, dirs := [blank 8] }
def lwOver : Piece := { lwText with foreign := false, base := 0x401008 }
/-- An image with `.eh_frame` at `0x400000` and `.text` at `0x401000`. -/
def lwImage : RawImage :=
  { sections := [{ name := ".eh_frame", addr := 0x400000, size := 8 },
      { name := ".text", addr := 0x401000, size := 0x20, exec := true }], symbols := [] }

/-- A `.text` piece after a `.data` one (`.text` after `.rodata` is in
order, the two sharing `SecKind.rank`), and two overlapping `.text`
pieces: each named, with its kind, range and section. -/
theorem layout_why : True := by
  run_tac expectEq (linkProblems lwImage [lwText, lwData] [.layout 0x401000]) <|
    [.layout 0x401000 "a foreign .text piece [0x401000, 0x401010) (section .text) comes after a foreign .data piece [0x400000, 0x400008) (section .eh_frame), against the model's section order (.text and .rodata, then .data, then .bss)"]
  run_tac expectEq (linkProblems lwImage [lwText, lwOver] [.layout 0x401008]) <|
    [.layout 0x401008 "our .text piece [0x401008, 0x401018) (section .text) overlaps a foreign .text piece [0x401000, 0x401010) (section .text)"]
  trivial

/-- The section order holds within one loaded object only
(`Piece.image`): one object's (foreign) `.data` followed by a disjoint `.text`
piece of another object is no layout diagnostic; moved inside the
`.data` piece, the `.text` piece is still refused, as an overlap. -/
theorem layout_why_images : True := by
  run_tac expectEq (layoutPairs lwImage [lwData, { lwText with image := 1 }]) []
  run_tac expectEq (layoutPairs lwImage [lwData, { lwText with image := 1, base := 0x400004 }]) <|
    [(0x400004, "a foreign .text piece [0x400004, 0x400014) (section .eh_frame) overlaps a foreign .data piece [0x400000, 0x400008) (section .eh_frame)")]
  trivial

/-- An empty piece whose base is inside the previous piece. -/
theorem layout_why_empty : True := by
  run_tac expectEq ((linkProblems lwImage [lwText, { lwOver with dirs := [] }] [.layout 0x401008]).map toString) <|
    ["link: the piece at 0x401008 is out of the model's layout: our .text piece [0x401008, 0x401008), empty, starts inside a foreign .text piece [0x401000, 0x401010) (section .text)"]
  trivial

/-- Three pieces at one base: the two layout errors at it name the two
failing pairs, in order, not the first one twice. -/
theorem layout_why_same_base : True := by
  run_tac expectEq ((linkProblems lwImage [lwText, { lwText with dirs := [blank 4] }, { lwText with dirs := [blank 2] }]
      [.layout 0x401000, .layout 0x401000]).map toString) <|
    ["link: the piece at 0x401000 is out of the model's layout: a foreign .text piece [0x401000, 0x401004) (section .text) overlaps a foreign .text piece [0x401000, 0x401010) (section .text)",
     "link: the piece at 0x401000 is out of the model's layout: a foreign .text piece [0x401000, 0x401002) (section .text) overlaps a foreign .text piece [0x401000, 0x401004) (section .text)"]
  trivial

/-- An anchor in a thread-local section (`SHF_TLS`, another object's TLS:
*Foreign thread-local storage* in `Target/Elf.lean`) is refused: `aux`'s
`.data` piece placed in `.data` made thread-local. -/
def tlsAnchorRefused : Bool :=
  match place (placeSecs.map fun s => if s.index == 2 then { s with flags := 0x403 } else s)
      [symAt "aux" 0x401020, symLocal "aux_data" 0x403010] ImageUnits.aux with
  | .error (.anchorTls "aux" "aux_data" ".data") => true
  | _ => false

theorem place_tls : True := by
  run_tac expectEq tlsAnchorRefused true
  trivial

/-! ### Our symbols' ELF types -/

def auxPlaced (syms : List Elf.Symbol) : List Component :=
  match place placeSecs syms ImageUnits.aux with
  | .ok c => [c]
  | .error _ => []

def auxSyms (tallyType tallyAt : Nat) : List Elf.Symbol :=
  [symAt "aux" 0x401020, symLocal "aux_data" 0x403010,
    { symAt "tally" tallyAt with bind := 2, type := tallyType }]

/-- A foreign component with a strong `tally`, which wins over `aux`'s
weak one. -/
def foreignTally : Component :=
  { relro := [], foreign := true, pieces := [], defs := [{ name := "tally", func := false, size := 8 }] }

/-- `tally` (an object) as `STT_OBJECT` passes; as `STT_NOTYPE` it does
not; a `tally` a foreign definition wins is not ours (the link model's
winner, PR 18's fifth review). -/
theorem symtype_object : True := by
  run_tac expectEq (symTypeProblems (auxSyms 1 0x403010) (auxPlaced (auxSyms 1 0x403010))) []
  run_tac expectEq (symTypeProblems (auxSyms 0 0x403010) (auxPlaced (auxSyms 0 0x403010))) [.symType "tally" 0]
  run_tac expectEq (symTypeProblems (auxSyms 0 0x403100) (foreignTally :: auxPlaced (auxSyms 0 0x403100))) []
  trivial

/-- `aux` (a function) as `STT_OBJECT` does not pass. -/
def auxAsObject : List Elf.Symbol := [{ symAt "aux" 0x401020 with type := 1 }, symLocal "aux_data" 0x403010]

theorem symtype_func : True := by
  run_tac expectEq (symTypeProblems auxAsObject (auxPlaced auxAsObject)) [.symType "aux" 1]
  trivial

/-! ### Our symbols' visibility (#245) -/

/-- `aux` with the visibility `v` in the image. -/
def auxVis (v : Nat) : List Elf.Symbol :=
  [{ symAt "aux" 0x401020 with other := v }, symLocal "aux_data" 0x403010,
    { symAt "tally" 0x403010 with bind := 2, type := 1 }]

/-- `ImageUnits.aux` with its function `aux` renamed `memcpy`. -/
def memUnit : CompiledUnit :=
  { ImageUnits.aux with
    name := "mem"
    pieces := ImageUnits.aux.pieces.map fun p =>
      { p with dirs := p.dirs.map fun d => if d.directive == .label "aux" then ⟨.label "memcpy", 0⟩ else d }
    defs := ImageUnits.aux.defs.map fun d => if d.name == "aux" then { d with name := "memcpy" } else d }

/-- `auxVis v` with `aux` renamed `memcpy`. -/
def memVis (v : Nat) : List Elf.Symbol :=
  (auxVis v).map fun s => if s.name == "aux" then { s with name := "memcpy" } else s

def memPlaced (syms : List Elf.Symbol) : List Component :=
  match place placeSecs syms memUnit with
  | .ok c => [c]
  | .error _ => []

/-- `aux`'s label preceded by a local alias label. -/
def aliasDir (d : SDir) : List SDir :=
  match d.directive with
  | .label "aux" => [⟨.label ".Lvaux_0_a", 0⟩, d]
  | _ => [d]

/-- `ImageUnits.aux` with `aux` hidden and given a local alias, as a PIC
compile places it (`Emit.entryLabels`). -/
def aliasPiece (p : UnitPiece) : UnitPiece := { p with dirs := p.dirs.flatMap aliasDir }

def aliasedAux : CompiledUnit :=
  let ps := ImageUnits.aux.pieces.map aliasPiece
  { ImageUnits.aux with hidden := ["aux"], pieces := ps }

/-- Our strong definitions have the visibility our units give them:
default unless a unit makes the symbol hidden (`CompiledUnit.hidden`).
A weak definition (`tally`) is not compared; a hidden symbol with no
strong global definition in the image is refused (`hiddenUndefined`)
when its only entry is undefined, or weak; one defined by a local
symbol only is checked as a localised definition or refused, as the
cases below say (#245). -/
theorem visibility_checked : True := by
  run_tac expectEq (visProblems (auxVis 0) [ImageUnits.aux] (auxPlaced (auxVis 0))) []
  run_tac expectEq (visProblems (auxVis 2) [ImageUnits.aux] (auxPlaced (auxVis 2))) [.visibility "aux" 0 2]
  run_tac expectEq (visProblems (auxVis 3) [ImageUnits.aux] (auxPlaced (auxVis 3))) [.visibility "aux" 0 3]
  run_tac expectEq (visProblems (auxVis 1) [ImageUnits.aux] (auxPlaced (auxVis 1))) [.visibility "aux" 0 1]
  -- A weak definition of ours is not compared, whatever its visibility.
  run_tac (expectEq (visProblems ((auxVis 0).map fun s => if s.name == "tally" then { s with other := 2 } else s)
      [ImageUnits.aux] (auxPlaced (auxVis 0))) [])
  run_tac expectEq (visProblems (auxVis 2) [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 2))) []
  run_tac (expectEq (visProblems (auxVis 0) [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)))
    [.visibility "aux" 2 0])
  run_tac (expectEq (visProblems (auxVis 0) [{ ImageUnits.aux with hidden := ["gone"] }] (auxPlaced (auxVis 0)))
    [.hiddenUndefined "gone"])
  run_tac (expectEq (visProblems ({ symAt "gone" 0 with shndx := 0, other := 2 } :: auxVis 0)
      [{ ImageUnits.aux with hidden := ["gone"] }] (auxPlaced (auxVis 0))) [.hiddenUndefined "gone"])
  -- A hidden name whose definition in the image is weak (`WEAK HIDDEN`):
  -- refused. ELF would let a weak hidden definition satisfy the
  -- reference; the repository asks for a strong one, since the semantics
  -- has a C unit define the name (`C.Linked.WF.visDef`) and admits no weak
  -- attribute (`SymbolAttrs.visOnly`).
  run_tac (expectEq (visProblems ((auxVis 0).map fun s => if s.name == "tally" then { s with other := 2 } else s)
      [{ ImageUnits.aux with hidden := ["tally"] }] (auxPlaced (auxVis 0))) [.hiddenUndefined "tally"])
  -- A hidden definition the linker made local, as lld (LOCAL HIDDEN) and
  -- GNU ld in a PIE (LOCAL DEFAULT) do: in an executable, accepted when
  -- the reader keeps it as a localised definition (`localised`, compared
  -- at its address by `LinkCheck.symErrors`), refused when it does not
  -- (`hiddenLocalUnwitnessed`: a static image, a second local or a
  -- dynamic symbol of the name); in a shared object, refused for now
  -- (`hiddenLocalized`).
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2, other := 2 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"])) [])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"])) [])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2, other := 2 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0))) [.hiddenLocalUnwitnessed "aux" true])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2, other := 2 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)) false {} false)
      [.hiddenLocalUnwitnessed "aux" false])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)) true (Std.HashSet.ofList ["aux"]))
      [.hiddenLocalized "aux"])
  -- A localised candidate standing for a hidden definition with another
  -- ELF visibility, protected or internal (as lld gives one a foreign
  -- protected declaration merged into, round 3 of PR #677): refused.
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2, other := 3 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"]))
      [.visibility "aux" 2 3])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2, other := 1 } :: (auxVis 0).drop 1)
      [{ ImageUnits.aux with hidden := ["aux"] }] (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"]))
      [.visibility "aux" 2 1])
  -- Made hidden only by another unit's reference, and local: refused as
  -- such, localised or not.
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [ImageUnits.aux, { ImageUnits.aux with name := "ref", defs := [], hidden := ["aux"] }]
      (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"])) [.hiddenByReference "aux"])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [ImageUnits.aux, { ImageUnits.aux with name := "ref", defs := [], hidden := ["aux"] }]
      (auxPlaced (auxVis 0)) false {}) [.hiddenByReference "aux"])
  -- In a shared object the local-only refusal comes first, whatever made
  -- the name hidden.
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [ImageUnits.aux, { ImageUnits.aux with name := "ref", defs := [], hidden := ["aux"] }]
      (auxPlaced (auxVis 0)) true (Std.HashSet.ofList ["aux"])) [.hiddenLocalized "aux"])
  -- A default definition of ours the linker made local, kept by the
  -- reader as a localised definition (round 1 of PR #677: as when GNU ld
  -- localises a hidden main under --export-dynamic and the record says
  -- default): refused in an executable; in a shared object it is not
  -- compared (round 12 of PR #469); not localised, it is symErrors'.
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [ImageUnits.aux] (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"])) [.defaultLocalized "aux"])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [ImageUnits.aux] (auxPlaced (auxVis 0)) true (Std.HashSet.ofList ["aux"])) [])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2 } :: (auxVis 0).drop 1)
      [ImageUnits.aux] (auxPlaced (auxVis 0)) false {}) [])
  -- Hidden only by another unit's reference (round 8): `aux` defined
  -- default by `aux`, made hidden by a unit that only refers to it, and
  -- linked hidden, is refused; so is a hidden reference to a definition
  -- no unit of ours has (`ext`, global and hidden in the image: a foreign
  -- hidden definition does not satisfy the reference either).
  run_tac (expectEq (visProblems (auxVis 2) [ImageUnits.aux, { ImageUnits.aux with name := "ref", defs := [], hidden := ["aux"] }]
      (auxPlaced (auxVis 2))) [.hiddenByReference "aux"])
  run_tac (expectEq (visProblems ({ symAt "ext" 0x401100 with other := 2 } :: auxVis 0)
      [{ ImageUnits.aux with hidden := ["ext"] }] (auxPlaced (auxVis 0))) [.hiddenByReference "ext"])
  -- A hidden name GCC may call on its own (round 9 of PR #469): refused,
  -- whether one of our units defines it or not; a default one is not.
  run_tac (expectEq (visProblems ({ symAt "memset" 0x401100 with other := 2 } :: auxVis 0)
      [{ ImageUnits.aux with hidden := ["memset"] }] (auxPlaced (auxVis 0))) [.hiddenCallTarget "memset"])
  run_tac (expectEq (visProblems (auxVis 0) [{ ImageUnits.aux with hidden := ["__divti3"] }] (auxPlaced (auxVis 0)))
    [.hiddenCallTarget "__divti3"])
  -- Round 15: on a definition of ours named `memcpy`, default is
  -- accepted and hidden refused; a default `memcpy` of no unit of ours
  -- is not compared at all.
  run_tac (expectEq (visProblems (memVis 0) [memUnit] (memPlaced (memVis 0))) [])
  run_tac (expectEq (memPlaced (memVis 0)).length 1)
  run_tac (expectEq (visProblems (memVis 2) [{ memUnit with hidden := ["memcpy"] }] (memPlaced (memVis 2)))
    [.hiddenCallTarget "memcpy"])
  run_tac (expectEq (visProblems ({ symAt "memcpy" 0x401100 with other := 0 } :: auxVis 0)
      [ImageUnits.aux] (auxPlaced (auxVis 0))) [])
  run_tac (expectEq (libraryName "__aux", libraryName "memmove", libraryName "aux", libraryName "memsetx", libraryName "Memset")
    (true, true, false, false, false))
  -- Round 10: the frontend's builtin names, the unlocked stdio forms and
  -- the math variants.
  run_tac (expectEq (libraryName "memchr", libraryName "strdup", libraryName "fwrite_unlocked",
    libraryName "floorf", libraryName "sinl", libraryName "bcopy", libraryName "floorx") (true, true, true, true, true, true, false))
  -- The checkpoint ruling before round 11: every family of names.
  -- The C17 library (Annex B, Annex K), the math functions and their
  -- variants, the frontend's builtins, POSIX and glibc names, and C17
  -- 7.1.3p1's names reserved for every use (a leading __, or _ and an uppercase letter).
  run_tac (expectEq (libraryName "fopen", libraryName "qsort", libraryName "localtime",
    libraryName "mtx_lock", libraryName "memcpy_s", libraryName "fopen_s") (true, true, true, true, true, true))
  run_tac (expectEq (libraryName "nanl", libraryName "cerff", libraryName "ccosl", libraryName "sincosf")
    (true, true, true, true))
  run_tac (expectEq (libraryName "index", libraryName "posix_memalign", libraryName "putc_unlocked")
    (true, true, true))
  -- Round 11: the generic atomic functions (C17 7.17), Annex K's
  -- wide-character group (K.3.9), and GCC's puts_unlocked.
  run_tac (expectEq (libraryName "atomic_load", libraryName "atomic_fetch_add_explicit",
    libraryName "kill_dependency", libraryName "wcscpy_s", libraryName "vsnwprintf_s",
    libraryName "puts_unlocked") (true, true, true, true, true, true))
  -- C17 7.1.3p1's names reserved for every use: a leading __, or _ and
  -- an uppercase letter; _ and a lowercase letter is allowed (_lean_main,
  -- #243), and so are names matching the future directions (total, string).
  run_tac (expectEq (reservedName "__udivti3", reservedName "__x", reservedName "_GLOBAL_OFFSET_TABLE_",
    reservedName "_Exit", reservedName "_A") (true, true, true, true, true))
  run_tac (expectEq (reservedName "_lean_main", reservedName "_a", reservedName "_", reservedName "_9",
    reservedName "total", reservedName "string", reservedName "lean_x", reservedName "a__")
    (false, false, false, false, false, false, false, false))
  run_tac (expectEq (libraryName "_lean_main", libraryName "total", libraryName "string") (false, false, false))
  -- The library's names of _ and a lowercase letter are listed.
  run_tac (expectEq (libraryName "_exit", libraryName "_setjmp", libraryName "_longjmp", libraryName "_mcount")
    (true, true, true, true))
  -- Each family alone (no other family names these).
  run_tac (expectEq (libraryNames.contains "fopen", mathNames.contains "cerf",
    LeanCFrontend.Ast.libcBuiltinNames.contains "index", reservedName "fopen", reservedName "cerf",
    reservedName "index", reservedName "_exit") (true, true, true, false, false, false, false))
  -- A hidden function with a local alias (a PIC compile): checked as any
  -- other hidden definition, in a position-independent image or not.
  run_tac (expectEq (visProblems (auxVis 2) [aliasedAux] (auxPlaced (auxVis 2)) false) [])
  run_tac (expectEq (visProblems ({ symLocal "aux" 0x401020 with type := 2, other := 2 } :: (auxVis 0).drop 1)
      [aliasedAux] (auxPlaced (auxVis 0)) false (Std.HashSet.ofList ["aux"])) [])
  trivial

/-! ### Our pieces' alignment (PR 21's first review) -/

/-- `aux` with its `.data` piece needing a 16-byte alignment. -/
def auxAligned : CompiledUnit :=
  { ImageUnits.aux with pieces := ImageUnits.aux.pieces.map fun p => if p.kind == .data then { p with align := 16 } else p }

/-- A file with `placeSecs`'s sections, `aux` at `0x401020`, `aux_data`
at `dataAt` and the environment's return label at `0x401000`. -/
def alignFile (dataAt : Nat) : Elf.File :=
  { relocFile 1 with
    sections := placeSecs
    relocs := []
    symbols := [symAt envRetL 0x401000, symAt "aux" 0x401020, symLocal "aux_data" dataAt] }

def alignRaw : RawImage :=
  { sections := [{ name := ".text", addr := 0x401000, size := 0x100, exec := true },
      { name := ".data", addr := 0x403000, size := 0x200, write := true }], symbols := [] }

/-- The problems `model` finds (whether or not it builds a model). -/
def modelProblems (dataAt : Nat) : List Problem :=
  match model (alignFile dataAt) alignRaw [auxAligned] [] envRetL with
  | .ok (ps, _) => ps
  | .error ps => ps

def alignPlaced : List (Nat × Nat) :=
  placements [auxAligned] (auxPlaced [symAt "aux" 0x401020, symLocal "aux_data" 0x403018])

/-- The `.data` piece at `0x403010` is 16-aligned and passes; at
`0x403018` it is not, and `model` reports it (`alignErrors` of
`placements`); `aux`'s pieces of alignment 1 pass anywhere. -/
theorem model_piece_align : True := by
  run_tac expectEq ((modelProblems 0x403010).contains (.image (.misaligned 0x403010))) false
  run_tac expectEq ((modelProblems 0x403018).contains (.image (.misaligned 0x403018))) true
  run_tac expectEq alignPlaced [(1, 0x401020), (16, 0x403018)]
  trivial

/-- The checker's model (`modelFast`, as the driver runs it) of the image
of `alignFile` with `aux` at `a0`, of the unit `auxLabelled`, moved by
the load bias `β` (`Linked.rebase`): its link's table, and the address
its entry's label resolves to. -/
def modelVols (a0 : Nat) (β : Nat := 0) : Option (List (Label × VolAcc) × Option Int64) :=
  let f := alignFile 0x403010
  match modelFast { f with symbols := f.symbols.map fun s => if s.name == "aux" then { s with value := a0 } else s }
      alignRaw [auxLabelled] [] envRetL with
  | .ok (_, L) => let L := L.rebase β; some (L.vols, L.addr ".Lvaux_0_v0v0")
  | .error _ => none

/-- The table survives the whole model and a load bias, and its entry's
label follows the code where the image and the bias put it (seven bytes
after `aux`, at `0x401020` or `0x401040`; moved by a bias of
`0x200000`). -/
theorem model_vols : True := by
  run_tac expectEq (modelVols 0x401020) (some ([(".Lvaux_0_v0v0", ⟨false, 8⟩)], some (Int64.ofNat 0x401027)))
  run_tac expectEq (modelVols 0x401040) (some ([(".Lvaux_0_v0v0", ⟨false, 8⟩)], some (Int64.ofNat 0x401047)))
  run_tac expectEq (modelVols 0x401020 0x200000) (some ([(".Lvaux_0_v0v0", ⟨false, 8⟩)], some (Int64.ofNat 0x601027)))
  trivial

/-- `model` with `aux` of visibility `v` in the image and the units
`us`: `.ok` with the problems it reports beside the model it builds, or
`.error` with those that stop it. -/
def visModel (v : Nat) (us : List CompiledUnit) : Except (List Problem) (List Problem) :=
  let f := alignFile 0x403010
  match model { f with symbols := f.symbols.map fun s => if s.name == "aux" then { s with other := v } else s }
      alignRaw us [] envRetL with
  | .ok (ps, _) => .ok ps
  | .error ps => .error ps

def visModelProblems (v : Nat) (us : List CompiledUnit) : List Problem :=
  match visModel v us with
  | .ok ps | .error ps => ps

/-- The problem is about visibility (`visProblems`'). -/
def Problem.isVis : Problem → Bool
  | .visibility .. | .hiddenUndefined _ | .hiddenByReference _ | .hiddenCallTarget _ | .hiddenLocalized _ | .hiddenLocalUnwitnessed _ _ | .defaultLocalized _ => true
  | _ => false

/-- **`model` checks our symbols' visibility** (`visProblems`, #245): it
builds the model, with no visibility problem, when the image's
visibility is the units' (default; hidden); otherwise it reports the
mismatch. -/
theorem model_visibility : True := by
  run_tac expectEq ((visModel 0 [auxAligned]).toOption.map (·.filter Problem.isVis)) (some [])
  run_tac expectEq ((visModel 2 [{ auxAligned with hidden := ["aux"] }]).toOption.map (·.filter Problem.isVis)) (some [])
  run_tac expectEq ((visModelProblems 2 [auxAligned]).filter Problem.isVis) [.visibility "aux" 0 2]
  run_tac expectEq ((visModelProblems 0 [{ auxAligned with hidden := ["aux"] }]).filter Problem.isVis) [.visibility "aux" 2 0]
  trivial

/-! ### The model's link order (PR 21's eighth review) -/

/-- **The model links in `Main.LinkedFrom`'s order**: a successful
`model` is the link of a list of our components followed by a list of
foreign ones (`link (ours ++ foreign) envRet = .ok L`, every component
of `foreign` foreign), the shape of `LinkedFrom`'s last clause. `Link.link`
keeps the order of first occurrences in `L.symbols`, so linking the
foreign component first gives another `Linked`. -/
theorem model_linkedFrom_order {f : Elf.File} {R : RawImage} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {ps : List Problem} {L : Linked}
    (h : model f R units foreign envRet = .ok (ps, L)) :
    ∃ ours fcs, units.mapM (place f.sections f.definedSymbols) = .ok ours ∧
      (∀ c ∈ fcs, Component.foreign c = true) ∧ link (ours ++ fcs) envRet = .ok L := by
  obtain ⟨ours, fc, hu, hf, hl⟩ := model_link h
  exact ⟨ours, [fc], hu, by simpa using hf, hl⟩

/-- `alignRaw` with a foreign function `fstart` in its `.text`. -/
def orderRaw : RawImage :=
  { alignRaw with symbols := [{ name := "fstart", value := 0x401004, size := 4, func := true, obj := false }] }

/-- The symbols of the model of `alignFile` with `orderRaw`'s foreign
`fstart`: ours (`aux`, `tally`) first, then the foreign one, as in the link of
our units followed by the foreign components. -/
def orderSymbols : Option (List Label) :=
  match model (alignFile 0x403010) orderRaw [auxAligned] [] envRetL with
  | .ok (_, L) => some (L.symbols.map (·.name))
  | .error _ => none

theorem model_link_order : True := by
  run_tac expectEq orderSymbols (some ["aux", "tally", "fstart"])
  trivial

/-! ### A foreign localised definition binds no reference of ours (#245) -/

/-- A file where `roMain`'s `main` is at `0x401000`, the environment's
return label at `0x401010`, and `y` a foreign `.data` symbol at
`0x403000` of binding `bind`: a file-scope `static` of a foreign object
when local (`STB_LOCAL`), a foreign definition when global. -/
def yFile (bind : Nat) : Elf.File :=
  let interp : Elf.Segment :=
    { index := 0, type := Elf.PT_INTERP, flags := 4, offset := 0, vaddr := 0, filesz := 0, memsz := 0, align := 1 }
  { relocFile 1 with
    sections := placeSecs
    segments := [interp]
    relocs := []
    symbols := [{ symAt "main" 0x401000 with size := 8 }, symAt envRetL 0x401010,
      { symAt "y" 0x403000 with bind, type := 1, size := 4 }] }

/-- `yFile`'s loader view, as the reader gives it (`Elf.File.rawSymbols`:
a dynamically linked file, so a local `y` of a name no other symbol has
is kept as a localised definition). -/
def yRaw (bind : Nat) : RawImage :=
  { alignRaw with symbols := ((yFile bind).rawSymbols).toOption.getD [] }

/-- Whether `model` links `roMain` against `yFile bind`, and with which
problems when it does not. -/
def yModel (bind : Nat) : Except (List Problem) Unit :=
  match model (yFile bind) (yRaw bind) [ImageUnits.roMain] [] envRetL with
  | .ok _ => .ok ()
  | .error ps => .error ps

def yLinks (bind : Nat) : Bool := (yModel bind).toOption.isSome

/-- The local case's refusal is the reference's: `y` has no definition. -/
def yUndefined : Bool :=
  match yModel 0 with
  | .error ps => ps.any fun p => match p with
    | .link (.undefinedRef _ "y") => true
    | _ => false
  | .ok _ => false

/-- **A reference of ours never binds to a foreign localised definition**:
`roMain` reads the declared `y`; with the image's only `y` a foreign
local symbol (a file-scope `static` with a unique name, which the reader
keeps as a localised definition in a dynamically linked file), the model
has no definition for `y` and does not link; with a global foreign `y`
it links. -/
theorem foreign_localised_unbound : True := by
  run_tac expectEq ((yRaw 0).symbols.any (·.name == "y")) true
  run_tac expectEq (yLinks 0, yLinks 1, yUndefined) (false, true, true)
  trivial

/-! ### A contract makes only an `STT_NOTYPE` label a function (#1068) -/

/-- `alignFile 0x403010` with a foreign global `f` of ELF type `t`, 4
bytes at `0x401080`: in `.text`, an executable section, apart from our
pieces. -/
def kindFile (t : Nat) : Elf.File :=
  let f := alignFile 0x403010
  { f with symbols := f.symbols ++ [{ symAt "f" 0x401080 with index := 4, size := 4, type := t }] }

/-- `kindFile t`'s symbols as the reader gives them (`Elf.File.rawSymbols`),
in `alignRaw`'s synthetic section view. -/
def kindRaw (t : Nat) : RawImage :=
  { alignRaw with symbols := ((kindFile t).rawSymbols).toOption.getD [] }

/-- With a contract for `int f(void)` (arity 0), or with none when
`contract` is false: whether `model` refuses `f` as no foreign function
(`Problem.foreignMissing`), and the kind (`SymDef.func`) of the model's
`f` when it builds one. -/
def kindModel (t : Nat) (contract : Bool := true) : Bool × Option Bool :=
  let missing (ps : List Problem) := ps.any (· == .foreignMissing "f")
  let foreign : List ForeignFn := if contract then [{ name := "f", arity := 0 }] else []
  match model (kindFile t) (kindRaw t) [auxAligned] foreign envRetL with
  | .ok (ps, L) => (missing ps, (L.symbols.find? (·.name == "f")).map (·.func))
  | .error ps => (missing ps, none)

/-- **Only a label of no type is made a function by its contract**
(#1068): with the placement (executable `.text`) and the contract
fixed, an `STT_NOTYPE` `f` is modelled as a function, as before, while an
`STT_OBJECT` `f`, an `STT_COMMON` one (a synthetic final-image row: the
ELF gABI's *Symbol Table* has an allocated common keep the type
`STT_COMMON`, which the reader classifies as an object) and one of
another type the reader keeps (13, processor-specific) are not, and
their contract is refused; an `STT_FUNC` `f` is a function. Without the
contract, an `STT_NOTYPE` `f` is no function. -/
theorem contract_kind_by_type : True := by
  run_tac expectEq (kindModel Elf.STT_NOTYPE) (false, some true)
  run_tac expectEq (kindModel Elf.STT_FUNC) (false, some true)
  run_tac expectEq (kindModel Elf.STT_OBJECT) (true, some false)
  run_tac expectEq (kindModel Elf.STT_COMMON) (true, some false)
  run_tac expectEq (kindModel 13) (true, some false)
  run_tac expectEq (kindModel Elf.STT_NOTYPE (contract := false)) (false, some false)
  trivial

/-- `kindRaw t` with bytes in its `.text` (`ret`s), so that an address
in it is in an executable section's bytes (`RawImage.codeByte`). -/
def kindRawCode (t : Nat) : RawImage :=
  { kindRaw t with sections := (kindRaw t).sections.map fun s =>
      if s.exec then { s with bytes := ⟨(List.replicate s.size (0xc3 : UInt8)).toArray⟩ } else s }

/-- With the contract for `f`: the model's problems, whether `f` is an
external of the model, and the boundary's problems
(`boundaryProblems`) over `kindRawCode t`. -/
def kindBoundary (t : Nat) : Option (List Problem × Bool × List Problem) :=
  match model (kindFile t) (kindRawCode t) [auxAligned] [{ name := "f", arity := 0 }] envRetL with
  | .ok (ps, L) => some (ps, L.externs.any (·.1 == "f"), boundaryProblems L (kindRawCode t))
  | .error _ => none

/-- `alignFile 0x403010` with `f` (type `t`, 4 bytes at `0x401080`) in
its dynamic symbol table alone. -/
def kindDynFile (t : Nat) : Elf.File :=
  { alignFile 0x403010 with
    dynsyms := [{ index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
      { index := 1, name := "f", value := 0x401080, size := 4, bind := 1, type := t, shndx := 1 }] }

/-- `kindModel` with `f` from `kindDynFile t`'s dynamic symbol table. -/
def kindDynModel (t : Nat) : Bool × Option Bool :=
  let missing (ps : List Problem) := ps.any (· == .foreignMissing "f")
  let R : RawImage := { alignRaw with symbols := ((kindDynFile t).rawSymbols).toOption.getD [] }
  match model (kindDynFile t) R [auxAligned] [{ name := "f", arity := 0 }] envRetL with
  | .ok (ps, L) => (missing ps, (L.symbols.find? (·.name == "f")).map (·.func))
  | .error ps => (missing ps, none)

/-- A shared object (`ET_DYN`, no program interpreter) with
`alignFile 0x403010`'s symbols and a local `STT_COMMON` `f` (4 bytes at
`0x401080`, in `.text`), which the reader keeps as a localised
definition, an object. -/
def kindLocalFile : Elf.File :=
  let g := alignFile 0x403010
  let h : Elf.Header := { g.header with type := 3 }
  let lf : Elf.Symbol := { symAt "f" 0x401080 with index := 4, bind := 0, size := 4, type := Elf.STT_COMMON }
  { g with header := h, symbols := lf :: g.symbols }

/-- `kindModel` for `kindLocalFile`'s localised common `f`. -/
def kindLocalModel : Bool × Option Bool :=
  let missing (ps : List Problem) := ps.any (· == .foreignMissing "f")
  let R : RawImage := { alignRaw with symbols := (kindLocalFile.rawSymbols).toOption.getD [] }
  match model kindLocalFile R [auxAligned] [{ name := "f", arity := 0 }] envRetL with
  | .ok (ps, L) => (missing ps, (L.symbols.find? (·.name == "f")).map (·.func))
  | .error ps => (missing ps, none)

/-- **The kind rule on the other paths** (#1068): with code bytes at `f`,
an `STT_NOTYPE` or `STT_FUNC` `f` with its contract is a model external
the boundary accepts, with no model problem; an `f` the dynamic symbol
table alone defines is a function for `STT_NOTYPE` and stays an object,
its contract refused, for `STT_COMMON` and type 13; a shared object's
localised `STT_COMMON` `f` is in the model as an object, its contract
refused. -/
theorem contract_kind_paths : True := by
  run_tac expectEq (kindBoundary Elf.STT_NOTYPE) (some ([], true, []))
  run_tac expectEq (kindBoundary Elf.STT_FUNC) (some ([], true, []))
  run_tac expectEq ((kindDynFile 0).rawSymbols.toOption.map (·.any (·.name == "f"))) (some true)
  run_tac expectEq (kindDynModel Elf.STT_NOTYPE) (false, some true)
  run_tac expectEq (kindDynModel Elf.STT_COMMON) (true, some false)
  run_tac expectEq (kindDynModel 13) (true, some false)
  run_tac (expectEq (kindLocalFile.rawSymbols.toOption.map (·.find? (·.name == "f")))
    (some (some { name := "f", value := 0x401080, size := 4, func := false, obj := true })))
  run_tac expectEq kindLocalModel (true, some false)
  trivial

/-! ### RELRO in the model (docs/design/CODE-MODELS.md, D5) -/

/-- `alignFile 0x403010` with, by default, a program interpreter and a
`PT_GNU_RELRO` of `sz` bytes (one page by default) at `relro`. -/
def relroFile (relro : Nat) (sz : Nat := 0x1000) (interp : Bool := true) (hdr : Bool := true) : Elf.File :=
  { alignFile 0x403010 with
    segments := (if interp then [{ index := 0, type := Elf.PT_INTERP, flags := 4, offset := 0, vaddr := 0x400000, filesz := 28, memsz := 28, align := 1 }] else []) ++
      (if hdr then [{ index := 1, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0, vaddr := relro, filesz := sz, memsz := sz, align := 1 }] else []) }

/-- The model's problems about RELRO, its `Linked.relro`, and its image's
read-only ranges. -/
def relroModel (relro : Nat) (u : CompiledUnit := auxAligned) (R : RawImage := alignRaw) (sz : Nat := 0x1000)
    (interp : Bool := true) (hdr : Bool := true) :
    List Problem × List (Nat × Nat) × List (Nat × Nat) :=
  match model (relroFile relro sz interp hdr) R [u] [] envRetL with
  | .ok (ps, L) => (ps.filter (match · with | .relroDropped .. => true | _ => false), L.relro,
      (L.toImage LinkTests.st).readOnly)
  | .error ps => (ps, [], [])

/-- `alignRaw` with a foreign object `y` whose symbol records 4 bytes at
`0x403100`, in the foreign part of `.data`. -/
def relroRawY : RawImage :=
  { alignRaw with symbols := [{ name := "y", value := 0x403100, size := 4, func := false, obj := true }] }

/-- `auxAligned` modifying `y` as a declaration of `0x1000` bytes, which
reaches the page `0x404000`. -/
def auxWritesY : CompiledUnit := { auxAligned with writable := [("y", 0x1000)] }

/-- **The file's RELRO reaches the image** (`modelWith`): a page apart
from our pieces is in the model's `Linked.relro` and read-only in its
image; a page over our `.data` is dropped by the link and refused
(`Problem.relroDropped`). So is a page no piece of ours meets but that
our declaration of a foreign object reaches, though the file's symbol
for it ends before the page; `dynamicProblems` reads the symbol's size,
so its object-overlap check does not refuse it (this fixture maps no
page, so it does report the page unmapped: for the model as the sole
refusal see `model_relro_only`); with no such declaration the page is
kept. -/
theorem model_relro : True := by
  run_tac expectEq (relroModel 0x405000) ([], [(0x405000, 0x406000)], [(0x405000, 0x406000)])
  run_tac expectEq (relroModel 0x403000) ([.relroDropped 0x403000 0x404000], [], [])
  run_tac expectEq (relroModel 0x404000 auxWritesY relroRawY) ([.relroDropped 0x404000 0x405000], [], [])
  run_tac expectEq ((relroModel 0x404000 auxAligned relroRawY).2.1) [(0x404000, 0x405000)]
  -- A header inside one page rounds to an empty range: nothing to keep,
  -- nothing dropped.
  run_tac expectEq (relroModel 0x406008 (sz := 0x10)) ([], [], [])
  -- A static `ET_EXEC` (no `PT_INTERP`): its header is inert, so the same
  -- eligible page reaches neither `Linked.relro` nor `readOnly`; and a
  -- dynamically linked file with no header has no range.
  run_tac expectEq (relroModel 0x405000 (interp := false)) ([], [], [])
  run_tac expectEq (relroModel 0x405000 (hdr := false)) ([], [], [])
  run_tac expectEq (dynamicProblems (relroFile 0x404000) (match model (relroFile 0x404000) relroRawY [auxWritesY] [] envRetL with
    | .ok (_, L) => L | .error _ => LinkTests.fixtureL) |>.any (match · with | .relro .. => true | _ => false)) false
  trivial

/-- `relroFile relro` with an executable, read-only loadable segment
mapping `.text`'s page and a writable one mapping `[0x403000, 0x406000)`. -/
def relroMappedFile (relro : Nat) : Elf.File :=
  { relroFile relro with
    segments := (relroFile relro).segments ++
      [{ index := 2, type := Elf.PT_LOAD, flags := 5, offset := 0x1000, vaddr := 0x401000, filesz := 0x1000, memsz := 0x1000, align := 0x1000 },
        { index := 3, type := Elf.PT_LOAD, flags := 6, offset := 0x3000, vaddr := 0x403000, filesz := 0x3000, memsz := 0x3000, align := 0x1000 }] }

/-- The problems of `modelFast` (the model `checkFile` builds) of
`relroMappedFile 0x404000` with `auxWritesY`, and the file's segment
checks (`segmentProblems`, `roSegmentProblems`), `relroMapProblems` and
`dynamicProblems` against that model; `none` if `modelFast` builds no
model. -/
def relroMappedProblems : Option (List Problem × List Problem) :=
  let f := relroMappedFile 0x404000
  match modelFast f relroRawY [auxWritesY] [] envRetL with
  | .ok (ps, L) => some (ps, segmentProblems f L ++ roSegmentProblems f L ++ relroMapProblems f ++ dynamicProblems f L)
  | .error _ => none

/-- **A dropped range is refused when the RELRO, segment and dynamic
checks pass**: with its RELRO page mapped by a writable segment and
`.text` by an executable one, the file passes the segment checks,
`relroMapProblems` and `dynamicProblems`, and the only problem of the
model `checkFile` builds (`modelFast`) is `relroDropped`, for the page
our declaration of `y` reaches beyond `y`'s symbol. The fixture is no
complete file (no `PT_DYNAMIC`: `Elf.File.toRawImage` would refuse it);
`checkFile_model` carries the model's problems into `checkFile` for a
file that it reads. -/
theorem model_relro_only : True := by
  run_tac expectEq relroMappedProblems (some ([.relroDropped 0x404000 0x405000], []))
  trivial

/-- `checkFile` reports every problem of the model it builds. -/
theorem checkFile_model {b : ByteArray} {listing : String} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {start : Option Label} {iface : Option Open.Iface} {f : Elf.File} {R : RawImage}
    {ps : List Problem} {L : Linked} (hf : Elf.parse b = .ok f) (hR : f.toRawImage = .ok R)
    (hm : modelFast f R units foreign envRet = .ok (ps, L)) {p : Problem} (hp : p ∈ ps) :
    p ∈ checkFile b listing units foreign envRet start iface := by
  simp only [checkFile, hf, hR, bind, Except.bind, Except.map, hm]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hp)))))))))

/-- The link of `LinkTests.unitA` and `LinkTests.libcD` (a RELRO range
`[0x403800, 0x403c00)` over a foreign-only piece) moved by the PIE bias
`0x10000` (`Linked.rebase`). -/
def relroRebased : Linked :=
  match link [unitA, libcD] envRetL with
  | .ok L => L.rebase 0x10000
  | .error _ => LinkTests.fixtureL

theorem relroRebased_readOnly :
    (relroRebased.toImage st).readOnly = [(0x412000, 0x412003), (0x413800, 0x413c00)] := by
  decide +kernel

/-- The link of `LinkTests.unitA` and `LinkTests.libc` carrying the
`PT_GNU_RELRO` page of `relroFile 0x405000` (`relroRanges`, a header of
one page), moved by the PIE bias `0x10000`. -/
def relroPageL : Linked :=
  match link [unitA, { libc with relro := relroRanges (relroFile 0x405000) }] envRetL with
  | .ok L => L.rebase 0x10000
  | .error _ => LinkTests.fixtureL

theorem relroPageL_readOnly :
    (relroPageL.toImage st).readOnly = [(0x412000, 0x412003), (0x415000, 0x416000)] := by
  decide +kernel

/-- **A rebased RELRO page, at page granularity** (`Open.Ops.alloc`,
`X64.Image.perms`): at the bias `0x10000` the protected page is
`[0x415000, 0x416000)`; over mapped bytes, an allocation starting below
it and crossing into it is no listed operation, one starting at its
exclusive end is, its first byte may be read, write permission is
refused there and granted at the byte at its exclusive end. A listed
environment write to its first byte is not refused (`Open.Ops.write`, unlike
a store of our code), and an announcement of no bytes at the page's
base spans no protected byte. -/
theorem relro_page_alloc (F : Open.Iface) (m : DataMem) (h : Open.Heap)
    (hm : ∀ x, 0x414ffc ≤ x → x < 0x416004 → (X64.byte m x).isSome) :
    (∀ m' h', ¬ Open.Ops (Open.image relroPageL st F) m h [.alloc 0x414ffc 8] m' h') ∧
      Open.Ops (Open.image relroPageL st F) m h [.alloc 0x416000 4] m ((0x416000, 0x416004) :: h) ∧
      ((relroPageL.toImage st).perms m).read ⟨⟨0x415000, by decide⟩, ⟨0x415001, by decide⟩⟩ ∧
      ¬ ((relroPageL.toImage st).perms m).write ⟨⟨0x415000, by decide⟩, ⟨0x415001, by decide⟩⟩ ∧
      ((relroPageL.toImage st).perms m).write ⟨⟨0x416000, by decide⟩, ⟨0x416001, by decide⟩⟩ ∧
      Open.Ops (Open.image relroPageL st F) m h [.write 0x415000 7]
        (m.insert (BitVec.ofNat 64 0x415000) (UInt8.ofBitVec 7)) h ∧
      Open.Ops (Open.image relroPageL st F) m h [.alloc 0x415000 0] m ((0x415000, 0x415000) :: h) := by
  have hro : (Open.image relroPageL st F).base.readOnly = [(0x412000, 0x412003), (0x415000, 0x416000)] :=
    relroPageL_readOnly
  refine ⟨fun m' h' hs => ?_, .alloc (fun x h1 h2 => ⟨hm x (by omega) (by omega), ?_⟩) .nil,
    fun a h1 h2 => hm a (by simp at h1; omega) (by simp at h2; omega), fun hw => ?_,
    ⟨fun a h1 h2 => hm a (by simp at h1; omega) (by simp at h2; omega), fun a h1 h2 ⟨r, hr, r1, r2⟩ => ?_⟩,
    .write (hm 0x415000 (by omega) (by omega)) .nil, .alloc (fun x h1 h2 => by omega) .nil⟩
  · cases hs with
    | alloc hw _ =>
      exact (hw 0x415000 (by omega) (by omega)).2 ⟨(0x415000, 0x416000), by rw [hro]; simp, by decide, by decide⟩
  · rintro ⟨r, hr, h1, h2⟩
    rw [hro] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp at h1 h2 <;> omega
  · exact hw.2 0x415000 (Nat.le_refl _) (by decide)
      ⟨(0x415000, 0x416000), by rw [relroPageL_readOnly]; simp, by decide, by decide⟩
  · rw [relroPageL_readOnly] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp at h1 h2
    rcases hr with rfl | rfl <;> simp at r1 r2 <;> omega

/-- **Between the hull and the RELRO page** (`Open.Ops.alloc`), in
`relroPageL` at the bias `0x10000`: an allocation over mapped bytes
wholly in the gap `[0x412003, 0x415000)` is a step; one reaching from
below into the `.rodata` hull is not. -/
theorem relro_gap_alloc (F : Open.Iface) (m : DataMem) (h : Open.Heap)
    (hm : ∀ x, 0x411ffc ≤ x → x < 0x415000 → (X64.byte m x).isSome) :
    Open.Ops (Open.image relroPageL st F) m h [.alloc 0x413000 0x100] m ((0x413000, 0x413100) :: h) ∧
      (∀ m' h', ¬ Open.Ops (Open.image relroPageL st F) m h [.alloc 0x411ffe 4] m' h') := by
  have hro : (Open.image relroPageL st F).base.readOnly = [(0x412000, 0x412003), (0x415000, 0x416000)] :=
    relroPageL_readOnly
  refine ⟨.alloc (fun x h1 h2 => ⟨hm x (by omega) (by omega), ?_⟩) .nil, fun m' h' hs => ?_⟩
  · rintro ⟨r, hr, h1, h2⟩
    rw [hro] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp at h1 h2 <;> omega
  · cases hs with
    | alloc hw _ =>
      exact (hw 0x412000 (by omega) (by omega)).2 ⟨(0x412000, 0x412003), by rw [hro]; simp, by decide, by decide⟩

/-- **The environment allocates in no rebased RELRO range**
(`Open.Ops.alloc`), on a synthetic byte range (`libcD`'s
`[0x403800, 0x403c00)`, no range a loader protects: for page
granularity see `relro_page_alloc`): at the bias `0x10000`, an
allocation over mapped bytes touching the moved range's last bytes is no
listed operation, while one starting at its exclusive end is. -/
theorem relro_rebased_alloc (F : Open.Iface) (m : DataMem) (h : Open.Heap)
    (hm : ∀ x, 0x413bfc ≤ x → x < 0x413c04 → (X64.byte m x).isSome) :
    (∀ m' h', ¬ Open.Ops (Open.image relroRebased st F) m h [.alloc 0x413bfc 4] m' h') ∧
      Open.Ops (Open.image relroRebased st F) m h [.alloc 0x413c00 4] m ((0x413c00, 0x413c04) :: h) := by
  have hro : (Open.image relroRebased st F).base.readOnly = [(0x412000, 0x412003), (0x413800, 0x413c00)] :=
    relroRebased_readOnly
  refine ⟨fun m' h' hs => ?_, .alloc (fun x h1 h2 => ⟨hm x (by omega) (by omega), ?_⟩) .nil⟩
  · cases hs with
    | alloc hw _ =>
      exact (hw 0x413bfc (by omega) (by omega)).2 ⟨(0x413800, 0x413c00), by rw [hro]; simp, by decide, by decide⟩
  · rintro ⟨r, hr, h1, h2⟩
    rw [hro] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp at h1 h2 <;> omega

/-! ### The foreign definitions of our declarations (PR 21's second review) -/

/-- The fixture's library with a foreign object `y` of `size` bytes at
offset `off` of a foreign `.data` piece of 8 bytes at `0x403100`. -/
def libcY (size off : Nat) : Component :=
  { libc with
    pieces := libc.pieces ++ [opaquePiece .data 0x403100 8 [("y", off)]]
    defs := libc.defs ++ [{ name := "y", func := false, size }] }

def yL (size off : Nat) : Linked := match link [unitA, libcY size off] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- Our units declare `int y` without defining it: four bytes, aligned to 4. -/
def yIface : Open.Iface := { extNames := [], objs := [("y", 4, 4)], objAligns := [], vols := [] }

/-- A four-byte `y` at `0x403100` fits; a one-byte one is smaller than
the declaration (`Open.objsFit`), and one at `0x405001` is misaligned
(`Open.declsFit`). -/
theorem iface_fit_checked : True := by
  run_tac expectEq (ifaceProblems (yL 4 0) yIface) []
  run_tac expectEq (ifaceProblems (yL 1 0) yIface) [.objsFit ["y"]]
  run_tac expectEq (ifaceProblems (yL 4 1) yIface) [.declsFit ["y"] [] []]
  trivial

/-- **A refusal by `Open.declsFit` (f) names its labels** (the split-tail
fixtures of `OpenTests`, tail `[0x2010, 0x2018)`): `x`, whose recorded
size of 24 reaches into the tail though its source extent ends at it;
`y`, whose source extent starts at the tail (and whose recorded size
of 0 also fails `Open.objsFit`); a size-free `x` before
the tail's end. The control: `x` ending exactly at the tail start gives
no problem. -/
theorem iface_tail_named : True := by
  run_tac expectEq (ifaceProblems { OpenTests.tailL 16 with symbols := (OpenTests.tailL 16).symbols.map fun d =>
      if d.name == "x" then { d with size := 24 } else d } (OpenTests.declsF [("x", 16, 8)])) [.declsFit ["x"] [] []]
  run_tac expectEq (ifaceProblems (OpenTests.tailL 0) (OpenTests.declsF [("y", 4, 4)])) [.objsFit ["y"], .declsFit ["y"] [] []]
  run_tac expectEq (ifaceProblems (OpenTests.tailL 16) { OpenTests.declsF [] with objAligns := [("x", 4)] }) [.declsFit ["x"] [] []]
  run_tac expectEq (ifaceProblems (OpenTests.tailL 16) (OpenTests.declsF [("x", 16, 8)])) []
  -- A zero-size declared `y` at the tail's start: its source extent and
  -- recorded range are empty, so (f) holds and nothing is named.
  run_tac expectEq (ifaceProblems (OpenTests.tailL 0) (OpenTests.declsF [("x", 16, 8), ("y", 0, 4)])) []
  -- A zero-size declared `y` strictly inside the tail, at `0x2014`: its
  -- empty extent and recorded range fail both endpoint comparisons.
  run_tac expectEq (ifaceProblems (OpenTests.tailAt 0 0x14) (OpenTests.declsF [("y", 0, 4)])) [.declsFit ["y"] [] []]
  trivial

/-- The rule text of a refusal by (f) (code rounds 2 and 3 of #1076):
the endpoint rule for a declared extent or recorded range, and the
placement rule for a label with an alignment and no sized entry. -/
def tailRule : String :=
  "or, when the link has a split common tail [s, e) (the foreign suffix of a common allocation), meeting it: " ++
    "a declared extent or recorded symbol range [lo, hi) with neither hi <= s nor e <= lo, or a declaration whose " ++
    "label has an alignment and no sized entry that has no address or an address below e, as such a label must be " ++
    "placed at or past the end of every split common tail;"

/-- The whole rendered refusal of the size-free `x` before the tail. -/
def tailRenderedX : List String :=
  ["Open.declsFit: the foreign definitions of our units' declarations are not where they say (objects [x]: " ++
    "misaligned, outside one foreign data piece, not an object, or overlapping; " ++ tailRule ++
    " functions []: with no address, outside a foreign .text piece that labels them, or not a function symbol; " ++
    "labels our pieces mention with no address: [])"]

/-- The size-free `x` of the rendered test. -/
def tailFreeX : Open.Iface := { OpenTests.declsF [] with objAligns := [("x", 4)] }

def renderProblems (ps : List Problem) : List String := ps.map toString

/-- Exactly one problem is rendered, and it names the objects `[lbl]`
and states the rule of (f). -/
def renderedOne (ps : List Problem) (lbl : String) : Bool :=
  match renderProblems ps with
  | [t] => (t.splitOn tailRule).length == 2 && (t.splitOn s!"(objects [{lbl}]:").length == 2
  | _ => false

/-- The tail fixture with `x`'s recorded size raised to 24. -/
def tailL24 : Linked := { OpenTests.tailL 16 with symbols := (OpenTests.tailL 16).symbols.map fun d =>
  if d.name == "x" then { d with size := 24 } else d }

/-- **The rendered refusal of (f) states its rules**, one refusal per
fixture: `x` with recorded size 24, whose recorded range reaches into
the tail though its source extent ends at it; the zero-size `y`
strictly inside the tail, at `0x2014`; and the size-free `x` at
`0x2000`, whose recorded range `[0x2000, 0x2010)` ends where the tail
starts but whose address is before the tail's end. The last is also
checked word for word. -/
theorem iface_tail_rendered : True := by
  run_tac expectEq (renderedOne (ifaceProblems tailL24 (OpenTests.declsF [("x", 16, 8)])) "x") true
  run_tac expectEq (renderedOne (ifaceProblems (OpenTests.tailAt 0 0x14) (OpenTests.declsF [("y", 0, 4)])) "y") true
  run_tac expectEq (renderedOne (ifaceProblems (OpenTests.tailL 16) tailFreeX) "x") true
  run_tac expectEq (renderProblems (ifaceProblems (OpenTests.tailL 16) tailFreeX)) tailRenderedX
  trivial

/-- **The same-label exception while the refusal is assembled**
(`tailBad`'s guard that a label with a sized entry is judged by its
ranges, not by the size-free placement rule): `x` before the tail has
both a valid sized row `("x", 16, 8)` and an alignment row `("x", 4)`,
and `y`, whose source extent `[0x2010, 0x2014)` starts in the tail,
fails on its own. The refusal names `y` only. -/
theorem iface_tail_sized_label_unnamed : True := by
  run_tac expectEq (ifaceProblems (OpenTests.tailL 16)
    { OpenTests.declsF [("x", 16, 8), ("y", 4, 4)] with objAligns := [("x", 4)] }) [.declsFit ["y"] [] []]
  run_tac expectEq (renderedOne (ifaceProblems (OpenTests.tailL 16)
    { OpenTests.declsF [("x", 16, 8), ("y", 4, 4)] with objAligns := [("x", 4)] }) "y") true
  trivial

/-- The zero-size case agrees with the decision. -/
theorem iface_tail_zero_size : Open.declsFit (OpenTests.tailL 0) (OpenTests.declsF [("x", 16, 8), ("y", 0, 4)]) = true := by
  decide +kernel

/-- The link of `LinkTests.common_foreign_only`: only foreign code
requests the common `x`, 8 bytes aligned to 8, at the base `0x405000`. -/
def commonOnlyL : Linked :=
  match linkWith [("x", 0x405000)]
      [LinkTests.Commons.ourC [] ["x"], libc, LinkTests.Commons.fc [LinkTests.Commons.comm "x" 8 8]] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- Our units declare `int x[2]` without defining it: eight bytes, aligned to 4. -/
def xIface : Open.Iface := { extNames := [], objs := [("x", 8, 4)], objAligns := [], vols := [] }

/-- **Clause (f)'s acceptance control on a foreign-only common**: the
successful link has no split tail, and a sized declaration of the common
fits (`Open.objsFit`, `Open.declsFit`), with no problem named. -/
theorem common_foreign_only_fits :
    commonOnlyL.commonTails = [] ∧ Open.addrNat commonOnlyL "x" = some 0x405000 ∧
      Open.objsFit commonOnlyL xIface = true ∧ Open.declsFit commonOnlyL xIface = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem common_foreign_only_problems : True := by
  run_tac expectEq (ifaceProblems commonOnlyL xIface) []
  trivial

/-! ### Declared foreign functions and the labels our pieces mention
(`Open.declsFit` (c) and (e); decision 50, C2c) -/

/-- Our units declare `helper` a function (the fixture's unit calls it). -/
def helperIface : Open.Iface := { extNames := ["helper"], objs := [], objAligns := [], vols := [] }

/-- The fixture's library with `helper` defined in its `.text` but not
marked a function (`SymDef.func = false`, so no external either). -/
def libcObj : Component := { libc with defs := [{ name := "helper", size := 8, func := false }, { name := envRetL }] }

def objL : Linked := match link [unitA, libcObj] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- The fixture's library with `helper` at the end of its first `.text`
piece, which is where a second foreign `.text` piece starts: `helper`'s
address is inside the second piece, which does not label it. -/
def libcEnd : Component :=
  { libc with pieces := [opaquePiece .text 0x401010 8 [(envRetL, 0), ("helper", 8)], opaquePiece .text 0x401018 8 []] }

def endL : Linked := match link [unitA, libcEnd] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- Our units declare and use `ghost`, which the link gives no address
(dead code alone names it). -/
def ghostIface : Open.Iface := { extNames := ["ghost"], objs := [], objAligns := [], vols := [] }

def callNowhere : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.label "nowhere") .after_current_instruction)) false) false

/-- The fixture's program with a call of `nowhere`, which nothing
defines, appended to our `.text` piece (no link produces it: `link`
refuses the reference, `LinkError.undefinedRef`). -/
def nowhereL : Linked :=
  { fixtureL with pieces := fixtureL.pieces.map fun p =>
      if !p.foreign && p.kind == .text then { p with dirs := p.dirs ++ [⟨.instr callNowhere, 5⟩] } else p }

/-- The fixture's program with a data word holding the address of
`nowhere`, which nothing defines, appended to our `.data` piece. -/
def wordNowhereL : Linked :=
  { fixtureL with pieces := fixtureL.pieces.map fun p =>
      if !p.foreign && p.kind == .data then { p with dirs := p.dirs ++ [⟨.word 8 (.label "nowhere"), 8⟩] } else p }

/-- A data word's label is a mention (Codex's second review of PR #558):
with no address it is refused and named (`declsFit` (e)), by the map's
addresses too. -/
theorem declsFit_word_checked : True := by
  run_tac expectEq (wordNowhereL.pieces.length) fixtureL.pieces.length
  run_tac expectEq (Open.declsFit wordNowhereL helperIface) false
  run_tac expectEq (ifaceProblems wordNowhereL helperIface) [.declsFit [] [] ["nowhere"]]
  run_tac expectEq (ifaceProblems wordNowhereL helperIface (addrOfMap (labelMap wordNowhereL))) [.declsFit [] [] ["nowhere"]]
  trivial

/-- A declared foreign function defined in foreign `.text` with a
function symbol that labels it passes; one whose symbol is not a function
(`objL`), or whose address is inside a foreign `.text` piece that does not
label it (`endL`), or that has no address (`ghost`), is refused, both by the decision and by the image
check's problems, which name it. A label our pieces mention with no
address is refused (`nowhereL`) and named. -/
theorem declsFit_funs_checked : True := by
  run_tac expectEq (Open.declsFit fixtureL helperIface) true
  run_tac expectEq (ifaceProblems fixtureL helperIface) []
  run_tac expectEq (objL.pieces.length) fixtureL.pieces.length
  run_tac expectEq (Open.declsFit objL helperIface) false
  run_tac expectEq (ifaceProblems objL helperIface) [.declsFit [] ["helper"] []]
  run_tac expectEq (endL.wfErrors.isEmpty && !endL.pieces.isEmpty) true
  run_tac expectEq (Open.declsFit endL helperIface) false
  run_tac expectEq (ifaceProblems endL helperIface) [.declsFit [] ["helper"] []]
  run_tac expectEq (Open.declsFit fixtureL ghostIface) false
  run_tac expectEq (ifaceProblems fixtureL ghostIface) [.declsFit [] ["ghost"] []]
  run_tac expectEq (Open.declsFit nowhereL helperIface) false
  run_tac expectEq (ifaceProblems nowhereL helperIface) [.declsFit [] [] ["nowhere"]]
  trivial

/-- The fixture's library with the foreign objects `y` at `0x403100` and
`z` at `0x403102`, both of `size` bytes, in one `.data` piece. -/
def libcYZ (size : Nat) : Component :=
  { libc with
    pieces := libc.pieces ++ [opaquePiece .data 0x403100 8 [("y", 0), ("z", 2)]]
    defs := libc.defs ++ [{ name := "y", func := false, size }, { name := "z", func := false, size }] }

def yzL : Linked := match link [unitA, libcYZ 4] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- #558's first review: the image check names each failing clause's
objects on its own. A misaligned `y` is named beside an unaddressed
function (`ghost`); `y` and `z`, each placed and aligned, overlap and are
both named; an incomplete declaration whose alignment fails is named
(`objAligns`); and the problems agree with the decision when the
addresses come from the one-pass map (`addrOfMap`, `labelMap`). -/
theorem declsFit_names_checked : True := by
  run_tac expectEq (ifaceProblems (yL 4 1) { yIface with extNames := ["ghost"] }) [.declsFit ["y"] ["ghost"] []]
  run_tac expectEq (Open.declsFit yzL { yIface with objs := [("y", 4, 1)] }) true
  run_tac expectEq (Open.declsFit yzL { yIface with objs := [("y", 4, 1), ("z", 4, 1)] }) false
  run_tac expectEq (ifaceProblems yzL { yIface with objs := [("y", 4, 1), ("z", 4, 1)] }) [.declsFit ["y", "z"] [] []]
  run_tac expectEq (ifaceProblems yzL { yIface with objs := [("y", 2, 1)], objAligns := [("z", 4)] }) [.declsFit ["z"] [] []]
  run_tac expectEq (ifaceProblems yzL { yIface with objs := [("y", 4, 1), ("z", 4, 1)] } (addrOfMap (labelMap yzL))) [.declsFit ["y", "z"] [] []]
  run_tac expectEq (ifaceProblems nowhereL helperIface (addrOfMap (labelMap nowhereL))) [.declsFit [] [] ["nowhere"]]
  trivial

/-! ### The boundary's addresses -/

theorem boundary_fixture : True := by
  run_tac expectEq (boundaryProblems fixtureL image) []
  trivial

/-- A foreign library with `helper2`, an alias of `helper`: two externals
at one address (`X64.Boundary.extInj`). -/
def libcAlias : Component :=
  { libc with
    pieces := [opaquePiece .text 0x401010 16 [("helper", 0), ("helper2", 0), (envRetL, 8)]]
    defs := libc.defs ++ [{ name := "helper2", size := 8, arity := some 1 }] }

def aliasL : Linked := match link [unitA, libcAlias] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

def boundaryNames (L : Linked) : List Label :=
  (boundaryProblems L image).filterMap fun | .boundary g _ => some g | _ => none

theorem boundary_alias : True := by
  run_tac expectEq (aliasL.externs.map (·.1)) ["helper", "helper2"]
  run_tac expectEq (boundaryNames aliasL) ["helper", "helper2"]
  trivial

/-- The environment's return label declared as an external
(`X64.Boundary.extRet`). -/
theorem boundary_envret : True := by
  run_tac expectEq (boundaryNames { fixtureL with externs := [("helper", 1), (envRetL, 0)] }) [envRetL]
  trivial

/-- An external at a label of `.rodata`: not executable. -/
theorem boundary_exec : True := by
  run_tac expectEq (boundaryNames { fixtureL with externs := [("helper", 1), ("msg", 0)] }) ["msg"]
  trivial

/-! ### Segments in the code range -/

def seg (i flags vaddr memsz : Nat) : Elf.Segment :=
  { index := i, type := 1, flags, offset := vaddr % 4096, vaddr, filesz := 0, memsz, align := 0x1000 }

def segsFile (segs : List Elf.Segment) : Elf.File := { relocFile 1 with segments := segs }

/-- The fixture's code range is `[0x401000, 0x401020)`: a data segment on
its page is reported, an executable one or one past it is not. -/
theorem segment_in_code : True := by
  run_tac expectEq (segmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 6 0x403000 8]) fixtureL) []
  run_tac expectEq (segmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 4 0x401018 4]) fixtureL) [.segmentInCode 1]
  trivial

/-! ### The entry point -/

def startSym (v : Nat) : Elf.Symbol := symAt "_start" v

/-- The fixture's foreign code is at `0x401010`; our `main` at `0x401000`;
`counter` (data) at `0x403000`. -/
theorem entry_checks : True := by
  run_tac expectEq (entryProblems [startSym 0x401010] image fixtureL 0x401010 (some "_start")).length 0
  run_tac expectEq (entryProblems [startSym 0x401010] image fixtureL 0x401018 none).length 0
  run_tac expectEq (entryProblems [startSym 0x401010] image fixtureL 0x401018 (some "_start")).length 1
  run_tac expectEq (entryProblems [] image fixtureL 0x401010 (some "_start")).length 1
  trivial

theorem entry_ours : True := by
  run_tac expectEq (entryProblems [startSym 0x401000] image fixtureL 0x401000 (some "_start")).length 1
  trivial

/-- At `counter`: not executable, and in our pieces. -/
theorem entry_data : True := by
  run_tac expectEq (entryProblems [startSym 0x403000] image fixtureL 0x403000 (some "_start")).length 2
  trivial

/-! ### PR 18's second review -/

/-- A foreign function declared with two arities is refused; twice with
one arity is not. -/
theorem foreign_conflict : True := by
  run_tac expectEq (foreignConflicts [{ name := "helper", arity := 1 }, { name := "helper", arity := 2 }]) [.foreignConflict "helper" { name := "helper", arity := 1 } { name := "helper", arity := 2 }]
  run_tac expectEq (foreignConflicts [{ name := "helper", arity := 1 }, { name := "helper", arity := 1 }]) []
  trivial

/-- `unitA` calls `helper`: a foreign label in code, which needs a contract
whatever its ELF type. -/
theorem contract_needed : True := by
  run_tac expectEq (contractProblems [unitA] ["helper"] []) [.noContract "helper"]
  run_tac expectEq (contractProblems [unitA] ["helper"] [{ name := "helper", arity := 1 }]) []
  run_tac expectEq (contractProblems [unitA] [] []) []
  trivial

/-- `main` is fetchable; an exported name at the environment's return
label, in opaque foreign code, is not (`X64.Boundary.entryFetch`). -/
theorem export_fetch : True := by
  run_tac expectEq (exportProblems fixtureL) []
  run_tac expectEq (exportProblems { fixtureL with exported := ["main", envRetL] }) [.notFetchable envRetL]
  trivial

/-- A writable and executable segment in the code range is refused, as a
data one is. -/
theorem segment_wx_in_code : True := by
  run_tac expectEq (segmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 7 0x401018 4]) fixtureL) [.segmentInCode 1]
  trivial

/-- `objdump` gets `--` before the file name. -/
theorem listing_dashdash : True := by
  run_tac expectEq (listingArgs "-image") #["-d", "-z", "-w", "--insn-width=16", "--", "-image"]
  trivial

/-! ### PR 18's third review -/

/-- `weakHelperA` calls its own weak `helper`: when a foreign `helper` in
code wins, the call needs a contract, though the name is defined in the
unit. -/
theorem contract_weak_self : True := by
  run_tac expectEq (contractProblems [weakHelperA] ["helper"] []) [.noContract "helper"]
  run_tac expectEq (contractProblems [weakHelperA] ["helper"] [{ name := "helper", arity := 1 }]) []
  trivial

/-- A relocation section naming a section that is not allocated (`sh_info`
0, here) whose relocation is at our `call`: it is read by its address. -/
def relocFileNonalloc (t : Nat) : Elf.File :=
  { relocFile t with relocs := [{ index := 2, name := ".rela.text", target := 0, relocs := [relocOf t] }] }

theorem reloc_by_address : True := by
  run_tac expectEq (Prod.map List.length List.length (relocsBoth (relocFileNonalloc 9) fixtureL)) (1, 1)
  run_tac expectEq (Prod.map List.length List.length (relocsBoth (relocFileNonalloc 2) fixtureL)) (0, 0)
  trivial

/-- The fixture's read-only data range is `[0x402000, 0x402003)`: a
writable or executable segment meeting it is reported, a read-only one
is not (PR 18's third review; at page granularity:
`ElfTests.ro_segment_page`). -/
theorem segment_in_rodata : True := by
  run_tac expectEq (roSegmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 4 0x402000 3]) fixtureL) []
  run_tac expectEq (roSegmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 6 0x402001 8]) fixtureL) [.segmentInReadOnly 1]
  run_tac expectEq (roSegmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 5 0x402000 3]) fixtureL) [.segmentInReadOnly 1]
  run_tac expectEq (roSegmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 6 0x403000 8]) fixtureL) []
  trivial

/-- `unitA` with a second `.rodata` piece below its code, at
`0x400000`: code between two read-only pieces, which the model's layout
allows (`.text` and `.rodata` share a rank). -/
def sandwichL : Linked :=
  match link [{ unitA with pieces := unitA.pieces ++
      [{ foreign := false, kind := .rodata, base := 0x400000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }, libc] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- The other direction of `LinkTests.check_code_mapped_ro` (#490's
seventh review): with code between two read-only pieces, the model's
`.rodata` hull `[0x400000, 0x402003)` holds the code, so the full
check's segment rule refuses the executable segment mapping it
(`roSegmentProblems`), where the section comparison alone does not
(`LinkCheck.check` passes `sandwichImage`; #490's eighth review). -/
def sandwichImage : RawImage :=
  { sections := { name := ".rodata.lo", addr := 0x400000, size := 1, bytes := ⟨#[0x00]⟩ } ::
      [textS, rodataS, dataS, bssS], symbols := syms }

theorem segment_code_in_rodata_hull : True := by
  run_tac expectEq (sandwichL.hull .rodata) (0x400000, 0x402003)
  run_tac expectEq (check sandwichL sandwichImage) []
  run_tac expectEq (roSegmentProblems (segsFile [seg 0 5 0x401000 0x20, seg 1 4 0x402000 3]) sandwichL) [.segmentInReadOnly 0]
  trivial

/-- `unitA` with a weak alias `mainAlias` of `main`, which a strong
foreign `mainAlias` preempts: the alias's label is erased to empty data at
`main`'s address, and `main` is still fetchable. -/
def aliasedA : Component :=
  { unitA with
    pieces := unitA.pieces.map fun p => if p.kind == .text then { p with dirs := ⟨.label "mainAlias", 0⟩ :: p.dirs } else p
    defs := unitA.defs ++ [{ name := "mainAlias", weak := true, size := 13 }] }

def libcMainAlias : Component :=
  { libc with
    pieces := [opaquePiece .text 0x401010 16 [("helper", 0), (envRetL, 8), ("mainAlias", 12)]]
    defs := libc.defs ++ [{ name := "mainAlias", size := 4 }] }

def aliasedL : Linked := match link [aliasedA, libcMainAlias] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

theorem export_erased_alias : True := by
  run_tac expectEq aliasedL.exported ["main"]
  run_tac expectEq ((aliasedL.exe.directivesAtAddress (Int64.ofNat 0x401000)).any fun d =>
    d.directive == .byteArray ByteArray.empty) true
  run_tac expectEq (exportProblems aliasedL) []
  trivial

def retWith (t : String) : String := listingOf [callLine, loadLine, s!"  40100c:\tc3 \t{t}"]

/-- A prefix the model's `ret` does not have: `data16`, `repnz`, `bnd`,
`rep`, `lock`, `addr32`, `cs`. -/
theorem disasm_prefix : True := by
  run_tac expectEq (disasmAt (retWith "data16 ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "repnz ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "bnd ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "rep ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "lock ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "addr32 ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "cs ret")) [0x40100c]
  run_tac expectEq (disasmAt (retWith "ret")) []
  trivial

/-- The prefixes an instruction with flags may show, once each. -/
theorem prefixes_flags : True := by
  run_tac expectEq (prefixesOk { mnem := .ret, rep := true } ["rep"]) true
  run_tac expectEq (prefixesOk { mnem := .ret, rep := true } ["repz"]) true
  run_tac expectEq (prefixesOk { mnem := .ret, rep := true } ["rep", "rep"]) false
  run_tac expectEq (prefixesOk { mnem := .ret, rep := true } ["rep", "repz"]) false
  run_tac expectEq (prefixesOk { mnem := .ret, addr := .W32 } ["addr32"]) true
  trivial

/-! ### PR 18's fourth review -/

/-- A foreign component defining a strong `helper` as a data object (in a
`.data` piece), which wins over `weakHelperA`'s weak function `helper`
that `main` calls. -/
def libcDataHelper : Component :=
  { relro := [], foreign := true
    pieces := [opaquePiece .text 0x401010 16 [(envRetL, 8)], opaquePiece .data 0x403100 8 [("helper", 0)]]
    defs := [{ name := "helper", func := false, size := 8 }, { name := envRetL }] }

def dataHelperL : Linked := match link [libcDataHelper, weakHelperA] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- Our direct branches reach a declared foreign function or an
instruction of ours: the fixture's `call helper` (an external) passes, and
so does `weakHelperA`'s call of its own winning weak `helper`; with no
contract for the foreign `helper` (`externs` emptied), or with a foreign
data object `helper` winning, the call is refused. -/
theorem call_target : True := by
  run_tac expectEq (piecesCallees fixtureL.pieces) ["helper"]
  run_tac expectEq (callTargetProblems fixtureL) []
  run_tac expectEq (callTargetProblems { fixtureL with externs := [] }) [.callTarget 0x401000 ["helper"] (some 0x401010)]
  run_tac expectEq ((link [weakHelperA, libcNoHelper] envRetL).toOption.map callTargetProblems) (some [])
  run_tac expectEq dataHelperL.pieces.isEmpty false
  run_tac expectEq (callTargetProblems dataHelperL) [.callTarget 0x401000 ["helper"] (some 0x403100)]
  trivial

/-- A foreign label our code branches to needs a contract wherever it is:
`helper` in `.data` (`0x403000`, not code) is counted when it is a
callee, and not otherwise. -/
def helperData : List RawSym := [{ name := "helper", value := 0x403000, size := 8, func := false, obj := true }]
def helperCode : List RawSym := [{ name := "helper", value := 0x401010, size := 8, func := true, obj := false }]

theorem contract_callee_data : True := by
  run_tac expectEq (foreignCodeLabels image helperData ["helper"]) ["helper"]
  run_tac expectEq (foreignCodeLabels image helperData []) []
  run_tac expectEq (foreignCodeLabels image helperCode []) ["helper"]
  trivial

/-- A weak definition of ours losing to a weak foreign one is refused; to
a strong foreign one, or a foreign weak one of a name we do not define
weakly, it is not. -/
def weakWfn : RawSym := { name := "wfn", value := 0x401010, size := 1, func := true, obj := false, weak := true }

theorem weak_tie : True := by
  run_tac expectEq (weakTies [weakWfn] ["wfn"]) [.weakTie "wfn"]
  run_tac expectEq (weakTies [{ weakWfn with weak := false }] ["wfn"]) []
  run_tac expectEq (weakTies [weakWfn] ["other"]) []
  trivial

/-- `objdump`'s `xchg` for the model's two-byte `nop` must exchange a
register with itself: `xchg %ax,%ax` passes, `xchg %ax,%bx` does not; a
`nopw` is not concerned, nor an `xchg` of an instruction that is not a
`nop` (`checkText` compares those operands). -/
def nop2 : X86Asm.Encode.NormInstr Int := { mnem := .nop 2 }

theorem nop_xchg : True := by
  run_tac expectEq (nopXchgOk nop2 "xchg" [.reg "ax", .reg "ax"]) true
  run_tac expectEq (nopXchgOk nop2 "xchg" [.reg "ax", .reg "bx"]) false
  run_tac expectEq (nopXchgOk nop2 "xchg" []) false
  run_tac expectEq (nopXchgOk nop2 "nopw" [.mem none 0 (some "rax") (some "rax") 1]) true
  run_tac expectEq (nopXchgOk { mnem := .ret } "xchg" [.reg "ax", .reg "bx"]) true
  trivial

def tallyDirs : List SDir := [⟨.label "tally", 0⟩, ⟨.byteArray ⟨#[1, 0, 0, 0, 0, 0, 0, 0]⟩, 8⟩]

/-- `aux`'s weak object `tally` (at `0x403010`) loses to a strong `tally`
of a later unit of ours (at `0x403100`): the winner's type is checked
against its own declaration (`STT_OBJECT`), not skipped because the first
unit's label is elsewhere. -/
def strongTally : Component :=
  { relro := [], foreign := false
    pieces := [{ foreign := false, kind := .data, base := 0x403100, dirs := tallyDirs }]
    defs := [{ name := "tally", func := false, size := 8 }] }

def tallySyms (t : Nat) : List Elf.Symbol :=
  [symAt "aux" 0x401020, symLocal "aux_data" 0x403010, { symAt "tally" 0x403100 with type := t }]

theorem symtype_winner : True := by
  run_tac expectEq (symTypeProblems (tallySyms 1) (auxPlaced (tallySyms 1) ++ [strongTally])) []
  run_tac expectEq (symTypeProblems (tallySyms 0) (auxPlaced (tallySyms 0) ++ [strongTally])) [.symType "tally" 0]
  trivial

/-- A relative image name starting with `@` (a response file to `objdump`
even after `--`) is passed as `./@...`; an absolute one, or another, as
is. -/
theorem listing_at : True := by
  run_tac expectEq (listingArgs "@image") #["-d", "-z", "-w", "--insn-width=16", "--", "./@image"]
  run_tac expectEq (listingArgs "/tmp/@image") #["-d", "-z", "-w", "--insn-width=16", "--", "/tmp/@image"]
  run_tac expectEq (listingArgs "image@") #["-d", "-z", "-w", "--insn-width=16", "--", "image@"]
  trivial

/-! ### PR 18's fifth review -/

/-- `unitA` with its `call helper` replaced by `ins`. -/
def unitWith (ins : Instr) : Component :=
  { unitA with
    pieces := unitA.pieces.map fun p =>
      { p with dirs := p.dirs.map fun d => if d.directive == .instr callI then ⟨.instr ins, 5⟩ else d } }

def linkedWith (ins : Instr) : Linked := match link [unitWith ins, libc] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- The fixture with `call helper@PLT` for its `call helper` (not linked:
`Linked.wfErrors` would refuse the modifier). -/
def pltDir (d : SDir) : SDir := if d.directive == .instr callI then ⟨.instr (ImageUnits.callPlt "helper"), 5⟩ else d

def pltL : Linked := { fixtureL with pieces := fixtureL.pieces.map fun p => { p with dirs := p.dirs.map pltDir } }

def offTargets (l : Label) (k : Int64) : List Problem := callTargetProblems (linkedWith (ImageUnits.callOff l k))

def jccZ : Instr := .regular .W64 .W64 (.jcc .z "helper") false

/-- Our direct branches are checked at the address they reach, resolved
at their own: `call helper+1` names the declared `helper` but reaches
`0x401011`, inside it, and is refused; `call main` (the start of our
`call`) passes, `call main+1` (inside it) does not; a destination with no
value (a relocation modifier, which `Linked.wfErrors` refuses anyway) is
refused. A `jcc` reaches its label's address. -/
theorem call_dest : True := by
  run_tac expectEq (linkedWith (ImageUnits.callOff "helper" 1)).pieces.isEmpty false
  run_tac expectEq (offTargets "helper" 1) [.callTarget 0x401000 ["helper"] (some 0x401011)]
  run_tac expectEq (offTargets "helper" 0) []
  run_tac expectEq (callTargetProblems (linkedWith (ImageUnits.callTo "main"))) []
  run_tac expectEq (offTargets "main" 1) [.callTarget 0x401000 ["main"] (some 0x401001)]
  run_tac expectEq (callTargetProblems pltL) [.callTarget 0x401000 [] none]
  run_tac expectEq (branchDests fixtureL 0x401000 0x401002 jccZ) [some 0x401010]
  run_tac expectEq (constValue fixtureL 0 0 (.label "nosuch")) none
  trivial

/-! ### `callTargetProblems` in one pass (issue #70) -/

/-- `n` functions of ours in one `.text` piece at `0x401000`, the `i`th a
label `f{i}` and a `call f{(7i + 3) % n}`, then a `call f0+1` (inside
`f0`'s `call`) and a `call nosuch` (no address). -/
def manyCalls (n : Nat) : Linked :=
  { relro := [], profile := .exe, pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs :=
      ((List.range n).flatMap fun i =>
        [⟨.label s!"f{i}", 0⟩, ⟨.instr (ImageUnits.callTo s!"f{(7 * i + 3) % n}"), 5⟩]) ++
      [⟨.instr (ImageUnits.callOff "f0" 1), 5⟩, ⟨.instr (ImageUnits.callTo "nosuch"), 5⟩] }]
    externs := [], exported := [], envRet := "" }

/-- What `callTargetProblems (manyCalls n)` reports: with no function,
`f0` has no address either (issue #95). -/
def manyCallsWant (n : Nat) : List Problem :=
  [.callTarget (0x401000 + 5 * n) ["f0"] (if n = 0 then none else some 0x401001),
    .callTarget (0x401000 + 5 * n + 5) ["nosuch"] none]

/-- `n` labels `a{i}` at `0x401000`, then a `call a{n-1}` there and a
`ret`: two runs of directives at one address (issue #95). -/
def aliased (n : Nat) : Linked :=
  { relro := [], profile := .exe, pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs :=
      ((List.range n).map fun i => ⟨.label s!"a{i}", 0⟩) ++
      [⟨.instr (ImageUnits.callTo s!"a{n - 1}"), 5⟩, ⟨.instr ImageUnits.retI, 1⟩] }]
    externs := [], exported := [], envRet := "" }

/-- `main: ret` of ours, and a foreign `.rodata` piece of `n` labels: no
direct branch (issue #95). -/
def noBranch (n : Nat) : Linked :=
  { relro := [], profile := .exe, pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := [⟨.label "main", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] },
      { foreign := true, kind := .rodata, base := 0x402000, dirs := (List.range n).map fun i => ⟨.label s!"d{i}", 0⟩ }]
    externs := [], exported := [], envRet := "" }

/-- `imageProblems` checks our branches with `callTargetProblemsFast`
(one layout of the program, hash maps of its labels and of the directives
at each address), not with the quadratic `callTargetProblems`
(`callTargetProblemsFast_eq` proves them equal); it agrees with
`callTargetProblems` on the fixtures, and on a program of 20000
functions it reports exactly the two bad calls. -/
theorem call_target_fast : True := by
  run_tac do
    for n in [``imageProblems, ``imageProblemsFast] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      expectEq (n, v.getUsedConstants.contains ``callTargetProblemsFast, v.getUsedConstants.contains ``callTargetProblems)
        (n, true, false)
  run_tac expectEq (callTargetProblemsFast fixtureL) (callTargetProblems fixtureL)
  run_tac expectEq (callTargetProblemsFast { fixtureL with externs := [] }) (callTargetProblems { fixtureL with externs := [] })
  run_tac expectEq (callTargetProblemsFast dataHelperL) (callTargetProblems dataHelperL)
  run_tac expectEq (callTargetProblemsFast pltL) (callTargetProblems pltL)
  run_tac expectEq (callTargetProblemsFast (linkedWith (ImageUnits.callOff "helper" 1))) (offTargets "helper" 1)
  run_tac expectEq (callTargetProblems (manyCalls 30)) (manyCallsWant 30)
  run_tac expectEq (callTargetProblemsFast (manyCalls 30)) (manyCallsWant 30)
  run_tac expectEq (callTargetProblemsFast (manyCalls 20000)) (manyCallsWant 20000)
  run_tac expectEq (callTargetProblems (manyCalls 0)) (manyCallsWant 0)
  run_tac expectEq (callTargetProblemsFast (manyCalls 0)) (manyCallsWant 0)
  trivial

/-- Issue #95: the index of the directives at each address has one entry
per run, not per directive (`startsAt`: two for `aliased n`, however many
labels share the call's address), and the call to the last of 20000
aliased labels passes; with no direct branch in our pieces
(`hasBranches`), `callTargetProblemsFast` builds no index and reports
nothing. -/
theorem call_target_index : True := by
  run_tac expectEq ((startsAt (aliased 3).exe.withAddresses).map (·.1)) [0x401000, 0x401005]
  run_tac expectEq ((startsAt (aliased 3).exe.withAddresses).map (·.2.length)) [4, 1]
  run_tac expectEq (startsAt (aliased 20000).exe.withAddresses).length 2
  run_tac expectEq (callTargetProblems (aliased 3)) []
  run_tac expectEq (callTargetProblemsFast (aliased 20000)) []
  run_tac expectEq (hasBranches (noBranch 3), hasBranches (aliased 1), hasBranches (manyCalls 0)) (false, true, true)
  run_tac expectEq (callTargetProblemsFast (noBranch 20000)) []
  run_tac do
    let some v := (← Lean.getConstInfo ``callTargetProblemsFast).value? | Lean.throwError "no value"
    expectEq (v.getUsedConstants.contains ``hasBranches) true
  trivial

/-! ### The image check in one pass (issue #94) -/

/-- `n` functions of ours, the `i`th a label `f{i}` and a
`call f{(7i + 3) % n}`, then a `ret`. -/
def callChain (n : Nat) : Linked :=
  { relro := [], profile := .exe, pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs :=
      ((List.range n).flatMap fun i =>
        [⟨.label s!"f{i}", 0⟩, ⟨.instr (ImageUnits.callTo s!"f{(7 * i + 3) % n}"), 5⟩]) ++
      [⟨.instr ImageUnits.retI, 1⟩] }]
    externs := [], exported := [], envRet := "" }

/-- The code bytes of `callChain n`: each instruction encoded near and
resolved at its address by the model. -/
def callChainBytes (n : Nat) : List UInt8 :=
  let L := callChain n
  let M := modelOfMap (labelMap L)
  (L.pieces.flatMap fun p => addrsOf p.base p.dirs).flatMap fun (a, d) => match d.directive with
    | .instr i => match X86Asm.Encode.encode i .near with
      | .ok f => match f.resolve M.symValue a M.modValue with
        | .ok bs => bs
        | .error _ => []
      | .error _ => []
    | _ => []

/-- The image of `callChain n`: its code alone, in `.text`. -/
def callChainImage (n : Nat) : RawImage :=
  let text : RawSection := { name := ".text", addr := 0x401000, size := 5 * n + 1, exec := true, bytes := ⟨(callChainBytes n).toArray⟩ }
  { sections := [text], symbols := [] }

/-- The number of occurrences of the constant `n` in `e`. -/
def constCount (n : Lean.Name) : Lean.Expr → Nat
  | .const m _ => if m == n then 1 else 0
  | .app f a => constCount n f + constCount n a
  | .lam _ t b _ => constCount n t + constCount n b
  | .forallE _ t b _ => constCount n t + constCount n b
  | .letE _ t v b _ => constCount n t + constCount n v + constCount n b
  | .mdata _ e => constCount n e
  | .proj _ _ e => constCount n e
  | _ => 0

/-- The fast checks with the labels' map of `L` (issue #109: one map for
the three). -/
def checkF (L : Linked) (R : RawImage) : List ImageError := checkFast (labelMap L) L R
def decodeF (L : Linked) (R : RawImage) : List (Nat × String) := decodeErrorsFast (labelMap L) L R
def disasmF (L : Linked) (R : RawImage) (listing : String) : List (Nat × String) :=
  disasmErrorsFast (labelMap L) L R listing

/-- `checkFile` runs the one-pass checks (`checkFast`, `relocProblemsFast`,
`readBackProblemsFast`), not the specifications (`LinkCheck.check`,
`relocProblems`, `readBackProblems`), which `checkFast_eq`,
`relocProblemsFast_eq` and `readBackProblemsFast_eq` prove them equal to;
these build the labels' hash map once (`labelMap`, `modelOfMap`; one map
for the image check and the read-back, issue #109), number the directives
in one pass (`addrsOf`), and check the symbols with hash maps
(`symErrorsFast`, not `LinkCheck.symErrors`).
They agree with the specifications on the fixture, its corrupted images
and listings, and a program of 3 functions, and pass a program of 20000
functions, read back by the decoder. -/
theorem check_fast : True := by
  run_tac do
    let some v := (← Lean.getConstInfo ``checkFile).value? | Lean.throwError "no value"
    let c := v.getUsedConstants
    expectEq ([``checkFast, ``relocProblemsFast, ``readBackProblemsFast].map c.contains) [true, true, true]
    expectEq ([``LinkCheck.check, ``relocProblems, ``readBackProblems].map c.contains) [false, false, false]
    expectEq (constCount ``labelMap v) 1
  run_tac do
    for n in [``checkFast, ``decodeErrorsFast, ``disasmErrorsFast] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      let c := v.getUsedConstants
      expectEq (n, [``modelOfMap, ``addrsOf, ``labelMap].map c.contains) (n, [true, true, false])
    let some v := (← Lean.getConstInfo ``checkFast).value? | Lean.throwError "no value"
    expectEq ([``symErrorsFast, ``LinkCheck.symErrors].map v.getUsedConstants.contains) [true, false]
    let some v := (← Lean.getConstInfo ``symErrorsFast).value? | Lean.throwError "no value"
    expectEq ([``symMap, ``extMap, ``Linked.addr].map v.getUsedConstants.contains) [true, true, false]
    -- Issue #117: the read-back runs both fast checks with the map it is
    -- given, and builds none itself.
    let some v := (← Lean.getConstInfo ``readBackProblemsFast).value? | Lean.throwError "no value"
    expectEq ([``decodeErrorsFast, ``disasmErrorsFast, ``decodeErrors, ``disasmErrors, ``labelMap].map
      v.getUsedConstants.contains) [true, true, false, false, false]
  -- Issue #117: both read-back checks use the map they are given: with
  -- `helper` moved in it, the decoder and the disassembler both report
  -- the call to it.
  run_tac do
    let m := (labelMap fixtureL).insert "helper" (((labelMap fixtureL)["helper"]?.getD 0) + 16)
    let ps := readBackProblemsFast m fixtureL image okListing
    expectEq (ps.any (fun | .decode .. => true | _ => false), ps.any (fun | .disasm .. => true | _ => false)) (true, true)
    expectEq (readBackProblemsFast (labelMap fixtureL) fixtureL image okListing) []
  run_tac expectEq (checkF fixtureL image) (check fixtureL image)
  run_tac expectEq (checkF fixtureL (withText 7 0x0d)) (check fixtureL (withText 7 0x0d))
  run_tac expectEq (checkF fixtureL (withText 7 0x0d)).isEmpty false
  run_tac expectEq (decodeF fixtureL (withText 7 0x0d)) (decodeErrors fixtureL (withText 7 0x0d))
  run_tac expectEq (decodeF fixtureL (withText 0 0xc3)) (decodeErrors fixtureL (withText 0 0xc3))
  run_tac expectEq (disasmF fixtureL image okListing) (disasmErrors fixtureL image okListing)
  run_tac expectEq (disasmF fixtureL image rcxListing) (disasmErrors fixtureL image rcxListing)
  run_tac expectEq (disasmF fixtureL image targetListing) (disasmErrors fixtureL image targetListing)
  run_tac expectEq (check (callChain 3) (callChainImage 3)) []
  run_tac expectEq (checkF (callChain 3) (callChainImage 3)) []
  run_tac expectEq (decodeErrors (callChain 3) (callChainImage 3)) []
  run_tac expectEq (decodeF (callChain 3) (callChainImage 3)) []
  run_tac expectEq (checkF (callChain 20000) (callChainImage 20000)) []
  run_tac expectEq (decodeF (callChain 20000) (callChainImage 20000)) []
  trivial

/-- `n` pieces of ours, each a label and a `ret`, one after another. -/
def manyPieces (n : Nat) : Linked :=
  { relro := [], profile := .exe, pieces := (List.range n).map fun i =>
      { foreign := false, kind := .text, base := 0x401000 + 2 * i, dirs := [⟨.label s!"p{i}", 0⟩, ⟨.instr ImageUnits.retI, 1⟩] }
    externs := [], exported := [], envRet := "" }

/-- Issue #109: the fast checks lay the program out without stack growth
(`addressed`: `layoutRev`, `addressedRev`), not by `Linked.exe` and
Kraken's `withAddresses`, which recur once for each directive; the
layout agrees with `Linked.exe`'s, and the labels' map of 200000 labels
is built, in one piece and in 200000 pieces (issue #117: `layoutRev`
over the pieces as well as `addressedRev` over the directives). The
symbols' check with hash maps (`symErrorsFast`) agrees with
`LinkCheck.symErrors`, with a symbol missing, of another size, and of an
external function; resized, the symbols of our pieces fail (issue #117),
and `helper`, which is foreign, only once it is not an external function
either. A relocation at either end of each of our pieces is
ours or not by both relocation checks. -/
theorem layout_tail : True := by
  run_tac do
    for n in [``labelMap, ``callTargetProblemsFast] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      let c := v.getUsedConstants
      expectEq (n, [``addressed, ``Kraken.Executable.withAddresses, ``Linked.exe].map c.contains) (n, [true, false, false])
    let some v := (← Lean.getConstInfo ``addressed).value? | Lean.throwError "no value"
    let c := v.getUsedConstants
    expectEq ([``addressedRev, ``layoutRev, ``Linked.layoutFrom].map c.contains) [true, true, false]
  run_tac do
    for L in [fixtureL, noBranch 3, aliased 5, manyCalls 4, manyPieces 5, { fixtureL with pieces := [] }] do
      expectEq ((addressed L).map fun x => (x.addr, x.size)) (L.exe.withAddresses.map fun x => (x.addr, x.size))
  run_tac expectEq (labelMap (noBranch 200000)).size 200001
  run_tac do
    let m := labelMap (manyPieces 200000)
    expectEq (m.size, m["p199999"]?) (200000, some (Int64.ofNat (0x401000 + 2 * 199999)))
  run_tac expectEq (callTargetProblemsFast (aliased 200000)) []
  run_tac do
    let noSyms : RawImage := { image with symbols := [] }
    let bigger : RawImage := { image with symbols := image.symbols.map fun s => { s with size := s.size + 1 } }
    for R in [image, noSyms, bigger] do
      for L in [fixtureL, { fixtureL with externs := [] }] do
        expectEq (symErrorsFast (labelMap L) L R) (symErrors L R)
    expectEq (symErrorsFast (labelMap fixtureL) fixtureL noSyms).isEmpty false
    expectEq (symErrors fixtureL bigger) [.symbol "main", .symbol "counter", .symbol "buf", .symbol "__vcc_env_ret"]
    expectEq (symErrors { fixtureL with externs := [] } bigger)
      [.symbol "main", .symbol "counter", .symbol "buf", .symbol "helper", .symbol "__vcc_env_ret"]
  run_tac do
    for p in fixtureL.pieces.filter (!·.foreign) do
      for o in [p.base - 1, p.base, p.hi - 1, p.hi] do
        let r : Elf.Reloc := { relocOf 9 with offset := o }
        let f : Elf.File := { relocFile 9 with relocs := [{ index := 2, name := ".rela.text", target := 1, relocs := [r] }] }
        let (spec, fast) := relocsBoth f fixtureL
        expectEq fast spec
        if o == p.hi && !(fixtureL.pieces.any fun q => !q.foreign && q.base ≤ o && o < q.hi) then expectEq spec []
        if o == p.base then expectEq spec.length 1
  trivial

/-- Only the two-byte `nop`'s `xchg %ax,%ax` passes for a `nop`: not
`xchg %ecx,%ecx` (`87 c9`, which clears the upper half of `rcx`), nor
`xchg %ax,%ax` for another `nop`'s length. -/
theorem nop_xchg_self : True := by
  run_tac expectEq (nopXchgOk nop2 "xchg" [.reg "ax", .reg "ax"]) true
  run_tac expectEq (nopXchgOk nop2 "xchg" [.reg "ecx", .reg "ecx"]) false
  run_tac expectEq (nopXchgOk nop2 "xchg" [.reg "rcx", .reg "rcx"]) false
  run_tac expectEq (nopXchgOk { mnem := .nop 1 } "xchg" [.reg "ax", .reg "ax"]) false
  run_tac expectEq (nopXchgOk { mnem := .nop 1 } "nop" []) true
  trivial

/-- A debug section `.debug_vcc` (not allocated) placed at `0x401000`,
`0x10` bytes, our `main`'s address, with its relocation section's name
`name`, and `R_X86_64_16` (12) at `0x401001`. -/
def dbgSec : Elf.Section := { sec0 with index := 2, name := ".debug_vcc", type := 1, addr := 0x401000, size := 0x10 }

def dbgFile (name : String) (target : Nat) (t : Elf.Section) : Elf.File :=
  { relocFile 12 with
    sections := [sec0, textSec, t]
    relocs := [{ index := 3, name, target, relocs := [relocOf 12] }] }

def dbgRelocs (name : String) (target : Nat) (t : Elf.Section := dbgSec) : Nat × Nat :=
  Prod.map List.length List.length (relocsBoth (dbgFile name target t) fixtureL)

/-- The relocations of `.rela.debug_vcc`, applying to `.debug_vcc`, are
not ours, though at our address; a relocation section naming that
section under another name, or naming `SHT_NULL`, or the allocated
`.text`, is read by address; so is one whose relocation is outside the
section's addresses, unless the section is compressed. -/
theorem reloc_unloaded : True := by
  run_tac expectEq (dbgRelocs ".rela.debug_vcc" 2) (0, 0)
  run_tac expectEq (dbgRelocs ".rela.text" 2) (1, 1)
  run_tac expectEq (dbgRelocs ".rela" 0) (1, 1)
  run_tac expectEq (dbgRelocs ".rela" 2 { dbgSec with type := 0, name := "" }) (1, 1)
  run_tac expectEq (dbgRelocs ".rela.text" 1) (1, 1)
  run_tac expectEq (dbgRelocs ".rela.debug_vcc" 2 { dbgSec with addr := 0 }) (1, 1)
  run_tac expectEq (dbgRelocs ".rela.debug_vcc" 2 { dbgSec with addr := 0, flags := 0x800 }) (0, 0)
  run_tac expectEq (dbgRelocs ".rela.debug_vcc" 2 { dbgSec with flags := 2 }) (1, 1)
  trivial

/-- A weak object `tally` at the end of one unit's `.text` piece
(`0x401021`) and a strong function `tally` at the start of the next unit's
piece, at the same address: the image's `tally` is the strong
function's (`STT_FUNC`), which the link model's winner declares. -/
def auxTallyDirs : List SDir := [⟨.label "aux", 0⟩, ⟨.instr retI, 1⟩, ⟨.label "tally", 0⟩]

def endTally : Component :=
  { relro := [], foreign := false
    pieces := [{ foreign := false, kind := .text, base := 0x401020, dirs := auxTallyDirs }]
    defs := [{ name := "aux", size := 1 }, { name := "tally", func := false, weak := true }] }

def startTally : Component :=
  { relro := [], foreign := false
    pieces := [{ foreign := false, kind := .text, base := 0x401021, dirs := [⟨.label "tally", 0⟩, ⟨.instr retI, 1⟩] }]
    defs := [{ name := "tally", size := 1 }] }

def tallyAsObject : List Elf.Symbol := [symAt "aux" 0x401020, { symAt "tally" 0x401021 with type := 1 }]

theorem symtype_shared_addr : True := by
  run_tac expectEq (symTypeProblems [symAt "aux" 0x401020, symAt "tally" 0x401021] [endTally, startTally]) []
  run_tac expectEq (symTypeProblems tallyAsObject [endTally, startTally]) [.symType "tally" 1]
  trivial

/-! ### PR 21's third review -/

def zeroL : Linked := { fixtureL with pieces := opaquePiece .text 0 14 [] :: fixtureL.pieces }

/-- The fixture's pieces lie above 0; a foreign `.text` piece placed at 0
(as `ld -Ttext=0` places the startup code) is refused. -/
theorem zero_piece_checked : True := by
  run_tac expectEq (zeroPieceProblems fixtureL) []
  run_tac expectEq (zeroPieceProblems zeroL) [.pieceAtZero true 14]
  trivial

/-! ### Interleaved loaded objects -/

/-- A foreign object (object 1) whose `.text` lies on both sides of our
`.text` (object 0): `0x1000` and `0x3000` around `0x2000`. -/
def interleaveL : Linked :=
  { fixtureL with pieces := [{ opaquePiece .text 0x1000 16 [] with image := 1 },
    { foreign := false, kind := .text, base := 0x2000, dirs := [blank 16] },
    { opaquePiece .text 0x3000 16 [] with image := 1 }] }

/-- **The linked-image check refuses interleaved loaded objects**
(`imageRunProblems`, the `images` part of `Link.LinkLoaded`): the foreign
object's second `.text` piece, after our `.text`, is refused at its
address, by `imageRunProblems` and through both `imageProblems` and the
driver's `imageProblemsFast`. The one-object fixture's run check is
empty. -/
theorem image_runs_checked : True := by
  run_tac expectEq (imageRunProblems fixtureL) []
  run_tac expectEq (imageRunProblems interleaveL) [.layout 0x3000
    "a piece of a loaded object after another object's pieces: the loaded objects interleave"]
  run_tac do
    let isRun : Problem → Bool := fun
      | .layout 0x3000 w => w == "a piece of a loaded object after another object's pieces: the loaded objects interleave"
      | _ => false
    expectEq ((imageProblems (relocFile 1) image interleaveL none).any isRun) true
    expectEq ((imageProblemsFast (labelMap interleaveL) (relocFile 1) image interleaveL none).any isRun) true
  trivial

/-- The run check of the driver's image check (`imageProblemsFast`) on
200000 pieces of one object finds nothing, without growing the stack
(`Linked.runErrors` is one tail-recursive pass, issue #117). -/
theorem image_runs_long : True := by
  run_tac do
    let L := manyPieces 200000
    expectEq (imageRunProblems L) []
    let isLayout : Problem → Bool := fun | .layout .. => true | _ => false
    expectEq ((imageProblemsFast (labelMap L) (relocFile 1) image L none).any isLayout) false
  trivial

/-- `int get(void);` in our units: the declaration `get:0` agrees with the
prototype, `get:1` does not; an undeclared function or another name is
not compared here. `checkFile` compares them whether or not it is given
the units' interface (`checkFile_nil`). -/
def getProtos : List ForeignFn := [{ name := "get", arity := 0 }]

theorem arity_checked : True := by
  run_tac expectEq (arityProblems getProtos [{ name := "get", arity := 0 }]) []
  run_tac expectEq (arityProblems getProtos [{ name := "get", arity := 1 }]) [.arity "get" { name := "get", arity := 1 } { name := "get", arity := 0 }]
  run_tac expectEq (arityProblems getProtos [{ name := "other", arity := 3 }]) []
  trivial

/-- The floating point contracts (`ForeignFn.sse`, `ForeignFn.sseRet`):
the prototype `double scale(long, double, float)` has one INTEGER and
two SSE parameters and an SSE result (`protoOf`; a `long double` is not
SSE, `sseTy`), and a contract is compared with it bank by bank and by
its result's class (`arityProblems`), so `scale:3`, `scale:1+2` (an
INTEGER result) and `scale:3:sse` are refused, `scale:1+2:sse` passes.
Two declarations of one name differing only in the result class
conflict (`foreignConflicts`), and a contract with nine SSE arguments
is refused (`sseProblems`). -/
def scaleTy : LeanCFrontend.Ast.FunType :=
  .mk (.ofType (.float .double)) [.ofType (.int .long), .ofType (.float .double), .ofType (.float .float)] false true

def scaleProto : ForeignFn := { name := "scale", arity := 1, sse := 2, sseRet := true }

theorem sse_contracts_checked : True := by
  run_tac expectEq (protoOf LeanCFrontend.Target.x86_64_linux "scale" scaleTy) scaleProto
  run_tac expectEq (sseTy LeanCFrontend.Target.x86_64_linux (.float .longDouble)) false
  run_tac expectEq (sseTy LeanCFrontend.Target.x86_64_linux (.int .int)) false
  run_tac expectEq (sseTy LeanCFrontend.Target.x86_64_linux (.atomic (.float .float) 4 4)) true
  run_tac expectEq (arityProblems [scaleProto] [{ scaleProto with sse := 3 }]) [.arity "scale" { scaleProto with sse := 3 } scaleProto]
  run_tac expectEq (arityProblems [scaleProto] [scaleProto]) []
  run_tac expectEq (arityProblems [scaleProto] [{ name := "scale", arity := 3 }]) [.arity "scale" { name := "scale", arity := 3 } scaleProto]
  run_tac expectEq (arityProblems [scaleProto] [{ scaleProto with sseRet := false }]) [.arity "scale" { scaleProto with sseRet := false } scaleProto]
  run_tac expectEq (arityProblems [scaleProto] [{ name := "scale", arity := 3, sseRet := true }]) [.arity "scale" { name := "scale", arity := 3, sseRet := true } scaleProto]
  run_tac expectEq (foreignConflicts [scaleProto, { scaleProto with sseRet := false }]) [.foreignConflict "scale" scaleProto { scaleProto with sseRet := false }]
  run_tac expectEq (foreignConflicts [scaleProto, { scaleProto with sse := 3 }]) [.foreignConflict "scale" scaleProto { scaleProto with sse := 3 }]
  run_tac expectEq (foreignConflicts [scaleProto, scaleProto]) []
  run_tac expectEq (foreignConflicts [scaleProto, scaleProto, { scaleProto with sse := 3 }]) [.foreignConflict "scale" scaleProto { scaleProto with sse := 3 }]
  run_tac expectEq (sseProblems [scaleProto, { name := "many", arity := 0, sse := 8 }]) []
  run_tac expectEq (sseProblems [{ name := "many", arity := 0, sse := 9 }]) [.sseArity "many" 9]
  run_tac expectEq (scaleProto.sig, ({ name := "get", arity := 0 } : ForeignFn).sig) ("1+2:sse", "0")
  trivial

/-- A unit whose `main` calls the foreign `scale`, declared with
`scaleTy` and defined by no unit: `protosOf` extracts its contract
(`protoOf`), `scale:1+2:sse`. -/
def scaleDecl (n : String) (t : LeanCFrontend.Ast.FunType) (b : Option LeanCFrontend.Ast.FunctionBody) :
    LeanCFrontend.Ast.FunctionDecl :=
  { name := n, symbol := n, type := t, linkage := .external, definition := if b.isSome then .external else .none,
    isInline := false, noreturn := false, body := b, loc := default }

/-- `scale(1, 2.0, 3.0f);` (the arguments' nodes are placeholders: only the call matters here) -/
def scaleMain : LeanCFrontend.Ast.FunctionBody :=
  let e (n : LeanCFrontend.Ast.ExprNode) (t : LeanCFrontend.Ast.CType) : LeanCFrontend.Ast.Expr :=
    .mk n (.ofType t) .rvalue default
  { params := #[], locals := #[],
    body := .expr (e (.call (e (.var (.global "scale")) (.pointer (.ofType (.function scaleTy))))
      #[e (.intConst 1) (.int .long), e (.intConst 2) (.float .double), e (.intConst 3) (.float .float)]
      scaleTy false) (.float .double)) }

def scaleUnit : LeanCFrontend.Ast.Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[scaleDecl "scale" scaleTy none, scaleDecl "main" (.mk (.ofType (.int .int)) [] false true) (some scaleMain)]

def scaleLinked : C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [scaleUnit] }

/-- A variadic foreign `double mix(long, double, ...)`, used by `main`:
its contract counts its fixed parameters only (those the prototype specifies), whatever a call passes
after them (`mix:1+1:sse`). -/
def mixTy : LeanCFrontend.Ast.FunType :=
  .mk (.ofType (.float .double)) [.ofType (.int .long), .ofType (.float .double)] true true

def mixMain : LeanCFrontend.Ast.FunctionBody :=
  let e (n : LeanCFrontend.Ast.ExprNode) (t : LeanCFrontend.Ast.CType) : LeanCFrontend.Ast.Expr :=
    .mk n (.ofType t) .rvalue default
  { params := #[], locals := #[],
    body := .expr (e (.call (e (.var (.global "mix")) (.pointer (.ofType (.function mixTy))))
      #[e (.intConst 1) (.int .long), e (.intConst 2) (.float .double), e (.intConst 3) (.float .double)]
      mixTy false) (.float .double)) }

def mixLinked : C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ scaleUnit with
      functions := #[scaleDecl "mix" mixTy none, scaleDecl "main" (.mk (.ofType (.int .int)) [] false true) (some mixMain)] }] }

/-- A foreign `double half();`, declared without a prototype and called
with no arguments by `main` (`Slice.unprotoDeclOk`): its contract has no
parameter (`half:0:sse`). `halfLinked` with a parameter list, or an
ellipsis, on a type without a prototype is a synthetic negative control
(the frontend gives no declaration such a type): it gives no contract. -/
def halfTy (ps : List LeanCFrontend.Ast.QualType) (v : Bool := false) : LeanCFrontend.Ast.FunType :=
  .mk (.ofType (.float .double)) ps v false

def halfMain : LeanCFrontend.Ast.FunctionBody :=
  let e (n : LeanCFrontend.Ast.ExprNode) (t : LeanCFrontend.Ast.CType) : LeanCFrontend.Ast.Expr :=
    .mk n (.ofType t) .rvalue default
  { params := #[], locals := #[],
    body := .expr (e (.call (e (.var (.global "half")) (.pointer (.ofType (.function (halfTy [])))))
      #[] (halfTy []) false) (.float .double)) }

def halfLinked (ps : List LeanCFrontend.Ast.QualType) (v : Bool := false) : C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ scaleUnit with
      functions := #[scaleDecl "half" (halfTy ps v) none, scaleDecl "main" (.mk (.ofType (.int .int)) [] false true) (some halfMain)] }] }

/-- `double half();` declared and not used (`main` calls `scale`, which
it does not declare), and `halfLinked []` with a second unit defining
`half`: neither gives `half` a contract. -/
def halfUnused : C.Linked :=
  { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ scaleUnit with
      functions := #[scaleDecl "half" (halfTy []) none, scaleDecl "main" (.mk (.ofType (.int .int)) [] false true) (some scaleMain)] }] }

def halfDefined : C.Linked :=
  { halfLinked [] with
    units := (halfLinked []).units ++
      [{ scaleUnit with functions := #[scaleDecl "half" (.mk (.ofType (.float .double)) [] false true) (some halfMain)] }] }

/-- `static double half() { ... }`, called by `main`: an internal
definition without a prototype gives no contract. -/
def halfStatic : C.Linked :=
  { halfLinked [] with
    units := [{ scaleUnit with
      functions := #[{ scaleDecl "half" (halfTy []) (some halfMain) with linkage := .internal },
        scaleDecl "main" (.mk (.ofType (.int .int)) [] false true) (some halfMain)] }] }

theorem protos_sse_checked : True := by
  run_tac expectEq (protosOf scaleLinked) [scaleProto]
  run_tac expectEq (protosOf mixLinked) [{ name := "mix", arity := 1, sse := 1, sseRet := true }]
  run_tac expectEq (protosOf (halfLinked [])) [{ name := "half", arity := 0, sse := 0, sseRet := true }]
  run_tac expectEq (protosOf (halfLinked [.ofType (.int .int)])) []
  run_tac expectEq (protosOf (halfLinked [] true)) []
  run_tac expectEq ((protosOf halfUnused).filter (·.name == "half")) []
  run_tac expectEq (protosOf halfDefined) []
  run_tac expectEq (protosOf halfStatic) []
  trivial

/-- `checkFile` reports the SSE bound's problems (`sseProblems`) once the
model is built, beside the link model's INTEGER bound. -/
theorem checkFile_sse {b : ByteArray} {listing : String} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {start : Option Label} {iface : Option Open.Iface} {protos : List ForeignFn} {f : Elf.File}
    {R : RawImage} {ps : List Problem} {L : Linked} (hf : Elf.parse b = .ok f) (hR : f.toRawImage = .ok R)
    (hm : modelFast f R units foreign envRet = .ok (ps, L)) {p : Problem} (hp : p ∈ sseProblems foreign) :
    p ∈ checkFile b listing units foreign envRet start iface protos := by
  simp only [checkFile, hf, hR, bind, Except.bind, Except.map, hm, List.mem_append]
  simp [hp]

/-- `checkFile` reports the arity problems of the contracts against the
prototypes it is given, whether or not it is given the interface
(#558's second review: `protos` without `iface`). -/
theorem checkFile_arity {b : ByteArray} {listing : String} {units : List CompiledUnit} {foreign : List ForeignFn}
    {envRet : Label} {start : Option Label} {protos : List ForeignFn} {f : Elf.File} {R : RawImage}
    {ps : List Problem} {L : Linked} (hf : Elf.parse b = .ok f) (hR : f.toRawImage = .ok R)
    (hm : modelFast f R units foreign envRet = .ok (ps, L)) {p : Problem} (hp : p ∈ arityProblems protos foreign) :
    p ∈ checkFile b listing units foreign envRet start none protos := by
  simp only [checkFile, hf, hR, bind, Except.bind, Except.map, hm, List.mem_append]
  simp [hp]

/-- With `get:1` against `int get(void)`, the arity problem is among
`checkFile`'s without the interface. -/
theorem checkFile_arity_get {b : ByteArray} {listing : String} {units : List CompiledUnit} {envRet : Label}
    {start : Option Label} {f : Elf.File} {R : RawImage} {ps : List Problem} {L : Linked}
    (hf : Elf.parse b = .ok f) (hR : f.toRawImage = .ok R)
    (hm : modelFast f R units [{ name := "get", arity := 1 }] envRet = .ok (ps, L)) :
    Problem.arity "get" { name := "get", arity := 1 } { name := "get", arity := 0 } ∈
      checkFile b listing units [{ name := "get", arity := 1 }] envRet start none getProtos :=
  checkFile_arity hf hR hm (by
    rw [show arityProblems getProtos [{ name := "get", arity := 1 }] =
      [.arity "get" { name := "get", arity := 1 } { name := "get", arity := 0 }] from rfl]
    exact List.mem_singleton_self _)

/-- Issue #116: `checkFile` runs the link model with a merge sort
(`modelFast`, `foreignPiecesFast`, `sortByFast`) and the boundary's, the
exports' and the dynamic loader's checks with the labels' map
(`imageProblemsFast`), not the specifications (`model`, `Link.sortBy`,
`imageProblems`, `Linked.addr`), which `modelFast_eq` and
`imageProblemsFast_eq` prove them equal to; the map is still built once.
The address checks build no map of their own. The merge sort is
`List.mergeSort`, agrees with `sortBy`, stably, and sorts 20000 labels in
ascending order (the insertion sort's worst case) and in descending
order. -/
theorem image_fast_sort : True := by
  run_tac do
    let some v := (← Lean.getConstInfo ``checkFile).value? | Lean.throwError "no value"
    let c := v.getUsedConstants
    expectEq ([``modelFast, ``imageProblemsFast, ``model, ``imageProblems].map c.contains) [true, true, false, false]
    expectEq (constCount ``labelMap v) 1
    for n in [``modelFast, ``foreignPiecesFast] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      expectEq (n, [``foreignPieces, ``Link.sortBy].map v.getUsedConstants.contains) (n, [false, false])
    let some v := (← Lean.getConstInfo ``imageProblemsFast).value? | Lean.throwError "no value"
    expectEq ([``Linked.addr, ``boundaryProblems, ``exportProblems, ``dynamicProblems].map v.getUsedConstants.contains)
      [false, false, false, false]
    -- The shared bodies use only their callbacks: neither the insertion sort
    -- nor the specification's foreign pieces in `modelWith`, and no
    -- `Linked.addr` in the address-parametrised checks.
    for n in [``modelWith, ``boundaryProblemsWith, ``exportProblemsWith, ``dynamicProblemsWith] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      expectEq (n, [``foreignPieces, ``Link.sortBy, ``Linked.addr].map v.getUsedConstants.contains)
        (n, [false, false, false])
    -- The address checks use the map they are given, not one built again
    -- (Codex on e32bc234).
    for n in [``imageProblemsFast, ``boundaryProblemsWith, ``exportProblemsWith, ``dynamicProblemsWith] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      expectEq (n, constCount ``labelMap v) (n, 0)
    -- The interface's fit uses the map's addresses (#558's first review:
    -- `declsFit` (e) resolves every label our pieces mention).
    expectEq ([``addrOfMap, ``ifaceProblems].map c.contains) [true, true]
    -- The recorded ranges of (f) too, by `objRangesNamed`, not `Open.objRanges`, which looks each
    -- label up by `Linked.addr` (code round 1 of #1076, P3-1).
    for n in [``ifaceProblems, ``declsFitWith, ``declsFitFast, ``funFits, ``textFunLabels, ``objRangesNamed] do
      let some v := (← Lean.getConstInfo n).value? | Lean.throwError "no value"
      expectEq (n, [``Linked.addr, ``Open.addrNat, ``Open.declsFit, ``Open.objRanges].map v.getUsedConstants.contains)
        (n, [false, false, false, false])
    -- Clause (c) is checked in one pass over the pieces (`declsFitFast`,
    -- `funFits`), not by a search of them per name (#558's second review).
    let some v := (← Lean.getConstInfo ``ifaceProblems).value? | Lean.throwError "no value"
    expectEq ([``declsFitFast, ``funFits, ``declsFitWith].map v.getUsedConstants.contains) [true, true, false]
    -- The fast sort is the merge sort, not the insertion sort.
    let some v := (← Lean.getConstInfo ``sortByFast).value? | Lean.throwError "no value"
    expectEq ([``List.mergeSort, ``Link.sortBy].map v.getUsedConstants.contains) [true, false]
  run_tac do
    let l : List (String × Nat) := [("a", 3), ("b", 1), ("c", 3), ("d", 0), ("e", 1)]
    expectEq (sortByFast (·.2) l) (Link.sortBy (·.2) l)
    expectEq ((sortByFast (·.2) l).map (·.1)) ["d", "b", "e", "a", "c"]
    -- Ascending keys: the insertion sort's worst case (its right fold
    -- inserts each key at the end of the sorted rest), and descending.
    let up : List (String × Nat) := (List.range 20000).map fun i => (s!"f{i}", i)
    expectEq ((sortByFast (·.2) up).map (·.2)) (List.range 20000)
    expectEq ((sortByFast (·.2) up.reverse).map (·.2)) (List.range 20000)
  trivial

/-! ### Shared objects (milestone 6, PIC PR 4a)

docs/design/CODE-MODELS.md, section 10. `sharedExportProblems` on the
linking fixture (`fixtureL`: `main`, a function of ours at `0x401000` in
`.text`, `counter` an object of ours at `0x403000`, `helper` foreign at
`0x401010`) with a hand-made shared object `soF` whose dynamic symbol
table is entry 0 and `d`. It has no lookup table, so an export that
passes every other rule is refused last, by glibc's lookup. -/

def soF (dyn : List Elf.Symbol) (shared : Bool := true) (sections : List Elf.Section := [])
    (bytes : ByteArray := ByteArray.empty) (segments : List Elf.Segment := []) (dynamic : List (Nat × Nat) := []) :
    Elf.File :=
  let header : Elf.Header :=
    { type := if shared then 3 else 2, entry := 0, phoff := 0, shoff := 0, phnum := 0, shnum := 0, shstrndx := 0 }
  { bytes := bytes, header := header, segments := segments, sections := sections, symbols := [], hasSymtab := true,
    relocs := [], dynsyms := dyn, dynamic := dynamic }

/-- A PIE's program interpreter and a loadable segment aligned to 2 MiB. -/
def soPieLoads : List Elf.Segment :=
  [{ index := 0, type := Elf.PT_INTERP, flags := 4, offset := 0, vaddr := 0, filesz := 0, memsz := 0, align := 1 },
   { index := 1, type := Elf.PT_LOAD, flags := 4, offset := 0, vaddr := 0, filesz := 0, memsz := 0x1000, align := 0x200000 }]

def soSym0 : Elf.Symbol := { index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 }

def soSym (name : String) (value : Nat) (bind : Nat := 1) (type : Nat := 2) (shndx : Nat := 1) (other : Nat := 0)
    (index : Nat := 1) : Elf.Symbol :=
  { index, name, value, size := 0, bind, type, shndx, other }

def soUnits : List CompiledUnit := [{ name := "a", pieces := [], defs := unitA.defs }]

/-- `counter` taken for a function of ours (an export that is not in our code). -/
def soUnitsCounterFn : List CompiledUnit :=
  [{ name := "a", pieces := [], defs := unitA.defs.map fun d => if d.name == "counter" then { d with func := true } else d }]

/-- A `.gnu.version` table at 0 giving entry 1 the half-word `v`
(`soVersymBytes`), allocated, as `DT_VERSYM` names it (`soVersymTag`). -/
def soVersym : Elf.Section :=
  { index := 1, name := ".gnu.version", type := Elf.SHT_GNU_VERSYM, flags := 2, addr := 0, offset := 0, size := 4,
    link := 0, info := 0, entsize := 2 }

def soVersymBytes (v : Nat) : ByteArray := ⟨#[0, 0, (v % 256).toUInt8, (v / 256).toUInt8]⟩

def soVersymTag : List (Nat × Nat) := [(0x6ffffff0, 0)]

def soWhy (d : Elf.Symbol) (units : List CompiledUnit := soUnits)
    (shared : Bool := true) (sections : List Elf.Section := []) (bytes : ByteArray := ByteArray.empty)
    (dynamic : List (Nat × Nat) := []) : List String :=
  (sharedExportProblems fixtureL.addr (soF [soSym0, d] shared sections bytes (dynamic := dynamic)) fixtureL units).map
    toString

/-- A `DT_HASH` table at `0x100` (file offset 0) in which glibc's lookup
of any name reaches dynamic symbol 1 (one bucket, chain 1 then 0), and,
with `ver`, a `DT_VERSYM` table at `0x200` (offset 20) giving entry 1 the
half-word `ver`. -/
def soHashSec : Elf.Section :=
  { soVersym with name := ".hash", type := Elf.SHT_HASH, addr := 0x100, size := 20, entsize := 4 }

def soHashed (ver : Option Nat := none) : List Elf.Section × ByteArray × List (Nat × Nat) :=
  let hash := soHashSec
  let words : List Nat := [1, 2, 1, 0, 0]
  let hb : List UInt8 := words.flatMap fun x => [(x % 256).toUInt8, 0, 0, 0]
  match ver with
  | none => ([hash], ⟨hb.toArray⟩, [(4, 0x100)])
  | some v =>
    ([hash, { soVersym with index := 2, addr := 0x200, offset := 20 }],
      ⟨(hb ++ [0, 0, (v % 256).toUInt8, (v / 256).toUInt8]).toArray⟩, [(4, 0x100), (0x6ffffff0, 0x200)])

/-- `soWhy` with the lookup table of `soHashed`, so that only the rule a
symbol breaks refuses it. -/
def soWhyH (d : Elf.Symbol) (units : List CompiledUnit := soUnits)
    (ver : Option Nat := none) : List String :=
  let (secs, bytes, dynamic) := soHashed ver
  soWhy d units (sections := secs) (bytes := bytes) (dynamic := dynamic)

/-- `soUnits` with `main` a weak definition: not an export, whatever its
ELF binding. -/
def soUnitsWeakMain : List CompiledUnit :=
  [{ name := "a", pieces := [], defs := unitA.defs.map fun d => if d.name == "main" then { d with weak := true } else d }]

/-- `soUnits` with a weak definition of `helper` too, which the model's
foreign `helper` (at `0x401010`) overrides. -/
def soUnitsWeakHelper : List CompiledUnit :=
  [{ name := "a", pieces := [], defs := unitA.defs ++ [{ name := "helper", weak := true }] }]

/-- `soUnits` without `main` among its definitions (its label still has
a checked address). -/
def soUnitsNoMain : List CompiledUnit :=
  [{ name := "a", pieces := [], defs := unitA.defs.filter (·.name != "main") }]

def soLookup : String := "glibc's lookup through the hash table does not find it"
def soAbs : String :=
  "an absolute (SHN_ABS) symbol, global, weak or unique and of a type glibc's lookup returns, which glibc's loader does not move by the load bias (refused by the checker's profile, for either loader)"
def soNotFn : String := "in our pieces but not a function (only our external function definitions are exported)"
def soBind : String :=
  "not STB_GLOBAL (glibc's lookup passes over a local one, and a weak or unique export is not promised)"
def soVer : String := "not version index 1 in DT_VERSYM's table (a named version is outside the first slice)"
def soMsg (n w : String) : List String := [s!"the shared object's dynamic symbol {n}: {w}"]

/-- Each export rule, one symbol breaking it: an undefined symbol of
nonzero value (not one of value 0); an absolute symbol, global, weak or
GNU unique (anywhere, at an export's address too; not a local one); in
our pieces, any symbol not a function (an object of ours, global, local
or GNU unique), a dynamic alias, an export off its checked address, one
outside our code, a local, weak or GNU unique one, a hidden one, one
whose version in `DT_VERSYM`'s table is not 1 (a named version, the
local index 0, index 1 with the hidden bit; a table no tag names, or
an unallocated one, is not `DT_VERSYM`'s and is not read), one the interface does not list as an entry; one that passes them
all is refused by the lookup (no table here). Outside our pieces, an
unrelated ordinary definition (`helper`) carries no rule (a name of our
definitions there is `shared_exports_name`'s); nothing in an
executable. -/
theorem shared_exports : True := by
  run_tac expectEq (soWhy (soSym "main" 0x401000)) (soMsg "main" soLookup)
  run_tac (expectEq (soWhy (soSym "imp" 0x401000 (shndx := 0)))
    (soMsg "imp" "an undefined symbol of nonzero value, which glibc's lookup for dlsym can return (refused by the checker's profile)"))
  run_tac expectEq (soWhy (soSym "imp" 0 (shndx := 0))) []
  run_tac expectEq (soWhy (soSym "abs" 0x1234 (shndx := Elf.SHN_ABS) (type := 1))) (soMsg "abs" soAbs)
  run_tac expectEq (soWhy (soSym "twin" 0x401000 (shndx := Elf.SHN_ABS))) (soMsg "twin" soAbs)
  run_tac expectEq (soWhy (soSym "abs" 0x1234 (shndx := Elf.SHN_ABS) (bind := 10) (type := 1))) (soMsg "abs" soAbs)
  run_tac expectEq (soWhy (soSym "abs" 0x1234 (shndx := Elf.SHN_ABS) (bind := 2) (type := 1))) (soMsg "abs" soAbs)
  run_tac expectEq (soWhy (soSym "abs" 0x1234 (shndx := Elf.SHN_ABS) (bind := 0))) []
  -- A local absolute one at an export's address: glibc does not take it.
  run_tac expectEq (soWhy (soSym "main" 0x401000 (shndx := Elf.SHN_ABS) (bind := 0))) []
  run_tac expectEq (soWhy (soSym "counter" 0x403000 (type := 1))) (soMsg "counter" soNotFn)
  run_tac expectEq (soWhy (soSym "counter" 0x403000 (type := 1) (bind := 0))) (soMsg "counter" soNotFn)
  run_tac expectEq (soWhy (soSym "counter" 0x403000 (type := 1) (bind := 10))) (soMsg "counter" soNotFn)
  run_tac expectEq (soWhy (soSym "alias" 0x401000 (type := 0))) (soMsg "alias" soNotFn)
  run_tac (expectEq (soWhy (soSym "twin" 0x401000))
    (soMsg "twin" "not an external function definition of our units (a dynamic alias, or no definition)"))
  run_tac expectEq (soWhy (soSym "main" 0x401001)) (soMsg "main" "not at the address the check gave its definition")
  run_tac expectEq (soWhy (soSym "counter" 0x403000) (units := soUnitsCounterFn)) (soMsg "counter" "not in our code")
  run_tac expectEq (soWhy (soSym "main" 0x401000 (bind := 0))) (soMsg "main" soBind)
  run_tac expectEq (soWhy (soSym "main" 0x401000 (bind := 2))) (soMsg "main" soBind)
  run_tac expectEq (soWhy (soSym "main" 0x401000 (bind := 10))) (soMsg "main" soBind)
  run_tac expectEq (soWhy (soSym "main" 0x401000 (other := 2))) (soMsg "main" "not of default visibility")
  run_tac (expectEq (soWhy (soSym "main" 0x401000) (sections := [soVersym]) (bytes := soVersymBytes 2)
    (dynamic := soVersymTag)) (soMsg "main" soVer))
  run_tac (expectEq (soWhy (soSym "main" 0x401000) (sections := [soVersym]) (bytes := soVersymBytes 0)
    (dynamic := soVersymTag)) (soMsg "main" soVer))
  run_tac (expectEq (soWhy (soSym "main" 0x401000) (sections := [soVersym]) (bytes := soVersymBytes 0x8001)
    (dynamic := soVersymTag)) (soMsg "main" soVer))
  run_tac (expectEq (soWhy (soSym "main" 0x401000) (sections := [soVersym]) (bytes := soVersymBytes 1)
    (dynamic := soVersymTag)) (soMsg "main" soLookup))
  run_tac (expectEq (soWhy (soSym "main" 0x401000) (sections := [soVersym]) (bytes := soVersymBytes 2))
    (soMsg "main" soLookup))
  run_tac (expectEq (soWhy (soSym "main" 0x401000) (sections := [{ soVersym with flags := 0 }])
    (bytes := soVersymBytes 2) (dynamic := soVersymTag)) (soMsg "main" soLookup))
  run_tac expectEq (soWhy (soSym "helper" 0x401010)) []
  run_tac expectEq (soWhy (soSym "main" 0x401000 (bind := 0)) (shared := false)) []
  run_tac expectEq (soWhy (soSym "abs" 0x1234 (shndx := Elf.SHN_ABS)) (shared := false)) []
  run_tac expectEq (soWhy (soSym "imp" 0x401000 (shndx := 0)) (shared := false)) []
  trivial

/-- With a lookup table that finds it (`soHashed`), `main` passes every
export rule; each variation breaks one rule alone and is refused by it:
not a definition of our units, off its
checked address, not in our code, local, weak or unique, hidden, and a
version other than 1 in `DT_VERSYM`'s table (1 passes). -/
theorem shared_exports_hashed : True := by
  run_tac expectEq (soWhyH (soSym "main" 0x401000)) []
  run_tac expectEq (soWhyH (soSym "main" 0x401000) (ver := some 1)) []
  run_tac (expectEq (soWhyH (soSym "main" 0x401000) (units := soUnitsNoMain))
    (soMsg "main" "not an external function definition of our units (a dynamic alias, or no definition)"))
  -- A weak definition of ours, its ELF entry global: not an export.
  run_tac (expectEq (soWhyH (soSym "main" 0x401000) (units := soUnitsWeakMain))
    (soMsg "main" "not an external function definition of our units (a dynamic alias, or no definition)"))
  run_tac expectEq (soWhyH (soSym "main" 0x401001)) (soMsg "main" "not at the address the check gave its definition")
  run_tac expectEq (soWhyH (soSym "counter" 0x403000) (units := soUnitsCounterFn)) (soMsg "counter" "not in our code")
  run_tac expectEq (soWhyH (soSym "main" 0x401000 (bind := 0))) (soMsg "main" soBind)
  run_tac expectEq (soWhyH (soSym "main" 0x401000 (bind := 2))) (soMsg "main" soBind)
  run_tac expectEq (soWhyH (soSym "main" 0x401000 (bind := 10))) (soMsg "main" soBind)
  run_tac expectEq (soWhyH (soSym "main" 0x401000 (other := 2))) (soMsg "main" "not of default visibility")
  run_tac expectEq (soWhyH (soSym "main" 0x401000) (ver := some 2)) (soMsg "main" soVer)
  run_tac expectEq (soWhyH (soSym "main" 0x401000) (ver := some 0x8001)) (soMsg "main" soVer)
  -- Its type alone: no type, or an object.
  run_tac expectEq (soWhyH (soSym "main" 0x401000 (type := 0))) (soMsg "main" soNotFn)
  run_tac expectEq (soWhyH (soSym "main" 0x401000 (type := 1))) (soMsg "main" soNotFn)
  trivial

/-- `soF` with dynamic symbols 1 and 2 and a `DT_HASH` table whose one
chain is 1, then 2. -/
def soWhy2 (d1 d2 : Elf.Symbol) (units : List CompiledUnit := soUnits) : List String :=
  let words : List Nat := [1, 3, 1, 0, 2, 0]
  let hb : List UInt8 := words.flatMap fun x => [(x % 256).toUInt8, 0, 0, 0]
  (sharedExportProblems fixtureL.addr
    (soF [soSym0, d1, d2] (sections := [{ soHashSec with size := 24 }]) (bytes := ⟨hb.toArray⟩) (dynamic := [(4, 0x100)]))
    fixtureL units).map toString

/-- **glibc's lookup finds the export's own entry**: a local `main`
earlier on the chain ends the walk (glibc ignores the local binding and
looks no further in this object), so the global `main` after it is not
found; in the other order the global one is found and the local one is
refused for its binding. -/
theorem shared_exports_chain : True := by
  run_tac (expectEq (soWhy2 (soSym "main" 0x401000 (bind := 0)) (soSym "main" 0x401000 (index := 2)))
    (soMsg "main" soBind ++ soMsg "main" soLookup))
  run_tac (expectEq (soWhy2 (soSym "main" 0x401000) (soSym "main" 0x401000 (bind := 0) (index := 2)))
    (soMsg "main" soBind))
  trivial

/-- **A name of ours outside our pieces** is where the model has it: a
global, weak or GNU-unique `main` at foreign code (`0x401010`) is
refused; a local one there is not taken by glibc's lookup, nor is a
foreign name (`helper`) checked; a name of ours whose model winner is
foreign is checked at that winner. -/
theorem shared_exports_name : True := by
  run_tac expectEq (soWhy (soSym "main" 0x401010 (bind := 10))) (soMsg "main" "a name of our definitions, outside our pieces and not where the model has it")
  run_tac expectEq (soWhy (soSym "main" 0x401010)) (soMsg "main" "a name of our definitions, outside our pieces and not where the model has it")
  run_tac expectEq (soWhy (soSym "main" 0x401010 (bind := 2))) (soMsg "main" "a name of our definitions, outside our pieces and not where the model has it")
  run_tac expectEq (soWhy (soSym "main" 0x401010 (bind := 0))) []
  run_tac expectEq (soWhy (soSym "helper" 0x401010 (bind := 10))) []
  -- A name of ours whose model winner is foreign (our weak `helper`,
  -- overridden): at that winner it passes, elsewhere it is refused.
  run_tac expectEq (soWhy (soSym "helper" 0x401010) (units := soUnitsWeakHelper)) []
  run_tac (expectEq (soWhy (soSym "helper" 0x401011) (units := soUnitsWeakHelper))
    (soMsg "helper" "a name of our definitions, outside our pieces and not where the model has it"))
  run_tac expectEq (soWhy (soSym "main" 0x401010) (shared := false)) []
  trivial

/-- A shared object's dynamic symbols in our pieces are
`sharedExportProblems`'s, not refused as a `dynExport` (an object of
ours too, which `shared_exports` refuses); in an executable, a function
or object of ours is a `dynExport`. -/
theorem shared_dyn_export : True := by
  run_tac expectEq ((dynamicProblems (soF [soSym0, soSym "main" 0x401000]) fixtureL).map toString) []
  run_tac expectEq ((dynamicProblems (soF [soSym0, soSym "counter" 0x403000 (type := 1)]) fixtureL).map toString) []
  run_tac (expectEq ((dynamicProblems (soF [soSym0, soSym "main" 0x401000] (shared := false)) fixtureL).map toString)
    ["the dynamic symbol table defines main in our pieces: a shared library may bind to it"])
  run_tac (expectEq ((dynamicProblems (soF [soSym0, soSym "counter" 0x403000 (type := 1)] (shared := false)) fixtureL).map toString)
    ["the dynamic symbol table defines counter in our pieces: a shared library may bind to it"])
  -- A PIE (`ET_DYN` with a program interpreter) is an executable here.
  run_tac (expectEq ((dynamicProblems (soF [soSym0, soSym "main" 0x401000] (segments := soPieLoads)) fixtureL).map toString)
    ["the dynamic symbol table defines main in our pieces: a shared library may bind to it"])
  run_tac (expectEq ((dynamicProblems (soF [soSym0, soSym "counter" 0x403000 (type := 1)] (segments := soPieLoads)) fixtureL).map toString)
    ["the dynamic symbol table defines counter in our pieces: a shared library may bind to it"])
  trivial

/-- The piece ranges `sharedExportProblems` bisects (`rangesOf`,
`inRanges`): merged where they meet or overlap, empty ones dropped, each
range's bounds tested (`0x30` and `0x40` meet). -/
def soPieces : List Piece :=
  [{ foreign := false, kind := .text, base := 0x30, dirs := [blank 0x10] },
    { foreign := false, kind := .text, base := 0x10, dirs := [blank 0x10] },
    { foreign := false, kind := .text, base := 0x40, dirs := [blank 0x8] },
    { foreign := false, kind := .data, base := 0x18, dirs := [blank 0x4] },
    { foreign := false, kind := .data, base := 0x50, dirs := [] },
    { foreign := false, kind := .data, base := 0x60, dirs := [blank 0x8] }]

theorem shared_ranges : True := by
  run_tac expectEq (rangesOf soPieces) #[(0x10, 0x20), (0x30, 0x48), (0x60, 0x68)]
  run_tac (expectEq ([0xf, 0x10, 0x1f, 0x20, 0x2f, 0x30, 0x3f, 0x40, 0x47, 0x48, 0x50, 0x5f, 0x60, 0x67, 0x68].map (inRanges (rangesOf soPieces)))
    [false, true, true, false, false, true, true, true, true, false, false, false, true, true, false])
  run_tac expectEq (inRanges #[] 0) false
  trivial

/-- A shared object's entry point is not validated, and it has no startup symbol
(`entryProblemsOf`, and `loaderFileProblems`, `--loader-only`); an
executable's entry point is checked. -/
theorem shared_entry : True := by
  run_tac expectEq ((entryProblemsOf (soF []) { sections := [], symbols := [] } fixtureL none).map toString) []
  run_tac (expectEq ((entryProblemsOf (soF []) { sections := [], symbols := [] } fixtureL (some "init")).map toString)
    ["entry point: a shared object has no startup symbol (given init)"])
  run_tac (expectEq ((entryProblemsOf (soF [] (shared := false)) { sections := [], symbols := [] } fixtureL none).map toString)
    ["entry point: 0x0 is not in an executable section"])
  run_tac expectEq ((loaderFileProblems (soF []) { sections := [], symbols := [] } none).map toString) []
  run_tac (expectEq ((loaderFileProblems (soF []) { sections := [], symbols := [] } (some "_start")).map toString)
    ["entry point: a shared object has no startup symbol (given _start)"])
  trivial

/-- A shared object's bias is a multiple of the page only
(`Elf.File.biasAlign`): a piece aligned to 8192 is refused there, and in
a PIE whose loadable segments ask for 2 MiB it is not. -/
def soAlignedAt (al : Nat) : List CompiledUnit :=
  [{ name := "big", pieces := [{ kind := .data, dirs := [], align := al }], defs := [] }]

def soAligned : List CompiledUnit := soAlignedAt 8192

def soObjIface : Open.Iface := { extNames := [], objs := [("big", 8, 8192)], objAligns := [], vols := [] }
def soObjAlignIface : Open.Iface := { extNames := [], objs := [], objAligns := [("big", 8192)], vols := [] }

theorem shared_bias_align : True := by
  run_tac expectEq (soF []).biasAlign 4096
  run_tac (expectEq ((biasAlignProblems (soF [] (segments := soPieLoads.drop 1)) [] (some soObjIface)).map toString)
    ["PIE or shared object: the declared object big needs alignment 8192, which does not divide the alignment of every load bias (a PIE's: the largest of the page and its loadable segments' p_align; a shared object's: the page)"])
  run_tac (expectEq ((biasAlignProblems (soF [] (segments := soPieLoads.drop 1)) [] (some soObjAlignIface)).map toString)
    ["PIE or shared object: the declared object big needs alignment 8192, which does not divide the alignment of every load bias (a PIE's: the largest of the page and its loadable segments' p_align; a shared object's: the page)"])
  run_tac expectEq ((biasAlignProblems (soF [] (segments := soPieLoads)) [] (some soObjIface)).map toString) []
  -- The boundaries: the page passes, 0 is refused, for each of the three.
  run_tac do
    for (al, want) in [(4096, 0), (0, 1)] do
      expectEq ((biasAlignProblems (soF [] (segments := soPieLoads.drop 1)) (soAlignedAt al) none).length) want
      expectEq ((biasAlignProblems (soF [] (segments := soPieLoads.drop 1)) []
        (some { extNames := [], objs := [("big", 8, al)], objAligns := [], vols := [] })).length) want
      expectEq ((biasAlignProblems (soF [] (segments := soPieLoads.drop 1)) []
        (some { extNames := [], objs := [], objAligns := [("big", al)], vols := [] })).length) want
  run_tac expectEq ((biasAlignProblems (soF [] (segments := soPieLoads)) [] (some soObjAlignIface)).map toString) []
  run_tac (expectEq ((biasAlignProblems (soF [] (segments := soPieLoads.drop 1)) soAligned none).map toString)
    ["PIE or shared object: a piece of unit big needs alignment 8192, which does not divide the alignment of every load bias (a PIE's: the largest of the page and its loadable segments' p_align; a shared object's: the page)"])
  run_tac expectEq ((soF [] (segments := soPieLoads)).biasAlign) 0x200000
  run_tac expectEq ((biasAlignProblems (soF [] (segments := soPieLoads)) soAligned none).map toString) []
  trivial

/-- Two loadable segments, `[0, 0x1000)` and `[0x10000, 0x11000)`. -/
def soTwoLoads : List Elf.Segment :=
  [{ index := 0, type := Elf.PT_LOAD, flags := 4, offset := 0, vaddr := 0, filesz := 0, memsz := 0x1000, align := 0x1000 },
   { index := 1, type := Elf.PT_LOAD, flags := 6, offset := 0x1000, vaddr := 0x10000, filesz := 0, memsz := 0x1000, align := 0x1000 }]

/-- **`BiasOk` admits a page bias for a shared object** (ruling 1): for
this synthetic shared object, whose loadable segment asks `p_align`
`0x200000`, `BiasOk` admits the bias `0x1000`, and for its PIE
counterpart (with a program interpreter) it does not; it admits
`0x200000` for both. It rejects a shared object's bias off the page
(`0x1001`), and admits the last page bias whose segment ends at `2 ^ 47`
but not the next; with two loads, the bound holds of the second too;
and an `ET_EXEC` admits only the bias 0. -/
theorem shared_bias_ok :
    (soF [] (segments := soPieLoads.drop 1)).BiasOk 0x1000 ∧ ¬ (soF [] (segments := soPieLoads)).BiasOk 0x1000 ∧
      (soF [] (segments := soPieLoads.drop 1)).BiasOk 0x200000 ∧ (soF [] (segments := soPieLoads)).BiasOk 0x200000 ∧
      ¬ (soF [] (segments := soPieLoads.drop 1)).BiasOk 0x1001 ∧
      (soF [] (segments := soPieLoads.drop 1)).BiasOk (2 ^ 47 - 0x1000) ∧
      ¬ (soF [] (segments := soPieLoads.drop 1)).BiasOk (2 ^ 47) ∧
      (soF [] (segments := soTwoLoads)).BiasOk (2 ^ 47 - 0x11000) ∧
      ¬ (soF [] (segments := soTwoLoads)).BiasOk (2 ^ 47 - 0x2000) ∧
      (soF [] false (segments := soTwoLoads)).BiasOk 0 ∧ ¬ (soF [] false (segments := soTwoLoads)).BiasOk 0x1000 := by
  unfold Elf.File.BiasOk
  decide

/-! ### Shared objects (PIC PR 4b)

The slots, lookup metadata, initialisers and finalisers of a shared
object (docs/design/CODE-MODELS.md, section 10). -/

/-- A `PT_GNU_RELRO` over `[0x3100, 0x4100)`, which protects
`[0x3000, 0x4000)`. -/
def soRelroOddSeg : Elf.Segment :=
  { index := 3, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0x3100, vaddr := 0x3100, filesz := 0x1000, memsz := 0x1000, align := 1 }

/-- A `PT_GNU_RELRO` over `[0x3000, 0x4000)`. -/
def soRelroSeg : Elf.Segment :=
  { index := 3, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0x3000, vaddr := 0x3000, filesz := 0x1000, memsz := 0x1000, align := 1 }

/-- A read-only segment over `[0, 0x1000)`, an executable one over
`fixtureL`'s code at `0x401000`, a writable one over `[0x3000, 0x5000)`
and, with `relro`, a `PT_GNU_RELRO` over its first page. -/
def soLoadSegs (relro : Bool := true) : List Elf.Segment :=
  [{ index := 0, type := Elf.PT_LOAD, flags := 4, offset := 0, vaddr := 0, filesz := 0x1000, memsz := 0x1000, align := 0x1000 },
   { index := 1, type := Elf.PT_LOAD, flags := 5, offset := 0x1000, vaddr := 0x401000, filesz := 0x1000, memsz := 0x1000, align := 0x1000 },
   { index := 2, type := Elf.PT_LOAD, flags := 6, offset := 0x3000, vaddr := 0x3000, filesz := 0x2000, memsz := 0x2000, align := 0x1000 }] ++
  (if relro then [soRelroSeg] else [])

/-- `.dynsym` at `ds` (section 1, its string table section 2) and the
string table at `str`. -/
def soLoadSecs (ds str : Nat) : List Elf.Section :=
  [sec0, { sec0 with index := 1, name := ".dynsym", type := Elf.SHT_DYNSYM, flags := 2, addr := ds, size := 48, link := 2 },
   { sec0 with index := 2, name := ".dynstr", type := Elf.SHT_STRTAB, flags := 2, addr := str, size := 8 }]

/-- A dynamic relocation section `index`, `name`, of `relocs`. -/
def soRelaSec (index : Nat) (name : String) (relocs : List Elf.Reloc) : Elf.RelocSection :=
  { index, name, target := 0, relocs }

/-- A shared object with those segments and sections and one
`R_X86_64_JUMP_SLOT` at `slot`, for the undefined `labs`. -/
def soLoadF (slot : Nat) (ds : Nat := 0x100) (str : Nat := 0x200) (relro : Bool := true) (shared : Bool := true)
    (more : List Nat := []) (secs : List Elf.Section := []) (dynamic : List (Nat × Nat) := [])
    (segs : List Elf.Segment := []) : Elf.File :=
  let f := soF [soSym0, soSym "labs" 0 (shndx := 0)] shared (sections := soLoadSecs ds str ++ secs)
    (segments := soLoadSegs relro ++ segs) (dynamic := dynamic)
  { f with dynRelocs := [soRelaSec 7 ".rela.plt" ((slot :: more).map fun o => { offset := o, type := 7, sym := 1, addend := 0 })] }

/-- A section `name` of type `ty` at `a` of `n` bytes, allocated. -/
def soSecAt (name : String) (ty a n : Nat) : Elf.Section :=
  { sec0 with index := 3, name, type := ty, flags := 2, addr := a, size := n }

/-- A `PT_INTERP`, which makes an `ET_DYN` a PIE. -/
def soInterpSeg : Elf.Segment :=
  { index := 8, type := Elf.PT_INTERP, flags := 4, offset := 0x200, vaddr := 0x200, filesz := 28, memsz := 28, align := 1 }

/-- A read-only load of one page at `a`. -/
def soRoLoadAt (a : Nat) : Elf.Segment :=
  { index := 5, type := Elf.PT_LOAD, flags := 4, offset := a, vaddr := a, filesz := 0x1000, memsz := 0x1000, align := 0x1000 }

/-- A writable load at `a` of `n` bytes. -/
def soRwLoadAt (a n : Nat) : Elf.Segment :=
  { index := 6, type := Elf.PT_LOAD, flags := 6, offset := a, vaddr := a, filesz := n, memsz := n, align := 0x1000 }

/-- A `PT_DYNAMIC` at `a` of `0x100` file bytes and `mem` bytes in memory. -/
def soDynSegAt (a : Nat) (mem : Nat := 0x100) : Elf.Segment :=
  { index := 4, type := Elf.PT_DYNAMIC, flags := 6, offset := a, vaddr := a, filesz := 0x100, memsz := mem, align := 8 }

def soSlotMsg (a : String) : List String :=
  [s!"the R_X86_64_JUMP_SLOT slot at {a} (of labs) is not wholly on the pages the shared object's PT_GNU_RELRO range protects: " ++
    "the checker requires every slot of a shared object to be read-only after relocation (link with -z relro -z now)"]

def soMetaMsg (n lo hi : String) : List String :=
  [s!"the dynamic loader's metadata {n} at [{lo}, {hi}) has bytes on writable pages and is not wholly on the pages PT_GNU_RELRO protects"]

/-- **Every slot on the protected pages** (ruling 2): a slot inside the
`PT_GNU_RELRO` range passes; one past it, one straddling its end, one
below it, a second slot after a protected first, and any slot of a file
with no range are refused; a header over `[0x3100, 0x4100)` protects
`[0x3000, 0x4000)`, not its raw interval; and both entry points report
the slots and the metadata. An executable's slots are not
this rule's. -/
theorem shared_slots : True := by
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8)).map toString) []
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3000)).map toString) []
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x4000)).map toString) (soSlotMsg "0x4000")
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ffc)).map toString) (soSlotMsg "0x3ffc")
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (relro := false))).map toString) (soSlotMsg "0x3ff8")
  -- Below the protected pages; and every slot, not only the first.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x2ff8)).map toString) (soSlotMsg "0x2ff8")
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff0 (more := [0x4008]))).map toString) (soSlotMsg "0x4008")
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x4000 (shared := false))).map toString) []
  -- One byte past the protected pages.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff9)).map toString) (soSlotMsg "0x3ff9")
  -- The protected pages, not the header's raw interval: a header over
  -- `[0x3100, 0x4100)` protects `[0x3000, 0x4000)`.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3008 (segs := [soRelroOddSeg]) (relro := false))).map toString) []
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x4008 (segs := [soRelroOddSeg]) (relro := false))).map toString)
    (soSlotMsg "0x4008"))
  -- The full check's `dynamicProblems` and the loader's view both run it,
  -- for a slot and for the metadata (a protected slot, a writable
  -- `.dynsym`).
  run_tac (expectEq (((dynamicProblems (soLoadF 0x4000) fixtureL).map toString).filter (·.startsWith "the R_X86_64_JUMP_SLOT"))
    (soSlotMsg "0x4000"))
  run_tac (expectEq (((loaderFileProblems (soLoadF 0x4000) { sections := [], symbols := [] } none).map toString).filter
    (·.startsWith "the R_X86_64_JUMP_SLOT")) (soSlotMsg "0x4000"))
  run_tac (expectEq (((dynamicProblems (soLoadF 0x3ff8 (ds := 0x4100)) fixtureL).map toString).filter
    (·.startsWith "the dynamic loader's metadata")) (soMetaMsg ".dynsym" "0x4100" "0x4130"))
  run_tac (expectEq (((loaderFileProblems (soLoadF 0x3ff8 (ds := 0x4100)) { sections := [], symbols := [] } none).map toString).filter
    (·.startsWith "the dynamic loader's metadata")) (soMetaMsg ".dynsym" "0x4100" "0x4130"))
  -- Two headers are refused by both entry points, even with the slot and
  -- the metadata on the last one's pages.
  run_tac do
    let f := soLoadF 0x4008 (ds := 0x4100) (segs := [{ soRelroSeg with index := 9, offset := 0x4000, vaddr := 0x4000 }])
    expectEq ((sharedLoadProblems f).map toString) []
    expectEq (((dynamicProblems f fixtureL).map toString).filter (·.startsWith "the file has")) [toString (Problem.relroMultiple 2)]
    expectEq (((loaderFileProblems f { sections := [], symbols := [] } none).map toString).filter (·.startsWith "the file has"))
      [toString (Problem.relroMultiple 2)]
  -- A slot in the first of two relocation sections.
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x4000 with dynRelocs := (soLoadF 0x4000).dynRelocs ++
      [soRelaSec 8 ".rela.dyn" [{ offset := 0x3ff0, type := 6, sym := 1, addend := 0 }]] }).map toString) (soSlotMsg "0x4000"))
  -- No slot and no `PT_GNU_RELRO`: writable metadata is still refused,
  -- by both entry points.
  run_tac do
    let f := { soLoadF 0x3ff8 (ds := 0x4100) (relro := false) with dynRelocs := [] }
    expectEq ((sharedLoadProblems f).map toString) (soMetaMsg ".dynsym" "0x4100" "0x4130")
    expectEq (((dynamicProblems f fixtureL).map toString).filter (·.startsWith "the dynamic loader's metadata"))
      (soMetaMsg ".dynsym" "0x4100" "0x4130")
    expectEq (((loaderFileProblems f { sections := [], symbols := [] } none).map toString).filter
      (·.startsWith "the dynamic loader's metadata")) (soMetaMsg ".dynsym" "0x4100" "0x4130")
  -- A bad first slot before a protected second.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x2ff8 (more := [0x3ff8]))).map toString) (soSlotMsg "0x2ff8")
  -- A header that protects no page (`[0x3dc8, 0x3ed0)`) protects nothing,
  -- by both entry points.
  run_tac do
    let f := soLoadF 0x3ff8 (relro := false)
      (segs := [{ soRelroSeg with offset := 0x3dc8, vaddr := 0x3dc8, filesz := 0x108, memsz := 0x108 }])
    expectEq ((sharedLoadProblems f).map toString) (soSlotMsg "0x3ff8")
    expectEq (((dynamicProblems f fixtureL).map toString).filter (·.startsWith "the R_X86_64_JUMP_SLOT")) (soSlotMsg "0x3ff8")
    expectEq (((loaderFileProblems f { sections := [], symbols := [] } none).map toString).filter
      (·.startsWith "the R_X86_64_JUMP_SLOT")) (soSlotMsg "0x3ff8")
  -- Writable metadata in the first of two writable loads.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (ds := 0x4100) (segs := [soRwLoadAt 0x6000 0x100]))).map toString)
    (soMetaMsg ".dynsym" "0x4100" "0x4130"))
  -- An unprotected slot whose symbol is `STT_NOTYPE`; an unprotected
  -- slot between two protected ones.
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x4000 with
      dynsyms := (soLoadF 0x4000).dynsyms.map fun d => if d.index == 1 then { d with type := 0 } else d }).map toString)
    (soSlotMsg "0x4000"))
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff0 (more := [0x4008, 0x3ff8]))).map toString) (soSlotMsg "0x4008")
  -- A slot one byte below the protected pages.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x2fff)).map toString) (soSlotMsg "0x2fff")
  -- An unprotected slot of an `STT_OBJECT` symbol.
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x4000 with
      dynsyms := (soLoadF 0x4000).dynsyms.map fun d => if d.index == 1 then { d with type := 1 } else d }).map toString)
    (soSlotMsg "0x4000"))
  -- The loader's view reports writable initialiser and finaliser tables.
  run_tac (expectEq (((loaderFileProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x4800), (27, 8), (26, 0x4810), (28, 8)])) { sections := [], symbols := [] } none).map toString).filter
    (·.startsWith "the dynamic loader's metadata")) (soMetaMsg "DT_INIT_ARRAY" "0x4800" "0x4808" ++ soMetaMsg "DT_FINI_ARRAY" "0x4810" "0x4818"))
  -- The full check reports them too, each array alone.
  run_tac do
    for (t, tsz, nm) in [(25, 27, "DT_INIT_ARRAY"), (26, 28, "DT_FINI_ARRAY")] do
      expectEq (((dynamicProblems (soLoadF 0x3ff8 (dynamic := [(t, 0x4800), (tsz, 8)])) fixtureL).map toString).filter
        (·.startsWith "the dynamic loader's metadata")) (soMetaMsg nm "0x4800" "0x4808")
  -- The loader's view, each array alone.
  run_tac do
    for (t, tsz, nm) in [(25, 27, "DT_INIT_ARRAY"), (26, 28, "DT_FINI_ARRAY")] do
      expectEq (((loaderFileProblems (soLoadF 0x3ff8 (dynamic := [(t, 0x4800), (tsz, 8)])) { sections := [], symbols := [] } none).map toString).filter
        (·.startsWith "the dynamic loader's metadata")) (soMetaMsg nm "0x4800" "0x4808")
  -- Each lookup and version table, the string table and the dynamic
  -- section, writable, through both entry points.
  run_tac do
    let viaBoth (f : Elf.File) (want : List String) : Lean.Elab.Tactic.TacticM Unit := do
      expectEq (((dynamicProblems f fixtureL).map toString).filter (·.startsWith "the dynamic loader's metadata")) want
      expectEq (((loaderFileProblems f { sections := [], symbols := [] } none).map toString).filter
        (·.startsWith "the dynamic loader's metadata")) want
    for (nm, ty) in [(".hash", Elf.SHT_HASH), (".gnu.hash", Elf.SHT_GNU_HASH), (".gnu.version", Elf.SHT_GNU_VERSYM),
        (".gnu.version_d", Elf.SHT_GNU_VERDEF), (".gnu.version_r", Elf.SHT_GNU_VERNEED), (".dynamic", Elf.SHT_DYNAMIC)] do
      viaBoth (soLoadF 0x3ff8 (secs := [soSecAt nm ty 0x4300 16])) (soMetaMsg nm "0x4300" "0x4310")
    viaBoth (soLoadF 0x3ff8 (str := 0x4200)) (soMetaMsg ".dynstr" "0x4200" "0x4208")
  -- `PT_DYNAMIC` before another header, by both entry points.
  run_tac do
    let f := soLoadF 0x3ff8 (secs := [soSecAt ".dynamic" Elf.SHT_DYNAMIC 0x3f00 0x100])
      (segs := [soDynSegAt 0x3f00 (mem := 0x108), { soRwLoadAt 0 0x1000 with index := 9, type := Elf.PT_GNU_STACK, filesz := 0, memsz := 0, flags := 4, align := 16 }])
    expectEq ((sharedLoadProblems f).map toString) (soMetaMsg "PT_DYNAMIC" "0x3f00" "0x4008")
    expectEq (((loaderFileProblems f { sections := [], symbols := [] } none).map toString).filter
      (·.startsWith "the dynamic loader's metadata")) (soMetaMsg "PT_DYNAMIC" "0x3f00" "0x4008")
    expectEq (((dynamicProblems f fixtureL).map toString).filter
      (·.startsWith "the dynamic loader's metadata")) (soMetaMsg "PT_DYNAMIC" "0x3f00" "0x4008")
  -- A slot in the second of two relocation sections.
  run_tac do
    let rs := soRelaSec 8 ".rela.dyn" [{ offset := 0x3ff0, type := 6, sym := 1, addend := 0 }]
    expectEq ((sharedLoadProblems { soLoadF 0x4000 with dynRelocs := rs :: (soLoadF 0x4000).dynRelocs }).map toString)
      (soSlotMsg "0x4000")
  -- A slot is found by its type, whatever its relocation section's name.
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x4000 with
      dynRelocs := (soLoadF 0x4000).dynRelocs.map fun rs => { rs with name := ".rela.other" } }).map toString) (soSlotMsg "0x4000"))
  trivial

/-- **The loader metadata meets no writable page, or is wholly protected**: `.dynsym` and its string
table in a read-only segment, or on the protected pages, pass; either in
the writable segment outside them is refused (the string table only as
`.dynsym`'s: another string table there is not read by lookups); so are
each lookup and version table, the dynamic section, `PT_DYNAMIC`, a
table only partly protected, and a nonempty initialiser or finaliser
table (an empty one is not read). -/
theorem shared_meta : True := by
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (ds := 0x3100) (str := 0x3200))).map toString) []
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (ds := 0x4100))).map toString) (soMetaMsg ".dynsym" "0x4100" "0x4130")
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (str := 0x4200))).map toString) (soMetaMsg ".dynstr" "0x4200" "0x4208")
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x3ff8 (str := 0x4200) with
      sections := (soLoadSecs 0x100 0x4200).map fun s => if s.index == 1 then { s with link := 0 } else s }).map toString) [])
  -- A hash table: `metaWritable` for any of the lookup and version types.
  -- Each lookup and version table type, and the dynamic section, in
  -- the writable segment outside the protected pages; each passes on
  -- them.
  run_tac do
    for (nm, ty) in [(".hash", Elf.SHT_HASH), (".gnu.hash", Elf.SHT_GNU_HASH), (".gnu.version", Elf.SHT_GNU_VERSYM),
        (".gnu.version_d", Elf.SHT_GNU_VERDEF), (".gnu.version_r", Elf.SHT_GNU_VERNEED), (".dynamic", Elf.SHT_DYNAMIC)] do
      expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt nm ty 0x4300 16]))).map toString)
        (soMetaMsg nm "0x4300" "0x4310")
      expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt nm ty 0x3300 16]))).map toString) []
  -- A table whose start is protected and whose tail is not.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".gnu.hash" Elf.SHT_GNU_HASH 0x3ff8 16]))).map toString)
    (soMetaMsg ".gnu.hash" "0x3ff8" "0x4008"))
  -- `PT_DYNAMIC`, and the nonempty initialiser and finaliser tables.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (segs := [soDynSegAt 0x4400]))).map toString)
    (soMetaMsg "PT_DYNAMIC" "0x4400" "0x4500"))
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (segs := [soDynSegAt 0x3400]))).map toString) []
  -- Its memory extent, not its file extent: `p_filesz` ends at the
  -- protected pages' end, `p_memsz` past it.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (segs := [soDynSegAt 0x3f00]))).map toString) []
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (segs := [soDynSegAt 0x3f00 (mem := 0x108)]))).map toString)
    (soMetaMsg "PT_DYNAMIC" "0x3f00" "0x4008"))
  -- With a `.dynamic` section over its file extent: `PT_DYNAMIC` still counts.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".dynamic" Elf.SHT_DYNAMIC 0x3f00 0x100])
      (segs := [soDynSegAt 0x3f00 (mem := 0x108)]))).map toString)
    (soMetaMsg "PT_DYNAMIC" "0x3f00" "0x4008"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x4800), (27, 8), (26, 0x3800), (28, 8)]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x4800" "0x4808"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(26, 0x4800), (28, 16)]))).map toString)
    (soMetaMsg "DT_FINI_ARRAY" "0x4800" "0x4810"))
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x4800), (27, 0)]))).map toString) []
  -- A protected initialiser table and a writable finaliser table.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x3800), (27, 8), (26, 0x4800), (28, 8)]))).map toString)
    (soMetaMsg "DT_FINI_ARRAY" "0x4800" "0x4808"))
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (ds := 0x4100) (shared := false))).map toString) []
  -- One-byte boundaries: a one-byte string table; `PT_DYNAMIC` one
  -- byte past the protected pages; arrays of one byte; an array whose
  -- first byte is the writable load's last, and one whose last byte is
  -- the writable load's first.
  run_tac do
    let f := soLoadF 0x3ff8
    let f : Elf.File := { f with sections := f.sections.map fun s => if s.index == 2 then { s with addr := 0x4100, size := 1 } else s }
    expectEq ((sharedLoadProblems f).map toString) (soMetaMsg ".dynstr" "0x4100" "0x4101")
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (segs := [soDynSegAt 0x3f00 (mem := 0x101)]))).map toString)
    (soMetaMsg "PT_DYNAMIC" "0x3f00" "0x4001"))
  run_tac do
    for (t, tsz, nm) in [(25, 27, "DT_INIT_ARRAY"), (26, 28, "DT_FINI_ARRAY")] do
      expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(t, 0x4800), (tsz, 1)]))).map toString) (soMetaMsg nm "0x4800" "0x4801")
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(26, 0x4fff), (28, 8)]))).map toString)
    (soMetaMsg "DT_FINI_ARRAY" "0x4fff" "0x5007"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x2ff9), (27, 8)]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x2ff9" "0x3001"))
  -- A table ending one byte past the protected pages.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".gnu.hash" Elf.SHT_GNU_HASH 0x3ff0 0x11]))).map toString)
    (soMetaMsg ".gnu.hash" "0x3ff0" "0x4001"))
  -- Read-only tables exactly next to the writable pages `[0x3000, 0x5000)`.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".gnu.hash" Elf.SHT_GNU_HASH 0x2ff0 0x10])
    (segs := [soRoLoadAt 0x2000]))).map toString) [])
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".gnu.hash" Elf.SHT_GNU_HASH 0x5000 0x10])
    (segs := [soRoLoadAt 0x5000]))).map toString) [])
  -- A writable load's mapped pages, not its declared bytes: one at
  -- `0x7100` maps `[0x7000, 0x8000)`; and an empty one at an unaligned
  -- `0x6008` still maps its page.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x7008), (27, 8)]) (segs := [soRwLoadAt 0x7100 0x100]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x7008" "0x7010"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x6010), (27, 8)]) (segs := [soRwLoadAt 0x6008 0]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x6010" "0x6018"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x6010), (27, 8)]) (segs := [soRwLoadAt 0x6000 0]))).map toString)
    [])
  -- Just inside each end of a writable load: `[0x4ff0, 0x5000)` in the
  -- base one, `[0x7000, 0x7008)` at the start of one at `0x7000`.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x4ff0), (27, 16)]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x4ff0" "0x5000"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x7000), (27, 8)]) (segs := [soRwLoadAt 0x7000 0x100]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x7000" "0x7008"))
  -- A load's memory pages, not its file pages: `p_memsz` reaches a page
  -- past `p_filesz`.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x9008), (27, 8)])
      (segs := [{ soRwLoadAt 0x8000 0x100 with memsz := 0x1100 }]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x9008" "0x9010"))
  -- An empty finaliser table on writable pages is not metadata either.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(26, 0x4800), (28, 0)]))).map toString) []
  -- A PIE (`ET_DYN` with `PT_INTERP`) is not this rule's: its
  -- unprotected slot and writable metadata pass here.
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x4000 (ds := 0x4100) (segs := [soInterpSeg]))).map toString) []
  -- An aligned empty load has no page, even inside a range across it.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x5ff8), (27, 16)]) (segs := [soRwLoadAt 0x6000 0]))).map toString)
    [])
  -- A file with no `JUMP_SLOT` still has its metadata checked, by both
  -- entry points.
  run_tac (expectEq (((loaderFileProblems { soLoadF 0x3ff8 (ds := 0x4100) with dynRelocs := [] } { sections := [], symbols := [] } none).map toString).filter
    (·.startsWith "the dynamic loader's metadata")) (soMetaMsg ".dynsym" "0x4100" "0x4130"))
  run_tac (expectEq (((dynamicProblems { soLoadF 0x3ff8 (ds := 0x4100) with dynRelocs := [] } fixtureL).map toString).filter
    (·.startsWith "the dynamic loader's metadata")) (soMetaMsg ".dynsym" "0x4100" "0x4130"))
  -- Only `JUMP_SLOT` fields must be protected: a `GLOB_DAT` and a
  -- symbolic `R_X86_64_64` in writable storage outside it pass.
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x3ff8 with dynRelocs := (soLoadF 0x3ff8).dynRelocs ++
      [soRelaSec 8 ".rela.dyn" [{ offset := 0x4800, type := 6, sym := 1, addend := 0 }, { offset := 0x4808, type := 1, sym := 1, addend := 0 }]] }).map toString)
    [])
  -- The protected pages of a header over `[0x3100, 0x4100)`: a table
  -- below `0x3100` passes, one at `0x4010` inside the header does not.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (ds := 0x3008) (segs := [soRelroOddSeg]) (relro := false))).map toString)
    [])
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (ds := 0x4010) (segs := [soRelroOddSeg]) (relro := false))).map toString)
    (soMetaMsg ".dynsym" "0x4010" "0x4040"))
  -- The tables by type (and `.dynsym`'s link), not by name.
  run_tac do
    for ty in [Elf.SHT_DYNSYM, Elf.SHT_HASH, Elf.SHT_GNU_HASH, Elf.SHT_GNU_VERSYM, Elf.SHT_GNU_VERDEF, Elf.SHT_GNU_VERNEED,
        Elf.SHT_DYNAMIC] do
      expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".other" ty 0x4300 16]))).map toString)
        (soMetaMsg ".other" "0x4300" "0x4310")
  run_tac (expectEq ((sharedLoadProblems { soLoadF 0x3ff8 (str := 0x4200) with
      sections := (soLoadSecs 0x100 0x4200).map fun s => if s.index == 2 then { s with name := ".strs" } else s }).map toString)
    (soMetaMsg ".strs" "0x4200" "0x4208"))
  -- A table section that is not allocated, or empty, has no bytes there.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [{ soSecAt ".hash" Elf.SHT_HASH 0x4300 16 with flags := 0 }]))).map toString)
    [])
  run_tac expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".hash" Elf.SHT_HASH 0x4300 0]))).map toString) []
  -- Only writable loads count: a writable `PT_GNU_STACK` over
  -- `[0, 0x1000)` leaves `.dynsym` at `0x100` read-only.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8
    (segs := [{ soRwLoadAt 0 0x1000 with index := 9, type := Elf.PT_GNU_STACK, filesz := 0, align := 16 }]))).map toString) [])
  -- A writable `.dynstr` between two read-only tables in section order;
  -- a writable table in the middle one of three writable loads.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (str := 0x4200) (secs := [soSecAt ".gnu.hash" Elf.SHT_GNU_HASH 0x400 16]))).map toString)
    (soMetaMsg ".dynstr" "0x4200" "0x4208"))
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (secs := [soSecAt ".gnu.hash" Elf.SHT_GNU_HASH 0x6010 16])
      (segs := [soRwLoadAt 0x6000 0x100, soRwLoadAt 0x8000 0x100]))).map toString)
    (soMetaMsg ".gnu.hash" "0x6010" "0x6020"))
  -- A range whose ends are both on read-only pages, across a writable
  -- load; a 9-byte table whose last byte is past the protected pages.
  run_tac do
    let f := soLoadF 0x3ff8 (relro := false) (dynamic := [(26, 0x2ff8), (28, 0x1010)])
    let f : Elf.File := { f with segments := [soRoLoadAt 0x2000, soRwLoadAt 0x3000 0x1000, { soRoLoadAt 0x4000 with index := 7 }] }
    expectEq (((sharedLoadProblems f).map toString).filter (·.startsWith "the dynamic loader's metadata"))
      (soMetaMsg "DT_FINI_ARRAY" "0x2ff8" "0x4008")
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(26, 0x3ff8), (28, 9)]))).map toString)
    (soMetaMsg "DT_FINI_ARRAY" "0x3ff8" "0x4001"))
  -- A range from the writable pages into a read-only load, for both
  -- tables.
  run_tac do
    for (t, tsz, nm) in [(25, 27, "DT_INIT_ARRAY"), (26, 28, "DT_FINI_ARRAY")] do
      expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(t, 0x4ff8), (tsz, 16)]) (segs := [soRoLoadAt 0x5000]))).map toString)
        (soMetaMsg nm "0x4ff8" "0x5008")
  -- A range from a read-only load into the protected pages meets the
  -- writable load and is not wholly protected.
  run_tac (expectEq ((sharedLoadProblems (soLoadF 0x3ff8 (dynamic := [(25, 0x2ff8), (27, 16)]) (segs := [soRoLoadAt 0x2000]))).map toString)
    (soMetaMsg "DT_INIT_ARRAY" "0x2ff8" "0x3008"))
  trivial

/-- A writable `.init_array` at `0x3000` of `n` bytes. -/
def soInitArraySec (n : Nat) : Elf.Section :=
  { sec0 with index := 2, name := ".init_array", type := 14, flags := 3, addr := 0x3000, size := n }

/-- Allocated executable code at `[0x400ff0, 0x401000)`, foreign, just
before our `main`. -/
def soExecBefore : Elf.Section :=
  { sec0 with index := 4, name := ".plt", type := 1, flags := 6, addr := 0x400ff0, size := 0x10 }

/-- An executable load over `soExecBefore`'s page `[0x400000, 0x401000)`. -/
def soExecLoadBefore : Elf.Segment :=
  { index := 7, type := Elf.PT_LOAD, flags := 5, offset := 0, vaddr := 0x400000, filesz := 0x1000, memsz := 0x1000, align := 0x1000 }

/-- A section `.init_array.0` at `0x2ff0` of 16 bytes, just before
`soInitArraySec`. -/
def soInitBeforeSec : Elf.Section :=
  { sec0 with index := 5, name := ".init_array.0", type := 14, flags := 3, addr := 0x2ff0, size := 0x10 }

/-- An executable section at `0x5000` that is not allocated
(`SHF_EXECINSTR` without `SHF_ALLOC`). -/
def soNoAllocExec : Elf.Section :=
  { sec0 with index := 3, name := ".noalloc", type := 1, flags := 4, addr := 0x5000, size := 0x10 }

/-- Allocated data, not `SHF_EXECINSTR`, at `0x401800` inside the
executable load over `[0x401000, 0x402000)`. -/
def soDataOnExec : Elf.Section :=
  { sec0 with index := 6, name := ".rodata", type := 1, flags := 2, addr := 0x401800, size := 0x10 }

/-- An allocated executable `SHT_NOBITS` section at `0x6000`, and a
writable one at `0x7000`: no file contents. -/
def soExecNobits : Elf.Section :=
  { sec0 with index := 7, name := ".xbss", type := 8, flags := 6, addr := 0x6000, size := 0x10 }
def soDataNobits : Elf.Section :=
  { sec0 with index := 8, name := ".bss", type := 8, flags := 3, addr := 0x7000, size := 0x10 }

/-- A writable section at `0x7800` with file contents that is not
allocated (`soDataNoAlloc`); a writable `SHT_PROGBITS` section at
`0x7c00` (`soProgbitsAt7c`). -/
def soProgbitsAt7c : Elf.Section :=
  { sec0 with index := 12, name := ".data.cb", type := 1, flags := 3, addr := 0x7c00, size := 0x10 }

def soDataNoAlloc : Elf.Section :=
  { sec0 with index := 11, name := ".noalloc.data", type := 1, flags := 1, addr := 0x7800, size := 0x10 }

/-- A writable section over `[0x402ff0, 0x403010)`, across our data
piece at `0x403000`. -/
def soAcrossData : Elf.Section :=
  { sec0 with index := 9, name := ".data.x", type := 1, flags := 3, addr := 0x402ff0, size := 0x20 }

/-- A shared object for `initFiniProblems`: `fixtureL`'s `.text`
(`textSec`, `main` ours at `0x401000`, `helper` foreign at `0x401010`),
a writable `.init_array` at `0x3000` of `n` bytes, the tags `tags`, and
the relative relocations at `(offset, addend)` `rel`. -/
def soInitF (tags : List (Nat × Nat)) (rel : List (Nat × Int) := []) (n : Nat := 16) (shared : Bool := true)
    (sym : List (Nat × Int) := []) (more : List Elf.Section := []) (segs : List Elf.Segment := []) : Elf.File :=
  let f := soF [soSym0, soSym "helper" 0x401010] shared (segments := soLoadSegs ++ segs)
    (sections := [sec0, textSec, soInitArraySec n] ++ more)
    (dynamic := tags)
  { f with dynRelocs := [soRelaSec 8 ".rela.dyn" ((rel.map fun (o, v) => { offset := o, type := 8, sym := 0, addend := v }) ++
      sym.map fun (o, v) => { offset := o, type := 1, sym := 1, addend := v })] }

def soInitWhy (f : Elf.File) : List String := (initFiniProblems f fixtureL).map toString

/-- `fixtureL` with a second text piece of ours, a copy of `main` at
`0x401100`, in `soTextB`. -/
def soTwoTextL : Linked :=
  { fixtureL with pieces := fixtureL.pieces ++
      ((fixtureL.pieces.filter fun p => !p.foreign && p.kind == .text).map fun p => { p with base := 0x401100 }) }

/-- An executable section `[0x401100, 0x401120)` for `soTwoTextL`'s second piece. -/
def soTextB : Elf.Section :=
  { sec0 with index := 10, name := ".text.b", type := 1, flags := 6, addr := 0x401100, size := 0x20 }

def soInitMsg (w why : String) : List String := [s!"the shared object's {w}: {why}"]

/-- **The initialisers and finalisers are foreign code** (ruling 3):
`DT_INIT` and `DT_FINI` at foreign code pass, in our pieces or in no
executable section are refused; a `DT_INIT_ARRAY` whose entries are each
relocated by one relative relocation to foreign code passes; an entry
to our code, to data, of negative target, or with no relocation, a
table meeting our pieces or not inside one section, a size not a
multiple of 8 and a table without its size are refused, for both
tables; a table of size 0 passes wherever it is. An executable's are not this rule's. -/
theorem shared_init_fini : True := by
  run_tac expectEq (soInitWhy (soInitF [(12, 0x401010), (13, 0x401011)])) []
  run_tac expectEq (soInitWhy (soInitF [(12, 0x401000)])) (soInitMsg "DT_INIT" "its target 0x401000 is in our pieces")
  run_tac expectEq (soInitWhy (soInitF [(13, 0x401000)])) (soInitMsg "DT_FINI" "its target 0x401000 is in our pieces")
  run_tac expectEq (soInitWhy (soInitF [(12, 0x2000)])) (soInitMsg "DT_INIT" "its target 0x2000 is in no allocated executable section with file contents")
  -- Foreign code right before and right after our piece `main`
  -- (`[0x401000, 0x40100d)`) passes.
  run_tac expectEq (soInitWhy (soInitF [(12, 0x400fff)] (more := [soExecBefore]) (segs := [soExecLoadBefore]))) []
  run_tac expectEq (soInitWhy (soInitF [(12, 0x40100d)])) []
  run_tac expectEq (soInitWhy (soInitF [(12, 0x40100c)])) (soInitMsg "DT_INIT" "its target 0x40100c is in our pieces")
  -- A PIE's (`ET_DYN` with `PT_INTERP`) are not this rule's.
  run_tac expectEq (soInitWhy (soInitF [(12, 0x401000), (25, 0x3000)] (segs := [soInterpSeg]))) []
  -- The loader's view does not check targets or pairing: a target in
  -- no code, and a table at writable `0x4800` with no size tag (no
  -- range for the metadata check), pass it.
  run_tac (expectEq ((loaderFileProblems (soInitF [(12, 0x2000), (25, 0x4800)]) { sections := [], symbols := [] } none).map toString) [])
  -- An executable section that is not allocated is not mapped: no code.
  run_tac (expectEq (soInitWhy (soInitF [(12, 0x5000)] (more := [soNoAllocExec])))
    (soInitMsg "DT_INIT" "its target 0x5000 is in no allocated executable section with file contents"))
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 8)] [(0x3000, 0x5000)] (more := [soNoAllocExec])))
    (soInitMsg "DT_INIT_ARRAY entry 0" "its target 0x5000 is in no allocated executable section with file contents"))
  -- An executable section with no file contents is not code.
  run_tac (expectEq (soInitWhy (soInitF [(12, 0x6000)] (more := [soExecNobits])))
    (soInitMsg "DT_INIT" "its target 0x6000 is in no allocated executable section with file contents"))
  -- Data on an executable load's page is not code: the section, not the
  -- segment, decides.
  run_tac (expectEq (soInitWhy (soInitF [(12, 0x401800)] (more := [soDataOnExec])))
    (soInitMsg "DT_INIT" "its target 0x401800 is in no allocated executable section with file contents"))
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 8)] [(0x3000, 0x401800)] (more := [soDataOnExec])))
    (soInitMsg "DT_INIT_ARRAY entry 0" "its target 0x401800 is in no allocated executable section with file contents"))
  -- The first byte past `.text` (`[0x401000, 0x401020)`).
  run_tac expectEq (soInitWhy (soInitF [(13, 0x40101f)])) []
  run_tac expectEq (soInitWhy (soInitF [(13, 0x401020)])) (soInitMsg "DT_FINI" "its target 0x401020 is in no allocated executable section with file contents")
  run_tac expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 16)] [(0x3000, 0x401010), (0x3008, 0x401012)])) []
  run_tac expectEq (soInitWhy (soInitF [(26, 0x3000), (28, 16)] [(0x3000, 0x401010), (0x3008, 0x401012)])) []
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 16)] [(0x3000, 0x401010), (0x3008, 0x401000)]))
    (soInitMsg "DT_INIT_ARRAY entry 1" "its target 0x401000 is in our pieces"))
  run_tac (expectEq (soInitWhy (soInitF [(26, 0x3000), (28, 16)] [(0x3000, 0x401010)]))
    (soInitMsg "DT_FINI_ARRAY entry 1" "not relocated by exactly one R_X86_64_RELATIVE (the check needs one to fix its target at every admitted bias)"))
  -- A finaliser entry relocated to our code, to data, and to a negative
  -- addend.
  run_tac (expectEq (soInitWhy (soInitF [(26, 0x3000), (28, 8)] [(0x3000, 0x401000)]))
    (soInitMsg "DT_FINI_ARRAY entry 0" "its target 0x401000 is in our pieces"))
  run_tac (expectEq (soInitWhy (soInitF [(26, 0x3000), (28, 8)] [(0x3000, 0x3008)]))
    (soInitMsg "DT_FINI_ARRAY entry 0" "its target 0x3008 is in no allocated executable section with file contents"))
  run_tac (expectEq (soInitWhy (soInitF [(26, 0x3000), (28, 8)] [(0x3000, -8)]))
    (soInitMsg "DT_FINI_ARRAY entry 0" "a negative target -8"))
  -- A table of size 0 holds no entry: inside our pieces, it passes.
  run_tac expectEq (soInitWhy (soInitF [(25, 0x401000), (27, 0)])) []
  run_tac expectEq (soInitWhy (soInitF [(26, 0x9000), (28, 0)])) []
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 12)] [(0x3000, 0x401010)]))
    (soInitMsg "DT_INIT_ARRAY" "its size 12 is not a multiple of 8"))
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 24)] [(0x3000, 0x401010), (0x3008, 0x401010), (0x3010, 0x401010)]))
    (soInitMsg "DT_INIT_ARRAY" "the table at 0x3000 of 24 bytes is not inside one allocated section with file contents"))
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x401000), (27, 8)] (n := 16)))
    (soInitMsg "DT_INIT_ARRAY" "the table at 0x401000 meets our pieces"))
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000)]))
    (soInitMsg "DT_INIT_ARRAY" "a table without its size tag, or a size tag without its table"))
  run_tac (expectEq (soInitWhy (soInitF [(28, 8)]))
    (soInitMsg "DT_FINI_ARRAY" "a table without its size tag, or a size tag without its table"))
  run_tac expectEq (soInitWhy (soInitF [(12, 0x401000), (25, 0x3000)] (shared := false))) []
  -- Each refusal for both tables (`DT_INIT_ARRAY`, 25 and 27;
  -- `DT_FINI_ARRAY`, 26 and 28), and a symbolic `R_X86_64_64` naming
  -- foreign code (`helper`): not a relative relocation.
  run_tac do
    for (t, tsz, nm) in [(25, 27, "DT_INIT_ARRAY"), (26, 28, "DT_FINI_ARRAY")] do
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, 0x401000)])) (soInitMsg s!"{nm} entry 0" "its target 0x401000 is in our pieces")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, 0x3008)])) (soInitMsg s!"{nm} entry 0" "its target 0x3008 is in no allocated executable section with file contents")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, -8)])) (soInitMsg s!"{nm} entry 0" "a negative target -8")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)])) (soInitMsg s!"{nm} entry 0" "not relocated by exactly one R_X86_64_RELATIVE (the check needs one to fix its target at every admitted bias)")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] (sym := [(0x3000, 0)]))) (soInitMsg s!"{nm} entry 0" "not relocated by exactly one R_X86_64_RELATIVE (the check needs one to fix its target at every admitted bias)")
      -- Two relative relocations at the entry are not one.
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, 0x401010), (0x3000, 0x401012)])) (soInitMsg s!"{nm} entry 0" "not relocated by exactly one R_X86_64_RELATIVE (the check needs one to fix its target at every admitted bias)")
      -- A table starting before our data piece at `0x403000` and meeting
      -- it at its second entry; a table in a section with no file contents.
      expectEq (soInitWhy (soInitF [(t, 0x402ff8), (tsz, 16)] [(0x402ff8, 0x401010), (0x403000, 0x401010)] (more := [soAcrossData])))
        (soInitMsg nm "the table at 0x402ff8 meets our pieces")
      -- Entry 0 bad, entry 1 good.
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 16)] [(0x3000, 0x401000), (0x3008, 0x401010)]))
        (soInitMsg s!"{nm} entry 0" "its target 0x401000 is in our pieces")
      expectEq (soInitWhy (soInitF [(t, 0x7000), (tsz, 8)] [(0x7000, 0x401010)] (more := [soDataNobits])))
        (soInitMsg nm "the table at 0x7000 of 8 bytes is not inside one allocated section with file contents")
      -- A table in `SHT_PROGBITS` storage has its entries checked, and
      -- passes with a foreign target; an
      -- entry relocated to 0 is no code; a middle entry of three is
      -- checked; a size of 1 is refused.
      expectEq (soInitWhy (soInitF [(t, 0x7c00), (tsz, 8)] [(0x7c00, 0x401000)] (more := [soProgbitsAt7c])))
        (soInitMsg s!"{nm} entry 0" "its target 0x401000 is in our pieces")
      expectEq (soInitWhy (soInitF [(t, 0x7c00), (tsz, 8)] [(0x7c00, 0x401010)] (more := [soProgbitsAt7c]))) []
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, 0)]))
        (soInitMsg s!"{nm} entry 0" "its target 0x0 is in no allocated executable section with file contents")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 24)] [(0x3000, 0x401010), (0x3008, 0x401000), (0x3010, 0x401010)] (n := 24)))
        (soInitMsg s!"{nm} entry 1" "its target 0x401000 is in our pieces")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 1)])) (soInitMsg nm "its size 1 is not a multiple of 8")
      -- With a later allocated section without file contents, a good table passes.
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, 0x401010)] (more := [soDataNobits]))) []
      expectEq (soInitWhy (soInitF [(t, 0x7800), (tsz, 8)] [(0x7800, 0x401010)] (more := [soDataNoAlloc])))
        (soInitMsg nm "the table at 0x7800 of 8 bytes is not inside one allocated section with file contents")
      -- A relative relocation one byte into the entry is not the entry's.
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3001, 0x401010)])) (soInitMsg s!"{nm} entry 0" "not relocated by exactly one R_X86_64_RELATIVE (the check needs one to fix its target at every admitted bias)")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 8)] [(0x3000, 0x401020)])) (soInitMsg s!"{nm} entry 0" "its target 0x401020 is in no allocated executable section with file contents")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 12)] [(0x3000, 0x401010)])) (soInitMsg nm "its size 12 is not a multiple of 8")
      expectEq (soInitWhy (soInitF [(t, 0x3000), (tsz, 24)] [(0x3000, 0x401010), (0x3008, 0x401010), (0x3010, 0x401010)])) (soInitMsg nm "the table at 0x3000 of 24 bytes is not inside one allocated section with file contents")
      expectEq (soInitWhy (soInitF [(t, 0x401000), (tsz, 8)])) (soInitMsg nm "the table at 0x401000 meets our pieces")
      expectEq (soInitWhy (soInitF [(t, 0x3000)])) (soInitMsg nm "a table without its size tag, or a size tag without its table")
      expectEq (soInitWhy (soInitF [(tsz, 8)])) (soInitMsg nm "a table without its size tag, or a size tag without its table")
      expectEq (soInitWhy (soInitF [(tsz, 0)])) (soInitMsg nm "a table without its size tag, or a size tag without its table")
      -- A table at address 0 is a table: with its size, and without.
      expectEq (soInitWhy (soInitF [(t, 0), (tsz, 8)])) (soInitMsg nm "the table at 0x0 of 8 bytes is not inside one allocated section with file contents")
      expectEq (soInitWhy (soInitF [(t, 0)])) (soInitMsg nm "a table without its size tag, or a size tag without its table")
      expectEq (soInitWhy (soInitF [(t, 0x9000), (tsz, 0)])) []
      -- A table inside its section but not at its start passes; one
      -- crossing from one section into the next is refused.
      expectEq (soInitWhy (soInitF [(t, 0x3008), (tsz, 8)] [(0x3008, 0x401010)])) []
      expectEq (soInitWhy (soInitF [(t, 0x2ff8), (tsz, 16)] [(0x2ff8, 0x401010), (0x3000, 0x401010)] (more := [soInitBeforeSec])))
        (soInitMsg nm "the table at 0x2ff8 of 16 bytes is not inside one allocated section with file contents")
  -- A one-byte piece of ours; the byte just before an executable
  -- section; a target of -1.
  run_tac do
    let L : Linked := { fixtureL with pieces := fixtureL.pieces ++ [{ opaquePiece .text 0x401100 1 [] with foreign := false }] }
    expectEq ((initFiniProblems (soInitF [(12, 0x401100)] (more := [soTextB])) L).map toString)
      (soInitMsg "DT_INIT" "its target 0x401100 is in our pieces")
  run_tac (expectEq (soInitWhy (soInitF [(12, 0x400fef)] (more := [soExecBefore]) (segs := [soExecLoadBefore])))
    (soInitMsg "DT_INIT" "its target 0x400fef is in no allocated executable section with file contents"))
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x3000), (27, 8)] [(0x3000, -1)]))
    (soInitMsg "DT_INIT_ARRAY entry 0" "a negative target -1"))
  -- An empty piece of ours inside a foreign table does not meet it.
  run_tac do
    let L : Linked := { fixtureL with pieces := fixtureL.pieces ++ [{ opaquePiece .data 0x3004 0 [] with foreign := false }] }
    expectEq ((initFiniProblems (soInitF [(25, 0x3000), (27, 16)] [(0x3000, 0x401010), (0x3008, 0x401010)]) L).map toString) []
  -- Tables one byte before their section, and one byte past its end.
  run_tac do
    expectEq (soInitWhy (soInitF [(25, 0x2fff), (27, 8)] [(0x2fff, 0x401010)]))
      (soInitMsg "DT_INIT_ARRAY" "the table at 0x2fff of 8 bytes is not inside one allocated section with file contents")
    expectEq (soInitWhy (soInitF [(25, 0x3009), (27, 8)] [(0x3009, 0x401010)]))
      (soInitMsg "DT_INIT_ARRAY" "the table at 0x3009 of 8 bytes is not inside one allocated section with file contents")
  -- The full check's `dynamicProblems` runs it, also for `DT_FINI` alone
  -- in a file with no dynamic relocation.
  run_tac (expectEq (((dynamicProblems (soInitF [(12, 0x401000)]) fixtureL).map toString).filter (·.startsWith "the shared object's"))
    (soInitMsg "DT_INIT" "its target 0x401000 is in our pieces"))
  run_tac (expectEq (((dynamicProblems { soInitF [(13, 0x401000)] with dynRelocs := [] } fixtureL).map toString).filter
    (·.startsWith "the shared object's")) (soInitMsg "DT_FINI" "its target 0x401000 is in our pieces"))
  -- And for an array with neither direct tag: `DT_INIT_ARRAY` alone, and
  -- `DT_FINI_ARRAY` alone.
  run_tac (expectEq (((dynamicProblems (soInitF [(25, 0x3000), (27, 8)] [(0x3000, 0x401000)]) fixtureL).map toString).filter
    (·.startsWith "the shared object's")) (soInitMsg "DT_INIT_ARRAY entry 0" "its target 0x401000 is in our pieces"))
  run_tac (expectEq (((dynamicProblems (soInitF [(26, 0x3000), (28, 8)] [(0x3000, 0x401000)]) fixtureL).map toString).filter
    (·.startsWith "the shared object's")) (soInitMsg "DT_FINI_ARRAY entry 0" "its target 0x401000 is in our pieces"))
  -- An array without its size tag, alone, through `dynamicProblems`; a
  -- `DT_FINI` of 0.
  run_tac do
    for (t, nm) in [(25, "DT_INIT_ARRAY"), (26, "DT_FINI_ARRAY")] do
      expectEq (((dynamicProblems (soInitF [(t, 0x3000)]) fixtureL).map toString).filter (·.startsWith "the shared object's"))
        (soInitMsg nm "a table without its size tag, or a size tag without its table")
  run_tac expectEq (soInitWhy (soInitF [(13, 0)])) (soInitMsg "DT_FINI" "its target 0x0 is in no allocated executable section with file contents")
  -- A table around our data piece at `0x403000`, both its ends outside it.
  run_tac (expectEq (soInitWhy (soInitF [(25, 0x402ff8), (27, 24)] [(0x402ff8, 0x401010), (0x403000, 0x401010), (0x403008, 0x401010)] (more := [soAcrossData])))
    (soInitMsg "DT_INIT_ARRAY" "the table at 0x402ff8 meets our pieces"))
  -- A target in either of two text pieces of ours, by a tag and by an entry.
  run_tac do
    for a in [0x401000, 0x401100] do
      expectEq ((initFiniProblems (soInitF [(13, a)] (more := [soTextB])) soTwoTextL).map toString)
        (soInitMsg "DT_FINI" s!"its target {Elf.hex a} is in our pieces")
      expectEq ((initFiniProblems (soInitF [(25, 0x3000), (27, 8)] [(0x3000, a)] (more := [soTextB])) soTwoTextL).map toString)
        (soInitMsg "DT_INIT_ARRAY entry 0" s!"its target {Elf.hex a} is in our pieces")
  trivial

end VerifiedCC.Target.ImageTests
