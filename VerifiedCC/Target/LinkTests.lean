/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkCheck
import VerifiedCC.Target.ImageRuns
import VerifiedCCSpec.Target.X64.DynLink

/-!
# Regression tests of the linked-program model and the linked-image check

Definitions only: these check `Target/X64/Link.lean` and `Target/LinkCheck.lean`
by evaluation in the kernel, and `scripts/mutation-check.sh` checks that
each rejects its mutation (docs/design/MUTATIONS.md, *Milestone 3,
linking*).

The fixture links one of our units, `a`, with a foreign component `libc`
into a non-PIC executable:

| address | section | contents |
|---|---|---|
| `0x401000` | `.text` (`a`) | `main: call helper; mov rax, [rip + counter]; ret` |
| `0x401010` | `.text` (`libc`) | `helper` (16 bytes, opaque), the environment's return stub at `+8` |
| `0x402000` | `.rodata` (`a`) | `msg: "hi\0"` (local) |
| `0x403000` | `.data` (`a`) | `counter: .quad msg` |
| `0x404000` | `.bss` (`a`) | `buf`, 16 bytes |

and `image` is the image a linker produces for it, its bytes written out
by hand: `e8 0b 00 00 00` (`call` to `0x401010` from `0x401005`), `48 8b 05
f4 1f 00 00` (the load, `0x403000 - 0x40100c`), `c3`; `.quad 0x402000`.

* `fixture_links`, `fixture_boundary`: `link` resolves the fixture: the
  boundary is `helper` (one argument) out and `main` in;
* `fixture_addrs`: in the linked executable every name is at its piece's
  address (`helper` at `0x401010` follows the opaque gap after `a`'s
  code), and the link model binds each name there;
* `fixture_image`: the process image's code range is `.text`, its
  read-only data is `.rodata`;
* `fixture_check`: the hand-written image passes the check;
* `check_wrong_code`, `check_wrong_target`, `check_wrong_data`,
  `check_bss_nonzero`, `check_wrong_symbol`, `check_rodata_writable`,
  `check_text_writable`, `check_unmapped_piece`, `check_code_mapped`: an
  image with one byte, one branch target, one data word, one `.bss` byte,
  one symbol address or one section's flags wrong, with a piece outside
  every section, or with a data section inside the code range, fails it
  at that place;
* `reloc_out_of_range`: a 32-bit PC-relative reference to a name more than
  `2 ^ 31` bytes away does not resolve (`Fixup.value` overflows), and the
  instruction fails the check whatever the image's bytes;
* `weak_preempted`: a strong foreign definition preempts our unit's weak
  one: our label is erased, the name resolves to the foreign definition;
* `weak_self_call_no_arity` (PR 18's third review): a unit's call of
  its own weak function, preempted by a foreign function with no arity,
  is a link error (`noArity` checks every name mentioned, not only the
  undefined ones);
* `strong_twice`, `undefined_ref`, `pieces_overlap`, `dup_local`,
  `instr_in_data`, `data_before_text`, `env_not_foreign`: two strong
  definitions, an undefined reference, overlapping pieces, a local label
  defined by two units, an instruction outside `.text`, a `.data` piece
  below `.text`, and an environment return label outside the foreign code
  are link errors;
* `two_image_code`, `lib_below_exe`, `images_interleaved`,
  `data_only_no_code`: a link of two loaded objects (`Piece.image`) has
  one code range per object with `.text`, whether the library lies above
  or below the executable; objects whose pieces interleave fail
  `Linked.imageErrors` (not `wfErrors`); a link with no `.text` has no
  code range;
* `rodata_before_text`, `text_after_rodata`, `data_before_rodata`,
  `bss_before_data`, `check_code_mapped_ro` (issue #244): `.text` and
  `.rodata` share a rank, so the model takes their pieces in any order,
  interleaved too; writable data still follows them and `.bss` follows
  `.data`; an image whose code range holds read-only data is refused;
* `rodata_write_refused`: in the fixture's process image a read of
  `.rodata` is permitted and a write refused (`Image.perms`);
* `roStack_not_loaded`: an image whose read-only data is its stack is not
  loaded (`Loaded.readOnly`);
* `foreign_instr`, `piece_too_high`, `roHigh_not_loaded` (PR 10's first
  review): a foreign `.text` piece holding an instruction (not opaque) and
  a piece ending above `2 ^ 47` are link errors, and an image whose
  read-only data ends above `2 ^ 47` is not loaded;
* `fixture_loaded` (PR 10's first review): the fixture is loaded
  (`LinkLoaded`) for a concrete initial state, the stack and the image's
  data sections mapped (`ldMem`), so the loader assumption of a linked
  program with data is satisfiable;
* `writable_outside_rodata`, `writable_in_rodata_rejected`,
  `writable_foreign_rodata_rejected`, `writable_foreign_unchecked` (lane
  E6): an object our unit may modify links in `.data` or `.bss`, and
  overlapping `.rodata` (ours or a foreign definition) is a link error;
* `got_slots_kept`, `got_fixedLoad_any`, `got_slot_outside_data_dropped`,
  `got_slot_kind_dropped`, `got_slot_overlap_dropped`, `got_slot_twice_dropped`,
  `got_slot_dropped_still_clashes`, `got_slot_ours_dropped`, `got_slot_renamed`,
  `got_ref_dropped_slot_rejected`, `got_ref_undefined_rejected`,
  `Commons.got_slot_common`, `Commons.got_slot_dropped_no_effect` (#859): a foreign component's GOT slots
  inside one of its own `.data` pieces, apart, one per name and for no
  name of our units are the link's GOT, in link order; any other slot is
  dropped (both of a clash), and a `.got` operand stays refused
  (`modifier`).
-/

namespace VerifiedCC.Target.LinkTests

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck

/-! ### The fixture -/

def callI : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label "helper") .after_current_instruction)) false) false
def loadI : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label "counter") .after_current_instruction, seg := none }))) false
def retI : Instr := .regular .W64 .W64 .ret false

def unitA : Component where
  relro := []
  foreign := false
  pieces := [
    { foreign := false, kind := .text, base := 0x401000,
      dirs := [⟨.label "main", 0⟩, ⟨.instr callI, 5⟩, ⟨.instr loadI, 7⟩, ⟨.instr retI, 1⟩] },
    { foreign := false, kind := .rodata, base := 0x402000,
      dirs := [⟨.label "msg", 0⟩, ⟨.byteArray ⟨#[0x68, 0x69, 0x00]⟩, 3⟩] },
    { foreign := false, kind := .data, base := 0x403000,
      dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "msg"), 8⟩] },
    { foreign := false, kind := .bss, base := 0x404000, dirs := [⟨.label "buf", 0⟩, blank 16] }]
  defs := [{ name := "main", size := 13 }, { name := "counter", func := false, size := 8 },
    { name := "buf", func := false, size := 16 }]

def envRetL : Label := "__vcc_env_ret"

def libc : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x401010 16 [("helper", 0), (envRetL, 8)]]
  defs := [{ name := "helper", size := 8, arity := some 1 }, { name := envRetL }]

def fixture : Except (List LinkError) Linked := link [unitA, libc] envRetL

def fixtureL : Linked := match fixture with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

def textBytes : ByteArray := ⟨#[0xe8, 0x0b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x05, 0xf4, 0x1f, 0x00, 0x00, 0xc3,
  0x90, 0x90, 0x90, 0xf3, 0x0f, 0x1e, 0xfa, 0x31, 0xc0, 0xc3, 0x90, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4]⟩

def textS : RawSection := { name := ".text", addr := 0x401000, size := 0x20, exec := true, bytes := textBytes }
def rodataS : RawSection := { name := ".rodata", addr := 0x402000, size := 3, bytes := ⟨#[0x68, 0x69, 0x00]⟩ }
def dataS : RawSection :=
  { name := ".data", addr := 0x403000, size := 8, write := true,
    bytes := ⟨#[0x00, 0x20, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]⟩ }
def bssS : RawSection := { name := ".bss", addr := 0x404000, size := 16, write := true, nobits := true }

def syms : List RawSym := [
  { name := "main", value := 0x401000, size := 13, func := true, obj := false },
  { name := "helper", value := 0x401010, size := 8, func := true, obj := false },
  { name := envRetL, value := 0x401018, size := 0, func := true, obj := false },
  { name := "counter", value := 0x403000, size := 8, func := false, obj := true },
  { name := "buf", value := 0x404000, size := 16, func := false, obj := true }]

def image : RawImage := { sections := [textS, rodataS, dataS, bssS], symbols := syms }

/-! ### Linking -/

theorem fixture_links : (match fixture with | .ok _ => true | .error _ => false) = true := by decide +kernel

theorem fixture_boundary : fixtureL.externs = [("helper", 1)] ∧ fixtureL.exported = ["main"] := by decide +kernel

theorem fixture_addrs :
    (["main", "helper", envRetL, "msg", "counter", "buf"].map fixtureL.addr) =
      [some (Int64.ofNat 0x401000), some (Int64.ofNat 0x401010), some (Int64.ofNat 0x401018),
        some (Int64.ofNat 0x402000), some (Int64.ofNat 0x403000), some (Int64.ofNat 0x404000)] ∧
    fixtureL.symValue "counter" = some 0x403000 := by decide +kernel

def st : Linked.Stack := ⟨0x10000, 0x11000, 0x20000⟩

theorem fixture_image :
    (fixtureL.toImage st).code = [(0x401000, 0x401020)] ∧
      (fixtureL.toImage st).readOnly = [(0x402000, 0x402003)] ∧
      (fixtureL.toImage st).extArity "helper" = some 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ### The check -/

theorem fixture_check : check fixtureL image = [] := by decide +kernel

/-- `image` with the byte at offset `i` of `.text` replaced by `b`. -/
def withText (i : Nat) (b : UInt8) : RawImage :=
  { image with sections := [{ textS with bytes := textBytes.set! i b }, rodataS, dataS, bssS] }

theorem check_wrong_code : check fixtureL (withText 5 0x49) = [.code 0x401005] := by decide +kernel

/-- The `call` reaches `0x401011`, inside `helper`, not `helper`. -/
theorem check_wrong_target : check fixtureL (withText 1 0x0c) = [.code 0x401000] := by decide +kernel

theorem check_wrong_data :
    check fixtureL { image with sections := [textS, rodataS,
      { dataS with bytes := ⟨#[0x00, 0x21, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]⟩ }, bssS] } = [.data 0x403000] := by
  decide +kernel

/-- A `.bss` with a nonzero byte: a writable section with bytes is `.data`
by its flags, so it is also outside the model's `.data` and holds no
`.bss` piece. -/
theorem check_bss_nonzero :
    check fixtureL { image with sections := [textS, rodataS, dataS,
      { bssS with nobits := false, bytes := ⟨#[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]⟩ }] } =
      [.outside ".bss", .piece 0x404000, .data 0x404000] := by
  decide +kernel

theorem check_wrong_symbol :
    check fixtureL { image with symbols := syms.map fun s => if s.name = "buf" then { s with value := 0x404008 } else s } =
      [.symbol "buf"] := by
  decide +kernel

/-- A writable `.rodata` is `.data` by its flags, outside the model's
`.data`; and the model's `.rodata` piece is then in no section of its
kind. -/
theorem check_rodata_writable :
    check fixtureL { image with sections := [textS, { rodataS with write := true }, dataS, bssS] } =
      [.outside ".rodata", .piece 0x402000] := by
  decide +kernel

theorem check_text_writable :
    check fixtureL { image with sections := [{ textS with write := true }, rodataS, dataS, bssS] } =
      [.writeExec ".text", .piece 0x401000, .piece 0x401010] := by
  decide +kernel

theorem check_unmapped_piece :
    check fixtureL { image with sections := [textS, rodataS, dataS] } = [.piece 0x404000, .data 0x404000] := by
  decide +kernel

/-- `.text` cut short at `0x401018`: the end of the foreign code piece
`[0x401010, 0x401020)` is in no section (the coverage is checked by
interval, not byte by byte; PR 18's first review). -/
theorem check_uncovered_code :
    check fixtureL { image with sections := [{ textS with size := 0x18 }, rodataS, dataS, bssS] } =
      [.piece 0x401010] := by
  decide +kernel

/-- A data section inside the code range: outside the model's `.data`, and
the code range is mapped as data. -/
theorem check_code_mapped :
    check fixtureL { image with sections := [{ textS with size := 0x10 },
      { name := ".data.x", addr := 0x401010, size := 0x10, write := true, bytes := ⟨Array.replicate 16 0⟩ },
      rodataS, dataS, bssS] } = [.outside ".data.x", .codeMapped, .piece 0x401010] := by
  decide +kernel

/-- An interleaving of code and read-only data, which the model's layout
allows since `.text` and `.rodata` share a rank (#490's second review):
`unitA` with its `.rodata` piece in the gap `[0x40100d, 0x401010)`
between its code and the foreign code, which links. -/
def unitIL : Component :=
  { unitA with
    pieces := unitA.pieces.map fun p =>
      if p.kind == .rodata then { p with base := 0x40100d } else p }

def ilL : Linked := match link [unitIL, libc] envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

/-- The image of `ilL`, matching it in every byte and symbol: `.text`
split around a read-only section holding `msg`, and `.data`'s word the
new address. -/
def ilImage : RawImage :=
  { sections := [{ textS with size := 0xd, bytes := textBytes.extract 0 0xd },
      { name := ".rodata", addr := 0x40100d, size := 3, bytes := ⟨#[0x68, 0x69, 0x00]⟩ },
      { textS with name := ".text.f", addr := 0x401010, size := 0x10, bytes := textBytes.extract 0x10 0x20 },
      { dataS with bytes := ⟨#[0x0d, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]⟩ }, bssS],
    symbols := syms }

/-- The interleaving links, and its image, otherwise matching the model,
is refused for the code range mapped as data alone (`codeUnmappedOk`). -/
theorem check_code_mapped_ro :
    (link [unitIL, libc] envRetL).toBool = true ∧ check ilL ilImage = [.codeMapped] := by
  decide +kernel

/-! ### Relocation range -/

/-- `call far` with `far` `2 ^ 32` bytes above the call: its `R_X86_64_PC32`
overflows. -/
def farL : Linked where
  relro := []
  profile := .exe
  pieces := [
    { foreign := false, kind := .text, base := 0x401000,
      dirs := [⟨.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "far") .after_current_instruction)) false) false), 5⟩] },
    opaquePiece .text 0x100401000 16 [("far", 0)]]
  externs := [("far", 0)]
  exported := []
  envRet := "far"

def farCall : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label "far") .after_current_instruction)) false) false

/-- The image's bytes for the call, with the displacement truncated to 32
bits (`0x100401000 - 0x401005`, modulo `2 ^ 32`). -/
def farImage : RawImage where
  sections := [{ name := ".text", addr := 0x401000, size := 5, exec := true, bytes := ⟨#[0xe8, 0xfb, 0xff, 0xff, 0xff]⟩ }]
  symbols := []

theorem reloc_out_of_range :
    [X86Asm.Encode.BranchSize.near, .short].all (fun bs =>
      match X86Asm.Encode.encode farCall bs with
      | .ok f => (f.resolve farL.symValue 0x401000 farL.modValue).toOption.isNone
      | .error _ => true) = true ∧
    (check farL farImage).contains (.code 0x401000) = true := by
  decide +kernel

/-! ### Resolution -/

def weakA : Component :=
  { unitA with
    defs := [{ name := "main", size := 13 }, { name := "counter", func := false, size := 8, weak := true },
      { name := "buf", func := false, size := 16 }] }

def strongCounter : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .data 0x403100 8 [("counter", 0)]]
  defs := [{ name := "counter", func := false, size := 8 }]

theorem weak_preempted :
    (match link [weakA, libc, strongCounter] envRetL with
      | .ok L => L.addr "counter" == some (Int64.ofNat 0x403100) && L.symValue "counter" == some 0x403100
      | .error _ => false) = true := by
  decide +kernel

def errors (r : Except (List LinkError) Linked) : List LinkError :=
  match r with | .ok _ => [] | .error e => e

theorem strong_twice : errors (link [unitA, libc, { strongCounter with pieces := [opaquePiece .data 0x403100 8 [("counter", 0)]] }] envRetL) =
    [.multiplyDefined "counter"] := by
  decide +kernel

def libcNoHelper : Component :=
  { libc with defs := [{ name := envRetL }], pieces := [opaquePiece .text 0x401010 16 [(envRetL, 8)]] }

theorem undefined_ref : errors (link [unitA, libcNoHelper] envRetL) = [.undefinedRef 0 "helper"] := by
  decide +kernel

/-- A foreign function our unit calls, whose definition gives no ABI
arity, would be no external of the image: the call would get stuck, so
the components do not link (PR 10's fourth review). -/
def libcNoArity : Component := { libc with defs := [{ name := "helper", size := 8 }, { name := envRetL }] }

theorem no_arity_rejected : errors (link [unitA, libcNoArity] envRetL) = [.noArity "helper"] := by
  decide +kernel

/-- `unitA` with its own weak `helper` (`ret`, at `0x401020`), which its
`call helper` names: the name is not undefined in the unit
(`Component.refs`), but when a foreign `helper` with no arity wins, the
call reaches it, so the components do not link; with the arity they do,
and with no foreign `helper` our weak one wins (PR 18's third review). -/
def weakHelperA : Component :=
  { unitA with
    pieces := unitA.pieces ++
      [{ foreign := false, kind := .text, base := 0x401020, dirs := [⟨.label "helper", 0⟩, ⟨.instr retI, 1⟩] }]
    defs := unitA.defs ++ [{ name := "helper", weak := true, size := 1 }] }

def weakSelfErrors : List (List LinkError) :=
  [libcNoArity, libc, libcNoHelper].map fun c => errors (link [weakHelperA, c] envRetL)

theorem weak_self_call_no_arity : weakSelfErrors = [[.noArity "helper"], [], []] := by
  decide +kernel

theorem pieces_overlap : errors (link [unitA, { libc with pieces := [opaquePiece .text 0x401008 16 [("helper", 0), (envRetL, 8)]] }] envRetL) =
    [.layout 0x401008] := by
  decide +kernel

/-- A second unit with its own local `msg`. -/
def unitB : Component where
  relro := []
  foreign := false
  pieces := [{ foreign := false, kind := .rodata, base := 0x402010, dirs := [⟨.label "msg", 0⟩, ⟨.byteArray ⟨#[0x00]⟩, 1⟩] }]
  defs := []

theorem dup_local : errors (link [unitA, unitB, libc] envRetL) = [.duplicateLabel "msg"] := by
  decide +kernel

theorem instr_in_data : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .data, base := 0x403100, dirs := [⟨.instr retI, 1⟩] }] }, libc] envRetL) =
    [.content 0x403100] := by
  decide +kernel

/-- A `.data` piece below the code: out of section order. -/
theorem data_before_text : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .data, base := 0x400000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }, libc] envRetL) =
    [.layout 0x401000] := by
  decide +kernel

/-! ### Two loaded objects (`Piece.image`) -/

/-- An executable (object 0: `.text`, then `.data`) and a shared library
above it (object 1: `.text`, then `.rodata`): each object's pieces in
section order, the library's code after the executable's data. -/
def twoImageL : Linked where
  pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := [⟨.instr retI, 1⟩] },
    { foreign := false, kind := .data, base := 0x403000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] },
    { foreign := true, kind := .text, base := 0x7f0000, dirs := [blank 16], image := 1 },
    { foreign := true, kind := .rodata, base := 0x7f1000, dirs := [blank 8], image := 1 }]
  externs := []
  exported := []
  envRet := envRetL
  relro := []
  profile := .exe

/-- **One code range per loaded object** (`Linked.toImage`, `hulls`): the
executable's data between the two objects' code is in no code range, and
the library's `.rodata` is its own read-only range. The link is well
formed (the section order applies within each object only) and its
objects do not interleave. -/
theorem two_image_code : twoImageL.wfErrors = [] ∧ twoImageL.imageErrors = [] ∧
    (twoImageL.toImage st).code = [(0x401000, 0x401001), (0x7f0000, 0x7f0010)] ∧
    (twoImageL.toImage st).readOnly = [(0x7f1000, 0x7f1008)] := by
  decide +kernel

/-- The executable's `.data` after the library's `.text`: the objects'
pieces interleave. -/
def interleavedL : Linked :=
  { twoImageL with pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := [⟨.instr retI, 1⟩] },
    { foreign := true, kind := .text, base := 0x402000, dirs := [blank 16], image := 1 },
    { foreign := false, kind := .data, base := 0x403000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }

/-- **Interleaved loaded objects are refused** (`Linked.imageErrors`; the
loader assumption asks it, `LinkLoaded.images`), so no object's code
range spans another object's pieces. `wfErrors` does not ask it. -/
theorem images_interleaved : interleavedL.wfErrors = [] ∧ interleavedL.imageErrors = [.layout 0x403000] := by
  decide +kernel

/-- A link with data and no code. -/
def dataOnlyL : Linked :=
  { twoImageL with pieces := [{ foreign := false, kind := .data, base := 0x403000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }

/-- **No text, no code range** (`hulls`): a link with no `.text` piece has
the empty list of code ranges, not `[(0, 0)]`, so not even the empty
span at address 0 may execute. -/
theorem data_only_no_code : (dataOnlyL.toImage st).code = [] ∧
    ¬ (dataOnlyL.toImage st).canExec ⟨Int64.ofNat 0, Int64.ofNat 0⟩ := by
  have hc : (dataOnlyL.toImage st).code = [] := by decide +kernel
  refine ⟨hc, ?_⟩
  simp [Image.canExec, hc]

/-- A shared library (object 1: `.text`, `.rodata`) mapped below the
executable (object 0: `.text`, `.data`): the objects are numbered in load
order, not address order. -/
def libBelowL : Linked :=
  { twoImageL with pieces := [{ foreign := true, kind := .text, base := 0x200000, dirs := [blank 16], image := 1 },
    { foreign := true, kind := .rodata, base := 0x201000, dirs := [blank 8], image := 1 },
    { foreign := false, kind := .text, base := 0x401000, dirs := [⟨.instr retI, 1⟩] },
    { foreign := false, kind := .data, base := 0x403000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }

/-- **A library below the executable is well formed**, its objects do not
interleave, and its code is two ranges, the library's first (`hulls`, in
the order of the objects' first pieces). -/
theorem lib_below_exe : libBelowL.wfErrors = [] ∧ libBelowL.imageErrors = [] ∧
    (libBelowL.toImage st).code = [(0x200000, 0x200010), (0x401000, 0x401001)] ∧
    (libBelowL.toImage st).readOnly = [(0x201000, 0x201008)] := by
  decide +kernel

/-- `.text` and `.rodata` share a rank (`SecKind.rank`; issue #244,
ledger 86): a `.rodata` piece below the code, as lld places it, links,
and so does a `.text` piece after `.rodata`; that an image has no
read-only section inside the code hull is the image check's
(`check_code_mapped_ro`). -/
theorem rodata_before_text : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .rodata, base := 0x400000, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }, libc] envRetL) =
    [] := by
  decide +kernel

theorem text_after_rodata : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .text, base := 0x402100, dirs := [⟨.instr retI, 1⟩] }] }, libc] envRetL) =
    [] := by
  decide +kernel

/-- Writable data still comes after all read-only data, and `.bss` after
`.data`: a `.data` piece below `.rodata`, and a `.bss` piece below
`.data`, are out of section order. -/
theorem data_before_rodata : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .data, base := 0x401800, dirs := [⟨.byteArray ⟨#[0x00]⟩, 1⟩] }] }, libc] envRetL) =
    [.layout 0x402000] := by
  decide +kernel

theorem bss_before_data : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .bss, base := 0x402800, dirs := [blank 8] }] }, libc] envRetL) =
    [.layout 0x403000] := by
  decide +kernel

theorem env_not_foreign : errors (link [unitA, libc] "main") = [.envRet "main"] := by
  decide +kernel

/-- A shared object (`Profile.lib`, PIC PR 5) has no environment return
label: the link `env_not_foreign` rejects is accepted. -/
theorem lib_env_not_checked : (link [unitA, libc] "main" .lib).toBool = true := by
  decide +kernel

/-- A self-contained shared object, with no foreign component, links. -/
theorem lib_alone : (link [unitB] "x" .lib).toBool = true ∧ errors (link [unitB] "x") = [.envRet "x"] := by
  decide +kernel

/-- The C library without the startup code's return label: a shared
object's foreign code need not have one. -/
def libcNoEnv : Component :=
  { libc with
    defs := [{ name := "helper", size := 8, arity := some 1 }]
    pieces := [opaquePiece .text 0x401010 16 [("helper", 0)]] }

/-- A shared object links with no foreign return label at all, where an
executable's link is refused. -/
theorem lib_no_env_label : (link [unitA, libcNoEnv] "main" .lib).toBool = true ∧
    errors (link [unitA, libcNoEnv] envRetL) = [.envRet envRetL] := by
  decide +kernel

/-- A shared object's link keeps the undefined-reference check, with a
return label the executable check would refuse too. -/
theorem lib_undefined_ref : errors (link [unitA, libcNoHelper] "main" .lib) = [.undefinedRef 0 "helper"] := by
  decide +kernel

/-! ### Read-only data in the image -/

/-- The data memory with the first byte of `.rodata` mapped. -/
def roMem : DataMem := (∅ : DataMem).insert (BitVec.ofNat 64 0x402000) 0x68

/-- **`.rodata` is read-only**: the one-byte span at `0x402000` is mapped,
so a read of it is permitted, but a write is refused (`Image.perms`). -/
theorem rodata_write_refused :
    ((fixtureL.toImage st).perms roMem).read ⟨⟨0x402000, by decide⟩, ⟨0x402001, by decide⟩⟩ ∧
      ¬ ((fixtureL.toImage st).perms roMem).write ⟨⟨0x402000, by decide⟩, ⟨0x402001, by decide⟩⟩ := by
  have hro := fixture_image.2.1
  refine ⟨fun a h1 h2 => ?_, fun h => ?_⟩
  · have : a = 0x402000 := by simp at h1 h2; omega
    subst this
    simp [roMem, byte]
  · have hro' : ¬ (fixtureL.toImage st).SpanWritable ⟨⟨0x402000, by decide⟩, ⟨0x402001, by decide⟩⟩ :=
      fun hw => hw 0x402000 (Nat.le_refl _) (by decide) ⟨(0x402000, 0x402003), by rw [hro]; simp, by decide⟩
    have hw := h.2
    revert hw
    simp only [hro', imp_false, not_false_eq_true]

/-- **Read-only data is not on the stack**: an image whose read-only range
is its (nonempty) stack is not loaded (`Loaded.readOnly`). -/
theorem roStack_not_loaded (I : Image) (s : MachineState) (h : I.readOnly = [(I.stackLo, I.top)])
    (hlt : I.stackLo < I.top) : ¬ Loaded I s := fun hL => by
  have := (hL.readOnly (I.stackLo, I.top) (by rw [h]; simp)).2
  have := hL.order
  try simp only at *
  omega

/-! ### Opacity of foreign code and the canonical half (PR 10's first review) -/

/-- A foreign `.text` piece holding an instruction (a `ret` at `helper`):
not opaque, so it does not link, and the check never compares foreign
code with the image. -/
def helperRet : Piece where
  foreign := true
  kind := .text
  base := 0x401010
  dirs := [⟨.label "helper", 0⟩, ⟨.instr retI, 1⟩, blank 7, ⟨.label envRetL, 0⟩, blank 8]

def libcInstr : Component := { libc with pieces := [helperRet] }

theorem foreign_instr : errors (link [unitA, libcInstr] envRetL) = [.notOpaque 0x401010] := by
  decide +kernel

/-! ### Relocation modifiers (PR 10's third review) -/

/-- `call helper@PLT`, as Kraken's parser elaborates it. -/
def callPltI : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.sym .plt "helper") .after_current_instruction)) false) false

/-- The fixture's unit with its `call helper` replaced by `call helper@PLT`. -/
def unitPlt : Component := { unitA with pieces := unitA.pieces.map fun p =>
  { p with dirs := p.dirs.map fun d => if d.directive == .instr callI then ⟨.instr callPltI, 5⟩ else d } }

/-- **A relocation modifier does not link**: `helper` is defined, but
`call helper@PLT` needs a PLT, which milestone 3 does not have, so
`Linked.exe` would leave it unresolved. -/
theorem plt_call_rejected : errors (link [unitPlt, libc] envRetL) = [.modifier 0x401000 .plt "helper"] := by
  decide +kernel

/-- `[rip + counter@GOTPCREL]`. -/
def gotCounter : AddrExpr := { base := some .rip, idx := none, disp := .sym .got "counter", seg := none }

/-- The fixture's unit with its load replaced by `i`. -/
def unitLoad (i : Instr) : Component := { unitA with pieces := unitA.pieces.map fun p =>
  { p with dirs := p.dirs.map fun d => if d.directive == .instr loadI then ⟨.instr i, 7⟩ else d } }

/-- **The memory operands of Kraken's scalar SSE, SSE bitwise and FMA3
operations are checked for relocation modifiers** (the repin to Kraken
`46dc5a28c`, which added them to `AvxOperation`): `addsd`, `xorpd`,
`cvtsi2sd` and `vfmadd231sd` from `counter@GOTPCREL(%rip)` need a GOT,
which milestone 3 does not have, and are rejected. -/
theorem sse_got_rejected :
    ([Instr.avx .W64 .W128 (.addsd (.xmm .mm0) (.mem gotCounter)),
      .avx .W64 .W128 (.xorpd (.avx (.xmm .mm0)) (.mem gotCounter)),
      .avx .W64 .W128 (.cvtsi2sd .W64 (.xmm .mm0) (.mem gotCounter)),
      .avx .W64 .W128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.mem gotCounter))].map
        fun i => errors (link [unitLoad i, libc] envRetL)) = List.replicate 4 [.modifier 0x401000 .got "counter"] := by
  decide +kernel

/-- A `.data` word holding `counter@tpoff` is rejected too. -/
theorem tpoff_word_rejected : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .data, base := 0x403100, dirs := [⟨.word 8 (.sym .tpoff "counter"), 8⟩] }] },
    libc] envRetL) = [.modifier 0x403100 .tpoff "counter"] := by
  decide +kernel

/-- A `.bss` piece ending above `2 ^ 47`, outside the canonical lower half. -/
theorem piece_too_high : errors (link [{ unitA with pieces := unitA.pieces ++
    [{ foreign := false, kind := .bss, base := 2 ^ 47 - 8, dirs := [blank 16] }] }, libc] envRetL) =
    [.tooHigh] := by
  decide +kernel

/-- **Read-only data is canonical**: an image whose read-only range ends
above `2 ^ 47` is not loaded (`Loaded.readOnly`), as no byte there is
mapped (`Canonical`). -/
theorem roHigh_not_loaded (I : Image) (s : MachineState) (h : I.readOnly = [(2 ^ 47, 2 ^ 47 + 1)]) :
    ¬ Loaded I s := fun hL => by
  have := (hL.readOnly (2 ^ 47, 2 ^ 47 + 1) (by rw [h]; simp)).1
  try simp only at this
  omega

/-! ### The fixture is loaded (PR 10's first review)

`LinkLoaded` holds of the fixture for a concrete initial state: the stack
`[0x11000, 0x11010)` and the image's data sections mapped (as
`RawImage.dataByte` gives them), nothing else. Until PR 10's first review
`Loaded.extent` bounded the whole executable, data directives included,
by the end of `.text`, so no state satisfied it. -/

/-- The loader's stack: the guard `[0x10000, 0x11000)`, the stack
`[0x11000, 0x11010)`. -/
def ldSt : Linked.Stack := ⟨0x10000, 0x11000, 0x11010⟩

theorem ite_t' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem byte_ins (m : DataMem) {a : Nat} (ha : a < 2 ^ 64) (v : BitVec 8) (b : Nat) :
    byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) b = if b = a then some v else byte m b := by
  unfold byte
  by_cases hb : b < 2 ^ 64
  · rw [ite_t' hb, ite_t' hb, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases hab : b = a
    · subst hab; simp
    · have : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply hab
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
      simp [this, hab]
  · rw [ite_f' hb, ite_f' hb, ite_f' (by omega)]

/-- `m` with `[lo, lo + n)` mapped to the bytes `f`. -/
def fill (f : Nat → BitVec 8) (m : DataMem) (lo : Nat) : Nat → DataMem
  | 0 => m
  | n + 1 => (fill f m lo n).insert (BitVec.ofNat 64 (lo + n)) (UInt8.ofBitVec (f (lo + n)))

theorem byte_fill (f : Nat → BitVec 8) (m : DataMem) (lo : Nat) :
    ∀ n, lo + n ≤ 2 ^ 64 → ∀ b, byte (fill f m lo n) b = if lo ≤ b ∧ b < lo + n then some (f b) else byte m b
  | 0, _, b => by rw [ite_f' (by omega)]; rfl
  | n + 1, h, b => by
    rw [fill, byte_ins _ (by omega), byte_fill f m lo n (by omega)]
    by_cases e : b = lo + n
    · subst e; rw [ite_t' rfl, ite_t' (by omega)]
    · rw [ite_f' e]
      by_cases h1 : lo ≤ b ∧ b < lo + n
      · rw [ite_t' h1, ite_t' (by omega)]
      · rw [ite_f' h1, ite_f' (by omega)]

/-- The image's data bytes. -/
def imgByte (a : Nat) : BitVec 8 := (image.dataByte a).getD 0

/-- The initial data memory: the stack (zero), then `.rodata`, `.data` and
`.bss` as the image holds them. -/
def ldMem : DataMem :=
  fill imgByte (fill imgByte (fill imgByte (fill (fun _ => 0) ∅ 0x11000 16) 0x402000 3) 0x403000 8) 0x404000 16

def ldState : MachineState := ⟨{ dmem := ldMem }, 0⟩

/-- Where the image maps data. -/
abbrev InData (a : Nat) : Prop :=
  (0x402000 ≤ a ∧ a < 0x402000 + 3) ∨ (0x403000 ≤ a ∧ a < 0x403000 + 8) ∨ (0x404000 ≤ a ∧ a < 0x404000 + 16)

theorem byte_ldMem (a : Nat) :
    byte ldMem a = if InData a then some (imgByte a) else if 0x11000 ≤ a ∧ a < 0x11000 + 16 then some 0 else none := by
  unfold ldMem InData
  rw [byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega),
    byte_fill _ _ _ _ (by omega)]
  have he : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp
  rw [he]
  by_cases h1 : 0x404000 ≤ a ∧ a < 0x404000 + 16
  · rw [ite_t' h1, ite_t' (Or.inr (Or.inr h1))]
  · rw [ite_f' h1]
    by_cases h2 : 0x403000 ≤ a ∧ a < 0x403000 + 8
    · rw [ite_t' h2, ite_t' (Or.inr (Or.inl h2))]
    · rw [ite_f' h2]
      by_cases h3 : 0x402000 ≤ a ∧ a < 0x402000 + 3
      · rw [ite_t' h3, ite_t' (Or.inl h3)]
      · have hn : ¬ InData a := by unfold InData; omega
        rw [ite_f' h3, ite_f' hn]

theorem ldMem_none (a : Nat) (h1 : a < 0x11000 ∨ 0x11010 ≤ a) (h2 : a < 0x402000 ∨ 0x402003 ≤ a)
    (h3 : a < 0x403000 ∨ 0x403008 ≤ a) (h4 : a < 0x404000 ∨ 0x404010 ≤ a) : byte ldMem a = none := by
  rw [byte_ldMem, ite_f' (by omega), ite_f' (by omega)]

/-- The image maps data only in its data sections. -/
theorem dataByte_inData (a : Nat) (h : image.dataByte a ≠ none) : InData a := by
  unfold RawImage.dataByte RawImage.sectionAt at h
  cases hs : image.sections.find? (fun s => decide (s.Contains a)) with
  | none => rw [hs] at h; exact absurd rfl h
  | some s =>
    rw [hs] at h
    have hc := List.find?_some hs
    simp only [decide_eq_true_eq] at hc
    have hm := List.mem_of_find?_eq_some hs
    simp only [image, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd rfl h
    · exact .inl hc
    · exact .inr (.inl hc)
    · exact .inr (.inr hc)

/-- In its data sections, the image's bytes are `imgByte`'s. -/
theorem dataByte_eq (a : Nat) (h : InData a) : image.dataByte a = some (imgByte a) := by
  have hr : ∀ k, k < 3 → image.dataByte (0x402000 + k) = some (imgByte (0x402000 + k)) := by decide +kernel
  have hd : ∀ k, k < 8 → image.dataByte (0x403000 + k) = some (imgByte (0x403000 + k)) := by decide +kernel
  have hb : ∀ k, k < 16 → image.dataByte (0x404000 + k) = some (imgByte (0x404000 + k)) := by decide +kernel
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hr (a - 0x402000) (by omega); rwa [Nat.add_sub_cancel' h1] at this
  · have := hd (a - 0x403000) (by omega); rwa [Nat.add_sub_cancel' h1] at this
  · have := hb (a - 0x404000) (by omega); rwa [Nat.add_sub_cancel' h1] at this

/-- `InitMem` is about mapped bytes only, so memory that agrees with `f`
wherever `f` maps a byte inherits it. -/
theorem initMem_mono {L : Linked} {f g : Nat → Option (BitVec 8)} (h : InitMem L f)
    (hfg : ∀ a v, f a = some v → g a = some v) : InitMem L g where
  mapped p hp hk a h1 h2 := by
    have := h.mapped p hp hk a h1 h2
    cases e : f a with
    | none => rw [e] at this; cases this
    | some v => rw [hfg a v e]; rfl
  bytes p hp hf hk x hx := by
    obtain ⟨bs, hbs, hb⟩ := h.bytes p hp hf hk x hx
    exact ⟨bs, hbs, fun i hi => hfg _ _ (hb i hi)⟩
  zero p hp hf hk a h1 h2 := hfg _ _ (h.zero p hp hf hk a h1 h2)

/-- The fixture's initial memory is its image's data (`check_initMem`). -/
theorem fixture_initMem : InitMem fixtureL (byte ldState.data.dmem) :=
  initMem_mono (check_initMem fixtureL image fixture_check) fun a v hv => by
    have hin := dataByte_inData a (by rw [hv]; simp)
    show byte ldMem a = some v
    rw [byte_ldMem, ite_t' hin, ← dataByte_eq a hin, hv]

/-- `Sized` directives are their directives and sizes. -/
theorem sized_eta : ∀ ds : List SDir, ds = (ds.map (·.directive)).zipWith (fun d n => ⟨d, n⟩) (ds.map (·.size))
  | [] => rfl
  | ⟨d, n⟩ :: ds => by simp only [List.map_cons, List.zipWith_cons_cons]; rw [← sized_eta ds]

/-- `withAddresses` by structural recursion, so that the kernel evaluates
it (Kraken's is by well-founded recursion). -/
def withAddrs : Int64 → List SDir → List (Kraken.Addressable Directive)
  | _, [] => []
  | a, d :: ds => { d with addr := a } :: withAddrs (a + Int64.ofNat d.size) ds

theorem withAddrs_eq : ∀ (ds : List SDir) (a : Int64) (r : ConstExpr → Option Int64),
    Kraken.Executable.withAddresses ⟨a, ds, r⟩ = withAddrs a ds
  | [], a, r => by rw [Kraken.Executable.withAddresses]; rfl
  | d :: ds, a, r => by
    rw [Kraken.Executable.withAddresses]
    simp only [withAddrs]
    rw [withAddrs_eq ds]

/-- `directivesAtAddress`, through `withAddrs`. -/
def dirsAt (e : Executable) (pc : Int64) : List SDir :=
  (((withAddrs e.startAddr e.program).dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc)).map (·.toSized)

theorem dirsAt_eq (e : Executable) (pc : Int64) : e.directivesAtAddress pc = dirsAt e pc := by
  unfold Kraken.Executable.directivesAtAddress dirsAt
  rw [← withAddrs_eq e.program e.startAddr e.resolve?]

abbrev ldI : Image := fixtureL.toImageAs .exe ldSt

theorem ld_addr (l : Label) : ldI.addr l = fixtureL.addr l := fixtureL.addr_eq l

theorem ld_ext (g : Label) : ldI.extArity g = [("helper", 1)].lookup g := by
  show fixtureL.externs.lookup g = _
  rw [fixture_boundary.1]

theorem ld_ext_some {g : Label} {n : Nat} (h : ldI.extArity g = some n) : g = "helper" ∧ n = 1 := by
  rw [ld_ext] at h
  simp only [List.lookup_cons, List.lookup_nil] at h
  by_cases e : g = "helper"
  · subst e; simp at h; exact ⟨rfl, h.symm⟩
  · have : (g == "helper") = false := by simpa using e
    rw [this] at h; cases h

theorem ld_exp {f : Label} (h : ldI.exported f) : f = "main" := by
  have h : f ∈ fixtureL.exported := h.2
  rw [fixture_boundary.2] at h
  simpa using h

/-- A shared object's image exports no function (`Linked.toImageAs`):
the milestone-2 call-in protocol is not its start. -/
theorem lib_exports_none (f : Label) : ¬ (fixtureL.toImageAs .lib ldSt).exported f := nofun

/-- An executable's image exports what the link exports. -/
theorem exe_exports : (fixtureL.toImageAs .exe ldSt).exported "main" := ⟨rfl, by rw [fixture_boundary.2]; simp⟩

theorem ld_addrs : fixtureL.addr "main" = some (Int64.ofNat 0x401000) ∧
    fixtureL.addr "helper" = some (Int64.ofNat 0x401010) ∧ fixtureL.addr envRetL = some (Int64.ofNat 0x401018) := by
  have := fixture_addrs.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem ld_intercepted {pc : Int64} (h : Intercepted ldI pc) :
    pc = Int64.ofNat 0x401010 ∨ pc = Int64.ofNat 0x401018 := by
  rcases h with h | ⟨g, n, hg, h⟩
  · rw [ld_addr, show ldI.envRet = envRetL from rfl, ld_addrs.2.2] at h
    exact .inr (Option.some.inj h).symm
  · obtain ⟨rfl, -⟩ := ld_ext_some hg
    rw [ld_addr, ld_addrs.2.1] at h
    exact .inl (Option.some.inj h).symm

/-- The directives Kraken finds at the boundary's addresses and at `main`. -/
theorem ld_at :
    (dirsAt fixtureL.exe (Int64.ofNat 0x401010)).map (·.directive) =
        [.label "helper", .byteArray ByteArray.empty] ∧
      (dirsAt fixtureL.exe (Int64.ofNat 0x401018)).map (·.directive) =
        [.label envRetL, .byteArray ByteArray.empty] ∧
      (dirsAt fixtureL.exe (Int64.ofNat 0x401000)).map (·.directive) = [.label "main", .instr callI] ∧
      (dirsAt fixtureL.exe (Int64.ofNat 0x401000)).map (·.size) = [0, 5] := by
  decide +kernel

theorem ld_main_at : fixtureL.exe.directivesAtAddress (Int64.ofNat 0x401000) = [⟨.label "main", 0⟩, ⟨.instr callI, 5⟩] := by
  rw [dirsAt_eq, sized_eta (dirsAt fixtureL.exe _), ld_at.2.2.1, ld_at.2.2.2]; rfl

theorem ld_code : ldI.code = [(0x401000, 0x401020)] ∧ ldI.readOnly = [(0x402000, 0x402003)] :=
  ⟨fixture_image.1, fixture_image.2.1⟩

theorem ld_fetch : Fetch ldI (Int64.ofNat 0x401000) := by
  have he : ldI.exe = fixtureL.exe := rfl
  refine ⟨⟨⟨.instr callI, 5⟩, ?_, ⟨_, rfl⟩, by decide⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
  · rw [he, ld_main_at]; simp
  · rw [he, ld_main_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hi
    · decide
  · rw [he, ld_main_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro _ _ _ _; rfl
    · exact absurd rfl (hn callI)
  · rw [he, ld_main_at] at hd
    rw [ld_code.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide

theorem ld_boundary : Boundary ldI where
  stub pc h d hd i hi := by
    have he : ldI.exe = fixtureL.exe := rfl
    rw [he, dirsAt_eq] at hd
    rcases ld_intercepted h with rfl | rfl
    · rw [sized_eta (dirsAt fixtureL.exe _), ld_at.1] at hd
      revert hd; generalize (dirsAt fixtureL.exe (Int64.ofNat 0x401010)).map (·.size) = ns
      intro hd
      rcases ns with _ | ⟨n₁, _ | ⟨n₂, ns⟩⟩ <;> simp at hd <;> rcases hd with rfl | rfl <;> cases hi
    · rw [sized_eta (dirsAt fixtureL.exe _), ld_at.2.1] at hd
      revert hd; generalize (dirsAt fixtureL.exe (Int64.ofNat 0x401018)).map (·.size) = ns
      intro hd
      rcases ns with _ | ⟨n₁, _ | ⟨n₂, ns⟩⟩ <;> simp at hd <;> rcases hd with rfl | rfl <;> cases hi
  inCode pc h := by
    unfold Image.InCode; rw [ld_code.1]
    rcases ld_intercepted h with rfl | rfl <;> decide
  arity g n h := by obtain ⟨-, rfl⟩ := ld_ext_some h; decide
  extInj g g' n n' pc h h' _ _ := by rw [(ld_ext_some h).1, (ld_ext_some h').1]
  extRet g n pc h ha := by
    obtain ⟨rfl, -⟩ := ld_ext_some h
    rw [ld_addr, ld_addrs.2.1] at ha
    rw [ld_addr, show ldI.envRet = envRetL from rfl, ld_addrs.2.2, ← ha]
    decide
  entry f pc hf ha hi := by
    rw [ld_exp hf, ld_addr, ld_addrs.1] at ha
    cases ha
    rcases ld_intercepted hi with h | h <;> revert h <;> decide
  extAddr g n h := by
    obtain ⟨rfl, -⟩ := ld_ext_some h
    exact ⟨_, by rw [ld_addr, ld_addrs.2.1]⟩
  envAddr _ _ := ⟨_, by rw [ld_addr, show ldI.envRet = envRetL from rfl, ld_addrs.2.2]⟩
  entryFetch f hf := by
    rw [ld_exp hf]
    exact ⟨_, by rw [ld_addr, ld_addrs.1], ld_fetch⟩

/-- **The linked fixture is loaded** (a non-vacuity test of `LinkLoaded`,
PR 10's first review): with the stack `ldSt`, the memory `ldMem` (the
image's data sections and the stack) satisfies the loader assumption of
the fixture, data sections and all. -/
theorem fixture_loaded : LinkLoaded fixtureL ldSt ldState := by
  have hc := ld_code
  have hs : ldI.guardLo = 0x10000 ∧ ldI.stackLo = 0x11000 ∧ ldI.top = 0x11010 := ⟨rfl, rfl, rfl⟩
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨fun r hr a h1 h2 => ?_, ?_, by rw [hc.1]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, fun r hr => .inr ?_, by decide, ld_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩, fixture_initMem,
    by decide +kernel⟩
  · rw [hc.1, List.mem_singleton] at hr; subst hr
    exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hc.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte ldMem a).isSome
    rw [byte_ldMem, ite_f' (by omega), ite_t' (by omega)]; rfl
  · exact ldMem_none _ (by omega) (by omega) (by omega) (by omega)
  · rw [hc.1, List.mem_singleton] at hr; subst hr; decide
  · decide +kernel
  · intro d hd l hl
    have : (fixtureL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (fixtureL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [ld_addr]; exact this
  · rw [hc.1]; decide
  · exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hc.2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; decide

/-! ### A shared object's load (PIC PR 5) -/

/-- The fixture linked as a shared object, with `"main"`, a function of
ours, passed as the return label (PIC PR 5, round 1): the link takes a
fresh label instead (`link_lib_envRet`). -/
def libL : Linked := match link [unitA, libc] "main" .lib with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

theorem libL_envRet : libL.envRet ≠ "main" ∧ fixtureL.addr libL.envRet = none := by decide +kernel

/-- The link records its profile (`Linked.profile`, which the footprint
reads, `Open.footprint`). -/
theorem link_records_profile : libL.profile = .lib ∧ fixtureL.profile = .exe := by
  constructor <;> decide +kernel

/-- The milestone-2 single-unit link is an executable's. -/
theorem single_records_exe (code : Program) [Kraken.WellFormedLayout code] (externs : List (Label × Nat))
    (exported : List Label) (envRet : Label) : (Linked.single code externs exported envRet).profile = .exe :=
  rfl

theorem libL_eq : libL = { fixtureL with envRet := libL.envRet, profile := .lib } := by
  have h : ∀ L : Linked, L = { L with } := fun _ => rfl
  rw [h libL]
  congr 1 <;> decide +kernel

/-- **A shared object's load asks nothing of the return label it was
given**: the fixture's link with `"main"` as the return label, which
`X64.Boundary.stub` would refuse at `main`'s first instruction were the
label kept, is loaded as a library (`LinkLoaded … .lib`) by the
fixture's state. -/
theorem lib_loaded : LinkLoaded libL ldSt ldState .lib := by
  have hn : ∀ I : Image, I.exe = fixtureL.exe → I.envRet = libL.envRet → I.addr I.envRet = none := by
    intro I he hr
    show I.exe.labels.label? _ = none
    rw [he, hr, fixtureL.addr_eq]; exact libL_envRet.2
  have hb : Boundary ({ fixtureL with envRet := libL.envRet }.toImageAs .lib ldSt) :=
    { stub := by
        rintro pc (h | ⟨g, n, hg, ha⟩)
        · rw [hn _ rfl rfl] at h; cases h
        · exact ld_boundary.stub pc (.inr ⟨g, n, hg, ha⟩)
      inCode := by
        rintro pc (h | ⟨g, n, hg, ha⟩)
        · rw [hn _ rfl rfl] at h; cases h
        · exact ld_boundary.inCode pc (.inr ⟨g, n, hg, ha⟩)
      arity := ld_boundary.arity
      extInj := ld_boundary.extInj
      extRet := fun g n pc _ _ h => by rw [hn _ rfl rfl] at h; cases h
      entry := fun _ _ hf => nomatch hf.1
      extAddr := ld_boundary.extAddr
      envAddr := fun _ hf => nomatch hf.1
      entryFetch := fun _ hf => nomatch hf.1 }
  rw [libL_eq]
  have h := fixture_loaded
  exact ⟨h.wf, h.images, { h.loaded with boundary := hb }, { h.init with }, h.pieces⟩

/-! ### The pieces lie above 0 and apart from the stack (integration round 3) -/

/-- The fixture with an empty data piece of ours at address 0. -/
def atZeroL : Linked := { fixtureL with pieces := { foreign := false, kind := .data, base := 0, dirs := [] } :: fixtureL.pieces }

/-- **A piece at address 0 is not loaded** (`LinkLoaded.pieces`; the
psABI's null page). -/
theorem atZero_not_loaded (s₀ : MachineState) : ¬ LinkLoaded atZeroL ldSt s₀ := fun h => by
  have := h.pieces _ (List.mem_cons_self ..)
  revert this; decide

/-- The fixture with 16 bytes of data of ours at the bottom of the stack. -/
def onStackL : Linked := { fixtureL with pieces := { foreign := false, kind := .data, base := 0x11000, dirs := [blank 16] } :: fixtureL.pieces }

/-- **A piece overlapping the stack is not loaded** (`LinkLoaded.pieces`:
the program's segments and the stack are apart). -/
theorem onStack_not_loaded (s₀ : MachineState) : ¬ LinkLoaded onStackL ldSt s₀ := fun h => by
  have := h.pieces _ (List.mem_cons_self ..)
  revert this; decide
/-! ### The sections' alignment (integration round 3) -/

/-- **A section placed off its alignment is rejected**: a 16-aligned
section at `0x1008` fails `alignErrors`; at `0x1010`, with a section of
alignment 1 anywhere, it passes. -/
theorem misaligned_section_rejected :
    alignErrors [(16, 0x1008)] = [.misaligned 0x1008] ∧ alignErrors [(16, 0x1010), (1, 0x2003)] = [] := by
  decide

/-! ### Objects our units may modify lie outside the read-only data

`LinkError.readOnlyObject` (lane E6): an object our unit may modify
(`Component.writable`) meeting the `.rodata` range of a loaded object
does not link, be it
our own `.rodata` (`msg`) or a foreign definition in `.rodata` (`table`,
as a non-`const` declaration satisfied by a foreign read-only object);
the fixture's `.data` and `.bss` objects link. -/

/-- A foreign `.rodata` piece defining the object `table` (4 bytes),
after our unit's `.rodata`. -/
def libcRO : Component :=
  { libc with
    pieces := libc.pieces ++ [opaquePiece .rodata 0x402100 4 [("table", 0)]]
    defs := libc.defs ++ [{ name := "table", func := false, size := 4 }] }

/-- Our unit, with the objects `ws` it may modify. -/
def unitW (ws : List (Label × Nat)) : Component := { unitA with writable := ws }

theorem writable_outside_rodata : errors (link [unitW [("counter", 8), ("buf", 16)], libcRO] envRetL) = [] := by
  decide +kernel

theorem writable_in_rodata_rejected : errors (link [unitW [("counter", 8), ("msg", 3)], libcRO] envRetL) = [.readOnlyObject "msg"] := by
  decide +kernel

theorem writable_foreign_rodata_rejected : errors (link [unitW [("table", 4)], libcRO] envRetL) = [.readOnlyObject "table"] := by
  decide +kernel

/-- A RELRO range over `table` does not make the `.rodata` check pass. -/
theorem writable_foreign_rodata_relro_rejected :
    errors (link [unitW [("table", 4)], { libcRO with relro := [(0x402100, 0x402104)] }] envRetL) = [.readOnlyObject "table"] := by
  decide +kernel

/-- A foreign component's entries are not checked (they are no units of
ours). -/
theorem writable_foreign_unchecked : errors (link [unitA, { libcRO with writable := [("table", 4)] }] envRetL) = [] := by
  decide +kernel

/-! #### Per loaded object (B(iv)a)

The check reads the `.rodata` range of each loaded object with `.rodata`
pieces (`Linked.readOnlyObjects`, `Linked.hulls`), not one hull over all
the pieces: in `twoObjCs`, where the executable and the library above it
both have `.rodata`, the executable's `.data` lies between the two
ranges and passes the check. A link
of one object is checked against the one hull as before
(`Proof.Emit.readOnlyObjects_of_const`), so the tests above, all of
object `0`, are unchanged. -/

/-- A shared library (object 1) mapped above the executable: its `.text`
and its `.rodata`, which holds the object `ltab`. -/
def libHi : Component where
  relro := []
  foreign := true
  pieces := [{ opaquePiece .text 0x7f0000 16 [("lf", 0)] with image := 1 },
    { opaquePiece .rodata 0x7f1000 8 [("ltab", 0)] with image := 1 }]
  defs := [{ name := "lf", size := 8, arity := some 0 }, { name := "ltab", func := false, size := 8 }]

/-- The executable (our unit, which may modify `counter` and `buf`, and
the startup code) with `libHi`. -/
def twoObjCs : List Component := [unitW [("counter", 8), ("buf", 16)], libc, libHi]

def twoObjL : Linked := match link twoObjCs envRetL with
  | .ok L => L
  | .error _ => fixtureL

/-- **The executable's writable objects link** with a library's `.rodata`
above them: the two read-only ranges are the objects' own, and the
objects do not interleave. One hull over both `.rodata` pieces
(`ImageRuns.readOnlyObjectsOneHull`, the check before B(iv)a) would
refuse `counter` and `buf`. -/
theorem two_object_writable_links :
    errors (link twoObjCs envRetL) = [] ∧ twoObjL.imageErrors = [] ∧
      twoObjL.hulls .rodata = [(0x402000, 0x402003), (0x7f1000, 0x7f1008)] ∧
      ImageRuns.readOnlyObjectsOneHull twoObjL twoObjCs = [.readOnlyObject "counter", .readOnlyObject "buf"] := by
  decide +kernel

/-- **An object in its own object's `.rodata` is still refused**: the
executable's `msg`, and the library's `ltab` (a non-`const` declaration
satisfied by the library's read-only object). -/
theorem two_object_own_rodata_rejected :
    errors (link [unitW [("counter", 8), ("msg", 3)], libc, libHi] envRetL) = [.readOnlyObject "msg"] ∧
      errors (link [unitW [("ltab", 8)], libc, libHi] envRetL) = [.readOnlyObject "ltab"] := by
  decide +kernel

/-! ### GOT slots (#859)

The kept GOT slots (`gotKept`, docs/design/CODE-MODELS.md, section 11).
A candidate slot of a component (`Component.gotSlots`) is in the link's
GOT (`Linked.got`) when its component is foreign, it lies inside one of
that component's own `.data` pieces, it meets no other candidate slot,
it is the only candidate for its name, and its name is no definition
row or label of our units. Any other slot is dropped, not refused: it
adds no link error, so an otherwise valid link succeeds without it. A
clash of two drops both. With no slots the GOT is empty
(`LinkWithFacts.gotKept_eq_nil`), and with no `fixedLoad` component the
flag is `false` (`LinkWithFacts.linkWith_got_free`); the kept slots are
apart (`LinkWithFacts.gotKept_pairwise`). -/

/-- The C library with a 24-byte `.data` piece at `0x403100` and the
candidate slots `got` (which may point anywhere). -/
def libcG (got : List (Label × Nat)) : Component :=
  { libc with pieces := libc.pieces ++ [opaquePiece .data 0x403100 24 []], gotSlots := got }

/-- A second foreign component: a 16-byte `.data` piece at `0x403200`
and the candidate slots `got` (which may point anywhere). -/
def libG2 (got : List (Label × Nat)) : Component :=
  { relro := [], foreign := true, pieces := [opaquePiece .data 0x403200 16 []], defs := [], gotSlots := got }

/-- A link's errors (`.inl`), or its GOT and `fixedLoad` (`.inr`). -/
def gotRes (r : Except (List LinkError) Linked) : List LinkError ⊕ (List (Label × Nat) × Bool) :=
  match r with | .ok L => .inr (L.got, L.fixedLoad) | .error e => .inl e

/-- Kept slots in link order (components as listed, each in its own
order), not sorted by address. -/
theorem got_slots_kept :
    gotRes (link [unitA, libG2 [("abs", 0x403200)], libcG [("helper", 0x403108), ("puts", 0x403100)]] envRetL) =
        .inr ([("abs", 0x403200), ("helper", 0x403108), ("puts", 0x403100)], false) ∧
      gotRes (linkWith [] [unitA, libG2 [("abs", 0x403200)], libcG [("helper", 0x403108), ("puts", 0x403100)]]
        envRetL) = .inr ([("abs", 0x403200), ("helper", 0x403108), ("puts", 0x403100)], false) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `fixedLoad` is set when any component has it: only the last, or only
ours. -/
theorem got_fixedLoad_any :
    gotRes (link [unitA, libG2 [], { libcG [] with fixedLoad := true }] envRetL) = .inr ([], true) ∧
      gotRes (linkWith [] [unitA, libG2 [], { libcG [] with fixedLoad := true }] envRetL) = .inr ([], true) ∧
      gotRes (link [{ unitA with fixedLoad := true }, libcG []] envRetL) = .inr ([], true) ∧
      gotRes (linkWith [] [{ unitA with fixedLoad := true }, libcG []] envRetL) = .inr ([], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A slot past the end of its component's `.data` piece, in its `.text`,
in our `.data` (`0x403000`) or across two adjacent `.data` pieces of its
own component is dropped; another slot is kept. -/
theorem got_slot_outside_data_dropped :
    gotRes (link [unitA, libcG [("puts", 0x403114), ("helper", 0x403100)]] envRetL) =
        .inr ([("helper", 0x403100)], false) ∧
      gotRes (link [unitA, libcG [("puts", 0x401010)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libcG [("puts", 0x403000)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, { libc with pieces := libc.pieces ++ [opaquePiece .data 0x403100 16 [],
        opaquePiece .data 0x403110 16 []], gotSlots := [("puts", 0x40310c), ("helper", 0x403118)] }] envRetL) =
        .inr ([("helper", 0x403118)], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Only `.data` holds a slot: one in a foreign `.rodata` or `.bss`
piece is dropped. No alignment is asked: a contained slot at an odd
address is kept. -/
theorem got_slot_kind_dropped :
    gotRes (link [unitA, { libc with pieces := libc.pieces ++ [opaquePiece .rodata 0x402100 16 []], gotSlots := [("puts", 0x402100)] }] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, { libc with pieces := libc.pieces ++ [opaquePiece .bss 0x404100 16 []], gotSlots := [("puts", 0x404100)] }] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libcG [("puts", 0x403103)]] envRetL) = .inr ([("puts", 0x403103)], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Two slots that meet are both dropped, not the later one alone; a
third, apart, is kept. A candidate dropped for its place still counts:
one extending past its own piece's end, or one outside every piece of
its component (on `libG2`, at `0x403114`), drops the slot it meets. -/
theorem got_slot_overlap_dropped :
    gotRes (link [unitA, libcG [("puts", 0x403100), ("helper", 0x403104), ("abs", 0x403110)]] envRetL) =
        .inr ([("abs", 0x403110)], false) ∧
      gotRes (link [unitA, libcG [("puts", 0x403114), ("helper", 0x403110)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libG2 [("abs", 0x403114)], libcG [("helper", 0x403110)]] envRetL) =
        .inr ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Two slots for one name are both dropped: at two addresses, at one,
or in two components, by both links. -/
theorem got_slot_twice_dropped :
    gotRes (link [unitA, libcG [("puts", 0x403100), ("puts", 0x403108)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libcG [("puts", 0x403100), ("puts", 0x403100)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libG2 [("puts", 0x403200)], libcG [("puts", 0x403100)]] envRetL) = .inr ([], false) ∧
      gotRes (linkWith [] [unitA, libG2 [("puts", 0x403200)], libcG [("puts", 0x403100)]] envRetL) =
        .inr ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A candidate dropped for its owner or its name still counts: a slot
on our unit for `puts` drops the foreign `puts` slot, and a slot for our
`counter` drops the slot it meets; a `puts` slot outside its piece drops
the contained `puts` slot. -/
theorem got_slot_dropped_still_clashes :
    gotRes (link [{ unitA with gotSlots := [("puts", 0x403000)] }, libcG [("puts", 0x403100)]] envRetL) =
        .inr ([], false) ∧
      gotRes (link [unitA, libcG [("counter", 0x403100), ("puts", 0x403104)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libcG [("puts", 0x403100), ("puts", 0x403120)]] envRetL) = .inr ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A slot for a name our unit defines (`counter`), for a label of ours
that no row defines (`msg`), and a slot on our unit, are dropped. -/
theorem got_slot_ours_dropped :
    gotRes (link [unitA, libcG [("counter", 0x403100)]] envRetL) = .inr ([], false) ∧
      gotRes (link [unitA, libcG [("msg", 0x403100)]] envRetL) = .inr ([], false) ∧
      gotRes (link [{ unitA with gotSlots := [("puts", 0x403000)] }, libc] envRetL) = .inr ([], false) ∧
      gotRes (linkWith [] [unitA, libcG [("counter", 0x403100)]] envRetL) = .inr ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The renaming of the joint link (`renameComp`, `qualName`) for image
`i`, whose private name is `helper`. -/
def renHelper (i : Nat) (s : Label) : Label := if s == "helper" then qualName i s else s

/-- **The joint link renames slot names with the image's other names**
(`renameComp`, with a renaming `renHelper i` that qualifies `helper` as
image `i`'s `DynImage.ren` does a private name): two images' slots for
`helper` become two names, both kept.
A slot whose name as written holds a `$` (a qualified spelling) is not
renamed but listed twice, so the clash rule drops it: it cannot stand
for another image's private name (here it takes `helper$1`'s slot with
it), and its range still counts, so a slot it meets is dropped too. -/
theorem got_slot_renamed :
    gotKept [renameComp (renHelper 0) (libcG [("helper", 0x403100)]),
        renameComp (renHelper 1) (libG2 [("helper", 0x403200)])] =
      [("helper$0", 0x403100), ("helper$1", 0x403200)] ∧
    gotKept [renameComp (renHelper 0) (libcG [("helper", 0x403100), ("helper$1", 0x403108)]),
        renameComp (renHelper 1) (libG2 [("helper", 0x403200)])] = [("helper$0", 0x403100)] ∧
    gotKept [renameComp (renHelper 0) (libcG [("helper", 0x403100), ("raw$1", 0x403104)])] = [] ∧
    gotKept [renameComp (renHelper 0) (libcG [("raw$1", 0x403204)]),
        renameComp (renHelper 1) (libG2 [("helper", 0x403200)])] = [] ∧
    gotKept [renameComp (renHelper 1) (libcG [("helper", 0x403100), ("helper$1", 0x403108)])] = [] ∧
    gotKept [renameComp (renHelper 1) (libG2 [("helper", 0x403200)]),
        renameComp (renHelper 0) (libcG [("helper", 0x403100), ("helper$1", 0x403108)])] =
      [("helper$0", 0x403100)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A GOT load of `helper` from our unit. -/
def gotHelper : AddrExpr := { base := some .rip, idx := none, disp := .sym .got "helper", seg := none }

def gotLoadI : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem gotHelper))) false

/-- **A `.got` operand whose name has no kept slot stays refused**
(`modifier`, from `Linked.wfErrors`): here both of `helper`'s slots are
dropped, as the same links without the `.got` operand show. Until the
model reads the GOT, an operand with a kept slot is refused as well. -/
theorem got_ref_dropped_slot_rejected :
    gotRes (link [unitLoad gotLoadI, libcG [("helper", 0x403100), ("helper", 0x403108)]] envRetL) =
        .inl [.modifier 0x401000 .got "helper"] ∧
      gotRes (link [unitA, libcG [("helper", 0x403100), ("helper", 0x403108)]] envRetL) = .inr ([], false) ∧
      gotRes (linkWith [] [unitLoad gotLoadI, libcG [("helper", 0x403100), ("helper", 0x403108)]] envRetL) =
        .inl [.modifier 0x401000 .got "helper"] ∧
      gotRes (link [unitLoad gotLoadI, libcG [("helper", 0x403100)]] envRetL) =
        .inl [.modifier 0x401000 .got "helper"] ∧
      gotRes (linkWith [] [unitLoad gotLoadI, libcG [("helper", 0x403100)]] envRetL) =
        .inl [.modifier 0x401000 .got "helper"] ∧
      gotRes (link [unitA, libcG [("helper", 0x403100)]] envRetL) = .inr ([("helper", 0x403100)], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A GOT load of `missing`, which nothing defines. -/
def gotMissingI : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
  { base := some .rip, idx := none, disp := .sym .got "missing", seg := none }))) false

/-- A `.got` operand of a name nothing defines gets `undefinedRef` and
`modifier`, with or without a keepable slot for it: the slot defines
nothing. -/
theorem got_ref_undefined_rejected :
    gotRes (link [unitLoad gotMissingI, libcG [("missing", 0x403100)]] envRetL) =
        .inl [.undefinedRef 0 "missing", .modifier 0x401000 .got "missing"] ∧
      gotRes (link [unitLoad gotMissingI, libcG []] envRetL) =
        .inl [.undefinedRef 0 "missing", .modifier 0x401000 .got "missing"] ∧
      gotRes (linkWith [] [unitLoad gotMissingI, libcG [("missing", 0x403100)]] envRetL) =
        .inl [.undefinedRef 0 "missing", .modifier 0x401000 .got "missing"] ∧
      gotRes (linkWith [] [unitLoad gotMissingI, libcG []] envRetL) =
        .inl [.undefinedRef 0 "missing", .modifier 0x401000 .got "missing"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### RELRO ranges (`Linked.relroKept`)

A foreign component's `PT_GNU_RELRO` range reaches `Linked.relro`, and so
`toImage.readOnly`, only when it meets no other component's piece and no
object our units may modify. A dropped range never makes the link fail;
the full image check refuses every image whose model dropped a range
(`ImageCheck.modelWith`, `ImageTests.model_relro`), and
`ImageCheck.dynamicProblems` refuses one over our `.data`
(`ElfTests.dyn_problems_relro_data`). -/

/-- The `.relro` of a link result (`[(0, 0)]` on a link error, which no test
expects). -/
def relroOf : Except (List LinkError) Linked → List (Nat × Nat)
  | .ok L => L.relro
  | .error _ => [(0, 0)]

/-- A foreign `.data` piece defining the object `table` (4 bytes), with a
RELRO range over it. -/
def libcD : Component :=
  { libc with
    pieces := libc.pieces ++ [opaquePiece .data 0x403800 4 [("table", 0)]]
    defs := libc.defs ++ [{ name := "table", func := false, size := 4 }]
    relro := [(0x403800, 0x403c00)] }

/-- A foreign range over a foreign-only piece holding no object of ours is
kept, and is read-only in the image. -/
theorem relro_kept :
    relroOf (link [unitA, libcD] envRetL) = [(0x403800, 0x403c00)] ∧
      (match link [unitA, libcD] envRetL with
        | .ok L => (L.toImage st).readOnly
        | .error _ => []) = [(0x402000, 0x402003), (0x403800, 0x403c00)] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A foreign range over our `.data` is dropped, and the link still
succeeds. -/
theorem relro_over_our_data_dropped : errors (link [unitA, { libc with relro := [(0x403000, 0x404000)] }] envRetL) = [] ∧
    relroOf (link [unitA, { libc with relro := [(0x403000, 0x404000)] }] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A foreign range over a foreign object our unit may modify is dropped,
and the link still succeeds. -/
theorem relro_over_writable_dropped : errors (link [unitW [("table", 4)], libcD] envRetL) = [] ∧
    relroOf (link [unitW [("table", 4)], libcD] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A label-only piece of another component (no bytes) inside the range
does not drop it. -/
theorem relro_label_piece_kept :
    relroOf (link [unitA, libcD, { libc with
      pieces := [opaquePiece .data 0x403900 0 [("mark", 0)]], defs := [{ name := "mark", func := false, size := 0 }] }] envRetL) =
      [(0x403800, 0x403c00)] := by
  decide +kernel

/-- A nonempty piece of another foreign component inside the range drops
it, and the link still succeeds. -/
theorem relro_other_foreign_dropped : errors (link [unitA, libcD, { libc with
      pieces := [opaquePiece .data 0x403900 4 [("mark", 0)]], defs := [{ name := "mark", func := false, size := 4 }] }] envRetL) = [] ∧
    relroOf (link [unitA, libcD, { libc with
      pieces := [opaquePiece .data 0x403900 4 [("mark", 0)]], defs := [{ name := "mark", func := false, size := 4 }] }] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- An object our unit may modify that ends exactly at the range's start,
or starts exactly at its end, does not drop it. -/
theorem relro_writable_endpoints_kept :
    relroOf (link [unitW [("table", 4)], { libcD with relro := [(0x403804, 0x403c00)] }] envRetL) =
        [(0x403804, 0x403c00)] ∧
      relroOf (link [unitW [("table", 4)], { libcD with relro := [(0x403400, 0x403800)] }] envRetL) =
        [(0x403400, 0x403800)] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A range that ends exactly at our `.bss` and starts exactly at the end
of our `.data` is kept: pieces meet a range only by a byte. -/
theorem relro_piece_endpoints_kept :
    relroOf (link [unitA, { libc with relro := [(0x403008, 0x404000)] }] envRetL) = [(0x403008, 0x404000)] := by
  decide +kernel

/-- A reversed range (`hi < lo`) is dropped, as an empty one is. -/
theorem relro_reversed_dropped :
    relroOf (link [unitA, { libcD with relro := [(0x403c00, 0x403800)] }] envRetL) = [] := by
  decide +kernel

/-- An object our unit may modify of size 0 inside the range (no byte of
it there) does not drop it. -/
theorem relro_empty_writable_kept :
    relroOf (link [unitW [("table", 0)], { libcD with relro := [(0x4037ff, 0x403c00)] }] envRetL) =
      [(0x4037ff, 0x403c00)] := by
  decide +kernel

/-- Every range that qualifies is kept, in component order: two of one
component around one it drops (over our `.data`), and one of another
component. -/
theorem relro_several_kept :
    relroOf (link [unitA, { libcD with relro := [(0x403800, 0x403900), (0x403000, 0x404000), (0x403a00, 0x403c00)] },
      { libc with pieces := [], defs := [], relro := [(0x405000, 0x406000)] }] envRetL) =
      [(0x403800, 0x403900), (0x403a00, 0x403c00), (0x405000, 0x406000)] := by
  decide +kernel

/-- A foreign component's `writable` entries drop no range: they are no
objects our units may modify. -/
theorem relro_foreign_writable_kept :
    relroOf (link [unitA, { libcD with writable := [("table", 4)] }] envRetL) = [(0x403800, 0x403c00)] := by
  decide +kernel

/-- A writable entry after a disjoint one, at a preempting definition's
address: our weak `counter` loses to a foreign one at `0x403100`, so the
range over that one is dropped, while a disjoint range of the same
component is kept. -/
theorem relro_preempted_writable_dropped :
    errors (link [{ weakA with writable := [("buf", 16), ("counter", 8)] }, libc,
      { strongCounter with relro := [(0x403100, 0x403108), (0x403800, 0x403c00)] }] envRetL) = [] ∧
    relroOf (link [{ weakA with writable := [("buf", 16), ("counter", 8)] }, libc,
      { strongCounter with relro := [(0x403100, 0x403108), (0x403800, 0x403c00)] }] envRetL) = [(0x403800, 0x403c00)] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- An empty range is dropped. -/
theorem relro_empty_dropped :
    relroOf (link [unitA, { libcD with relro := [(0x403800, 0x403800)] }] envRetL) = [] := by
  decide +kernel

/-! ### The link with commons (`linkWith`; docs/design/COMMONS.md, section 4)

Issue #1075's tests. The fixtures: `ourC cds rs`, one of our units with a
`.text` piece at `0x401000` (`main`, a RIP-relative load of each name of
`rs`, `ret`) and the definitions `cds`; `libc` for the environment's
return label; `fc cds pieces`, a foreign component. `comm n s a` is a
valid common request. Each test asserts the whole error list, or the
projection it names. -/

namespace Commons

/-- `mov rax, [rip + l]` (7 bytes). -/
def loadOf (l : Label) : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction, seg := none }))) false

/-- One of our units: `main: load each of rs; ret`, with `main` and the
definitions `cds`. -/
def ourC (cds : List SymDef) (rs : List Label) : Component where
  relro := []
  foreign := false
  pieces := [{ foreign := false, kind := .text, base := 0x401000,
                dirs := ⟨.label "main", 0⟩ :: rs.map (fun l => ⟨.instr (loadOf l), 7⟩) ++ [⟨.instr retI, 1⟩] }]
  defs := { name := "main", size := 7 * rs.length + 1 } :: cds

/-- A common request of `n`, `s` bytes aligned to `a`. -/
def comm (n : Label) (s a : Nat) : SymDef := { name := n, func := false, size := s, form := .common a }

/-- A foreign component. -/
def fc (cds : List SymDef) (ps : List Piece := []) (relro : List (Nat × Nat) := []) : Component where
  relro
  foreign := true
  pieces := ps
  defs := cds

/-- A strong foreign object `n` of `s` bytes at `b` in `.data`. -/
def strongObj (n : Label) (b s : Nat) : Component :=
  fc [{ name := n, func := false, size := s }] [opaquePiece .data b s [(n, 0)]]

/-- A piece's shape: classification, kind, base, end and labels. -/
def shape (p : Piece) : Bool × SecKind × Nat × Nat × List Label := (p.foreign, p.kind, p.base, p.hi, p.labels)

def resOf (r : Except (List LinkError) Linked) (n : Label) : Option Resolution :=
  match r with | .ok L => L.resolution n | .error _ => none

def provOf (r : Except (List LinkError) Linked) (n : Label) : Option SymDef :=
  match r with | .ok L => L.providerDef n | .error _ => none

def commonsOf (r : Except (List LinkError) Linked) : List (Bool × SecKind × Nat × Nat × List Label) :=
  match r with | .ok L => L.commonPieces.map shape | .error _ => []

def tailsOf (r : Except (List LinkError) Linked) : List (Nat × Nat) :=
  match r with | .ok L => L.commonTails | .error _ => [(0, 0)]

def addrOf (r : Except (List LinkError) Linked) (n : Label) : Option Int64 :=
  match r with | .ok L => L.addr n | .error _ => none

def symsOf (r : Except (List LinkError) Linked) : List SymDef :=
  match r with | .ok L => L.symbols | .error _ => []

/-- The placed pieces with their owners. -/
def placedOf (r : Except (List LinkError) Linked) : List ((Bool × SecKind × Nat × Nat × List Label) × Option Nat) :=
  match r with | .ok L => (L.pieces.map shape).zip L.owners | .error _ => []

/-! #### Common storage, its pieces and its symbol -/

/-- Our 4-byte common `x` and a foreign 16-byte one: the allocation is 16
bytes aligned to 16, our 4 bytes a nonforeign `.bss` piece labelled `x`
at the base, the other 12 a foreign split tail; the output symbol is the
allocation's; the generated pieces have no owner. -/
def commonLink : Except (List LinkError) Linked :=
  linkWith [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 16]] envRetL

theorem common_storage :
    errors commonLink = [] ∧ resOf commonLink "x" = some (.commonStorage 16 16) ∧
      commonsOf commonLink = [(false, .bss, 0x405000, 0x405004, ["x"]), (true, .bss, 0x405004, 0x405010, [])] ∧
      tailsOf commonLink = [(0x405004, 0x405010)] ∧ addrOf commonLink "x" = some 0x405000 ∧
      (symsOf commonLink).find? (·.name == "x") = some { name := "x", weak := false, func := false, size := 16 } ∧
      (placedOf commonLink == [((false, .text, 0x401000, 0x401008, ["main"]), some 0),
        ((true, .text, 0x401010, 0x401020, ["helper", envRetL]), some 1),
        ((false, .bss, 0x405000, 0x405004, ["x"]), none), ((true, .bss, 0x405004, 0x405010, []), none)]) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A second unit of ours, `aux` at `0x401100`, with the definitions
`cds`. -/
def ourAux (cds : List SymDef) : Component where
  relro := []
  foreign := false
  pieces := [{ foreign := false, kind := .text, base := 0x401100, dirs := [⟨.label "aux", 0⟩, ⟨.instr retI, 1⟩] }]
  defs := { name := "aux", size := 1 } :: cds

/-- Two nonforeign requests, 4 and 8 bytes, and a foreign 16: our part of
the allocation is the largest of ours, 8 bytes, in either order of our
units, and the split tail is the rest. -/
theorem common_ours_max :
    let r := linkWith [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], ourAux [comm "x" 8 8], libc, fc [comm "x" 16 16]] envRetL
    let r' := linkWith [("x", 0x405000)] [ourC [comm "x" 8 8] ["x"], ourAux [comm "x" 4 4], libc, fc [comm "x" 16 16]] envRetL
    errors r = [] ∧ commonsOf r = [(false, .bss, 0x405000, 0x405008, ["x"]), (true, .bss, 0x405008, 0x405010, [])] ∧
      tailsOf r = [(0x405008, 0x405010)] ∧
    errors r' = [] ∧ commonsOf r' = [(false, .bss, 0x405000, 0x405008, ["x"]), (true, .bss, 0x405008, 0x405010, [])] ∧
      tailsOf r' = [(0x405008, 0x405010)] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Only foreign requests: the whole allocation is one foreign piece
labelled `x`, and it is no split tail. -/
theorem common_foreign_only :
    let r := linkWith [("x", 0x405000)] [ourC [] ["x"], libc, fc [comm "x" 8 8]] envRetL
    errors r = [] ∧ commonsOf r = [(true, .bss, 0x405000, 0x405008, ["x"])] ∧ tailsOf r = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Our request the largest: one nonforeign piece, no tail. -/
theorem common_ours_largest :
    let r := linkWith [("x", 0x405000)] [ourC [comm "x" 16 8] ["x"], libc, fc [comm "x" 8 8]] envRetL
    errors r = [] ∧ commonsOf r = [(false, .bss, 0x405000, 0x405010, ["x"])] ∧ tailsOf r = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The merge takes the two maxima from different requests**: `(16, 4)`
and `(8, 64)` give `.commonStorage 16 64`, in both orders. -/
theorem common_two_maxima :
    resOf (linkWith [("x", 0x405040)] [ourC [] ["x"], libc, fc [comm "x" 16 4], fc [comm "x" 8 64]] envRetL) "x" =
        some (.commonStorage 16 64) ∧
      resOf (linkWith [("x", 0x405040)] [ourC [] ["x"], libc, fc [comm "x" 8 64], fc [comm "x" 16 4]] envRetL) "x" =
        some (.commonStorage 16 64) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A base divisible by 4 but not by 64, for that merge, is
`commonBase` for the name, in both input orders. -/
theorem common_two_maxima_base :
    errors (linkWith [("x", 0x405020)] [ourC [] ["x"], libc, fc [comm "x" 16 4], fc [comm "x" 8 64]] envRetL) =
        [.commonBase "x"] ∧
      errors (linkWith [("x", 0x405020)] [ourC [] ["x"], libc, fc [comm "x" 8 64], fc [comm "x" 16 4]] envRetL) =
        [.commonBase "x"] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! #### Each resolution case -/

/-- A strong regular definition preempts the commons, before or after
them, even a larger common: it is the provider (its row, by
`InputDefId`), the common needs no base and has no pieces, the strong
label is the address, and the output row is the strong definition's,
of its own size 8, not the common's 32. -/
theorem res_strong_preempts :
    let r := linkWith [] [ourC [comm "x" 32 4] ["x"], libc, strongObj "x" 0x403000 8] envRetL
    let r' := linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 8, fc [comm "x" 32 4]] envRetL
    errors r = [] ∧ resOf r "x" = some (.regular ⟨2, "x", 0⟩) ∧ commonsOf r = [] ∧
      addrOf r "x" = some 0x403000 ∧ provOf r "x" = some { name := "x", func := false, size := 8 } ∧
      (symsOf r).find? (·.name == "x") = some { name := "x", func := false, size := 8 } ∧
      errors r' = [] ∧ resOf r' "x" = some (.regular ⟨2, "x", 0⟩) ∧ commonsOf r' = [] ∧
      addrOf r' "x" = some 0x403000 ∧ provOf r' "x" = some { name := "x", func := false, size := 8 } ∧
      (symsOf r').find? (·.name == "x") = some { name := "x", func := false, size := 8 } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A weak definition never wins over a common: common storage, and the
weak label is erased. -/
theorem res_weak_loses_to_common :
    let r := linkWith [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 8 }] [opaquePiece .data 0x403000 8 [("x", 0)]]] envRetL
    errors r = [] ∧ resOf r "x" = some (.commonStorage 4 4) ∧ addrOf r "x" = some 0x405000 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The exact winning row**: a component with two weak rows for `x`,
sizes 1 then 4, at its one label: the first row wins (`nth = 0`), with
its own size. -/
theorem res_first_weak_row :
    let r := linkWith [] [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 1 }, { name := "x", weak := true, func := false, size := 4 }]
        [opaquePiece .data 0x403000 4 [("x", 0)]]] envRetL
    errors r = [] ∧ resOf r "x" = some (.regular ⟨2, "x", 0⟩) ∧ (provOf r "x").map (·.size) = some 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A weak then a strong row of `x` in one component, at its one label:
the strong row wins (`nth = 1`), and the shared label survives. -/
theorem res_weak_then_strong_row :
    let r := linkWith [] [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 1 }, { name := "x", func := false, size := 4 }]
        [opaquePiece .data 0x403000 4 [("x", 0)]]] envRetL
    errors r = [] ∧ resOf r "x" = some (.regular ⟨2, "x", 1⟩) ∧
      provOf r "x" = some { name := "x", func := false, size := 4 } ∧ addrOf r "x" = some 0x403000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `nth` counts the definitions of the name, not the component's whole
list: a definition of `g` before `x` does not change `x`'s identity. -/
theorem res_identity_by_name :
    resOf (linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 4] envRetL) "x" = some (.regular ⟨2, "x", 0⟩) ∧
      resOf (linkWith [] [ourC [] ["x"], libc, fc [{ name := "g", func := false, size := 4 }, { name := "x", func := false, size := 4 }]
        [opaquePiece .data 0x403000 8 [("g", 4), ("x", 0)]]] envRetL) "x" = some (.regular ⟨2, "x", 0⟩) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Erasure per component and name: with a losing weak `x` elsewhere, the
winning component keeps its one label of `x` whether its weak row comes
before or after its strong one; the loser's label is blanked. -/
theorem erase_weak_either_side :
    (addrOf (linkWith [] [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403100 4 [("x", 0)]],
      fc [{ name := "x", weak := true, func := false, size := 4 }, { name := "x", func := false, size := 4 }]
        [opaquePiece .data 0x403000 4 [("x", 0)]]] envRetL) "x" = some 0x403000) ∧
    (addrOf (linkWith [] [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403100 4 [("x", 0)]],
      fc [{ name := "x", func := false, size := 4 }, { name := "x", weak := true, func := false, size := 4 }]
        [opaquePiece .data 0x403000 4 [("x", 0)]]] envRetL) "x" = some 0x403000) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Two foreign components, each with one weak `x`: the first component's
row wins in either order, its label survives and is the address. -/
theorem res_first_weak_component :
    let wA := fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403000 4 [("x", 0)]]
    let wB := fc [{ name := "x", weak := true, func := false, size := 8 }] [opaquePiece .data 0x403100 8 [("x", 0)]]
    let r := linkWith [] [ourC [] ["x"], libc, wA, wB] envRetL
    let r' := linkWith [] [ourC [] ["x"], libc, wB, wA] envRetL
    errors r = [] ∧ resOf r "x" = some (.regular ⟨2, "x", 0⟩) ∧ (provOf r "x").map (·.size) = some 4 ∧
      addrOf r "x" = some 0x403000 ∧
    errors r' = [] ∧ resOf r' "x" = some (.regular ⟨2, "x", 0⟩) ∧ (provOf r' "x").map (·.size) = some 8 ∧
      addrOf r' "x" = some 0x403100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- No definition: a successful link with no resolution of `x`, and our
reference is `undefinedRef`. -/
theorem res_none_undefined :
    (match linkWith [] [ourC [] [], libc] envRetL with
      | .ok L => L.resolution "x" == none
      | .error _ => false) = true ∧
      errors (linkWith [] [ourC [] ["x"], libc] envRetL) = [.undefinedRef 0 "x"] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `defNotLabel` checks every regular row, losers included: a losing
foreign weak `x` with no label of its own is refused, with its
component's index, beside a labelled strong winner. -/
theorem res_loser_not_label :
    errors (linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 4,
      fc [{ name := "x", weak := true, func := false, size := 4 }]] envRetL) = [.defNotLabel 3 "x"] := by
  decide +kernel

/-- Our reference to a name with two labelled strong definitions:
`multiplyDefined`, not `undefinedRef`. -/
theorem res_conflict_multiply :
    errors (linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 4, strongObj "x" 0x403100 4] envRetL) =
      [.multiplyDefined "x"] := by
  decide +kernel

/-! #### `badCommon`: one otherwise valid common per guard -/

/-- Each guard refuses an otherwise valid common of ours: weak; a
function; zero size (with a valid alignment); zero alignment; an
alignment that is not a power of two. -/
theorem bad_common_guards :
    [{ comm "x" 4 4 with weak := true }, { comm "x" 4 4 with func := true }, comm "x" 0 4, comm "x" 4 0,
        comm "x" 4 12].map (fun d => errors (linkWith [("x", 0x405000)] [ourC [d] ["x"], libc] envRetL)) =
      [[.badCommon "x"], [.badCommon "x"], [.badCommon "x"], [.badCommon "x"], [.badCommon "x"]] ∧
      errors (linkWith [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- An invalid request merged with a valid larger one is still refused:
`(16, 16)` and `(4, 3)` of `x`, with a base valid for the merge. -/
theorem bad_common_merged :
    errors (linkWith [("x", 0x405000)] [ourC [] ["x"], libc, fc [comm "x" 16 16], fc [comm "x" 4 3]] envRetL) =
      [.badCommon "x"] := by
  decide +kernel

/-- A common backed by a same-name label of its component is refused
(foreign: a common names no label). -/
theorem bad_common_label :
    errors (linkWith [("x", 0x405000)] [ourC [] ["x"], libc, fc [comm "x" 4 4] [opaquePiece .data 0x403000 4 [("x", 0)]]]
      envRetL) = [.badCommon "x"] := by
  decide +kernel

/-- A shadowed malformed common is validated though a strong definition
preempts it. -/
theorem bad_common_shadowed :
    errors (linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 4, fc [comm "x" 4 3]] envRetL) =
      [.badCommon "x"] := by
  decide +kernel

/-- Validation comes first: a malformed request with a missing base gives
`badCommon` alone. -/
theorem bad_common_first :
    errors (linkWith [] [ourC [comm "x" 4 3] ["x"], libc] envRetL) = [.badCommon "x"] := by
  decide +kernel

/-! #### `commonBase` -/

/-- Each cause: a missing base, a duplicate, a misaligned one, a base for
a regular winner, and a base for a name no component mentions. -/
theorem common_base_causes :
    errors (linkWith [] [ourC [comm "x" 4 4] ["x"], libc] envRetL) = [.commonBase "x"] ∧
    errors (linkWith [("x", 0x405000), ("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc] envRetL) = [.commonBase "x"] ∧
    errors (linkWith [("x", 0x405002)] [ourC [comm "x" 4 4] ["x"], libc] envRetL) = [.commonBase "x"] ∧
    errors (linkWith [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc, strongObj "x" 0x403000 4] envRetL) =
      [.commonBase "x"] ∧
    errors (linkWith [("x", 0x405000), ("y", 0x406000)] [ourC [comm "x" 4 4] ["x"], libc] envRetL) =
      [.commonBase "y"] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Two allocations that overlap, and two at one base, fail the layout. -/
theorem common_overlap :
    errors (linkWith [("x", 0x405000), ("y", 0x405008)] [ourC [comm "x" 16 8, comm "y" 8 8] ["x", "y"], libc] envRetL) =
      [.layout 0x405008] ∧
    errors (linkWith [("x", 0x405000), ("y", 0x405000)] [ourC [comm "x" 8 8, comm "y" 8 8] ["x", "y"], libc] envRetL) =
      [.layout 0x405000] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- An 8-byte allocation at `2 ^ 47 − 4`, alignment 4 (a valid base), ends
past `2 ^ 47`: `tooHigh`. At `2 ^ 47 − 8` it ends at `2 ^ 47` and links. -/
theorem common_high :
    errors (linkWith [("x", 2 ^ 47 - 4)] [ourC [comm "x" 8 4] ["x"], libc] envRetL) = [.tooHigh] ∧
      errors (linkWith [("x", 2 ^ 47 - 8)] [ourC [comm "x" 8 8] ["x"], libc] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-! #### Arity on the combined winner -/

/-- A foreign function `f` whose text piece holds its label. -/
def fnF (b : Nat) (ar : Option Nat) : Component :=
  fc [{ name := "f", size := 4, arity := ar }] [opaquePiece .text b 4 [("f", 0)]]

/-- `unitA` calling `f` (its `call helper` retargeted). -/
def callF : Component :=
  { unitA with pieces := unitA.pieces.map fun p => { p with dirs := p.dirs.map fun d => match d.directive with
      | .instr (.regular .W64 .W64 (.call _ false) false) =>
        ⟨.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "f") .after_current_instruction)) false) false), 5⟩
      | _ => d } }

/-- `unitA` with a data word `&f` in a `.data` piece of its own. -/
def addrF : Component :=
  { unitA with
    pieces := unitA.pieces ++ [{ foreign := false, kind := .data, base := 0x403800,
                                 dirs := [⟨.label "fptr", 0⟩, ⟨.word 8 (.label "f"), 8⟩] }] }

/-- An earlier foreign common of `f` does not hide the strong function
that wins: arity 7 is `arity`; with no metadata, our call of it is
`noArity`, and so is a reference only by address. `link`, which reads
the common as a regular strong definition, reports two strong
definitions and a definition with no label instead. -/
theorem arity_combined_winner :
    errors (linkWith [] [unitA, libc, fc [comm "f" 8 8], fnF 0x401030 (some 7)] envRetL) = [.arity "f"] ∧
    errors (linkWith [] [callF, libc, fc [comm "f" 8 8], fnF 0x401030 none] envRetL) = [.noArity "f"] ∧
    errors (linkWith [] [addrF, libc, fc [comm "f" 8 8], fnF 0x401030 none] envRetL) = [.noArity "f"] ∧
    errors (link [unitA, libc, fc [comm "f" 8 8], fnF 0x401030 (some 7)] envRetL) =
      [.multiplyDefined "f", .defNotLabel 2 "f"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! #### Labels before erasure -/

/-- One foreign component with a weak `x` and a strong `x` at different
labels: refused (same-name rows share one label). Its row wins, so both
labels survive erasure: the repeated occurrence is reported once, by
`Linked.wfErrors`, not again before erasure. -/
theorem two_labels_refused :
    errors (linkWith [] [ourC [] ["x"], libc,
      fc [{ name := "x", weak := true, func := false, size := 4 }, { name := "x", func := false, size := 4 }]
        [opaquePiece .data 0x403000 8 [("x", 0), ("x", 4)]]] envRetL) = [.duplicateLabel "x"] := by
  decide +kernel

/-- **The label premise of the transfer**: a losing foreign component with
two `x` labels, both erased. `link` accepts it (`wfErrors` sees no
duplicate after erasure); `linkWith []` refuses it before erasure. The
acceptance case: several rows sharing the one label. -/
theorem two_erased_labels :
    errors (link [ourC [] ["x"], libc, strongObj "x" 0x403000 4,
      fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403100 8 [("x", 0), ("x", 4)]]] envRetL) = [] ∧
    errors (linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 4,
      fc [{ name := "x", weak := true, func := false, size := 4 }] [opaquePiece .data 0x403100 8 [("x", 0), ("x", 4)]]] envRetL) =
      [.duplicateLabel "x"] ∧
    errors (linkWith [] [ourC [] ["x"], libc, strongObj "x" 0x403000 4,
      fc [{ name := "x", weak := true, func := false, size := 4 }, { name := "x", weak := true, func := false, size := 8 }]
        [opaquePiece .data 0x403100 8 [("x", 0)]]] envRetL) = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! #### `link` unchanged, and the transfer -/

/-- `link`'s full error list, with two labelled strong definitions among
the errors, is as before; `linkWith []` on the same input reports the
same errors (no common-form definition, labels once per foreign
component). -/
theorem link_compat_errors :
    errors (link [ourC [] ["x", "y"], libc, strongObj "x" 0x403000 4, strongObj "x" 0x403100 4] envRetL) =
      [.multiplyDefined "x", .undefinedRef 0 "y"] ∧
    errors (linkWith [] [ourC [] ["x", "y"], libc, strongObj "x" 0x403000 4, strongObj "x" 0x403100 4] envRetL) =
      [.multiplyDefined "x", .undefinedRef 0 "y"] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `link` reads every form as `regular`: a foreign common-form
definition with a matching label links as the corresponding
regular-form input does (same pieces, addresses, boundary, symbols but
for the recorded form), while `linkWith` refuses it (`badCommon`). -/
theorem link_reads_regular :
    let cs (fm : SymDef.Form) := [ourC [] ["x"], libc,
      fc [{ name := "x", func := false, size := 4, form := fm }] [opaquePiece .data 0x403000 4 [("x", 0)]]]
    errors (link (cs (.common 4)) envRetL) = [] ∧
      (match link (cs (.common 4)) envRetL, link (cs .regular) envRetL with
        | .ok L, .ok L' => L.pieces.map shape == L'.pieces.map shape && L.externs == L'.externs &&
            L.exported == L'.exported && L.addr "x" == L'.addr "x" &&
            L.symbols.map (fun d => { d with form := .regular }) == L'.symbols && L.relro == L'.relro
        | _, _ => false) = true ∧
      errors (linkWith [] (cs (.common 4)) envRetL) = [.badCommon "x"] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The transfer on the first fixture: `linkWith []` links it with
`link`'s pieces, boundary and symbols, each piece owned by its
component. -/
theorem fixture_linkWith :
    (match link [unitA, libc] envRetL, linkWith [] [unitA, libc] envRetL with
      | .ok L, .ok L' => L.pieces.map shape == L'.pieces.map shape && L.externs == L'.externs &&
          L.exported == L'.exported && L.symbols == L'.symbols && L'.owners == [some 0, some 1, some 0, some 0, some 0]
      | _, _ => false) = true := by
  decide +kernel

/-! #### RELRO candidates (settled items 13, 14) -/

/-- Our unit contributes the commons `x` and `y` (`int *const`), which
our code never references; each is strongly defined in a different GCC
object (`= &z`, `= &w`), with one `PT_GNU_RELRO` range over both: a
hand-built model of that layout (the GCC objects' real one, with the
file's page-rounded range, is `PieCommonsTests.gcc_relro_kept`).
`linkWith` keeps the range (the other foreign component's piece does
not drop it); `link`, of the same input without our commons, drops it. -/
def twoGcc (relro : List (Nat × Nat)) (ours : List SymDef := [comm "x" 8 8, comm "y" 8 8]) : List Component :=
  [ourC ours [], libc,
    fc [{ name := "x", func := false, size := 8 }, { name := "z", func := false, size := 4 }]
      [opaquePiece .data 0x403000 8 [("x", 0)], opaquePiece .data 0x403400 4 [("z", 0)]] relro,
    fc [{ name := "y", func := false, size := 8 }, { name := "w", func := false, size := 4 }]
      [opaquePiece .data 0x403008 8 [("y", 0)], opaquePiece .data 0x403404 4 [("w", 0)]]]

theorem relro_two_gcc_kept :
    errors (linkWith [] (twoGcc [(0x403000, 0x403010)]) envRetL) = [] ∧
      relroOf (linkWith [] (twoGcc [(0x403000, 0x403010)]) envRetL) = [(0x403000, 0x403010)] ∧
      relroOf (link (twoGcc [(0x403000, 0x403010)] []) envRetL) = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- An unreferenced `const` common of ours (no `writable` row) under a
foreign range: the nonforeign common piece drops the range. -/
theorem relro_const_common_dropped :
    errors (linkWith [("x", 0x403800)] [ourC [comm "x" 8 8] [], libc, fc [] [] [(0x403800, 0x403c00)]] envRetL) = [] ∧
      relroOf (linkWith [("x", 0x403800)] [ourC [comm "x" 8 8] [], libc, fc [] [] [(0x403800, 0x403c00)]] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A foreign component's input piece whose raw `foreign` flag is false
is classified by its component: another foreign owner's candidate over
it survives `linkWith`'s first filter (and `link` drops it). -/
theorem relro_placed_owner :
    let cs := [unitA, libcD, fc [{ name := "mark", func := false, size := 4 }]
      [{ opaquePiece .data 0x403900 4 [("mark", 0)] with foreign := false }]]
    relroOf (linkWith [] cs envRetL) = [(0x403800, 0x403c00)] ∧ relroOf (link cs envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A foreign range over the foreign tail of a split allocation, from the
split boundary, or over a wholly foreign common, survives (the
generated foreign pieces do not drop it). -/
theorem relro_over_foreign_common_kept :
    relroOf (linkWith [("x", 0x405000)] [ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 16] [] [(0x405004, 0x405010)]] envRetL) =
      [(0x405004, 0x405010)] ∧
    relroOf (linkWith [("x", 0x405000)] [ourC [] ["x"], libc, fc [comm "x" 8 8] [] [(0x405000, 0x405008)]] envRetL) =
      [(0x405000, 0x405008)] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `linkWith`'s second RELRO filter: a range the owner filter keeps (it
meets only a foreign piece) is dropped when it meets a foreign object
our unit may modify, and the link still succeeds. -/
theorem relro_with_writable_dropped :
    errors (linkWith [] [unitW [("table", 4)], libcD] envRetL) = [] ∧
      relroOf (linkWith [] [unitW [("table", 4)], libcD] envRetL) = [] ∧
      relroOf (linkWith [] [unitA, libcD] envRetL) = [(0x403800, 0x403c00)] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Another foreign component's piece does not drop a range under
`linkWith` (it does under `link`, `relro_other_foreign_dropped`); our
`.data` still does. -/
theorem relro_with_other_foreign_kept :
    relroOf (linkWith [] [unitA, libcD, { libc with
      pieces := [opaquePiece .data 0x403900 4 [("mark", 0)]], defs := [{ name := "mark", func := false, size := 4 }] }] envRetL) =
      [(0x403800, 0x403c00)] ∧
    relroOf (linkWith [] [unitA, { libc with relro := [(0x403000, 0x404000)] }] envRetL) = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `LinkWithFacts.linkWith_nil_of_link_relro` needs a premise: a range
of one of our units (against `hro`) over a foreign component's nonempty
piece, with no object our unit may modify, is dropped by `link` and kept
by `linkWith []`, and both succeed. -/
theorem relro_transfer_needs_nonforeign_empty :
    let cs := [{ unitA with relro := [(0x403800, 0x403c00)] }, { libcD with relro := [] }]
    errors (link cs envRetL) = [] ∧ errors (linkWith [] cs envRetL) = [] ∧
      relroOf (link cs envRetL) = [] ∧ relroOf (linkWith [] cs envRetL) = [(0x403800, 0x403c00)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `LinkWithFacts.linkWith_nil_of_link_relro` needs a premise: a foreign
range over another foreign component's nonempty piece (against `hone`),
with our unit's ranges empty, is dropped by `link` and kept by
`linkWith []`, and both succeed. -/
theorem relro_transfer_needs_one_foreign :
    let cs := [unitA, libcD, { libc with
      pieces := [opaquePiece .data 0x403900 4 [("mark", 0)]], defs := [{ name := "mark", func := false, size := 4 }] }]
    errors (link cs envRetL) = [] ∧ errors (linkWith [] cs envRetL) = [] ∧
      relroOf (link cs envRetL) = [] ∧ relroOf (linkWith [] cs envRetL) = [(0x403800, 0x403c00)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! #### `Link.link` is its definition at 29b9253fb -/

/-- `Linked.relroKept` as it was at origin/main 29b9253fb, when it
computed its candidates (`relroCandidates`) itself. -/
def relroKeptOld (cs : List Component) (L : Linked) : List (Nat × Nat) :=
  match Linked.relroCandidates cs with
  | [] => []
  | rs =>
    let ws := L.writableExtents cs
    rs.filter fun (lo, hi) => ws.all fun (a, b) => b ≤ a || b ≤ lo || hi ≤ a

/-- `Link.link` as it was at origin/main 29b9253fb (the baseline),
verbatim but for the name, `relroKeptOld`, the later per-object
read-only check (`Linked.readOnlyObjects`, B(iv)a) and the later GOT
fields (`Linked.got`, `Linked.fixedLoad`, #859), which it fills exactly
as `Link.link` does. The `Linked` it builds leaves the commons fields
(`inputs`, `owners`, `commonPieces`, `commonTails`) at their empty
defaults, as at the baseline. -/
def linkOld (cs : List Component) (envRet : Label) (prof : Profile := .exe) : Except (List LinkError) Linked :=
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
      profile := prof
      got := gotKept cs
      fixedLoad := cs.any (·.fixedLoad) }
  let env := if prof == .lib || pieces.any fun p => p.foreign && p.kind == .text && envRet ∈ p.labels then []
    else [LinkError.envRet envRet]
  let noArity := ((cs.filter (!·.foreign)).flatMap Component.mentions).eraseDups.filterMap fun l =>
    match winner cs l with
    | some (i, d) =>
      if (cs[i]?.map Component.foreign).getD true && d.func && d.arity.isNone then some (LinkError.noArity l) else none
    | none => none
  let roObj := L.readOnlyObjects cs
  let errs := multi ++ undef ++ notLabel ++ noArity ++ L.wfErrors ++ env ++ roObj
  -- No check above reads `relro`.
  if errs.isEmpty then
    .ok { L with relro := relroKeptOld cs L, envRet := if prof == .lib then freshLabel L.exe.program else envRet }
  else .error errs


/-- **`Link.link` is unchanged**: it is its definition at 29b9253fb, as
amended above, on every input. -/
theorem link_eq_old (cs : List Component) (envRet : Label) (prof : Profile) :
    link cs envRet prof = linkOld cs envRet prof := rfl

/-! #### GOT slots and common allocations (#859) -/

/-- **A common allocation and a GOT slot** (#859): our common `x` placed
over a slot inside the GOT's `.data` piece fails the layout; placed at
the piece's end, where the slot ends, the link succeeds and keeps the
slot. A slot for `x`, a name of ours by its definition row alone (the
request has no label), is dropped. A wholly foreign common `y` over the
GOT piece, and the foreign tail of a split common `z` (our 8-byte
prefix at `0x4030d8`, the foreign 32-byte request's tail from
`0x4030e0`) reaching into it, fail the layout too. -/
theorem got_slot_common :
    gotRes (linkWith [("x", 0x403108)] [ourC [comm "x" 8 8] ["x"], libcG [("puts", 0x403108)]] envRetL) =
        .inl [.layout 0x403108] ∧
      gotRes (linkWith [("x", 0x403118)] [ourC [comm "x" 8 8] ["x"], libcG [("puts", 0x403110)]] envRetL) =
        .inr ([("puts", 0x403110)], false) ∧
      gotRes (linkWith [("x", 0x403118)] [ourC [comm "x" 8 8] ["x"], libcG [("x", 0x403100)]] envRetL) =
        .inr ([], false) ∧
      gotRes (linkWith [("y", 0x403108)] [ourC [] [], libcG [("puts", 0x403100)], fc [comm "y" 8 8]] envRetL) =
        .inl [.layout 0x403108] ∧
      gotRes (linkWith [("z", 0x4030d8)] [ourC [comm "z" 8 8] ["z"], libcG [("puts", 0x403100)],
        fc [comm "z" 32 8]] envRetL) = .inl [.layout 0x403100] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A link's pieces, each by its shape (`shape`), its loaded object
(`Piece.image`) and its directives' sizes, with its kept read-only
ranges, or `none`. Directives have no equality, so their sizes stand
for them. -/
def piecesOf (r : Except (List LinkError) Linked) :
    Option (List ((Bool × SecKind × Nat × Nat × List Label) × Nat × List Nat) × List (Nat × Nat)) :=
  match r with
  | .ok L => some (L.pieces.map fun p => (shape p, p.image, p.dirs.map (·.size)), L.relro)
  | .error _ => none

/-- A dropped candidate changes nothing else of the link: its pieces (by
shape, loaded object and directive sizes) and kept read-only ranges are
those of the link without it, and its GOT is empty. -/
theorem got_slot_dropped_no_effect :
    (piecesOf (linkWith [] [unitA, { libcG [("puts", 0x403100), ("puts", 0x403108)] with
        relro := [(0x403100, 0x403118)] }] envRetL) ==
      piecesOf (linkWith [] [unitA, { libcG [] with relro := [(0x403100, 0x403118)] }] envRetL)) = true ∧
      (piecesOf (linkWith [] [unitA, { libcG [] with relro := [(0x403100, 0x403118)] }] envRetL)).isSome ∧
      gotRes (linkWith [] [unitA, { libcG [("puts", 0x403100), ("puts", 0x403108)] with
        relro := [(0x403100, 0x403118)] }] envRetL) = .inr ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Commons

end VerifiedCC.Target.LinkTests
