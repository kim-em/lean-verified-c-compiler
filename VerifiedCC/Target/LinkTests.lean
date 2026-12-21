/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkCheck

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
  overlapping `.rodata` (ours or a foreign definition) is a link error.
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
    (fixtureL.toImage st).codeLo = 0x401000 ∧ (fixtureL.toImage st).codeHi = 0x401020 ∧
      (fixtureL.toImage st).readOnly = [(0x402000, 0x402003)] ∧
      (fixtureL.toImage st).extArity "helper" = some 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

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
  have hro := fixture_image.2.2.1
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

theorem ld_code : ldI.codeLo = 0x401000 ∧ ldI.codeHi = 0x401020 ∧ ldI.readOnly = [(0x402000, 0x402003)] :=
  ⟨fixture_image.1, fixture_image.2.1, fixture_image.2.2.1⟩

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
    rw [ld_code.1, ld_code.2.1]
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
    rw [ld_code.1, ld_code.2.1]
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
  refine ⟨by decide +kernel, ⟨fun a h1 h2 => ?_, ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_,
    .inr ?_, by decide, ld_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩, fixture_initMem,
    by decide +kernel⟩
  · rw [hc.1] at h1; rw [hc.2.1] at h2
    exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hc.2.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte ldMem a).isSome
    rw [byte_ldMem, ite_f' (by omega), ite_t' (by omega)]; rfl
  · exact ldMem_none _ (by omega) (by omega) (by omega) (by omega)
  · rw [hc.1]; decide
  · decide +kernel
  · intro d hd l hl
    have : (fixtureL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (fixtureL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [ld_addr]; exact this
  · rw [hc.2.1]; decide
  · exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hc.2.2] at hr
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
  exact ⟨h.wf, { h.loaded with boundary := hb }, { h.init with }, h.pieces⟩

/-! ### The pieces lie above 0 and apart from the stack (integration round 3) -/

/-- The fixture with an empty data piece of ours at address 0. -/
def atZeroL : Linked := { fixtureL with pieces := ⟨false, .data, 0, []⟩ :: fixtureL.pieces }

/-- **A piece at address 0 is not loaded** (`LinkLoaded.pieces`; the
psABI's null page). -/
theorem atZero_not_loaded (s₀ : MachineState) : ¬ LinkLoaded atZeroL ldSt s₀ := fun h => by
  have := h.pieces _ (List.mem_cons_self ..)
  revert this; decide

/-- The fixture with 16 bytes of data of ours at the bottom of the stack. -/
def onStackL : Linked := { fixtureL with pieces := ⟨false, .data, 0x11000, [blank 16]⟩ :: fixtureL.pieces }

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
(`Component.writable`) overlapping the `.rodata` hull does not link, be it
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

end VerifiedCC.Target.LinkTests
