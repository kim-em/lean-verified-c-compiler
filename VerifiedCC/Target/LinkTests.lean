/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkCheck

/-!
# Regression tests of the linked-program model and the linked-image check

Definitions only: these check `Target/Link.lean` and `Target/LinkCheck.lean`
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
* `strong_twice`, `undefined_ref`, `pieces_overlap`, `dup_local`,
  `instr_in_data`, `data_before_text`, `env_not_foreign`: two strong
  definitions, an undefined reference, overlapping pieces, a local label
  defined by two units, an instruction outside `.text`, a `.data` piece
  below `.text`, and an environment return label outside the foreign code
  are link errors;
* `rodata_write_refused`: in the fixture's process image a read of
  `.rodata` is permitted and a write refused (`Image.perms`);
* `roStack_not_loaded`: an image whose read-only data is its stack is not
  loaded (`Loaded.readOnly`).
-/

namespace VerifiedCC.Target.LinkTests

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck

/-! ### The fixture -/

def callI : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label "helper") .after_current_instruction)) false) false
def loadI : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label "counter") .after_current_instruction, seg := none }))) false
def retI : Instr := .regular .W64 .W64 .ret false

def unitA : Component where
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
  foreign := true
  pieces := [opaquePiece .text 0x401010 16 [("helper", 0), (envRetL, 8)]]
  defs := [{ name := "helper", size := 8, arity := some 1 }, { name := envRetL }]

def fixture : Except (List LinkError) Linked := link [unitA, libc] envRetL

def fixtureL : Linked := match fixture with
  | .ok L => L
  | .error _ => { pieces := [], externs := [], exported := [], envRet := "" }

def textBytes : ByteArray := ⟨#[0xe8, 0x0b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x05, 0xf4, 0x1f, 0x00, 0x00, 0xc3,
  0x90, 0x90, 0x90, 0xf3, 0x0f, 0x1e, 0xfa, 0x31, 0xc0, 0xc3, 0x90, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4]⟩

def textS : RawSection := { name := ".text", addr := 0x401000, size := 0x20, exec := true, bytes := textBytes }
def rodataS : RawSection := { name := ".rodata", addr := 0x402000, size := 3, bytes := ⟨#[0x68, 0x69, 0x00]⟩ }
def dataS : RawSection :=
  { name := ".data", addr := 0x403000, size := 8, write := true,
    bytes := ⟨#[0x00, 0x20, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]⟩ }
def bssS : RawSection := { name := ".bss", addr := 0x404000, size := 16, write := true, nobits := true }

def syms : List RawSym := [
  { name := "main", value := 0x401000, size := 13, func := true },
  { name := "helper", value := 0x401010, size := 8, func := true },
  { name := envRetL, value := 0x401018, size := 0, func := true },
  { name := "counter", value := 0x403000, size := 8, func := false },
  { name := "buf", value := 0x404000, size := 16, func := false }]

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

/-- A data section inside the code range: outside the model's `.data`, and
the code range is mapped as data. -/
theorem check_code_mapped :
    check fixtureL { image with sections := [{ textS with size := 0x10 },
      { name := ".data.x", addr := 0x401010, size := 0x10, write := true, bytes := ⟨Array.replicate 16 0⟩ },
      rodataS, dataS, bssS] } = [.outside ".data.x", .codeMapped, .piece 0x401010] := by
  decide +kernel

/-! ### Relocation range -/

/-- `call far` with `far` `2 ^ 32` bytes above the call: its `R_X86_64_PC32`
overflows. -/
def farL : Linked where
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
    [LeanX86Asm.Encode.BranchSize.near, .short].all (fun bs =>
      match LeanX86Asm.Encode.encode farCall bs with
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

theorem pieces_overlap : errors (link [unitA, { libc with pieces := [opaquePiece .text 0x401008 16 [("helper", 0), (envRetL, 8)]] }] envRetL) =
    [.layout 0x401008] := by
  decide +kernel

/-- A second unit with its own local `msg`. -/
def unitB : Component where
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

theorem env_not_foreign : errors (link [unitA, libc] "main") = [.envRet "main"] := by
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

end VerifiedCC.Target.LinkTests
