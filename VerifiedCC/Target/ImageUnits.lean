/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCheck

/-!
# Hand-written units for the linked-image check's end-to-end tests

Until the milestone-3 code generator produces `CompiledUnit`s, these
stand for its output: `lean-cc --emit-unit=NAME` prints a unit as GNU `as`
source (`CompiledUnit.asm`), the tests assemble and link it with `as` and
`ld` together with foreign objects (a gcc-compiled C function and a
startup file, `tests/link-image/`), and `lean-cc --check-image` checks the
linked file against the model of the units (`ImageCheck.checkFile`).

* `demo`: `main` calls the foreign `helper` and our `aux`, then loads
  `counter`; `.rodata` holds `msg` (local), `.data` holds `counter: .quad
  msg` and `limit: .long buf` (an `R_X86_64_32`), `.bss` holds `buf`;
* `aux`: `aux: ret`, and a weak `.data` object `tally`, its piece placed
  by the local label `aux_data` (not by `tally`: a weak definition that
  loses to a strong foreign `tally` leaves the winner's symbol under that
  name, `ImageCheck.place`);
* `weakCall`: `wcall` calls `wfn`, a weak function of the unit: when a
  strong foreign `wfn` wins, the call needs `wfn`'s contract; and its weak
  alias `walias`, when a foreign `walias` wins, is erased at `wcall`'s
  address, which stays fetchable (PR 18's third review);
* `demoPlt`: `demo` with `call helper@PLT` for `call helper`, a
  relocation modifier the linked model rejects (`LinkError.modifier`:
  no PLT in milestone 3), though `ld -static` links it to the same bytes.
* `demoOff`: `demo` with `call helper+1` for `call helper`: it names the
  declared `helper`, but reaches the byte after its address, where the
  boundary intercepts nothing and the model fetches no instruction
  (`ImageCheck.callTargetProblems`, PR 18's fifth review).
* `roMain`, `rwMain`: `main` reads the declared `y`, `const` in `roMain`
  (no `writable` entry), not in `rwMain` (`writable` `y`): against a
  foreign `.rodata` definition of `y` the first links, the second does
  not (`LinkError.readOnlyObject`).
* `alignedData`: a `.data` piece needing a 64-byte alignment, printed
  without one (the misaligned placement the check refuses).
* `dynMain`: `main` returns `labs(-5)` and reads through `environ`, both
  the C library's: linked against the shared `libc.so.6` (`gcc -no-pie
  -Wl,-z,now`), the call reaches `labs`'s PLT entry and `environ` is the
  executable's copy of the library's object (`R_X86_64_COPY`; lane D).

Every instruction has one encoding `as` can choose (no branches within a
section, which `as` may relax to a short form), so the layout's sizes are
`as`'s.
-/

namespace VerifiedCC.Target.ImageUnits

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.ImageCheck

def callTo (l : Label) : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)) false) false

def callPlt (l : Label) : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.sym .plt l) .after_current_instruction)) false) false

def loadRip (l : Label) : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction, seg := none }))) false

def retI : Instr := .regular .W64 .W64 .ret false

def demo : CompiledUnit where
  name := "demo"
  pieces := [
    { kind := .text, dirs := [⟨.label "main", 0⟩, ⟨.instr (callTo "helper"), 5⟩, ⟨.instr (callTo "aux"), 5⟩,
        ⟨.instr (loadRip "counter"), 7⟩, ⟨.instr retI, 1⟩] },
    { kind := .rodata, dirs := [⟨.label "msg", 0⟩, ⟨.byteArray ⟨#[0x68, 0x69, 0x00]⟩, 3⟩] },
    { kind := .data, dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "msg"), 8⟩,
        ⟨.label "limit", 0⟩, ⟨.word 4 (.label "buf"), 4⟩] },
    { kind := .bss, dirs := [⟨.label "buf", 0⟩, blank 16] }]
  defs := [{ name := "main", size := 18 }, { name := "counter", func := false, size := 8 },
    { name := "limit", func := false, size := 4 },
    { name := "buf", func := false, size := 16 }]

def aux : CompiledUnit where
  name := "aux"
  pieces := [
    { kind := .text, dirs := [⟨.label "aux", 0⟩, ⟨.instr retI, 1⟩] },
    { kind := .data, dirs := [⟨.label "aux_data", 0⟩, ⟨.label "tally", 0⟩, ⟨.byteArray ⟨#[7, 0, 0, 0, 0, 0, 0, 0]⟩, 8⟩] }]
  defs := [{ name := "aux", size := 1 }, { name := "tally", func := false, size := 8, weak := true }]

def demoPlt : CompiledUnit :=
  { demo with
    name := "demoPlt"
    pieces := demo.pieces.map fun p =>
      { p with dirs := p.dirs.map fun d => if d.directive == .instr (callTo "helper") then ⟨.instr (callPlt "helper"), 5⟩ else d } }

/-- A call of `l + k`. -/
def callOff (l : Label) (k : Int64) : Instr :=
  .regular .W64 .W64 (.call (.rel (.sub (.add (.label l) (.int64 k)) .after_current_instruction)) false) false

def demoOff : CompiledUnit :=
  { demo with
    name := "demoOff"
    pieces := demo.pieces.map fun p =>
      { p with dirs := p.dirs.map fun d => if d.directive == .instr (callTo "helper") then ⟨.instr (callOff "helper" 1), 5⟩ else d } }

/-- `wcall` calls `wfn`, a weak function of the same unit, whose piece is
placed by the local label `wcall_wfn`; `walias` is a weak alias of
`wcall` (PR 18's third review). -/
def weakCall : CompiledUnit where
  name := "weakCall"
  pieces := [
    { kind := .text, dirs := [⟨.label "wcall", 0⟩, ⟨.label "walias", 0⟩, ⟨.instr (callTo "wfn"), 5⟩, ⟨.instr retI, 1⟩] },
    { kind := .text, dirs := [⟨.label "wcall_wfn", 0⟩, ⟨.label "wfn", 0⟩, ⟨.instr retI, 1⟩] }]
  defs := [{ name := "wcall", size := 6 }, { name := "walias", size := 6, weak := true },
    { name := "wfn", size := 1, weak := true }]

/-- `main` reads the declared object `y` (the C is
`tests/link-image/ro-main.c`): a declaration of a `const` object is
read-only in the lowered unit (`Lower.global`, Integration A), so it is no
`writable` entry, and a foreign `.rodata` definition of `y` links. -/
def roMain : CompiledUnit where
  name := "roMain"
  pieces := [{ kind := .text, dirs := [⟨.label "main", 0⟩, ⟨.instr (loadRip "y"), 7⟩, ⟨.instr retI, 1⟩] }]
  defs := [{ name := "main", size := 8 }]

/-- `roMain` with `y` declared non-`const` (`tests/link-image/rw-main.c`): the unit may
store to it, so a foreign `.rodata` definition does not link
(`LinkError.readOnlyObject`, lane E6). -/
def rwMain : CompiledUnit :=
  { roMain with name := "rwMain", writable := [("y", 4)] }

/-- `alignedData`'s directives: the object `aval`, anchored by the local
label `aligned_data`. -/
def alignedDirs : List SDir := [⟨.label "aligned_data", 0⟩, ⟨.label "aval", 0⟩, ⟨.byteArray ⟨#[1, 0, 0, 0]⟩, 4⟩]

/-- A `.data` piece that needs a 64-byte alignment (`UnitPiece.align`,
as a compiled section's `ObjSection.align`) but is printed without one
(`CompiledUnit.toProgram` emits no alignment directive): linked after a
foreign byte of `.data` (`tests/link-image/odd.s`), it lies at an odd
address, which the check refuses (`LinkCheck.alignErrors` in
`ImageCheck.model`, PR 21's first review). -/
def alignedData : CompiledUnit where
  name := "alignedData"
  pieces := [{ kind := .data, align := 64, dirs := alignedDirs }]
  defs := [{ name := "aval", func := false, size := 4 }]

/-- `sub rsp, 8`. -/
def subRsp8 : Instr := .regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 8))) false

/-- `add rsp, 8`. -/
def addRsp8 : Instr := .regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 8))) false

/-- `mov rdi, -5`. -/
def movRdiM5 : Instr := .regular .W64 .W64 (.mov (.reg (.low .rdi .W64)) (.imm (.int64 (-5)))) false

/-- `mov rcx, [rip + l]`. -/
def loadRipRcx (l : Label) : Instr := .regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction, seg := none }))) false

/-- `mov rcx, [rcx]`. -/
def derefRcx : Instr := .regular .W64 .W64 (.mov (.reg (.low .rcx .W64)) (.regOrMem (.mem
    { base := some (.reg .rcx), idx := none, disp := .int64 0, seg := none }))) false

/-- `main` returns `labs(-5)` and reads the C library's `environ`, then
the first word it points to (lane D: a dynamically linked executable).
So the status is 5, and a run that exits shows that `main` was reached
through the C library's startup with `labs`'s PLT entry bound and
`environ` usable (a startup and PLT smoke test). It is no evidence that
`R_X86_64_COPY` ran: the library's startup stores the environment in
`environ`, the executable's copy, either way; `tests/link-image.sh`'s
`opt.c` checks a copied object's initial value (#169's fourteenth
review). `main` enters with `rsp` 8 past a multiple of 16, so it moves
`rsp` down 8 around the call, which `labs` enters with the alignment the
SysV ABI requires (#169's sixteenth review). -/
def dynMain : CompiledUnit where
  name := "dynMain"
  pieces := [{ kind := .text, dirs := [⟨.label "main", 0⟩, ⟨.instr subRsp8, 4⟩, ⟨.instr movRdiM5, 7⟩,
    ⟨.instr (callTo "labs"), 5⟩, ⟨.instr (loadRipRcx "environ"), 7⟩, ⟨.instr derefRcx, 3⟩, ⟨.instr addRsp8, 4⟩,
    ⟨.instr retI, 1⟩] }]
  defs := [{ name := "main", size := 31 }]

/-- The units `lean-cc --emit-unit` and `--check-image --unit` know. -/
def registry : List (String × CompiledUnit) :=
  [("demo", demo), ("aux", aux), ("demoPlt", demoPlt), ("weakCall", weakCall), ("demoOff", demoOff),
    ("roMain", roMain), ("rwMain", rwMain), ("alignedData", alignedData),
    ("dynMain", dynMain)]

end VerifiedCC.Target.ImageUnits
