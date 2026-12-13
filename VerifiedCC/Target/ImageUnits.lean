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
* `demoPlt`: `demo` with `call helper@PLT` for `call helper`, a
  relocation modifier the linked model rejects (`LinkError.modifier`:
  no PLT in milestone 3), though `ld -static` links it to the same bytes.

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

/-- The units `lean-cc --emit-unit` and `--check-image --unit` know. -/
def registry : List (String × CompiledUnit) := [("demo", demo), ("aux", aux), ("demoPlt", demoPlt)]

end VerifiedCC.Target.ImageUnits
