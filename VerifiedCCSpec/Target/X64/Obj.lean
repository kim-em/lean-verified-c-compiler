/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link
import VerifiedAsm.Program.Check
import X86Asm.Program.X86

/-!
# The compiled unit: the artifact of the totality theorem

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The artifact*).
PLAN.md (*Totality*) names the artifact: the asm library's checked
program for each translation unit. `Object` is that program, with the proof
that the asm library's checker accepts it (so the assembler does not
reject it), together with the model of the same code that the linked
target semantics uses: its sections as Kraken directives with the sizes
of the asm library's encoding, and its symbol definitions. The model,
placed at the addresses the linker chose, is our link component
(`Object.component`); the linked-image check (lane F) compares it with the
linked bytes.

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

end VerifiedCC.Backend.X64
