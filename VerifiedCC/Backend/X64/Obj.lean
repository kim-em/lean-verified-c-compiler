/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.Link
import VerifiedCC.Bridge.Layout
import LeanX86Asm.Program.Check
import LeanX86Asm.Program.X86

/-!
# The compiled unit: the artifact of the totality theorem

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *The artifact*).
PLAN.md (*Totality*) names the artifact: the asm library's checked
program for each translation unit. `Obj` is that program, with the proof
that the asm library's checker accepts it (so the assembler does not
reject it), together with the model of the same code that the linked
target semantics uses: its sections as Kraken directives with the sizes
of the asm library's encoding, and its symbol definitions. The model,
placed at the addresses the linker chose, is our link component
(`Obj.component`); the linked-image check (lane F) compares it with the
linked bytes.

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

structure Obj where
  /-- The assembly program the asm library prints. -/
  asm : LeanX86Asm.Program LeanX86Asm.x86_64
  /-- The asm library's checker accepts it. -/
  checked : asm.check.isEmpty = true
  /-- The same code and data, as the target semantics sees it. -/
  sections : List ObjSection
  /-- The unit's symbol definitions with their binding, kind and size. -/
  defs : List Link.SymDef
  /-- The frame of each function the unit defines, by its label
  (`Emit.layout` reads them). -/
  frames : List (String × Bridge.FrameLayout)
  /-- The unit's tag (`Opts.unitTag`): its internal symbols are labelled
  `tag.name`. -/
  tag : String
  /-- The objects the unit defines or declares that are not read-only
  (`Lc.Global.readOnly`), by label, with their sizes: the link keeps them
  out of the read-only data (`Link.Component.writable`). -/
  writable : List (String × Nat) := []

/-- The compiled unit as a link component, its sections placed at
`bases` (one per section, in order). -/
def Obj.component (o : Obj) (bases : List Nat) : Link.Component where
  foreign := false
  pieces := (o.sections.zip bases).map fun (s, b) =>
    { foreign := false, kind := s.kind, base := b, dirs := s.dirs }
  defs := o.defs
  writable := o.writable

/-- The placements of the objects' sections at `bases`: each section's
alignment with its base (`LinkCheck.alignErrors` checks them). -/
def Obj.placements (objs : List Obj) (bases : List (List Nat)) : List (Nat × Nat) :=
  (objs.zip bases).flatMap fun (o, b) => (o.sections.zip b).map fun (s, base) => (s.align, base)

end VerifiedCC.Backend.X64
