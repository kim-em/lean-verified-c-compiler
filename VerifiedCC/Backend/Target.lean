/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg
import VerifiedCCSpec.Compile.Error

/-!
# The target as an explicit parameter

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, decision D8). PLAN.md (milestone 13) asks for the intermediate languages
to stay target-neutral above instruction selection, with the target an
explicit parameter from milestone 3. A `Backend` is the C-level target
the shared passes lower at (`cTarget`, since R3) and everything below
`Cfg`: its machine language, the premise its selection takes of the
middle end's output (`ready`), selection, assignment and emission, and
its artifact. Since the milestone-13 plan's R1
(`docs/design/AARCH64.md`, PR #757), the shared pipeline
(`Compile.compileWith`) takes that premise from the back end instead of
naming x86-64's, and since R3 it lowers at the back end's C-level
target (`cTarget`, through `Compile.lowerFor`). The rest is not yet
target-neutral: the intake requires x86-64 Linux's recorded target
name, the lowering's proofs and the composition are stated about
`Compile.lower`, the lowering at `Target.x86_64_linux` (`lowerFor`
there), the well-typedness proofs are at `Target.x86_64_linux` too, and
the memory bridge has x86-64's address bound and return slot (the
plan's S2, R4 and R6). Milestone 3 has one
back end, `x64` (`Backend/X64.lean`); AArch64 (milestone 13) is to be a
second value of this type, with its own correctness theorem against its
own target semantics.

Owner: lane G.
-/

namespace VerifiedCC.Backend

open VerifiedCC.IR VerifiedCC.Compile

structure Backend where
  /-- The back end's name, which the premise's diagnostic names
  (`Compile.checkLinearised`); the name the lowering compares with the
  unit's is `cTarget.name`. -/
  target : String
  /-- The C-level target the back end compiles for: the frontend's
  profile the units must be elaborated for, at which the pipeline
  lowers them (`Compile.lowerFor`; milestone 13, R3). -/
  cTarget : LeanCFrontend.Target
  /-- The machine language. -/
  Mach : Type
  /-- The artifact for one translation unit. -/
  Obj : Type
  /-- The premise this back end's selection takes of the middle end's
  output beyond `Cfg.Ok`, decided. The pipeline checks it before
  selection (`Compile.checkLinearised`), an internal error if it fails.
  Nothing in this record forces it to hold: a back end's totality proof
  must establish it of the middle end's output on its accepted units (for
  x86-64, `ShapeExtra`, from `lin_checks_of_lower` and
  `Proof.Ssa.ssa_shapeExtra`, as `Main.compile_total` uses them).
  For x86-64 it is `X64.Select.ShapeExtra.check`. -/
  ready : Cfg.Unit → Bool
  /-- Instruction selection: total. It depends on the unit's options
(its optimisation level chooses the optional rules). -/
  select : Opts → Cfg.Unit → Mach
  /-- Register assignment and emission. The pipeline passes on any error
  it returns; x86-64's fails only with internal errors, proved
  unreachable under x86-64's totality premises (docs/COMPLETENESS.md,
  rows 4 to 5c). -/
  emit : Opts → Mach → Except CompileError Obj
  /-- The artifact with the middle end's outcome counts attached, one
  `(pass, changed, noChange, fallback)` per pass the unit's level ran, in
  order (docs/design/OPT.md, section 2.3, *Reporting*): compiler-side
  instrumentation, forgotten with the rest of the artifact's extension. -/
  report : Obj → List (String × Nat × Nat × Nat) → Obj

end VerifiedCC.Backend
