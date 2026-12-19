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
explicit parameter from milestone 3. Everything above `Cfg` (the
lowering, linearisation, the milestone-7 SSA passes and the milestone-8
optimisations) and the memory bridge are target-neutral: they depend on
the target only through the frontend's data layout (`LeanCFrontend.Target`,
sizes and alignments) and the flat layout's stack convention. A
`Backend` is everything below `Cfg`: its machine language, the premise
its selection takes of the middle end's output, selection, assignment
and emission, and its artifact (the milestone-13 plan's R1,
`docs/design/AARCH64.md`, PR #757: the shared pipeline,
`Compile.compileWith`, names nothing of one back end). Milestone 3 has one, `x64`
(`Backend/X64.lean`); AArch64 (milestone 13) is a second value of this
type, with its own correctness theorem against its own target semantics.

Owner: lane G.
-/

namespace VerifiedCC.Backend

open VerifiedCC.IR VerifiedCC.Compile

structure Backend where
  /-- The frontend's target name the back end compiles for. -/
  target : String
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
  /-- Register assignment and emission; fails only with internal errors
  proved unreachable. -/
  emit : Opts → Mach → Except CompileError Obj
  /-- The artifact with the middle end's outcome counts attached, one
  `(pass, changed, noChange, fallback)` per pass the unit's level ran, in
  order (docs/design/OPT.md, section 2.3, *Reporting*): compiler-side
  instrumentation, forgotten with the rest of the artifact's extension. -/
  report : Obj → List (String × Nat × Nat × Nat) → Obj

end VerifiedCC.Backend
