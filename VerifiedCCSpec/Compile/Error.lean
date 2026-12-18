/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.C.Profile
import VerifiedAsm.Program.Basic

/-!
# Compilation errors and options

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Totality*). Every
error branch of the compiler is one of two kinds (PLAN.md, *Failure
census*; `docs/COMPLETENESS.md`, lane G):

* `rejected`: a documented rejection, decided by a named source predicate
  that is a premise of the totality theorem (`InSlice`, `Bounds`);
* `internal`: proved unreachable on every accepted unit. Until the
  milestone-3 passes land, the placeholder passes return this.

Owner: lane G.
-/

namespace VerifiedCC.Compile

/-- Why a translation unit did not compile. -/
inductive CompileError where
  /-- The unit is outside the supported source domain: the reasons, each
  from a named source predicate. -/
  | rejected (reasons : Array Frontend.Slice.Rejection)
  /-- An internal error of pass `pass`, proved unreachable on accepted
  units (or a placeholder that has not been replaced yet). -/
  | internal (pass : String) (msg : String)
  deriving Repr

/-- Options that affect code generation. -/
structure Opts where
  /-- A tag distinct for each unit of a link (the driver derives it from
  the output's name). Emission qualifies the labels of internal-linkage
  symbols and local labels with it, so that the labels of linked units
  are distinct (docs/design/LINKING.md, *Symbol resolution*). Not part of
  any symbol with external linkage. -/
  unitTag : String
  /-- The profile the unit is compiled under (`C.Profile`): the choices
  of C17 that GCC's flags select, which the driver sets from the flags it
  accepts (`Driver.Codegen.profile`; docs/DRIVER.md, *The profile*). The
  source semantics of the unit is the one of this profile
  (`Main.srcOf`). -/
  profile : C.Profile
  /-- The code model the unit is compiled for (the asm library's
  `CodeModel`: `.nonPic`, `.pie` or `.pic`; docs/design/CODE-MODELS.md).
  What the model changes in the code is the emitter's: for this
  compiler's x86-64 emitter, see `Backend.X64.hasAlias` and
  `Backend.X64.callLabel`. -/
  codeModel : VerifiedAsm.CodeModel
  /-- Whether the unit gives the external symbols it defines that have no
  `visibility` attribute hidden ELF visibility (`-fvisibility=hidden`;
  the driver refuses `-fvisibility=protected` and `internal`). A
  `visibility` attribute overrides it; declarations without one keep the
  default. A declaration's undefined symbol takes its own attribute's
  visibility when the emitted code or data refers to it, else the
  default (`Backend.X64.Emit.undefVis`: a use the compiler discarded,
  `(void)&x`, leaves no relocation, and the undefined symbol stays
  default, where GNU ld would require a definition of an undefined hidden
  symbol). GCC emits no symbol for a declaration it
  does not refer to; it may discard more uses than this compiler
  (`(void)x` on a non-volatile object, which this compiler loads), so the
  image check refuses a definition made hidden only by such a reference
  (`ImageCheck.hiddenByReference`). It does not change the source semantics (`Main.srcOf` does
  not read it): in the executables the theorems are about, no definition
  can be interposed, and the environment may reach every external
  definition by name whatever its visibility (`C.ExportReach`, an
  over-approximation; docs/C-SEMANTICS.md, *Visibility and
  interposition*). Making visibility an input of the source semantics is
  left to the shared-library slice (docs/design/LINKING.md, *Symbol
  visibility*). -/
  hiddenDefault : Bool := false
  deriving Repr, Inhabited

end VerifiedCC.Compile
