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
  Under `.pic`, each function with external linkage the unit defines
  gets a local alias, and the unit's direct calls of it use the alias (D1); `.nonPic`
  and `.pie` emit the same code. -/
  codeModel : VerifiedAsm.CodeModel
  deriving Repr, Inhabited

end VerifiedCC.Compile
