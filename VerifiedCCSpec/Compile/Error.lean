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

/-- The optimisation level (`-O0`, `-O1`, …; docs/design/OPT.md, F2): one
value for each level the driver accepts, so that no level is silently
identified with another. `O0` runs no optional optimisation (no
optional middle-end pass and no optional selection rule; the mandatory
pipeline, linearisation and SSA construction among it, runs at every
level); until a level gets its own pass list, every other level runs
the same ones. -/
inductive OptLevel where
  | O0 | O1 | O2 | O3 | Os | Og
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Options that affect code generation. -/
structure Opts where
  /-- A tag distinct for each unit of a link (the driver derives it from
  the input C file's resolved path, `CUnit.tagOf`, with a numeric suffix
  when one invocation compiles that path again, `CUnit.uniqueTag`, or for
  a frozen unit from its namespace, root and path, `Frozen.tagOf`; a
  replay uses the tag its record saved). Emission qualifies the labels of internal-linkage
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
  /-- The optimisation level the unit is compiled at, which the driver
  sets from the command line (`Driver.Codegen.optLevel`). A compiler-side
  option, like `unitTag`: the source semantics does not depend on it, and
  the statements, which take one `Opts` per unit, cover every level and
  every mixture of levels in a link. -/
  optLevel : OptLevel := .O0
  /-- Whether the unit's assembly carries DWARF line rows (`.loc`) and
  their file table (`.file`), from the presumed source positions of its
  code (C17 6.10.4; docs/design/HARDENING.md, *D: debug information*).
  The driver sets it when the effective debug level is above 0 (`-g`,
  `-g1`, `-g2`, `-ggdb`; `Driver.Codegen.debugLevel`), and emission
  reads it to write the rows (`Backend.X64.lineTbl`,
  `Backend.X64.textItems`). Metadata, like the CFI: no execution rule
  reads the rows and the object model passes over them
  (`Backend.X64.itemsModel`), so the source semantics does not depend on
  it (`Main.srcOf` does not read it), and the statements, which take one
  `Opts` per unit, cover both values. -/
  debugLines : Bool
  /-- The debug prefix maps (`-fdebug-prefix-map=OLD=NEW`), in
  command-line order, each as `(OLD, NEW)`: how the file names the
  unit's line rows name (`debugLines`; the file table, `.file`) are
  rewritten. A name is rewritten by the last map whose `OLD` is a prefix
  of it, as a string and not by path components, to that map's `NEW`
  followed by the rest of the name. At most one map applies, so a map's
  result is not mapped again, and a name no map matches is kept (GCC
  11.5's behaviour, checked on the build host; docs/design/HARDENING.md,
  D1b3b). The driver sets it from the command line at a debug level above
  0, and to `[]` at level 0, where no name is written
  (`Driver.Codegen.debugPrefixMap`). Emission maps each position's name
  before the file table is made (`Backend.X64.lineFiles`,
  `Backend.X64.rowOf`), so a name the table cannot hold once mapped
  takes the placeholder row. Metadata, like `debugLines`: no execution
  rule reads the names and the object model passes over the rows
  (`Backend.X64.itemsModel`), so the source semantics does not depend on
  it (`Main.srcOf` does not read it), and the statements, which take one
  `Opts` per unit, cover every value. The compilation directory is not
  here: it is an assembler option the driver derives from the working
  directory and these maps (`Driver.Build.debugAsmArgs`). -/
  debugPrefixMap : List (String × String)
  deriving Repr, Inhabited

end VerifiedCC.Compile
