/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Debug prefix maps and the file table's names

GCC 11.5's `-fdebug-prefix-map=OLD=NEW` rewriting of a name
(`Compile.Opts.debugPrefixMap`; docs/DRIVER.md, *Prefix maps and the
compilation directory*). Shared by emission, which maps the line table's
file names (`Backend.X64.mapPos`), and by the driver, which maps the
compilation directory and the compilation unit's name
(`Driver.CUnit.debugCompDir`, `Driver.CUnit.debugUnitName`), with the
file table's rule for a name (`fileNameOk`) and its placeholder
(`placeholderFile`). It lives outside the
compiler's pipeline modules, so the driver's use of it is not a path to
the compiler other than through `Driver.CUnit.compileProgram`
(scripts/main-compiler.txt).
-/

namespace VerifiedCC.Target

/-- The placeholder file's name (docs/DRIVER.md, *Line tables*): the
file of a row whose position the line table cannot represent. It has an
entry of its own, after the positions' files, even if a position's file
has the same name. -/
def placeholderFile : String := "<unknown>"

/-- A file name the asm library's checker accepts in the file table
(`Check.fileErrors`): nonempty, not ending in `/` (`as` splits a name at
its last `/`, and an empty base name ends the DWARF file table), and
without a NUL. -/
def fileNameOk (f : String) : Bool := !f.isEmpty && !f.endsWith "/" && !f.toList.contains '\x00'

/-- A name under the debug prefix maps `maps` (`Compile.Opts.debugPrefixMap`,
in command-line order): rewritten by the last map whose old prefix is a
prefix of it, as a string, to that map's new prefix followed by the rest
of the name; at most one map applies; a name no map matches is kept. -/
def mapName (maps : List (String × String)) (f : String) : String :=
  match maps.reverse.find? (fun m => m.1.isPrefixOf f) with
  | some (old, new) => new ++ String.ofList (f.toList.drop old.length)
  | none => f

end VerifiedCC.Target
