/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The pins lean-cc declares

The toolchain (`lean-toolchain`) and the revision of every package of
`lake-manifest.json`, as those files declare them, which the AST records
of `-fvcc-ast-record=` carry (docs/LVCC-COMPILE.md). They do not show
that the build used unmodified checkouts of those revisions: the
executable's digest identifies the binary. They are written out here, not read from those
files when the driver is built: Lake does not rebuild a module when a
file it reads at elaboration changes (`include_str`), so a value read
that way could be stale. `scripts/check-pins.sh` (run by
`scripts/audit.sh`) checks that these are the files' values.
-/

namespace Driver.Pins

/-- The contents of `lean-toolchain`, without the newline. -/
def toolchain : String := "leanprover/lean4:v4.38.0-rc2"

/-- Each package of `lake-manifest.json` with its `rev`, in the
manifest's order. -/
def packages : List (String × String) := [
  ("lean-verified-asm", "4bd7a3c3a465d01d36b28b89a52d3391216a5658"),
  ("hardwarefloat", "c992de6c0d284a4b2f92db44bb7b18af6cf3260b"),
  ("LeanCFrontend", "a467f1b8b6975fa0af8ac5bdd4c585b0e120cc56"),
  ("Kraken", "ced3a53db983040c1c1d5966c343cbd983cd133a")]

end Driver.Pins
