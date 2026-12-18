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
def toolchain : String := "leanprover/lean4:v4.38.0-rc1"

/-- Each package of `lake-manifest.json` with its `rev`, in the
manifest's order. -/
def packages : List (String × String) := [
  ("lean-verified-asm", "d905d0e3c61994d2a693204e69b1d17f2bb3a4be"),
  ("hardwarefloat", "030807f8bd929ce34eda7fadeb0fca2bf5cbc990"),
  ("LeanCFrontend", "92db491270f571a8bc5233977e9f75b820f65cca"),
  ("Kraken", "35c1bf141c01885dcd01135abf90a5be1a7cf003")]

end Driver.Pins
