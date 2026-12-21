/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Theorems about third-party programs

The root of the `TrackerTheoremsGen` library (lakefile.toml): it imports
the specification and proof modules of every theorem row whose program
units are generated from fetched sources into `TrackerTheorems/Generated/`
(`scripts/tracker/theorem-ast.py`, `TrackerTheorems/Generated.toml`). The
library is not a default target, since those modules exist only where the
fetched sources are present (docs/design/TRACKER-THEOREMS.md, section 3.6,
requirement 5). No row imports it yet.
-/
