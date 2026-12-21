/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Theorems about third-party programs

The root of the `TrackerTheoremsGen` library (lakefile.toml): it imports
the specification and proof modules of every theorem row whose program
units are generated into the git-ignored `TrackerTheorems/Generated/`
(`scripts/tracker/theorem-ast.py`, `TrackerTheorems/Generated.toml`): a
row with a fetched record's source, and a row of several units of this
repository's sources. The library is not a default target, since those
modules exist only where a replay has validated them (and, for a fetched
row, where the record is present; docs/design/TRACKER-THEOREMS.md,
section 3.6, requirement 5). The theorems area builds this root only when
every generated row replayed; otherwise it builds the replayed rows'
modules alone. No row imports it yet.
-/
