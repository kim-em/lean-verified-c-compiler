/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import Kraken.X64.Semantics
public import Kraken.X64.OmniSemantics
public import Kraken.OmniSemantics

/-!
# The Kraken modules the compiler uses

Kraken uses the module system and this package does not yet. Importing
Kraken only through this one module file keeps Lake from warning at every
non-module importer.
-/
