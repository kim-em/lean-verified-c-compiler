/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
module

public import Kraken.OmniSemantics

/-!
# The target-neutral Kraken modules

Kraken's effect trees, machine states, memory and `Effects.All`, with no
instruction set. The lifting (`VerifiedCCSpec/Target/Lift.lean`) imports
only this, so that it serves every Kraken target. As with
`VerifiedCCSpec/Target/X64/Kraken.lean`, importing Kraken through a
module file keeps Lake from warning at every non-module importer.
-/
