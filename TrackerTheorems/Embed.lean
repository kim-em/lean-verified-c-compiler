/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Embed

/-!
# `ast_document%`

The elaborator `ast_document% "DOC"`, which the generated program
modules (`TrackerTheorems/*/Program.lean`) use, is the specification's
(`VerifiedCCSpec/Frontend/Embed.lean`), since the contract libraries'
header units use it too (`VerifiedCCSpec/C/Libc/Glibc/Headers.lean`).
-/
