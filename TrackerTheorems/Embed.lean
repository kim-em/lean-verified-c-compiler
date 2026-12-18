/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontendEmbed.Freeze
import LeanCFrontendEmbed.ToExpr

/-!
# `ast_document%`: a program from its canonical encoding

`ast_document% "DOC"` is the program whose canonical encoding
(`Ast.JsonCodec`, lean-c-frontend's AST document) is the string literal
`DOC`, as a closed term: the document is parsed and decoded
(`Ast.JsonCodec.decodeString`), and the program frozen
(`LeanCFrontend.Embed.freezeLit`, the literal `include_c` gives: a `let`
for each distinct type around the value). It reads no file: the
document is in the Lean source (`TrackerTheorems/*/Program.lean`, which
`scripts/tracker/theorem-ast.py` writes), so Lake rebuilds what depends
on it when it changes.

Nothing here is trusted: the elaborated term is checked by the kernel,
and what it is the program of (the unit `lean-cc -c` compiled, whose
AST record holds the document) is checked by the `theorems` area of
`tests/run.sh` (docs/TRACKER.md, *Theorems*). The decoder is the
frontend's, the one `Driver.Frozen.roundTrip` checks a recorded
program's document against: a document `lean-cc` records decodes to the
program itself.
-/

namespace TrackerTheorems

open Lean Elab Term LeanCFrontend

/-- `ast_document% "DOC"`: the program `DOC` encodes. -/
syntax (name := astDocument) "ast_document% " str : term

@[term_elab astDocument] def elabAstDocument : TermElab := fun stx _ => do
  let some doc := stx[1].isStrLit? | throwUnsupportedSyntax
  match Ast.JsonCodec.decodeString doc with
  | .ok p => return Embed.freezeLit p
  | .error e => throwError "ast_document%: {e}"

end TrackerTheorems
