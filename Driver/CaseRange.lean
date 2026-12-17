/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# GNU `case` ranges

lean-c-frontend before 9a423d8 tested a GNU `case lo ... hi` range for
emptiness on its endpoints as written, before converting them to the
promoted type of the controlling expression (C17 6.8.4.2p5), and dropped
a range it found empty. A range that is empty as written but not after
the conversion was then lost: in a `switch` on an `unsigned int`,
`case 4294967296UL ... 1:` is `0 ... 1` after the conversion, but the
elaborated program had no label for it (PR #69, Codex round 1;
kim-em/lean-c-frontend#92). The pinned frontend converts first (9a423d8,
which fixes #92).

`lean-cc` still refuses every GNU `case` range (`caseRanges`), now as a
restriction only, which issue #72 tracks lifting: a `case` token followed, before the `:` that ends
its label, by a `...` token outside parentheses, brackets and braces. A
`?` of a conditional expression in the label pairs with a later `:`, which
does not end it. A `...` elsewhere (a variadic prototype, a range
designator) follows no `case` at that depth before its `:`, so it is not
refused here. The scan covers the whole preprocessed unit, system headers
included (a `case` label in a header is in a function body that is
compiled with the unit). This is a restriction, not a semantic rule
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*), kept
until issue #72 lifts it.
-/

namespace Driver.CaseRange

open LeanCFrontend LeanCFrontend.Syntax

/-- The label whose tokens start `ts` (those after its `case`) is a
range: a `...` at depth 0 before the `:` that ends it. `d` is the nesting
depth in `(`, `[` and `{`, `q` the pending `?`s at depth 0. -/
def isRange : List Token → Nat → Nat → Bool
  | [], _, _ => false
  | t :: ts, d, q => match t.kind with
    | .eof => false
    | .punct .lparen | .punct .lbracket | .punct .lbrace => isRange ts (d + 1) q
    | .punct .rparen | .punct .rbracket | .punct .rbrace => if d = 0 then false else isRange ts (d - 1) q
    | .punct .semi => if d = 0 then false else isRange ts d q
    | .punct .ellipsis => if d = 0 then true else isRange ts d q
    | .punct .question => isRange ts d (if d = 0 then q + 1 else q)
    | .punct .colon =>
      if d = 0 then (if q = 0 then false else isRange ts d (q - 1)) else isRange ts d q
    | _ => isRange ts d q

/-- The positions of the `case` tokens of `ts` whose label is a GNU
range, after those of `acc` (in reverse). -/
def caseRangesAux : List Token → List SrcPos → List SrcPos
  | [], acc => acc.reverse
  | t :: ts, acc => caseRangesAux ts (if t.kind == .kw .case && isRange ts 0 0 then t.pos :: acc else acc)

/-- The positions of the `case` tokens of `ts` whose label is a GNU
range. -/
def caseRanges (ts : List Token) : List SrcPos := caseRangesAux ts []

/-- `caseRanges` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it, `Syntax.parseTextFull`). -/
def caseRangesIn (d : Dialect) (file text : String) : List SrcPos :=
  caseRanges (Syntax.lex d file text).1.toList

end Driver.CaseRange
