/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# GNU `__alignof__` of an expression with a comma

The lean-c-frontend folds GNU `__alignof__` of an expression from the
alignment the pointer it dereferences may have (lean-c-frontend#356,
`Elab/Alignof.lean`, `ptrAlignAt`). The earlier pin `a467f1b8` read only
the right operand of a comma expression: with `long *p` and `int
tick(void)`, `__alignof__(*(char *)(tick(), p))` folded to 8, where GCC
11 and 14 and the pin before (`9d5795b4`) give 1, the alignment of
`char` (PR #978, review round 3). The current pin `d4fe3bf7` looks at
the left operand and gives 1 there, but takes a compound literal with a
constant initialiser for an operand without side effects
(`__alignof__(*(char *)((int){0}, p))` is 8, lean-c-frontend#542), and
folds a compound assignment from its pointer without looking at its
offset, so a comma with a side effect there is lost
(`__alignof__(*(char *)(p += (i++, 0)))` is 8, lean-c-frontend#541);
GCC 14 gives 1 for both (#1417). The value is a GNU extension's (the
expression form of `__alignof__` is beyond C17 6.5.3.4p1), and the fold
leaves an integer constant in the elaborated program, so the slice cannot
see it.

Until the frontend's fix, the driver refuses (`alignofCommas`) every
`__alignof__` or `__alignof` token whose operand has a `,` token inside
parentheses, brackets or braces: a guard broader than the defect (a
comma of a call's arguments, a function type's parameters, or a comma
expression GCC folds as the frontend does, `(0, p)`, is refused too). The
operand is
* after a `(` right after the keyword, that group, and, if a postfix
  `(`, `[`, `.`, `->`, `++` or `--`, or the `{` of a compound literal,
  follows it, the rest as below;
* otherwise the tokens up to the first `,`, `;`, `)`, `]`, `}`, `?`, `:`
  or assignment operator outside parentheses, brackets and braces, which
  no unary expression contains (C17 6.5.3), so that every comma of the
  operand is seen.
`_Alignof` and C23 `alignof`, which the frontend refuses of an
expression, are not scanned. The scan covers the whole preprocessed unit,
system headers included.
-/

namespace Driver.AlignofComma

open LeanCFrontend LeanCFrontend.Syntax

/-- A token that ends an unparenthesised operand at depth 0: none is in
a unary expression outside parentheses, brackets and braces. -/
def endsOperand : TokKind → Bool
  | .eof => true
  | .punct p => match p with
    | .comma | .semi | .rparen | .rbracket | .rbrace | .question | .colon
    | .assign | .mulAssign | .divAssign | .modAssign | .addAssign | .subAssign
    | .shlAssign | .shrAssign | .andAssign | .xorAssign | .orAssign => true
    | _ => false
  | _ => false

/-- The tokens `ts`, at nesting depth `d` in `(`, `[` and `{`, have a
`,` at a depth above 0 before the operand ends: at depth 0, at a token
`endsOperand` names. -/
def commaIn : List Token → Nat → Bool
  | [], _ => false
  | t :: ts, d =>
    if d = 0 && endsOperand t.kind then false
    else match t.kind with
      | .punct .lparen | .punct .lbracket | .punct .lbrace => commaIn ts (d + 1)
      | .punct .rparen | .punct .rbracket | .punct .rbrace => commaIn ts (d - 1)
      | .punct .comma => true
      | _ => commaIn ts d

/-- The group whose tokens after its opening `(` are `ts` (at depth
`d + 1`): whether it has a `,`, and the tokens after its closing token
(none if it does not close). -/
def group : List Token → Nat → Bool × Option (List Token)
  | [], _ => (false, none)
  | t :: ts, d => match t.kind with
    | .eof => (false, none)
    | .punct .lparen | .punct .lbracket | .punct .lbrace => group ts (d + 1)
    | .punct .rparen | .punct .rbracket | .punct .rbrace =>
      if d = 0 then (false, some ts) else group ts (d - 1)
    | .punct .comma => (true, none)
    | _ => group ts d

/-- A postfix token, which continues an operand after a parenthesised
group, or the `{` of a compound literal whose type name the group is. -/
def isPostfix : TokKind → Bool
  | .punct .lparen | .punct .lbracket | .punct .lbrace | .punct .dot | .punct .arrow
  | .punct .inc | .punct .dec => true
  | _ => false

/-- The operand of the GNU alignof whose following tokens are `ts` has a
`,` inside parentheses, brackets or braces. -/
def operandHasComma : List Token → Bool
  | t :: ts =>
    if t.kind == .punct .lparen then
      match group ts 0 with
      | (true, _) => true
      | (false, some (u :: us)) => isPostfix u.kind && commaIn (u :: us) 0
      | (false, _) => false
    else commaIn (t :: ts) 0
  | [] => false

/-- The positions of the GNU `__alignof__`/`__alignof` tokens of `ts`
whose operand has a comma, after those of `acc` (in reverse). -/
def alignofCommasAux : List Token → List SrcPos → List SrcPos
  | [], acc => acc.reverse
  | t :: ts, acc =>
    alignofCommasAux ts (if t.kind == .kw .gnuAlignof && operandHasComma ts then t.pos :: acc else acc)

/-- The positions of the GNU alignof tokens of `ts` whose operand has a
comma. -/
def alignofCommas (ts : List Token) : List SrcPos := alignofCommasAux ts []

/-- `alignofCommas` of the tokens of the preprocessed `text` of `file`
(as the frontend lexes it, `Syntax.parseTextFull`). -/
def alignofCommasIn (d : Dialect) (file text : String) : List SrcPos :=
  alignofCommas (Syntax.lex d file text).1.toList

end Driver.AlignofComma
