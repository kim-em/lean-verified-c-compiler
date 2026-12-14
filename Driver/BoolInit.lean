/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Frontend

/-!
# Pointers converted to `_Bool` in static initialisers

The pinned lean-c-frontend folds the initialiser of an object with static
storage to a constant, and keeps only the folded value in the typed
initialiser (`StaticInit.staticScalar`). For an arithmetic type the only
pointer operand its fold admits is the operand of a conversion to
`_Bool` (`evalArith`, `.conv .toBool`), which it folds with `ptrConst`:
an address constant is 1 and an integer-valued pointer is compared with
0. `ptrConst` neither checks that the pointer arithmetic stays inside its
object (C17 6.5.6p8) nor reports an overflow of the integer index (it
drops `evalIntConst`'s overflow flag), so `int a[2]; _Bool f = a + 100;`
and `int x = (_Bool)(a + 100);` fold to 1 with no diagnostic, and neither
the driver (`const.overflow`) nor the semantics (`InitExprsOK`, which
sees only the constant) can see the undefined behaviour (PR #53, reviews
1 and 2).

Until the frontend keeps the operand, the driver checks the initialiser
of every object with static storage holding integers (an integer type or
an array of one) against an allowlist of its tokens (`intInitBad`), from
the `=` after the object's declarator to the end of its initialiser (a
`;`, or a `,` at nesting depth 0 outside the middle operand of a `?:`):

* an object holding `_Bool`s: only integer and character constants,
  parentheses, commas, the arithmetic, bitwise, relational, logical and
  conditional operators, and one outer pair of braces. No identifier,
  keyword (so no cast and no `sizeof`), string or other brace;
* any other integer object: no identifier and no `_Bool` keyword (no
  conversion to `_Bool` by a cast, written or through a typedef name),
  outside the operand of `sizeof` or `_Alignof`, which is not evaluated.

A pointer, and so a conversion of one to `_Bool`, needs an identifier, a
string, a compound literal (braces) or a cast; an integer object's
initialiser converts to `_Bool` only by a cast. Defined initialisers are
refused too (`_Bool f = a;`, `int x = E;` with an enumerator `E`,
`_Bool b = (_Bool)1;`): a restriction, not a
semantic rule (docs/C-SEMANTICS.md, *Restrictions of the supported
domain*). An overflow in the constants is reported by the fold
(`const.overflow`), which the driver refuses (also in a user file that
expands a system header's macro, `Driver.SysFiles`).
-/

namespace Driver.BoolInit

open CFrontend CFrontend.Ast CFrontend.Syntax

mutual
/-- The type holds `_Bool` objects: a `_Bool`, or an array of them. -/
def qHasBool : QualType → Bool
  | .mk t _ _ => cHasBool t

def cHasBool : CType → Bool
  | .int .bool => true
  | .array e _ => qHasBool e
  | _ => false
end

/-- The type holds integer objects: an integer type, or an array of one. -/
def cHasInt : CType → Bool
  | .int _ => true
  | .array (.mk t _ _) _ => cHasInt t
  | _ => false

def opens : TokKind → Bool
  | .punct .lparen | .punct .lbracket | .punct .lbrace => true
  | _ => false

def closes : TokKind → Bool
  | .punct .rparen | .punct .rbracket | .punct .rbrace => true
  | _ => false

/-- The tokens after the `=` of the declarator that the tokens start
with (at nesting depth `d`), or `none` if it has no initialiser before
its end (a `,` or `;` at depth 0). -/
def afterEq : List Token → Nat → Option (List Token)
  | [], _ => none
  | t :: ts, d =>
    if t.kind == .punct .assign && d == 0 then some ts
    else if opens t.kind then afterEq ts (d + 1)
    else if closes t.kind then afterEq ts (d - 1)
    else if (t.kind == .punct .comma || t.kind == .punct .semi || t.kind == .eof) && d == 0 then none
    else afterEq ts d

/-- The initialiser: the tokens up to its end, at nesting depth `d` with
`q` unmatched `?` at depth 0: a `;` or the end at depth 0, a `,` at depth
0 outside the middle operand of a `?:`, or a closing bracket at depth 0. -/
def initToks : List Token → Nat → Nat → List Token
  | [], _, _ => []
  | t :: ts, d, q =>
    if opens t.kind then t :: initToks ts (d + 1) q
    else if closes t.kind then (if d == 0 then [] else t :: initToks ts (d - 1) q)
    else if d == 0 && (t.kind == .punct .semi || t.kind == .eof) then []
    else if d == 0 && t.kind == .punct .comma && q == 0 then []
    else if d == 0 && t.kind == .punct .question then t :: initToks ts d (q + 1)
    else if d == 0 && t.kind == .punct .colon && q > 0 then t :: initToks ts d (q - 1)
    else t :: initToks ts d q

/-- The operators and punctuators of the `_Bool` allowlist. -/
def boolPunct : Punct → Bool
  | .lparen | .rparen | .comma | .question | .colon
  | .plus | .minus | .star | .slash | .percent | .amp | .pipe | .caret | .tilde | .bang
  | .shl | .shr | .lt | .gt | .le | .ge | .eqeq | .ne | .ampamp | .pipepipe => true
  | _ => false

/-- A token of the `_Bool` allowlist (braces are checked apart). -/
def boolOk : TokKind → Bool
  | .int _ | .char _ => true
  | .punct p => boolPunct p
  | _ => false

/-- The first token of a `_Bool` object's initialiser `ts` outside the
allowlist: any but its first and last token being a brace (one outer
pair) counts. -/
def boolInitBad (ts : List Token) : Option SrcPos :=
  let braced : Bool := match ts.head?, ts.getLast? with
    | some f, some l => f.kind == TokKind.punct .lbrace && l.kind == TokKind.punct .rbrace && ts.length ≥ 2
    | _, _ => false
  let inner : List Token := if braced then (ts.drop 1).take (ts.length - 2) else ts
  (inner.find? fun t => !boolOk t.kind).map (·.pos)

/-- The first identifier or `_Bool` keyword of an integer object's
initialiser, outside the operands of `sizeof` and `_Alignof` (not
evaluated, C17 6.5.3.4p2), which are skipped: a parenthesised group, or
unary operators, a primary token and its postfix groups (`[...]`,
`(...)`), members (`.`, `->`) and `++`/`--` (`sizeof a[0]`). Skipping
less than the operand only refuses more. `sd` is the nesting depth inside
a skipped group (0 outside); `m` the mode: 0 ordinary, 1 after `sizeof`
or `_Alignof` (or a unary operator of its operand), 2 after a primary of
the operand (postfix may follow), 3 after `.` or `->` in it. -/
def intInitBad : List Token → Nat → Nat → Option SrcPos
  | [], _, _ => none
  | t :: ts, sd, m =>
    let k := t.kind
    let op := k == .punct .lparen || k == .punct .lbracket
    let cl := k == .punct .rparen || k == .punct .rbracket
    let ordinary : Option SrcPos := match k with
      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => intInitBad ts 0 1
      | .ident _ | .kw .bool => some t.pos
      | _ => intInitBad ts 0 0
    if sd > 0 then
      if op then intInitBad ts (sd + 1) m
      else if cl then (if sd == 1 then intInitBad ts 0 2 else intInitBad ts (sd - 1) m)
      else intInitBad ts sd m
    else if m == 1 then
      if op then intInitBad ts 1 m
      else match k with
        | .kw .sizeof | .kw .alignof | .kw .gnuAlignof
        | .punct .star | .punct .amp | .punct .minus | .punct .plus | .punct .bang | .punct .tilde
        | .punct .inc | .punct .dec => intInitBad ts 0 1
        | .ident _ | .int _ | .char _ | .float _ | .str _ => intInitBad ts 0 2
        | _ => ordinary
    else if m == 2 then
      if op then intInitBad ts 1 2
      else match k with
        | .punct .dot | .punct .arrow => intInitBad ts 0 3
        | .punct .inc | .punct .dec => intInitBad ts 0 2
        | _ => ordinary
    else if m == 3 then
      match k with
      | .ident _ => intInitBad ts 0 2
      | _ => ordinary
    else ordinary

/-- For each object of `p` with static storage holding integers and with
an initialiser, whose initialiser (in `toks`, found from the object's
declarator position) fails its allowlist: the first failing token's
position (the object's own if its initialiser is not found, as for a
compound literal's object). -/
def boolInitPtrs (toks : Array Token) (p : Program) : List SrcPos :=
  let l := toks.toList
  p.globals.toList.filterMap fun g =>
    if g.init.isSome && cHasInt g.type.ty then
      match l.dropWhile (fun t => t.pos != g.loc) with
      | [] => some g.loc
      -- A string literal's object holds its characters.
      | t :: rest => if t.kind matches .str _ then none else
        match afterEq rest 0 with
        | none => some g.loc
        | some ts =>
          let it := initToks ts 0 0
          if qHasBool g.type then boolInitBad it else intInitBad it 0 0
    else none

/-- `boolInitPtrs` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it), elaborated as `p`. -/
def boolInitPtrsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  boolInitPtrs (Syntax.lex d file text).1 p

end Driver.BoolInit
