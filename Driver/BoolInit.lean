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
drops `evalIntConst`'s overflow flag), so
`int a[2]; _Bool flag = a + ((2147483647 + 1) == 0);` or
`_Bool flag = a + 100;` folds to 1 with no diagnostic, and neither the
driver (`const.overflow`) nor the semantics (`InitExprsOK`, which sees
only the constant 1) can see the undefined behaviour (PR #53, review 1).

Until the frontend keeps the operand, the driver refuses every static
initialiser of a `_Bool` (or an array of them) whose tokens could form a
pointer (`boolInitPtrs`): an identifier (an object, a function, a
typedef name or a builtin), a string literal, a compound literal (`)`
followed by `{`), or a pointer declarator in a type name (a `*` after a
keyword, `(` or `*`, as in `(int *)0`, `(char **)`, `(int (*)[2])`). A
pointer value needs one of these. This also refuses defined initialisers
(`_Bool flag = a;`, `_Bool b = E;` with an enumerator `E`,
`_Bool b = sizeof (int *);`): a restriction, not a semantic rule
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*). An
initialiser from integer constants is unaffected: the fold reports
their overflow.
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

def opens : TokKind → Bool
  | .punct .lparen | .punct .lbracket | .punct .lbrace => true
  | _ => false

def closes : TokKind → Bool
  | .punct .rparen | .punct .rbracket | .punct .rbrace => true
  | _ => false

def ends : TokKind → Bool
  | .punct .comma | .punct .semi | .eof => true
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
    else if ends t.kind && d == 0 then none
    else afterEq ts d

/-- The initialiser: the tokens up to its end (a `,`, `;` or closing
bracket at depth 0). -/
def initToks : List Token → Nat → List Token
  | [], _ => []
  | t :: ts, d =>
    if opens t.kind then t :: initToks ts (d + 1)
    else if closes t.kind then (if d == 0 then [] else t :: initToks ts (d - 1))
    else if ends t.kind && d == 0 then []
    else t :: initToks ts d

/-- The token `t` (after `prev`, before `next`) could form a pointer. -/
def pointerish (prev : Option TokKind) (t : TokKind) (next : Option TokKind) : Bool :=
  match t with
  | .ident _ | .str _ => true
  | .punct .star => match prev with
    | some (.kw _) | some (.punct .lparen) | some (.punct .star) => true
    | _ => false
  | .punct .rparen => next == some (.punct .lbrace)
  | _ => false

/-- The positions of the tokens of `ts` (after `prev`) that could form a
pointer. -/
def badToks (prev : Option TokKind) : List Token → List SrcPos
  | [] => []
  | t :: ts =>
    let rest := badToks (some t.kind) ts
    if pointerish prev t.kind (ts.head?.map (·.kind)) then t.pos :: rest else rest

/-- For each object of `p` with static storage, holding `_Bool`s and an
initialiser, whose initialiser's tokens (in `toks`, found from the
object's declarator position) could form a pointer: the first such
token's position (the declarator's if its initialiser is not found). -/
def boolInitPtrs (toks : Array Token) (p : Program) : List SrcPos :=
  let l := toks.toList
  p.globals.toList.filterMap fun g =>
    if g.init.isSome && qHasBool g.type then
      match l.dropWhile (fun t => t.pos != g.loc) with
      | [] => some g.loc
      | _ :: rest => match afterEq rest 0 with
        | none => some g.loc
        | some ts => (badToks none (initToks ts 0)).head?
    else none

/-- `boolInitPtrs` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it), elaborated as `p`. -/
def boolInitPtrsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  boolInitPtrs (Syntax.lex d file text).1 p

end Driver.BoolInit
