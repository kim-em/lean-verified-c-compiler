/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Pointers converted to `_Bool` in static initialisers

The pinned lean-c-frontend folds the initialiser of an object with static
storage to a constant where it can, and keeps the folded value in the
flattened initialiser; the typed initialiser (`StaticInit.staticScalar`)
may keep a top-level conversion to `_Bool` with its operand (`_Bool b =
&x;`, flattened to the byte 1); a pointer-to-integer
conversion it does not fold (`unsigned long t = (unsigned long)&x;`) is
kept as a `pointerToInt` expression, which the slice refuses
(`Slice.checkStaticInit`) after this check. For an arithmetic type the
pointer operand its fold admits is the operand of a conversion to
`_Bool` (`evalArith`, `.conv .toBool`), which it folds with `ptrConst`:
an address constant is 1 and an integer-valued pointer is compared with
0. `ptrConst` neither checks that the pointer arithmetic stays inside its
object (C17 6.5.6p8) nor reports an overflow of the integer index (it
drops `evalIntConst`'s overflow flag), so `int a[2]; int x = (_Bool)(a +
100);` folds to 1 with no diagnostic, and neither the driver
(`const.overflow`) nor the semantics (`InitExprsOK`, which sees only the
constant) can see the undefined behaviour (PR #53, reviews 1 and 2; a
`_Bool` object's own conversion, `_Bool f = a + 100;`, is kept since
kim-em/lean-c-frontend#68, below).

Until the frontend keeps every such operand, the driver checks the initialiser
of every object with static storage holding integers (an integer type or
an array of one) against an allowlist of its tokens (`intInitBad`), from
the `=` after the object's declarator to the end of its initialiser (a
`;`, or a `,` at nesting depth 0 outside the middle operand of a `?:`),
in one pass over the unit's tokens (PR #53, review 3). An object declared
without an initialiser (zero-initialised, C17 6.7.9p10) passes. The
allowlists:

* an object holding `_Bool`s: only integer and character constants,
  parentheses, commas, the arithmetic, bitwise, relational, logical and
  conditional operators, and one outer pair of braces. No identifier,
  keyword (so no cast and no `sizeof`), string or other brace;
* any other integer object: no `_Bool` (or C23 `bool`) keyword, no
  `typeof`, `typeof_unqual` or `__typeof__`, and no typedef name that
  may name `_Bool` (`boolTypedefs`) (no conversion to `_Bool` by a cast,
  written, through a typedef name or through `typeof`, as
  `(typeof(true))p` in C23: issue #62), outside the operand of `sizeof`
  or `_Alignof` (C23 `alignof`, GNU `__alignof__`), which is not
  evaluated, so C23's `alignof(typeof(true))` passes. Other identifiers
  pass: an object (`(long)&x` reaches the slice, which refuses the
  retained pointer-to-integer conversion, `slice.init`), an enumeration
  constant, a typedef name of another type (`(uint32_t)1`), an
  `offsetof` designator or a builtin the frontend folds
  (`__builtin_bswap32(1u)`).

lean-c-frontend's fix of kim-em/lean-c-frontend#68 (`ad84c0b`, in the
pinned `92db4912`) keeps the conversion of a `_Bool` object's own
initialiser (`_Bool f = a + 100;` elaborates to `conv toBool (ptrAdd
...)`), but a conversion inside an integer object's or a member's
initialiser is still folded with no check (`int x = (_Bool)(a - 1);`
elaborates to the constant 1; checked on 2026-12-19). There the only
operations that take a pointer operand and give an integer constant are
the conversion to `_Bool` and those whose operand is not evaluated
(`sizeof`, an alignof, `_Generic`'s controlling expression, the right
operand of `0 &&` or `1 ||`, `__builtin_constant_p`): the frontend
refuses `!p`, `p && 1`, `p ? 1 : 2`, comparisons, pointer subtraction,
`__builtin_object_size` and a conversion of a pointer to a narrower
integer as not constant (`init.not-constant`), and keeps a conversion to
a wide enough integer type as `pointerToInt`. So an integer object's
initialiser converts a pointer to `_Bool`, evaluated, only by a cast (or
a compound literal) whose type name says `_Bool`, `bool`, a typedef name
of it or `typeof`, which this check refuses; a compound literal's member
read (`(struct S){ a - 1 }.b`) is not constant either.

A pointer, and so a conversion of one to `_Bool`, needs an identifier, a
string, a compound literal (braces), `nullptr` (C23) or a cast. Defined
initialisers are refused too (`_Bool f = a;`, `_Bool b = (_Bool)1;`,
`int x = (B)1;` with `typedef _Bool B;`, and every identifier in a
`_Bool` object's initialiser, an enumerator's too): a restriction, not a
semantic rule (docs/C-SEMANTICS.md, *Restrictions of the supported
domain*). An overflow in the constants is reported by the fold
(`const.overflow`), which the driver refuses wherever it is
(`Driver.Overflow`).
-/

namespace Driver.BoolInit

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Syntax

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

/-- The index after the `=` of the declarator at index `i` of `toks` (at
nesting depth `d`), or `none` if it has no initialiser before its end (a
`,` or `;` at depth 0). One pass over the declarator. -/
def afterEq (toks : Array Token) (i d : Nat) : Option Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if k == .punct .assign && d == 0 then some (i + 1)
    else if opens k then afterEq toks (i + 1) (d + 1)
    else if closes k then afterEq toks (i + 1) (d - 1)
    else if (k == .punct .comma || k == .punct .semi || k == .eof) && d == 0 then none
    else afterEq toks (i + 1) d
  else none
termination_by toks.size - i

/-- The index of the end of the initialiser starting at index `i` of
`toks`, at nesting depth `d` with `q` unmatched `?` at depth 0: a `;` or
the end at depth 0, a `,` at depth 0 outside the middle operand of a
`?:`, or a closing bracket at depth 0. One pass over the initialiser. -/
def initEnd (toks : Array Token) (i d q : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if opens k then initEnd toks (i + 1) (d + 1) q
    else if closes k then (if d == 0 then i else initEnd toks (i + 1) (d - 1) q)
    else if d == 0 && (k == .punct .semi || k == .eof) then i
    else if d == 0 && k == .punct .comma && q == 0 then i
    else if d == 0 && k == .punct .question then initEnd toks (i + 1) d (q + 1)
    else if d == 0 && k == .punct .colon && q > 0 then initEnd toks (i + 1) d (q - 1)
    else initEnd toks (i + 1) d q
  else i
termination_by toks.size - i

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

section
variable {M : Type → Type} [Monad M] (tick : M Unit)

/-- The first token of `ts` outside the `_Bool` allowlist. `tick` runs
once per token visited (issue #125). -/
def boolScanBy : List Token → M (Option SrcPos)
  | [] => pure none
  | t :: ts => do
    tick
    if boolOk t.kind then boolScanBy ts else pure (some t.pos)

/-- The first token of a `_Bool` object's initialiser `ts` outside the
allowlist: any but its first and last token being a brace (one outer
pair) counts. -/
def boolInitBadBy (ts : List Token) : M (Option SrcPos) :=
  let braced : Bool := match ts.head?, ts.getLast? with
    | some f, some l => f.kind == TokKind.punct .lbrace && l.kind == TokKind.punct .rbrace && ts.length ≥ 2
    | _, _ => false
  let inner : List Token := if braced then (ts.drop 1).take (ts.length - 2) else ts
  boolScanBy tick inner

/-- One token of the scan below: the position of `t` if it is an
identifier or `_Bool` keyword outside a `sizeof` or `_Alignof` operand
(`.inl`), else the next depth and mode (`.inr`). It is pure and makes no
call, so the scan takes one step per token in every monad (Codex round 1
on PR #136: an ordinary step built eagerly was run at every token by
`Id` and deferred by a state monad). -/
def initStep (bt : Std.HashSet String) (t : Token) (sd m : Nat) : SrcPos ⊕ (Nat × Nat) :=
  let k := t.kind
  let op := k == .punct .lparen || k == .punct .lbracket
  let cl := k == .punct .rparen || k == .punct .rbracket
  let ordinary : SrcPos ⊕ (Nat × Nat) := match k with
    | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => .inr (0, 1)
    -- A typedef name that may name `_Bool` (`boolTypedefs`): a cast to
    -- it converts to `_Bool`. Any other identifier (an object, an
    -- enumeration constant, another typedef name, a builtin) passes.
    | .ident n => if bt.contains n then .inl t.pos else .inr (0, 0)
    | .kw .bool => .inl t.pos
    -- A type name spelled with `typeof` (C23, GNU `__typeof__`) may be
    -- `_Bool` (`(typeof(true))p`, issue #62).
    | .kw .typeof | .kw .typeofUnqual => .inl t.pos
    | _ => .inr (0, 0)
  if sd > 0 then
    if op then .inr (sd + 1, m)
    else if cl then (if sd == 1 then .inr (0, 2) else .inr (sd - 1, m))
    else .inr (sd, m)
  else if m == 1 then
    if op then .inr (1, m)
    else match k with
      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof
      | .punct .star | .punct .amp | .punct .minus | .punct .plus | .punct .bang | .punct .tilde
      | .punct .inc | .punct .dec => .inr (0, 1)
      -- A generic selection: its parenthesised group is skipped next.
      | .kw .generic => .inr (0, 1)
      | .ident _ | .int _ | .char _ | .float _ | .str _ => .inr (0, 2)
      | _ => ordinary
  else if m == 2 then
    if op then .inr (1, 2)
    else match k with
      | .punct .dot | .punct .arrow => .inr (0, 3)
      | .punct .inc | .punct .dec => .inr (0, 2)
      | _ => ordinary
  else if m == 3 then
    match k with
    | .ident _ => .inr (0, 2)
    | _ => ordinary
  else ordinary

/-- The first identifier or `_Bool` keyword of an integer object's
initialiser, outside the operands of `sizeof` and `_Alignof` (not
evaluated, C17 6.5.3.4p2), which are skipped: a parenthesised group, or
unary operators, a primary token (or `_Generic` and its group) and its postfix groups (`[...]`,
`(...)`), members (`.`, `->`) and `++`/`--` (`sizeof a[0]`). Skipping
less than the operand only refuses more. `sd` is the nesting depth inside
a skipped group (0 outside); `m` the mode: 0 ordinary, 1 after `sizeof`
or `_Alignof` (or a unary operator of its operand), 2 after a primary of
the operand (postfix may follow), 3 after `.` or `->` in it
(`initStep`). `tick` runs once per token visited (issue #125), so that a
test can count the scan's steps in a state monad. -/
def intInitBadBy (bt : Std.HashSet String) : List Token → Nat → Nat → M (Option SrcPos)
  | [], _, _ => pure none
  | t :: ts, sd, m => do
    tick
    match initStep bt t sd m with
    | .inl p => pure (some p)
    | .inr (sd', m') => intInitBadBy bt ts sd' m'

end

/-- `intInitBadBy` run with no counting: the scan the driver uses. -/
def intInitBad (bt : Std.HashSet String) (ts : List Token) (sd m : Nat) : Option SrcPos :=
  Id.run (intInitBadBy (pure ()) bt ts sd m)

/-- `boolInitBadBy` run with no counting: the scan the driver uses. -/
def boolInitBad (ts : List Token) : Option SrcPos :=
  Id.run (boolInitBadBy (pure ()) ts)

/-- The type holds structures or unions: one, or an array of them. -/
def cHasComp : CType → Bool
  | .composite _ => true
  | .array (.mk t _ _) _ => cHasComp t
  | _ => false

/-- The step of `boolTypedefs` at token `t`: `st` is `none` outside a
`typedef` declaration, or the identifiers it has declared so far and
whether its specifiers may name `_Bool`. -/
def typedefStep (acc : Std.HashSet String × Option (List String × Bool)) (t : Token) :
    Std.HashSet String × Option (List String × Bool) :=
  let (set, st) := acc
  match st, t.kind with
  | none, .kw .typedef => (set, some ([], false))
  | none, _ => (set, none)
  | some (ns, b), .punct .semi => (if b then ns.foldl (·.insert ·) set else set, none)
  | some (ns, _), .kw .bool | some (ns, _), .kw .typeof | some (ns, _), .kw .typeofUnqual => (set, some (ns, true))
  | some (ns, b), .ident n => (set, some (n :: ns, b || set.contains n))
  | some st, _ => (set, some st)

/-- The typedef names of the unit that may name `_Bool`: every identifier
of a `typedef` declaration (to its `;`) with a `_Bool` or `typeof`
keyword or such a name in it, in source order. More than the names of
`_Bool` (`typedef _Bool B, *PB;` gives `PB` too, and a structure's
member names): that only refuses more. One pass over the tokens. -/
def boolTypedefs (toks : Array Token) : Std.HashSet String :=
  (toks.foldl typedefStep ({}, none)).1

/-- The first token of a structure or union object's initialiser that
may convert to `_Bool`: a `_Bool` or `typeof` keyword, or a typedef name
of `bt` (`boolTypedefs`), anywhere, the operands of `sizeof` included
(refusing more). A member is not of type `_Bool` (`Slice.memberOk`), so
an initialiser converts to `_Bool` only by a cast, which names the type
one of these ways; the initialiser may name objects (`&g`), as an
integer object's may not. -/
def compInitBad (bt : Std.HashSet String) (ts : List Token) : Option SrcPos :=
  (ts.find? fun t => match t.kind with
    | .kw .bool | .kw .typeof | .kw .typeofUnqual => true
    | .ident n => bt.contains n
    | _ => false).map (·.pos)

/-- The initialiser is the zero initialisation of an object declared
without one (C17 6.7.9p10; the frontend gives a block-scope `static int
x;` such an initialiser). -/
def zeroInit : Option GlobalInit → Bool
  | some i => (i.typed matches .zero)
  | none => true

/-- For each object of `p` with static storage holding integers, or
structures or unions (`compInitBad`: the fold of a member's initialiser
is the same `staticScalar`), and with an initialiser, whose initialiser (in `toks`, found from the object's
declarator position) fails its allowlist: the first failing token's
position (the object's own if a non-zero initialiser is not found, as
for a compound literal's object). The tokens are indexed by position
once, and each declarator and initialiser is scanned once, so the check
is linear in the size of the unit. -/
def boolInitPtrs (toks : Array Token) (p : Program) : List SrcPos :=
  let idx : Std.HashMap SrcPos Nat :=
    (toks.foldl (init := (({} : Std.HashMap SrcPos Nat), 0)) fun (m, i) t =>
      (m.insertIfNew t.pos i, i + 1)).1
  let bt := boolTypedefs toks
  p.globals.toList.filterMap fun g =>
    if g.init.isSome && (cHasInt g.type.ty || cHasComp g.type.ty) then
      match idx[g.loc]? with
      | none => some g.loc
      | some i =>
        -- A string literal's object holds its characters.
        if (toks[i]?.map (·.kind matches .str _)) == some true then none else
        match afterEq toks (i + 1) 0 with
        | none => if zeroInit g.init then none else some g.loc
        | some j =>
          let it := (toks.extract j (initEnd toks j 0 0)).toList
          if cHasComp g.type.ty then compInitBad bt it
          else if qHasBool g.type then boolInitBad it else intInitBad bt it 0 0
    else none

/-- `boolInitPtrs` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it), elaborated as `p`. -/
def boolInitPtrsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  boolInitPtrs (Syntax.lex d file text).1 p

end Driver.BoolInit
