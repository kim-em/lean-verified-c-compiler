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
(`Slice.checkStaticInit`) after this check. For an arithmetic type one
pointer operand its fold admits is the operand of a conversion to
`_Bool` (`evalArith`, `.conv .toBool`), which it folds with `ptrConst`
(an integer-valued pointer converted to an integer is folded too,
below):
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
of every object with static or thread storage duration holding integers
(an integer type, `_Bool` included, or an array of one: the frontend's
`.int`; an object of an enumerated type is left to the slice, which
refuses its type) against an allowlist of its tokens (`intInitBad`), from
the `=` after the object's declarator to the end of its initialiser (a
`;`, or a `,` at nesting depth 0 outside the middle operand of a `?:`),
in a few passes over the unit's tokens (PR #53, review 3: an index by
position, the typedef and hazard scans (each amortised constant work
per token, Codex round 9 on PR #848: the typedef scan keeps its nesting
depth as a count, and records each name it collects once, at a `,` or
`;` after it), then each initialiser, linear
in the sum of the initialisers' spans: that is linear for disjoint
initialisers, but a block-scope static object declared in a statement
expression inside another's initialiser has its own initialiser too,
each overlapping the enclosing one's scan, so `n` such nested objects
cost up to `n` times the span (Codex round 4 on PR #848), as can
the searches for each declarator's `=` (`afterEq`, which crosses the
declarators of static objects nested in its array bounds, Codex round 6),
plus the array depths of the objects' types (`boolInitPtrs`), and
the refusals put in source order by bucketing on their token index;
and for a structure or union a pass over its typed initialiser as the
frontend expands it, `scalars`, and when some declared aggregate, not a
compound literal's object, has a typed initialiser other than `.zero`
(`struct S s = {0};` included) the composite worklist, `nonIntComps`).
Counted in hash-map operations: each one on a map keyed by a `SrcPos`
or an identifier hashes the whole key (the `Nat`-keyed maps, of
brackets and token ownership, hash in constant time), so its cost grows with the length of the position's presumed
file name (one `#line` name of `F` bytes shared by `t` tokens costs `t *
F` to index, and a GNU range's `S` copies of a scalar `S * F` to match:
Codex round 12 on PR #848) and of the identifier. The pragmas
the parser lifts out are taken out first. A definition with no explicit
initialiser (zero-initialised, C17 6.7.9p10, a tentative definition
included, 6.9.2p2) passes, as does a declaration that defines nothing. The
allowlists:

* an object holding `_Bool`s: only integer and character constants,
  parentheses, commas, the arithmetic, bitwise, relational, logical and
  conditional operators, and one outer pair of braces. No identifier,
  keyword (so no cast and no `sizeof`), string or other brace;
* any other integer object, outside the operand of `sizeof` or
  `_Alignof` (C23 `alignof`, GNU `__alignof__`), which is not evaluated
  (so C23's `alignof(typeof(true))` passes), as far as `intInitBadBy`'s
  lexical skip finds the operand (it can stop short of it, refusing
  more: `sizeof (int[2]){ 1 }` skips `(int[2])` only): no `_Bool` (or C23 `bool`)
  keyword, no `typeof`, `typeof_unqual` or `__typeof__`, and no typedef
  name that may name `_Bool` (`boolTypedefs`) (no conversion to `_Bool`
  by a cast, written, through a typedef name or through `typeof`, as
  `(typeof(true))p` in C23: issue #62); no identifier but an
  enumeration constant or a typedef name of an integer type other than
  `_Bool` or an enumerated type that the unit declares as nothing else,
  in any scope, and that no `typedef` declaration at block scope or that
  may name `_Bool` declares or mentions from its `typedef` keyword on
  (`intNames`), a tag, or a
  member designator of `__builtin_offsetof` with no index, whose type
  name has no `sizeof`, alignof, generic selection or nested
  `__builtin_offsetof`; and no pointer declarator (but as a generic
  association's type, `int *: 0`, which forms no value), declarator
  name or function or parenthesised declarator (a `(` after a type
  keyword, typedef name, tag name or declarator `*`), GNU attribute
  (`__attribute__`), string
  literal but as a whole element or a comma operand, compound literal,
  statement expression, `nullptr`, `->` or unary `&&` (`ordStep`); no
  `__builtin_` spelling is admitted as an enumeration constant. In a unit with
  a scope hazard (`scopeHazard`, below) no identifier at all, in the
  operands of `sizeof` and alignof too, and no `__builtin_offsetof`.

The second allowlist is milestone 12's RC-1 (the milestone 12 plan,
PR #777, issue #54), which admits real code's enumeration constants,
integer typedef casts and `offsetof` members. It is narrow because the
pinned frontend folds more than the conversion to `_Bool` without a
check (Codex round 1 on PR #795): a pointer's arithmetic converted to an
integer (`(int)((char *)0 + I)`, 6.5.6p8), the overflow of the integer
in a pointer (`(int)(void *)(I + 1)`), a reference to a name with no
definition in an operand it does not evaluate (`0 && &missing`,
`_Generic(&missing, ...)`, 6.9p5) and an `offsetof` index past its
array's bound. With no object or function named and no pointer value
formed outside an unevaluated operand, none of these has an operand. (A
`*` followed by an identifier, a named declarator such as a prototype's
`int *A`, forms no value, but the name is refused as a declarator's
name, below; the string
operand of a comma operator, in an arm the fold does not evaluate, is
the one pointer value admitted: `ordStep`.)
An enumeration constant's own definition is not scanned: its value is
an integer constant expression, but one whose fold erased the same
operations (`enum { E = _Generic(&missing, default: 7) }`) passes on
through `E`, undefined in C17 and folded to a value (a fidelity gap,
issue #807). A name an enumeration constant or integer typedef name
shares with an object, function, parameter or automatic object of a
function definition, block-scope typedef name or file-scope typedef
name of another type is refused everywhere, so no declaration in any
scope that outlives its own declarator can make an admitted name an
object or a pointer type where it is used (`intNames`; an automatic
object declared where the frontend keeps it only in the source, in a
statement expression inside a generic selection or
`__builtin_constant_p`, makes the unit a scope hazard instead). A prototype's
parameters (prototype scope, 6.2.1p4) are not excluded by name, as they
end with the prototype; one inside an initialiser's scanned tokens is
refused where its prototype begins, at the `(` of the function
declarator (Codex rounds 6 and 7 on PR #795: a parameter can name a
pointer inside its prototype, `int(int *A, int [_Generic(A, default:
1)])`), and in a skipped `sizeof` or alignof operand it forms no value
that is folded. Frontend defects of scope narrow it
further (Codex rounds 4 and 5 on PR #795): after a construct whose
declarations the pinned frontend loses, reorders or binds out of source
order (`scopeHazard`: a tag body inside parentheses or brackets, a tag
keyword inside a generic selection or `__builtin_constant_p`, issue
#837, a statement expression inside one, a tag body after an attribute
or `_Alignas` argument naming an identifier, or an enumeration whose
constants have the enumerated type, GNU, which the frontend types so
even when GCC gives `int`), an
identifier's value or a layout can differ from C17's anywhere in the
unit, so in such a unit an integer object's initialiser names no
identifier at all, `sizeof` operands included. The same defects reach
automatic code (with `enum { N = 1 };` at file scope, `return
sizeof(char[sizeof(enum { N = 2 })][N]);` gives 4, GCC 8) and the
identifier-free initialisers admitted as before RC-1 (issue #844),
which this check does not cover.

lean-c-frontend's fix of kim-em/lean-c-frontend#68 (`ad84c0b`, in the
pinned `92db4912`) keeps the conversion of a `_Bool` object's own
initialiser (`_Bool f = a + 100;` elaborates to `conv toBool (ptrAdd
...)`), but a conversion inside an integer object's or a member's
initialiser is still folded with no check (`int x = (_Bool)(a - 1);`
elaborates to the constant 1; checked on 2026-12-19), which is why the
keyword and typedef refusals stay.

Defined initialisers are refused too (`_Bool f = a;`, `_Bool b =
(_Bool)1;`, `int x = (B)1;` with `typedef _Bool B;`, every identifier
in a `_Bool` object's initialiser, an enumerator's too, and an integer
object's `__builtin_bswap32(1u)` or `(long)(int *)0`): a restriction,
not a semantic rule (docs/C-SEMANTICS.md, *Restrictions of the
supported domain*). An overflow the fold reports (`const.overflow`)
the driver refuses wherever it is (`Driver.Overflow`; the pinned
frontend reports one in a pointer's integer operand, `(int)(void
*)(2147483647 + 1)`, too); one it does not report is this scan's where
the scan reaches it (docs/C-SEMANTICS.md, c17-848-1). A structure or union's initialiser
(`compInitBad`, milestone 12's RC-1b, issue #807) gets the `_Bool` and
`typeof` keyword check over all of it, and each of its members of
integer type, found through the typed initialiser, the integer object's
scan; its pointer members get no scan of their own, as a pointer
object's initialiser gets none (the keyword check covers the whole
aggregate, pointer members included), and in an object holding a
pointer (or another non-integer) anywhere, neither does a source
element no typed scalar is matched to, whose member is not known: one
later initialisers overrode wholly, designated or positional (C17
6.7.9p17 to p19; a GNU range's element with a surviving integer copy
gets the integer scan), for one; a string (a character array's, held
as `.string`) and a compound literal (a GNU zero one, `(struct T){}`,
expanded to `.zero`) have no matched scalar either and get their own
rules (`strElem`, `compLitPos`). A compound literal as a
structure's whole initialiser or as an element (`struct S s = (struct
S){7};`, `{ (T){7} }`, a GNU extension; or an ISO C17 one, whose object
is static at file scope, its address the element, `{ (int *[1]){0} }`,
and automatic in a block, refused too), in
parentheses or not, is
refused at its own `(`, or at an earlier failing token; one inside a
larger element expression (`(int *[1]){0}[0]`) is that element's scan's,
and the static object the frontend makes of a literal, when its type
holds integers or structures or unions (`&(struct S){1}`'s; not an
array of pointers, `(int *[1]){0}`), is refused by the object scan at
its `(` (issue #903), but for one the frontend zero-initialises (its
typed initialiser `.zero`: `zeroInit`), such as an empty one
(`(struct S){}`, GNU) or, in GNU mode, `(int){{}}`. These positions are `driver.bool-init`'s, when that
check runs (an earlier one, `driver.folded-rem`, can refuse first). The `_Bool` typedef check is one of spellings:
an identifier spelled as a name of `typedefScan`'s `bool`, whatever it
denotes there (a member designator `.B`, a tag), as block-scope typedef
names are not in the elaborated program for a type-based check. Each
array designator's index (both ends of a GNU range) in the aggregate's
own initialiser lists (those `leafRanges` walks; one inside an
element's expression, in a compound literal's list, is that
expression's scan's, whose `sizeof` skip is lexical, `intInitBadBy`'s,
and can stop before the literal's braces: `sizeof (int[2]){ [i] = 1 }`
skips `(int[2])` and scans the list) gets the integer
object's scan too, whatever the designated member's type (C17
6.7.9p6). The
scans are conservative source restrictions: they refuse defined
initialisers too (above), and among what they keep out are the forms
of issue #807, undefined in C17 and given a value by the fold (more
defined than C17: docs/C-SEMANTICS.md, c17-87 and c17-848-1).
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

/-- What an integer object's initialiser may name (`intInitBad`): `bt`,
the typedef names that may name `_Bool` (`boolTypedefs`), refused; and
`ok`, the identifiers admitted as ordinary identifiers (`intNames`):
enumeration constants and typedef names of integer types other than
`_Bool` or an enumerated type, none of which the unit also declares as anything else;
`tn`, the typedef names of `ok`; and `strict`, set in a unit with a
scope hazard (`scopeHazard`), where no identifier and no
`__builtin_offsetof` is admitted, in skipped operands too. -/
structure IntNames where
  bt : Std.HashSet String := {}
  ok : Std.HashSet String := {}
  tn : Std.HashSet String := {}
  strict : Bool := false

/-- The state of the scan below: `sd` and `m` as in `intInitBadBy`; `pk`
the kind of the previous token if the ordinary step or a
`__builtin_offsetof` state took it (`none` for a token of a skipped
operand, and at the start); `str` whether that token was a string
literal; `off` the position in a `__builtin_offsetof` (0 outside; 1
after the keyword; 2 in its type name, at parenthesis depth `od`; 3
before a member designator's first identifier; 4 after an identifier
of it; 5 after a `.` in it); `ppk` the kind of the token before `pk`'s;
`tg` whether `pk`'s token was read as a tag (an identifier after
`struct`, `union` or `enum`), and `ptg` the same for `ppk`'s. -/
structure ScanSt where
  sd : Nat := 0
  m : Nat := 0
  pk : Option TokKind := none
  str : Bool := false
  off : Nat := 0
  od : Nat := 0
  ppk : Option TokKind := none
  tg : Bool := false
  ptg : Bool := false

/-- A qualifier or attribute keyword: after a `*` it makes the `*` a
pointer declarator (`(char * const)`). -/
def afterStarDecl : TokKind → Bool
  | .kw .const | .kw .volatile | .kw .restrict | .kw .atomic | .kw .attribute => true
  | .punct .rparen | .punct .star | .punct .lbracket | .punct .comma => true
  | _ => false

/-- The token ends an operand: an identifier other than a typedef name
of `tn`, a constant, a string, `)`, `]`, `++` or `--`. -/
def valueTok (tn : Std.HashSet String) : Option TokKind → Bool
  | some (.ident n) => !tn.contains n
  | some (.int _) | some (.char _) | some (.float _) | some (.str _)
  | some (.punct .rparen) | some (.punct .rbracket) | some (.punct .inc) | some (.punct .dec) => true
  | _ => false

/-- The token before a `)` ends a value that the `)` closes: a constant,
a string, or an admitted name of `ok` that is not a typedef name. -/
def valueBeforeClose (c_ok tn : Std.HashSet String) (tag : Bool) : Option TokKind → Bool
  | some (.ident n) => !tag && c_ok.contains n && !tn.contains n
  | some (.int _) | some (.char _) | some (.float _) | some (.str _) => true
  | _ => false

/-- The previous token `pk` (and `ppk`, the one before it) ends an
operand, so a `&&` after it is binary: `valueTok`, and for a `)` the
token before it is a constant, a string or an admitted name that is not
a typedef name (`valueBeforeClose`), so that the `)` of a cast makes the
`&&` unary: after a keyword or a typedef name (`(long)&&L`, `(T)&&L`),
a tag name, even one spelt as an admitted name (`(enum E)&&L` with
`enum E { E, L }`: `ptg`), or another `)` (`(long __attribute__(()))&&L`;
Codex rounds 5 and 6 on PR #795). So a `)` after a `)` or `]` makes it
unary too (`((A)) && B` is refused), and so does one whose previous
token is not known (`none`, after a skipped operand): both refuse more. -/
def valueEnd (c_ok tn : Std.HashSet String) (pk ppk : Option TokKind) (ptg : Bool) : Bool :=
  valueTok tn pk && (pk != some (.punct .rparen) || valueBeforeClose c_ok tn ptg ppk)

/-- The token is a type specifier or qualifier keyword (every one the
pinned frontend accepts in a type name but `_Bool`, refused anyway, and
the tag and `typeof` keywords, which `tg` and `ordStep` cover:
`__builtin_va_list` and `_Imaginary` too, Claude stand-in for Codex
round 8 on PR #795; it rejects `_BitInt`, the decimal floating types and
`__auto_type` first), or
a typedef name of `tn`: an identifier after one (or after a `*` after
one) is a declarator's name, and a `(` after one begins a function or
parenthesised declarator. -/
def typeTok (tn : Std.HashSet String) : Option TokKind → Bool
  | some (.kw .char) | some (.kw .short) | some (.kw .int) | some (.kw .long)
  | some (.kw .signed) | some (.kw .unsigned) | some (.kw .float) | some (.kw .double)
  | some (.kw .void) | some (.kw .complex) | some (.kw .const) | some (.kw .volatile)
  | some (.kw .restrict) | some (.kw .atomic) | some (.kw .int128) | some (.kw .int128T) | some (.kw .uint128T)
  | some (.kw .builtinVaList) | some (.kw .imaginary) => true
  | some (.ident n) => tn.contains n
  | _ => false

/-- The previous token is `struct`, `union` or `enum`: an identifier
after it is a tag. -/
def tagKw : Option TokKind → Bool
  | some (.kw .struct) | some (.kw .union) | some (.kw .enum) => true
  | _ => false

/-- The ordinary step of `initStep`: the position of `t` if it is refused
outside an unevaluated operand (`.inl`), else the next state, in mode 0
(`.inr`). Refused: a `_Bool` or `typeof` keyword; a typedef name of
`c.bt` (no name of `c.bt` is in `c.ok`, so this refuses beyond `c.ok`
only a tag spelt as such a name: a restriction); an identifier that is
not a tag (after `struct`, `union` or `enum`, outside a unit with a
scope hazard) and not one of `c.ok` (so no object, function or builtin
is named; a label's address is refused as unary `&&`, below); a `*` of
an abstract pointer declarator (followed by `)`, `*`, `[`, `,` or a
qualifier or attribute keyword; a `*` followed by an identifier is a
named declarator's, refused below); a declarator's name (an identifier
after a type keyword, a typedef name of `c.tn`, a tag or a declarator's
`*`: a prototype's parameter, whose scope begins inside the
initialiser); a `(` after one of those, which begins a function or
parenthesised declarator; `__attribute__`; `__builtin_offsetof` in a
unit with a scope hazard (`initStep` refuses it, and every identifier,
before this step); a string literal anywhere but as
a whole element, which is a token rule, not the absence of a pointer
value: a string element is an array, and a harmless exception is below
(after the start, `{`, `,`, `=` or another string, and
before `,`, `}`, another string or the end; any `,` counts, so a string
may also be an operand of a comma operator, as in the unevaluated arm
of `0 ? 2, "ab", 3 : 4`, where no pointer arithmetic is folded); a brace after `(` or `)`
(a compound literal or a statement expression); `nullptr`; `->`; and
unary `&&` (after no operand of its own, or after a cast's `)`:
`valueEnd`). So no pointer value is formed outside an unevaluated
operand, but for the string operand of a comma operator noted above and
a pointer type named as a generic association's type (`int *: 0`, where
`*` is followed by `:`), which forms no value. -/
def ordStep (c : IntNames) (t : Token) (s : ScanSt) : SrcPos ⊕ ScanSt :=
  let k := t.kind
  let next : ScanSt := { s with sd := 0, m := 0, pk := some k, ppk := s.pk, tg := false, ptg := s.tg, str := k matches .str _ }
  let strBefore : Bool := match s.pk with
    | none | some (.punct .lbrace) | some (.punct .comma) | some (.punct .assign) | some (.str _) => true
    | _ => false
  let strAfter : Bool := match k with
    | .punct .comma | .punct .rbrace | .str _ => true
    | _ => false
  if s.str && !strAfter then .inl t.pos
  else if s.pk == some (.punct .star) && afterStarDecl k then .inl t.pos
  -- A `(` after a `*` (`(char *(__attribute__(())))0`, a parenthesised
  -- declarator: Codex rounds 6 and 7 on PR #795), and after a type
  -- keyword, a typedef name or a tag name: a function declarator or a
  -- parenthesised declarator (`int(int *A, int [_Generic(A, default:
  -- 1)])`, `char (*(...))`), whose prototype scope begins inside the
  -- initialiser, where a parameter can name a pointer the fold erases.
  -- In an expression `(` follows none of these (a cast's `)` comes
  -- between); after a `*` only a declarator's `*` is meant, one after a
  -- type keyword, a typedef name, a tag name or another `*` (not
  -- `24405875*(i64)8640000`).
  else if k == .punct .lparen &&
      (typeTok c.tn s.pk || s.tg ||
       s.pk == some (.punct .star) && (typeTok c.tn s.ppk || s.ptg || s.ppk == some (.punct .star))) then .inl t.pos
  else match k with
    | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => .inr { next with m := 1 }
    | .ident n =>
      if c.bt.contains n then .inl t.pos
      -- A declarator's name (a prototype's parameter, `int(int *A, int
      -- B[_Generic(A, default: 1)])`), whose scope begins inside the
      -- initialiser, where it can name a pointer the fold erases (Codex
      -- round 6 on PR #795): after a type keyword or typedef name, after
      -- a tag, or after a `*` that follows one or another `*`.
      else if !c.tn.contains n &&
          (typeTok c.tn s.pk ||
           s.tg ||
           s.pk == some (.punct .star) && (typeTok c.tn s.ppk || s.ptg || s.ppk == some (.punct .star))) then .inl t.pos
      else if tagKw s.pk && !c.strict then .inr { next with tg := true }
      else if c.ok.contains n then .inr next
      else .inl t.pos
    | .kw .bool | .kw .typeof | .kw .typeofStd | .kw .typeofUnqual | .kw .nullptr | .punct .arrow => .inl t.pos
    -- An attribute, which can carry a declarator's name after it
    -- (`int __attribute__(()) A[]`: Codex round 7 on PR #795).
    | .kw .attribute => .inl t.pos
    -- Unary `&&`, a label's address (GNU): the fold can drop the label
    -- reference (Codex round 4 on PR #795). `&&` after no operand of its
    -- own (at the start, after an operator or a skipped `sizeof`
    -- operand) is taken as unary, refusing more.
    | .punct .ampamp => if valueEnd c.ok c.tn s.pk s.ppk s.ptg then .inr next else .inl t.pos
    | .str _ => if strBefore then .inr next else .inl t.pos
    | .punct .lbrace =>
      if s.pk == some (.punct .lparen) || s.pk == some (.punct .rparen) then .inl t.pos else .inr next
    | .kw .builtinOffsetof => if c.strict then .inl t.pos else .inr { next with off := 1 }
    | _ => .inr next

/-- One token of the scan below: the position of `t` if it is refused
(`.inl`), else the next state (`.inr`). It is pure and makes no call, so
the scan takes one step per token in every monad (Codex round 1 on PR
#136: an ordinary step built eagerly was run at every token by `Id` and
deferred by a state monad). Inside a `__builtin_offsetof` the type name
is scanned by `ordStep` (with no `sizeof`, alignof, `_Generic` or nested
`__builtin_offsetof`), and the member designator must be identifiers
separated by `.`: no `[` (an index is not checked against the bound). -/
def initStep (c : IntNames) (t : Token) (s : ScanSt) : SrcPos ⊕ ScanSt :=
  let k := t.kind
  let op := k == .punct .lparen || k == .punct .lbracket
  let cl := k == .punct .rparen || k == .punct .rbracket
  -- In a unit with a scope hazard, no identifier anywhere, the operands
  -- of `sizeof` and alignof included: their value can depend on the
  -- declarations the frontend misbinds (`scopeHazard`).
  if c.strict && (k matches .ident _ || k matches .kw .builtinOffsetof) then .inl t.pos
  else if s.off == 1 then
    if k == .punct .lparen then .inr { s with off := 2, od := 1, pk := some k, ppk := s.pk, tg := false, ptg := s.tg, str := false } else .inl t.pos
  else if s.off == 2 then
    match k with
    | .kw .sizeof | .kw .alignof | .kw .gnuAlignof | .kw .generic | .kw .builtinOffsetof => .inl t.pos
    -- The separator: a pending `*` before it is an abstract pointer
    -- declarator's (`__builtin_offsetof(struct S *, m)`), refused as in
    -- `ordStep` (Claude stand-in for Codex round 8 on PR #795).
    | .punct .comma => if s.od == 1 then
          (if s.pk == some (.punct .star) then .inl t.pos else
           .inr { s with off := 3, pk := some k, ppk := s.pk, tg := false, ptg := s.tg, str := false }) else
        match ordStep c t s with
        | .inl q => .inl q
        | .inr s' => .inr { s' with off := 2 }
    | _ =>
      -- Brackets and braces count too, so that a `,` inside a
      -- structure's members (`struct { int a, b; }`) is not taken as
      -- the separator (Codex round 5 on PR #795).
      let od := if opens k then s.od + 1 else if closes k then s.od - 1 else s.od
      if k == .punct .rparen && s.od == 1 then .inl t.pos
      else match ordStep c t s with
        | .inl q => .inl q
        | .inr s' => .inr { s' with off := 2, od := od }
  else if s.off == 3 || s.off == 5 then
    match k with
    | .ident _ => .inr { s with off := 4, pk := some k, ppk := s.pk, tg := false, ptg := s.tg, str := false }
    | _ => .inl t.pos
  else if s.off == 4 then
    if k == .punct .dot then .inr { s with off := 5, pk := some k, ppk := s.pk, tg := false, ptg := s.tg, str := false }
    else if k == .punct .rparen then .inr { s with off := 0, od := 0, pk := some k, ppk := s.pk, tg := false, ptg := s.tg, str := false }
    else .inl t.pos
  else if s.sd > 0 then
    if op then .inr { s with sd := s.sd + 1, pk := none, tg := false, ptg := s.tg, str := false }
    else if cl then (if s.sd == 1 then .inr { s with sd := 0, m := 2, pk := none, tg := false, ptg := s.tg, str := false }
      else .inr { s with sd := s.sd - 1, pk := none, tg := false, ptg := s.tg, str := false })
    else .inr { s with pk := none, tg := false, ptg := s.tg, str := false }
  else if s.m == 1 then
    if op then .inr { s with sd := 1, pk := none, tg := false, ptg := s.tg, str := false }
    else match k with
      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof
      | .punct .star | .punct .amp | .punct .minus | .punct .plus | .punct .bang | .punct .tilde
      | .punct .inc | .punct .dec => .inr { s with m := 1, pk := none, tg := false, ptg := s.tg, str := false }
      -- A generic selection: its parenthesised group is skipped next.
      | .kw .generic => .inr { s with m := 1, pk := none, tg := false, ptg := s.tg, str := false }
      | .ident _ | .int _ | .char _ | .float _ | .str _ => .inr { s with m := 2, pk := none, tg := false, ptg := s.tg, str := false }
      | _ => ordStep c t s
  else if s.m == 2 then
    if op then .inr { s with sd := 1, pk := none, tg := false, ptg := s.tg, str := false }
    else match k with
      | .punct .dot | .punct .arrow => .inr { s with m := 3, pk := none, tg := false, ptg := s.tg, str := false }
      | .punct .inc | .punct .dec => .inr { s with m := 2, pk := none, tg := false, ptg := s.tg, str := false }
      | _ => ordStep c t s
  else if s.m == 3 then
    match k with
    | .ident _ => .inr { s with m := 2, pk := none, tg := false, ptg := s.tg, str := false }
    | _ => ordStep c t s
  else ordStep c t s

/-- The first refused token of an integer object's initialiser
(`initStep`), outside the operands of `sizeof` and `_Alignof` (not
evaluated, C17 6.5.3.4p2), which are skipped: a parenthesised group, or
unary operators, a primary token (or `_Generic` and its group) and its
postfix groups (`[...]`, `(...)`), members (`.`, `->`) and `++`/`--`
(`sizeof a[0]`). Skipping less than the operand only refuses more. In
the state, `sd` is the nesting depth inside a skipped group (0 outside);
`m` the mode: 0 ordinary, 1 after `sizeof` or `_Alignof` (or a unary
operator of its operand), 2 after a primary of the operand (postfix may
follow), 3 after `.` or `->` in it. `tick` runs once per token visited
(issue #125), so that a test can count the scan's steps in a state
monad. -/
def intInitBadBy (c : IntNames) : List Token → ScanSt → M (Option SrcPos)
  | [], _ => pure none
  | t :: ts, s => do
    tick
    match initStep c t s with
    | .inl p => pure (some p)
    | .inr s' => intInitBadBy c ts s'

end

/-- `intInitBadBy` run with no counting, from the start: the scan the
driver uses. -/
def intInitBad (c : IntNames) (ts : List Token) : Option SrcPos :=
  Id.run (intInitBadBy (pure ()) c ts {})

/-- `boolInitBadBy` run with no counting: the scan the driver uses. -/
def boolInitBad (ts : List Token) : Option SrcPos :=
  Id.run (boolInitBadBy (pure ()) ts)

/-- The type holds structures or unions: one, or an array of them. -/
def cHasComp : CType → Bool
  | .composite _ => true
  | .array (.mk t _ _) _ => cHasComp t
  | _ => false

/-- A nesting level of `typedefScan`: the unit itself, or a parenthesis,
bracket or brace group, inside `typedef` declarations too (Codex rounds
3, 4 and 8 on PR #848). -/
structure TdFrame where
  /-- A `_Bool` or `typeof` keyword or a name of `bool` came since this
  level's last `;` (or its start), itself or in a group that reports to
  it (`prop`): so a `typedef` keyword after it, at this level, follows
  specifiers that may name `_Bool` (`_Bool typedef B;`: C17 6.7p1 and
  6.7.1 allow the specifiers in any order). The keyword samples the
  specifiers before it; those after it (`_Bool typedef const B;`'s
  `const`, or a `_Bool` there) count as the declaration's own. Reset by a `;` and by a
  `typedef` keyword at this level, and by opening a brace group that
  does not report to it (a function body or compound statement: `if
  (sizeof(_Bool)) {}`). -/
  pre : Bool := false
  /-- Such a keyword or name came anywhere in this level, `;` or not,
  or in any group inside it. -/
  any : Bool := false
  /-- 1 after a `struct`, `union` or `enum` keyword at this level, 2
  after its tag, kept by GNU attributes and their parenthesised
  arguments only (`struct __attribute__((packed)) S`; any other `(`
  clears it): a `{` now opens its member or enumerator
  list; 0 otherwise (a second identifier, as in `struct S f(void) {`,
  ends it). Only GNU attributes' parentheses keep it: C23's `[[...]]`
  and an enumeration's fixed underlying type (`enum E : int {`), which
  the pinned frontend parses in its C23 dialects and the driver does
  not admit, end it, so their lists are classified as other brace
  groups (a `typedef` they are in still sees their keywords: C23's
  `typedef enum E : int { K = sizeof(_Bool) } T;` marks `T`). -/
  tag : Nat := 0
  /-- This level is a parenthesis or bracket group. -/
  paren : Bool := false
  /-- This level holds statements and declarations: the unit, a function
  body, a compound statement or a statement expression (not a tag's
  list, a parenthesised group or a brace group inside one of those, such
  as a compound literal's list in an enumerator's value). A `{` opened
  here (but a statement expression's or a tag's) begins a function body,
  compound statement or initialiser list, which ends the specifiers
  before it (Codex round 5 on PR #848: `int f(int a[sizeof(_Bool)]) {
  ... } typedef int T;` and `if (sizeof(_Bool)) {} typedef int T;` mark
  no `T`). The scan does not tell an initialiser list opened here from
  a compound statement: both open a level with `stmt` and without
  `prop`, and so do the lists nested in it (`struct { int a[1]; } s = {
  { 1 } };`, Codex round 10 on PR #848); no `typedef` keyword can follow
  an initialiser in its own declaration (C17 6.7p1: the specifiers come
  first), so the declaration's `,` or `;` comes before any that matters. -/
  stmt : Bool := true
  /-- When this group closes, `any` reports to the enclosing level's
  `pre`: a parenthesis or bracket group, a brace group opened directly
  in one (a statement expression, a compound literal's list; not a
  compound statement inside a statement expression, below) or opened at a level
  that does not hold statements (inside a tag's list, `enum E { K =
  sizeof (int){(_Bool)0} }`, or a group under one of these), and a tag's list (`enum E { K = sizeof(_Bool) }
  typedef T;`); not a function body or compound statement, whose
  declarations end before the next one starts (its `any` still reaches
  the enclosing level's `any`, for a statement expression around it:
  `({ { _Bool b; } typedef int T; 0; })` gives the statement
  expression's `any` but not its `pre`, so `T` is not marked). Each
  close reports to the immediately enclosing level only. -/
  prop : Bool := false

/-- The state of `typedefScan`: `bool`, the names so far of `typedef`
declarations that may name `_Bool`; `block`, the names so far of
`typedef` declarations at block scope (inside braces); `depth`, the
brace depth; `top` and `outer`, the current nesting level and the
enclosing ones (innermost first), kept inside `typedef` declarations
too (Codex round 8 on PR #848); `lvl`, `outer`'s length, kept as a
count so that no step walks the list (Codex round 9); `tds`, the `typedef` declarations being
read (innermost first: one nested in a statement expression inside
another's, Codex round 6), for each the number of levels enclosing it
(`outer`'s length where its keyword came: it ends at a `;` there), the
identifiers it has so far, whether it may name `_Bool` and whether it
is at block scope. -/
structure TdSt where
  bool : Std.HashSet String := {}
  block : Std.HashSet String := {}
  depth : Nat := 0
  tds : List (Nat × List String × Bool × Bool) := []
  top : TdFrame := {}
  outer : List TdFrame := []
  lvl : Nat := 0
  /-- The previous token was a `(`, or `__attribute__`. -/
  prevL : Bool := false
  prevAttr : Bool := false

/-- The step of `typedefScan` at token `t`. A `typedef` declaration ends
at a `;` at its own level, so a `;` inside a structure or union it
declares (`typedef _Bool P(struct { int k; } *), B;`) or in a statement
expression in it does not end it. Its specifiers before the keyword
count too (`TdFrame.pre`: `_Bool typedef B;`, Claude stand-in for Codex
rounds 7 and 8 on PR #795), at the keyword's own level, whatever
encloses it: a `typedef` nested in a statement expression of another
declaration takes its own level's (`__typeof__(({ typedef int I;
(_Bool)0; })) typedef B;` records `B` and not `I`; `typedef
__typeof__(({ __typeof__(({ _Bool b = 0; b; })) typedef B; 0; })) T;`
records `B`), and a `;` ends only its own level's (`({ _Bool d = 0;
typedef int T; ... })` does not record `T`). Every identifier from a
declaration's keyword to its `;` is one of its names (a referenced one
too, `plain` in `typedef __typeof__(plain) T;`), but those of a
declaration nested in it, which are that one's (from its `typedef`
keyword on: a name before a nested declaration's keyword is the
enclosing one's, so in `typedef __typeof__(({ I typedef N; 0; }))
Outer;` the `I` is `Outer`'s, and `typedef I N;` would make it `N`'s);
a `_Bool` or `typeof`
keyword or name of `bool` there marks it, and the levels it is in. A
marked declaration's names so far are recorded at each `,` at its own
level too (the end of a declarator, whose name is in scope from there,
C17 6.2.1p7), so a `typedef` nested in a later declarator sees them. -/
def typedefStep (a : TdSt) (t : Token) : TdSt :=
  let f := a.top
  let close (a : TdSt) : TdSt := match a.outer with
    | g :: gs =>
      -- `pre` only from a group that reports to the level; `any` from
      -- every group, so that a compound statement inside a statement
      -- expression keeps its evidence for the expression (Codex round 7
      -- on PR #848).
      let r := f.prop && f.any
      { a with top := { g with pre := g.pre || r, any := g.any || f.any }, outer := gs, lvl := a.lvl - 1 }
    | [] => a
  -- The innermost declaration being read is marked (`mark`) or gets a name.
  let mark (a : TdSt) : TdSt := match a.tds with
    | (l, ns, _, blk) :: r => { a with tds := (l, ns, true, blk) :: r }
    | [] => a
  let name (a : TdSt) (n : String) : TdSt := match a.tds with
    | (l, ns, b, blk) :: r => { a with tds := (l, n :: ns, b || a.bool.contains n, blk) :: r }
    | [] => a
  let lvl := a.lvl
  let a' : TdSt := match t.kind with
  | .kw .typedef => { a with tds := (lvl, [], f.pre, a.depth > 0) :: a.tds, top := { f with pre := false, tag := 0 } }
  | .punct .semi =>
    match a.tds with
    | (l, ns, b, blk) :: r =>
      if l == lvl then
        let a := { a with bool := if b then ns.foldl (·.insert ·) a.bool else a.bool,
                          block := if blk then ns.foldl (·.insert ·) a.block else a.block,
                          top := { f with pre := false, tag := 0 } }
        -- Its marks count for the declaration enclosing it.
        match r with
        | (pl, pn, pb, pblk) :: r' => { a with tds := (pl, pn, pb || b, pblk) :: r' }
        | [] => { a with tds := [] }
      else { a with top := { f with pre := false, tag := 0 } }
    | [] => { a with top := { f with pre := false, tag := 0 } }
  | .punct .comma =>
    -- The end of a declarator of a declaration already marked: its names
    -- are in scope from here (C17 6.2.1p7), for a `typedef` nested in a
    -- later declarator (`typedef _Bool B, A[sizeof(({ typedef B C; 0;
    -- }))];` marks `C`, Codex round 10 on PR #848). Each name is
    -- published once: the list starts again.
    match a.tds with
    | (l, ns, b, blk) :: r =>
      if l == lvl && b then
        { a with bool := ns.foldl (·.insert ·) a.bool,
                 block := if blk then ns.foldl (·.insert ·) a.block else a.block,
                 tds := (l, [], b, blk) :: r, top := { f with tag := 0 } }
      else { a with top := { f with tag := 0 } }
    | [] => { a with top := { f with tag := 0 } }
  | .punct .lparen | .punct .lbracket =>
    -- A tag is kept only through an attribute's arguments (`struct
    -- __attribute__((packed)) S`): a parenthesised declarator ends it
    -- (`struct S (f)(void) { ... }`, Codex round 5 on PR #848).
    { a with top := { prop := true, paren := true, stmt := false },
             outer := { f with tag := if a.prevAttr then f.tag else 0 } :: a.outer, lvl := lvl + 1 }
  | .punct .lbrace =>
    let d := a.depth + 1
    let a := { a with depth := d, lvl := lvl + 1 }
    if f.tag > 0 then
      { a with top := { prop := true, stmt := false }, outer := { f with tag := 0 } :: a.outer }
    else if f.paren && a.prevL then
      { a with top := { prop := true }, outer := f :: a.outer }
    else if f.paren || !f.stmt then
      { a with top := { prop := true, stmt := false }, outer := f :: a.outer }
    else
      { a with top := { prop := false }, outer := { f with pre := false, tag := 0 } :: a.outer }
  | .punct .rparen | .punct .rbracket => close a
  | .punct .rbrace => close { a with depth := a.depth - 1 }
  | .kw .bool | .kw .typeof | .kw .typeofStd | .kw .typeofUnqual =>
    mark { a with top := { f with pre := true, any := true, tag := 0 } }
  | .kw .struct | .kw .union | .kw .enum => { a with top := { f with tag := 1 } }
  | .kw .attribute => a
  | .ident n =>
    let tag := if f.tag == 1 then 2 else 0
    let a := name a n
    if a.bool.contains n then { a with top := { f with pre := true, any := true, tag } }
    else { a with top := { f with tag } }
  | _ => { a with top := { f with tag := 0 } }
  { a' with prevL := t.kind == .punct .lparen, prevAttr := t.kind == .kw .attribute }

/-- The `typedef` declarations of the unit, in one pass over its tokens:
`bool`, every identifier of a `typedef` declaration (to its `;`) with a
`_Bool` or `typeof` keyword or such a name in it, before its `typedef`
keyword too, in source order (more
than the names of `_Bool`: `typedef _Bool B, *PB;` gives `PB` too, and
a structure's member names, which only refuses more); `block`, every
identifier of a `typedef` declaration at block scope. -/
def typedefScan (toks : Array Token) : TdSt :=
  toks.foldl typedefStep {}

/-- The typedef names of the unit that may name `_Bool` (`typedefScan`). -/
def boolTypedefs (toks : Array Token) : Std.HashSet String :=
  (typedefScan toks).bool

/-- The type is an integer type other than `_Bool` (not an enumerated
or atomic type). -/
def intNotBool : QualType → Bool
  | .mk (.int .bool) _ _ => false
  | .mk (.int _) _ _ => true
  | _ => false

/-- What an integer object's initialiser may name (`IntNames`): `bt`, the
typedef names that may name `_Bool`; `ok`, the enumeration constants of
`p` and its file-scope typedef names of integer types other than
`_Bool` or an enumerated type, less every name the unit also declares as anything but an
enumeration constant or such a typedef name: as an object or function
(with static storage or linkage: `globals`, `functions` and their shared
names), a parameter or automatic object of a function definition
(`params` and `locals`, by their names as written; a prototype's
parameters are not, their scope ending with the prototype; nor are the
automatic objects of a generic selection's unselected associations or
of `__builtin_constant_p`'s argument, which the frontend keeps only in
the source, as such a unit is a scope hazard: a statement expression,
the only way to declare one there, makes it one), any identifier of a `typedef`
declaration at block scope or of one that may name `_Bool`
(`typedefScan`, from the `typedef` keyword on: member and parameter
names included, not a specifier written before the keyword, though
one there can make it one that may name `_Bool`), or a
file-scope typedef name of any other type, so that no declaration in any scope can make an
admitted name an object or a pointer type where it is used. (A label is
in a name space of its own and is not excluded: a label's address,
unary `&&`, is refused by `ordStep`.) `tn` is the typedef names of
`ok`. A unit with a scope hazard (`scopeHazard`) does not get these
names: `boolInitPtrs` scans its initialisers with none (`strict`). -/
def intNames (p : Program) (td : TdSt) : IntNames :=
  let other : Std.HashSet String := Id.run do
    -- A typedef name of another type, or one that may name `_Bool`, at
    -- file scope (Claude stand-in for Codex round 2 on PR #795: an
    -- enumerator of the same name in a block made a pointer typedef's
    -- name admitted at file scope).
    let mut o := td.block.union td.bool
    for (n, t) in p.typedefs do
      if !intNotBool t then o := o.insert n
    for g in p.globals do o := o.insert g.name
    for g in p.sharedGlobals do o := o.insert g.name
    for f in p.functions ++ p.sharedFunctions do
      o := o.insert f.name
      if let some b := f.body then
        for q in b.params do o := o.insert q.var.source
        for l in b.locals do o := o.insert l.source
    return o
  let ok : Std.HashSet String := Id.run do
    let mut s : Std.HashSet String := {}
    for e in p.enums do
      for (n, _) in e.enumerators do
        -- Not a builtin's spelling, which the frontend dispatches before
        -- ordinary lookup (`__builtin_memcpy(...)`: Codex round 7 on PR
        -- #795; reserved, C17 7.1.3).
        if !other.contains n && !n.startsWith "__builtin" then s := s.insert n
    for (n, t) in p.typedefs do
      if intNotBool t && !other.contains n then s := s.insert n
    return s
  let tn : Std.HashSet String :=
    p.typedefs.foldl (init := {}) fun a (n, _) => if ok.contains n then a.insert n else a
  { bt := td.bool, ok, tn }

/-- The state of `hazardStep`: `d`, the nesting depth in parentheses
and brackets (not braces); `gd`, the depth inside the outermost generic
selection or `__builtin_constant_p` (0 outside); `garm`, set after one's
keyword until its `(`; `tag`, the depth of a pending `struct`, `union` or
`enum` keyword whose body may follow; `attr`, the depth at an attribute
(`__attribute__`, `[[`) or `_Alignas`, with the depth inside it up to
which an identifier is the attribute's own name (2 for
`__attribute__((name(...)))` and `[[name(...)]]`, 0 for `_Alignas`); `argId`, set when an
attribute or `_Alignas` argument has named an identifier since the
last `;`, `{` or `}` outside parentheses and brackets; `prevL` and
`prevParen`, the previous token was `[` or `(`; `hz`, the
hazard found. -/
structure HzSt where
  d : Nat := 0
  gd : Nat := 0
  garm : Bool := false
  tag : Option Nat := none
  attr : Option (Nat × Nat) := none
  argId : Bool := false
  prevL : Bool := false
  prevParen : Bool := false
  hz : Bool := false

/-- The step of `scopeHazard` at token `t`. -/
def hazardStep (a : HzSt) (t : Token) : HzSt :=
  let k := t.kind
  let pb := k == .punct .lparen || k == .punct .lbracket
  let pc := k == .punct .rparen || k == .punct .rbracket
  let d' := if pb then a.d + 1 else if pc then a.d - 1 else a.d
  -- A generic selection's or `__builtin_constant_p`'s parenthesised
  -- group, and a tag keyword inside one.
  let (gd, garm) :=
    if a.gd > 0 then (if opens k then a.gd + 1 else if closes k then a.gd - 1 else a.gd, false)
    else if a.garm && k == .punct .lparen then (1, false)
    -- `(__builtin_constant_p)(...)`: the frontend takes the parenthesised
    -- designator as the builtin (Codex round 7 on PR #795).
    else if a.garm && k == .punct .rparen then (0, true)
    else match k with
      | .kw .generic => (0, true)
      | .ident "__builtin_constant_p" => (0, true)
      | _ => (0, false)
  let tagKwHere := match k with
    | .kw .struct | .kw .union | .kw .enum => true
    | _ => false
  -- A tag body: a `{` after a pending tag keyword.
  let body := k == .punct .lbrace && a.tag.isSome
  -- A statement expression inside one: its declarations are rolled back
  -- too, though they end with its block (Codex round 7 on PR #795: so no
  -- automatic object of an unselected association can go unexcluded).
  let stmtExpr := k == .punct .lbrace && a.prevParen && a.gd > 0
  let hz := a.hz || (tagKwHere && a.gd > 0) || (body && (a.d > 0 || a.argId)) || stmtExpr
  -- The pending tag keyword ends at a `;`, `,`, `=`, `*` or brace at its
  -- own depth (not one inside an attribute's parentheses between the
  -- keyword and the body, `enum __attribute__((packed, unused)) {`:
  -- Codex round 6 on PR #795), or at a `)` or `]` closing below it.
  -- A tag keyword nested inside a pending tag's attribute keeps the
  -- outer one pending (`struct __attribute__((aligned(sizeof(struct Q))))
  -- S {`: Codex round 7 on PR #795).
  let tag := if tagKwHere then (match a.tag with | some td => if a.d > td then some td else some a.d | none => some a.d)
    else match a.tag with
      | none => none
      | some td =>
        match k with
        | .punct .semi | .punct .comma | .punct .assign | .punct .star
        | .punct .lbrace | .punct .rbrace => if a.d == td then none else some td
        | .punct .rparen | .punct .rbracket => if a.d ≤ td then none else some td
        | _ => some td
  -- Attributes and `_Alignas`.
  let startAttr : Option (Nat × Nat) := match k with
    | .kw .attribute => some (a.d, 2)
    | .kw .alignas => some (a.d, 0)
    | .punct .lbracket => if a.prevL then some (a.d - 1, 2) else none
    | _ => none
  let inArg := match a.attr with
    | some (ad, nm) => (k matches .ident _) && a.d > ad + nm
    | none => false
  let attr := match a.attr with
    | some (ad, nm) => if pc && d' ≤ ad then none else some (ad, nm)
    | none => startAttr
  -- The dependency lasts to the end of the declaration's specifiers: a
  -- `;`, or a brace outside parentheses and brackets (not a compound
  -- literal's in a later `_Alignas`: Codex round 6 on PR #795).
  let argId := if a.d == 0 && (k == .punct .semi || k == .punct .lbrace || k == .punct .rbrace) then false
    else a.argId || inArg
  { d := d', gd, garm, tag, attr, argId, prevL := k == .punct .lbracket,
    prevParen := k == .punct .lparen, hz }

/-- The unit has a scope hazard: a construct whose declarations the
pinned frontend loses, reorders or binds out of source order, so that
an identifier, tag or member named after it can take a value or layout
other than C17's (C17 6.2.1p4 and p7; Codex rounds 4 and 5 on PR #795):

* a tag body (`struct`, `union` or `enum` with `{`) inside parentheses
  or brackets: in a `sizeof` or alignof operand, cast, compound literal,
  `typeof`, generic selection, `__builtin_constant_p` argument, array
  bound or prototype. The frontend rolls back the declarations of a
  generic selection's unselected associations and of
  `__builtin_constant_p`'s argument, elaborates association types
  before the selected expression (issue #837), an array's bounds right
  to left, an array's initialiser for its length before the
  initialiser's own declarations, and a GNU compound literal's
  `__typeof__` type name only provisionally;
* a `struct`, `union` or `enum` keyword, or a statement expression,
  inside a generic selection or `__builtin_constant_p` (including a
  parenthesised `(__builtin_constant_p)(...)`): a tag or automatic
  object declared there is rolled back too;
* a tag body after an attribute (`__attribute__`, `[[...]]`) or
  `_Alignas` argument naming an identifier in the same declaration: the
  frontend resolves a GNU attribute's arguments after the body
  (`aligned(N)` before `enum { N = 16 }`); it takes `_Alignas` in
  source order, and `_Alignas` is included only conservatively;
* an enumeration whose constants have the enumerated type (a GNU value
  outside `int`), whose constants the frontend types so even when GCC
  gives `int`.

In such a unit an integer object's static initialiser names no
identifier at all and no `__builtin_offsetof` (`IntNames.strict`),
in the operands of `sizeof` and alignof too, whose value can depend on
a misbound declaration (`sizeof(int[N])`): more than before RC-1, which
skipped those operands. One pass over the tokens. -/
def scopeHazard (toks : Array Token) (p : Program) : Bool :=
  (toks.foldl hazardStep {}).hz || p.enums.any (·.constantsHaveEnumType)

/-- The first token of a structure or union object's initialiser that
may convert to `_Bool`: a `_Bool` or `typeof` keyword, or an identifier
whose spelling is in `bt` (`boolTypedefs`: typedef names and the names
those declarations mention, an object's `plain` in `typedef
__typeof__(plain) T;` included), anywhere, the
operands of `sizeof` included (refusing more): a spelling check. The
slice excludes `_Bool` members (`Slice.memberOk`), but this scan runs
before the slice: `compInitBad` scans such a member's surviving
initialiser with the `_Bool` allowlist (`{ "x" }` refused at the
string, C17 6.7.9p11 and 6.3.1.2p1). The pass is
lexical: it refuses these spellings wherever they are, a cast to
`_Bool` inside a member's expression (`{ (_Bool)1 }`, whose result
initialisation then converts to `int`) included; a conversion to `_Bool` that
names no type (a call's argument to a `_Bool` parameter, C17
6.5.2.2p7) is left to the integer scan in the elements that get one
(`compInitBad`: it refuses the call, but in an operand that scan skips,
a `sizeof` or alignof one in a unit without a scope hazard, `{ sizeof
call(&obj) }`, unevaluated, 6.5.3.4p2), and in the others (a pointer
member's, one no typed scalar survives from in an aggregate holding a
non-integer) to
c17-848-1 (and c17-87 for erased pointer arithmetic). -/
def compKwBad (bt : Std.HashSet String) (ts : List Token) : Option SrcPos :=
  (ts.find? fun t => match t.kind with
    | .kw .bool | .kw .typeof | .kw .typeofStd | .kw .typeofUnqual => true
    | .ident n => bt.contains n
    | _ => false).map (·.pos)

/-- The index after the `]` closing the designator `[` before index `i`
of `toks`, at bracket depth `d` (1 just after the `[`); at an `eof`
token, or at the end of `toks`, that index instead, with no `]` seen. The
caller's tokens are the parsed unit's, so brackets are balanced (C17
6.7.9's grammar) and the exhausted case does not arise there. -/
def skipBracket (toks : Array Token) (i d : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if k == .punct .rbracket then (if d ≤ 1 then i + 1 else skipBracket toks (i + 1) (d - 1))
    else if k == .punct .lbracket then skipBracket toks (i + 1) (d + 1)
    else if k == .eof then i
    else skipBracket toks (i + 1) d
  else i
termination_by toks.size - i

/-- The elements of the brace-enclosed initialiser list whose `{` is
before index `i` of `toks` (`lvl` lists open, `st` at the start of an
element), onto `acc`, in source order: each element that is an
expression, as the range `[a, b)` of its tokens (`false`), and the
expression inside each array designator's brackets (`[k]`, `[k ... l]`;
`true`), the rest of the designators (`.m` and the `=`) left out,
nested lists entered. `none` if the tokens do not have that shape as
far as this pass checks (the scan then refuses); it does not validate
the grammar (a `.` skips the token after it, whatever that is): the
caller's tokens are the parsed unit's, which the frontend accepted as
initialisers in the active dialect (C17 6.7.9, and GNU ranges `[k ...
l]` in a GNU one). One pass over the list. -/
def leafRanges (toks : Array Token) (i lvl : Nat) (st : Bool) (acc : Array (Nat × Nat × Bool)) :
    Option (Array (Nat × Nat × Bool)) :=
  if lvl == 0 then some acc else
  if h : i < toks.size then
    let k := toks[i].kind
    if st then
      if k == .punct .lbrace then leafRanges toks (i + 1) (lvl + 1) true acc
      else if k == .punct .rbrace then leafRanges toks (i + 1) (lvl - 1) false acc
      else if k == .punct .dot then leafRanges toks (i + 2) lvl true acc
      else if k == .punct .lbracket then
        let j := skipBracket toks (i + 1) 1
        if j ≤ i + 1 then none else leafRanges toks j lvl true (acc.push (i + 1, j - 1, true))
      else if k == .punct .assign then leafRanges toks (i + 1) lvl true acc
      else if k == .eof then none
      else
        let j := initEnd toks i 0 0
        if j ≤ i then none else leafRanges toks j lvl false (acc.push (i, j, false))
    else if k == .punct .comma then leafRanges toks (i + 1) lvl true acc
    else if k == .punct .rbrace then leafRanges toks (i + 1) (lvl - 1) false acc
    else none
  else none
termination_by toks.size - i

/-- The type of an integer member: an integer or enumerated type
(`_Bool` included), atomic or not. -/
def intLeafTy : CType → Bool
  | .int _ | .enum _ => true
  | .atomic b _ _ => intLeafTy b
  | _ => false

/-- The type holds a leaf of a type `intLeafTy` does not admit (a
pointer, a floating type, ...), given `s`, the composites known to: the
walk follows arrays (by their element) and unwrapped composites (by
`s`), and classifies every other constructor with `intLeafTy` (so an
`_Atomic(struct I)` member is a non-integer leaf, whatever `I` holds;
the slice refuses atomic aggregates). A structure whose members are
structures of integers holds none. -/
def holdsNonInt (s : Std.HashSet Nat) : CType → Bool
  | .array (.mk t _ _) _ => holdsNonInt s t
  | .composite id => s.contains id
  | t => !intLeafTy t

/-- The element type at the end of the type's array levels (Codex round
5 on PR #848: an `int a[1]` member is an integer one). -/
def elemTy : CType → CType
  | .array (.mk t _ _) _ => elemTy t
  | t => t

/-- The composite a member of this type holds by value (through arrays). -/
def directComp : CType → Option Nat
  | .array (.mk t _ _) _ => directComp t
  | .composite id => some id
  | _ => none

/-- The composites of `comps` (by index, their `CompositeId`) holding, at
any depth, a leaf of a type other than an integer type (`holdsNonInt`'s
walk: through arrays and unwrapped composites, every other constructor
classified by `intLeafTy`): a worklist from the composites with such a member of
their own, up the members' containment edges (Codex round 3 on PR #848:
not a fixpoint of whole sweeps, which was quadratic). Each member pushes
at most one entry, so the loop's `members + 1` steps empty the list: a
bound on the steps needed, not a cut-off. The work is linear in the
unit's composites (each is visited, empty and incomplete ones too), its
members and the array dimensions of their types (`directComp`
walks each member's type's array levels; a typedef of `d` dimensions
used by `m` members costs `m * d`, Codex round 4 on PR #848). -/
def nonIntComps (comps : Array Composite) : Std.HashSet Nat := Id.run do
  let mut parents : Std.HashMap Nat (List Nat) := {}
  let mut work : List Nat := []
  let mut n := 0
  let mut i := 0
  for c in comps do
    for m in c.members do
      n := n + 1
      match directComp m.type.ty with
      | some d => parents := parents.insert d (i :: parents.getD d [])
      | none => if !intLeafTy (elemTy m.type.ty) then work := i :: work
    i := i + 1
  let mut s : Std.HashSet Nat := {}
  for _ in [0:n + 1] do
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if !s.contains c then
        s := s.insert c
        work := parents.getD c [] ++ work
  return s

/-- The scalars of the typed initialiser that the source wrote, consed
onto `acc` in reverse layout order (layout, not source, order: for
`.y = 2, .x = 1` with `x` laid out first, `scalarsOnto si []` is `y, x`
and `scalars` `x, y`), with their types: every `.scalar` but a string literal's code units,
which the frontend makes constants at no source position (`.a = "ab",
.a[2] = 'x'` keeps `"ab"`'s at line 0). The fold leaves an integer
member a constant (`intConst`) or an expression it kept (a pointer
converted to an integer, `(unsigned long)&x`, stays a `pointerToInt`),
so the operations that produced a constant are in the source tokens
only. Its walk is linear in the expanded typed initialiser, not the
source (a GNU range `[0 ... 999]` gives each element's; `.a[4095] = 1`
for an `int a[4096]` member visits the whole array), and its result
holds only the scalars the source wrote (one there). -/
def scalarsOnto : StaticInit → List Ast.Expr → List Ast.Expr
  | .scalar e, acc => match e with
    | .mk (.intConst _) _ _ loc => if loc.line == 0 then acc else e :: acc
    | _ => e :: acc
  | .array es, acc | .struct es, acc => es.attach.foldl (fun acc ⟨x, _⟩ => scalarsOnto x acc) acc
  | .union _ v, acc => scalarsOnto v acc
  | _, acc => acc

/-- `scalarsOnto`'s scalars in layout order: one accumulator threaded
through the walk, so the work is linear in the typed initialiser's size
(Codex round 3 on PR #848: flattening each level's lists again was
not). -/
def scalars (si : StaticInit) : List Ast.Expr := (scalarsOnto si []).reverse

/-- For each opening bracket of `ts` (parenthesis, bracket or brace),
the index of the closing one (any kind) that pops it from a stack, in
one pass (an unclosed one has none; a mismatched pair, `(]`, is paired:
`ts` is a parsed element's tokens, balanced). -/
def bracketMatch (ts : Array Token) : Std.HashMap Nat Nat :=
  (ts.foldl (init := (({} : Std.HashMap Nat Nat), ([] : List Nat), (0 : Nat))) fun (m, st, i) t =>
    if opens t.kind then (m, i :: st, i + 1)
    else if closes t.kind then match st with
      | o :: st' => (m.insert o i, st', i + 1)
      | [] => (m, st, i + 1)
    else (m, st, i + 1)).1

/-- The element `ts` is a compound literal, `(struct T){7}` or
`(T){7}`, in parentheses or not and after `__extension__` or not: the
literal's own `(`, refused whatever the member's type. The frontend
takes two paths: in its GNU dialects `compoundAsList?` expands a
literal as the list initialising the member, a GNU extension, when the
type name as written is compatible with the member's type, or, for a
type name of an array of unknown bound and an array member, when their
element types are compatible with the qualifiers dropped (`a.ty` and
`b.ty`: `(const int[]){7}` for an `int a[2]` member expands, though C17
6.7.3p10 and 6.7.6.2p6 make the qualified element types incompatible,
and GCC rejects it), compared before the literal's bound is completed (so `.a =
(int[]){7}` for an `int a[2]` member expands, though the literal's
completed `int[1]` is not compatible, C17 6.5.2.5p6 and 6.7.6.2p6, and
GCC rejects it); a structure, union, array or scalar member; in
parentheses or not, which it unwraps (`((struct T){7})`);
otherwise (another type, a C17 dialect, or after `__extension__`, which
`elabRaw` peels) it elaborates the literal as an expression, an ISO C17
compound literal, whose object has static storage at file scope and
automatic storage in a block (6.5.2.5p5): a file-scope one is constant
only as an address (6.6p9), by array-to-pointer conversion, `{
(__extension__ (int *[1]){0}) }` (6.3.2.1p3); its object's value is not
a constant (`{ (int){7} }` in C17 mode, `init.not-constant`, given
before this scan runs), nor is a block-scope one's, automatic, in a
static object's initialiser, overridden or not: C17 6.7.9p4's
constraint covers every initialiser of a static object, though 6.7.9p19
lets an overridden one go unevaluated. The pinned frontend checks
constancy only on the elements that survive, so it accepts a wholly
overridden one with no diagnostic (`static struct { int x; } s = { .x
= (int){7}, .x = 1 };` in a function, which GCC's `-pedantic-errors`
diagnoses), and no object of the literal's reaches the object scan
(Codex rounds 13 and 14 on PR #848). This lexical check refuses each whole-element literal that
elaborates, whatever its storage, an overridden one included
(Codex rounds 7 and 8 on PR #848) (Codex round 3 on PR #848: a pointer first in it hid
an integer member). The literal must be the whole element, its list's
`}` its last token: one inside another expression (`(int *[1]){0}[0]`,
a `sizeof` operand) is left to the element's scan (Codex round 4), but
a literal the frontend makes a static object of (`&(struct S){1}`) is
refused by that object's own scan at its `(` when the object's type,
through arrays, is the frontend's `.int` or a structure or union (an
enumerated one's is the slice's), but one whose typed initialiser is
`.zero` (`zeroInit`: an empty one, `(struct S){}`, or GNU `(int){{}}`;
issue #903). -/
def compLitPos (ts : List Token) : Option SrcPos :=
  let a := ts.toArray
  let m := bracketMatch a
  let isL (i : Nat) := (a[i]?.map (·.kind)) == some (.punct .lparen)
  let isExt (i : Nat) := (a[i]?.map (·.kind)) == some (.kw .extension)
  -- Strip the parentheses around the whole element, and GNU
  -- `__extension__` prefixes (Codex round 7 on PR #848), which
  -- elaboration looks through.
  let (lo, hi) := (List.range a.size).foldl (init := ((0 : Nat), a.size - 1)) fun (lo, hi) _ =>
    if lo < hi && isExt lo then (lo + 1, hi)
    else if lo < hi && isL lo && m[lo]? == some hi then (lo + 1, hi - 1) else (lo, hi)
  if !isL lo then none else
  match m[lo]? with
  | some k =>
    if (a[k + 1]?.map (·.kind)) == some (.punct .lbrace) && m[k + 1]? == some hi then
      a[lo]?.map (·.pos)
    else none
  | none => none

/-- The tokens are a string literal (adjacent ones concatenated), in
parentheses or not (`{ ("abc") }`, GNU for the parentheses): a spelling
rule, motivated by character and wide arrays' initialisers, which no
scalar marks (C17 6.7.9p14 and p15; `L"x"` for an `int w[2]` member on
x86-64, where the pinned frontend's wide code-unit type is `int`; it is
`unsigned int` on AArch64). It says nothing of the member, so `compInitBad` uses it only for an element
no typed scalar is placed in (`ty[a]? = none`), and skips any such
whole string token sequence, an overridden scalar's included (`.b =
"x", .b = 1`, whose `_Bool` member the slice refuses); a string the
typed initialiser places as a scalar (a `_Bool` member's `"x"`,
converted from the array's address, 6.3.2.1p3 and 6.3.1.2p1) gets its
member's scan. -/
def strElem (ts : List Token) : Bool :=
  let n := (ts.takeWhile (·.kind == .punct .lparen)).length
  let body := (ts.drop n).take (ts.length - 2 * n)
  ts.length > 2 * n && !body.isEmpty && body.all (·.kind matches .str _) &&
    (ts.drop (ts.length - n)).all (·.kind == .punct .rparen)

/-- The brace pairs, from `k` on, that enclose exactly the element
`[a, b)` of `toks` and nothing else but an optional trailing comma (a
`{` at `a - 1 - m`, and after the element and the pairs inside, `}` or
`, }`), inside the aggregate's own outer brace at `j` (which is not
counted): their number and the index just past the outermost one's
`}` (from `z`, the end so far). They are the braces a `_Bool` member's
scan keeps, so that its allowlist sees the scalar's braces (`{ {{1}} }`
and `{ {{1,}} }` as `_Bool b = {{1}};`, C17 6.7.9p11; Codex rounds 17
and 18 on PR #848). Lexical: in a nested aggregate (`{ { {1} } }` for a
member of a member) the inner aggregate's braces count too, refusing
more; an empty list (`{ {{}} }`, GNU) has no element and no scalar, and
a pair round an element of a `_Bool` array member that has siblings
(`{ {{1}, {0}} }`) encloses more than the element, so neither is
counted here: the slice refuses every `_Bool` member (`slice.type`,
`Slice.memberOk`). At most one step per counted pair. -/
def scalarBraces (toks : Array Token) (j a b : Nat) (k : Nat := 0) (z : Nat := b) : Nat × Nat :=
  if h : k < a then
    if j < a - 1 - k && (toks[a - 1 - k]?.map (·.kind)) == some (.punct .lbrace) then
      if (toks[z]?.map (·.kind)) == some (.punct .rbrace) then
        scalarBraces toks j a b (k + 1) (z + 1)
      else if (toks[z]?.map (·.kind)) == some (.punct .comma)
          && (toks[z + 1]?.map (·.kind)) == some (.punct .rbrace) then
        scalarBraces toks j a b (k + 1) (z + 2)
      else (k, z)
    else (k, z)
  else (k, z)
termination_by a - k

/-- The first token of the initialiser of a structure or union object (or
an array of them), the tokens `[j, e)` of `toks` (`j` its first token,
the `{` of a brace-enclosed list, or a non-list initialiser's first,
such as the outer `(` of `((struct S){7})`; `e` the `;` or `,` after it),
that fails its check, the earliest in source order of:

* `compKwBad` over all of it (pointer members included);
* for each element of the list (`leafRanges`), the integer object's
  scan (`intInitBad`, with `c`, strict in a unit with a scope hazard,
  `scopeHazard`; `boolInitBad` for a `_Bool` member, over the element
  with the brace pairs `scalarBraces` finds round it, so that its
  allowlist's one outer pair applies to them) unless the scalar
  the typed initialiser `si` places in it (`scalars`, by the position
  the frontend gives it, `idx`) is not of an integer type: a pointer
  member is not scanned, as a pointer object's initialiser is not
  (issue #807). An element no typed scalar is placed in that is a
  string literal, parenthesised or not (`strElem`, a spelling rule
  motivated by character and wide arrays, C17 6.7.9p14 and p15), is not
  scanned; one
  the typed initialiser places as a scalar (a `_Bool` member's `"x"`)
  gets its member's scan. Any other element no scalar is placed in
  (one later initialisers overrode wholly, designated or positional,
  C17 6.7.9p17 to p19: `{ .p = &x, .a = 1, 0 }` overrides `.p`; or a
  compound literal expanded to `.zero`, which `compLitPos` refuses
  anyway) is scanned as an integer's when
  the object's type holds only integers (`ni` false), and not scanned
  otherwise: its member is not known, and may be a pointer (`.buf =
  buf0, .buf = buf1`, Claude stand-in for Codex round 2 on PR #848), so
  an overridden integer member of such an object goes unscanned
  (docs/C-SEMANTICS.md, c17-848-1);
* each element that is a compound literal, GNU (expanded as the list
  initialising the member by `compLitPos`'s compatibility rule) or ISO C17 (at file scope a static
  object whose address the element is, `{ (int *[1]){0} }` for an `int
  **` member, 6.5.2.5p5 and 6.6p9; in a block an automatic one, as an
  overridden element), as the whole element, whatever its storage: its `(` (`compLitPos`, Codex rounds
  3 and 9 on PR #848), whatever the member;
* the expression inside each array designator's brackets (both ends of
  a GNU range) in the lists `leafRanges` walks (not in a compound
  literal's list inside an element's expression, which is that
  expression's), with the integer scan whatever the member's type;
* the earliest in source order of the integer scalars whose position
  falls in no element: its own (a guard: every scalar the source wrote
  is an element's).

An initialiser that is not a list (`struct S s = (struct S){1};`, a
whole compound literal, C17 6.7.9p13, GNU for a static object) fails at
the literal's `(` (`compLitPos`, in parentheses or not), or else at its
first token. -/
def compInitBad (bt : Std.HashSet String) (c : IntNames)
    (idx : Std.HashMap SrcPos Nat) (ni : Bool)
    (toks : Array Token) (j e : Nat) (si : StaticInit) : Option SrcPos :=
  let posIx (p : SrcPos) : Nat := (idx[p]?).getD toks.size
  let earliest (a b : Option SrcPos) : Option SrcPos :=
    match a, b with
    | some x, some y => if posIx y < posIx x then some y else some x
    | some x, none => some x
    | none, y => y
  let kw := compKwBad bt (toks.extract j e).toList
  let first := match toks[j]? with | some t => t.pos | none => default
  -- A whole initialiser that is not a list: a compound literal's `(`
  -- (in parentheses or not), else its first token.
  if (toks[j]?.map (·.kind)) != some (.punct .lbrace) then
    earliest kw (some ((compLitPos (toks.extract j e).toList).getD first)) else
  match leafRanges toks (j + 1) 1 true #[] with
  | none => earliest kw (some first)
  | some rs =>
    let owner : Std.HashMap Nat Nat := rs.foldl (init := {}) fun m (a, b, d) =>
      if d then m else (List.range' a (b - a)).foldl (fun m k => m.insert k a) m
    -- The type of the first scalar placed in each element (a GNU range
    -- places one in many members).
    let sc := scalars si
    let ty : Std.HashMap Nat QualType := sc.foldl (init := {}) fun m x =>
      match x with
      | .mk _ q _ loc => match idx[loc]?.bind (owner[·]?) with
        | some a => m.insertIfNew a q
        | none => m
    let isInt (q : QualType) : Bool := match q with | .mk t _ _ => intLeafTy t
    -- The earliest in source order (Codex round 9 on PR #848: `sc` is in
    -- layout order).
    let lost : Option SrcPos := sc.foldl (init := none) fun acc x => match x with
      | .mk _ q _ loc => if isInt q && (idx[loc]?.bind (owner[·]?)).isNone then earliest acc (some loc) else acc
    let elems : Option SrcPos := rs.findSome? fun (a, b, d) =>
      let ts := (toks.extract a b).toList
      if d then intInitBad c ts else
      let own : Option SrcPos := match ty[a]? with
        | some q => if !isInt q then none else if qHasBool q then
            let (k, z) := scalarBraces toks j a b
            boolInitBad (toks.extract (a - k) z).toList
          else intInitBad c ts
        | none => if ni || strElem ts then none else intInitBad c ts
      earliest (compLitPos ts) own
    earliest (earliest kw elems) lost

/-- The initialiser is a zero initialisation: absent (`none`), or the
frontend's `.zero`, which it gives an object declared without an
initialiser (C17 6.7.9p10; a block-scope `static int x;`) and an
explicit empty one (`(struct S){}`, GNU). -/
def zeroInit : Option GlobalInit → Bool
  | some i => (i.typed matches .zero)
  | none => true

/-- (The bounds below count hash-map operations; each on a `SrcPos`-keyed
map hashes the whole position, presumed file name included: see the
module doc.)
For each object of `p` with static or thread storage duration (C17
6.2.4p3 and p4) holding integers, or
structures or unions (`compInitBad`: the fold of a member's initialiser
is the same `staticScalar`), and with an initialiser, whose initialiser (in `toks`, found from the object's
declarator position) fails its allowlist: the first failing token's
position (the object's own if a non-zero initialiser is not found, or
for a compound literal's object), in source order (the driver reports
the first; bucketed by token index, linear in the unit's tokens plus the
results). The tokens are indexed by position
once, and each object's initialiser span gets a bounded number of
passes (an aggregate's: the keyword check, `leafRanges`, the ownership
entries and the element scans): the check is
linear in the size of the unit plus the sum of the scanned initialiser
spans and of the declarator searches for their `=` (`afterEq`; both
overlapping for nested static objects, see the module doc; a compound
literal's object is neither searched nor scanned) and the size of the typed initialisers of its
structures and unions as the frontend expands them (`scalars`: a GNU
range `[0 ... 999]` gives each element's), plus the array depths of the
objects' types (each object's type is walked, `cHasComp` and
`holdsNonInt`: `m` objects of a `d`-dimensional typedef cost `m * d`,
Codex round 5 on PR #848), plus `nonIntComps`'s cost. -/
def boolInitPtrs (toks : Array Token) (p : Program) : List SrcPos :=
  let idx : Std.HashMap SrcPos Nat :=
    (toks.foldl (init := (({} : Std.HashMap SrcPos Nat), 0)) fun (m, i) t =>
      (m.insertIfNew t.pos i, i + 1)).1
  let td := typedefScan toks
  let bt := td.bool
  let c : IntNames := if scopeHazard toks p then { bt, strict := true } else intNames p td
  -- A compound literal's object: at its `(`, where a declared object's
  -- name is an identifier.
  let litObj (g : GlobalVar) : Bool :=
    ((idx[g.loc]?).bind (toks[·]?) |>.map (·.kind)) == some (.punct .lparen)
  -- Only when some declared aggregate has an initialiser to scan (not an
  -- implicit zero one, Codex round 5 on PR #848, nor a compound
  -- literal's object, which is not scanned, round 8).
  let nic := if p.globals.any (fun g => !zeroInit g.init && cHasComp g.type.ty && !litObj g) then nonIntComps p.composites else {}
  -- In source order of the positions (Codex round 8 on PR #848: in the
  -- objects' order, a compound literal's object, made after the object
  -- whose initialiser holds it, came after a later token of that
  -- initialiser), so the driver reports the first.
  -- By bucketing on the token index (Codex round 9 on PR #848: a
  -- comparison sort cost `r log r` for `r` refusals), linear in the
  -- unit's tokens plus `r`, keeping each bucket's order.
  let posIx (q : SrcPos) : Nat := (idx[q]?).getD toks.size
  let inOrder (rs : List SrcPos) : List SrcPos :=
    let b := rs.foldl (init := Array.replicate (toks.size + 1) ([] : List SrcPos)) fun b q =>
      b.modify (posIx q) (q :: ·)
    b.foldr (fun l acc => l.reverseAux acc) []
  inOrder <| p.globals.toList.filterMap fun g =>
    if g.init.isSome && (cHasInt g.type.ty || cHasComp g.type.ty) then
      match idx[g.loc]? with
      | none => some g.loc
      | some i =>
        -- A string literal's object holds its characters.
        if (toks[i]?.map (·.kind matches .str _)) == some true then none else
        -- A compound literal's object (at its `(`, where a declared
        -- object's name is an identifier): refused at its `(` unless its
        -- typed initialiser is `.zero` (`(struct S){}`, or GNU
        -- `(int){{}}`), not searched for a
        -- declarator's `=`, which would find an unrelated assignment
        -- (`(struct S){ .x=1 }.x = 7`, Codex round 6 on PR #848; issue
        -- #903 for its scan).
        if litObj g then
          if zeroInit g.init then none else some g.loc else
        match afterEq toks (i + 1) 0 with
        | none => if zeroInit g.init then none else some g.loc
        | some j =>
          let e := initEnd toks j 0 0
          if cHasComp g.type.ty then
            compInitBad bt c idx (holdsNonInt nic g.type.ty) toks j e ((g.init.map (·.typed)).getD .zero)
          else if qHasBool g.type then boolInitBad (toks.extract j e).toList
          else intInitBad c (toks.extract j e).toList
    else none

/-- `boolInitPtrs` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it), elaborated as `p`. -/
def boolInitPtrsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  -- With the pragmas the parser lifts out taken out first (as
  -- `Driver.PlacementAttr` does), so that the adjacency rules see the
  -- tokens the parser does (Codex round 4 on PR #795: `*_Pragma("x"))`).
  boolInitPtrs (Syntax.liftPragmas (Syntax.lex d file text).1).1 p

/-! ### Conditionals in floating and pointer static initialisers (#1121)

The pinned frontend takes `(void *)(void *)0`, a null pointer but no null
pointer constant (C17 6.3.2.3p3), for one, so it types a conditional
with it as an operand by the other operand's type rather than as `void *`
(6.5.15p6, issue #1121). In the initialiser of an object with static
storage it folds such a conditional (its arm not selected replaced by a
null pointer) and the pointer arithmetic or comparison around it; in a
floating object's or member's initialiser it then folds the whole
expression to a floating constant (`static double d = (char *)((1 ? a :
(void *)(void *)0) + 1) - (char *)a;` is 4, GCC's 1), which leaves
nothing for the slice to refuse (`Slice.checkStaticInit` refuses the
arithmetic where it is kept), and in a pointer object's or member's it
can fold the arithmetic away as well (`ptrLeaf`). Integer objects and
members already get the scans above, which refuse any such initialiser.

This check refuses, at its first `?`, the initialiser of a floating
object or member (`float`, `double`, `long double`, complex or atomic
ones too) that has both a `?` and a token that may form a pointer value
(`ptrFormTok`: an identifier other than an admitted name of
`IntNames.ok`, an enumeration constant or integer typedef name, a `&`,
or a string literal), and that of a pointer object or member that also
has a token that may spell a pointer to `void` (`voidSpellTok`: the
`void` keyword, a `typeof` keyword in any of its spellings, or a typedef
name of the unit). The frontend's mistaken constant is `(void *)0` under
further identity casts to a pointer to `void`, whose type a source can
spell only so. The tokens are the unit's after preprocessing, as the
frontend lexes them (`floatCondPtrsIn`), as for every scan of this
module, so a `NULL` or another macro that expands to `void` counts. It
is conservative: it refuses correct conditionals (`(1 ? a : (void *)0)`
in a floating initialiser, `static char *s = X ? "a" : NULL;`) too. The
fix in lean-c-frontend (d4fe3bf7) lifts it with pin bump 4 (#1168). -/

/-- A floating leaf: a real or complex floating type, atomic or not. -/
def floatLeaf : CType → Bool
  | .float _ | .complex _ => true
  | .atomic b _ _ => floatLeaf b
  | _ => false

/-- A pointer leaf, atomic or not. A pointer object's or member's
initialiser loses the conditional's arithmetic to the fold as well: a
comparison in a conditional's condition is folded to its value (`static
int *p = ((1 ? a : (void *)(void *)0) + 1 == a + 1) ? a : 0;` is `a`,
GCC's null pointer), and an address sum is rebuilt from its base
(`(int *)((long)a + ((char *)((1 ? a : (void *)(void *)0) + 4) - (char
*)a))` is `a + 4`, GCC's `a + 1`). -/
def ptrLeaf : CType → Bool
  | .atomic b _ _ => ptrLeaf b
  | t => t matches .pointer _

/-- A leaf this check scans: a floating or a pointer one. -/
def condLeaf (t : CType) : Bool := floatLeaf t || ptrLeaf t

/-- The type holds leaves of `leaf`: one, or an array of one. -/
def cHasLeaf (leaf : CType → Bool) : CType → Bool
  | .array (.mk t _ _) _ => cHasLeaf leaf t
  | t => leaf t

/-- The composites of `comps` (by index) holding, at any depth, a leaf
of `leaf`: `nonIntComps`'s worklist, with `leaf` for its leaf test. -/
def leafComps (leaf : CType → Bool) (comps : Array Composite) : Std.HashSet Nat := Id.run do
  let mut parents : Std.HashMap Nat (List Nat) := {}
  let mut work : List Nat := []
  let mut n := 0
  let mut i := 0
  for c in comps do
    for m in c.members do
      n := n + 1
      match directComp m.type.ty with
      | some d => parents := parents.insert d (i :: parents.getD d [])
      | none => if leaf (elemTy m.type.ty) then work := i :: work
    i := i + 1
  let mut s : Std.HashSet Nat := {}
  for _ in [0:n + 1] do
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if !s.contains c then
        s := s.insert c
        work := parents.getD c [] ++ work
  return s

/-- The type holds a leaf of `leaf`, given `s`, the composites that hold
one (`leafComps leaf`). -/
def holdsLeaf (leaf : CType → Bool) (s : Std.HashSet Nat) : CType → Bool
  | .array (.mk t _ _) _ => holdsLeaf leaf s t
  | .composite id => s.contains id
  | t => leaf t

/-- A token that may form a pointer value: an identifier not in `ok`
(`IntNames.ok`: the admitted enumeration constants and integer typedef
names), `&`, or a string literal. Two pointer values form without one,
and the scan relies on the frontend's refusals for them: an integer cast
to a pointer (`(int *)16`), whose arithmetic the fold refuses as not
constant (`StaticInit.ptrAddStep` takes no integer-valued pointer), and
a compound literal's decay (`(double[]){1.0}`), which names its object
once only, so no difference or comparison of two pointers into it can
be written. -/
def ptrFormTok (ok : Std.HashSet String) : TokKind → Bool
  | .ident n => !ok.contains n
  | .punct .amp | .str _ => true
  | _ => false

/-- A token that may spell a pointer to `void` type: the `void`
keyword, a `typeof` keyword (`typeof`, `typeof_unqual`, `__typeof__`,
`__typeof`), or a name in `tds`, the unit's typedef names. -/
def voidSpellTok (tds : Std.HashSet String) : TokKind → Bool
  | .kw .void | .kw .typeof | .kw .typeofStd | .kw .typeofUnqual => true
  | .ident n => tds.contains n
  | _ => false

/-- The first `?` of `ts`, if `ts` also has a token of `ptrFormTok`
and, for a pointer leaf (`ptr`), one of `voidSpellTok`. -/
def condBad (ok tds : Std.HashSet String) (ptr : Bool) (ts : List Token) : Option SrcPos :=
  if ts.any (fun t => ptrFormTok ok t.kind) && (!ptr || ts.any (fun t => voidSpellTok tds t.kind)) then
    (ts.find? (·.kind == .punct .question)).map (·.pos)
  else none

/-- The first `?` of the initialiser `[j, e)` of `toks` of a structure or
union object (or an array of them) that fails `condBad` in an element
(`leafRanges`) whose scalar in the typed initialiser `si` (`scalars`,
placed by position, `idx`) is a floating or a pointer leaf (`condBad`
for the leaf's kind), or, in one no scalar is placed in (its member is
not known), when the object holds a floating leaf (`hf`, the floating
rule) or else a pointer one (`hp`, the pointer rule). A whole
initialiser that is not a list, or one `leafRanges` does not take, is
checked whole, by the floating rule when `hf`. -/
def condAgg (ok tds : Std.HashSet String) (idx : Std.HashMap SrcPos Nat) (hf hp : Bool)
    (toks : Array Token) (j e : Nat) (si : StaticInit) : Option SrcPos :=
  let whole := condBad ok tds (!hf) (toks.extract j e).toList
  if (toks[j]?.map (·.kind)) != some (.punct .lbrace) then whole else
  match leafRanges toks (j + 1) 1 true #[] with
  | none => whole
  | some rs =>
    let owner : Std.HashMap Nat Nat := rs.foldl (init := {}) fun m (a, b, d) =>
      if d then m else (List.range' a (b - a)).foldl (fun m k => m.insert k a) m
    let ty : Std.HashMap Nat QualType := (scalars si).foldl (init := {}) fun m x =>
      match x with
      | .mk _ q _ loc => match idx[loc]?.bind (owner[·]?) with
        | some a => m.insertIfNew a q
        | none => m
    rs.findSome? fun (a, b, d) =>
      if d then none else
      let ts := (toks.extract a b).toList
      match ty[a]? with
      | some (.mk t _ _) =>
        if floatLeaf (elemTy t) then condBad ok tds false ts
        else if ptrLeaf (elemTy t) then condBad ok tds true ts
        else none
      | none => if hf then condBad ok tds false ts else if hp then condBad ok tds true ts else none

/-- The index just past the bracket that closes, at depth `d`, the
scan from index `i` of `toks` (`i` just after the opening bracket, with
`d = 1`), or the end. -/
def closeAfter (toks : Array Token) (i d : Nat) : Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if opens k then closeAfter toks (i + 1) (d + 1)
    else if closes k then (if d ≤ 1 then i + 1 else closeAfter toks (i + 1) (d - 1))
    else if k == .eof then i
    else closeAfter toks (i + 1) d
  else i
termination_by toks.size - i

/-- For each object of `p` with static or thread storage duration holding
a floating or pointer leaf (`condLeaf`: a floating or pointer object, an
array of them, or a structure or union holding one at any depth) and
with an initialiser, the first `?` of its initialiser that fails
`condBad` (`condAgg` for a structure or union), in source order. The
typedef names are the unit's (`p.typedefs`) and those the typedef scan
finds in blocks (`TdSt.block`, `TdSt.bool`). The initialiser is found as
`boolInitPtrs` finds it; a compound literal's object (at its `(`) is
checked over its brace-enclosed list (from the `{` after its type name's
`)`); an object whose initialiser is not found, and is not a zero one,
is refused at its own position. Linear in the unit's tokens, the scanned
spans, the typed initialisers, the composites' members (`leafComps`) and
the array depths of the types. -/
def floatCondPtrs (toks : Array Token) (p : Program) : List SrcPos :=
  let idx : Std.HashMap SrcPos Nat :=
    (toks.foldl (init := (({} : Std.HashMap SrcPos Nat), 0)) fun (m, i) t =>
      (m.insertIfNew t.pos i, i + 1)).1
  let td := typedefScan toks
  let ok : Std.HashSet String := if scopeHazard toks p then {} else (intNames p td).ok
  let tds : Std.HashSet String := p.typedefs.foldl (init := td.block.union td.bool) fun a (n, _) => a.insert n
  let anyComp := p.globals.any (fun g => !zeroInit g.init && cHasComp g.type.ty)
  let fc := if anyComp then leafComps floatLeaf p.composites else {}
  let pc := if anyComp then leafComps ptrLeaf p.composites else {}
  let posIx (q : SrcPos) : Nat := (idx[q]?).getD toks.size
  let inOrder (rs : List SrcPos) : List SrcPos :=
    let b := rs.foldl (init := Array.replicate (toks.size + 1) ([] : List SrcPos)) fun b q =>
      b.modify (posIx q) (q :: ·)
    b.foldr (fun l acc => l.reverseAux acc) []
  let check (g : GlobalVar) (j e : Nat) : Option SrcPos :=
    if cHasComp g.type.ty then
      condAgg ok tds idx (holdsLeaf floatLeaf fc g.type.ty) (holdsLeaf ptrLeaf pc g.type.ty) toks j e
        ((g.init.map (·.typed)).getD .zero)
    else condBad ok tds (!cHasLeaf floatLeaf g.type.ty) (toks.extract j e).toList
  inOrder <| p.globals.toList.filterMap fun g =>
    if zeroInit g.init || !(cHasLeaf condLeaf g.type.ty || holdsLeaf floatLeaf fc g.type.ty
        || holdsLeaf ptrLeaf pc g.type.ty) then none else
    match idx[g.loc]? with
    | none => some g.loc
    | some i =>
      if (toks[i]?.map (·.kind)) == some (.punct .lparen) then
        -- A compound literal's object: its list after the type name.
        let k := closeAfter toks (i + 1) 1
        if (toks[k]?.map (·.kind)) == some (.punct .lbrace) then check g k (closeAfter toks (k + 1) 1)
        else some g.loc
      else match afterEq toks (i + 1) 0 with
        | none => some g.loc
        | some j => check g j (initEnd toks j 0 0)

/-- `floatCondPtrs` of the tokens of the preprocessed `text` of `file`
(as the frontend lexes it, the lifted pragmas taken out, as
`boolInitPtrsIn` does), elaborated as `p`. -/
def floatCondPtrsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  floatCondPtrs (Syntax.liftPragmas (Syntax.lex d file text).1).1 p

end Driver.BoolInit
