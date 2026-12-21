/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# The dropped hint of `__builtin_expect`

The pinned lean-c-frontend elaborates `__builtin_expect(e, c)` to `e`
converted to `long` and drops the expected value `c` (`Elab/Body.lean`,
the `"__builtin_expect"` arm), where GCC evaluates it: with `long hint;`,
`__builtin_expect(v(), (hint = 1, 1L))` leaves `hint` 0 in the
elaborated program and sets it to 1 under GCC 11 and 14. A side effect of
the hint (a store, a call, a `volatile` read, a variable length array's
size) is lost, so the unit's value can differ from GCC's (issue #358;
the frontend's fix is lean-c-frontend#400).

Until that fix is pinned, the driver refuses every call of
`__builtin_expect` or `__builtin_expect_with_probability` (which the
pinned frontend rejects, `unsupported.builtin`; covered for a later pin)
whose arguments after the first are not each built only from integer and
character constants (and, for the probability, floating constants),
enumeration constants of the program whose name it declares as nothing
else (`enumsOf`: no object, function, parameter or automatic object of a
function definition, and no identifier of a `typedef` declaration at any
depth, as the program records only the file-scope typedef names), the
parentheses, the unary and binary arithmetic (but `/` and `%`), bitwise,
relational, equality and logical operators and `?:`, the integer type
keywords (`char`, `short`, `int`, `long`, `signed`, `unsigned`, `_Bool`,
in a cast or a type name) and `sizeof` and the alignofs: `hintOk`. Such an
argument has no side effect, names no object, divides by nothing and
forms no pointer (a `*` is refused before a `)`, which a pointer type
name needs, and a `&&` before a name, which could be a label's address),
so it is evaluated by no access. Every other argument is refused, also
one that is an integer constant expression (a cast to a typedef name,
`(int64_t)1`; a `sizeof` of an array type, `sizeof(int[2])`; a comma or a
member access in a `sizeof`'s operand; a division, `4 / 2`; `E && F` of
enumeration constants). A `__builtin_expect` token not followed, past
`)`s (`(__builtin_expect)(x, 1)`), by the call's `(` is refused too. The scan covers the preprocessed unit,
system headers included, as a call in a header's definition is compiled
with the unit. It is a temporary refusal, lifted with the frontend's fix.
-/

namespace Driver.ExpectHint

open LeanCFrontend LeanCFrontend.Syntax

/-- The builtins whose arguments after the first the pinned frontend
drops (`__builtin_expect`) or a later pin may drop
(`__builtin_expect_with_probability`, which the pinned frontend
rejects). -/
def hinted (n : String) : Bool :=
  n == "__builtin_expect" || n == "__builtin_expect_with_probability"

/-- The punctuators of an argument `hintOk` admits: the parentheses and
the operators of an integer constant expression but the comma (C17
6.6p3) and the divisions (whose right operand could be 0). -/
def punctOk : Punct → Bool
  | .lparen | .rparen | .plus | .minus | .star | .shl | .shr | .lt | .gt
  | .le | .ge | .eqeq | .ne | .amp | .pipe | .caret | .tilde | .bang | .ampamp | .pipepipe
  | .question | .colon => true
  | _ => false

/-- The keywords of an argument `hintOk` admits: the integer type
keywords and `sizeof` and the alignofs. -/
def kwOk : Keyword → Bool
  | .char | .short | .int | .long | .signed | .unsigned | .bool | .sizeof | .alignof
  | .gnuAlignof => true
  | _ => false

/-- The argument `ts` (its tokens) has only the tokens of the module
docstring: `enums` are the enumeration constants it may name, and `flt`
admits floating constants. -/
def hintOk (enums : Std.HashSet String) (flt : Bool) (ts : Array Token) : Bool := Id.run do
  if ts.isEmpty then return false
  for h : i in [0:ts.size] do
    let ok := match ts[i].kind with
      | .int _ | .char _ => true
      | .float _ => flt
      | .ident n => enums.contains n
      | .kw k => kwOk k
      | .punct .star =>
        -- Not in a pointer type name (`(int *)`, `(int **)`).
        !(ts[i + 1]?.any fun t => t.kind == .punct .rparen)
      | .punct .ampamp =>
        -- Not a label's address (`&&L`).
        !(ts[i + 1]?.any fun t => t.kind matches .ident _)
      | .punct p => punctOk p
      | _ => false
    if !ok then return false
  return true

/-- The index of the token that closes the bracket opened at `i` in
`ts`, or `ts.size`. -/
def closeOf (ts : Array Token) (i : Nat) : Nat := Id.run do
  let mut d : Nat := 0
  for h : j in [i:ts.size] do
    match ts[j].kind with
    | .punct .lparen | .punct .lbracket | .punct .lbrace => d := d + 1
    | .punct .rparen | .punct .rbracket | .punct .rbrace =>
      d := d - 1
      if d == 0 then return j
    | _ => pure ()
  return ts.size

/-- The arguments of the call whose `(` is at `o` and `)` at `c`: the
tokens between the commas at its depth. -/
def argsOf (ts : Array Token) (o c : Nat) : Array (Array Token) := Id.run do
  let mut out : Array (Array Token) := #[]
  let mut cur : Array Token := #[]
  let mut d : Nat := 0
  for h : j in [o + 1:c] do
    let t := ts[j]!
    match t.kind with
    | .punct .comma =>
      if d == 0 then out := out.push cur; cur := #[] else cur := cur.push t
    | .punct .lparen | .punct .lbracket | .punct .lbrace => d := d + 1; cur := cur.push t
    | .punct .rparen | .punct .rbracket | .punct .rbrace => d := d - 1; cur := cur.push t
    | _ => cur := cur.push t
  return out.push cur

/-- The enumeration constants of `p` whose name it declares as nothing
else (an object, a function, a parameter or automatic object of a
function definition, a file-scope typedef name), nor any `typedef`
declaration of `ts` (from the keyword to its `;` outside brackets, at any
depth: `p` records only the file-scope typedef names, and a block's may
hide an enumeration constant), which a name of a hint may be. -/
def enumsOf (ts : Array Token) (p : Ast.Program) : Std.HashSet String := Id.run do
  let mut other : Std.HashSet String := {}
  let mut inTd := false
  let mut d : Nat := 0
  for t in ts do
    match t.kind with
    | .kw .typedef => if !inTd then inTd := true; d := 0
    | .ident n => if inTd then other := other.insert n
    | .punct .semi => if inTd && d == 0 then inTd := false
    | .punct .lparen | .punct .lbracket | .punct .lbrace => if inTd then d := d + 1
    | .punct .rparen | .punct .rbracket | .punct .rbrace => if inTd then d := d - 1
    | _ => pure ()
  for g in p.globals ++ p.sharedGlobals do other := other.insert g.name
  for f in p.functions ++ p.sharedFunctions do
    other := other.insert f.name
    if let some b := f.body then
      for q in b.params do other := other.insert q.var.source
      for l in b.locals do other := other.insert l.source
  for (n, _) in p.typedefs do other := other.insert n
  let mut s : Std.HashSet String := {}
  for e in p.enums do
    for (n, _) in e.enumerators do
      if !other.contains n then s := s.insert n
  return s

/-- The positions of the `__builtin_expect` and
`__builtin_expect_with_probability` tokens of `ts` that the module
docstring refuses, for the program `p`. -/
def refusedHints (ts : Array Token) (p : Ast.Program) : List SrcPos := Id.run do
  let enums := enumsOf ts p
  let mut out : Array SrcPos := #[]
  for h : i in [0:ts.size] do
    if let .ident n := ts[i].kind then
      if hinted n then
        let mut j := i + 1
        while j < ts.size && ts[j]!.kind == .punct .rparen do j := j + 1
        if j ≥ ts.size || ts[j]!.kind != .punct .lparen then out := out.push ts[i].pos; continue
        let args := argsOf ts j (closeOf ts j)
        let bad := (List.range args.size).any fun k =>
          k > 0 && !hintOk enums (k == 2 && n == "__builtin_expect_with_probability") args[k]!
        if bad then out := out.push ts[i].pos
  return out.toList

/-- `refusedHints` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it), elaborated as `p`. -/
def refusedHintsIn (d : Dialect) (file text : String) (p : Ast.Program) : List SrcPos :=
  refusedHints (Syntax.lex d file text).1 p

end Driver.ExpectHint
