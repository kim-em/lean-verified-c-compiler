/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Frontend

/-!
# Placement attributes the frontend drops

GCC has attributes that change where an object (or a function) is
placed in the object file. The pinned lean-c-frontend keeps `section`
and `used` (`Ast.SymbolAttrs`, which the intake refuses on every symbol
that matters, `[slice.attribute]`), but it drops `noinit`, `persistent`
and `retain` with only a warning (`attr.ignored`, its `processAttr`
falls through to "attribute ignored"), at every place they can be
written. GCC 11 and 14 on x86-64, observed:

* `noinit` puts an uninitialised object with static storage in
  `.noinit` (GCC ignores it, with a warning, on an initialised object);
* `persistent` puts an initialised one in `.persistent` (ignored on an
  uninitialised one);
* `retain` puts the object or function in a section of its own
  (`.data.x`, `.bss.x`, `.text.f`) flagged `SHF_GNU_RETAIN`, which
  `--gc-sections` keeps.

`lean-cc` would place such a unit's objects in `.data` or `.bss` and its
functions in `.text`, which is a different layout from GCC's, and it
would give no diagnostic. So the driver refuses every one of these
attributes in the preprocessed unit (`placementAttrs`), system headers
included (glibc and GCC's own headers use none), wherever it is
written: in a GNU `__attribute__((...))` group (any spelling of the
name, `retain` or `__retain__`) or in a C23 `[[...]]` one under the
`gnu` namespace (`[[gnu::noinit]]`, `[[__gnu__::__noinit__]]`). GCC
ignores the attribute in a C23 group without that namespace
(`[[noinit]]`, with a warning) or under another (`[[clang::noinit]]`), and
so does the frontend, so those are not refused. The scan reads only the
attribute names of each group, not its arguments, so an argument that
happens to spell one (`aligned(sizeof (retain))`) is not refused. A group
nested in another's arguments is scanned as well.

This is a restriction, not a semantic rule (docs/C-SEMANTICS.md,
*Restrictions of the supported domain*): `[slice.placement-attribute]`.
-/

namespace Driver.PlacementAttr

open CFrontend CFrontend.Syntax

/-- The attributes refused, by their names without the `__…__`
decoration, with what GCC does with them. -/
def placementAttrs : List (String × String) :=
  [("noinit", "places an uninitialised object in .noinit"),
   ("persistent", "places an initialised object in .persistent"),
   ("retain", "places the object or function in a section of its own, flagged SHF_GNU_RETAIN")]

/-- `__name__` is the same attribute as `name` (the frontend's
`Elab.normAttrName`). -/
def normName (n : String) : String :=
  if n.length > 4 && n.startsWith "__" && n.endsWith "__" then
    String.ofList ((n.toList.drop 2).take (n.length - 4))
  else n

/-- The spelling of an attribute name token: an identifier or a keyword,
as the frontend's parser takes them (`attrName`). -/
def nameOf? (t : Token) : Option String :=
  match t.kind with
  | .ident n => some n
  | .kw k => some k.spelling
  | _ => none

/-- The attribute names of the group whose list starts `ts` (the tokens
after its opening `((` or `[[`), with their tokens and their namespaces
(`ns::name`, C23). `d` is the nesting depth inside the list, `start`
whether the next token at depth 0 begins an entry (after the opening or
a comma). The list ends at the first closing token at depth 0. -/
def entries : List Token → Nat → Bool → List (Token × Option String)
  | [], _, _ => []
  | t :: ts, d, start =>
    match t.kind with
    | .eof => []
    | .punct .lparen | .punct .lbracket | .punct .lbrace => entries ts (d + 1) false
    | .punct .rparen | .punct .rbracket | .punct .rbrace =>
      if d = 0 then [] else entries ts (d - 1) false
    | .punct .comma => entries ts d (d = 0)
    | _ =>
      if d = 0 && start then
        match _h : ts with
        | c :: n :: rest =>
          if c.kind == .punct .coloncolon then
            (n, nameOf? t) :: entries rest d false
          else (t, none) :: entries ts d false
        | _ => (t, none) :: entries ts d false
      else entries ts d false
termination_by ts => ts.length
decreasing_by all_goals simp_all <;> omega

/-- A refused attribute (`placementAttrs`) named by an entry of a group:
GNU (`std = false`), or C23 under the `gnu` namespace. -/
def refused? (std : Bool) (e : Token × Option String) : Option (SrcPos × String × String) := do
  let n ← nameOf? e.1
  if std && !(e.2 == some "gnu" || e.2 == some "__gnu__") then none
  if !std && e.2.isSome then none
  let n := normName n
  let why ← placementAttrs.lookup n
  return (e.1.pos, n, why)

/-- The refused attributes of the tokens `ts`, in order, after those of
`acc` (in reverse): at each `__attribute__ ( (` and each `[ [`, the
entries of the group that opens there. The scan goes on with the next
token, so a group in another's arguments is found too. -/
def scanAux : List Token → List (SrcPos × String × String) → List (SrcPos × String × String)
  | [], acc => acc.reverse
  | t :: ts, acc =>
    let found : List (SrcPos × String × String) := match t.kind, ts with
      | .kw .attribute, a :: b :: rest =>
        if a.kind == .punct .lparen && b.kind == .punct .lparen then
          (entries rest 0 true).filterMap (refused? false)
        else []
      | .punct .lbracket, a :: rest =>
        if a.kind == .punct .lbracket then (entries rest 0 true).filterMap (refused? true) else []
      | _, _ => []
    scanAux ts (found.reverse ++ acc)

/-- The refused placement attributes of the tokens `ts`, with their
positions, names and what GCC does with them. -/
def scan (ts : List Token) : List (SrcPos × String × String) := scanAux ts []

/-- `scan` of the tokens of the preprocessed `text` of `file` (as the
frontend lexes it, `Syntax.parseTextFull`). -/
def placementAttrsIn (d : Dialect) (file text : String) : List (SrcPos × String × String) :=
  scan (Syntax.lex d file text).1.toList

end Driver.PlacementAttr
