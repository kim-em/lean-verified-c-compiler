/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.PlacementAttr
import Driver.NoreturnBuiltins
import LeanCFrontend.Interp.Eval

/-!
# `noreturn` promises GCC ignores

The pinned lean-c-frontend sets `FunctionDecl.noreturn` from the
`_Noreturn`, `[[noreturn]]` and GNU `noreturn` attributes it records on a
function's declarations (not one inside a pointer declarator,
`int *__attribute__((noreturn)) f(void);`, which leaves the flag
clear). GCC (11.5, 14) can ignore such a promise and
compile the function's return:

* with one of the attributes that conflict with it on the function
  (`pure`, `const`, `returns_twice`, `malloc`, `warn_unused_result`,
  `alloc_size`, `alloc_align`: "ignoring attribute 'noreturn' because it
  conflicts with attribute 'pure'"), on the same declaration or another;
  which of the two GCC ignores depends on their order and positions;
* in a type position, where it "does not apply to types"
  (`int (__attribute__((noreturn)) *f(void));`);
* on a name GCC declares as a built-in with such an attribute, with
  nothing in the source to say so (`__attribute__((noreturn)) int
  abs(int);`, `abs` being `const`; `NoreturnBuiltins.names`, probed by
  `scripts/probe-noreturn-builtins.sh`).

The C semantics makes a return from a function with the flag undefined
(`Step.retNoreturnUB`, `Step.extRetNoreturnUB`), so in these cases the
model could be less defined than GCC. The driver refuses them,
conservatively, when it reads C source (the preprocessed unit; a frozen
unit's AST, `Driver.FrozenIntake`, is taken as given), until the
frontend records only the effective promise (lean-c-frontend #379; then
this module and `NoreturnBuiltins` are deleted: temporary until the
frontend pin reaches lean-c-frontend d2e1ee74 (#379)).
`[slice.noreturn-attribute]`.

*Note (2026-12-21 AEDT, PR #978):* the pin now includes d2e1ee7 (since
`a467f1b8`). The frontend clears `FunctionDecl.noreturn` where GCC
ignores the promise, so the units this scan was written for now come
without a promise and are admitted (`nr_ignored` in tests/run.sh). The
deletion of this module and `NoreturnBuiltins` follows #978 as its own
PR.

The scan reads the tokens as `Driver.PlacementAttr` does (after
`Syntax.liftPragmas`), and cuts them into pieces at every `;`, `{` and
`}` at depth zero (`pieces`: outside parentheses and brackets and the
braces of a structure, union or enumeration body; an initialiser's `{`,
after an `=`, does not cut): a declaration, or the part of a
prototype-form definition before its body, is in one piece, which may
hold more. A conflicting attribute (any
spelling, `pure` or `__pure__`, in a GNU group or under `gnu::`; `copy`
too, which can copy one) is refused in a piece that also has a
`noreturn` attribute, a `_Noreturn`, or an identifier that names a
function of the unit with the flag (its declarations with the
conflicting attribute, wherever the promise came from; a member,
argument or other identifier of that name counts too, conservatively,
except one the unit resolves to a parameter or automatic object, below).
A GNU
`noreturn` is refused in a piece that has `typedef`, or a `(` followed
by a `*` (attribute groups and qualifiers between them looked through):
a parenthesised pointer declarator, where the attribute can be in a type
position, or a parameter of pointer-to-function type. A GNU `noreturn`
in the declaration specifiers or after a function's declarator, with no
such `(` `*`, passes this type-position check (the other checks still
apply: `__attribute__((noreturn)) int abs(int);` is refused as a
built-in). One after a `*` (`int
*__attribute__((noreturn)) f(void);`) is dropped by the frontend, which
leaves the function only more defined than GCC's. A function with the
flag whose name is in `NoreturnBuiltins.names` is refused whatever the
promise's spelling (`builtinRefusals`). A function's type can also
carry such an attribute from a typedef name or `__typeof__`
(`typedef int Fn(void) __attribute__((warn_unused_result)); Fn f
__attribute__((noreturn));`, or `__typeof__(realloc) f`), which the
pieces do not show; so an identifier naming a function of the unit with
the flag that is not followed by `(` is refused, wherever it is (a
declaration through a typedef name or `__typeof__`, `__typeof__(f)`
itself, a parenthesised declarator `(f)`, or the name used as a value),
conservatively. An identifier that the elaborated unit resolves to a
parameter or automatic object of a function definition (a parameter or
block-scope object that shadows the function, `void g(int *abort) {
*abort = 1; }`) is not the function, and counts for neither check
(`blockObjectPositions`): it is one whose file and offset
(`SrcPos.offset`, which with the file identifies a token occurrence in
the unit; the columns of the elaborated unit and of the scan's tokens
can differ after a macro expansion) are those of the object's
declarator or of an expression naming the object, the offset not 0
(which a position that is not a token's has too), and no other token of
the same spelling has them. Any other occurrence of the name counts as
before: a parameter of a declaration that is not a definition, a
member, a block-scope `static` or external-linkage declaration, a name in a
declaration's specifiers before the shadowing declarator
(`__typeof__(abort) abort;`), and a use the elaborated unit does not
keep. -/

namespace Driver.NoreturnAttr

open LeanCFrontend LeanCFrontend.Syntax Driver.PlacementAttr

/-- The attributes after which GCC 11.5 ignores a GNU `noreturn` on the
same function (each warns "ignoring attribute 'noreturn' because it
conflicts with attribute ..."), and `copy`, which can copy one of them. -/
def conflicting : List String :=
  ["pure", "const", "returns_twice", "malloc", "warn_unused_result", "alloc_size", "alloc_align", "copy"]

/-- The name of a GNU entry (in a GNU group, or under `gnu::`), without
the `__…__` decoration. -/
def gnuName? (toks : Array Token) (e : PlacementAttr.Entry) : Option String := do
  let n ← toks[e.name]? >>= nameOf?
  if e.std && !(e.ns == some "gnu" || e.ns == some "__gnu__") then none
  return normName n

/-- The name of an entry spelling `noreturn` in any group: GNU, under
`gnu::`, or C23's standard `[[noreturn]]`/`[[_Noreturn]]`. -/
def isNoreturnEntry (toks : Array Token) (e : PlacementAttr.Entry) : Bool :=
  match toks[e.name]? >>= nameOf? with
  | some n =>
    let n := normName n
    (n == "noreturn" || n == "_Noreturn") &&
      (!e.std || e.ns.isNone || e.ns == some "gnu" || e.ns == some "__gnu__")
  | none => false

/-- The index after the attribute groups and qualifiers from `j`. -/
def skipQuals (toks : Array Token) (j : Nat) : Nat :=
  if h : j < toks.size then
    match toks[j].kind with
    | .kw .const | .kw .volatile | .kw .restrict | .kw .atomic => skipQuals toks (j + 1)
    | .kw .attribute =>
      if kindAt toks (j + 1) == .punct .lparen then skipQuals toks (adv j (groupEnd toks (j + 1) 0)) else j
    | .punct .lbracket =>
      if kindAt toks (j + 1) == .punct .lbracket then skipQuals toks (adv j (groupEnd toks j 0)) else j
    | _ => j
  else j
termination_by toks.size - j
decreasing_by
  all_goals first
    | omega
    | (have := adv_gt j (groupEnd toks (j + 1) 0); omega)
    | (have := adv_gt j (groupEnd toks j 0); omega)

/-- The `{` of `toks` that open a structure, union or enumeration body
(after `struct`, `union` or `enum`, an optional tag, and attribute groups
and qualifiers looked through): braces inside a declaration, which do
not end it. -/
def innerOpens (toks : Array Token) : List Nat :=
  (List.range toks.size).filterMap fun j =>
    match toks[j]!.kind with
    | .kw .struct | .kw .union | .kw .enum =>
      let k := skipQuals toks (j + 1)
      let k := match kindAt toks k with
        | .ident _ => skipQuals toks (k + 1)
        | _ => k
      if kindAt toks k == .punct .lbrace then some k else none
    | _ => none

/-- The state of the cut of `pieces`: the depth of `(` and `[`, the depth
of the braces that do not cut, whether the piece has had an `=` at depth
zero (an initialiser follows), and the cuts so far, last first. -/
structure CutState where
  parens : Nat := 0
  braces : Nat := 0
  eq : Bool := false
  cuts : List Nat := []

/-- One token of the cut of `pieces`. -/
def cutStep (opens : List Nat) (st : CutState) (i : Nat) (k : TokKind) : CutState :=
  let top := st.parens == 0 && st.braces == 0
  let cut : CutState := { cuts := i :: st.cuts }
  match k with
  | .punct .lparen | .punct .lbracket => { st with parens := st.parens + 1 }
  | .punct .rparen | .punct .rbracket => { st with parens := st.parens - 1 }
  | .punct .lbrace =>
    if top && !st.eq && !opens.contains i then cut else { st with braces := st.braces + 1 }
  | .punct .rbrace => if st.braces > 0 then { st with braces := st.braces - 1 } else if st.parens == 0 then cut else st
  | .punct .semi => if top then cut else st
  | .punct .assign => if top then { st with eq := true } else st
  | _ => st

/-- The pieces of `toks`, as half-open index ranges, cut at every `;`
and `}` at depth zero, and at every `{` at depth zero with no `=` at
depth zero before it in the piece (an initialiser's brace, or a compound
literal's in one, `int n = (int){0}, f(void);`, does not cut). Depth
zero is outside parentheses and brackets (a statement expression or a
compound literal in `sizeof`, `__typeof__` or an array bound) and
outside the braces of a structure, union or enumeration body
(`innerOpens`), all of which a declaration can hold
(`__attribute__((pure)) struct S { int x; } *f(void);` is one piece). A
declaration, or the part of a prototype-form definition before its
body, is so in one piece (an old-style definition's parameter
declarations, C17 6.9.1, are cut at their `;`, the first sharing a
piece with the function's header); a piece may hold
more (the header of a `for`, a statement expression's statements),
which can only add refusals. -/
def pieces (toks : Array Token) : List (Nat × Nat) :=
  let opens := innerOpens toks
  let st := (List.range toks.size).foldl (fun st i => cutStep opens st i toks[i]!.kind) ({} : CutState)
  let cuts := st.cuts.reverse
  let starts := 0 :: cuts.map (· + 1)
  (starts.zip (cuts ++ [toks.size])).filter fun (a, b) => a < b

/-- The piece `[a, b)` has a `(` followed by a `*` (attribute groups and
qualifiers between them looked through), or `typedef`. -/
def typePosition (toks : Array Token) (a b : Nat) : Bool :=
  (List.range' a (b - a)).any fun i =>
    match toks[i]!.kind with
    | .punct .lparen => kindAt toks (skipQuals toks (i + 1)) == .punct .star
    | .kw .typedef => true
    | _ => false

/-- The positions, by file and offset (`SrcPos.offset`), of the
identifiers of the names `names` that the functions `fs` resolve to one
of their parameters or automatic objects: the declarator of each such
object (`LocalVar.loc`), and each expression that names one
(`ExprNode.var (.local _)`) in a body. A use the unit does not keep (one
folded away) is not among them. -/
def blockObjectPositions (fs : Array Ast.FunctionDecl) (names : List String) : Std.HashSet (String × Nat) :=
  fs.foldl (init := {}) fun acc fd =>
    match fd.body with
    | none => acc
    | some b =>
      let vs := (b.params.map (·.var) ++ b.locals).filter fun v => names.contains v.source
      if vs.isEmpty then acc else
      let acc := vs.foldl (fun acc v => acc.insert (v.loc.file, v.loc.offset)) acc
      let ids := vs.map (·.name)
      (Interp.exprsOfStmt b.body #[]).foldl (init := acc) fun acc e =>
        match e.node with
        | .var (.local x) => if ids.contains x then acc.insert (e.loc.file, e.loc.offset) else acc
        | _ => acc

/-- The refusals of the tokens `toks`, in token order, given the C names
of the unit's functions with the noreturn flag (`nr`) and the positions
of the identifiers that the unit resolves to a parameter or automatic
object (`blockPos`, `blockObjectPositions`): positions, and the reason.
An identifier of a name in `nr` is taken, for both checks, as a possible
occurrence of the function unless its position (by file and offset) is in
`blockPos`, its offset is not 0, and no other identifier of that name has
it: a conservative classification, not C's name resolution (a parameter of
a declaration that is not a definition, a member, or a resolved object at
offset 0 is still taken). -/
def scan (toks : Array Token) (nr : List String) (blockPos : Std.HashSet (String × Nat) := {}) :
    List (SrcPos × String) :=
  let es := allEntries toks
  -- How many identifiers of a name in `nr` each file and offset has
  -- (needed only when `blockPos` lists any).
  let counts : Std.HashMap (String × String × Nat) Nat := if blockPos.isEmpty then {} else toks.foldl (init := {}) fun m t =>
    match t.kind with
    | .ident n => if nr.contains n then m.insert (n, t.pos.file, t.pos.offset) (m.getD (n, t.pos.file, t.pos.offset) 0 + 1) else m
    | _ => m
  -- The identifier `toks[i]`, spelt `n`, is taken as a possible
  -- occurrence of a function with the flag.
  let names (i : Nat) (n : String) : Bool :=
    nr.contains n && match toks[i]? with
      | some t => !(t.pos.offset != 0 && blockPos.contains (t.pos.file, t.pos.offset) &&
          counts.getD (n, t.pos.file, t.pos.offset) 0 == 1)
      | none => true
  let hits := (pieces toks).flatMap fun (a, b) =>
    let inP (e : PlacementAttr.Entry) : Bool := a ≤ e.name && e.name < b
    let pes := es.filter inP
    let hasNr := pes.any (isNoreturnEntry toks) ||
      (List.range' a (b - a)).any fun i => match toks[i]!.kind with
        | .kw .noreturn => true
        | .ident n => names i n
        | _ => false
    let conf := if !hasNr then [] else pes.filterMap fun e =>
      match gnuName? toks e with
      | some n =>
        if conflicting.contains n then
          some (e.name, s!"the attribute '{n}' in a declaration with a noreturn promise or naming a function with one: a possible conflict (GCC ignores 'noreturn' after a conflicting attribute, or the other attribute after 'noreturn', depending on the order and the declarations, and may compile the function's return), refused conservatively, since lean-c-frontend keeps the promise and lean-cc's semantics would make that return undefined")
        else none
      | none => none
    let ty := if !typePosition toks a b then [] else pes.filterMap fun e =>
      if isNoreturnEntry toks e && (gnuName? toks e).isSome then
        some (e.name, "a GNU 'noreturn' in a declaration with a typedef or a parenthesised pointer declarator, where it can be in a type position: a possible type placement (GCC ignores it there, since it does not apply to types, and may compile the function's return), refused conservatively, since lean-c-frontend may keep the promise (on a function declared so) and lean-cc's semantics would make that return undefined")
      else none
    conf ++ ty
  -- A name of a function with the flag not followed by `(`: its type can
  -- come from a typedef name or `__typeof__` that carries a conflicting
  -- attribute the pieces do not show (`Fn f;`, `__typeof__(f) g;`).
  let bare := (List.range toks.size).filterMap fun i =>
    match toks[i]!.kind with
    | .ident n =>
      if names i n && kindAt toks (i + 1) != .punct .lparen then
        some (i, s!"the function '{n}', which has a noreturn promise, is named here without a following '(': a declaration of it through a typedef name or '__typeof__' can give it an attribute that conflicts with 'noreturn' from a type the scan does not see (GCC ignores 'noreturn' then, and may compile the function's return), and the scan does not tell such a declaration from other uses of the name (a value use, as '&f', cannot add one but is refused too), so it is refused conservatively, since lean-c-frontend keeps the promise and lean-cc's semantics would make that return undefined")
      else none
    | _ => none
  let hits := hits ++ bare
  let hits := hits.filterMap fun (i, why) => toks[i]?.map fun t => (i, t.pos, why)
  (hits.mergeSort fun x y => x.1 ≤ y.1).map fun (_, p, w) => (p, w)

/-- The refusals of the unit's functions with the noreturn flag `fs`
(their C names and positions) whose name GCC declares as a built-in with
an attribute that conflicts with `noreturn` (`NoreturnBuiltins.names`,
probed from GCC 11.5 and 14): GCC ignores the promise there with nothing
in the source to say so (`__attribute__((noreturn)) int abs(int);` is
`const`), and may compile the function's return. Refused whatever the
spelling of the promise (for `_Noreturn` C17 6.7.4p8 makes such a return
undefined anyway, so refusing it is only conservative). -/
def builtinRefusals (fs : List (String × SrcPos)) : List (SrcPos × String) :=
  fs.filterMap fun (n, p) =>
    if NoreturnBuiltins.names.contains n then
      some (p, s!"the function '{n}' has a noreturn promise, and GCC's built-in declaration of '{n}' carries an attribute that conflicts with it (scripts/noreturn-builtins.txt, probed from GCC 11.5 and 14): GCC may ignore the promise and compile the function's return, which lean-c-frontend keeps as a promise, so lean-cc's semantics would make that return undefined")
    else none

/-- The answer the driver gives a feature query `q` in place of the
built-in preprocessor's: 1 for a plain `__has_attribute(a)` (any `__a__`
spelling, unscoped) on an attribute of `conflicting`, which GCC 11.5 and
14 answer 1 in every dialect, where the frontend answers 0 (it ignores
the attribute). So a unit (glibc's `<sys/cdefs.h>` among them) selects
the declarations GCC does, and the scan sees their conflicting
attributes. -/
def queryAnswer? (q : String) : Option Int :=
  match PlacementAttr.queryParts? q with
  | some (op, _, false, n) => if op == "__has_attribute" && conflicting.contains n then some 1 else none
  | _ => none

/-- The attribute that a recorded feature query `q` asks about, when the
driver refuses it: any query on `noreturn` (or `_Noreturn`), whose
answers can differ between the frontend and GCC, by GCC version and
dialect (`__has_attribute(noreturn)`
1, GCC 14 202311; `__has_c_attribute(noreturn)` 202311, GCC 11.5 0), so
a unit could select a promise GCC does not see; and a query on an
attribute of `conflicting` other than a plain `__has_attribute`
(answered by `queryAnswer?`) or a plain `__has_c_attribute` (0 from the
frontend and GCC alike): one under `gnu::` or `__gnu__::`, which GCC
answers by version and dialect, or a `__has_cpp_attribute`. -/
def queryRefused (q : String) : Option String :=
  match PlacementAttr.queryParts? q with
  | some (op, _, isScoped, n) =>
    if n == "noreturn" || n == "_Noreturn" then some n
    else if conflicting.contains n && (isScoped || op == "__has_cpp_attribute") then some n
    else none
  | none => none

/-- `scan` of the preprocessed `text` of `file`, as
`PlacementAttr.placementAttrsIn` lexes it. -/
def noreturnAttrsIn (d : Dialect) (file text : String) (nr : List String)
    (prov? : Option InternalCpp.Provenance := none) (blockPos : Std.HashSet (String × Nat) := {}) :
    List (SrcPos × String) :=
  scan (Syntax.liftPragmas (lexPreprocessed d file text prov?).1).1 nr blockPos

end Driver.NoreturnAttr
