/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.PlacementAttr

/-!
# `noreturn` promises GCC ignores

The pinned lean-c-frontend sets `FunctionDecl.noreturn` from every
`_Noreturn`, `[[noreturn]]` and GNU `noreturn` attribute it sees on a
function's declarations. GCC 11.5 ignores a GNU `noreturn` in two cases
and compiles the function's return:

* with one of the attributes that conflict with it on the function,
  on the same declaration or another, written first (`pure`, `const`,
  `returns_twice`, `malloc`, `warn_unused_result`, `alloc_size`,
  `alloc_align`: "ignoring attribute 'noreturn' because it conflicts
  with attribute 'pure'"; written after `noreturn`, GCC ignores the
  other attribute instead);
* in a type position, where it "does not apply to types"
  (`int (__attribute__((noreturn)) *f(void));`).

The C semantics makes a return from a function with the flag undefined
(`Step.retNoreturnUB`, `Step.extRetNoreturnUB`), so in both cases the
model would be less defined than GCC. The driver refuses them,
conservatively, in the preprocessed unit, until the frontend records only
the effective promise (`/var/tmp/frontend-pin-queue.md`; then this module
is deleted). `[slice.noreturn-attribute]`.

The scan reads the tokens as `Driver.PlacementAttr` does (after
`Syntax.liftPragmas`), and cuts them into pieces at every `;`, `{` and
`}`: a declaration, or the part of a definition before its body, is in
one piece. A conflicting attribute (any spelling, `pure` or `__pure__`,
in a GNU group or under `gnu::`; `copy` too, which can copy one) is
refused in a piece that also has a `noreturn` attribute, a `_Noreturn`,
or an identifier that names a function of the unit with the flag (its
declarations with the conflicting attribute, wherever the promise came
from; a parameter or argument of that name counts too, conservatively).
A GNU `noreturn` is refused in a piece that has `typedef`, or a `(`
followed by a `*` (attribute groups and qualifiers between them looked
through): a parenthesised pointer declarator, where the attribute can be
in a type position, or a parameter of pointer-to-function type. A GNU
`noreturn` in the declaration specifiers or after a function's
declarator, with no such `(` `*`, is not refused. One after a `*`
(`int *__attribute__((noreturn)) f(void);`) is dropped by the frontend,
which leaves the function only more defined than GCC's. -/

namespace Driver.NoreturnAttr

open LeanCFrontend LeanCFrontend.Syntax Driver.PlacementAttr

/-- The attributes after which GCC 11.5 ignores a GNU `noreturn` on the
same function (each warns "ignoring attribute 'noreturn' because it
conflicts with attribute ..."), and `copy`, which can copy one of them. -/
def conflicting : List String :=
  ["pure", "const", "returns_twice", "malloc", "warn_unused_result", "alloc_size", "alloc_align", "copy"]

/-- The pieces of `toks`, as half-open index ranges, cut at every `;`,
`{` and `}`. -/
def pieces (toks : Array Token) : List (Nat × Nat) :=
  let cuts := (List.range toks.size).filter fun i =>
    match toks[i]!.kind with
    | .punct .semi | .punct .lbrace | .punct .rbrace => true
    | _ => false
  let starts := 0 :: cuts.map (· + 1)
  (starts.zip (cuts ++ [toks.size])).filter fun (a, b) => a < b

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

/-- The piece `[a, b)` has a `(` followed by a `*` (attribute groups and
qualifiers between them looked through), or `typedef`. -/
def typePosition (toks : Array Token) (a b : Nat) : Bool :=
  (List.range' a (b - a)).any fun i =>
    match toks[i]!.kind with
    | .punct .lparen => kindAt toks (skipQuals toks (i + 1)) == .punct .star
    | .kw .typedef => true
    | _ => false

/-- The refusals of the tokens `toks`, in token order, given the C names
of the unit's functions with the noreturn flag (`nr`): positions, and
the reason. -/
def scan (toks : Array Token) (nr : List String) : List (SrcPos × String) :=
  let es := allEntries toks
  let hits := (pieces toks).flatMap fun (a, b) =>
    let inP (e : PlacementAttr.Entry) : Bool := a ≤ e.name && e.name < b
    let pes := es.filter inP
    let hasNr := pes.any (isNoreturnEntry toks) ||
      (List.range' a (b - a)).any fun i => match toks[i]!.kind with
        | .kw .noreturn => true
        | .ident n => nr.contains n
        | _ => false
    let conf := if !hasNr then [] else pes.filterMap fun e =>
      match gnuName? toks e with
      | some n =>
        if conflicting.contains n then
          some (e.name, s!"the attribute '{n}' on a function declared noreturn (or this declaration names one): GCC ignores 'noreturn' after a conflicting attribute and compiles the function's return, which lean-c-frontend keeps as a promise, so lean-cc's semantics would make that return undefined")
        else none
      | none => none
    let ty := if !typePosition toks a b then [] else pes.filterMap fun e =>
      if isNoreturnEntry toks e && (gnuName? toks e).isSome then
        some (e.name, "a GNU 'noreturn' in a declaration with a typedef or a parenthesised pointer declarator, where it can be in a type position: GCC ignores it there (it does not apply to types) and compiles the function's return, which lean-c-frontend keeps as a promise, so lean-cc's semantics would make that return undefined")
      else none
    conf ++ ty
  let hits := hits.filterMap fun (i, why) => toks[i]?.map fun t => (i, t.pos, why)
  (hits.mergeSort fun x y => x.1 ≤ y.1).map fun (_, p, w) => (p, w)

/-- `scan` of the preprocessed `text` of `file`, as
`PlacementAttr.placementAttrsIn` lexes it. -/
def noreturnAttrsIn (d : Dialect) (file text : String) (nr : List String)
    (prov? : Option InternalCpp.Provenance := none) : List (SrcPos × String) :=
  scan (Syntax.liftPragmas (lexPreprocessed d file text prov?).1).1 nr

end Driver.NoreturnAttr
