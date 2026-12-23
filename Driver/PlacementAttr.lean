/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Placement and symbol attributes the frontend drops

GCC has attributes that change where an object (or a function) is
placed in the object file, or how its symbol is emitted. The pinned
lean-c-frontend records `section` and `used` on a symbol entry
(`Ast.SymbolAttrs`) where it keeps them, and the intake's existing check
refuses them on the entries and references it walks (`[slice.attribute]`;
docs/C-SEMANTICS.md, *Linking*, for GNU `__asm__` names, whose kept other
bodies it does not walk); a position where the frontend drops `section`
and GCC rejects it (a `typedef`'s declarator, `typedef int *P
__attribute__((section(".bank")));`) is outside this module; after a
`*` (`typedef int * __attribute__((section(".bank"))) P;`, which GCC
rejects too) it is refused conservatively. It applies `common` and
`nocommon` (`GlobalVar.common` records whether the result is a common
symbol; the intake's one refusal specific to common definitions is of a
`const` type, `[slice.const-common]`, and a common definition still meets
the slice's other checks of a global). None of the four is kept when
written in the pointer part of a declarator, after a `*`: there the frontend's
`declarator` keeps only `aligned`, while GCC can attach them to the
declaration and honour most of them there
(`int * __attribute__((section(".bank"))) x;` and
`int ** __attribute__((section(".bank"))) y;` are in `.bank`; after the
first `*` of two, in `int * __attribute__((section(".bank"))) *z;`,
GCC ignores it, with a warning, and `z` is in `.bss`). The driver
refuses them after any `*`. So those four, and the other symbol attributes the frontend
keeps elsewhere (`weak`, `alias`, `visibility`, `tls_model`,
`gnu_inline`: GCC makes `int * __attribute__((weak)) x;` weak, and
ignores `visibility` there, refused conservatively), are
refused in that position (`pointerAttrs`). The frontend discards
`noinit`, `persistent` and `retain` wherever they are written: its
`processAttr` falls through to "attribute ignored", with at most a
warning (none in some positions, such as on a label). GCC 11.5 and 14 on x86-64 honour them on some of the
declarations they can be written on:

* `noinit` can put an object with static storage and no explicit
  initialiser in `.noinit`;
* `persistent` can put an initialised one in `.persistent`;
* `retain` can flag the section of an emitted object or function
  `SHF_GNU_RETAIN`, which `--gc-sections` does not discard, and can give
  it a section of its own (`.data.x`, `.text.f`).

When GCC honours them (which depends on the storage, the initialiser,
`const`, a `section` attribute and the order of the two, and whether GCC
emits the definition at all) is GCC's business, and not modelled here:
every occurrence is refused.

So `lean-cc`, which would place such an object or function where it
places any other, could lay a unit out differently from GCC. The driver refuses
every occurrence of these attributes (`placementAttrs`) in the
preprocessed unit (`placementAttrsIn`), wherever it is written and
whether or not GCC would honour it there, in system headers too (glibc
2.34's headers, and GCC 11.5's and 14's own, use none). An occurrence is one in a GNU
`__attribute__((...))` or `__attribute((...))` group (any spelling of the name, `retain` or
`__retain__`) or in a C23 `[[...]]` one under the `gnu` namespace
(`[[gnu::noinit]]`, `[[__gnu__::__noinit__]]`). The C23 forms are the
scan's behaviour in a C23 dialect: `lean-cc` refuses the C23 modes
before it (`cEdition`), and in GNU C17 the frontend's parser rejects
`[[`. GCC ignores the
attribute in a C23 group without that namespace (`[[noinit]]`, with a
warning) or under another (`[[clang::noinit]]`), and so does the
frontend, so those are not refused.

The scan follows the frontend's parser (`Syntax.parse`): it reads the
tokens after `Syntax.liftPragmas`, which takes out the pragmas that
GCC ignores wherever they appear (so a `#pragma` directive on a line of
its own between `__attribute__` and `((noinit))` does not hide the
group), and reads the attribute names of each group, not
their arguments, so an argument that happens to spell one
(`aligned(sizeof (retain))`) is not refused. A group inside the
arguments of another is found too, except inside the arguments of a
C23 attribute that the parser keeps as unparsed tokens (one neither
under `gnu` nor the standard `deprecated` or `nodiscard`): the frontend
keeps those tokens unparsed (GCC ignores an unknown vendor attribute,
such as `vendor::note(...)`, with its arguments, and rejects some
standard ones given arguments, such as `maybe_unused(...)`). The refusals of written attributes are reported in the order of
the preprocessed tokens (the refusals of queries follow them) (after macro replacement, which can reorder
them).

Positions: with the built-in preprocessor's provenance each attribute
name the scan reports that matches a provenance entry by offset and
length (a retained pragma line has none, and re-lexing can split a
preprocessing token, `1é`) gets a 1-based byte column (`placementAttrsIn`): its own, or
for a token of a macro expansion that of the outermost macro
invocation; but its line is the presumed
line that the preprocessed text's line markers give it. After a backslash-newline splice (C17 5.1.1.2p1,
phase 2) that can be the line where the logical line starts, so the
refusal can point at the wrong line of the splice; the unit is refused
all the same. The pinned frontend's provenance has no line for each
output token, and its own diagnostics share this limitation (#458).

The refusals are reported with the slice's reasons
(`Driver.frontendSlice`). A unit refused by an earlier check of the
driver (a GNU `case` range, an overflowing constant expression, ...)
or by the frontend (which can report several errors) reports only
those, and no placement refusal. This is a restriction, not
a semantic rule (docs/C-SEMANTICS.md, *Restrictions of the supported
domain*): `[slice.placement-attribute]`.
-/

namespace Driver.PlacementAttr

open LeanCFrontend LeanCFrontend.Syntax

/-- The attributes refused, by their names without the `__…__`
decoration, with what GCC does with them. -/
def placementAttrs : List (String × String) :=
  [("noinit", "GCC can put an object with static storage and no explicit initialiser declared with it in .noinit, and lean-c-frontend discards it, so lean-cc could place the object differently from GCC"),
   ("persistent", "GCC can put an initialised object with static storage declared with it in .persistent, and lean-c-frontend discards it, so lean-cc could place the object differently from GCC"),
   ("retain", "GCC can flag the section of an object or function declared with it SHF_GNU_RETAIN, which --gc-sections does not discard (possibly a section of its own, such as .data.x or .text.f), and lean-c-frontend discards it, so lean-cc could place the object or function differently from GCC")]

/-- The placement and symbol attributes the frontend keeps elsewhere but
discards when they are written after a pointer declarator's `*` (its
`declarator` keeps only `aligned` there), which GCC can apply to the
declaration: every symbol attribute the frontend keeps other than
`aligned` (`Ast.SymbolAttrs`, `GlobalVar.common`, the TLS model and
`gnu_inline`). GCC does not always honour them there (it ignores
`visibility` there, `used` on an object declaration that is no
definition, and `nocommon` makes no difference under the default
`-fno-common` unless it keeps an explicit `common`, on any declaration
of the object, from taking effect; under `-fcommon` it can keep a
tentative definition from being common, when it is on the declaration
that decides, and else has no effect); they are
refused all the same, conservatively. The function hints `noinline`,
`always_inline` and `noreturn` are not refused there: they change no
linkage and no symbol resolution (whether a local out-of-line copy of an
inline function is emitted is left to inlining). Each reason is the
explanation that follows "is outside the slice: " in the diagnostic
(`placementRejections` supplies the rest). -/
def pointerAttrs : List (String × String) :=
  [("section", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and put the object or function in the named section, so lean-cc could place it differently from GCC"),
   ("used", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and force an otherwise unreferenced definition to be emitted, so lean-cc could omit it"),
   ("common", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and make the object a common symbol, so lean-cc could emit an ordinary definition instead"),
   ("nocommon", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned'; GCC can apply it to the declaration and so keep a tentative definition from being a common symbol, which under -fno-common changes nothing unless it keeps an explicit 'common' on a declaration of the object from taking effect, and under -fcommon can make the object an ordinary definition when it is on the declaration that decides (GCC can still make it common otherwise); it is refused with the other symbol attributes written there"),
   ("weak", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and make the symbol weak, so lean-cc could emit a strong one"),
   ("alias", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and make the symbol an alias of another, so under lean-cc the alias could be left undefined"),
   ("visibility", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned'; GCC 11.5 and 14 ignore it there, with a warning, but it is refused with the other symbol attributes written there"),
   ("tls_model", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and change the code that accesses the thread-local object, an effect lean-c-frontend discards (a thread-local object that is defined or accessed is outside the slice on its own as well)"),
   ("gnu_inline", "after a pointer declarator's '*', where lean-c-frontend keeps only 'aligned', GCC can apply it to the declaration and make an inline definition emit no symbol, so lean-cc could emit a different set of symbols")]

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

/-- The kind of the token at `i`, `eof` past the end. -/
def kindAt (toks : Array Token) (i : Nat) : TokKind :=
  match toks[i]? with
  | some t => t.kind
  | none => .eof

/-- Scanning from `j` with `d` delimiters (`(`, `[`, `{`) already open,
the index just past the delimiter that brings the depth to zero (for
`d = 0`, just past the balanced group that opens at `j`), or the end of
the tokens. -/
def groupEnd (toks : Array Token) (j d : Nat) : Nat :=
  if h : j < toks.size then
    match toks[j].kind with
    | .punct .lparen | .punct .lbracket | .punct .lbrace => groupEnd toks (j + 1) (d + 1)
    | .punct .rparen | .punct .rbracket | .punct .rbrace =>
      if d ≤ 1 then j + 1 else groupEnd toks (j + 1) (d - 1)
    | .eof => j
    | _ => groupEnd toks (j + 1) d
  else j
termination_by toks.size - j

/-- An entry of an attribute group: the index of its name token, its
namespace (`ns::name`, C23), whether the group is C23's, and the
indices of its argument clause, from its `(` to just past its `)`. -/
structure Entry where
  name : Nat
  ns : Option String
  std : Bool
  args : Option (Nat × Nat)
  deriving Repr, BEq

/-- The next index: `e` if it is past `i`, otherwise `i + 1`. -/
def adv (i e : Nat) : Nat := if e > i then e else i + 1

theorem adv_gt (i e : Nat) : adv i e > i := by
  unfold adv; split <;> omega

/-- (These helpers locate entries and argument clauses in input that
the frontend's parser accepts, which the driver establishes before it
scans: `entries` does not check the commas between entries, nor
`groupEnd` that each closing delimiter matches its opening one.)

The entries of the attribute list that starts at `i` (just after
the group's `((` or `[[`), as the parser reads them
(`Parser.attributes`, `Parser.stdAttrSpec`): separated by commas, each
a name (in C23, possibly `ns::name`), then possibly a parenthesised
argument clause. The list ends at a `)` or `]`. -/
def entries (toks : Array Token) (std : Bool) (i : Nat) : List Entry :=
  if h : i < toks.size then
    match toks[i].kind with
    | .punct .comma => entries toks std (i + 1)
    | .punct .rparen | .punct .rbracket | .eof => []
    | _ =>
      let (ni, ns) :=
        if std && kindAt toks (i + 1) == .punct .coloncolon then (i + 2, nameOf? toks[i])
        else (i, none)
      if kindAt toks (ni + 1) == .punct .lparen then
        let e := groupEnd toks (ni + 1) 0
        { name := ni, ns, std, args := some (ni + 1, e) } :: entries toks std (adv i e)
      else { name := ni, ns, std, args := none } :: entries toks std (adv i (ni + 1))
  else []
termination_by toks.size - i
decreasing_by
  all_goals first
    | omega
    | (have := adv_gt i (groupEnd toks (ni + 1) 0); omega)
    | (have := adv_gt i (ni + 1); omega)

/-- The entries of the attribute group opening at `i`, if one does: a
GNU `__attribute__ ( (` or a C23 `[ [`. -/
def groupAt (toks : Array Token) (i : Nat) : List Entry :=
  match kindAt toks i, kindAt toks (i + 1), kindAt toks (i + 2) with
  | .kw .attribute, .punct .lparen, .punct .lparen => entries toks false (i + 3)
  | .punct .lbracket, .punct .lbracket, _ => entries toks true (i + 2)
  | _, _, _ => []

/-- The entries of every attribute group of `toks`, nested ones too. -/
def allEntries (toks : Array Token) : List Entry :=
  (List.range toks.size).flatMap (groupAt toks)

/-- A C23 entry whose arguments the parser keeps as unparsed tokens
(`Parser.stdAttrSpec`: not under `gnu`, and not the standard
`deprecated` or `nodiscard`). -/
def opaqueArgs (toks : Array Token) (e : Entry) : Bool :=
  e.std && e.args.isSome &&
    !(e.ns == some "gnu" || e.ns == some "__gnu__" ||
      (e.ns.isNone && match toks[e.name]? >>= nameOf? with
        | some n => n == "deprecated" || n == "nodiscard"
        | none => false))

/-- The refused attribute an entry names, with what GCC does with it: a
GNU entry, or a C23 one under the `gnu` namespace, named after one of
`placementAttrs`, or, in a group written after a pointer declarator's
`*` (`ptr`), after one of `pointerAttrs`. -/
def refused? (toks : Array Token) (ptr : Bool) (e : Entry) : Option (String × String) := do
  let n ← toks[e.name]? >>= nameOf?
  if e.std && !(e.ns == some "gnu" || e.ns == some "__gnu__") then none
  let n := normName n
  match placementAttrs.lookup n with
  | some why => return (n, why)
  | none =>
    if !ptr then none
    let why ← pointerAttrs.lookup n
    return (n, why)

/-- The openers of the attribute groups written in the pointer part of a
declarator from `j`, just after a `*` (`Parser.declaratorScope`: C23
attributes, then `Parser.qualifiers`: `const`, `volatile`, `restrict`,
`_Atomic` and GNU groups), in order. -/
def pointerRun (toks : Array Token) (j : Nat) : List Nat :=
  if h : j < toks.size then
    match toks[j].kind with
    | .kw .const | .kw .volatile | .kw .restrict | .kw .atomic => pointerRun toks (j + 1)
    | .kw .attribute =>
      if kindAt toks (j + 1) == .punct .lparen && kindAt toks (j + 2) == .punct .lparen then
        j :: pointerRun toks (adv j (groupEnd toks (j + 1) 0))
      else []
    | .punct .lbracket =>
      if kindAt toks (j + 1) == .punct .lbracket then
        j :: pointerRun toks (adv j (groupEnd toks j 0))
      else []
    | _ => []
  else []
termination_by toks.size - j
decreasing_by
  all_goals first
    | omega
    | (have := adv_gt j (groupEnd toks (j + 1) 0); omega)
    | (have := adv_gt j (groupEnd toks j 0); omega)

/-- The indices of the name tokens of the entries of the groups written
after a `*` (`pointerRun`). -/
def pointerNames (toks : Array Token) : List Nat :=
  (List.range toks.size).flatMap fun i =>
    if kindAt toks i == .punct .star then
      (pointerRun toks (i + 1)).flatMap fun j => (groupAt toks j).map (·.name)
    else []

/-- The refused placement attributes of the tokens `toks`, in token
order, with their positions, names and what GCC does with them: those
of the entries of every group (`placementAttrs`), and of every group
written after a pointer declarator's `*` (`pointerAttrs`), except inside
the arguments of an `opaqueArgs` entry. -/
def scan (toks : Array Token) : List (SrcPos × String × String) :=
  let es := allEntries toks
  let spans := (es.filter (opaqueArgs toks)).filterMap (·.args)
  let hidden (k : Nat) : Bool := spans.any fun (o, c) => o < k && k < c
  let ptrs : Std.HashSet Nat := Std.HashSet.ofList (pointerNames toks)
  let hits := es.filterMap fun e =>
    if hidden e.name then none else
    match toks[e.name]?, refused? toks (ptrs.contains e.name) e with
    | some t, some (n, why) => some (e.name, t.pos, n, why)
    | _, _ => none
  (hits.mergeSort fun a b => a.1 ≤ b.1).map (·.2)

/-- `scan` of the tokens of the preprocessed `text` of `file` as the
frontend's parser sees them (`Syntax.parseTextFull`: lexed, then without
the pragmas that `Syntax.liftPragmas` takes out). With the built-in
preprocessor's provenance `prov?`, a token that matches a provenance
entry by offset and length (`lexPreprocessed`) is at its original byte
column (that of its spelling, or of the outermost macro name for a token
of a macro's replacement); another, such as a retained pragma, keeps its
column in the text. -/
def placementAttrsIn (d : Dialect) (file text : String) (prov? : Option InternalCpp.Provenance := none) :
    List (SrcPos × String × String) :=
  scan (Syntax.liftPragmas (lexPreprocessed d file text prov?).1).1

/-! ## Feature queries

The built-in preprocessor answers `__has_attribute`, `__has_cpp_attribute`
and `__has_c_attribute` from its own feature table
(`InternalCpp.hasAttribute`, `hasCAttribute`; 0 for `__has_cpp_attribute`),
which lacks `noinit`, `persistent`, `retain`, `common` and `nocommon`, and
answers 0 for a `gnu::`-scoped `__has_attribute`; GCC's answers depend
on its version and dialect (GCC 11.5 and 14 answer 1 to
`__has_attribute(noinit)`; GCC 11.5 answers 0 to
`__has_c_attribute(gnu::section)` under `-std=c17`, which the frontend
answers 1). A guard on such a query can so select a different branch
under `lean-cc` than under GCC, one the scan never sees. Other queries
in the set agree (both answer 0 to `__has_c_attribute(retain)`); the
refusal covers the whole set, not only the queries known to differ. The driver
records the queries the preprocessor makes (its `Host.query?`, which
answers none of these, so the frontend's own answers stand; it answers
only a plain `__has_attribute` on an attribute that can conflict with
`noreturn`, `NoreturnAttr.queryAnswer?`) and refuses,
conservatively, a unit that makes any `__has_attribute`,
`__has_cpp_attribute` or `__has_c_attribute` query on a name of
`placementAttrs` or `pointerAttrs`, unscoped or under `gnu::` or
`__gnu__::` (not another namespace, `project::retain`), whatever the
branches contain (`queryRefused`). The one exception is a plain `__has_attribute(a)` to
which the frontend answers 1, as GCC 11.5 and 14 do in every dialect
(`section`, `used`, `weak`, `alias`, `visibility`, `tls_model`,
`gnu_inline`): glibc's `<sys/cdefs.h>` asks `__has_attribute (__used__)`.

Only the queries the built-in preprocessor evaluates are recorded: one in
a group it skips is not, including one that GCC evaluates because of a
guard on GCC's version (the frontend advertises GNU C 4.2.1); that
boundary, shared with the scan, is documented in docs/C-SEMANTICS.md.

Malformed input that GCC rejects can be refused here too, a refusal of
a unit outside GCC's language as well: the recorded query is the
operand's tokens joined (`__has_attribute(ret ain)` is recorded as
`__has_attribute(retain)`), and an `__attribute__` keyword where the
pinned parser reads an attribute name
(`__attribute__((__attribute__((retain))))`) is scanned as a group. -/

/-- The parts of a recorded feature query `q` (`op(arg)`, as the
preprocessor writes it, `Engine.query`) on an attribute: the operator
(`__has_attribute`, `__has_cpp_attribute` or `__has_c_attribute`), the
operand, whether it is scoped (under `gnu` or `__gnu__`), and the
attribute's name in its plain spelling (`normName`). -/
def queryParts? (q : String) : Option (String × String × Bool × String) :=
  -- Surrounding blanks, and (for the operand) the closing parenthesis.
  let strip (p : Char → Bool) (x : String) : String :=
    String.ofList (((x.toList.dropWhile p).reverse.dropWhile p).reverse)
  let blank (c : Char) : Bool := c.isWhitespace
  match q.splitOn "(" with
  | op :: rest =>
    let op := strip blank op
    let arg := strip (fun c => c.isWhitespace || c == ')') ("(".intercalate rest)
    if !(op == "__has_attribute" || op == "__has_cpp_attribute" || op == "__has_c_attribute") then
      none
    else
    match arg.splitOn "::" with
    | [a] => some (op, arg, false, normName (strip blank a))
    | [ns, a] =>
      if strip blank ns == "gnu" || strip blank ns == "__gnu__" then some (op, arg, true, normName (strip blank a))
      else none
    | _ => none
  | [] => none

/-- The attribute that a recorded feature query `q` (`op(arg)`, as the
preprocessor writes it, `Engine.query`) asks about, when the driver
refuses it: one of `placementAttrs` or `pointerAttrs`, in any `__a__`
spelling, unscoped or under `gnu`/`__gnu__`, asked by
`__has_attribute`, `__has_cpp_attribute` or `__has_c_attribute`, except a
plain `__has_attribute(a)` that the frontend answers 1. -/
def queryRefused (q : String) : Option String :=
  match queryParts? q with
  | some (op, arg, isScoped, n) =>
    if !((placementAttrs ++ pointerAttrs).any (·.1 == n)) then none
    else if op == "__has_attribute" && !isScoped && InternalCpp.hasAttribute arg == 1 then none
    else some n
  | none => none

end Driver.PlacementAttr
