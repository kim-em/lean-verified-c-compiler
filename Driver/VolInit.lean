/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.BoolInit
import VerifiedCCSpec.Frontend.Slice

/-!
# Designated initialisers of objects with a volatile part

The initialisation of an automatic object makes its explicit
initialisations in initialiser list order (C17 6.7.9p19; the frontend
places the implicit zeros among them; `C.Step`'s `initStore` and
`initZeroVol`, each taking only the first step). The write of a
subobject whose own type is volatile-qualified (a volatile scalar object
or element, a member declared `volatile`) is a volatile event when the
model has an ABI value for it (`Step.initVol`, `VolAbi`: not a defined
complex value, say). A compound literal with a volatile part is not
started (`Red.litStart`). In a structure that is itself qualified
`volatile`, a scalar member is stored at its declared type: with an event
if that type is volatile (`struct S { volatile int x; int y; }`'s `x`),
without one otherwise; a structure or union member there has no store
step (`volAbove`, `Step.initStore`).
The pinned lean-c-frontend emits the initialisation
steps in list order since 63fa194 (lean-c-frontend#166; before, in
layout order, issue #79), so for `volatile int a[2] = { [1] = 2, [0] = 1
};` the semantics writes `a[1]` first, as C17 orders the explicit
writes (6.7.9p19; the order of the initialisers' evaluations it leaves
unspecified, 6.7.9p23). GCC 11 at `-O0` can change the order, the width
and the number of the writes compared with the semantics' steps: one
8-byte store for this `a`, where the semantics has two 4-byte writes (it
combines `int` elements, not `long` ones); one per row, in layout order,
for a `volatile int a[2][2]` initialised `{ [1] = {3, 4}, [0] = {1, 2}
}`, where the semantics writes row 1 first; and for `volatile int a[4] =
{ [0] = 1 }`, two 8-byte zero stores, then a 4-byte store of 1 back at
offset 0. What a volatile access is, is
implementation-defined (6.7.3p7; decision 43).

The driver's refusal is not the cases with events: it includes some
without one and leaves out some with one (a `volatile` member of an
unqualified structure, `struct S { volatile int x; int y; }`, a type
the slice refuses anyway, `slice.type`). In the bodies
of the unit's functions (`Program.functions`; a shared-name body kept in
`sharedFunctions` is not scanned, a call through its name being refused,
`slice.asm-shared`), it refuses a designator in the initialiser of every
automatic object (a block-scope
object or compound literal) whose type has a volatile part
(`Slice.QualType.volatileHeld`: a volatile-qualified type, or an array
of one), designators in order included: a restriction, not a semantic
rule (docs/C-SEMANTICS.md, *Restrictions of the supported domain*). A
designator is taken to be a `[` or `.` after a `{` or a `,`: a
conservative token scan, not exact designator recognition. No C17
expression starts so, but the scan keeps no bracket depth, so such a
token anywhere in the initialiser is taken for one (a C23 `[[deprecated]]`
after the `{` of a structure declared in a `sizeof` there, say), and the
object is refused. GNU's
obsolete `name:` designator is not looked for: the pinned frontend does not
accept it (`frontend_gnu_colon_designator`, DriverTests), and an
identifier followed by `:` after a `,` can be the end of a conditional's
middle operand, a comma expression (`{ 1 ? 4, x : 5, 6 }`) (a designator of a compound
literal inside the initialiser is refused too). The initialiser is found
from the object's position in the unit's tokens: after the `=` of a
declarator, or after the type name of a compound literal; an object whose
initialiser is not found so is refused, unless its declarator has none.
-/

namespace Driver.VolInit

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Syntax Driver.BoolInit

/-- The position of the first designator among the tokens `ts` (starting
after a `{`, `,` or other token `prev`): a `[` or `.` after a `{` or a
`,`. This is a conservative token scan, not exact designator
recognition: in C17 no expression starts so, but any such token is
taken for one, so a C23 attribute in a member declaration inside the
initialiser (`sizeof(struct { [[deprecated]] int x; })`) is refused
too. No bracket depth is kept. One pass. -/
def designatorAt : List Token → TokKind → Option SrcPos
  | [], _ => none
  | t :: ts, prev =>
    let start := prev == .punct .lbrace || prev == .punct .comma
    if start && (t.kind == .punct .lbracket || t.kind == .punct .dot) then some t.pos
    else designatorAt ts t.kind

/-- The index after the bracket closing the one at index `i` of `toks`
(at depth `d` inside it), or `none` at the end. -/
def afterClose (toks : Array Token) (i d : Nat) : Option Nat :=
  if h : i < toks.size then
    let k := toks[i].kind
    if opens k then afterClose toks (i + 1) (d + 1)
    else if closes k then (if d == 1 then some (i + 1) else afterClose toks (i + 1) (d - 1))
    else if k == .eof then none
    else afterClose toks (i + 1) d
  else none
termination_by toks.size - i

/-- The tokens of the initialiser of the automatic object at token index
`i`: after the `=` of its declarator, or, for a compound literal (at its
`(`), its braced list after the type name. `some none` when the
declarator has no initialiser, `none` when it is not found. -/
def initTokens (toks : Array Token) (i : Nat) (compound : Bool) : Option (Option (List Token)) :=
  if compound then
    if (toks[i]?.map (·.kind)) != some (.punct .lparen) then none else
    match afterClose toks i 0 with
    | none => none
    | some j =>
      if (toks[j]?.map (·.kind)) != some (.punct .lbrace) then none else
      match afterClose toks j 0 with
      | none => none
      | some e => some (some (toks.extract j e).toList)
  else match afterEq toks (i + 1) 0 with
    | none => some none
    | some j => some (some (toks.extract j (initEnd toks j 0 0)).toList)

/-- For each automatic object of `p` whose type has a volatile part
(`Slice.QualType.volatileHeld`: a volatile-qualified type or an array of
one, not a structure with a `volatile` member) and
whose initialiser (in `toks`) has a designator: the designator's
position, or the object's if its initialiser is not found. The tokens
are indexed by position once, and each initialiser is scanned once. -/
def volDesignators (toks : Array Token) (p : Program) : List SrcPos :=
  let idx : Std.HashMap SrcPos Nat :=
    (toks.foldl (init := (({} : Std.HashMap SrcPos Nat), 0)) fun (m, i) t =>
      (m.insertIfNew t.pos i, i + 1)).1
  p.functions.toList.flatMap fun f => match f.body with
    | none => []
    | some b => b.locals.toList.filterMap fun v =>
      if !VerifiedCC.Frontend.Slice.QualType.volatileHeld v.type then none else
      match idx[v.loc]? with
      | none => some v.loc
      | some i => match initTokens toks i v.source.isEmpty with
        | none => some v.loc
        | some none => none
        | some (some ts) => designatorAt ts (.punct .semi)

/-- `volDesignators` of the tokens of the preprocessed `text` of `file`
(as the frontend lexes it), elaborated as `p`. -/
def volDesignatorsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  volDesignators (Syntax.lex d file text).1 p

end Driver.VolInit
