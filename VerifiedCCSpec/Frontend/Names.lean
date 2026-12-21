/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice
import VerifiedCCSpec.C.Program

/-!
# `Names`: the first slice's symbol names

The symbol names the assembler and the link model take (docs/TRUST.md,
*Totality's domain*). Every symbol of the unit is an ASCII C identifier
that is not reserved, or a block-scope static object's `name.owner.N`
(`blockStatic`), and the unit's global symbols are distinct:

* **identifiers.** Every symbol the unit defines or uses (an object it
  defines, or declares and uses; a function it defines, or declares and
  uses), and every symbol an initialiser of an object it defines takes the
  address of other than the unit's string literals' (`.str.owner.N`, which
  `Slice.stringsOk` checks; `isLit`), is an ASCII identifier: a letter or `_`, then letters,
  digits and `_`. A symbol is its C identifier (C17 6.4.2.1) unless an
  `__asm__` label renames it, a GNU extension outside C17. So the rule
  restricts only those labels and identifiers outside the basic character
  set (universal character names): it excludes the assembler's local
  labels (`.L…`), section names (`.text`, …), quoted names, and the `.`
  of the compiler's unit-qualified labels (`tag.name`, LINKING.md). The
  one exception is a **block-scope static object** (C17 6.2.4p3, no
  linkage, 6.2.2p6), which the frontend lifts to a global named
  `name.owner.N`, its C identifier, `.`, its owner (the function
  definition it is in), `.` and a decimal number, unique in the unit
  (lean-c-frontend#405; `blockStatic`, `Slice.ownedTail`): its label is
  `tag.name.owner.N`, apart from every other label (`docs/TRUST.md`,
  *Totality's domain*). Its identifier is not `str`, whose label
  `tag.str.owner.N`, of a unit whose tag ends in `.`, would be a string
  literal's (`tag..str.owner.N`) of the unit whose tag lacks it;
* **not reserved.** No such symbol is `_GLOBAL_OFFSET_TABLE_` (the
  assembler's name of the GOT) or starts with `__vcc_` (the compiler's
  own labels). Both are identifiers C17 7.1.3 reserves: they begin with
  an underscore and an uppercase letter, or with two underscores;
* **distinct.** The unit's objects and functions (all of them, used or
  not) have distinct symbols: one entry per entity (C17 6.2.1, 6.2.2:
  an identifier at file scope denotes one object or function in a unit;
  the frontend merges the declarations of one entity).

Justification: the asm library's checker rejects a symbol or label that is
reserved, a local label or a section name, and a name it must quote in an
instruction; a duplicate symbol or label. The compiler's own labels
(`tag.name` for internal linkage, `__vcc_…` for section starts, `.L…` for
blocks) are disjoint from identifiers that are not reserved.

Like `Bounds`, `Names` is a named, decidable source predicate of the
totality theorem, checkable independently of the compiler: `check` lists
every symbol that breaks it.

Owner: lane T.
-/

namespace VerifiedCC.Frontend.Names

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Frontend.Slice (Rejection)

/-- A first character of an ASCII identifier. -/
def isIdentStart (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- A later character of an ASCII identifier. -/
def isIdentChar (c : Char) : Bool := isIdentStart c || ('0' ≤ c && c ≤ '9')

/-- An ASCII identifier. -/
def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentChar

/-- The reserved identifiers the assembler gives a meaning: the GOT. -/
def reservedNames : List String := ["_GLOBAL_OFFSET_TABLE_"]

/-- The prefix of the compiler's own labels. -/
def reservedPrefix : String := "__vcc_"

/-- A symbol name of the slice. -/
def nameOk (s : String) : Bool :=
  isIdent s && !reservedNames.contains s && !s.startsWith reservedPrefix

/-- Whether `sym` is `name`, `.`, an owner that is an ASCII identifier,
`.` and a nonempty decimal number (`Slice.ownedTail`). -/
def numbered (name sym : String) : Bool :=
  let n := name.toList
  let s := sym.toList
  s.take n.length == n &&
    match s.drop n.length with
    | '.' :: rest => Slice.ownedTail rest
    | _ => false

/-- The identifier no block-scope static may have: its label would be a
string literal's in a unit whose tag is one `.` shorter. -/
def literalBase : String := "str"

/-- A **block-scope static object** as the frontend lifts it: no linkage,
a definition, one declaration, at block scope with `static`; its symbol is its C
identifier (a symbol name of the slice, not `str`), `.`, its owner (an
identifier) `.` and a decimal number (`numbered`). -/
def blockStatic (g : GlobalVar) : Bool :=
  g.linkage == .none && g.status == .definition &&
    (match g.declLocs.toList with
     | [d] => d.scope == .block && d.storage == .static
     | _ => false) &&
    nameOk g.name && g.name != literalBase && numbered g.name g.symbol

/-- The symbols of the unit's block-scope static objects. -/
def staticSyms (p : Program) : List String :=
  (p.globals.toList.filter blockStatic).map (·.symbol)

/-- A symbol `Names` takes: a symbol name of the slice, or a block-scope
static object's. -/
def symOk (p : Program) (s : String) : Bool :=
  nameOk s || (staticSyms p).contains s

/-- The objects the unit defines, or declares and uses (`Lower.unit`'s). -/
def keptGlobals (p : Program) : List GlobalVar :=
  p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol

/-- The functions the unit defines, or declares and uses. -/
def keptFunctions (p : Program) : List FunctionDecl :=
  p.functions.toList.filter fun f => f.body.isSome || (C.usedSyms p).contains f.symbol

/-- The symbols the initialiser of a defined object takes the address
of. -/
def initSyms (g : GlobalVar) : List String :=
  if g.status == .declaration then [] else
    match g.init with
    | some i => i.flat.toList.filterMap fun
      | .addr s _ => some s
      | _ => none
    | none => []

/-- Whether `s` is the symbol of one of the unit's string literals, whose
names (`.str.owner.N`) the strings slice checks instead (`Slice.stringsOk`). -/
def isLit (p : Program) (s : String) : Bool :=
  p.strings.any (·.symbol == s)

/-- Every symbol name `Names` checks, with its position: the unit's
objects and functions, and the symbols their initialisers take the address
of, other than the unit's string literals. -/
def names (p : Program) : List (String × SrcPos) :=
  (keptGlobals p).flatMap (fun g =>
    (g.symbol, g.loc) :: ((initSyms g).filter (!isLit p ·)).map (·, g.loc)) ++
    (keptFunctions p).map fun f => (f.symbol, f.loc)

/-- Every symbol of the unit's objects and functions. -/
def allSyms (p : Program) : List String :=
  p.globals.toList.map (·.symbol) ++ p.functions.toList.map (·.symbol)

/-- Every symbol name that breaks `Names` (`symOk`), and a rejection if two
of the unit's objects and functions share a symbol. -/
def check (p : Program) : Array Rejection :=
  ((names p).filter (fun x => !symOk p x.1)).toArray.map (fun (s, loc) =>
    { id := "names.symbol", loc := some loc,
      message := s!"the symbol '{s}' is not an identifier the slice takes (ASCII letters, digits and '_', not starting with a digit; not '_GLOBAL_OFFSET_TABLE_' or '__vcc_…', reserved, C17 7.1.3; or a block-scope static's 'name.owner.N', not named 'str')" }) ++
  (if (allSyms p).Nodup then #[] else
    #[{ id := "names.distinct", loc := none,
        message := "two objects or functions of the unit have the same symbol" }])

end VerifiedCC.Frontend.Names

namespace VerifiedCC.Frontend

/-- **`Names`**, the first slice's symbol names as a source predicate:
every symbol of the unit (its objects and functions, and the symbols its
initialisers take the address of other than its string literals',
`Names.isLit`) is an ASCII identifier that is not reserved, or a
block-scope static object's `name.owner.N` (`Names.blockStatic`), and the
unit's objects and functions have distinct symbols. -/
def Names (p : LeanCFrontend.Ast.Program) : Prop := (Names.check p).isEmpty = true

instance (p : LeanCFrontend.Ast.Program) : Decidable (Names p) := inferInstanceAs (Decidable (_ = true))

end VerifiedCC.Frontend
