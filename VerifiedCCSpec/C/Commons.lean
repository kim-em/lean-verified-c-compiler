/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# The linked source under the common rule

docs/design/COMMONS.md, sections 3 and 10. Two rewrites of the linked
units, each a plain function of `Linked`, turn some common definitions
(`GlobalVar.isCommonDef`) into declarations of the same object:

* `Linked.dropShadowedCommons`: the commons of a name some unit also
  defines strongly (by an external object definition that is not common:
  an initialised one, or a tentative one whose resolved `common` is
  false). Under the adopted GNU common-resolution rule the strong
  definition is the object, and the commons are its declarations (C17
  6.9p5 allows one external definition; J.5.11 is the context of the
  multiple-definition extension, not this precedence).
  The rewrite assumes ordinary binding, as `WF.noObjAttrs` gives (which
  admits only default and hidden visibility): it reads no binding, so a
  weak definition would count as strong here. A `static int x = 7;` elsewhere is
  another object (C17 6.2.2p2-3) and shadows nothing.
* `Linked.overrideCommons names`: the commons of the names `names`, which
  the statements take to be those a foreign regular definition provides
  (`Main.overriddenCommons`); the object is then the environment's.

The rewrite keeps the entry's type and alignment, makes it a declaration
(`status := .declaration`) and clears `common`, so `objDefs`,
`WF.oneDef` and `WF.commons` no longer see it, and records it retained
in its unit (`Linked.retained`), so it stays a symbol of the link at its
own position (`unitSyms`): the order of the symbols, and so the
numbering of the startup blocks, is unchanged, and an entity no unit
names keeps its block. Retention is by symbol within a unit, so this
holds for units with one entry per symbol (as the frontend's, which
merges a unit's declarations of one entity, and which the compiler's
symbol checks keep unique); in a unit built with two entries of one
symbol, retaining the common also keeps the other entry. Each unit's index is kept. The units as
elaborated (`srcOf`), `objDefs` and the attribute semantics
(`LinkAttrs`) are unchanged.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A common definition of a name in `names`, made a declaration of it:
its type and alignment kept, `common` cleared. Every other entry is
unchanged. -/
def rewriteCommon (names : List String) (g : GlobalVar) : GlobalVar :=
  if g.isCommonDef && names.contains g.symbol then { g with status := .declaration, common := false } else g

/-- The symbols of the common definitions of the names `names` in `P`. -/
def commonsOf (names : List String) (P : Program) : List String :=
  (P.globals.toList.filter fun g => g.isCommonDef && names.contains g.symbol).map (·.symbol)

/-- **The linked units with the common definitions of the names `names`
made retained declarations** (`rewriteCommon`, `Linked.retained`). -/
def Linked.rewriteCommons (L : Linked) (names : List String) : Linked :=
  { L with
    units := L.units.map fun P => { P with globals := P.globals.map (rewriteCommon names) }
    retained := fun u => L.retained u ++ ((L.units[u]?).map (commonsOf names)).getD [] }

/-- The names of the common definitions of `L` that a strong external
object definition of the same linked symbol shadows: some unit defines
the name by an external object definition that is not common. It
assumes ordinary binding, as `WF.noObjAttrs` gives (default and hidden
visibility only): a weak definition, which the common would win
against, is not told apart. -/
def Linked.shadowedCommons (L : Linked) : List String :=
  ((L.units.flatMap fun P => (P.globals.toList.filter (·.isCommonDef)).map (·.symbol)).filter fun n =>
    L.units.any fun P => P.globals.any fun g =>
      g.symbol == n && g.linkage == .external && g.status != .declaration && !g.isCommonDef).eraseDups

/-- **The linked units under the adopted GNU common-resolution rule**: each common definition
of a name some unit also defines strongly is a retained declaration of
it (`shadowedCommons`, `rewriteCommons`). -/
def Linked.dropShadowedCommons (L : Linked) : Linked := L.rewriteCommons L.shadowedCommons

/-- **The linked units with the commons of `names` provided by the
environment**: each common definition of a name in `names` is a
retained declaration of it (`rewriteCommons`). -/
def Linked.overrideCommons (L : Linked) (names : List String) : Linked := L.rewriteCommons names

end VerifiedCC.C
