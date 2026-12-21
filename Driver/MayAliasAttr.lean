/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.PlacementAttr

/-!
# `may_alias`, which the frontend discards

GCC's `may_alias` type attribute (`__attribute__((may_alias))`,
`__may_alias__`, or `[[gnu::may_alias]]`) exempts accesses through the
type from the effective type rule (C17 6.5p7): with `typedef double D
__attribute__((may_alias));` a `D` lvalue may read a `long` variable's
bytes, which GCC defines. The pinned lean-c-frontend ignores the
attribute (`attr.ignored`), so the type it elaborates is a plain
`double`, and the slice's `slice.call-order` check, which keeps an
access naming a variable apart from an access of a type of another
class because that access would be undefined in C17
(`Slice.typeMayAlias`), could admit a pair the semantics makes undefined
where GCC defines it: `(x = 0L, set()) + (flag && *p != 0.0)` with `D *p
= (D *)&x`. The driver refuses every `may_alias` entry in the
preprocessed unit, in system headers too, when it reads C source (a
frozen unit's AST, `Driver.FrozenIntake`, is taken as given), until the
frontend keeps the attribute, so that a type carrying it gets no class
(`[slice.may-alias]`).

The scan reads the tokens as `Driver.PlacementAttr` does, and finds the
entries the same way (`PlacementAttr.allEntries`): a GNU entry, or a C23
one under `gnu` or `__gnu__`, named `may_alias` in either spelling
(`PlacementAttr.normName`), except inside the arguments of an
`opaqueArgs` entry. A feature query on it needs no refusal: whichever
branch a guard selects, the tokens the frontend reads are the ones
scanned.
-/

namespace Driver.MayAliasAttr

open LeanCFrontend LeanCFrontend.Syntax Driver.PlacementAttr

/-- The entry names `may_alias`: a GNU entry, or a C23 one under `gnu`
or `__gnu__`. -/
def isMayAlias (toks : Array Token) (e : PlacementAttr.Entry) : Bool :=
  match toks[e.name]? >>= nameOf? with
  | some n => (!e.std || e.ns == some "gnu" || e.ns == some "__gnu__") && normName n == "may_alias"
  | none => false

/-- The positions of the `may_alias` entries of `toks` (`isMayAlias`),
in order, except inside the arguments of an `opaqueArgs` entry. -/
def scan (toks : Array Token) : List SrcPos :=
  let es := allEntries toks
  let spans := (es.filter (opaqueArgs toks)).filterMap (·.args)
  let hidden (k : Nat) : Bool := spans.any fun (o, c) => o < k && k < c
  let hits := es.filter fun e => !hidden e.name && isMayAlias toks e
  ((hits.mergeSort fun a b => a.name ≤ b.name).filterMap fun e => toks[e.name]?.map (fun (t : Token) => t.pos))

/-- `scan` of the tokens of the preprocessed `text` of `file`, as
`PlacementAttr.placementAttrsIn` reads them. -/
def mayAliasAttrsIn (d : Dialect) (file text : String) (prov? : Option InternalCpp.Provenance := none) :
    List SrcPos :=
  scan (Syntax.liftPragmas (lexPreprocessed d file text prov?).1).1

end Driver.MayAliasAttr
