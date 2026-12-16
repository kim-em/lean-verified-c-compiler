/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import CFrontend.Ast.Program
import X86Float.C.Basic

/-!
# Small gaps of the C semantics: helper definitions

Helpers for several small constructs the semantics covers
(docs/C-SEMANTICS.md, *Small constructs*): the compatibility of
enumerated types across translation units (C11 6.2.7p1), the conversions
between the 128-bit integer types and the floating types (6.3.1.4), the
value of C23's `nullptr_t`, and the temporaries of GNU range designators.
The rules that use them are in `Value.lean`, `Expr.lean` and `Step.lean`.
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-! ### Enumerated types across translation units -/

/-- Entries `e` and `e'` of two units' enum tables are compatible
enumerated types (C11 6.2.7p1): the same tag (or none for both), and, if
both are complete, a one-to-one correspondence of their enumeration
constants with the same names and values (the names of one enumeration's
constants are distinct, 6.2.1p4 and 6.7.2.2p3, so the same number of them
with each of one's among the other's is one), in any order. Further, if
both are complete, the same compatible integer type and the same use of a
fixed underlying type (C23 6.2.7p1: compatible fixed underlying types,
which on one target is the same type). The compatible type is GCC's
choice (6.7.2.2p4) from the constants, so it agrees for the same
constants except with GCC's `packed` attribute or `-fshort-enums`;
two such declarations are compatible in C, but here they do not link (a
restriction, docs/C-SEMANTICS.md, *Restrictions*). An incomplete entry
(a GNU forward reference) is compatible with any of its tag. -/
def enumMatch (e e' : EnumInfo) : Bool :=
  e.tag == e'.tag &&
    (!(e.complete && e'.complete) ||
      (e.compatible == e'.compatible && e.fixedUnderlying == e'.fixedUnderlying &&
        e.enumerators.size == e'.enumerators.size && e.enumerators.all (e'.enumerators.contains ·)))

/-! ### The 128-bit integer types and the floating types -/

/-- An integer value `v` of a type wider than 64 bits (`__int128`,
`unsigned __int128`) converted to the format (C11 6.3.1.4p2): exact when
representable, otherwise rounded to nearest, ties to even (F.3, as
`intToFlt`), by `lean-x86-float`'s integer conversion, which `intToFlt`'s
64-bit conversions are instances of. A value beyond the format's range
(only `unsigned __int128` values of at least `2 ^ 128 - 2 ^ 103` to
`float`) rounds to an infinity (F.3, as `FltConv` takes a `double` out
of `float`'s range to an infinity; 6.3.1.4p2 alone would make it
undefined), as GCC's `__floatuntisf` gives. -/
def wideIntToFlt : FFmt → Int → Val
  | .f32, v => .f32 (X86Float.Spec.ofInt X86Float.F32.fmt .nearestEven v).1
  | .f64, v => .f64 (X86Float.Spec.ofInt X86Float.F64.fmt .nearestEven v).1

/-! ### C23 `nullptr_t` -/

/-- A value of type `nullptr_t`, whose only value is `nullptr` (C23
6.2.5p23, 7.21.2): the frontend gives the constant `nullptr` the integer
value 0 (`intConst 0` of type `nullptr_t`) and a null pointer constant
converted to `nullptr_t` the null pointer (`nullToPointer`, `Conv.nullInt`),
so both stand for it. -/
def NullVal : Val → Prop
  | .int 0 | .ptr (.addr 0) => True
  | _ => False

instance (v : Val) : Decidable (NullVal v) := by
  unfold NullVal; split <;> infer_instance

/-! ### Pragmas -/

/-- The words of a pragma's text, split at white space and `(`, as the
frontend's elaborator reads them (lean-c-frontend `Pragma.words`; the
text keeps the white space it was written with, tabs included), by
structural recursion over its characters: `acc` is the current word,
reversed. -/
def pragmaWordsAux : List Char → List Char → List String
  | [], acc => if acc = [] then [] else [String.mk acc.reverse]
  | c :: cs, acc =>
    if c == '(' || c.isWhitespace then
      (if acc = [] then pragmaWordsAux cs [] else String.mk acc.reverse :: pragmaWordsAux cs [])
    else pragmaWordsAux cs (c :: acc)

def pragmaWords (text : String) : List String := pragmaWordsAux text.toList []

/-- A pragma in a function body that has no effect when reached (C11
6.10.6): every one but the standard pragmas of the floating-point
environment (`STDC FENV_ACCESS`, C23's `STDC FENV_ROUND` and
`STDC FENV_DEC_ROUND`), whose effect, the dynamic rounding mode and
the floating-point flags, the semantics does not model (docs/PROFILE.md:
`#pragma STDC FENV_ACCESS` not supported). A directive is matched by its
words (`pragmaWords`), so white space between them does not matter, and
another `STDC` pragma whose name only starts with `FENV` (which the
frontend accepts and gives no effect) is a no-op. -/
def pragmaNoop (d : Pragma) : Bool :=
  match pragmaWords d.text with
  | "STDC" :: n :: _ => !(["FENV_ACCESS", "FENV_ROUND", "FENV_DEC_ROUND"].contains n)
  | _ => true

/-! ### GNU range designators -/

/-- The frontend's temporary for the shared value of a GNU range
designator (`[lo ... hi] = x` with side effects in `x`; lean-c-frontend
`docs/AST.md`, *Initialisers*): an unnamed automatic object (no source
name) `__range.N`. Its name contains a `.`, which no C identifier does, so
no object the program declares is taken for one. -/
def isRangeTempVar (v : LocalVar) : Bool :=
  v.source.isEmpty && v.name.startsWith "__range."

/-- The initialisation steps `st` and `st'` both name a local `t` with
`isTemp t` (a range temporary). -/
def stepsShareTemp (isTemp : String → Bool) (st st' : InitStep) : Bool :=
  InitStep.namesLocalL (fun t => isTemp t && InitStep.namesLocalL (· == t) [st']) [st]

end VerifiedCC.C
