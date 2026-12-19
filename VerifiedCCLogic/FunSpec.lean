/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Exec
import VerifiedCCSpec.C.Step

/-!
# Function specifications for internal functions

A specification of a function body says what every execution of the
body does, from any activation of it in any link, as long as the
body's *resolved bindings* are those the specification names: the
target, the composite table of the body's unit, and, for each global
name the body uses, the block it denotes in that unit and, for an
object, the type of its declaration there (`bindingsOf`; a function's
entry has no type, `none`).

Reuse across units therefore needs both the body and its resolved
bindings to be equal. Equal bodies are not enough: two units each with
`static int f(void) { return x; }` have equal bodies for `f`, but their
`x` are two objects (tests/lean/LogicTests.lean, *Equal bodies, other
bindings*). A specification over bindings that differ between units is
stated with those bindings as parameters, as `FunSpec.Holds` quantifies
over every link that has them.

The names a specification lists are its author's choice. Listing too
few makes the specification no weaker, only harder to prove: its proof
must then hold whatever the unlisted names denote.

Calls into such a specification (a call rule entering it after
`BindParams`) come later; here a specification applies to the body's
statement state (`FunSpec.apply`).
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The resolved bindings of a body in unit `u` (module documentation). -/
structure Bindings where
  target : Target
  comps : Array Composite
  /-- For each listed global name: its block in the unit and, for an
  object, its declaration's type there (`none` for a function). -/
  globals : List (String × Option BlockId × Option QualType)

/-- The declared type of the global object `x` in unit `u` of `L`
(`none` for a function or an unknown name). -/
def globalType (L : Linked) (u : Nat) (x : String) : Option QualType :=
  match L.units[u]? with
  | some P => (P.globals.toList.find? (·.symbol == x)).map (·.type)
  | none => none

/-- The bindings of the names `xs` in unit `u` of `L`. -/
def bindingsOf (L : Linked) (u : Nat) (xs : List String) : Bindings :=
  { target := L.target, comps := L.comps u, globals := xs.map fun x => (x, L.resolve u x, globalType L u x) }

/-- **A specification of a function body**: its body, the global names
whose bindings it fixes, those bindings, a precondition on the link, the
activation and the memory at entry, and a postcondition, given the
activation, memory and frame stack at entry, on the state every
execution reaches (`Exec`), which may be the entry state itself: the
function returns only if `post` says that state is a return, as
`twiceSpec`'s does. -/
structure FunSpec where
  body : FunctionBody
  names : List String
  binds : Bindings
  pre : Linked → Act → Mem → Prop
  post : Act → Mem → List Frame → State → Prop

/-- **The specification holds**: in every link, every activation of the
body whose unit gives the listed names the specification's bindings,
from every memory meeting the precondition, with any continuation and
frame stack, executes the body to the postcondition (`Exec`). -/
def FunSpec.Holds (S : FunSpec) : Prop :=
  ∀ (L : Linked) (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (stk : List Frame) (m : Mem),
    a.body = S.body → bindingsOf L a.unit S.names = S.binds → S.pre L a m →
      Exec L E log (S.post a m stk) (.stmt S.body.body k a stk m)

/-- **Use a specification** at an activation of its body in any unit
with the same bindings. -/
theorem FunSpec.apply {S : FunSpec} (h : S.Holds) {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {k : Cont}
    {stk : List Frame} {m : Mem} (hb : a.body = S.body) (hB : bindingsOf L a.unit S.names = S.binds)
    (hp : S.pre L a m) : Exec L E log (S.post a m stk) (.stmt a.body.body k a stk m) := by
  rw [hb]; exact h L E log a k stk m hb hB hp

/-- **Reuse across units**: a specification proved for one unit's
function applies to another unit's, when the bodies and the bindings
are equal. -/
theorem FunSpec.reuse {S : FunSpec} (h : S.Holds) {L L' : Linked} {a a' : Act} {E : EnvSpec} {log : List Event}
    {k : Cont} {stk : List Frame} {m : Mem}
    (hb : a.body = S.body) (hB : bindingsOf L a.unit S.names = S.binds)
    (hb' : a'.body = a.body) (hB' : bindingsOf L' a'.unit S.names = bindingsOf L a.unit S.names)
    (hp : S.pre L' a' m) : Exec L' E log (S.post a' m stk) (.stmt a'.body.body k a' stk m) :=
  FunSpec.apply h (hb'.trans hb) (hB'.trans hB) hp

end VerifiedCC.Logic
