/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# The order of an initialiser list's values (helpers)

The data of the rules `Step.initEarly` to `Step.initSlotsNil`
(docs/C-SEMANTICS.md, *The order of an initialiser's writes*; issue
#688). C17 6.7.9p23 leaves the evaluations of an initialiser list's
values indeterminately sequenced with respect to one another, while the
initialisation itself occurs in initialiser list order (p19). Each
value of a declaration's initialiser is a full expression (6.8p4), so
two evaluations never interleave. So a value may be evaluated before the
values of earlier steps and held until its own store, which is made in
list order, after every earlier step's.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A remaining step of an automatic object's initialisation
(`Cont.initSlots`): a step of the frontend's list, not yet taken (`step`),
or a store whose value has already been evaluated, out of list order
(`Step.initHoldV`), and is held, with its full expression's footprint,
until the store's turn (`held`). -/
inductive InitSlot where
  | step (s : InitStep)
  | held (path : Array SubobjectStep) (e : Ast.Expr) (v : Val) (fp : Footprint)

/-- The steps among the slots whose values are not yet evaluated. -/
def InitSlot.pendingSteps : List InitSlot → List InitStep
  | [] => []
  | .step s :: rest => s :: pendingSteps rest
  | .held .. :: rest => pendingSteps rest

/-- The subobject at `path` of an object of type `ty` has a store rule
for an initialiser's value: `Step.initStore`'s (an object of a
non-composite type, or a structure or union not inside a volatile object)
or `Step.initStoreBF`'s (a bit-field). Only such a store's value is
evaluated early (`Step.initEarly`), so that its held value always
reaches the write context of its store (`Step.initSlotsHeld`,
`Step.initSlotsHeldBF`), whose own checks still apply there (`initUB`,
`initAggV`'s `VolIn`, `initBFUB`). -/
def InitStoreOK (T : Target) (cs : Array Composite) (ty : QualType) (path : Array SubobjectStep) : Prop :=
  (∃ off sty, subobject T cs ty path.toList = some (off, sty) ∧
    ∀ c, sty.ty = .composite c → volAbove cs ty path.toList = false) ∨
  ∃ off bf, bfSubobject T cs ty path.toList = some (off, bf)

end VerifiedCC.C
