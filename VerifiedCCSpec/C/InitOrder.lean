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
or a store whose value has been evaluated separately from its write
(`Step.initHoldV`) and is held, with its full expression's footprint,
until the store's turn (`held`). -/
inductive InitSlot where
  | step (s : InitStep)
  | held (path : Array SubobjectStep) (e : Ast.Expr) (v : Val) (fp : Footprint)

/-- The slots not yet processed (`.step` entries: stores whose values
are not yet evaluated, and zero and string steps). -/
def InitSlot.pendingSteps : List InitSlot → List InitStep
  | [] => []
  | .step s :: rest => s :: pendingSteps rest
  | .held .. :: rest => pendingSteps rest

/-- The store at `path` of an object of type `ty` has a destination: a
subobject (`subobject`) or a bit-field (`bfSubobject`). Only such a
store's value is evaluated early (`Step.initEarly`); the restrictions of
its write apply when its turn comes (`Step.initSlotsHeld`,
`Step.initSlotsHeldBF`), so an execution that ends before then is not
lost to them. They are `initUB`, `initBFUB`, and `initAggV`'s `¬ VolIn`,
which defeats the write of a structure or union inside a volatile
object: that store enters its frame at the inherited volatile type
(`inheritVol`), and then a structure value has no write there. A bit-field that `bfSubobject`
does not resolve (a volatile one, or one under a volatile aggregate) has
no destination here, so its value is not evaluated early. -/
def InitStoreOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (ty : QualType) (path : Array SubobjectStep) : Prop :=
  (∃ off sty, subobject T cs es ty path.toList = some (off, sty)) ∨
  ∃ off bf, bfSubobject T cs es ty path.toList = some (off, bf)

end VerifiedCC.C
