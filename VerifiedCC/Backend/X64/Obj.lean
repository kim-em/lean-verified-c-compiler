/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCC.Bridge.Layout

/-!
# The compiler's output

`Obj` is the specification's object interface `Object`
(`VerifiedCCSpec/Target/X64/Obj.lean`: the asm library's checked program,
its sections and symbol definitions, what the statements read) extended
with what only the compiler's proofs read: the unit's frames and its tag.
The statements are about `Compile.compileObj`, the compiler with the
extension forgotten (`Obj.toObject`).

Owner: lane E (fields), lane F (uses).
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.Target

/-- A compiled unit, as the compiler produces it. -/
structure Obj extends Object where
  /-- The frame of each function the unit defines, by its label
  (`Emit.layout` reads them). -/
  frames : List (String × Bridge.FrameLayout)
  /-- The unit's tag (`Opts.unitTag`): its internal symbols are labelled
  `tag.name`. -/
  tag : String

/-- The placements of the objects' sections at `bases`: each section's
alignment with its base (`LinkCheck.alignErrors` checks them). -/
def Obj.placements (objs : List Obj) (bases : List (List Nat)) : List (Nat × Nat) :=
  (objs.zip bases).flatMap fun (o, b) => (o.sections.zip b).map fun (s, base) => (s.align, base)

end VerifiedCC.Backend.X64
