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

/-- One middle-end pass's outcomes on a unit's functions
(docs/design/OPT.md, section 2.3, *Reporting*; F6): how many it changed,
left unchanged, and refused (a fallback to the input). Test
instrumentation: no theorem says the counts tally the runs that produced
the bodies (docs/TRUST.md). -/
structure PassCount where
  /-- The pass's name (`Opt.Pass.name`). -/
  name : String
  changed : Nat := 0
  noChange : Nat := 0
  fallback : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A compiled unit, as the compiler produces it. -/
structure Obj extends Object where
  /-- The frame of each function the unit defines, by its label
  (`Emit.layout` reads them). -/
  frames : List (String × Bridge.FrameLayout)
  /-- The unit's tag (`Opts.unitTag`): its internal symbols are labelled
  `tag.name`. -/
  tag : String
  /-- The outcome counts of each middle-end pass the unit's level ran, in
  the order they ran (`Opt.run`); `--time-report` prints them. Emission
  leaves it empty and the pipeline fills it (`Backend.report`). -/
  passes : List PassCount := []
  /-- The labels of the sections are distinct (`emit` checks it), so
  a definition's label is in one section only. -/
  labelsNodup : (toObject.sections.flatMap fun s => s.dirs.filterMap fun d => match d.directive with
    | .label l => some l
    | _ => none).Nodup

/-- `obj` with the middle end's outcome counts `cs`, one
`(pass, changed, noChange, fallback)` per pass run (`Backend.report`). -/
def Obj.withPasses (obj : Obj) (cs : List (String × Nat × Nat × Nat)) : Obj :=
  { obj with passes := cs.map fun (n, c, u, f) => { name := n, changed := c, noChange := u, fallback := f } }

/-- `obj` with its outcome counts dropped: what emission gave
(`Compile.compileBare`). -/
def Obj.strip (obj : Obj) : Obj := { obj with passes := [] }

theorem Obj.strip_withPasses {obj : Obj} (h : obj.passes = []) (cs : List (String × Nat × Nat × Nat)) :
    (obj.withPasses cs).strip = obj := by
  cases obj; cases h; rfl

/-- The placements of the objects' sections at `bases`: each section's
alignment with its base (`LinkCheck.alignErrors` checks them). -/
def Obj.placements (objs : List Obj) (bases : List (List Nat)) : List (Nat × Nat) :=
  (objs.zip bases).flatMap fun (o, b) => (o.sections.zip b).map fun (s, base) => (s.align, base)

end VerifiedCC.Backend.X64
