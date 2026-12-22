/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link

/-!
# A program and its shared libraries as one link

The process that the dynamic loader starts is modelled as one link
(`Link.link`) of every image's components, placed at the addresses where
the loader maps them, in lookup order (docs/design/MUSL-SHARED.md, section
5.4, T-S1; ledger 195, SQ2 (b) and SQ3 (a)). Between images, a definition
of a name that an earlier image also defines *loses*: the loader binds
every dynamic reference to the earlier one. The joint theorem admits only
programs in which a losing image binds none of its references to the name
inside itself, so the link only has to demote each losing definition to
weak (`demoteLosers`). Resolution then keeps the earliest image's
definition, as `C.Linked.demoteLosers` does on the source side.

`preHandoffData` lists the listed objects of musl's dynamic list that the
loader's pre-handoff closure reads or writes through a slot
(`scripts/musl_shared_inventory.py`, `pre_handoff.data_symbols`, on the
pinned musl 1.2.5). The joint theorem refuses a program in which an image
other than `libc.so` defines one of them, so the loader's accesses to
them before the handoff and after it reach the same object.
-/

namespace VerifiedCC.Target.Link

/-- **Each losing definition demoted to weak**: the definition of `d.name`
in component `j` (in image `img j`) loses when a component of an earlier
image defines the same name. -/
def demoteLosers (img : Nat → Nat) (cs : List Component) : List Component :=
  cs.zipIdx.map fun (c, j) =>
    { c with defs := c.defs.map fun d =>
        if cs.zipIdx.any (fun (c', k) => decide (img k < img j) && c'.defs.any (·.name == d.name)) then
          { d with weak := true }
        else d }

/-- **The components of loaded object `i`**: every piece of `cs` marked
as of object `i` (`Piece.image`), so that the link checks each object's
layout on its own (`Linked.wfErrors`, `Linked.imageErrors`) and gives
each its own code range (`Linked.toImage`). -/
def inImage (i : Nat) (cs : List Component) : List Component :=
  cs.map fun c => { c with pieces := c.pieces.map fun p => { p with image := i } }

/-- **One image's own link binds each name once**: among the components
of one image, at most one strong definition of each name, and no common
request of a name that another component of the image defines. The
joint link's demotion makes a losing image's definitions weak, so a
duplicate inside that image would otherwise reach no `multiplyDefined`. -/
def imageOwnOK (cs : List Component) : Bool :=
  let ds := cs.flatMap (·.defs)
  let strong := (ds.filter fun d => !d.weak).map (·.name)
  strong.Nodup && ds.all fun d => d.form == .regular || (ds.filter (·.name == d.name)).length == 1

/-- Two images define no common name both ways: a name that a component
of one image requests as common has no definition in a component of the
other (`Link.link` treats a common request as a definition, and binding
across images has no rule for commons). -/
def noCommonAcross (as bs : List Component) : Bool :=
  let da := as.flatMap (·.defs)
  let db := bs.flatMap (·.defs)
  (da.all fun d => d.form == .regular || !db.any (·.name == d.name)) &&
    (db.all fun d => d.form == .regular || !da.any (·.name == d.name))

/-- The listed objects that musl 1.2.5's loader reads or writes through a
slot before it hands control to the program. -/
def preHandoffData : List Label := ["__environ"]

end VerifiedCC.Target.Link
