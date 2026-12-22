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

/-- The listed objects that musl 1.2.5's loader reads or writes through a
slot before it hands control to the program. -/
def preHandoffData : List Label := ["__environ"]

end VerifiedCC.Target.Link
