/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Layout
import VerifiedCC.C.VolFacts

/-!
# The volatile bytes of a frame's slots

The third volatile flip (docs/design/VOLATILE.md; docs/design/ATOMICS.md,
A5-1c-iii) places the volatile bytes of a function's slots in the flat
machine. A frame's volatile bytes are those of its static slots whose
declared type has a volatile bit there (`C.VolatileAt`, as a block of
the slot's declared type has them, `C.Block.VolatileAt`): byte `j` of
slot `d` at frame offset `o` of a frame with base `B` is the flat byte
`B - o + j`. These are exact, not the slots' whole extents: a byte is
volatile here exactly when the slot's declared type has a volatile bit
there. So the bridge needs no premise that the units' slots have no
volatile bits (as the former `Bridge.ProgOk.slotNoVol` was). Their
agreement with the live blocks (`Bridge/FrameVol.lean`) still uses
facts about the program and the stack: the frame layout's
well-formedness (`FrameLayout.WF`), distinct slot ids
(`Cfg.FuncOk.slotIds`), and the slot instances' declared types
(`ActRel.slotTy`).

`slotVolB` is stated over the frame's data alone (its tables, unit,
slots, layout and base), so that the flat `Cfg` machine
(`Cfg.FAct.volSlotB`) and `Mx` (docs/design/ATOMICS.md, A5-1c-iii-b)
can share one definition.

The test of a byte is classical (`C.VolatileAt` is a property of every
leaf holding the bit, `C.Leaf`), behind a computable test of the type
(`mayVolB`: the type is volatile-qualified at some array level, or holds
a structure or union). A type that fails it has no volatile bit
(`VolFree.tyNoVol_noComp`), so a frame whose slots all fail it
evaluates by `decide`; a type that passes it (an unqualified structure
too) goes to the exact test, which asks for a leaf at the bit and that
every leaf holding it be volatile-qualified.
-/

namespace VerifiedCC.Bridge

open VerifiedCC.IR LeanCFrontend.Ast

/-- The object type a slot of declared type `t` has in an activation of
unit `u` with tables `tb` (`ObjTables.declTy`). -/
def slotObjTy (tb : ObjTables) (u : Nat) (t : QualType) : C.ObjType :=
  { target := tb.target, unit := u, comps := tb.comps, enums := tb.enums, type := t }

theorem declTy_eq_slotObjTy (tb : ObjTables) (u : Nat) (t : QualType) :
    tb.declTy u t = .declared (slotObjTy tb u t) := rfl

/-- A computable test a type with a volatile bit passes: volatile at some
array level (`C.hasVolatile`), or holding a structure or union at its
top level (`C.topComps`), whose members it does not look into. -/
def mayVolB (t : QualType) : Bool := C.hasVolatile t || !(C.topComps t).isEmpty

/-- A type failing `mayVolB` has no volatile bit. -/
theorem tyNoVol_of_mayVolB {cs : Array Composite} {t : QualType} (h : mayVolB t = false) : C.TyNoVol cs t := by
  simp only [mayVolB, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
  exact C.VolFree.tyNoVol_noComp h.1 h.2

/-- Byte `j` of an object of type `O` and `n` bytes holds a volatile bit
(`C.VolatileAt`). -/
noncomputable def volByteB (O : C.ObjType) (n j : Nat) : Bool :=
  mayVolB O.type && @decide (∃ k, C.VolatileAt .empty O n j k) (Classical.propDecidable _)

theorem volByteB_iff {O : C.ObjType} {n j : Nat} : volByteB O n j = true ↔ ∃ k, C.VolatileAt .empty O n j k := by
  unfold volByteB
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    exact @of_decide_eq_true _ (Classical.propDecidable _) h.2
  · intro h
    cases hm : mayVolB O.type
    · obtain ⟨k, hk⟩ := h
      exact absurd hk (tyNoVol_of_mayVolB (cs := O.comps) hm O.target O.unit O.enums n j k)
    · simp only [Bool.true_and]
      exact @decide_eq_true _ (Classical.propDecidable _) h

/-- A type failing `mayVolB` has no volatile byte. -/
theorem volByteB_of_mayVolB {O : C.ObjType} (h : mayVolB O.type = false) (n j : Nat) : volByteB O n j = false := by
  simp [volByteB, h]

/-- **The volatile bytes of a frame's slots**: flat byte `x` is byte `j`
of a slot `d` of `slots` (at its offset `o` in `fl`, below base `base`)
at which a block of the slot's declared type (`slotObjTy tb u d.type`)
and size has a volatile bit (`volByteB`). -/
noncomputable def slotVolB (tb : ObjTables) (u : Nat) (slots : List SlotDecl) (fl : FrameLayout) (base x : Nat) :
    Bool :=
  slots.any fun d => match fl.slotOff d.id with
    | some o => decide (base - o ≤ x ∧ x < base - o + d.size) && volByteB (slotObjTy tb u d.type) d.size (x - (base - o))
    | none => false

theorem slotVolB_iff {tb : ObjTables} {u : Nat} {slots : List SlotDecl} {fl : FrameLayout} {base x : Nat} :
    slotVolB tb u slots fl base x = true ↔ ∃ d ∈ slots, ∃ o, fl.slotOff d.id = some o ∧ base - o ≤ x ∧
      x < base - o + d.size ∧ ∃ k, C.VolatileAt .empty (slotObjTy tb u d.type) d.size (x - (base - o)) k := by
  unfold slotVolB
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, h⟩
    split at h
    · rename_i o ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨d, hd, o, ho, h.1.1, h.1.2, volByteB_iff.1 h.2⟩
    · cases h
  · rintro ⟨d, hd, o, ho, h1, h2, hv⟩
    refine ⟨d, hd, ?_⟩
    rw [ho]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, volByteB_iff.2 hv⟩

/-- Slots none of whose types passes `mayVolB` have no volatile byte. -/
theorem slotVolB_of_mayVolB {tb : ObjTables} {u : Nat} {slots : List SlotDecl} {fl : FrameLayout} {base : Nat}
    (h : ∀ d ∈ slots, mayVolB d.type = false) (x : Nat) : slotVolB tb u slots fl base x = false := by
  cases hv : slotVolB tb u slots fl base x
  · rfl
  · obtain ⟨d, hd, o, -, -, -, k, hk⟩ := slotVolB_iff.1 hv
    exact absurd hk (tyNoVol_of_mayVolB (cs := tb.comps) (h d hd) _ _ _ _ _ _)

end VerifiedCC.Bridge
