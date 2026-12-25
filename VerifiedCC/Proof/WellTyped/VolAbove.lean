/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Comps

/-!
# No volatile enclosing object in an object of the slice (`C.volAbove`)

`Typed.initStep` checks a zero step's subobject with `!C.volAbove`, and
a store's with `!C.inheritsVol`. The typing proof needs exactly that no
enclosing object along the path is volatile; Progress then builds
`C.Step.initZero` and `C.Step.initStore` at the declared type. An object of the slice (`Proof.WellTyped.Init`'s
`Good`) has no volatile member at any depth (`NoVolM`), so no enclosing
object along any path is volatile (`volAbove_noVolM`).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Frontend.Slice

/-! ### No volatile member at any depth -/

/-- Every structure or union that `t` holds by value, at any depth,
exists and has members without a volatile part (`C.hasVolatile`). -/
def NoVolM (cs : Array Composite) (t : QualType) : Prop :=
  ∀ c, QualType.heldComp? t = some c → ∀ c', Reach cs c c' →
    ∃ d, cs[c']? = some d ∧ ∀ m ∈ d.members.toList, C.hasVolatile m.type = false

theorem memberOf_mem {cs : Array Composite} {c i : Nat} {d : Composite} {mb : Member} (hd : cs[c]? = some d)
    (h : C.memberOf cs c i = some mb) : mb ∈ d.members.toList := by
  simp only [C.memberOf, hd] at h
  exact Array.mem_toList_iff.2 (Array.mem_of_getElem? h)

/-- A member of a structure or union held by a type of `NoVolM` has no
volatile part of its own and is of `NoVolM`. -/
theorem NoVolM.member {cs : Array Composite} {c : Nat} {q : Quals} {w : Option String} {i : Nat} {mb : Member}
    (h : NoVolM cs ⟨.composite c, q, w⟩) (hm : C.memberOf cs c i = some mb) :
    C.hasVolatile mb.type = false ∧ NoVolM cs mb.type := by
  obtain ⟨d, hd, hmv⟩ := h c rfl c (.refl c)
  have hmem := memberOf_mem hd hm
  refine ⟨hmv mb hmem, fun c' hc' c'' hr => h c rfl c'' (.step ⟨d, hd, mb, hmem, hc'⟩ hr)⟩

theorem NoVolM.elem {cs : Array Composite} {e : QualType} {n : ArrayLen} {q : Quals} {w : Option String}
    (h : NoVolM cs ⟨.array e n, q, w⟩) : NoVolM cs e :=
  fun c hc => h c (by simpa [QualType.heldComp?, CType.heldComp?] using hc)

/-- **No enclosing object of a `NoVolM` type without a volatile part of
its own is volatile** (`C.volAbove`). -/
theorem volAbove_noVolM {cs : Array Composite} :
    ∀ (path : List SubobjectStep) (ty : QualType), C.hasVolatile ty = false → NoVolM cs ty → C.volAbove cs ty path = false
  | [], _, _, _ => by simp [C.volAbove]
  | s :: rest, ⟨t, q, w⟩, hv, hn => by
    have hq : q.volatile = false := by
      unfold C.hasVolatile at hv; simp only [Bool.or_eq_false_iff] at hv; exact hv.1
    cases t <;> cases s
    all_goals try simp only [C.volAbove, hq, Bool.false_or]
    case array.element e n i =>
      unfold C.hasVolatile at hv; simp only [Bool.or_eq_false_iff] at hv
      exact volAbove_noVolM rest e hv.2 hn.elem
    case composite.member c c' i =>
      split
      · rename_i mb hmb
        obtain ⟨h1, h2⟩ := hn.member hmb
        exact volAbove_noVolM rest mb.type h1 h2
      · rfl

end VerifiedCC.Proof.WellTyped
