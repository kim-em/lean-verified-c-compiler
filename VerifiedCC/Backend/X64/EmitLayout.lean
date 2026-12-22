/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Emit
import VerifiedCCSpec.Target.X64.Open

/-!
# The flat layout of a link of emitted units

`Emit.layout`: the layout (`Bridge.FlatLayout`) the back end's proofs run
`Mx` and the flat semantics under, built from a link of emitted units and
the interface it is loaded with. It is a proof-side definition: the
compiler never builds it, so it lives apart from `Emit.lean`, whose
importers need not see the target's open process (`Target.Open`).
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.Target

/-- The open process's selected object symbol size (`Target.Open.symSize`)
is the link model's (`Link.Linked.objSymSize`, which sizes the extents
`Link.link`'s read-only checks take, `Link.Linked.writableSize`). -/
theorem Emit.symSize_eq_objSymSize (L : Link.Linked) : Target.Open.symSize L = L.objSymSize := rfl

/-- The layout's extents of the objects every unit declares as arrays of
unknown length (`Bridge.FlatLayout.ext`): each such object of `F.incs`
with no entry in `F.objs`, by its symbol of external linkage, with the
size of its selected object symbol (`Target.Open.symSize`; the
second part of `Target.Open.effObjs`). -/
def Emit.extOf (L : Link.Linked) (F : Target.Open.Iface) : List (C.Sym × Nat) :=
  F.incs.filterMap fun (l, _) => if F.objs.any (·.1 == l) then none else (Target.Open.symSize L l).map (⟨none, l⟩, ·)

/-- The flat layout of a linked program built from emitted units, loaded
with interface `F`: symbols at their linked addresses, each function's
frame as emission laid it out, the loader's stack, and the volatile
ranges the boundary relation uses (`Target.Open.volRangesOf`: each
volatile object of `F` at its label's address; volatile part (c),
c-1c-iii), so that the source's ordinary accesses refuse the bytes the
boundary does. -/
def Emit.layout (L : Link.Linked) (objs : List Obj) (st : Link.Linked.Stack) (F : Target.Open.Iface) :
    Bridge.FlatLayout where
  symAddr s := (Emit.symName objs s).bind fun n => (L.addr n).map (·.toBitVec.toNat)
  frame := Emit.frameOfSym objs
  stackLo := st.stackLo
  top := st.top
  vols := Target.Open.volRangesOf L st F
  ext := Emit.extOf L F

theorem Emit.mem_extOf {L : Link.Linked} {F : Target.Open.Iface} {s : C.Sym} {n : Nat} :
    (s, n) ∈ Emit.extOf L F ↔ ∃ l e, s = ⟨none, l⟩ ∧ (l, e) ∈ F.incs ∧ F.objs.any (·.1 == l) = false ∧
      Target.Open.symSize L l = some n := by
  unfold Emit.extOf
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨⟨l, e⟩, hm, h⟩
    by_cases ho : F.objs.any (·.1 == l) = true
    · simp [ho] at h
    · simp only [ho, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨m, hm', rfl, rfl⟩ := h
      exact ⟨l, e, rfl, hm, Bool.eq_false_iff.2 ho, hm'⟩
  · rintro ⟨l, e, rfl, hm, ho, hs⟩
    exact ⟨(l, e), hm, by simp [ho, hs]⟩

theorem Emit.mem_layout_ext {L : Link.Linked} {objs : List Obj} {st : Link.Linked.Stack} {F : Target.Open.Iface}
    {s : C.Sym} {n : Nat} :
    (s, n) ∈ (Emit.layout L objs st F).ext ↔ ∃ l e, s = ⟨none, l⟩ ∧ (l, e) ∈ F.incs ∧
      F.objs.any (·.1 == l) = false ∧ Target.Open.symSize L l = some n :=
  Emit.mem_extOf

end VerifiedCC.Backend.X64
