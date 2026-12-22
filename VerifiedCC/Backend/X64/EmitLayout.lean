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

/-- The layout's extents of the objects some unit declares as an array of
unknown length (`Bridge.FlatLayout.ext`): each label of `F.incs`, by its
symbol of external linkage, with its effective extent
(`Target.Open.effObjs`): the declared size if some declaration gives one
(`F.objs`, which counts unused declarations too), else the size of its
selected object symbol (`Target.Open.symSize`). A used `int a[];` beside
another unit's `int a[3];` has the extent 12, the declared size. -/
def Emit.extOf (L : Link.Linked) (F : Target.Open.Iface) : List (C.Sym × Nat) :=
  F.incs.filterMap fun (l, _) => ((Target.Open.effObjs L F).lookup l).map (⟨none, l⟩, ·)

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
    (s, n) ∈ Emit.extOf L F ↔ ∃ l e, s = ⟨none, l⟩ ∧ (l, e) ∈ F.incs ∧
      (Target.Open.effObjs L F).lookup l = some n := by
  unfold Emit.extOf
  simp only [List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨l, e⟩, hm, m, hl, rfl, rfl⟩
    exact ⟨l, e, rfl, hm, hl⟩
  · rintro ⟨l, e, rfl, hm, hl⟩
    exact ⟨(l, e), hm, n, hl, rfl, rfl⟩

theorem Emit.mem_layout_ext {L : Link.Linked} {objs : List Obj} {st : Link.Linked.Stack} {F : Target.Open.Iface}
    {s : C.Sym} {n : Nat} :
    (s, n) ∈ (Emit.layout L objs st F).ext ↔ ∃ l e, s = ⟨none, l⟩ ∧ (l, e) ∈ F.incs ∧
      (Target.Open.effObjs L F).lookup l = some n :=
  Emit.mem_extOf

end VerifiedCC.Backend.X64
