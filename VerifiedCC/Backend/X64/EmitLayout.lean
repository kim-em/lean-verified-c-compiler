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

end VerifiedCC.Backend.X64
