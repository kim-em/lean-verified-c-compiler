/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.EndToEnd
import VerifiedCCSpec.Target.X64.Link

/-!
# The single-unit theorems as linked programs

The milestone-2 theorems are about a process image whose executable is the
unit's laid-out code, stubs included. That image is the image of the
linked program `Link.Linked.single` (one `.text` piece), so the theorems
are the special case of a linked program with one unit and no foreign
pieces: `compile_correct_single` and `spike_correct_single` restate
`CodegenProof.compile_correct` and `EndToEnd.spike_correct` for it, with
the image's code range, externals, exported functions, return label and
read-only data (none) all given by the linked program
(`Link.single_exe`, `Link.single_code`, `Link.single_readOnly`).
-/

namespace VerifiedCC.Spike.LinkedSingle

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Spike
open VerifiedCC.Spike.Codegen VerifiedCC.Spike.CodegenProof
open Kraken (WellFormedLayout)

/-- **Code generation is correct, for the unit as a linked program**: the
image of `Linked.single` (the unit's code, with its externals and the
environment's return as stubs, and the exported functions `exps`) refines
the flat semantics, under the loader assumption of that image. -/
theorem compile_correct_single (fm : FloatModel) {P : Prog} {globalAddr : String → Option Nat} {out : Output}
    (hc : compile P globalAddr = .ok out) [l : WellFormedLayout out.code] (exps : List Label)
    (hexp : ∀ f, f ∈ exps ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (st : Linked.Stack) (hguard : st.guardLo + guardSize ≤ st.stackLo)
    (L : Flat.Layout) (hov : L.overhead = out.frame) (hsl : L.stackLo = st.stackLo)
    (hga : L.globalAddr = globalAddr) (s₀ : MachineState)
    (hload : Loaded ((Linked.single out.code out.externs exps Codegen.envRet).toImage st) s₀)
    (f₀ : Flat.FMem) (hmem : ∀ a, byte s₀.data.dmem a = f₀ a) :
    Refines (X64.lts ((Linked.single out.code out.externs exps Codegen.envRet).toImage st)) (.wait s₀ [])
      (Flat.lts fm P L) (.wait [] f₀ st.top) := by
  have hcd := single_code out.code out.externs exps Codegen.envRet st
  exact compile_correct fm hc _ (single_exe out.code out.externs exps Codegen.envRet) (fun _ => rfl) hexp rfl
    ⟨(l.start.toBitVec.toNat, l.start.toBitVec.toNat + Kraken.Program.size out.code),
      by rw [hcd]; exact List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩ hguard
    (single_readOnly out.code out.externs exps Codegen.envRet st) L hov hsl hga s₀ hload f₀ hmem

/-- **The spike, end to end, for the unit as a linked program**
(`EndToEnd.spike_correct` for the image of `Linked.single`). -/
theorem spike_correct_single (fm : FloatModel) {P : Prog} {globalAddr : String → Option Nat} {out : Output}
    (hc : compile (ConstProp.transfProg fm P) globalAddr = .ok out) [l : WellFormedLayout out.code]
    (exps : List Label) (hexp : ∀ f, f ∈ exps ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (st : Linked.Stack) (hguard : st.guardLo + guardSize ≤ st.stackLo)
    (L : Flat.Layout) (hov : L.overhead = out.frame) (hsl : L.stackLo = st.stackLo)
    (hga : L.globalAddr = globalAddr) (s₀ : MachineState)
    (hload : Loaded ((Linked.single out.code out.externs exps Codegen.envRet).toImage st) s₀)
    (f₀ : Flat.FMem) (hmem : ∀ a, byte s₀.data.dmem a = f₀ a)
    (genv : String → Option BlockId) (m₀ : Mem) (ta : Bridge.TA)
    (hinit : Bridge.InitRel (ConstProp.transfProg fm P) genv L m₀ f₀ st.top ta) :
    Refines (X64.lts ((Linked.single out.code out.externs exps Codegen.envRet).toImage st)) (.wait s₀ [])
      (Spike.lts fm P genv) (.wait [] m₀) := by
  have hcd := single_code out.code out.externs exps Codegen.envRet st
  exact EndToEnd.spike_correct fm hc _ (single_exe out.code out.externs exps Codegen.envRet) (fun _ => rfl) hexp rfl
    ⟨(l.start.toBitVec.toNat, l.start.toBitVec.toNat + Kraken.Program.size out.code),
      by rw [hcd]; exact List.mem_singleton_self _, Nat.le_refl _, Nat.le_refl _⟩ hguard
    (single_readOnly out.code out.externs exps Codegen.envRet st) L hov hsl hga s₀ hload f₀ hmem genv m₀ ta hinit

end VerifiedCC.Spike.LinkedSingle
