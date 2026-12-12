/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof
import VerifiedCC.Spike.Bridge.Proof
import VerifiedCC.Spike.ConstPropProof

/-!
# The spike, end to end

The spike compiler runs constant propagation (`ConstProp.transfProg`), then
code generation (`Codegen.compile`). Its correctness is a chain of three
refinements, composed by `Refines.trans`:

1. the x86 machine running the compiled code refines the flat semantics of
   the optimised program (`CodegenProof.compile_correct`);
2. the flat semantics of the optimised program refines its semantics over
   the provenance memory model, from initial states related by
   `Bridge.InitRel` (`Bridge.bridge`);
3. the optimised program refines the original program over the provenance
   memory model (`ConstProp.transfProg_correct`).

So `spike_correct`: if compiling the optimised program succeeds, the code is
loaded in a process image that matches the unit, and the initial machine
memory is the flat memory of an `InitRel`-related initial state (with the
stack pointer at the top of the image's stack, and the flat layout the one
code generation was proved against), then every behaviour of the machine is
permitted by some behaviour of the original source program.

The bridge's hypotheses already give two of code generation's (the stack is
mapped, and its top does not wrap), so those are not assumed again. The
others line up directly: the same `FloatModel`, the same `Flat.Layout`, and
the bridge's initial stack pointer is the image's `top`.

`tiny_spike_correct` instantiates every hypothesis for a one-function
program with no globals, so the theorem is not vacuous.
-/

namespace VerifiedCC.Spike.EndToEnd

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open VerifiedCC.Spike.CodegenProof
open Kraken (WellFormedLayout)

theorem lookup_transf (fm : FloatModel) (fs : List (String × Func)) (g : String) :
    (fs.map fun (nf : String × Func) => (nf.1, ConstProp.transfFunc fm nf.2)).lookup g =
      (fs.lookup g).map (ConstProp.transfFunc fm) := by
  induction fs with
  | nil => rfl
  | cons nf fs ih =>
    obtain ⟨n, f⟩ := nf
    simp only [List.map_cons, List.lookup_cons]
    cases g == n
    · exact ih
    · rfl

/-- Constant propagation keeps the functions and which are exported. -/
theorem exported_transf (fm : FloatModel) (P : Prog) (f : String) :
    (∃ fn, (ConstProp.transfProg fm P).funcs.lookup f = some fn ∧ fn.exported = true) ↔
      ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true := by
  have : (ConstProp.transfProg fm P).funcs.lookup f = (P.funcs.lookup f).map (ConstProp.transfFunc fm) :=
    lookup_transf fm P.funcs f
  rw [this]
  constructor
  · rintro ⟨fn, h, he⟩
    cases h' : P.funcs.lookup f with
    | none => rw [h'] at h; cases h
    | some fn' => rw [h'] at h; cases h; exact ⟨fn', rfl, he⟩
  · rintro ⟨fn, h, he⟩
    exact ⟨ConstProp.transfFunc fm fn, by rw [h]; rfl, he⟩

/-- Code generation's frame overheads are whole words. -/
theorem frame_aligned {P : Prog} {ga : String → Option Nat} {out : Output} (hc : compile P ga = .ok out)
    (f : String) : out.frame f % VerifiedCC.Spike.blockAlign = 0 := by
  obtain ⟨-, -, -, -, -, hframe, -⟩ := compile_ok hc
  rw [hframe]
  split
  · simp only [FrameInfo.overhead, VerifiedCC.Spike.blockAlign]
    rw [Nat.add_mul_mod_self_left]
  · rfl

/-- **The spike compiler is correct.** If the optimised program
`ConstProp.transfProg fm P` compiles, its code is laid out and loaded in a
process image matching the unit, and the initial machine memory is the flat
memory `f₀` of an initial state related by `InitRel` to the source memory
`m₀` (with stack pointer `I.top`, and the flat layout `L` that code
generation uses), then the machine refines the original program `P`. -/
theorem spike_correct (fm : FloatModel) {P : Prog} {globalAddr : String → Option Nat} {out : Output}
    (hc : compile (ConstProp.transfProg fm P) globalAddr = .ok out) [l : WellFormedLayout out.code] (I : Image)
    (hexe : I.exe = out.code.toExecutable) (hext : ∀ g, I.extArity g = out.externs.lookup g)
    (hexp : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (henv : I.envRet = Codegen.envRet)
    (hcode : I.codeLo ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ I.codeHi ∧
      I.codeHi < 2 ^ 64)
    (hguard : I.guardLo + guardSize ≤ I.stackLo)
    (L : Flat.Layout) (hov : L.overhead = out.frame) (hsl : L.stackLo = I.stackLo)
    (hga : L.globalAddr = globalAddr)
    (s₀ : MachineState) (f₀ : Flat.FMem) (hmem : ∀ a, byte s₀.data.dmem a = f₀ a)
    (hlast : byte s₀.data.dmem (2 ^ 64 - 1) = none)
    (hgu : ∀ a, I.guardLo ≤ a → a < I.stackLo → byte s₀.data.dmem a = none)
    (genv : String → Option BlockId) (m₀ : Mem) (ta : Bridge.TA)
    (hinit : Bridge.InitRel (ConstProp.transfProg fm P) genv L m₀ f₀ I.top ta) :
    Refines (X64.lts I) (.wait s₀ []) (Spike.lts fm P genv) (.wait [] m₀) := by
  have hstack : ∀ a, I.stackLo ≤ a → a < I.top → (byte s₀.data.dmem a).isSome := fun a h1 h2 => by
    rw [hmem]; exact hinit.stackMapped a (hsl ▸ h1) h2
  have hcg := compile_correct fm hc I hexe hext (fun f => (hexp f).trans (exported_transf fm P f).symm) henv hcode
    hguard L hov hsl hga s₀ f₀ hmem hlast hstack hgu hinit.stackPos.2.2
  exact hcg.trans ((Bridge.bridge fm _ genv L m₀ f₀ I.top ta hinit).trans (ConstProp.transfProg_correct fm P genv m₀))

/-! ### The hypotheses are satisfiable -/

theorem transf_tiny (fm : FloatModel) : ConstProp.transfProg fm tinyProg = tinyProg := rfl

/-- The flat memory of `tinyState` and the empty source memory are related. -/
theorem tiny_initRel (fm : FloatModel) :
    Bridge.InitRel (ConstProp.transfProg fm tinyProg) (fun _ => none) tinyFlat Mem.empty
      (byte tinyState.data.dmem) tinyImage.top (fun _ => none) := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  rw [transf_tiny]
  constructor <;> simp [Mem.empty, VerifiedCC.Spike.blockAlign, tinyFlat, tinyImage, tinyProg]
  · intro a h1 h2
    have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · intro g; have := frame_aligned tiny_ok g; simpa [VerifiedCC.Spike.blockAlign] using this

/-- Every hypothesis of `spike_correct` holds for `tinyProg`, with no
globals and the empty source memory. -/
theorem tiny_spike_correct (fm : FloatModel) :
    Refines (X64.lts tinyImage) (.wait tinyState []) (Spike.lts fm tinyProg (fun _ => none)) (.wait [] Mem.empty) := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  have hnone : ∀ a, ¬ (0x11000 ≤ a ∧ a < 0x11000 + 0xF000) → byte tinyState.data.dmem a = none := fun a ha => by
    have := hb a; rw [decide_eq_false ha] at this
    show byte (stackMem 0x11000 0xF000) a = none
    cases h : byte (stackMem 0x11000 0xF000) a with
    | none => rfl
    | some => rw [h] at this; cases this
  have hext : ∀ g, tinyImage.extArity g = tinyOut.externs.lookup g := fun g => by
    have : tinyOut.externs = [] := by decide +kernel
    rw [this]; rfl
  have hexp : ∀ f, tinyImage.exported f ↔ ∃ fn, tinyProg.funcs.lookup f = some fn ∧ fn.exported = true := by
    intro f
    simp only [tinyImage, tinyProg]
    constructor
    · rintro rfl; exact ⟨_, rfl, rfl⟩
    · rintro ⟨fn, h, -⟩
      refine Classical.byContradiction fun hf => ?_
      simp only [List.lookup_cons, List.lookup_nil] at h
      have : (f == "main") = false := by simpa using hf
      rw [this] at h; cases h
  have hsize : Kraken.Program.size tinyOut.code ≤ 0x1000 := by decide +kernel
  have hcode : tinyImage.codeLo ≤ tinyLayout.start.toBitVec.toNat ∧
      tinyLayout.start.toBitVec.toNat + Kraken.Program.size tinyOut.code ≤ tinyImage.codeHi ∧
        tinyImage.codeHi < 2 ^ 64 := by
    rw [tinyLayout_start]; simp only [tinyImage]; omega
  have hguard : tinyImage.guardLo + guardSize ≤ tinyImage.stackLo := by simp only [tinyImage, guardSize]; omega
  have hlast : byte tinyState.data.dmem (2 ^ 64 - 1) = none := hnone _ (by omega)
  have hgu : ∀ a, tinyImage.guardLo ≤ a → a < tinyImage.stackLo → byte tinyState.data.dmem a = none :=
    fun a h1 h2 => hnone a (by simp only [tinyImage] at h1 h2; omega)
  have hc : compile (ConstProp.transfProg fm tinyProg) (fun _ => none) = .ok tinyOut := by
    rw [transf_tiny]; exact tiny_ok
  exact spike_correct (l := tinyLayout) fm hc tinyImage rfl hext hexp rfl hcode hguard tinyFlat rfl rfl rfl
    tinyState _ (fun _ => rfl) hlast hgu _ _ _ (tiny_initRel fm)

end VerifiedCC.Spike.EndToEnd
