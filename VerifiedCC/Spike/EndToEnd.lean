/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof
import VerifiedCC.Spike.Bridge.Proof
import VerifiedCC.Spike.ConstPropProof
import VerifiedCC.Spike.Progress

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

Refinement alone allows a target behaviour `.stuck tr` matched by an equal
source behaviour. `spike_no_stuck` closes that gap: the source never gets
stuck (`Spike.no_stuck`), so every target behaviour is permitted by a source
behaviour that is not `.stuck`, and a target that gets stuck does so only
after a prefix of its trace after which the source reaches undefined
behaviour or the environment breaks its contract.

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
process image matching the unit, the initial machine state satisfies the
loader assumption `Loaded`, and the initial machine memory is the flat
memory `f₀` of an initial state related by `InitRel` to the source memory
`m₀` (with stack pointer `I.top`, and the flat layout `L` that code
generation uses), then the machine refines the original program `P`.

As for every refinement here, a behaviour in which the environment breaks
its contract permits anything after it. That includes an environment that
accesses an address it guessed from bytes of a pointer it only partly read:
the source has an execution in which the guess misses, whatever the target
did (docs/design/MEMORY-SPIKE.md, *Guessed addresses*).

First-use disambiguation of an ambiguous pointer (TS 6010) is by the
unit's uses only: the environment's accesses carry addresses, not
provenance, and resolve no ambiguity (*The environment's uses*). So after
an environment access to the upper candidate the unit's copy may still
select the lower one, which is defined here. This defines more than C
does, so it only strengthens the guarantee.

An external function that diverges without calling back is outside the
theorem: a pending `wait` state steps only by an environment event
(`extRet`, `callIn`), with no silent step, so such an environment has no
execution in either semantics. Covering it waits for the external-contract
format (PLAN.md, *External functions*; docs/TRUST.md).

**Supported domain: the unit dereferences only its own memory**
(twenty-second review; PLAN.md, *Undefined behaviour must be justified*,
an explicit restriction of the supported source domain). The source memory
holds only the unit's objects: initially its globals (`InitRel.onlyGlobals`),
later its locals. Memory the environment owns, such as a live static
buffer of its own, has no block there. So when the environment passes the
integer address of such a buffer to a callback (`callIn`) or returns it
(`extRet`), and the unit casts it to a pointer and dereferences it, the
target accesses the buffer while the source access has no block and is
undefined: from that point the theorem permits any target behaviour, and
says nothing about such a use. Programs in the supported domain access
environment memory only through external calls. -/
theorem spike_correct (fm : FloatModel) {P : Prog} {globalAddr : String → Option Nat} {out : Output}
    (hc : compile (ConstProp.transfProg fm P) globalAddr = .ok out) [l : WellFormedLayout out.code] (I : Image)
    (hexe : I.exe = out.code.toExecutable) (hext : ∀ g, I.extArity g = out.externs.lookup g)
    (hexp : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (henv : I.envRet = Codegen.envRet)
    (hcode : ∃ r ∈ I.code, r.1 ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ r.2)
    (hguard : I.guardLo + guardSize ≤ I.stackLo) (hro : I.readOnly = [])
    (L : Flat.Layout) (hov : L.overhead = out.frame) (hsl : L.stackLo = I.stackLo)
    (hga : L.globalAddr = globalAddr)
    (s₀ : MachineState) (hload : Loaded I s₀) (f₀ : Flat.FMem) (hmem : ∀ a, byte s₀.data.dmem a = f₀ a)
    (genv : String → Option BlockId) (m₀ : Mem) (ta : Bridge.TA)
    (hinit : Bridge.InitRel (ConstProp.transfProg fm P) genv L m₀ f₀ I.top ta) :
    Refines (X64.lts I) (.wait s₀ []) (Spike.lts fm P genv) (.wait [] m₀) := by
  have hcg := compile_correct fm hc I hexe hext (fun f => (hexp f).trans (exported_transf fm P f).symm) henv hcode
    hguard hro L hov hsl hga s₀ hload f₀ hmem
  exact hcg.trans ((Bridge.bridge fm _ genv L m₀ f₀ I.top ta hinit).trans (ConstProp.transfProg_correct fm P genv m₀))

/-- The bridge's initial memory is well formed. Every block is a global's
(`onlyGlobals`, `onlyDeclared`), of the global's size (`declared`), which
is positive (`positive`). -/
theorem initRel_wf {P : Prog} {genv : String → Option BlockId} {L : Flat.Layout} {m₀ : Mem} {f₀ : Flat.FMem}
    {sp₀ : Nat} {ta : Bridge.TA} (h : Bridge.InitRel P genv L m₀ f₀ sp₀ ta) : m₀.WF := by
  have hI := h.inv
  refine ⟨fun b hb => ?_, fun b blk hb ha => (hI.aliveIff b blk hb).1 ha, fun b blk hb _ => ?_, _, hI.consistent⟩
  · cases h' : m₀.blocks b with
    | none => rfl
    | some _ => exact absurd ((hI.alloc b).1 (by simp [h'])) (Nat.not_lt.2 hb)
  · obtain ⟨name, hn⟩ := h.onlyGlobals b (by simp [hb])
    obtain ⟨g, hg, rfl⟩ := h.onlyDeclared name b hn
    obtain ⟨b', blk', hb', hblk', hsz, -⟩ := h.declared g hg
    rw [hn] at hb'; cases hb'
    rw [hb] at hblk'; cases hblk'
    rw [hsz]; exact h.positive g hg

/-- **No unexpected stuck states.** Under the hypotheses of `spike_correct`,
every behaviour of the machine is permitted by a behaviour of the original
program that is not `.stuck` (the source never gets stuck,
`Spike.no_stuck`). Hence a machine behaviour `.stuck tr` is only possible
when the source, after a prefix `tr'` of `tr`, reaches undefined behaviour
or an environment contract violation (`BadAfter`).

The supported domain is that of `spike_correct`: a dereference by the unit
of memory the environment owns (the integer address of a live static
buffer of the environment, passed to a callback or returned) is undefined
in the source, which has no block for it (`InitRel.onlyGlobals`), so such a
`.stuck` (or any other) target behaviour after it is permitted
(twenty-second review). -/
theorem spike_no_stuck (fm : FloatModel) {P : Prog} {globalAddr : String → Option Nat} {out : Output}
    (hc : compile (ConstProp.transfProg fm P) globalAddr = .ok out) [l : WellFormedLayout out.code] (I : Image)
    (hexe : I.exe = out.code.toExecutable) (hext : ∀ g, I.extArity g = out.externs.lookup g)
    (hexp : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (henv : I.envRet = Codegen.envRet)
    (hcode : ∃ r ∈ I.code, r.1 ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ r.2)
    (hguard : I.guardLo + guardSize ≤ I.stackLo) (hro : I.readOnly = [])
    (L : Flat.Layout) (hov : L.overhead = out.frame) (hsl : L.stackLo = I.stackLo)
    (hga : L.globalAddr = globalAddr)
    (s₀ : MachineState) (hload : Loaded I s₀) (f₀ : Flat.FMem) (hmem : ∀ a, byte s₀.data.dmem a = f₀ a)
    (genv : String → Option BlockId) (m₀ : Mem) (ta : Bridge.TA)
    (hinit : Bridge.InitRel (ConstProp.transfProg fm P) genv L m₀ f₀ I.top ta) :
    (∀ bt, Behaves (X64.lts I) (.wait s₀ []) bt →
      ∃ bs, Behaves (Spike.lts fm P genv) (.wait [] m₀) bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr) ∧
    (∀ tr, Behaves (X64.lts I) (.wait s₀ []) (.stuck tr) →
      ∃ tr', tr' <+: tr ∧ BadAfter (Spike.lts fm P genv) (.wait [] m₀) tr') := by
  have href := spike_correct fm hc I hexe hext hexp henv hcode hguard hro L hov hsl hga s₀ hload f₀ hmem genv m₀ ta hinit
  have hns := Spike.no_stuck fm P genv (initRel_wf hinit)
  have h₁ : ∀ bt, Behaves (X64.lts I) (.wait s₀ []) bt →
      ∃ bs, Behaves (Spike.lts fm P genv) (.wait [] m₀) bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr := by
    intro bt hbt
    obtain ⟨bs, hbs, himp⟩ := href bt hbt
    exact ⟨bs, hbs, himp, fun tr e => hns tr (e ▸ hbs)⟩
  refine ⟨h₁, fun tr hbt => ?_⟩
  obtain ⟨bs, hbs, himp, hnst⟩ := h₁ _ hbt
  rcases himp with e | ⟨tr', hb | hb, hp⟩ | ⟨_, e, _⟩
  · exact absurd e.symm (hnst tr)
  · subst hb; exact ⟨tr', hp, .inl hbs⟩
  · subst hb; exact ⟨tr', hp, .inr hbs⟩
  · cases e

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
  have hc : compile (ConstProp.transfProg fm tinyProg) (fun _ => none) = .ok tinyOut := by
    rw [transf_tiny]; exact tiny_ok
  exact spike_correct (l := tinyLayout) fm hc tinyImage rfl tiny_ext tiny_exp rfl tiny_code tiny_guard rfl tinyFlat
    rfl rfl rfl tinyState tiny_loaded _ (fun _ => rfl) _ _ _ (tiny_initRel fm)

end VerifiedCC.Spike.EndToEnd
