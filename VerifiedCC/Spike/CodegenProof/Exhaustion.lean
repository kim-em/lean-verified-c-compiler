/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Guard
import VerifiedCC.Spike.CodegenProof.Trace
import VerifiedCC.Spike.EndToEnd

/-!
# Stack exhaustion, end to end

`probe_guard` (`CodegenProof/Guard.lean`) starts at the probe with `rsp`
already in the guard. Here the whole run starts from a loaded, waiting
state (ninth review): the environment calls (`callIn`) the compiled
`main` with too little stack left for its frame, `main`'s prologue moves
`rsp` into the guard, and its probe faults. The target's behaviour is
`fault [callIn main [5] []]` (`spill_exhausts`).

PLAN.md, *Finite stack*: the refinement theorem allows a target trace to
end in such a fault only after a prefix that matches a source trace.
`spill_exhaustion_end_to_end` checks this for the run: the source
program has an execution with the trace `callIn main [5] []`
(`spill_source_prefix`), every source behaviour with that prefix accepts
the fault (`Beh.Improves`), and `spike_correct` gives a source behaviour
that accepts it.

The program is `long main(long a) { return a; }`, whose frame (24 bytes,
the prologue `sub rsp, 16` and the return address) does not fit when the
environment calls it with `rsp = stackLo + 8`, the lowest stack pointer it
may choose.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- `long main(long a) { return a; }`, exported. -/
def spillProg : Prog :=
  { funcs := [("main", { params := ["a"], body := .ret (.var "a"), exported := true })], globals := [] }

theorem transf_spill (fm : FloatModel) : ConstProp.transfProg fm spillProg = spillProg := rfl

theorem spill_compiles : (compile spillProg (fun _ => none)).toBool = true := by decide +kernel

def spillOut : Output :=
  match compile spillProg (fun _ => none) with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem spill_ok : compile spillProg (fun _ => none) = .ok spillOut := by
  have h := spill_compiles
  unfold spillOut
  revert h
  cases compile spillProg (fun _ => none) with
  | ok o => intro _; rfl
  | error e => intro h; cases h

abbrev spillCode : Code := spillOut.code

instance spillLayout : WellFormedLayout spillCode where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The address space of `tinyImage`: code `[0x1000, 0x2000)`, guard
`[0x10000, 0x11000)`, stack `[0x11000, 0x20000)`. -/
def spillImage : Image where
  exe := spillCode.toExecutable
  extArity := fun _ => none
  exported := fun f => f = "main"
  envRet := Codegen.envRet
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

def spillFlat : Flat.Layout where
  stackLo := 0x11000
  globalAddr := fun _ => none
  overhead := spillOut.frame

/-- The loaded state is `tinyState`: the stack mapped, nothing else. -/

theorem spill_ext : ∀ g, spillImage.extArity g = spillOut.externs.lookup g := fun g => by
  have : spillOut.externs = [] := by decide +kernel
  rw [this]; rfl

theorem spill_exp : ∀ f, spillImage.exported f ↔ ∃ fn, spillProg.funcs.lookup f = some fn ∧ fn.exported = true := by
  intro f
  simp only [spillImage, spillProg]
  constructor
  · rintro rfl; exact ⟨_, rfl, rfl⟩
  · rintro ⟨fn, h, -⟩
    refine Classical.byContradiction fun hf => ?_
    simp only [List.lookup_cons, List.lookup_nil] at h
    have : (f == "main") = false := by simpa using hf
    rw [this] at h; cases h

theorem spill_code : ∃ r ∈ spillImage.code, r.1 ≤ spillLayout.start.toBitVec.toNat ∧
    spillLayout.start.toBitVec.toNat + Kraken.Program.size spillOut.code ≤ r.2 := by
  have hsize : Kraken.Program.size spillOut.code ≤ 0x1000 := by decide +kernel
  have hs : spillLayout.start.toBitVec.toNat = 0x1000 := by decide
  refine ⟨(0x1000, 0x2000), List.mem_singleton_self _, ?_⟩
  rw [hs]; omega

theorem spill_loaded : Loaded spillImage tinyState :=
  have h := tiny_loaded
  ⟨h.code, h.codeHi, h.codeDisjoint, h.guard, h.stack, h.top, h.last, h.codeSep, h.order,
    boundary_of_compile (l := spillLayout) spill_ok rfl spill_ext spill_exp rfl
      (by obtain ⟨r, hr, h1, h2⟩ := spill_code; exact ⟨r, hr, h1, h2, h.codeHi r hr⟩),
    extent_of_compile (l := spillLayout) rfl spill_code h.canonical.1, labels_of_compile (l := spillLayout) spill_ok rfl,
    h.canonical, h.readOnly, h.stackAlign⟩

theorem spill_guard : spillImage.guardLo + guardSize ≤ spillImage.stackLo := by
  simp only [spillImage, guardSize]; omega

theorem spill_good : Good spillImage spillCode := by
  obtain ⟨_, hS⟩ := setup_of_compile (l := spillLayout) (L := spillFlat) spill_ok (I := spillImage) rfl spill_ext
    spill_exp rfl (by obtain ⟨r, hr, h1, h2⟩ := spill_code; exact ⟨r, hr, h1, h2, spill_loaded.codeHi r hr⟩) spill_guard (by decide) (fun _ => rfl) rfl rfl rfl
  exact hS.good

/-! ### The target faults after `callIn main` -/

/-- The environment's stack pointer at the call: `stackLo + 8`, the lowest
aligned one with the return address inside the stack. -/
def spillSp : Nat := 0x11008

def spillRet : Int64 := spillCode.toExecutable.addrOf 12

theorem spill_addr_ret : spillImage.addr spillImage.envRet = some spillRet :=
  label_at (prog := spillCode) (j := 12) (by decide +kernel)

theorem spill_addr_main : spillImage.addr "main" = some (spillCode.toExecutable.addrOf 0) :=
  label_at (prog := spillCode) (j := 0) (by decide +kernel)

/-- Memory at the call: the return address pushed at `spillSp`. -/
def spillMem : DataMem := Mem.storeInt tinyState.data.dmem (BitVec.ofNat 64 spillSp) 8 spillRet.toBitVec.toInt

/-- The machine at the call: `rsp = spillSp`, the argument `5` in `rdi`,
every other register zero. -/
def spillEntry : MachineData := { regs := { rsp := UInt64.ofNat spillSp, rdi := 5 }, dmem := spillMem }

theorem spill_keeps : MemKeeps spillImage.stackLo spillImage.top tinyState.data.dmem spillMem := by
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp
    (readBytes_isSome (m := byte tinyState.data.dmem) (a := spillSp) (n := 8)
      fun i hi => tiny_stack_some _ (by simp only [spillSp]; omega) (by simp only [spillSp]; omega))
  exact MemKeeps.store8 _ hold (by decide) (by decide) (by decide)

theorem spill_readRet : Flat.readBytes (byte spillMem) spillSp 8 = some (Mem.bytesOf spillRet.toBitVec) :=
  readBytes_storeInt8 _ _ _ (by decide)

/-- **Exhaustion from a loaded state.** The environment calls `main` with
`rsp = stackLo + 8`; `main`'s `sub rsp, 16` moves `rsp` into the guard,
and its probe `cmp byte [rsp], 0` faults there: the machine's behaviour
is `fault [callIn main [5] []]`. -/
theorem spill_exhausts :
    Behaves (X64.lts spillImage) (.wait tinyState []) (.fault [.callIn "main" [5] []]) := by
  have hG := spill_good
  let sv : Saved := { Saved.of spillEntry.regs with rsp := spillEntry.regs.rsp + 8 }
  -- The environment calls `main`, with the stack at `stackLo + 8`.
  have hcall : X64.Step spillImage (.wait tinyState []) (some (.callIn "main" [5] []))
      (.run ⟨spillEntry, spillCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) rfl spill_addr_main spill_addr_ret (by decide)
      ⟨_, fun a => ⟨(spill_keeps a).2, fun h => (spill_keeps a).1⟩, .nil⟩ (by decide) (by decide) (by decide)
      ?_ (by decide) rfl rfl
    rw [load64_cat8]
    show (Flat.readBytes (byte spillMem) spillSp 8).map Mem.ofBytes = _
    rw [spill_readRet]; simp [ofBytes_bytesOf]
  -- `main`'s prologue, then the probe faults.
  have hrun : Runs spillImage [.env sv] [] (fun t => t = .fault) ⟨spillEntry, spillCode.toExecutable.addrOf 0⟩ := by
    have hk1 : spillCode[1]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 16))))) := by
      decide +kernel
    have hk2 : spillCode[2]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by
      decide +kernel
    letI := spillCode.toExecutable.labels
    refine runs_label (k := 0) (lb := "main") (by decide +kernel) ?_
    -- sub rsp, 16
    refine runs_instr hG hk1 rfl ?_
    refine wp_subRsp (n := 16) (hG.perm hk1) fun d1 h1 => ?_
    simp only [WpF]
    -- the probe, at `stackLo - 8`, in the guard
    have hr1 : (d1.regs.get64 .rsp).toNat = 0x10FF8 := by rw [h1.1]; rfl
    have hb : byte d1.dmem 0x10FF8 = none := by
      rw [h1.2.1]
      have h := (spill_keeps 0x10FF8).1
      rw [tiny_loaded.guard _ (by decide) (by decide)] at h
      show byte spillMem 0x10FF8 = none
      cases hx : byte spillMem 0x10FF8 with
      | none => rfl
      | some => rw [hx] at h; cases h
    have hlast : byte d1.dmem (2 ^ 64 - 1) = none := by
      rw [h1.2.1]
      have h := (spill_keeps (2 ^ 64 - 1)).1
      rw [tiny_loaded.last] at h
      show byte spillMem (2 ^ 64 - 1) = none
      cases hx : byte spillMem (2 ^ 64 - 1) with
      | none => rfl
      | some => rw [hx] at h; cases h
    have hf := (only_fault (I := spillImage) (s := ⟨d1, spillCode.toExecutable.addrOf 2⟩) rfl hk2 rfl
      (hG.plain 2 _ hk2) (hG.inCode 2 (lt_length hk2)) stackInstr_probe [.env sv]
      (wp_probe_none (hG.perm hk2) (mapM_none_of (k := 0) (by decide) (by simpa [hr1] using hb)) hlast
        (by simp only [GuardFault]
            exact firstUnmapped_base (by decide) (by rw [hr1]; exact hb) (by rw [hr1]; decide)))).2
    exact ⟨_, by simpa using Star.step (L := X64.lts spillImage) hf (.refl _), rfl⟩
  obtain ⟨t, hs, rfl⟩ := hrun
  exact Behaves.fault (s' := .fault) (.step hcall hs) trivial

/-! ### The source has the prefix -/

/-- The source program has an execution with the trace `callIn main [5] []`:
the environment's call of `main` (exported, one parameter, no accesses). -/
theorem spill_source_prefix (fm : FloatModel) : ∃ s', Star (Spike.lts fm spillProg (fun _ => none))
    (.wait [] Mem.empty) [.callIn "main" [5] []] s' :=
  ⟨_, by
    simpa using Star.step (L := Spike.lts fm spillProg (fun _ => none))
      (Spike.Step.callIn (fm := fm) (P := spillProg) (genv := fun _ => none) (stk := []) (m := Mem.empty)
        (f := "main") (args := [5]) (acc := []) (fun _ _ _ _ h => by cases h) rfl rfl rfl .nil) (.refl _)⟩

/-- The flat memory of `tinyState` and the empty source memory are related
for `spillProg`. -/
theorem spill_initRel (fm : FloatModel) :
    Bridge.InitRel (ConstProp.transfProg fm spillProg) (fun _ => none) spillFlat Mem.empty
      (byte tinyState.data.dmem) spillImage.top (fun _ => none) := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  rw [transf_spill]
  constructor <;> simp [Mem.empty, VerifiedCC.Spike.blockAlign, spillFlat, spillImage, spillProg]
  · intro a h1 h2
    have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · intro g; have := EndToEnd.frame_aligned spill_ok g; simpa [VerifiedCC.Spike.blockAlign] using this

theorem spill_spike_correct (fm : FloatModel) :
    Refines (X64.lts spillImage) (.wait tinyState []) (Spike.lts fm spillProg (fun _ => none)) (.wait [] Mem.empty) := by
  have hc : compile (ConstProp.transfProg fm spillProg) (fun _ => none) = .ok spillOut := by
    rw [transf_spill]; exact spill_ok
  exact EndToEnd.spike_correct (l := spillLayout) fm hc spillImage rfl spill_ext spill_exp rfl spill_code spill_guard rfl
    spillFlat rfl rfl rfl tinyState spill_loaded _ (fun _ => rfl) _ _ _ (spill_initRel fm)

/-- **Exhaustion after a source-producible prefix, end to end** (PLAN.md,
*Finite stack*). From the loaded state, the machine's behaviour is the
fault after `callIn main [5] []`; the source has an execution with that
trace; every source behaviour with that prefix accepts the fault
(`Beh.Improves`, its fault clause); and the end-to-end theorem gives a
source behaviour that accepts it. -/
theorem spill_exhaustion_end_to_end (fm : FloatModel) :
    Behaves (X64.lts spillImage) (.wait tinyState []) (.fault [.callIn "main" [5] []]) ∧
      (∃ s', Star (Spike.lts fm spillProg (fun _ => none)) (.wait [] Mem.empty) [.callIn "main" [5] []] s') ∧
      (∀ bs : Beh Event, bs.HasPrefix [.callIn "main" [5] []] → (Beh.fault [.callIn "main" [5] []]).Improves bs) ∧
      ∃ bs, Behaves (Spike.lts fm spillProg (fun _ => none)) (.wait [] Mem.empty) bs ∧
        (Beh.fault [.callIn "main" [5] []]).Improves bs :=
  ⟨spill_exhausts, spill_source_prefix fm, fun _ h => Or.inr (Or.inr ⟨_, rfl, h⟩),
    spill_spike_correct fm _ spill_exhausts⟩

end VerifiedCC.Spike.CodegenProof
