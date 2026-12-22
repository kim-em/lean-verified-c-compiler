/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: a complete run of compiled code

`tiny_correct` says every behaviour of the compiled `tinyProg` is one of
the source's; it does not by itself say the machine has any behaviour.
Here the machine runs the compiled code to completion: from the loaded
state `tinyState`, the environment calls `main` (with a concrete stack
pointer, the return address of `envRet` pushed, every other register zero),
the six instructions of `main` execute, and `main` returns 7 to the
environment, which is then in a final state (`tiny_runs`). A second
program calls an external function and returns its result: the run has the
trace `callIn main, extCall g, extRet 42, retOut 42` (`ext_runs`).

The run is built forward, one instruction at a time, from the instruction
lemmas of `CodegenProof/Instr.lean` (`runs_instr` is the existential
counterpart of `Reach.instr`).

For longer runs, `arun` interprets the generated instruction forms over a
concrete register file and memory, with a script for the environment's
side of the boundary; the kernel evaluates it, and `arun_sound` turns its
verdict into a complete run (used in `CodegenProof/Fixtures.lean`).
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- From `run s ctl`, some run with trace `tr` ends in a state in `P`. -/
def Runs (I : Image) (ctl : List Ctl) (tr : List Event) (P : XState → Prop) (s : MachineState) : Prop :=
  ∃ t, Star (X64.lts I) (.run s ctl) tr t ∧ P t

/-- An instruction whose effects cannot fault, at a pc the boundary does not
intercept, takes a silent step to a state from which `Runs` holds. -/
theorem runs_instr {I : Image} {prog : Program} [l : WellFormedLayout prog] {ctl : List Ctl}
    {tr : List Event} {P : XState → Prop} (hG : Good I prog) {k : Nat} {i : Instr}
    (hk : prog[k]? = some (.instr i)) {s : MachineState} (hpc : s.pc = prog.toExecutable.addrOf k)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem (fun _ => False) (Runs I ctl tr P)
        (Directive.interp (.instr i) s.data ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    Runs I ctl tr P s := by
  have hstep : Executable.step I.exe s .done = (letI := prog.toExecutable.labels
      Directive.interp (.instr i) s.data ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩
        (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [hG.exe, step_at hk (size_pos hk) s hpc, hpc, next_pc hk]
  rw [← hstep] at hw
  have hni : ¬ Intercepted I s.pc := hpc ▸ hG.plain k i hk
  have hsz : Fetch I s.pc := hpc ▸ fetch_at hG.exe hk (size_pos hk) (hG.inCode k (lt_length hk))
  obtain ⟨o, ho⟩ := Out.exists (I.perms s.data.dmem) (Executable.step I.exe s .done)
  have := WpF.out hw ho
  match o, this with
  | .next s', h =>
    obtain ⟨t, hs, hp⟩ := h.1 s' rfl
    exact ⟨t, .step (l := none) (.exec hni hsz ho) hs, hp⟩
  | .fault f, h => exact (h.2.1 f rfl).elim
  | .unimplemented m, h => exact absurd rfl (h.2.2 m)

/-- A label takes no step. -/
theorem runs_label {I : Image} {prog : Program} [l : WellFormedLayout prog] {ctl : List Ctl}
    {tr : List Event} {P : XState → Prop} {k : Nat} {lb : String} (hk : prog[k]? = some (.label lb))
    {d : MachineData} (h : Runs I ctl tr P ⟨d, prog.toExecutable.addrOf (k + 1)⟩) :
    Runs I ctl tr P ⟨d, prog.toExecutable.addrOf k⟩ := by
  rwa [label_pc hk] at h

/-! ### `tinyProg` runs and returns 7 -/

theorem tiny_good : Good tinyImage tinyCode := by
  obtain ⟨_, hS⟩ := setup_of_compile (l := tinyLayout) (L := tinyFlat) tiny_ok (I := tinyImage) rfl tiny_ext
    tiny_exp rfl (by obtain ⟨r, hr, h1, h2⟩ := tiny_code; exact ⟨r, hr, h1, h2, by simp [tinyImage] at hr; subst hr; decide⟩) tiny_guard (by decide) (fun _ => rfl) rfl rfl rfl
  exact hS.good

/-- The address of `envRet`, which the environment pushes as the return
address. -/
def tinyRet : Int64 := tinyCode.toExecutable.addrOf 10

theorem tiny_addr_ret : tinyImage.addr tinyImage.envRet = some tinyRet :=
  label_at (prog := tinyCode) (j := 10) (by decide +kernel)

theorem tiny_addr_main : tinyImage.addr "main" = some (tinyCode.toExecutable.addrOf 0) :=
  label_at (prog := tinyCode) (j := 0) (by decide +kernel)

/-- The environment's stack pointer at the call: the return address sits in
the top eight bytes of the stack. -/
def tinySp : Nat := 0x1FFF8

/-- Memory at the call: the loaded memory with the return address pushed. -/
def tinyMem : DataMem := Mem.storeInt tinyState.data.dmem (BitVec.ofNat 64 tinySp) 8 tinyRet.toBitVec.toInt

/-- The machine at the call: `rsp = tinySp`, every other register zero. -/
def tinyEntry : MachineData := { regs := { rsp := UInt64.ofNat tinySp }, dmem := tinyMem }

theorem tiny_stack_some (a : Nat) (h1 : 0x11000 ≤ a) (h2 : a < 0x20000) : (byte tinyState.data.dmem a).isSome := by
  have := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide) a
  rw [decide_eq_true (by omega)] at this; exact this

theorem tiny_keeps : MemKeeps tinyImage.stackLo tinyImage.top tinyState.data.dmem tinyMem := by
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp
    (readBytes_isSome (m := byte tinyState.data.dmem) (a := tinySp) (n := 8)
      fun i hi => tiny_stack_some _ (by simp only [tinySp]; omega) (by simp only [tinySp]; omega))
  exact MemKeeps.store8 _ hold (by decide) (by decide) (by decide)

theorem tiny_readRet : Flat.readBytes (byte tinyMem) tinySp 8 = some (Mem.bytesOf tinyRet.toBitVec) :=
  readBytes_storeInt8 _ _ _ (by decide)

theorem tiny_mem_some (a : Nat) (h1 : 0x11000 ≤ a) (h2 : a < 0x20000) : (byte tinyMem a).isSome := by
  rw [(tiny_keeps a).1]; exact tiny_stack_some a h1 h2

theorem tiny_holds : Saved.Holds { Saved.of tinyEntry.regs with rsp := tinyEntry.regs.rsp + 8 }
    { rax := 7, rsp := UInt64.ofNat 0x20000 } := by
  unfold Saved.Holds; decide

/-- **The compiled `tinyProg` runs to completion.** From the loaded state,
the environment calls `main` with no arguments, and `main` returns 7: the
machine has the trace `callIn main, retOut 7` and ends in a final state. -/
theorem tiny_runs : ∃ s', Star (X64.lts tinyImage) (.wait tinyState [])
    [.callIn "main" [] [], .retOut 7] (.wait s' []) ∧ (X64.lts tinyImage).final (.wait s' []) := by
  have hG := tiny_good
  let sv : Saved := { Saved.of tinyEntry.regs with rsp := tinyEntry.regs.rsp + 8 }
  -- The environment calls `main`.
  have hcall : X64.Step tinyImage (.wait tinyState []) (some (.callIn "main" [] []))
      (.run ⟨tinyEntry, tinyCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) rfl tiny_addr_main tiny_addr_ret (by decide)
      ⟨_, fun a => ⟨(tiny_keeps a).2, fun h => (tiny_keeps a).1⟩, .nil⟩ (by decide) (by decide) (by decide)
      ?_ rfl rfl rfl
    rw [load64_cat8]
    show (Flat.readBytes (byte tinyMem) tinySp 8).map Mem.ofBytes = _
    rw [tiny_readRet]; simp [ofBytes_bytesOf]
  -- `main` runs.
  have hrun : Runs tinyImage [.env sv] [.retOut 7] (fun t => ∃ s', t = .wait s' [])
      ⟨tinyEntry, tinyCode.toExecutable.addrOf 0⟩ := by
    have hk1 : tinyCode[1]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
    have hk2 : tinyCode[2]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by decide +kernel
    have hk3 : tinyCode[3]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 0))))) := by
      decide +kernel
    have hk4 : tinyCode[4]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 7))))) := by
      decide +kernel
    have hk5 : tinyCode[5]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
    have hk6 : tinyCode[6]? = some (i64 (w := .W64) .ret) := by decide +kernel
    letI := tinyCode.toExecutable.labels
    refine runs_label (k := 0) (lb := "main") (by decide +kernel) ?_
    -- sub rsp, 8
    refine runs_instr hG hk1 rfl ?_
    refine wp_subRsp (n := 8) (hG.perm hk1) fun d1 h1 => ?_
    simp only [WpF]
    -- the stack probe
    refine runs_instr hG hk2 rfl ?_
    have hr1 : (d1.regs.get64 .rsp).toNat = 0x1FFF0 := by rw [h1.1]; rfl
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
      (readBytes_isSome (m := byte d1.dmem) (a := (d1.regs.get64 .rsp).toNat) (n := 1)
        fun i hi => by rw [h1.2.1, hr1]; exact tiny_mem_some _ (by omega) (by omega))
    refine wp_probe (hG.perm hk2) hbs fun st => ?_
    simp only [WpF]
    -- mov rax, 0
    refine runs_instr hG hk3 rfl ?_
    refine wp_movImm (R := .rax) (v := 0) (hG.perm hk3) ?_
    simp only [WpF]
    -- mov rax, 7
    refine runs_instr hG hk4 rfl ?_
    refine wp_movImm (R := .rax) (v := 7) (hG.perm hk4) ?_
    simp only [WpF]
    -- add rsp, 8
    refine runs_instr hG hk5 rfl ?_
    refine wp_addRsp (n := 8) (hG.perm hk5) fun d5 h5 => ?_
    simp only [WpF]
    -- ret
    refine runs_instr hG hk6 rfl ?_
    have hr5 : (d5.regs.get64 .rsp).toNat = tinySp := by rw [h5.1]; simp [MachineData.setReg, h1.1]; rfl
    have hm5 : d5.dmem = tinyMem := by rw [h5.2.1]; simp [MachineData.setReg, h1.2.1]; rfl
    refine wp_ret (hG.perm hk6) (by rw [hr5, hm5]; exact tiny_readRet) ?_
    simp only [WpF, ofBytes_bytesOf, Int64.ofBitVec_toBitVec]
    -- back at `envRet`: return to the environment
    have hregs : d5.regs.set64 .rsp (d5.regs.get64 .rsp + 8) = { rax := 7, rsp := UInt64.ofNat 0x20000 } := by
      rw [h5.1]; simp only [setReg64, h1.1]; decide
    have hdf : d5.df = false := by rw [h5.2.2]; simp only [setReg64, h1.2.2]; rfl
    have h := Star.step (L := X64.lts tinyImage) (X64.Step.retOut (ctl := []) (sv := sv)
      (s := ⟨{ d5 with regs := d5.regs.set64 .rsp (d5.regs.get64 .rsp + 8) }, tinyRet⟩) tiny_addr_ret
      (by rw [hregs]; exact tiny_holds) hdf) (.refl _)
    rw [hregs] at h ⊢
    exact ⟨_, h, _, rfl⟩
  obtain ⟨t, hs, s', rfl⟩ := hrun
  exact ⟨s', .step hcall hs, trivial⟩

/-! ### A call out to the environment

`main` calls the external `g` with no arguments and returns its result.
The environment answers 42 without touching memory. -/

/-- `x := g(); return x`, `g` external. -/
def extProg : Prog :=
  { funcs := [("main", { params := [], body := .seq (.ext "x" "g" []) (.ret (.var "x")), exported := true })],
    globals := [] }

theorem ext_compiles : (compile extProg (fun _ => none)).toBool = true := by decide +kernel

def extOut : Output :=
  match compile extProg (fun _ => none) with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem ext_ok : compile extProg (fun _ => none) = .ok extOut := by
  have h := ext_compiles
  unfold extOut
  revert h
  cases compile extProg (fun _ => none) with
  | ok o => intro _; rfl
  | error e => intro h; cases h

abbrev extCode : Code := extOut.code

instance extLayout : WellFormedLayout extCode where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

def extImage : Image where
  exe := extCode.toExecutable
  extArity := fun g => if g = "g" then some 0 else none
  exported := fun f => f = "main"
  envRet := Codegen.envRet
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

def extFlat : Flat.Layout where
  stackLo := 0x11000
  globalAddr := fun _ => none
  overhead := extOut.frame

theorem ext_good : Good extImage extCode := by
  have hext : ∀ g, extImage.extArity g = extOut.externs.lookup g := fun g => by
    have : extOut.externs = [("g", 0)] := by decide +kernel
    rw [this]
    simp only [extImage, List.lookup_cons, List.lookup_nil]
    by_cases h : g = "g"
    · subst h; rfl
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
      have : (g == "g") = false := by simpa using h
      rw [this]
  have hexp : ∀ f, extImage.exported f ↔ ∃ fn, extProg.funcs.lookup f = some fn ∧ fn.exported = true := by
    intro f
    simp only [extImage, extProg]
    constructor
    · rintro rfl; exact ⟨_, rfl, rfl⟩
    · rintro ⟨fn, h, -⟩
      refine Classical.byContradiction fun hf => ?_
      simp only [List.lookup_cons, List.lookup_nil] at h
      have : (f == "main") = false := by simpa using hf
      rw [this] at h; cases h
  have hstart : extLayout.start.toBitVec.toNat = 0x1000 := by decide
  have hsize : Kraken.Program.size extOut.code ≤ 0x1000 := by decide +kernel
  obtain ⟨_, hS⟩ := setup_of_compile (l := extLayout) (L := extFlat) ext_ok (I := extImage) rfl hext hexp rfl
    ⟨(0x1000, 0x2000), by simp [extImage], by rw [hstart]; decide, by rw [hstart]; omega, by decide⟩
    (by simp only [extImage, guardSize]; omega) (by decide) (fun _ => rfl) rfl rfl rfl
  exact hS.good

def extRet : Int64 := extCode.toExecutable.addrOf 17

theorem ext_addr_ret : extImage.addr extImage.envRet = some extRet :=
  label_at (prog := extCode) (j := 17) (by decide +kernel)

theorem ext_addr_main : extImage.addr "main" = some (extCode.toExecutable.addrOf 0) :=
  label_at (prog := extCode) (j := 0) (by decide +kernel)

theorem ext_addr_g : extImage.addr "g" = some (extCode.toExecutable.addrOf 15) :=
  label_at (prog := extCode) (j := 15) (by decide +kernel)

/-- Memory at the call in: the return address pushed at `tinySp`. -/
def extMem₀ : DataMem := Mem.storeInt tinyState.data.dmem (BitVec.ofNat 64 tinySp) 8 extRet.toBitVec.toInt

def extEntry : MachineData := { regs := { rsp := UInt64.ofNat tinySp }, dmem := extMem₀ }

/-- `m` maps the stack as the loaded memory does, and agrees with `extMem₀`
outside `[0x1FFD8, 0x1FFF8)`. -/
def ExtMem (m : DataMem) : Prop := MemKeeps 0x1FFD8 0x1FFF8 extMem₀ m

theorem extMem₀_keeps : MemKeeps extImage.stackLo extImage.top tinyState.data.dmem extMem₀ := by
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp
    (readBytes_isSome (m := byte tinyState.data.dmem) (a := tinySp) (n := 8)
      fun i hi => tiny_stack_some _ (by simp only [tinySp]; omega) (by simp only [tinySp]; omega))
  exact MemKeeps.store8 _ hold (by decide) (by decide) (by decide)

theorem ExtMem.some {m : DataMem} (h : ExtMem m) (a n : Nat) (h1 : 0x11000 ≤ a) (h2 : a + n ≤ 0x20000) :
    ∃ bs, Flat.readBytes (byte m) a n = some bs :=
  Option.isSome_iff_exists.mp (readBytes_isSome fun i hi => by
    rw [(h (a + i)).1, (extMem₀_keeps (a + i)).1]; exact tiny_stack_some _ (by omega) (by omega))

theorem ExtMem.store {m : DataMem} (h : ExtMem m) (A : Nat) (v : BitVec 64) (h1 : 0x1FFD8 ≤ A)
    (h2 : A + 8 ≤ 0x1FFF8) : ExtMem (Mem.storeInt m (BitVec.ofNat 64 A) 8 v.toInt) := by
  obtain ⟨old, hold⟩ := h.some A 8 (by omega) (by omega)
  exact h.trans (MemKeeps.store8 v hold (by omega) h1 h2)

theorem ext_readRet {m : DataMem} (h : ExtMem m) :
    Flat.readBytes (byte m) tinySp 8 = some (Mem.bytesOf extRet.toBitVec) := by
  rw [h.readBytes (by simp only [tinySp]; omega)]; exact readBytes_storeInt8 _ _ _ (by decide)

theorem ext_holds₁ : Saved.Holds (Saved.of { rsp := UInt64.ofNat 0x1FFD8 }) { rax := 42, rsp := UInt64.ofNat 0x1FFD8 } := by
  unfold Saved.Holds Saved.of; decide

theorem ext_holds₂ : Saved.Holds { Saved.of extEntry.regs with rsp := extEntry.regs.rsp + 8 }
    { rax := 42, rsp := UInt64.ofNat 0x20000 } := by
  unfold Saved.Holds; decide

/-- **A compiled call out runs.** From the loaded state, the environment
calls `main`; `main` calls the external `g` (`extCall`), the environment
returns 42 (`extRet`), and `main` returns 42 (`retOut`). -/
theorem ext_runs : ∃ s', Star (X64.lts extImage) (.wait tinyState [])
    [.callIn "main" [] [], .extCall "g" [], .extRet 42 [], .retOut 42] (.wait s' []) ∧
      (X64.lts extImage).final (.wait s' []) := by
  have hG := ext_good
  let sv : Saved := { Saved.of extEntry.regs with rsp := extEntry.regs.rsp + 8 }
  have hcall : X64.Step extImage (.wait tinyState []) (some (.callIn "main" [] []))
      (.run ⟨extEntry, extCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) rfl ext_addr_main ext_addr_ret (by decide)
      ⟨_, fun a => ⟨(extMem₀_keeps a).2, fun h => (extMem₀_keeps a).1⟩, .nil⟩ (by decide) (by decide) (by decide)
      ?_ rfl rfl rfl
    rw [load64_cat8]
    show (Flat.readBytes (byte extMem₀) tinySp 8).map Mem.ofBytes = _
    rw [ext_readRet (MemKeeps.refl _ _ _)]; simp [ofBytes_bytesOf]
  have hk1 : extCode[1]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 16))))) := by decide +kernel
  have hk2 : extCode[2]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by decide +kernel
  have hk3 : extCode[3]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 0))))) := by
    decide +kernel
  have hk4 : extCode[4]? = some (i64 (.mov (.mem (Ad .rsp 8)) (.reg (.low .rax .W64)))) := by decide +kernel
  have hk5 : extCode[5]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
  have hk6 : extCode[6]? = some (i64 (w := .W64) (.call (relTo "g") false)) := by decide +kernel
  have hk7 : extCode[7]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
  have hk8 : extCode[8]? = some (i64 (.mov (.mem (Ad .rsp 8)) (.reg (.low .rax .W64)))) := by decide +kernel
  have hk9 : extCode[9]? = some (i64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rsp 8)))) := by decide +kernel
  have hk10 : extCode[10]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 16))))) := by
    decide +kernel
  have hk11 : extCode[11]? = some (i64 (w := .W64) .ret) := by decide +kernel
  have hg : extCode[15]? = some (.label "g") := by decide +kernel
  letI := extCode.toExecutable.labels
  -- After `g` returns 42: from `add rsp, 8` to `envRet`.
  have hafter : ∀ (d : MachineData), d.regs = { rax := 42, rsp := UInt64.ofNat 0x1FFE0 } → ExtMem d.dmem →
      d.df = false →
      Runs extImage [.env sv] [.retOut 42] (fun t => ∃ s', t = .wait s' []) ⟨d, extCode.toExecutable.addrOf 7⟩ := by
    intro d hr hm hdf
    refine runs_instr hG hk7 rfl ?_
    refine wp_addRsp (n := 8) (hG.perm hk7) fun d7 h7 => ?_
    simp only [WpF]
    have hr7 : d7.regs = { rax := 42, rsp := UInt64.ofNat 0x1FFE8 } := by rw [h7.1, hr]; decide
    -- store `x`
    refine runs_instr hG hk8 rfl ?_
    obtain ⟨old, hold⟩ := (h7.2.1 ▸ hm).some 0x1FFF0 8 (by omega) (by omega)
    have hA : (d7.regs.get64 .rsp).toNat + 8 = 0x1FFF0 := by rw [hr7]; rfl
    refine wp_store8 hG.ro (hG.perm hk8) (by rw [hA]; exact hold) ?_
    simp only [WpF]
    -- load `x`
    refine runs_instr hG hk9 rfl ?_
    have hv : (d7.regs.get64 .rax).toInt = (42 : BitVec 64).toInt := by rw [hr7]; rfl
    refine wp_load8 (bs := Mem.bytesOf 42) (hG.perm hk9) (by
      show Flat.readBytes (byte (Mem.storeInt d7.dmem (BitVec.ofNat 64 ((d7.regs.get64 .rsp).toNat + 8)) 8
        (d7.regs.get64 .rax).toInt)) ((d7.regs.get64 .rsp).toNat + 8) 8 = _
      rw [hA, hv]; exact readBytes_storeInt8 _ _ _ (by decide)) ?_
    simp only [WpF, setReg64, ofBytes_bytesOf]
    -- add rsp, 16
    refine runs_instr hG hk10 rfl ?_
    refine wp_addRsp (n := 16) (hG.perm hk10) fun d10 h10 => ?_
    simp only [WpF]
    have hr10 : d10.regs = { rax := 42, rsp := UInt64.ofNat tinySp } := by rw [h10.1]; dsimp only; rw [hr7]; decide
    have hm10 : ExtMem d10.dmem := by
      rw [h10.2.1]; rw [hA]; exact (h7.2.1 ▸ hm).store _ _ (by omega) (by omega)
    -- ret
    refine runs_instr hG hk11 rfl ?_
    have hsp : (d10.regs.get64 .rsp).toNat = tinySp := by rw [hr10]; rfl
    refine wp_ret (hG.perm hk11) (by rw [hsp]; exact ext_readRet hm10) ?_
    simp only [WpF, ofBytes_bytesOf, Int64.ofBitVec_toBitVec]
    have hregs : d10.regs.set64 .rsp (d10.regs.get64 .rsp + 8) = { rax := 42, rsp := UInt64.ofNat 0x20000 } := by
      rw [hr10]; decide
    have hdf10 : d10.df = false := by rw [h10.2.2, h7.2.2]; exact hdf
    have h := Star.step (L := X64.lts extImage) (X64.Step.retOut (ctl := []) (sv := sv)
      (s := ⟨{ d10 with regs := d10.regs.set64 .rsp (d10.regs.get64 .rsp + 8) }, extRet⟩) ext_addr_ret
      (by rw [hregs]; exact ext_holds₂) hdf10) (.refl _)
    rw [hregs] at h ⊢
    exact ⟨_, h, _, rfl⟩
  -- From the entry to the call of `g`.
  have hrun : Runs extImage [.env sv] [.extCall "g" [], .extRet 42 [], .retOut 42]
      (fun t => ∃ s', t = .wait s' []) ⟨extEntry, extCode.toExecutable.addrOf 0⟩ := by
    refine runs_label (k := 0) (lb := "main") (by decide +kernel) ?_
    -- sub rsp, 16
    refine runs_instr hG hk1 rfl ?_
    refine wp_subRsp (n := 16) (hG.perm hk1) fun d1 h1 => ?_
    simp only [WpF]
    have hr1 : d1.regs = { rsp := UInt64.ofNat 0x1FFE8 } := by rw [h1.1]; decide
    have hm1 : ExtMem d1.dmem := by rw [h1.2.1]; exact MemKeeps.refl _ _ _
    -- the stack probe
    refine runs_instr hG hk2 rfl ?_
    have hsp1 : (d1.regs.get64 .rsp).toNat = 0x1FFE8 := by rw [hr1]; rfl
    obtain ⟨bs, hbs⟩ := hm1.some 0x1FFE8 1 (by omega) (by omega)
    refine wp_probe (hG.perm hk2) (by rw [hsp1]; exact hbs) fun st => ?_
    simp only [WpF]
    -- mov rax, 0
    refine runs_instr hG hk3 rfl ?_
    refine wp_movImm (R := .rax) (v := 0) (hG.perm hk3) ?_
    simp only [WpF, setReg64]
    -- store `x := 0`
    refine runs_instr hG hk4 rfl ?_
    have hA : ((d1.regs.set64 .rax 0).get64 .rsp).toNat + 8 = 0x1FFF0 := by rw [hr1]; rfl
    obtain ⟨old, hold⟩ := hm1.some 0x1FFF0 8 (by omega) (by omega)
    refine wp_store8 hG.ro (hG.perm hk4) (by rw [hA]; exact hold) ?_
    simp only [WpF]
    -- sub rsp, 8
    refine runs_instr hG hk5 rfl ?_
    refine wp_subRsp (n := 8) (hG.perm hk5) fun d5 h5 => ?_
    simp only [WpF]
    have hr5 : d5.regs = { rsp := UInt64.ofNat 0x1FFE0 } := by rw [h5.1]; dsimp only; rw [hr1]; decide
    have hm5 : ExtMem d5.dmem := by rw [h5.2.1, hA]; exact hm1.store _ _ (by omega) (by omega)
    have hdf5 : d5.df = false := by rw [h5.2.2, h1.2.2]; rfl
    -- call g
    refine runs_instr hG hk6 rfl ?_
    have hsp5 : (d5.regs.get64 .rsp - 8).toNat = 0x1FFD8 := by rw [hr5]; rfl
    obtain ⟨old5, hold5⟩ := hm5.some 0x1FFD8 8 (by omega) (by omega)
    refine wp_call hG.ro (hG.perm hk6) (by rw [hsp5]; exact hold5) ?_
    simp only [WpF, label!_at hg]
    -- at the stub of `g`: call out, and the environment returns 42
    rw [hsp5]
    have hr6 : d5.regs.set64 .rsp (d5.regs.get64 .rsp - 8) = { rsp := UInt64.ofNat 0x1FFD8 } := by
      rw [hr5]; decide
    rw [hr6]
    let m6 := Mem.storeInt d5.dmem (BitVec.ofNat 64 0x1FFD8) 8 (extCode.toExecutable.addrOf (6 + 1)).toBitVec.toInt
    have hm6 : ExtMem m6 := hm5.store _ _ (by omega) (by omega)
    let dr : MachineData := { regs := { rax := 42, rsp := UInt64.ofNat 0x1FFE0 }, dmem := m6 }
    have hld : load64 m6 (UInt64.ofNat 0x1FFD8).toNat =
        some (Mem.ofBytes (Mem.bytesOf (extCode.toExecutable.addrOf (6 + 1)).toBitVec)) := by
      rw [load64_cat8]
      exact congrArg (Option.map Mem.ofBytes) (readBytes_storeInt8 _ 0x1FFD8 _ (by decide))
    simp only [ofBytes_bytesOf] at hld
    have hout := X64.Step.extCall (I := extImage) (ctl := [.env sv]) (g := "g") (n := 0)
      (s := ⟨{ d5 with regs := { rsp := UInt64.ofNat 0x1FFD8 }, dmem := m6 }, extCode.toExecutable.addrOf 15⟩)
      (by simp [extImage]) (by decide) ext_addr_g (by dsimp only; decide) hdf5 hld
      (by dsimp only [extImage]; decide) (by dsimp only [extImage]; decide)
    have hback := X64.Step.extRet (I := extImage) (acc := []) (v := 42) (d' := dr)
      (ra := (extCode.toExecutable.addrOf (6 + 1)).toBitVec)
      (s := ⟨{ d5 with regs := { rsp := UInt64.ofNat 0x1FFD8 }, dmem := m6 }, extCode.toExecutable.addrOf 15⟩)
      (sv := Saved.of { rsp := UInt64.ofNat 0x1FFD8 }) (ctl := [.env sv])
      ⟨_, fun a => ⟨fun _ => rfl, fun _ => rfl⟩, .nil⟩
      rfl ext_holds₁ (by dsimp only [dr]; decide) (by dsimp only [dr]; decide) rfl
    simp only [Int64.ofBitVec_toBitVec] at hback
    obtain ⟨t, hs, ht⟩ := hafter dr rfl hm6 rfl
    exact ⟨t, .step hout (.step hback hs), ht⟩
  obtain ⟨t, hs, s', rfl⟩ := hrun
  exact ⟨s', .step hcall hs, trivial⟩

/-! ### Checked runs by abstract interpretation

Building a run instruction by instruction, as above, does not scale to the
longer fixtures. `arun` is an interpreter for the instructions the
generator emits, over a concrete register file and memory given as a
function (`AM`), with the environment's side of the boundary given by a
script (`EnvAct`). It is executable, so the kernel evaluates it
(`decide +kernel`); `arun_sound` says that when it returns a trace, the
x86 machine has a complete run with that trace. The step count `n` is the
length of the run being checked, not a bound on anything the compiler does.

Only the facts the code relies on are tracked: the registers, the bytes,
and the zero and carry flags when an instruction determines them. Memory
is tracked through `byte`, so every state of the abstract run stands for
every Kraken memory with those bytes. -/

/-- The bytes after a store of the `n`-byte integer `x` at `A`
(`byte_storeInt`). -/
def writeF (f : Nat → Option (BitVec 8)) (A n : Nat) (x : Int) : Nat → Option (BitVec 8) :=
  fun a => if A ≤ a ∧ a < A + n then ((Int.toBytes n x)[a - A]?).map (·.toBitVec) else f a

theorem byte_store_eq {m : DataMem} {f : Nat → Option (BitVec 8)} (hm : byte m = f) {A n : Nat} {x : Int}
    (hA : A + n ≤ 2 ^ 64) : byte (Mem.storeInt m (BitVec.ofNat 64 A) n x) = writeF f A n x := by
  funext a; rw [byte_storeInt m A n x hA, hm]; rfl

/-- An instruction form the generator emits. -/
inductive AI where
  | movImm (R : Reg64) (v : BitVec 64)
  | movReg (R S : Reg64)
  | load8 (R B : Reg64) (off : Nat)
  | store8 (B : Reg64) (off : Nat) (R : Reg64)
  | load1 (R B : Reg64) (off : Nat)
  | store1 (B : Reg64) (off : Nat) (R : Reg64)
  | probe
  | binop (op : BinOp)
  | subRsp (n : Nat)
  | addRsp (n : Nat)
  | cmp
  | setcc (cc : CondCode)
  | movzxReg (R S : Reg64)
  | test
  | jcc (cc : CondCode) (l : String)
  | jmp (l : String)
  | call (l : String)
  | ret

def AI.enc : AI → Directive
  | .movImm R v => i64 (.mov (.reg (.low R .W64)) (.imm (.int64 (Int64.ofBitVec v))))
  | .movReg R S => i64 (.mov (.reg (.low R .W64)) (.reg (.low S .W64)))
  | .load8 R B off => i64 (.mov (.reg (.low R .W64)) (.mem (Ad B off)))
  | .store8 B off R => i64 (.mov (.mem (Ad B off)) (.reg (.low R .W64)))
  | .load1 R B off => i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.mem (Ad B off)))
  | .store1 B off R => i64 (w := .W8) (.mov (.mem (Ad B off)) (.reg (.low R .W8)))
  | .probe => i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))
  | .binop op => ((Codegen.binop op).head?).getD (.label "")
  | .subRsp n => i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))
  | .addRsp n => i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat n))))
  | .cmp => i64 (.cmp (.reg Reg.rax) (.reg Reg.rcx))
  | .setcc cc => i64 (w := .W8) (.setcc cc (.reg (.low .rax .W8)))
  | .movzxReg R S => i64 (.movzx (w' := .W8) (.reg (.low R .W64)) (.reg (.low S .W8)))
  | .test => i64 (.test (.reg Reg.rax) (.reg Reg.rax))
  | .jcc cc l => i64 (w := .W64) (.jcc cc l)
  | .jmp l => i64 (w := .W64) (.jmp (relTo l) false)
  | .call l => i64 (w := .W64) (.call (relTo l) false)
  | .ret => i64 (w := .W64) .ret

/-- A guess at the form of a directive; `astep` checks it against `AI.enc`,
so the guess need not be right. -/
def AI.decode : Directive → Option AI
  | .instr (.regular .W64 .W64 op _) =>
    match op with
    | .mov (.reg (.low R _)) (.imm (.int64 v)) => some (.movImm R v.toBitVec)
    | .mov (.reg (.low R _)) (.regOrMem (.reg (.low S _))) => some (.movReg R S)
    | .mov (.reg (.low R _)) (.regOrMem (.mem { base := some (.reg B), disp := .int64 o, .. })) =>
        some (.load8 R B o.toBitVec.toNat)
    | .mov (.mem { base := some (.reg B), disp := .int64 o, .. }) (.regOrMem (.reg (.low R _))) =>
        some (.store8 B o.toBitVec.toNat R)
    | @Operation.movzx _ .W8 (.reg (.low R _)) (.mem { base := some (.reg B), disp := .int64 o, .. }) =>
        some (.load1 R B o.toBitVec.toNat)
    | @Operation.movzx _ .W8 (.reg (.low R _)) (.reg (.low S _)) => some (.movzxReg R S)
    | .sub (.reg (.low .rsp _)) (.imm (.int64 n)) => some (.subRsp n.toBitVec.toNat)
    | .add (.reg (.low .rsp _)) (.imm (.int64 n)) => some (.addRsp n.toBitVec.toNat)
    | .add _ _ => some (.binop .add)
    | .sub _ _ => some (.binop .sub)
    | .imul _ _ _ => some (.binop .mul)
    | .and _ _ => some (.binop .and)
    | .or _ _ => some (.binop .or)
    | .xor _ _ => some (.binop .xor)
    | .cmp _ _ => some .cmp
    | .test _ _ => some .test
    | .jcc cc l => some (.jcc cc l)
    | .jmp (.rel (.sub (.label l) _)) false => some (.jmp l)
    | .call (.rel (.sub (.label l) _)) false => some (.call l)
    | .ret => some .ret
    | _ => none
  | .instr (.regular .W64 .W8 op _) =>
    match op with
    | .cmp _ _ => some .probe
    | .setcc cc _ => some (.setcc cc)
    | .mov (.mem { base := some (.reg B), disp := .int64 o, .. }) (.regOrMem (.reg (.low R _))) =>
        some (.store1 B o.toBitVec.toNat R)
    | _ => none
  | _ => none

/-- The abstract machine: registers, bytes, the zero and carry flags if
known, the directive index of `pc`, the pending boundary crossings, and
whether the environment has control. -/
structure AM where
  regs : Reg64s
  mem : Nat → Option (BitVec 8)
  zf : Option Bool := none
  cf : Option Bool := none
  k : Nat
  ctl : List Ctl
  waiting : Bool

/-- The return address on top of the stack, as an external call saves it. -/
def AM.retAddr (a : AM) : BitVec 64 := ((Flat.readBytes a.mem a.regs.rsp.toNat 8).map Mem.ofBytes).getD 0

/-- What the environment does when it has control. -/
inductive EnvAct where
  /-- Return `v` from the pending external call, after the accesses `acc`
  in order (the free stack otherwise untouched). -/
  | ret (v : BitVec 64) (acc : List Access := [])
  /-- Call the exported `f` with `args`, at stack pointer `sp` (the return
  address `envRet` pushed there, every other register zero), after the
  accesses `acc` in order. -/
  | call (f : String) (args : List (BitVec 64)) (sp : Nat) (acc : List Access := [])

/-- The environment's accesses `acc`, in order, over the bytes `f`: a read
must see the current byte, a write must hit a mapped byte. -/
def aAcc (f : Nat → Option (BitVec 8)) : List Access → Option (Nat → Option (BitVec 8))
  | [] => some f
  | .read a v :: acc => if f a = some v then aAcc f acc else none
  | .write a v :: acc => if (f a).isSome then aAcc (fun b => if b = a then some v else f b) acc else none

/-- The boundary data of the image, as the interpreter sees it. -/
structure ABnd where
  exts : List (String × Nat)
  exported : String → Bool
  envRet : String
  stackLo : Nat
  top : Nat

structure ABnd.OK (I : Image) (B : ABnd) : Prop where
  ext : ∀ g, I.extArity g = B.exts.lookup g
  exp : ∀ f, B.exported f = true → I.exported f
  env : I.envRet = B.envRet
  lo : I.stackLo = B.stackLo
  top : I.top = B.top

def ABnd.bound (B : ABnd) : List Ctl → Nat
  | .ext sv _ :: _ => sv.rsp.toNat + 8
  | _ => B.top

theorem ABnd.bound_eq {I : Image} {B : ABnd} (h : B.OK I) (ctl : List Ctl) : X64.bound I ctl = B.bound ctl := by
  match ctl with
  | .ext _ _ :: _ => rfl
  | .env _ :: _ => exact h.top
  | [] => exact h.top

instance (sv : Saved) (r : Reg64s) : Decidable (sv.Holds r) := by unfold Saved.Holds; infer_instance

/-- Load the argument registers. -/
def setArgs (r : Reg64s) (args : List (BitVec 64)) : Reg64s :=
  (Codegen.argRegs.zip args).foldl (fun r x => r.set64 x.1 x.2) r

def ccval (a : AM) : CondCode → Option Bool
  | .z => a.zf
  | .nz => a.zf.map (!·)
  | .c => a.cf
  | .nc => a.cf.map (!·)
  | _ => none

def NotEnv : List Ctl → Bool
  | .env _ :: _ => false
  | _ => true

section
variable (prog : Program) [WellFormedLayout prog]

def findLabel (l : String) : Option Nat :=
  (List.range prog.length).find? fun j => decide (prog[j]? = some (.label l))

def findAddr (pc : Int64) : Option Nat :=
  (List.range prog.length).find? fun j => decide (prog.toExecutable.addrOf j = pc)

/-- One instruction, at index `a.k`. -/
def aexec (a : AM) : AI → Option AM
  | .movImm R v => some { a with regs := a.regs.set64 R v, k := a.k + 1 }
  | .movReg R S => some { a with regs := a.regs.set64 R (a.regs.get64 S), k := a.k + 1 }
  | .load8 R B off => (Flat.readBytes a.mem ((a.regs.get64 B).toNat + off) 8).map fun bs =>
      { a with regs := a.regs.set64 R (Mem.ofBytes bs), k := a.k + 1 }
  | .store8 B off R =>
      if (Flat.readBytes a.mem ((a.regs.get64 B).toNat + off) 8).isSome ∧ (a.regs.get64 B).toNat + off + 8 ≤ 2 ^ 64 then
        some { a with mem := writeF a.mem ((a.regs.get64 B).toNat + off) 8 (a.regs.get64 R).toInt, k := a.k + 1 }
      else none
  | .load1 R B off => (Flat.readBytes a.mem ((a.regs.get64 B).toNat + off) 1).map fun bs =>
      { a with regs := a.regs.set64 R ((bs.headD 0).zeroExtend 64), k := a.k + 1 }
  | .store1 B off R =>
      if (Flat.readBytes a.mem ((a.regs.get64 B).toNat + off) 1).isSome ∧ (a.regs.get64 B).toNat + off + 1 ≤ 2 ^ 64 then
        some { a with
          mem := writeF a.mem ((a.regs.get64 B).toNat + off) 1 ((a.regs.get64 R).truncate 8).toInt, k := a.k + 1 }
      else none
  | .probe =>
      if (Flat.readBytes a.mem (a.regs.get64 .rsp).toNat 1).isSome then
        some { a with zf := none, cf := none, k := a.k + 1 }
      else none
  | .binop op =>
      if op ≠ .eq ∧ op ≠ .ltu then
        some { a with
          regs := a.regs.set64 .rax (op.eval (a.regs.get64 .rax) (a.regs.get64 .rcx)), zf := none, cf := none,
          k := a.k + 1 }
      else none
  | .subRsp n => some
      { a with
        regs := a.regs.set64 .rsp (a.regs.get64 .rsp - BitVec.ofNat 64 n), zf := none, cf := none,
        k := a.k + 1 }
  | .addRsp n => some
      { a with
        regs := a.regs.set64 .rsp (a.regs.get64 .rsp + BitVec.ofNat 64 n), zf := none, cf := none,
        k := a.k + 1 }
  | .cmp => some
      { a with
        zf := some (decide (a.regs.get64 .rax = a.regs.get64 .rcx)),
        cf := some (decide ((a.regs.get64 .rax).toNat < (a.regs.get64 .rcx).toNat)), k := a.k + 1 }
  | .setcc cc => (ccval a cc).map fun b =>
      { a with regs := a.regs.set (.low .rax .W8) (BitVec.ofNat 8 b.toNat), k := a.k + 1 }
  | .movzxReg R S => some
      { a with regs := a.regs.set64 R (((a.regs.get64 S).extractLsb' 0 8).zeroExtend 64), k := a.k + 1 }
  | .test => some { a with zf := some (decide (a.regs.get64 .rax = 0)), cf := none, k := a.k + 1 }
  | .jcc cc l =>
      match ccval a cc with
      | some true => (findLabel prog l).map fun j => { a with k := j }
      | some false => some { a with k := a.k + 1 }
      | none => none
  | .jmp l => (findLabel prog l).map fun j => { a with k := j }
  | .call l =>
      if (Flat.readBytes a.mem (a.regs.get64 .rsp - 8).toNat 8).isSome ∧ (a.regs.get64 .rsp - 8).toNat + 8 ≤ 2 ^ 64 then
        (findLabel prog l).map fun j =>
          { a with
            regs := a.regs.set64 .rsp (a.regs.get64 .rsp - 8),
            mem := writeF a.mem (a.regs.get64 .rsp - 8).toNat 8 (prog.toExecutable.addrOf (a.k + 1)).toBitVec.toInt,
            k := j }
      else none
  | .ret =>
      match Flat.readBytes a.mem (a.regs.get64 .rsp).toNat 8 with
      | some bs => (findAddr prog (Int64.ofBitVec (Mem.ofBytes bs))).map fun j =>
          { a with regs := a.regs.set64 .rsp (a.regs.get64 .rsp + 8), k := j }
      | none => none

/-- One step of the abstract machine: an instruction, a label, a crossing
of the boundary, or the environment's next action. -/
def astep (B : ABnd) (a : AM) (sc : List EnvAct) : Option (Option Event × AM × List EnvAct) :=
  if a.waiting then
    match sc, a.ctl with
    | .ret v acc :: sc', .ext sv ra :: ctl' =>
      match aAcc a.mem acc with
      | none => none
      | some mem' =>
      match Flat.readBytes mem' sv.rsp.toNat 8 with
      | some bs =>
        match findAddr prog (Int64.ofBitVec (Mem.ofBytes bs)) with
        | some j =>
          if Mem.ofBytes bs = ra ∧ sv.Holds { a.regs with rsp := sv.rsp } then
            some (some (.extRet v acc),
              { a with
                regs := { a.regs with rax := UInt64.ofBitVec v, rsp := sv.rsp + 8 }, mem := mem', zf := none, cf := none,
                k := j, ctl := ctl', waiting := false }, sc')
          else none
        | none => none
      | none => none
    | .call f args sp acc :: sc', ctl =>
      match findLabel prog f, findLabel prog B.envRet with
      | some j, some je =>
        let regs := setArgs { rsp := UInt64.ofNat sp } args
        match aAcc (writeF a.mem regs.rsp.toNat 8 (prog.toExecutable.addrOf je).toBitVec.toInt) acc with
        | none => none
        | some mem' =>
        if NotEnv ctl = true ∧ B.exported f = true ∧ args.length ≤ 6 ∧ (regs.rsp.toNat + 8) % 16 = 0 ∧
            B.stackLo ≤ regs.rsp.toNat ∧ regs.rsp.toNat + 8 ≤ B.bound ctl ∧
            (Flat.readBytes a.mem regs.rsp.toNat 8).isSome ∧ regs.rsp.toNat + 8 ≤ 2 ^ 64 ∧
            (Flat.readBytes mem' regs.rsp.toNat 8).map Mem.ofBytes = some (prog.toExecutable.addrOf je).toBitVec ∧
            (argRegs regs).take args.length = args then
          some (some (.callIn f args acc),
            { regs, mem := mem'
              k := j, ctl := .env { Saved.of regs with rsp := regs.rsp + 8 } :: ctl, waiting := false }, sc')
        else none
      | _, _ => none
    | _, _ => none
  else
    match prog[a.k]? with
    | some (.label g) =>
      if g = B.envRet then
        match a.ctl with
        | .env sv :: ctl' =>
          if sv.Holds a.regs then some (some (.retOut a.regs.rax.toBitVec), { a with ctl := ctl', waiting := true }, sc)
          else none
        | _ => none
      else
        match B.exts.lookup g with
        | some n =>
          if n ≤ 6 ∧ (a.regs.rsp.toNat + 8) % 16 = 0 ∧ (Flat.readBytes a.mem a.regs.rsp.toNat 8).isSome ∧
              B.stackLo ≤ a.regs.rsp.toNat ∧ a.regs.rsp.toNat + 8 ≤ B.top then
            some (some (.extCall g ((argRegs a.regs).take n)),
              { a with ctl := .ext (Saved.of a.regs) a.retAddr :: a.ctl, waiting := true }, sc)
          else none
        | none => some (none, { a with k := a.k + 1 }, sc)
    | some d =>
      match AI.decode d with
      | some ai => if prog[a.k]? = some ai.enc then (aexec prog a ai).map fun a' => (none, a', sc) else none
      | none => none
    | none => none

/-- Run `n` steps; at the end the environment must have control with
nothing pending and the script used up. -/
def arun (B : ABnd) : Nat → List EnvAct → AM → Option (List Event)
  | 0, sc, a => if a.waiting = true ∧ a.ctl = [] ∧ sc = [] then some [] else none
  | n + 1, sc, a =>
    match astep prog B a sc with
    | some (e, a', sc') => (arun B n sc' a').map (e.toList ++ ·)
    | none => none

end

/-- The machine data agree with the abstract machine. -/
structure DRel (a : AM) (d : MachineData) : Prop where
  regs : d.regs = a.regs
  mem : byte d.dmem = a.mem
  df : d.df = false
  zf : ∀ b, a.zf = some b → d.status.zf = b
  cf : ∀ b, a.cf = some b → d.status.cf = b

def ARel (prog : Program) [WellFormedLayout prog] (a : AM) (x : XState) : Prop :=
  ∃ d, DRel a d ∧
    if a.waiting then ∃ pc, x = .wait ⟨d, pc⟩ a.ctl else x = .run ⟨d, prog.toExecutable.addrOf a.k⟩ a.ctl

/-- From `x`, some run with trace `tr` ends in a final state. -/
def Fin (I : Image) (tr : List Event) (x : XState) : Prop :=
  ∃ t, Star (X64.lts I) x tr t ∧ (X64.lts I).final t

theorem ccval_sound {a : AM} {d : MachineData} (hd : DRel a d) {cc : CondCode} {b : Bool} (h : ccval a cc = some b) :
    cc.interp d.status = b := by
  cases cc <;> simp only [ccval, reduceCtorEq] at h
  · exact hd.cf b h
  · obtain ⟨b', h', rfl⟩ := Option.map_eq_some_iff.mp h; simp [CondCode.interp, hd.cf b' h']
  · exact hd.zf b h
  · obtain ⟨b', h', rfl⟩ := Option.map_eq_some_iff.mp h; simp [CondCode.interp, hd.zf b' h']

theorem findLabel_sound {prog : Program} [WellFormedLayout prog] {l : String} {j : Nat}
    (h : findLabel prog l = some j) : prog[j]? = some (.label l) := by
  have := List.find?_some h; simpa using this

theorem findAddr_sound {prog : Program} [WellFormedLayout prog] {pc : Int64} {j : Nat}
    (h : findAddr prog pc = some j) : prog.toExecutable.addrOf j = pc := by
  have := List.find?_some h; simpa using this

theorem byte_lt_of_isSome {m : DataMem} {a : Nat} (h : (byte m a).isSome) : a < 2 ^ 64 := by
  unfold byte at h; split at h
  · assumption
  · cases h

/-- The interpreter's accesses are the environment's (`Accesses`). -/
theorem aAcc_sound : ∀ (acc : List Access) {m : DataMem} {f f' : Nat → Option (BitVec 8)},
    byte m = f → aAcc f acc = some f' → ∃ m', Accesses m acc m' ∧ byte m' = f'
  | [], m, f, f', hm, h => by
    simp only [aAcc, Option.some.injEq] at h; subst h; exact ⟨m, .nil, hm⟩
  | .read a v :: acc, m, f, f', hm, h => by
    simp only [aAcc] at h
    split at h
    · rename_i hv
      obtain ⟨m', h1, h2⟩ := aAcc_sound acc hm h
      exact ⟨m', .read (by rw [hm]; exact hv) h1, h2⟩
    · cases h
  | .write a v :: acc, m, f, f', hm, h => by
    simp only [aAcc] at h
    split at h
    · rename_i hv
      have hs : (byte m a).isSome := by rw [hm]; exact hv
      have hm' : byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) = fun b => if b = a then some v else f b := by
        funext b; rw [byte_insert _ (byte_lt_of_isSome hs), hm]
      obtain ⟨m', h1, h2⟩ := aAcc_sound acc hm' h
      exact ⟨m', .write hs h1, h2⟩
    · cases h

theorem binop_enc {op : BinOp} (h : op ≠ .eq ∧ op ≠ .ltu) : Codegen.binop op = [(AI.binop op).enc] := by
  cases op <;> simp_all [Codegen.binop, AI.enc]

section
variable {I : Image} {prog : Program} [l : WellFormedLayout prog]

theorem fin_of {a' : AM} {tr : List Event} (hc : ∀ x', ARel prog a' x' → Fin I tr x') (hw : a'.waiting = false)
    {d : MachineData} (hd : DRel a' d) : Fin I tr (.run ⟨d, prog.toExecutable.addrOf a'.k⟩ a'.ctl) :=
  hc _ ⟨d, hd, by simp [hw]⟩

theorem DRel.setRegs {a a' : AM} {d : MachineData} (hd : DRel a d) {d' : MachineData} (hr : d'.regs = a'.regs)
    (hm' : a'.mem = a.mem) (hz : a'.zf = none) (hc : a'.cf = none) (hm : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    DRel a' d' :=
  ⟨hr, (by rw [hm, hm']; exact hd.mem), hdf.trans hd.df, fun _ h => (by rw [hz] at h; cases h),
    fun _ h => (by rw [hc] at h; cases h)⟩

theorem addr_label (hG : Good I prog) {j : Nat} {g : String} (hj : prog[j]? = some (.label g)) :
    I.addr g = some (prog.toExecutable.addrOf j) := by
  unfold Image.addr; rw [hG.exe]; exact label_at hj

/-- One abstract instruction is a step of the machine. -/
theorem aexec_sound (hG : Good I prog) {a a' : AM} {ai : AI} (hk : prog[a.k]? = some ai.enc)
    (h : aexec prog a ai = some a') (hrun : a.waiting = false) {d : MachineData} (hd : DRel a d) {tr : List Event}
    (hc : ∀ x', ARel prog a' x' → Fin I tr x') : Fin I tr (.run ⟨d, prog.toExecutable.addrOf a.k⟩ a.ctl) := by
  show Runs I a.ctl tr (X64.lts I).final ⟨d, prog.toExecutable.addrOf a.k⟩
  letI := prog.toExecutable.labels
  cases ai with
  | movImm R v =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_movImm (hG.perm hk) ?_)
    simp only [WpF]
    exact fin_of hc hrun ⟨by rw [setReg64]; simp [hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
  | movReg R S =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_movReg (hG.perm hk) ?_)
    simp only [WpF]
    exact fin_of hc hrun ⟨by rw [setReg64]; simp [hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
  | load8 R B off =>
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    refine runs_instr hG hk rfl (wp_load8 (bs := bs) (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hbs) ?_)
    simp only [WpF]
    exact fin_of hc hrun ⟨by rw [setReg64]; simp [hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
  | store8 B off R =>
    simp only [aexec] at h
    split at h
    · rename_i hcond
      obtain ⟨hs, hA⟩ := hcond
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hs
      refine runs_instr hG hk rfl (wp_store8 (old := old) hG.ro (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hold) ?_)
      simp only [WpF]
      refine fin_of hc hrun ⟨hd.regs, ?_, hd.df, hd.zf, hd.cf⟩
      rw [hd.regs]; exact byte_store_eq hd.mem hA
    · cases h
  | load1 R B off =>
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp h
    refine runs_instr hG hk rfl (wp_load1 (bs := bs) (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hbs) ?_)
    simp only [WpF]
    exact fin_of hc hrun ⟨by rw [setReg64]; simp [hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
  | store1 B off R =>
    simp only [aexec] at h
    split at h
    · rename_i hcond
      obtain ⟨hs, hA⟩ := hcond
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hs
      refine runs_instr hG hk rfl (wp_store1 (old := old) hG.ro (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hold) ?_)
      simp only [WpF]
      refine fin_of hc hrun ⟨hd.regs, ?_, hd.df, hd.zf, hd.cf⟩
      rw [hd.regs]; exact byte_store_eq hd.mem hA
    · cases h
  | probe =>
    simp only [aexec] at h
    split at h
    · rename_i hs
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hs
      refine runs_instr hG hk rfl (wp_probe (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hbs) fun st => ?_)
      simp only [WpF]
      exact fin_of hc hrun ⟨hd.regs, hd.mem, hd.df, fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · cases h
  | binop op =>
    simp only [aexec] at h
    split at h
    · rename_i hop
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨i, hi⟩ : ∃ i, (AI.binop op).enc = .instr i := by
        cases op <;> simp_all [AI.enc, Codegen.binop, i64]
      have hk' := hk; rw [hi] at hk'
      refine runs_instr hG hk' rfl ?_
      rw [← hi]
      refine binop_code op hop (hG.perm hk) (fun d' hd' => ?_) _ (binop_enc hop)
      simp only [WpF]
      exact fin_of hc hrun (hd.setRegs (by rw [hd'.1, hd.regs]) rfl rfl rfl hd'.2.1 hd'.2.2)
    · cases h
  | subRsp n =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_subRsp (hG.perm hk) fun d' hd' => ?_)
    simp only [WpF]
    exact fin_of hc hrun (hd.setRegs (by rw [hd'.1, hd.regs]) rfl rfl rfl hd'.2.1 hd'.2.2)
  | addRsp n =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_addRsp (hG.perm hk) fun d' hd' => ?_)
    simp only [WpF]
    exact fin_of hc hrun (hd.setRegs (by rw [hd'.1, hd.regs]) rfl rfl rfl hd'.2.1 hd'.2.2)
  | cmp =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_cmp (hG.perm hk) fun st hz hcf => ?_)
    simp only [WpF]
    rw [hd.regs] at hz hcf
    refine fin_of hc hrun ⟨hd.regs, hd.mem, hd.df, fun b hb => ?_, fun b hb => ?_⟩
    · cases hb; exact Bool.eq_iff_iff.mpr (by simpa using hz)
    · cases hb; exact Bool.eq_iff_iff.mpr (by simpa using hcf)
  | setcc cc =>
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    refine runs_instr hG hk rfl (wp_setcc (hG.perm hk) ?_)
    simp only [WpF]
    rw [ccval_sound hd hb]
    exact fin_of hc hrun ⟨by simp [MachineData.setReg, hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
  | movzxReg R S =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_movzxReg (hG.perm hk) ?_)
    simp only [WpF]
    exact fin_of hc hrun ⟨by rw [setReg64]; simp [hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
  | test =>
    simp only [aexec, Option.some.injEq] at h; subst h
    refine runs_instr hG hk rfl (wp_test (hG.perm hk) fun st hz => ?_)
    simp only [WpF]
    rw [hd.regs] at hz
    refine fin_of hc hrun ⟨hd.regs, hd.mem, hd.df, fun b hb => ?_, fun _ h => (by cases h)⟩
    cases hb; exact Bool.eq_iff_iff.mpr (by simpa using hz)
  | jcc cc lb =>
    simp only [aexec] at h
    refine runs_instr hG hk rfl (wp_jcc (hG.perm hk) ?_)
    cases hcc : ccval a cc with
    | none => rw [hcc] at h; cases h
    | some b =>
      rw [ccval_sound hd hcc]
      cases b with
      | true =>
        rw [hcc] at h
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [ite_true, WpF]
        rw [label!_at (findLabel_sound hj)]
        exact fin_of hc hrun ⟨hd.regs, hd.mem, hd.df, hd.zf, hd.cf⟩
      | false =>
        rw [hcc] at h; simp only [Option.some.injEq] at h; subst h
        simp only [Bool.false_eq_true, ite_false, WpF]
        exact fin_of hc hrun ⟨hd.regs, hd.mem, hd.df, hd.zf, hd.cf⟩
  | jmp lb =>
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    refine runs_instr hG hk rfl (wp_jmp (hG.perm hk) ?_)
    simp only [WpF]
    rw [label!_at (findLabel_sound hj)]
    exact fin_of hc hrun ⟨hd.regs, hd.mem, hd.df, hd.zf, hd.cf⟩
  | call lb =>
    simp only [aexec] at h
    split at h
    · rename_i hcond
      obtain ⟨hs, hA⟩ := hcond
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hs
      refine runs_instr hG hk rfl (wp_call (old := old) hG.ro (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hold) ?_)
      simp only [WpF]
      rw [label!_at (findLabel_sound hj)]
      refine fin_of hc hrun ⟨by simp [hd.regs], ?_, hd.df, hd.zf, hd.cf⟩
      rw [hd.regs]; exact byte_store_eq hd.mem hA
    · cases h
  | ret =>
    simp only [aexec] at h
    split at h
    · rename_i bs hbs
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      refine runs_instr hG hk rfl (wp_ret (hG.perm hk) (by rw [hd.mem, hd.regs]; exact hbs) ?_)
      simp only [WpF]
      rw [← findAddr_sound hj]
      exact fin_of hc hrun ⟨by simp [hd.regs], hd.mem, hd.df, hd.zf, hd.cf⟩
    · cases h

/-- One step of the abstract machine is a step of the machine, or (at a
label) none. -/
theorem astep_sound (hG : Good I prog) {B : ABnd} (hB : B.OK I) {a a' : AM} {sc sc' : List EnvAct}
    {e : Option Event} (h : astep prog B a sc = some (e, a', sc')) {x : XState} (hx : ARel prog a x)
    {tr : List Event} (hc : ∀ x', ARel prog a' x' → Fin I tr x') : Fin I (e.toList ++ tr) x := by
  obtain ⟨d, hd, hx⟩ := hx
  unfold astep at h
  by_cases hw : a.waiting = true
  · simp only [hw, ↓reduceIte] at h hx
    obtain ⟨pc, rfl⟩ := hx
    split at h
    · -- the environment returns
      rename_i v acc sc'' sv ra ctl' hctl
      split at h
      · cases h
      rename_i mem' hacc
      obtain ⟨m', hA, hm'⟩ := aAcc_sound acc hd.mem hacc
      split at h
      · rename_i bs hbs
        split at h
        · rename_i j hj
          split at h
          · rename_i hH
            obtain ⟨rfl, hH⟩ := hH
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            let d' : MachineData := { d with regs := { a.regs with rax := UInt64.ofBitVec v, rsp := sv.rsp + 8 }, dmem := m' }
            have hstep := X64.Step.extRet (I := I) (s := ⟨d, pc⟩) (sv := sv) (ctl := ctl') (v := v) (acc := acc)
              (m' := m') (d' := d') (ra := Mem.ofBytes bs)
              ⟨_, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, hA⟩
              rfl hH rfl rfl hd.df
            rw [← findAddr_sound hj] at hstep
            obtain ⟨t, ht, hf⟩ := hc (.run ⟨d', prog.toExecutable.addrOf j⟩ ctl')
              ⟨d', ⟨rfl, hm', hd.df, fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simp⟩
            rw [hctl]
            exact ⟨t, .step hstep ht, hf⟩
          · cases h
        · cases h
      · cases h
    · -- the environment calls in
      rename_i f args sp acc sc''
      split at h
      · rename_i j je hj hje
        generalize hregs : setArgs { rsp := UInt64.ofNat sp } args = regs at *
        split at h
        · cases h
        rename_i mem' hacc
        split at h
        · rename_i hcond
          obtain ⟨hne, hexp, hlen, hal, hlo, hhi, hmapped, hA, hret, hargs⟩ := hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hmapped
          let ret := prog.toExecutable.addrOf je
          let mh := Mem.storeInt d.dmem (BitVec.ofNat 64 regs.rsp.toNat) 8 ret.toBitVec.toInt
          obtain ⟨m', hAcc, hm'⟩ := aAcc_sound acc (byte_store_eq (m := d.dmem) hd.mem hA) hacc
          have hkeep := MemKeeps.store8 (lo := I.stackLo) (hi := X64.bound I a.ctl) (m := d.dmem) ret.toBitVec
            (by rw [hd.mem]; exact hold) hA
            (by rw [hB.lo]; exact hlo) (by rw [ABnd.bound_eq hB]; exact hhi)
          have hstep := X64.Step.callIn (I := I) (s := ⟨d, pc⟩) (ctl := a.ctl) (f := f) (args := args) (acc := acc)
            (m' := m') (d' := { regs, dmem := m' }) (pc := prog.toExecutable.addrOf j) (ret := ret)
            (fun sv ctl' he => by rw [he] at hne; simp [NotEnv] at hne) (hB.exp f hexp) (addr_label hG (findLabel_sound hj))
            (by rw [hB.env]; exact addr_label hG (findLabel_sound hje)) hlen
            ⟨mh, fun x => ⟨(hkeep x).2, fun _ => (hkeep x).1⟩, hAcc⟩ hal (by rw [hB.lo]; exact hlo)
            (by rw [ABnd.bound_eq hB]; exact hhi)
            (by rw [load64_cat8, hm']; exact hret) hargs rfl rfl
          obtain ⟨t, ht, hf⟩ := hc (.run ⟨{ regs, dmem := m' }, prog.toExecutable.addrOf j⟩
              (.env { Saved.of regs with rsp := regs.rsp + 8 } :: a.ctl)) ⟨{ regs, dmem := m' },
            ⟨rfl, hm', rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩, by simp⟩
          exact ⟨t, .step hstep ht, hf⟩
        · cases h
      · cases h
    · cases h
  · have hw' : a.waiting = false := by simpa using hw
    simp only [hw', Bool.false_eq_true, ↓reduceIte] at h hx
    subst hx
    split at h
    · rename_i g hk
      split at h
      · -- return to the environment
        rename_i hg
        split at h
        · rename_i sv ctl' hctl
          split at h
          · rename_i hH
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hstep := X64.Step.retOut (I := I) (s := ⟨d, prog.toExecutable.addrOf a.k⟩) (sv := sv) (ctl := ctl')
              (by rw [hB.env, ← hg]; exact addr_label hG hk) (by rw [hd.regs]; exact hH) hd.df
            obtain ⟨t, ht, hf⟩ := hc (.wait ⟨d, prog.toExecutable.addrOf a.k⟩ ctl')
              ⟨d, ⟨hd.regs, hd.mem, hd.df, hd.zf, hd.cf⟩, by simp⟩
            rw [← hctl] at hstep
            rw [hd.regs] at hstep
            exact ⟨t, .step hstep ht, hf⟩
          · cases h
        · cases h
      · split at h
        · -- a call out
          rename_i hg n hn
          split at h
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hstep := X64.Step.extCall (I := I) (s := ⟨d, prog.toExecutable.addrOf a.k⟩) (ctl := a.ctl) (g := g)
              (n := n) (by rw [hB.ext]; exact hn) hcond.1 (addr_label hG hk) (by rw [hd.regs]; exact hcond.2.1) hd.df
              (ra := a.retAddr)
              (by
                obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hcond.2.2.1
                rw [load64_cat8, hd.regs, hd.mem, hbs]; simp [AM.retAddr, hbs])
              (by rw [hd.regs, hB.lo]; exact hcond.2.2.2.1) (by rw [hd.regs, hB.top]; exact hcond.2.2.2.2)
            obtain ⟨t, ht, hf⟩ := hc (.wait ⟨d, prog.toExecutable.addrOf a.k⟩
              (.ext (Saved.of a.regs) a.retAddr :: a.ctl))
              ⟨d, ⟨hd.regs, hd.mem, hd.df, hd.zf, hd.cf⟩, by simp⟩
            rw [hd.regs] at hstep
            exact ⟨t, .step hstep ht, hf⟩
          · cases h
        · -- a label: no step
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := fin_of hc rfl ⟨hd.regs, hd.mem, hd.df, hd.zf, hd.cf⟩ (d := d)
          rwa [label_pc hk] at this
    · rename_i dd hk hnl
      split at h
      · rename_i ai hai
        split at h
        · rename_i henc
          obtain ⟨a'', ha'', he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact aexec_sound hG henc ha'' hw' hd hc
        · cases h
      · cases h
    · cases h

/-- **Soundness of the checker.** If `arun` returns a trace, the machine
has a complete run with that trace from any state the start agrees with. -/
theorem arun_sound (hG : Good I prog) {B : ABnd} (hB : B.OK I) :
    ∀ (n : Nat) {sc : List EnvAct} {a : AM} {tr : List Event}, arun prog B n sc a = some tr →
      ∀ {x : XState}, ARel prog a x → Fin I tr x := by
  intro n
  induction n with
  | zero =>
    intro sc a tr h x hx
    simp only [arun] at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨d, hd, hx⟩ := hx
      simp only [hcond.1, ↓reduceIte] at hx
      obtain ⟨pc, rfl⟩ := hx
      rw [hcond.2.1]
      exact ⟨_, .refl _, trivial⟩
    · cases h
  | succ n ih =>
    intro sc a tr h x hx
    simp only [arun] at h
    split at h
    · rename_i e a' sc' hs
      obtain ⟨tr', htr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact astep_sound hG hB hs hx fun x' hx' => ih htr hx'
    · cases h

end

end VerifiedCC.Spike.CodegenProof
