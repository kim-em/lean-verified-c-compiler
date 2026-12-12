/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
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
      WpF I (fun _ => False) (Runs I ctl tr P)
        (Directive.interp (.instr i) s.data ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    Runs I ctl tr P s := by
  have hstep : Executable.step I.exe s .done = (letI := prog.toExecutable.labels
      Directive.interp (.instr i) s.data ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩
        (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [hG.exe, step_at hk (size_pos hk) s hpc, hpc, next_pc hk]
  rw [← hstep] at hw
  have hni : ¬ Intercepted I s.pc := hpc ▸ hG.plain k i hk
  have hsz : ∃ d ∈ I.exe.directivesAtAddress s.pc, 0 < d.size := by
    rw [hG.exe, hpc]; exact sized_at hk (size_pos hk)
  obtain ⟨o, ho⟩ := Out.exists I.perms (Executable.step I.exe s .done)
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
    tiny_exp rfl ⟨tiny_code.1, tiny_code.2, by decide⟩ tiny_guard (by decide) (fun _ => rfl) rfl rfl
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
    [.callIn "main" [] [] [], .retOut 7] (.wait s' []) ∧ (X64.lts tinyImage).final (.wait s' []) := by
  have hG := tiny_good
  let sv : Saved := { Saved.of tinyEntry.regs with rsp := tinyEntry.regs.rsp + 8 }
  -- The environment calls `main`.
  have hcall : X64.Step tinyImage (.wait tinyState []) (some (.callIn "main" [] [] []))
      (.run ⟨tinyEntry, tinyCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) rfl tiny_addr_main tiny_addr_ret (by decide) (fun _ h => by cases h)
      ⟨_, .nil, fun a => ⟨(tiny_keeps a).2, fun h => (tiny_keeps a).1⟩⟩ (by decide) (by decide) (by decide)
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
  codeLo := 0x1000
  codeHi := 0x2000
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
    ⟨by rw [hstart]; simp only [extImage]; omega, by rw [hstart]; simp only [extImage]; omega, by decide⟩
    (by simp only [extImage, guardSize]; omega) (by decide) (fun _ => rfl) rfl rfl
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
    [.callIn "main" [] [] [], .extCall "g" [], .extRet 42 [] [], .retOut 42] (.wait s' []) ∧
      (X64.lts extImage).final (.wait s' []) := by
  have hG := ext_good
  let sv : Saved := { Saved.of extEntry.regs with rsp := extEntry.regs.rsp + 8 }
  have hcall : X64.Step extImage (.wait tinyState []) (some (.callIn "main" [] [] []))
      (.run ⟨extEntry, extCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) rfl ext_addr_main ext_addr_ret (by decide) (fun _ h => by cases h)
      ⟨_, .nil, fun a => ⟨(extMem₀_keeps a).2, fun h => (extMem₀_keeps a).1⟩⟩ (by decide) (by decide) (by decide)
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
  have hk6 : extCode[6]? = some (i64 (w := .W64) (.call (relTo "g"))) := by decide +kernel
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
    refine wp_store8 (hG.perm hk8) (by rw [hA]; exact hold) ?_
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
  have hrun : Runs extImage [.env sv] [.extCall "g" [], .extRet 42 [] [], .retOut 42]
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
    refine wp_store8 (hG.perm hk4) (by rw [hA]; exact hold) ?_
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
    refine wp_call (hG.perm hk6) (by rw [hsp5]; exact hold5) ?_
    simp only [WpF, label!_at hg]
    -- at the stub of `g`: call out, and the environment returns 42
    rw [hsp5]
    have hr6 : d5.regs.set64 .rsp (d5.regs.get64 .rsp - 8) = { rsp := UInt64.ofNat 0x1FFD8 } := by
      rw [hr5]; decide
    rw [hr6]
    let m6 := Mem.storeInt d5.dmem (BitVec.ofNat 64 0x1FFD8) 8 (extCode.toExecutable.addrOf (6 + 1)).toBitVec.toInt
    have hm6 : ExtMem m6 := hm5.store _ _ (by omega) (by omega)
    let dr : MachineData := { regs := { rax := 42, rsp := UInt64.ofNat 0x1FFE0 }, dmem := m6 }
    have hout := X64.Step.extCall (I := extImage) (ctl := [.env sv]) (g := "g") (n := 0)
      (s := ⟨{ d5 with regs := { rsp := UInt64.ofNat 0x1FFD8 }, dmem := m6 }, extCode.toExecutable.addrOf 15⟩)
      (by simp [extImage]) (by decide) ext_addr_g (by dsimp only; decide) hdf5
    have hback := X64.Step.extRet (I := extImage) (r := []) (w := []) (v := 42) (d' := dr)
      (s := ⟨{ d5 with regs := { rsp := UInt64.ofNat 0x1FFD8 }, dmem := m6 }, extCode.toExecutable.addrOf 15⟩)
      (sv := Saved.of { rsp := UInt64.ofNat 0x1FFD8 }) (ctl := [.env sv])
      (fun _ h => by cases h) ⟨_, .nil, fun a => ⟨fun _ => rfl, fun _ => rfl⟩⟩
      (by rw [load64_cat8]; exact congrArg (Option.map Mem.ofBytes) (readBytes_storeInt8 _ _ _ (by decide)))
      rfl ext_holds₁ (by dsimp only [dr]; decide) (by dsimp only [dr]; decide) rfl
    simp only [ofBytes_bytesOf, Int64.ofBitVec_toBitVec] at hback
    obtain ⟨t, hs, ht⟩ := hafter dr rfl hm6 rfl
    exact ⟨t, .step hout (.step hback hs), ht⟩
  obtain ⟨t, hs, s', rfl⟩ := hrun
  exact ⟨s', .step hcall hs, trivial⟩

end VerifiedCC.Spike.CodegenProof
