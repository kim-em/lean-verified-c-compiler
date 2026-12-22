/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Fixtures

/-!
# A compiled fixture that diverges silently (fourteenth review)

`Beh.diverge` (`Sem/Behaviour.lean`) had no compiled witness. Here the
exported `main` of `spinProg` is `while (1) {}`: `.loop (.const 1) .skip`.
Compiled (after constant propagation, which leaves it unchanged,
`spin_transf`) and loaded in `fixImage` from the loaded state `tinyState`,
the machine has the behaviour `.diverge [callIn main]` (`spin_diverges`):
the environment calls `main`, the prologue runs, and the loop
`mov rax, 1; test rax, rax; jz end; jmp top` returns to its head after
four silent steps, whatever the state there (`spin_cycle`), so it runs
forever without an event (`Behaves.diverge_of_cycle`). The source has the
same behaviour (`spin_source_diverges`): after `callIn main` the loop
statement steps to its body `skip` and back, two silent steps.
`spin_spike_correct` checks that `spike_correct` applies to the fixture.
-/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- `long main(void) { while (1) {} }`, exported. -/
def spinMain : Func := { params := [], exported := true, body := .loop (.const 1) .skip }

def spinProg : Prog := { funcs := [("main", spinMain)], globals := [] }

def spinF : Prog := fixProg spinProg

/-- Constant propagation leaves the program as it is. -/
theorem spin_transf (fm : FloatModel) : ConstProp.transfProg fm spinProg = spinProg := rfl

theorem spin_compiles : (compile spinF (fun _ => none)).toBool = true := by decide +kernel

instance spinLayout : WellFormedLayout (fixOut spinF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

abbrev spinCode : Code := (fixOut spinF).code

abbrev spinImage : Image := fixImage spinF (fixOut spinF)

theorem spin_good : Good spinImage spinCode :=
  fix_good (fixOut_ok spin_compiles) (by decide) (by decide +kernel)

/-- An instruction that cannot fault takes a silent step, so the run from
it takes at least one step (`runs_instr` with `Plus`). -/
theorem runs1_instr {I : Image} {prog : Program} [l : WellFormedLayout prog] {ctl : List Ctl}
    {tr : List Event} {P : XState → Prop} (hG : Good I prog) {k : Nat} {i : Instr}
    (hk : prog[k]? = some (.instr i)) {s : MachineState} (hpc : s.pc = prog.toExecutable.addrOf k)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem (fun _ => False) (Runs I ctl tr P)
        (Directive.interp (.instr i) s.data ⟨prog.toExecutable.addrOf k, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    ∃ t, Plus (X64.lts I) (.run s ctl) tr t ∧ P t := by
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

/-- The head of the loop: the label `.Lvcc0`, at index 4, with any machine
data, the environment's call pending. -/
def SpinHead (ctl : List Ctl) (x : XState) : Prop := ∃ d, x = .run ⟨d, spinCode.toExecutable.addrOf 4⟩ ctl

/-- **The loop returns to its head.** From the head, whatever the machine
data, `mov rax, 1; test rax, rax; jz end; jmp top` takes four silent steps
back to the head: `rax` is 1, so the flags `test` sets say nonzero and the
conditional jump falls through, whatever the flags it leaves undefined. -/
theorem spin_cycle (ctl : List Ctl) (x : XState) (hx : SpinHead ctl x) :
    ∃ x', Plus (X64.lts spinImage) x [] x' ∧ SpinHead ctl x' := by
  obtain ⟨d, rfl⟩ := hx
  have hG := spin_good
  have hk4 : spinCode[4]? = some (.label ".Lvcc0") := by decide +kernel
  have hk5 : spinCode[5]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 1))))) := by
    decide +kernel
  have hk6 : spinCode[6]? = some (i64 (.test (.reg Reg.rax) (.reg Reg.rax))) := by decide +kernel
  have hk7 : spinCode[7]? = some (i64 (w := .W64) (.jcc .z ".Lvcc1")) := by decide +kernel
  have hk8 : spinCode[8]? = some (i64 (w := .W64) (.jmp (relTo ".Lvcc0") false)) := by decide +kernel
  letI := spinCode.toExecutable.labels
  rw [show spinCode.toExecutable.addrOf 4 = spinCode.toExecutable.addrOf 5 from (label_pc hk4).symm]
  -- mov rax, 1
  refine runs1_instr hG hk5 rfl ?_
  refine wp_movImm (R := .rax) (v := 1) (hG.perm hk5) ?_
  simp only [WpF]
  -- test rax, rax
  refine runs_instr hG hk6 rfl ?_
  refine wp_test (hG.perm hk6) fun st hz => ?_
  simp only [WpF]
  have hzf : st.zf = false := by
    cases h : st.zf with
    | false => rfl
    | true =>
      have := hz.mp h
      simp [MachineData.setReg, Reg64s.set, Reg64s.get64, Reg64s.set64] at this
  -- jz end: not taken
  refine runs_instr hG hk7 rfl ?_
  refine wp_jcc (hG.perm hk7) ?_
  simp only [CondCode.interp, hzf, Bool.false_eq_true, ↓reduceIte, WpF]
  -- jmp top
  refine runs_instr hG hk8 rfl ?_
  refine wp_jmp (hG.perm hk8) ?_
  simp only [WpF, label!_at hk4]
  exact ⟨_, .refl _, _, rfl⟩

/-- The address of `envRet`, which the environment pushes as the return
address. -/
def spinRet : Int64 := spinCode.toExecutable.addrOf 13

theorem spin_addr_ret : spinImage.addr spinImage.envRet = some spinRet :=
  label_at (prog := spinCode) (j := 13) (by decide +kernel)

theorem spin_addr_main : spinImage.addr "main" = some (spinCode.toExecutable.addrOf 0) :=
  label_at (prog := spinCode) (j := 0) (by decide +kernel)

/-- Memory at the call: the loaded memory with the return address pushed
at `tinySp`. -/
def spinMem : DataMem := Mem.storeInt tinyState.data.dmem (BitVec.ofNat 64 tinySp) 8 spinRet.toBitVec.toInt

/-- The machine at the call: `rsp = tinySp`, every other register zero. -/
def spinEntry : MachineData := { regs := { rsp := UInt64.ofNat tinySp }, dmem := spinMem }

theorem spin_keeps : MemKeeps spinImage.stackLo spinImage.top tinyState.data.dmem spinMem := by
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp
    (readBytes_isSome (m := byte tinyState.data.dmem) (a := tinySp) (n := 8)
      fun i hi => tiny_stack_some _ (by simp only [tinySp]; omega) (by simp only [tinySp]; omega))
  exact MemKeeps.store8 _ hold (by decide) (by decide) (by decide)

theorem spin_readRet : Flat.readBytes (byte spinMem) tinySp 8 = some (Mem.bytesOf spinRet.toBitVec) :=
  readBytes_storeInt8 _ _ _ (by decide)

theorem spin_mem_some (a : Nat) (h1 : 0x11000 ≤ a) (h2 : a < 0x20000) : (byte spinMem a).isSome := by
  rw [(spin_keeps a).1]; exact tiny_stack_some a h1 h2

/-- **The compiled `while (1) {}` diverges silently.** From the loaded
state, the environment calls `main`, and the machine then runs forever
without another event: the behaviour `.diverge [callIn main]`. -/
theorem spin_diverges :
    Behaves (X64.lts spinImage) (.wait tinyState []) (.diverge [.callIn "main" [] []]) := by
  have hG := spin_good
  let sv : Saved := { Saved.of spinEntry.regs with rsp := spinEntry.regs.rsp + 8 }
  -- The environment calls `main`.
  have hcall : X64.Step spinImage (.wait tinyState []) (some (.callIn "main" [] []))
      (.run ⟨spinEntry, spinCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) ⟨spinMain, rfl, rfl⟩ spin_addr_main spin_addr_ret (by decide)
      ⟨_, fun a => ⟨(spin_keeps a).2, fun h => (spin_keeps a).1⟩, .nil⟩ (by decide) (by decide) (by decide)
      ?_ rfl rfl rfl
    rw [load64_cat8]
    show (Flat.readBytes (byte spinMem) tinySp 8).map Mem.ofBytes = _
    rw [spin_readRet]; simp [ofBytes_bytesOf]
  -- The prologue reaches the head of the loop.
  have hrun : Runs spinImage [.env sv] [] (SpinHead [.env sv]) ⟨spinEntry, spinCode.toExecutable.addrOf 0⟩ := by
    have hk1 : spinCode[1]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
    have hk2 : spinCode[2]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by decide +kernel
    have hk3 : spinCode[3]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 0))))) := by
      decide +kernel
    letI := spinCode.toExecutable.labels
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
        fun i hi => by rw [h1.2.1, hr1]; exact spin_mem_some _ (by omega) (by omega))
    refine wp_probe (hG.perm hk2) hbs fun st => ?_
    simp only [WpF]
    -- mov rax, 0
    refine runs_instr hG hk3 rfl ?_
    refine wp_movImm (R := .rax) (v := 0) (hG.perm hk3) ?_
    simp only [WpF]
    exact ⟨_, .refl _, _, rfl⟩
  obtain ⟨t, hs, ht⟩ := hrun
  exact Behaves.diverge_of_cycle (by simpa using Star.step hcall hs) (SpinHead [.env sv]) ht
    (spin_cycle [.env sv])

/-- **The source diverges silently too.** After `callIn main`, the loop
steps to its body `skip` (the condition `1` is true) and back to itself,
forever. -/
theorem spin_source_diverges (fm : FloatModel) (genv : String → Option BlockId) :
    Behaves (Spike.lts fm spinProg genv) (.wait [] Mem.empty) (.diverge [.callIn "main" [] []]) := by
  have hnot : ∀ x k env stk', ([] : List Frame) ≠ .internal x k env :: stk' := fun _ _ _ _ h => by cases h
  let head : State := .run (.loop (.const 1) .skip) .stop (bindParams [] []) [] Mem.empty
  have hcall : Star (Spike.lts fm spinProg genv) (.wait [] Mem.empty) [.callIn "main" [] []] head := by
    exact Star.step (L := Spike.lts fm spinProg genv)
      (Step.callIn (f := "main") (args := []) (acc := []) (fn := spinMain) hnot rfl rfl rfl .nil) (.refl _)
  refine Behaves.diverge_of_cycle hcall (· = head) rfl fun s hs => ⟨head, ?_, rfl⟩
  subst hs
  simpa using Plus.step (L := Spike.lts fm spinProg genv) (Step.loopT rfl) (Star.single Step.skipLoop)

/-- The loader assumption holds for `tinyState` in `spinImage`. -/
theorem spin_loaded : Loaded spinImage tinyState := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  have hnone : ∀ a, ¬ (0x11000 ≤ a ∧ a < 0x11000 + 0xF000) → byte tinyState.data.dmem a = none := fun a ha => by
    have := hb a; rw [decide_eq_false ha] at this
    show byte (stackMem 0x11000 0xF000) a = none
    cases h : byte (stackMem 0x11000 0xF000) a with
    | none => rfl
    | some => rw [h] at this; cases this
  refine ⟨fun r hr a h1 h2 => hnone a ?_, by decide, by simp only [spinImage, fixImage]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => hnone a ?_, fun a h1 h2 => ?_, ?_, hnone _ (by omega),
    by decide, by decide, fix_boundary (fixOut_ok spin_compiles) (by decide) (by decide +kernel),
    fix_extent (by decide) (by decide +kernel), labels_of_compile (fixOut_ok spin_compiles) rfl,
    ⟨by decide, by decide, fun a h => hnone a (by omega)⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩
  all_goals simp only [spinImage, fixImage] at *
  · simp only [List.mem_singleton] at hr; subst hr; simp only at h1 h2; omega
  · omega
  · have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · omega

/-- The flat memory of `tinyState` and the empty source memory are
related, for `spinProg` compiled into `spinImage`. -/
theorem spin_initRel (fm : FloatModel) :
    Bridge.InitRel (ConstProp.transfProg fm spinProg) (fun _ => none)
      { stackLo := 0x11000, globalAddr := fun _ => none, overhead := (fixOut spinF).frame } Mem.empty
      (byte tinyState.data.dmem) spinImage.top (fun _ => none) := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  rw [spin_transf]
  constructor <;> simp [Mem.empty, VerifiedCC.Spike.blockAlign, spinProg, spinImage, fixImage]
  · intro a h1 h2
    have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · intro g; have := EndToEnd.frame_aligned (fixOut_ok spin_compiles) g; simpa [VerifiedCC.Spike.blockAlign] using this

/-- **`spike_correct` applies to the fixture**: the machine's divergence is
one the source permits (and the source diverges in the same way,
`spin_source_diverges`). -/
theorem spin_spike_correct (fm : FloatModel) :
    Refines (X64.lts spinImage) (.wait tinyState []) (Spike.lts fm spinProg (fun _ => none)) (.wait [] Mem.empty) := by
  have hc : compile (ConstProp.transfProg fm spinProg) (fun _ => none) = .ok (fixOut spinF) := by
    rw [spin_transf]; exact fixOut_ok spin_compiles
  have hsize : Kraken.Program.size (fixOut spinF).code ≤ 0x7000 := by decide +kernel
  have hs : spinLayout.start.toBitVec.toNat = 0x1000 := by decide
  exact EndToEnd.spike_correct (l := spinLayout) fm hc spinImage rfl (fun _ => rfl)
    (fun _ => Iff.rfl) rfl
    ⟨(0x1000, 0x8000), List.mem_singleton_self _, by rw [hs]; decide, by rw [hs]; show 0x1000 + _ ≤ 0x8000; omega⟩
    (by simp only [spinImage, fixImage, guardSize]; omega) rfl
    _ rfl rfl rfl tinyState spin_loaded _ (fun _ => rfl) _ _ _ (spin_initRel fm)

end VerifiedCC.Spike.CodegenProof
