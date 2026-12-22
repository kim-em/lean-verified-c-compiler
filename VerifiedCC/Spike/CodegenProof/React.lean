/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Diverge

/-!
# A compiled fixture with an infinite trace (fifteenth review)

`Beh.react` (`Sem/Behaviour.lean`) had no compiled witness. Here the
exported `main` of `reactProg` is `while (1) { r = f(); }`, `f` external:
`.loop (.const 1) (.ext "r" "f" [])`. The environment always returns `0`
from `f`, with no memory accesses. Compiled (after constant propagation,
which leaves it unchanged, `react_transf`) and loaded in `fixImage` from
the loaded state `tinyState`, the machine has the behaviour `.react
reactStream` (`react_machine`): the stream `callIn main`, then `extCall f
[]`, `extRet 0 []` forever. The environment calls `main`, the prologue runs
to the head of the loop (`ReactHead`), and from the head, whatever the
memory in `main`'s frame and the flags, the loop calls `f`, takes the
return of `0` and comes back to the head (`react_cycle`), so the run goes
on forever with these two events each time round (`Behaves.react_of_cycle`).
The source has the same behaviour (`react_source`): after `callIn main`,
the loop steps into its body, calls out, takes the return and steps back.
`react_spike_correct` checks that `spike_correct` applies to the fixture.
-/

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- `long main(void) { long r; while (1) { r = f(); } }`, exported, `f`
external. -/
def reactMain : Func := { params := [], exported := true, body := .loop (.const 1) (.ext "r" "f" []) }

def reactProg : Prog := { funcs := [("main", reactMain)], globals := [] }

def reactF : Prog := fixProg reactProg

/-- Constant propagation leaves the program as it is. -/
theorem react_transf (fm : FloatModel) : ConstProp.transfProg fm reactProg = reactProg := rfl

theorem react_compiles : (compile reactF (fun _ => none)).toBool = true := by decide +kernel

instance reactLayout : WellFormedLayout (fixOut reactF).code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

abbrev reactCode : Code := (fixOut reactF).code

abbrev reactImage : Image := fixImage reactF (fixOut reactF)

theorem react_good : Good reactImage reactCode :=
  fix_good (fixOut_ok react_compiles) (by decide) (by decide +kernel)

/-- The address of `envRet`, which the environment pushes as the return
address. -/
def reactRet : Int64 := reactCode.toExecutable.addrOf 20

theorem react_addr_ret : reactImage.addr reactImage.envRet = some reactRet :=
  label_at (prog := reactCode) (j := 20) (by decide +kernel)

theorem react_addr_main : reactImage.addr "main" = some (reactCode.toExecutable.addrOf 0) :=
  label_at (prog := reactCode) (j := 0) (by decide +kernel)

theorem react_addr_f : reactImage.addr "f" = some (reactCode.toExecutable.addrOf 18) :=
  label_at (prog := reactCode) (j := 18) (by decide +kernel)

theorem react_arity_f : reactImage.extArity "f" = some 0 := by
  show (fixOut reactF).externs.lookup "f" = some 0
  have : (fixOut reactF).externs = [("f", 0)] := by decide +kernel
  rw [this]; rfl

/-- Memory at the call in: the return address pushed at `tinySp`. -/
def reactMem₀ : DataMem := Mem.storeInt tinyState.data.dmem (BitVec.ofNat 64 tinySp) 8 reactRet.toBitVec.toInt

/-- The machine at the call in: `rsp = tinySp`, every other register zero. -/
def reactEntry : MachineData := { regs := { rsp := UInt64.ofNat tinySp }, dmem := reactMem₀ }

/-- `m` maps the stack as the loaded memory does, and agrees with
`reactMem₀` outside `main`'s frame and the return slot of the call of
`f`, `[0x1FFD8, 0x1FFF8)`. -/
def RMem (m : DataMem) : Prop := MemKeeps 0x1FFD8 0x1FFF8 reactMem₀ m

theorem reactMem₀_keeps : MemKeeps reactImage.stackLo reactImage.top tinyState.data.dmem reactMem₀ := by
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp
    (readBytes_isSome (m := byte tinyState.data.dmem) (a := tinySp) (n := 8)
      fun i hi => tiny_stack_some _ (by simp only [tinySp]; omega) (by simp only [tinySp]; omega))
  exact MemKeeps.store8 _ hold (by decide) (by decide) (by decide)

theorem RMem.some {m : DataMem} (h : RMem m) (a n : Nat) (h1 : 0x11000 ≤ a) (h2 : a + n ≤ 0x20000) :
    ∃ bs, Flat.readBytes (byte m) a n = some bs :=
  Option.isSome_iff_exists.mp (readBytes_isSome fun i hi => by
    rw [(h (a + i)).1, (reactMem₀_keeps (a + i)).1]; exact tiny_stack_some _ (by omega) (by omega))

theorem RMem.store {m : DataMem} (h : RMem m) (A : Nat) (v : BitVec 64) (h1 : 0x1FFD8 ≤ A)
    (h2 : A + 8 ≤ 0x1FFF8) : RMem (Mem.storeInt m (BitVec.ofNat 64 A) 8 v.toInt) := by
  obtain ⟨old, hold⟩ := h.some A 8 (by omega) (by omega)
  exact h.trans (MemKeeps.store8 v hold (by omega) h1 h2)

theorem react_readRet {m : DataMem} (h : RMem m) :
    Flat.readBytes (byte m) tinySp 8 = some (Mem.bytesOf reactRet.toBitVec) := by
  rw [h.readBytes (by simp only [tinySp]; omega)]; exact readBytes_storeInt8 _ _ _ (by decide)

/-- The head of the loop: the label `.Lvcc0`, at index 5, with `rsp` at
`0x1FFE8` (`main`'s frame of 16 bytes below the return address), every
other register zero, the direction flag clear, the stack mapped as loaded
and the bytes above the frame as at the call in; any flags. -/
def ReactHead (ctl : List Ctl) (x : XState) : Prop :=
  ∃ d : MachineData, x = .run ⟨d, reactCode.toExecutable.addrOf 5⟩ ctl ∧
    d.regs = { rsp := UInt64.ofNat 0x1FFE8 } ∧ d.df = false ∧ RMem d.dmem

theorem react_holds : Saved.Holds (Saved.of { rax := 1, rsp := UInt64.ofNat 0x1FFD8 })
    { rax := 0, rsp := UInt64.ofNat 0x1FFD8 } := by
  unfold Saved.Holds Saved.of; decide

/-- **The loop calls `f` and comes back to its head.** From the head,
`mov rax, 1; test rax, rax; jz end` falls through (`rax` is 1, whatever
the flags `test` leaves undefined); `sub rsp, 8; call f` pushes the return
address and reaches the stub of `f`, where the machine calls out
(`extCall f []`); the environment returns `0` with no accesses (`extRet 0
[]`), restoring the registers (all zero but `rax` and `rsp`); `add rsp, 8;
mov [rsp + 8], rax; jmp top` stores `r` and returns to the head. -/
theorem react_cycle (ctl : List Ctl) (x : XState) (hx : ReactHead ctl x) :
    ∃ x', Plus (X64.lts reactImage) x [.extCall "f" [], .extRet 0 []] x' ∧ ReactHead ctl x' := by
  obtain ⟨d, rfl, hr, hdf, hm⟩ := hx
  have hG := react_good
  have hk5 : reactCode[5]? = some (.label ".Lvcc0") := by decide +kernel
  have hk6 : reactCode[6]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 1))))) := by
    decide +kernel
  have hk7 : reactCode[7]? = some (i64 (.test (.reg Reg.rax) (.reg Reg.rax))) := by decide +kernel
  have hk8 : reactCode[8]? = some (i64 (w := .W64) (.jcc .z ".Lvcc1")) := by decide +kernel
  have hk9 : reactCode[9]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
  have hk10 : reactCode[10]? = some (i64 (w := .W64) (.call (relTo "f") false)) := by decide +kernel
  have hk11 : reactCode[11]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by
    decide +kernel
  have hk12 : reactCode[12]? = some (i64 (.mov (.mem (Ad .rsp 8)) (.reg (.low .rax .W64)))) := by decide +kernel
  have hk13 : reactCode[13]? = some (i64 (w := .W64) (.jmp (relTo ".Lvcc0") false)) := by decide +kernel
  have hf : reactCode[18]? = some (.label "f") := by decide +kernel
  letI := reactCode.toExecutable.labels
  rw [show reactCode.toExecutable.addrOf 5 = reactCode.toExecutable.addrOf 6 from (label_pc hk5).symm]
  -- After `f` returns 0: from `add rsp, 8` back to the head.
  have hafter : ∀ (d : MachineData), d.regs = { rax := 0, rsp := UInt64.ofNat 0x1FFE0 } → RMem d.dmem →
      d.df = false → Runs reactImage ctl [] (ReactHead ctl) ⟨d, reactCode.toExecutable.addrOf 11⟩ := by
    intro d hr hm hdf
    -- add rsp, 8
    refine runs_instr hG hk11 rfl ?_
    refine wp_addRsp (n := 8) (hG.perm hk11) fun d11 h11 => ?_
    simp only [WpF]
    have hr11 : d11.regs = { rsp := UInt64.ofNat 0x1FFE8 } := by rw [h11.1, hr]; decide
    -- store `r`
    refine runs_instr hG hk12 rfl ?_
    obtain ⟨old, hold⟩ := (h11.2.1 ▸ hm).some 0x1FFF0 8 (by omega) (by omega)
    have hA : (d11.regs.get64 .rsp).toNat + 8 = 0x1FFF0 := by rw [hr11]; rfl
    refine wp_store8 hG.ro (hG.perm hk12) (by rw [hA]; exact hold) ?_
    simp only [WpF]
    -- jmp top
    refine runs_instr hG hk13 rfl ?_
    refine wp_jmp (hG.perm hk13) ?_
    simp only [WpF, label!_at hk5]
    refine ⟨_, .refl _, _, rfl, hr11, by rw [h11.2.2]; exact hdf, ?_⟩
    rw [hA]; exact (h11.2.1 ▸ hm).store _ _ (by omega) (by omega)
  -- mov rax, 1
  refine runs1_instr hG hk6 rfl ?_
  refine wp_movImm (R := .rax) (v := 1) (hG.perm hk6) ?_
  simp only [WpF, setReg64]
  -- test rax, rax
  refine runs_instr hG hk7 rfl ?_
  refine wp_test (hG.perm hk7) fun st hz => ?_
  simp only [WpF]
  have hzf : st.zf = false := by
    cases h : st.zf with
    | false => rfl
    | true =>
      have := hz.mp h
      rw [hr] at this
      simp [Reg64s.get64, Reg64s.set64] at this
  -- jz end: not taken
  refine runs_instr hG hk8 rfl ?_
  refine wp_jcc (hG.perm hk8) ?_
  simp only [CondCode.interp, hzf, Bool.false_eq_true, ↓reduceIte, WpF]
  -- sub rsp, 8
  refine runs_instr hG hk9 rfl ?_
  refine wp_subRsp (n := 8) (hG.perm hk9) fun d9 h9 => ?_
  simp only [WpF]
  have hr9 : d9.regs = { rax := 1, rsp := UInt64.ofNat 0x1FFE0 } := by
    rw [h9.1]; dsimp only; rw [hr]; decide
  have hm9 : RMem d9.dmem := by rw [h9.2.1]; exact hm
  have hdf9 : d9.df = false := by rw [h9.2.2]; exact hdf
  -- call f
  refine runs_instr hG hk10 rfl ?_
  have hsp9 : (d9.regs.get64 .rsp - 8).toNat = 0x1FFD8 := by rw [hr9]; rfl
  obtain ⟨old9, hold9⟩ := hm9.some 0x1FFD8 8 (by omega) (by omega)
  refine wp_call hG.ro (hG.perm hk10) (by rw [hsp9]; exact hold9) ?_
  simp only [WpF, label!_at hf]
  -- at the stub of `f`: call out, and the environment returns 0
  rw [hsp9]
  have hr10 : d9.regs.set64 .rsp (d9.regs.get64 .rsp - 8) = { rax := 1, rsp := UInt64.ofNat 0x1FFD8 } := by
    rw [hr9]; decide
  rw [hr10]
  let m10 := Mem.storeInt d9.dmem (BitVec.ofNat 64 0x1FFD8) 8 (reactCode.toExecutable.addrOf (10 + 1)).toBitVec.toInt
  have hm10 : RMem m10 := hm9.store _ _ (by omega) (by omega)
  let dr : MachineData := { regs := { rax := 0, rsp := UInt64.ofNat 0x1FFE0 }, dmem := m10 }
  have hld : load64 m10 (UInt64.ofNat 0x1FFD8).toNat =
      some (Mem.ofBytes (Mem.bytesOf (reactCode.toExecutable.addrOf (10 + 1)).toBitVec)) := by
    rw [load64_cat8]
    exact congrArg (Option.map Mem.ofBytes) (readBytes_storeInt8 _ 0x1FFD8 _ (by decide))
  simp only [ofBytes_bytesOf] at hld
  have hout := X64.Step.extCall (I := reactImage) (ctl := ctl) (g := "f") (n := 0)
    (s := ⟨{ d9 with regs := { rax := 1, rsp := UInt64.ofNat 0x1FFD8 }, dmem := m10 },
      reactCode.toExecutable.addrOf 18⟩)
    react_arity_f (by decide) react_addr_f (by dsimp only; decide) hdf9 hld
    (by dsimp only [reactImage, fixImage]; decide) (by dsimp only [reactImage, fixImage]; decide)
  have hback := X64.Step.extRet (I := reactImage) (acc := []) (v := 0) (d' := dr)
    (ra := (reactCode.toExecutable.addrOf (10 + 1)).toBitVec)
    (s := ⟨{ d9 with regs := { rax := 1, rsp := UInt64.ofNat 0x1FFD8 }, dmem := m10 },
      reactCode.toExecutable.addrOf 18⟩)
    (sv := Saved.of { rax := 1, rsp := UInt64.ofNat 0x1FFD8 }) (ctl := ctl)
    ⟨_, fun a => ⟨fun _ => rfl, fun _ => rfl⟩, .nil⟩
    rfl react_holds (by dsimp only [dr]; decide) (by dsimp only [dr]; decide) rfl
  simp only [Int64.ofBitVec_toBitVec] at hback
  obtain ⟨t, hs, ht⟩ := hafter dr rfl hm10 rfl
  exact ⟨t, .step hout (.step hback hs), ht⟩

/-- The infinite trace of the fixture: `callIn main`, then `extCall f []`,
`extRet 0 []` forever. -/
def reactStream : Nat → Event := cycleStream [.callIn "main" [] []] (.extCall "f" []) [.extRet 0 []]

/-- The stream is the one described: its first events. -/
theorem reactStream_start :
    streamTake reactStream 6 =
      [.callIn "main" [] [], .extCall "f" [], .extRet 0 [], .extCall "f" [], .extRet 0 [], .extCall "f" []] := by
  decide

/-- Every event after the first: `extCall f []` at odd positions, `extRet
0 []` at even ones. -/
theorem reactStream_succ (n : Nat) :
    reactStream (n + 1) = if n % 2 = 0 then .extCall "f" [] else .extRet 0 [] := by
  have hn : ¬ (n + 1 < 1) := by omega
  simp only [reactStream, cycleStream, List.length_singleton, hn, ↓reduceDIte, Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- **The compiled `while (1) { r = f(); }` has an infinite trace.** From
the loaded state, the environment calls `main`, and the machine then
calls `f` and takes its return of `0` forever: the behaviour `.react
reactStream`. -/
theorem react_machine : Behaves (X64.lts reactImage) (.wait tinyState []) (.react reactStream) := by
  have hG := react_good
  let sv : Saved := { Saved.of reactEntry.regs with rsp := reactEntry.regs.rsp + 8 }
  -- The environment calls `main`.
  have hcall : X64.Step reactImage (.wait tinyState []) (some (.callIn "main" [] []))
      (.run ⟨reactEntry, reactCode.toExecutable.addrOf 0⟩ [.env sv]) := by
    refine .callIn (fun _ _ h => by cases h) ⟨reactMain, rfl, rfl⟩ react_addr_main react_addr_ret (by decide)
      ⟨_, fun a => ⟨(reactMem₀_keeps a).2, fun h => (reactMem₀_keeps a).1⟩, .nil⟩ (by decide) (by decide)
      (by decide) ?_ rfl rfl rfl
    rw [load64_cat8]
    show (Flat.readBytes (byte reactMem₀) tinySp 8).map Mem.ofBytes = _
    rw [react_readRet (MemKeeps.refl _ _ _)]; simp [ofBytes_bytesOf]
  -- The prologue reaches the head of the loop.
  have hrun : Runs reactImage [.env sv] [] (ReactHead [.env sv]) ⟨reactEntry, reactCode.toExecutable.addrOf 0⟩ := by
    have hk1 : reactCode[1]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 16))))) := by
      decide +kernel
    have hk2 : reactCode[2]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by
      decide +kernel
    have hk3 : reactCode[3]? = some (i64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (Int64.ofBitVec 0))))) := by
      decide +kernel
    have hk4 : reactCode[4]? = some (i64 (.mov (.mem (Ad .rsp 8)) (.reg (.low .rax .W64)))) := by decide +kernel
    letI := reactCode.toExecutable.labels
    refine runs_label (k := 0) (lb := "main") (by decide +kernel) ?_
    -- sub rsp, 16
    refine runs_instr hG hk1 rfl ?_
    refine wp_subRsp (n := 16) (hG.perm hk1) fun d1 h1 => ?_
    simp only [WpF]
    have hr1 : d1.regs = { rsp := UInt64.ofNat 0x1FFE8 } := by rw [h1.1]; decide
    have hm1 : RMem d1.dmem := by rw [h1.2.1]; exact MemKeeps.refl _ _ _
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
    -- store `r := 0`
    refine runs_instr hG hk4 rfl ?_
    have hA : ((d1.regs.set64 .rax 0).get64 .rsp).toNat + 8 = 0x1FFF0 := by rw [hr1]; rfl
    obtain ⟨old, hold⟩ := hm1.some 0x1FFF0 8 (by omega) (by omega)
    refine wp_store8 hG.ro (hG.perm hk4) (by rw [hA]; exact hold) ?_
    simp only [WpF]
    refine ⟨_, .refl _, _, rfl, by dsimp only; rw [hr1]; decide, by rw [h1.2.2]; rfl, ?_⟩
    rw [hA]; exact hm1.store _ _ (by omega) (by omega)
  obtain ⟨t, hs, ht⟩ := hrun
  exact Behaves.react_of_cycle (by simpa using Star.step hcall hs) (ReactHead [.env sv]) ht _ _
    (react_cycle [.env sv])

/-- **The source has the same infinite trace.** After `callIn main`, the
loop steps into its body (the condition `1` is true), calls `f` (`extCall
f []`, no argument to convert or expose), takes the return of `0` with no
accesses (`extRet 0 []`), and steps back to the loop, forever. -/
theorem react_source (fm : FloatModel) (genv : String → Option BlockId) :
    Behaves (Spike.lts fm reactProg genv) (.wait [] Mem.empty) (.react reactStream) := by
  have hnot : ∀ x k env stk', ([] : List Frame) ≠ .internal x k env :: stk' := fun _ _ _ _ h => by cases h
  let head : Locals → State := fun env => .run reactMain.body .stop env [] Mem.empty
  have hcall : Star (Spike.lts fm reactProg genv) (.wait [] Mem.empty) [.callIn "main" [] []]
      (head (bindParams [] [])) :=
    Star.step (L := Spike.lts fm reactProg genv)
      (Step.callIn (f := "main") (args := []) (acc := []) (fn := reactMain) hnot rfl rfl rfl .nil) (.refl _)
  refine Behaves.react_of_cycle hcall (fun s => ∃ env, s = head env) ⟨_, rfl⟩ _ _ fun s ⟨env, hs⟩ =>
    ⟨head (env.set "r" (.int 0)), ?_, _, rfl⟩
  subst hs
  have hexp : Mem.ExposeClosure [] Mem.empty Mem.empty :=
    .done fun b blk _ h => by simp [Mem.empty] at h
  have h1 := Step.loopT (fm := fm) (P := reactProg) (genv := genv) (c := .const 1) (body := .ext "r" "f" [])
    (k := .stop) (env := env) (stk := []) (m := Mem.empty) rfl
  have h2 := Step.ext (fm := fm) (P := reactProg) (genv := genv) (x := "r") (f := "f") (args := [])
    (k := .loop (.const 1) (.ext "r" "f" []) .stop) (env := env) (stk := []) (m := Mem.empty) rfl .nil hexp
  have h3 := Step.extRet (fm := fm) (P := reactProg) (genv := genv) (x := "r")
    (k := .loop (.const 1) (.ext "r" "f" []) .stop) (env := env) (stk := []) (m := Mem.empty) (v := 0) .nil
  have h4 := Step.skipLoop (fm := fm) (P := reactProg) (genv := genv) (c := .const 1) (body := .ext "r" "f" [])
    (k := .stop) (env := env.set "r" (.int 0)) (stk := []) (m := Mem.empty)
  simpa [head, reactMain] using Plus.step (L := Spike.lts fm reactProg genv) h1
    (Star.step h2 (Star.step h3 (Star.single h4)))

/-- The loader assumption holds for `tinyState` in `reactImage`. -/
theorem react_loaded : Loaded reactImage tinyState := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  have hnone : ∀ a, ¬ (0x11000 ≤ a ∧ a < 0x11000 + 0xF000) → byte tinyState.data.dmem a = none := fun a ha => by
    have := hb a; rw [decide_eq_false ha] at this
    show byte (stackMem 0x11000 0xF000) a = none
    cases h : byte (stackMem 0x11000 0xF000) a with
    | none => rfl
    | some => rw [h] at this; cases this
  refine ⟨fun r hr a h1 h2 => hnone a ?_, by decide, by simp only [reactImage, fixImage]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => hnone a ?_, fun a h1 h2 => ?_, ?_, hnone _ (by omega),
    by decide, by decide, fix_boundary (fixOut_ok react_compiles) (by decide) (by decide +kernel),
    fix_extent (by decide) (by decide +kernel), labels_of_compile (fixOut_ok react_compiles) rfl,
    ⟨by decide, by decide, fun a h => hnone a (by omega)⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩
  all_goals simp only [reactImage, fixImage] at *
  · simp only [List.mem_singleton] at hr; subst hr; simp only at h1 h2; omega
  · omega
  · have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · omega

/-- The flat memory of `tinyState` and the empty source memory are
related, for `reactProg` compiled into `reactImage`. -/
theorem react_initRel (fm : FloatModel) :
    Bridge.InitRel (ConstProp.transfProg fm reactProg) (fun _ => none)
      { stackLo := 0x11000, globalAddr := fun _ => none, overhead := (fixOut reactF).frame } Mem.empty
      (byte tinyState.data.dmem) reactImage.top (fun _ => none) := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  rw [react_transf]
  constructor <;> simp [Mem.empty, VerifiedCC.Spike.blockAlign, reactProg, reactImage, fixImage]
  · intro a h1 h2
    have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · intro g; have := EndToEnd.frame_aligned (fixOut_ok react_compiles) g
    simpa [VerifiedCC.Spike.blockAlign] using this

/-- **`spike_correct` applies to the fixture**: the machine's infinite
trace is one the source permits (and the source has the same one,
`react_source`). -/
theorem react_spike_correct (fm : FloatModel) :
    Refines (X64.lts reactImage) (.wait tinyState []) (Spike.lts fm reactProg (fun _ => none))
      (.wait [] Mem.empty) := by
  have hc : compile (ConstProp.transfProg fm reactProg) (fun _ => none) = .ok (fixOut reactF) := by
    rw [react_transf]; exact fixOut_ok react_compiles
  have hsize : Kraken.Program.size (fixOut reactF).code ≤ 0x7000 := by decide +kernel
  have hs : reactLayout.start.toBitVec.toNat = 0x1000 := by decide
  exact EndToEnd.spike_correct (l := reactLayout) fm hc reactImage rfl (fun _ => rfl)
    (fun _ => Iff.rfl) rfl
    ⟨(0x1000, 0x8000), List.mem_singleton_self _, by rw [hs]; decide, by rw [hs]; show 0x1000 + _ ≤ 0x8000; omega⟩
    (by simp only [reactImage, fixImage, guardSize]; omega) rfl
    _ rfl rfl rfl tinyState react_loaded _ (fun _ => rfl) _ _ _ (react_initRel fm)

end VerifiedCC.Spike.CodegenProof
