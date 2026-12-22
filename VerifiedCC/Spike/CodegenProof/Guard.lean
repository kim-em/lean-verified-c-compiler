/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof

/-!
# Checks of the guard rule

The target permits a fault only for a stack access whose first unmapped
byte is in the guard (`Step.guard`, `GuardFault`, `StackFaultAt`). These
checks pin the rule down:

* `probe_guard`: the generated stack probe `cmp byte [rsp], 0` of the
  compiled `tinyProg`, with `rsp` in the guard, steps to `fault`, and that
  is its only step (`CodegenProof/Exhaustion.lean` reaches such a fault
  from a loaded state, after `callIn`, and relates it to the source);
* `load_guard_stuck`: a load through another register, `mov rax, [rbx]`
  with `rbx` in the guard and ample stack, is a fault in the guard
  (`GuardFault` holds of it) but not a stack access, so the machine's only
  step records the fault in the failed state `failHw` (stuck, not the
  permitted `fault`);
* `straddle_below_guard`: an eight-byte `mov rax, [rsp]` at `guardLo - 4`,
  whose first four bytes are mapped and whose fifth is the first byte of
  the guard, is a guard fault;
* `straddle_stackLo`: an eight-byte `mov rax, [rsp]` at `stackLo - 4`,
  starting in the guard and ending in the stack, is a guard fault;
* `load_below_guard_stuck`: the same load at `guardLo - 4` with nothing
  mapped below the guard faults outside the guard: its only step is to
  `failHw`;
* `callMem_push_guard`: `call [rax]` with `[rax]` mapped and `rsp - 8` in
  the guard: the return-address push faults in the guard, an implicit stack
  access, so the only step is to `fault`;
* `callMem_load_stuck`: `call [rax]` with `rax` in the guard and ample
  stack: the load of the target faults in the guard, but through a
  non-stack operand, so the machine's only step is to `failHw`;
* `callMem32_push_guard`: `call [eax]`, at the 32-bit address size, with
  the truncated `[eax]` mapped and the full `rsp - 8` in the guard: the
  return-address push (which uses all of `rsp`) faults in the guard, an
  implicit stack access at any address size, so the only step is to
  `fault`;
* `callRsp_load_guard`: `call [rsp - 8]` with `rsp` at `stackLo`: the load
  of the target from the stack faults in the guard; the operand is on the
  stack, so the instruction is a stack access and the only step is to
  `fault` (seventh review);
* `ret32_load_guard`: `ret` at the 32-bit address size with the full
  `rsp` in the guard: the return-address load (eight bytes at all of
  `rsp`) faults in the guard, an implicit stack access, so the only step
  is to `fault`.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

variable {I : Image} {prog : Program} [l : WellFormedLayout prog]

/-- An instruction every outcome of which is a guard fault, at a stack
access: its only step is to `fault`, and it takes it. -/
theorem only_fault_of {k : Nat} {i : Instr} (hexe : I.exe = prog.toExecutable) (hk : prog[k]? = some (.instr i))
    {s : MachineState} (hpc : s.pc = prog.toExecutable.addrOf k) (hni : ¬ Intercepted I s.pc)
    (hr : InCode I prog k) {F : Fault → Prop} (hF : ∀ f, F f → GuardFault I s.data.dmem f ∧ (StackInstr i ∨ ImplicitStackFault s.data.regs.rsp i f))
    (ctl : List Ctl)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem F (fun _ => False)
        (Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    (∀ e t, X64.Step I (.run s ctl) e t → e = none ∧ t = .fault) ∧ X64.Step I (.run s ctl) none .fault := by
  have hstep : Executable.step I.exe s .done = (letI := prog.toExecutable.labels
      Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
        (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [hexe, step_at hk (size_pos hk) s hpc, hpc, next_pc hk]
  rw [← hstep] at hw
  refine ⟨fun e t h => ?_, ?_⟩
  · cases h with
    | exec _ _ ho => exact ((WpF.out hw ho).1 _ rfl).elim
    | guard => exact ⟨rfl, rfl⟩
    | hwFault _ _ ho hn =>
      have hf := (WpF.out hw ho).2.1 _ rfl
      refine absurd ⟨(hF _ hf).1, fun c hc i' hi => ?_⟩ hn
      rw [hexe, hpc] at hc; rw [instrs_at hk (size_pos hk) hc hi]
      exact (hF _ hf).2.imp_left (·.at _ _)
    | unimpl _ _ ho => exact absurd rfl ((WpF.out hw ho).2.2 _)
    | extCall h1 _ h3 => exact absurd (Or.inr ⟨_, _, h1, h3⟩) hni
    | retOut h1 => exact absurd (Or.inl h1) hni
  · obtain ⟨o, ho⟩ := Out.exists (I.perms s.data.dmem) (Executable.step I.exe s .done)
    have hsz : Fetch I s.pc := hpc ▸ fetch_at hexe hk (size_pos hk) hr
    have := WpF.out hw ho
    match o, this with
    | .next s', h => exact (h.1 s' rfl).elim
    | .fault f, h =>
      have hst : StackFaultAt I s.pc s.data.regs f := fun c hc i' hi => by
        rw [hexe, hpc] at hc; rw [instrs_at hk (size_pos hk) hc hi]
        exact (hF f (h.2.1 f rfl)).2.imp_left (·.at _ _)
      exact .guard hni hsz ho (hF f (h.2.1 f rfl)).1 hst
    | .unimplemented m, h => exact absurd rfl (h.2.2 m)

/-- `only_fault_of` at a stack access. -/
theorem only_fault {k : Nat} {i : Instr} (hexe : I.exe = prog.toExecutable) (hk : prog[k]? = some (.instr i))
    {s : MachineState} (hpc : s.pc = prog.toExecutable.addrOf k) (hni : ¬ Intercepted I s.pc)
    (hr : InCode I prog k) (hsi : StackInstr i) (ctl : List Ctl)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem (GuardFault I s.data.dmem) (fun _ => False)
        (Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    (∀ e t, X64.Step I (.run s ctl) e t → e = none ∧ t = .fault) ∧ X64.Step I (.run s ctl) none .fault :=
  only_fault_of hexe hk hpc hni hr (fun _ h => ⟨h, .inl hsi⟩) ctl hw

/-- An instruction every outcome of which is a fault, at an address where
the step is not a stack access or the fault is not in the guard: its only
steps are silent and record the fault in `failHw`, a dead state that is not
the permitted `fault`, so the execution is stuck. -/
theorem guard_stuck_of {k : Nat} {i : Instr} (hexe : I.exe = prog.toExecutable) (hk : prog[k]? = some (.instr i))
    {s : MachineState} (hpc : s.pc = prog.toExecutable.addrOf k) (hni : ¬ Intercepted I s.pc)
    {F : Fault → Prop}
    (hF : ∀ f, F f → GuardFault I s.data.dmem f → ∀ p, ¬ (StackInstrAt I s.data.regs p i ∨ ImplicitStackFault s.data.regs.rsp i f))
    (ctl : List Ctl)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem F (fun _ => False)
        (Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    ∀ e t, X64.Step I (.run s ctl) e t → e = none ∧ ∃ f, F f ∧ t = .failHw s f := by
  have hstep : Executable.step I.exe s .done = (letI := prog.toExecutable.labels
      Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
        (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [hexe, step_at hk (size_pos hk) s hpc, hpc, next_pc hk]
  rw [← hstep] at hw
  intro e t h
  cases h with
  | exec _ _ ho => exact ((WpF.out hw ho).1 _ rfl).elim
  | guard _ _ ho hg hst =>
    obtain ⟨pre, hpre, -⟩ := Kraken.Program.directivesAtAddress_addrOf prog hk (size_pos hk)
    exact (hF _ ((WpF.out hw ho).2.1 _ rfl) hg _ <| hst _ (by rw [hexe, hpc, hpre]; exact List.mem_append_right _ (List.mem_singleton_self _)) i rfl).elim
  | hwFault _ _ ho _ => exact ⟨rfl, _, (WpF.out hw ho).2.1 _ rfl, rfl⟩
  | unimpl _ _ ho => exact absurd rfl ((WpF.out hw ho).2.2 _)
  | extCall h1 _ h3 => exact absurd (Or.inr ⟨_, _, h1, h3⟩) hni
  | retOut h1 => exact absurd (Or.inl h1) hni

/-- A mapped byte, read through Kraken's map. -/
theorem get?_isSome_of_byte {m : DataMem} {a : Nat} (h : (byte m a).isSome) :
    (m.get? (BitVec.ofNat 64 a)).isSome := by
  unfold byte at h; split at h
  · simpa using h
  · cases h

/-! ### The generated probe -/

theorem tinyGuard_good : Good tinyImage tinyCode := by
  obtain ⟨_, hS⟩ := setup_of_compile (l := tinyLayout) (L := tinyFlat) tiny_ok (I := tinyImage) rfl tiny_ext
    tiny_exp rfl (by obtain ⟨r, hr, h1, h2⟩ := tiny_code; exact ⟨r, hr, h1, h2, by simp [tinyImage] at hr; subst hr; decide⟩) tiny_guard (by decide) (fun _ => rfl) rfl rfl rfl
  exact hS.good

/-- **The generated probe faults in the guard.** At `main`'s probe
`cmp byte [rsp], 0`, with `rsp` in the guard of the loaded memory, the only
step is to `fault`, and the machine takes it. -/
theorem probe_guard (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hsp : d.regs.rsp = UInt64.ofNat 0x10800) (ctl : List Ctl) :
    (∀ e t, X64.Step tinyImage (.run ⟨d, tinyCode.toExecutable.addrOf 2⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step tinyImage (.run ⟨d, tinyCode.toExecutable.addrOf 2⟩ ctl) none .fault := by
  have hG := tinyGuard_good
  have hk : tinyCode[2]? = some (i64 (w := .W8) (.cmp (.mem (atRsp 0)) (.imm (.int64 0)))) := by decide +kernel
  have hr : (d.regs.get64 .rsp).toNat = 0x10800 := by
    show d.regs.rsp.toBitVec.toNat = _; rw [hsp]; rfl
  have hb : byte d.dmem 0x10800 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  refine only_fault rfl hk rfl (hG.plain 2 _ hk) (hG.inCode 2 (lt_length hk)) stackInstr_probe ctl ?_
  letI := tinyCode.toExecutable.labels
  refine wp_probe_none (hG.perm hk) (mapM_none_of (k := 0) (by decide) (by simpa [hr] using hb))
    (by rw [hm]; exact tiny_loaded.last) ?_
  simp only [GuardFault]
  exact firstUnmapped_base (by decide) (by rw [hr]; exact hb) (by rw [hr]; decide)

/-! ### A hand-written program: loads near the guard -/

/-- `mov rax, [rbx]`; `mov rax, [rsp]`; and the `envRet` stub. -/
def guardCode : Code :=
  [.label "f", i64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rbx 0))),
    i64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rsp 0))), .label Codegen.envRet, .byteArray ⟨#[0xCC]⟩]

instance guardLayout : WellFormedLayout guardCode where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The same address space as `tinyImage`: guard `[0x10000, 0x11000)`,
stack `[0x11000, 0x20000)`. -/
def guardImage : Image where
  exe := guardCode.toExecutable
  extArity := fun _ => none
  exported := fun f => f = "f"
  envRet := Codegen.envRet
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

theorem guard_plain {k : Nat} (hk : k < 3) : ¬ Intercepted guardImage (guardCode.toExecutable.addrOf k) := by
  rintro (h | ⟨g, n, hg, -⟩)
  · have h' : guardCode.toExecutable.labels.label? Codegen.envRet = some (guardCode.toExecutable.addrOf k) := h
    rw [label_at (prog := guardCode) (j := 3) (by decide +kernel)] at h'
    have hz : 0 < guardLayout.size k := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · -- index 0 is a label; it shares the address of index 1
        exact absurd h' (by
          rw [show guardCode.toExecutable.addrOf 0 = guardCode.toExecutable.addrOf 1 from
            (label_pc (prog := guardCode) (k := 0) (lb := "f") (by decide +kernel)).symm]
          exact fun e => addrOf_lt_ne (prog := guardCode) (by decide : 1 < 3)
            (size_pos (prog := guardCode) (k := 1) (i := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rbx 0))) false)
              (by decide +kernel)) (by decide +kernel) (Option.some.inj e).symm)
      · exact size_pos (prog := guardCode) (i := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rbx 0))) false)
          (by decide +kernel)
      · exact size_pos (prog := guardCode) (i := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rsp 0))) false)
          (by decide +kernel)
    exact addrOf_lt_ne (prog := guardCode) (by omega : k < 3) hz (by show k < 5; omega) (Option.some.inj h').symm
  · cases hg

theorem guard_perm1 : guardImage.canExec ⟨guardCode.toExecutable.addrOf 1, guardCode.toExecutable.addrOf 2⟩ := by
  simp only [Image.canExec, guardImage]; decide +kernel

theorem guard_inCode2 : InCode guardImage guardCode 2 := by
  simp only [InCode, guardImage]; decide +kernel

theorem guard_perm2 : guardImage.canExec ⟨guardCode.toExecutable.addrOf 2, guardCode.toExecutable.addrOf 3⟩ := by
  simp only [Image.canExec, guardImage]; decide +kernel

theorem guard_k1 : guardCode[1]? = some (i64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rbx 0)))) := by decide +kernel
theorem guard_k2 : guardCode[2]? = some (i64 (.mov (.reg (.low .rax .W64)) (.mem (Ad .rsp 0)))) := by decide +kernel

/-- **A non-stack load from the guard is stuck.** `mov rax, [rbx]` with
`rbx` in the guard and `rsp` high in the stack: the load faults at a byte
of the guard (`GuardFault` holds of every fault it has), yet it is not a
stack access, so its only step records the fault in `failHw` (not the
permitted `fault`): the execution is stuck. -/
theorem load_guard_stuck (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hbx : d.regs.rbx = UInt64.ofNat 0x10800) (hsp : d.regs.rsp = UInt64.ofNat 0x1FFF0) (ctl : List Ctl) :
    (∀ e t, X64.Step guardImage (.run ⟨d, guardCode.toExecutable.addrOf 1⟩ ctl) e t →
      e = none ∧ t = .failHw ⟨d, guardCode.toExecutable.addrOf 1⟩ (.noRead (accSpan (BitVec.ofNat 64 0x10800) 8))) ∧
      GuardFault guardImage d.dmem (.noRead (accSpan (BitVec.ofNat 64 0x10800) 8)) := by
  have hr : (d.regs.get64 .rbx).toNat = 0x10800 := by
    show d.regs.rbx.toBitVec.toNat = _; rw [hbx]; rfl
  have hb : byte d.dmem 0x10800 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  have hgf : GuardFault guardImage d.dmem (.noRead (accSpan (BitVec.ofNat 64 0x10800) 8)) :=
    firstUnmapped_base (I := guardImage) (by decide) (by simpa using hb) (by simp [guardImage])
  refine ⟨fun e t ht => (guard_stuck_of (F := fun f => f = .noRead (accSpan (BitVec.ofNat 64 0x10800) 8))
    rfl guard_k1 rfl (guard_plain (by decide)) (fun _ hf _ _ h => by
      subst hf; simp [StackInstrAt, StackOp, Operation.memOperands, Operation.ImplicitStack,
          RegOrMem.addrs, Operand.addrs, OnStack, Ad, ImplicitStackFault] at h)
    ctl ?_ e t ht).imp id (fun ⟨_, hf, h⟩ => hf ▸ h), hgf⟩
  letI := guardCode.toExecutable.labels
  refine wp_load8_none (B := .rbx) (off := 0) guard_perm1
    (mapM_none_of (k := 0) (by decide) (by simpa [hr] using hb)) (by rw [hm]; exact tiny_loaded.last)
    (by rw [hr]; decide) ?_
  simp only [hr]

/-- Memory mapped just below the guard, `[0xFF00, 0x10000)`, and nothing
else. -/
def belowMem : DataMem := stackMem 0xFF00 0x100

theorem belowMem_byte (a : Nat) : (byte belowMem a).isSome = decide (0xFF00 ≤ a ∧ a < 0xFF00 + 0x100) :=
  byte_stackMem (by decide) a

theorem belowMem_none {a : Nat} (h : ¬ (0xFF00 ≤ a ∧ a < 0x10000)) : byte belowMem a = none := by
  have := belowMem_byte a; rw [decide_eq_false (by omega)] at this
  cases hb : byte belowMem a with
  | none => rfl
  | some _ => rw [hb] at this; cases this

/-- **An access running into the guard from below is a guard fault.** The
eight-byte `mov rax, [rsp]` at `guardLo - 4`: its first four bytes are
mapped, its fifth (the first unmapped one) is `guardLo`; its only step is to
`fault`, and the machine takes it. -/
theorem straddle_below_guard (d : MachineData) (hm : d.dmem = belowMem)
    (hsp : d.regs.rsp = UInt64.ofNat 0xFFFC) (ctl : List Ctl) :
    (∀ e t, X64.Step guardImage (.run ⟨d, guardCode.toExecutable.addrOf 2⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step guardImage (.run ⟨d, guardCode.toExecutable.addrOf 2⟩ ctl) none .fault := by
  have hr : (d.regs.get64 .rsp).toNat = 0xFFFC := by
    show d.regs.rsp.toBitVec.toNat = _; rw [hsp]; rfl
  refine only_fault rfl guard_k2 rfl (guard_plain (by decide)) guard_inCode2
    (by simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs,
        Operand.addrs, OnStack, Ad]) ctl ?_
  letI := guardCode.toExecutable.labels
  refine wp_load8_none (B := .rsp) (off := 0) guard_perm2
    (mapM_none_of (k := 4) (by decide) (by rw [hm, hr]; exact belowMem_none (by decide)))
    (by rw [hm]; exact belowMem_none (by decide)) (by rw [hr]; decide) ?_
  simp only [GuardFault, hr, Nat.add_zero]
  have hl : (accSpan (BitVec.ofNat 64 0xFFFC) 8).lower.val = 0xFFFC := rfl
  have hu : (accSpan (BitVec.ofNat 64 0xFFFC) 8).upper.val = 0x10004 := rfl
  refine ⟨0x10000, by rw [hl]; decide, by rw [hu]; decide, ?_, fun b h1 h2 => ?_, by decide, by decide⟩
  · rw [hm]; exact belowMem_none (by decide)
  · rw [hm, belowMem_byte]; rw [hl] at h1; simp only [decide_eq_true_eq]; omega

/-- **An access from the guard into the stack is a guard fault.** The
eight-byte `mov rax, [rsp]` at `stackLo - 4` in the loaded memory: its first
byte is in the guard; its only step is to `fault`. -/
theorem straddle_stackLo (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hsp : d.regs.rsp = UInt64.ofNat 0x10FFC) (ctl : List Ctl) :
    (∀ e t, X64.Step guardImage (.run ⟨d, guardCode.toExecutable.addrOf 2⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step guardImage (.run ⟨d, guardCode.toExecutable.addrOf 2⟩ ctl) none .fault := by
  have hr : (d.regs.get64 .rsp).toNat = 0x10FFC := by
    show d.regs.rsp.toBitVec.toNat = _; rw [hsp]; rfl
  have hb : byte d.dmem 0x10FFC = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  refine only_fault rfl guard_k2 rfl (guard_plain (by decide)) guard_inCode2
    (by simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs,
        Operand.addrs, OnStack, Ad]) ctl ?_
  letI := guardCode.toExecutable.labels
  refine wp_load8_none (B := .rsp) (off := 0) guard_perm2
    (mapM_none_of (k := 0) (by decide) (by simpa [hr] using hb)) (by rw [hm]; exact tiny_loaded.last)
    (by rw [hr]; decide) ?_
  simp only [GuardFault, hr, Nat.add_zero]
  exact firstUnmapped_base (I := guardImage) (by decide) (by simpa using hb) (by simp [guardImage])

/-- **An unmapped access below the guard is stuck.** The same load at
`guardLo - 4` with nothing mapped below the guard: its first unmapped byte
is `guardLo - 4`, outside the guard, so its only step records the fault in
`failHw` although the access reaches into the guard. -/
theorem load_below_guard_stuck (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hsp : d.regs.rsp = UInt64.ofNat 0xFFFC) (ctl : List Ctl) :
    ∀ e t, X64.Step guardImage (.run ⟨d, guardCode.toExecutable.addrOf 2⟩ ctl) e t →
      e = none ∧ t = .failHw ⟨d, guardCode.toExecutable.addrOf 2⟩ (.noRead (accSpan (BitVec.ofNat 64 0xFFFC) 8)) := by
  have hr : (d.regs.get64 .rsp).toNat = 0xFFFC := by
    show d.regs.rsp.toBitVec.toNat = _; rw [hsp]; rfl
  have hb : byte d.dmem 0xFFFC = none := by
    rw [hm]
    have := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide) 0xFFFC
    rw [decide_eq_false (by decide)] at this
    show byte (stackMem 0x11000 0xF000) 0xFFFC = none
    cases h : byte (stackMem 0x11000 0xF000) 0xFFFC with
    | none => rfl
    | some _ => rw [h] at this; cases this
  refine fun e t ht => (guard_stuck_of (F := fun f => f = .noRead (accSpan (BitVec.ofNat 64 0xFFFC) 8))
    rfl guard_k2 rfl (guard_plain (by decide)) (fun f hf hg _ _ => ?_) ctl ?_ e t ht).imp id fun ⟨_, hf, h⟩ => hf ▸ h
  · subst hf
    obtain ⟨a, h1, h2, hnone, hlt, hlo, hhi⟩ := hg
    have hl : (accSpan (BitVec.ofNat 64 0xFFFC) 8).lower.val = 0xFFFC := rfl
    rw [hl] at h1 hlt
    -- the first unmapped byte is the base, which is below the guard
    by_cases ha : a = 0xFFFC
    · subst ha; simp [guardImage] at hlo
    · have := hlt 0xFFFC (Nat.le_refl _) (by omega)
      rw [hb] at this; cases this
  · letI := guardCode.toExecutable.labels
    refine wp_load8_none (B := .rsp) (off := 0) guard_perm2
      (mapM_none_of (k := 0) (by decide) (by simpa [hr] using hb)) (by rw [hm]; exact tiny_loaded.last)
      (by rw [hr]; decide) ?_
    simp only [hr]

/-! ### `call [rax]`: the faulting access decides -/

section
variable [Kraken.Labels] {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `call [B + off]` whose target load succeeds and whose return-address
push reaches an unmapped byte. -/
theorem wp_callMem_push_none {B : Reg64} {off : Nat} {bs : List (BitVec 8)} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = some bs)
    (hs : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.call (.mem (Ad B off)) false)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RelRegOrMem.interp,
    MachineData.load, MachineData.store, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, loadInt_some hr]
  have h8 : (Width.W64.bytesv : BitVec 64) = 8 := by decide
  rw [h8]
  exact wp_write_none _ _ hs htop hf _

/-- `call [B + off]` whose target load reaches an unmapped byte. -/
theorem wp_callMem_load_none {B : Reg64} {off : Nat} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) ((s.regs.get64 B).toNat + off) 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none) (hA : (s.regs.get64 B).toNat + off < 2 ^ 64)
    (hf : F (.noRead (accSpan (BitVec.ofNat 64 ((s.regs.get64 B).toNat + off)) 8))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.call (.mem (Ad B off)) false)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RelRegOrMem.interp,
    MachineData.load, MachineData.store, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _, addr_ofNat]
  exact wp_read_none _ _ (readBytes_ofNat_none hr hA) htop hf _

end

/-- `call [rax]` and the `envRet` stub. -/
def callMemCode : Code :=
  [.label "f", i64 (w := .W64) (.call (.mem (Ad .rax 0)) false), .label Codegen.envRet, .byteArray ⟨#[0xCC]⟩]

instance callMemLayout : WellFormedLayout callMemCode where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The address space of `guardImage`, with `callMemCode`. -/
def callMemImage : Image := { guardImage with exe := callMemCode.toExecutable }

theorem callMem_k1 : callMemCode[1]? = some (i64 (w := .W64) (.call (.mem (Ad .rax 0)) false)) := by decide +kernel

theorem callMem_plain : ¬ Intercepted callMemImage (callMemCode.toExecutable.addrOf 1) := by
  rintro (h | ⟨g, n, hg, -⟩)
  · have h' : callMemCode.toExecutable.labels.label? Codegen.envRet = some (callMemCode.toExecutable.addrOf 1) := h
    rw [label_at (prog := callMemCode) (j := 2) (by decide +kernel)] at h'
    exact addrOf_lt_ne (prog := callMemCode) (by decide : 1 < 2) (size_pos callMem_k1) (by decide +kernel)
      (Option.some.inj h').symm
  · cases hg

theorem callMem_inCode : InCode callMemImage callMemCode 1 := by
  simp only [InCode, callMemImage]; decide +kernel

theorem callMem_perm : callMemImage.canExec ⟨callMemCode.toExecutable.addrOf 1, callMemCode.toExecutable.addrOf 2⟩ := by
  simp only [Image.canExec, callMemImage, guardImage]; decide +kernel

/-- **A `call [rax]` whose return-address push hits the guard faults.** The
target `[rax]` is mapped (high in the stack), `rsp - 8` is the last eight
bytes of the guard: the load succeeds, the push faults, and the fault is
that of the implicit stack access, so the only step is to `fault`. -/
theorem callMem_push_guard (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hax : d.regs.rax = UInt64.ofNat 0x1FF00) (hsp : d.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    (∀ e t, X64.Step callMemImage (.run ⟨d, callMemCode.toExecutable.addrOf 1⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step callMemImage (.run ⟨d, callMemCode.toExecutable.addrOf 1⟩ ctl) none .fault := by
  have hr : (d.regs.get64 .rax).toNat = 0x1FF00 := by
    show d.regs.rax.toBitVec.toNat = _; rw [hax]; rfl
  have hs : d.regs.get64 .rsp - 8 = BitVec.ofNat 64 0x10FF8 := by
    show d.regs.rsp.toBitVec - 8 = _; rw [hsp]; rfl
  have hs' : (d.regs.get64 .rsp - 8).toNat = 0x10FF8 := by rw [hs]; rfl
  have hb : byte d.dmem 0x10FF8 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  have hsome : ∀ a, 0x11000 ≤ a → a < 0x20000 → (byte d.dmem a).isSome := fun a h1 h2 => by
    rw [hm]; exact tiny_loaded.stack a h1 h2
  obtain ⟨bs, hbs⟩ : ∃ bs, Flat.readBytes (byte d.dmem) ((d.regs.get64 .rax).toNat + 0) 8 = some bs := by
    rw [hr]
    exact Option.isSome_iff_exists.mp (readBytes_isSome fun j hj => hsome _ (by omega) (by omega))
  refine only_fault_of (F := fun f => f = .noWrite (accSpan (d.regs.get64 .rsp - 8) 8)) rfl callMem_k1 rfl
    callMem_plain callMem_inCode (fun f hf => ?_) ctl ?_
  · subst hf
    refine ⟨?_, .inr ?_⟩
    · simp only [GuardFault]
      exact ⟨firstUnmapped_base (I := callMemImage) (by decide) (by rw [hs']; exact hb)
        (by rw [hs']; simp [callMemImage, guardImage]), Image.spanWritable_of_nil rfl _⟩
    · simp only [ImplicitStackFault]; rfl
  · letI := callMemCode.toExecutable.labels
    exact wp_callMem_push_none callMem_perm hbs
      (mapM_none_of (k := 0) (by decide) (by rw [hs']; simpa using hb)) (by rw [hm]; exact tiny_loaded.last) rfl

/-- **A `call [rax]` whose target load hits the guard is stuck.** `rax` is
in the guard, `rsp` high in the stack: the load faults at a byte of the
guard (`GuardFault` holds of it), but it is the explicit operand's load,
not a stack access, so its only step records the fault in `failHw`. -/
theorem callMem_load_stuck (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hax : d.regs.rax = UInt64.ofNat 0x10800) (hsp : d.regs.rsp = UInt64.ofNat 0x1FFF0) (ctl : List Ctl) :
    (∀ e t, X64.Step callMemImage (.run ⟨d, callMemCode.toExecutable.addrOf 1⟩ ctl) e t →
      e = none ∧ t = .failHw ⟨d, callMemCode.toExecutable.addrOf 1⟩ (.noRead (accSpan (BitVec.ofNat 64 0x10800) 8))) ∧
      GuardFault callMemImage d.dmem (.noRead (accSpan (BitVec.ofNat 64 0x10800) 8)) := by
  have hr : (d.regs.get64 .rax).toNat = 0x10800 := by
    show d.regs.rax.toBitVec.toNat = _; rw [hax]; rfl
  have hb : byte d.dmem 0x10800 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  have hgf : GuardFault callMemImage d.dmem (.noRead (accSpan (BitVec.ofNat 64 0x10800) 8)) :=
    firstUnmapped_base (I := callMemImage) (by decide) (by simpa using hb) (by simp [callMemImage,
        guardImage])
  refine ⟨fun e t ht => (guard_stuck_of (F := fun f => f = .noRead (accSpan (BitVec.ofNat 64 0x10800) 8))
    rfl callMem_k1 rfl callMem_plain (fun _ hf _ _ h => by
      subst hf; simp [StackInstrAt, StackOp, Operation.memOperands, Operation.ImplicitStack,
          RelRegOrMem.addrs, ImplicitStackFault, OnStack, Ad] at h) ctl ?_ e t ht).imp id (fun ⟨_, hf, h⟩ => hf ▸ h), hgf⟩
  letI := callMemCode.toExecutable.labels
  refine wp_callMem_load_none (B := .rax) (off := 0) callMem_perm
    (mapM_none_of (k := 0) (by decide) (by simpa [hr] using hb)) (by rw [hm]; exact tiny_loaded.last)
    (by rw [hr]; decide) ?_
  simp only [hr]

/-! ### `call [rsp - 8]`: a target loaded from the stack -/

section
variable [Kraken.Labels] {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `call [B + off]` (the displacement `off` modulo `2 ^ 64`, so possibly
negative) whose target load reaches an unmapped byte. -/
theorem wp_callMem_load_none_bv {B : Reg64} {off : Nat} (hp : I.canExec p)
    (hr : Flat.readBytes (byte s.dmem) (s.regs.get64 B + BitVec.ofNat 64 off).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noRead (accSpan (s.regs.get64 B + BitVec.ofNat 64 off) 8))) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W64) (.call (.mem (Ad B off)) false)) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RelRegOrMem.interp,
    MachineData.load, MachineData.store, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [addr_eq _ _]
  exact wp_read_none _ _ hr htop hf _

end

/-- `call [rsp - 8]` and the `envRet` stub. -/
def callRspCode : Code :=
  [.label "f", i64 (w := .W64) (.call (.mem (Ad .rsp (2 ^ 64 - 8))) false), .label Codegen.envRet, .byteArray ⟨#[0xCC]⟩]

instance callRspLayout : WellFormedLayout callRspCode where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The address space of `guardImage`, with `callRspCode`. -/
def callRspImage : Image := { guardImage with exe := callRspCode.toExecutable }

theorem callRsp_k1 : callRspCode[1]? = some (i64 (w := .W64) (.call (.mem (Ad .rsp (2 ^ 64 - 8))) false)) := by
  decide +kernel

theorem callRsp_plain : ¬ Intercepted callRspImage (callRspCode.toExecutable.addrOf 1) := by
  rintro (h | ⟨g, n, hg, -⟩)
  · have h' : callRspCode.toExecutable.labels.label? Codegen.envRet = some (callRspCode.toExecutable.addrOf 1) := h
    rw [label_at (prog := callRspCode) (j := 2) (by decide +kernel)] at h'
    exact addrOf_lt_ne (prog := callRspCode) (by decide : 1 < 2) (size_pos callRsp_k1) (by decide +kernel)
      (Option.some.inj h').symm
  · cases hg

theorem callRsp_inCode : InCode callRspImage callRspCode 1 := by
  simp only [InCode, callRspImage]; decide +kernel

theorem callRsp_perm : callRspImage.canExec ⟨callRspCode.toExecutable.addrOf 1, callRspCode.toExecutable.addrOf 2⟩ := by
  simp only [Image.canExec, callRspImage, guardImage]; decide +kernel

/-- **A `call [rsp - 8]` whose target load hits the guard faults.** With
`rsp` at `stackLo`, the instruction first loads its target from
`rsp - 8`, the last eight bytes of the guard. That load is through a
stack operand, so `call [rsp - 8]` is a stack access (`StackOp`) and the
only step is to `fault`. (Seventh spike review: `StackOp` had no case for
a memory-indirect `call`, and `ImplicitStackFault` accepts only its push,
so this was stuck. Compare `callMem_load_stuck`, the same load through
`rax`.) -/
theorem callRsp_load_guard (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hsp : d.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    (∀ e t, X64.Step callRspImage (.run ⟨d, callRspCode.toExecutable.addrOf 1⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step callRspImage (.run ⟨d, callRspCode.toExecutable.addrOf 1⟩ ctl) none .fault := by
  have hs : d.regs.get64 .rsp + BitVec.ofNat 64 (2 ^ 64 - 8) = BitVec.ofNat 64 0x10FF8 := by
    show d.regs.rsp.toBitVec + _ = _; rw [hsp]; rfl
  have hs' : (d.regs.get64 .rsp + BitVec.ofNat 64 (2 ^ 64 - 8)).toNat = 0x10FF8 := by rw [hs]; rfl
  have hb : byte d.dmem 0x10FF8 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  refine only_fault rfl callRsp_k1 rfl callRsp_plain callRsp_inCode
    (by simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RelRegOrMem.addrs,
        OnStack, Ad]) ctl ?_
  letI := callRspCode.toExecutable.labels
  refine wp_callMem_load_none_bv callRsp_perm
    (mapM_none_of (k := 0) (by decide) (by rw [hs']; simpa using hb)) (by rw [hm]; exact tiny_loaded.last) ?_
  simp only [GuardFault]
  exact firstUnmapped_base (I := callRspImage) (by decide) (by rw [hs']; exact hb)
    (by rw [hs']; simp [callRspImage, guardImage])

/-! ### `call [eax]`: the implicit push at the 32-bit address size -/

section
variable [Kraken.Labels] {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `call [B32 + off]` at the 32-bit address size, whose target load (at
the truncated address `A`) succeeds and whose return-address push (at the
full `rsp - 8`) reaches an unmapped byte. -/
theorem wp_callMem32_push_none {B : Reg64} {off A : Nat} {bs : List (BitVec 8)} (hp : I.canExec p)
    (hA : BitVec.zeroExtend 64 (BitVec.ofInt Width.W32.bits
      ((@BitVec.toAddressSize ⟨.W32⟩ (s.regs.get64 B)).signed + 0 + (Int64.ofNat off).toInt)) = BitVec.ofNat 64 A)
    (hr : Flat.readBytes (byte s.dmem) A 8 = some bs)
    (hs : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    WpF I s.dmem F Q (Directive.interp (.instr (.regular .W32 .W64 (.call (.mem (Ad B off)) false) false)) s p next jmp) := by
  simp only [Directive.interp, Instr.interp, WpF, Operation.interp, RelRegOrMem.interp,
    MachineData.load, MachineData.store, MachineData.linear, AddrExpr.interp, Ad, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  rw [hA]
  refine (wp_read _ _ ?_ _).mpr ?_
  · exact (readBytes_ofNat hr (by decide)).symm ▸ rfl
  simp only [Width.bytes, loadInt_some hr]
  have h8 : (Width.W64.bytesv : BitVec 64) = 8 := by decide
  rw [h8]
  exact wp_write_none _ _ hs htop hf _
end

/-- `call [eax]` (the 32-bit address size) and the `envRet` stub. -/
def callMem32Code : Code :=
  [.label "f", .instr (.regular .W32 .W64 (.call (.mem (Ad .rax 0)) false) false), .label Codegen.envRet, .byteArray ⟨#[0xCC]⟩]

instance callMem32Layout : WellFormedLayout callMem32Code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The address space of `guardImage`, with `callMem32Code`. -/
def callMem32Image : Image := { guardImage with exe := callMem32Code.toExecutable }

theorem callMem32_k1 : callMem32Code[1]? = some (.instr (.regular .W32 .W64 (.call (.mem (Ad .rax 0)) false) false)) := by
  decide +kernel

theorem callMem32_plain : ¬ Intercepted callMem32Image (callMem32Code.toExecutable.addrOf 1) := by
  rintro (h | ⟨g, n, hg, -⟩)
  · have h' : callMem32Code.toExecutable.labels.label? Codegen.envRet = some (callMem32Code.toExecutable.addrOf 1) := h
    rw [label_at (prog := callMem32Code) (j := 2) (by decide +kernel)] at h'
    exact addrOf_lt_ne (prog := callMem32Code) (by decide : 1 < 2) (size_pos callMem32_k1) (by decide +kernel)
      (Option.some.inj h').symm
  · cases hg

theorem callMem32_inCode : InCode callMem32Image callMem32Code 1 := by
  simp only [InCode, callMem32Image]; decide +kernel

theorem callMem32_perm :
    callMem32Image.canExec ⟨callMem32Code.toExecutable.addrOf 1, callMem32Code.toExecutable.addrOf 2⟩ := by
  simp only [Image.canExec, callMem32Image, guardImage]; decide +kernel

/-- **The same at the 32-bit address size.** `call [eax]`, with `rax`
holding `0x1_0001FF00`: the target load is at the truncated `0x1FF00`
(mapped, high in the stack; the full `rax` is unmapped), while the
return-address push is at the full `rsp - 8`, the last eight bytes of the
guard. The push faults, the fault is that of the implicit stack access
(whatever the address size), so the only step is to `fault`. -/
theorem callMem32_push_guard (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hax : d.regs.rax = UInt64.ofNat 0x10001FF00) (hsp : d.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    (∀ e t, X64.Step callMem32Image (.run ⟨d, callMem32Code.toExecutable.addrOf 1⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step callMem32Image (.run ⟨d, callMem32Code.toExecutable.addrOf 1⟩ ctl) none .fault := by
  have hA : BitVec.zeroExtend 64 (BitVec.ofInt Width.W32.bits
      ((@BitVec.toAddressSize ⟨.W32⟩ (d.regs.get64 .rax)).signed + 0 + (Int64.ofNat 0).toInt)) =
      BitVec.ofNat 64 0x1FF00 := by
    show BitVec.zeroExtend 64 (BitVec.ofInt Width.W32.bits
      ((@BitVec.toAddressSize ⟨.W32⟩ d.regs.rax.toBitVec).signed + 0 + (Int64.ofNat 0).toInt)) = _
    rw [hax]; decide
  have hs : d.regs.get64 .rsp - 8 = BitVec.ofNat 64 0x10FF8 := by
    show d.regs.rsp.toBitVec - 8 = _; rw [hsp]; rfl
  have hs' : (d.regs.get64 .rsp - 8).toNat = 0x10FF8 := by rw [hs]; rfl
  have hb : byte d.dmem 0x10FF8 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  have hsome : ∀ a, 0x11000 ≤ a → a < 0x20000 → (byte d.dmem a).isSome := fun a h1 h2 => by
    rw [hm]; exact tiny_loaded.stack a h1 h2
  obtain ⟨bs, hbs⟩ : ∃ bs, Flat.readBytes (byte d.dmem) 0x1FF00 8 = some bs :=
    Option.isSome_iff_exists.mp (readBytes_isSome fun j hj => hsome _ (by omega) (by omega))
  refine only_fault_of (F := fun f => f = .noWrite (accSpan (d.regs.get64 .rsp - 8) 8)) rfl callMem32_k1 rfl
    callMem32_plain callMem32_inCode (fun f hf => ?_) ctl ?_
  · subst hf
    refine ⟨?_, .inr ?_⟩
    · simp only [GuardFault]
      exact ⟨firstUnmapped_base (I := callMem32Image) (by decide) (by rw [hs']; exact hb)
        (by rw [hs']; simp [callMem32Image, guardImage]), Image.spanWritable_of_nil rfl _⟩
    · simp only [ImplicitStackFault]; rfl
  · letI := callMem32Code.toExecutable.labels
    exact wp_callMem32_push_none callMem32_perm hA hbs
      (mapM_none_of (k := 0) (by decide) (by rw [hs']; simpa using hb)) (by rw [hm]; exact tiny_loaded.last) rfl


/-! ### `ret` at the 32-bit address size: the implicit load -/

section
variable [Kraken.Labels] {F : Fault → Prop} {Q : MachineState → Prop} {s : MachineData}
  {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `ret` at the 32-bit address size whose return-address load (eight
bytes at the full `rsp`) reaches an unmapped byte. -/
theorem wp_ret32_load_none (hp : I.canExec p)
    (hs : Flat.readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hf : F (.noRead (accSpan (s.regs.get64 .rsp) 8))) :
    WpF I s.dmem F Q (Directive.interp (.instr (.regular .W32 .W64 .ret false)) s p next jmp) := by
  simp only [Directive.interp, Instr.interp, WpF, Operation.interp, MachineData.load]
  refine ⟨hp, ?_⟩
  exact wp_read_none _ _ hs htop hf _
end

/-- `ret` (the 32-bit address size) and the `envRet` stub. -/
def ret32Code : Code :=
  [.label "f", .instr (.regular .W32 .W64 .ret false), .label Codegen.envRet, .byteArray ⟨#[0xCC]⟩]

instance ret32Layout : WellFormedLayout ret32Code where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

/-- The address space of `guardImage`, with `ret32Code`. -/
def ret32Image : Image := { guardImage with exe := ret32Code.toExecutable }

theorem ret32_k1 : ret32Code[1]? = some (.instr (.regular .W32 .W64 .ret false)) := by
  decide +kernel

theorem ret32_plain : ¬ Intercepted ret32Image (ret32Code.toExecutable.addrOf 1) := by
  rintro (h | ⟨g, n, hg, -⟩)
  · have h' : ret32Code.toExecutable.labels.label? Codegen.envRet = some (ret32Code.toExecutable.addrOf 1) := h
    rw [label_at (prog := ret32Code) (j := 2) (by decide +kernel)] at h'
    exact addrOf_lt_ne (prog := ret32Code) (by decide : 1 < 2) (size_pos ret32_k1) (by decide +kernel)
      (Option.some.inj h').symm
  · cases hg

theorem ret32_inCode : InCode ret32Image ret32Code 1 := by
  simp only [InCode, ret32Image]; decide +kernel

theorem ret32_perm :
    ret32Image.canExec ⟨ret32Code.toExecutable.addrOf 1, ret32Code.toExecutable.addrOf 2⟩ := by
  simp only [Image.canExec, ret32Image, guardImage]; decide +kernel

/-- **`ret` at the 32-bit address size whose return-address load hits the
guard faults.** `ret` is not a `StackInstr` at the 32-bit address size,
but Kraken loads the return address from all of `rsp` whatever the address
size, so with `rsp` in the last eight bytes of the guard the load faults
there, the fault is that of the implicit stack access, and the only step
is to `fault`. (Sixth spike review: `ImplicitStackFault` had no `ret`
case, so this was stuck.) -/
theorem ret32_load_guard (d : MachineData) (hm : d.dmem = tinyState.data.dmem)
    (hsp : d.regs.rsp = UInt64.ofNat 0x10FF8) (ctl : List Ctl) :
    (∀ e t, X64.Step ret32Image (.run ⟨d, ret32Code.toExecutable.addrOf 1⟩ ctl) e t → e = none ∧ t = .fault) ∧
      X64.Step ret32Image (.run ⟨d, ret32Code.toExecutable.addrOf 1⟩ ctl) none .fault := by
  have hs : (d.regs.get64 .rsp).toNat = 0x10FF8 := by
    show d.regs.rsp.toBitVec.toNat = _; rw [hsp]; rfl
  have hb : byte d.dmem 0x10FF8 = none := by rw [hm]; exact tiny_loaded.guard _ (by decide) (by decide)
  refine only_fault_of (F := fun f => f = .noRead (accSpan (d.regs.get64 .rsp) 8)) rfl ret32_k1 rfl
    ret32_plain ret32_inCode (fun f hf => ?_) ctl ?_
  · subst hf
    refine ⟨?_, .inr ?_⟩
    · simp only [GuardFault]
      exact firstUnmapped_base (I := ret32Image) (by decide) (by rw [hs]; exact hb)
        (by rw [hs]; simp [ret32Image, guardImage])
    · simp only [ImplicitStackFault]; rfl
  · letI := ret32Code.toExecutable.labels
    exact wp_ret32_load_none ret32_perm
      (mapM_none_of (k := 0) (by decide) (by rw [hs]; simpa using hb)) (by rw [hm]; exact tiny_loaded.last) rfl

end VerifiedCC.Spike.CodegenProof
