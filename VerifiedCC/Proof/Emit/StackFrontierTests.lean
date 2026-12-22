/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackSteps
import VerifiedCC.Target.StackProbed
import VerifiedCCSpec.Target.X64.StackFrontier

/-!
# Tests of the stack frontier (milestone 11, S1b2)

A concrete open image `img`: our code at `[0x1000, 0x2000)` is `prog`
(`add rsp, 16`, `sub rsp, 4096`, the probe `cmp byte [rsp], 0`,
`call r10`, `ret`), placed and runnable (`codeAt`) and `StackProbed`
(`prog_probed`); the guard is `[0x10000, 0x11000)` (one page), the stack
`[0x11000, 2 ^ 47)`, so `top` is the canonical bound itself. The memory
is empty (so the guard is unmapped and nothing is mapped at or above
`2 ^ 47`).

* `top_outside`: at the top of the address space, `%rsp = 2 ^ 64 - 8`,
  outside the domain (`%rsp > top`), `add rsp, 16` succeeds and wraps
  `%rsp` round to `8`, below the guard: `StackFrontier` fails there, so
  the domain's bound is needed.
* `guard_then_quiet`: from `%rsp = guardLo - 8`, outside the domain,
  `add rsp, 16` lands in the guard but the next instruction does not
  fault: `StackFrontier` fails, so its fault requirement has content.
These tests do not import the proof (`frontier_of_probed`), so a change
to `Open.CodeAt` or `Open.StackFrontier` is judged by them and not by a
proof that no longer fits it; the ones that apply the proof are in
`StackFrontierProofTests.lean`. `codeAt` is a test too: this hand-built
image meets `CodeAt`, so the placement predicate can hold (an emitted
`.text` section, which begins with its anchor, is not placed here).
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit.StackFrontierTests

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.StackFrontier
open VerifiedCC.Target.X64 (StackProbed RspSafe GrowStep Probe rspTop Instr.regWrites)

/-! ## The image -/

/-- `add rsp, 16`, `sub rsp, 4096`, the probe `cmp byte [rsp], 0`,
`call r10` and `ret`. -/
def prog : List (Kraken.Sized Directive) :=
  [⟨.instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 16))) false), 4⟩,
   ⟨.instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 4096))) false), 7⟩,
   ⟨.instr (.regular .W64 .W8 (.cmp (.mem rspTop) (.imm (.int64 0))) false), 4⟩,
   ⟨.instr (.regular .W64 .W64 (.call (.reg (.low .r10 .W64)) false) false), 3⟩,
   ⟨.instr (.regular .W64 .W64 .ret false), 1⟩]

def exe : Executable := { startAddr := 0x1000, program := prog }

def base : X64.Image :=
  { exe := exe, extArity := fun _ => none, exported := fun _ => False, envRet := "envRet",
    code := [(0x1000, 0x2000)], guardLo := 0x10000, stackLo := 0x11000, top := 2 ^ 47,
    readOnly := [] }

def img : Open.Image :=
  { base := base, ourText := [(0x1000, 0x2000)], foreignCode := [], pieces := [], foreignFuns := [],
    ourRefs := [], extNames := [], visible := [] }

theorem addrs : exe.addrOf 0 = 0x1000 ∧ exe.addrOf 1 = 0x1004 ∧ exe.addrOf 2 = 0x100B ∧
    exe.addrOf 3 = 0x100F ∧ exe.addrOf 4 = 0x1012 ∧ exe.addrOf 5 = 0x1013 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem dirsAt (k : Nat) (hk : k < 5) : exe.directivesAtAddress (exe.addrOf k) = [prog[k]'(by simp [prog]; omega)] := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := addrs
  match k, hk with
  | 0, _ => rw [h0]; simp (config := { decide := true }) [Kraken.Executable.directivesAtAddress,
      Kraken.Executable.withAddresses, exe, prog]
  | 1, _ => rw [h1]; simp (config := { decide := true }) [Kraken.Executable.directivesAtAddress,
      Kraken.Executable.withAddresses, exe, prog]
  | 2, _ => rw [h2]; simp (config := { decide := true }) [Kraken.Executable.directivesAtAddress,
      Kraken.Executable.withAddresses, exe, prog]
  | 3, _ => rw [h3]; simp (config := { decide := true }) [Kraken.Executable.directivesAtAddress,
      Kraken.Executable.withAddresses, exe, prog]
  | 4, _ => rw [h4]; simp (config := { decide := true }) [Kraken.Executable.directivesAtAddress,
      Kraken.Executable.withAddresses, exe, prog]

theorem ov : exeTotal img.base.exe < 2 ^ 64 := by decide

theorem fetchAt : ∀ k, k < 5 → Fetch img.base (img.base.exe.addrOf k)
  | 0, _ => fetch_of_single (dirsAt 0 (by decide)) rfl (by decide) (List.mem_singleton_self _) (by decide) (by decide)
  | 1, _ => fetch_of_single (dirsAt 1 (by decide)) rfl (by decide) (List.mem_singleton_self _) (by decide) (by decide)
  | 2, _ => fetch_of_single (dirsAt 2 (by decide)) rfl (by decide) (List.mem_singleton_self _) (by decide) (by decide)
  | 3, _ => fetch_of_single (dirsAt 3 (by decide)) rfl (by decide) (List.mem_singleton_self _) (by decide) (by decide)
  | 4, _ => fetch_of_single (dirsAt 4 (by decide)) rfl (by decide) (List.mem_singleton_self _) (by decide) (by decide)

theorem ourAt : ∀ k, k < 5 → Open.OurCode img (img.base.exe.addrOf k)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
    ⟨(0x1000, 0x2000), List.mem_singleton_self _, by simp only [img, base]; decide⟩

/-- `prog` is placed and runnable at index 0 of `img`, under no pending
call in. -/
theorem codeAt : Open.CodeAt img [] 0 prog where
  placed := fun m _ => by simp [img, base, exe]
  extent := by decide
  instr := fun m c i hm hi => by
    have hk : m < 5 := by
      rcases Nat.lt_or_ge m 5 with h | h
      · exact h
      · rw [List.getElem?_eq_none (by simp [prog]; omega)] at hm; cases hm
    obtain ⟨h0, h1, h2, h3, h4, -⟩ := addrs
    refine ⟨?_, by rw [Nat.zero_add]; exact fetchAt m hk, ?_, fun ⟨_, _, _, h, _⟩ => by cases h⟩
    · match m, hk, hm with
      | 0, _, hm | 1, _, hm | 2, _, hm | 3, _, hm | 4, _, hm => simp [prog] at hm; subst hm; decide
    · rw [Nat.zero_add]; exact ourAt m hk

theorem prog_probed : StackProbed (prog.map (·.directive)) := by
  intro n i hn hw
  match n, hn with
  | 0, hn => simp [prog] at hn; subst hn; exact .inl (by decide)
  | 1, hn =>
    simp [prog] at hn; subst hn
    exact .inr ⟨by decide, .regular .W64 .W8 (.cmp (.mem rspTop) (.imm (.int64 0))) false, by simp [prog], rfl⟩
  | 2, hn => simp [prog] at hn; subst hn; simp [Instr.regWrites, Operation.regWrites] at hw
  | 3, hn => simp [prog] at hn; subst hn; exact .inl trivial
  | 4, hn => simp [prog] at hn; subst hn; exact .inl trivial
  | n + 5, hn => simp [prog] at hn

/-! ## States -/

/-- The state at instruction `k` with `%rsp = rsp` and the memory `m`,
empty by default. -/
def st (k : Nat) (rsp : BitVec 64) (m : DataMem := ∅) : MachineState :=
  ⟨{ regs := ({} : Reg64s).set64 .rsp rsp, dmem := m }, exe.addrOf k⟩

theorem byte_empty (a : Nat) : byte (∅ : DataMem) a = none := by
  unfold byte; split <;> simp

theorem canonical_empty : Canonical img.base (∅ : DataMem) :=
  ⟨by decide, by decide, fun a _ => byte_empty a⟩

theorem rsp_st (k : Nat) (rsp : BitVec 64) (m : DataMem) : (st k rsp m).data.regs.rsp.toNat = rsp.toNat := by
  show ((({} : Reg64s).set64 .rsp rsp).get64 .rsp).toNat = rsp.toNat
  rw [get64_set64_same]

/-- The exec step of `add rsp, 16` from `st 0 rsp`. -/
theorem add_step (rsp : BitVec 64) :
    ∃ s', Open.Step img (.run (st 0 rsp) [] []) none (.run s' [] []) ∧ s'.data.regs.rsp.toNat = (16 + rsp).toNat ∧
      s'.pc = exe.addrOf 1 := by
  have hcj : img.base.exe.program[0]? = some prog[0] := rfl
  have hstep := step_fetch ov hcj (by decide) (fetchAt 0 (by decide)) (st 0 rsp) rfl .done
  letI := img.base.exe.labels; letI := img.base.exe.resolver
  obtain ⟨d, -, hdr, he⟩ := add_rsp_eq 16 (st 0 rsp).data ⟨(st 0 rsp).pc, img.base.exe.addrOf (0 + 1)⟩
    (fun d' => .done ⟨d', img.base.exe.addrOf (0 + 1)⟩) (fun pc d' => .done ⟨d', pc⟩)
  refine ⟨⟨d, img.base.exe.addrOf (0 + 1)⟩, ?_, ?_, rfl⟩
  · refine .exec (accs := []) (ourAt 0 (by decide)) (fun ⟨_, _, _, h, _⟩ => by cases h) (fetchAt 0 (by decide)) ?_
    rw [hstep, show prog[0].directive =
      .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 16))) false) from rfl]
    simp only [Directive.interp]
    rw [he]
    exact .execOk (show img.base.canExec ⟨exe.addrOf 0, exe.addrOf (0 + 1)⟩ by
      simp only [Image.canExec, img, base]; decide) (.done _)
  · show (d.regs.get64 .rsp).toNat = _
    rw [hdr]; simp [st, get64_set64_same]

/-- The exec step of `sub rsp, 4096` from any state at instruction 1. -/
theorem sub_step_of (d0 : MachineData) :
    ∃ s', Open.Step img (.run ⟨d0, exe.addrOf 1⟩ [] []) none (.run s' [] []) ∧
      s'.data.regs.rsp.toNat = (d0.regs.get64 .rsp - 4096).toNat ∧ s'.pc = exe.addrOf 2 := by
  have hcj : img.base.exe.program[1]? = some prog[1] := rfl
  have hstep := step_fetch ov hcj (by decide) (fetchAt 1 (by decide)) ⟨d0, exe.addrOf 1⟩ rfl .done
  letI := img.base.exe.labels; letI := img.base.exe.resolver
  obtain ⟨d, -, hdr, he⟩ := sub_rsp_eq 4096 d0 ⟨exe.addrOf 1, img.base.exe.addrOf (1 + 1)⟩
    (fun d' => .done ⟨d', img.base.exe.addrOf (1 + 1)⟩) (fun pc d' => .done ⟨d', pc⟩)
  refine ⟨⟨d, img.base.exe.addrOf (1 + 1)⟩, ?_, ?_, rfl⟩
  · refine .exec (accs := []) (ourAt 1 (by decide)) (fun ⟨_, _, _, h, _⟩ => by cases h) (fetchAt 1 (by decide)) ?_
    rw [hstep, show prog[1].directive =
      .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 4096))) false) from rfl]
    simp only [Directive.interp]
    rw [he]
    exact .execOk (show img.base.canExec ⟨exe.addrOf 1, exe.addrOf (1 + 1)⟩ by
      simp only [Image.canExec, img, base]; decide) (.done _)
  · show (d.regs.get64 .rsp).toNat = _
    rw [hdr]; rfl

/-- The exec step of `sub rsp, 4096` from `st 1 rsp`. -/
theorem sub_step (rsp : BitVec 64) :
    ∃ s', Open.Step img (.run (st 1 rsp) [] []) none (.run s' [] []) ∧ s'.data.regs.rsp.toNat = (rsp - 4096).toNat ∧
      s'.pc = exe.addrOf 2 := by
  obtain ⟨s', hs, hr, hpc⟩ := sub_step_of (st 1 rsp).data
  exact ⟨s', hs, by rw [hr]; simp [st, get64_set64_same], hpc⟩

/-- Every outcome of `call r10` from `st 3 stackLo` is the refused push at
`stackLo - 8`, in the guard, by the call's implicit stack access. -/
theorem call_outs (o : Outcome MachineData)
    (ho : Out (img.base.perms (st 3 0x11000).data.dmem) (Executable.step img.base.exe (st 3 0x11000) .done) o) :
    ∃ f, o = .fault f ∧ GuardFault img.base (st 3 0x11000).data.dmem f ∧
      StackFaultAt img.base (st 3 0x11000).pc (st 3 0x11000).data.regs f := by
  have hcj : img.base.exe.program[3]? = some prog[3] := rfl
  rw [step_fetch ov hcj (by decide) (fetchAt 3 (by decide)) _ rfl .done, show prog[3].directive =
    .instr (.regular .W64 .W64 (.call (.reg (.low .r10 .W64)) false) false) from rfl] at ho
  simp only [Directive.interp] at ho
  letI := img.base.exe.labels; letI := img.base.exe.resolver
  obtain ⟨a, -, -, he⟩ := RegWrites.call_push (.reg (.low .r10 .W64)) (fun _ h => by cases h) (st 3 0x11000).data
    ⟨(st 3 0x11000).pc, img.base.exe.addrOf (3 + 1)⟩ (fun d' => .done ⟨d', img.base.exe.addrOf (3 + 1)⟩)
    (fun pc d' => .done ⟨d', pc⟩)
  rw [he] at ho
  have h8 : ((st 3 0x11000).data.regs.get64 .rsp - 8).toNat = 0x10FF8 := by
    simp [st, get64_set64_same]
  cases ho with
  | execBad hb =>
    exact absurd (show img.base.canExec ⟨exe.addrOf 3, exe.addrOf (3 + 1)⟩ by
      simp only [Image.canExec, img, base]; decide) hb
  | execOk _ ho =>
    unfold MachineData.store at ho
    obtain ⟨span, hl, hu, rfl⟩ := out_write_unmapped (byte_empty _) (by decide) ho
    refine ⟨_, rfl, ⟨⟨_, Nat.le_of_eq hl, hu, byte_empty _, fun b h1 h2 => absurd h2 (by omega),
      by rw [h8]; decide, by rw [h8]; decide⟩, Image.spanWritable_of_nil rfl _⟩, ?_⟩
    intro d hd i hi
    rw [show (st 3 0x11000).pc = exe.addrOf 3 from rfl, show img.base.exe = exe from rfl, dirsAt 3 (by decide),
      List.mem_singleton] at hd
    subst hd; cases hi
    exact .inr hl

/-! ## The tests -/

/-- **Outside the domain, at the top of the address space**: from
`%rsp = 2 ^ 64 - 8` (above `top`), `add rsp, 16` wraps `%rsp` to `8`,
below the guard, and `StackFrontier` fails. -/
theorem top_outside :
    ¬ (st 0 0xFFFFFFFFFFFFFFF8).data.regs.rsp.toNat ≤ img.base.top ∧
      ¬ Open.StackFrontier img (st 0 0xFFFFFFFFFFFFFFF8) [] [] := by
  refine ⟨by rw [rsp_st]; decide, fun hF => ?_⟩
  obtain ⟨s', hs, hr, -⟩ := add_step 0xFFFFFFFFFFFFFFF8
  have h8 : s'.data.regs.rsp.toNat = 8 := by rw [hr]; decide
  rcases hF _ _ _ _ hs with h | ⟨h, -⟩ <;> simp only [img, base, h8] at h <;> omega

/-- **Into the guard, then no fault**: from `%rsp = guardLo - 8` (below
the guard, outside the domain), `add rsp, 16` succeeds into the guard,
to `guardLo + 8`, but the next instruction, `sub rsp, 4096`, makes no
access and does not fault: `StackFrontier` fails, by its requirement
that every step from such a successor faults. -/
theorem guard_then_quiet : ¬ Open.StackFrontier img (st 0 0xFFF8) [] [] := by
  intro hF
  obtain ⟨s', hs, hr, hpc⟩ := add_step 0xFFF8
  have h8 : s'.data.regs.rsp.toNat = 0x10008 := by rw [hr]; decide
  rcases hF _ _ _ _ hs with h | ⟨-, -, -, -, ha⟩
  · simp only [img, base, h8] at h; omega
  · obtain ⟨data, pc⟩ := s'
    simp only at hpc; subst hpc
    obtain ⟨s'', hs'', -, -⟩ := sub_step_of data
    cases ha _ _ hs''

end VerifiedCC.Proof.Emit.StackFrontierTests
