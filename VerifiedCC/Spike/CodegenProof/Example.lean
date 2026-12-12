/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Simple

/-!
# Codegen proof: a concrete check

A one-function program compiles, its code has a well-formed layout, and
the machine can take the first instruction of the compiled function (the
frame's `sub rsp`) under the lifted semantics: the instruction lemmas apply
to real compiler output.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- An instruction whose effects cannot fault can step, at a pc the
boundary does not intercept. -/
theorem step_exists {I : Image} {prog : Program} [l : WellFormedLayout prog] {Q : MachineState → Prop}
    (hexe : I.exe = prog.toExecutable) {k : Nat} {i : Instr} (hk : prog[k]? = some (.instr i))
    {s : MachineState} (hpc : s.pc = prog.toExecutable.addrOf k) (hni : ¬ Intercepted I s.pc)
    (hr : InCode I prog k) (ctl : List Ctl)
    (hw : letI := prog.toExecutable.labels
      WpF I s.data.dmem (fun _ => False) Q
        (Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
          (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    ∃ s', X64.Step I (.run s ctl) none (.run s' ctl) := by
  have hstep : Executable.step I.exe s .done = (letI := prog.toExecutable.labels
      Directive.interp (.instr i) s.data ⟨s.pc, prog.toExecutable.addrOf (k + 1)⟩
        (fun d => .done ⟨d, prog.toExecutable.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [hexe, step_at hk (size_pos hk) s hpc, hpc, next_pc hk]
  rw [← hstep] at hw
  obtain ⟨o, ho⟩ := Out.exists (I.perms s.data.dmem) (Executable.step I.exe s .done)
  have hsz : Fetch I s.pc := hpc ▸ fetch_at hexe hk (size_pos hk) hr
  have := WpF.out hw ho
  match o, this with
  | .next s', _ => exact ⟨_, .exec hni hsz ho⟩
  | .fault f, h => exact absurd (h.2.1 f rfl) id
  | .unimplemented m, h => exact absurd rfl (h.2.2 m)

/-- `main` returns 7. -/
def tinyProg : Prog :=
  { funcs := [("main", { params := [], body := .ret (.const 7), exported := true })], globals := [] }

theorem tiny_compiles : (compile tinyProg (fun _ => none)).toBool = true := by decide +kernel

/-- The compiler's output for `tinyProg`. -/
def tinyOut : Output :=
  match compile tinyProg (fun _ => none) with
  | .ok o => o
  | .error _ => ⟨[], [], fun _ => 0⟩

theorem tiny_ok : compile tinyProg (fun _ => none) = .ok tinyOut := by
  have h := tiny_compiles
  unfold tinyOut
  revert h
  cases compile tinyProg (fun _ => none) with
  | ok o => intro _; rfl
  | error e => intro h; cases h

abbrev tinyCode : Code := tinyOut.code

instance tinyLayout : WellFormedLayout tinyCode where
  start := 0x1000
  instrSize := fun _ => 16
  instrSize_pos := fun _ => by decide
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

def tinyImage : Image where
  exe := tinyCode.toExecutable
  extArity := fun _ => none
  exported := fun f => f = "main"
  envRet := Codegen.envRet
  codeLo := 0x1000
  codeHi := 0x2000
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

/-- `tinyImage` with its exported function `main` also marked as external
(twentieth review): the environment's `callIn main` would land on an
intercepted address and the machine would at once call out with
`extCall main`, without running a single instruction of the unit. -/
def tinyMisImage : Image := { tinyImage with extArity := fun g => if g = "main" then some 0 else none }

/-- **A misrouted image is not loaded.** No initial state of
`tinyMisImage` satisfies the loader assumption: the address of the
exported `main` is intercepted, which `Loaded.boundary` (`Boundary.entry`)
rules out. -/
theorem tinyMis_not_loaded (s : MachineState) : ¬ Loaded tinyMisImage s := by
  intro hL
  have hl : tinyCode[0]? = some (.label "main") := by decide +kernel
  have ha : tinyMisImage.addr "main" = some (tinyCode.toExecutable.addrOf 0) := label_at hl
  exact hL.boundary.entry "main" _ rfl ha (Or.inr ⟨"main", 0, by simp [tinyMisImage], ha⟩)

/-- The first instruction of `main`, `sub rsp, 8`, steps. -/
theorem tiny_first_step (d : MachineData) (ctl : List Ctl) :
    ∃ s', X64.Step tinyImage (.run ⟨d, tinyCode.toExecutable.addrOf 1⟩ ctl) none (.run s' ctl) := by
  have hk : tinyCode[1]? = some (i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat 8))))) := by decide +kernel
  refine step_exists (Q := fun _ => True) rfl hk rfl ?_
    (by simp only [InCode, tinyImage]; decide +kernel) ctl ?_
  · have hl : tinyCode[10]? = some (.label Codegen.envRet) := by decide +kernel
    intro h
    rcases h with h | ⟨g, n, hg, -⟩
    · have h' : tinyCode.toExecutable.labels.label? Codegen.envRet = some (tinyCode.toExecutable.addrOf 1) := h
      rw [label_at hl] at h'
      exact addrOf_lt_ne (prog := tinyCode) (by decide : 1 < 10) (size_pos hk) (by decide +kernel)
        (Option.some.inj h').symm
    · cases hg
  · letI := tinyCode.toExecutable.labels
    refine wp_subRsp ?_ fun _ _ => by simp only [WpF]
    simp only [Image.canExec, tinyImage]
    decide +kernel

end VerifiedCC.Spike.CodegenProof
