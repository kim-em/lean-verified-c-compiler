/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.IR.Instr.Sem
import VerifiedCC.C.VolChecks

/-!
# Semantics tests of the IR's `va_arg` (varargs-defs PR 2-i)

`Instr.vaArg` as the C semantics' `Red.vaArgReg` and `Red.vaArgOvf`
(`InstrStep.vaArgReg`, `InstrStep.vaArgOvf`), on the fixture of
`VerifiedCC.C.SemTestsVarargs`: the activation of `int f(int n, ...)`
called as `f(1, 5, 7L, -1, s, 9L, 11, (__int128)1 << 70)`, with the
`va_list` (block 0) at temporary 1. They test:
* `lc_vaArg_first`, `lc_vaArg_overflow`: the IR reads what C reads (the
  same value and memory as `va_arg_first`, `va_arg_overflow`);
* `lc_vaArg_past_last`: past the last argument, no step (as
  `va_arg_past_last_no_step`; C17 7.16.1.1p2);
* `lc_vaArg_class`: the IR type picks the class (an `int` read is no SSE
  step);
* `lc_vaArg_isVaArg`: `Instr.isVaArg`, `Instr.flatRefused` (the flat
  bridge and selection refuse `vaArg` until PR 2-ii).
-/

namespace VerifiedCC.IR.SemTestsVa

open VerifiedCC.C VerifiedCC.C.SemTestsVarargs

def ctx : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none, va := some frame }

abbrev ρAp : Cfg.Temps := Cfg.Temps.init.set ⟨.ptr, ⟨1⟩⟩ (.ptr ap)

/-- A byte write keeps each block's declared type. -/
theorem setAt_ty {m : Mem} {b off : Nat} {bs : List AByte} {b' : Nat} {blk : Block}
    (h : (m.setAt b off bs).blocks b' = some blk) : ∃ blk₀, m.blocks b' = some blk₀ ∧ blk.ty = blk₀.ty := by
  unfold Mem.setAt at h
  split at h
  · rename_i blk₁ hb
    simp only [Mem.update] at h
    split at h
    · subst_vars; cases h; exact ⟨_, hb, rfl⟩
    · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, rfl⟩

theorem vaInstall_ty {m : Mem} {R O : Nat} {l : List VaSlot} {b' : Nat} {blk : Block}
    (h : (m.vaInstall R O l).blocks b' = some blk) : ∃ blk₀, m.blocks b' = some blk₀ ∧ blk.ty = blk₀.ty := by
  induction l generalizing m with
  | nil => exact ⟨_, h, rfl⟩
  | cons x r ih =>
    simp only [Mem.vaInstall] at h
    obtain ⟨blk₁, h₁, e₁⟩ := ih h
    obtain ⟨blk₀, h₀, e₀⟩ := setAt_ty h₁
    exact ⟨blk₀, h₀, e₁.trans e₀⟩

/-- No byte of `ap`'s block is volatile (`Block.volFree`). -/
theorem noVol (gp o : Nat) : NoVolHit (apAt gp o) 0 0 vaListSize := by
  refine NoVolHit.of_none fun blk hb j k => ?_
  obtain ⟨blk₁, h₁, e₁⟩ := setAt_ty hb
  obtain ⟨blk₀, h₀, e₀⟩ := vaInstall_ty h₁
  simp only [base] at h₀
  cases h₀
  refine Block.not_volatileAt_of_volFree ?_ j k
  simp only [Block.volFree, e₁, e₀, blkOf]
  decide

/-- **`va_arg(ap, int)` reads the first argument, 5**, as `va_arg_first`:
the same value and memory. -/
theorem lc_vaArg_first :
    InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 8 0)
      (ρAp.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 5)) (afterReg (apAt 8 0) 16) :=
  .vaArgReg rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨_, _, _, _, _, .blk rfl, rfl⟩) rfl (by writable_bytes) (noVol 8 0)

/-- **Past the registers, the overflow area**, as `va_arg_overflow`:
`gp_offset` 48, the `int` 11 at the overflow area's start, and
`overflow_arg_area` moves by 8. -/
theorem lc_vaArg_overflow :
    InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 48 0)
      (ρAp.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 11)) (afterOvf (apAt 48 0) 8) :=
  .vaArgOvf rfl rfl (get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (.blk rfl)
    (load_of [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (.inl ⟨_, _, _, rfl⟩) rfl (by writable_bytes) (noVol 48 0)

/-- **Reading past the last argument has no step** (C17 7.16.1.1p2), as
`va_arg_past_last_no_step`: with one variadic argument read, the next
register slot has no record (`Mem.vaSlots`), and the area is the
units' (not `VaEnvArea`). -/
theorem lc_vaArg_past_last (ρ' : Cfg.Temps) (m' : Mem) :
    ¬ InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 16 0 mVa1) ρ' m' := by
  intro h
  cases h with
  | vaArgReg _ hp hg hle hpa hl hs =>
    cases hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := (ap_inv) hg
    cases hpa
    rw [commitAdd_blk] at hl
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl
    rcases hs with ⟨_, _, _, _, _, -, hs⟩ | he
    · rw [hsl] at hs; cases hs
    · exact (not_env : ¬ VaEnvArea (apAt 16 0 mVa1) 1 ∧ ¬ VaEnvArea (apAt 16 0 mVa1) 2).1 he
  | vaArgOvf _ hp hg hlt =>
    cases hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := (ap_inv) hg
    exact absurd hlt (by decide)
  | vaArgSse h0 => cases h0
  | vaArgSseOvf h0 => cases h0

/-- The IR type picks the class: a `double` read of a list whose
arguments are all `int`s reads the vector registers' part of the area
(`fp_offset` 48, `InstrStep.vaArgSse`), where no slot is recorded, so it
has no step; it never reads an INTEGER slot (`vaArgReg` and `vaArgOvf`
need a destination that is not floating). -/
theorem lc_vaArg_class (ρ' : Cfg.Temps) (m' : Mem) :
    ¬ InstrStep ctx ρAp (.vaArg (t := .flt .f64) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 8 0) ρ' m' := by
  intro h
  cases h with
  | vaArgReg h0 => cases h0
  | vaArgOvf h0 => cases h0
  | vaArgSse _ hp hg hle hpa hl hs =>
    cases hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      getFp_inv (l := bytesOfInt 4 48) (f := 48) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide) (by decide) hg
    cases hpa
    rw [commitAdd_blk] at hl
    obtain ⟨rfl, rfl, hsl, -⟩ := load_at rfl hl
    rcases hs with ⟨_, _, _, _, _, -, hs⟩ | he
    · rw [hsl] at hs; cases hs
    · exact (not_env : ¬ VaEnvArea (apAt 8 0) 1 ∧ ¬ VaEnvArea (apAt 8 0) 2).1 he
  | vaArgSseOvf _ hp hg hlt =>
    cases hp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      getFp_inv (l := bytesOfInt 4 48) (f := 48) (po := .blk 2 0 .whole) (pr := .blk 1 0 .whole) (by decide) (by decide) (by decide) (by decide) hg
    exact absurd hlt (by decide)

/-- `va_arg` is told apart (`Instr.isVaArg`), and the flat bridge
excludes it with the atomic operations (`Instr.flatRefused`) until PR
2-ii; `va_start` and `va_end` are not excluded. -/
theorem lc_vaArg_isVaArg :
    (Instr.vaArg (t := .cint) ⟨2⟩ (.temp ⟨1⟩) false).isVaArg = true ∧
      (Instr.vaArg (t := .cint) ⟨2⟩ (.temp ⟨1⟩) false).flatRefused = true ∧
      (Instr.vaStart (.temp ⟨1⟩)).flatRefused = false ∧ (Instr.vaEnd (.temp ⟨1⟩)).flatRefused = false ∧
      (Instr.aload (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .seqCst false).flatRefused = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end VerifiedCC.IR.SemTestsVa
