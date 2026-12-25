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
* `lc_vaArg_past_last`: past the last argument the IR steps, reading
  the slot's bytes, where C has none (`va_arg_past_last_no_step`; C17
  7.16.1.1p2): the IR asks no slot record;
* `lc_vaArg_class`: the IR type picks the class (an `int` read is no SSE
  step, a `double` one no INTEGER step);
* `lc_vaArg_isVaArg`: `Instr.isVaArg` tells `vaArg` apart, and it is no
  atomic operation (`Instr.isAtomic`, which selection lowers by its own
  fixed rules, docs/design/ATOMICS.md's PR A4).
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
theorem noVolIn (m : Mem) (hm : ∀ b blk, m.blocks b = some blk → ∃ blk₀, base.blocks b = some blk₀ ∧ blk.ty = blk₀.ty)
    (gp o : Nat) : NoVolHit (apAt gp o m) 0 0 vaListSize := by
  refine NoVolHit.of_none fun blk hb j k => ?_
  obtain ⟨blk₁, h₁, e₁⟩ := setAt_ty hb
  obtain ⟨blk₀, h₀, e₀⟩ := hm _ _ h₁
  simp only [base] at h₀
  cases h₀
  refine Block.not_volatileAt_of_volFree ?_ j k
  simp only [Block.volFree, e₁, e₀, blkOf]
  decide

/-- Every installed memory keeps `base`'s block types. -/
theorem inst_ty (R O : Nat) (l : List VaSlot) : ∀ b blk, (base.vaInstall R O l).blocks b = some blk →
    ∃ blk₀, base.blocks b = some blk₀ ∧ blk.ty = blk₀.ty :=
  fun _ _ h => vaInstall_ty h

theorem noVol (gp o : Nat) : NoVolHit (apAt gp o) 0 0 vaListSize := noVolIn _ (inst_ty _ _ _) gp o

/-- No byte of the register save area (1) or the overflow area (2) is
volatile: the argument read's `NoVolHit`. -/
theorem noVolArea (m : Mem) (hm : ∀ b blk, m.blocks b = some blk → ∃ blk₀, base.blocks b = some blk₀ ∧ blk.ty = blk₀.ty)
    (gp o : Nat) {b : Nat} (hb : b = 1 ∨ b = 2) (off n : Nat) : NoVolHit (apAt gp o m) b off n := by
  refine NoVolHit.of_none fun blk hb' j k => ?_
  obtain ⟨blk₁, h₁, e₁⟩ := setAt_ty hb'
  obtain ⟨blk₀, h₀, e₀⟩ := hm _ _ h₁
  refine Block.not_volatileAt_of_volFree ?_ j k
  rcases hb with rfl | rfl <;> simp only [base] at h₀ <;> cases h₀ <;>
    simp only [Block.volFree, e₁, e₀, blkOf] <;> decide

/-- **`va_arg(ap, int)` reads the first argument, 5**, as `va_arg_first`:
the same value and memory. -/
theorem lc_vaArg_first :
    InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 8 0)
      (ρAp.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 5)) (afterReg (apAt 8 0) 16) :=
  .vaArgReg rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (noVolArea _ (inst_ty _ _ _) 8 0 (.inl rfl) _ _) rfl (by writable_bytes) (noVol 8 0)

/-- **Past the registers, the overflow area**, as `va_arg_overflow`:
`gp_offset` 48, the `int` 11 at the overflow area's start, and
`overflow_arg_area` moves by 8. -/
theorem lc_vaArg_overflow :
    InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 48 0)
      (ρAp.set ⟨.int .b32 true, ⟨2⟩⟩ (.int 11)) (afterOvf (apAt 48 0) 8) :=
  .vaArgOvf rfl rfl (get_ap 48 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (.blk rfl)
    (load_of [11, 0, 0, 0] 11 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide))
    (noVolArea _ (inst_ty _ _ _) 48 0 (.inr rfl) _ _) rfl (by writable_bytes) (noVol 48 0) (.inBlock rfl (by decide))

/-- **Reading past the last argument steps** in the IR, where C has no
step (`va_arg_past_last_no_step`, C17 7.16.1.1p2): the IR does not ask
for the slot's record (`Mem.vaSlots`), so it reads the slot's
indeterminate bytes, as the compiled code does; C being undefined there,
the lowering's proof has nothing to match. -/
theorem lc_vaArg_past_last :
    ∃ ρ' m', InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) (apAt 16 0 mVa1) ρ' m' :=
  ⟨_, _, .vaArgReg rfl rfl
    (get_ap 16 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) (ptrAdd_of 16 rfl ⟨rfl, rfl⟩ (by decide))
    (by
      rw [commitAdd_blk]
      exact .mk (resolve_of rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide)) rfl
        (.indet (by decide) (by decide) (noFrags _ _ (by decide)) (by decide)))
    (noVolArea _ (inst_ty _ _ _) 16 0 (.inl rfl) _ _) rfl (by writable_bytes) (noVolIn _ (inst_ty _ _ _) 16 0)⟩

/-- The IR type picks the class: a `double` read never takes an INTEGER
rule (`vaArgReg` and `vaArgOvf` need a destination that is not
floating), and an `int` read never an SSE one. -/
theorem lc_vaArg_class (ρ' : Cfg.Temps) (m m' : Mem) :
    (InstrStep ctx ρAp (.vaArg (t := .flt .f64) ⟨2⟩ (.temp ⟨1⟩) false) m ρ' m' →
      ∃ m₁ fo ovf reg b off, VaListGetFp m ap b off m₁ fo ovf reg) ∧
    (InstrStep ctx ρAp (.vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false) m ρ' m' →
      ∃ m₁ gp ovf reg b off, VaListGet m ap b off m₁ gp ovf reg) := by
  constructor
  · intro h
    cases h with
    | vaArgReg h0 => cases h0
    | vaArgOvf h0 => cases h0
    | vaArgSse _ hp hg => cases hp; exact ⟨_, _, _, _, _, _, hg⟩
    | vaArgSseOvf _ hp hg => cases hp; exact ⟨_, _, _, _, _, _, hg⟩
  · intro h
    cases h with
    | vaArgReg _ hp hg => cases hp; exact ⟨_, _, _, _, _, _, hg⟩
    | vaArgOvf _ hp hg => cases hp; exact ⟨_, _, _, _, _, _, hg⟩
    | vaArgSse h0 => cases h0
    | vaArgSseOvf h0 => cases h0

/-- `va_arg` is told apart (`Instr.isVaArg`; `va_start` is not), and it
is no atomic operation (`Instr.isAtomic`, which selection lowers by its
own fixed rules, docs/design/ATOMICS.md's PR A4). -/
theorem lc_vaArg_isVaArg :
    (Instr.vaArg (t := .cint) ⟨2⟩ (.temp ⟨1⟩) false).isVaArg = true ∧
      (Instr.vaStart (.temp ⟨1⟩)).isVaArg = false ∧
      (Instr.vaArg (t := .cint) ⟨2⟩ (.temp ⟨1⟩) false).isAtomic = false ∧
      (Instr.aload (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4 .seqCst .char).isAtomic = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end VerifiedCC.IR.SemTestsVa
