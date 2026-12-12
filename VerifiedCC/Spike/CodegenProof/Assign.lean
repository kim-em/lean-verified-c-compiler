/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Expr

/-!
# Codegen proof: assignments and flat memory

`MemRel R fm m`: the machine memory `m` maps the same bytes as the flat
memory `fm` and agrees with it outside the reserved bytes `R` (where the
generated code keeps return addresses, slots and temporaries).

The assignment lemma: `assignRax c x` stores `rax` in `x`'s slot, so the
slots then hold `env.set x rax`; only the frame's bytes change.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- Machine memory `m` maps the bytes flat memory `fm` maps, and agrees with
it outside `R`. -/
def MemRel (R : Nat → Prop) (fm : Flat.FMem) (m : DataMem) : Prop :=
  ∀ a, (byte m a).isSome = (fm a).isSome ∧ (¬ R a → byte m a = fm a)

theorem MemRel.keep {R : Nat → Prop} {fm : Flat.FMem} {m m' : DataMem} {lo hi : Nat} (h : MemRel R fm m)
    (hk : MemKeeps lo hi m m') (hR : ∀ a, lo ≤ a → a < hi → R a) : MemRel R fm m' := by
  intro a
  refine ⟨(hk a).1.trans (h a).1, fun ha => ?_⟩
  rw [(hk a).2 (fun ⟨h1, h2⟩ => ha (hR a h1 h2))]; exact (h a).2 ha

/-- The bytes of the frame described by `c`, relative to `rsp`: slots and
temporaries (not the return address in its top eight bytes). -/
def FrameKeeps (c : Ctx) (rsp : Nat) (m m' : DataMem) : Prop :=
  MemKeeps (rsp + c.depth) (rsp + c.depth + c.fi.overhead - 8) m m'

theorem TempKeeps.frame {c : Ctx} {j rsp : Nat} {m m' : DataMem} (h : TempKeeps c j rsp m m') :
    FrameKeeps c rsp m m' :=
  MemKeeps.mono h (Nat.le_refl _) (by rw [overhead_eq]; have := Nat.sub_le c.fi.temps j; rw [Nat.mul_sub]; omega)

theorem slot_disj (c : Ctx) {i j : Nat} (hi : i < c.fi.slots.length + c.fi.temps)
    (hj : j < c.fi.slots.length + c.fi.temps) (hij : i ≠ j) :
    c.slotOff i + 8 ≤ c.slotOff j ∨ c.slotOff j + 8 ≤ c.slotOff i := by
  have := slotOff_eq c hi; have := slotOff_eq c hj; omega

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

/-- `assignRax c x`: the slots then hold `env.set x rax`. -/
theorem assign_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {x : Var} {code : Code} {k : Nat}
    {s : MachineState} {Q : MachineState → Prop}
    (hc : assignRax c x = .ok code) (hk : At prog k code) (hs : Slots c env s.data)
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hQ : ∀ d : MachineData, Slots c (env.set x (s.data.regs.get64 .rax)) d → d.regs = s.data.regs →
      d.df = s.data.df → FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + code.length)⟩) :
    Reach I ctl stk Q code.length s := by
  simp only [assignRax] at hc
  obtain ⟨off, hoff, hc⟩ := bind_ok hc; cases pure_ok hc
  obtain ⟨i, hi, rfl⟩ := varOff_ok hoff
  have hil := idxOf_lt hi
  have hfit := hs.fit
  rw [overhead_eq] at hfit
  have hsi := slotOff_eq c (i := i) (by omega)
  have hold := hs.var i x hi
  refine reach_store8 (R := .rax) (B := .rsp) hG (hk.get (i := 0) rfl) hpc hold (.done ?_)
  have hkeep : MemKeeps ((s.data.regs.get64 .rsp).toNat + c.slotOff i)
      ((s.data.regs.get64 .rsp).toNat + c.slotOff i + 8) s.data.dmem
      (Mem.storeInt s.data.dmem (BitVec.ofNat 64 ((s.data.regs.get64 .rsp).toNat + c.slotOff i)) 8
        (s.data.regs.get64 .rax).toInt) :=
    MemKeeps.store8 _ hold (by omega) (Nat.le_refl _) (Nat.le_refl _)
  refine hQ _ ⟨hs.pos, hs.fit, fun j y hy => ?_, fun j hj => ?_⟩ rfl rfl
    (hkeep.mono (by omega) (by rw [overhead_eq]; omega))
  · simp only [Flat.FLocals.set]
    by_cases hyx : y = x
    · subst hyx
      rw [hi] at hy; cases hy
      rw [ite_t rfl]; exact readBytes_storeInt8 _ _ _ (by omega)
    · rw [ite_f hyx]
      have hji : j ≠ i := fun h => hyx (idxOf_inj (h ▸ hy) hi)
      have := slot_disj c (i := i) (j := j) (by omega) (by have := idxOf_lt hy; omega) hji.symm
      rw [hkeep.readBytes (by omega)]
      exact hs.var j y hy
  · exact hkeep.readBytes_isSome (hs.temp j hj)


/-- The slots survive any change that keeps the frame's bytes and the mapping. -/
theorem Slots.keep_frame {c : Ctx} {env : Flat.FLocals} {d d' : MachineData} (h : Slots c env d)
    (hrsp : d'.regs.get64 .rsp = d.regs.get64 .rsp)
    (hf : ∀ b, (d.regs.get64 .rsp).toNat + c.depth ≤ b → b < (d.regs.get64 .rsp).toNat + c.depth + c.fi.overhead →
      byte d'.dmem b = byte d.dmem b)
    (hm : ∀ b, (byte d'.dmem b).isSome = (byte d.dmem b).isSome) : Slots c env d' := by
  refine ⟨h.pos, hrsp ▸ h.fit, fun i x hx => ?_, fun j hj => ?_⟩
  · have hil := idxOf_lt hx
    have := slotOff_eq c (i := i) (by omega)
    rw [hrsp, readBytes_congr fun k hk => hf _ (by omega) (by rw [overhead_eq]; omega)]
    exact h.var i x hx
  · rw [hrsp]
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (h.temp j hj)
    exact readBytes_isSome fun i hi => by rw [hm]; exact readBytes_byte hbs hi

end VerifiedCC.Spike.CodegenProof
