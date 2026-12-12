/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Assign

/-!
# Codegen proof: straight-line statements

`Act c env R fm d`: at a statement boundary of an activation whose frame
is described by `c`, the machine data `d` holds the locals `env` in its
slots, its memory agrees with the flat memory `fm` outside the reserved
bytes `R`, the frame's bytes are reserved, and the last byte of the
address space is unmapped (so no access wraps around).

For each straight-line statement, its code runs to its end in a state
related to the flat successor, or (for an access to unmapped memory,
where the flat machine is stuck) the machine faults.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

structure Act (c : Ctx) (env : Flat.FLocals) (R : Nat → Prop) (fm : Flat.FMem) (d : MachineData) : Prop where
  slots : Slots c env d
  mem : MemRel R fm d.dmem
  frame : ∀ a, (d.regs.get64 .rsp).toNat + c.depth ≤ a →
    a < (d.regs.get64 .rsp).toNat + c.depth + c.fi.overhead → R a
  top : byte d.dmem (2 ^ 64 - 1) = none

theorem Act.keep {c : Ctx} {env env' : Flat.FLocals} {R : Nat → Prop} {fm : Flat.FMem} {d d' : MachineData}
    (h : Act c env R fm d) (hs : Slots c env' d') (hrsp : d'.regs.get64 .rsp = d.regs.get64 .rsp)
    (hk : FrameKeeps c (d.regs.get64 .rsp).toNat d.dmem d'.dmem) : Act c env' R fm d' := by
  refine ⟨hs, h.mem.keep hk fun a h1 h2 => h.frame a h1 h2, hrsp ▸ h.frame, ?_⟩
  have := (hk (2 ^ 64 - 1)).1; rw [h.top] at this
  cases hb : byte d'.dmem (2 ^ 64 - 1) with
  | none => rfl
  | some => rw [hb] at this; cases this

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

theorem scratch_rsp {r r' : Reg64s} (h : Scratch r r') : r'.get64 .rsp = r.get64 .rsp :=
  h .rsp (by decide) (by decide)

/-- `expr c 0 e ++ assignRax c x`: `x := e`. -/
theorem assignLike_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fm : Flat.FMem}
    {x : Var} {e : Expr} {ce cx : Code} {k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hce : expr c 0 e = .ok ce) (hcx : assignRax c x = .ok cx) (hk : At prog k (ce ++ cx))
    (ht : exprTemps e ≤ c.fi.temps) (ha : Act c env R fm s.data) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hQ : ∀ d : MachineData, Act c (env.set x (Flat.evalExpr env e)) R fm d → Scratch s.data.regs d.regs →
      d.df = s.data.df → Q ⟨d, prog.toExecutable.addrOf (k + (ce ++ cx).length)⟩) :
    Reach I ctl stk Q (ce ++ cx).length s := by
  obtain ⟨hke, hkx⟩ := At.append.mp hk
  rw [List.length_append]
  refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (k + ce.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env e ∧ Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
        TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
    (expr_reach hG c env e 0 k ce s _ hce hke (by omega) ha.slots hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
  have hr1 := scratch_rsp h2
  have hs1 := ha.slots.keep hr1 h4
  refine assign_reach hG hcx hkx hs1 rfl fun d hd1 hd2 hd3 hd4 => ?_
  refine cast_pc (by simp only [List.length_append]; omega) (hQ d ?_ ?_ ?_)
  refine ( ha.keep (h1 ▸ hd1) (by rw [hd2, hr1]) ?_)
  · rw [hr1] at hd4
    exact h4.frame.trans hd4
  · exact hd2 ▸ h2
  · exact hd3.trans h3

/-! ### Accesses to flat memory -/

/-- The load instruction for a chunk (as `Codegen.stmt` emits it). -/
def loadInstr : Mem.Chunk → Directive
  | .u8 => i64 (.movzx (w' := .W8) (.reg Reg.rax) (.mem (at0 .rax)))
  | _ => i64 (.mov (.reg Reg.rax) (.mem (at0 .rax)))

/-- The store instruction for a chunk. -/
def storeInstr : Mem.Chunk → Directive
  | .u8 => i64 (w := .W8) (.mov (.mem (at0 .rcx)) (.reg (.low .rax .W8)))
  | _ => i64 (.mov (.mem (at0 .rcx)) (.reg Reg.rax))

/-- Bytes outside `R` read the same on both sides. -/
theorem MemRel.readBytes {R : Nat → Prop} {fm : Flat.FMem} {m : DataMem} (h : MemRel R fm m) {a n : Nat}
    (hn : ¬ Flat.Touches R a n) : Flat.readBytes (byte m) a n = Flat.readBytes fm a n :=
  readBytes_congr fun i hi => (h (a + i)).2 fun hr => hn ⟨i, hi, hr⟩

theorem writeBytes_some {fm fm' : Flat.FMem} {a : Nat} {bs : List (BitVec 8)}
    (h : Flat.writeBytes fm a bs = some fm') :
    (∀ i, i < bs.length → (fm (a + i)).isSome) ∧
      fm' = fun j => if a ≤ j ∧ j < a + bs.length then bs[j - a]? else fm j := by
  unfold Flat.writeBytes at h
  split at h
  · rename_i hc
    cases h
    refine ⟨fun i hi => ?_, rfl⟩
    have := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    simpa using this
  · cases h

theorem writeBytes_none {fm : Flat.FMem} {a : Nat} {bs : List (BitVec 8)}
    (h : Flat.writeBytes fm a bs = none) : ∃ i, i < bs.length ∧ fm (a + i) = none := by
  unfold Flat.writeBytes at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true, List.all_eq_false, List.mem_range] at hc
    obtain ⟨i, hi, hb⟩ := hc
    refine ⟨i, hi, ?_⟩
    cases h' : fm (a + i) with
    | none => rfl
    | some => rw [h'] at hb; cases hb

theorem MemRel.write {R : Nat → Prop} {fm fm' : Flat.FMem} {m m' : DataMem} {A : Nat} {bs : List (BitVec 8)}
    (h : MemRel R fm m) (hw : Flat.writeBytes fm A bs = some fm')
    (hm' : ∀ a, byte m' a = if A ≤ a ∧ a < A + bs.length then bs[a - A]? else byte m a) : MemRel R fm' m' := by
  rw [(writeBytes_some hw).2]
  intro a
  rw [hm' a]
  by_cases ha : A ≤ a ∧ a < A + bs.length
  · simp [ha]
  · simp only [ite_f ha]; exact h a

theorem Act.after_expr {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fm : Flat.FMem} {d d₁ : MachineData}
    {dd : Nat} (ha : Act c env R fm d) (h2 : Scratch d.regs d₁.regs)
    (h4 : TempKeeps c dd (d.regs.get64 .rsp).toNat d.dmem d₁.dmem) : Act c env R fm d₁ :=
  ha.keep (ha.slots.keep (scratch_rsp h2) (h4.mono (Nat.zero_le _))) (scratch_rsp h2) h4.frame

/-- `x := *p`. -/
theorem load_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fm : Flat.FMem}
    {x : Var} {ch : Mem.Chunk} {p : Expr} {ce cx : Code} {k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hce : expr c 0 p = .ok ce) (hcx : assignRax c x = .ok cx) (hk : At prog k (ce ++ [loadInstr ch] ++ cx))
    (ht : exprTemps p ≤ c.fi.temps) (ha : Act c env R fm s.data) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hnt : ¬ Flat.Touches R (Flat.evalExpr env p).toNat ch.size)
    (hQ : ∀ bs, Flat.readBytes fm (Flat.evalExpr env p).toNat ch.size = some bs →
      ∀ d : MachineData, Act c (env.set x (Flat.decode ch bs)) R fm d → Scratch s.data.regs d.regs →
      d.df = s.data.df → Q ⟨d, prog.toExecutable.addrOf (k + (ce ++ [loadInstr ch] ++ cx).length)⟩)
    (hstk : Flat.readBytes fm (Flat.evalExpr env p).toNat ch.size = none → stk) :
    Reach I ctl stk Q (ce ++ [loadInstr ch] ++ cx).length s := by
  obtain ⟨hk1, hkx⟩ := At.append.mp hk
  obtain ⟨hke, hkl⟩ := At.append.mp hk1
  have hld := hkl.get (i := 0) rfl
  simp only [List.length_append, List.length_singleton]
  rw [show ce.length + 1 + cx.length = ce.length + (cx.length + 0 + 1) by omega]
  refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (k + ce.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env p ∧ Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
        TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
    (expr_reach hG c env p 0 k ce s _ hce hke (by omega) ha.slots hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
  have ha1 := ha.after_expr h2 h4
  have hrd : Flat.readBytes (byte d₁.dmem) ((d₁.regs.get64 .rax).toNat + 0) ch.size =
      Flat.readBytes fm (Flat.evalExpr env p).toNat ch.size := by
    rw [Nat.add_zero, h1]; exact ha1.mem.readBytes hnt
  cases hrb : Flat.readBytes fm (Flat.evalExpr env p).toNat ch.size with
  | none =>
    rw [hrb] at hrd
    cases ch with
    | u8 => exact reach_load1_none (R := .rax) (B := .rax) hG hld rfl hrd ha1.top (BitVec.isLt _) (hstk hrb)
    | i64 => exact reach_load8_none (R := .rax) (B := .rax) hG hld rfl hrd ha1.top (BitVec.isLt _) (hstk hrb)
    | ptr => exact reach_load8_none (R := .rax) (B := .rax) hG hld rfl hrd ha1.top (BitVec.isLt _) (hstk hrb)
  | some bs =>
    rw [hrb] at hrd
    have cont : ∀ v : BitVec 64, Flat.decode ch bs = v →
        Reach I ctl stk Q (cx.length + 0)
          ⟨{ d₁ with regs := d₁.regs.set64 .rax v }, prog.toExecutable.addrOf (k + ce.length + 1)⟩ := by
      intro v hv
      have hrs : ({ d₁ with regs := d₁.regs.set64 .rax v } : MachineData).regs.get64 .rsp = d₁.regs.get64 .rsp := by
        simp [get64_set64]
      refine assign_reach hG hcx hkx (ha1.slots.keep hrs (MemKeeps.refl _ _ _))
        (by simp only [List.length_append, List.length_singleton]; rfl) fun d hd1 hd2 hd3 hd4 => ?_
      refine cast_pc (by simp only [List.length_append, List.length_singleton]; omega)
        (hQ bs hrb d (ha1.keep ?_ ?_ ?_) ?_ ?_)
      · simpa [get64_set64, hv] using hd1
      · rw [hd2]; exact hrs
      · rw [hrs] at hd4; exact hd4
      · rw [hd2]; exact h2.trans (Scratch.set_rax _ _)
      · rw [hd3]; exact h3
    cases ch with
    | u8 => exact reach_load1 (R := .rax) (B := .rax) hG hld rfl hrd (cont _ rfl)
    | i64 => exact reach_load8 (R := .rax) (B := .rax) hG hld rfl hrd (cont _ rfl)
    | ptr => exact reach_load8 (R := .rax) (B := .rax) hG hld rfl hrd (cont _ rfl)

end VerifiedCC.Spike.CodegenProof
