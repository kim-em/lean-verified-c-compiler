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
  refine ⟨hs, h.mem.keep hk fun a h1 h2 => h.frame a h1 (by omega), hrsp ▸ h.frame, ?_⟩
  have := (hk (2 ^ 64 - 1)).1; rw [h.top] at this
  cases hb : byte d'.dmem (2 ^ 64 - 1) with
  | none => rfl
  | some => rw [hb] at this; cases this

/-- `m'` maps the same bytes as `m`, and agrees with it on the bytes of `R`
outside `[lo, hi)`. -/
def KeepRes (R : Nat → Prop) (lo hi : Nat) (m m' : DataMem) : Prop :=
  ∀ a, (byte m' a).isSome = (byte m a).isSome ∧ (R a → ¬ (lo ≤ a ∧ a < hi) → byte m' a = byte m a)

theorem KeepRes.of_frame {R : Nat → Prop} {c : Ctx} {rsp : Nat} {m m' : DataMem} (h : FrameKeeps c rsp m m') :
    KeepRes R (rsp + c.depth) (rsp + c.depth + c.fi.overhead - 8) m m' :=
  fun a => ⟨(h a).1, fun _ ha => (h a).2 ha⟩

theorem keepRes_store {R : Nat → Prop} {c : Ctx} {rsp A : Nat} {bs : List (BitVec 8)} {m m₃ m' : DataMem}
    (h3 : FrameKeeps c rsp m m₃) (hnt : ¬ Flat.Touches R A bs.length)
    (hmap : ∀ i, i < bs.length → (byte m₃ (A + i)).isSome)
    (hm' : ∀ a, byte m' a = if A ≤ a ∧ a < A + bs.length then bs[a - A]? else byte m₃ a) :
    KeepRes R (rsp + c.depth) (rsp + c.depth + c.fi.overhead - 8) m m' := by
  intro a
  rw [hm' a]
  by_cases ha : A ≤ a ∧ a < A + bs.length
  · rw [ite_t ha]
    refine ⟨?_, fun hR _ => absurd ⟨a - A, by omega, by rw [show A + (a - A) = a by omega]; exact hR⟩ hnt⟩
    rw [List.getElem?_eq_getElem (by omega), ← (h3 a).1]
    have := hmap (a - A) (by omega)
    rw [show A + (a - A) = a by omega] at this
    rw [this]; rfl
  · rw [ite_f ha]; exact ⟨(h3 a).1, fun _ hb => (h3 a).2 hb⟩

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

theorem scratch_rsp {r r' : Reg64s} (h : Scratch r r') : r'.get64 .rsp = r.get64 .rsp :=
  h .rsp (by decide) (by decide)

/-- `expr c 0 e ++ assignRax c x`: `x := e`. -/
theorem assignLike_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fm : Flat.FMem}
    {x : Var} {e : Expr} {ce cx : Code} {k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hce : expr c 0 e = .ok ce) (hcx : assignRax c x = .ok cx) (hk : At prog k (ce ++ cx))
    (ht : exprTemps e ≤ c.fi.temps) (ha : Act c env R fm s.data) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hQ : ∀ d : MachineData, Act c (env.set x (Flat.evalExpr env e)) R fm d → Scratch s.data.regs d.regs →
      d.df = s.data.df → FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + (ce ++ cx).length)⟩) :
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
  refine cast_pc (by simp only [List.length_append]; omega) (hQ d ?_ ?_ ?_ ?_)
  refine ( ha.keep (h1 ▸ hd1) (by rw [hd2, hr1]) ?_)
  · rw [hr1] at hd4
    exact h4.frame.trans hd4
  · exact hd2 ▸ h2
  · exact hd3.trans h3
  · rw [hr1] at hd4
    exact h4.frame.trans hd4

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
      d.df = s.data.df → FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + (ce ++ [loadInstr ch] ++ cx).length)⟩)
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
        (hQ bs hrb d (ha1.keep ?_ ?_ ?_) ?_ ?_ ?_)
      · simpa [get64_set64, hv] using hd1
      · rw [hd2]; exact hrs
      · rw [hrs] at hd4; exact hd4
      · rw [hd2]; exact h2.trans (Scratch.set_rax _ _)
      · rw [hd3]; exact h3
      · rw [hrs, scratch_rsp h2] at hd4; exact h4.frame.trans hd4
    cases ch with
    | u8 => exact reach_load1 (R := .rax) (B := .rax) hG hld rfl hrd (cont _ rfl)
    | i64 => exact reach_load8 (R := .rax) (B := .rax) hG hld rfl hrd (cont _ rfl)
    | ptr => exact reach_load8 (R := .rax) (B := .rax) hG hld rfl hrd (cont _ rfl)

/-- A store outside the reserved bytes, on both sides. -/
theorem Act.store {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fm fm' : Flat.FMem} {d d' : MachineData}
    {A : Nat} {bs : List (BitVec 8)} (ha : Act c env R fm d) (hnt : ¬ Flat.Touches R A bs.length)
    (hw : Flat.writeBytes fm A bs = some fm') (hrsp : d'.regs.get64 .rsp = d.regs.get64 .rsp)
    (hm' : ∀ a, byte d'.dmem a = if A ≤ a ∧ a < A + bs.length then bs[a - A]? else byte d.dmem a) :
    Act c env R fm' d' := by
  have hmap := (writeBytes_some hw).1
  refine ⟨ha.slots.keep_frame hrsp (fun b h1 h2 => ?_) (fun b => ?_), ha.mem.write hw hm', hrsp ▸ ha.frame, ?_⟩
  · rw [hm' b, ite_f]
    intro ⟨h3, h4⟩
    exact hnt ⟨b - A, by omega, by rw [show A + (b - A) = b by omega]; exact ha.frame b h1 h2⟩
  · rw [hm' b]
    by_cases hb : A ≤ b ∧ b < A + bs.length
    · rw [ite_t hb, List.getElem?_eq_getElem (by omega), (ha.mem b).1]
      have := hmap (b - A) (by omega)
      rw [show A + (b - A) = b by omega] at this
      rw [this]; rfl
    · rw [ite_f hb]
  · rw [hm']
    by_cases hb : A ≤ 2 ^ 64 - 1 ∧ 2 ^ 64 - 1 < A + bs.length
    · exfalso
      have h1 := hmap (2 ^ 64 - 1 - A) (by omega)
      rw [show A + (2 ^ 64 - 1 - A) = 2 ^ 64 - 1 by omega] at h1
      have h2 := (ha.mem (2 ^ 64 - 1)).1
      rw [ha.top, h1] at h2; cases h2
    · rw [ite_f hb]; exact ha.top

theorem byte_lt_of_rel {R : Nat → Prop} {fm : Flat.FMem} {m : DataMem} (h : MemRel R fm m) {a : Nat}
    (ha : (fm a).isSome) : a < 2 ^ 64 := by
  rw [← (h a).1] at ha
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ha
  exact byte_lt hb

/-- `*p := v`. -/
theorem store_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fm : Flat.FMem}
    {ch : Mem.Chunk} {p v : Expr} {ce cv : Code} {k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hce : expr c 0 p = .ok ce) (hcv : expr c 1 v = .ok cv)
    (hk : At prog k (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]))
    (ht : exprTemps p ≤ c.fi.temps) (htv : 1 + exprTemps v ≤ c.fi.temps)
    (ha : Act c env R fm s.data) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hnt : ¬ Flat.Touches R (Flat.evalExpr env p).toNat ch.size)
    (hQ : ∀ fm', Flat.writeBytes fm (Flat.evalExpr env p).toNat (Flat.encode ch (Flat.evalExpr env v)) = some fm' →
      ∀ d : MachineData, Act c env R fm' d → Scratch s.data.regs d.regs → d.df = s.data.df →
      KeepRes R ((s.data.regs.get64 .rsp).toNat + c.depth) ((s.data.regs.get64 .rsp).toNat + c.depth + c.fi.overhead - 8)
        s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
        [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]).length)⟩)
    (hstk : Flat.writeBytes fm (Flat.evalExpr env p).toNat (Flat.encode ch (Flat.evalExpr env v)) = none → stk) :
    Reach I ctl stk Q (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]).length s := by
  have hpos := ha.slots.pos
  have hk' := hk
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hk'
  obtain ⟨hke, hk'⟩ := At.append.mp hk'
  obtain ⟨hst, hk'⟩ := At.cons.mp hk'
  obtain ⟨hkv, hk'⟩ := At.append.mp hk'
  obtain ⟨hmv, hk'⟩ := At.cons.mp hk'
  obtain ⟨hsti, -⟩ := At.cons.mp hk'
  have hlen : (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]).length =
      ce.length + ((cv.length + (0 + 1 + 1)) + 1) := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hlen]; rw [hlen] at hQ
  refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (k + ce.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env p ∧ Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
        TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
    (expr_reach hG c env p 0 k ce s _ hce hke (by omega) ha.slots hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
  have ha1 := ha.after_expr h2 h4
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (ha1.slots.temp 0 hpos)
  refine reach_store8 (R := .rax) (B := .rsp) hG hst rfl hold ?_
  have hkt := ha1.slots.store_temp hpos (d₁.regs.get64 .rax) hold
  have ha2 : Act c env R fm { d₁ with dmem := Mem.storeInt d₁.dmem (BitVec.ofNat 64 ((d₁.regs.get64 .rsp).toNat + c.tempOff 0)) 8 (d₁.regs.get64 .rax).toInt } :=
    ha1.keep (ha1.slots.keep rfl hkt) rfl hkt.frame
  refine Reach.trans (Q := fun t => ∃ d₃ : MachineData,
        t = ⟨d₃, prog.toExecutable.addrOf (k + ce.length + 1 + cv.length)⟩ ∧
        d₃.regs.get64 .rax = Flat.evalExpr env v ∧ Scratch d₁.regs d₃.regs ∧ d₃.df = d₁.df ∧
        TempKeeps c 1 (d₁.regs.get64 .rsp).toNat
          (Mem.storeInt d₁.dmem (BitVec.ofNat 64 ((d₁.regs.get64 .rsp).toNat + c.tempOff 0)) 8
            (d₁.regs.get64 .rax).toInt) d₃.dmem)
      (expr_reach hG c env v 1 (k + ce.length + 1) cv _ _ hcv hkv (by omega) ha2.slots rfl
        fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₃, rfl, hb1, hb2, hb3, hb4⟩
  have ha3 := ha2.after_expr (d₁ := d₃) hb2 hb4
  have hr3 := scratch_rsp hb2
  have hFK3 : FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d₃.dmem :=
    h4.frame.trans (by rw [← scratch_rsp h2]; exact hkt.frame.trans (hb4.mono (Nat.zero_le _)).frame)
  have hfit := ha1.slots.fit
  rw [overhead_eq] at hfit
  have hto := tempOff_eq c hpos
  have hrd : Flat.readBytes (byte d₃.dmem) ((d₃.regs.get64 .rsp).toNat + c.tempOff 0) 8 =
      some (Mem.bytesOf (d₁.regs.get64 .rax)) := by
    rw [hr3, hb4.readBytes_temp hpos, readBytes_storeInt8 _ _ _ (by omega)]
  refine reach_load8 (R := .rcx) (B := .rsp) hG hmv rfl hrd ?_
  -- the store itself
  have hrcx : ((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rcx).toNat + 0 =
      (Flat.evalExpr env p).toNat := by
    rw [get64_set64, ite_t rfl, ofBytes_bytesOf, h1, Nat.add_zero]
  have hrax : (d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rax =
      Flat.evalExpr env v := by
    rw [get64_set64, ite_f (by decide), hb1]
  have hsc : Scratch s.data.regs (d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))) :=
    h2.trans (hb2.trans (Scratch.set_rcx _ _))
  have hrs : (d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rsp =
      d₃.regs.get64 .rsp := by rw [get64_set64, ite_f (by decide)]
  have hrd' : ∀ n, ¬ Flat.Touches R (Flat.evalExpr env p).toNat n → Flat.readBytes (byte d₃.dmem)
      (((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rcx).toNat + 0) n =
      Flat.readBytes fm (Flat.evalExpr env p).toNat n := by
    intro n hn; rw [hrcx]; exact ha3.mem.readBytes hn
  cases hw : Flat.writeBytes fm (Flat.evalExpr env p).toNat (Flat.encode ch (Flat.evalExpr env v)) with
  | none =>
    obtain ⟨i, hi, hfi⟩ := writeBytes_none hw
    have hnone : ∀ n, Flat.encode ch (Flat.evalExpr env v) = [] ∨ True → n = ch.size →
        Flat.readBytes fm (Flat.evalExpr env p).toNat n = none := by
      intro n _ hn
      subst hn
      have : i < ch.size := by cases ch <;> simp_all [Flat.encode, Mem.Chunk.size, length_bytesOf]
      exact mapM_none_of this hfi
    cases ch with
    | u8 =>
      exact reach_store1_none (R := .rax) (B := .rcx) hG hsti rfl
        ((hrd' _ hnt).trans (hnone _ (Or.inr trivial) rfl)) ha3.top (BitVec.isLt _) (hstk hw)
    | i64 =>
      exact reach_store8_none (R := .rax) (B := .rcx) hG hsti rfl
        ((hrd' _ hnt).trans (hnone _ (Or.inr trivial) rfl)) ha3.top (BitVec.isLt _) (hstk hw)
    | ptr =>
      exact reach_store8_none (R := .rax) (B := .rcx) hG hsti rfl
        ((hrd' _ hnt).trans (hnone _ (Or.inr trivial) rfl)) ha3.top (BitVec.isLt _) (hstk hw)
  | some fm' =>
    have hmap := (writeBytes_some hw).1
    have hsome : (Flat.readBytes fm (Flat.evalExpr env p).toNat (Flat.encode ch (Flat.evalExpr env v)).length).isSome :=
      readBytes_isSome hmap
    have hlen8 : ∀ ch', ch' ≠ Mem.Chunk.u8 → ch' = ch → (Flat.encode ch (Flat.evalExpr env v)).length = 8 := by
      intro ch' h1 h2; subst h2; cases ch' <;> simp_all [Flat.encode, length_bytesOf]
    have hA : ∀ n, n = (Flat.encode ch (Flat.evalExpr env v)).length →
        (Flat.evalExpr env p).toNat + n ≤ 2 ^ 64 := by
      intro n hn
      have hne : 0 < n := by subst hn; cases ch <;> simp [Flat.encode, length_bytesOf]
      have := byte_lt_of_rel ha3.mem (hmap (n - 1) (by omega))
      omega
    cases ch with
    | u8 =>
      obtain ⟨old', hold'⟩ := Option.isSome_iff_exists.mp hsome
      refine reach_store1 (R := .rax) (B := .rcx) hG hsti rfl ((hrd' 1 hnt).trans hold') (.done ?_)
      refine cast_pc (by omega) (hQ fm' hw { d₃ with regs := (d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))), dmem := Mem.storeInt d₃.dmem (BitVec.ofNat 64 (((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rcx).toNat + 0)) 1 (((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rax).truncate 8).toInt } ?_ hsc (hb3.trans h3) ?_)
      · refine ha3.store (A := (Flat.evalExpr env p).toNat) (by simpa [Flat.encode, Mem.Chunk.size, length_bytesOf] using hnt) hw hrs fun a => ?_
        simp only [hrcx, hrax]
        have hA1 := hA 1 rfl
        rw [byte_storeInt1 _ _ _ (by omega)]
        simp only [Flat.encode, List.length_singleton]
        by_cases ha : a = (Flat.evalExpr env p).toNat
        · subst ha; simp
        · have hn : ¬((Flat.evalExpr env p).toNat ≤ a ∧ a < (Flat.evalExpr env p).toNat + 1) := by omega
          simp only [hn, ha, ite_false]
      · refine keepRes_store (A := (Flat.evalExpr env p).toNat) (bs := Flat.encode .u8 (Flat.evalExpr env v)) hFK3 (by simpa [Flat.encode, Mem.Chunk.size, length_bytesOf] using hnt) (fun i hi => by rw [(ha3.mem _).1]; exact hmap i hi) fun a => ?_
        simp only [hrcx, hrax]
        have hA1 := hA 1 rfl
        rw [byte_storeInt1 _ _ _ (by omega)]
        simp only [Flat.encode, List.length_singleton]
        by_cases ha : a = (Flat.evalExpr env p).toNat
        · subst ha; simp
        · have hn : ¬((Flat.evalExpr env p).toNat ≤ a ∧ a < (Flat.evalExpr env p).toNat + 1) := by omega
          simp only [hn, ha, ite_false]
    | i64 =>
      obtain ⟨old', hold'⟩ := Option.isSome_iff_exists.mp hsome
      have h8 := hlen8 .i64 (by decide) rfl
      rw [h8] at hold'
      refine reach_store8 (R := .rax) (B := .rcx) hG hsti rfl ((hrd' 8 hnt).trans hold') (.done ?_)
      refine cast_pc (by omega) (hQ fm' hw { d₃ with regs := (d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))), dmem := Mem.storeInt d₃.dmem (BitVec.ofNat 64 (((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rcx).toNat + 0)) 8 ((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rax).toInt } ?_ hsc (hb3.trans h3) ?_)
      · refine ha3.store (A := (Flat.evalExpr env p).toNat) (by simpa [Flat.encode, Mem.Chunk.size, length_bytesOf] using hnt) hw hrs fun a => ?_
        simp only [hrcx, hrax]
        rw [byte_storeInt8 _ _ _ (by have := hA 8 h8.symm; omega)]
        simp only [Flat.encode, length_bytesOf]
      · refine keepRes_store (A := (Flat.evalExpr env p).toNat) (bs := Flat.encode .i64 (Flat.evalExpr env v)) hFK3 (by simpa [Flat.encode, Mem.Chunk.size, length_bytesOf] using hnt) (fun i hi => by rw [(ha3.mem _).1]; exact hmap i hi) fun a => ?_
        simp only [hrcx, hrax]
        rw [byte_storeInt8 _ _ _ (by have := hA 8 h8.symm; omega)]
        simp only [Flat.encode, length_bytesOf]
    | ptr =>
      obtain ⟨old', hold'⟩ := Option.isSome_iff_exists.mp hsome
      have h8 := hlen8 .ptr (by decide) rfl
      rw [h8] at hold'
      refine reach_store8 (R := .rax) (B := .rcx) hG hsti rfl ((hrd' 8 hnt).trans hold') (.done ?_)
      refine cast_pc (by omega) (hQ fm' hw { d₃ with regs := (d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))), dmem := Mem.storeInt d₃.dmem (BitVec.ofNat 64 (((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rcx).toNat + 0)) 8 ((d₃.regs.set64 .rcx (Mem.ofBytes (Mem.bytesOf (d₁.regs.get64 .rax)))).get64 .rax).toInt } ?_ hsc (hb3.trans h3) ?_)
      · refine ha3.store (A := (Flat.evalExpr env p).toNat) (by simpa [Flat.encode, Mem.Chunk.size, length_bytesOf] using hnt) hw hrs fun a => ?_
        simp only [hrcx, hrax]
        rw [byte_storeInt8 _ _ _ (by have := hA 8 h8.symm; omega)]
        simp only [Flat.encode, length_bytesOf]
      · refine keepRes_store (A := (Flat.evalExpr env p).toNat) (bs := Flat.encode .ptr (Flat.evalExpr env v)) hFK3 (by simpa [Flat.encode, Mem.Chunk.size, length_bytesOf] using hnt) (fun i hi => by rw [(ha3.mem _).1]; exact hmap i hi) fun a => ?_
        simp only [hrcx, hrax]
        rw [byte_storeInt8 _ _ _ (by have := hA 8 h8.symm; omega)]
        simp only [Flat.encode, length_bytesOf]

end VerifiedCC.Spike.CodegenProof
