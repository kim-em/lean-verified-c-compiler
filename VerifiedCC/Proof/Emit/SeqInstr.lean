/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqMov
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.Scratch
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# One theorem per straight-line `Mx` instruction

For each `Mx` instruction other than calls and division, the whole
sequence `c.instr i` (Backend/X64/Seq.lean), from the operands' homes to
the destination's home, in one uniform shape (`InstrPost`): after the
code, the destination's home holds the value emission computes, through an
intermediate state that changed only scratch registers
(`scratchRegs`: `rax`, `rcx`, `rdx`, `r10`, `r11`). The side conditions on
homes (`HomeOut`, `AddrOut`, `OpOut`, `IndexOut`) are discharged by the
allocator invariant `HomesSafe` (Proof/Emit/Scratch.lean).

* `instr_mov`, `instr_movx`, `instr_lea`, `instr_alu`, `instr_neg`,
  `instr_not`, `instr_shift`, `instr_setcc`: `InstrPost` with the value
  of `Val.zext`, `extVal`, the address, `Val.aluW`, `Val.negW`,
  `Val.notW`, `Val.shiftW`, the comparison's `0`/`1`.
* `instr_store`: the store's memory, registers outside `scratchRegs`
  kept.
* `InstrPost.homeVal`, `InstrPost.homeVal_other`, `InstrPost.rsp`,
  `InstrPost.df`: what a later instruction needs: the destination holds
  the value, every other home of the function keeps its value
  (`HomesFit`: distinct homes, spill slots inside the frame), `rsp` and
  the direction flag are kept.

The values relate to `Mx.exec` (Backend/X64/Mx/Sem.lean) as follows
(`*_mx` lemmas): emission zero-extends every result from its width, while
`Mx.Regs.setW` keeps the upper bits of 8- and 16-bit writes; so at 32 and
64 bits the home holds exactly `Mx.exec`'s new register value, and at 8
and 16 bits their low `w` bits agree (`low_zext`, `low_writeW`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

/-! ### The uniform post-state -/

/-- After an instruction writing `dst` with `x`: an intermediate state
`m` that changed only scratch registers, then the store of `x` to `dst`'s
home. -/
def InstrPost (c : FCtx) (s e : MachineData) (dst : Mx.VReg) (x : BitVec 64) : Prop :=
  ∃ m, RegEffect s m scratchRegs ∧ StoredHome c m e dst x

theorem mem_scratchRegs_of {rs : List Reg64} (h : ∀ r ∈ rs, r = .rax ∨ r = .rcx ∨ r = .rdx ∨ r = .r10 ∨ r = .r11) :
    ∀ r ∈ rs, r ∈ scratchRegs := by
  intro r hr
  rcases h r hr with rfl | rfl | rfl | rfl | rfl <;> simp [scratchRegs]

/-- The last step of most instructions: some code leaves `x` in `rax`,
changing only scratch registers; then `c.stV dst .rax`. -/
theorem seq_then_stV {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {pre : Code}
    {dst : Mx.VReg} {x : BitVec 64} (hS : Spans I pc (sized (pre ++ c.stV dst .rax)))
    (hpre : ∀ {Q' : MachineData → Prop}, Spans I pc (sized pre) →
      (∀ m, RegEffect s m scratchRegs → m.regs.get64 .rax = x → Q' m) → SeqWp I F Q' pc (sized pre) s)
    (hd : HomeWritable c I s dst) (hQ : ∀ e, InstrPost c s e dst x → Q e) :
    SeqWp I F Q pc (sized (pre ++ c.stV dst .rax)) s :=
  seq_then (P := fun m => RegEffect s m scratchRegs ∧ m.regs.get64 .rax = x) hS
    (fun hS1 hk => hpre hS1 fun m h1 h2 => hk m ⟨h1, h2⟩)
    fun m ⟨hm, hmx⟩ hS2 => seq_stV hS2 (by decide) (hd.keep hm (rsp_not_mem (fun _ h => h))) fun e he =>
      hQ e ⟨m, hm, hmx ▸ he⟩

/-- The operand loads of the two-operand instructions: `rcx := b`, then
`rax := a`. -/
theorem seq_ld2 {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {a : Mx.VReg} {b : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a)))
    (hy : OpVal c I s w b y) (hok : OpOK c b) (hx : HomeVal c.toFCtx s a x)
    (hout : HomeOut c.toFCtx a [.rcx, .rdx])
    (hQ : ∀ m, RegEffect s m [.rax, .rcx, .rdx] → m.regs.get64 .rax = x → m.regs.get64 .rcx = y → Q m) :
    SeqWp I F Q pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a)) s :=
  seq_then (P := fun m => RegEffect s m [.rcx, .rcx, .rdx] ∧ m.regs.get64 .rcx = y) hS
    (fun hS1 hk => seq_ldOp hS1 (by decide) hy hok fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨h1, h2⟩ hS2 => seq_ldV' hS2 (by decide) (HomeVal.keep h1 (hout.mono (by simp)) hx)
      fun e he hev => hQ e (RegEffect.comp h1 he (by simp) (by simp)) hev
        (by rw [he.regs .rcx (by simp), h2])

/-- A core computing in registers, after the loads: from any state with
the operands in `rax` and `rcx`, the core leaves `v` in `rax` changing
only `rs ⊆ scratchRegs`. -/
theorem seq_ld2_core {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {a : Mx.VReg} {b : Mx.Opnd} {x y v : BitVec 64} {core : Code} {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs)
    (hS : Spans I pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a ++ core)))
    (hy : OpVal c I s w b y) (hok : OpOK c b) (hx : HomeVal c.toFCtx s a x)
    (hout : HomeOut c.toFCtx a [.rcx, .rdx])
    (hcore : ∀ m pc', m.regs.get64 .rax = x → m.regs.get64 .rcx = y → Spans I pc' (sized core) →
      SeqWp I F (fun d => d.regs.get64 .rax = v ∧ RegEffect m d rs) pc' (sized core) m)
    (hQ : ∀ m, RegEffect s m scratchRegs → m.regs.get64 .rax = v → Q m) :
    SeqWp I F Q pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a ++ core)) s :=
  seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧ m.regs.get64 .rcx = y) hS
    (fun hS1 hk => seq_ld2 hS1 hy hok hx hout fun m h1 h2 h3 => hk m ⟨h1, h2, h3⟩)
    fun m ⟨h1, h2, h3⟩ hS2 => SeqWp.mono (fun d ⟨hv, he⟩ => hQ d
      (RegEffect.comp h1 he (mem_scratchRegs_of (by simp)) hrs) hv) (hcore m _ h2 h3 hS2)

/-- A one-operand core after `rax := a`. -/
theorem seq_ld1_core {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}
    {a : Mx.VReg} {x v : BitVec 64} {core : Code} {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs)
    (hS : Spans I pc (sized (c.ldV .rax a ++ core))) (hx : HomeVal c.toFCtx s a x)
    (hcore : ∀ m pc', m.regs.get64 .rax = x → Spans I pc' (sized core) →
      SeqWp I F (fun d => d.regs.get64 .rax = v ∧ RegEffect m d rs) pc' (sized core) m)
    (hQ : ∀ m, RegEffect s m scratchRegs → m.regs.get64 .rax = v → Q m) :
    SeqWp I F Q pc (sized (c.ldV .rax a ++ core)) s :=
  seq_then (P := fun m => RegEffect s m [.rax] ∧ m.regs.get64 .rax = x) hS
    (fun hS1 hk => seq_ldV' hS1 (by decide) hx fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨h1, h2⟩ hS2 => SeqWp.mono (fun d ⟨hv, he⟩ => hQ d
      (RegEffect.comp h1 he (mem_scratchRegs_of (by simp)) hrs) hv) (hcore m _ h2 hS2)

/-! ### The instructions -/

section Instrs

variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {vs : List Mx.VReg}

/-- `mov w d o`. -/
theorem instr_mov {w : Bits} {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.mov w dst o))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.mov w dst o).vregs, v ∈ vs)
    (hx : OpVal c I s w o x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.zext w x) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.mov w dst o))) s := by
  have hok : OpOK c o := by
    cases o with
    | mem a => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  exact seq_mov hS hx hok hd fun e ⟨m, hm, _, he⟩ => hQ e ⟨m, hm.widen (by simp [scratchRegs]), he⟩

/-- `movx e w d o`. -/
theorem instr_movx {ext : Mx.Ext} {w : Bits} {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.movx ext w dst o))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.movx ext w dst o).vregs, v ∈ vs)
    (hx : OpVal c I s w o x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (extVal ext w x) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.movx ext w dst o))) s := by
  have hok : OpOK c o := by
    cases o with
    | mem a => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  exact seq_movx hS hx hok hd fun e ⟨m, hm, _, he⟩ => hQ e ⟨m, hm.widen (by simp [scratchRegs]), he⟩

/-- `lea d a`. -/
theorem instr_lea {dst : Mx.VReg} {a : Mx.Addr} {A : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.lea dst a))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.lea dst a).vregs, v ∈ vs)
    (ha : AddrVal c I s a A) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst A → Q e) :
    SeqWp I F Q pc (sized (c.instr (.lea dst a))) s := by
  have ho : IndexOut c a.index [.rcx] := hsafe.indexOut (fun p hp => hvs _ (by
    obtain ⟨b, ix, dp⟩ := a; cases ix <;> cases hp
    cases b <;> simp [Mx.Instr.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
  exact seq_lea hS ha ho hd fun e ⟨m, hm, _, he⟩ => hQ e ⟨m, hm.widen (by simp [scratchRegs]), he⟩

/-- `store w a o`: the low `w` bits of the operand (its 64-bit value) at
`a`'s address; registers outside `scratchRegs` and the direction flag
kept. -/
theorem instr_store {w : Bits} {a : Mx.Addr} {o : Mx.Opnd} {A x : BitVec 64} {old : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.store w a o))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.store w a o).vregs, v ∈ vs)
    (hx : OpVal c I s .b64 o x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some old)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hQ : ∀ e, RegsKeep s e scratchRegs → e.df = s.df →
      e.dmem = Mem.storeInt s.dmem A (kw w).bytes (x.truncate (kw w).bits).toInt → Q e) :
    SeqWp I F Q pc (sized (c.instr (.store w a o))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hok : OpOK c o := by
    cases o with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a'; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  exact seq_store hS hx hok ha hao hr hW fun e ⟨m, hm, _, _, he⟩ => by
    subst he
    exact hQ _ (hm.regs.mono (by simp [scratchRegs])) hm.df rfl

theorem instr_alu_eq (op : Mx.Alu) (w : Bits) (dst a : Mx.VReg) (b : Mx.Opnd) :
    c.instr (.alu op w dst a b) = c.ldOp w .rcx b ++ c.ldV .rax a ++ aluCore op w ++ c.stV dst .rax := rfl

/-- `alu op w d a b`. -/
theorem instr_alu {op : Mx.Alu} {w : Bits} {dst a : Mx.VReg} {b : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.alu op w dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.alu op w dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s w b y) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.aluW op w x y) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.alu op w dst a b))) s := by
  rw [instr_alu_eq] at hS ⊢
  have hok : OpOK c b := by
    cases b with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨bb, ix, dp⟩ := a'; cases ix <;> cases hp
        cases bb <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stV hS (fun hS1 hk => seq_ld2_core (by simp [scratchRegs]) hS1 hy hok hx hout
      (fun m pc' h1 h2 hp => aluCore_ok op w x y m pc' h1 h2 hp) hk) hd hQ

/-- `neg w d a`. -/
theorem instr_neg {w : Bits} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.neg w dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.negW w x) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.neg w dst a))) s := by
  have heq : c.instr (.neg w dst a) =
      c.ldV .rax a ++ ([i64 (w := kw w) (.neg (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w) ++
        c.stV dst .rax := by simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stV hS (fun hS1 hk => seq_ld1_core (by simp [scratchRegs]) hS1 hx
      (fun m pc' h1 hp => negCore_ok w x m pc' h1 hp) hk) hd hQ

/-- `not w d a`. -/
theorem instr_not {w : Bits} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.not w dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.notW w x) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.not w dst a))) s := by
  have heq : c.instr (.not w dst a) =
      c.ldV .rax a ++ ([i64 (w := kw w) (.not (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w) ++
        c.stV dst .rax := by simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stV hS (fun hS1 hk => seq_ld1_core (by simp [scratchRegs]) hS1 hx
      (fun m pc' h1 hp => notCore_ok w x m pc' h1 hp) hk) hd hQ

/-- `shift op w d a n`. -/
theorem instr_shift {op : Mx.ShiftOp} {w : Bits} {dst a : Mx.VReg} {n : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.shift op w dst a n))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.shift op w dst a n).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s w n y) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.shiftW op w x y) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.shift op w dst a n))) s := by
  have heq : c.instr (.shift op w dst a n) =
      c.ldOp w .rcx n ++ c.ldV .rax a ++ shiftCore op w ++ c.stV dst .rax := rfl
  rw [heq] at hS ⊢
  have hok : OpOK c n := by
    cases n with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨bb, ix, dp⟩ := a'; cases ix <;> cases hp
        cases bb <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stV hS (fun hS1 hk => seq_ld2_core (by simp [scratchRegs]) hS1 hy hok hx hout
      (fun m pc' h1 h2 hp => shiftCore_ok op w x y m pc' h1 h2 hp) hk) hd hQ

/-- `setcc w cc d a b`: `1` if the comparison holds, else `0`. -/
theorem instr_setcc {w : Bits} {cc : Mx.Cond} {dst a : Mx.VReg} {b : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.setcc w cc dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.setcc w cc dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s w b y) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (if Val.cond cc w x y then 1 else 0) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.setcc w cc dst a b))) s := by
  have heq : c.instr (.setcc w cc dst a b) =
      c.ldOp w .rcx b ++ c.ldV .rax a ++
        (cmpCore w ++ [i64 (w := .W8) (.setcc (kcond cc) (.reg (rw .W8 .rax)))] ++ zext .b8 .rax) ++
        c.stV dst .rax := by simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  have hok : OpOK c b := by
    cases b with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨bb, ix, dp⟩ := a'; cases ix <;> cases hp
        cases bb <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stV hS (fun hS1 hk => seq_ld2_core (by simp [scratchRegs]) hS1 hy hok hx hout
      (fun m pc' h1 h2 hp => setccCore_ok cc w x y m pc' h1 h2 hp) hk) hd hQ

end Instrs

end VerifiedCC.Proof.Emit
