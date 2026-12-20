/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqMov
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.Scratch
import VerifiedCC.Proof.Emit.FrameFacts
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
(`*_mx` lemmas): emission zero-extends every result from its width, and
so does `Mx.Regs.setW` (`writeW`, `WriteWZext`, proved as `writeWZext`
since lane D's 6a8cbd8); so the home holds exactly `Mx.exec`'s new
register value at every width (`*_mx_of writeWZext`).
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
    (hx : OpVal c I s w o x) (ha : AddrVal c I s a A)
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
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s .b8 n y) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.shiftW op w x y) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.shift op w dst a n))) s := by
  have heq : c.instr (.shift op w dst a n) =
      c.ldOp .b8 .rcx n ++ c.ldV .rax a ++ shiftCore op w ++ c.stV dst .rax := rfl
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

/-! ### Granted accesses (issue #998)

The `A` forms (`SeqWpA`): every home the instruction reads or writes
satisfies `HomeAv`, and a memory operand's bytes `OpMemAv` (a store's
`NatAv`). The register cores make no access (`NoAccCode`), so their `SeqWp`
lifts (`SeqWp.toA_noAcc`). -/

section Granted
variable {Av : DataAccess → Prop}

theorem noAcc_zextSmall (w : Bits) : NoAccCode (aluCore.zextSmall w) := by
  cases w <;> simp only [aluCore.zextSmall] <;> first | trivial | exact noAcc_zext _ _

theorem noAcc_aluCore (op : Mx.Alu) (w : Bits) : NoAccCode (aluCore op w) := by
  cases op <;> cases w <;> simp only [aluCore] <;>
    first
    | exact NoAccCode.append (by noacc_code) (noAcc_zext _ _)
    | exact NoAccCode.append (by noacc_code) (noAcc_zextSmall _)

theorem noAcc_negCore (w : Bits) :
    NoAccCode ([i64 (w := kw w) (.neg (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w) :=
  NoAccCode.append (by noacc_code) (noAcc_zextSmall _)

theorem noAcc_notCore (w : Bits) :
    NoAccCode ([i64 (w := kw w) (.not (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w) :=
  NoAccCode.append (by noacc_code) (noAcc_zextSmall _)

theorem noAcc_shiftCore (op : Mx.ShiftOp) (w : Bits) : NoAccCode (shiftCore op w) := by
  cases op <;> simp only [shiftCore] <;> exact NoAccCode.append (by noacc_code) (noAcc_zextSmall _)

theorem noAcc_setccCore (w : Bits) (cc : Mx.Cond) :
    NoAccCode (cmpCore w ++ [i64 (w := .W8) (.setcc (kcond cc) (.reg (rw .W8 .rax)))] ++ zext .b8 .rax) :=
  NoAccCode.append (NoAccCode.append (by simp only [cmpCore]; noacc_code) (by noacc_code)) (noAcc_zext _ _)

theorem seq_then_stVA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {pre : Code}
    {dst : Mx.VReg} {x : BitVec 64} (hS : Spans I pc (sized (pre ++ c.stV dst .rax)))
    (hpre : ∀ {Q' : MachineData → Prop}, Spans I pc (sized pre) →
      (∀ m, RegEffect s m scratchRegs → m.regs.get64 .rax = x → Q' m) → SeqWpA I F Av Q' pc (sized pre) s)
    (hd : HomeWritable c I s dst) (hdv : HomeAv c Av s dst) (hQ : ∀ e, InstrPost c s e dst x → Q e) :
    SeqWpA I F Av Q pc (sized (pre ++ c.stV dst .rax)) s :=
  seq_thenA (P := fun m => RegEffect s m scratchRegs ∧ m.regs.get64 .rax = x) hS
    (fun hS1 hk => hpre hS1 fun m h1 h2 => hk m ⟨h1, h2⟩)
    fun m ⟨hm, hmx⟩ hS2 => seq_stVA hS2 (by decide) (hd.keep hm (rsp_not_mem (fun _ h => h)))
      (hdv.keep hm (rsp_not_mem (fun _ h => h))) fun e he => hQ e ⟨m, hm, hmx ▸ he⟩

theorem seq_ld2A {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {a : Mx.VReg} {b : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a)))
    (hy : OpVal c I s w b y) (hok : OpOK c b) (hx : HomeVal c.toFCtx s a x)
    (hout : HomeOut c.toFCtx a [.rcx, .rdx]) (hyv : OpAv c I Av s w b) (hxv : HomeAv c.toFCtx Av s a)
    (hQ : ∀ m, RegEffect s m [.rax, .rcx, .rdx] → m.regs.get64 .rax = x → m.regs.get64 .rcx = y → Q m) :
    SeqWpA I F Av Q pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a)) s :=
  seq_thenA (P := fun m => RegEffect s m [.rcx, .rcx, .rdx] ∧ m.regs.get64 .rcx = y) hS
    (fun hS1 hk => seq_ldOpA hS1 (by decide) hy hok hyv fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨h1, h2⟩ hS2 => seq_ldV'A hS2 (by decide) (HomeVal.keep h1 (hout.mono (by simp)) hx)
      (hxv.keep h1 (by simp))
      fun e he hev => hQ e (RegEffect.comp h1 he (by simp) (by simp)) hev
        (by rw [he.regs .rcx (by simp), h2])

theorem seq_ld2_coreA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {a : Mx.VReg} {b : Mx.Opnd} {x y v : BitVec 64} {core : Code} {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs) (hn : NoAccCode core)
    (hS : Spans I pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a ++ core)))
    (hy : OpVal c I s w b y) (hok : OpOK c b) (hx : HomeVal c.toFCtx s a x)
    (hout : HomeOut c.toFCtx a [.rcx, .rdx]) (hyv : OpAv c I Av s w b) (hxv : HomeAv c.toFCtx Av s a)
    (hcore : ∀ m pc', m.regs.get64 .rax = x → m.regs.get64 .rcx = y → Spans I pc' (sized core) →
      SeqWp I F (fun d => d.regs.get64 .rax = v ∧ RegEffect m d rs) pc' (sized core) m)
    (hQ : ∀ m, RegEffect s m scratchRegs → m.regs.get64 .rax = v → Q m) :
    SeqWpA I F Av Q pc (sized (c.ldOp w .rcx b ++ c.ldV .rax a ++ core)) s :=
  seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧ m.regs.get64 .rcx = y) hS
    (fun hS1 hk => seq_ld2A hS1 hy hok hx hout hyv hxv fun m h1 h2 h3 => hk m ⟨h1, h2, h3⟩)
    fun m ⟨h1, h2, h3⟩ hS2 => SeqWpA.mono (fun d ⟨hv, he⟩ => hQ d
      (RegEffect.comp h1 he (mem_scratchRegs_of (by simp)) hrs) hv) (SeqWp.toA_noAcc hn (hcore m _ h2 h3 hS2))

theorem seq_ld1_coreA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}
    {a : Mx.VReg} {x v : BitVec 64} {core : Code} {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs) (hn : NoAccCode core)
    (hS : Spans I pc (sized (c.ldV .rax a ++ core))) (hx : HomeVal c.toFCtx s a x) (hxv : HomeAv c.toFCtx Av s a)
    (hcore : ∀ m pc', m.regs.get64 .rax = x → Spans I pc' (sized core) →
      SeqWp I F (fun d => d.regs.get64 .rax = v ∧ RegEffect m d rs) pc' (sized core) m)
    (hQ : ∀ m, RegEffect s m scratchRegs → m.regs.get64 .rax = v → Q m) :
    SeqWpA I F Av Q pc (sized (c.ldV .rax a ++ core)) s :=
  seq_thenA (P := fun m => RegEffect s m [.rax] ∧ m.regs.get64 .rax = x) hS
    (fun hS1 hk => seq_ldV'A hS1 (by decide) hx hxv fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨h1, h2⟩ hS2 => SeqWpA.mono (fun d ⟨hv, he⟩ => hQ d
      (RegEffect.comp h1 he (mem_scratchRegs_of (by simp)) hrs) hv) (SeqWp.toA_noAcc hn (hcore m _ h2 hS2))

section Instrs

variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {vs : List Mx.VReg}

theorem instr_movA {w : Bits} {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.mov w dst o))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.mov w dst o).vregs, v ∈ vs)
    (hx : OpVal c I s w o x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.mov w dst o).vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s w o)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.zext w x) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.mov w dst o))) s := by
  have hok : OpOK c o := by
    cases o with
    | mem a => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  exact seq_movA hS hx hok hd (opAv_of (fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hm)
    (hav dst (by simp [Mx.Instr.vregs])) fun e ⟨m, hm, _, he⟩ => hQ e ⟨m, hm.widen (by simp [scratchRegs]), he⟩

theorem instr_movxA {ext : Mx.Ext} {w : Bits} {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.movx ext w dst o))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.movx ext w dst o).vregs, v ∈ vs)
    (hx : OpVal c I s w o x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.movx ext w dst o).vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s w o)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (extVal ext w x) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.movx ext w dst o))) s := by
  have hok : OpOK c o := by
    cases o with
    | mem a => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  exact seq_movxA hS hx hok hd (opAv_of (fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hm)
    (hav dst (by simp [Mx.Instr.vregs])) fun e ⟨m, hm, _, he⟩ => hQ e ⟨m, hm.widen (by simp [scratchRegs]), he⟩

theorem instr_leaA {dst : Mx.VReg} {a : Mx.Addr} {A : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.lea dst a))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.lea dst a).vregs, v ∈ vs)
    (ha : AddrVal c I s a A) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.lea dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst A → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.lea dst a))) s := by
  have ho : IndexOut c a.index [.rcx] := hsafe.indexOut (fun p hp => hvs _ (by
    obtain ⟨b, ix, dp⟩ := a; cases ix <;> cases hp
    cases b <;> simp [Mx.Instr.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
  exact seq_leaA hS ha ho hd (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv]))
    (hav dst (by simp [Mx.Instr.vregs])) fun e ⟨m, hm, _, he⟩ => hQ e ⟨m, hm.widen (by simp [scratchRegs]), he⟩

theorem instr_storeA {w : Bits} {a : Mx.Addr} {o : Mx.Opnd} {A x : BitVec 64} {old : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.store w a o))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.store w a o).vregs, v ∈ vs)
    (hx : OpVal c I s w o x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some old)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hav : ∀ v ∈ (Mx.Instr.store w a o).vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s w o)
    (hAv : NatAv Av A.toNat (kw w).bytes)
    (hQ : ∀ e, RegsKeep s e scratchRegs → e.df = s.df →
      e.dmem = Mem.storeInt s.dmem A (kw w).bytes (x.truncate (kw w).bits).toInt → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.store w a o))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hok : OpOK c o := by
    cases o with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨b, ix, dp⟩ := a'; cases ix <;> cases hp
        cases b <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  exact seq_storeA hS hx hok ha hao hr hW (opAv_of (fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hm)
    (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hAv fun e ⟨m, hm, _, _, he⟩ => by
    subst he
    exact hQ _ (hm.regs.mono (by simp [scratchRegs])) hm.df rfl

theorem instr_aluA {op : Mx.Alu} {w : Bits} {dst a : Mx.VReg} {b : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.alu op w dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.alu op w dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s w b y) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.alu op w dst a b).vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s w b)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.aluW op w x y) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.alu op w dst a b))) s := by
  rw [instr_alu_eq] at hS ⊢
  have hok : OpOK c b := by
    cases b with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨bb, ix, dp⟩ := a'; cases ix <;> cases hp
        cases bb <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stVA hS (fun hS1 hk => seq_ld2_coreA (by simp [scratchRegs]) (noAcc_aluCore op w) hS1 hy hok hx
      hout (opAv_of (fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hm) (hav a (by simp [Mx.Instr.vregs]))
      (fun m pc' h1 h2 hp => aluCore_ok op w x y m pc' h1 h2 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_negA {w : Bits} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.neg w dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.neg w dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.negW w x) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.neg w dst a))) s := by
  have heq : c.instr (.neg w dst a) =
      c.ldV .rax a ++ ([i64 (w := kw w) (.neg (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w) ++
        c.stV dst .rax := by simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stVA hS (fun hS1 hk => seq_ld1_coreA (by simp [scratchRegs]) (noAcc_negCore w) hS1 hx
      (hav a (by simp [Mx.Instr.vregs]))
      (fun m pc' h1 hp => negCore_ok w x m pc' h1 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_notA {w : Bits} {dst a : Mx.VReg} {x : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.not w dst a))))
    (hx : HomeVal c.toFCtx s a x) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.not w dst a).vregs, HomeAv c.toFCtx Av s v)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.notW w x) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.not w dst a))) s := by
  have heq : c.instr (.not w dst a) =
      c.ldV .rax a ++ ([i64 (w := kw w) (.not (.reg (rw (kw w) .rax)))] ++ aluCore.zextSmall w) ++
        c.stV dst .rax := by simp [SCtx.instr, List.append_assoc]
  rw [heq] at hS ⊢
  exact seq_then_stVA hS (fun hS1 hk => seq_ld1_coreA (by simp [scratchRegs]) (noAcc_notCore w) hS1 hx
      (hav a (by simp [Mx.Instr.vregs]))
      (fun m pc' h1 hp => notCore_ok w x m pc' h1 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_shiftA {op : Mx.ShiftOp} {w : Bits} {dst a : Mx.VReg} {n : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.shift op w dst a n))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.shift op w dst a n).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s .b8 n y) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.shift op w dst a n).vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s .b8 n)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (Val.shiftW op w x y) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.shift op w dst a n))) s := by
  have heq : c.instr (.shift op w dst a n) =
      c.ldOp .b8 .rcx n ++ c.ldV .rax a ++ shiftCore op w ++ c.stV dst .rax := rfl
  rw [heq] at hS ⊢
  have hok : OpOK c n := by
    cases n with
    | mem a' => exact hsafe.indexOut (fun p hp => hvs _ (by
        obtain ⟨bb, ix, dp⟩ := a'; cases ix <;> cases hp
        cases bb <;> simp [Mx.Instr.vregs, Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  have hout : HomeOut c.toFCtx a [.rcx, .rdx] :=
    hsafe.homeOut (c := c.toFCtx) (hvs a (by simp [Mx.Instr.vregs])) (by simp [scratchRegs])
  exact seq_then_stVA hS (fun hS1 hk => seq_ld2_coreA (by simp [scratchRegs]) (noAcc_shiftCore op w) hS1 hy hok
      hx hout (opAv_of (fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hm) (hav a (by simp [Mx.Instr.vregs]))
      (fun m pc' h1 h2 hp => shiftCore_ok op w x y m pc' h1 h2 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

theorem instr_setccA {w : Bits} {cc : Mx.Cond} {dst a : Mx.VReg} {b : Mx.Opnd} {x y : BitVec 64}
    (hS : Spans I pc (sized (c.instr (.setcc w cc dst a b))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.setcc w cc dst a b).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s a x) (hy : OpVal c I s w b y) (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.setcc w cc dst a b).vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s w b)
    (hQ : ∀ e, InstrPost c.toFCtx s e dst (if Val.cond cc w x y then 1 else 0) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.setcc w cc dst a b))) s := by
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
  exact seq_then_stVA hS (fun hS1 hk => seq_ld2_coreA (by simp [scratchRegs]) (noAcc_setccCore w cc) hS1 hy hok
      hx hout (opAv_of (fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) hm) (hav a (by simp [Mx.Instr.vregs]))
      (fun m pc' h1 h2 hp => setccCore_ok cc w x y m pc' h1 h2 hp) hk) hd (hav dst (by simp [Mx.Instr.vregs])) hQ

end Instrs

end Granted

/-! ### What an instruction leaves -/

/-- The homes of the virtual registers `vs` fit together, with the stack
pointer `sp`: no home is a scratch register (`HomesSafe`), distinct
registers have distinct homes, and every spill slot lies in the frame and
below `2 ^ 64`. -/
structure HomesFit (c : FCtx) (sp : BitVec 64) (vs : List Mx.VReg) : Prop where
  safe : HomesSafe c.a vs
  inj : ∀ v ∈ vs, ∀ v' ∈ vs, c.a.loc v = c.a.loc v' → v = v'
  spill : ∀ v ∈ vs, ∀ k, c.a.loc v = .spill k →
    c.fr.spillBase + 8 * (k + 1) ≤ c.fr.size ∧ sp.toNat + c.fr.spillOff k + 8 ≤ 2 ^ 64

theorem rsp_not_mem_scratchRegs : Reg64.rsp ∉ scratchRegs := rsp_not_mem (fun _ h => h)

theorem HomesSafe.not_rsp {a : Assignment} {vs : List Mx.VReg} (h : HomesSafe a vs) {v : Mx.VReg}
    (hv : v ∈ vs) : ∀ S, a.loc v = .reg S → S ≠ .rsp :=
  fun S hS e => h v hv S hS (by rw [e]; simp [scratch])

namespace InstrPost

variable {c : FCtx} {s e : MachineData} {dst : Mx.VReg} {x : BitVec 64} {vs : List Mx.VReg}

theorem df (h : InstrPost c s e dst x) : e.df = s.df := by
  obtain ⟨m, hm, he⟩ := h
  exact he.1.trans hm.df

theorem rsp (h : InstrPost c s e dst x) (hs : HomesSafe c.a vs) (hd : dst ∈ vs) :
    e.regs.get64 .rsp = s.regs.get64 .rsp := by
  obtain ⟨m, hm, he⟩ := h
  rw [he.rsp (hs.not_rsp hd), hm.regs .rsp rsp_not_mem_scratchRegs]

/-- The destination holds the value. -/
theorem homeVal (h : InstrPost c s e dst x) (hf : HomesFit c (s.regs.get64 .rsp) vs) (hd : dst ∈ vs) :
    HomeVal c e dst x := by
  obtain ⟨m, hm, he⟩ := h
  refine he.homeVal fun k hk => ?_
  rw [hm.regs .rsp rsp_not_mem_scratchRegs]
  exact (hf.spill dst hd k hk).2

/-- Every other home of `vs` keeps its value. -/
theorem homeVal_other (h : InstrPost c s e dst x) (hf : HomesFit c (s.regs.get64 .rsp) vs) (hd : dst ∈ vs)
    {v : Mx.VReg} (hv : v ∈ vs) (hne : v ≠ dst) {y : BitVec 64} (hy : HomeVal c s v y) :
    HomeVal c e v y := by
  obtain ⟨m, hm, he⟩ := h
  have hy' : HomeVal c m v y := HomeVal.keep hm (hf.safe.homeOut hv (fun _ h => h)) hy
  have hsp : m.regs.get64 .rsp = s.regs.get64 .rsp := hm.regs .rsp rsp_not_mem_scratchRegs
  refine he.homeVal_other hy' (fun S' hS' => ⟨?_, fun S hS e' => ?_⟩) (fun k' hk' => ⟨hf.safe.not_rsp hd, fun k hk => ?_⟩)
  · intro e'; exact hf.safe v hv S' hS' (by rw [e']; simp [scratch])
  · subst e'; exact hne (hf.inj v hv dst hd (hS'.trans hS.symm))
  · rw [hsp]
    refine ⟨(hf.spill dst hd k hk).2, ?_⟩
    have hkk : k ≠ k' := fun e' => hne (hf.inj v hv dst hd (by rw [hk', hk, e']))
    have h1 := (hf.spill dst hd k hk).1
    have h2 := (hf.spill v hv k' hk').1
    unfold Frame.spillOff Frame.rspOff
    omega

/-- Memory outside the destination's spill slot is unchanged. -/
theorem byte_out (h : InstrPost c s e dst x) (hf : HomesFit c (s.regs.get64 .rsp) vs) (hd : dst ∈ vs)
    (a : Nat) (ha : ∀ k, c.a.loc dst = .spill k →
      ¬ ((s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ a ∧ a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8)) :
    byte e.dmem a = byte s.dmem a := by
  obtain ⟨m, hm, he⟩ := h
  have hsp : m.regs.get64 .rsp = s.regs.get64 .rsp := hm.regs .rsp rsp_not_mem_scratchRegs
  cases hk : c.a.loc dst with
  | reg S => rw [he.dmem_reg hk, hm.dmem]
  | spill k =>
    rw [he.byte_out hk (by rw [hsp]; exact (hf.spill dst hd k hk).2) a (by rw [hsp]; exact ha k hk), hm.dmem]

/-- Registers other than scratch registers and `dst`'s home are kept. -/
theorem regs_keep (h : InstrPost c s e dst x) (r : Reg64) (hr : r ∉ scratchRegs)
    (hh : ∀ S, c.a.loc dst = .reg S → r ≠ S) : e.regs.get64 r = s.regs.get64 r := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨-, he⟩ := he
  rw [← hm.regs r hr]
  split at he
  · rename_i S hS
    rw [he.1, get64_set64_other _ (hh S hS)]
  · exact he.1 r (fun hm' => hr (by simp at hm'; subst hm'; simp [scratchRegs]))

end InstrPost

/-- **`HomesFit` from a valid assignment**: for the frame emission builds
for `f` (`Frame.ofFunc f a`), the homes of `f`'s virtual registers fit
when the frame is below `2 ^ 64` from `sp`. -/
theorem homesFit_of_valid {f : Mx.Func} {a : Assignment}
    (hv : a.Valid f) {sp : BitVec 64} (hsp : sp.toNat + (Frame.ofFunc f a).size ≤ 2 ^ 64) :
    HomesFit ({ fr := Frame.ofFunc f a, a } : FCtx) sp f.vregs where
  safe := Assignment.Valid.homesSafe hv
  inj := hv.inj
  spill v hvv k hk := by
    have hlt := spill_lt hvv hk
    have h1 := spill_in (a := a) hlt
    have h2 := spillOff_add8 (a := a) hlt
    show (Frame.ofFunc f a).spillBase + 8 * (k + 1) ≤ (Frame.ofFunc f a).size ∧
      sp.toNat + (Frame.ofFunc f a).spillOff k + 8 ≤ 2 ^ 64
    exact ⟨by omega, by omega⟩


/-! ### The values against `Mx.exec`

Emission zero-extends every result from its width (`Val.zext`);
`Mx.Regs.setW` writes `writeW`, which zero-extends too. The low `w`
bits always agree (`low_zext`, `low_writeW`, `low_aluW`, ...), and at a `Wide` width
the whole register does (`mov_mx`, `alu_mx`, `neg_mx`, `not_mx`,
`shift_mx`, `setcc_mx`). `movx` and `lea` write all 64 bits in both
(`extVal_mx`). -/

theorem low_zext (w : Bits) (x : BitVec 64) : Mx.low w (Val.zext w x) = Mx.low w x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [Mx.low, Val.zext, BitVec.getLsbD_setWidth, hi]
  intro _; have := Bits.n_le w; omega

/-- The new value of a register `Mx.Regs.setW` writes at width `w`: the
value zero-extended (lane D, 6a8cbd8: at every width). -/
def writeW (w : Bits) (_old : BitVec 64) (v : BitVec w.n) : BitVec 64 := v.setWidth 64

theorem setW_eq (ρ : Mx.Regs) (w : Bits) (r : Mx.VReg) (v : BitVec w.n) :
    ρ.setW w r v = ρ.set r (writeW w (ρ r) v) := rfl

theorem low_writeW (w : Bits) (old : BitVec 64) (v : BitVec w.n) : Mx.low w (writeW w old v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hn := Bits.n_le w
  cases w <;> simp [Mx.low, writeW, hi, hn]

theorem zext_eq_writeW {w : Bits} (hw : w = .b32 ∨ w = .b64) (old x : BitVec 64) :
    Val.zext w x = writeW w old (Mx.low w x) := by
  rcases hw with rfl | rfl <;> rfl

theorem low_aluW (op : Mx.Alu) (w : Bits) (a b : BitVec 64) :
    Mx.low w (Val.aluW op w a b) = op.eval (Mx.low w a) (Mx.low w b) := by
  rw [Val.aluW, low_zext]
  have h := Bits.n_le w
  cases op <;> simp only [Val.alu, Mx.Alu.eval, Mx.low, BitVec.setWidth_add _ _ h, BitVec.setWidth_mul _ _ h,
    BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_xor, BitVec.sub_eq_add_neg,
    BitVec.setWidth_neg_of_le h]

theorem low_negW (w : Bits) (a : BitVec 64) : Mx.low w (Val.negW w a) = - Mx.low w a := by
  rw [Val.negW, low_zext]; exact BitVec.setWidth_neg_of_le (Bits.n_le w)

theorem low_notW (w : Bits) (a : BitVec 64) : Mx.low w (Val.notW w a) = ~~~ Mx.low w a := by
  rw [Val.notW, low_zext]; exact BitVec.setWidth_not (Bits.n_le w)

theorem cond_mx (cc : Mx.Cond) (w : Bits) (a b : BitVec 64) :
    Val.cond cc w a b = cc.eval (Mx.low w a) (Mx.low w b) := by
  cases cc <;> rfl

theorem setcc_mx (cc : Mx.Cond) (w : Bits) (old a b : BitVec 64) :
    (if Val.cond cc w a b then 1 else 0 : BitVec 64) =
      writeW .b32 old (if cc.eval (Mx.low w a) (Mx.low w b) then 1 else 0) := by
  rw [cond_mx]; split <;> rfl

theorem extVal_mx (ext : Mx.Ext) (w : Bits) (x : BitVec 64) :
    extVal ext w x = (match ext with
      | .zero => (Mx.low w x).zeroExtend 64 | .sign => (Mx.low w x).signExtend 64) := by
  cases ext <;> rfl

theorem shiftW_eval (op : Mx.ShiftOp) (w : Bits) (a n : BitVec 64) :
    Val.shiftW op w a n = (op.eval (Mx.low w a) (n.toNat % (if w = .b64 then 64 else 32))).setWidth 64 := by
  rw [← shV_val]; cases op <;> rfl

theorem shiftMask_eq (w : Bits) (n : BitVec 64) :
    Mx.shiftMask w n = n.toNat % (if w = .b64 then 64 else 32) := by
  unfold Mx.shiftMask
  rw [BitVec.toNat_setWidth]
  cases w <;> simp only [reduceCtorEq, if_true, if_false] <;> exact Nat.mod_mod_of_dvd _ (by decide)

/-- A wide width: 32 or 64 bits, where `Mx.Regs.setW` writes the whole
zero-extended register. -/
def Wide (w : Bits) : Prop := w = .b32 ∨ w = .b64

theorem zext_zext (w : Bits) (x : BitVec 64) : Val.zext w (Val.zext w x) = Val.zext w x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  cases h : decide (i < w.n) <;> simp_all

/-- At a wide width, the home's value is `writeW` of the low bits. -/
theorem wide_zext_mx {w : Bits} (hw : Wide w) {y : BitVec 64} (hy : Val.zext w y = y) (old : BitVec 64) :
    y = writeW w old (Mx.low w y) := by
  conv => lhs; rw [← hy]
  exact zext_eq_writeW hw old y

theorem mov_mx {w : Bits} (hw : Wide w) (old x : BitVec 64) :
    Val.zext w x = writeW w old (Mx.low w x) := zext_eq_writeW hw old x

theorem alu_mx (op : Mx.Alu) {w : Bits} (hw : Wide w) (old a b : BitVec 64) :
    Val.aluW op w a b = writeW w old (op.eval (Mx.low w a) (Mx.low w b)) := by
  rw [← low_aluW]; exact wide_zext_mx hw (zext_zext _ _) old

theorem neg_mx {w : Bits} (hw : Wide w) (old a : BitVec 64) :
    Val.negW w a = writeW w old (- Mx.low w a) := by
  rw [← low_negW]; exact wide_zext_mx hw (zext_zext _ _) old

theorem not_mx {w : Bits} (hw : Wide w) (old a : BitVec 64) :
    Val.notW w a = writeW w old (~~~ Mx.low w a) := by
  rw [← low_notW]; exact wide_zext_mx hw (zext_zext _ _) old

/-- Shifts agree with `Mx.exec`'s at 32 and 64 bits (any count). -/
theorem shift_mx (op : Mx.ShiftOp) {w : Bits} (hw : Wide w) (old a n : BitVec 64) :
    Val.shiftW op w a n = writeW w old (op.eval (Mx.low w a) (Mx.shiftMask w n)) := by
  rw [shiftW_eval, shiftMask_eq w n]
  rcases hw with rfl | rfl <;> rfl

/-- The low bits of a shift agree with `Mx.exec`'s at every width (the
count modulo 32, 64 at 64 bits, in both). -/
theorem low_shift_mx (op : Mx.ShiftOp) (w : Bits) (a n : BitVec 64) :
    Mx.low w (Val.shiftW op w a n) = op.eval (Mx.low w a) (Mx.shiftMask w n) := by
  rw [shiftW_eval, shiftMask_eq w n]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := Bits.n_le w
  simp only [Mx.low, BitVec.getLsbD_setWidth]
  simp [hi]; omega

/-! ### Under zero-extending 8- and 16-bit writes

`writeW` zero-extends at every width, as emission does (its results are
`Val.zext` of their width): `WriteWZext`, which was a named hypothesis
until lane D's change (6a8cbd8) and is now `writeWZext`; the agreements
above hold at every width. -/

/-- `writeW` zero-extends at every width. -/
def WriteWZext : Prop := ∀ (w : Bits) (old : BitVec 64) (v : BitVec w.n), writeW w old v = v.setWidth 64

/-- Lane D's change has landed (m3-laneD 6a8cbd8): `WriteWZext` holds. -/
theorem writeWZext : WriteWZext := fun _ _ _ => rfl

theorem zext_eq_writeW_of (hz : WriteWZext) (w : Bits) (old x : BitVec 64) :
    Val.zext w x = writeW w old (Mx.low w x) := by
  rw [hz]; rfl

theorem zext_mx_of (hz : WriteWZext) {w : Bits} {y : BitVec 64} (hy : Val.zext w y = y) (old : BitVec 64) :
    y = writeW w old (Mx.low w y) := by
  conv => lhs; rw [← hy]
  exact zext_eq_writeW_of hz w old y

theorem mov_mx_of (hz : WriteWZext) (w : Bits) (old x : BitVec 64) :
    Val.zext w x = writeW w old (Mx.low w x) := zext_eq_writeW_of hz w old x

theorem alu_mx_of (hz : WriteWZext) (op : Mx.Alu) (w : Bits) (old a b : BitVec 64) :
    Val.aluW op w a b = writeW w old (op.eval (Mx.low w a) (Mx.low w b)) := by
  rw [← low_aluW]; exact zext_mx_of hz (zext_zext _ _) old

theorem neg_mx_of (hz : WriteWZext) (w : Bits) (old a : BitVec 64) :
    Val.negW w a = writeW w old (- Mx.low w a) := by
  rw [← low_negW]; exact zext_mx_of hz (zext_zext _ _) old

theorem not_mx_of (hz : WriteWZext) (w : Bits) (old a : BitVec 64) :
    Val.notW w a = writeW w old (~~~ Mx.low w a) := by
  rw [← low_notW]; exact zext_mx_of hz (zext_zext _ _) old

theorem shift_mx_of (hz : WriteWZext) (op : Mx.ShiftOp) (w : Bits) (old a n : BitVec 64) :
    Val.shiftW op w a n = writeW w old (op.eval (Mx.low w a) (Mx.shiftMask w n)) := by
  rw [← low_shift_mx]
  refine zext_mx_of hz ?_ old
  rw [shiftW_eval]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := Bits.n_le w
  simp only [Val.zext, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  cases h : decide (i < w.n) <;> simp_all

end VerifiedCC.Proof.Emit
