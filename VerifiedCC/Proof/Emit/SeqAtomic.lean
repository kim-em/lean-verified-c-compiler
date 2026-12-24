/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqInstr

/-!
# Emission proof toolkit: the atomic operations

The directives of `X86Asm.Atomic` that `SCtx.instr` emits for the atomic
operations (docs/design/ATOMICS.md, section 4), proved with this
toolkit's own stepping lemmas, as the floats' unsigned conversions are
(docs/design/FLOATS.md, section 9): the asm library's contracts for them
(`X86Asm.Atomic.Spec`) are over its own step relation and are not used.

* One instruction: `wpA_xchgM` (`xchg [a], R`), `wpA_xaddM` (`xadd [a],
  R`), `wpA_lockM` (`lock add/sub/and/or/xor [a], R`), each one read and
  one write of the object's bytes; `mfence` changes nothing. Kraken's
  semantics ignores the `lock` prefix: under the sequential semantics a
  locked instruction is its unlocked one.
* Sequences on `[rcx]` with the source in `rax`: `seq_storeProg`,
  `seq_exchangeProg`, `seq_xaddCore`, `seq_rmwProg`, `seq_fenceProg`.
* Whole instructions (`SCtx.instr`): `instr_astore`, `instr_axchg`,
  `instr_axadd`, `instr_alock`, `instr_afence`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

/-! ### One instruction -/

theorem wpA_undefined {m : DataMem} {Q : MachineState → Prop} {α : Type} [Kraken.NondetSupportingType α]
    {ret : α → Effects} (h : ∀ a, WpA I m Av F Q (ret a)) : WpA I m Av F Q (.undefined ret) :=
  ⟨fun a => (h a).1, fun a => (h a).2⟩

section One
variable {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64} {next : MachineData → Effects}
  {jmp : Int64 → MachineData → Effects} [Kraken.Labels] [SymbolResolver]

/-- `xchg [a], R` at width `w`: one read and one write of the `w`
bytes at `A`; `[A] := R`, then `R :=` the old bytes. -/
theorem wpA_xchgM {w : Width} {lock : Bool} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)}
    (hp : I.canExec p) (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat w.bytes = some bs)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : NatAv Av A.toNat w.bytes)
    (hn : WpA I s.dmem Av F Q (next (MachineData.setReg { s with dmem := (Mem.storeInt s.dmem A w.bytes
      ((s.regs.get64 R).truncate w.bits).toInt) } (.low R w) (leVal w bs)))) :
    WpA I s.dmem Av F Q
      (Directive.interp (.instr (.regular .W64 w (.xchg (.mem a) (.low R w)) lock)) s p next jmp) := by
  have hlt := add_le_of_readBytes (by rw [hr]; rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha']
  refine wpA_mload hr (hS.read rfl hlt) ?_
  rw [ha']
  refine wpA_mstore hr hW (hS.write rfl hlt) ?_
  rw [get_low]; exact hn

/-- `wpA_mstore` from a state with other flags. -/
theorem wpA_mstoreSt {w : Width} {A : BitVec 64} {old : List (BitVec 8)} {v : w.type} {fl : StatusFlags}
    (hr : readBytes (byte s.dmem) A.toNat w.bytes = some old)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : Av (.write (accSpan A w.bytes)))
    {ret : MachineData → Effects}
    (hn : WpA I s.dmem Av F Q (ret { s with status := fl, dmem := Mem.storeInt s.dmem A w.bytes v.toInt })) :
    WpA I s.dmem Av F Q (MachineData.store { s with status := fl } A v ret) :=
  wpA_mstore (s := { s with status := fl }) hr hW hS hn

/-- `xadd [a], R` at width `w`: one read and one write of the `w` bytes
at `A`; `[A] := R + [A]`, then `R :=` the old bytes; the flags any. -/
theorem wpA_xaddM {w : Width} {lock : Bool} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)}
    (hp : I.canExec p) (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat w.bytes = some bs)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : NatAv Av A.toNat w.bytes)
    (hn : ∀ fl : StatusFlags, WpA I s.dmem Av F Q (next (MachineData.setReg
      { s with status := fl, dmem := Mem.storeInt s.dmem A w.bytes ((s.regs.get64 R).truncate w.bits + leVal w bs).toInt }
      (.low R w) (leVal w bs)))) :
    WpA I s.dmem Av F Q
      (Directive.interp (.instr (.regular .W64 w (.xadd (.mem a) (.low R w)) lock)) s p next jmp) := by
  have hlt := add_le_of_readBytes (by rw [hr]; rfl)
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set]
  refine wpA_exec hp ?_
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  have ha2 : ∀ fl : StatusFlags, @MachineData.linear ⟨.W64⟩ { s with status := fl } a.seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := fun _ => ha
  rw [ha']
  refine wpA_mload hr (hS.read rfl hlt) ?_
  rw [ha2]
  refine wpA_mstoreSt hr hW (hS.write rfl hlt) ?_
  rw [get_low]; exact hn _

/-- The value a locked operation leaves at its destination, from the old
value `old` and the source `x`. -/
theorem wpA_lockM {w : Width} {lock : Bool} (op : Mx.LockOp) {R : Reg64} {a : AddrExpr} {A : BitVec 64}
    {bs : List (BitVec 8)}
    (hp : I.canExec p) (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat w.bytes = some bs)
    (hW : ∀ x, A.toNat ≤ x → x < A.toNat + w.bytes → ¬ I.ReadOnlyAt x) (hS : NatAv Av A.toNat w.bytes)
    (hn : ∀ fl : StatusFlags, WpA I s.dmem Av F Q (next
      { s with status := fl, dmem := Mem.storeInt s.dmem A w.bytes (op.eval (leVal w bs) ((s.regs.get64 R).truncate w.bits)).toInt })) :
    WpA I s.dmem Av F Q (Directive.interp (.instr (.regular .W64 w
      (X86Asm.Atomic.aluOp w (atomOp op) (.mem a) (.regOrMem (.reg (.low R w)))) lock)) s p next jmp) := by
  have hlt := add_le_of_readBytes (by rw [hr]; rfl)
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  have ha2 : ∀ fl : StatusFlags, @MachineData.linear ⟨.W64⟩ { s with status := fl } a.seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := fun _ => ha
  cases op <;>
  simp only [X86Asm.Atomic.aluOp, atomOp, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set] <;>
  refine wpA_exec hp ?_ <;> rw [ha'] <;> refine wpA_mload hr (hS.read rfl hlt) ?_
  case add =>
    rw [ha2]; refine wpA_mstoreSt hr hW (hS.write rfl hlt) ?_
    rw [get_low, BitVec.add_comm]; exact hn _
  case sub =>
    rw [ha2]; refine wpA_mstoreSt hr hW (hS.write rfl hlt) ?_
    rw [get_low]; exact hn _
  all_goals
    refine wpA_undefined fun af => ?_
    rw [ha2]; refine wpA_mstoreSt hr hW (hS.write rfl hlt) ?_
    rw [get_low]; exact hn _

/-- `neg R` at width `w`: the flags any. -/
theorem wpA_negR {w : Width} {lock : Bool} {R : Reg64} (hp : I.canExec p)
    (hn : ∀ fl : StatusFlags, WpA I s.dmem Av F Q
      (next (MachineData.setReg { s with status := fl } (.low R w) (- s.regs.get (.low R w))))) :
    WpA I s.dmem Av F Q (Directive.interp (.instr (.regular .W64 w (.neg (.reg (.low R w))) lock)) s p next jmp) := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set]
  exact wpA_exec hp (hn _)

/-- `mfence`: nothing. -/
theorem wpA_mfence {lock : Bool} (hp : I.canExec p) (hn : WpA I s.dmem Av F Q (next s)) :
    WpA I s.dmem Av F Q (Directive.interp (.instr (.regular .W64 .W64 .mfence lock)) s p next jmp) := by
  simp only [Directive.interp, Instr.interp, Operation.interp]
  exact wpA_exec hp hn

end One

/-! ### Registers and memory -/

theorem get64_set_low_trunc (r : Reg64s) (R : Reg64) (w : Width) (v : BitVec w.bits) :
    ((r.set (.low R w) v).get64 R).truncate w.bits = v := by
  cases w <;> simp [Reg64s.set, get64_set64_same, setWidth_replaceLow]

theorem get64_set_low_other (r : Reg64s) {R R' : Reg64} (w : Width) (v : BitVec w.bits) (h : R' ≠ R) :
    (r.set (.low R w) v).get64 R' = r.get64 R' := by
  cases w <;> simp [Reg64s.set, get64_set64_other _ h]

theorem zext_of_trunc {w : Bits} {x : BitVec 64} {y : BitVec (kw w).bits} (h : x.truncate (kw w).bits = y) :
    Val.zext w x = y.zeroExtend 64 := by
  cases w <;> (subst h; rfl)

/-- A store keeps every mapped span mapped. -/
theorem readBytes_storeInt_isSome {m : DataMem} {A n : Nat} {x : Int} {lo k : Nat} (hA : A + n ≤ 2 ^ 64)
    (h : (readBytes (byte m) lo k).isSome) :
    (readBytes (byte (Mem.storeInt m (BitVec.ofNat 64 A) n x)) lo k).isSome := by
  cases hr : readBytes (byte (Mem.storeInt m (BitVec.ofNat 64 A) n x)) lo k with
  | some => rfl
  | none =>
    exfalso
    obtain ⟨i, hi, hn⟩ := mapM_range_none _ hr
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hl, hk⟩ := mapM_range_some _ _ hbs
    rw [byte_storeInt _ _ _ _ hA] at hn
    split at hn
    · rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)] at hn; cases hn
    · have := hk i hi
      rw [hn, List.getElem?_eq_getElem (by omega)] at this; cases this

theorem HomeWritable.storeInt {c : FCtx} {s : MachineData} {v : Mx.VReg} {A n : Nat} {x : Int}
    (hA : A + n ≤ 2 ^ 64) (h : HomeWritable c I s v) :
    HomeWritable c I { s with dmem := Mem.storeInt s.dmem (BitVec.ofNat 64 A) n x } v :=
  fun k hk => ⟨readBytes_storeInt_isSome hA (h k hk).1, (h k hk).2⟩

/-! ### The sequences on `[rcx]`, the source in `rax` -/

theorem atomAt_op : X86Asm.Block.Addr.op atomAt = atReg .rcx 0 := rfl

section Seqs
variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData}

/-- `xchg [rcx], rax` at width `w`. -/
theorem seq_exchangeProg {w : Bits} {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (X86Asm.Atomic.exchangeProg (kw w) atomAt .rax)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (hQ : Q (MachineData.setReg { s with dmem := (Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes
      ((s.regs.get64 .rax).truncate (kw w).bits).toInt) } (.low .rax (kw w)) (leVal (kw w) bs))) :
    SeqWpA I F Av Q pc (sized (X86Asm.Atomic.exchangeProg (kw w) atomAt .rax)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  exact SeqWpA.one (wpA_xchgM hS.head (eaddr_atReg0 _ _ _) hr hW hav ⟨⟨rfl, hQ⟩, trivial⟩)

/-- `lock xadd [rcx], rax` at width `w`, after `neg rax` for a
subtraction. -/
theorem seq_xaddCore {sub : Bool} {w : Bits} {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (xaddCore sub w)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (hQ : ∀ d, RegsKeep s d [.rax] → d.df = s.df →
      d.dmem = Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes
        ((if sub then - (s.regs.get64 .rax).truncate (kw w).bits else (s.regs.get64 .rax).truncate (kw w).bits)
          + leVal (kw w) bs).toInt →
      (d.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs → Q d) :
    SeqWpA I F Av Q pc (sized (xaddCore sub w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hlo : ∀ (r : Reg64s) (v : BitVec (kw w).bits), RegsKeep ⟨r, s.zmms, s.status, s.df, s.fsBase, s.gsBase, s.dmem⟩
      ⟨r.set (.low .rax (kw w)) v, s.zmms, s.status, s.df, s.fsBase, s.gsBase, s.dmem⟩ [.rax] := by
    intro r v x hx
    exact get64_set_low_other _ _ _ (fun e => hx (by simp [e]))
  cases sub with
  | false =>
    refine SeqWpA.one (wpA_xaddM (bs := bs) hS.head (eaddr_atReg0 _ _ _) hr hW hav fun fl => ⟨⟨rfl, ?_⟩, trivial⟩)
    refine hQ _ (fun x hx => get64_set_low_other _ _ _ (fun e => hx (by simp [e]))) rfl ?_ ?_
    · simp only [MachineData.setReg, get_low]; rfl
    · exact get64_set_low_trunc _ _ _ _
  | true =>
    refine SeqWpA.cons (wpA_negR hS.head fun fl => ⟨⟨rfl, ?_⟩, trivial⟩)
    have hc : ∀ v : BitVec (kw w).bits, (s.regs.set (.low .rax (kw w)) v).get64 .rcx = s.regs.get64 .rcx :=
      fun v => get64_set_low_other _ _ _ (by decide)
    refine SeqWpA.one (wpA_xaddM (bs := bs) hS.tail.head (eaddr_atReg0 _ _ _)
      (by simp only [MachineData.setReg, atomAt]; rw [hc]; exact hr)
      (by simp only [MachineData.setReg, atomAt]; rw [hc]; exact hW)
      (by simp only [MachineData.setReg, atomAt]; rw [hc]; exact hav) fun fl' => ⟨⟨rfl, ?_⟩, trivial⟩)
    refine hQ _ (fun x hx => ?_) rfl ?_ ?_
    · simp only [MachineData.setReg]
      rw [get64_set_low_other _ _ _ (fun e => hx (by simp [e])), get64_set_low_other _ _ _ (fun e => hx (by simp [e]))]
    · simp only [MachineData.setReg, atomAt, get64_set_low_trunc, get_low, if_true]
      rw [hc]
    · simp only [MachineData.setReg]; exact get64_set_low_trunc _ _ _ _

/-- `lock op [rcx], rax` at width `w`. -/
theorem seq_rmwProg {op : Mx.LockOp} {w : Bits} {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (X86Asm.Atomic.rmwProg (kw w) (atomOp op) atomAt .rax)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (hQ : ∀ fl : StatusFlags, Q { s with status := fl, dmem := (Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes
      (op.eval (leVal (kw w) bs) ((s.regs.get64 .rax).truncate (kw w).bits)).toInt) }) :
    SeqWpA I F Av Q pc (sized (X86Asm.Atomic.rmwProg (kw w) (atomOp op) atomAt .rax)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  exact SeqWpA.one (wpA_lockM op hS.head (eaddr_atReg0 _ _ _) hr hW hav fun fl => ⟨⟨rfl, hQ fl⟩, trivial⟩)

/-- `mfence`. -/
theorem seq_fenceProg (hS : Spans I pc (sized (X86Asm.Atomic.fenceProg .seqCst))) (hQ : Q s) :
    SeqWpA I F Av Q pc (sized (X86Asm.Atomic.fenceProg .seqCst)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  exact SeqWpA.one (wpA_mfence hS.head ⟨⟨rfl, hQ⟩, trivial⟩)

end Seqs

end VerifiedCC.Proof.Emit

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

/-! ### Whole instructions -/

theorem HomeWritable.of_store {c : FCtx} {s d : MachineData} {v : Mx.VReg} {A : BitVec 64} {n : Nat} {x : Int}
    (hrsp : d.regs.get64 .rsp = s.regs.get64 .rsp) (hdm : d.dmem = Mem.storeInt s.dmem A n x)
    (hA : A.toNat + n ≤ 2 ^ 64) (h : HomeWritable c I s v) : HomeWritable c I d v := by
  intro k hk
  have hA' : A = BitVec.ofNat 64 A.toNat := by simp
  rw [hrsp, hdm, hA']
  exact ⟨readBytes_storeInt_isSome hA (h k hk).1, (h k hk).2⟩

section Instrs
variable {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}

/-- After a read-modify-write with a result: an intermediate state
`m` with only scratch registers changed and the object's bytes written,
then the store of the result to `dst`'s home. -/
def RmwPost (c : FCtx) (s e : MachineData) (A : BitVec 64) (n : Nat) (v : Int) (dst : Mx.VReg) (X : BitVec 64) :
    Prop :=
  ∃ m, RegsKeep s m scratchRegs ∧ m.df = s.df ∧ m.dmem = Mem.storeInt s.dmem A n v ∧ StoredHome c m e dst X

/-- The source into `rax` and the address into `rcx`: the start of every
atomic read-modify-write and store. -/
theorem seq_srcAddr {src : Mx.VReg} {a : Mx.Addr} {A x : BitVec 64}
    (hS : Spans I pc (sized (c.ldV .rax src ++ c.addr a)))
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A) (ho : AddrOut c a [.rax, .rcx, .rdx])
    (hxv : HomeAv c.toFCtx Av s src) (haa : AddrAv c Av s a)
    (hQ : ∀ m, RegEffect s m [.rax, .rcx, .rdx] → m.regs.get64 .rax = x → m.regs.get64 .rcx = A → Q m) :
    SeqWpA I F Av Q pc (sized (c.ldV .rax src ++ c.addr a)) s :=
  seq_thenA (P := fun m => RegEffect s m [.rax] ∧ m.regs.get64 .rax = x) hS
    (fun hS1 hk => seq_ldV'A hS1 (by decide) hx hxv fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun d ⟨h1, h2⟩ hS2 => seq_addr hS2 (ha.keep (h1.widen (by simp)) ho) (IndexOut.mono ho.2 (by simp))
      (haa.keep h1 (by simp)) fun e he heA =>
        hQ e (RegEffect.comp h1 he (by simp) (by simp)) (by rw [he.regs .rax (by simp), h2]) heA

/-- **A read-modify-write with a result** (`axchg`, `axadd`): the source
and address, a `core` on `[rcx]` that writes `V x` there and leaves the
old value's low bits in `rax`, then the zero-extended old value to
`dst`'s home. -/
theorem seq_rmwDst {w : Bits} {dst src : Mx.VReg} {a : Mx.Addr} {core : Code} {A x : BitVec 64}
    {bs : List (BitVec 8)} {V : Int}
    (hS : Spans I pc (sized (c.ldV .rax src ++ c.addr a ++ core ++ zext w .rax ++ c.stV dst .rax)))
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A) (ho : AddrOut c a [.rax, .rcx, .rdx])
    (hA : A.toNat + (kw w).bytes ≤ 2 ^ 64) (hd : HomeWritable c.toFCtx I s dst)
    (hxv : HomeAv c.toFCtx Av s src) (haa : AddrAv c Av s a) (hdv : HomeAv c.toFCtx Av s dst)
    (hcore : ∀ {Q' : MachineData → Prop} {pc' : Int64} (m : MachineData), Spans I pc' (sized core) →
      RegEffect s m [.rax, .rcx, .rdx] → m.regs.get64 .rax = x → m.regs.get64 .rcx = A →
      (∀ d, RegsKeep m d [.rax] → d.df = m.df → d.dmem = Mem.storeInt s.dmem A (kw w).bytes V →
        (d.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs → Q' d) →
      SeqWpA I F Av Q' pc' (sized core) m)
    (hQ : ∀ e, RmwPost c.toFCtx s e A (kw w).bytes V dst (ldVal w bs) → Q e) :
    SeqWpA I F Av Q pc (sized (c.ldV .rax src ++ c.addr a ++ core ++ zext w .rax ++ c.stV dst .rax)) s := by
  have hsr : Reg64.rsp ∉ scratchRegs := rsp_not_mem (fun _ h => h)
  refine seq_thenA (P := fun d => RegsKeep s d scratchRegs ∧ d.df = s.df ∧
      d.dmem = Mem.storeInt s.dmem A (kw w).bytes V ∧ d.regs.get64 .rax = ldVal w bs) hS ?_ ?_
  · intro Q1 hS1 hk1
    refine seq_thenA (P := fun d => RegsKeep s d scratchRegs ∧ d.df = s.df ∧
        d.dmem = Mem.storeInt s.dmem A (kw w).bytes V ∧ (d.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs)
      hS1 ?_ ?_
    · intro Q2 hS2 hk2
      refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧
          m.regs.get64 .rcx = A) hS2
        (fun hS3 hk3 => seq_srcAddr hS3 hx ha ho hxv haa fun m h1 h2 h3 => hk3 m ⟨h1, h2, h3⟩) ?_
      intro m ⟨hm, hmx, hmA⟩ hS4
      refine hcore m hS4 hm hmx hmA fun d h1 h2 h3 h4 => hk2 d ⟨?_, by rw [h2, hm.df], h3, h4⟩
      exact (hm.regs.mono (mem_scratchRegs_of (by simp))).trans (h1.mono (by simp [scratchRegs]))
    · intro d ⟨h1, h2, h3, h4⟩ hS5
      refine seq_zextA hS5 fun e he hev => hk1 e ⟨h1.trans (he.regs.mono (by simp [scratchRegs])),
        by rw [he.df, h2], by rw [he.dmem, h3], by rw [hev]; exact zext_of_trunc h4⟩
  · intro d ⟨h1, h2, h3, h4⟩ hS6
    refine seq_stVA hS6 (by decide) (HomeWritable.of_store (h1 .rsp hsr) h3 hA hd) (HomeAv.of_rsp (h1 .rsp hsr) hdv)
      fun e he => hQ e ⟨d, h1, h2, h3, h4 ▸ he⟩

theorem storeProg_eq (w : Bits) (o : LeanCFrontend.Ast.MemOrder) :
    X86Asm.Atomic.storeProg (kw w) (atomOrder o) atomAt .rax =
      if (atomOrder o).plainStore then storeAt w else X86Asm.Atomic.exchangeProg (kw w) atomAt .rax := by
  unfold X86Asm.Atomic.storeProg
  split <;> cases w <;> rfl

variable {vs : List Mx.VReg}

/-- **`axchg`**: the old value to `dst`, the source to the object. -/
theorem instr_axchg {w : Bits} {dst src : Mx.VReg} {a : Mx.Addr} {A x : BitVec 64} {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.axchg w dst a src))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.axchg w dst a src).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some bs)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.axchg w dst a src).vregs, HomeAv c.toFCtx Av s v) (hAv : NatAv Av A.toNat (kw w).bytes)
    (hQ : ∀ e, RmwPost c.toFCtx s e A (kw w).bytes ((x.truncate (kw w).bits).toInt) dst (ldVal w bs) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.axchg w dst a src))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  simp only [SCtx.instr] at hS ⊢
  refine seq_rmwDst hS hx ha hao (add_le_of_readBytes (by rw [hr]; rfl)) hd (hav src (by simp [Mx.Instr.vregs]))
    (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) (hav dst (by simp [Mx.Instr.vregs])) ?_ hQ
  intro Q' pc' m hS' hm hmx hmA hk
  refine seq_exchangeProg hS' (by rw [hmA, hm.dmem]; exact hr) (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv) ?_
  refine hk _ (fun r hr => get64_set_low_other _ _ _ (fun e => hr (by simp [e]))) rfl ?_
    (get64_set_low_trunc _ _ _ _)
  simp only [MachineData.setReg, hmA, hmx, hm.dmem]

/-- **`axadd`**: the old value to `dst`, the sum (difference) to the
object. -/
theorem instr_axadd {sub : Bool} {w : Bits} {dst src : Mx.VReg} {a : Mx.Addr} {A x : BitVec 64}
    {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.axadd sub w dst a src))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.axadd sub w dst a src).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some bs)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hd : HomeWritable c.toFCtx I s dst)
    (hav : ∀ v ∈ (Mx.Instr.axadd sub w dst a src).vregs, HomeAv c.toFCtx Av s v)
    (hAv : NatAv Av A.toNat (kw w).bytes)
    (hQ : ∀ e, RmwPost c.toFCtx s e A (kw w).bytes
      (((if sub then - x.truncate (kw w).bits else x.truncate (kw w).bits) + leVal (kw w) bs).toInt)
      dst (ldVal w bs) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.axadd sub w dst a src))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  simp only [SCtx.instr] at hS ⊢
  refine seq_rmwDst hS hx ha hao (add_le_of_readBytes (by rw [hr]; rfl)) hd (hav src (by simp [Mx.Instr.vregs]))
    (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) (hav dst (by simp [Mx.Instr.vregs])) ?_ hQ
  intro Q' pc' m hS' hm hmx hmA hk
  refine seq_xaddCore hS' (by rw [hmA, hm.dmem]; exact hr) (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv)
    fun d h1 h2 h3 h4 => hk d h1 h2 ?_ h4
  rw [h3, hmA, hmx, hm.dmem]

/-- **`alock`**: the operation's result to the object; no register but
scratch ones changes. -/
theorem instr_alock {op : Mx.LockOp} {w : Bits} {src : Mx.VReg} {a : Mx.Addr} {A x : BitVec 64}
    {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.alock op w a src))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.alock op w a src).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some bs)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hav : ∀ v ∈ (Mx.Instr.alock op w a src).vregs, HomeAv c.toFCtx Av s v) (hAv : NatAv Av A.toNat (kw w).bytes)
    (hQ : ∀ e, RegsKeep s e scratchRegs → e.df = s.df →
      e.dmem = Mem.storeInt s.dmem A (kw w).bytes (op.eval (leVal (kw w) bs) (x.truncate (kw w).bits)).toInt →
      Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.alock op w a src))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  simp only [SCtx.instr] at hS ⊢
  refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧
      m.regs.get64 .rcx = A) hS
    (fun hS1 hk => seq_srcAddr hS1 hx ha hao (hav src (by simp [Mx.Instr.vregs]))
      (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) fun m h1 h2 h3 => hk m ⟨h1, h2, h3⟩) ?_
  intro m ⟨hm, hmx, hmA⟩ hS2
  refine seq_rmwProg hS2 (by rw [hmA, hm.dmem]; exact hr) (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv)
    fun fl => hQ _ (hm.regs.mono (mem_scratchRegs_of (by simp))) hm.df ?_
  simp only [hmA, hmx, hm.dmem]

/-- **`astore`**: the source to the object, at every order. -/
theorem instr_astore {w : Bits} {o : LeanCFrontend.Ast.MemOrder} {src : Mx.VReg} {a : Mx.Addr} {A x : BitVec 64}
    {bs : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.astore w o a src))))
    (hsafe : HomesSafe c.a vs) (hvs : ∀ v ∈ (Mx.Instr.astore w o a src).vregs, v ∈ vs)
    (hx : HomeVal c.toFCtx s src x) (ha : AddrVal c I s a A)
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some bs)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hav : ∀ v ∈ (Mx.Instr.astore w o a src).vregs, HomeAv c.toFCtx Av s v) (hAv : NatAv Av A.toNat (kw w).bytes)
    (hQ : ∀ e, RegsKeep s e scratchRegs → e.df = s.df →
      e.dmem = Mem.storeInt s.dmem A (kw w).bytes (x.truncate (kw w).bits).toInt → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.astore w o a src))) s := by
  have hao : AddrOut c a [.rax, .rcx, .rdx] :=
    hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  simp only [SCtx.instr] at hS ⊢
  refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧
      m.regs.get64 .rcx = A) hS
    (fun hS1 hk => seq_srcAddr hS1 hx ha hao (hav src (by simp [Mx.Instr.vregs]))
      (addrAv_of fun v hv => hav v (by simp [Mx.Instr.vregs, hv])) fun m h1 h2 h3 => hk m ⟨h1, h2, h3⟩) ?_
  intro m ⟨hm, hmx, hmA⟩ hS2
  rw [storeProg_eq] at hS2 ⊢
  by_cases hpl : (atomOrder o).plainStore = true
  · rw [if_pos hpl] at hS2 ⊢
    exact seq_storeAt hS2 (by rw [hmA, hm.dmem]; exact hr) (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv)
      (hQ _ (hm.regs.mono (mem_scratchRegs_of (by simp))) hm.df (by simp only [hmA, hmx, hm.dmem]))
  · rw [if_neg hpl] at hS2 ⊢
    refine seq_exchangeProg hS2 (by rw [hmA, hm.dmem]; exact hr) (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv)
      (hQ _ (fun r hr => ?_) hm.df (by simp only [MachineData.setReg, hmA, hmx, hm.dmem]))
    simp only [MachineData.setReg]
    rw [get64_set_low_other _ _ _ (fun e => hr (by simp [e, scratchRegs]))]
    exact hm.regs r (fun h => hr (mem_scratchRegs_of (by simp) r h))

/-- **`afence`**: nothing. -/
theorem instr_afence (hS : Spans I pc (sized (c.instr .afence))) (hQ : Q s) :
    SeqWpA I F Av Q pc (sized (c.instr .afence)) s :=
  seq_fenceProg hS hQ

end Instrs

end VerifiedCC.Proof.Emit
