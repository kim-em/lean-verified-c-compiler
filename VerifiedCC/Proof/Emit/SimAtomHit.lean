/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimMem
import VerifiedCC.Proof.Emit.SimEntry
import VerifiedCC.Proof.Emit.SimLoop

/-!
# Emission proof: an atomic access that hits a volatile byte

docs/design/ATOMICS.md, PR A5-1c-iii-b. An `Mx` atomic access (`aload`,
`astore`, `axchg`, `axadd`, `alock`) whose bytes touch a volatile byte
(`Mx.atomHit`) makes the volatile event when its access succeeds
(`Mx.aexec`, `Mx.Step.atomVol`), or goes wrong silently
(`Mx.Step.atomVolWrong`). Its code is the one `SimMem.lean` proves for
the ordinary access; here the access instruction's step is the one step
that matches a source event, through `Abi.AccsMatch` (the code before
it, whose accesses avoid the volatile ranges, matches none):

* a load (`mov`'s sequence, `loadAt`) or a plain store (`storeAt`): one
  read (write) of the span, the event `vol false` (`vol true`), through
  `AccsMatch.vol`, as a volatile access's (`simAt_vload`, `simAt_vstore`);
* a store by `xchg` (an `astore` of any order but relaxed and release;
  of the orders C allows a store, `seq_cst`): the read and
  the write of the span by one `xchg`, the event `vol true`, through
  `AccsMatch.xchg`;
* an exchange (`xchg`), a fetch-add (`lock xadd`) or a locked
  operation (`lock op`): the read and the write of the span by the one
  instruction, the event `volRMW old new`, through `AccsMatch.rmw`.

The code after an access with a result (`aload`, `axchg`, `axadd`: the
zero extension of `rax` and its store into the destination's home) is a
continuation (`ContAt`, through `ContAcc`), as after a volatile load's
access.

* `outA_*_inv`, `TwoAcc`, `outA_xchgM`, `outA_xaddM`, `outA_lockM`,
  `lift_rw`: the accesses of one locked instruction, and their bytes;
* `xchgAt_of`: the label's `xchg` tag at an instruction;
* `simAt_aload_hit`, `simAt_astore_hit`, `simAt_axchg_hit`,
  `simAt_axadd_hit`, `simAt_alock_hit`; with the ordinary cases,
  `simAt_instr_bodyM`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
open VerifiedCC.Target.Abi (Access liftAccesses)

/-! ## The accesses of one locked instruction -/

section Out
variable {P : Perms}

theorem outA_exec_inv {span : Std.Rco Int64} {ok : Unit → Effects} {o : Outcome MachineData}
    {accs : List DataAccess} (h : OutA P (.require_exec_access span ok) o accs) {s' : MachineState}
    (ho : o = .next s') : OutA P (ok ()) o accs := by
  cases h with
  | execOk _ h => exact h
  | execBad _ => cases ho

theorem outA_done_inv {x : MachineState} {o : Outcome MachineData} {accs : List DataAccess}
    (h : OutA P (.done x) o accs) : accs = [] := by
  cases h; rfl

/-- A load that does not wrap and reads mapped bytes, on reaching a
successor: its read, then its continuation's accesses. -/
theorem outA_load_inv {s : MachineData} {A : BitVec 64} {w : Width} {ret : w.type → MachineData → Effects}
    {o : Outcome MachineData} {accs : List DataAccess} {i : Int} (hA : A.toNat + w.bytes ≤ 2 ^ 64)
    (hl : Mem.loadInt s.dmem A w.bytes = some i) (h : OutA P (s.load A w ret) o accs) {s' : MachineState}
    (ho : o = .next s') :
    ∃ span rest, accs = .read span :: rest ∧ span.lower.val = A.toNat ∧ span.upper.val = A.toNat + w.bytes ∧
      OutA P (ret (.ofInt _ i) s) o rest := by
  unfold MachineData.load at h
  rw [require_access_eq _ _ _ (by rw [uint64_ofNat_bytes]; exact hA)] at h
  cases h with
  | readBad _ => cases ho
  | readOk _ h =>
    simp only [hl] at h
    exact ⟨_, _, rfl, rfl, congrArg (A.toNat + ·) (uint64_ofNat_bytes w), h⟩

/-- A store that does not wrap and writes mapped bytes, on reaching a
successor: its write, then its continuation's accesses. -/
theorem outA_store_inv {s : MachineData} {A : BitVec 64} {w : Width} {v : w.type} {ret : MachineData → Effects}
    {o : Outcome MachineData} {accs : List DataAccess} {i : Int} (hA : A.toNat + w.bytes ≤ 2 ^ 64)
    (hl : Mem.loadInt s.dmem A w.bytes = some i) (h : OutA P (s.store A v ret) o accs) {s' : MachineState}
    (ho : o = .next s') :
    ∃ span rest, accs = .write span :: rest ∧ span.lower.val = A.toNat ∧ span.upper.val = A.toNat + w.bytes ∧
      OutA P (ret { s with dmem := Mem.storeInt s.dmem A w.bytes v.toInt }) o rest := by
  unfold MachineData.store at h
  rw [require_access_eq _ _ _ (by rw [uint64_ofNat_bytes]; exact hA)] at h
  cases h with
  | writeBad _ => cases ho
  | writeOk _ h =>
    simp only [hl] at h
    exact ⟨_, _, rfl, rfl, congrArg (A.toNat + ·) (uint64_ofNat_bytes w), h⟩

/-- The read and then the write of the span `[lo, hi)`, the step's only
accesses. -/
def TwoAcc (lo hi : Nat) (accs : List DataAccess) : Prop :=
  ∃ s₁ s₂ : Std.Rco Kraken.AddressBound, accs = [.read s₁, .write s₂] ∧ s₁.lower.val = lo ∧ s₁.upper.val = hi ∧
    s₂.lower.val = lo ∧ s₂.upper.val = hi

end Out

/-- The read and the write of `[lo, lo + n)`, the step's only accesses:
the read sees the bytes before the step, the write stores those after
it. -/
theorem lift_rw (m m' : DataMem) {lo n : Nat} {accs : List DataAccess} (h : TwoAcc lo (lo + n) accs) :
    liftAccesses m (some m') accs = [.read lo n ((List.range n).mapM fun i => byte m (lo + i)),
      .write lo n ((List.range n).mapM fun i => byte m' (lo + i))] := by
  obtain ⟨s₁, s₂, rfl, h1, h2, h3, h4⟩ := h
  simp only [liftAccesses, Abi.liftFrom, Abi.liftAccess, DataAccess.span, h1, h2, h3, h4,
    Nat.add_sub_cancel_left, List.cons.injEq, Abi.Access.read.injEq, Abi.Access.write.injEq, true_and, and_true,
    List.nil_append]
  constructor
  · apply mapM_congr'
    intro i hi
    simp [Abi.accByte, Abi.writesAt]
  · apply mapM_congr'
    intro i hi
    simp only [List.mem_range] at hi
    have e1 : (↑s₂.lower : Nat) ≤ lo + i := by omega
    have e2 : lo + i < (↑s₂.upper : Nat) := by omega
    simp [Abi.accByte, Abi.writesAt, List.filter_cons, e1, e2]

section Instr
variable {P : Perms} {L : Kraken.Labels} {SR : SymbolResolver} {p : Std.Rco Int64} {q : Int64}
  {jmp : Int64 → MachineData → Effects}

/-- **The accesses of `xchg [a], R`**, run to a successor: the read and
the write of its `w` bytes at `A`, when they do not wrap and are mapped. -/
theorem outA_xchgM {w : Width} {lock : Bool} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {s : MachineData}
    {o : Outcome MachineData} {accs : List DataAccess} {i : Int}
    (ha : eaddr s a p = A) (hA : A.toNat + w.bytes ≤ 2 ^ 64) (hl : Mem.loadInt s.dmem A w.bytes = some i)
    (h : OutA P (Directive.interp (.instr (.regular .W64 w (.xchg (.mem a) (.low R w)) lock)) s p
      (fun d' => .done ⟨d', q⟩) jmp) o accs) {s' : MachineState} (ho : o = .next s') :
    TwoAcc A.toNat (A.toNat + w.bytes) accs := by
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set] at h
  have h1 := outA_exec_inv h ho
  rw [ha'] at h1
  obtain ⟨s₁, r₁, rfl, e1, e2, h2⟩ := outA_load_inv hA hl h1 ho
  rw [ha'] at h2
  obtain ⟨s₂, r₂, rfl, e3, e4, h3⟩ := outA_store_inv hA hl h2 ho
  rw [outA_done_inv h3]
  exact ⟨s₁, s₂, rfl, e1, e2, e3, e4⟩

/-- **The accesses of `xadd [a], R`**, as `outA_xchgM`'s. -/
theorem outA_xaddM {w : Width} {lock : Bool} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {s : MachineData}
    {o : Outcome MachineData} {accs : List DataAccess} {i : Int}
    (ha : eaddr s a p = A) (hA : A.toNat + w.bytes ≤ 2 ^ 64) (hl : Mem.loadInt s.dmem A w.bytes = some i)
    (h : OutA P (Directive.interp (.instr (.regular .W64 w (.xadd (.mem a) (.low R w)) lock)) s p
      (fun d' => .done ⟨d', q⟩) jmp) o accs) {s' : MachineState} (ho : o = .next s') :
    TwoAcc A.toNat (A.toNat + w.bytes) accs := by
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  have ha2 : ∀ fl : StatusFlags, @MachineData.linear ⟨.W64⟩ { s with status := fl } a.seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := fun _ => ha
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set] at h
  have h1 := outA_exec_inv h ho
  rw [ha'] at h1
  obtain ⟨s₁, r₁, rfl, e1, e2, h2⟩ := outA_load_inv hA hl h1 ho
  rw [ha2] at h2
  obtain ⟨s₂, r₂, rfl, e3, e4, h3⟩ := outA_store_inv hA (by exact hl) h2 ho
  rw [outA_done_inv h3]
  exact ⟨s₁, s₂, rfl, e1, e2, e3, e4⟩

theorem outA_undef_inv {α : Type} [Kraken.NondetSupportingType α] {ret : α → Effects}
    {o : Outcome MachineData} {accs : List DataAccess} (h : OutA P (.undefined ret) o accs) :
    ∃ x, OutA P (ret x) o accs := by
  cases h with
  | undefined _ x h => exact ⟨x, h⟩

/-- **The accesses of `lock op [a], R`**, as `outA_xchgM`'s. -/
theorem outA_lockM {w : Width} {lock : Bool} (op : Mx.LockOp) {R : Reg64} {a : AddrExpr} {A : BitVec 64}
    {s : MachineData} {o : Outcome MachineData} {accs : List DataAccess} {i : Int}
    (ha : eaddr s a p = A) (hA : A.toNat + w.bytes ≤ 2 ^ 64) (hl : Mem.loadInt s.dmem A w.bytes = some i)
    (h : OutA P (Directive.interp (.instr (.regular .W64 w
      (X86Asm.Atomic.aluOp w (atomOp op) (.mem a) (.regOrMem (.reg (.low R w)))) lock)) s p
      (fun d' => .done ⟨d', q⟩) jmp) o accs) {s' : MachineState} (ho : o = .next s') :
    TwoAcc A.toNat (A.toNat + w.bytes) accs := by
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  have ha2 : ∀ fl : StatusFlags, @MachineData.linear ⟨.W64⟩ { s with status := fl } a.seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := fun _ => ha
  cases op <;>
  simp only [X86Asm.Atomic.aluOp, atomOp, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set] at h <;>
  have h1 := outA_exec_inv h ho <;> rw [ha'] at h1 <;>
  obtain ⟨s₁, r₁, rfl, e1, e2, h2⟩ := outA_load_inv hA hl h1 ho
  case add | sub =>
    rw [ha2] at h2
    obtain ⟨s₂, r₂, rfl, e3, e4, h3⟩ := outA_store_inv hA (by exact hl) h2 ho
    rw [outA_done_inv h3]
    exact ⟨s₁, s₂, rfl, e1, e2, e3, e4⟩
  all_goals
    obtain ⟨af, h2⟩ := outA_undef_inv h2
    rw [ha2] at h2
    obtain ⟨s₂, r₂, rfl, e3, e4, h3⟩ := outA_store_inv hA (by exact hl) h2 ho
    rw [outA_done_inv h3]
    exact ⟨s₁, s₂, rfl, e1, e2, e3, e4⟩

end Instr

/-! ## The source's step on a hit -/

/-- What an atomic access that writes does on a hit (`Mx.aexec`), as
`AtomStep`: it goes wrong, or the `w` bytes at `x`'s address are
accessible and read as `bs` (for a store, only a witness that they are
mapped), it writes the bytes of `V bs` there, makes the event `ev p bs`
and leaves the registers `ρf bs`. -/
def AtomVStep (P : List Mx.Unit) (FL : Bridge.FlatLayout) (a : Mx.Act) (m : Mx.FMem) (i : Mx.Instr) (w : Bits)
    (x : Mx.Addr) (V : List (BitVec 8) → BitVec 64) (ev : Nat → List (BitVec 8) → C.Event)
    (ρf : List (BitVec 8) → Mx.Regs) : Prop :=
  ∀ R, Mx.aexec P FL R a m i = .wrong ∨ ∃ p bs m', Mx.addrOf FL a x = some p ∧
    (∀ i < w.bytes, R (p + i) = false) ∧ Bridge.Flat.readBytes m p w.bytes = some bs ∧
    Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (V bs)) = .ok m' ∧
    Mx.aexec P FL R a m i = .ok (ev p bs, ρf bs, m')

/-- The hit steps of the three read-modify-writes share one shape. -/
theorem atomVStep_of {P : List Mx.Unit} {FL : Bridge.FlatLayout} {a : Mx.Act} {m : Mx.FMem} {i : Mx.Instr}
    {w : Bits} {x : Mx.Addr} {V : List (BitVec 8) → BitVec 64} {ev : Nat → List (BitVec 8) → C.Event}
    {ρf : List (BitVec 8) → Mx.Regs}
    (he : ∀ R, Mx.aexec P FL R a m i = (do
      let p ← Mx.Res.ofOption (Mx.addrOf FL a x)
      let bs ← Mx.loadBytes R m p w.bytes
      let m' ← Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (V bs))
      pure (ev p bs, ρf bs, m'))) :
    AtomVStep P FL a m i w x V ev ρf := by
  intro R
  rw [he R]
  cases hp : Mx.addrOf FL a x with
  | none => left; simp [bind, Mx.Res.ofOption]
  | some p =>
    cases hl : Mx.loadBytes R m p w.bytes with
    | wrong => left; simp [bind, Mx.Res.ofOption, hl]
    | stuck => exact absurd hl (loadBytes_ne_stuck _ _ _ _)
    | ok bs =>
      cases hs : Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (V bs)) with
      | wrong => left; simp [bind, Mx.Res.ofOption, hl, hs]
      | stuck => exact absurd hs (storeBytes_ne_stuck _ _ _ _ _)
      | ok m' =>
        right
        obtain ⟨h1, h2⟩ := loadBytes_ok hl
        exact ⟨p, bs, m', rfl, h1, h2, hs, by simp [bind, Mx.Res.ofOption, hl, hs, pure]⟩

/-- `astore`'s hit step has `AtomVStep`'s shape: the bytes it writes are
readable. -/
theorem atomVStep_astore (P : List Mx.Unit) (FL : Bridge.FlatLayout) (a : Mx.Act) (m : Mx.FMem) (w : Bits)
    (o : LeanCFrontend.Ast.MemOrder) (x : Mx.Addr) (src : Mx.VReg) :
    AtomVStep P FL a m (.astore w o x src) w x (fun _ => a.regs src)
      (fun p _ => .vol true p (.mk w.n (Mx.low w (a.regs src)))) (fun _ => a.regs) := by
  intro R
  show (do
      let p ← Mx.Res.ofOption (Mx.addrOf FL a x)
      let m' ← Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (a.regs src))
      pure (C.Event.vol true p (.mk w.n (Mx.low w (a.regs src))), a.regs, m')) = _ ∨ _
  cases hp : Mx.addrOf FL a x with
  | none => left; simp [bind, Mx.Res.ofOption]
  | some p =>
    cases hs : Mx.storeBytes R (fun y => !Mx.writable P FL a.heap y) m p (Mx.bytesOf w (a.regs src)) with
    | wrong => left; simp [bind, Mx.Res.ofOption, hs]
    | stuck => exact absurd hs (storeBytes_ne_stuck _ _ _ _ _)
    | ok m' =>
      right
      obtain ⟨hR, hmap, -⟩ := storeBytes_ok hs
      rw [bytesOf_length] at hR hmap
      obtain ⟨bs, hbs⟩ : ∃ bs, Bridge.Flat.readBytes m p w.bytes = some bs := by
        cases hr : Bridge.Flat.readBytes m p w.bytes with
        | some bs => exact ⟨bs, rfl⟩
        | none =>
          obtain ⟨i, hi, hn⟩ := mapM_range_none _ hr
          have := hmap i hi; rw [hn] at this; cases this
      exact ⟨p, bs, m', rfl, fun i hi => (hR i hi).1, hbs, hs, by
        simp [Mx.aexec, hp, bind, Mx.Res.ofOption, hs, pure]⟩

/-- The bytes of a value of `w`'s width. -/
theorem valBytes_n (w : Bits) (v : BitVec w.n) : Abi.valBytes (.mk w.n v) = Mx.bytesOf w (v.setWidth 64) := by
  rw [← valBytes_low]; simp only [Mx.low]; rw [sw64 v (by cases w <;> decide)]

/-! ## The label's `xchg` tag, and the continuation after an access -/

/-- At an `xchg` with a memory operand, the label's `xchg` tag is set
(`Open.xchgAt`): the directives at its address end with it. -/
theorem xchgAt_of {I : Image} (hov : exeTotal I.exe < 2 ^ 64) {k : Nat} {w : Width} {d : Dst w} {R : Reg w}
    {lock : Bool} (hd : ∃ a, d = .mem a) (h : InstrAt I k (.regular .W64 w (.xchg d R) lock)) :
    Open.xchgAt I (I.exe.addrOf k) = true := by
  obtain ⟨a, rfl⟩ := hd
  obtain ⟨c, hc, hdir, hz, -⟩ := h.at_
  obtain ⟨pre, hpre, -⟩ := dirsAt_addrOf hov hc hz
  simp only [Open.xchgAt, hpre, List.any_append, List.any_cons, List.any_nil, hdir, Bool.or_true, Bool.true_or]

/-- **The continuation after an access with a result** (`ContAcc`): from
the invariant, at the access's continuation address (`contAddr`), with
`rax` holding the result `V` once zero-extended from `w`, `Match` holds
for the source's registers with `dst` set to `V`, in `ContAt`. -/
theorem Inv.toCont {E : ECtx} {d : MachineData} {pc : Int64} {a : Mx.Act} {stk : List Mx.Frame}
    {ctl : List Open.Ctl} {h : Open.Heap} {m : Mx.FMem} (hv : Inv E d a stk ctl h m) {l : IR.Label} {b : Mx.Block}
    {k : Nat} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {w : Bits} {dst : Mx.VReg} {V : BitVec 64}
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hk : b.body[k]? = some i) (hc : ContAcc w dst i) (hpc : pc.toBitVec = contAddr E a l k)
    (hrax : Val.zext w (d.regs.get64 .rax) = V) :
    Match E (.run ⟨d, pc⟩ ctl h) (.run { a with regs := a.regs.set dst V } is term stk m) := by
  refine ⟨hv.heap.regs _, hv.df, hv.mem, l, b, k + 1, hb, by rw [← List.drop_drop, hdrop]; rfl, hterm, ?_,
    .inr (.inr ⟨k, some (w, false, some dst), is, term, rfl,
      .inr ⟨b, hb, by rw [← List.drop_drop, hdrop]; rfl, hterm, w, dst, i, rfl, hk, hc⟩, hpc, hv.rsp, ?_, ?_, ?_⟩)⟩
  · have : (b.body.drop k).length = b.body.length - k := List.length_drop ..
    rw [hdrop] at this; simp at this; omega
  · intro w' r hr
    simp only [Mx.Instr.retReg, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Mx.Regs.set, retVal, Bool.false_eq_true, ite_false, ite_true]
    exact hrax.symm
  · intro v hv' hne
    have hvd : v ≠ dst := fun e => hne (w, dst) rfl e.symm
    have hrv : (a.regs.set dst V) v = a.regs v := by simp [Mx.Regs.set, hvd]
    show HomeIn (fctx E a) d.regs.get64 d.dmem a.sp v ((a.regs.set dst V) v)
    rw [hrv]; exact hv.homes v hv'
  · exact hv.rest.withRegs _

/-! ## A locked operation -/

/-- **`alock` that hits a volatile byte, at a body position**: its
source and address run quietly; its `lock op`, labelled (`.mem`) by its
read and its write of the object, matches the source's `volRMW` event
(`Abi.AccsMatch.rmw`); when the source's `aexec` fails, the source goes
wrong. -/
theorem simAt_alock_hit {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {op : Mx.LockOp} {w : Bits} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .alock op w x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h)
    (hh : Mx.atomHit E.FL a stk (.alock op w x src) = true) :
    SimAt E (.run s ctl h) (.run a (.alock op w x src :: is) term stk m) := by
  rcases (atomVStep_of (P := E.P) (FL := E.FL) (a := a) (m := m) (i := .alock op w x src) (w := w) (x := x)
      (V := fun bs => (op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w (a.regs src))).setWidth 64)
      (ev := fun p bs => .volRMW p (.mk w.n (Mx.low w (Mx.ofBytes bs)))
        (.mk w.n (op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w (a.regs src)))))
      (ρf := fun _ => a.regs) fun _ => rfl) (Mx.accReserved E.FL a stk) with
    hw | ⟨p, bs, m', hp, hRl, hrl, hsb, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.atomVolWrong hh hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hsb
  rw [bytesOf_length] at hRro hmap
  have hlen : bs.length = w.bytes := (mapM_range_some _ _ hrl).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.alock op w x src ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.alock op w x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hxv : HomeVal (ectxOf E a.unit (fidx E a) a.fn).toFCtx s.data src (a.regs src) :=
    homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))
  have hxa : HomeAv (ectxOf E a.unit (fidx E a) a.fn).toFCtx (SpanAvoid E.X.volRanges) s.data src :=
    homeAv_of_body hP hbody hin (hvs src (by simp [Mx.Instr.vregs]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hrd : readBytes (byte s.data.dmem) p w.bytes = some bs := readBytes_agree hmem hRl hrl
  have hk : b.body[k]? = some (.alock op w x src) := getElem?_of_drop hdrop
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hao : AddrOut c x [.rax, .rcx, .rdx] := by
    rw [← hcdef]
    exact hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hcode : c.instrAt l k (.alock op w x src) = (c.ldV .rax src ++ c.addr x) ++
      .instr (.regular .W64 (kw w) (X86Asm.Atomic.aluOp (kw w) (atomOp op) (.mem atomAt.op)
        (.regOrMem (.reg (.low .rax (kw w))))) true) :: [] := rfl
  have hall : AllI (c.ldV .rax src ++ c.addr x) := fun d hd =>
    allI_instr c (.alock op w x src) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h) d (by
        show d ∈ c.instrAt l k (.alock op w x src)
        rw [hcode]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hnext : E.pl.body a.unit (fidx E a) l (k + 1) =
      E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1 := by
    rw [hP.body _ _ _ _ _ _ _ hu hf hb, hP.body _ _ _ _ _ _ _ hu hf hb, instrOff_succ _ _ _ _ _ _ _ hk]
    have : (sctxOf (E.opts a.unit) (E.fns a.unit) (fidx E a) a.fn (E.al a.fn)).instrAt l k (.alock op w x src) =
        c.instrAt l k (.alock op w x src) := by rw [← hcdef]; rfl
    rw [this, hcode]; simp; omega
  refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode)
    (seq_srcAddr (F := fun _ => False) (Q := fun e => RegEffect s.data e [.rax, .rcx, .rdx] ∧
      e.regs.get64 .rax = a.regs src ∧ e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre hxv hA hao hxa hva
      fun e h1 h2 h3 => ⟨h1, h2, h3⟩) ?_
  intro t htpc hexec hnx _ ⟨hm, hmx, hmA⟩
  have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
  have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
    rw [hm.dmem, hrA, kw_bytes]; exact hrd
  have hW' : ∀ y, (t.data.regs.get64 .rcx).toNat ≤ y → y < (t.data.regs.get64 .rcx).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by rw [hmA]; exact hW
  refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1) ∧
      ∃ fl : StatusFlags, t'.data = { t.data with status := fl, dmem := (Mem.storeInt t.data.dmem
        (t.data.regs.get64 .rcx) (kw w).bytes
        (op.eval (leVal (kw w) bs) ((t.data.regs.get64 .rax).truncate (kw w).bits)).toInt) }, ?_, ?_⟩
  · letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    refine And.left (wpA_lockM (Av := fun _ => True) op hexec (eaddr_atReg0 _ _ _) hr hW'
      (NatAv.true _ _) fun fl => ?_)
    exact ⟨⟨rfl, fl, rfl⟩, trivial⟩
  · intro t' accs ⟨ht'pc, fl, ht'd⟩ ho
    letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    have h2 := outA_lockM op (eaddr_atReg0 _ _ _) (by rw [hrA, kw_bytes]; exact hend) (loadInt_some' hr) ho rfl
    rw [hrA, kw_bytes] at h2
    have hl := lift_rw t.data.dmem t'.data.dmem h2
    have hme : t'.data.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes
        ((((op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w (a.regs src))).setWidth 64).truncate (kw w).bits).toInt) := by
      rw [ht'd, alock_val op w hlen (a.regs src)]; simp only; rw [hm.dmem, hmA, hmx]
    have hke : RegsKeep s.data t'.data scratchRegs := by
      rw [ht'd]; exact hm.regs.mono (by simp [scratchRegs])
    have hdfe : t'.data.df = s.data.df := by rw [ht'd]; exact hm.df
    obtain ⟨hbyte, hv⟩ := store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme
    refine ⟨[_], _, ?_, Plus.step (l := some _) (Mx.Step.atomVol hh hex) (Star.refl _), ?_⟩
    · obtain ⟨s₁, s₂, hacc, -⟩ := h2
      subst hacc
      show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
      rw [hl]
      refine .mem (Abi.AccsMatch.rmw .nil rfl rfl (by cases w <;> rfl) (by cases w <;> rfl) ?_ ?_)
      · show (List.range w.bytes).mapM _ = some (Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)))
        rw [valBytes_ofBytes hlen, hm.dmem]
        exact hrd
      · rw [valBytes_n]
        show (List.range w.bytes).mapM _ = _
        exact mapM_range_of _ _ (bytesOf_length w _) fun i hi => by
          rw [hbyte, ite_eq_left ⟨by omega, by omega⟩, show p + i - p = i by omega]
    · have ht' : t' = ⟨t'.data, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ := by
        cases t'; simp only at ht'pc ⊢; rw [ht'pc, hnext]
      rw [ht']
      exact hv.toMatch hhp hb hdrop hterm

/-! ## A store -/

/-- **`astore` that hits a volatile byte, at a body position**: its
source and address run quietly; its access, a `mov` (an order whose
store is plain: relaxed, release) or an `xchg` (every other order),
labelled
(`.mem`) by its write, or by the `xchg`'s read and write, matches the
source's `vol true` event (`Abi.AccsMatch.vol`, `Abi.AccsMatch.xchg`);
when the source's `aexec` fails, the source goes wrong. -/
theorem simAt_astore_hit {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {o : LeanCFrontend.Ast.MemOrder} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .astore w o x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h)
    (hh : Mx.atomHit E.FL a stk (.astore w o x src) = true) :
    SimAt E (.run s ctl h) (.run a (.astore w o x src :: is) term stk m) := by
  rcases atomVStep_astore E.P E.FL a m w o x src (Mx.accReserved E.FL a stk) with
    hw | ⟨p, bs, m', hp, hRl, hrl, hsb, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.atomVolWrong hh hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hsb
  rw [bytesOf_length] at hRro hmap
  have hlen : bs.length = w.bytes := (mapM_range_some _ _ hrl).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.astore w o x src ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.astore w o x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hxv : HomeVal (ectxOf E a.unit (fidx E a) a.fn).toFCtx s.data src (a.regs src) :=
    homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))
  have hxa : HomeAv (ectxOf E a.unit (fidx E a) a.fn).toFCtx (SpanAvoid E.X.volRanges) s.data src :=
    homeAv_of_body hP hbody hin (hvs src (by simp [Mx.Instr.vregs]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hrd : readBytes (byte s.data.dmem) p w.bytes = some bs := readBytes_agree hmem hRl hrl
  have hk : b.body[k]? = some (.astore w o x src) := getElem?_of_drop hdrop
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hao : AddrOut c x [.rax, .rcx, .rdx] := by
    rw [← hcdef]
    exact hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hcode0 : c.instrAt l k (.astore w o x src) = (c.ldV .rax src ++ c.addr x) ++
      (if (atomOrder o).plainStore then storeAt w else X86Asm.Atomic.exchangeProg (kw w) atomAt .rax) := by
    rw [← storeProg_eq]; rfl
  have hall : AllI (c.ldV .rax src ++ c.addr x) := fun d hd =>
    allI_instr c (.astore w o x src) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h) d (by
        show d ∈ c.instrAt l k (.astore w o x src)
        rw [hcode0]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode0, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hnext : E.pl.body a.unit (fidx E a) l (k + 1) =
      E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1 := by
    rw [hP.body _ _ _ _ _ _ _ hu hf hb, hP.body _ _ _ _ _ _ _ hu hf hb, instrOff_succ _ _ _ _ _ _ _ hk]
    have : (sctxOf (E.opts a.unit) (E.fns a.unit) (fidx E a) a.fn (E.al a.fn)).instrAt l k (.astore w o x src) =
        c.instrAt l k (.astore w o x src) := by rw [← hcdef]; rfl
    rw [this, hcode0, List.length_append]
    split <;> cases w <;> simp [storeAt, X86Asm.Atomic.exchangeProg] <;> omega
  have hpre := seq_srcAddr (F := fun _ => False) (Q := fun e => RegEffect s.data e [.rax, .rcx, .rdx] ∧
      e.regs.get64 .rax = a.regs src ∧ e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre hxv hA hao hxa hva
      fun e h1 h2 h3 => ⟨h1, h2, h3⟩
  have hfin : ∀ (t' : MachineState) (t : MachineData), RegEffect s.data t [.rax, .rcx, .rdx] →
      t.regs.get64 .rcx = BitVec.ofNat 64 p → t.regs.get64 .rax = a.regs src →
      t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1) →
      RegsKeep t t'.data [.rax] → t'.data.df = t.df →
      t'.data.dmem = Mem.storeInt t.dmem (t.regs.get64 .rcx) (kw w).bytes
        ((t.regs.get64 .rax).truncate (kw w).bits).toInt →
      (∀ y, byte t'.data.dmem y = if p ≤ y ∧ y < p + w.bytes then (Mx.bytesOf w (a.regs src))[y - p]?
        else byte s.data.dmem y) ∧
      Match E (.run t' ctl h) (.run { a with regs := a.regs } is term stk
        (fun j => if p ≤ j ∧ j < p + (Mx.bytesOf w (a.regs src)).length then (Mx.bytesOf w (a.regs src))[j - p]?
          else m j)) := by
    intro t' t hm hmA hmx ht'pc hkp hdft hdm
    have hme : t'.data.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes
        (((a.regs src).truncate (kw w).bits).toInt) := by rw [hdm, hm.dmem, hmA, hmx]
    have hke : RegsKeep s.data t'.data scratchRegs := fun r hr => by
      rw [hkp r (fun h' => hr (by simp at h'; simp [h', scratchRegs])),
        hm.regs r (fun h' => hr (mem_scratchRegs_of (by simp) r h'))]
    have hdfe : t'.data.df = s.data.df := by rw [hdft]; exact hm.df
    obtain ⟨hbyte, hv⟩ := store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme
    refine ⟨hbyte, ?_⟩
    have ht' : t' = ⟨t'.data, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ := by
      cases t'; simp only at ht'pc ⊢; rw [ht'pc, hnext]
    rw [ht']
    exact hv.toMatch hhp hb hdrop hterm
  have hvb : ∀ M : DataMem, (∀ y, byte M y = if p ≤ y ∧ y < p + w.bytes then
      (Mx.bytesOf w (a.regs src))[y - p]? else byte s.data.dmem y) →
      (List.range w.bytes).mapM (fun i => byte M (p + i)) = some (Mx.bytesOf w (a.regs src)) := fun M hM =>
    mapM_range_of _ _ (bytesOf_length w _) fun i hi => by
      rw [hM, ite_eq_left ⟨by omega, by omega⟩, show p + i - p = i by omega]
  by_cases hpl : (atomOrder o).plainStore = true
  · -- a plain store: one `mov`
    obtain ⟨i', hi'⟩ : ∃ i', storeAt w = [.instr i'] := by cases w <;> exact ⟨_, rfl⟩
    have hcode : c.instrAt l k (.astore w o x src) = (c.ldV .rax src ++ c.addr x) ++ .instr i' :: [] := by
      rw [hcode0, ite_eq_left hpl, hi']
    refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode) hpre ?_
    intro t htpc hexec hnx _ ⟨hm, hmx, hmA⟩
    have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
    refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1) ∧
        t'.data = { t.data with
          dmem := Mem.storeInt t.data.dmem (t.data.regs.get64 .rcx) (kw w).bytes
            ((t.data.regs.get64 .rax).truncate (kw w).bits).toInt }, ?_, ?_⟩
    · have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
        rw [hm.dmem, hrA, kw_bytes]; exact hrd
      have hW' : ∀ y, (t.data.regs.get64 .rcx).toNat ≤ y → y < (t.data.regs.get64 .rcx).toNat + (kw w).bytes →
          ¬ E.I.base.ReadOnlyAt y := by rw [hmA]; exact hW
      letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
      cases w <;> simp only [storeAt, i64, List.cons.injEq, and_true, Kraken.Directive.instr.injEq] at hi' <;>
        subst hi' <;> exact wp_st hexec (eaddr_atReg0 _ _ _) hr hW' ⟨rfl, rfl⟩
    · intro t' accs ⟨ht'pc, ht'd⟩ ho
      have h1 := outA_storeAt (s := t.data) hi' (by rw [hrA]; exact hend) ho t' rfl
      rw [hrA] at h1
      have hl := lift_write1 t.data.dmem t'.data.dmem h1
      obtain ⟨hbyte, hmatch⟩ := hfin t' t.data hm hmA hmx ht'pc (fun r _ => by rw [ht'd]) (by rw [ht'd])
        (by rw [ht'd])
      refine ⟨[_], _, ?_, Plus.step (l := some _) (Mx.Step.atomVol hh hex) (Star.refl _), hmatch⟩
      obtain ⟨span, hacc, -, -⟩ := h1
      subst hacc
      show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
      rw [hl]
      refine .mem (Abi.AccsMatch.vol .nil rfl (by cases w <;> rfl) ?_)
      rw [valBytes_low]
      exact hvb _ hbyte
  · -- a store of any other order (of C's store orders, `seq_cst`): one `xchg`
    have hcode : c.instrAt l k (.astore w o x src) = (c.ldV .rax src ++ c.addr x) ++
        .instr (.regular .W64 (kw w) (.xchg (.mem atomAt.op) (.low .rax (kw w))) false) :: [] := by
      rw [hcode0, ite_eq_right hpl]; rfl
    refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode) hpre ?_
    intro t htpc hexec hnx hat ⟨hm, hmx, hmA⟩
    have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
    have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
      rw [hm.dmem, hrA, kw_bytes]; exact hrd
    have hW' : ∀ y, (t.data.regs.get64 .rcx).toNat ≤ y → y < (t.data.regs.get64 .rcx).toNat + (kw w).bytes →
        ¬ E.I.base.ReadOnlyAt y := by rw [hmA]; exact hW
    refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1) ∧
        t'.data = MachineData.setReg { t.data with
          dmem := Mem.storeInt t.data.dmem (t.data.regs.get64 .rcx) (kw w).bytes
            ((t.data.regs.get64 .rax).truncate (kw w).bits).toInt } (.low .rax (kw w)) (leVal (kw w) bs), ?_, ?_⟩
    · letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
      refine And.left (wpA_xchgM (Av := fun _ => True) hexec (eaddr_atReg0 _ _ _) hr hW' (NatAv.true _ _) ?_)
      exact ⟨⟨rfl, rfl⟩, trivial⟩
    · intro t' accs ⟨ht'pc, ht'd⟩ ho
      letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
      have h2 := outA_xchgM (eaddr_atReg0 _ _ _) (by rw [hrA, kw_bytes]; exact hend) (loadInt_some' hr) ho rfl
      rw [hrA, kw_bytes] at h2
      have hl := lift_rw t.data.dmem t'.data.dmem h2
      obtain ⟨hbyte, hmatch⟩ := hfin t' t.data hm hmA hmx ht'pc
        (fun r hr => by rw [ht'd]; exact get64_set_low_other _ _ _ (fun e => hr (by simp [e])))
        (by rw [ht'd]; rfl) (by rw [ht'd]; rfl)
      have hx : Open.xchgAt E.I.base t.pc = true := by
        rw [htpc]; exact xchgAt_of hP.good.ov ⟨_, rfl⟩ hat
      refine ⟨[_], _, ?_, Plus.step (l := some _) (Mx.Step.atomVol hh hex) (Star.refl _), hmatch⟩
      obtain ⟨s₁, s₂, hacc, -⟩ := h2
      subst hacc
      show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
      rw [hl]
      rw [hvb _ hbyte]
      refine .mem (Abi.AccsMatch.xchg hx .nil rfl ?_ ?_)
      · cases w <;> rfl
      · exact (valBytes_low _ _).symm

/-! ## An exchange -/

/-- **`axchg` that hits a volatile byte, at a body position**: its
source and address run quietly; its `xchg`, labelled (`.mem`) by its
read and its write of the object, matches the source's `volRMW` event
(`Abi.AccsMatch.rmw`); the code after it, the zero extension of `rax`
and its store into the destination's home, is the continuation
(`ContAt`, through `ContAcc`); when the source's `aexec` fails, the
source goes wrong. -/
theorem simAt_axchg_hit {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {dst : Mx.VReg} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .axchg w dst x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h)
    (hh : Mx.atomHit E.FL a stk (.axchg w dst x src) = true) :
    SimAt E (.run s ctl h) (.run a (.axchg w dst x src :: is) term stk m) := by
  rcases (atomVStep_of (P := E.P) (FL := E.FL) (a := a) (m := m) (i := .axchg w dst x src) (w := w) (x := x)
      (V := fun _ => a.regs src)
      (ev := fun p bs => .volRMW p (.mk w.n (Mx.low w (Mx.ofBytes bs))) (.mk w.n (Mx.low w (a.regs src))))
      (ρf := fun bs => a.regs.setW w dst (Mx.low w (Mx.ofBytes bs))) fun _ => rfl) (Mx.accReserved E.FL a stk) with
    hw | ⟨p, bs, m', hp, hRl, hrl, hsb, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.atomVolWrong hh hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hsb
  rw [bytesOf_length] at hRro hmap
  have hlen : bs.length = w.bytes := (mapM_range_some _ _ hrl).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.axchg w dst x src ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.axchg w dst x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hxv : HomeVal (ectxOf E a.unit (fidx E a) a.fn).toFCtx s.data src (a.regs src) :=
    homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))
  have hxa : HomeAv (ectxOf E a.unit (fidx E a) a.fn).toFCtx (SpanAvoid E.X.volRanges) s.data src :=
    homeAv_of_body hP hbody hin (hvs src (by simp [Mx.Instr.vregs]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hrd : readBytes (byte s.data.dmem) p w.bytes = some bs := readBytes_agree hmem hRl hrl
  have hk : b.body[k]? = some (.axchg w dst x src) := getElem?_of_drop hdrop
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hao : AddrOut c x [.rax, .rcx, .rdx] := by
    rw [← hcdef]
    exact hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hcode : c.instrAt l k (.axchg w dst x src) = (c.ldV .rax src ++ c.addr x) ++
      .instr (.regular .W64 (kw w) (.xchg (.mem atomAt.op) (.low .rax (kw w))) false) ::
        callRet c.toFCtx false (some (w, dst)) := by
    rw [instrAt_axchg]; simp only [callPre, List.append_assoc]; rfl
  have hall : AllI (c.ldV .rax src ++ c.addr x) := fun d hd =>
    allI_instr c (.axchg w dst x src) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h) d (by
        show d ∈ c.instrAt l k (.axchg w dst x src)
        rw [hcode]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hcont : E.pl.cont a.unit (fidx E a) l k =
      E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1 := by
    rw [hP.cont _ _ _ _ _ _ _ _ hu hf hb hk, hcdef]
    simp only [callPre, X86Asm.Atomic.exchangeProg, List.length_append, List.length_cons, List.length_nil]; omega
  refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode)
    (seq_srcAddr (F := fun _ => False) (Q := fun e => RegEffect s.data e [.rax, .rcx, .rdx] ∧
      e.regs.get64 .rax = a.regs src ∧ e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre hxv hA hao hxa hva
      fun e h1 h2 h3 => ⟨h1, h2, h3⟩) ?_
  intro t htpc hexec hnx _ ⟨hm, hmx, hmA⟩
  have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
  have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
    rw [hm.dmem, hrA, kw_bytes]; exact hrd
  have hW' : ∀ y, (t.data.regs.get64 .rcx).toNat ≤ y → y < (t.data.regs.get64 .rcx).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by rw [hmA]; exact hW
  refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x).length + 1) ∧
      t'.data = MachineData.setReg { t.data with
        dmem := Mem.storeInt t.data.dmem (t.data.regs.get64 .rcx) (kw w).bytes
          ((t.data.regs.get64 .rax).truncate (kw w).bits).toInt } (.low .rax (kw w)) (leVal (kw w) bs), ?_, ?_⟩
  · letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    refine And.left (wpA_xchgM (Av := fun _ => True) hexec (eaddr_atReg0 _ _ _) hr hW' (NatAv.true _ _) ?_)
    exact ⟨⟨rfl, rfl⟩, trivial⟩
  · intro t' accs ⟨ht'pc, ht'd⟩ ho
    letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    have h2 := outA_xchgM (eaddr_atReg0 _ _ _) (by rw [hrA, kw_bytes]; exact hend) (loadInt_some' hr) ho rfl
    rw [hrA, kw_bytes] at h2
    have hl := lift_rw t.data.dmem t'.data.dmem h2
    have hme : t'.data.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes
        (((a.regs src).truncate (kw w).bits).toInt) := by
      rw [ht'd]; simp only [MachineData.setReg]; rw [hm.dmem, hmA, hmx]
    have hke : RegsKeep s.data t'.data scratchRegs := fun r hr => by
      rw [ht'd]; simp only [MachineData.setReg]
      rw [get64_set_low_other _ _ _ (fun e => hr (by simp [e, scratchRegs]))]
      exact hm.regs r (fun h' => hr (mem_scratchRegs_of (by simp) r h'))
    have hdfe : t'.data.df = s.data.df := by rw [ht'd]; exact hm.df
    obtain ⟨hbyte, hv⟩ := store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme
    refine ⟨[_], _, ?_, Plus.step (l := some _) (Mx.Step.atomVol hh hex) (Star.refl _), ?_⟩
    · obtain ⟨s₁, s₂, hacc, -⟩ := h2
      subst hacc
      show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
      rw [hl]
      refine .mem (Abi.AccsMatch.rmw .nil rfl rfl (by cases w <;> rfl) (by cases w <;> rfl) ?_ ?_)
      · show (List.range w.bytes).mapM _ = some (Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)))
        rw [valBytes_ofBytes hlen, hm.dmem]
        exact hrd
      · rw [valBytes_low]
        show (List.range w.bytes).mapM _ = _
        exact mapM_range_of _ _ (bytesOf_length w _) fun i hi => by
          rw [hbyte, ite_eq_left ⟨by omega, by omega⟩, show p + i - p = i by omega]
    · have htr : (t'.data.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs := by
        rw [ht'd]; exact get64_set_low_trunc _ _ _ _
      exact hv.toCont (V := (Mx.low w (Mx.ofBytes bs)).setWidth 64) hb hdrop hterm hk ⟨rfl, rfl⟩
        (by rw [ht'pc, ← hcont]; rfl)
        (by rw [zext_of_trunc htr, low_ofBytes hlen]; exact ldVal_eq w bs hlen)

/-! ## A fetch-add -/

/-- The code of a fetch-add (`xaddCore`) before its `lock xadd`: the
`neg` of a subtraction. -/
def xaddPre (w : Bits) : Bool → Code
  | true => [X86Asm.Atomic.ins (kw w) (.neg (.reg (X86Asm.Atomic.reg (kw w) .rax)))]
  | false => []

/-- **`axadd` that hits a volatile byte, at a body position**: its
source and address (and, for a subtraction, the `neg` of the source)
run quietly; its `lock xadd`, labelled (`.mem`) by its read and its
write of the object, matches the source's `volRMW` event
(`Abi.AccsMatch.rmw`); the code after it is the continuation
(`ContAt`, through `ContAcc`), as after an exchange; when the source's
`aexec` fails, the source goes wrong. -/
theorem simAt_axadd_hit {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {sub : Bool} {w : Bits} {dst : Mx.VReg} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .axadd sub w dst x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h)
    (hh : Mx.atomHit E.FL a stk (.axadd sub w dst x src) = true) :
    SimAt E (.run s ctl h) (.run a (.axadd sub w dst x src :: is) term stk m) := by
  rcases (atomVStep_of (P := E.P) (FL := E.FL) (a := a) (m := m) (i := .axadd sub w dst x src) (w := w) (x := x)
      (V := fun bs => (if sub then Mx.low w (Mx.ofBytes bs) - Mx.low w (a.regs src)
        else Mx.low w (Mx.ofBytes bs) + Mx.low w (a.regs src)).setWidth 64)
      (ev := fun p bs => .volRMW p (.mk w.n (Mx.low w (Mx.ofBytes bs)))
        (.mk w.n (if sub then Mx.low w (Mx.ofBytes bs) - Mx.low w (a.regs src)
          else Mx.low w (Mx.ofBytes bs) + Mx.low w (a.regs src))))
      (ρf := fun bs => a.regs.setW w dst (Mx.low w (Mx.ofBytes bs))) fun _ => rfl) (Mx.accReserved E.FL a stk) with
    hw | ⟨p, bs, m', hp, hRl, hrl, hsb, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.atomVolWrong hh hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hsb
  rw [bytesOf_length] at hRro hmap
  have hlen : bs.length = w.bytes := (mapM_range_some _ _ hrl).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.axadd sub w dst x src ∈ b.body :=
    List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.axadd sub w dst x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hxv : HomeVal (ectxOf E a.unit (fidx E a) a.fn).toFCtx s.data src (a.regs src) :=
    homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))
  have hxa : HomeAv (ectxOf E a.unit (fidx E a) a.fn).toFCtx (SpanAvoid E.X.volRanges) s.data src :=
    homeAv_of_body hP hbody hin (hvs src (by simp [Mx.Instr.vregs]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hrd : readBytes (byte s.data.dmem) p w.bytes = some bs := readBytes_agree hmem hRl hrl
  have hk : b.body[k]? = some (.axadd sub w dst x src) := getElem?_of_drop hdrop
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hao : AddrOut c x [.rax, .rcx, .rdx] := by
    rw [← hcdef]
    exact hsafe.addrOut (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) (by simp [scratchRegs])
  have hcode : c.instrAt l k (.axadd sub w dst x src) = (c.ldV .rax src ++ c.addr x ++ xaddPre w sub) ++
      .instr (.regular .W64 (kw w) (.xadd (.mem atomAt.op) (.low .rax (kw w))) true) ::
        callRet c.toFCtx false (some (w, dst)) := by
    rw [instrAt_axadd]; cases sub <;> simp only [callPre, xaddCore, xaddPre, List.append_assoc] <;> rfl
  have hall : AllI (c.ldV .rax src ++ c.addr x ++ xaddPre w sub) := fun d hd =>
    allI_instr c (.axadd sub w dst x src) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h) d (by
        show d ∈ c.instrAt l k (.axadd sub w dst x src)
        rw [hcode]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hcont : E.pl.cont a.unit (fidx E a) l k =
      E.pl.body a.unit (fidx E a) l k + (c.ldV .rax src ++ c.addr x ++ xaddPre w sub).length + 1 := by
    rw [hP.cont _ _ _ _ _ _ _ _ hu hf hb hk, hcdef]
    cases sub <;> simp only [callPre, xaddCore, xaddPre, X86Asm.Atomic.fetchAddProg, X86Asm.Atomic.fetchSubProg,
      List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega
  -- the code before the `lock xadd`: the source, maybe negated, in `rax`; the address in `rcx`
  have hpre : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges)
      (fun e => RegsKeep s.data e [.rax, .rcx, .rdx] ∧ e.dmem = s.data.dmem ∧ e.df = s.data.df ∧
        (e.regs.get64 .rax).truncate (kw w).bits =
          (if sub then - (a.regs src).truncate (kw w).bits else (a.regs src).truncate (kw w).bits) ∧
        e.regs.get64 .rcx = BitVec.ofNat 64 p)
      (E.addr (E.pl.body a.unit (fidx E a) l k)) (sized (c.ldV .rax src ++ c.addr x ++ xaddPre w sub)) s.data := by
    refine seq_thenA (P := fun e => RegEffect s.data e [.rax, .rcx, .rdx] ∧ e.regs.get64 .rax = a.regs src ∧
        e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre
      (fun hS1 hk => seq_srcAddr hS1 hxv hA hao hxa hva fun e h1 h2 h3 => hk e ⟨h1, h2, h3⟩) ?_
    intro d ⟨h1, h2, h3⟩ hS2
    cases sub with
    | false => exact ⟨h1.regs, h1.dmem, h1.df, by rw [h2]; rfl, h3⟩
    | true =>
      letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
      refine SeqWpA.one (wpA_negR hS2.head fun fl => ⟨⟨rfl, ?_⟩, trivial⟩)
      refine ⟨fun r hr => ?_, h1.dmem, h1.df, ?_, ?_⟩
      · simp only [MachineData.setReg]
        rw [get64_set_low_other _ _ _ (fun e => hr (by simp [e]))]; exact h1.regs r hr
      · simp only [MachineData.setReg, X86Asm.Atomic.reg]
        rw [get64_set_low_trunc, get_low, h2]; rfl
      · simp only [MachineData.setReg, X86Asm.Atomic.reg]
        rw [get64_set_low_other _ _ _ (by decide)]; exact h3
  refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode) hpre ?_
  intro t htpc hexec hnx _ ⟨hm, hmd, hmdf, hmx, hmA⟩
  have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
  have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
    rw [hmd, hrA, kw_bytes]; exact hrd
  have hW' : ∀ y, (t.data.regs.get64 .rcx).toNat ≤ y → y < (t.data.regs.get64 .rcx).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by rw [hmA]; exact hW
  refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k +
      (c.ldV .rax src ++ c.addr x ++ xaddPre w sub).length + 1) ∧
      ∃ fl : StatusFlags, t'.data = MachineData.setReg { t.data with status := fl, dmem := (Mem.storeInt t.data.dmem (t.data.regs.get64 .rcx) (kw w).bytes
          ((t.data.regs.get64 .rax).truncate (kw w).bits + leVal (kw w) bs).toInt) }
        (.low .rax (kw w)) (leVal (kw w) bs), ?_, ?_⟩
  · letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    refine And.left (wpA_xaddM (Av := fun _ => True) hexec (eaddr_atReg0 _ _ _) hr hW' (NatAv.true _ _)
      fun fl => ?_)
    exact ⟨⟨rfl, fl, rfl⟩, trivial⟩
  · intro t' accs ⟨ht'pc, fl, ht'd⟩ ho
    letI := E.I.base.exe.labels; letI := E.I.base.exe.resolver
    have h2 := outA_xaddM (eaddr_atReg0 _ _ _) (by rw [hrA, kw_bytes]; exact hend) (loadInt_some' hr) ho rfl
    rw [hrA, kw_bytes] at h2
    have hl := lift_rw t.data.dmem t'.data.dmem h2
    have hme : t'.data.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes
        ((((if sub then Mx.low w (Mx.ofBytes bs) - Mx.low w (a.regs src)
          else Mx.low w (Mx.ofBytes bs) + Mx.low w (a.regs src)).setWidth 64).truncate (kw w).bits).toInt) := by
      rw [ht'd, axadd_val sub w hlen (a.regs src)]; simp only [MachineData.setReg]; rw [hmd, hmA, hmx]
    have hke : RegsKeep s.data t'.data scratchRegs := fun r hr => by
      rw [ht'd]; simp only [MachineData.setReg]
      rw [get64_set_low_other _ _ _ (fun e => hr (by simp [e, scratchRegs]))]
      exact hm r (fun h' => hr (mem_scratchRegs_of (by simp) r h'))
    have hdfe : t'.data.df = s.data.df := by rw [ht'd]; exact hmdf
    obtain ⟨hbyte, hv⟩ := store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme
    refine ⟨[_], _, ?_, Plus.step (l := some _) (Mx.Step.atomVol hh hex) (Star.refl _), ?_⟩
    · obtain ⟨s₁, s₂, hacc, -⟩ := h2
      subst hacc
      show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
      rw [hl]
      refine .mem (Abi.AccsMatch.rmw .nil rfl rfl (by cases w <;> rfl) (by cases w <;> rfl) ?_ ?_)
      · show (List.range w.bytes).mapM _ = some (Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)))
        rw [valBytes_ofBytes hlen, hmd]
        exact hrd
      · rw [valBytes_n]
        show (List.range w.bytes).mapM _ = _
        exact mapM_range_of _ _ (bytesOf_length w _) fun i hi => by
          rw [hbyte, ite_eq_left ⟨by omega, by omega⟩, show p + i - p = i by omega]
    · have htr : (t'.data.regs.get64 .rax).truncate (kw w).bits = leVal (kw w) bs := by
        rw [ht'd]; exact get64_set_low_trunc _ _ _ _
      exact hv.toCont (V := (Mx.low w (Mx.ofBytes bs)).setWidth 64) hb hdrop hterm hk ⟨rfl, rfl⟩
        (by rw [ht'pc, ← hcont]; rfl)
        (by rw [zext_of_trunc htr, low_ofBytes hlen]; exact ldVal_eq w bs hlen)

/-! ## A load -/

theorem aexec_aload_cases (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R : Nat → Bool) (a : Mx.Act) (m : Mx.FMem)
    (w : Bits) (d : Mx.VReg) (x : Mx.Addr) :
    Mx.aexec P FL R a m (.aload w d x) = .wrong ∨ ∃ p bs, Mx.addrOf FL a x = some p ∧
      Mx.loadBytes R m p w.bytes = .ok bs ∧
      Mx.aexec P FL R a m (.aload w d x) = .ok (.vol false p (.mk w.n (Mx.low w (Mx.ofBytes bs))),
        a.regs.setW w d (Mx.low w (Mx.ofBytes bs)), m) := by
  cases hp : Mx.addrOf FL a x with
  | none => left; simp [Mx.aexec, hp, bind, Mx.Res.ofOption]
  | some p =>
    cases hl : Mx.loadBytes R m p w.bytes with
    | ok bs => right; exact ⟨p, bs, rfl, hl, by simp [Mx.aexec, hp, hl, bind, Mx.Res.ofOption, pure]⟩
    | wrong => left; simp [Mx.aexec, hp, hl, bind, Mx.Res.ofOption]
    | stuck => exact absurd hl (loadBytes_ne_stuck _ _ _ _)

/-- **`aload` that hits a volatile byte, at a body position**: its
address runs quietly; its access, labelled (`.mem`) by its one read,
matches the source's `vol false` event (`Abi.AccsMatch.vol`), as a
volatile load's (`simAt_vload`); the code after it is the continuation
(`ContAt`, through `ContAcc`); when the source's `aexec` fails, the
source goes wrong. -/
theorem simAt_aload_hit {E : ECtx} (hP : Placed E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {w : Bits} {d : Mx.VReg} {x : Mx.Addr} {is : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .aload w d x :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl)
    (hh : Mx.atomHit E.FL a stk (.aload w d x) = true) :
    SimAt E (.run s ctl h) (.run a (.aload w d x :: is) term stk m) := by
  rcases aexec_aload_cases E.P E.FL (Mx.accReserved E.FL a stk) a m w d x with hw | ⟨p, bs, hp, hl, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.atomVolWrong hh hw) (Star.refl _), Or.inl trivial⟩
  obtain ⟨hR, hrb⟩ := loadBytes_ok hl
  have hrd : readBytes (byte s.data.dmem) p w.bytes = some bs := readBytes_agree hmem hR hrb
  have hbl : bs.length = w.bytes := (mapM_range_some _ _ hrd).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.aload w d x ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.aload w d x).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hva : AddrAv (ectxOf E a.unit (fidx E a) a.fn) (SpanAvoid E.X.volRanges) s.data x :=
    addrAv_of fun v hv => homeAv_of_body hP hbody hin (hvs v (by simp [Mx.Instr.vregs, hv]))
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := (mapM_range_some _ _ hrd).2 (w.bytes - 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at this
    have := byte_lt this; omega
  have hk : b.body[k]? = some (.aload w d x) := getElem?_of_drop hdrop
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hix : IndexOut c x.index [.rcx] := by
    rw [← hcdef]
    exact hsafe.indexOut (fun q hq => hvs _ (by
      obtain ⟨bb, ix, dp⟩ := x; cases ix <;> cases hq
      cases bb <;> simp [Mx.Instr.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
  obtain ⟨i', hi'⟩ : ∃ i', loadAt w .rax = [.instr i'] := by cases w <;> exact ⟨_, rfl⟩
  have hcode : c.instrAt l k (.aload w d x) = c.addr x ++ .instr i' :: callRet c.toFCtx false (some (w, d)) := by
    rw [instrAt_aload]; simp only [callPre, hi', List.append_assoc, List.cons_append, List.nil_append]
  have hall : AllI (c.addr x) := fun dd hd =>
    allI_instr c (.aload w d x) (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ _ h => nomatch h) dd (by
        show dd ∈ c.instrAt l k (.aload w d x)
        rw [hcode]; exact List.mem_append_left _ hd)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hcdef, hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, hcode, List.append_assoc,
    sized_append] at hpl hrun
  have hSpre := spans_of_instrs hP.good hpl.append.1 hrun.append.1 (sized_allI hall)
  have hcont : E.pl.cont a.unit (fidx E a) l k = E.pl.body a.unit (fidx E a) l k + (c.addr x).length + 1 := by
    rw [hP.cont _ _ _ _ _ _ _ _ hu hf hb hk, hcdef]
    simp only [callPre, hi', List.length_append, List.length_cons, List.length_nil]; omega
  refine simAt_body_last hP hu hf rfl hb hdrop hbody.1 henv (by rw [hcdef]; exact hcode)
    (seq_addr (F := fun _ => False) (Q := fun e => RegEffect s.data e [.rcx, .rdx] ∧
      e.regs.get64 .rcx = BitVec.ofNat 64 p) hSpre hA hix hva fun e h1 h2 => ⟨h1, h2⟩) ?_
  intro t htpc hexec hnx _ ⟨hm, hmA⟩
  have hrA : (t.data.regs.get64 .rcx).toNat = p := by rw [hmA, hpA]
  have hr : readBytes (byte t.data.dmem) (t.data.regs.get64 .rcx).toNat (kw w).bytes = some bs := by
    rw [hm.dmem, hrA, kw_bytes]; exact hrd
  have hw := seq_loadAt (I := E.I.base) (F := fun _ => False) (pc := t.pc) (R := .rax)
    (Q := fun e => RegEffect t.data e [.rax] ∧ e.regs.get64 .rax = ldVal w bs)
    (by rw [hi']; exact ⟨hnx ▸ hexec, trivial⟩) hr fun e h1 h2 => ⟨h1, h2⟩
  rw [hi'] at hw
  simp only [sized, List.map, SeqWp, Step1, hnx] at hw
  refine ⟨fun t' => t'.pc = E.addr (E.pl.body a.unit (fidx E a) l k + (c.addr x).length + 1) ∧
    RegEffect t.data t'.data [.rax] ∧ t'.data.regs.get64 .rax = ldVal w bs, hw, ?_⟩
  intro t' accs ⟨ht'pc, he, hrax⟩ ho
  have h1 := outA_loadAt (s := t.data) hi' (by rw [hrA]; exact hend) ho t' rfl
  rw [hrA] at h1
  have hl1 := lift_read1 t.data.dmem (some t'.data.dmem) h1
  refine ⟨[_], _, ?_, Plus.step (l := some _) (Mx.Step.atomVol hh hex) (Star.refl _), ?_⟩
  · obtain ⟨span, hacc, -, -⟩ := h1
    subst hacc
    show Abi.EvMatch E.X (.mem _ (Abi.liftAccesses _ _ _)) _
    rw [hl1]
    refine .mem (Abi.AccsMatch.vol .nil rfl (by cases w <;> rfl) ?_)
    show (List.range w.bytes).mapM _ = some (Abi.valBytes (.mk w.n ((Mx.ofBytes bs).setWidth w.n)))
    rw [valBytes_ofBytes hbl, hm.dmem]
    exact hrd
  · -- the continuation
    have hv := (Inv.of_body hhp hdf hmem hbody).regEffect hP.valid
      (RegEffect.comp hm he (by simp [scratchRegs]) (by simp [scratchRegs]))
    exact hv.toCont (V := (Mx.low w (Mx.ofBytes bs)).setWidth 64) hb hdrop hterm hk ⟨rfl, rfl⟩
      (by rw [ht'pc, ← hcont]; rfl) (by rw [hrax, ldVal_eq w bs hbl]; rfl)

/-! ## Every instruction but a call -/

/-- **Every instruction other than a call at a body position**: an
atomic access is its ordinary step's (`SimMem.lean`) unless it hits a
volatile byte (`Mx.atomHit`), then its event's (above). -/
theorem simAt_instr_bodyM {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    (hflt : E.FL.prof.flt = .x86_64)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hc : ∀ f args ret, i ≠ .call f args ret) (hci : ∀ g args ret, i ≠ .callInd g args ret)
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (hHR : HeapRO E.I h) :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  have henv := hbody.2.2.2.envForeign
  cases i with
  | store w x o => exact simAt_store hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | vstore w x o => exact simAt_vstore hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR
  | vload w d x => exact simAt_vload hP hhp hdf hmem hb hdrop hterm hbody henv
  | lea dst x => exact simAt_leaM hP hhp hdf hmem hb hdrop hterm hbody henv
  | div => exact simAt_div hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv
  | call f args ret => exact absurd rfl (hc f args ret)
  | callInd g args ret => exact absurd rfl (hci g args ret)
  | fbin | fneg | fcvt | itof | ftoi | fsetcc | ftest =>
    exact simAt_flt hP hhp hdf hmem hb hdrop hterm hbody hbody.2.2.2.frameOK.frameIn henv trivial hflt
  | dynAlloc | alloca | release =>
    obtain ⟨⟨un, hu, hfm⟩, -⟩ := hbody.2.2.2.frameOK
    have hi : _ ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
    exact absurd (hP.noDyn _ _ hu _ hfm _ (block_mem hb) _ hi).1 (by simp [Mx.Instr.isDyn])
  | aloop =>
    cases hh : Mx.atomHit E.FL a stk _ with
    | false => exact simAt_aloop hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
    | true =>
      -- refused (`Emit.NoDynForms`) until its hit's simulation is proved
      obtain ⟨⟨un, hu, hfm⟩, -⟩ := hbody.2.2.2.frameOK
      have hi : _ ∈ b.body := List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
      exact absurd (hP.noDyn _ _ hu _ hfm _ (block_mem hb) _ hi).2 (by simp [Mx.Instr.isLoop])
  | aload =>
    cases hh : Mx.atomHit E.FL a stk _ with
    | false => exact simAt_straightM hP hhp hdf hmem hb hdrop hterm hbody henv trivial hh
    | true => exact simAt_aload_hit hP hhp hdf hmem hb hdrop hterm hbody henv hh
  | astore =>
    cases hh : Mx.atomHit E.FL a stk _ with
    | false => exact simAt_astore hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
    | true => exact simAt_astore_hit hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
  | axchg =>
    cases hh : Mx.atomHit E.FL a stk _ with
    | false => exact simAt_axchg hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
    | true => exact simAt_axchg_hit hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
  | axadd =>
    cases hh : Mx.atomHit E.FL a stk _ with
    | false => exact simAt_axadd hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
    | true => exact simAt_axadd_hit hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
  | alock =>
    cases hh : Mx.atomHit E.FL a stk _ with
    | false => exact simAt_alock hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
    | true => exact simAt_alock_hit hP hN hSW hhp hdf hmem hb hdrop hterm hbody henv hHR hh
  | afence => exact simAt_afence hP hhp hdf hmem hb hdrop hterm hbody henv
  | _ => exact simAt_straightM hP hhp hdf hmem hb hdrop hterm hbody henv trivial rfl

end VerifiedCC.Proof.Emit
