/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.OpenRun
import VerifiedCC.Proof.Emit.SeqMov

/-!
# Emission proof toolkit: the accesses of one load or store

Volatile part (c): a successful volatile access (`Mx.Instr.vload`,
`vstore`; a failed one goes wrong at the source, silently) is a
`.vol` event of the source, which the target must perform as the one
labelled step of the access's instruction (`loadAt`, `storeAt`: a load
or store through `[rcx]`), matched through `Abi.AccsMatch.vol`. The
ordinary instruction steps of the access sequences and of the code
around them only need their labels quiet (`Quiet`), so `OutA`'s list of
accesses is unused there; here it is the exact list. (Boundary steps, a
call out or a return to the environment, match boundary events.)

* `outA_loadAt`, `outA_storeAt`: an instruction of `loadAt`, `storeAt`
  that ends in a successor state was granted exactly one access, the
  read (the write) of its `w` bytes at `rcx`, when they do not wrap
  (`rcx + w.bytes ≤ 2 ^ 64`; a wrapping access is two spans to
  Kraken, and the loaded image's mapped bytes exclude it);
* `lift_read1`, `lift_write1`: that access's bytes, as the label lists
  them (`Abi.liftAccesses`), are those before the step (after it);
* `Ev.mono`, `ev_of_oreach'` (from `SimRet.lean`): a run to states
  that are `Ev` is `Ev`;
* `ev_accessAt`: an instruction every successor of which completes the
  source step is `Ev` of the state before it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
open VerifiedCC.Target.Abi (Access liftAccesses)

/-! ## The accesses of a load or a store -/

/-- An access that does not wrap around the address space asks for one
span, from its address. -/
theorem require_access_eq {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (a : BitVec 64) (n : UInt64) (ok : Unit → Effects) (hA : a.toNat + n.toNat ≤ 2 ^ 64) :
    Kraken.require_access acc a n ok =
      acc ⟨a.toFin.castSucc, ⟨a.toNat + n.toNat, by simp only [UInt64.size]; omega⟩⟩ ok := by
  unfold Kraken.require_access
  rw [dite_eq_left (by simpa [UInt64.size] using hA)]; rfl

/-- A write (`true`) or a read of a span. -/
def accOf : Bool → Std.Rco Kraken.AddressBound → DataAccess
  | true, span => .write span
  | false, span => .read span

/-- One access of the span `[lo, hi)`. -/
def OneAcc (write : Bool) (lo hi : Nat) (accs : List DataAccess) : Prop :=
  ∃ span : Std.Rco Kraken.AddressBound, accs = [accOf write span] ∧ span.lower.val = lo ∧ span.upper.val = hi

variable {P : Perms}

theorem outA_done_next {x : MachineState} {o : Outcome MachineData} {accs : List DataAccess}
    (h : OutA P (.done x) o accs) : accs = [] := by
  cases h; rfl

/-- Kraken's load of `w` bytes at `A`, not wrapping, continued by a
successor state: on reaching a successor, exactly the read of the span. -/
theorem outA_mload {s : MachineData} {A : BitVec 64} {w : Width} {ret : w.type → MachineData → MachineState}
    {o : Outcome MachineData} {accs : List DataAccess} (hA : A.toNat + w.bytes ≤ 2 ^ 64)
    (h : OutA P (s.load A w fun v d => .done (ret v d)) o accs) :
    ∀ s', o = .next s' → OneAcc false A.toNat (A.toNat + w.bytes) accs := by
  intro s' ho
  unfold MachineData.load at h
  rw [require_access_eq _ _ _ (by rw [uint64_ofNat_bytes]; exact hA)] at h
  cases h with
  | readBad _ => cases ho
  | @readOk _ _ _ accs_tail _ h =>
    have hn : accs_tail = [] := by
      revert h
      cases Mem.loadInt s.dmem A w.bytes with
      | some i => intro h; exact outA_done_next h
      | none => intro h; cases h; cases ho
    subst hn
    exact ⟨_, rfl, rfl, congrArg (A.toNat + ·) (uint64_ofNat_bytes w)⟩

/-- Kraken's store of `w` bytes at `A`, not wrapping, continued by a
successor state: on reaching a successor, exactly the write of the span. -/
theorem outA_mstore {s : MachineData} {A : BitVec 64} {w : Width} {v : w.type} {ret : MachineData → MachineState}
    {o : Outcome MachineData} {accs : List DataAccess} (hA : A.toNat + w.bytes ≤ 2 ^ 64)
    (h : OutA P (s.store A v fun d => .done (ret d)) o accs) :
    ∀ s', o = .next s' → OneAcc true A.toNat (A.toNat + w.bytes) accs := by
  intro s' ho
  unfold MachineData.store at h
  rw [require_access_eq _ _ _ (by rw [uint64_ofNat_bytes]; exact hA)] at h
  cases h with
  | writeBad _ => cases ho
  | @writeOk _ _ _ accs_tail _ h =>
    have hn : accs_tail = [] := by
      revert h
      cases Mem.loadInt s.dmem A w.bytes with
      | some i => intro h; exact outA_done_next h
      | none => intro h; cases h; cases ho
    subst hn
    exact ⟨_, rfl, rfl, congrArg (A.toNat + ·) (uint64_ofNat_bytes w)⟩

section Instr

-- The instances are implicit, so that a use unifies them with those of
-- the step it is given (the image's, `letI`-bound there).
variable {L : Kraken.Labels} {SR : SymbolResolver} {p : Std.Rco Int64} {q : Int64} {jmp : Int64 → MachineData → Effects}

/-- **The access of `loadAt`**: its instruction, run to a successor,
reads exactly its `w` bytes at `rcx`, if they do not wrap. -/
theorem outA_loadAt {w : Bits} {R : Reg64} {d : Directive} (hd : loadAt w R = [d]) {s : MachineData}
    {o : Outcome MachineData} {accs : List DataAccess}
    (hA : (s.regs.get64 .rcx).toNat + w.bytes ≤ 2 ^ 64)
    (h : OutA P (d.interp s p (fun d' => .done ⟨d', q⟩) jmp) o accs) :
    ∀ s', o = .next s' →
      OneAcc false (s.regs.get64 .rcx).toNat ((s.regs.get64 .rcx).toNat + w.bytes) accs := by
  have ha : ∀ (w' : Width), @MachineData.linear ⟨.W64⟩ s (atReg .rcx 0).seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ (atReg .rcx 0) s.regs p) = s.regs.get64 .rcx := fun _ => eaddr_atReg0 s .rcx p
  cases w <;> simp only [loadAt, List.cons.injEq, and_true] at hd <;> subst hd <;>
    simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.set] at h <;>
    (cases h with
      | execBad _ => intro s' ho; cases ho
      | execOk _ h =>
        rw [ha .W64] at h
        exact outA_mload (by first | exact hA | simpa using hA) h)

/-- **The access of `storeAt`**: its instruction, run to a successor,
writes exactly its `w` bytes at `rcx`, if they do not wrap. -/
theorem outA_storeAt {w : Bits} {d : Directive} (hd : storeAt w = [d]) {s : MachineData}
    {o : Outcome MachineData} {accs : List DataAccess}
    (hA : (s.regs.get64 .rcx).toNat + w.bytes ≤ 2 ^ 64)
    (h : OutA P (d.interp s p (fun d' => .done ⟨d', q⟩) jmp) o accs) :
    ∀ s', o = .next s' →
      OneAcc true (s.regs.get64 .rcx).toNat ((s.regs.get64 .rcx).toNat + w.bytes) accs := by
  have ha : @MachineData.linear ⟨.W64⟩ s (atReg .rcx 0).seg
      (@AddrExpr.interp _ _ ⟨.W64⟩ (atReg .rcx 0) s.regs p) = s.regs.get64 .rcx := eaddr_atReg0 s .rcx p
  cases w <;> simp only [storeAt, List.cons.injEq, and_true] at hd <;> subst hd <;>
    simp only [i64, Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.set] at h <;>
    (cases h with
      | execBad _ => intro s' ho; cases ho
      | execOk _ h =>
        rw [ha] at h
        exact outA_mstore (by first | exact hA | simpa using hA) h)

end Instr

/-! ## The bytes of the access -/

/-- The read of `[lo, lo + n)`, the step's only access, sees the bytes
before the step. -/
theorem lift_read1 (m : DataMem) (m' : Option DataMem) {lo n : Nat} {accs : List DataAccess}
    (h : OneAcc false lo (lo + n) accs) :
    liftAccesses m m' accs = [.read lo n ((List.range n).mapM fun i => byte m (lo + i))] := by
  obtain ⟨span, rfl, hl, hu⟩ := h
  simp [accOf, liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, DataAccess.span, hl, hu]

/-- The write of `[lo, lo + n)`, the step's only access, stores the
bytes after the step. -/
theorem lift_write1 (m m' : DataMem) {lo n : Nat} {accs : List DataAccess}
    (h : OneAcc true lo (lo + n) accs) :
    liftAccesses m (some m') accs = [.write lo n ((List.range n).mapM fun i => byte m' (lo + i))] := by
  obtain ⟨span, rfl, hl, hu⟩ := h
  simp only [accOf, liftAccesses, Abi.liftFrom, Abi.liftAccess, DataAccess.span, hl, hu, ite_true,
    Nat.add_sub_cancel_left, List.cons.injEq, and_true, Abi.Access.write.injEq, true_and]
  apply mapM_congr'
  intro i hi
  simp only [List.mem_range] at hi
  have h1 : (↑span.lower : Nat) ≤ lo + i := by omega
  have h2 : lo + i < (↑span.upper : Nat) := by omega
  simp [Abi.accByte, Abi.writesAt, List.filter_cons, h1, h2]

/-! ## Big steps through more steps -/

section Generic

variable {τ σ α ε : Type} {EM : α → List ε → Prop} {T : LTS τ α} {S : LTS σ ε} {M : τ → σ → Prop}

theorem Ev.mono {s : σ} : ∀ {n m : Nat} {t : τ}, n ≤ m → Ev EM T S M s n t → Ev EM T S M s m t
  | 0, _, _, _, h => h.elim
  | n + 1, m, t, hnm, ⟨h1, h2, h3⟩ => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨h1, h2, fun l t' hs => ?_⟩
    rcases h3 l t' hs with h | ⟨hl, h | h⟩
    · exact .inl h
    · exact .inr ⟨hl, .inl h⟩
    · exact .inr ⟨hl, .inr (Ev.mono (by omega) h)⟩

end Generic

/-- A run to states that are `Ev` (of a later source step) is `Ev`. -/
theorem ev_of_oreach' {I : Open.Image} {R : List (Nat × Nat)} {ctl : List Open.Ctl} {h : Open.Heap}
    {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop}
    {s₀ : σ} {Q : MachineState → Prop} {k : Nat} (hq : ∀ {l}, QuietIn R l → LblBy EM l [])
    (hQ : ∀ t, Q t → Ev EM (Open.lts I) S M s₀ k (.run t ctl h)) :
    ∀ {n : Nat} {t : MachineState}, OReachIn I R ctl h Q n t → Ev EM (Open.lts I) S M s₀ (n + k) (.run t ctl h)
  | _, _, .done hq' => (hQ _ hq').mono (by omega)
  | _, t, .step (n := n) h₁ h₂ h₃ => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hs => ?_⟩
    · obtain ⟨l, t', ht'⟩ := h₃; exact ⟨l, t', ht'⟩
    · obtain ⟨hl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨hq hl, .inl trivial⟩
      · exact .inr ⟨hq hl, .inr (ev_of_oreach' hq hQ (h₂ l s' hs))⟩

/-! ## An instruction that completes the source step -/

section Ev

variable {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}
  {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop}
  {s₀ : σ}

/-- **An instruction whose every successor completes the source step**:
placed at `k` (`OInstrAt`), with no fault (`WpF` with `F` empty), and
every successor state, with the accesses the step was granted, matching
a source run from `s₀` with the step's label. -/
theorem ev_accessAt {k : Nat} {i : _root_.Instr} {t : MachineState} {Q : MachineState → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : t.pc = I.base.exe.addrOf k)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base t.data.dmem (fun _ => False) Q
        (Directive.interp (.instr i) t.data ⟨t.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)))
    (hS : ∀ t' accs, Q t' → (letI := I.base.exe.labels; letI := I.base.exe.resolver
      OutA (I.base.perms t.data.dmem)
        (Directive.interp (.instr i) t.data ⟨t.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) (.next t') accs) →
      ∃ b s', LblBy EM (Open.memLabel I t (some t'.data.dmem) accs) b ∧ Plus S s₀ b s' ∧ M (.run t' ctl h) s') :
    Ev EM (Open.lts I) S M s₀ 1 (.run t ctl h) := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe t .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) t.data ⟨t.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz t hpc, hi]
  rw [← hstep] at hw hS
  have hours : Open.OurCode I t.pc := hpc ▸ hk.ours
  have hnr : ¬ Open.InnerRet ctl t.pc := hpc ▸ hk.notRet
  refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hs => .inl ?_⟩
  · obtain ⟨o, ho⟩ := Out.exists (I.base.perms t.data.dmem) (Executable.step I.base.exe t .done)
    obtain ⟨accs, ho⟩ := ho.outA
    have hsz : Fetch I.base t.pc := hpc ▸ fetch_at hG hk.at_
    have := WpF.out hw ho.out
    match o, this with
    | .next s', _ => exact ⟨_, _, .exec hours hnr hsz ho⟩
    | .fault f, h' => exact (h'.2.1 f rfl).elim
    | .unimplemented m, h' => exact absurd rfl (h'.2.2 m)
  · cases hs with
    | exec _ _ _ ho => exact hS _ _ ((WpF.out hw ho.out).1 _ rfl) ho
    | guard _ _ _ ho => exact ((WpF.out hw ho.out).2.1 _ rfl).elim
    | hwFault _ _ _ ho => exact ((WpF.out hw ho.out).2.1 _ rfl).elim
    | unimpl _ _ _ ho => exact absurd rfl ((WpF.out hw ho.out).2.2 _)
    | trap _ _ _ ho => exact ((WpF.out hw ho.out).2.1 _ rfl).elim
    | callOut h1 => exact absurd hours h1
    | retOut h1 => exact absurd ⟨_, _, _, rfl, h1⟩ hnr

end Ev

end VerifiedCC.Proof.Emit
